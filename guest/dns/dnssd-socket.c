// SPDX-License-Identifier: GPL-3.0-or-later

// getaddrinfo's DNS-SD socket, /var/run/mDNSResponder. Libinfo (getaddrinfo, gethostbyname,
// CFHost and the C/C++ HTTP clients on top of them) does not ask Network.framework's XPC
// service that idroid-dns.c answers: it opens one shared connection to this socket and asks
// for A and AAAA records on it. Without an answer there, getaddrinfo failed at once with
// EAI_NONAME while NSURLSession worked (#210).
//
// The wire format is DNS-SD's client IPC, as Apple's open-source mDNSResponder documents it
// (mDNSShared/dnssd_ipc.h: the 28-byte header, the request and reply operation numbers;
// dns_sd.h: the flags and error codes). Integers are big-endian; the client context is
// opaque and goes back as it came. A request on a shared connection starts with an empty
// string and passes, with its last byte, the descriptor its error code goes back on.
//
// Only IPv4 addresses come from Android's resolver (net.idroid.resolve4), as for the XPC
// service; AAAA and other record types are answered "no such record" at once, so that
// getaddrinfo does not wait for them.
#include <errno.h>
#include <poll.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/sysctl.h>
#include <sys/un.h>
#include <unistd.h>

#include <dispatch/dispatch.h>
#include <dlfcn.h>

#include "dnssd-socket.h"

#ifndef SOCKET_PATH
#define SOCKET_PATH "/var/run/mDNSResponder"
#endif

enum {
  kVersion = 1,
  kHeaderSize = 28,
  kMaxRequest = 64 * 1024,

  kOpConnection = 1,
  kOpQuery = 8,
  kOpAddrInfo = 15,
  kOpCancel = 63,
  kOpQueryReply = 68,
  kOpAddrInfoReply = 72,
  // Not DNS-SD's: idroid-dns asks it of the socket to tell whether it still answers there.
  kOpProbe = 0x69447264,

  kFlagsAdd = 0x2,
  kFlagsReturnIntermediates = 0x1000,
  kFlagsTimeout = 0x10000,

  kProtocolIPv4 = 1,
  kProtocolIPv6 = 2,

  kTypeA = 1,
  kTypeAAAA = 28,
  kClassIN = 1,
  kTtl = 60,
};

static const int32_t kErrNone = 0;
static const int32_t kErrBadParam = -65540;
static const int32_t kErrUnsupported = -65544;
static const int32_t kErrNoSuchRecord = -65554;
static const int32_t kErrTimeout = -65568;
static const uint8_t kProbeAnswer[4] = {'i', 'D', 'r', 'd'};

struct conn {
  int fd;
  bool shared;
  _Atomic int refs;
  pthread_mutex_t write_lock;
};

struct request {
  uint32_t op;
  uint8_t context[8];
  uint32_t flags, ifindex;
  uint16_t rrtype, rrclass;
  uint32_t protocol;
  char name[256];  // with its final dot
  char host[256];  // without
};

static void conn_release(struct conn* c) {
  if (atomic_fetch_sub(&c->refs, 1) != 1) return;
  close(c->fd);
  pthread_mutex_destroy(&c->write_lock);
  free(c);
}

static void put32(uint8_t** p, uint32_t v) {
  (*p)[0] = v >> 24; (*p)[1] = v >> 16; (*p)[2] = v >> 8; (*p)[3] = v;
  *p += 4;
}

static void put16(uint8_t** p, uint16_t v) {
  (*p)[0] = v >> 8; (*p)[1] = v;
  *p += 2;
}

static uint32_t get32(const uint8_t* p) {
  return (uint32_t)p[0] << 24 | (uint32_t)p[1] << 16 | (uint32_t)p[2] << 8 | p[3];
}

static bool take32(const uint8_t** p, const uint8_t* end, uint32_t* v) {
  if (end - *p < 4) return false;
  *v = get32(*p);
  *p += 4;
  return true;
}

static bool take16(const uint8_t** p, const uint8_t* end, uint16_t* v) {
  if (end - *p < 2) return false;
  *v = (uint16_t)((*p)[0] << 8 | (*p)[1]);
  *p += 2;
  return true;
}

static bool take_string(const uint8_t** p, const uint8_t* end, char* out, size_t cap) {
  const uint8_t* nul = memchr(*p, 0, (size_t)(end - *p));
  if (!nul || (size_t)(nul - *p) >= cap) return false;
  memcpy(out, *p, (size_t)(nul - *p) + 1);
  *p = nul + 1;
  return true;
}

static bool write_all(int fd, const void* buf, size_t n) {
  const uint8_t* p = buf;
  while (n) {
    ssize_t w = send(fd, p, n, 0);
    if (w < 0 && errno == EINTR) continue;
    if (w <= 0) return false;
    p += w;
    n -= (size_t)w;
  }
  return true;
}

// Reads n bytes; a descriptor passed with them (SCM_RIGHTS) goes to *passed.
static bool read_all(int fd, void* buf, size_t n, int* passed) {
  uint8_t* p = buf;
  while (n) {
    struct iovec iov = {p, n};
    union { struct cmsghdr align; char buf[CMSG_SPACE(4 * sizeof(int))]; } control;
    struct msghdr msg = {0};
    msg.msg_iov = &iov;
    msg.msg_iovlen = 1;
    msg.msg_control = control.buf;
    msg.msg_controllen = sizeof control.buf;
    ssize_t r = recvmsg(fd, &msg, 0);
    if (r < 0 && errno == EINTR) continue;
    if (r <= 0) return false;
    for (struct cmsghdr* c = CMSG_FIRSTHDR(&msg); c; c = CMSG_NXTHDR(&msg, c)) {
      if (c->cmsg_level != SOL_SOCKET || c->cmsg_type != SCM_RIGHTS) continue;
      size_t count = (c->cmsg_len - CMSG_LEN(0)) / sizeof(int);
      for (size_t i = 0; i < count; ++i) {
        int got;
        memcpy(&got, CMSG_DATA(c) + i * sizeof(int), sizeof got);
        if (passed && *passed < 0) *passed = got;
        else close(got);
      }
    }
    p += r;
    n -= (size_t)r;
  }
  return true;
}

static void send_error_code(int fd, int32_t err) {
  uint8_t buf[4], *p = buf;
  put32(&p, (uint32_t)err);
  write_all(fd, buf, sizeof buf);
}

// One reply message: header, flags, interface, error, then the record.
static size_t put_reply(uint8_t* out, const struct request* q, uint32_t flags, int32_t err,
                        uint16_t rrtype, const void* rdata, uint16_t rdlen) {
  size_t name_len = strlen(q->name) + 1;
  uint32_t datalen = (uint32_t)(4 + 4 + 4 + name_len + 2 + 2 + 2 + rdlen + 4);
  uint8_t* p = out;
  put32(&p, kVersion);
  put32(&p, datalen);
  put32(&p, 0);
  put32(&p, q->op == kOpAddrInfo ? kOpAddrInfoReply : kOpQueryReply);
  memcpy(p, q->context, 8);
  p += 8;
  put32(&p, 0);
  put32(&p, flags);
  put32(&p, 0);  // any interface
  put32(&p, (uint32_t)err);
  memcpy(p, q->name, name_len);
  p += name_len;
  put16(&p, rrtype);
  put16(&p, kClassIN);
  put16(&p, rdlen);
  if (rdlen) memcpy(p, rdata, rdlen);
  p += rdlen;
  put32(&p, kTtl);
  return (size_t)(p - out);
}

// A failed or empty answer is only reported to a client that asked for such results
// (getaddrinfo does) or for a timeout.
static size_t put_negative(uint8_t* out, const struct request* q, uint16_t rrtype) {
  if (q->flags & kFlagsReturnIntermediates)
    return put_reply(out, q, 0, kErrNoSuchRecord, rrtype, NULL, 0);
  if (q->flags & kFlagsTimeout) return put_reply(out, q, 0, kErrTimeout, rrtype, NULL, 0);
  return 0;
}

enum { kMaxAddresses = 16, kReplyRoom = kHeaderSize + 12 + 256 + 6 + 16 + 4 };

static void send_replies(struct conn* c, const uint8_t* buf, size_t n) {
  if (!n) return;
  pthread_mutex_lock(&c->write_lock);
  write_all(c->fd, buf, n);
  pthread_mutex_unlock(&c->write_lock);
}

// Android's resolver, through ikernel (the XPC service asks it the same way).
static size_t resolve4(const char* host, uint32_t* addresses) {
  size_t len = kMaxAddresses * sizeof(uint32_t);
  memset(addresses, 0, len);
  if (sysctlbyname("net.idroid.resolve4", addresses, &len, (void*)host, strlen(host)) ||
      len < 4 || !addresses[0])
    return 0;
  return len / 4;
}

static void answer_a(struct conn* c, const struct request* q) {
  uint32_t addresses[kMaxAddresses];
  size_t count = resolve4(q->host, addresses);
  uint8_t out[(kMaxAddresses + 2) * kReplyRoom];
  size_t n = 0;
  // All in one write: the client marks every reply but the last "more coming".
  for (size_t i = 0; i < count; ++i)
    n += put_reply(out + n, q, kFlagsAdd, kErrNone, kTypeA, &addresses[i], 4);
  if (!count) n += put_negative(out + n, q, kTypeA);
  if (q->op == kOpAddrInfo && q->protocol != kProtocolIPv4) n += put_negative(out + n, q, kTypeAAAA);
  send_replies(c, out, n);
}

static void answer(struct conn* c, const struct request* q) {
  bool lookup = q->op == kOpAddrInfo
                    ? q->protocol != kProtocolIPv6
                    : q->rrtype == kTypeA && q->rrclass == kClassIN;
  if (!lookup) {
    uint8_t out[2 * kReplyRoom];
    size_t n = put_negative(out, q, q->op == kOpAddrInfo ? kTypeAAAA : q->rrtype);
    send_replies(c, out, n);
    return;
  }
  // The resolver can take seconds: the connection's other questions (getaddrinfo's AAAA)
  // are answered meanwhile.
  struct request* copy = malloc(sizeof *copy);
  if (!copy) return;
  *copy = *q;
  atomic_fetch_add(&c->refs, 1);
  dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{
    answer_a(c, copy);
    free(copy);
    conn_release(c);
  });
}

static bool parse_name(const uint8_t** p, const uint8_t* end, struct request* q) {
  if (!take_string(p, end, q->host, sizeof q->host - 1)) return false;
  size_t n = strlen(q->host);
  while (n && q->host[n - 1] == '.') q->host[--n] = 0;
  if (!n) return false;
  for (size_t i = 0; i < n; ++i)
    if ((unsigned char)q->host[i] <= ' ') return false;
  snprintf(q->name, sizeof q->name, "%s.", q->host);
  return true;
}

// One request; false ends the connection.
static bool serve_one(struct conn* c) {
  uint8_t header[kHeaderSize];
  if (!read_all(c->fd, header, sizeof header, NULL)) return false;
  uint32_t version = get32(header), datalen = get32(header + 4), op = get32(header + 12);
  if (version != kVersion || datalen > kMaxRequest) return false;
  uint8_t* data = malloc(datalen ? datalen : 1);
  if (!data) return false;
  int passed = -1;
  bool ok = read_all(c->fd, data, datalen, &passed);
  const uint8_t* p = data;
  const uint8_t* end = data + datalen;
  int reply_fd = c->fd;
  if (ok && c->shared && op != kOpCancel) {
    // The empty control path, then the error code on the passed descriptor.
    const uint8_t* nul = memchr(p, 0, datalen);
    p = nul ? nul + 1 : end;
    if (passed >= 0) reply_fd = passed;
  }
  struct request q = {0};
  q.op = op;
  memcpy(q.context, header + 16, 8);
  if (!ok) {
  } else if (op == kOpProbe) {
    write_all(c->fd, kProbeAnswer, sizeof kProbeAnswer);
  } else if (op == kOpConnection) {
    c->shared = true;
    send_error_code(reply_fd, kErrNone);
  } else if (op == kOpCancel) {
    // Each answer is sent once and complete: nothing stays to cancel.
  } else if (op == kOpQuery) {
    if (take32(&p, end, &q.flags) && take32(&p, end, &q.ifindex) && parse_name(&p, end, &q) &&
        take16(&p, end, &q.rrtype) && take16(&p, end, &q.rrclass)) {
      send_error_code(reply_fd, kErrNone);
      answer(c, &q);
    } else {
      send_error_code(reply_fd, kErrBadParam);
    }
  } else if (op == kOpAddrInfo) {
    if (take32(&p, end, &q.flags) && take32(&p, end, &q.ifindex) && take32(&p, end, &q.protocol) &&
        parse_name(&p, end, &q)) {
      send_error_code(reply_fd, kErrNone);
      answer(c, &q);
    } else {
      send_error_code(reply_fd, kErrBadParam);
    }
  } else {
    // Registration, browsing and the rest of mDNS have nothing behind them here.
    send_error_code(reply_fd, kErrUnsupported);
  }
  if (passed >= 0) close(passed);
  free(data);
  return ok;
}

static void* serve(void* arg) {
  struct conn* c = arg;
  while (serve_one(c)) {
  }
  conn_release(c);
  return NULL;
}

static void* accept_loop(void* arg) {
  int listener = (int)(intptr_t)arg;
  for (;;) {
    int fd = accept(listener, NULL, NULL);
    if (fd < 0) {
      if (errno == EINTR || errno == ECONNABORTED) continue;
      if (errno == EMFILE || errno == ENFILE || errno == ENOBUFS || errno == ENOMEM) {
        sleep(1);
        continue;
      }
      fprintf(stderr, "idroid-dns: accept on %s: %s\n", SOCKET_PATH, strerror(errno));
      close(listener);
      return NULL;
    }
    struct conn* c = calloc(1, sizeof *c);
    if (!c) {
      close(fd);
      continue;
    }
    c->fd = fd;
    atomic_init(&c->refs, 1);
    pthread_mutex_init(&c->write_lock, NULL);
    pthread_t thread;
    if (pthread_create(&thread, NULL, serve, c)) {
      conn_release(c);
      continue;
    }
    pthread_detach(thread);
  }
}

static void start_accepting(int listener) {
  pthread_t thread;
  if (pthread_create(&thread, NULL, accept_loop, (void*)(intptr_t)listener)) {
    close(listener);
    return;
  }
  pthread_detach(thread);
}

// When launchd has no socket for this job, or the path is no longer this daemon's (a
// daemon that made its own in its place), idroid-dns makes it.
static bool listen_on_path(void) {
  int fd = socket(AF_UNIX, SOCK_STREAM, 0);
  if (fd < 0) return false;
  struct sockaddr_un addr = {0};
  addr.sun_len = sizeof addr;
  addr.sun_family = AF_UNIX;
  strlcpy(addr.sun_path, SOCKET_PATH, sizeof addr.sun_path);
  unlink(SOCKET_PATH);
  if (bind(fd, (struct sockaddr*)&addr, sizeof addr) || listen(fd, 64)) {
    fprintf(stderr, "idroid-dns: listen on %s: %s\n", SOCKET_PATH, strerror(errno));
    close(fd);
    return false;
  }
  chmod(SOCKET_PATH, 0666);
  start_accepting(fd);
  return true;
}

// Whether the path answers as this daemon does.
static bool path_is_ours(void) {
  int fd = socket(AF_UNIX, SOCK_STREAM, 0);
  if (fd < 0) return true;  // cannot tell
  struct sockaddr_un addr = {0};
  addr.sun_len = sizeof addr;
  addr.sun_family = AF_UNIX;
  strlcpy(addr.sun_path, SOCKET_PATH, sizeof addr.sun_path);
  bool ours = false;
  if (!connect(fd, (struct sockaddr*)&addr, sizeof addr)) {
    uint8_t probe[kHeaderSize] = {0}, *p = probe;
    put32(&p, kVersion);
    put32(&p, 0);
    put32(&p, 0);
    put32(&p, kOpProbe);
    uint8_t got[sizeof kProbeAnswer];
    struct pollfd pfd = {fd, POLLIN, 0};
    size_t have = 0;
    if (write_all(fd, probe, sizeof probe)) {
      while (have < sizeof got && poll(&pfd, 1, 2000) == 1) {
        ssize_t r = recv(fd, got + have, sizeof got - have, 0);
        if (r <= 0) break;
        have += (size_t)r;
      }
    }
    ours = have == sizeof got && !memcmp(got, kProbeAnswer, sizeof got);
  }
  close(fd);
  return ours;
}

void dnssd_socket_start(void) {
  // liblaunch's (libxpc): the listening sockets launchd made for this job's Sockets entry.
  // Looked up rather than linked: the SDK need not export it.
  int (*activate)(const char*, int**, size_t*) =
      (int (*)(const char*, int**, size_t*))dlsym(RTLD_DEFAULT, "launch_activate_socket");
  int* fds = NULL;
  size_t count = 0;
  int err = activate ? activate("Listeners", &fds, &count) : ENOSYS;
  if (!err && count) {
    for (size_t i = 0; i < count; ++i) start_accepting(fds[i]);
  } else {
    listen_on_path();
  }
  free(fds);
  // mDNSResponder makes its own socket in the same place when launchd gives it none; the
  // path stays this daemon's.
  dispatch_source_t timer =
      dispatch_source_create(DISPATCH_SOURCE_TYPE_TIMER, 0, 0, dispatch_get_global_queue(QOS_CLASS_UTILITY, 0));
  dispatch_source_set_timer(timer, dispatch_time(DISPATCH_TIME_NOW, 2 * NSEC_PER_SEC), 10 * NSEC_PER_SEC,
                            NSEC_PER_SEC);
  dispatch_source_set_event_handler(timer, ^{
    if (!path_is_ours()) {
      fprintf(stderr, "idroid-dns: %s did not answer as idroid-dns: listening there again\n", SOCKET_PATH);
      listen_on_path();
    }
  });
  dispatch_resume(timer);
}
