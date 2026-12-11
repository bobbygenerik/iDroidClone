// SPDX-License-Identifier: GPL-3.0-or-later

#pragma once

// Answers getaddrinfo's DNS-SD requests on /var/run/mDNSResponder (dnssd-socket.c).
void dnssd_socket_start(void);
