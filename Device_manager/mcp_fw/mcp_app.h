/* mcp_app.h - Ara MCP USB function: UsbCmd protocol on ep1, data on ep2. */
#ifndef MCP_APP_H
#define MCP_APP_H

#include "xhci_dev.h"

/* 12-byte command from the host on ep1 OUT (packed, little-endian):
 *   dir:1 | rsvd:15 | size:16 | addr:64
 *   rsvd[6:0] = stream ID, rsvd[14:7] = size[23:16]                  */
typedef struct __attribute__((packed)) {
    uint32_t dir  : 1;
    uint32_t rsvd : 15;
    uint32_t size : 16;
    uint64_t addr;
} UsbCmd;

/* 12-byte notify on ep1 IN: "send the next command". */
typedef struct __attribute__((packed)) {
    uint32_t magic;        /* 'ARA1' = 0x31415241 */
    uint32_t seq;          /* commands accepted so far */
    uint8_t  streams;      /* ARA_DATA_STREAMS */
    uint8_t  last_status;  /* 0 ok, 1 bad stream, 2 bad length, 3 outside window, 4 busy */
    uint16_t rsvd;
} AraNotify;

#define ARA_NOTIFY_MAGIC 0x31415241u

typedef struct {
    uint32_t cmds, rejects;
    uint32_t data_ok, data_err;
    uint64_t bytes_in, bytes_out;
} ara_stats_t;

extern const xdev_app_t ara_app;
extern ara_stats_t ara_stats;

#endif
