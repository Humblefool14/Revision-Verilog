/* mcp_app.c - Ara MCP USB function.
 *
 * Flow (same as the old mcp.c, now with stream IDs):
 *   CONFIGURED -> arm ep1 OUT for a UsbCmd, send a notify on ep1 IN.
 *   UsbCmd     -> validate, queue the data TD on ep2 (dir=1: OUT/DCI 4,
 *                 dir=0: IN/DCI 5) on the command's stream, re-arm ep1 OUT,
 *                 send the next notify right away so the host can queue
 *                 commands for other streams while data is moving.
 */
#include "mcp_app.h"

#include <string.h>

#include "ara_stream_cfg.h"
#include "hal.h"
#include "usb_desc.h"

/* Optional guard: only allow host transfers inside [BASE, BASE+SIZE).
 * SIZE 0 = no check (any address the host sends is used as-is). */
#ifndef ARA_XFER_WIN_BASE
#define ARA_XFER_WIN_BASE 0x0ull
#endif
#ifndef ARA_XFER_WIN_SIZE
#define ARA_XFER_WIN_SIZE 0x0ull
#endif
#ifndef ARA_DATA_REQS
#define ARA_DATA_REQS     8       /* data TDs that may be in flight */
#endif

#define ARA_VREQ_GET_INFO 0x01    /* vendor IN request: returns AraNotify-style info */

ara_stats_t ara_stats;

static uint8_t cmd_buf[1024] HAL_DMA_SECTION __attribute__((aligned(64)));
static AraNotify notify_buf HAL_DMA_SECTION __attribute__((aligned(64)));
static xreq_t cmd_req, notify_req;
static xreq_t data_req[ARA_DATA_REQS];
static uint32_t seq;
static uint8_t last_status;
static uint8_t notify_pending;

static void send_notify(xdev_t *d);
static void arm_cmd(xdev_t *d);

static void notify_done(xdev_t *d, xreq_t *r) {
    (void)r;
    if (notify_pending) {
        notify_pending = 0;
        send_notify(d);
    }
}

static void send_notify(xdev_t *d) {
    if (notify_req.busy) {          /* previous notify still waiting for the host */
        notify_pending = 1;
        return;
    }
    notify_buf.magic = ARA_NOTIFY_MAGIC;
    notify_buf.seq = seq;
    notify_buf.streams = ARA_DATA_STREAMS;
    notify_buf.last_status = last_status;
    notify_buf.rsvd = 0;
    memset(&notify_req, 0, sizeof(notify_req));
    notify_req.dci = ARA_PEI_CMD_IN;
    notify_req.buf = &notify_buf;
    notify_req.len = sizeof(notify_buf);
    notify_req.cb = notify_done;
    if (xdev_queue(d, &notify_req) != 0) hal_log("ara: notify queue failed\n");
}

static void data_done(xdev_t *d, xreq_t *r) {
    (void)d;
    if (r->cc == CC_SUCCESS || (r->cc == CC_SHORT_PACKET && r->actual == r->len)) {
        ara_stats.data_ok++;
        if (r->dci == ARA_PEI_DATA_IN) ara_stats.bytes_in += r->actual;
        else ara_stats.bytes_out += r->actual;
    } else {
        ara_stats.data_err++;
        hal_log("ara: data dci %u stream %u: %s, %u/%u bytes\n", r->dci, r->stream,
                xdev_cc_name(r->cc), (unsigned)r->actual, (unsigned)r->len);
    }
}

static xreq_t *data_slot(void) {
    unsigned i;
    for (i = 0; i < ARA_DATA_REQS; i++) if (!data_req[i].busy) return &data_req[i];
    return 0;
}

static void cmd_done(xdev_t *d, xreq_t *r) {
    UsbCmd c;
    uint32_t len;
    unsigned strm;
    xreq_t *q;

    if (r->cc != CC_SUCCESS && r->cc != CC_SHORT_PACKET) {
        if (r->cc != CC_STOPPED) arm_cmd(d);      /* STOPPED = reset/disconnect */
        return;
    }
    if (r->actual < sizeof(UsbCmd)) {
        hal_log("ara: short UsbCmd (%u bytes)\n", (unsigned)r->actual);
        last_status = 2;
        arm_cmd(d);
        send_notify(d);
        return;
    }
    /* Copy out before cmd_buf is handed back to the controller. */
    memcpy(&c, cmd_buf, sizeof(c));
    len = (uint32_t)c.size | ((uint32_t)ARA_CMD_SIZE_HI(c.rsvd) << 16);
    strm = ARA_CMD_STRM(c.rsvd);
    ara_stats.cmds++;
    last_status = 0;

#if ARA_DATA_STREAMS == 0
    if (strm != 0) last_status = 1;
#else
    if (strm < 1 || strm > ARA_DATA_STREAMS) last_status = 1;
#endif
    if (!last_status && len == 0) last_status = 2;
#if ARA_XFER_WIN_SIZE
    if (!last_status && (c.addr < ARA_XFER_WIN_BASE || c.addr + len > ARA_XFER_WIN_BASE + ARA_XFER_WIN_SIZE))
        last_status = 3;
#endif
    q = last_status ? 0 : data_slot();
    if (!last_status && !q) last_status = 4;

    if (!last_status) {
        memset(q, 0, sizeof(*q));
        q->dci = c.dir ? ARA_PEI_DATA_OUT : ARA_PEI_DATA_IN;
        q->stream = (uint16_t)strm;
        q->buf = (void *)(uintptr_t)c.addr;     /* host gives a device-side CPU address */
        q->len = len;
        q->cb = data_done;
        if (xdev_queue(d, q) != 0) last_status = 4;
    }
    if (last_status) {
        ara_stats.rejects++;
        hal_log("ara: reject cmd dir %u stream %u len %u addr 0x%llx: status %u\n",
                c.dir, strm, (unsigned)len, (unsigned long long)c.addr, last_status);
    } else {
        seq++;
    }
    arm_cmd(d);
    send_notify(d);
}

static void arm_cmd(xdev_t *d) {
    memset(&cmd_req, 0, sizeof(cmd_req));
    cmd_req.dci = ARA_PEI_CMD_OUT;
    cmd_req.buf = cmd_buf;
    cmd_req.len = sizeof(cmd_buf);     /* a full packet; UsbCmd ends it short */
    cmd_req.cb = cmd_done;
    if (xdev_queue(d, &cmd_req) != 0) hal_log("ara: cmd arm failed\n");
}

static void on_configured(xdev_t *d, uint8_t config) {
    (void)config;
    seq = 0;
    last_status = 0;
    notify_pending = 0;
    hal_log("ara: configured, %u data stream(s)\n", (unsigned)ARA_DATA_STREAMS);
    arm_cmd(d);
    send_notify(d);
}

static void on_reset(xdev_t *d) { (void)d; notify_pending = 0; }

static int ctrl_request(xdev_t *d, const usb_setup_t *s, void **data, uint16_t *len) {
    static AraNotify info;
    (void)d;
    if ((s->bmRequestType & USB_TYPE_MASK) == USB_TYPE_VENDOR && s->bRequest == ARA_VREQ_GET_INFO &&
        (s->bmRequestType & USB_DIR_IN)) {
        info.magic = ARA_NOTIFY_MAGIC;
        info.seq = seq;
        info.streams = ARA_DATA_STREAMS;
        info.last_status = last_status;
        *data = &info;
        *len = sizeof(info);
        return 0;
    }
    return -1;
}

const xdev_app_t ara_app = {
    ara_get_descriptor,
    ctrl_request,
    0,
    on_configured,
    on_reset,
    0,
};
