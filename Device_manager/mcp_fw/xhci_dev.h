/* xhci_dev.h - generic USB device stack on an xHCI-compliant device controller.
 *
 * Owns every controller data structure:
 *   DCBAA + scratchpad, output device context, input context,
 *   command ring, event ring (N segments) + ERST, interrupter 0,
 *   ep0 transfer ring, per-endpoint transfer rings, stream context arrays
 *   and per-stream rings.
 * Runs enumeration (port events, Enable Slot / Address Device / Configure
 * Endpoint, chapter-9 requests) and exposes an async transfer API.
 * Endpoints are configured straight from the active configuration
 * descriptor, so the app only supplies descriptors.
 */
#ifndef XHCI_DEV_H
#define XHCI_DEV_H

#include <stdint.h>

#include "usb_ch9.h"
#include "xhci_hw.h"

/* ---------------- sizing (override with -D) ---------------- */
#ifndef XDEV_EVT_SEGS
#define XDEV_EVT_SEGS          4      /* event ring segments (ERST entries) */
#endif
#ifndef XDEV_EVT_SEG_TRBS
#define XDEV_EVT_SEG_TRBS      32     /* TRBs per event segment            */
#endif
#ifndef XDEV_CMD_TRBS
#define XDEV_CMD_TRBS          32     /* incl. link TRB                    */
#endif
#ifndef XDEV_EP0_TRBS
#define XDEV_EP0_TRBS          32
#endif
#ifndef XDEV_EP_TRBS
#define XDEV_EP_TRBS           320    /* per ring; >= 16 MB / 64 KB + slack */
#endif
#ifndef XDEV_MAX_EPS
#define XDEV_MAX_EPS           8      /* non-control endpoints              */
#endif
#ifndef XDEV_MAX_STREAMS
#define XDEV_MAX_STREAMS       16
#endif
#ifndef XDEV_PENDING
#define XDEV_PENDING           16     /* outstanding requests per ring     */
#endif
#ifndef XDEV_ARENA_SIZE
#define XDEV_ARENA_SIZE        (256u * 1024u)
#endif
#ifndef XDEV_EP0_BUF
#define XDEV_EP0_BUF           512
#endif
#ifndef XDEV_CMD_TIMEOUT_US
#define XDEV_CMD_TIMEOUT_US    100000
#endif

struct xdev;
struct xreq;

typedef void (*xreq_cb_t)(struct xdev *d, struct xreq *r);

/* One transfer.  Fill dci/stream/buf/len/cb; the stack fills the rest. */
typedef struct xreq {
    uint8_t   dci;
    uint16_t  stream;         /* 0 = no streams, else 1..N */
    void     *buf;
    uint32_t  len;
    xreq_cb_t cb;
    void     *ctx;
    /* results */
    uint32_t  actual;
    uint8_t   cc;             /* completion code (CC_SUCCESS, CC_SHORT_PACKET, ...) */
    uint8_t   busy;
    /* internal */
    uint16_t  first_idx, ntrbs;
} xreq_t;

typedef struct {
    xhci_trb_t *trb;
    uint64_t    dma;
    uint16_t    num;          /* slots incl. link TRB */
    uint16_t    enq;
    uint8_t     pcs;          /* producer cycle state */
    uint16_t    free;         /* usable TRBs not owned by the controller */
    xreq_t     *pend[XDEV_PENDING];
    uint8_t     ph, pt, pn;   /* pending FIFO head/tail/count */
} xring_t;

typedef struct {
    uint8_t   dci;
    uint8_t   ep_addr;        /* bEndpointAddress */
    uint8_t   type;           /* EP_TYPE_* */
    uint16_t  mps;
    uint8_t   burst;
    uint8_t   nstreams;       /* 0 = plain ring */
    uint8_t   halted;
    xring_t   ring;                           /* nstreams == 0 */
    xring_t   sring[XDEV_MAX_STREAMS + 1];    /* [1..nstreams]  */
    xhci_stream_ctx_t *sctx;
    uint64_t  sctx_dma;
} xep_t;

enum xdev_state { XS_DETACHED, XS_ATTACHED, XS_DEFAULT, XS_ADDRESS, XS_CONFIGURED };

typedef struct {
    /* Descriptor lookup: return pointer + length, or NULL to STALL. */
    const uint8_t *(*get_descriptor)(struct xdev *d, uint8_t type, uint8_t index,
                                     uint16_t lang, uint16_t *len);
    /* Non-standard requests.  Return 0 = handled (fill data and len for the data
     * stage, IN or OUT), -1 = STALL.  May be NULL. */
    int  (*ctrl_request)(struct xdev *d, const usb_setup_t *s, void **data, uint16_t *len);
    /* OUT data stage of a non-standard request has arrived in *data. May be NULL. */
    void (*ctrl_out_done)(struct xdev *d, const usb_setup_t *s, const void *data, uint16_t len);
    void (*on_configured)(struct xdev *d, uint8_t config);
    void (*on_reset)(struct xdev *d);
    void (*on_disconnect)(struct xdev *d);
} xdev_app_t;

typedef struct xdev {
    /* registers */
    uintptr_t cap, op, rt, db;
    uint32_t  hcs1, hcs2, hcc1;
    uint8_t   csz;            /* context size: 32 or 64 */
    uint8_t   max_psa;        /* HCCPARAMS1.MaxPSASize */
    uint8_t   port;           /* active root port (1-based) */

    /* contexts */
    uint64_t *dcbaa;
    uint8_t  *out_ctx, *in_ctx;
    uint64_t  dcbaa_dma, out_ctx_dma, in_ctx_dma;

    /* command ring */
    xring_t   cmd;
    volatile uint8_t  cmd_done;
    uint8_t   cmd_cc, cmd_slot;
    uint64_t  cmd_wait_dma;

    /* event ring */
    xhci_trb_t        *evt_seg[XDEV_EVT_SEGS];
    uint64_t           evt_seg_dma[XDEV_EVT_SEGS];
    xhci_erst_entry_t *erst;
    uint64_t           erst_dma;
    uint16_t           evt_idx;
    uint8_t            evt_seg_cur, ccs;
    xhci_trb_t         deferred[32];
    uint8_t            ndeferred;

    /* device */
    enum xdev_state state;
    uint8_t   slot, speed, address, config;
    uint8_t   u1_en, u2_en;
    xring_t   ep0;
    uint8_t   setup_id;
    usb_setup_t setup;
    uint8_t  *ep0_buf;
    uint64_t  ep0_buf_dma;
    xreq_t    ep0_data_req, ep0_status_req;
    xep_t     ep[XDEV_MAX_EPS];
    uint8_t   nep;
    uint32_t  arena_mark;     /* arena position after static init */

    const xdev_app_t *app;

    /* counters (debug) */
    uint32_t  n_events, n_cmds, n_setup, n_xfer_evt, n_spurious;
} xdev_t;

int  xdev_init(xdev_t *d, const xdev_app_t *app);   /* reset + all structures + run */
void xdev_poll(xdev_t *d);                          /* drain the event ring         */
int  xdev_queue(xdev_t *d, xreq_t *r);              /* async transfer               */
int  xdev_stop(xdev_t *d);                          /* halt controller              */

xep_t *xdev_ep(xdev_t *d, uint8_t dci);
const char *xdev_cc_name(uint8_t cc);

#endif /* XHCI_DEV_H */
