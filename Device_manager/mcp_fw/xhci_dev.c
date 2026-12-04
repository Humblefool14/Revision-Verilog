/* xhci_dev.c - generic USB device stack on an xHCI-compliant device controller. */
#include "xhci_dev.h"

#include <string.h>

#include "hal.h"

/* ===================================================================== */
/* DMA arena                                                             */
/* ===================================================================== */
static uint8_t g_arena[XDEV_ARENA_SIZE] HAL_DMA_SECTION __attribute__((aligned(4096)));
static uint32_t g_arena_pos;

static void *dma_alloc(uint32_t size, uint32_t align) {
    uint32_t p = (g_arena_pos + align - 1) & ~(align - 1);
    /* xHCI: rings, contexts and ERST must not cross a 64 KB boundary. */
    if (size <= 0x10000 && (p >> 16) != ((p + size - 1) >> 16))
        p = (p + 0xffff) & ~0xffffu;
    if (p + size > XDEV_ARENA_SIZE) {
        hal_fatal("xdev: DMA arena exhausted (raise XDEV_ARENA_SIZE)");
        return 0;
    }
    g_arena_pos = p + size;
    memset(&g_arena[p], 0, size);
    hal_cache_flush(&g_arena[p], size);
    return &g_arena[p];
}

/* ===================================================================== */
/* Registers                                                             */
/* ===================================================================== */
#define OPR(d, r)        ((d)->op + (r))
#define IR0(d, r)        ((d)->rt + XHCI_IR(0) + (r))
#define PORTREG(d, p, r) ((d)->op + XHCI_PORT_BASE + ((p) - 1) * XHCI_PORT_STRIDE + (r))

static int wait_bits(uintptr_t reg, uint32_t mask, uint32_t want, uint32_t timeout_us) {
    uint64_t end = hal_time_us() + timeout_us;
    while ((hal_rd32(reg) & mask) != want) {
        if (hal_time_us() > end) return -1;
        hal_udelay(10);
    }
    return 0;
}

static void ring_doorbell(xdev_t *d, uint32_t index, uint32_t value) {
    hal_wmb();
    hal_wr32(d->db + 4 * index, value);
}

static uint32_t ep_db_index(xdev_t *d) {
    return DEVMODE_EP_DB_INDEX ? DEVMODE_EP_DB_INDEX : d->slot;
}

/* ===================================================================== */
/* Contexts                                                              */
/* ===================================================================== */
static uint32_t *out_ctx(xdev_t *d, unsigned idx) {          /* 0 = slot, dci = ep */
    return (uint32_t *)(d->out_ctx + idx * d->csz);
}
static uint32_t *in_ctx(xdev_t *d, unsigned idx) {           /* 0 = ICC, 1 = slot, 1+dci = ep */
    return (uint32_t *)(d->in_ctx + idx * d->csz);
}
static void in_ctx_clear(xdev_t *d) {
    memset(d->in_ctx, 0, 33u * d->csz);
}

/* ===================================================================== */
/* Rings                                                                 */
/* ===================================================================== */
static void ring_setup_link(xring_t *r) {
    xhci_trb_t *l = &r->trb[r->num - 1];
    l->param_lo = (uint32_t)r->dma;
    l->param_hi = (uint32_t)(r->dma >> 32);
    l->status = 0;
    l->control = TRB_TYPE(TRB_LINK) | TRB_LINK_TC;     /* cycle 0: not yet owned */
}

static void ring_reset(xring_t *r) {
    memset(r->trb, 0, (uint32_t)r->num * TRB_SIZE);
    ring_setup_link(r);
    hal_cache_flush(r->trb, (uint32_t)r->num * TRB_SIZE);
    r->enq = 0;
    r->pcs = 1;
    r->free = r->num - 1;
    r->ph = r->pt = r->pn = 0;
}

static void ring_init(xring_t *r, uint16_t num) {
    r->trb = (xhci_trb_t *)dma_alloc((uint32_t)num * TRB_SIZE, 64);
    r->dma = hal_virt_to_dma(r->trb);
    r->num = num;
    ring_reset(r);
}

/* Write one TRB at enq.  If 'hold', the cycle bit is written inverted so the
 * controller cannot start on it yet (used for the first TRB of a TD). */
static uint16_t ring_put(xring_t *r, uint64_t param, uint32_t status, uint32_t ctrl, int hold) {
    xhci_trb_t *t = &r->trb[r->enq];
    uint16_t idx = r->enq;
    uint32_t cyc = r->pcs ? TRB_CYCLE : 0;
    if (hold) cyc ^= TRB_CYCLE;
    t->param_lo = (uint32_t)param;
    t->param_hi = (uint32_t)(param >> 32);
    t->status = status;
    hal_wmb();
    t->control = ctrl | cyc;
    hal_cache_flush(t, TRB_SIZE);
    r->free--;
    if (++r->enq == r->num - 1) {
        /* Hand the link TRB over; keep CHAIN so a TD can span the wrap. */
        xhci_trb_t *l = &r->trb[r->num - 1];
        uint32_t lc = TRB_TYPE(TRB_LINK) | TRB_LINK_TC | (ctrl & TRB_CHAIN);
        hal_wmb();
        l->control = lc | (r->pcs ? TRB_CYCLE : 0);
        hal_cache_flush(l, TRB_SIZE);
        r->enq = 0;
        r->pcs ^= 1;
    }
    return idx;
}

static void ring_release(xring_t *r, uint16_t idx) {   /* give a held TRB to the controller */
    xhci_trb_t *t = &r->trb[idx];
    hal_wmb();
    t->control ^= TRB_CYCLE;
    hal_cache_flush(t, TRB_SIZE);
}

static int ring_owns(const xring_t *r, uint64_t ptr) {
    return r->trb && ptr >= r->dma && ptr < r->dma + (uint64_t)r->num * TRB_SIZE;
}

static uint16_t ring_next(const xring_t *r, uint16_t i) {
    return (uint16_t)((i + 1 == r->num - 1) ? 0 : i + 1);
}

/* ===================================================================== */
/* Event ring                                                            */
/* ===================================================================== */
static void evt_update_erdp(xdev_t *d) {
    uint64_t p = d->evt_seg_dma[d->evt_seg_cur] + (uint64_t)d->evt_idx * TRB_SIZE;
    hal_wr64(IR0(d, XHCI_ERDP), p | (d->evt_seg_cur & ERDP_DESI_MASK) | ERDP_EHB);
}

static int evt_next(xdev_t *d, xhci_trb_t *out) {
    xhci_trb_t *t = &d->evt_seg[d->evt_seg_cur][d->evt_idx];
    uint32_t c;
    hal_cache_invalidate(t, TRB_SIZE);
    c = *(volatile uint32_t *)&t->control;
    if ((c & TRB_CYCLE) != d->ccs) return 0;
    hal_rmb();
    out->param_lo = *(volatile uint32_t *)&t->param_lo;
    out->param_hi = *(volatile uint32_t *)&t->param_hi;
    out->status = *(volatile uint32_t *)&t->status;
    out->control = c;
    if (++d->evt_idx == XDEV_EVT_SEG_TRBS) {
        d->evt_idx = 0;
        if (++d->evt_seg_cur == XDEV_EVT_SEGS) {
            d->evt_seg_cur = 0;
            d->ccs ^= 1;                 /* wrapped the whole ERST */
        }
    }
    d->n_events++;
    return 1;
}

static void evt_ack_irq(xdev_t *d) {
    uint32_t iman = hal_rd32(IR0(d, XHCI_IMAN));
    if (iman & IMAN_IP) hal_wr32(IR0(d, XHCI_IMAN), iman | IMAN_IP);       /* RW1C */
    if (hal_rd32(OPR(d, XHCI_USBSTS)) & STS_EINT) hal_wr32(OPR(d, XHCI_USBSTS), STS_EINT);
}

/* ===================================================================== */
/* Commands                                                              */
/* ===================================================================== */
static int cmd_run(xdev_t *d, uint64_t param, uint32_t status, uint32_t ctrl) {
    uint16_t idx;
    uint64_t end;
    xhci_trb_t e;

    if (d->cmd.free == 0) { hal_log("xdev: command ring full\n"); return -1; }
    idx = ring_put(&d->cmd, param, status, ctrl, 0);
    d->cmd_wait_dma = d->cmd.dma + (uint64_t)idx * TRB_SIZE;
    d->cmd_done = 0;
    d->n_cmds++;
    ring_doorbell(d, 0, 0);

    end = hal_time_us() + XDEV_CMD_TIMEOUT_US;
    while (!d->cmd_done) {
        while (evt_next(d, &e)) {
            uint32_t type = TRB_GET_TYPE(e.control);
            uint64_t ptr = (uint64_t)e.param_lo | ((uint64_t)e.param_hi << 32);
            if (type == TRB_EVT_CMD_COMPLETION && ptr == d->cmd_wait_dma) {
                d->cmd_cc = (uint8_t)EVT_COMP_CODE(e.status);
                d->cmd_slot = (uint8_t)EVT_SLOT(e.control);
                d->cmd_done = 1;
                break;
            }
            if (type == TRB_EVT_CMD_COMPLETION) continue;    /* stale */
            if (d->ndeferred < sizeof(d->deferred) / sizeof(d->deferred[0]))
                d->deferred[d->ndeferred++] = e;             /* handle after the command */
            else
                hal_fatal("xdev: deferred event queue overflow");
        }
        evt_update_erdp(d);
        if (!d->cmd_done && hal_time_us() > end) {
            hal_log("xdev: command type %u timed out\n", (unsigned)TRB_GET_TYPE(ctrl));
            return -1;
        }
    }
    d->cmd.free++;                 /* command TRB retired */
    if (d->cmd_cc != CC_SUCCESS) {
        hal_log("xdev: command type %u failed: %s\n", (unsigned)TRB_GET_TYPE(ctrl), xdev_cc_name(d->cmd_cc));
        return -(int)d->cmd_cc;
    }
    return 0;
}

/* ===================================================================== */
/* Requests on a ring                                                    */
/* ===================================================================== */
static uint32_t chunk_len(uint64_t dma, uint32_t left) {
    uint32_t room = TRB_MAX_BUF - (uint32_t)(dma & (TRB_MAX_BUF - 1));
    return left < room ? left : room;
}

static uint16_t trbs_needed(uint64_t dma, uint32_t len) {
    uint16_t n = 0;
    if (len == 0) return 1;
    while (len) {
        uint32_t c = chunk_len(dma, len);
        dma += c;
        len -= c;
        n++;
    }
    return n;
}

static int pend_push(xring_t *r, xreq_t *q) {
    if (r->pn == XDEV_PENDING) return -1;
    r->pend[r->pt] = q;
    r->pt = (uint8_t)((r->pt + 1) % XDEV_PENDING);
    r->pn++;
    return 0;
}

static xreq_t *pend_head(xring_t *r) { return r->pn ? r->pend[r->ph] : 0; }

static void pend_pop(xring_t *r) {
    r->ph = (uint8_t)((r->ph + 1) % XDEV_PENDING);
    r->pn--;
}

/* Is TRB 'idx' part of request q?  Returns position (0-based) or -1. */
static int req_pos(const xring_t *r, const xreq_t *q, uint16_t idx) {
    uint16_t i = q->first_idx;
    int k;
    for (k = 0; k < q->ntrbs; k++) {
        if (i == idx) return k;
        i = ring_next(r, i);
    }
    return -1;
}

static void req_finish(xdev_t *d, xring_t *r, xreq_t *q, uint8_t cc, uint32_t actual, int is_in_ep) {
    pend_pop(r);
    r->free = (uint16_t)(r->free + q->ntrbs);
    q->cc = cc;
    q->actual = actual;
    q->busy = 0;
    if (!is_in_ep && q->buf && actual) hal_cache_invalidate(q->buf, actual);   /* device received */
    if (q->cb) q->cb(d, q);
}

/* Fail everything queued on a ring (disconnect / reset / halt recovery). */
static void ring_flush_pending(xdev_t *d, xring_t *r, uint8_t cc) {
    xreq_t *q;
    while ((q = pend_head(r)) != 0) req_finish(d, r, q, cc, 0, 1);
}

/* Enqueue a TD for 'q' on ring 'r' (no doorbell). */
static int ring_queue_td(xring_t *r, xreq_t *q, uint32_t type, uint32_t extra_ctrl, uint16_t mps) {
    uint64_t dma = q->buf ? hal_virt_to_dma(q->buf) : 0;
    uint32_t left = q->len;
    uint16_t n = trbs_needed(dma, q->len), k;
    uint16_t first = 0;
    uint32_t pkts_total = mps ? (q->len + mps - 1) / mps : 0;
    uint32_t sent = 0;

    if (n > r->free || r->pn == XDEV_PENDING) return -1;
    q->ntrbs = n;
    q->busy = 1;
    q->actual = 0;
    q->cc = 0;
    for (k = 0; k < n; k++) {
        uint32_t c = q->len ? chunk_len(dma, left) : 0;
        int last = (k == n - 1);
        uint32_t tdsz;
        uint32_t ctrl = TRB_TYPE(type) | extra_ctrl | TRB_ISP | (last ? TRB_IOC : TRB_CHAIN);
        sent += c;
        tdsz = (last || !mps) ? 0 : (pkts_total - sent / mps);
        {
            uint16_t idx = ring_put(r, dma, TRB_LEN(c) | TRB_TD_SIZE(tdsz) | TRB_INTR(0), ctrl, k == 0);
            if (k == 0) first = idx;
        }
        dma += c;
        left -= c;
    }
    q->first_idx = first;
    pend_push(r, q);
    ring_release(r, first);
    return 0;
}

/* Bytes moved for a TD that ended at position 'pos' with 'residual' left. */
static uint32_t req_actual(const xreq_t *q, int pos, uint32_t residual) {
    uint64_t dma = q->buf ? hal_virt_to_dma(q->buf) : 0;
    uint32_t left = q->len, done = 0;
    int k;
    for (k = 0; k <= pos && left; k++) {
        uint32_t c = chunk_len(dma, left);
        if (k == pos) return done + (c > residual ? c - residual : 0);
        done += c;
        dma += c;
        left -= c;
    }
    return done;
}

/* ===================================================================== */
/* Endpoints                                                             */
/* ===================================================================== */
xep_t *xdev_ep(xdev_t *d, uint8_t dci) {
    unsigned i;
    for (i = 0; i < d->nep; i++) if (d->ep[i].dci == dci) return &d->ep[i];
    return 0;
}

static xring_t *ep_ring(xep_t *e, uint16_t stream) {
    if (e->nstreams == 0) return stream == 0 ? &e->ring : 0;
    if (stream == 0 || stream > e->nstreams) return 0;
    return &e->sring[stream];
}

static void ep_flush_all(xdev_t *d, xep_t *e, uint8_t cc) {
    unsigned s;
    if (e->nstreams == 0) { ring_flush_pending(d, &e->ring, cc); return; }
    for (s = 1; s <= e->nstreams; s++) ring_flush_pending(d, &e->sring[s], cc);
}

static void eps_drop_all(xdev_t *d, uint8_t cc) {
    unsigned i;
    for (i = 0; i < d->nep; i++) ep_flush_all(d, &d->ep[i], cc);
    d->nep = 0;
    g_arena_pos = d->arena_mark;            /* endpoint rings are re-made per config */
}

/* Fill the input endpoint context for e (rings allocated here). */
static void ep_build_ctx(xdev_t *d, xep_t *e) {
    uint32_t *c = in_ctx(d, 1u + e->dci);
    uint32_t dw0 = 0;
    uint64_t deq;

    if (e->nstreams == 0) {
        ring_init(&e->ring, XDEV_EP_TRBS);
        deq = e->ring.dma | EP2_DCS;
    } else {
        /* Primary stream array: 2^(MaxPStreams+1) entries, entry 0 reserved. */
        unsigned entries = 4, mps_n = 1, s;
        while (entries < (unsigned)e->nstreams + 1) { entries <<= 1; mps_n++; }
        e->sctx = (xhci_stream_ctx_t *)dma_alloc(entries * sizeof(xhci_stream_ctx_t), 64);
        e->sctx_dma = hal_virt_to_dma(e->sctx);
        for (s = 1; s <= e->nstreams; s++) {
            ring_init(&e->sring[s], XDEV_EP_TRBS);
            e->sctx[s].deq_lo = (uint32_t)e->sring[s].dma | SCT_PRIMARY_TR | EP2_DCS;
            e->sctx[s].deq_hi = (uint32_t)(e->sring[s].dma >> 32);
        }
        hal_cache_flush(e->sctx, entries * sizeof(xhci_stream_ctx_t));
        dw0 = EP0_MAX_PSTREAMS(mps_n) | EP0_LSA;
        deq = e->sctx_dma;                 /* points at the stream context array */
    }
    c[0] = dw0;
    c[1] = EP1_CERR(3) | EP1_TYPE(e->type) | EP1_MAX_BURST(e->burst) | EP1_MPS(e->mps);
    c[2] = (uint32_t)deq;
    c[3] = (uint32_t)(deq >> 32);
    c[4] = EP4_AVG_TRB_LEN(e->type == EP_TYPE_BULK_IN || e->type == EP_TYPE_BULK_OUT ? 3072 : 1024);
}

/* Walk the configuration descriptor and record its endpoints (alt 0 only). */
static int parse_config(xdev_t *d, const uint8_t *cfg, uint16_t len) {
    uint16_t off = 0;
    uint8_t alt = 0;
    xep_t *last = 0;
    d->nep = 0;
    while (off + 2 <= len) {
        uint8_t bl = cfg[off], bt = cfg[off + 1];
        if (bl < 2 || off + bl > len) return -1;
        if (bt == USB_DT_INTERFACE && bl >= 9) {
            alt = cfg[off + 3];
            last = 0;
        } else if (bt == USB_DT_ENDPOINT && bl >= 7 && alt == 0) {
            uint8_t addr = cfg[off + 2], attr = cfg[off + 3] & USB_EP_XFER_MASK;
            uint16_t mps = (uint16_t)(cfg[off + 4] | (cfg[off + 5] << 8)) & 0x7ff;
            uint8_t in = (addr & 0x80) != 0;
            xep_t *e;
            if (d->nep == XDEV_MAX_EPS) return -1;
            e = &d->ep[d->nep++];
            memset(e, 0, sizeof(*e));
            e->ep_addr = addr;
            e->dci = (uint8_t)DCI(addr & 0x0f, in);
            e->mps = mps;
            e->type = (uint8_t)(attr == USB_EP_XFER_BULK ? (in ? EP_TYPE_BULK_IN : EP_TYPE_BULK_OUT)
                              : attr == USB_EP_XFER_INT ? (in ? EP_TYPE_INTR_IN : EP_TYPE_INTR_OUT)
                              : (in ? EP_TYPE_ISOC_IN : EP_TYPE_ISOC_OUT));
            last = e;
        } else if (bt == USB_DT_SS_EP_COMP && bl >= 6 && last) {
            last->burst = cfg[off + 2];
            if (last->type == EP_TYPE_BULK_IN || last->type == EP_TYPE_BULK_OUT) {
                unsigned want = (cfg[off + 3] & 0x1f) ? (1u << (cfg[off + 3] & 0x1f)) : 0;
                unsigned hw = d->max_psa ? (1u << (d->max_psa + 1)) - 1 : 0;
                if (want > XDEV_MAX_STREAMS) want = XDEV_MAX_STREAMS;
                if (want > hw) want = hw;
                last->nstreams = (uint8_t)want;
            }
            last = 0;
        }
        off = (uint16_t)(off + bl);
    }
    return 0;
}

static int configure_endpoints(xdev_t *d, const uint8_t *cfg, uint16_t len) {
    uint32_t add = 1;          /* A0: slot context */
    uint8_t max_dci = 1;
    unsigned i;
    uint32_t *slot_in, *slot_out;

    eps_drop_all(d, CC_STOPPED);
    if (parse_config(d, cfg, len) != 0) return -1;

    in_ctx_clear(d);
    slot_out = out_ctx(d, 0);
    slot_in = in_ctx(d, 1);
    hal_cache_invalidate(slot_out, d->csz);
    for (i = 0; i < d->nep; i++) {
        ep_build_ctx(d, &d->ep[i]);
        add |= 1u << d->ep[i].dci;
        if (d->ep[i].dci > max_dci) max_dci = d->ep[i].dci;
    }
    memcpy(slot_in, slot_out, 16);
    slot_in[0] = (slot_in[0] & ~(0x1fu << 27)) | SLOT0_ENTRIES(max_dci);
    in_ctx(d, 0)[ICC_ADD] = add;
    hal_cache_flush(d->in_ctx, 33u * d->csz);
    return cmd_run(d, d->in_ctx_dma, 0, TRB_TYPE(TRB_CMD_CONFIG_EP) | TRB_SLOT(d->slot));
}

static int deconfigure_endpoints(xdev_t *d) {
    int r = 0;
    if (d->nep) r = cmd_run(d, 0, 0, TRB_TYPE(TRB_CMD_CONFIG_EP) | TRB_SLOT(d->slot) | TRB_DC);
    eps_drop_all(d, CC_STOPPED);
    return r;
}

/* Reset a halted endpoint and point every ring at its current enqueue. */
static int ep_clear_halt(xdev_t *d, xep_t *e) {
    unsigned s, first = e->nstreams ? 1 : 0, last = e->nstreams;
    if (cmd_run(d, 0, 0, TRB_TYPE(TRB_CMD_RESET_EP) | TRB_SLOT(d->slot) | TRB_EP(e->dci)) != 0)
        return -1;
    ep_flush_all(d, e, CC_STOPPED);
    for (s = first; s <= last; s++) {
        xring_t *r = e->nstreams ? &e->sring[s] : &e->ring;
        uint64_t p = r->dma + (uint64_t)r->enq * TRB_SIZE;
        uint64_t v = p | (r->pcs ? 1 : 0) | (e->nstreams ? SCT_PRIMARY_TR : 0);
        if (cmd_run(d, v, (uint32_t)s << 16, TRB_TYPE(TRB_CMD_SET_DEQ) | TRB_SLOT(d->slot) | TRB_EP(e->dci)) != 0)
            return -1;
    }
    e->halted = 0;
    return 0;
}

/* ===================================================================== */
/* Slot / ep0                                                            */
/* ===================================================================== */
static uint16_t ep0_mps(uint8_t speed) {
    return (speed >= USB_SPEED_SUPER) ? 512 : (speed == USB_SPEED_LOW ? 8 : 64);
}

static int address_device(xdev_t *d, int bsr, uint8_t addr) {
    uint32_t *slot, *ep0;
    in_ctx_clear(d);
    slot = in_ctx(d, 1);
    ep0 = in_ctx(d, 2);
    slot[0] = SLOT0_SPEED(d->speed) | SLOT0_ENTRIES(1);
    slot[1] = SLOT1_ROOT_PORT(d->port);
    slot[3] = SLOT3_ADDR(addr);
    ep0[1] = EP1_CERR(3) | EP1_TYPE(EP_TYPE_CTRL) | EP1_MPS(ep0_mps(d->speed));
    ep0[2] = (uint32_t)(d->ep0.dma + (uint64_t)d->ep0.enq * TRB_SIZE) | (d->ep0.pcs ? EP2_DCS : 0);
    ep0[3] = (uint32_t)(d->ep0.dma >> 32);
    ep0[4] = EP4_AVG_TRB_LEN(8);
    in_ctx(d, 0)[ICC_ADD] = 0x3;          /* A0 slot + A1 ep0 */
    hal_cache_flush(d->in_ctx, 33u * d->csz);
    return cmd_run(d, d->in_ctx_dma, 0,
                   TRB_TYPE(TRB_CMD_ADDRESS_DEV) | TRB_SLOT(d->slot) | (bsr ? TRB_BSR : 0));
}

static void bus_reset_done(xdev_t *d, uint8_t port, uint8_t speed) {
    if (d->nep) eps_drop_all(d, CC_STOPPED);
    ring_flush_pending(d, &d->ep0, CC_STOPPED);
    if (d->slot) {                         /* fresh slot for every bus reset */
        cmd_run(d, 0, 0, TRB_TYPE(TRB_CMD_DISABLE_SLOT) | TRB_SLOT(d->slot));
        d->dcbaa[d->slot] = 0;
        d->slot = 0;
    }
    d->port = port;
    d->speed = speed;
    d->address = 0;
    d->config = 0;
    d->u1_en = d->u2_en = 0;
    if (cmd_run(d, 0, 0, TRB_TYPE(TRB_CMD_ENABLE_SLOT)) != 0) { hal_log("xdev: Enable Slot failed\n"); return; }
    d->slot = d->cmd_slot;
    memset(d->out_ctx, 0, 32u * d->csz);
    hal_cache_flush(d->out_ctx, 32u * d->csz);
    d->dcbaa[d->slot] = d->out_ctx_dma;
    hal_cache_flush(&d->dcbaa[d->slot], 8);
    ring_reset(&d->ep0);
    if (address_device(d, 1, 0) != 0) { hal_log("xdev: Address Device (BSR=1) failed\n"); return; }
    d->state = XS_DEFAULT;
    hal_log("xdev: bus reset done, port %u speed %u slot %u\n", port, speed, d->slot);
    if (d->app->on_reset) d->app->on_reset(d);
}

static void disconnect(xdev_t *d) {
    if (d->nep) eps_drop_all(d, CC_STOPPED);
    ring_flush_pending(d, &d->ep0, CC_STOPPED);
    d->state = XS_DETACHED;
    d->config = 0;
    d->address = 0;
    hal_log("xdev: disconnected\n");
    if (d->app->on_disconnect) d->app->on_disconnect(d);
}

static void handle_port(xdev_t *d, uint8_t port) {
    uintptr_t pr = PORTREG(d, port, XHCI_PORTSC);
    uint32_t sc = hal_rd32(pr);
    hal_wr32(pr, (sc & PORT_RMW_MASK) | (sc & PORT_CHANGE_BITS));   /* ack change bits */

    if (!(sc & PORT_CCS)) {
        if (d->state != XS_DETACHED) disconnect(d);
        return;
    }
    if (d->state == XS_DETACHED) d->state = XS_ATTACHED;
    if ((sc & PORT_PED) && (sc & (PORT_PRC | PORT_WRC | PORT_CSC)))
        bus_reset_done(d, port, (uint8_t)PORT_SPEED(sc));
}

/* ---- ep0 control transfers (device mode) ---- */
static void ep0_status_done(xdev_t *d, xreq_t *q) { (void)d; (void)q; }

static void ep0_data_out_done(xdev_t *d, xreq_t *q) {
    if (q->cc != CC_SUCCESS && q->cc != CC_SHORT_PACKET) return;
    if ((d->setup.bmRequestType & USB_TYPE_MASK) != USB_TYPE_STANDARD && d->app->ctrl_out_done)
        d->app->ctrl_out_done(d, &d->setup, q->buf, (uint16_t)q->actual);
}

static void ep0_queue(xdev_t *d, uint16_t len, int data_in, int stall) {
    uint32_t sid = DEVMODE_SETUPID(d->setup_id);
    xreq_t *st = &d->ep0_status_req;
    if (!stall && len) {
        xreq_t *dq = &d->ep0_data_req;
        memset(dq, 0, sizeof(*dq));
        dq->dci = 1;
        dq->buf = d->ep0_buf;
        dq->len = len;
        dq->cb = data_in ? 0 : ep0_data_out_done;
        if (data_in) hal_cache_flush(d->ep0_buf, len);
        ring_queue_td(&d->ep0, dq, TRB_DATA_STAGE, sid | (data_in ? TRB_DIR_IN : 0), 0);
    }
    memset(st, 0, sizeof(*st));
    st->dci = 1;
    st->cb = ep0_status_done;
    /* Status stage runs opposite to the data stage; IN when there is none. */
    ring_queue_td(&d->ep0, st, TRB_STATUS_STAGE,
                  sid | ((len && data_in && !stall) ? 0 : TRB_DIR_IN) | (stall ? DEVMODE_STATUS_STALL : 0), 0);
    ring_doorbell(d, ep_db_index(d), DB_VALUE(1, 0));
}

static int ep_is_halted(xdev_t *d, xep_t *e) {
    uint32_t *c = out_ctx(d, e->dci);
    hal_cache_invalidate(c, d->csz);
    return e->halted || EP0_STATE(c[0]) == EP_STATE_HALTED;
}

/* Standard requests.  Returns data length for the data stage (>= 0), or -1 to STALL.
 * *in tells the direction of the data stage. */
static int ch9_standard(xdev_t *d, const usb_setup_t *s, int *in) {
    uint8_t recip = s->bmRequestType & USB_RECIP_MASK;
    uint8_t *b = d->ep0_buf;
    *in = (s->bmRequestType & USB_DIR_IN) != 0;

    switch (s->bRequest) {
    case USB_REQ_GET_DESCRIPTOR: {
        uint16_t dlen = 0;
        const uint8_t *p = d->app->get_descriptor(d, (uint8_t)(s->wValue >> 8), (uint8_t)s->wValue, s->wIndex, &dlen);
        uint16_t n;
        if (!p) return -1;
        n = dlen < s->wLength ? dlen : s->wLength;           /* never past the descriptor */
        if (n > XDEV_EP0_BUF) n = XDEV_EP0_BUF;
        memcpy(b, p, n);
        return n;
    }
    case USB_REQ_SET_ADDRESS:
        if (d->state != XS_DEFAULT && d->state != XS_ADDRESS) return -1;
        d->address = (uint8_t)(s->wValue & 0x7f);
        if (address_device(d, 0, d->address) != 0) return -1;
        d->state = d->address ? XS_ADDRESS : XS_DEFAULT;
        return 0;
    case USB_REQ_GET_CONFIGURATION:
        b[0] = d->config;
        return 1;
    case USB_REQ_SET_CONFIGURATION: {
        uint8_t v = (uint8_t)s->wValue;
        uint16_t clen = 0;
        const uint8_t *cfg;
        if (d->state != XS_ADDRESS && d->state != XS_CONFIGURED) return -1;
        if (v == 0) {
            deconfigure_endpoints(d);
            d->config = 0;
            d->state = XS_ADDRESS;
            return 0;
        }
        cfg = d->app->get_descriptor(d, USB_DT_CONFIG, 0, 0, &clen);
        if (!cfg || clen < 9 || cfg[5] != v) return -1;
        clen = (uint16_t)(cfg[2] | (cfg[3] << 8));
        if (configure_endpoints(d, cfg, clen) != 0) return -1;
        d->config = v;
        d->state = XS_CONFIGURED;
        return 0;
    }
    case USB_REQ_GET_STATUS:
        b[0] = b[1] = 0;
        if (recip == USB_RECIP_DEVICE) {
            uint16_t clen = 0;
            const uint8_t *cfg = d->app->get_descriptor(d, USB_DT_CONFIG, 0, 0, &clen);
            if (cfg && clen >= 9 && (cfg[7] & 0x40)) b[0] |= 1;    /* self-powered */
            if (d->u1_en) b[0] |= 1 << 2;
            if (d->u2_en) b[0] |= 1 << 3;
        } else if (recip == USB_RECIP_ENDPOINT) {
            uint8_t a = (uint8_t)s->wIndex;
            if (a & 0x0f) {
                xep_t *e = xdev_ep(d, (uint8_t)DCI(a & 0x0f, a & 0x80));
                if (!e) return -1;
                if (ep_is_halted(d, e)) b[0] = 1;
            }
        }
        return 2;
    case USB_REQ_CLEAR_FEATURE:
    case USB_REQ_SET_FEATURE: {
        int set = s->bRequest == USB_REQ_SET_FEATURE;
        if (recip == USB_RECIP_DEVICE) {
            if (s->wValue == USB_FEAT_U1_ENABLE) d->u1_en = (uint8_t)set;
            else if (s->wValue == USB_FEAT_U2_ENABLE) d->u2_en = (uint8_t)set;
            return 0;   /* LTM / remote wakeup: accepted */
        }
        if (recip == USB_RECIP_INTERFACE) return 0;            /* function suspend */
        if (recip == USB_RECIP_ENDPOINT && s->wValue == USB_FEAT_ENDPOINT_HALT) {
            uint8_t a = (uint8_t)s->wIndex;
            xep_t *e;
            if ((a & 0x0f) == 0) return 0;
            e = xdev_ep(d, (uint8_t)DCI(a & 0x0f, a & 0x80));
            if (!e) return -1;
            if (!set) return ep_clear_halt(d, e) == 0 ? 0 : -1;
#if DEVMODE_TRB_CMD_HALT_EP
            if (cmd_run(d, 0, 0, TRB_TYPE(DEVMODE_TRB_CMD_HALT_EP) | TRB_SLOT(d->slot) | TRB_EP(e->dci)) != 0)
                return -1;
            e->halted = 1;
            return 0;
#else
            return -1;
#endif
        }
        return -1;
    }
    case USB_REQ_GET_INTERFACE:
        b[0] = 0;
        return 1;
    case USB_REQ_SET_INTERFACE:
        return s->wValue == 0 ? 0 : -1;                  /* only alt 0 */
    case USB_REQ_SET_SEL:
        *in = 0;
        return s->wLength > XDEV_EP0_BUF ? -1 : s->wLength;   /* 6 bytes of exit latencies */
    case USB_REQ_SET_ISOCH_DELAY:
        return 0;
    default:
        return -1;
    }
}

static void handle_setup(xdev_t *d, const xhci_trb_t *e) {
    usb_setup_t *s = &d->setup;
    int len, in = 0;
    uint32_t raw[2];
    raw[0] = e->param_lo;
    raw[1] = e->param_hi;
    memcpy(s, raw, 8);
    d->setup_id = (uint8_t)DEVMODE_SETUPID_GET(e->control);
    d->n_setup++;

    /* A new SETUP cancels any control transfer still queued. */
    ring_flush_pending(d, &d->ep0, CC_STOPPED);

    if ((s->bmRequestType & USB_TYPE_MASK) == USB_TYPE_STANDARD) {
        len = ch9_standard(d, s, &in);
    } else if (d->app->ctrl_request) {
        void *data = 0;
        uint16_t n = 0;
        in = (s->bmRequestType & USB_DIR_IN) != 0;
        len = d->app->ctrl_request(d, s, &data, &n) == 0 ? n : -1;
        if (len > XDEV_EP0_BUF || len > s->wLength) len = len > s->wLength ? s->wLength : XDEV_EP0_BUF;
        if (len > 0 && in && data) memcpy(d->ep0_buf, data, (size_t)len);
    } else {
        len = -1;
    }

    if (len < 0) {
        hal_log("xdev: STALL req %02x/%02x wValue %04x\n", s->bmRequestType, s->bRequest, s->wValue);
        ep0_queue(d, 0, 0, 1);
        return;
    }
    ep0_queue(d, (uint16_t)len, in, 0);

    if (s->bRequest == USB_REQ_SET_CONFIGURATION && (s->bmRequestType & USB_TYPE_MASK) == USB_TYPE_STANDARD &&
        d->state == XS_CONFIGURED && d->app->on_configured)
        d->app->on_configured(d, d->config);
}

/* ---- transfer events ---- */
static void handle_xfer(xdev_t *d, const xhci_trb_t *e) {
    uint64_t ptr = (uint64_t)e->param_lo | ((uint64_t)e->param_hi << 32);
    uint8_t dci = (uint8_t)EVT_EP(e->control);
    uint8_t cc = (uint8_t)EVT_COMP_CODE(e->status);
    uint32_t residual = EVT_LEN(e->status);
    xring_t *r = 0;
    xep_t *ep = 0;
    xreq_t *q;
    int pos, is_in;

    d->n_xfer_evt++;
    if (e->control & EVT_ED) { d->n_spurious++; return; }     /* no Event Data TRBs queued */
    if (dci == 1) {
        r = &d->ep0;
        is_in = 1;
    } else {
        unsigned s;
        ep = xdev_ep(d, dci);
        if (!ep) { d->n_spurious++; return; }
        is_in = dci & 1;
        if (ep->nstreams == 0) r = &ep->ring;
        else for (s = 1; s <= ep->nstreams && !r; s++) if (ring_owns(&ep->sring[s], ptr)) r = &ep->sring[s];
    }
    if (!r || !ring_owns(r, ptr) || !(q = pend_head(r))) { d->n_spurious++; return; }
    pos = req_pos(r, q, (uint16_t)((ptr - r->dma) / TRB_SIZE));
    if (pos < 0) { d->n_spurious++; return; }      /* e.g. IOC event after a short packet */
    if (cc == CC_SUCCESS && pos != q->ntrbs - 1) return;      /* mid-TD success: wait for IOC */

    if (cc == CC_STALL && ep) ep->halted = 1;
    /* ep0: always invalidate (covers OUT data stages; harmless for IN). */
    req_finish(d, r, q, cc, req_actual(q, pos, residual), dci == 1 ? 0 : is_in);
}

static void dispatch(xdev_t *d, const xhci_trb_t *e) {
    uint32_t type = TRB_GET_TYPE(e->control);
    switch (type) {
    case TRB_EVT_PORT_STATUS:    handle_port(d, (uint8_t)EVT_PORT_ID(e->param_lo)); break;
    case TRB_EVT_TRANSFER:       handle_xfer(d, e); break;
    case DEVMODE_TRB_SETUP_EVENT: handle_setup(d, e); break;
    case TRB_EVT_CMD_COMPLETION: break;                      /* stale */
    case TRB_EVT_HOST_CTRL:
        hal_log("xdev: host controller event cc %s\n", xdev_cc_name((uint8_t)EVT_COMP_CODE(e->status)));
        break;
    default:
        d->n_spurious++;
        break;
    }
}

/* ===================================================================== */
/* Public API                                                            */
/* ===================================================================== */
void xdev_poll(xdev_t *d) {
    xhci_trb_t e;
    int any = 0;
    for (;;) {
        /* Events parked while a command was waiting are older than anything
         * still on the ring, so they always go first. */
        if (d->ndeferred) {
            e = d->deferred[0];
            memmove(&d->deferred[0], &d->deferred[1], (size_t)(d->ndeferred - 1) * sizeof(e));
            d->ndeferred--;
            dispatch(d, &e);
            continue;
        }
        if (!evt_next(d, &e)) break;
        dispatch(d, &e);
        any = 1;
        if ((d->n_events & 15) == 0) evt_update_erdp(d);   /* keep room on long bursts */
    }
    if (any) evt_update_erdp(d);
    evt_ack_irq(d);
    if (hal_rd32(OPR(d, XHCI_USBSTS)) & (STS_HSE | STS_HCE))
        hal_fatal("xdev: controller error (USBSTS HSE/HCE)");
}

int xdev_queue(xdev_t *d, xreq_t *q) {
    xep_t *e;
    xring_t *r;
    if (d->state != XS_CONFIGURED) return -1;
    e = xdev_ep(d, q->dci);
    if (!e || e->halted || q->busy) return -2;
    r = ep_ring(e, q->stream);
    if (!r) return -3;                                   /* bad stream for this endpoint */
    if (q->buf && q->len) hal_cache_flush(q->buf, q->len);   /* clean before DMA either way */
    if (ring_queue_td(r, q, TRB_NORMAL, 0, e->mps) != 0) return -4;   /* ring / pending full */
    ring_doorbell(d, ep_db_index(d), DB_VALUE(q->dci, q->stream));
    return 0;
}

int xdev_stop(xdev_t *d) {
    hal_wr32(OPR(d, XHCI_USBCMD), hal_rd32(OPR(d, XHCI_USBCMD)) & ~CMD_RUN);
    return wait_bits(OPR(d, XHCI_USBSTS), STS_HCH, STS_HCH, 100000);
}

int xdev_init(xdev_t *d, const xdev_app_t *app) {
    uintptr_t base = hal_usb_base();
    uint32_t max_slots, spb, i, pagesize;
    memset(d, 0, sizeof(*d));
    d->app = app;
    g_arena_pos = 0;

    /* ---- register map ---- */
    d->cap = base;
    d->op = base + (hal_rd32(base + XHCI_CAPLENGTH) & 0xff);
    d->rt = base + (hal_rd32(base + XHCI_RTSOFF) & ~0x1fu);
    d->db = base + (hal_rd32(base + XHCI_DBOFF) & ~0x3u);
    d->hcs1 = hal_rd32(base + XHCI_HCSPARAMS1);
    d->hcs2 = hal_rd32(base + XHCI_HCSPARAMS2);
    d->hcc1 = hal_rd32(base + XHCI_HCCPARAMS1);
    d->csz = (d->hcc1 & HCC1_CSZ) ? 64 : 32;
    d->max_psa = (uint8_t)HCC1_MAX_PSA(d->hcc1);
    max_slots = HCS1_MAX_SLOTS(d->hcs1);
    if (max_slots == 0) max_slots = 1;
    if (XDEV_EVT_SEGS > HCS2_ERST_MAX(d->hcs2)) { hal_fatal("xdev: XDEV_EVT_SEGS > ERST Max"); return -1; }

    /* ---- halt + reset ---- */
    hal_wr32(OPR(d, XHCI_USBCMD), hal_rd32(OPR(d, XHCI_USBCMD)) & ~CMD_RUN);
    if (wait_bits(OPR(d, XHCI_USBSTS), STS_HCH, STS_HCH, 100000)) { hal_log("xdev: halt timeout\n"); return -1; }
    hal_wr32(OPR(d, XHCI_USBCMD), CMD_HCRST);
    if (wait_bits(OPR(d, XHCI_USBCMD), CMD_HCRST, 0, 1000000) ||
        wait_bits(OPR(d, XHCI_USBSTS), STS_CNR, 0, 1000000)) { hal_log("xdev: reset timeout\n"); return -1; }

    /* ---- DCBAA + scratchpad ---- */
    d->dcbaa = (uint64_t *)dma_alloc((max_slots + 1) * 8, 64);
    d->dcbaa_dma = hal_virt_to_dma(d->dcbaa);
    spb = HCS2_SPB_MAX(d->hcs2);
    pagesize = 4096;
    {
        uint32_t ps = hal_rd32(OPR(d, XHCI_PAGESIZE)) & 0xffff;
        for (i = 0; i < 16; i++) if (ps & (1u << i)) { pagesize = 4096u << i; break; }
    }
    if (spb) {
        uint64_t *arr = (uint64_t *)dma_alloc(spb * 8, 64);
        for (i = 0; i < spb; i++) arr[i] = hal_virt_to_dma(dma_alloc(pagesize, pagesize));
        hal_cache_flush(arr, spb * 8);
        d->dcbaa[0] = hal_virt_to_dma(arr);
    }
    hal_cache_flush(d->dcbaa, (max_slots + 1) * 8);

    /* ---- device (output) and input contexts ---- */
    d->out_ctx = (uint8_t *)dma_alloc(32u * d->csz, 64);
    d->out_ctx_dma = hal_virt_to_dma(d->out_ctx);
    d->in_ctx = (uint8_t *)dma_alloc(33u * d->csz, 64);
    d->in_ctx_dma = hal_virt_to_dma(d->in_ctx);

    /* ---- command ring ---- */
    ring_init(&d->cmd, XDEV_CMD_TRBS);

    /* ---- event ring segments + ERST ---- */
    d->erst = (xhci_erst_entry_t *)dma_alloc(XDEV_EVT_SEGS * sizeof(xhci_erst_entry_t), 64);
    d->erst_dma = hal_virt_to_dma(d->erst);
    for (i = 0; i < XDEV_EVT_SEGS; i++) {
        d->evt_seg[i] = (xhci_trb_t *)dma_alloc(XDEV_EVT_SEG_TRBS * TRB_SIZE, 64);
        d->evt_seg_dma[i] = hal_virt_to_dma(d->evt_seg[i]);
        d->erst[i].seg_base_lo = (uint32_t)d->evt_seg_dma[i];
        d->erst[i].seg_base_hi = (uint32_t)(d->evt_seg_dma[i] >> 32);
        d->erst[i].seg_size = XDEV_EVT_SEG_TRBS;
    }
    hal_cache_flush(d->erst, XDEV_EVT_SEGS * sizeof(xhci_erst_entry_t));
    d->ccs = 1;
    d->evt_idx = 0;
    d->evt_seg_cur = 0;

    /* ---- ep0 ring + buffer ---- */
    ring_init(&d->ep0, XDEV_EP0_TRBS);
    d->ep0_buf = (uint8_t *)dma_alloc(XDEV_EP0_BUF, 64);
    d->ep0_buf_dma = hal_virt_to_dma(d->ep0_buf);
    d->arena_mark = g_arena_pos;

    /* ---- program the controller [4.2] ---- */
    hal_wr32(OPR(d, XHCI_CONFIG), 1);                                /* MaxSlotsEn */
    hal_wr64(OPR(d, XHCI_DCBAAP), d->dcbaa_dma);
    hal_wr64(OPR(d, XHCI_CRCR), d->cmd.dma | CRCR_RCS);
    hal_wr32(IR0(d, XHCI_ERSTSZ), XDEV_EVT_SEGS);
    hal_wr64(IR0(d, XHCI_ERDP), d->evt_seg_dma[0]);
    hal_wr64(IR0(d, XHCI_ERSTBA), d->erst_dma);                      /* last: enables the ring */
    hal_wr32(IR0(d, XHCI_IMOD), 0);
    hal_wr32(IR0(d, XHCI_IMAN), IMAN_IE | IMAN_IP);
    hal_wr32(OPR(d, XHCI_USBCMD), CMD_RUN | CMD_INTE | CMD_HSEE | DEVMODE_USBCMD_EXTRA);
    if (wait_bits(OPR(d, XHCI_USBSTS), STS_HCH, 0, 100000)) { hal_log("xdev: run timeout\n"); return -1; }

    d->state = XS_DETACHED;
    hal_log("xdev: running, %u ports, ctx %u B, MaxPSA %u, ERST %u x %u\n",
            HCS1_MAX_PORTS(d->hcs1), d->csz, d->max_psa, XDEV_EVT_SEGS, XDEV_EVT_SEG_TRBS);

    /* A link already up before RUN produces no event: look once. */
    for (i = 1; i <= HCS1_MAX_PORTS(d->hcs1); i++)
        if (hal_rd32(PORTREG(d, i, XHCI_PORTSC)) & PORT_CCS) handle_port(d, (uint8_t)i);
    return 0;
}

const char *xdev_cc_name(uint8_t cc) {
    switch (cc) {
    case CC_SUCCESS: return "SUCCESS";
    case CC_DATA_BUFFER: return "DATA_BUFFER";
    case CC_BABBLE: return "BABBLE";
    case CC_USB_TRANSACTION: return "USB_TRANSACTION";
    case CC_TRB_ERROR: return "TRB_ERROR";
    case CC_STALL: return "STALL";
    case CC_RESOURCE: return "RESOURCE";
    case CC_NO_SLOTS: return "NO_SLOTS";
    case CC_INVALID_STREAM_TYPE: return "INVALID_STREAM_TYPE";
    case CC_SLOT_NOT_ENABLED: return "SLOT_NOT_ENABLED";
    case CC_EP_NOT_ENABLED: return "EP_NOT_ENABLED";
    case CC_SHORT_PACKET: return "SHORT_PACKET";
    case CC_PARAMETER: return "PARAMETER";
    case CC_CONTEXT_STATE: return "CONTEXT_STATE";
    case CC_EVENT_RING_FULL: return "EVENT_RING_FULL";
    case CC_STOPPED: return "STOPPED";
    case CC_INVALID_STREAM_ID: return "INVALID_STREAM_ID";
    default: return "CC_?";
    }
}
