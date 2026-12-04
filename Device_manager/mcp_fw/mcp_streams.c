/* mcp_streams.c - changes to mcp.c for zero-stream and multi-stream data on ep2.
 *
 * This replaces trfr_event_handler() in mcp.c and adds the descriptor and
 * endpoint-setup pieces.  It is written against the mcp.c code shared earlier
 * (ctrl_ep_event_handler / trfr_event_handler / enqueue_cmd / trfr_bytes).
 *
 * Every "ARA-API:" comment marks a call into ara_usbfw_apis.c/.h that I have
 * NOT seen.  Check the name and signature against the real header before
 * building - those are the only guessed parts.
 */
#include "ara_stream_cfg.h"
/* #include "ara_usbfw_apis.h"   AraUsbCfgInfo, TrfrEventTrb, NrmlTrb, UsbCmd,
                                 trfr_bytes, enqueue_cmd, c_flush */

/* ------------------------------------------------------------------------ */
/* 1. SuperSpeed Endpoint Companion descriptors for ep2 IN / ep2 OUT.        */
/*    Only bmAttributes changes: bits[4:0] = MaxStreams (log2).               */
/*    Patch the two companion entries that follow ep2 in the 70-byte         */
/*    SS config descriptor (wTotalLength does not change).                    */
/* ------------------------------------------------------------------------ */
#define SS_EP_COMP_DESC(max_burst, max_streams_log2)                         \
    0x06,                    /* bLength                                  */  \
    0x30,                    /* bDescriptorType = SS_ENDPOINT_COMPANION  */  \
    (max_burst),             /* bMaxBurst (0..15)                        */  \
    ((max_streams_log2) & 0x1f), /* bmAttributes: MaxStreams for bulk    */  \
    0x00, 0x00               /* wBytesPerInterval (0 for bulk)           */

/* In the SS config descriptor table, for ep2 IN and ep2 OUT, use:
 *     SS_EP_COMP_DESC(15, ARA_DATA_MAXSTREAMS_LOG2),
 * ep1 (cmd) companions stay at MaxStreams = 0: the cmd pipe never uses streams.
 */

/* ------------------------------------------------------------------------ */
/* 2. Endpoint setup for ep2 when streams are enabled.                       */
/*    Call from the SET_CONFIGURATION path, where ep2 rings are set up today. */
/* ------------------------------------------------------------------------ */
#if ARA_DATA_STREAMS > 0
/* Stream Context Array: entry 0 is reserved, entries 1..N point at one
 * transfer ring each.  Each ring is set up exactly like today's ep2 ring
 * (Link TRB in the last slot, toggle_cyc = 1, cycle state = 1). */
static int32_t setup_data_ep_streams(AraUsbCfgInfo *cfg_info, int32_t pei)
{
    int32_t s;
    for (s = 1; s <= ARA_DATA_STREAMS; s++) {
        /* ARA-API: allocate + init a transfer ring for (pei, stream s),
         * same routine that builds the non-stream ep2 ring today, e.g.
         *   init_trfr_ring(cfg_info, pei, s);                              */
    }
    /* ARA-API: program the endpoint context for 'pei':
     *   MaxPStreams: the array must hold IDs 0..N.  With the xHCI encoding
     *   (2^(MaxPStreams+1) entries), MaxPStreams = ARA_DATA_MAXSTREAMS_LOG2
     *   gives 8 entries for N = 4.  Check the Ara controller spec's encoding.
     *   LSA = 1 (linear stream array)
     *   TR Dequeue Pointer = stream context array base (SCT field = primary)
     * e.g. config_ep_streams(cfg_info, pei, ARA_DATA_MAXSTREAMS_LOG2);      */
    (void)cfg_info; (void)pei;
    return 0;
}
#endif

int32_t setup_data_eps(AraUsbCfgInfo *cfg_info)
{
#if ARA_DATA_STREAMS > 0
    setup_data_ep_streams(cfg_info, ARA_PEI_DATA_OUT);
    setup_data_ep_streams(cfg_info, ARA_PEI_DATA_IN);
#else
    (void)cfg_info;   /* zero-stream: keep today's single ring per data ep */
#endif
    return 0;
}

/* ------------------------------------------------------------------------ */
/* 3. Command handler (replaces trfr_event_handler in mcp.c).                */
/* ------------------------------------------------------------------------ */
int32_t trfr_event_handler(void *uinfo, void *event_dqptr)   /* handler for cmd EP (ep1 OUT) */
{
    AraUsbCfgInfo *cfg_info = (AraUsbCfgInfo *)uinfo;
    TrfrEventTrb *trfr_evnt_trb = (TrfrEventTrb *)event_dqptr;
    NrmlTrb *nrml_trb;
    UsbCmd *cmd;
    uint64_t trb_addr, buf_addr;
    uint64_t xfer_addr;
    uint32_t xfer_len;
    int32_t dir, strm_id, data_pei;

    trb_addr = trfr_evnt_trb->tr_dq_ptr_lo;
    trb_addr |= ((uint64_t)(trfr_evnt_trb->tr_dq_ptr_hi) << 32);
    nrml_trb = (NrmlTrb *)trb_addr;
    buf_addr = nrml_trb->data_buf_ptr_lo;
    buf_addr |= ((uint64_t)(nrml_trb->data_buf_ptr_hi) << 32);
    c_flush((void *)buf_addr, 64);
    cmd = (UsbCmd *)buf_addr;

    /* Copy every field out BEFORE enqueue_cmd() re-arms the cmd ring: the
     * same buffer can be handed back to the controller for the next cmd. */
    dir       = cmd->dir;
    xfer_addr = cmd->addr;
    xfer_len  = cmd->size + ((uint32_t)ARA_CMD_SIZE_HI(cmd->rsvd) << 16);
    strm_id   = ARA_CMD_STRM(cmd->rsvd);

#if ARA_DATA_STREAMS == 0
    /* Zero-stream build: the host must send stream 0.  Anything else means
     * host and firmware are built for different modes. */
    if (strm_id != 0) {
        cfg_info->trfr_flag = 0;
        enqueue_cmd(cfg_info, event_dqptr);
        return -1;
    }
#else
    /* Stream build: valid IDs are 1..N (stream 0 is reserved once streams
     * are on for the endpoint). */
    if (strm_id < 1 || strm_id > ARA_DATA_STREAMS) {
        cfg_info->trfr_flag = 0;
        enqueue_cmd(cfg_info, event_dqptr);
        return -1;
    }
#endif

    cfg_info->trfr_flag = 1;
    data_pei = dir ? ARA_PEI_DATA_OUT : ARA_PEI_DATA_IN;     /* dir=1 host->device */
    trfr_bytes(cfg_info, (void *)xfer_addr, xfer_len, data_pei, strm_id);

    /* Re-arm right away so the host can queue commands for the other
     * streams while this one is still moving data. */
    enqueue_cmd(cfg_info, event_dqptr);
    return 0;
}

/* ctrl_ep_event_handler: unchanged.  Make sure the SET_CONFIGURATION path
 * calls setup_data_eps(cfg_info) before is_configured / the first notify. */
