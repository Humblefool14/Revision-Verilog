/* xhci_hw.h - xHCI 1.2 register map, TRB formats and data structures.
 *
 * Generic xHCI parts follow the xHCI 1.2 spec (sections in brackets).
 * Device-mode parts (Setup Event, setup ID, ep0 stall, doorbell slot) are NOT
 * in the xHCI spec; they follow the xHCI-style USB device controllers
 * (Cadence USBSSP / CDNSP class).  They are all in the "DEVICE MODE" block at
 * the end, so they can be matched to the Ara controller databook in one place.
 */
#ifndef XHCI_HW_H
#define XHCI_HW_H

#include <stdint.h>

/* ===================================================================== */
/* Capability registers [5.3]                                            */
/* ===================================================================== */
#define XHCI_CAPLENGTH        0x00   /* u8 CAPLENGTH, u16 HCIVERSION at 0x02 */
#define XHCI_HCSPARAMS1       0x04
#define XHCI_HCSPARAMS2       0x08
#define XHCI_HCSPARAMS3       0x0C
#define XHCI_HCCPARAMS1       0x10
#define XHCI_DBOFF            0x14
#define XHCI_RTSOFF           0x18
#define XHCI_HCCPARAMS2       0x1C

#define HCS1_MAX_SLOTS(p)     ((p) & 0xff)
#define HCS1_MAX_INTRS(p)     (((p) >> 8) & 0x7ff)
#define HCS1_MAX_PORTS(p)     (((p) >> 24) & 0xff)
#define HCS2_ERST_MAX(p)      (1u << (((p) >> 4) & 0xf))
#define HCS2_SPB_MAX(p)       ((((p) >> 21) & 0x1f) << 5 | (((p) >> 27) & 0x1f))
#define HCC1_AC64             (1u << 0)
#define HCC1_CSZ              (1u << 2)     /* 64-byte contexts */
#define HCC1_MAX_PSA(p)       (((p) >> 12) & 0xf)   /* max primary stream array = 2^(n+1) */

/* ===================================================================== */
/* Operational registers [5.4] (base + CAPLENGTH)                        */
/* ===================================================================== */
#define XHCI_USBCMD           0x00
#define XHCI_USBSTS           0x04
#define XHCI_PAGESIZE         0x08
#define XHCI_DNCTRL           0x14
#define XHCI_CRCR             0x18   /* 64-bit */
#define XHCI_DCBAAP           0x30   /* 64-bit */
#define XHCI_CONFIG           0x38
#define XHCI_PORT_BASE        0x400
#define XHCI_PORT_STRIDE      0x10
#define XHCI_PORTSC           0x0
#define XHCI_PORTPMSC         0x4
#define XHCI_PORTLI           0x8

#define CMD_RUN               (1u << 0)
#define CMD_HCRST             (1u << 1)
#define CMD_INTE              (1u << 2)
#define CMD_HSEE              (1u << 3)
#define CMD_EWE               (1u << 10)

#define STS_HCH               (1u << 0)
#define STS_HSE               (1u << 2)
#define STS_EINT              (1u << 3)
#define STS_PCD               (1u << 4)
#define STS_CNR               (1u << 11)
#define STS_HCE               (1u << 12)

#define CRCR_RCS              (1ull << 0)
#define CRCR_CS               (1ull << 1)
#define CRCR_CA               (1ull << 2)
#define CRCR_CRR              (1ull << 3)

/* PORTSC [5.4.8] */
#define PORT_CCS              (1u << 0)
#define PORT_PED              (1u << 1)
#define PORT_OCA              (1u << 3)
#define PORT_PR               (1u << 4)
#define PORT_PLS_SHIFT        5
#define PORT_PLS_MASK         (0xfu << PORT_PLS_SHIFT)
#define PORT_PP               (1u << 9)
#define PORT_SPEED(p)         (((p) >> 10) & 0xf)
#define PORT_LWS              (1u << 16)
#define PORT_CSC              (1u << 17)
#define PORT_PEC              (1u << 18)
#define PORT_WRC              (1u << 19)
#define PORT_OCC              (1u << 20)
#define PORT_PRC              (1u << 21)
#define PORT_PLC              (1u << 22)
#define PORT_CEC              (1u << 23)
#define PORT_WPR              (1u << 31)
#define PORT_CHANGE_BITS      (PORT_CSC | PORT_PEC | PORT_WRC | PORT_OCC | PORT_PRC | PORT_PLC | PORT_CEC)
/* RW1C/RW1S bits that must be written as 0 to preserve them on a RMW. */
#define PORT_RMW_MASK         (~(PORT_PED | PORT_PR | PORT_CHANGE_BITS | PORT_WPR | PORT_LWS))

#define PLS_U0                0
#define PLS_U3                3
#define PLS_DISABLED          4
#define PLS_RXDETECT          5
#define PLS_POLLING           7

#define USB_SPEED_FULL        1
#define USB_SPEED_LOW         2
#define USB_SPEED_HIGH        3
#define USB_SPEED_SUPER       4
#define USB_SPEED_SUPER_PLUS  5

/* ===================================================================== */
/* Runtime registers [5.5] (base + RTSOFF)                               */
/* ===================================================================== */
#define XHCI_MFINDEX          0x00
#define XHCI_IR(n)            (0x20 + 0x20 * (n))
#define XHCI_IMAN             0x00
#define XHCI_IMOD             0x04
#define XHCI_ERSTSZ           0x08
#define XHCI_ERSTBA           0x10   /* 64-bit */
#define XHCI_ERDP             0x18   /* 64-bit */

#define IMAN_IP               (1u << 0)
#define IMAN_IE               (1u << 1)
#define ERDP_DESI_MASK        0x7ull
#define ERDP_EHB              (1ull << 3)

/* Doorbell [5.6]: DB[0] = command ring, DB[slot] = target DCI | stream<<16 */
#define DB_VALUE(dci, stream) ((uint32_t)(dci) | ((uint32_t)(stream) << 16))

/* ===================================================================== */
/* TRB [6.4]                                                             */
/* ===================================================================== */
typedef struct {
    uint32_t param_lo;
    uint32_t param_hi;
    uint32_t status;
    uint32_t control;
} xhci_trb_t;

#define TRB_SIZE              16
#define TRB_CYCLE             (1u << 0)
#define TRB_ENT               (1u << 1)    /* Normal: evaluate next TRB */
#define TRB_LINK_TC           (1u << 1)    /* Link: toggle cycle        */
#define TRB_ISP               (1u << 2)
#define TRB_NS                (1u << 3)
#define TRB_CHAIN             (1u << 4)
#define TRB_IOC               (1u << 5)
#define TRB_IDT               (1u << 6)
#define TRB_BEI               (1u << 9)
#define TRB_DIR_IN            (1u << 16)   /* Data/Status stage direction */
#define TRB_TYPE_SHIFT        10
#define TRB_TYPE(t)           ((uint32_t)(t) << TRB_TYPE_SHIFT)
#define TRB_GET_TYPE(c)       (((c) >> TRB_TYPE_SHIFT) & 0x3f)

/* Normal/Data TRB status */
#define TRB_LEN(n)            ((uint32_t)(n) & 0x1ffff)
#define TRB_TD_SIZE(n)        (((uint32_t)((n) > 31 ? 31 : (n))) << 17)
#define TRB_INTR(n)           ((uint32_t)(n) << 22)
#define TRB_MAX_BUF           (64u * 1024u)    /* buffer must not cross 64 KB */

/* Command TRB control fields */
#define TRB_SLOT(s)           ((uint32_t)(s) << 24)
#define TRB_EP(dci)           ((uint32_t)(dci) << 16)
#define TRB_BSR               (1u << 9)    /* Address Device: block SET_ADDRESS */
#define TRB_DC                (1u << 9)    /* Configure EP: deconfigure         */
#define TRB_TSP               (1u << 9)    /* Reset EP: transfer state preserve */
#define TRB_SP                (1u << 23)   /* Stop EP: suspend                  */

/* Event TRB fields */
#define EVT_COMP_CODE(s)      (((s) >> 24) & 0xff)
#define EVT_LEN(s)            ((s) & 0xffffff)    /* residual for transfer events */
#define EVT_SLOT(c)           (((c) >> 24) & 0xff)
#define EVT_EP(c)             (((c) >> 16) & 0x1f)
#define EVT_ED                (1u << 2)
#define EVT_PORT_ID(lo)       (((lo) >> 24) & 0xff)

enum {
    TRB_NORMAL = 1, TRB_SETUP_STAGE = 2, TRB_DATA_STAGE = 3, TRB_STATUS_STAGE = 4,
    TRB_ISOCH = 5, TRB_LINK = 6, TRB_EVENT_DATA = 7, TRB_NOOP = 8,
    TRB_CMD_ENABLE_SLOT = 9, TRB_CMD_DISABLE_SLOT = 10, TRB_CMD_ADDRESS_DEV = 11,
    TRB_CMD_CONFIG_EP = 12, TRB_CMD_EVAL_CTX = 13, TRB_CMD_RESET_EP = 14,
    TRB_CMD_STOP_EP = 15, TRB_CMD_SET_DEQ = 16, TRB_CMD_RESET_DEV = 17,
    TRB_CMD_NOOP = 23,
    TRB_EVT_TRANSFER = 32, TRB_EVT_CMD_COMPLETION = 33, TRB_EVT_PORT_STATUS = 34,
    TRB_EVT_BW_REQUEST = 35, TRB_EVT_DOORBELL = 36, TRB_EVT_HOST_CTRL = 37,
    TRB_EVT_DEV_NOTIFY = 38, TRB_EVT_MFINDEX_WRAP = 39,
};

/* Completion codes [6.4.5] */
enum {
    CC_INVALID = 0, CC_SUCCESS = 1, CC_DATA_BUFFER = 2, CC_BABBLE = 3, CC_USB_TRANSACTION = 4,
    CC_TRB_ERROR = 5, CC_STALL = 6, CC_RESOURCE = 7, CC_BANDWIDTH = 8, CC_NO_SLOTS = 9,
    CC_INVALID_STREAM_TYPE = 10, CC_SLOT_NOT_ENABLED = 11, CC_EP_NOT_ENABLED = 12,
    CC_SHORT_PACKET = 13, CC_RING_UNDERRUN = 14, CC_RING_OVERRUN = 15, CC_PARAMETER = 17,
    CC_CONTEXT_STATE = 19, CC_EVENT_RING_FULL = 21, CC_STOPPED = 26, CC_STOPPED_LEN_INVALID = 27,
    CC_STOPPED_SHORT = 28, CC_INVALID_STREAM_ID = 34,
};

/* ===================================================================== */
/* Event Ring Segment Table entry [6.5]                                  */
/* ===================================================================== */
typedef struct {
    uint32_t seg_base_lo;   /* 64-byte aligned */
    uint32_t seg_base_hi;
    uint32_t seg_size;      /* [15:0] TRBs in segment (16..4096) */
    uint32_t rsvd;
} xhci_erst_entry_t;

/* ===================================================================== */
/* Contexts [6.2] - 32-byte layout; 64-byte (CSZ=1) pads each to 64 B     */
/* ===================================================================== */
typedef struct {
    uint32_t dw[8];
} xhci_ctx32_t;

/* Slot context */
#define SLOT0_SPEED(s)        ((uint32_t)(s) << 20)
#define SLOT0_ENTRIES(n)      ((uint32_t)(n) << 27)
#define SLOT1_ROOT_PORT(p)    ((uint32_t)(p) << 16)
#define SLOT3_ADDR(a)         ((uint32_t)(a) & 0xff)
#define SLOT3_STATE(dw)       (((dw) >> 27) & 0x1f)

/* Endpoint context */
#define EP0_STATE(dw)         ((dw) & 0x7)
#define EP0_MAX_PSTREAMS(n)   ((uint32_t)(n) << 10)
#define EP0_LSA               (1u << 15)
#define EP0_INTERVAL(n)       ((uint32_t)(n) << 16)
#define EP1_CERR(n)           ((uint32_t)(n) << 1)
#define EP1_TYPE(t)           ((uint32_t)(t) << 3)
#define EP1_MAX_BURST(n)      ((uint32_t)(n) << 8)
#define EP1_MPS(n)            ((uint32_t)(n) << 16)
#define EP2_DCS               (1u << 0)
#define EP4_AVG_TRB_LEN(n)    ((uint32_t)(n) & 0xffff)

enum { EP_TYPE_ISOC_OUT = 1, EP_TYPE_BULK_OUT = 2, EP_TYPE_INTR_OUT = 3, EP_TYPE_CTRL = 4,
       EP_TYPE_ISOC_IN = 5, EP_TYPE_BULK_IN = 6, EP_TYPE_INTR_IN = 7 };
enum { EP_STATE_DISABLED = 0, EP_STATE_RUNNING = 1, EP_STATE_HALTED = 2,
       EP_STATE_STOPPED = 3, EP_STATE_ERROR = 4 };

/* Stream context [6.2.4.1] - 16 bytes */
typedef struct {
    uint32_t deq_lo;        /* [0] DCS, [3:1] SCT, [31:4] dequeue ptr */
    uint32_t deq_hi;
    uint32_t sdcs;          /* stopped EDTLA (controller owned) */
    uint32_t rsvd;
} xhci_stream_ctx_t;
#define SCT_PRIMARY_TR        (1u << 1)    /* SCT = 1: primary TRB ring */

/* Input control context: dw0 drop flags, dw1 add flags */
#define ICC_DROP              0
#define ICC_ADD               1

/* Device Context Index: 1 = ep0, 2*n = epN OUT, 2*n+1 = epN IN */
#define DCI(ep_num, is_in)    ((ep_num) == 0 ? 1 : (2 * (ep_num) + ((is_in) ? 1 : 0)))
#define MAX_DCI               31

/* ===================================================================== */
/* DEVICE MODE (not in the xHCI spec)                                    */
/* Matches xHCI-style device controllers such as Cadence USBSSP/CDNSP.   */
/* Check every value below against the Ara controller databook.          */
/* ===================================================================== */
#ifndef DEVMODE_TRB_SETUP_EVENT
#define DEVMODE_TRB_SETUP_EVENT   40   /* event: param = 8-byte SETUP packet */
#endif
#ifndef DEVMODE_SETUPID
/* Setup ID carried in the Setup Event control dword; echoed in ep0 Data and
 * Status stage TRBs so the controller can drop stale control transfers. */
#define DEVMODE_SETUPID_GET(c)    (((c) >> 8) & 0x3)
#define DEVMODE_SETUPID(id)       ((uint32_t)((id) & 0x3) << 8)
#endif
#ifndef DEVMODE_STATUS_STALL
#define DEVMODE_STATUS_STALL      (1u << 6)   /* in a Status Stage TRB: STALL instead of ACK */
#endif
#ifndef DEVMODE_EP_DB_INDEX
#define DEVMODE_EP_DB_INDEX       0           /* 0: endpoint doorbell = DB[slot id] (xHCI); else fixed index */
#endif
#ifndef DEVMODE_TRB_CMD_HALT_EP
#define DEVMODE_TRB_CMD_HALT_EP   54          /* device-mode "Halt Endpoint" command (SET_FEATURE(HALT)); 0 = unsupported */
#endif
/* Address Device (BSR=0) after SET_ADDRESS: the address the host chose is
 * passed in the input slot context, dword 3 [7:0] (SLOT3_ADDR). */
#ifndef DEVMODE_USBCMD_EXTRA
#define DEVMODE_USBCMD_EXTRA      0           /* e.g. a device-enable bit, if the core has one */
#endif

#endif /* XHCI_HW_H */
