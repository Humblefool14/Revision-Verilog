/* usb_desc.c - descriptors for the Ara MCP USB function.
 *
 * One vendor-specific interface, four bulk endpoints:
 *   ep1 OUT 0x01  UsbCmd from host          (DCI 2)
 *   ep1 IN  0x81  12-byte notify to host    (DCI 3)
 *   ep2 OUT 0x02  data host -> device       (DCI 4)   streams: ARA_DATA_STREAMS
 *   ep2 IN  0x82  data device -> host       (DCI 5)   streams: ARA_DATA_STREAMS
 * SuperSpeed config = 70 bytes, High-Speed config = 46 bytes.
 */
#include <stddef.h>

#include "ara_stream_cfg.h"
#include "usb_desc.h"
#include "usb_ch9.h"
#include "xhci_hw.h"

#ifndef ARA_USB_VID
#define ARA_USB_VID   0x1FC9      /* NXP */
#endif
#ifndef ARA_USB_PID
#define ARA_USB_PID   0xA260      /* placeholder: set the product's assigned PID */
#endif
#ifndef ARA_USB_BCD
#define ARA_USB_BCD   0x0100
#endif

#define LO(x) ((uint8_t)((x) & 0xff))
#define HI(x) ((uint8_t)(((x) >> 8) & 0xff))

static const uint8_t dev_desc_ss[18] = {
    18, USB_DT_DEVICE, LO(0x0320), HI(0x0320),   /* bcdUSB 3.2 */
    0x00, 0x00, 0x00, 9,                          /* class/sub/proto, bMaxPacketSize0 = 2^9 */
    LO(ARA_USB_VID), HI(ARA_USB_VID), LO(ARA_USB_PID), HI(ARA_USB_PID),
    LO(ARA_USB_BCD), HI(ARA_USB_BCD), 1, 2, 3, 1,
};

static const uint8_t dev_desc_hs[18] = {
    18, USB_DT_DEVICE, LO(0x0210), HI(0x0210),   /* bcdUSB 2.1 (BOS for LPM) */
    0x00, 0x00, 0x00, 64,
    LO(ARA_USB_VID), HI(ARA_USB_VID), LO(ARA_USB_PID), HI(ARA_USB_PID),
    LO(ARA_USB_BCD), HI(ARA_USB_BCD), 1, 2, 3, 1,
};

static const uint8_t qualifier[10] = {
    10, USB_DT_DEVICE_QUALIFIER, LO(0x0210), HI(0x0210), 0, 0, 0, 64, 1, 0,
};

#define EP_DESC(addr, mps)  7, USB_DT_ENDPOINT, (addr), USB_EP_XFER_BULK, LO(mps), HI(mps), 0
#define SS_COMP(burst, streams_log2)  6, USB_DT_SS_EP_COMP, (burst), ((streams_log2) & 0x1f), 0, 0

#define CFG_SS_LEN  (9 + 9 + 4 * (7 + 6))
#define CFG_HS_LEN  (9 + 9 + 4 * 7)

static const uint8_t cfg_ss[CFG_SS_LEN] = {
    9, USB_DT_CONFIG, LO(CFG_SS_LEN), HI(CFG_SS_LEN), 1, 1, 0, 0xC0, 50,  /* self-powered, 400 mA */
    9, USB_DT_INTERFACE, 0, 0, 4, 0xFF, 0x00, 0x00, 0,
    EP_DESC(0x01, 1024), SS_COMP(0, 0),
    EP_DESC(0x81, 1024), SS_COMP(0, 0),
    EP_DESC(0x02, 1024), SS_COMP(15, ARA_DATA_MAXSTREAMS_LOG2),
    EP_DESC(0x82, 1024), SS_COMP(15, ARA_DATA_MAXSTREAMS_LOG2),
};

static const uint8_t cfg_hs[CFG_HS_LEN] = {
    9, USB_DT_CONFIG, LO(CFG_HS_LEN), HI(CFG_HS_LEN), 1, 1, 0, 0xC0, 50,
    9, USB_DT_INTERFACE, 0, 0, 4, 0xFF, 0x00, 0x00, 0,
    EP_DESC(0x01, 512), EP_DESC(0x81, 512), EP_DESC(0x02, 512), EP_DESC(0x82, 512),
};

#define BOS_LEN (5 + 7 + 10)
static const uint8_t bos[BOS_LEN] = {
    5, USB_DT_BOS, LO(BOS_LEN), HI(BOS_LEN), 2,
    7, USB_DT_DEVICE_CAPABILITY, 0x02, 0x02, 0, 0, 0,          /* USB 2.0 ext: LPM */
    10, USB_DT_DEVICE_CAPABILITY, 0x03, 0x00,                   /* SuperSpeed USB  */
    LO(0x000E), HI(0x000E), 0x01, 0x0A, LO(0x07FF), HI(0x07FF), /* FS/HS/SS, U1 10us, U2 2047us */
};

static const uint8_t str0[4] = {4, USB_DT_STRING, 0x09, 0x04};
static const uint8_t str_mfr[] = {8, USB_DT_STRING, 'N', 0, 'X', 0, 'P', 0};
static const uint8_t str_prod[] = {24, USB_DT_STRING, 'A', 0, 'r', 0, 'a', 0, ' ', 0, 'M', 0, 'C', 0, 'P', 0,
                                   ' ', 0, 'U', 0, 'S', 0, 'B', 0};
static const uint8_t str_ser[] = {16, USB_DT_STRING, 'A', 0, 'R', 0, 'A', 0, '0', 0, '0', 0, '0', 0, '1', 0};

const uint8_t *ara_get_descriptor(struct xdev *d, uint8_t type, uint8_t index, uint16_t lang, uint16_t *len) {
    int ss = d->speed >= USB_SPEED_SUPER;
    (void)lang;
    switch (type) {
    case USB_DT_DEVICE:
        *len = 18;
        return ss ? dev_desc_ss : dev_desc_hs;
    case USB_DT_CONFIG:
        if (index != 0) return NULL;
        *len = ss ? CFG_SS_LEN : CFG_HS_LEN;
        return ss ? cfg_ss : cfg_hs;
    case USB_DT_BOS:
        *len = BOS_LEN;
        return bos;
    case USB_DT_DEVICE_QUALIFIER:
        if (ss) return NULL;
        *len = sizeof(qualifier);
        return qualifier;
    case USB_DT_STRING:
        switch (index) {
        case 0: *len = sizeof(str0); return str0;
        case 1: *len = sizeof(str_mfr); return str_mfr;
        case 2: *len = sizeof(str_prod); return str_prod;
        case 3: *len = sizeof(str_ser); return str_ser;
        default: return NULL;
        }
    default:
        return NULL;
    }
}
