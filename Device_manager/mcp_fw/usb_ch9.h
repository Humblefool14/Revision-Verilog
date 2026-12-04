/* usb_ch9.h - USB 3.2 chapter 9 constants. */
#ifndef USB_CH9_H
#define USB_CH9_H

#include <stdint.h>

typedef struct __attribute__((packed)) {
    uint8_t  bmRequestType;
    uint8_t  bRequest;
    uint16_t wValue;
    uint16_t wIndex;
    uint16_t wLength;
} usb_setup_t;

#define USB_DIR_IN              0x80
#define USB_TYPE_MASK           0x60
#define USB_TYPE_STANDARD       0x00
#define USB_TYPE_CLASS          0x20
#define USB_TYPE_VENDOR         0x40
#define USB_RECIP_MASK          0x1f
#define USB_RECIP_DEVICE        0x00
#define USB_RECIP_INTERFACE     0x01
#define USB_RECIP_ENDPOINT      0x02

#define USB_REQ_GET_STATUS          0
#define USB_REQ_CLEAR_FEATURE       1
#define USB_REQ_SET_FEATURE         3
#define USB_REQ_SET_ADDRESS         5
#define USB_REQ_GET_DESCRIPTOR      6
#define USB_REQ_SET_DESCRIPTOR      7
#define USB_REQ_GET_CONFIGURATION   8
#define USB_REQ_SET_CONFIGURATION   9
#define USB_REQ_GET_INTERFACE       10
#define USB_REQ_SET_INTERFACE       11
#define USB_REQ_SYNCH_FRAME         12
#define USB_REQ_SET_SEL             48
#define USB_REQ_SET_ISOCH_DELAY     49

#define USB_DT_DEVICE               1
#define USB_DT_CONFIG               2
#define USB_DT_STRING               3
#define USB_DT_INTERFACE            4
#define USB_DT_ENDPOINT             5
#define USB_DT_DEVICE_QUALIFIER     6
#define USB_DT_OTHER_SPEED_CONFIG   7
#define USB_DT_BOS                  15
#define USB_DT_DEVICE_CAPABILITY    16
#define USB_DT_SS_EP_COMP           48

#define USB_FEAT_ENDPOINT_HALT      0
#define USB_FEAT_FUNCTION_SUSPEND   0    /* recipient interface */
#define USB_FEAT_REMOTE_WAKEUP      1
#define USB_FEAT_U1_ENABLE          48
#define USB_FEAT_U2_ENABLE          49
#define USB_FEAT_LTM_ENABLE         50

#define USB_EP_XFER_MASK            0x03
#define USB_EP_XFER_CONTROL         0
#define USB_EP_XFER_ISOC            1
#define USB_EP_XFER_BULK            2
#define USB_EP_XFER_INT             3

#endif /* USB_CH9_H */
