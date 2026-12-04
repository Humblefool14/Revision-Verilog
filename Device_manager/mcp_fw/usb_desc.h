#ifndef USB_DESC_H
#define USB_DESC_H

#include "xhci_dev.h"

const uint8_t *ara_get_descriptor(struct xdev *d, uint8_t type, uint8_t index, uint16_t lang, uint16_t *len);

#endif
