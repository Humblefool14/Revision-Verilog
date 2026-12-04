/* mcp_main.c - entry point on the Ara core: bring up the controller, then
 * service the event ring forever. */
#include "hal.h"
#include "mcp_app.h"
#include "xhci_dev.h"

static xdev_t g_dev;

int main(void) {
    if (xdev_init(&g_dev, &ara_app) != 0) hal_fatal("USB controller init failed");
    for (;;) {
        xdev_poll(&g_dev);
        /* Interrupt-driven variant: enable the USB IRQ in the PLIC and
         * __asm__ volatile("wfi") here; xdev_poll() is safe to call from the loop. */
    }
    return 0;
}
