/* hal_ara.c - HAL for the Ara RISC-V core.
 * Fill the four "ARA:" values from the SoC memory map / BSP.
 */
#include <stdarg.h>

#include "hal.h"

/* ARA: USB controller register base (xHCI capability registers). */
#ifndef ARA_USB_BASE
#define ARA_USB_BASE        0x0ull
#endif
/* ARA: offset between CPU addresses and the controller's AXI view (0 if 1:1). */
#ifndef ARA_DMA_OFFSET
#define ARA_DMA_OFFSET      0x0ull
#endif
/* ARA: timer frequency for hal_time_us (mtime ticks per microsecond). */
#ifndef ARA_MTIME_PER_US
#define ARA_MTIME_PER_US    1u
#endif
/* ARA: set to 1 if .usb_dma is cacheable and the interconnect is not coherent. */
#ifndef ARA_DMA_NONCOHERENT
#define ARA_DMA_NONCOHERENT 0
#endif

uintptr_t hal_usb_base(void) { return (uintptr_t)ARA_USB_BASE; }

uint32_t hal_rd32(uintptr_t a) { return *(volatile uint32_t *)a; }
void hal_wr32(uintptr_t a, uint32_t v) { *(volatile uint32_t *)a = v; }

uint64_t hal_rd64(uintptr_t a) {
    uint64_t lo = hal_rd32(a), hi = hal_rd32(a + 4);
    return lo | (hi << 32);
}

void hal_wr64(uintptr_t a, uint64_t v) {
    hal_wr32(a, (uint32_t)v);
    hal_wr32(a + 4, (uint32_t)(v >> 32));
}

uint64_t hal_virt_to_dma(const void *p) { return (uint64_t)(uintptr_t)p + ARA_DMA_OFFSET; }
void *hal_dma_to_virt(uint64_t d) { return (void *)(uintptr_t)(d - ARA_DMA_OFFSET); }

void hal_wmb(void) { __asm__ volatile("fence ow, ow" ::: "memory"); __asm__ volatile("fence w, w" ::: "memory"); }
void hal_rmb(void) { __asm__ volatile("fence ir, ir" ::: "memory"); __asm__ volatile("fence r, r" ::: "memory"); }

#if ARA_DMA_NONCOHERENT
/* ARA: replace with the core's cache-op (e.g. the existing c_flush, or
 * Zicbom cbo.clean / cbo.inval) at the platform's line size. */
extern void c_flush(void *p, int len);
void hal_cache_flush(const void *p, size_t len) { c_flush((void *)p, (int)len); hal_wmb(); }
void hal_cache_invalidate(const void *p, size_t len) { c_flush((void *)p, (int)len); hal_rmb(); }
#else
void hal_cache_flush(const void *p, size_t len) { (void)p; (void)len; hal_wmb(); }
void hal_cache_invalidate(const void *p, size_t len) { (void)p; (void)len; hal_rmb(); }
#endif

uint64_t hal_time_us(void) {
    uint64_t t;
    __asm__ volatile("rdtime %0" : "=r"(t));
    return t / ARA_MTIME_PER_US;
}

void hal_udelay(uint32_t us) {
    uint64_t end = hal_time_us() + us;
    while (hal_time_us() < end) { }
}

/* ARA: hook to the BSP console if there is one. */
void hal_log(const char *fmt, ...) { (void)fmt; }

void hal_fatal(const char *msg) {
    hal_log("FATAL: %s\n", msg);
    for (;;) { __asm__ volatile("wfi"); }
}
