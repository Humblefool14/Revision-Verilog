/* hal.h - the only platform-specific surface of the MCP firmware.
 * hal_ara.c : Ara RISC-V core (bare metal)
 * sim/hal_sim.c : host simulation against a fake xHCI device controller
 */
#ifndef MCP_HAL_H
#define MCP_HAL_H

#include <stddef.h>
#include <stdint.h>

/* Base address of the USB controller's xHCI register block. */
uintptr_t hal_usb_base(void);

uint32_t hal_rd32(uintptr_t addr);
void     hal_wr32(uintptr_t addr, uint32_t v);
uint64_t hal_rd64(uintptr_t addr);   /* lo then hi, per xHCI 64-bit register rules */
void     hal_wr64(uintptr_t addr, uint64_t v);

/* CPU view -> controller (DMA) view of an address. */
uint64_t hal_virt_to_dma(const void *p);
void    *hal_dma_to_virt(uint64_t dma);

/* Cache maintenance for buffers the controller reads/writes.  No-ops on a
 * coherent interconnect. */
void hal_cache_flush(const void *p, size_t len);       /* CPU -> memory  */
void hal_cache_invalidate(const void *p, size_t len);  /* memory -> CPU  */

/* Ordering: all TRB field writes visible before the cycle-bit write, and all
 * ring writes visible before a doorbell. */
void hal_wmb(void);
void hal_rmb(void);

void     hal_udelay(uint32_t us);
uint64_t hal_time_us(void);
void     hal_log(const char *fmt, ...);

/* Called when the firmware hits an unrecoverable state. */
void hal_fatal(const char *msg);

/* DMA-able static storage goes in this section (place it in a non-cached or
 * coherent region in the linker script, away from .lim/heap). */
#ifndef HAL_DMA_SECTION
#define HAL_DMA_SECTION __attribute__((section(".usb_dma")))
#endif

#endif /* MCP_HAL_H */
