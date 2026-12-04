# MCP USB firmware
#   make fw      STREAMS=0|4   -> mcp.elf for the Ara RISC-V core
#   make sim     STREAMS=0|4   -> host simulation against a fake xHCI controller
#   make test                  -> sim for both builds
STREAMS     ?= 0
CROSS       ?= riscv64-unknown-elf-
FW_CFLAGS   ?= -march=rv64imac_zicsr -mabi=lp64 -mcmodel=medany -O2 -ffreestanding -nostartfiles
FW_LDSCRIPT ?= ara.ld
WARN        = -Wall -Wextra -Wno-unused-parameter
DEFS        = -DARA_DATA_STREAMS=$(STREAMS)

CORE = xhci_dev.c usb_desc.c mcp_app.c
HDRS = $(wildcard *.h)

fw: mcp_s$(STREAMS).elf
mcp_s$(STREAMS).elf: $(CORE) mcp_main.c hal_ara.c start.S $(HDRS)
	$(CROSS)gcc $(FW_CFLAGS) $(WARN) $(DEFS) -T $(FW_LDSCRIPT) start.S $(CORE) mcp_main.c hal_ara.c -lgcc -o $@

sim: sim_s$(STREAMS)
sim_s$(STREAMS): $(CORE) sim/*.c sim/*.h $(HDRS)
	gcc -std=c99 -O1 -g $(WARN) $(DEFS) -D_POSIX_C_SOURCE=200112L -DHAL_DMA_SECTION= -I. $(CORE) sim/*.c -o $@

test:
	$(MAKE) sim STREAMS=0 && ./sim_s0
	$(MAKE) sim STREAMS=4 && ./sim_s4

clean:
	rm -f sim_s* mcp_s*.elf

.PHONY: fw sim test clean
