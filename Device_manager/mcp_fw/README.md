# MCP USB firmware: xHCI device stack + Ara function

A from-scratch MCP firmware for the Ara RISC-V core. It drives an xHCI-compliant USB device controller and initialises every data structure itself. It also implements the Ara protocol (commands on ep1, data on ep2) with either zero streams or 4 bulk streams.

## Files

| File | What it is |
|---|---|
| `xhci_hw.h` | xHCI 1.2 register map, TRB/event formats, slot/endpoint/stream contexts, ERST entry, completion codes. The device-mode block at the end holds the settings that aren't in the xHCI spec. |
| `hal.h`, `hal_ara.c` | Platform layer: MMIO base, DMA address mapping, cache ops, fences, timer. The four `ARA:` values need filling in. |
| `xhci_dev.h/.c` | The device stack (details below). |
| `usb_ch9.h`, `usb_desc.c` | Chapter 9 constants and descriptors: SS config 70 B, HS config 46 B, BOS, strings. |
| `ara_stream_cfg.h` | `ARA_DATA_STREAMS` = 0 or 4 (also 2, 8 or 16), plus the DCI map for ep1/ep2. |
| `mcp_app.h/.c` | The Ara function: `UsbCmd` on ep1 OUT, 12-byte notify on ep1 IN, data on ep2 at the command's stream. |
| `mcp_main.c`, `start.S`, `ara.ld.example` | Entry point, a minimal crt0, and a linker-script template. |
| `sim/` | Fake xHCI device controller and simulated host that run the real firmware sources. |

## What `xhci_dev.c` initialises and runs

Startup:
1. Reads the capability registers: context size (CSZ), max slots/ports, ERST max, MaxPSA, page size.
2. Halts the controller, then resets it with HCRST and waits for CNR to clear.
3. Sets up the DCBAA, with a scratchpad array and pages if `HCSPARAMS2` asks for them.
4. Sets up the output device context (32 entries) and the input context (33 entries), at 32 or 64 bytes each.
5. Sets up the command ring (32 TRBs, Link TRB with TC) and programs `CRCR` with RCS = 1.
6. Sets up the event ring: 4 segments x 32 TRBs, plus the ERST. It programs `ERSTSZ`, then `ERDP`, then `ERSTBA` (written last, as the spec requires), then `IMAN.IE`.
7. Sets up the ep0 ring and ep0 buffer, writes `CONFIG.MaxSlotsEn` and `DCBAAP`, then `USBCMD = R/S | INTE | HSEE`.

While running:
- **Event ring:** consumed by cycle bit across segments, toggling CCS on each full ERST wrap. `ERDP` is updated with DESI and EHB.
- **Command waits:** events that arrive while a command is outstanding are parked, then handled in order.
- **Enumeration:** on a port event: Enable Slot -> DCBAA entry -> Address Device (BSR = 1). SET_ADDRESS sends Address Device (BSR = 0) with the host's address. SET_CONFIGURATION sends Configure Endpoint, with contexts built directly from the configuration descriptor (type, MPS, burst, MaxStreams).
- **Streams:** for an endpoint with streams, it builds a stream context array (entry 0 reserved, SCT = primary ring) and one transfer ring per stream, then sets MaxPStreams and LSA in the endpoint context.
- **Transfers:** TDs are split at 64 KB boundaries and chained. The first TRB's cycle bit is held until the whole TD is written, and TD Size is filled in. The doorbell carries DCI and stream ID.
- **Completions:** a completion is matched to its request by TRB pointer, which also tells which stream ring it came from. Short packets give the real byte count, and an extra IOC event after a short packet is ignored.
- **Chapter 9:**
  - GET_DESCRIPTOR returns `min(wLength, descriptor length)`, which fixes the old `wLength = 0xFFFF` bug.
  - Also handled: SET_ADDRESS, GET/SET_CONFIGURATION, GET_STATUS, CLEAR/SET_FEATURE (U1/U2, endpoint halt), GET/SET_INTERFACE, SET_SEL, SET_ISOCH_DELAY.
  - Anything else gets a STALL.
- **Clearing a halt:** Reset Endpoint, then Set TR Dequeue on every stream ring.
- **Bus reset, warm reset or disconnect:** pending requests fail with STOPPED, and the next reset re-creates the slot.

## Ara function (`mcp_app.c`)

Same exchange as the old `mcp.c`; hwio's `usbstream` and `-o protocol=ara` already speak it.

1. When configured, the firmware arms ep1 OUT and sends a notify on ep1 IN. The notify is `'ARA1'`, a sequence number, the stream count and the last command's status.
2. The host sends a `UsbCmd` on ep1 OUT:
   - `dir` 1 means host to device (ep2 OUT, DCI 4); 0 means device to host (ep2 IN, DCI 5).
   - `rsvd[6:0]` is the stream ID; `rsvd[14:7]` is size bits 23:16.
3. The firmware copies the command out, validates it, queues the data TD on that stream, re-arms ep1 OUT, and sends the next notify straight away. That lets the host queue commands for other streams while data is moving.
4. Rejected commands (wrong stream for the build, zero length, outside the optional address window, or too many in flight) are reported in the next notify's `last_status`.

## Check against the Ara controller databook

Everything that isn't in the xHCI spec is a macro in `xhci_hw.h`, with defaults that follow xHCI-style device controllers (Cadence USBSSP class):

| Macro | Default | Meaning |
|---|---|---|
| `DEVMODE_TRB_SETUP_EVENT` | 40 | Event TRB type that carries the 8-byte SETUP packet |
| `DEVMODE_SETUPID_GET/SETUPID` | control bits 9:8 | Setup ID echoed in ep0 Data/Status TRBs |
| `DEVMODE_STATUS_STALL` | bit 6 of the Status TRB | Answer STALL instead of ACK |
| `DEVMODE_EP_DB_INDEX` | 0 = DB[slot id] | Doorbell register used for endpoints |
| `DEVMODE_TRB_CMD_HALT_EP` | 54 | Halt Endpoint command for SET_FEATURE(HALT); 0 = not supported |
| `DEVMODE_USBCMD_EXTRA` | 0 | Any device-enable bit the core needs in USBCMD |

Also check:
- **SET_ADDRESS:** whether the controller takes the address from input slot context dword 3 on Address Device (BSR = 0), and whether it expects that command before or after the status stage.
- **MaxPStreams:** the encoding. The default assumes 2^(MaxPStreams+1) entries, so 3 for 4 streams.
- **`hal_ara.c` values:** `ARA_USB_BASE`, `ARA_DMA_OFFSET`, `ARA_MTIME_PER_US`, and `ARA_DMA_NONCOHERENT`. If that last one is 1, `c_flush` is used for both clean and invalidate.

## Build

```
make fw  STREAMS=0  FW_LDSCRIPT=ara.ld     # zero-stream image  -> mcp_s0.elf
make fw  STREAMS=4  FW_LDSCRIPT=ara.ld     # 4-stream image     -> mcp_s4.elf
make test                                  # host simulation, both builds
```

- **Linker script:** `ara.ld` is `ara.ld.example` with your memory map filled in. Keep `.usb_dma` NOLOAD, controller-visible, and separate from `.lim`/heap.
- **Existing BSP:** if you build inside the existing Ara BSP, leave out `start.S` and use its crt0 and linker script. Just add the `.usb_dma` output section.
- **Memory:** the arena is 256 KB (`XDEV_ARENA_SIZE`). The 4-stream build uses about 120 KB of it: 8 stream rings and 2 plain rings at 320 TRBs each, plus contexts and the event ring.

## Simulation results (`make test`)

The sim compiles the real `xhci_dev.c`, `mcp_app.c` and `usb_desc.c`, and runs them against `sim/fake_xhci.c`. That fake models the registers, the command ring, the ERST/event ring with a full-ring check against `ERDP`, the transfer and stream rings, and a USB host. Each build runs with both 32-byte and 64-byte contexts.

| Check | Zero-stream | 4-stream |
|---|---|---|
| SS and HS enumeration, every chapter 9 request above, `wLength = 0xFFFF` returns exactly 70 B | pass | pass |
| Endpoint contexts (types, MPS 1024/512, MaxPStreams, LSA, stream rings) | pass | 4 stream rings per data endpoint |
| Data traffic: 12 B to 1 MB, unaligned, crossing 64 KB | 120 write/read rounds | 64 rounds of write, read and mixed traffic, host serving streams in the scrambled order 3,1,4,2 |
| Short OUT packet, plus the extra IOC event ignored | pass | pass |
| Reject stream 0 and stream 9 | n/a | pass |
| Endpoint halt/clear x10 (Reset EP, Set TR Dequeue per stream) | pass | pass |
| Bus reset, re-enumeration, then traffic; disconnect | pass | pass |
| Event ring wrapped across all 4 segments; never full | 8 wraps | 21 wraps |
| Command ring and every data ring wrapped through their Link TRBs | pass | pass |
| Total checks | 1606 | 3448 |

The firmware also cross-compiles with clang for `rv64imac`, and the 4-stream image links against `ara.ld.example` with test addresses. Real silicon still has to confirm the device-mode macros listed above.

## On hardware with hwio

```
./hwio_tool list --transport usb
./hwio_tool usbstream usb:2-1 --addr <device RAM addr> --size 0x10000 --iters 100              # mcp_s0
./hwio_tool usbstream usb:2-1 --streams 4 --addr <device RAM addr> --size 0x10000 --iters 100  # mcp_s4
```
