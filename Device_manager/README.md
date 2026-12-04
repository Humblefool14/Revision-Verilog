# hwio - common IO manager for USB / PCIe / JTAG

```
            caller / tool
                 |
          IoManager  (io_manager.*)   read / write / buf_read / buf_write
                 |                    validation, per-device lock, trace, stats
         IoDevice + IoBackend  (io_device.h)   <- the only interface
        /        |          \
  UsbIoDevice  PcieIoDevice  JtagIoDevice
  usbdevfs     BAR mmap      OpenOCD TCL RPC
  bulk IN/OUT  (resourceN)   (read_memory / write_memory)
```

| File | Role |
|---|---|
| io_types.h | Transport, IoStatus, Width, DeviceInfo, Capability, IoOptions |
| io_device.h | `IoDevice` (open/close/read/write/buf_read/buf_write) and `IoBackend` (enumerate/create) |
| io_manager.h/.cpp | Common API, handle table, alignment/argument checks, locking, trace, stats |
| usb_sysfs.h/.cpp | USB discovery from sysfs and JTAG/SWD probe detection (shared by the USB and JTAG backends) |
| usb_io.h/.cpp | USB backend: pluggable protocol over a pipe, URB submit/reap, bulk streams |
| ara_protocol.h/.cpp | Ara mcp.c `UsbCmd` flow: notify on ep1 IN, command on ep1 OUT, data on ep2 (+ stream ID) |
| usb_stream_test.h/.cpp | Zero-stream and multi-stream validation (`hwio_tool usbstream`) |
| fw/ | mcp.c changes for streams on ep2; see fw/README.md |
| pcie_io.h/.cpp | PCIe backend; enumeration plus MMIO on a BAR |
| jtag_io.h/.cpp | JTAG backend; probe list plus memory access through OpenOCD |
| sysfs_util.h/.cpp | sysfs helpers |
| main.cpp | `hwio_tool` CLI |

## Build

    make            # builds libhwio.a and hwio_tool (C++11, -pthread)

## Use from code

```cpp
#include "io_manager.h"
hwio::IoManager io;
io.registerDefaultBackends();
io.enumerate();
hwio::IoOptions o; o["bar"] = "0";
hwio::Handle h = io.open("pcie:0000:01:00.0", o);
uint32_t v;
io.read32(h, 0x10, v);
io.write32(h, 0x10, v | 1);
uint8_t buf[256];
io.buf_read(h, 0x1000, buf, sizeof(buf));
io.close(h);
```

## CLI

    ./hwio_tool list [--transport usb|pcie|jtag] [--vid 1fc9] [--brief]
    ./hwio_tool read  pcie:0000:01:00.0 0x10 -o bar=0
    ./hwio_tool write 3 0x10 0x1 --width 32
    ./hwio_tool dump  jtag:1-2 0x20000000 256 -o openocd=127.0.0.1:6666 -o target=cpu0
    ./hwio_tool fill  usb:1-4 0x0 64 0xff -o detach=1
    ./hwio_tool usbstream usb:2-1 --streams 4 --addr 0x90000000 --size 0x10000 --iters 10
    --trace prints each call; --root PATH points discovery at a copy of /sys

## Per-transport notes

- **PCIe:** the address is an offset inside the BAR. Needs root, and the device's memory decode must be on (a driver bound, or `enable` set to 1). Block access uses 32-bit cycles on the aligned part. Options: `bar=N`, and `wc=1` to map `resourceN_wc`.
- **JTAG:** start OpenOCD with your adapter and target config first. Pick the probe with `adapter serial <serial>`, which `list` prints for each probe. The address is a target memory address. Options: `openocd=host:port`, `target=name`, `timeout_ms=N`.
- **USB:** opens `/dev/bus/usb/BBB/DDD` and claims an interface. Defaults to the first vendor-class interface that has bulk IN and OUT endpoints. `SimpleRegProtocol` is a reference framing only: subclass `UsbRegProtocol` with your firmware's command format and call `setProtocol()`. Options: `interface=`, `ep_in=`, `ep_out=`, `detach=1`, `timeout_ms=`. For Ara firmware use `protocol=ara`. Its options are `cmd_in`, `cmd_out`, `data_in`, `data_out`, `stream`, `notify`, `dir_out`, `chunk`, `cmd_len` and `addr_off`. Add `streams=N` to allocate bulk streams on the data endpoints.

## Adding a transport

Implement `IoDevice` and `IoBackend`, add a value to `Transport`, then call `io.registerBackend(...)`. Callers don't change.
