CXX      ?= g++
CXXFLAGS ?= -std=c++11 -O2 -Wall -Wextra
LDFLAGS  ?= -pthread

LIB_SRCS = sysfs_util.cpp usb_sysfs.cpp usb_io.cpp ara_protocol.cpp usb_stream_test.cpp pcie_io.cpp jtag_io.cpp io_manager.cpp
LIB_OBJS = $(LIB_SRCS:.cpp=.o)

all: hwio_tool

libhwio.a: $(LIB_OBJS)
	ar rcs $@ $^

hwio_tool: main.o libhwio.a
	$(CXX) $(CXXFLAGS) -o $@ main.o libhwio.a $(LDFLAGS)

%.o: %.cpp *.h
	$(CXX) $(CXXFLAGS) -c $< -o $@

clean:
	rm -f *.o libhwio.a hwio_tool

.PHONY: all clean
