# Builds a riscv64 binary by default. On an x86/arm host, the cross compiler
# and qemu-user are used:
#   sudo apt install gcc-riscv64-linux-gnu qemu-user
# On a native riscv64 machine use: make CROSS= RUN=
CROSS ?= riscv64-linux-gnu-
CC = $(CROSS)gcc
CFLAGS ?= -O2 -g -Wall -Wextra -Wno-unused-parameter -std=gnu11
LDFLAGS ?= -static
LDLIBS = -lm
RUN ?= qemu-riscv64

SRCS = $(wildcard src/*.c)
HDRS = $(wildcard src/*.h)

all: juicy

juicy: $(SRCS) $(HDRS)
	$(CC) $(CFLAGS) $(LDFLAGS) -o $@ $(SRCS) $(LDLIBS)

# Interpreter-only build for the host machine (handy for debugging).
juicy-host: $(SRCS) $(HDRS)
	cc $(CFLAGS) -o $@ $(SRCS) $(LDLIBS)

test: juicy
	RUN="$(RUN)" ./tests/run.sh

bench: juicy
	RUN="$(RUN)" ./bench/run.sh

clean:
	rm -f juicy juicy-host

.PHONY: all test bench clean
