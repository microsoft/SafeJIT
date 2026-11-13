# Builds a riscv64 binary by default. On an x86/arm host, the cross compiler
# and qemu-user are used:
#   sudo apt install gcc-riscv64-linux-gnu qemu-user
# On a native riscv64 machine use: make CROSS= RUN=
CROSS ?= riscv64-linux-gnu-
CC = $(CROSS)gcc
CFLAGS ?= -O2 -g -Wall -Wextra -Wno-unused-parameter -std=gnu11
RUN ?= qemu-riscv64

SRCS = $(wildcard src/*.c)
HDRS = $(wildcard src/*.h)

# The riscv64 binary uses our own small freestanding C library (src/libc)
# instead of glibc, so that the whole executable can be verified.
LIBC_SRCS = $(wildcard src/libc/*.c) src/libc/start.S
LIBC_HDRS = $(wildcard src/libc/*.h src/libc/include/*.h src/libc/include/*/*.h)
LIBC_OBJS = $(patsubst src/libc/%,build/libc/%.o,$(LIBC_SRCS))
# No compressed instructions (RV64G): the verified decoder handles 32-bit words only.
# Linked at 1 GiB, clear of the Sail platform's CLINT at 32 MiB (see proofs/).
# src/safejit.ld fixes the layout so that changing jit.c (linked last) moves no other code
# or data, which would otherwise invalidate address-specific proofs.
FREESTANDING = -march=rv64g -mabi=lp64d -Wl,-Ttext-segment=0x40000000 -Wl,-T,src/safejit.ld -nostdinc -isystem src/libc/include -isystem $(shell $(CC) -print-file-name=include) \
  -nostdlib -static -fno-stack-protector -fno-pie -no-pie -fno-tree-loop-distribute-patterns

all: safejit

safejit: $(SRCS) $(HDRS) $(LIBC_OBJS) src/safejit.ld
	$(CC) $(CFLAGS) $(FREESTANDING) -o $@ $(filter-out src/jit.c,$(SRCS)) $(LIBC_OBJS) src/jit.c

# The libc itself is additionally built with -ffreestanding (no builtins).
build/libc/%.o: src/libc/% $(LIBC_HDRS) src/safejit.ld
	@mkdir -p build/libc
	$(CC) $(CFLAGS) $(FREESTANDING) -ffreestanding -fno-math-errno -c -o $@ $<

# Interpreter-only build for the host machine (handy for debugging).
safejit-host: $(SRCS) $(HDRS)
	cc $(CFLAGS) -o $@ $(SRCS) -lm

# Differential tests of the libc's printf/strtod/math against the host glibc.
libc-test:
	$(MAKE) -C tests/libc run

test: safejit
	RUN="$(RUN)" ./tests/run.sh

# Hostile inputs (deep nesting, lexer edge cases, limits, fuzz) must never crash.
robustness: safejit
	RUN="$(RUN)" SAFEJIT=./safejit ./tests/robustness/run.sh

bench: safejit
	RUN="$(RUN)" ./bench/run.sh

clean:
	rm -rf safejit safejit-host build
	$(MAKE) -C tests/libc clean

.PHONY: all test bench clean libc-test robustness
