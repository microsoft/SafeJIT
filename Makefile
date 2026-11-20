# Builds a riscv64 binary by default. On an x86/arm host, the cross compiler
# and qemu-user are used:
#   sudo apt install gcc-riscv64-linux-gnu qemu-user
# On a native riscv64 machine use: make CROSS= RUN=
#
# ARCH=x86_64 builds ./safejit-x86_64 instead, with the x86-64 JIT
# backend in src/x86_64/. On an x86-64 host it runs natively:
#   make ARCH=x86_64 test
ARCH ?= riscv64
ifeq ($(ARCH),riscv64)
CROSS ?= riscv64-linux-gnu-
RUN ?= qemu-riscv64
BIN = safejit
BUILD = build
SRCS = $(wildcard src/*.c)
LIBC_START = src/libc/start.S
# No compressed instructions (RV64G): the verified decoder handles 32-bit words only.
# Linked at 1 GiB, clear of the Sail platform's CLINT at 32 MiB (see proofs/).
# src/safejit.ld fixes the layout so that changing jit.c (linked last) moves no other code
# or data, which would otherwise invalidate address-specific proofs.
ARCH_FLAGS = -march=rv64g -mabi=lp64d -Wl,-Ttext-segment=0x40000000 -Wl,-T,src/safejit.ld
LDSCRIPT = src/safejit.ld
else ifeq ($(ARCH),x86_64)
CROSS ?=
RUN ?=
BIN = safejit-x86_64
BUILD = build/x86_64
SRCS = $(filter-out src/jit.c src/rvdisasm.c,$(wildcard src/*.c)) $(wildcard src/x86_64/*.c)
LIBC_START = src/libc/x86_64/start.S
# src/x86_64/safejit.ld fixes the layout as on riscv64: the JIT (compiled on its own, without
# merging its constants into other files' sections) is linked last, after the libc.
ARCH_FLAGS = -fcf-protection=none -Wl,-T,src/x86_64/safejit.ld
LDSCRIPT = src/x86_64/safejit.ld
JIT_OBJ = $(BUILD)/jit.o
else
$(error unsupported ARCH=$(ARCH); use riscv64 or x86_64)
endif
CC = $(CROSS)gcc
CFLAGS ?= -O2 -g -Wall -Wextra -Wno-unused-parameter -std=gnu11

HDRS = $(wildcard src/*.h)

# The binary uses our own small freestanding C library (src/libc)
# instead of glibc, so that the whole executable can be verified.
LIBC_SRCS = $(wildcard src/libc/*.c) $(LIBC_START)
LIBC_HDRS = $(wildcard src/libc/*.h src/libc/include/*.h src/libc/include/*/*.h)
LIBC_OBJS = $(patsubst src/libc/%,$(BUILD)/libc/%.o,$(LIBC_SRCS))
FREESTANDING = $(ARCH_FLAGS) -nostdinc -isystem src/libc/include -isystem $(shell $(CC) -print-file-name=include) \
  -nostdlib -static -fno-stack-protector -fno-pie -no-pie -fno-tree-loop-distribute-patterns \
  -ffile-prefix-map=$(CURDIR)=.
# (-ffile-prefix-map keeps the build directory out of the debug info, so the binary,
# which proofs/ dumps byte for byte, is the same in every checkout.)

all: $(BIN)

ifeq ($(ARCH),x86_64)
$(BIN): $(SRCS) $(HDRS) $(LIBC_OBJS) $(LDSCRIPT) $(JIT_OBJ)
	$(CC) $(CFLAGS) $(FREESTANDING) -o $@ $(filter-out src/x86_64/jit.c,$(SRCS)) $(LIBC_OBJS) $(JIT_OBJ)

$(JIT_OBJ): src/x86_64/jit.c $(HDRS)
	@mkdir -p $(dir $@)
	$(CC) $(CFLAGS) $(FREESTANDING) -fno-merge-constants -c -o $@ $<
else
$(BIN): $(SRCS) $(HDRS) $(LIBC_OBJS) $(LDSCRIPT)
	$(CC) $(CFLAGS) $(FREESTANDING) -o $@ $(filter-out src/jit.c,$(SRCS)) $(LIBC_OBJS) $(filter src/jit.c,$(SRCS))
endif

# The libc itself is additionally built with -ffreestanding (no builtins).
$(BUILD)/libc/%.o: src/libc/% $(LIBC_HDRS) $(LDSCRIPT)
	@mkdir -p $(dir $@)
	$(CC) $(CFLAGS) $(FREESTANDING) -ffreestanding -fno-math-errno -c -o $@ $<

# Interpreter-only build for the host machine (handy for debugging).
safejit-host: $(wildcard src/*.c) $(HDRS)
	cc $(CFLAGS) -o $@ $(wildcard src/*.c) -lm

# Differential tests of the libc's printf/strtod/math against the host glibc.
libc-test:
	$(MAKE) -C tests/libc run

test: $(BIN)
	RUN="$(RUN)" SAFEJIT=./$(BIN) ./tests/run.sh

# Hostile inputs (deep nesting, lexer edge cases, limits, fuzz) must never crash.
robustness: $(BIN)
	RUN="$(RUN)" SAFEJIT=./$(BIN) ./tests/robustness/run.sh

bench: $(BIN)
	RUN="$(RUN)" SAFEJIT=./$(BIN) ./bench/run.sh

clean:
	rm -rf safejit safejit-x86_64 safejit-host build
	$(MAKE) -C tests/libc clean

.PHONY: all test bench clean libc-test robustness
