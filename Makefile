# Builds both binaries:
#   safejit-riscv64  static RV64G binary, with the RISC-V JIT backend in src/jit.c
#   safejit-x86_64   static x86-64 binary, with the x86-64 JIT backend in src/x86_64/
# On a non-RISC-V host the riscv64 binary is cross-compiled and run under qemu-user:
#   sudo apt install gcc-riscv64-linux-gnu qemu-user
# On a native riscv64 machine use: make RV_CROSS= RV_RUN=
# (and X86_CROSS=x86_64-linux-gnu- X86_RUN=qemu-x86_64 for the x86-64 binary).
#
# ARCH=riscv64 or ARCH=x86_64 restricts every target below to one binary, e.g.
#   make ARCH=x86_64 test
ARCHS := $(or $(ARCH),riscv64 x86_64)
$(foreach a,$(ARCHS),$(if $(filter riscv64 x86_64,$(a)),,$(error unsupported ARCH=$(a); use riscv64 or x86_64)))

RV_CROSS ?= riscv64-linux-gnu-
RV_RUN ?= qemu-riscv64
X86_CROSS ?=
X86_RUN ?=

CFLAGS ?= -O2 -g -Wall -Wextra -Wno-unused-parameter -std=gnu11
HDRS = $(wildcard src/*.h)

# --- riscv64 ---------------------------------------------------------------------
CC_riscv64 = $(RV_CROSS)gcc
RUN_riscv64 = $(RV_RUN)
SRCS_riscv64 = $(wildcard src/*.c)
LIBC_START_riscv64 = src/libc/start.S
# No compressed instructions (RV64G): the verified decoder handles 32-bit words only.
# Linked at 1 GiB, clear of the Sail platform's CLINT at 32 MiB (see proofs/).
# src/safejit.ld fixes the layout so that changing jit.c (linked last) moves no other code
# or data, which would otherwise invalidate address-specific proofs.
ARCH_FLAGS_riscv64 = -march=rv64g -mabi=lp64d -Wl,-Ttext-segment=0x40000000 -Wl,-T,src/safejit.ld
LDSCRIPT_riscv64 = src/safejit.ld

# --- x86_64 ----------------------------------------------------------------------
CC_x86_64 = $(X86_CROSS)gcc
RUN_x86_64 = $(X86_RUN)
SRCS_x86_64 = $(filter-out src/jit.c src/rvdisasm.c,$(wildcard src/*.c)) $(wildcard src/x86_64/*.c)
LIBC_START_x86_64 = src/libc/x86_64/start.S
# src/x86_64/safejit.ld fixes the layout as on riscv64: the JIT (compiled on its own, without
# merging its constants into other files' sections) is linked last, after the libc.
ARCH_FLAGS_x86_64 = -fcf-protection=none -Wl,-T,src/x86_64/safejit.ld
LDSCRIPT_x86_64 = src/x86_64/safejit.ld

# The binaries use our own small freestanding C library (src/libc)
# instead of glibc, so that the whole executable can be verified.
LIBC_HDRS = $(wildcard src/libc/*.h src/libc/include/*.h src/libc/include/*/*.h)
LIBC_SRCS = $(wildcard src/libc/*.c) $(LIBC_START_$(1))
LIBC_OBJS = $(patsubst src/libc/%,build/$(1)/libc/%.o,$(call LIBC_SRCS,$(1)))
FREESTANDING = $(ARCH_FLAGS_$(1)) -nostdinc -isystem src/libc/include -isystem $(shell $(CC_$(1)) -print-file-name=include) \
  -nostdlib -static -fno-stack-protector -fno-pie -no-pie -fno-tree-loop-distribute-patterns \
  -ffile-prefix-map=$(CURDIR)=.
# (-ffile-prefix-map keeps the build directory out of the debug info, so the binary,
# which proofs/ dumps byte for byte, is the same in every checkout.)

all: $(addprefix safejit-,$(ARCHS))

safejit-riscv64: $(SRCS_riscv64) $(HDRS) $(call LIBC_OBJS,riscv64) $(LDSCRIPT_riscv64)
	$(CC_riscv64) $(CFLAGS) $(call FREESTANDING,riscv64) -o $@ $(filter-out src/jit.c,$(SRCS_riscv64)) $(call LIBC_OBJS,riscv64) src/jit.c

safejit-x86_64: $(SRCS_x86_64) $(HDRS) $(call LIBC_OBJS,x86_64) $(LDSCRIPT_x86_64) build/x86_64/jit.o
	$(CC_x86_64) $(CFLAGS) $(call FREESTANDING,x86_64) -o $@ $(filter-out src/x86_64/jit.c,$(SRCS_x86_64)) $(call LIBC_OBJS,x86_64) build/x86_64/jit.o

build/x86_64/jit.o: src/x86_64/jit.c $(HDRS)
	@mkdir -p $(dir $@)
	$(CC_x86_64) $(CFLAGS) $(call FREESTANDING,x86_64) -fno-merge-constants -c -o $@ $<

# The libc itself is additionally built with -ffreestanding (no builtins).
define LIBC_RULE
build/$(1)/libc/%.o: src/libc/% $$(LIBC_HDRS) $$(LDSCRIPT_$(1))
	@mkdir -p $$(dir $$@)
	$$(CC_$(1)) $$(CFLAGS) $$(call FREESTANDING,$(1)) -ffreestanding -fno-math-errno -c -o $$@ $$<
endef
$(eval $(call LIBC_RULE,riscv64))
$(eval $(call LIBC_RULE,x86_64))

# Interpreter-only build for the host machine (handy for debugging).
safejit-host: $(wildcard src/*.c) $(HDRS)
	cc $(CFLAGS) -o $@ $(wildcard src/*.c) -lm

# Differential tests of the libc's printf/strtod/math against the host glibc.
libc-test:
	$(MAKE) -C tests/libc run

# `make test` runs the tests on every binary in ARCHS (test-riscv64, test-x86_64);
# likewise robustness (hostile inputs, which must never crash) and bench.
define ARCH_TARGETS
test-$(1): safejit-$(1)
	RUN="$$(RUN_$(1))" SAFEJIT=./safejit-$(1) ./tests/run.sh
robustness-$(1): safejit-$(1)
	RUN="$$(RUN_$(1))" SAFEJIT=./safejit-$(1) ./tests/robustness/run.sh
bench-$(1): safejit-$(1)
	RUN="$$(RUN_$(1))" SAFEJIT=./safejit-$(1) ./bench/run.sh
.PHONY: test-$(1) robustness-$(1) bench-$(1)
endef
$(eval $(call ARCH_TARGETS,riscv64))
$(eval $(call ARCH_TARGETS,x86_64))

# (One architecture after the other: the scripts use fixed temporary files.)
test robustness bench: $(addprefix safejit-,$(ARCHS))
	@for a in $(ARCHS); do $(MAKE) --no-print-directory $@-$$a || exit 1; done

# A hyperlinked website of the verification (C <-> assembly <-> specs/proofs <-> JIT models),
# in build/site (needs both cross binutils' objdump and python3-pyelftools).
site: safejit-riscv64 safejit-x86_64
	rm -rf build/site
	python3 proofs/tools/specsite/gen.py -o build/site

clean:
	rm -rf safejit-riscv64 safejit-x86_64 safejit-host build
	$(MAKE) -C tests/libc clean

.PHONY: all test bench clean libc-test robustness site
