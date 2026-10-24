# Host-side differential tests: src/libc's printf/strtod/strtol/math/string
# code compiled for the host (symbols renamed to jl_*) vs. the host glibc.
CC = gcc
TOP = ../..
LIBC = bignum.c fmt.c strtod.c math.c string.c
LIBC_CFLAGS = -O2 -g -Wall -Wextra -std=gnu11 -ffreestanding -fno-math-errno \
  -fno-tree-loop-distribute-patterns -nostdinc -isystem $(TOP)/src/libc/include \
  -isystem $(shell $(CC) -print-file-name=include) -include rename.h
JOBS ?= $(shell nproc)
N ?= 200000

difftest: difftest.c $(addprefix $(TOP)/src/libc/,$(LIBC)) $(wildcard $(TOP)/src/libc/*.h $(TOP)/src/libc/include/*.h) rename.h
	rm -rf obj && mkdir -p obj
	for f in $(LIBC); do $(CC) $(LIBC_CFLAGS) -c -o obj/$$f.o $(TOP)/src/libc/$$f || exit 1; done
	$(CC) -O2 -g -Wall -Wno-format-truncation -o $@ difftest.c obj/*.o -lm

# Every mode runs on JOBS seeds in parallel, N iterations per seed.
MODES = e strtod-rt strtod-rand strtod-half strtod-long malformed fmod printf strtoint string
run: difftest
	@fail=0; for m in $(MODES); do \
	  seq 1 $(JOBS) | xargs -P $(JOBS) -I{} ./difftest $$m {} $(N) > obj/$$m.log 2>&1; \
	  bad=$$(grep -c MISMATCH obj/$$m.log); tot=$$(awk '/^ok/ {s+=$$3} END {print s+0}' obj/$$m.log); \
	  echo "$$m: $$tot checks, $$bad mismatches"; \
	  if [ $$bad -ne 0 ]; then grep MISMATCH obj/$$m.log | head -5; fail=1; fi; \
	  if [ $$(grep -c '^ok' obj/$$m.log) -ne $(JOBS) ]; then echo "$$m: a job crashed"; fail=1; fi; \
	done; exit $$fail

clean:
	rm -rf obj difftest

.PHONY: run clean
