#!/bin/sh
# Builds safejit-dt: safejit with a jit_compile that dumps its inputs and outputs.
set -e
cd "$(dirname "$0")/../.."
mkdir -p build/jitmodel
{ echo 'static void jitmodel_dump();'
  sed 's/^  JitCode \*jc = NULL;$/  jitmodel_dump(fn, j);\n  JitCode *jc = NULL;/' src/jit.c
  cat tests/jitmodel/hook.c; } > build/jitmodel/jit.c
grep -q 'jitmodel_dump(fn, j);' build/jitmodel/jit.c
cp src/*.h build/jitmodel/
for f in src/*.c; do [ "$(basename $f)" = jit.c ] || cp $f build/jitmodel/; done
make -s build/libc/start.S.o $(ls src/libc/*.c | sed 's|src/libc/\(.*\)|build/libc/\1.o|')
riscv64-linux-gnu-gcc -O2 -g -std=gnu11 -w -march=rv64g -mabi=lp64d -Wl,-Ttext-segment=0x40000000 \
  -nostdinc -isystem src/libc/include -isystem $(riscv64-linux-gnu-gcc -print-file-name=include) \
  -nostdlib -static -fno-stack-protector -fno-pie -no-pie -fno-tree-loop-distribute-patterns \
  -o build/jitmodel/safejit-dt build/jitmodel/*.c build/libc/*.o
