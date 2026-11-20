#!/bin/sh
# Builds safejit-x86_64-dt: safejit-x86_64 with a jit_compile that dumps its inputs and outputs.
set -e
cd "$(dirname "$0")/../../.."
make -s ARCH=x86_64 safejit-x86_64
B=build/jitmodel-x86
mkdir -p $B/x86_64
{ echo 'static void jitmodel_dump();'
  sed 's/^  JitCode \*jc = j->failed/  jitmodel_dump(fn, j);\n  JitCode *jc = j->failed/' src/x86_64/jit.c
  cat tests/jitmodel/x86/hook.c; } > $B/x86_64/jit.c
grep -q 'jitmodel_dump(fn, j);' $B/x86_64/jit.c
cp src/*.h $B/
for f in src/*.c; do case "$(basename $f)" in jit.c|rvdisasm.c) ;; *) cp $f $B/ ;; esac; done
gcc -O2 -g -std=gnu11 -w -fcf-protection=none \
  -nostdinc -isystem src/libc/include -isystem $(gcc -print-file-name=include) \
  -nostdlib -static -fno-stack-protector -fno-pie -no-pie -fno-tree-loop-distribute-patterns \
  -o $B/safejit-dt $B/*.c $B/x86_64/jit.c $(find build/x86_64/libc -name "*.o")
