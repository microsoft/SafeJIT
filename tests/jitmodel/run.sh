#!/bin/sh
# Differential test of the Lean JIT model (proofs/SafeJIT/Jit/Model.lean) against the C JIT:
# runs the tests and benchmarks with safejit-dt and compares every compilation with the model.
set -e
cd "$(dirname "$0")/../.."
tests/jitmodel/build.sh
dump=build/jitmodel/dump.txt
: > $dump
for f in tests/cases/*.js bench/*.js; do
  for mode in --jit-threshold=1 "--jit-threshold=2 --max-deopts=1000" --jit-threshold=200; do
    qemu-riscv64 build/jitmodel/safejit-dt $mode "$f" 2>&1 >/dev/null | grep '^JITDT' >> $dump || true
  done
done
addr() { riscv64-linux-gnu-nm build/jitmodel/safejit-dt | awk -v s=$1 '$3==s {print strtonum("0x"$1)}'; }
cd proofs && lake build SafeJIT.Jit.Model && lake env lean --run ../tests/jitmodel/DiffTest.lean ../$dump $(cd .. && addr helpers) $(cd .. && addr vm_globals)
