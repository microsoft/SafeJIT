#!/bin/sh
# Differential test of the x86 JIT model (proofs/x86/SafeJITX86/Jit/Model.lean) against the C JIT
# in src/x86_64/jit.c: runs the tests and benchmarks natively with safejit-dt and compares every
# compilation with the model.
set -e
cd "$(dirname "$0")/../../.."
tests/jitmodel/x86/build.sh
dump=build/jitmodel-x86/dump.txt
: > $dump
for f in tests/cases/*.js bench/*.js; do
  for mode in --jit-threshold=1 "--jit-threshold=2 --max-deopts=1000" --jit-threshold=200; do
    build/jitmodel-x86/safejit-dt $mode "$f" 2>&1 >/dev/null | grep '^JITDT' >> $dump || true
  done
done
addr() { nm build/jitmodel-x86/safejit-dt | awk -v s=$1 '$3==s {print strtonum("0x"$1)}'; }
cd proofs/x86 && lake build SafeJITX86.Jit.Model && lake env lean --run ../../tests/jitmodel/x86/DiffTest.lean ../../$dump $(cd ../.. && addr helpers) $(cd ../.. && addr vm_globals)
