#!/bin/sh
# Compare interpreter-only vs JIT run times.
cd "$(dirname "$0")/.."
RUN=${RUN-qemu-riscv64}
JUICY=${JUICY-./juicy}
printf "%-12s %10s %10s %8s\n" bench interp jit speedup
for f in bench/*.js; do
  t0=$(date +%s.%N); $RUN $JUICY --no-jit "$f" > /tmp/juicy-a.out; t1=$(date +%s.%N)
  $RUN $JUICY "$f" > /tmp/juicy-b.out; t2=$(date +%s.%N)
  cmp -s /tmp/juicy-a.out /tmp/juicy-b.out || echo "OUTPUT MISMATCH in $f"
  python3 -c "import sys; a=$t1-$t0; b=$t2-$t1; print('%-12s %9.2fs %9.2fs %7.1fx' % ('$(basename $f .js)', a, b, a/b))"
done
