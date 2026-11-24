#!/bin/sh
# Runs the engine on hostile inputs (see gen.py) in every tiering mode and
# fails if any run is killed by a signal (a crash) or times out. Clean error
# exits (status 1 or 2) are fine.
cd "$(dirname "$0")/../.."
RUN=${RUN-qemu-riscv64}
SAFEJIT=${SAFEJIT-./safejit-riscv64}
TIMEOUT=${TIMEOUT-60}
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
python3 tests/robustness/gen.py "$dir"
pass=0 fail=0
for f in "$dir"/*.js; do
  for mode in "--no-jit" "--jit-threshold=200" "--jit-threshold=1" "--jit-threshold=2 --max-deopts=1000"; do
    timeout "$TIMEOUT" $RUN $SAFEJIT $mode "$f" >/dev/null 2>"$dir/err"
    rc=$?
    if [ $rc -le 2 ]; then
      pass=$((pass + 1))
    else
      fail=$((fail + 1))
      echo "FAIL $(basename "$f") ($mode): exit $rc $(head -c 200 "$dir/err")"
    fi
  done
done
echo "robustness: $pass passed, $fail failed"
[ "$fail" -eq 0 ]
