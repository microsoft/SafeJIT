#!/usr/bin/env bash
# Build .machcsl-fd/: the pinned xv6iris checkout (MachCSL and its generated
# Sail RV64 model) with the model regenerated to include the F/D instruction
# module (FD_instructions). The upstream model has only FD_core (registers),
# so every FP instruction decodes as ILLEGAL; juicy's C code and JIT use RV64D.
#
# Nothing from xv6iris is committed here: this script clones it at the pinned
# revision and runs its own tools/regen_sail_model.sh with one extra module.
#
# Requires the patched sail 0.20.2 described in that script's header, on PATH
# (and its opam switch activated), e.g.
#   eval "$(opam env --switch=lean-xv6 --set-switch)"
#   PATH=/path/to/sail-sc/_inst/bin:$PATH proofs/tools/regen_model_fd.sh
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
REV=d4f20820b381017c958971459423314da2ca5c3f
OUT=.machcsl-fd
SAIL_RISCV_DIR="${SAIL_RISCV_DIR:-$PWD/.sail-riscv}"
if [ ! -d "$OUT" ]; then
  git clone -q https://github.com/mit-pdos/xv6iris "$OUT"
fi
git -C "$OUT" checkout -q --detach "$REV"
git -C "$OUT" checkout -q -- model/sail-modules.txt model/Lean_RV64D
grep -q '^FD_instructions$' "$OUT/model/sail-modules.txt" ||
  sed -i 's/^FD_core$/FD_core\nFD_instructions/' "$OUT/model/sail-modules.txt"
grep -q '^FD_instructions$' "$OUT/model/sail-modules.txt"
"$OUT/tools/regen_sail_model.sh" "$SAIL_RISCV_DIR"

# Sail's Lean backend prints the type `flen = flen_bytes * 8` without
# parentheses, `(if c then 8 else 4 * 8)`, which Lean parses as
# `if c then 8 else (4 * 8)` = 8: FP registers would be 8 bits wide.
# Restore the intended grouping.
BAD='(if ( true  : Bool) then 8 else 4 \* 8)'
grep -rlZ --include='*.lean' "$BAD" "$OUT/model/Lean_RV64D" |
  xargs -0 -r sed -i "s/(if ( true  : Bool) then 8 else 4 \\* 8)/((if ( true  : Bool) then 8 else 4) * 8)/g"
! grep -rq --include='*.lean' "$BAD" "$OUT/model/Lean_RV64D"
