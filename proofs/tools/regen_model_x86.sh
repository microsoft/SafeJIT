#!/usr/bin/env bash
# Regenerate model-x86/Lean_X86/ (the sail-x86 model compiled to Lean; not committed)
# from a pinned checkout of https://github.com/shina-lab/sail-x86.
#
#   model-x86/sail-x86.patch    local fixes to the model (see below)
#   model-x86/juicy_mem.sail    the process's memory as concurrency-interface events;
#                               added to the model's `core` module after extern.sail
#   model-x86/juicy_splice.sail realisations of the harness hooks (--splice)
#   model-x86/X86Extras.lean    the remaining (pure) externs as opaque constants
#                               (written by tools/gen_x86_extras.py)
#
# sail-x86.patch:
#  - Sail 0.20.2's Lean backend fails an internal check while rewriting
#    `redirect_vm86_interrupt` (a `var` updated under an `if` in a function with early
#    returns); the patch computes the same value with a `let`.
#  - prelude.sail: the `lean:` bindings of `-`, `/` and `%`, as in sail-riscv's prelude.
#
# Requires the same patched sail as tools/regen_model.sh (built by tools/setup.sh):
#   eval "$(opam env --switch=lean-xv6 --set-switch)"
#   PATH=$HOME/.cache/juicy-sail/sail-sc/_inst/bin:$PATH tools/regen_model_x86.sh
# SAIL_ONLY=check stops after type checking (much faster than the Lean rewrites).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
SRC="$REPO_ROOT/model-x86"

SAIL_X86_URL="${SAIL_X86_URL:-https://github.com/shina-lab/sail-x86}"
SAIL_X86_REV="${SAIL_X86_REV:-1829cb6ecc5f924b0fd920582953a2402357a12a}"
SAIL_X86_DIR="${1:-${SAIL_X86_DIR:-$REPO_ROOT/.sail-x86}}"
LEAN_SAIL_DIR="$REPO_ROOT/vendor/lean-sail"

command -v sail >/dev/null || { echo "sail not on PATH (see the header)" >&2; exit 1; }

if [ ! -d "$SAIL_X86_DIR/.git" ]; then
  git clone -q "$SAIL_X86_URL" "$SAIL_X86_DIR"
fi
git -C "$SAIL_X86_DIR" fetch -q origin "$SAIL_X86_REV" 2>/dev/null || true
git -C "$SAIL_X86_DIR" checkout -q -f "$SAIL_X86_REV"
git -C "$SAIL_X86_DIR" clean -q -fdx model
git -C "$SAIL_X86_DIR" apply "$SRC/sail-x86.patch"

MODEL="$SAIL_X86_DIR/model"
cp "$SRC/juicy_mem.sail" "$MODEL/"
sed -i 's/^    extern\.sail,$/    extern.sail,\n    juicy_mem.sail,/' "$MODEL/x86.sail_project"
grep -q juicy_mem.sail "$MODEL/x86.sail_project"

mkdir -p "$SAIL_X86_DIR/build"
SAIL_ARGS=(--require-version 0.20
  --memo-z3 --memo-z3-path "$SAIL_X86_DIR/build/sail_smt_cache"
  --splice "$SRC/juicy_splice.sail")

(cd "$REPO_ROOT" && python3 tools/gen_x86_extras.py "$MODEL")

cd "$MODEL"
if [ "${SAIL_ONLY:-}" = check ]; then
  sail "${SAIL_ARGS[@]}" --just-check --all-modules x86.sail_project
  echo "type check OK"
  exit 0
fi

TMP_OUT="$(mktemp -d)"
trap 'rm -rf "$TMP_OUT"' EXIT
sail "${SAIL_ARGS[@]}" \
  --lean \
  --lean-output-dir "$TMP_OUT" \
  --lean-force-output \
  --lean-noncomputable \
  --lean-import-file "$SRC/X86Extras.lean" \
  --lean-lib-path "$LEAN_SAIL_DIR" \
  -o Lean_X86 \
  --all-modules x86.sail_project

OUT="$SRC/Lean_X86"
rm -rf "$OUT"
cp -r "$TMP_OUT/Lean_X86" "$OUT"
cp "$REPO_ROOT/lean-toolchain" "$OUT/lean-toolchain"
sed -i "s|path = \"$LEAN_SAIL_DIR\"|path = \"../../vendor/lean-sail\"|" "$OUT/lakefile.toml"
rm -f "$OUT/lake-manifest.json"
# As in tools/regen_model.sh: pin the memory primitives to the Arch instance's types.
sed -i \
  -e 's/(req : Mem_write_request n vasize (BitVec pa_size) ts arch)/(req : Mem_write_request n vasize Arch.pa Arch.translation Arch.arch_ak)/' \
  -e 's/(req : Mem_read_request n vasize (BitVec pa_size) ts arch)/(req : Mem_read_request n vasize Arch.pa Arch.translation Arch.arch_ak)/' \
  -e 's/abbrev sail_barrier (a : α) : SailM Unit/abbrev sail_barrier (a : Arch.barrier) : SailM Unit/' \
  -e 's/ \[Arch\]//g' \
  "$OUT/LeanX86/SpecializationV1.lean"
# As in tools/regen_model.sh: on the free monad, `unwrapValue` is pure exactly at a leaf.
python3 - "$OUT/LeanX86/SpecializationV1.lean" <<'PY'
import sys
p = sys.argv[1]; s = open(p).read()
old = """  match x.run default with
  | .ok x _ => x
  | _ => default"""
new = """  match x with
  | .pure x => x
  | _ => default"""
assert old in s, "unwrapValue shape changed; update tools/regen_model_x86.sh"
open(p, 'w').write(s.replace(old, new))
PY

# Sail Lean-backend bugs, fixed in the output.
python3 "$REPO_ROOT/tools/fix_lean_x86.py" "$OUT"
echo "installed $OUT"
