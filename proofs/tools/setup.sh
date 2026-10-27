#!/usr/bin/env bash
# Install everything needed to build `juicy` and check the proofs, from scratch,
# on Ubuntu/Debian (tested on Ubuntu 24.04). Idempotent: rerunning skips the
# steps that are already done.
#
#   proofs/tools/setup.sh            # deps, patched sail, model regen, lake build
#   SKIP_BUILD=1 proofs/tools/setup.sh   # everything except the final `lake build`
#
# Steps:
#   1. apt packages: the riscv64 cross toolchain and qemu-user (to build/run
#      juicy), opam and the C libraries sail needs, and z3 (sail's type
#      checker shells out to it).
#   2. elan, which installs the Lean toolchain pinned in proofs/lean-toolchain.
#   3. The opam switch `lean-xv6` (OCaml 5.2.1) and, in it, sail 0.20.2 from
#      rems-project/sail 5745ea9e with the Lean short-circuit fix cherry-picked
#      (see the header of .machcsl-fd/tools/regen_sail_model.sh for why the
#      unpatched sail must not be used). Built under $SAIL_HOME.
#   4. tools/regen_model_fd.sh: clone xv6iris into proofs/.machcsl-fd and
#      regenerate its Sail model with the F/D instructions.
#   5. `lake build` (the first build compiles MachCSL and the model, ~45
#      CPU-minutes).
set -euo pipefail

PROOFS="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
SAIL_HOME="${SAIL_HOME:-${XDG_CACHE_HOME:-$HOME/.cache}/juicy-sail}"
SWITCH=lean-xv6
OCAML=ocaml-base-compiler.5.2.1
SAIL_BASE=5745ea9e5369ab4fc51de6f8b773dd8ebc323357
SAIL_FIX_REPO=https://github.com/zeldovich/sail
SAIL_FIX=3c03fced20edb79f9c0d9fd4cfa16862f58f0464
JOBS="${JOBS:-$(nproc)}"

step() { printf '\n==> %s\n' "$*"; }

# --- 1. system packages --------------------------------------------------------
step "apt packages"
PKGS=(git curl ca-certificates build-essential m4 pkg-config unzip bubblewrap
  libgmp-dev zlib1g-dev opam z3 python3
  gcc-riscv64-linux-gnu binutils-riscv64-linux-gnu qemu-user)
missing=()
for p in "${PKGS[@]}"; do
  dpkg-query -W -f='${Status}' "$p" 2>/dev/null | grep -q "install ok installed" || missing+=("$p")
done
if [ ${#missing[@]} -gt 0 ]; then
  SUDO=; [ "$(id -u)" -eq 0 ] || SUDO=sudo
  $SUDO apt-get update -q
  $SUDO apt-get install -y -q "${missing[@]}"
fi

# --- 2. Lean ------------------------------------------------------------------
step "elan / Lean"
export PATH="$HOME/.elan/bin:$PATH"
if ! command -v elan >/dev/null; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh |
    sh -s -- -y --default-toolchain none
fi
(cd "$PROOFS" && lean --version)

# --- 3. opam switch and the patched sail -----------------------------------
step "opam switch $SWITCH"
[ -d "${OPAMROOT:-$HOME/.opam}" ] || opam init -y -q --bare --disable-sandboxing
opam switch list --short | grep -qx "$SWITCH" ||
  opam switch create -y "$SWITCH" "$OCAML" -j "$JOBS"
eval "$(opam env --switch="$SWITCH" --set-switch)"

step "patched sail in $SAIL_HOME/sail-sc"
mkdir -p "$SAIL_HOME"
SAIL_SRC="$SAIL_HOME/sail-sc"
if [ ! -x "$SAIL_SRC/_inst/bin/sail" ]; then
  if [ ! -d "$SAIL_SRC" ]; then
    git clone -q https://github.com/rems-project/sail "$SAIL_SRC"
    git -C "$SAIL_SRC" fetch -q "$SAIL_FIX_REPO" "$SAIL_FIX"
    git -C "$SAIL_SRC" checkout -q -b lean-sc-pin "$SAIL_BASE"
    git -C "$SAIL_SRC" -c user.name=setup -c user.email=setup@localhost cherry-pick "$SAIL_FIX"
  fi
  (cd "$SAIL_SRC" &&
    opam install -y --deps-only . -j "$JOBS" &&
    dune build --release -j "$JOBS" &&
    dune install --prefix "$PWD/_inst")
fi
export PATH="$SAIL_SRC/_inst/bin:$PATH"
sail --version | grep -q lean-sc-pin || { echo "error: wrong sail on PATH: $(sail --version)" >&2; exit 1; }
sail --version

# --- 4. the Sail model with F/D --------------------------------------------
step "regenerate the model (.machcsl-fd)"
SAIL_RISCV_DIR="$SAIL_HOME/sail-riscv" "$PROOFS/tools/regen_model_fd.sh"

# --- 5. build ------------------------------------------------------------------
if [ -z "${SKIP_BUILD:-}" ]; then
  step "lake build"
  (cd "$PROOFS" && lake build)
fi

step "done"
echo "Add Lean to your PATH:  export PATH=\$HOME/.elan/bin:\$PATH"
