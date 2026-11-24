import SafeJIT.X86.Jit.Intf.Emitter
import SafeJIT.X86.Sep.Intf.Runtime

/-! # The `struct J` of `jit_compile`

`xjSt j pmp s` holds the whole compiler state `s : Jit.JS` in the x86 `struct J` at `j`:

| field | offset | |
|---|---|---|
| `fn` | 0 | (not part of `xjSt`) |
| `buf`, `len`, `cap` | 8, 16, 20 | `xjBuf j s.buf` |
| `pc_map` | 24 | `xjPcMap` |
| `fix`, `nfix`, `cap_fix` | 32, 40, 44 | `xjFix` |
| `deopt_exit`, `epilogue` | 48, 52 | `xjDE` |
| `guards[64]`, `nguards`, `nguards_total` | 56, 312, 316 | `xjGuards` |
| `stype`, `ssrc`, `ltype` | 320, 328, 336 | `xjTypes` |
| `failed` | 344 | `xjFailed` |
| `lf`, `nf`, `head`, `falls` | 352, 360, 368, 376 | (`xjLoop`, in `Intf/XGenW`) |
| `virt`, `pb`, `pkind`, `parg`, `spb`, `spk[4]`, `spa[4]` | 377, 380, 384, 392, 400, 404, 408 | (`xjVirt`, in `Intf/XGenW`) |

The padding bytes `345 … 351` and `378`, `379` are not part of `xjSt` (nor of `xjLoop`/`xjVirt`). `xjBuf j s.buf` is a separate conjunct,
so the buffer-only emitter specs (`Jit/Intf/Emitter`, `Jit/Intf/Helpers`) compose by framing.

`xjOs os` is the part of the runtime world the emitters need (for `xrealloc`): `jit_compile`
keeps the function body (its type feedback) out of it while compiling. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- `int`s as little-endian bytes. -/
def xjI32 (ws : List (BitVec 32)) : List Byte := ws.flatMap (bytesOf 4)

/-- The words of the `fix` array. -/
def xjFixW (F : List (Nat × Nat)) : List (BitVec 32) :=
  F.flatMap fun p => [BitVec.ofNat 32 p.1, BitVec.ofNat 32 p.2]

/-- The invariant of the abstract types: lengths, byte-sized types, and `ssrc` entries that are
`-1` or index `ltype`. -/
def xjTyInv (st : List Nat) (ss : List Int) (lt : List Nat) : Prop :=
  ss.length = st.length ∧ st.length < 2 ^ 28 ∧ 1 ≤ lt.length ∧ lt.length < 2 ^ 28 ∧
  (∀ t ∈ st, t < 256) ∧ (∀ t ∈ lt, t < 256) ∧ (∀ s ∈ ss, -1 ≤ s ∧ s < lt.length)

variable [G : EngineGS]

/-- The allocator part of the runtime world (what `xrealloc` needs). -/
def xjOs (os : OS) : IP := iprop(osIs os ∗ stdStreams os ∗ errno ∗ allocInv)

/-- `pc_map` (one `int` per bytecode byte) at `p`. -/
def xjPcMap (j p : Addr) (P : List Int) : IP := iprop(ptsN (j + 24#64) (.own 1) rwPerm 8 p ∗
  mblock p (4 * P.length) (xjI32 (P.map (BitVec.ofInt 32))))

/-- `fix`, `nfix`, `cap_fix`: a growable array of `(at, target_pc)` pairs. -/
def xjFix (j : Addr) (F : List (Nat × Nat)) : IP := iprop(∃ (p : Addr) (cap : Nat),
  ⌜cap ≤ max 64 (2 * F.length) ∧ F.length < 2 ^ 27 ∧ ∀ f ∈ F, f.1 < 2 ^ 31 ∧ f.2 < 2 ^ 31⌝ ∗
  ptsN (j + 32#64) (.own 1) rwPerm 8 p ∗ ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 F.length) ∗
  ptsN (j + 44#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ gbuf p (8 * cap) (xjI32 (xjFixW F)))

/-- `deopt_exit` and `epilogue`. -/
def xjDE (j : Addr) (de ep : Nat) : IP := iprop(ptsN (j + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 de) ∗
  ptsN (j + 52#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ep))

/-- `guards`, `nguards` and `nguards_total`. -/
def xjGuards (j : Addr) (gs : List Nat) (tot : Nat) : IP := iprop(∃ vs : List (BitVec 32),
  ⌜gs.length ≤ 64 ∧ vs.length = 64 ∧ vs.take gs.length = gs.map (BitVec.ofNat 32)⌝ ∗
  bytesAt (j + 56#64) rwPerm (xjI32 vs) ∗ ptsN (j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 gs.length) ∗
  ptsN (j + 316#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 tot))

/-- `stype`, `ssrc` and `ltype`. -/
def xjTypes (j : Addr) (st : List Nat) (ss : List Int) (lt : List Nat) : IP :=
  iprop(∃ ps pq pl : Addr, ⌜xjTyInv st ss lt⌝ ∗
    ptsN (j + 320#64) (.own 1) rwPerm 8 ps ∗ ptsN (j + 328#64) (.own 1) rwPerm 8 pq ∗
    ptsN (j + 336#64) (.own 1) rwPerm 8 pl ∗ mblock ps st.length (st.map (BitVec.ofNat 8)) ∗
    mblock pq (4 * ss.length) (xjI32 (ss.map (BitVec.ofInt 32))) ∗
    mblock pl lt.length (lt.map (BitVec.ofNat 8)))

/-- `failed`. -/
def xjFailed (j : Addr) (b : Bool) : IP :=
  ptsN (j + 344#64) (.own 1) rwPerm 1 (if b then (1 : BitVec (8 * 1)) else 0)

/-- The compiler state `s` in the `struct J` at `j`, with `pc_map` at `pmp` (which
`jit_compile` caches in a register). The targets of the fixups index `pc_map` (the final
fixup loop reads `pc_map[target_pc]`). -/
def xjSt (j pmp : Addr) (s : Jit.JS) : IP :=
  iprop(⌜∀ x ∈ s.fix, x.2 < s.pcMap.length⌝ ∗ xjBuf j s.buf ∗ xjPcMap j pmp s.pcMap ∗ xjFix j s.fix ∗ xjDE j s.deoptExit s.epilogue ∗
    xjGuards j s.guards s.nguardsTotal ∗ xjTypes j s.stype s.ssrc s.ltype ∗ xjFailed j s.failed)

end SafeJIT.X86.Sep
