import SafeJIT.Holds
import SafeJIT.Sep.Intf.CompStmtF

/-! The interface of `SafeJIT.Sep.CompFin`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! # `finish_function`: freezing a function's code into a heap object -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
open Em

/-- The fields of a fresh, zeroed `Function` at `p` named `nm`, with `np` parameters. -/
def fnFresh (p nm : Addr) (np : Nat) : IP := iprop(
  ⌜p.toNat % 16 = 0 ∧ 16 ≤ p.toNat⌝ ∗
  (∃ w : BitVec 32, ptsN p (.own 1) rwPerm 4 w) ∗
  (∃ (pn : Perm) (sn : List Byte), ⌜pn.r = true ∧ nm ≠ 0 ∧ sn.length < 2 ^ 32⌝ ∗
    ptsN (p + 8#64) (.own 1) rwPerm 8 nm ∗ □ cstrQ nm .discard pn sn) ∗
  ptsN (p + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 np) ∗
  (∃ w : BitVec 32, ptsN (p + 20#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 32, ptsN (p + 24#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 64, ptsN (p + 32#64) (.own 1) rwPerm 8 w) ∗
  (∃ w : BitVec 32, ptsN (p + 40#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 64, ptsN (p + 48#64) (.own 1) rwPerm 8 w) ∗
  (∃ w : BitVec 32, ptsN (p + 56#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 64, ptsN (p + 64#64) (.own 1) rwPerm 8 w) ∗
  (∃ w : BitVec 64, ptsN (p + 72#64) (.own 1) rwPerm 8 w) ∗
  (∃ w : BitVec 64, ptsN (p + 80#64) (.own 1) rwPerm 8 w) ∗
  (∃ w : BitVec 32, ptsN (p + 88#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 32, ptsN (p + 92#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 32, ptsN (p + 96#64) (.own 1) rwPerm 4 w) ∗
  ptsN (p + 104#64) (.own 1) rwPerm 8 0#64 ∗
  (∃ w : BitVec 8, ptsN (p + 112#64) (.own 1) rwPerm 1 w) ∗
  (∃ w : BitVec 64, ptsN (p + 120#64) (.own 1) rwPerm 8 w) ∗
  (∃ w : BitVec 32, ptsN (p + 128#64) (.own 1) rwPerm 4 w))
/-- The `FnState` fields that `finish_function` hands back (their contents no longer matter). -/
def fsShell (s : Addr) : IP := iprop(
  (∃ w : BitVec 64, ptsN (s + 16#64) (.own 1) rwPerm 8 w) ∗
  (∃ w : BitVec 32, ptsN (s + 24#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 32, ptsN (s + 28#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 64, ptsN (s + 32#64) (.own 1) rwPerm 8 w) ∗
  (∃ w : BitVec 64, ptsN (s + 40#64) (.own 1) rwPerm 8 w) ∗
  (∃ w : BitVec 32, ptsN (s + 48#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 32, ptsN (s + 52#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 8, ptsN (s + 56#64) (.own 1) rwPerm 1 w) ∗
  (∃ w : BitVec 64, ptsN (s + 64#64) (.own 1) rwPerm 8 w) ∗
  (∃ w : BitVec 32, ptsN (s + 72#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 32, ptsN (s + 76#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 32, ptsN (s + 24680#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 32, ptsN (s + 24684#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 32, ptsN (s + 24688#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 64, ptsN (s + 24696#64) (.own 1) rwPerm 8 w) ∗
  (∃ w : BitVec 32, ptsN (s + 24704#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 32, ptsN (s + 24708#64) (.own 1) rwPerm 4 w))
omit G HG in
theorem lo32_sext_inc (a : BitVec 32) :
    BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (a.signExtend 64 + 1#64))) =
      a + 1#32 := by bv_decide
/-- The native stack (in words) `finish_function` needs: its frame and `disasm_function`'s
(`dfW 0`, which covers `emit_const`'s). -/
def ffW : Nat := 32240
/-- The continuation of `finish_function`: `a0` is the function object `p`, now in the heap. -/
abbrev ffK (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa s p : Addr) (ls : List Loc) (nl : Nat) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FKeep f f' ∧ x' 10 = p⌝ -∗ □ valOk (objTag ||| p) -∗
    slots (x 2 - BitVec.ofNat 64 (8 * ffW)) ffW -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
    ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ ptsN (s + 8#64) (.own 1) rwPerm 8 p -∗
    lcAt s ls nl -∗ fsShell s -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
/-- `finish_function(c)` (`40003108`): emit `return undefined`, then publish the function (and
print its bytecode if `opt.dump_bytecode` is set). -/
spec_theorem finish_function_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s p nm : Addr} {e : Em} {cs : List (BitVec 64)} {ls : List Loc} {np : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * ffW ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (hI : e.Inv []) (hn : e.nconsts = cs.length) (hnp : np ≤ e.nlocals) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - BitVec.ofNat 64 (8 * ffW)) ffW -∗
      rtWorld -∗ globalsInv -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ ptsN (s + 8#64) (.own 1) rwPerm 8 p -∗
      emAt s e -∗ csAt s cs e.nics -∗ lcAt s ls e.nlocals -∗ fnFresh p nm np -∗
      ffK x f Φ fa s p ls e.nlocals -∗
      WP (AExpr.run ⟨&finish_function#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
