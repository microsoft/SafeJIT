import SafeJIT.Holds
import SafeJIT.RV.Jit.Intf.Dispatch

/-! The interface of `SafeJIT.Jit.Enter`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-!
# Entering JIT code: `jit_has_entry` and `jit_enter`
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## The `pc_map` of the compiled code -/

variable [G : EngineGS] [HG : HeapGS]

/-! ## `jit_has_entry` -/

omit HG in
/-- `jit_has_entry(jc, pc)` (`40007f84`): nonzero only at an entry. -/
spec_theorem jit_has_entry_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {p : Addr} {fi : FnInfo} {pc : Nat}
    (hx0 : x 0 = 0) (hpc : x 11 = BitVec.ofNat 64 pc) (hl : pc < fi.fc.len) :
    ⊢ textCode -∗ jitCode p fi (x 10) -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ (⌜x' 10 = 0⌝ ∨ jitEntry p fi (x 10) pc) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_has_entry#64, x, f⟩) {{ Φ }}

/-! ## `jit_enter` -/

/-- `jit_enter(jc, f, pc)` (`40007fa0`): run the JIT code from `pc`. -/
spec_theorem jit_enter_spec {x f : Nat → BitVec 64} {nj d : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
    {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    {Bl : Addr} {rs : List (BitVec 64)} :
    ⌜x 0 = 0 ∧ x 3 = gpAddr ∧ (x 2).toNat % 16 = 0 ∧ 8 * (jeW + vcW nj (d + 1)) ≤ (x 2).toNat ∧
      nj ≤ 1000 ∧ d < 20000 ∧ x 12 = BitVec.ofNat 64 pc ∧ a.toNat % 8 = 0 ∧ (x 11).toNat % 8 = 0 ∧
      a.toNat + 8 * (ls.length + st.length + n) = E.toNat ∧
      fi.fc.nlocals + fi.fc.maxStack ≤ ls.length + st.length + n ∧
      Bl.toNat % 8 = 0 ∧ Bl.toNat + 8 * rs.length = a.toNat ∧ Bl.toNat + 0x800000 = E.toNat⌝ -∗
    □ rtCtx pm -∗ □ Φ 1 -∗ □ vmRo E ob -∗ ▷ VC -∗ objAt p (.fn fi) -∗ jitCode p fi (x 10) -∗
    (⌜pc = 0⌝ ∨ (jitEntry p fi (x 10) pc ∗ ⌜fi.tgts.getD pc 0 ≠ 0⌝)) -∗ frameAt (x 11) p fi a pc ls st n -∗
    vstk Bl rs -∗ slots (x 2 - BitVec.ofNat 64 (8 * (jeW + vcW nj (d + 1)))) (jeW + vcW nj (d + 1)) -∗
    vmWorld nj (d + 1) -∗
    (∀ (HG' : HeapGS) x' f', ⌜Clobbers x x' callerSaved ∧ FKeep f f'⌝ -∗ epT HG HG' rs -∗
      vstk (HG := HG') Bl rs -∗
      slots (x 2 - BitVec.ofNat 64 (8 * (jeW + vcW nj (d + 1)))) (jeW + vcW nj (d + 1)) -∗
      vmWorld (HG := HG') nj (d + 1) -∗
      ((⌜x' 10 = 0⌝ ∗ ptsN (x 11) (.own 1) rwPerm 8 p ∗
          ptsN (x 11 + 8) (.own 1) rwPerm 8 a ∗ anyBytes (x 11 + 16) 8 ∗
          (∃ r : BitVec 64, ptsN (x 11 + 24) (.own 1) rwPerm 8 r ∗ □ valOk (HG := HG') r ∗
            ⌜Bc.Returns fi.fc fi.consts ⟨pc, ls, st⟩ r⌝) ∗
          slots a (ls.length + st.length + n)) ∨
        (⌜x' 10 = 1⌝ ∗ ∃ pc' ls' st' n', ⌜pc' < fi.fc.len ∧ ls'.length + st'.length + n' =
          ls.length + st.length + n ∧
          Bc.Steps fi.fc fi.consts ⟨pc, ls, st⟩ ⟨pc', ls', st'⟩⌝ ∗ frameAt (HG := HG') (x 11) p fi a pc' ls' st' n')) -∗
      WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }}) -∗
    WP (AExpr.run ⟨&jit_enter#64, x, f⟩) {{ Φ }}

end SafeJIT.Jit
