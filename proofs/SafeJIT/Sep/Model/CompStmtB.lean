import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompPPIPost
import SafeJIT.Sep.Model.CompStmtDef
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.CompStmtB`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS] [HG : HeapGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em
omit LY J in
omit G HG in
/-- `emitPop_inv`, with the length bound taken from the result. -/
theorem Em.emitPop_inv' {e : Em} {opn : List (Nat × Nat)} (hI : e.Inv opn) (hps : e.PopSafe)
    (hsp : 1 ≤ e.sp) (hL : e.emitPop.len ≤ 65535) :
    e.emitPop.Inv opn ∧ e.Ext e.emitPop ∧ e.emitPop.sp = e.sp - 1 := by
  by_cases h : e.len + 1 ≤ 65535
  · exact e.emitPop_inv hI hps hsp h
  rcases Classical.em e.P1 with h1 | h1
  · unfold emitPop; rw [if_pos h1]
    obtain ⟨l, hl, h3, hb, hset, htn, hdup, hinc⟩ := h1
    rw [hl, Int.toNat_natCast]
    exact e.peep1_inv hI hps hl h3 hb hset htn hdup hinc
  rcases Classical.em e.P2 with h2 | h2
  · unfold emitPop; rw [if_neg h1, if_pos h2]
    obtain ⟨p, hp, hl, hdup, hb, hset⟩ := h2
    rw [hp, Int.toNat_natCast]
    exact e.peep2_inv hI hp hl hdup hb hset
  exfalso
  unfold emitPop at hL; rw [if_neg h1, if_neg h2] at hL
  simp [emitIns_eq, len] at hL; simp [len] at h; omega
omit LY J in
open Classical in
omit G HG in
theorem emitPop_nl (e : Em) : e.emitPop.nlocals = e.nlocals := by
  unfold emitPop; split
  · rfl
  split
  · rfl
  exact emitIns_nl _ _ _ _ _
omit LY J in
omit G HG in
theorem StE.refl {e : Em} {B : List (Nat × Nat)} {L : List Lp} (hI : e.Inv (B ++ chOpn L e.sp)) :
    StE e e B L L := ⟨Ext.refl e, rfl, hI, rfl⟩
omit LY J in
omit G HG in
theorem StE.trans {e e' e'' : Em} {B : List (Nat × Nat)} {L L' L'' : List Lp}
    (h1 : StE e e' B L L') (h2 : StE e' e'' B L' L'') : StE e e'' B L L'' :=
  ⟨h1.1.trans h2.1, h2.2.1.trans h1.2.1, by rw [← h1.2.1]; exact h2.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
omit LY J in
omit HG in
theorem lpChain_cons (p : Addr) (l : Lp) (L : List Lp) : lpChain p (l :: L) ⊣⊢
    ⌜p = l.a ∧ p ≠ 0 ∧ p.toNat % 8 = 0 ∧ (l.ct.isSome → l.co = [])⌝ ∗
      ∃ nx : Addr, ptsN p (.own 1) rwPerm 8 nx ∗ ptsN (p + 8#64) (.own 1) rwPerm 4 (ctBv l.ct) ∗
        (∃ w : BitVec 32, ptsN (p + 12#64) (.own 1) rwPerm 4 w) ∗ plAt (p + 16#64) (pl32 l.br) ∗
        plAt (p + 32#64) (pl32 l.co) ∗ lpChain nx L := .rfl
omit LY J in
omit HG in
theorem lpAt_eq (s : Addr) (L : List Lp) : lpAt s L ⊣⊢
    ∃ h : Addr, ptsN (s + 24672#64) (.own 1) rwPerm 8 h ∗ lpChain h L := .rfl
omit LY J in
omit G HG in
theorem jb_eq (e : Em) (t : Nat) : (e.jumpBack t).len = e.len + 3 ∧ (e.jumpBack t).sp = e.sp ∧
    (e.jumpBack t).nconsts = e.nconsts ∧ (e.jumpBack t).nlocals = e.nlocals := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Em.jumpBack, Em.emitIns_eq, Em.len, Em.u16b]
omit LY J in
omit G HG in
@[simp] theorem jb_ni (e : Em) (t : Nat) : (e.jumpBack t).nics = e.nics := by
  simp [Em.jumpBack, Em.emitIns_eq]

end SafeJIT.Sep
