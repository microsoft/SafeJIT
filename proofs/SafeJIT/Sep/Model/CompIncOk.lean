import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompPPLoop
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.CompIncOk`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

omit LY J in
theorem lvC_nl {e e' : Em} {kd : BitVec 32} {i : Nat} (h : LvC e kd i) (hn : e'.nlocals = e.nlocals) :
    LvC e' kd i := by
  obtain ⟨a, b, c, d⟩ := h
  exact ⟨a, b, fun k => hn ▸ c k, d⟩
omit LY J in
theorem dup_last (e : Em) : ¬ ((e.emitIns Op.DUP 1 2 []).byte ((e.emitIns Op.DUP 1 2 []).len - 1) = Op.INC ∨
    (e.emitIns Op.DUP 1 2 []).byte ((e.emitIns Op.DUP 1 2 []).len - 1) = Op.DEC) := by
  rw [eI_len, eI_byte _ (by decide)]; simp [Op.DUP, Op.INC, Op.DEC]
omit LY J in
theorem dep_new {e : Em} {opn : List (Nat × Nat)} {op po pu : Nat} {args : List (BitVec 8)} (hI : e.Inv opn) :
    0 ≤ (e.emitIns op po pu args).dep e.len := by
  rw [eI_dep _ hI.1 (by have := hI.2.2.2.1; have := hI.2.2.2.2.1; omega), if_neg (Nat.lt_irrefl _), if_pos rfl]
  omega
omit LY J in
theorem dep_old {e : Em} {opn : List (Nat × Nat)} {op po pu : Nat} {args : List (BitVec 8)} (hI : e.Inv opn)
    {q : Nat} (hq : q < e.len) : (e.emitIns op po pu args).dep q = e.dep q := by
  rw [eI_dep _ hI.1 (by have := hI.2.2.2.1; have := hI.2.2.2.2.1; omega), if_pos hq]
omit LY J in
theorem dep3 {A : Em} {opn : List (Nat × Nat)} {o1 o2 o3 p1 p2 p3 q1 q2 q3 : Nat} (I1 : A.Inv opn)
    (I2 : (A.emitIns o1 p1 q1 []).Inv opn) (I3 : ((A.emitIns o1 p1 q1 []).emitIns o2 p2 q2 []).Inv opn) :
    0 ≤ (((A.emitIns o1 p1 q1 []).emitIns o2 p2 q2 []).emitIns o3 p3 q3 []).dep
        ((((A.emitIns o1 p1 q1 []).emitIns o2 p2 q2 []).emitIns o3 p3 q3 []).len - 3) ∧
      0 ≤ (((A.emitIns o1 p1 q1 []).emitIns o2 p2 q2 []).emitIns o3 p3 q3 []).dep
        ((((A.emitIns o1 p1 q1 []).emitIns o2 p2 q2 []).emitIns o3 p3 q3 []).len - 2) ∧
      0 ≤ (((A.emitIns o1 p1 q1 []).emitIns o2 p2 q2 []).emitIns o3 p3 q3 []).dep
        ((((A.emitIns o1 p1 q1 []).emitIns o2 p2 q2 []).emitIns o3 p3 q3 []).len - 1) := by
  have l1 : (A.emitIns o1 p1 q1 []).len = A.len + 1 := by rw [eI_len]; rfl
  have l2 : ((A.emitIns o1 p1 q1 []).emitIns o2 p2 q2 []).len = A.len + 2 := by rw [eI_len, l1]; rfl
  rw [eI_len, l2, show A.len + 2 + 1 + [].length - 3 = A.len by simp,
    show A.len + 2 + 1 + [].length - 2 = (A.emitIns o1 p1 q1 []).len by simp [l1],
    show A.len + 2 + 1 + [].length - 1 = ((A.emitIns o1 p1 q1 []).emitIns o2 p2 q2 []).len by simp [l2]]
  refine ⟨?_, ?_, dep_new I3⟩
  · rw [dep_old I3 (by omega), dep_old I2 (by omega)]; exact dep_new I1
  · rw [dep_old I3 (by rw [l2, l1]; omega)]; exact dep_new I2
omit LY J in
open Classical in
/-- `emit_pop` after `DUP; SET x` applies its second peephole. -/
theorem pop_dupset {e0 e1 : Em} {opn : List (Nat × Nat)} {k sop : Nat} {args : List (BitVec 8)}
    (h : ExprOk e0 ((e1.emitIns Op.DUP 1 2 []).emitIns sop 1 0 args) opn k) (hk : 1 ≤ k) (hs : IsSet sop)
    (hb : e1.barrier ≤ e1.len) (h2 : 2 ≤ e1.len) (hnt : e1.byte (e1.len - 2) ≠ Op.TONUM)
    (hdl : e1.depth.length = e1.len)
    (hd : 0 ≤ e1.dep (e1.len - 3) ∧ 0 ≤ e1.dep (e1.len - 2) ∧ 0 ≤ e1.dep (e1.len - 1)) :
    ExprOk e0 ((e1.emitIns Op.DUP 1 2 []).emitIns sop 1 0 args).emitPop opn (k - 1) := by
  have hs256 : sop < 256 := by rcases hs with rfl | rfl <;> decide
  have hlen : (e1.emitIns Op.DUP 1 2 []).len = e1.len + 1 := by rw [eI_len]; rfl
  have hby : ∀ q, q < e1.len → ((e1.emitIns Op.DUP 1 2 []).emitIns sop 1 0 args).byte q = e1.byte q := by
    intro q hq
    rw [eI_byte _ hs256, if_pos (by omega), eI_byte _ (by decide), if_pos hq]
  have hbd : ((e1.emitIns Op.DUP 1 2 []).emitIns sop 1 0 args).byte e1.len = Op.DUP := by
    rw [eI_byte _ hs256, if_pos (by omega), eI_byte _ (by decide), if_neg (by omega), if_pos rfl]
  have hbs : ((e1.emitIns Op.DUP 1 2 []).emitIns sop 1 0 args).byte (e1.len + 1) = sop := by
    rw [eI_byte _ hs256, if_neg (by omega), if_pos hlen.symm]
  have hlo : ((e1.emitIns Op.DUP 1 2 []).emitIns sop 1 0 args).lastOp = ((e1.len + 1 : Nat) : Int) := by
    rw [← hlen]; simp [emitIns_eq]
  have hpo : ((e1.emitIns Op.DUP 1 2 []).emitIns sop 1 0 args).prevOp = (e1.len : Int) := by
    simp [emitIns_eq, len]
  have hba : ((e1.emitIns Op.DUP 1 2 []).emitIns sop 1 0 args).barrier = e1.barrier := by
    simp [emitIns_eq]
  have hP1 : ¬ ((e1.emitIns Op.DUP 1 2 []).emitIns sop 1 0 args).P1 := by
    rintro ⟨l, hl, -, -, -, ht, -⟩
    rw [hlo] at hl
    have : l = e1.len + 1 := by omega
    subst this
    rw [show e1.len + 1 - 3 = e1.len - 2 by omega, hby _ (by omega)] at ht
    exact hnt ht
  have hP2 : ((e1.emitIns Op.DUP 1 2 []).emitIns sop 1 0 args).P2 :=
    ⟨e1.len, hpo, by rw [hlo]; simp, hbd, by rw [hba]; exact hb, by rw [hbs]; exact hs⟩
  rw [emitPop_p2 hP1 hP2 hpo]
  obtain ⟨X, I, hsp, hn, -⟩ := h
  obtain ⟨I', X', hsp'⟩ := Em.peep2_inv _ I hpo (by rw [hlo]; simp) hbd (by rw [hba]; exact hb)
    (by rw [hbs]; exact hs)
  refine ⟨X.trans X', I', by rw [hsp', hsp]; omega, by rw [← hn]; rfl, Or.inl ?_⟩
  intro l hl h3 _ _ _ _ _
  have hl' : l = e1.len := by simp [peep2] at hl; omega
  subst hl'
  have hdq : ∀ q, q < e1.len →
      (((e1.emitIns Op.DUP 1 2 []).emitIns sop 1 0 args).peep2 e1.len).dep q = e1.dep q := by
    intro q hq
    have hq' : q < e1.depth.length := by omega
    simp only [peep2, dep, emitIns_eq, List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt (by omega),
      List.getElem?_append_left hq']
  rw [hdq _ (by omega), hdq _ (by omega), hdq _ (by omega)]; exact hd

end SafeJIT.Sep
