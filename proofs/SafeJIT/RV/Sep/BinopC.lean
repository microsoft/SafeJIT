/-
`rt_binop`'s relational handlers (`<`, `<=`, `>`, `>=`).
-/
import SafeJIT.RV.Sep.Intf.BinopC
import SafeJIT.RV.Sep.Intf.BinopE
import SafeJIT.RV.Sep.Intf.BinopA

set_option linter.unusedSectionVars false

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [Holds SafeJIT.Sep.bo_ret.Stmt]
variable [Holds SafeJIT.Sep.memcmp_spec.Stmt]
variable [Holds SafeJIT.Sep.to_number_spec.Stmt]
variable [HG : HeapGS]

omit G HG in
theorem sext_toNat {a : Nat} (ha : a < 2 ^ 31) : ((BitVec.ofNat 32 a).signExtend 64).toNat = a := by
  have : ∀ v : BitVec 32, v.toNat < 2 ^ 31 → (v.signExtend 64).toNat = v.toNat := fun v hv => by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false (by
      rw [BitVec.msb_eq_decide]; simp; omega)]; simp; have := v.isLt; omega
  rw [this _ (by simp; omega)]; simp; omega

omit G HG in
theorem ctB_pq (o : Nat) (h : 19 ≤ o ∧ o ≤ 22) (p q : Bool) :
    ctB (BitVec.ofNat 64 o) (BitVec.signExtend 64
      (BitVec.extractLsb' 0 32 (if p = true then 1#64 else 0#64) -
        BitVec.extractLsb' 0 32 (if q = true then 1#64 else 0#64))) =
      if o = 19 then (q && !p) else if o = 20 then (!p || q) else if o = 21 then (p && !q) else (p || !q) := by
  rcases (by omega : o = 19 ∨ o = 20 ∨ o = 21 ∨ o = 22) with rfl | rfl | rfl | rfl <;>
    cases p <;> cases q <;> decide
omit G HG in
/-- The comparison tail's boolean for the doubles of integers is their comparison. -/
theorem ctB_cmp (hF : Bc.FpExact) {o : BitVec 64} {m n : Int} {c : Bool} (hm : Bc.Exact53 m) (hn : Bc.Exact53 n)
    (hr : 19 ≤ o.toNat ∧ o.toNat ≤ 22) (hc : Bc.cmpZ o.toNat m n = some c) :
    ctB o (BitVec.signExtend 64
      (BitVec.extractLsb' 0 32 (if (riscv_f64Lt (Bc.dblOfInt n) (Bc.dblOfInt m)).2 = true
          then 1#64 else 0#64) -
        BitVec.extractLsb' 0 32 (if (riscv_f64Lt (Bc.dblOfInt m) (Bc.dblOfInt n)).2 = true
          then 1#64 else 0#64))) = c := by
  rw [hF.lt _ _ hn hm, hF.lt _ _ hm hn]
  have e : o = BitVec.ofNat 64 o.toNat := by simp
  rw [e, ctB_pq _ hr]
  rcases (by omega : o.toNat = 19 ∨ o.toNat = 20 ∨ o.toNat = 21 ∨ o.toNat = 22) with h | h | h | h <;>
    simp only [Bc.cmpZ, h] at hc ⊢ <;> simp at hc ⊢ <;> subst hc <;>
    by_cases h1 : m < n <;> by_cases h2 : n < m <;> simp [h1, h2] <;> omega
omit G HG in
/-- The double of an integer is not `NaN`. -/
theorem cmp_nan (hF : Bc.FpExact) {m : Int} {d z : BitVec 64}
    (h : (if (riscv_f64Eq d d).snd = true then 1#64 else 0#64) = z) (hz : z = 0)
    (hd : d = Bc.dblOfInt m) (he : Bc.Exact53 m) : False := by
  subst hd hz; rw [hF.eq _ _ he he] at h; simp at h
omit G HG in
theorem fsgnj_id (a : BitVec 64) : a &&& 9223372036854775808#64 ||| a &&& 9223372036854775807#64 = a := by
  bv_decide

set_option hygiene false in
/-- `CmpQ` of the numeric comparison's boolean. -/
local macro "bo_cP" : tactic => `(tactic| (
  have f8 : f2 8 = f1 10 := by
    rw [hf2 8 (by omega) (by omega) (by omega)]; simp only [updF, if_true]; rw [fsgnj_id]
  obtain ⟨e8, em⟩ := Bc.NumOf.fval (g := f2 8) hF hia
    (fun ha => by rw [f8, hn1 (by rw [hz10]; exact ha), hz10])
    (fun hl => by rw [f8, hd1 (by rw [hz10]; exact hl), hz10])
  obtain ⟨e2, en⟩ := Bc.NumOf.fval (g := f2 10) hF hib
    (fun ha => by rw [hn2 (by rw [hu10]; exact ha), hu10])
    (fun hl => by rw [hd2 (by rw [hu10]; exact hl), hu10])
  have hz0 : x2 0 = 0 := (hx2A 0 (by decide)).trans hx0
  first
  | exact absurd (cmp_nan hF hb1 hz0 e8 em) id
  | exact absurd (cmp_nan hF hb2 hz0 e2 en) id
  | (rw [hb8 rfl]; congr 1; subst hv; sl_simp; rw [e8, e2]; exact ctB_cmp hF em en hr hc)))

set_option hygiene false in
/-- At `40009478`/`400094a0` after restoring `fs0`: close via `bo_ctail`. -/
macro "bo_cfin" : tactic => `(tactic| (
  sl_regs v hv
  have hv8 : v 8 = x 10 := by subst hv; sl_simp; rw [hx28, h8]
  sl_fregs gv hgv
  have hfk : FKeep f gv := by
    subst hgv; intro r hr
    by_cases h8 : r = 8
    · subst h8; simp [updF]; exact hg 8 (by omega)
    · have e1 := hf1 r (by omega) (by omega) (by omega)
      have e2 := hf2 r (by omega) (by omega) (by omega)
      have n10 : r ≠ 10 := by omega
      have n11 : r ≠ 11 := by omega
      simp [updF, h8, n10, n11] at e1 e2 ⊢
      rw [e2, e1]; exact hg r hr
  iapply bo_ctail hx0 hgp hsp hsl (y := v) ⟨by subst hv; eclobu hx2A, by subst hv; sl_simp; exact hx22⟩ hfk
    (by first | exact Or.inl rfl | exact Or.inr rfl) (P := CmpQ (x 10) (x 11) (x 12))
    (fun b hb0 hb8 => ⟨isBoolV_boolV b, fun hr hF _ _ hia hib c hc => by rw [hv8] at hb8; bo_cP⟩) $$ Hc
  isplitl [HU H1 HS H7 H8 H9]
  · isplitl [HU]; · iexact HU
    isplitl [H1]; · iexists _; iexact H1
    iframe HS H7 H8 H9
  iframe HW HJ K
  iapply (bo_lo x nj hsl).2
  iframe Hlo
  iapply slots_mv (by rw [hu2]) $$ Hl))

set_option hygiene false in
/-- At `40009444` with `boM` intact: continue with `bo_cnum`. -/
macro "bo_tonum" : tactic => `(tactic| (
  sl_regs v hv
  iapply bo_cnum hx0 hgp hsp hsl hnj (y := v) ⟨by subst hv; eclobu hyA, by subst hv; sl_simp; exact hy2⟩ hg
    (by subst hv; sl_simp; exact h8) (by subst hv; sl_simp; exact h9) (by subst hv; sl_simp; exact h10) $$ HC HΦ Ha Hb Hm))

set_option hygiene false in
/-- At `40009478` after the string comparison, with `s2` restored: close via `bo_ctail`. -/
macro "bo_sfin" : tactic => `(tactic| (
  sl_regs v hv
  have h18 : v 18 = x 18 := by subst hv; sl_simp; exact hyA 18 (by decide)
  iapply bo_ctail hx0 hgp hsp hsl (y := v)
    ⟨clob_fix (by subst hv; eclobu hxA) h18, by subst hv; sl_simp; exact hx2⟩ hg
    (by first | exact Or.inl rfl | exact Or.inr rfl) (P := CmpQ (x 10) (x 11) (x 12))
    (fun b _ _ => ⟨isBoolV_boolV b, fun _ _ _ _ ha => absurd ha (hni _)⟩) $$ Hc
  isplitl [HU H1 HS1 HS2 HS3 HS4 H7 H8 H9]
  · isplitl [HU]; · iexact HU
    isplitl [H1]; · iexact H1
    isplitl [HS1 HS2 HS3 HS4]
    · isplitl [HS1]; · iexact HS1
      isplitl [HS2]; · iexact HS2
      isplitl [HS3]; · iexact HS3
      iexists _; iexact HS4
    iframe H7 H8 H9
  iframe Hl HW HJ K))

set_option hygiene false in
/-- At `4000d444` (`memcmp` of the two strings' bytes), through to `bo_ctail`. -/
macro "bo_mcmp" : tactic => `(tactic| (
  sl_regs z hz
  have hA := sext_toNat (a := csA.length) (by unfold maxStrLen at hla; omega)
  have hB := sext_toNat (a := csB.length) (by unfold maxStrLen at hlb; omega)
  have hz0 : z 0 = 0 := by subst hz; sl_simp; try exact hy0
  have hz10 : z 10 = (x 11 &&& ptrMask) + 8#64 := by subst hz; sl_simp
  have hz11 : z 11 = (x 12 &&& ptrMask) + 8#64 := by subst hz; sl_simp
  have hz12 : (z 12).toNat ≤ csA.length ∧ (z 12).toNat ≤ csB.length := by
    subst hz; sl_simp
    first
      | rw [sext_zext (by unfold maxStrLen at hlb; omega)]
      | rw [sext_zext (by unfold maxStrLen at hla; omega)]
    simp only [BitVec.lt_def, hA, hB] at hb5
    simp only [BitVec.toNat_ofNat]
    unfold maxStrLen at hla hlb; omega
  have hz2 : z 2 = x 2 - 80 := by subst hz; sl_simp; exact hy2
  have hzA : Clobbers x z (18 :: 1 :: 2 :: 8 :: 9 :: callerSaved) := by
    subst hz; eclobu (hyA.mono fun j hj => List.mem_cons_of_mem _ hj)
  iapply memcmp_spec z _ dqa dqb rwPerm rwPerm rfl rfl (csA ++ [0]) (csB ++ [0])
    (by simp; omega) (by simp; omega) hz0 Φ $$ Hc [Hba] [Hbb]
    [HU H1 HS1 HS2 HS3 HS4 H7 H8 H9 Hl HJ K HH HWc HretA HretB Hta Hla Htb Hlb]
  · rw [hz10]; iexact Hba
  · rw [hz11]; iexact Hbb
  iintro Hba Hbb %x' %hc
  rw [hz10] at *; rw [hz11] at *
  ihave HH := HretB $$ Htb Hlb Hbb HH
  ihave HH := HretA $$ Hta Hla Hba HH
  ihave HW := HWc $$ HH
  sl_ret hz
  have hxA : Clobbers x x' (18 :: 1 :: 2 :: 8 :: 9 :: callerSaved) := hzA.trans (hc.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (cmp_sub j hj))))))
  have hx2 : x' 2 = x 2 - 80 := by rw [hc 2 (by decide)]; exact hz2
  sl_step Hc
  sl_step Hc
  sl_cases hb6
  · sl_step Hc
    sl_step Hc
    bo_sfin
  · iterate 3 sl_step Hc
    sl_step Hc
    sl_step Hc
    bo_sfin))

section bo
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * boW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option maxHeartbeats 4000000 in
/-- The comparison's dispatch on the operator: a boolean from the sign of `a5`. -/
theorem bo_ctail {P : BitVec 64 → Prop} {y g : Nat → BitVec 64} {pc : Addr} (hy : BO x y) (hg : FKeep f g)
    (hpc : pc = &rt_binop+0x8c#64 ∨ pc = &rt_binop+0xb4#64)
    (hP : ∀ b : Bool, (pc = &rt_binop+0xb4#64 → b = false) → (pc = &rt_binop+0x8c#64 → b = ctB (y 8) (y 15)) →
      P (Bc.boolV b)) :
    ⊢ □ textCode -∗ boM x f nj Φ P -∗ WP (AExpr.run ⟨pc, y, g⟩) {{ Φ }} := by
  iintro #Hc Hm
  have hy2 := hy.2
  have hyA := hy.1
  have hy0 : y 0 = 0 := (hyA 0 (by decide)).trans hx0
  rcases hpc with rfl | rfl
  all_goals repeat' (first | bo_cret | sl_step Hc | sl_cases hb)

set_option maxHeartbeats 16000000 in
/-- The numeric comparison: `to_number` both sides, then compare (`NaN` gives `false`). -/
theorem bo_cnum {y g : Nat → BitVec 64} (hnj : nj ≤ 1000) (hy : BO x y) (hg : FKeep f g)
    (h8 : y 8 = x 10) (h9 : y 9 = x 12) (h10 : y 10 = x 11) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 11) -∗ □ valOk (x 12) -∗ boM x f nj Φ (CmpQ (x 10) (x 11) (x 12)) -∗
      WP (AExpr.run ⟨&rt_binop+0x58#64, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Ha #Hb ⟨⟨HU, ⟨%w1, H1⟩, HS, H7, H8, H9⟩, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  have hy2 := hy.2
  have hyA := hy.1
  have hy0 : y 0 = 0 := (hyA 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hyA 3 (by decide)).trans hgp
  have := tsW_ge nj
  ihave ⟨Hlo, Hl⟩ := (bo_lo x nj hsl).1 $$ Hl
  bo_tn2
  sl_step Hc
  sl_step Hc
  sl_cases hb1
  · sl_step Hc
    sl_step Hc
    bo_cfin
  sl_step Hc
  sl_step Hc
  sl_cases hb2
  · sl_step Hc
    sl_step Hc
    bo_cfin
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  bo_cfin

set_option maxHeartbeats 16000000 in

spec_holds bo_cmp := by
  iintro #HC #HΦ #Ha #Hb Hm
  ihave #Hc := rtCtx_text $$ HC
  have hy2 := hy.2
  have hyA := hy.1
  have hy0 : y 0 = 0 := (hyA 0 (by decide)).trans hx0
  have hm : ∀ v : BitVec 64, v &&& 18446744073709551615#64 >>> 16#6 = v &&& ptrMask := fun v => by
    unfold ptrMask; bv_decide
  iterate 4 sl_step Hc
  sl_cases hb1
  all_goals try (bo_tonum; done)
  rw [h11] at hb1
  have hni : ∀ m, ¬ Bc.NumOf (x 11) m := fun _ hm => by have := hm.lt; bv_decide
  ihave #Ha' := valOk_open _ $$ Ha
  icases Ha' with (%hn | %hs | ⟨%k, %ht, #Ho⟩)
  · exfalso; unfold IsNum at hn; rcases hn with h | h <;> bv_decide
  · exfalso; obtain ⟨h1, -⟩ := hs; bv_decide
  ihave %hp := objAt_pure $$ Ho
  ihave ⟨%dq, Ht, HretA⟩ := boM_ty $$ Hm Ho
  iterate 3 sl_step Hc
  rw [hm, h11]; sl_step Hc with Ht
  ihave Hm := HretA $$ Ht
  sl_step Hc
  cases k with
  | str csA =>
    simp only [Kind.code]
    ihave %hla := objAt_str_len $$ Ho
    sl_cases hb2 <;> try (exfalso; revert hb2; simp; done)
    sl_step Hc
    sl_step Hc
    sl_cases hb3
    all_goals try (bo_tonum; done)
    rw [h9] at hb3
    ihave #Hb' := valOk_open _ $$ Hb
    icases Hb' with (%hn | %hs | ⟨%k', %ht', #Ho'⟩)
    · exfalso; unfold IsNum at hn; rcases hn with h | h <;> bv_decide
    · exfalso; obtain ⟨h1, -⟩ := hs; bv_decide
    ihave %hp' := objAt_pure $$ Ho'
    ihave ⟨%dq', Ht', HretB⟩ := boM_ty $$ Hm Ho'
    sl_step Hc
    rw [hm, h9]; sl_step Hc with Ht'
    ihave Hm := HretB $$ Ht'
    sl_step Hc
    cases k' with
    | str csB =>
      try simp only [Kind.code]
      ihave %hlb := objAt_str_len $$ Ho'
      sl_cases hb4 <;> try (exfalso; revert hb4; simp; done)
      icases Hm with ⟨⟨HU, H1, ⟨HS1, HS2, HS3, ⟨%w4, HS4⟩⟩, H7, H8, H9⟩, Hl, HW, HJ, K⟩
      ihave ⟨HH, HWc⟩ := rtWorld_heap $$ HW
      ihave ⟨%dqa, HH, Hta, Hla, Hba, HretA⟩ := heap_borrow_str (LS := []) $$ HH Ho
      ihave ⟨%dqb, HH, Htb, Hlb, Hbb, HretB⟩ := heap_borrow_str $$ HH Ho'
      sl_step Hc with Hlb
      sl_step Hc
      sl_step Hc with Hla
      sl_step Hc
      sl_step Hc
      sl_cases hb5
      · iterate 5 sl_step Hc
        bo_mcmp
      · iterate 6 sl_step Hc
        bo_mcmp
    | _ =>
      try simp only [Kind.code]
      sl_cases hb4 <;> try (exfalso; revert hb4; simp; done)
      bo_tonum
  | _ =>
    simp only [Kind.code]
    sl_cases hb2 <;> try (exfalso; revert hb2; simp; done)
    bo_tonum

end bo

end SafeJIT.Sep
