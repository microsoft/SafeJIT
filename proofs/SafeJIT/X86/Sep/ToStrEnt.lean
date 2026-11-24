import SafeJIT.X86.Sep.ToStrNum12
import SafeJIT.X86.Sep.LeafPtsN

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! `to_string`'s prologue and dispatch on the value's tag and the object's type. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The array case (`0x406670`), with the array in R15. -/
def tsArrK (pm : Perm) (nj : Nat) : Prop :=
  ∀ {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {p : Addr},
    pm'.r = true → 8 * tsWx nj ≤ sp.toNat → sp.toNat % 16 = 8 → Cfg f → f .RIP = 0x406670#64 →
    (f .GPR)[4]! = sp - 216 → (f .GPR)[15]! = p →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ objAt p .arr -∗ tsB E Φ sp ra dq' pm' Gr nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
  [SafeJIT.Holds strlen_spec.Stmt] [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds gc_add_spec.Stmt]
variable [SafeJIT.Holds memcpy_spec.Stmt] [SafeJIT.Holds sprintf_spec.Stmt]
  [SafeJIT.Holds atoi_spec.Stmt] [SafeJIT.Holds snprintf_spec.Stmt] [SafeJIT.Holds strtod_spec.Stmt]
  [SafeJIT.Holds strcpy_spec.Stmt]

set_option hygiene false in
local macro "tsdf" : tactic => `(tactic| (
  rw [hgpr]
  simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]))

omit G in
theorem tsd_mask (v : BitVec 64) : (v &&& ptrMask).toNat = v.toNat % 2 ^ 48 := by
  unfold ptrMask
  rw [BitVec.toNat_and, show (0x0000FFFFFFFFFFFF#64).toNat = 2 ^ 48 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

set_option maxHeartbeats 8000000 in
/-- The dispatch (`0x40636b`) on the tag `v >>> 48` in RAX. -/
theorem ts_disp {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {v : BitVec 64} (A : tsArrK pm nj)
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hcfg : Cfg f)
    (hrip : f .RIP = 0x40636b#64) (h4 : (f .GPR)[4]! = sp - 216) (h7 : (f .GPR)[7]! = v)
    (h0 : (f .GPR)[0]! = v >>> 48) (h1 : (f .GPR)[1]! = v) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk v -∗ tsB E Φ sp ra dq' pm' Gr nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ #Hv HB
  ihave #Hc := (show rtCtx pm ⊢ codeAt 0x406350#64 tsCode from
    (by unfold rtCtx; iintro ⟨-, #Ht, -⟩; iapply ts_code $$ Ht)) $$ HC
  xstep Hc
  xstep Hc
  have hax : G0[Functions.RAX]! = v >>> 48 := h0
  rw [hax] at hrip
  by_cases ht : v >>> 48 = 65529#64
  · rw [if_pos (by simp only [tsn_ob1, beq_iff_eq, ht]; rfl)] at hrip
    iapply ts_int hpr' hsl hal hcfg hrip (by rw [hgpr]; exact h4) $$ HC HΦ HB
  rw [if_neg (by simp only [tsn_ob1, beq_iff_eq]; intro e; exact ht (by bv_omega))] at hrip
  clear hzf hsf hpf hcf hof hzmm
  have hG1 : f .GPR = G0 := hgpr
  xstep Hc
  try rw [hG1] at hgpr
  have hG2 := hgpr
  xstep Hc
  try rw [hG2] at hgpr
  try rw [hG2] at hrip
  rw [hax] at hrip
  by_cases hn : (v >>> 48).toNat ≤ 65528
  · rw [if_pos (by simp only [tsn_ob1, beq_iff_eq, BitVec.usubOverflow, decide_eq_true_eq]; bv_omega)] at hrip
    iapply tn_430 hpr' hsl hal hcfg hrip (by rw [hgpr]; exact h4) $$ HC HΦ HB
  rw [if_neg (by simp only [tsn_ob1, beq_iff_eq, BitVec.usubOverflow, decide_eq_true_eq]; bv_omega)] at hrip
  clear hzf hsf hpf hcf hof hzmm
  have hG3 : f .GPR = G0 := hgpr
  clear hG1 hG2 hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  rw [h7] at hrip
  by_cases e1 : v = 0xfffa000000000001#64
  · rw [if_pos (by simp only [tsn_ob1, beq_iff_eq, e1, BitVec.sub_self]; rfl)] at hrip
    iapply ts_true hpr' hsl hcfg hrip (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4) $$ HC HΦ HB
  rw [if_neg (by simp only [tsn_ob1, beq_iff_eq]; intro e'; exact e1 (by bv_omega))] at hrip
  clear hzf hsf hpf hcf hof hzmm
  have hG4 := hgpr
  clear hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  rw [h7] at hrip
  by_cases e2 : v = 0xfffa000000000000#64
  · rw [if_pos (by simp only [tsn_ob1, beq_iff_eq, e2, BitVec.sub_self]; rfl)] at hrip
    iapply ts_false hpr' hsl hcfg hrip (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4) $$ HC HΦ HB
  rw [if_neg (by simp only [tsn_ob1, beq_iff_eq]; intro e'; exact e2 (by bv_omega))] at hrip
  clear hzf hsf hpf hcf hof hzmm
  have hG5 := hgpr
  clear hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  rw [h7] at hrip
  by_cases e3 : v = 0xfffa000000000002#64
  · rw [if_pos (by simp only [tsn_ob1, beq_iff_eq, e3, BitVec.sub_self]; rfl)] at hrip
    iapply ts_null hpr' hsl hcfg hrip (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4) $$ HC HΦ HB
  rw [if_neg (by simp only [tsn_ob1, beq_iff_eq]; intro e'; exact e3 (by bv_omega))] at hrip
  clear hzf hsf hpf hcf hof hzmm
  have hG6 := hgpr
  clear hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  rw [h7] at hrip
  by_cases e4 : v = 0xfffa000000000003#64
  · rw [if_pos (by simp only [tsn_ob1, beq_iff_eq, e4, BitVec.sub_self]; rfl)] at hrip
    iapply ts_undef hpr' hsl hcfg hrip (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4) $$ HC HΦ HB
  rw [if_neg (by simp only [tsn_ob1, beq_iff_eq]; intro e'; exact e4 (by bv_omega))] at hrip
  clear hzf hsf hpf hcf hof hzmm
  have hG7 := hgpr
  clear hgpr
  ihave Hv' := (show valOk v ⊢ iprop(⌜IsNum v⌝ ∨ ⌜IsSpecial v⌝ ∨
    ∃ k, ⌜v >>> 48 = 0xFFFC#64⌝ ∗ objAt (v &&& ptrMask) k) from .rfl) $$ Hv
  icases Hv' with (%hnum | %hspc | ⟨%k, %hx, #Ho⟩)
  · exfalso; unfold IsNum at hnum; bv_omega
  · exfalso; obtain ⟨hs1, hs2⟩ := hspc; rw [tsd_mask] at hs2; bv_omega
  ihave %hpa := objAt_pure $$ Ho
  xstep Hc
  xstep Hc
  have hG8 := hgpr
  clear hgpr
  have h1p : G0[1]! &&& 281474976710655#64 = v &&& ptrMask := by rw [h1]; rfl
  rw [h1p] at hG8
  generalize hpp : v &&& ptrMask = p at *
  icases HB with ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave ⟨%dq, Htt, Hret⟩ := rtWorld_ty $$ HW Ho
  rw [ptsN_eq_bytes 4 p]
  xstep Hc with Htt (v := k.code)
  all_goals try (rw [hG8]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try pside
  rw [← ptsN_eq_bytes 4 p]
  ihave HW := Hret $$ Htt
  have hG9 := hgpr
  clear hgpr hzf hsf hpf hcf hof hzmm hG8
  xstep Hc
  have hc : gpr32 f 0 = k.code := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    simp
  have hGA := hgpr
  clear hgpr
  xstep Hc
  xstep Hc
  rw [hc] at hrip
  have h4A : (f .GPR)[4]! = sp - 216 := by tsdf
  have h1A : (f .GPR)[1]! = p := by tsdf
  have h15A : (f .GPR)[15]! = p := by tsdf
  cases k
  case arr =>
    rw [if_pos (by decide)] at hrip
    iapply @A E Φ sp ra dq' pm' Gr f p hpr' hsl hal hcfg hrip h4A h15A $$ HC HΦ Ho
    unfold tsB; iframe
  all_goals rw [if_neg (by simp [Kind.code])] at hrip
  all_goals (have hGB := hgpr; clear hgpr)
  all_goals xstep Hc
  all_goals (have hGB2 := hgpr; clear hgpr)
  all_goals xstep Hc
  all_goals simp (disch := decide) only [gpr32, hGB, vector_set!_getElem!_ne, vector_set!_getElem!_self] at hrip
  rotate_left
  ·
    rw [if_pos (by simp [Kind.code])] at hrip
    have h4B : (f .GPR)[4]! = sp - 216 := by tsdf
    have h1B : (f .GPR)[1]! = p := by tsdf
    unfold objAt objRo objRest
    icases Ho with ⟨-, -, -, #HN, -⟩
    iapply ts_fn hpr' hsl hal hcfg hrip h4B h1B $$ HC HΦ HN
    unfold tsB; iframe
  all_goals rw [if_neg (by simp [Kind.code])] at hrip
  all_goals (have hGC := hgpr; clear hgpr)
  all_goals xstep Hc
  all_goals (have hGC2 := hgpr; clear hgpr)
  all_goals xstep Hc
  all_goals simp (disch := decide) only [gpr32, hGC, vector_set!_getElem!_ne, vector_set!_getElem!_self] at hrip
  rotate_left 2
  ·
    rw [if_pos (by simp [Kind.code])] at hrip
    have h4B : (f .GPR)[4]! = sp - 216 := by tsdf
    have h15B : (f .GPR)[15]! = p := by tsdf
    ihave Hs := slots_cat 198 1 (by bv_omega) $$ Hs Hr
    ihave Hs := slots_cat 199 12 (by bv_omega) $$ Hs Hl
    ihave Hs := slots_cat 211 8 (by bv_omega) $$ Hs Hb
    ihave Hs := slots_cat 219 1 (by bv_omega) $$ Hs Hz
    iapply ts_epi hpr' hsl hcfg hrip h4B h15B $$ Hc Ho Hs HW HJ K
  all_goals rw [if_neg (by simp [Kind.code])] at hrip
  all_goals have h4B : (f .GPR)[4]! = sp - 216 := by tsdf
  all_goals have h1B : (f .GPR)[1]! = p := by tsdf
  ·
    have h0B : (f .GPR)[0]!.setWidth 32 = 3#32 := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; simp [Kind.code]
    unfold objAt objRo objRest
    icases Ho with ⟨-, -, -, #HN, -⟩
    iapply ts_nat hpr' hsl hal hcfg hrip h4B h1B h0B $$ HC HΦ HN
    unfold tsB; iframe
  ·
    have h0B : (f .GPR)[0]!.setWidth 32 = 4#32 := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; simp [Kind.code]
    unfold objAt
    icases Ho with ⟨-, #Ht, -⟩
    iapply ts_obj hpr' hsl hal hcfg hrip h4B h1B h0B $$ HC HΦ Ht
    unfold tsB; iframe

end heap

end SafeJIT.X86.Sep
