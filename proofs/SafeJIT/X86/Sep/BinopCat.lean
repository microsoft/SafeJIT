/-
`rt_binop`'s string concatenation from `0x4077d0`: `to_string` both operands, borrow the
two strings, check the joined length and `malloc` the result (then `bo_catfill`).
-/
import SafeJIT.X86.Sep.BinopStr

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS] [J : SafeJIT.Sep.JitModel]
variable [SafeJIT.Holds to_number_spec.Stmt] [SafeJIT.Holds to_int32_spec.Stmt]
variable [SafeJIT.Holds mk_number_spec.Stmt] [SafeJIT.Holds to_string_spec.Stmt]
variable [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds memcpy_spec.Stmt]
variable [SafeJIT.Holds gc_add_spec.Stmt] [SafeJIT.Holds js_error_lit.Stmt]
variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]

theorem bo_split_m {sp : Addr} {nj : Nat} :
    slots (sp - BitVec.ofNat 64 (8 * boWx nj)) (t32Wx nj) ⊣⊢
      slots (sp - BitVec.ofNat 64 (8 * boWx nj)) (t32Wx nj - 4) ∗ slots (sp - 128) 4 := by
  have e : t32Wx nj = t32Wx nj - 4 + 4 := by unfold t32Wx tnWx tsWx; omega
  conv => lhs; rw [e]
  exact slots_split _ 4 (by unfold boWx t32Wx tnWx tsWx; bv_omega)

theorem bc_ja (x : BitVec 64) : (BitVec.ofBool (x.usubOverflow 1073741799#64) = 0#1 ∧
    BitVec.ofBool (x - 1073741799#64 == 0) = 0#1) ↔ 1073741799 < x.toNat := by
  rw [show (1073741799 < x.toNat) ↔ (1073741799#64 < x) by simp [BitVec.lt_def]]
  bv_decide

section heap
set_option maxRecDepth 100000

set_option maxHeartbeats 32000000 in
/-- `0x4077d0`: concatenate `to_string a` and `to_string b` (RBX = `a`, RBP = `b`). -/
theorem bo_cat {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {a b op : BitVec 64}
    (hpr' : pm'.r = true) (hop : ¬(19 ≤ op.toNat ∧ op.toNat ≤ 26)) (hsl : 8 * boWx nj ≤ sp.toNat)
    (hal : sp.toNat % 16 = 8) (hcfg : Cfg f) (hrip : f .RIP = 0x4077d0#64) (h4 : (f .GPR)[4]! = sp - 88)
    (h3 : (f .GPR)[3]! = a) (h5 : (f .GPR)[5]! = b) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x407310#64 boCode -∗ □ valOk a -∗ □ valOk b -∗ boFr sp nj Gr -∗
      rtWorld -∗ joinSt nj -∗ bytesQ sp dq' pm' (qword ra) -∗ boK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Ha #Hb Fr HW HJ Hra K
  unfold boFr
  ihave ⟨A, B, L, Sv⟩ := Fr
  generalize hF : f .GPR = F0 at *
  xstep Hc
  have q4 : (f .GPR)[4]! = sp - 88 := by bs_reg h4
  have q7 : (f .GPR)[7]! = a := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact h3
  have q5 : (f .GPR)[5]! = b := by bs_reg h5
  clear hgpr h3 h4 h5
  iapply (bo_ts (E := E) (pc := 0x4077d3#64) (Or.inl rfl) hsl hal hcfg hrip q4 q7) $$ HC HΦ Hc Ha A B HW HJ
  iintro %f1 %c1 %⟨hcfg1, hrip1, h41, hk1⟩ #Ho1 A B HW HJ
  simp only [BitVec.reduceAdd] at hrip1
  have h51 : (f1 .GPR)[5]! = b := (hk1 5 (by decide)).trans q5
  obtain ⟨p1, hp1⟩ : ∃ p, p = (f1 .GPR)[0]! := ⟨_, rfl⟩
  rw [← hp1]
  clear hk1 q4 q5 q7
  generalize hF1 : f1 .GPR = F1 at *
  xstep Hc; xstep Hc
  have r4 : (f1 .GPR)[4]! = sp - 88 := by bs_reg h41
  have r7 : (f1 .GPR)[7]! = b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h51
  have r12 : (f1 .GPR)[12]! = p1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact hp1.symm
  clear hgpr h41 h51
  iapply (bo_ts (E := E) (pc := 0x4077de#64) (Or.inr rfl) hsl hal hcfg hrip r4 r7) $$ HC HΦ Hc Hb A B HW HJ
  iintro %f2 %c2 %⟨hcfg2, hrip2, h42, hk2⟩ #Ho2 A B HW HJ
  simp only [BitVec.reduceAdd] at hrip2
  have h122 : (f2 .GPR)[12]! = p1 := (hk2 12 (by decide)).trans r12
  obtain ⟨p2, hp2⟩ : ∃ p, p = (f2 .GPR)[0]! := ⟨_, rfl⟩
  rw [← hp2]
  clear hk2 r4 r7 r12
  generalize hF2 : f2 .GPR = F2 at *
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
  ihave %hl1 := objAt_str_len $$ Ho1
  ihave %hl2 := objAt_str_len $$ Ho2
  ihave ⟨%d1, HH, T1, L1, B1, R1⟩ := heap_borrow_str (LS := []) $$ HH Ho1
  ihave ⟨%d2, HH, T2, L2, B2, R2⟩ := heap_borrow_str $$ HH Ho2
  ihave Rt : (ptsN (p1 + 4#64) d1 rwPerm 4 (BitVec.ofNat 32 c1.length) -∗
      bytesQ (p1 + 8#64) d1 rwPerm (c1 ++ [0]) -∗
      ptsN (p2 + 4#64) d2 rwPerm 4 (BitVec.ofNat 32 c2.length) -∗
      bytesQ (p2 + 8#64) d2 rwPerm (c2 ++ [0]) -∗ heapInv) $$ [HH T1 T2 R1 R2]
  · iintro L1 B1 L2 B2
    ihave HH := R2 $$ T2 L2 B2 HH
    iapply R1 $$ T1 L1 B1 HH
  rw [ptsN_eq_bytes 4 (p1 + 4#64), ptsN_eq_bytes 4 (p2 + 4#64)]
  xstep Hc with L1 (v := BitVec.ofNat 32 c1.length)
  all_goals try (rw [h122])
  all_goals try pside
  xstep Hc
  have s0 : (f2 .GPR)[0]! = p2 := by bs_reg hp2.symm
  have s4 : (f2 .GPR)[4]! = sp - 88 := by bs_reg h42
  have s5 : (f2 .GPR)[5]! = p2 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact hp2.symm
  have s12 : (f2 .GPR)[12]! = p1 := by bs_reg h122
  have s13 : (f2 .GPR)[13]! = BitVec.ofNat 64 c1.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; unfold maxStrLen at hl1; omega
  clear hgpr h42 h122
  generalize hF3 : f2 .GPR = F3 at *
  xstep Hc with L2 (v := BitVec.ofNat 32 c2.length)
  all_goals try (rw [s0])
  all_goals try pside
  xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
  have hsum : F3[13]! + BitVec.setWidth 64 (BitVec.ofNat 32 c2.length) =
      BitVec.ofNat 64 (c1.length + c2.length) := by
    rw [s13]; apply BitVec.eq_of_toNat_eq; simp; unfold maxStrLen at hl1 hl2; omega
  rw [hsum] at hrip hgpr
  have t4 : (f2 .GPR)[4]! = sp - 88 := by bs_reg s4
  by_cases hbig : 1073741799 < c1.length + c2.length
  · rw [if_pos ((bc_ja _).2 (by simp; unfold maxStrLen at hl1 hl2; omega))] at hrip
    iapply (bo_catlen hsl hal hcfg hrip t4) $$ HC HΦ Hc A B Hos HS Hbn Hd
  rw [if_neg (fun h => hbig (by have := (bc_ja _).1 h; simp at this; unfold maxStrLen at hl1 hl2; omega))] at hrip
  have hL : c1.length + c2.length ≤ maxStrLen := by unfold maxStrLen; omega
  xstep Hc
  have u7 : (f2 .GPR)[7]!.toNat = c1.length + c2.length + 9 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    simp; unfold maxStrLen at hl1 hl2; omega
  have u4 : (f2 .GPR)[4]! = sp - 88 := by bs_reg s4
  have u5 : (f2 .GPR)[5]! = p2 := by bs_reg s5
  have u12 : (f2 .GPR)[12]! = p1 := by bs_reg s12
  have u13 : (f2 .GPR)[13]! = BitVec.ofNat 64 (c1.length + c2.length) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have u14 : (f2 .GPR)[14]! = BitVec.ofNat 64 c1.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact s13
  have u15 : (f2 .GPR)[15]! = BitVec.ofNat 64 c2.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; unfold maxStrLen at hl2; omega
  clear hgpr s0 s4 s5 s12 s13 t4 hsum
  generalize hF4 : f2 .GPR = F4 at *
  ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 96) w0]
  have hs8 : F4[4]! - 8 = sp - 96 := by rw [u4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ w : BitVec 64, w = 0x40780d#64 := ⟨_, rfl⟩
  xstep Hc with B writes (bytesOf 8 ra1)
  all_goals bo_noniris (try (rw [hs8]))
  all_goals bo_noniris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f2 .GPR)[4]! = sp - 96 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f2 .GPR)[7]!.toNat = c1.length + c2.length + 9 := by bs_reg u7
  have hk : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f2 .GPR)[i]! = F4[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  ihave #Ht := rtCtx_text $$ HC
  ihave ⟨A, Hs4⟩ := bo_split_m.1 $$ A
  have M := malloc_spec (E := E) (Φ := Φ) (os := os) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    hcfg hrip rfl
  rw [h4c, h7c, show sp - 96 - 32 = sp - 128 by bv_omega] at M
  iapply M $$ Ht HA Hos He Hs4 B
  iintro %f3 %v %⟨hcfg3, hrip3, h03, h43, hk3⟩ Hv HA Hs4 Hos He B
  rw [hra1] at hrip3
  rw [show sp - 96 - 32 = sp - 128 by bv_omega]
  ihave A := bo_split_m.2 $$ [A Hs4]
  · iframe
  ihave B := bo_slot $$ B
  ihave Fr : boFr sp nj Gr $$ [A B L Sv]
  · unfold boFr; iframe
  rw [← ptsN_eq_bytes 4 (p1 + 4#64), ← ptsN_eq_bytes 4 (p2 + 4#64)]
  have g : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f3 .GPR)[i]! = F4[i]! := fun i hi => (hk3 i hi).trans (hk i hi)
  iapply (bo_catfill (op := op) (p1 := p1) (p2 := p2) (c1 := c1) (c2 := c2) hpr' hop hcfg3 hrip3
    (by rw [h43]; bv_omega) h03 ((g 12 (by decide)).trans u12) ((g 5 (by decide)).trans u5)
    ((g 13 (by decide)).trans u13) ((g 14 (by decide)).trans u14) ((g 15 (by decide)).trans u15) hL) $$
    HC HΦ Hc Hv L1 B1 L2 B2 Rt Hos HS He HA Hbn Hd Hsd Fr HJ Hra K

end heap
end SafeJIT.X86.Sep
