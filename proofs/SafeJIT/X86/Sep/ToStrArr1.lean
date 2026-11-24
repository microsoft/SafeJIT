import SafeJIT.X86.Sep.ToStrEnt
import SafeJIT.X86.Sep.Intf.Free
import SafeJIT.X86.Sep.Intf.Runtime

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! `to_string`'s array join: its end (`0x406a5f`): restore `njoining`, make the string,
free the buffer. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The join's stack besides the index word at `sp - 216`: the callees' words, the return-address
slot of the calls, the words up to the saved registers, and the frame. -/
abbrev tsaF (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (nj : Nat) : IP :=
  iprop(slots (sp - 1808) 198 ∗ slots (sp - 224) 1 ∗ slots (sp - 208) 20 ∗ tsFr E Φ sp ra dq' pm' Gr nj)

variable [SafeJIT.Holds str_new_spec.Stmt] [SafeJIT.Holds free_spec.Stmt]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- `0x406a5f`: `njoining = EBX`, `str_new(buf, pos)`, `free(buf)`, then the epilogue. -/
theorem tsa_fin {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {b : Addr} {pos cap : Nat} {bs : List Byte} {w : BitVec 32}
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hcfg : Cfg f)
    (hrip : f .RIP = 0x406a5f#64) (h4 : (f .GPR)[4]! = sp - 216) (h14 : (f .GPR)[14]! = b)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 pos) (h3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 nj)
    (hnj : nj ≤ 1000) (hpos : pos ≤ cap) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsaF E Φ sp ra dq' pm' Gr nj -∗ slots (sp - 216) 1 -∗ rtWorld -∗
      ptsN &njoining#64 (.own 1) rwPerm 4 w -∗ slots &joining#64 1000 -∗ mblock b cap bs -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC
  ihave #Ht := (rtCtx_text (pm := pm)) $$ HC
  ihave %hpm := (rtCtx_pm (pm := pm)) $$ HC
  iintro #HΦ ⟨Hs, Hr, Hl, K⟩ Hi HW Hn HJ Hm
  ihave #Hc := ts_code $$ Ht
  ihave ⟨⟨%w0, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (sp - 224) w0]
  xstep Hc
  xstep Hc
  have e3 : gpr32 f 3 = BitVec.ofNat 32 nj := by simp only [gpr32]; tsrfact [h3]
  have e7 : (f .GPR)[7]! = b := by tsrfact [h14]
  have e6 : (f .GPR)[6]! = BitVec.ofNat 64 pos := by tsrfact [h12]
  have e4 : (f .GPR)[4]! = sp - 216 := by tsrfact [h4]
  have e14 : (f .GPR)[14]! = b := by tsrfact [h14]
  clear hgpr
  rw [ptsN_eq_bytes 4 &njoining#64]
  xstep Hc with Hn writes (bytesOf 4 (BitVec.ofNat 32 nj))
  all_goals try rw [e3]
  all_goals try nside
  have f7 : (f .GPR)[7]! = b := by tsrfact [e7]
  have f6 : (f .GPR)[6]! = BitVec.ofNat 64 pos := by tsrfact [e6]
  have f4 : (f .GPR)[4]! - 8 = sp - 224 := by tsrfact [e4]
  have f14 : (f .GPR)[14]! = b := by tsrfact [e14]
  clear hgpr e3 e7 e6 e4 e14
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x406a70#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (rw [f4])
  all_goals try (subst hra1; mside)
  all_goals try (rw [← bytesOf_qword] at hdat; exact hdat.store (n := 8) (by simp) (by decide) _)
  all_goals try (rw [← bytesOf_qword] at hdat; rw [hra1]; exact hdat.store (n := 8) (by simp) (by decide) _)
  rw [bytesOf_qword ra1]
  have g4 : (f .GPR)[4]! = sp - 224 := by tsrfact [f4]
  have g7 : (f .GPR)[7]! = b := by tsrfact [f7]
  have g6 : (f .GPR)[6]! = BitVec.ofNat 64 pos := by tsrfact [f6]
  have g14 : (f .GPR)[14]! = b := by tsrfact [f14]
  clear hgpr
  ihave Hm := mblock_eq.1 $$ Hm
  icases Hm with ⟨%hmb, HbS, HbP, Hm⟩
  have hp64 : pos < 2 ^ 64 := by have := hmb.2.2.1; omega
  rw [← List.take_append_drop pos bs]
  ihave ⟨Hm, Hm2⟩ := (bytesQ_append (bs.take pos) (bs.drop pos) b).1 $$ Hm
  have M := str_new_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (ps := rwPerm) (dq := .own 1) (bs := bs.take pos)
    hcfg hrip rfl (by rw [g4]; bv_omega) (by rw [g4]; unfold tsWx at hsl; bv_omega) rfl
    (by rw [g6, List.length_take, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp64]; omega)
  rw [g4, g7, show sp - 224 - 1600 = sp - 1824 by bv_omega] at M
  ihave ⟨Hs, Hback⟩ := ts_wide hsl $$ Hs K
  iapply M $$ HC HΦ Hs HW Hm Hr
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Ho, Hm, Hs, HW⟩ Hr
  ihave ⟨Hs, K⟩ := Hback $$ Hs
  rw [hra1] at hrip2
  have k14 : (f2 .GPR)[14]! = b := (hk2 14 (by decide)).trans g14
  have k4 : (f2 .GPR)[4]! = sp - 216 := by rw [h42]; bv_omega
  clear M hk2 h42 hgpr g4 g6 g7 g14 f4 f6 f7 f14 hrip
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  have l7 : (f2 .GPR)[7]! = b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, k14]
  have l15 : (f2 .GPR)[15]! = G2[0]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have l4 : (f2 .GPR)[4]! - 8 = sp - 224 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, k4]; bv_omega
  clear hgpr
  generalize hG3 : f2 .GPR = G3 at *
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x406a7b#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra2)
  all_goals try (rw [l4])
  all_goals try (subst hra2; mside)
  all_goals try (rw [← bytesOf_qword] at hdat; exact hdat.store (n := 8) (by simp) (by decide) _)
  all_goals try (rw [← bytesOf_qword] at hdat; rw [hra2]; exact hdat.store (n := 8) (by simp) (by decide) _)
  rw [bytesOf_qword ra2]
  have m4 : (f2 .GPR)[4]! = sp - 224 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [l4]
  have m7 : (f2 .GPR)[7]! = b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, l7]
  have m15 : (f2 .GPR)[15]! = G2[0]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, l15]
  clear hgpr
  ihave Hm := (bytesQ_append (bs.take pos) (bs.drop pos) b).2 $$ [Hm Hm2]
  · iframe
  rw [List.take_append_drop]
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
  have F := free_spec (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm) (n := cap) (bs := bs)
    rfl hcfg hrip
  rw [m4, m7] at F
  iapply F $$ Ht HA [HbS HbP Hm] Hr
  · iright
    unfold mblock
    iframe
    ipureintro; exact hmb
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ HA Hr
  rw [hra2] at hrip3
  have n15 : (f3 .GPR)[15]! = G2[0]! := (hk3 15 (by decide) (by decide) (by decide) (by decide)).trans m15
  have n4 : (f3 .GPR)[4]! = sp - 216 := by rw [h43, m4]; bv_omega
  clear F hk3 h43 hgpr m4 m7 m15 l4 l7 l15 hrip
  generalize hG4 : f3 .GPR = G4 at *
  xstep Hc
  have o4 : (f3 .GPR)[4]! = sp - 216 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, n4]
  have o15 : (f3 .GPR)[15]! = G2[0]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, n15]
  ihave Hr := ts_slot1 $$ Hr
  ihave Hs := slots_cat 198 1 (by bv_omega) $$ Hs Hr
  ihave Hs := slots_cat 199 1 (by bv_omega) $$ Hs Hi
  ihave Hs := slots_cat 200 20 (by bv_omega) $$ Hs Hl
  ihave Hn := ptsN_of_bytes $$ Hn
  iapply (ts_epi hpr' hsl hcfg hrip o4 o15) $$ Hc Ho Hs [Hos HS He HA HH Hbn Hd Hsd] [Hn HJ] K
  · unfold rtWorld
    iexists os
    iframe
  · unfold joinSt
    iframe
    ipureintro; exact hnj

end heap

end SafeJIT.X86.Sep
