import SafeJIT.X86.Sep.ToStrArr8

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! `to_string`'s array case: push the array on the `joining` stack and `malloc(64)` the
buffer (`0x406958`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
  [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds gc_add_spec.Stmt]
  [SafeJIT.Holds str_new_spec.Stmt] [SafeJIT.Holds free_spec.Stmt]
  [SafeJIT.Holds memcpy_spec.Stmt] [SafeJIT.Holds realloc_spec.Stmt] [SafeJIT.Holds oom_part.Stmt]
  [SafeJIT.Holds js_error_lit.Stmt]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- `0x406958`: `joining[nj] = p`, `njoining = nj + 1`, then `malloc(64)`. -/
theorem tsj_init {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {p : Addr}
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hcfg : Cfg f)
    (hrip : f .RIP = 0x406958#64) (h4 : (f .GPR)[4]! = sp - 216)
    (h3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 nj) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nj)
    (h15 : (f .GPR)[15]! = p) (hnj : nj < 1000) (HD : tsaHdAt E Φ sp ra dq' pm' pm Gr nj p 0) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ objAt p .arr -∗ tsB E Φ sp ra dq' pm' Gr nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ #Ha ⟨Hs, Hr, H12, H8, H1, HW, HJ, Fr⟩
  ihave #Ht := (rtCtx_text (pm := pm)) $$ HC
  ihave #Hc := ts_code $$ Ht
  unfold joinSt
  icases HJ with ⟨-, Hn, Hjs⟩
  ihave ⟨Hj1, ⟨%w, Hw⟩, Hj2⟩ := (slots_pick (b := &joining#64 + BitVec.ofNat 64 (8 * nj))
    (c := &joining#64 + BitVec.ofNat 64 (8 * nj) + 8) nj (999 - nj) (by omega) rfl rfl) $$ Hjs
  xstep Hc
  xstep Hc
  have e0 : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (nj + 1) := by
    rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have := h3; bv_omega
  have e6 : (f .GPR)[6]! = BitVec.ofNat 64 nj := by tsrfact [h6]
  have e15 : (f .GPR)[15]! = p := by tsrfact [h15]
  have e4 : (f .GPR)[4]! = sp - 216 := by tsrfact [h4]
  have e3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 nj := by tsrfact [h3]
  have e7 : (f .GPR)[7]!.toNat = 64 := by tsrfact []
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  rw [ptsN_eq_bytes 8 (&joining#64 + BitVec.ofNat 64 (8 * nj))]
  xstep Hc with Hw writes (bytesOf 8 p)
  all_goals try (simp (disch := decide) only [e6, e15])
  all_goals try (rw [tsh_sh (show nj < 2 ^ 28 by omega), BitVec.add_comm])
  all_goals try mside
  have g0 : gpr32 f 0 = BitVec.ofNat 32 (nj + 1) := by simp only [gpr32]; tsrfact [e0]
  rw [ptsN_eq_bytes 4 &njoining#64]
  xstep Hc with Hn writes (bytesOf 4 (BitVec.ofNat 32 (nj + 1)))
  all_goals try rw [g0]
  all_goals try nside
  rw [show (4477796#64 : Addr) = &njoining#64 from rfl]
  ihave Hn := ptsN_of_bytes $$ Hn
  ihave Hw := ptsN_of_bytes $$ Hw
  ihave Hw := slots_of_ptsN $$ Hw
  ihave Hjs := slots_cat nj 1 rfl $$ Hj1 Hw
  ihave Hjs := slots_cat (nj + 1) (999 - nj) (by bv_omega) $$ Hjs Hj2
  rw [show nj + 1 + (999 - nj) = 1000 by omega]
  have f4 : (f .GPR)[4]! - 8 = sp - 224 := by tsrfact [e4]
  have f7 : (f .GPR)[7]!.toNat = 64 := by tsrfact [e7]
  have f3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 nj := by tsrfact [e3]
  have f15 : (f .GPR)[15]! = p := by tsrfact [e15]
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  ihave ⟨⟨%w0, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (sp - 224) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x406973#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (rw [f4])
  all_goals try (subst hra1; mside)
  all_goals try (rw [← bytesOf_qword] at hdat; exact hdat.store (n := 8) (by simp) (by decide) _)
  all_goals try (rw [← bytesOf_qword] at hdat; rw [hra1]; exact hdat.store (n := 8) (by simp) (by decide) _)
  rw [bytesOf_qword ra1]
  have h4' : (f .GPR)[4]! = sp - 224 := by tsrfact [f4]
  have h7' : (f .GPR)[7]!.toNat = 64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact f7
  have p3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 nj := by tsrfact [f3]
  have p15 : (f .GPR)[15]! = p := by tsrfact [f15]
  clear hgpr
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
  ihave ⟨Hs, Hs4⟩ := (slots_split (a := sp - 1808) (b := sp - 256) 194 4 (by bv_omega)).1 $$ Hs
  have M := malloc_spec (E := E) (Φ := Φ) (os := os) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    hcfg hrip rfl
  rw [h4', h7', show sp - 224 - 32 = sp - 256 by bv_omega] at M
  iapply M $$ Ht HA Hos He Hs4 Hr
  iintro %f3 %v %⟨hcfg3, hrip3, h03, h43, hk3⟩ Hv HA Hs4 Hos He Hr
  rw [hra1] at hrip3
  have n3 : (f3 .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 nj := by rw [hk3 3 (by decide)]; exact p3
  have n15 : (f3 .GPR)[15]! = p := (hk3 15 (by decide)).trans p15
  have n4 : (f3 .GPR)[4]! = sp - 216 := by rw [h43]; bv_omega
  ihave Hs := slots_cat 194 4 (by bv_omega) $$ Hs Hs4
  ihave Hr := ts_slot1 $$ Hr
  iapply (tsj_post hpr' hsl hal hcfg3 hrip3 n4 h03 n3 n15 hnj HD) $$ HC HΦ Ha Hv Hs Hr H12 H8 H1
    [Hos HS He HA HH Hbn Hd Hsd] [Hn Hjs] Fr
  · unfold rtWorld; iexists os; iframe
  unfold joinSt
  isplitr; · ipureintro; omega
  iframe

end heap

end SafeJIT.X86.Sep
