import SafeJIT.X86.Sep.ToStrArr7

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! `to_string`'s array case: the join's setup after `malloc(64)` (`0x406973`). -/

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

omit G in
private theorem tsj_z {n : Nat} (h : n < 2 ^ 32) :
    (BitVec.ofBool (BitVec.ofNat 32 n == (0 : BitVec 32)) = 1#1) ↔ n = 0 := by
  by_cases hn : n = 0
  · subst hn; decide
  · have hne : BitVec.ofNat 32 n ≠ (0 : BitVec 32) := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    rw [show (BitVec.ofNat 32 n == (0 : BitVec 32)) = false by simpa using hne]
    simp only [hn, iff_false]; decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- `0x406973`: the buffer `v` from `malloc(64)`; out of memory, an empty array, or the first
element. -/
theorem tsj_post {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {p v : Addr}
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hcfg : Cfg f)
    (hrip : f .RIP = 0x406973#64) (h4 : (f .GPR)[4]! = sp - 216) (h0 : (f .GPR)[0]! = v)
    (h3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 nj) (h15 : (f .GPR)[15]! = p)
    (hnj : nj < 1000) (HD : tsaHdAt E Φ sp ra dq' pm' pm Gr nj p 0) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ objAt p .arr -∗ (⌜v = 0⌝ ∨ mblock v 64 (List.replicate 64 0)) -∗
      slots (sp - 1808) 198 -∗ slots (sp - 224) 1 -∗ slots (sp - 216) 12 -∗ slots (sp - 120) 8 -∗
      slots (sp - 56) 1 -∗ rtWorld -∗ joinSt (nj + 1) -∗ tsFr E Φ sp ra dq' pm' Gr nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ #Ha Hv Hs Hr H12 H8 H1 HW HJ Fr
  ihave #Ht := (rtCtx_text (pm := pm)) $$ HC
  ihave %hpm := (rtCtx_pm (pm := pm)) $$ HC
  ihave #HR := (rtCtx_rt (pm := pm)) $$ HC
  ihave #Hc := ts_code $$ Ht
  xstep Hc
  xstep Hc
  xstep Hc
  have q4 : (f .GPR)[4]! = sp - 216 := by tsrfact [h4]
  by_cases hv : v = 0
  · subst hv
    rw [if_pos (by rw [h0]; decide)] at hrip
    unfold rtWorld
    icases HW with ⟨%os, Hos, HS, -, -, -, -, -, -⟩
    ihave ⟨⟨%w0, Hi⟩, -⟩ := slots_succ.1 $$ H12
    ihave Hi := slots_of_ptsN $$ Hi
    ihave ⟨-, Hs⟩ := (slots_split (a := sp - 1808) (b := sp - 336) 184 14 (by bv_omega)).1 $$ Hs
    ihave Hs := slots_cat 14 1 (by bv_omega) $$ Hs Hr
    ihave Hs := slots_cat 15 1 (by bv_omega) $$ Hs Hi
    iapply (ts_oom (sp0 := sp) hcfg hrip q4 hpm) $$ Ht HR Hs Hos HS HΦ
  rw [if_neg (by rw [h0, show (v == 0) = false by simpa using hv]; decide)] at hrip
  icases Hv with (%hz | Hm)
  · exact absurd hz hv
  have q3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 nj := by tsrfact [h3]
  have q14 : (f .GPR)[14]! = v := by tsrfact [h0]
  have q15 : (f .GPR)[15]! = p := by tsrfact [h15]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨%vs, Hraw, #Hvs, Hcl⟩ := tsa_arrX $$ Ha HW
  unfold arrRaw
  icases Hraw with ⟨%acap, %d, %rest, %hac, Hal, Hacap, Hpad, Hd, Hdm⟩
  rw [ptsN_eq_bytes 4 (p + 4#64)]
  xstep Hc with Hal (v := BitVec.ofNat 32 vs.length)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, q15])
  all_goals try pside
  rw [← ptsN_eq_bytes 4 (p + 4#64)]
  xstep Hc
  ihave ⟨⟨%w0, Hi⟩, H11⟩ := slots_succ.1 $$ H12
  rw [ptsN_eq_bytes 8 (sp - 216) w0]
  have r4 : (f .GPR)[4]! = sp - 216 := by tsrfact [q4]
  have r12 : (f .GPR)[12]! = BitVec.ofNat 64 0 := by tsrfact []
  have r14 : (f .GPR)[14]! = v := by tsrfact [q14]
  have r15 : (f .GPR)[15]! = p := by tsrfact [q15]
  have r3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 nj := by tsrfact [q3]
  have r2 : (f .GPR)[2]! = BitVec.setWidth 64 (BitVec.ofNat 32 vs.length) := by tsrfact []
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  xstep Hc with Hi writes (bytesOf 8 0)
  all_goals try (rw [r4])
  all_goals try mside
  rw [bytesOf_qword]
  xstep Hc
  have t2 : gpr32 f 2 = BitVec.ofNat 32 vs.length := by simp only [gpr32]; tsrfact [r2]
  xstep Hc
  xstep Hc
  rw [t2] at hrip
  ihave H11 := slots_mv (b := sp - 208) (by bv_omega) $$ H11
  ihave H11 := slots_cat 11 8 (by bv_omega) $$ H11 H8
  ihave H11 := slots_cat 19 1 (by bv_omega) $$ H11 H1
  have s4 : (f .GPR)[4]! = sp - 216 := by tsrfact [r4]
  have s12 : (f .GPR)[12]! = BitVec.ofNat 64 0 := by tsrfact [r12]
  have s13 : (f .GPR)[13]! = BitVec.ofNat 64 64 := by tsrfact []
  have s14 : (f .GPR)[14]! = v := by tsrfact [r14]
  have s15 : (f .GPR)[15]! = p := by tsrfact [r15]
  have s3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 nj := by tsrfact [r3]
  by_cases hl : vs.length = 0
  · rw [if_pos ((tsj_z (by omega)).2 hl)] at hrip
    ihave HW := Hcl $$ [Hal Hacap Hpad Hd Hdm]
    · unfold arrBody arrRaw; iexists vs; iframe Hvs; iexists acap, d, rest
      isplitr; · ipureintro; exact hac
      iframe
    ihave Hi := ts_slot1 $$ Hi
    unfold joinSt
    icases HJ with ⟨-, Hn, Hjs⟩
    iapply (tsa_fin (ra := ra) (dq' := dq') (Gr := Gr) hpr' hsl hal hcfg hrip s4 s14 s12 s3 (by omega)
      (Nat.zero_le 64)) $$ HC HΦ [Hs Hr H11 Fr] Hi HW Hn Hjs Hm
    simp only [tsaF]; iframe
  rw [if_neg (fun e => hl ((tsj_z (by omega)).1 e))] at hrip
  xstep Hc
  iapply (HD hcfg hrip (by tsrfact [s4]) (by tsrfact [s12]) (by tsrfact [s13]) (by tsrfact [s14])
    (by tsrfact [s15]) (by omega) (by omega) (by omega) (by omega))
    $$ HC HΦ Ha [Hs Hr H11 Fr] Hi [Hal Hacap Hpad Hd Hdm Hcl] HJ Hm
  · simp only [tsaF]; iframe
  iexists vs
  isplitr; · ipureintro; omega
  iframe Hvs Hcl
  unfold arrRaw
  iexists acap, d, rest
  isplitr; · ipureintro; exact hac
  iframe

end heap

end SafeJIT.X86.Sep
