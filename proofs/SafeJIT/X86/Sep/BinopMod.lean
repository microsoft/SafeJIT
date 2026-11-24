/-
`rt_binop`'s `%` (`0x407438`): both operands through `to_number`, the x87 `fprem` loop, and
`fmod` when the result is a NaN.
-/
import SafeJIT.X86.Sep.BinopNum
import SafeJIT.X86.Sep.MathFmod

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

set_option maxHeartbeats 4000000 in
/-- `fmod_spec` with its NaN constant read through any readable permission (the runtime's
read-only image). -/
theorem bo_fmod {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} (hpm : pm.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x40a1f0#64)
    (hpr' : pm'.r = true) :
    ⊢ textCode -∗ bytesQ 0x419510#64 .discard pm (bytesOf 8 0x7ff8000000000000#64) -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => emp) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  have hI : MInv Gr (f .GPR) := hG ▸ MInv.rfl' Gr
  clear hG
  iintro #Ht #Hn Hr K
  ihave #Hc := fmod_code $$ Ht
  repeat' first
    | mjump 0x40a288#64 (fmod_l1 hpr')
    | mjump 0x40a29d#64 (fmod_j2 hpr')
    | (guard_hyp hrip : f .RIP = 0x40a320#64
       xstep Hc with Hn (b := (0 : BitVec 8) + (0x0d : BitVec 8))
         (d := (0 : BitVec 32) + (0xf1e8 : BitVec 32))
         (v := leBytes 8 fun j => (bytesOf 8 (0x7ff8000000000000#64 : BitVec 64)).getD j 0)
       · simpa using hdat.load hfit (n := 8) (off := 0) (by simp [bytesOf])
       · simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [bytesOf])
       minv)
    | fmod_sse
    | mstep

variable [HG : HeapGS] [J : SafeJIT.Sep.JitModel]
variable [SafeJIT.Holds to_number_spec.Stmt] [SafeJIT.Holds to_int32_spec.Stmt]
variable [SafeJIT.Holds mk_number_spec.Stmt]

set_option hygiene false in
/-- A register fact carried over the last steps (`hgpr`). -/
macro "bm_reg " h:term : tactic => `(tactic| first
  | exact $h
  | (rw [hgpr]; exact $h)
  | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact $h))

section heap
set_option maxRecDepth 100000

set_option maxHeartbeats 32000000 in
/-- `0x40746b`: the `fprem` result reloaded, `fmod` if it is a NaN, then `mk_number`. -/
theorem bo_modfin {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {op : BitVec 64}
    (hpr' : pm'.r = true) (hop : ¬(19 ≤ op.toNat ∧ op.toNat ≤ 26))
    (hcfg : Cfg f) (hrip : f .RIP = 0x40746b#64) (h4 : (f .GPR)[4]! = sp - 88) :
    ⊢ □ rtCtx pm -∗ codeAt 0x407310#64 boCode -∗ boFr sp nj Gr -∗ rtWorld -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ boK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hc ⟨A, B, L, Sv⟩ HW HJ Hra K
  ihave ⟨W0, W1, W2, W3, W4⟩ := bo_L_open $$ L
  ihave ⟨%w1, W1⟩ := bo_word $$ W1
  ihave ⟨%w2, W2⟩ := bo_word $$ W2
  ihave ⟨%w3, W3⟩ := bo_word $$ W3
  generalize hF : f .GPR = F0 at *
  xstep Hc with W1 (v := w1)
  all_goals bo_noniris (try (rw [show F0[4]! + 8#64 = sp - 80 by rw [h4]; bv_omega]))
  all_goals bo_noniris (try mside)
  xstep Hc
  xstep Hc
  have s4 : (f .GPR)[4]! = sp - 88 := by bm_reg h4
  split at hrip
  · clear hgpr
    generalize hF1 : f .GPR = F1 at *
    xstep Hc with W2 (v := w2)
    all_goals bo_noniris (try (rw [show F1[4]! + 16#64 = sp - 72 by rw [s4]; bv_omega]))
    all_goals bo_noniris (try mside)
    xstep Hc with W3 (v := w3)
    all_goals bo_noniris (try (rw [show F1[4]! + 24#64 = sp - 64 by rw [s4]; bv_omega]))
    all_goals bo_noniris (try mside)
    have t4 : (f .GPR)[4]! = sp - 88 := by bm_reg s4
    clear hgpr
    generalize hF2 : f .GPR = F2 at *
    ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
    rw [ptsN_eq_bytes 8 (sp - 96) w0]
    have hs8 : F2[4]! - 8 = sp - 96 := by rw [t4]; bv_omega
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40797d#64 := ⟨_, rfl⟩
    xstep Hc with B writes (bytesOf 8 ra1)
    all_goals bo_noniris (try (rw [hs8]))
    all_goals bo_noniris (try (subst hra1; mside))
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = sp - 96 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
    ihave %hpm := rtCtx_pm $$ HC
    ihave #Ht := rtCtx_text $$ HC
    have Hn0 : rtCtx pm ⊢ bytesQ 0x419510#64 .discard pm (qword 0x7ff8000000000000#64) :=
      rtCtx_ro.trans (roImg_bytes (by decide +kernel))
    rw [← bytesOf_qword] at Hn0
    ihave #Hn := Hn0 $$ HC
    have M := bo_fmod (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hpm hcfg hrip rfl
    rw [h4c] at M
    iapply M $$ Ht Hn B
    iintro %f3 %⟨hcfg3, hrip3, h43, -⟩ - B
    subst hra1
    replace h43 : (f3 .GPR)[4]! = sp - 88 := by rw [h43]; bv_omega
    ihave B := bo_slot $$ B
    generalize hF3 : f3 .GPR = F3 at *
    xstep Hc with W1 (v := w1)
    all_goals bo_noniris (try (rw [show F3[4]! + 8#64 = sp - 80 by rw [h43]; bv_omega]))
    all_goals bo_noniris (try mside)
    xstep Hc; xstep Hc; xstep Hc
    have u4 : (f3 .GPR)[4]! = sp - 88 := by bm_reg h43
    rw [bytesOf_qword w1, bytesOf_qword w2, bytesOf_qword w3]
    ihave W1 := bo_slot $$ W1
    ihave W2 := bo_slot $$ W2
    ihave W3 := bo_slot $$ W3
    ihave L := bo_L_close $$ [W0 W1 W2 W3 W4]
    · iframe
    iapply (bo_mk hpr' hop hcfg hrip u4) $$ HC Hc [A B L Sv] HW HJ Hra K
    unfold boFr; iframe
  · xstep Hc; xstep Hc
    have u4 : (f .GPR)[4]! = sp - 88 := by bm_reg h4
    rw [bytesOf_qword w1, bytesOf_qword w2, bytesOf_qword w3]
    ihave W1 := bo_slot $$ W1
    ihave W2 := bo_slot $$ W2
    ihave W3 := bo_slot $$ W3
    ihave L := bo_L_close $$ [W0 W1 W2 W3 W4]
    · iframe
    iapply (bo_mk hpr' hop hcfg hrip u4) $$ HC Hc [A B L Sv] HW HJ Hra K
    unfold boFr; iframe

set_option maxHeartbeats 32000000 in
/-- `0x407465`: the `fprem` result stored to `[rsp+8]`. -/
theorem bo_modtail {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {op : BitVec 64}
    (hpr' : pm'.r = true) (hop : ¬(19 ≤ op.toNat ∧ op.toNat ≤ 26))
    (hcfg : Cfg f) (hrip : f .RIP = 0x407465#64) (h4 : (f .GPR)[4]! = sp - 88) :
    ⊢ □ rtCtx pm -∗ codeAt 0x407310#64 boCode -∗ boFr sp nj Gr -∗ rtWorld -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ boK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hc ⟨A, B, L, Sv⟩ HW HJ Hra K
  ihave ⟨W0, W1, W2, W3, W4⟩ := bo_L_open $$ L
  ihave ⟨%w1, W1⟩ := bo_word $$ W1
  generalize hF : f .GPR = F0 at *
  xstep Hc
  have s4 : (f .GPR)[4]! = sp - 88 := by bm_reg h4
  clear hgpr
  generalize hF1 : f .GPR = F1 at *
  obtain ⟨X, hX⟩ : ∃ X : BitVec 64, X = x87Out f := ⟨_, rfl⟩
  by_cases hw : x87Tag f (x87Phys f 0) ≠ 3#2 ∨ (f .x87_cw).extractLsb' 0 1 = 1#1
  · xstep Hc with W1 writes (bytesOf 8 X) (hw := hw)
    all_goals try (rw [← hX])
    all_goals bo_noniris (try (rw [show F1[4]! + 8#64 = sp - 80 by rw [s4]; bv_omega]))
    all_goals bo_noniris (try mside)
    have t4 : (f .GPR)[4]! = sp - 88 := by bm_reg s4
    rw [bytesOf_qword X]
    ihave W1 := bo_slot $$ W1
    ihave L := bo_L_close $$ [W0 W1 W2 W3 W4]
    · iframe
    iapply (bo_modfin hpr' hop hcfg hrip t4) $$ HC Hc [A B L Sv] HW HJ Hra K
    unfold boFr; iframe
  · have hnw : x87Tag f (x87Phys f 0) = 3#2 ∧ (f .x87_cw).extractLsb' 0 1 = 0#1 := by
      refine ⟨Classical.not_not.1 (not_or.1 hw).1, ?_⟩
      have h1 := (not_or.1 hw).2
      generalize (f .x87_cw).extractLsb' 0 1 = z at h1 ⊢
      bv_decide
    xstep Hc with W1 (hnw := hnw)
    all_goals bo_noniris (try (rw [show F1[4]! + 8#64 = sp - 80 by rw [s4]; bv_omega]))
    all_goals bo_noniris (try mside)
    have t4 : (f .GPR)[4]! = sp - 88 := by bm_reg s4
    rw [bytesOf_qword w1]
    ihave W1 := bo_slot $$ W1
    ihave L := bo_L_close $$ [W0 W1 W2 W3 W4]
    · iframe
    iapply (bo_modfin hpr' hop hcfg hrip t4) $$ HC Hc [A B L Sv] HW HJ Hra K
    unfold boFr; iframe

set_option maxHeartbeats 32000000 in
/-- The `fprem` loop at `0x40745c`. -/
theorem bo_modloop {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {op : BitVec 64}
    (hpr' : pm'.r = true) (hop : ¬(19 ≤ op.toNat ∧ op.toNat ≤ 26)) :
    ⊢ □ rtCtx pm -∗ codeAt 0x407310#64 boCode -∗
      ∀ f, ⌜Cfg f ∧ f .RIP = 0x40745c#64 ∧ (f .GPR)[4]! = sp - 88⌝ -∗ boFr sp nj Gr -∗ rtWorld -∗
      joinSt nj -∗ bytesQ sp dq' pm' (qword ra) -∗ boK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hc
  iloeb as IH
  iintro %f %⟨hcfg, hrip, h4⟩ Fr HW HJ Hra K
  generalize hF : f .GPR = F0 at *
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  have s4 : (f .GPR)[4]! = sp - 88 := by bm_reg h4
  split at hrip
  · iapply IH $$ %f %⟨hcfg, hrip, s4⟩ Fr HW HJ Hra K
  · iapply (bo_modtail hpr' hop hcfg hrip s4) $$ HC Hc Fr HW HJ Hra K

set_option maxHeartbeats 32000000 in
/-- `%` (`0x407438`). -/
theorem bo_mod {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {a b op : BitVec 64}
    (hpr' : pm'.r = true) (hop : ¬(19 ≤ op.toNat ∧ op.toNat ≤ 26)) (hsl : 8 * boWx nj ≤ sp.toNat)
    (hal : sp.toNat % 16 = 8) (hcfg : Cfg f) (hrip : f .RIP = 0x407438#64)
    (h4 : (f .GPR)[4]! = sp - 88) (h3 : (f .GPR)[3]! = a) (h5 : (f .GPR)[5]! = b) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x407310#64 boCode -∗ □ valOk a -∗ □ valOk b -∗ boFr sp nj Gr -∗
      rtWorld -∗ joinSt nj -∗ bytesQ sp dq' pm' (qword ra) -∗ boK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Ha #Hb ⟨A, B, L, Sv⟩ HW HJ Hra K
  ihave ⟨W0, W1, W2, W3, W4⟩ := bo_L_open $$ L
  ihave ⟨%w2, W2⟩ := bo_word $$ W2
  ihave ⟨%w3, W3⟩ := bo_word $$ W3
  generalize hF : f .GPR = F0 at *
  xstep Hc
  have q4 : (f .GPR)[4]! = sp - 88 := by bm_reg h4
  have q7 : (f .GPR)[7]! = b := by bm_reg h5
  have q3 : (f .GPR)[3]! = a := by bm_reg h3
  clear hgpr
  iapply (bo_tn (E := E) (pc := 0x40743b#64) (by simp) hsl hal hcfg hrip q4 q7) $$ HC HΦ Hc Hb A B HW HJ
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ A B HW HJ
  simp only [BitVec.reduceAdd] at hrip1
  have h31 : (f1 .GPR)[3]! = a := (hk1 3 (by decide)).trans q3
  clear hk1 q4 q3 q7
  generalize hF1 : f1 .GPR = F1 at *
  obtain ⟨V, hV⟩ : ∃ V : BitVec 64, V = ((f1 .ZMM)[0]!).extractLsb' 0 64 := ⟨_, rfl⟩
  xstep Hc
  xstep Hc with W2 writes (bytesOf 8 V)
  all_goals try (rw [← hV])
  all_goals bo_noniris (try (rw [show F1[4]! + 16#64 = sp - 72 by rw [h41]; bv_omega]))
  all_goals bo_noniris (try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h41, show sp - 88 + 16#64 = sp - 72 by bv_omega]))
  all_goals bo_noniris (try mside)
  have q4 : (f1 .GPR)[4]! = sp - 88 := by bm_reg h41
  have q7 : (f1 .GPR)[7]! = a := by bm_reg h31
  clear hgpr
  iapply (bo_tn (E := E) (pc := 0x407449#64) (by simp) hsl hal hcfg hrip q4 q7) $$ HC HΦ Hc Ha A B HW HJ
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ A B HW HJ
  simp only [BitVec.reduceAdd] at hrip2
  clear hk2
  generalize hF2 : f2 .GPR = F2 at *
  obtain ⟨V2, hV2⟩ : ∃ V : BitVec 64, V = ((f2 .ZMM)[0]!).extractLsb' 0 64 := ⟨_, rfl⟩
  xstep Hc with W2 (v := V)
  all_goals bo_noniris (try (rw [show F2[4]! + 16#64 = sp - 72 by rw [h42]; bv_omega]))
  all_goals bo_noniris (try mside)
  xstep Hc with W3 writes (bytesOf 8 V2)
  all_goals try (rw [← hV2])
  all_goals bo_noniris (try (rw [show F2[4]! + 24#64 = sp - 64 by rw [h42]; bv_omega]))
  all_goals bo_noniris (try (rw [hgpr]; rw [h42, show sp - 88 + 24#64 = sp - 64 by bv_omega]))
  all_goals bo_noniris (try mside)
  xstep Hc with W3 (v := V2)
  all_goals bo_noniris (try (rw [show F2[4]! + 24#64 = sp - 64 by rw [h42]; bv_omega]))
  all_goals bo_noniris (try (rw [hgpr]; rw [h42, show sp - 88 + 24#64 = sp - 64 by bv_omega]))
  all_goals bo_noniris (try mside)
  have s4 : (f2 .GPR)[4]! = sp - 88 := by bm_reg h42
  rw [bytesOf_qword V, bytesOf_qword V2]
  ihave W2 := bo_slot $$ W2
  ihave W3 := bo_slot $$ W3
  ihave L := bo_L_close $$ [W0 W1 W2 W3 W4]
  · iframe
  iapply (bo_modloop (E := E) (Φ := Φ) (sp := sp) (ra := ra) (Gr := Gr) hpr' hop) $$ HC Hc %f2
    %⟨hcfg, hrip, s4⟩ [A B L Sv] HW HJ Hra K
  unfold boFr; iframe

end heap

end SafeJIT.X86.Sep
