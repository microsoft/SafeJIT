/-
`rt_binop`'s arithmetic operators `-`, `*`, `/` and numeric `+`: `to_number` both operands,
then the SSE operation and `mk_number`.
-/
import SafeJIT.X86.Sep.BinopBase

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS] [J : SafeJIT.Sep.JitModel]
variable [SafeJIT.Holds to_number_spec.Stmt] [SafeJIT.Holds to_int32_spec.Stmt]
variable [SafeJIT.Holds mk_number_spec.Stmt]

section heap
set_option maxRecDepth 100000

theorem bo_L_open {sp : Addr} :
    slots (sp - 88) 5 ⊢ slots (sp - 88) 1 ∗ slots (sp - 80) 1 ∗ slots (sp - 72) 1 ∗ slots (sp - 64) 1 ∗
      slots (sp - 56) 1 := by
  iintro L
  ihave ⟨L0, L⟩ := (slots_split (a := sp - 88) (b := sp - 80) 1 4 (by bv_omega)).1 $$ L
  ihave ⟨L1, L⟩ := (slots_split (a := sp - 80) (b := sp - 72) 1 3 (by bv_omega)).1 $$ L
  ihave ⟨L2, L⟩ := (slots_split (a := sp - 72) (b := sp - 64) 1 2 (by bv_omega)).1 $$ L
  ihave ⟨L3, L4⟩ := (slots_split (a := sp - 64) (b := sp - 56) 1 1 (by bv_omega)).1 $$ L
  iframe

theorem bo_L_close {sp : Addr} :
    slots (sp - 88) 1 ∗ slots (sp - 80) 1 ∗ slots (sp - 72) 1 ∗ slots (sp - 64) 1 ∗ slots (sp - 56) 1 ⊢
      slots (sp - 88) 5 := by
  iintro ⟨L0, L1, L2, L3, L4⟩
  ihave L := (slots_cat (a := sp - 64) (b := sp - 56) 1 1 (by bv_omega)) $$ L3 L4
  ihave L := (slots_cat (a := sp - 72) (b := sp - 64) 1 2 (by bv_omega)) $$ L2 L
  ihave L := (slots_cat (a := sp - 80) (b := sp - 72) 1 3 (by bv_omega)) $$ L1 L
  iapply (slots_cat (a := sp - 88) (b := sp - 80) 1 4 (by bv_omega)) $$ L0 L

theorem bo_word {a : Addr} : slots a 1 ⊢ ∃ w : BitVec 64, bytesAt a rwPerm (bytesOf 8 w) := by
  iintro L
  ihave ⟨⟨%w, L⟩, -⟩ := slots_succ.1 $$ L
  iexists w
  rw [ptsN_eq_bytes]
  iexact L

set_option maxHeartbeats 16000000 in
/-- `/` (`0x407400`) and `-` (`0x4076c0`). -/
theorem bo_divsub {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {a b op : BitVec 64} {pc : Addr}
    (hpc : pc = 0x407400#64 ∨ pc = 0x4076c0#64)
    (hpr' : pm'.r = true) (hop : ¬(19 ≤ op.toNat ∧ op.toNat ≤ 26)) (hsl : 8 * boWx nj ≤ sp.toNat)
    (hal : sp.toNat % 16 = 8) (hcfg : Cfg f) (hrip : f .RIP = pc) (h4 : (f .GPR)[4]! = sp - 88)
    (h5 : (f .GPR)[5]! = b) (h6 : (f .GPR)[6]! = a) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x407310#64 boCode -∗ □ valOk a -∗ □ valOk b -∗ boFr sp nj Gr -∗
      rtWorld -∗ joinSt nj -∗ bytesQ sp dq' pm' (qword ra) -∗ boK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Ha #Hb ⟨A, B, Fr⟩ HW HJ Hra K
  generalize hF : f .GPR = F0 at *
  rcases hpc with rfl | rfl
  · xstep Hc
    have q4 : (f .GPR)[4]! = sp - 88 := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
    have q7 : (f .GPR)[7]! = a := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact h6
    have q5 : (f .GPR)[5]! = b := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5
    clear hgpr
    iapply (bo_tn (E := E) (pc := 0x407403#64) (by simp) hsl hal hcfg hrip q4 q7) $$ HC HΦ Hc Ha A B HW HJ
    iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ A B HW HJ
    simp only [BitVec.reduceAdd] at hrip1
    have h51 : (f1 .GPR)[5]! = b := (hk1 5 (by decide)).trans q5
    clear hk1 q4 q5 q7
    generalize hF1 : f1 .GPR = F1 at *
    xstep Hc; xstep Hc
    have q4 : (f1 .GPR)[4]! = sp - 88 := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h41
    have q7 : (f1 .GPR)[7]! = b := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h51
    clear hgpr
    iapply (bo_tn (E := E) (pc := 0x407410#64) (by simp) hsl hal hcfg hrip q4 q7) $$ HC HΦ Hc Hb A B HW HJ
    iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ A B HW HJ
    simp only [BitVec.reduceAdd] at hrip2
    clear hk2
    generalize hF2 : f2 .GPR = F2 at *
    xstep Hc; xstep Hc; xstep Hc
    have s4 : (f2 .GPR)[4]! = sp - 88 := by first | exact h42 | (rw [hgpr]; exact h42) | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h42)
    iapply (bo_mk hpr' hop hcfg hrip s4) $$ HC Hc [A B Fr] HW HJ Hra K
    unfold boFr; iframe
  · xstep Hc
    have q4 : (f .GPR)[4]! = sp - 88 := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
    have q7 : (f .GPR)[7]! = a := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact h6
    have q5 : (f .GPR)[5]! = b := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5
    clear hgpr
    iapply (bo_tn (E := E) (pc := 0x4076c3#64) (by simp) hsl hal hcfg hrip q4 q7) $$ HC HΦ Hc Ha A B HW HJ
    iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ A B HW HJ
    simp only [BitVec.reduceAdd] at hrip1
    have h51 : (f1 .GPR)[5]! = b := (hk1 5 (by decide)).trans q5
    clear hk1 q4 q5 q7
    generalize hF1 : f1 .GPR = F1 at *
    xstep Hc; xstep Hc
    have q4 : (f1 .GPR)[4]! = sp - 88 := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h41
    have q7 : (f1 .GPR)[7]! = b := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h51
    clear hgpr
    iapply (bo_tn (E := E) (pc := 0x4076d0#64) (by simp) hsl hal hcfg hrip q4 q7) $$ HC HΦ Hc Hb A B HW HJ
    iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ A B HW HJ
    simp only [BitVec.reduceAdd] at hrip2
    clear hk2
    generalize hF2 : f2 .GPR = F2 at *
    xstep Hc; xstep Hc; xstep Hc; xstep Hc
    have s4 : (f2 .GPR)[4]! = sp - 88 := by first | exact h42 | (rw [hgpr]; exact h42) | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h42)
    iapply (bo_mk hpr' hop hcfg hrip s4) $$ HC Hc [A B Fr] HW HJ Hra K
    unfold boFr; iframe

set_option maxHeartbeats 16000000 in
/-- `*` (`0x4076f0`) and numeric `+` (`0x40773a`). -/
theorem bo_muladd {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {a b op : BitVec 64} {pc : Addr}
    (hpc : pc = 0x4076f0#64 ∨ pc = 0x40773a#64)
    (hpr' : pm'.r = true) (hop : ¬(19 ≤ op.toNat ∧ op.toNat ≤ 26)) (hsl : 8 * boWx nj ≤ sp.toNat)
    (hal : sp.toNat % 16 = 8) (hcfg : Cfg f) (hrip : f .RIP = pc) (h4 : (f .GPR)[4]! = sp - 88)
    (h3 : (f .GPR)[3]! = a) (h5 : (f .GPR)[5]! = b) (h6 : (f .GPR)[6]! = a) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x407310#64 boCode -∗ □ valOk a -∗ □ valOk b -∗ boFr sp nj Gr -∗
      rtWorld -∗ joinSt nj -∗ bytesQ sp dq' pm' (qword ra) -∗ boK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Ha #Hb ⟨A, B, L, Sv⟩ HW HJ Hra K
  ihave ⟨W0, W1, W2, W3, W4⟩ := bo_L_open $$ L
  ihave ⟨%w1, W1⟩ := bo_word $$ W1
  generalize hF : f .GPR = F0 at *
  rcases hpc with rfl | rfl
  · xstep Hc
    have q4 : (f .GPR)[4]! = sp - 88 := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
    have q7 : (f .GPR)[7]! = a := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact h6
    have q5 : (f .GPR)[5]! = b := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5
    clear hgpr
    iapply (bo_tn (E := E) (pc := 0x4076f3#64) (by simp) hsl hal hcfg hrip q4 q7) $$ HC HΦ Hc Ha A B HW HJ
    iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ A B HW HJ
    simp only [BitVec.reduceAdd] at hrip1
    have h51 : (f1 .GPR)[5]! = b := (hk1 5 (by decide)).trans q5
    clear hk1 q4 q5 q7
    generalize hF1 : f1 .GPR = F1 at *
    obtain ⟨V, hV⟩ : ∃ V : BitVec 64, V = ((f1 .ZMM)[0]!).extractLsb' 0 64 := ⟨_, rfl⟩
    xstep Hc
    xstep Hc with W1 writes (bytesOf 8 V)
    all_goals try (rw [← hV])
    all_goals bo_noniris (try (rw [show F1[4]! + 8#64 = sp - 80 by rw [h41]; bv_omega]))
    all_goals bo_noniris (try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h41, show sp - 88 + 8#64 = sp - 80 by bv_omega]))
    all_goals bo_noniris (try mside)
    have q4 : (f1 .GPR)[4]! = sp - 88 := by first | exact h41 | (rw [hgpr]; exact h41) | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h41)
    have q7 : (f1 .GPR)[7]! = b := by
      first
        | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact h51)
        | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h51)
    clear hgpr
    iapply (bo_tn (E := E) (pc := 0x407701#64) (by simp) hsl hal hcfg hrip q4 q7) $$ HC HΦ Hc Hb A B HW HJ
    iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ A B HW HJ
    simp only [BitVec.reduceAdd] at hrip2
    clear hk2
    generalize hF2 : f2 .GPR = F2 at *
    xstep Hc with W1 (v := V)
    all_goals bo_noniris (try (rw [show F2[4]! + 8#64 = sp - 80 by rw [h42]; bv_omega]))
    all_goals bo_noniris (try mside)
    xstep Hc
    have s4 : (f2 .GPR)[4]! = sp - 88 := by first | exact h42 | (rw [hgpr]; exact h42) | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h42)
    rw [bytesOf_qword]
    ihave W1 : slots (sp - 80) 1 $$ [W1]
    · iapply bo_slot $$ W1
    ihave L := bo_L_close $$ [W0 W1 W2 W3 W4]
    · iframe
    iapply (bo_mk hpr' hop hcfg hrip s4) $$ HC Hc [A B L Sv] HW HJ Hra K
    unfold boFr; iframe
  · xstep Hc
    have q4 : (f .GPR)[4]! = sp - 88 := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
    have q7 : (f .GPR)[7]! = a := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact h3
    have q5 : (f .GPR)[5]! = b := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5
    clear hgpr
    iapply (bo_tn (E := E) (pc := 0x40773d#64) (by simp) hsl hal hcfg hrip q4 q7) $$ HC HΦ Hc Ha A B HW HJ
    iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ A B HW HJ
    simp only [BitVec.reduceAdd] at hrip1
    have h51 : (f1 .GPR)[5]! = b := (hk1 5 (by decide)).trans q5
    clear hk1 q4 q5 q7
    generalize hF1 : f1 .GPR = F1 at *
    obtain ⟨V, hV⟩ : ∃ V : BitVec 64, V = ((f1 .ZMM)[0]!).extractLsb' 0 64 := ⟨_, rfl⟩
    xstep Hc
    xstep Hc with W1 writes (bytesOf 8 V)
    all_goals try (rw [← hV])
    all_goals bo_noniris (try (rw [show F1[4]! + 8#64 = sp - 80 by rw [h41]; bv_omega]))
    all_goals bo_noniris (try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h41, show sp - 88 + 8#64 = sp - 80 by bv_omega]))
    all_goals bo_noniris (try mside)
    have q4 : (f1 .GPR)[4]! = sp - 88 := by first | exact h41 | (rw [hgpr]; exact h41) | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h41)
    have q7 : (f1 .GPR)[7]! = b := by
      first
        | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact h51)
        | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h51)
    clear hgpr
    iapply (bo_tn (E := E) (pc := 0x40774b#64) (by simp) hsl hal hcfg hrip q4 q7) $$ HC HΦ Hc Hb A B HW HJ
    iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ A B HW HJ
    simp only [BitVec.reduceAdd] at hrip2
    clear hk2
    generalize hF2 : f2 .GPR = F2 at *
    xstep Hc with W1 (v := V)
    all_goals bo_noniris (try (rw [show F2[4]! + 8#64 = sp - 80 by rw [h42]; bv_omega]))
    all_goals bo_noniris (try mside)
    xstep Hc
    have s4 : (f2 .GPR)[4]! = sp - 88 := by first | exact h42 | (rw [hgpr]; exact h42) | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h42)
    rw [bytesOf_qword]
    ihave W1 : slots (sp - 80) 1 $$ [W1]
    · iapply bo_slot $$ W1
    ihave L := bo_L_close $$ [W0 W1 W2 W3 W4]
    · iframe
    iapply (bo_mk hpr' hop hcfg hrip s4) $$ HC Hc [A B L Sv] HW HJ Hra K
    unfold boFr; iframe

end heap

end SafeJIT.X86.Sep
