import SafeJITX86.Jit.XGenBuf
import SafeJITX86.Jit.XG.Arr
import SafeJITX86.Jit.Intf.XGenLeaf
import SafeJITX86.Sep.StepTac
import SafeJITX86.Sep.LeafPtsN
import SafeJITX86.Sep.CompState

/-! `box_int` (`src/x86_64/jit.c`): proof of `box_int_spec`, two `emit` calls in sequence
(saving `rbx`/`rbp` in the frame). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `box_int`, `0x40cc10`–`0x40cc59`. -/
def xbiCode : List Byte :=
  [0x55, 0x41, 0x89, 0xf0, 0x45, 0x31, 0xc9, 0xb9, 0x89, 0x00, 0x00, 0x00, 0x53, 0x31, 0xd2, 0x89,
   0xf3, 0x48, 0x89, 0xfd, 0x48, 0x83, 0xec, 0x08, 0x6a, 0x00, 0x56, 0x31, 0xf6, 0xe8, 0x8e, 0xf5,
   0xff, 0xff, 0x6a, 0x00, 0x48, 0x89, 0xef, 0x45, 0x31, 0xc9, 0x53, 0x41, 0xb8, 0x0e, 0x00, 0x00,
   0x00, 0xb9, 0x09, 0x00, 0x00, 0x00, 0x31, 0xf6, 0xba, 0x01, 0x00, 0x00, 0x00, 0xe8, 0x6e, 0xf5,
   0xff, 0xff, 0x48, 0x83, 0xc4, 0x28, 0x5b, 0x5d, 0xc3]

variable [G : EngineGS]

theorem xbiCode_code : textCode ⊢ codeAt 0x40cc10#64 xbiCode := textCode_code (by decide +kernel)

variable [SafeJIT.Holds emit_os_spec.Stmt]

set_option hygiene false in
/-- A register of `f` after some steps (`hgpr` the `Vector.set!` chain). -/
macro "xreg" : tactic => `(tactic|
  (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]))

set_option maxHeartbeats 16000000 in
spec_holds box_int_spec := by
  have hm : Jit.jexec (Jit.boxInt r) e.i s =
      Jit.jexec (Jit.emit 0 1 9 14 false r 0) e.i (Jit.jexec (Jit.emit 0 0 0x89 r false r 0) e.i s).2 := rfl
  unfold XGSpec XGSpecR
  rw [hm]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40cc10#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal ⊢
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xbiCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  ihave ⟨Hf, HW⟩ := xgW_push 5 (by omega) $$ HW
  rw [show n - 5 = n - 6 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, P4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, P5⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 by rfl, show sp - 40 - 8 = sp - 48 by bv_omega,
    show sp - 40 + 8 = sp - 32 by bv_omega, show sp - 32 + 8 = sp - 24 by bv_omega,
    show sp - 24 + 8 = sp - 16 by bv_omega, show sp - 16 + 8 = sp - 8 by bv_omega]
  have hz : (BitVec.ofNat 32 r).setWidth 64 = BitVec.ofNat 64 r := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have e6 : gpr32 f 6 = BitVec.ofNat 32 r := by unfold gpr32; rw [hG]; exact h6
  -- push rbp
  rw [ptsN_eq_bytes 8 (sp - 8) w5]
  xstep Hc with P5 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  have e6 : gpr32 f 6 = BitVec.ofNat 32 r := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6, hz] at hgpr
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 16) w4, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P4 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  xstep Hc
  have e6 : gpr32 f 6 = BitVec.ofNat 32 r := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6, hz] at hgpr
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 32) w2, show sp - 32 = sp - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try mside
  have h6b : (f .GPR)[6]! = Gr[6]! := by xreg
  rw [ptsN_eq_bytes 8 (sp - 40) w1, show sp - 40 = sp - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P1 writes (bytesOf 8 Gr[6]!)
  all_goals try (rw [h6b])
  all_goals try mside
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 48) w0, show sp - 48 = sp - 8 - 8 - 8 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40cc32#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; bv_omega
  have hfk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | simp (disch := decide) only [vector_set!_getElem!_ne]
  have hf3 : (f .GPR)[3]! = BitVec.ofNat 64 r := by xreg
  have hf5 : (f .GPR)[5]! = e.j := by xreg; exact h7
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h7⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (s := s) (va := Gr[6]!) (vd := 0)
    (pfx := 0) (w := 0) (opc := 0x89) (reg := r) (rm := r) (mem := false) (disp := 0) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; simp) (by xreg; rfl)
    h6 (by decide) (by decide) (by decide) (by decide) hr hr (by decide) (by decide)
    (by omega))
  ihave HM := M
  rw [show sp - 8 - 8 - 8 - 8 - 8 - 8 = sp - 40 - 8 by bv_omega,
    show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega, show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega,
    show sp - 8 - 8 = sp - 16 by bv_omega]
  iapply (xgspecR_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW [P1 P2] P0
  · unfold emitArgs
    rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
    ihave P1 := ptsN_of_bytes $$ P1
    ihave P2 := ptsN_of_bytes $$ P2
    iframe P1 P2
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨P1, P2⟩ HW
  rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
  have g3 : (f2 .GPR)[3]! = BitVec.ofNat 64 r := by rw [hk2 3 (by decide), hf3]
  have g5 : (f2 .GPR)[5]! = e.j := by rw [hk2 5 (by decide), hf5]
  have gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f2 .GPR)[i]! = Gr[i]! := fun i hi h3 h5 => by
    rw [hk2 i hi, hfk i hi h3 h5]
  clear hgpr hcfg hrip M hce hfk hf3 hf5 hk2
  subst hra1
  generalize hs1 : (Jit.jexec (Jit.emit 0 0 0x89 r false r 0) e.i s).2 = s1 at *
  replace h42 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; bv_omega
  rw [show n - 6 + 1 = n - 7 + 2 by omega]
  ihave ⟨Hg, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 7 + 2 - 2 = n - 8 + 1 by omega]
  ihave ⟨⟨%v0, Q0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%v1, Q1⟩, Hg⟩ := slots_succ.1 $$ Hg
  ihave ⟨⟨%v2, Q2⟩, -⟩ := slots_succ.1 $$ Hg
  rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show sp - 56 - 8 = sp - 64 by bv_omega,
    show sp - 56 + 8 = sp - 48 by bv_omega]
  generalize hG2 : f2 .GPR = G2 at *
  rw [ptsN_eq_bytes 8 (sp - 48) v2, show sp - 48 = sp - 40 - 8 by bv_omega]
  xstep Hc with Q2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  rw [h42] at hgpr
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 56) v1, show sp - 56 = sp - 40 - 8 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 (BitVec.ofNat 64 r))
  all_goals try (rw [g3])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 64) v0, show sp - 64 = sp - 40 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40cc52#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra2)
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f2 .GPR)[4]! = sp - 56 - 8 := by xreg; bv_omega
  have hfk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G2[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hce : XGC e f2 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g5⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 8) (s := s1) (va := BitVec.ofNat 64 r) (vd := 0)
    (pfx := 0) (w := 1) (opc := 9) (reg := 14) (rm := r) (mem := false) (disp := 0) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by simp) (by decide) (by decide) (by decide) (by decide) (by decide) hr (by decide) (by decide)
    (by have := xg_emit_len 0 0 0x89 r false r 0 e.i s; rw [hs1] at this; omega))
  ihave HM := M
  rw [show sp - 40 - 8 - 8 - 8 = sp - 56 - 8 by bv_omega,
    show sp - 40 - 8 - 8 = sp - 56 by bv_omega, show sp - 40 - 8 = sp - 48 by bv_omega]
  iapply (xgspecR_call (ra := ra2) h4d (by bv_omega)) $$ HM HP HW [Q1 Q2] Q0
  · unfold emitArgs
    rw [h4d, show sp - 56 - 8 + 8#64 = sp - 56 by bv_omega, show sp - 56 - 8 + 16#64 = sp - 48 by bv_omega]
    ihave Q1 := ptsN_of_bytes $$ Q1
    ihave Q2 := ptsN_of_bytes $$ Q2
    iframe Q1 Q2
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Q1, Q2⟩ HW
  rw [h4d, show sp - 56 - 8 + 8#64 = sp - 56 by bv_omega, show sp - 56 - 8 + 16#64 = sp - 48 by bv_omega]
  replace h43 : (f3 .GPR)[4]! = sp - 56 := by rw [h43]; bv_omega
  have gk3 : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f3 .GPR)[i]! = Gr[i]! := fun i hi h3 h5 => by
    rw [hk3 i hi, hfk i hi, gk i hi h3 h5]
  clear hgpr hcfg hrip M hce hfk hk3
  subst hra2
  generalize hs2 : (Jit.jexec (Jit.emit 0 1 9 14 false r 0) e.i s1).2 = s2 at *
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc
  have g1 : (f3 .GPR)[4]! = sp - 16 := by xreg; rw [h43]; bv_omega
  have gka : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5
    have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4)]; exact gk3 i hi h3 h5
  generalize hG4 : f3 .GPR = G4 at *
  xstep Hc with P4 (v := Gr[3]!)
  all_goals try (rw [g1])
  all_goals try mside
  have g2 : (f3 .GPR)[4]! = sp - 8 := by xreg; rw [g1]; bv_omega
  have g3 : (f3 .GPR)[3]! = Gr[3]! := by xreg
  have gk : ∀ i ∈ calleeSaved, i ≠ 5 → (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi h5
    by_cases h3 : i = 3
    · subst h3; exact g3
    have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h3), vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4)]
    exact gka i hi h3 h5
  generalize hG5 : f3 .GPR = G5 at *
  xstep Hc with P5 (v := Gr[5]!)
  all_goals try (rw [g2])
  all_goals try mside
  have g4 : (f3 .GPR)[4]! = sp := by xreg; rw [g2]; bv_omega
  have gk' : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi
    by_cases h5 : i = 5
    · subst h5; xreg
    have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h5), vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4)]
    exact gk i hi h5
  generalize hG6 : f3 .GPR = G6 at *
  xstep Hc with Hr (v := ra)
  all_goals try (rw [g4])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f3 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4]
    · intro i hi
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), gk' i hi]
  iapply Hk $$ %f3 %hret [HW P1 P2 P3 P4 P5 Q1 Q2] Hr
  isplitr
  · ipureintro; trivial
  ihave HW := xgW_pop (e := e) (sp := sp - 40) (n := n - 5) (s := s2) 2 (by omega) (by bv_omega) $$ [HW Q1 Q2]
  · rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show n - 5 - 2 = n - 8 + 1 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [Q1]
    · iexists _; iexact Q1
    rw [show sp - 56 + 8 = sp - 48 by bv_omega]
    iapply slots_succ.2
    isplitl [Q2]
    · iexists _; iexact Q2
    iapply slots_zero
  iapply (xgW_pop (e := e) 5 (by omega) (by omega))
  rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 from rfl]
  iframe HW
  ihave P4 := ptsN_of_bytes $$ P4
  ihave P5 := ptsN_of_bytes $$ P5
  iapply slots_succ.2
  isplitl [P1]
  · iexists _; iexact P1
  rw [show sp - 40 + 8 = sp - 32 by bv_omega]
  iapply slots_succ.2
  isplitl [P2]
  · iexists _; iexact P2
  rw [show sp - 32 + 8 = sp - 24 by bv_omega]
  iapply slots_succ.2
  isplitl [P3]
  · iexists _; iexact P3
  rw [show sp - 24 + 8 = sp - 16 by bv_omega]
  iapply slots_succ.2
  isplitl [P4]
  · iexists _; iexact P4
  rw [show sp - 16 + 8 = sp - 8 by bv_omega]
  iapply slots_succ.2
  isplitl [P5]
  · iexists _; iexact P5
  iapply slots_zero

end SafeJIT.X86.Sep
