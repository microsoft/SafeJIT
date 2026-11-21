import SafeJITX86.Jit.XGenBuf
import SafeJITX86.Jit.XG.Arr
import SafeJITX86.Jit.Intf.XGenLeaf
import SafeJITX86.Jit.Intf.XGenOps
import SafeJITX86.Sep.StepTac
import SafeJITX86.Sep.LeafPtsN
import SafeJITX86.Sep.CompState

/-! `gen_set_global` (`src/x86_64/jit.c`): proof of `gen_set_global_spec`, a call to the
generator `load_stack` (`xgspec_call`) followed by an `emit` call. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `gen_set_global`, `0x40d6d0`–`0x40d715`. -/
def xsgCode : List Byte :=
  [0x55, 0x83, 0xea, 0x01, 0x48, 0x89, 0xfd, 0x53, 0x89, 0xf3, 0xbe, 0x0b, 0x00, 0x00, 0x00, 0xc1,
   0xe3, 0x03, 0x48, 0x83, 0xec, 0x08, 0xe8, 0x45, 0xf9, 0xff, 0xff, 0x53, 0x48, 0x89, 0xef, 0x41,
   0xb9, 0x01, 0x00, 0x00, 0x00, 0x6a, 0x0c, 0x41, 0xb8, 0x0b, 0x00, 0x00, 0x00, 0xb9, 0x89, 0x00,
   0x00, 0x00, 0x31, 0xf6, 0xba, 0x01, 0x00, 0x00, 0x00, 0xe8, 0xb2, 0xea, 0xff, 0xff, 0x48, 0x83,
   0xc4, 0x18, 0x5b, 0x5d, 0xc3]

variable [G : EngineGS]

theorem xsgCode_code : textCode ⊢ codeAt 0x40d6d0#64 xsgCode := textCode_code (by decide +kernel)

variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds load_stack_spec.Stmt]

set_option maxHeartbeats 16000000 in
spec_holds gen_set_global_spec := by
  have hm : Jit.jexec (Jit.genSetGlobal g d) e.i s =
      Jit.jexec (Jit.emit 0 1 0x89 11 true 12 (g * 8)) e.i (Jit.jexec (Jit.loadStack 11 (d - 1)) e.i s).2 := rfl
  unfold XGSpec XGSpecR
  rw [hm]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40d6d0#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hms := e.hms
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal ⊢
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xsgCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  ihave ⟨Hf, HW⟩ := xgW_push 3 (by omega) $$ HW
  rw [show n - 3 = n - 4 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 by rfl, show sp - 24 - 8 = sp - 32 by bv_omega,
    show sp - 24 + 8 = sp - 16 by bv_omega, show sp - 16 + 8 = sp - 8 by bv_omega]
  -- push rbp
  rw [ptsN_eq_bytes 8 (sp - 8) w3]
  xstep Hc with P3 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  -- sub $1,%edx
  have e2 : gpr32 f 2 = BitVec.ofInt 32 d := by unfold gpr32; xreg; exact h2
  xstep Hc
  rw [e2] at hgpr
  xstep Hc
  -- push rbx
  rw [ptsN_eq_bytes 8 (sp - 16) w2, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  have e6 : gpr32 f 6 = BitVec.ofNat 32 g := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6] at hgpr
  xstep Hc
  have e3 : gpr32 f 3 = BitVec.ofNat 32 g := by unfold gpr32; xreg; simp
  xstep Hc
  rw [e3, show (3#8 &&& 31#8) = 3#8 from rfl] at hgpr
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 32) w0, show sp - 32 = sp - 8 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d6eb#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 24 - 8 := by xreg; bv_omega
  have hdm : BitVec.ofInt 32 (d - 1) = BitVec.ofInt 32 d - 1#32 := by
    apply BitVec.eq_of_toInt_eq
    simp only [BitVec.toInt_ofInt, BitVec.toInt_sub]
    simp [Int.bmod_def]; omega
  have hfk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5
    have hx : i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have hf3 : (f .GPR)[3]! = BitVec.setWidth 64 (BitVec.ofNat 32 g <<< 3#8) := by xreg
  have hf5 : (f .GPR)[5]! = e.j := by xreg; exact h7
  have hcl : XGC e f &load_stack#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h7⟩
  ihave HS := load_stack_spec (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f) (s := s) (rd := 11) (k := d - 1)
    hcl (by omega) (by xreg; rfl) (by xreg; rw [hdm]; generalize BitVec.ofInt 32 d - 1#32 = x; bv_omega)
    (by decide) (by omega) (by omega) (by omega)
  rw [show sp - 8 - 8 - 8 - 8 = sp - 24 - 8 by bv_omega, show sp - 8 - 8 = sp - 16 by bv_omega]
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have g3 : (f2 .GPR)[3]! = BitVec.setWidth 64 (BitVec.ofNat 32 g <<< 3#8) := by rw [hk2 3 (by decide), hf3]
  have g5 : (f2 .GPR)[5]! = e.j := by rw [hk2 5 (by decide), hf5]
  have gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f2 .GPR)[i]! = Gr[i]! := fun i hi h3 h5 => by
    rw [hk2 i hi, hfk i hi h3 h5]
  clear hgpr hcfg hrip hcl hfk hf3 hf5 hk2
  subst hra1
  generalize hs1 : (Jit.jexec (Jit.loadStack 11 (d - 1)) e.i s).2 = s1 at *
  replace h42 : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; bv_omega
  rw [show n - 4 + 1 = n - 5 + 2 by omega]
  ihave ⟨Hg, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 5 + 2 - 2 = n - 6 + 1 by omega]
  ihave ⟨⟨%v0, Q0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%v1, Q1⟩, Hg⟩ := slots_succ.1 $$ Hg
  ihave ⟨⟨%v2, Q2⟩, -⟩ := slots_succ.1 $$ Hg
  rw [show sp - 24 - BitVec.ofNat 64 (8 * 2) = sp - 40 by bv_omega, show sp - 40 - 8 = sp - 48 by bv_omega,
    show sp - 40 + 8 = sp - 32 by bv_omega]
  generalize hG2 : f2 .GPR = G2 at *
  have hvg : (BitVec.setWidth 64 (BitVec.ofNat 32 g <<< 3#8)) = BitVec.ofNat 64 (g * 8) := by
    rw [show ∀ x : BitVec 32, x <<< 3#8 = x <<< 3 from fun _ => rfl]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  -- push rbx
  rw [ptsN_eq_bytes 8 (sp - 32) v2, show sp - 32 = sp - 24 - 8 by bv_omega]
  xstep Hc with Q2 writes (bytesOf 8 (BitVec.ofNat 64 (g * 8)))
  all_goals try (rw [h42])
  all_goals try (rw [g3, hvg])
  all_goals try mside
  rw [h42] at hgpr
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 40) v1, show sp - 40 = sp - 24 - 8 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 (12 : BitVec 64))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 48) v0, show sp - 48 = sp - 24 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40d70e#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra2)
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f2 .GPR)[4]! = sp - 40 - 8 := by xreg; bv_omega
  have hfk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G2[i]! := by
    intro i hi
    have hx : i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have hce : XGC e f2 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g5⟩
  have hvd : (BitVec.ofNat 64 (g * 8)).setWidth 32 = BitVec.ofInt 32 ((g : Int) * 8) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_ofInt]
    simp [BitVec.toInt_eq_toNat_bmod, Int.bmod]
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (s := s1) (va := 12) (vd := BitVec.ofNat 64 (g * 8))
    (pfx := 0) (w := 1) (opc := 0x89) (reg := 11) (rm := 12) (mem := true)
    (disp := (g : Int) * 8) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
    (by have := xg_loadStack_len 11 (d - 1) e.i s; rw [hs1] at this; omega))
  ihave HM := M
  rw [show sp - 24 - 8 - 8 - 8 = sp - 40 - 8 by bv_omega,
    show sp - 24 - 8 - 8 = sp - 40 by bv_omega, show sp - 24 - 8 = sp - 32 by bv_omega]
  iapply (xgspecR_call (ra := ra2) h4d (by bv_omega)) $$ HM HP HW [Q1 Q2] Q0
  · unfold emitArgs
    rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
    ihave Q1 := ptsN_of_bytes $$ Q1
    ihave Q2 := ptsN_of_bytes $$ Q2
    iframe Q1 Q2
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Q1, Q2⟩ HW
  rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
  replace h43 : (f3 .GPR)[4]! = sp - 40 := by rw [h43]; bv_omega
  have gk3 : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f3 .GPR)[i]! = Gr[i]! := fun i hi h3 h5 => by
    rw [hk3 i hi, hfk i hi, gk i hi h3 h5]
  clear hgpr hcfg hrip M hce hfk hk3
  subst hra2
  generalize hs2 : (Jit.jexec (Jit.emit 0 1 0x89 11 true 12 ((g : Int) * 8)) e.i s1).2 = s2 at *
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc
  have g1 : (f3 .GPR)[4]! = sp - 16 := by xreg; rw [h43]; bv_omega
  have gka : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5
    have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4)]; exact gk3 i hi h3 h5
  generalize hG4 : f3 .GPR = G4 at *
  xstep Hc with P2 (v := Gr[3]!)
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
  xstep Hc with P3 (v := Gr[5]!)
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
  iapply Hk $$ %f3 %hret [HW P1 P2 P3 Q1 Q2] Hr
  isplitr
  · ipureintro; trivial
  ihave HW := xgW_pop (e := e) (sp := sp - 24) (n := n - 3) (s := s2) 2 (by omega) (by bv_omega) $$ [HW Q1 Q2]
  · rw [show sp - 24 - BitVec.ofNat 64 (8 * 2) = sp - 40 by bv_omega, show n - 3 - 2 = n - 6 + 1 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [Q1]
    · iexists _; iexact Q1
    rw [show sp - 40 + 8 = sp - 32 by bv_omega]
    iapply slots_succ.2
    isplitl [Q2]
    · iexists _; iexact Q2
    iapply slots_zero
  iapply (xgW_pop (e := e) 3 (by omega) (by omega))
  rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 from rfl]
  iframe HW
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P3 := ptsN_of_bytes $$ P3
  iapply slots_succ.2
  isplitl [P1]
  · iexists _; iexact P1
  rw [show sp - 24 + 8 = sp - 16 by bv_omega]
  iapply slots_succ.2
  isplitl [P2]
  · iexists _; iexact P2
  rw [show sp - 16 + 8 = sp - 8 by bv_omega]
  iapply slots_succ.2
  isplitl [P3]
  · iexists _; iexact P3
  iapply slots_zero

end SafeJIT.X86.Sep
