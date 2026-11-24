import SafeJIT.X86.Jit.XG.VsBase
import SafeJIT.X86.Jit.Intf.XGenLeaf

/-! `load_local` (`src/x86_64/jit.c`): proof of `load_local_spec`. A register local (`l ≤ 3`)
is a `mov rd, R(l)` (the register from the rodata table `0x419de0`), else a frame load. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `load_local`, `0x40d530`–`0x40d58c`. -/
def xllCode : List Byte :=
  [0x48, 0x83, 0xec, 0x08, 0x41, 0x89, 0xf0, 0x83, 0xfa, 0x03, 0x7f, 0x2c, 0x6a, 0x00, 0x48, 0x63,
   0xd2, 0xb9, 0x89, 0x00, 0x00, 0x00, 0x45, 0x31, 0xc9, 0x56, 0x44, 0x8b, 0x04, 0x95, 0xe0, 0x9d,
   0x41, 0x00, 0x31, 0xf6, 0xba, 0x01, 0x00, 0x00, 0x00, 0xe8, 0xc2, 0xed, 0xff, 0xff, 0x59, 0x5e,
   0x48, 0x83, 0xc4, 0x08, 0xc3, 0x0f, 0x1f, 0x00, 0xc1, 0xe2, 0x03, 0x41, 0xb9, 0x01, 0x00, 0x00,
   0x00, 0xb9, 0x8b, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x52, 0xba, 0x01, 0x00, 0x00, 0x00, 0x6a, 0x03,
   0xe8, 0x9b, 0xed, 0xff, 0xff, 0x58, 0x5a, 0x48, 0x83, 0xc4, 0x08, 0xc3]

variable [G : EngineGS]

theorem xllCode_code : textCode ⊢ codeAt 0x40d530#64 xllCode := textCode_code (by decide +kernel)

variable [SafeJIT.Holds emit_os_spec.Stmt]

set_option maxHeartbeats 8000000 in
spec_holds load_local_spec := by
  unfold XGSpec XGSpecR
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40d530#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have e6 : gpr32 f 6 = BitVec.ofNat 32 rd := h6
  have e2 : gpr32 f 2 = BitVec.ofNat 32 l := h2
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal ⊢
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xllCode_code) $$ HP
  ihave #HC := gP_ctx $$ HP
  ihave %hpr := rtCtx_pm $$ HC
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  ihave ⟨Hf, HW⟩ := xgW_push 3 (by omega) $$ HW
  rw [show n - 3 = n - 4 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 by rfl, show sp - 24 - 8 = sp - 32 by bv_omega,
    show sp - 24 + 8 = sp - 16 by bv_omega]
  -- sub $8,%rsp; mov %esi,%r8d; cmp $3,%edx; jg
  xstep Hc
  rw [hsp] at hgpr
  have e6 : gpr32 f 6 = BitVec.ofNat 32 rd := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6] at hgpr
  have e2 : gpr32 f 2 = BitVec.ofNat 32 l := by unfold gpr32; xreg; exact h2
  xstep Hc
  rw [e2] at hzf hsf hof
  xstep Hc
  have h4a : (f .GPR)[4]! = sp - 8 := by xreg; rfl
  have hk : ∀ i ∈ calleeSaved, i ≠ 4 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h4
    have : i ≠ 8 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have x2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 l := by xreg; exact h2
  have x6 : (f .GPR)[6]! = Gr[6]! := by xreg
  have x7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  have x8 : (f .GPR)[8]! = BitVec.ofNat 64 rd := by xreg; apply BitVec.eq_of_toNat_eq; simp; omega
  clear hgpr
  generalize hGa : f .GPR = Ga at *
  have hlb : (BitVec.ofNat 32 l).toNat = l := by simp; omega
  have key : ∀ x : BitVec 32, x < 65536#32 → ((BitVec.ofBool (x - 3#32 == 0) = 0#1 ∧
      BitVec.ofBool (x - 3#32).msb = BitVec.ofBool (x.ssubOverflow 3#32)) ↔ 3#32 < x) := by
    intro x; bv_decide
  have hkey := key (BitVec.ofNat 32 l) (by rw [BitVec.lt_def, hlb]; simp; omega)
  rw [BitVec.lt_def, hlb, show (3#32).toNat = 3 from rfl] at hkey
  split at hrip
  · -- a frame local
    rename_i hz
    have hl4 : ¬ l < 4 := by have := hkey.1 hz; omega
    rw [show Jit.loadLocal rd l = Jit.emit 0 1 0x8b rd true 3 ((l : Int) * 8) by
      simp [Jit.loadLocal, Jit.LOAD, Jit.NLREG, Jit.R_SLOTS, Jit.RBX, Jit.localOff, hl4]]
    have y2 : gpr32 f 2 = BitVec.ofNat 32 l := by unfold gpr32; rw [hGa]; exact x2
    xstep Hc
    rw [y2, show (3#8 &&& 31#8) = 3#8 from rfl] at hgpr
    xstep Hc
    xstep Hc
    xstep Hc
    have hvd : (BitVec.setWidth 64 (BitVec.ofNat 32 l <<< 3#8)).setWidth 32 = BitVec.ofInt 32 ((l : Int) * 8) := by
      rw [show ((l : Int) * 8) = ((l * 8 : Nat) : Int) by push_cast; rfl, BitVec.ofInt_natCast]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    generalize hvv : BitVec.setWidth 64 (BitVec.ofNat 32 l <<< 3#8) = vd at *
    rw [ptsN_eq_bytes 8 (sp - 16) w2]
    xstep Hc with P2 writes (bytesOf 8 vd)
    all_goals try (rw [show Ga[4]! - 8 = sp - 16 by rw [h4a]; bv_omega])
    all_goals try (rw [show (f .GPR)[2]! = vd by xreg])
    all_goals try mside
    xstep Hc
    rw [ptsN_eq_bytes 8 (sp - 24) w1]
    xstep Hc with P1 writes (bytesOf 8 (3 : BitVec 64))
    all_goals try (rw [show Ga[4]! - 8 - 8 = sp - 24 by rw [h4a]; bv_omega])
    all_goals try mside
    rw [ptsN_eq_bytes 8 (sp - 32) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d585#64 := ⟨_, rfl⟩
    xstep Hc with P0 writes (bytesOf 8 ra1)
    all_goals try (rw [show Ga[4]! - 8 - 8 - 8 = sp - 32 by rw [h4a]; bv_omega])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f .GPR)[4]! = sp - 24 - 8 := by xreg; rw [h4a]; bv_omega
    have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact x7⟩
    have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 4) (s := s) (va := 3) (vd := vd)
      (pfx := 0) (w := 1) (opc := 0x8b) (reg := rd) (rm := 3) (mem := true) (disp := (l : Int) * 8)
      hce (by omega)
      (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rw [x8]; simp) (by xreg; rfl)
      (by decide) hvd (by decide) (by decide) (by decide) hrd (by decide)
      (by omega) (by omega) (by omega))
    ihave HM := M
    rw [show sp - 32 = sp - 24 - 8 by bv_omega]
    iapply (xgspecR_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW [P1 P2] P0
    · unfold emitArgs
      rw [h4d, show sp - 24 - 8 + 8#64 = sp - 24 by bv_omega, show sp - 24 - 8 + 16#64 = sp - 16 by bv_omega]
      ihave P1 := ptsN_of_bytes $$ P1
      ihave P2 := ptsN_of_bytes $$ P2
      iframe P1 P2
    have hfk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
      intro i hi
      have hx : i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 8 ∧ i ≠ 9 := by simp [calleeSaved] at hi; omega
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hk i hi hx.2.2.1
    iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨P1, P2⟩ HW
    rw [h4d, show sp - 24 - 8 + 8#64 = sp - 24 by bv_omega, show sp - 24 - 8 + 16#64 = sp - 16 by bv_omega]
    clear hgpr hcfg hrip M hce
    subst hra1
    generalize hG2 : f2 .GPR = G2 at *
    rw [ptsN_eq_bytes 8 (sp - 24) 3, ptsN_eq_bytes 8 (sp - 16) vd]
    xstep Hc with P1 (v := 3)
    all_goals try (rw [show G2[4]! = sp - 24 by rw [h42]; bv_omega])
    all_goals try mside
    have q4 : (f2 .GPR)[4]! = sp - 16 := by xreg; rw [h42]; bv_omega
    have qk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := by
      intro i hi
      have hx : i ≠ 0 ∧ i ≠ 4 := by simp [calleeSaved] at hi; omega
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; rw [hk2 i hi, hfk i hi]
    clear hgpr
    generalize hG3 : f2 .GPR = G3 at *
    xstep Hc with P2 (v := vd)
    all_goals try (rw [q4])
    all_goals try mside
    have q4' : (f2 .GPR)[4]! = sp - 8 := by xreg; rw [q4]; bv_omega
    have qk' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := by
      intro i hi
      have hx : i ≠ 2 ∧ i ≠ 4 := by simp [calleeSaved] at hi; omega
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; rw [qk i hi]
    clear hgpr
    generalize hG4 : f2 .GPR = G4 at *
    xstep Hc
    xstep Hc with Hr (v := ra)
    all_goals try (rw [show G4[4]! + 8#64 = sp by rw [q4']; bv_omega])
    all_goals try (exact hdat.load8 hfit)
    all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
    have hret : XRet Gr sp ra f2 := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, q4']; bv_omega
      · intro i hi
        have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
        rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), qk' i hi]
    ihave P1 := ptsN_of_bytes $$ P1
    ihave P2 := ptsN_of_bytes $$ P2
    iapply Hk $$ %f2 %hret [HW Hf P1 P2] Hr
    isplitr
    · ipureintro; trivial
    iapply (xgW_pop (e := e) 3 (by omega) (by omega))
    rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 from rfl, show n - 3 = n - 4 + 1 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [P1]
    · iexists _; iexact P1
    rw [show sp - 24 + 8 = sp - 16 by bv_omega]
    iapply slots_succ.2
    isplitl [P2]
    · iexists _; iexact P2
    iexact Hf
  · -- a register local
    rename_i hz
    have hl4 : l < 4 := by
      have : ¬ 3 < l := fun h => hz (hkey.2 h)
      omega
    rw [show Jit.loadLocal rd l = Jit.emit 0 1 0x89 (Jit.locReg l) false rd 0 by
      simp [Jit.loadLocal, Jit.MOV, Jit.NLREG, hl4]]
    -- push $0
    rw [ptsN_eq_bytes 8 (sp - 16) w2]
    xstep Hc with P2 writes (bytesOf 8 (0 : BitVec 64))
    all_goals try (rw [show Ga[4]! - 8 = sp - 16 by rw [h4a]; bv_omega])
    all_goals try mside
    have g4 : (f .GPR)[4]! = sp - 16 := by xreg; rw [h4a]; bv_omega
    have y2 : gpr32 f 2 = BitVec.ofNat 32 l := by unfold gpr32; xreg; exact x2
    xstep Hc
    rw [y2] at hgpr
    xstep Hc
    xstep Hc
    rw [ptsN_eq_bytes 8 (sp - 24) w1]
    xstep Hc with P1 writes (bytesOf 8 Ga[6]!)
    all_goals try (rw [show Ga[4]! - 8 - 8 = sp - 24 by rw [h4a]; bv_omega])
    all_goals try (rw [show (f .GPR)[6]! = Ga[6]! by xreg])
    all_goals try mside
    have hadr : BitVec.signExtend 64 (BitVec.ofNat 32 l) <<< 2#2 + 4300256#64 =
        BitVec.ofNat 64 (0x419de0 + 4 * l) := by
      rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> decide
    ihave #Hj := vscore_loc_ro (pm := e.pm) hl4 $$ HC
    xstep Hc with Hj (v := BitVec.ofNat 32 (Jit.locReg l))
    all_goals try (rw [hadr])
    all_goals try (simpa using (huser 0 (by simp [bytesOf])).canonical)
    all_goals try (rw [BitVec.add_zero]; exact hdat.load4 hfit)
    all_goals try (simpa using hdat.readable hfit hpr (n := 4) (off := 0) (by simp [bytesOf]))
    all_goals try (exact hdat.load4 hfit)
    all_goals try (simpa using hdat.load4 hfit)
    xstep Hc
    xstep Hc
    rw [ptsN_eq_bytes 8 (sp - 32) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d55e#64 := ⟨_, rfl⟩
    xstep Hc with P0 writes (bytesOf 8 ra1)
    all_goals try (rw [show Ga[4]! - 8 - 8 - 8 = sp - 32 by rw [h4a]; bv_omega])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f .GPR)[4]! = sp - 24 - 8 := by xreg; rw [h4a]; bv_omega
    have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact x7⟩
    have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 4) (s := s) (va := Ga[6]!) (vd := 0)
      (pfx := 0) (w := 1) (opc := 0x89) (reg := Jit.locReg l) (rm := rd) (mem := false) (disp := 0)
      hce (by omega)
      (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; simp) (by xreg; rfl)
      (by rw [x6]; exact h6) (by decide) (by decide) (by decide) (by decide) (vscore_locReg_lt l) hrd
      (by decide) (by decide) (by omega))
    ihave HM := M
    rw [show sp - 32 = sp - 24 - 8 by bv_omega]
    iapply (xgspecR_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW [P1 P2] P0
    · unfold emitArgs
      rw [h4d, show sp - 24 - 8 + 8#64 = sp - 24 by bv_omega, show sp - 24 - 8 + 16#64 = sp - 16 by bv_omega]
      ihave P1 := ptsN_of_bytes $$ P1
      ihave P2 := ptsN_of_bytes $$ P2
      iframe P1 P2
    have hfk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
      intro i hi
      have hx : i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 8 ∧ i ≠ 9 := by simp [calleeSaved] at hi; omega
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hk i hi hx.2.2.1
    iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨P1, P2⟩ HW
    rw [h4d, show sp - 24 - 8 + 8#64 = sp - 24 by bv_omega, show sp - 24 - 8 + 16#64 = sp - 16 by bv_omega]
    clear hgpr hcfg hrip M hce
    subst hra1
    generalize hG2 : f2 .GPR = G2 at *
    rw [ptsN_eq_bytes 8 (sp - 24) Ga[6]!, ptsN_eq_bytes 8 (sp - 16) 0]
    xstep Hc with P1 (v := Ga[6]!)
    all_goals try (rw [show G2[4]! = sp - 24 by rw [h42]; bv_omega])
    all_goals try mside
    have q4 : (f2 .GPR)[4]! = sp - 16 := by xreg; rw [h42]; bv_omega
    have qk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := by
      intro i hi
      have hx : i ≠ 1 ∧ i ≠ 4 := by simp [calleeSaved] at hi; omega
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; rw [hk2 i hi, hfk i hi]
    clear hgpr
    generalize hG3 : f2 .GPR = G3 at *
    xstep Hc with P2 (v := 0)
    all_goals try (rw [q4])
    all_goals try mside
    have q4' : (f2 .GPR)[4]! = sp - 8 := by xreg; rw [q4]; bv_omega
    have qk' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := by
      intro i hi
      have hx : i ≠ 6 ∧ i ≠ 4 := by simp [calleeSaved] at hi; omega
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; rw [qk i hi]
    clear hgpr
    generalize hG4 : f2 .GPR = G4 at *
    xstep Hc
    xstep Hc with Hr (v := ra)
    all_goals try (rw [show G4[4]! + 8#64 = sp by rw [q4']; bv_omega])
    all_goals try (exact hdat.load8 hfit)
    all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
    have hret : XRet Gr sp ra f2 := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, q4']; bv_omega
      · intro i hi
        have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
        rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), qk' i hi]
    ihave P1 := ptsN_of_bytes $$ P1
    ihave P2 := ptsN_of_bytes $$ P2
    iapply Hk $$ %f2 %hret [HW Hf P1 P2] Hr
    isplitr
    · ipureintro; trivial
    iapply (xgW_pop (e := e) 3 (by omega) (by omega))
    rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 from rfl, show n - 3 = n - 4 + 1 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [P1]
    · iexists _; iexact P1
    rw [show sp - 24 + 8 = sp - 16 by bv_omega]
    iapply slots_succ.2
    isplitl [P2]
    · iexists _; iexact P2
    iexact Hf

end SafeJIT.X86.Sep
