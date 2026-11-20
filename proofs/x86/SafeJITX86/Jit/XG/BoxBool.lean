import SafeJITX86.Jit.XGenBuf
import SafeJITX86.Jit.Intf.XGenLeaf
import SafeJITX86.Sep.StepTac
import SafeJITX86.Sep.LeafPtsN
import SafeJITX86.Sep.CompState

/-! `box_bool` (`src/x86_64/jit.c`): proof of `box_bool_spec`, a generator calling `emit`
(`emit_g`, `xgspecR_call`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `box_bool`, `0x40c650`–`0x40c676`. -/
def xbbCode : List Byte :=
  [0x48, 0x83, 0xec, 0x08, 0x45, 0x31, 0xc9, 0x41, 0xb8, 0x0f, 0x00, 0x00, 0x00, 0xb9, 0x09, 0x00,
   0x00, 0x00, 0x6a, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x56, 0x31, 0xf6, 0xe8, 0x4f, 0xfb, 0xff,
   0xff, 0x48, 0x83, 0xc4, 0x18, 0xc3]

variable [G : EngineGS]

theorem xbb_code : textCode ⊢ codeAt 0x40c650#64 xbbCode := textCode_code (by decide +kernel)

variable [SafeJIT.Holds emit_os_spec.Stmt]

set_option maxHeartbeats 8000000 in
spec_holds box_bool_spec := by
  rw [show Jit.boxBool r = Jit.emit 0 1 9 15 false r 0 from rfl]
  unfold XGSpec XGSpecR
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40c650#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal ⊢
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xbb_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  ihave ⟨Hf, HW⟩ := xgW_push 3 (by omega) $$ HW
  rw [show n - 3 = n - 4 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 by rfl, show sp - 24 - 8 = sp - 32 by bv_omega,
    show sp - 24 + 8 = sp - 16 by bv_omega]
  xstep Hc
  rw [hsp] at hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  have h4a : (f .GPR)[4]! = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl
  rw [ptsN_eq_bytes 8 (sp - 16) w2]
  xstep Hc with P2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [show sp - 8#64 - 8 = sp - 16 by bv_omega])
  all_goals try mside
  have h4b : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_omega
  xstep Hc
  have h6b : (f .GPR)[6]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  rw [ptsN_eq_bytes 8 (sp - 24) w1]
  xstep Hc with P1 writes (bytesOf 8 Gr[6]!)
  all_goals try (rw [h6b])
  all_goals try (rw [show sp - 8#64 - 8 - 8 = sp - 24 by bv_omega])
  all_goals try mside
  have h4c : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_omega
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40c671#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [show sp - 8#64 - 8 - 8 - 8 = sp - 32 by bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 24 - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_omega
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h7]⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 4) (s := s) (va := Gr[6]!) (vd := 0)
    (pfx := 0) (w := 1) (opc := 9) (reg := 15) (rm := r) (mem := false) (disp := 0) hce (by omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    h6 (by decide) (by decide) (by decide) (by decide) (by decide) hr (by decide) (by decide)
    (by omega))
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
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨P1, P2⟩ HW
  rw [h4d, show sp - 24 - 8 + 8#64 = sp - 24 by bv_omega, show sp - 24 - 8 + 16#64 = sp - 16 by bv_omega]
  clear hgpr hcfg hrip M hce
  subst hra1
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  have h4e : (f2 .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h42]; bv_omega
  xstep Hc with Hr (v := ra)
  all_goals try (rw [show G2[4]! + 24#64 = sp by rw [h42]; bv_omega])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f2 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h42]; bv_omega
    · intro i hi
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), hk2 i hi, hfk i hi]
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
