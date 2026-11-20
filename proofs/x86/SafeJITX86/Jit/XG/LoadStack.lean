import SafeJITX86.Jit.XGenBuf
import SafeJITX86.Jit.XG.Arr
import SafeJITX86.Jit.Intf.XGenLeaf
import SafeJITX86.Sep.StepTac
import SafeJITX86.Sep.LeafPtsN
import SafeJITX86.Sep.CompState

/-! `load_stack` (`src/x86_64/jit.c`): proof of `load_stack_spec` (reads `j->fn->nlocals`,
calls `emit`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `load_stack`, `0x40d030`–`0x40d05f`. -/
def xlsCode : List Byte :=
  [0x48, 0x83, 0xec, 0x08, 0x48, 0x8b, 0x07, 0x41, 0x89, 0xf0, 0xb9, 0x8b, 0x00, 0x00, 0x00, 0x41,
   0xb9, 0x01, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x03, 0x50, 0x14, 0xc1, 0xe2, 0x03, 0x52, 0xba, 0x01,
   0x00, 0x00, 0x00, 0x6a, 0x03, 0xe8, 0x66, 0xf1, 0xff, 0xff, 0x48, 0x83, 0xc4, 0x18, 0xc3]

theorem xg_stackOff_bv (k : Int) (nl : Nat) :
    BitVec.ofInt 32 (((nl : Int) + k) * 8) = (BitVec.ofInt 32 k + BitVec.ofNat 32 nl) <<< 3 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofInt_mul, BitVec.ofInt_add, BitVec.ofInt_natCast, BitVec.add_comm]
  rfl

variable [G : EngineGS]

theorem xlsCode_code : textCode ⊢ codeAt 0x40d030#64 xlsCode := textCode_code (by decide +kernel)

variable [SafeJIT.Holds emit_os_spec.Stmt]

set_option hygiene false in
macro "xreg" : tactic => `(tactic|
  (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]))

set_option maxHeartbeats 8000000 in
spec_holds load_stack_spec := by
  have hm : Jit.jexec (Jit.loadStack rd k) e.i s =
      Jit.jexec (Jit.emit 0 1 0x8b rd true 3 ((e.fi.fc.nlocals + k) * 8)) e.i s := by
    rw [← e.hfc]; rfl
  unfold XGSpec XGSpecR
  rw [hm]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40d030#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hnl := e.hnl
  have hz : (BitVec.ofNat 32 rd).setWidth 64 = BitVec.ofNat 64 rd := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have e6 : gpr32 f 6 = BitVec.ofNat 32 rd := h6
  have e2 : gpr32 f 2 = BitVec.ofInt 32 k := h2
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal ⊢
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xlsCode_code) $$ HP
  ihave #Hnl := gP_nl $$ HP
  ihave #Hnb := (show ptsN (e.fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 e.fi.fc.nlocals) ⊢
      bytesQ (e.fp + 20#64) .discard rwPerm (bytesOf 4 (BitVec.ofNat 32 e.fi.fc.nlocals)) by
    rw [ptsN_eq_bytes]) $$ Hnl
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  ihave ⟨Hf, HW⟩ := xgW_push 3 (by omega) $$ HW
  rw [show n - 3 = n - 4 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨Hfn, HWc⟩ := xgW_fn $$ HW
  rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 by rfl, show sp - 24 - 8 = sp - 32 by bv_omega,
    show sp - 24 + 8 = sp - 16 by bv_omega]
  xstep Hc
  rw [hsp] at hgpr
  rw [ptsN_eq_bytes 8 e.j e.fp]
  xstep Hc with Hfn (v := e.fp)
  all_goals try (rw [h7])
  all_goals try pside
  have e6 : gpr32 f 6 = BitVec.ofNat 32 rd := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6, hz] at hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  have h0 : (f .GPR)[0]! = e.fp := by xreg
  have e2 : gpr32 f 2 = BitVec.ofInt 32 k := by unfold gpr32; xreg; exact h2
  xstep Hc with Hnb (v := BitVec.ofNat 32 e.fi.fc.nlocals)
  all_goals try (rw [h0])
  all_goals try pside
  rw [e2] at hgpr
  have e2 : gpr32 f 2 = BitVec.ofInt 32 k + BitVec.ofNat 32 e.fi.fc.nlocals := by
    unfold gpr32; xreg; simp
  xstep Hc
  rw [e2, show (3#8 &&& 31#8) = 3#8 from rfl] at hgpr
  have hvd : (BitVec.setWidth 64 ((BitVec.ofInt 32 k + BitVec.ofNat 32 e.fi.fc.nlocals) <<< 3#8)).setWidth 32 =
      BitVec.ofInt 32 ((e.fi.fc.nlocals + k) * 8) := by
    rw [show ∀ x : BitVec 32, x <<< 3#8 = x <<< 3 from fun _ => rfl, xg_stackOff_bv]; simp
  generalize hvv : BitVec.setWidth 64 ((BitVec.ofInt 32 k + BitVec.ofNat 32 e.fi.fc.nlocals) <<< 3#8) = vd at *
  have h4a : (f .GPR)[4]! = sp - 8 := by xreg; rfl
  have h2v : (f .GPR)[2]! = vd := by xreg
  rw [ptsN_eq_bytes 8 (sp - 16) w2]
  xstep Hc with P2 writes (bytesOf 8 vd)
  all_goals try (rw [h2v])
  all_goals try (rw [show sp - 8#64 - 8 = sp - 16 by bv_omega])
  all_goals try mside
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 24) w1]
  xstep Hc with P1 writes (bytesOf 8 (3 : BitVec 64))
  all_goals try (rw [show sp - 8#64 - 8 - 8 = sp - 24 by bv_omega])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d05a#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [show sp - 8#64 - 8 - 8 - 8 = sp - 32 by bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 24 - 8 := by xreg; bv_omega
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h7⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 4) (s := s) (va := 3) (vd := vd)
    (pfx := 0) (w := 1) (opc := 0x8b) (reg := rd) (rm := 3) (mem := true) (disp := (e.fi.fc.nlocals + k) * 8) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; simp) (by xreg; rfl)
    (by decide) hvd (by decide) (by decide) (by decide) hrd (by decide) (by omega) (by omega)
    (by omega))
  ihave HM := M
  ihave HW := HWc $$ Hfn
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

end SafeJIT.X86.Sep
