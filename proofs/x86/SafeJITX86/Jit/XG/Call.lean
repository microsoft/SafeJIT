import SafeJITX86.Jit.XGenBuf
import SafeJITX86.Jit.XG.Arr
import SafeJITX86.Jit.XG.GenConst
import SafeJITX86.Jit.Intf.XGenLeaf
import SafeJITX86.Jit.Intf.XGenOps
import SafeJITX86.Sep.StepTac
import SafeJITX86.Sep.LeafPtsN
import SafeJITX86.Sep.CompState

/-! `gen_call` (`src/x86_64/jit.c`): proof of `gen_call_spec`: an `emit` call, two `LI` calls,
a `call_helper` call and a tail call to `store_stack`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `gen_call`, `0x40e3e0`–`0x40e456`. -/
def xgcallCode : List Byte :=
  [0x41, 0x54, 0xb9, 0x89, 0x00, 0x00, 0x00, 0x45, 0x31, 0xc9, 0x41, 0xb8, 0x05, 0x00, 0x00, 0x00,
   0x55, 0x8d, 0x6a, 0xff, 0x41, 0x89, 0xf4, 0xba, 0x01, 0x00, 0x00, 0x00, 0x53, 0x29, 0xf5, 0x48,
   0x89, 0xfb, 0x31, 0xf6, 0x6a, 0x00, 0x6a, 0x07, 0xe8, 0xb3, 0xdd, 0xff, 0xff, 0x48, 0x8b, 0x03,
   0x48, 0x89, 0xdf, 0xbe, 0x06, 0x00, 0x00, 0x00, 0x8b, 0x50, 0x14, 0x01, 0xea, 0x48, 0x63, 0xd2,
   0xe8, 0x5b, 0xe2, 0xff, 0xff, 0x49, 0x63, 0xd4, 0x48, 0x89, 0xdf, 0xbe, 0x02, 0x00, 0x00, 0x00,
   0xe8, 0x4b, 0xe2, 0xff, 0xff, 0x48, 0x89, 0xdf, 0xbe, 0x07, 0x00, 0x00, 0x00, 0xe8, 0x2e, 0xdb,
   0xff, 0xff, 0x58, 0x48, 0x89, 0xdf, 0x5a, 0x31, 0xc9, 0x5b, 0x89, 0xea, 0x31, 0xf6, 0x5d, 0x41,
   0x5c, 0xe9, 0x0a, 0xe8, 0xff, 0xff]

/-- `callHelper` is one `emit`. -/
theorem xq6_callHelper_len (h : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.callHelper h) i s).2.buf.length ≤ s.buf.length + 10 :=
  xg_emit_len 0 0 0xff 2 true 13 (h * 8) i s

theorem xq6_sext (v : Int) (h1 : -2 ^ 31 ≤ v) (h2 : v < 2 ^ 31) :
    (BitVec.ofInt 32 v).signExtend 64 = BitVec.ofInt 64 v := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]

theorem xq6_k (nl argc : Nat) (d : Int) :
    BitVec.ofNat 32 nl + (BitVec.ofInt 32 d - 1 - BitVec.ofNat 32 argc) = BitVec.ofInt 32 (nl + (d - 1 - argc)) := by
  rw [show (nl:Int) + (d-1-argc) = nl + (d + -1 + -(argc:Int)) by omega]
  simp only [BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.sub_eq_add_neg]
  rfl

theorem xq6_k2 (argc : Nat) (d : Int) :
    BitVec.ofInt 32 d - 1 - BitVec.ofNat 32 argc = BitVec.ofInt 32 (d - 1 - argc) := by
  rw [show (d-1-argc) = (d + -1 + -(argc:Int)) by omega]
  simp only [BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.sub_eq_add_neg]
  rfl

variable [G : EngineGS]

theorem xgcallCode_code : textCode ⊢ codeAt 0x40e3e0#64 xgcallCode := textCode_code (by decide +kernel)

variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds li_spec.Stmt]
  [SafeJIT.Holds call_helper_spec.Stmt] [SafeJIT.Holds store_stack_spec.Stmt]

set_option maxHeartbeats 16000000 in
spec_holds gen_call_spec := by
  have hm : Jit.jexec (Jit.genCall argc d) e.i s =
      Jit.jexec (Jit.storeStack 0 (d - 1 - argc) 0) e.i
        (Jit.jexec (Jit.callHelper 7) e.i
          (Jit.jexec (Jit.LI 2 argc) e.i
            (Jit.jexec (Jit.LI 6 (e.fi.fc.nlocals + (d - 1 - argc))) e.i
              (Jit.jexec (Jit.emit 0 1 0x89 5 false 7 0) e.i s).2).2).2).2 := by
    rw [← e.hfc]; rfl
  unfold XGSpec XGSpecR
  rw [hm]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40e3e0#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xgcallCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  rw [hsp]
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
  -- push r12
  rw [ptsN_eq_bytes 8 (sp - 8) w5]
  xstep Hc with P5 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  -- push rbp
  rw [ptsN_eq_bytes 8 (sp - 16) w4, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P4 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- lea -1(%rdx),%ebp
  xstep Hc
  -- mov %esi,%r12d
  have e6 : gpr32 f 6 = BitVec.ofNat 32 argc := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6] at hgpr
  -- mov $1,%edx
  xstep Hc
  -- push rbx
  rw [ptsN_eq_bytes 8 (sp - 24) w3, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P3 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- sub %esi,%ebp
  have e5 : gpr32 f 5 = BitVec.ofInt 32 d - 1 := by
    unfold gpr32; xreg; rw [← h2]; generalize Gr[2]! = x; bv_omega
  have e6 : gpr32 f 6 = BitVec.ofNat 32 argc := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e5, e6] at hgpr
  -- mov %rdi,%rbx; xor %esi,%esi
  xstep Hc
  xstep Hc
  -- push $0; push $7; call emit
  rw [ptsN_eq_bytes 8 (sp - 32) w2, show sp - 32 = sp - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 40) w1, show sp - 40 = sp - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P1 writes (bytesOf 8 (7 : BitVec 64))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 48) w0, show sp - 48 = sp - 8 - 8 - 8 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40e40d#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; bv_omega
  have hfk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5 h12
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | simp (disch := decide) only [vector_set!_getElem!_ne]
  have hf3 : (f .GPR)[3]! = e.j := by xreg; exact h7
  have hf5 : (f .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 d - 1 - BitVec.ofNat 32 argc) := by xreg
  have hf12 : (f .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofNat 32 argc) := by xreg
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h7⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (s := s) (va := 7) (vd := 0)
    (pfx := 0) (w := 1) (opc := 0x89) (reg := 5) (rm := 7) (mem := false)
    (disp := 0) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega))
  ihave HM := M
  rw [show sp - 8 - 8 - 8 - 8 - 8 - 8 = sp - 40 - 8 by bv_omega,
    show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega, show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega,
    show sp - 8 - 8 - 8 = sp - 24 by bv_omega, show sp - 8 - 8 = sp - 16 by bv_omega]
  iapply (xgspecR_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW [P1 P2] P0
  · unfold emitArgs
    rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
    ihave P1 := ptsN_of_bytes $$ P1
    ihave P2 := ptsN_of_bytes $$ P2
    iframe P1 P2
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨P1, P2⟩ HW
  rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide), hf3]
  have g5 : (f2 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 d - 1 - BitVec.ofNat 32 argc) := by
    rw [hk2 5 (by decide), hf5]
  have g12 : (f2 .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofNat 32 argc) := by rw [hk2 12 (by decide), hf12]
  have gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f2 .GPR)[i]! = Gr[i]! := fun i hi h3 h5 h12 => by
    rw [hk2 i hi, hfk i hi h3 h5 h12]
  clear hgpr hcfg hrip M hce hfk hf3 hf5 hf12 hk2
  subst hra1
  generalize hs1 : (Jit.jexec (Jit.emit 0 1 0x89 5 false 7 0) e.i s).2 = s1 at *
  replace h42 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; bv_omega
  generalize hG2 : f2 .GPR = G2 at *
  -- mov (%rbx),%rax
  ihave #Hnl := gP_nl $$ HP
  ihave #Hnb := (show ptsN (e.fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 e.fi.fc.nlocals) ⊢
      bytesQ (e.fp + 20#64) .discard rwPerm (bytesOf 4 (BitVec.ofNat 32 e.fi.fc.nlocals)) by
    rw [ptsN_eq_bytes]) $$ Hnl
  ihave ⟨Hfn, HWc⟩ := xgW_fn $$ HW
  rw [ptsN_eq_bytes 8 e.j e.fp]
  xstep Hc with Hfn (v := e.fp)
  all_goals try (rw [g3])
  all_goals try pside
  xstep Hc
  xstep Hc
  have h0 : (f2 .GPR)[0]! = e.fp := by xreg
  xstep Hc with Hnb (v := BitVec.ofNat 32 e.fi.fc.nlocals)
  all_goals try (rw [h0])
  all_goals try pside
  have e5 : gpr32 f2 5 = BitVec.ofInt 32 d - 1 - BitVec.ofNat 32 argc := by
    unfold gpr32; xreg; rw [g5]; generalize BitVec.ofInt 32 d - 1 - BitVec.ofNat 32 argc = x; bv_omega
  have e2 : gpr32 f2 2 = BitVec.ofNat 32 e.fi.fc.nlocals := by unfold gpr32; xreg; simp
  xstep Hc
  rw [e2, e5] at hgpr
  have e2 : gpr32 f2 2 = BitVec.ofInt 32 (e.fi.fc.nlocals + (d - 1 - argc)) := by
    unfold gpr32; xreg; rw [xq6_k]; simp
  xstep Hc
  rw [e2] at hgpr
  have hnl := e.hnl
  have hms := e.hms
  rw [xq6_sext _ (by omega) (by omega)] at hgpr
  -- call LI
  ihave HW := HWc $$ Hfn
  rw [show n - 6 + 1 = n - 6 + 1 from rfl]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40e425#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [h42])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f2 .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h42]
  have hce : XGC e f2 &LI#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  ihave HS := li_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f2) (s := s1) (d := 6)
    (v := e.fi.fc.nlocals + (d - 1 - argc)) hce (by omega) (by xreg; rfl) (by xreg)
    (by decide) (by omega) (by omega) (by have := xg_emit_len 0 1 0x89 5 false 7 0 e.i s; rw [hs1] at this; omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f3 %⟨⟨hcfg3, hrip3, h43, hk3⟩, -⟩ HW
  have hfk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G2[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | simp (disch := decide) only [vector_set!_getElem!_ne]
  replace g3 : (f3 .GPR)[3]! = e.j := by rw [hk3 3 (by decide), hfk 3 (by decide), g3]
  replace g5 : (f3 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 d - 1 - BitVec.ofNat 32 argc) := by
    rw [hk3 5 (by decide), hfk 5 (by decide), g5]
  replace g12 : (f3 .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofNat 32 argc) := by
    rw [hk3 12 (by decide), hfk 12 (by decide), g12]
  replace gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f3 .GPR)[i]! = Gr[i]! := fun i hi h3 h5 h12 => by
    rw [hk3 i hi, hfk i hi, gk i hi h3 h5 h12]
  clear hgpr hcfg hrip hce hfk hk3 h4d
  subst hra1
  generalize hs2 : (Jit.jexec (Jit.LI 6 (e.fi.fc.nlocals + (d - 1 - argc))) e.i s1).2 = s2 at *
  replace h43 : (f3 .GPR)[4]! = sp - 40 := by rw [h43]; bv_omega
  generalize hG3 : f3 .GPR = G3 at *
  -- movslq %r12d,%rdx; mov %rbx,%rdi; mov $2,%esi
  have e12 : gpr32 f3 12 = BitVec.ofInt 32 (argc : Int) := by
    unfold gpr32; rw [hG3, g12, BitVec.ofInt_natCast]; simp
  xstep Hc
  rw [e12, xq6_sext _ (by omega) (by omega)] at hgpr
  xstep Hc
  xstep Hc
  -- call LI
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40e435#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [h43])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f3 .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h43]
  have hce : XGC e f3 &LI#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have hl1 := xg_emit_len 0 1 0x89 5 false 7 0 e.i s
  have hl2 := xg_li_len 6 (e.fi.fc.nlocals + (d - 1 - argc)) e.i s1
  rw [hs1] at hl1
  rw [hs2] at hl2
  ihave HS := li_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f3) (s := s2) (d := 2)
    (v := argc) hce (by omega) (by xreg; rfl) (by xreg)
    (by decide) (by omega) (by omega) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f4 %⟨⟨hcfg4, hrip4, h44, hk4⟩, -⟩ HW
  have hfk : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G3[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | simp (disch := decide) only [vector_set!_getElem!_ne]
  replace g3 : (f4 .GPR)[3]! = e.j := by rw [hk4 3 (by decide), hfk 3 (by decide), g3]
  replace g5 : (f4 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 d - 1 - BitVec.ofNat 32 argc) := by
    rw [hk4 5 (by decide), hfk 5 (by decide), g5]
  replace g12 : (f4 .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofNat 32 argc) := by
    rw [hk4 12 (by decide), hfk 12 (by decide), g12]
  replace gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f4 .GPR)[i]! = Gr[i]! := fun i hi h3 h5 h12 => by
    rw [hk4 i hi, hfk i hi, gk i hi h3 h5 h12]
  clear hgpr hcfg hrip hce hfk hk4 h4d
  subst hra1
  generalize hs3 : (Jit.jexec (Jit.LI 2 argc) e.i s2).2 = s3 at *
  replace h44 : (f4 .GPR)[4]! = sp - 40 := by rw [h44]; bv_omega
  generalize hG4 : f4 .GPR = G4 at *
  -- mov %rbx,%rdi; mov $7,%esi; call call_helper
  xstep Hc
  xstep Hc
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40e442#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [h44])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f4 .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h44]
  have hce : XGC e f4 &call_helper#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have hl3 := xg_li_len 2 argc e.i s2
  rw [hs3] at hl3
  ihave HS := call_helper_spec (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f4) (s := s3)
    hce (by omega) (show (f4 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 7 by xreg; rfl) (by decide) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f5 %⟨⟨hcfg5, hrip5, h45, hk5⟩, -⟩ HW
  have hfk : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = G4[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | simp (disch := decide) only [vector_set!_getElem!_ne]
  replace g3 : (f5 .GPR)[3]! = e.j := by rw [hk5 3 (by decide), hfk 3 (by decide), g3]
  replace g5 : (f5 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 d - 1 - BitVec.ofNat 32 argc) := by
    rw [hk5 5 (by decide), hfk 5 (by decide), g5]
  replace gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f5 .GPR)[i]! = Gr[i]! := fun i hi h3 h5 h12 => by
    rw [hk5 i hi, hfk i hi, gk i hi h3 h5 h12]
  clear hgpr hcfg hrip hce hfk hk5 h4d g12
  subst hra1
  generalize hs4 : (Jit.jexec (Jit.callHelper 7) e.i s3).2 = s4 at *
  have hl4 := xq6_callHelper_len 7 e.i s3
  rw [hs4] at hl4
  replace h45 : (f5 .GPR)[4]! = sp - 40 := by rw [h45]; bv_omega
  generalize hG5 : f5 .GPR = G5 at *
  -- pop %rax; mov %rbx,%rdi; pop %rdx; xor %ecx,%ecx
  rw [ptsN_eq_bytes 8 (sp - 40) 7, ptsN_eq_bytes 8 (sp - 32) 0]
  xstep Hc with P1 (v := (7 : BitVec 64))
  all_goals try (rw [h45])
  all_goals try mside
  xstep Hc
  xstep Hc with P2 (v := (0 : BitVec 64))
  all_goals try (rw [h45, show sp - 40 + 8 = sp - 32 by bv_omega])
  all_goals try mside
  xstep Hc
  have a4 : (f5 .GPR)[4]! = sp - 24 := by xreg; rw [h45]; bv_omega
  have a3 : (f5 .GPR)[7]! = e.j := by xreg; exact g3
  have a1 : (f5 .GPR)[1]! = 0 := by xreg; rfl
  have a5 : (f5 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 d - 1 - BitVec.ofNat 32 argc) := by xreg; exact g5
  have ak : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f5 .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5 h12
    have hx : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi h3 h5 h12
  clear hgpr
  generalize hG6 : f5 .GPR = G6 at *
  -- pop %rbx
  xstep Hc with P3 (v := Gr[3]!)
  all_goals try (rw [a4])
  all_goals try mside
  -- mov %ebp,%edx; xor %esi,%esi
  have e5 : gpr32 f5 5 = BitVec.ofInt 32 (d - 1 - argc) := by
    unfold gpr32; xreg; rw [a5, ← xq6_k2]; generalize BitVec.ofInt 32 d - 1 - BitVec.ofNat 32 argc = x; bv_omega
  xstep Hc
  rw [e5] at hgpr
  xstep Hc
  -- pop %rbp; pop %r12
  have hpa : sp - 24 + 8 = sp - 16 := by bv_omega
  have hpb : sp - 16 + 8 = sp - 8 := by bv_omega
  xstep Hc with P4 (v := Gr[5]!)
  all_goals try (simp only [hgpr, a4, hpa])
  all_goals try (xreg; rw [a4, hpa]; done)
  all_goals try mside
  xstep Hc with P5 (v := Gr[12]!)
  all_goals try (rw [a4, hpa, hpb])
  all_goals try mside
  -- jmp store_stack
  xstep Hc
  have hsp4 : (f5 .GPR)[4]! = Gr[4]! := by xreg; rw [a4, hsp]; bv_omega
  have hcs : ∀ i ∈ calleeSaved, (f5 .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      first | rfl | exact ak _ (by decide) (by decide) (by decide) (by decide)
  have hcs' : XGC e f5 &store_stack#64 := ⟨hcfg, hrip, by rw [hsp4, hsp]; exact hal, by xreg; exact a3⟩
  ihave P1 := ptsN_of_bytes $$ P1
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P4 := ptsN_of_bytes $$ P4
  ihave P5 := ptsN_of_bytes $$ P5
  rw [show n - 6 + 1 = n - 5 by omega]
  ihave HW := xgW_pop (e := e) (sp := sp) (n := n) (s := s4) 5 (by omega) (by rw [← hsp]; omega) $$ [HW P1 P2 P3 P4 P5]
  · rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 from rfl]
    iframe HW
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
    rw [hpa]
    iapply slots_succ.2
    isplitl [P4]
    · iexists _; iexact P4
    rw [hpb]
    iapply slots_succ.2
    isplitl [P5]
    · iexists _; iexact P5
    iapply slots_zero
  have T := xgspec_tail (e := e) (Φ := Φ) (E := E) (n := n) (s := s4) (G0 := Gr)
    (m := Jit.storeStack 0 (d - 1 - argc) 0) (r := noRes) (ra := ra) (dq' := dq) (pm' := pm)
    (R := fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (Jit.jexec (Jit.storeStack 0 (d - 1 - argc) 0) e.i s4).2))
    hsp4 hcs hpm
  rw [hsp] at T
  ihave HS := store_stack_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f5) (s := s4) (rs := 0)
    (k := d - 1 - argc) (t := 0)
    hcs' (by omega) (by xreg; rfl) (by xreg; generalize BitVec.ofInt 32 (d - 1 - argc) = x; bv_omega)
    (by xreg; rw [a1]; rfl) (by decide) (by omega) (by omega) (by decide) (by omega)
  iapply T $$ HS HP HW Hr Hk
  iintro %f' %_ HW
  isplitr
  · ipureintro; trivial
  iexact HW

end SafeJIT.X86.Sep
