import SafeJITX86.Jit.XGenBuf
import SafeJITX86.Jit.XG.Arr
import SafeJITX86.Jit.Intf.XGenLeaf
import SafeJITX86.Jit.Intf.XGenOps
import SafeJITX86.Sep.StepTac
import SafeJITX86.Sep.LeafPtsN
import SafeJITX86.Sep.CompState

/-! `gen_get_global` (`src/x86_64/jit.c`): proof of `gen_get_global_spec`, an `emit` call
followed by a tail call (`jmp`) to `store_stack` (`xgspec_tail`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `gen_get_global`, `0x40d980`–`0x40d9c5`. -/
def xggCode : List Byte :=
  [0x55, 0xc1, 0xe6, 0x03, 0x89, 0xd5, 0xb9, 0x8b, 0x00, 0x00, 0x00, 0x53, 0xba, 0x01, 0x00, 0x00,
   0x00, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0xfb, 0x41, 0xb8, 0x0b, 0x00, 0x00, 0x00,
   0x48, 0x83, 0xec, 0x08, 0x56, 0x31, 0xf6, 0x6a, 0x0c, 0xe8, 0x12, 0xe8, 0xff, 0xff, 0x48, 0x83,
   0xc4, 0x18, 0x89, 0xea, 0x48, 0x89, 0xdf, 0x31, 0xc9, 0x5b, 0xbe, 0x0b, 0x00, 0x00, 0x00, 0x5d,
   0xe9, 0x9b, 0xf2, 0xff, 0xff]

variable [G : EngineGS]

theorem xggCode_code : textCode ⊢ codeAt 0x40d980#64 xggCode := textCode_code (by decide +kernel)

variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds store_stack_spec.Stmt]

set_option maxHeartbeats 16000000 in
spec_holds gen_get_global_spec := by
  have hm : Jit.jexec (Jit.genGetGlobal g d) e.i s =
      Jit.jexec (Jit.storeStack 11 d 0) e.i (Jit.jexec (Jit.emit 0 1 0x8b 11 true 12 (g * 8)) e.i s).2 := rfl
  unfold XGSpec XGSpecR
  rw [hm]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40d980#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xggCode_code) $$ HP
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
  -- push rbp
  rw [ptsN_eq_bytes 8 (sp - 8) w5]
  xstep Hc with P5 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  -- shl $3,%esi
  have e6 : gpr32 f 6 = BitVec.ofNat 32 g := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6, show (3#8 &&& 31#8) = 3#8 from rfl] at hgpr
  -- mov %edx,%ebp
  have e2 : gpr32 f 2 = BitVec.ofInt 32 d := by unfold gpr32; xreg; exact h2
  xstep Hc
  rw [e2] at hgpr
  xstep Hc
  -- push rbx
  rw [ptsN_eq_bytes 8 (sp - 16) w4, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P4 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  -- push rsi
  have hvg : (BitVec.setWidth 64 (BitVec.ofNat 32 g <<< 3#8)) = BitVec.ofNat 64 (g * 8) := by
    rw [show ∀ x : BitVec 32, x <<< 3#8 = x <<< 3 from fun _ => rfl]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have h6v : (f .GPR)[6]! = BitVec.ofNat 64 (g * 8) := by xreg; exact hvg
  rw [ptsN_eq_bytes 8 (sp - 32) w2, show sp - 32 = sp - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 (BitVec.ofNat 64 (g * 8)))
  all_goals try (rw [h6v])
  all_goals try (rw [hvg])
  all_goals try mside
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 40) w1, show sp - 40 = sp - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P1 writes (bytesOf 8 (12 : BitVec 64))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 48) w0, show sp - 48 = sp - 8 - 8 - 8 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d9ae#64 := ⟨_, rfl⟩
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
  have hf3 : (f .GPR)[3]! = e.j := by xreg; exact h7
  have hf5 : (f .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 d) := by xreg
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h7⟩
  have hvd : (BitVec.ofNat 64 (g * 8)).setWidth 32 = BitVec.ofInt 32 ((g : Int) * 8) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_ofInt]
    simp [BitVec.toInt_eq_toNat_bmod, Int.bmod]
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (s := s) (va := 12) (vd := BitVec.ofNat 64 (g * 8))
    (pfx := 0) (w := 1) (opc := 0x8b) (reg := 11) (rm := 12) (mem := true)
    (disp := (g : Int) * 8) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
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
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide), hf3]
  have g5 : (f2 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 d) := by rw [hk2 5 (by decide), hf5]
  have gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f2 .GPR)[i]! = Gr[i]! := fun i hi h3 h5 => by
    rw [hk2 i hi, hfk i hi h3 h5]
  clear hgpr hcfg hrip M hce hfk hf3 hf5 hk2
  subst hra1
  generalize hs1 : (Jit.jexec (Jit.emit 0 1 0x8b 11 true 12 ((g : Int) * 8)) e.i s).2 = s1 at *
  replace h42 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; bv_omega
  generalize hG2 : f2 .GPR = G2 at *
  -- add $0x18,%rsp
  xstep Hc
  -- mov %ebp,%edx; mov %rbx,%rdi; xor %ecx,%ecx
  have g5' : gpr32 f2 5 = BitVec.ofInt 32 d := by
    unfold gpr32; xreg; rw [g5]; generalize BitVec.ofInt 32 d = x; bv_omega
  xstep Hc
  rw [g5'] at hgpr
  xstep Hc
  xstep Hc
  have a4 : (f2 .GPR)[4]! = sp - 16 := by xreg; rw [h42]; bv_omega
  have r2 : (f2 .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d := by xreg; generalize BitVec.ofInt 32 d = x; bv_omega
  have r7 : (f2 .GPR)[7]! = e.j := by xreg; exact g3
  have r1 : (f2 .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0 := by xreg; rfl
  have ak : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5
    have hx : i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi h3 h5
  clear hgpr
  generalize hG3 : f2 .GPR = G3 at *
  -- pop rbx
  xstep Hc with P4 (v := Gr[3]!)
  all_goals try (rw [a4])
  all_goals try mside
  have a4' : (f2 .GPR)[4]! = sp - 8 := by xreg; rw [a4]; bv_omega
  have r2' : (f2 .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d := by xreg; exact r2
  have r7' : (f2 .GPR)[7]! = e.j := by xreg; exact r7
  have r1' : (f2 .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0 := by xreg; exact r1
  have ak' : ∀ i ∈ calleeSaved, i ≠ 5 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h5
    by_cases h3 : i = 3
    · subst h3; xreg
    have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact ak i hi h3 h5
  clear hgpr a4 r2 r7 r1 ak
  generalize hG4 : f2 .GPR = G4 at *
  -- mov $0xb,%esi
  xstep Hc
  have a4 : (f2 .GPR)[4]! = sp - 8 := by xreg; exact a4'
  have r2 : (f2 .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d := by xreg; exact r2'
  have r7 : (f2 .GPR)[7]! = e.j := by xreg; exact r7'
  have r1 : (f2 .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0 := by xreg; exact r1'
  have r6 : (f2 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 11 := by xreg; rfl
  have ak : ∀ i ∈ calleeSaved, i ≠ 5 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h5
    have hi6 : i ≠ 6 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact ak' i hi h5
  clear hgpr a4' r2' r7' r1' ak'
  generalize hG5 : f2 .GPR = G5 at *
  -- pop rbp
  xstep Hc with P5 (v := Gr[5]!)
  all_goals try (rw [a4])
  all_goals try mside
  have a4' : (f2 .GPR)[4]! = sp := by xreg; rw [a4]; bv_omega
  have r2' : (f2 .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d := by xreg; exact r2
  have r7' : (f2 .GPR)[7]! = e.j := by xreg; exact r7
  have r1' : (f2 .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0 := by xreg; exact r1
  have r6' : (f2 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 11 := by xreg; exact r6
  have ak' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    by_cases h5 : i = 5
    · subst h5; xreg
    have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact ak i hi h5
  clear hgpr a4 r2 r7 r1 r6 ak
  generalize hG6 : f2 .GPR = G6 at *
  -- jmp store_stack
  xstep Hc
  have hcs : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := by intro i hi; rw [hgpr]; exact ak' i hi
  have hsp4 : (f2 .GPR)[4]! = Gr[4]! := by rw [hgpr, a4', hsp]
  have hcs' : XGC e f2 &store_stack#64 := ⟨hcfg, hrip, by rw [hgpr, a4']; exact hal, by rw [hgpr]; exact r7'⟩
  ihave HW := xgW_pop (e := e) (sp := sp) (n := n) (s := s1) 5 (by omega) (by rw [← hsp]; omega) $$ [HW P1 P2 P3 P4 P5]
  · rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 from rfl, show n - 5 = n - 6 + 1 by omega]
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
  have T := xgspec_tail (e := e) (Φ := Φ) (E := E) (n := n) (s := s1) (G0 := Gr) (m := Jit.storeStack 11 d 0) (r := noRes) (ra := ra) (dq' := dq)
    (pm' := pm) (R := fun f' => iprop(⌜noRes (Jit.jexec (Jit.storeStack 11 d 0) e.i s1).1 f'⌝ ∗
      xgW e n sp (Jit.jexec (Jit.storeStack 11 d 0) e.i s1).2)) hsp4 hcs hpm
  rw [hsp] at T
  ihave HS := store_stack_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f2) (s := s1) (rs := 11) (k := d) (t := 0)
    hcs' hn (by rw [hgpr]; exact r6') (by rw [hgpr]; exact r2') (by rw [hgpr]; exact r1') (by decide) hd0 hd (by decide)
    (by have := xg_emit_len 0 1 0x8b 11 true 12 ((g : Int) * 8) e.i s; rw [hs1] at this; omega)
  iapply T $$ HS HP HW Hr Hk
  iintro %f' %_ HW
  isplitr
  · ipureintro; trivial
  iexact HW

end SafeJIT.X86.Sep
