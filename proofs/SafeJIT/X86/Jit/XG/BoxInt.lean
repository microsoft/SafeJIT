import SafeJIT.X86.Jit.XGenBuf
import SafeJIT.X86.Jit.XG.BoxBool
import SafeJIT.X86.Jit.Intf.XGenLeaf
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.CompState

/-! `box_int` (`src/x86_64/jit.c`): proof of `box_int_spec`, `mov r32, r32` (`emit`), `LI T0, INT_BOX`
and `or r, T0` (`emit`), saving `rbx`/`rbp` in the frame. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `box_int`, `0x40cbe0`–`0x40cc40`. -/
def xbiCode : List Byte := [0x55, 0x41, 0x89, 0xf0, 0x89, 0xf5, 0x45, 0x31, 0xc9, 0x53, 0xb9, 0x89, 0x00, 0x00, 0x00, 0x48,
   0x89, 0xfb, 0x31, 0xd2, 0x48, 0x83, 0xec, 0x08, 0x6a, 0x00, 0x56, 0x31, 0xf6, 0xe8, 0x1e, 0xf7,
   0xff, 0xff, 0x48, 0x89, 0xdf, 0xbe, 0x0b, 0x00, 0x00, 0x00, 0x48, 0xba, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0xf9, 0xff, 0xe8, 0x97, 0xfb, 0xff, 0xff, 0x6a, 0x00, 0x48, 0x89, 0xdf, 0x45, 0x31,
   0xc9, 0x55, 0x41, 0xb8, 0x0b, 0x00, 0x00, 0x00, 0xb9, 0x09, 0x00, 0x00, 0x00, 0x31, 0xf6, 0xba,
   0x01, 0x00, 0x00, 0x00, 0xe8, 0xe7, 0xf6, 0xff, 0xff, 0x48, 0x83, 0xc4, 0x28, 0x5b, 0x5d, 0xc3]

variable [G : EngineGS]

theorem xbiCode_code : textCode ⊢ codeAt 0x40cbe0#64 xbiCode := textCode_code (by decide +kernel)

theorem vsb_intbox : BitVec.ofInt 64 Jit.INT_BOX.toInt = 0xfff9000000000000#64 := by
  rw [BitVec.ofInt_toInt]; rfl

theorem vsb_s4016 (x : BitVec 64) : x - 40 - BitVec.ofNat 64 (8 * 2) = x - 56 := by bv_omega
theorem vsb_s56 (x : BitVec 64) : x - 56 + 8 = x - 48 := by bv_omega
theorem vsb_s32 (x : BitVec 64) : x - 32 + 8 = x - 24 := by bv_omega

variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds li_spec.Stmt]

set_option maxHeartbeats 16000000 in
spec_holds box_int_spec := by
  have hm : Jit.jexec (Jit.boxInt r) e.i s =
      Jit.jexec (Jit.emit 0 1 9 11 false r 0) e.i (Jit.jexec (Jit.LI 11 Jit.INT_BOX.toInt) e.i
        (Jit.jexec (Jit.emit 0 0 0x89 r false r 0) e.i s).2).2 := rfl
  unfold XGSpec XGSpecR
  rw [hm]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40cbe0#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal ⊢
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xbiCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  have hs40 : 8 * 2 ≤ (sp - 40).toNat := by bv_omega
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
  -- push rbp
  rw [ptsN_eq_bytes 8 (sp - 8) w5]
  xstep Hc with P5 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  -- mov r8d, esi; mov ebp, esi
  have e6 : gpr32 f 6 = BitVec.ofNat 32 r := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6, hz] at hgpr
  have e6 : gpr32 f 6 = BitVec.ofNat 32 r := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6, hz] at hgpr
  xstep Hc
  -- push rbx
  rw [ptsN_eq_bytes 8 (sp - 16) w4, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P4 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hsp])
  all_goals try (first | (xreg; done) | (xreg; rw [hsp]))
  all_goals try mside
  xstep Hc
  xstep Hc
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
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40cc02#64 := ⟨_, rfl⟩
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
  have hf5 : (f .GPR)[5]! = BitVec.ofNat 64 r := by xreg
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
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide), hf3]
  have g5 : (f2 .GPR)[5]! = BitVec.ofNat 64 r := by rw [hk2 5 (by decide), hf5]
  have gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f2 .GPR)[i]! = Gr[i]! := fun i hi h3 h5 => by
    rw [hk2 i hi, hfk i hi h3 h5]
  clear hgpr hcfg hrip M hce hfk hf3 hf5 hk2
  subst hra1
  generalize hs1 : (Jit.jexec (Jit.emit 0 0 0x89 r false r 0) e.i s).2 = s1 at *
  have hl1 : s1.buf.length + 16 < 2 ^ 29 := by
    have := xg_emit_len 0 0 0x89 r false r 0 e.i s; rw [hs1] at this; omega
  replace h42 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; bv_omega
  -- mov rdi, rbx; mov esi, 0xb; movabs rdx, INT_BOX; call LI
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨⟨%u0, R0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) u0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40cc19#64 := ⟨_, rfl⟩
  xstep Hc with R0 writes (bytesOf 8 ra1)
  all_goals try (rw [h42])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f2 .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h42]
  have hfk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G2[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hce : XGC e f2 &LI#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  ihave HS := li_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f2) (s := s1) (d := 11)
    (v := Jit.INT_BOX.toInt) hce (by omega) (by xreg; rfl) (by xreg; rw [vsb_intbox])
    (by decide) (by decide) (by decide) hl1
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW R0
  iintro %f3 %⟨⟨hcfg3, hrip3, h43, hk3⟩, -⟩ HW
  have g3' : (f3 .GPR)[3]! = e.j := by rw [hk3 3 (by decide), hfk 3 (by decide), g3]
  have g5' : (f3 .GPR)[5]! = BitVec.ofNat 64 r := by rw [hk3 5 (by decide), hfk 5 (by decide), g5]
  have gk' : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f3 .GPR)[i]! = Gr[i]! := fun i hi h3 h5 => by
    rw [hk3 i hi, hfk i hi, gk i hi h3 h5]
  replace h43 : (f3 .GPR)[4]! = sp - 40 := by rw [h43]; bv_omega
  clear hgpr hcfg hrip hce hfk hk3 g3 g5 gk
  subst hra1
  generalize hs2 : (Jit.jexec (Jit.LI 11 Jit.INT_BOX.toInt) e.i s1).2 = s2 at *
  have hl2 : s2.buf.length + 16 < 2 ^ 29 := by
    have := vsb_li_len 11 Jit.INT_BOX.toInt e.i s1; rw [hs2] at this
    have := xg_emit_len 0 0 0x89 r false r 0 e.i s; rw [hs1] at this; omega
  rw [show n - 6 + 1 = n - 7 + 2 by omega]
  ihave ⟨Hg, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 7 + 2 - 2 = n - 8 + 1 by omega]
  ihave ⟨⟨%v0, Q0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%v1, Q1⟩, Hg⟩ := slots_succ.1 $$ Hg
  ihave ⟨⟨%v2, Q2⟩, -⟩ := slots_succ.1 $$ Hg
  rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show sp - 56 - 8 = sp - 64 by bv_omega,
    show sp - 56 + 8 = sp - 48 by bv_omega]
  generalize hG3 : f3 .GPR = G3 at *
  rw [ptsN_eq_bytes 8 (sp - 48) v2, show sp - 48 = sp - 40 - 8 by bv_omega]
  xstep Hc with Q2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h43])
  all_goals try mside
  rw [h43] at hgpr
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 56) v1, show sp - 56 = sp - 40 - 8 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 (BitVec.ofNat 64 r))
  all_goals try (rw [g5'])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 64) v0, show sp - 64 = sp - 40 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40cc39#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra2)
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f3 .GPR)[4]! = sp - 56 - 8 := by xreg; bv_omega
  have hfk : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G3[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hce : XGC e f3 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3'⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 8) (s := s2) (va := BitVec.ofNat 64 r) (vd := 0)
    (pfx := 0) (w := 1) (opc := 9) (reg := 11) (rm := r) (mem := false) (disp := 0) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by simp) (by decide) (by decide) (by decide) (by decide) (by decide) hr (by decide) (by decide)
    (by omega))
  ihave HM := M
  rw [show sp - 40 - 8 - 8 - 8 = sp - 56 - 8 by bv_omega,
    show sp - 40 - 8 - 8 = sp - 56 by bv_omega, show sp - 40 - 8 = sp - 48 by bv_omega]
  iapply (xgspecR_call (ra := ra2) h4d (by bv_omega)) $$ HM HP HW [Q1 Q2] Q0
  · unfold emitArgs
    rw [h4d, show sp - 56 - 8 + 8#64 = sp - 56 by bv_omega, show sp - 56 - 8 + 16#64 = sp - 48 by bv_omega]
    ihave Q1 := ptsN_of_bytes $$ Q1
    ihave Q2 := ptsN_of_bytes $$ Q2
    iframe Q1 Q2
  iintro %f %⟨hcfg4, hrip4, h44, hk4⟩ ⟨Q1, Q2⟩ HW
  rw [h4d, show sp - 56 - 8 + 8#64 = sp - 56 by bv_omega, show sp - 56 - 8 + 16#64 = sp - 48 by bv_omega]
  replace h44 : (f .GPR)[4]! = sp - 56 := by rw [h44]; bv_omega
  have gk3 : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = Gr[i]! := fun i hi h3 h5 => by
    rw [hk4 i hi, hfk i hi, gk' i hi h3 h5]
  clear hgpr hcfg hrip M hce hfk hk4
  subst hra2
  generalize hs3 : (Jit.jexec (Jit.emit 0 1 9 11 false r 0) e.i s2).2 = s3 at *
  generalize hG4 : f .GPR = G4 at *
  xstep Hc
  have g1 : (f .GPR)[4]! = sp - 16 := by xreg; rw [h44]; bv_omega
  have gka : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5
    have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4)]; exact gk3 i hi h3 h5
  clear hgpr
  generalize hG5 : f .GPR = G5 at *
  xstep Hc with P4 (v := Gr[3]!)
  all_goals try (rw [g1])
  all_goals try mside
  have g2 : (f .GPR)[4]! = sp - 8 := by xreg; rw [g1, vsb_s16]
  have g3 : (f .GPR)[3]! = Gr[3]! := by xreg
  have gk : ∀ i ∈ calleeSaved, i ≠ 5 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h5
    by_cases h3 : i = 3
    · subst h3; exact g3
    have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h3), vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4)]
    exact gka i hi h3 h5
  clear hgpr
  generalize hG6 : f .GPR = G6 at *
  xstep Hc with P5 (v := Gr[5]!)
  all_goals try (rw [g2])
  all_goals try mside
  have g4 : (f .GPR)[4]! = sp := by xreg; rw [g2, vsb_s8]
  have gk' : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    by_cases h5 : i = 5
    · subst h5; xreg
    have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h5), vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4)]
    exact gk i hi h5
  clear hgpr
  generalize hG7 : f .GPR = G7 at *
  xstep Hc with Hr (v := ra)
  all_goals try (rw [g4])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4]
    · intro i hi
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), gk' i hi]
  iapply Hk $$ %f %hret [HW P1 P2 P3 P4 P5 Q1 Q2] Hr
  isplitr
  · ipureintro; trivial
  ihave HW := xgW_pop (e := e) (sp := sp - 40) (n := n - 5) (s := s3) 2 (by omega) hs40 $$ [HW Q1 Q2]
  · rw [vsb_s4016, show n - 5 - 2 = n - 8 + 1 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [Q1]
    · iexists _; iexact Q1
    rw [vsb_s56]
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
  rw [vsb_s40]
  iapply slots_succ.2
  isplitl [P2]
  · iexists _; iexact P2
  rw [vsb_s32]
  iapply slots_succ.2
  isplitl [P3]
  · iexists _; iexact P3
  rw [vsb_s24]
  iapply slots_succ.2
  isplitl [P4]
  · iexists _; iexact P4
  rw [vsb_s16]
  iapply slots_succ.2
  isplitl [P5]
  · iexists _; iexact P5
  iapply slots_zero

end SafeJIT.X86.Sep
