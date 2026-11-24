import SafeJIT.X86.Jit.XG.SetLocalB

/-! `gen_set_local`: the store of the value into the local (`0x40ed20`–`0x40ed38`): `load_stack`
into the local's register, or into `T0` and an `emit` of the store to the frame. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem vsl_locReg_lt {l : Nat} (hl : l < 4) : Jit.locReg l < 16 := by
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> decide

theorem vsl_d32 {D : Nat} (hD : D < 2 ^ 31) :
    BitVec.setWidth 32 (BitVec.ofNat 64 D) = BitVec.ofInt 32 (D : Int) := by
  rw [BitVec.ofInt_natCast]; apply BitVec.eq_of_toNat_eq; simp

variable [G : EngineGS]

set_option hygiene false in
/-- `vslSlR` survives a step that writes none of its registers. -/
local macro "vsl_keep" : tactic => `(tactic|
  (rw [hgpr]; simp (disch := decide) only [vslSlR, vector_set!_getElem!_ne]; exact hR))

variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds load_stack_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- The store of `gen_set_local`, from `0x40ed20` to `0x40ed38`. -/
theorem vsl_sl_store {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {sp : Addr} {l D : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40ed20#64) (hR : vslSlR e sp l D (f .GPR))
    (hm : 40 ≤ m) (hal : (sp - 72 - 8).toNat % 16 = 8) (h8 : 8 ≤ (sp - 72).toNat)
    (hD : D < e.fi.fc.maxStack) (hlo : l < e.fi.fc.nlocals) (hb : s.buf.length + 128 < 2 ^ 29) :
    ⊢ codeAt 0x40ec60#64 vslSlCode -∗ gP e Φ -∗ xgW e (m + 1) (sp - 72) s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40ed38#64 ∧ vslSlR e sp l D (f' .GPR)⌝ -∗
        xgW e (m + 1) (sp - 72) (vslSlStore e.i l D s) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  have hms := e.hms
  have hnl := e.hnl
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  generalize hG : f .GPR = G0 at *
  have e3 : gpr32 f 3 = BitVec.ofNat 32 l := by
    unfold gpr32; rw [hG, hR.2.2.1]; apply BitVec.eq_of_toNat_eq; simp
  -- cmp $3,%ebx; jg
  xstep Hc
  rw [e3] at hzf hsf hof
  xstep Hc
  have hq : f .GPR = G0 := by assumption
  rw [← hq] at hR
  clear hgpr hq
  unfold vslSlStore
  by_cases hl4 : l < 4
  · rw [if_neg (by rw [vsl_gt32 (by omega) (by omega)]; omega)] at hrip
    rw [if_pos hl4]
    generalize hG1 : f .GPR = G1 at *
    -- mov 0x419de0(,%r12,4),%esi
    ihave #Hloc := (gP_ctx.trans (vsl_loc_ro (pm := e.pm) (l := l) hl4)) $$ HP
    xstep Hc with Hloc (v := BitVec.ofNat 32 (Jit.locReg l))
    all_goals try (rw [hR.2.2.2.1, vsl_sib4 _ (by omega)])
    all_goals try (rw [vsl_sib4 _ (by omega)])
    all_goals try pside
    all_goals try (simpa using hdat.readable hfit e.hpm (n := 4) (off := 0) (by simp [bytesOf]))
    have a6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 (Jit.locReg l) := by xreg; simp
    have hR : vslSlR e sp l D (f .GPR) := by vsl_keep
    clear hgpr
    generalize hG2 : f .GPR = G2 at *
    -- mov %r14d,%edx
    have g14 : gpr32 f 14 = BitVec.ofNat 32 D := by
      unfold gpr32; rw [hG2, hR.2.2.2.2.2]; apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    have a2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 (D : Int) := by
      xreg; rw [g14, BitVec.ofInt_natCast]; apply BitVec.eq_of_toNat_eq; simp
    have b6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 (Jit.locReg l) := by xreg; exact a6
    have hR : vslSlR e sp l D (f .GPR) := by vsl_keep
    clear hgpr
    generalize hG3 : f .GPR = G3 at *
    -- mov %r13,%rdi
    xstep Hc
    have a7 : (f .GPR)[7]! = e.j := by xreg; exact hR.2.1
    have c2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 (D : Int) := by xreg; exact a2
    have c6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 (Jit.locReg l) := by xreg; exact b6
    have hR : vslSlR e sp l D (f .GPR) := by vsl_keep
    clear hgpr
    generalize hG4 : f .GPR = G4 at *
    -- call load_stack
    ihave ⟨⟨%wc, Pc⟩, HW⟩ := xgW_call $$ HW
    rw [ptsN_eq_bytes 8 (sp - 72 - 8) wc]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ed38#64 := ⟨_, rfl⟩
    xstep Hc with Pc writes (bytesOf 8 ra1)
    all_goals try (rw [hR.1])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f .GPR)[4]! = sp - 72 - 8 := by xreg; rw [hR.1]
    have hcl : XGC e f &load_stack#64 := ⟨hcfg, hrip, by rw [h4d]; exact hal, by xreg; exact a7⟩
    ihave HS := load_stack_spec (e := e) (Φ := Φ) (E := E) (n := m) (f := f) (s := s)
      (rd := Jit.locReg l) (k := (D : Int)) hcl (by omega) (by xreg; exact c6) (by xreg; exact c2)
      (vsl_locReg_lt hl4) (by omega) (by omega) (fun _ _ => by omega) hb
    iapply (xgspec_call (ra := ra1) h4d h8) $$ HS HP HW Pc
    iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
    subst hra1
    have hR2 : vslSlR e sp l D (f2 .GPR) := by
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hR
      refine ⟨by rw [h42]; bv_omega, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hk2 13 (by decide)]; xreg; exact a2
      · rw [hk2 3 (by decide)]; xreg; exact a3
      · rw [hk2 12 (by decide)]; xreg; exact a4
      · rw [hk2 5 (by decide)]; xreg; exact a5
      · rw [hk2 14 (by decide)]; xreg; exact a6
    iapply K $$ %f2 %⟨hcfg2, hrip2, hR2⟩ HW
  · rw [if_pos (by rw [vsl_gt32 (by omega) (by omega)]; omega)] at hrip
    rw [if_neg hl4]
    unfold Jit.STORE
    generalize hG1 : f .GPR = G1 at *
    -- mov %r14d,%edx
    have g14 : gpr32 f 14 = BitVec.ofNat 32 D := by
      unfold gpr32; rw [hG1, hR.2.2.2.2.2]; apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    have a2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 (D : Int) := by
      xreg; rw [g14, BitVec.ofInt_natCast]; apply BitVec.eq_of_toNat_eq; simp
    have hR : vslSlR e sp l D (f .GPR) := by vsl_keep
    clear hgpr
    generalize hG2 : f .GPR = G2 at *
    -- mov $0xb,%esi
    xstep Hc
    have b6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 11 := by xreg; rfl
    have b2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 (D : Int) := by xreg; exact a2
    have hR : vslSlR e sp l D (f .GPR) := by vsl_keep
    clear hgpr
    generalize hG3 : f .GPR = G3 at *
    -- mov %r13,%rdi
    xstep Hc
    have a7 : (f .GPR)[7]! = e.j := by xreg; exact hR.2.1
    have c2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 (D : Int) := by xreg; exact b2
    have c6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 11 := by xreg; exact b6
    have hR : vslSlR e sp l D (f .GPR) := by vsl_keep
    clear hgpr
    generalize hG4 : f .GPR = G4 at *
    -- call load_stack
    ihave ⟨⟨%wc, Pc⟩, HW⟩ := xgW_call $$ HW
    rw [ptsN_eq_bytes 8 (sp - 72 - 8) wc]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40eda8#64 := ⟨_, rfl⟩
    xstep Hc with Pc writes (bytesOf 8 ra1)
    all_goals try (rw [hR.1])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f .GPR)[4]! = sp - 72 - 8 := by xreg; rw [hR.1]
    have hcl : XGC e f &load_stack#64 := ⟨hcfg, hrip, by rw [h4d]; exact hal, by xreg; exact a7⟩
    ihave HS := load_stack_spec (e := e) (Φ := Φ) (E := E) (n := m) (f := f) (s := s)
      (rd := 11) (k := (D : Int)) hcl (by omega) (by xreg; exact c6) (by xreg; exact c2)
      (by decide) (by omega) (by omega) (fun _ _ => by omega) hb
    iapply (xgspec_call (ra := ra1) h4d h8) $$ HS HP HW Pc
    iintro %f %⟨⟨hcfg', hrip', h42, hk2⟩, -⟩ HW
    subst hra1
    have hR2 : vslSlR e sp l D (f .GPR) := by
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hR
      refine ⟨by rw [h42]; bv_omega, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hk2 13 (by decide)]; xreg; exact a2
      · rw [hk2 3 (by decide)]; xreg; exact a3
      · rw [hk2 12 (by decide)]; xreg; exact a4
      · rw [hk2 5 (by decide)]; xreg; exact a5
      · rw [hk2 14 (by decide)]; xreg; exact a6
    clear hgpr hcfg hrip hcl hR h4d a7 c2 c6 hk2 h42
    have hcfg := hcfg'
    have hrip := hrip'
    clear hcfg' hrip'
    have hl1 : (Jit.jexec (Jit.loadStack 11 (D : Int)) e.i s).2.buf.length + 16 < 2 ^ 29 := by
      have := vsl_loadStack_len 11 (D : Int) e.i s; omega
    generalize hs1 : (Jit.jexec (Jit.loadStack 11 (D : Int)) e.i s).2 = s1 at *
    obtain ⟨r4, r13, r3, r12, r5, r14⟩ := hR2
    generalize hG5 : f .GPR = G5 at *
    ihave ⟨Hg, HW⟩ := xgW_push (n := m + 1) 2 (by omega) $$ HW
    rw [show m + 1 - 2 = m - 2 + 1 by omega]
    ihave ⟨⟨%v0, Q0⟩, HW⟩ := xgW_call $$ HW
    ihave ⟨⟨%v1, Q1⟩, Hg⟩ := slots_succ.1 $$ Hg
    ihave ⟨⟨%v2, Q2⟩, -⟩ := slots_succ.1 $$ Hg
    rw [show sp - 72 - BitVec.ofNat 64 (8 * 2) = sp - 88 by bv_omega, show sp - 88 - 8 = sp - 96 by bv_omega,
      show sp - 88 + 8 = sp - 80 by bv_omega]
    -- mov $1,%edx; xor %esi,%esi; mov %r13,%rdi; lea 0(,%rbx,8),%eax; mov $1,%r9d; mov $0xb,%r8d;
    -- mov $0x89,%ecx
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    have hv0 : BitVec.setWidth 64 (BitVec.setWidth 32 (G5[3]! <<< 3#2 + 0#64)) = BitVec.ofNat 64 (l * 8) := by
      rw [r3]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    xstep Hc
    xstep Hc
    xstep Hc
    -- push %rax
    rw [ptsN_eq_bytes 8 (sp - 80) v2, show sp - 80 = sp - 72 - 8 by bv_omega]
    xstep Hc with Q2 writes (bytesOf 8 (BitVec.ofNat 64 (l * 8)))
    all_goals try (rw [r4])
    all_goals try (rw [hv0])
    all_goals try mside
    -- push $3
    rw [ptsN_eq_bytes 8 (sp - 88) v1, show sp - 88 = sp - 72 - 8 - 8 by bv_omega]
    xstep Hc with Q1 writes (bytesOf 8 (3 : BitVec 64))
    all_goals try (rw [r4])
    all_goals try mside
    -- call emit
    rw [ptsN_eq_bytes 8 (sp - 96) v0, show sp - 96 = sp - 72 - 8 - 8 - 8 by bv_omega]
    obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40edd2#64 := ⟨_, rfl⟩
    xstep Hc with Q0 writes (bytesOf 8 ra2)
    all_goals try (rw [r4])
    all_goals try (subst hra2; mside)
    rw [bytesOf_qword ra2]
    have h4d : (f .GPR)[4]! = sp - 88 - 8 := by xreg; rw [r4]; bv_omega
    have hfk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G5[i]! := by
      intro i hi
      have hx : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 := by
        simp [calleeSaved] at hi; omega
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact r13⟩
    have hvd : (BitVec.ofNat 64 (l * 8)).setWidth 32 = BitVec.ofInt 32 ((l : Int) * 8) := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_ofInt]
      simp [BitVec.toInt_eq_toNat_bmod, Int.bmod]
    have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := m - 2) (s := s1) (va := 3)
      (vd := BitVec.ofNat 64 (l * 8))
      (pfx := 0) (w := 1) (opc := 0x89) (reg := 11) (rm := 3) (mem := true)
      (disp := (l : Int) * 8) hce (by omega)
      (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
      (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) hl1)
    ihave HM := M
    rw [show sp - 72 - 8 - 8 - 8 = sp - 88 - 8 by bv_omega,
      show sp - 72 - 8 - 8 = sp - 88 by bv_omega, show sp - 72 - 8 = sp - 80 by bv_omega]
    iapply (xgspecR_call (ra := ra2) h4d (by bv_omega)) $$ HM HP HW [Q1 Q2] Q0
    · unfold emitArgs
      rw [h4d, show sp - 88 - 8 + 8#64 = sp - 88 by bv_omega, show sp - 88 - 8 + 16#64 = sp - 80 by bv_omega]
      ihave Q1 := ptsN_of_bytes $$ Q1
      ihave Q2 := ptsN_of_bytes $$ Q2
      iframe Q1 Q2
    iintro %f %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Q1, Q2⟩ HW
    rw [h4d, show sp - 88 - 8 + 8#64 = sp - 88 by bv_omega, show sp - 88 - 8 + 16#64 = sp - 80 by bv_omega]
    replace h43 : (f .GPR)[4]! = sp - 88 := by rw [h43]; bv_omega
    have g3 : (f .GPR)[3]! = BitVec.ofNat 64 l := by rw [hk3 3 (by decide), hfk 3 (by decide), r3]
    have g5 : (f .GPR)[5]! = BitVec.ofNat 64 (D + 1) := by rw [hk3 5 (by decide), hfk 5 (by decide), r5]
    have g12 : (f .GPR)[12]! = BitVec.ofNat 64 l := by rw [hk3 12 (by decide), hfk 12 (by decide), r12]
    have g13 : (f .GPR)[13]! = e.j := by rw [hk3 13 (by decide), hfk 13 (by decide), r13]
    have g14 : (f .GPR)[14]! = BitVec.ofNat 64 D := by rw [hk3 14 (by decide), hfk 14 (by decide), r14]
    clear hgpr hcfg hrip M hce hfk hk3 hG5
    have hcfg := hcfg3
    have hrip := hrip3
    clear hcfg3 hrip3
    subst hra2
    generalize hs2 : (Jit.jexec (Jit.emit 0 1 0x89 11 true 3 ((l : Int) * 8)) e.i s1).2 = s2 at *
    generalize hG6 : f .GPR = G6 at *
    -- pop %rax
    rw [ptsN_eq_bytes 8 (sp - 88) _]
    xstep Hc with Q1 (v := (3 : BitVec 64))
    all_goals try (rw [h43])
    all_goals try mside
    have a4 : (f .GPR)[4]! = sp - 80 := by xreg; rw [h43]; bv_omega
    -- pop %rdx
    rw [ptsN_eq_bytes 8 (sp - 80) _]
    xstep Hc with Q2 (v := BitVec.ofNat 64 (l * 8))
    all_goals try (rw [a4])
    all_goals try (rw [h43, show sp - 88 + 8 = sp - 80 by bv_omega])
    all_goals try mside
    -- jmp
    xstep Hc
    have hR3 : vslSlR e sp l D (f .GPR) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · xreg; rw [h43]; bv_omega
      · xreg; exact g13
      · xreg; exact g3
      · xreg; exact g12
      · xreg; exact g5
      · xreg; exact g14
    ihave Q1 := ptsN_of_bytes $$ Q1
    ihave Q2 := ptsN_of_bytes $$ Q2
    ihave HW := xgW_pop (e := e) (n := m + 1) (sp := sp - 72) 2 (by omega) (by bv_omega) $$ [Q1 Q2 HW]
    · rw [show sp - 72 - BitVec.ofNat 64 (8 * 2) = sp - 88 by bv_omega, show m + 1 - 2 = m - 2 + 1 by omega]
      iframe HW
      iapply slots_succ.2
      isplitl [Q1]
      · iexists _; iexact Q1
      rw [show sp - 88 + 8 = sp - 80 by bv_omega]
      iapply slots_succ.2
      isplitl [Q2]
      · iexists _; iexact Q2
      iapply slots_zero
    iapply K $$ %f %⟨hcfg, hrip, hR3⟩ HW

end SafeJIT.X86.Sep
