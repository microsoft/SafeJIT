import SafeJIT.X86.Jit.XG.VsBase
import SafeJIT.X86.Jit.Intf.XGenLeaf

/-! `spill_locals` (`src/x86_64/jit.c`): proof of `spill_locals_spec`. A loop over the register
locals (`rbx`), each an `emit` of `mov [rbx + 8l], R(l)`; the bound `min(nlocals, 4)` is
re-read after every call. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `spill_locals`, `0x40cc40`–`0x40cca9`. -/
def xspCode : List Byte :=
  [0x48, 0x8b, 0x07, 0x8b, 0x70, 0x14, 0x85, 0xf6, 0x7e, 0x5e, 0x55, 0x48, 0x89, 0xfd, 0x53, 0x31,
   0xdb, 0x48, 0x83, 0xec, 0x08, 0xb9, 0x89, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x31,
   0xf6, 0x48, 0x89, 0xef, 0x8d, 0x04, 0xdd, 0x00, 0x00, 0x00, 0x00, 0x44, 0x8b, 0x04, 0x9d, 0xe0,
   0x9d, 0x41, 0x00, 0x48, 0x83, 0xc3, 0x01, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x50, 0x6a, 0x03,
   0xe8, 0x9b, 0xf6, 0xff, 0xff, 0x48, 0x8b, 0x45, 0x00, 0xba, 0x04, 0x00, 0x00, 0x00, 0x8b, 0x40,
   0x14, 0x39, 0xd0, 0x0f, 0x4f, 0xc2, 0x5a, 0x59, 0x39, 0xd8, 0x7f, 0xb9, 0x48, 0x83, 0xc4, 0x08,
   0x5b, 0x5d, 0xc3, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0xc3]

variable [G : EngineGS]

theorem xspCode_code : textCode ⊢ codeAt 0x40cc40#64 xspCode := textCode_code (by decide +kernel)

theorem xsp_step (l c : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.spillN l (c + 1)) i s).2 =
      (Jit.jexec (Jit.spillN (l + 1) c) i (Jit.jexec (Jit.emit 0 1 0x89 (Jit.locReg l) true 3 ((l : Int) * 8)) i s).2).2 := by
  rw [Jit.spillN, Jit.jexec_bind]; rfl

theorem vscore_min4 (N : Nat) (h : N ≤ 65535) :
    (if BitVec.ofBool (BitVec.ofNat 32 N - 4#32 == 0) = 0#1 ∧ BitVec.ofBool (BitVec.ofNat 32 N - 4#32).msb =
        BitVec.ofBool ((BitVec.ofNat 32 N).ssubOverflow 4#32) then 4#32 else BitVec.ofNat 32 N) =
      BitVec.ofNat 32 (min N 4) := by
  have hx : BitVec.ofNat 32 N ≤ 65535#32 := by rw [BitVec.le_def]; simp; omega
  have key : (BitVec.ofBool (BitVec.ofNat 32 N - 4#32 == 0) = 0#1 ∧ BitVec.ofBool (BitVec.ofNat 32 N - 4#32).msb =
        BitVec.ofBool ((BitVec.ofNat 32 N).ssubOverflow 4#32)) ↔ 4#32 < BitVec.ofNat 32 N := by
    revert hx; generalize BitVec.ofNat 32 N = x; bv_decide
  by_cases hc : 4 < N
  · rw [if_pos (key.2 (by rw [BitVec.lt_def]; simp; omega)), Nat.min_eq_right (by omega)]
  · rw [if_neg (fun h' => hc (by have := key.1 h'; rw [BitVec.lt_def] at this; simp at this; omega)),
      Nat.min_eq_left (by omega)]

theorem vscore_jg (a b : Nat) (ha : a ≤ 17) (hb : b ≤ 17) :
    (BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb =
        BitVec.ofBool ((BitVec.ofNat 32 a).ssubOverflow (BitVec.ofNat 32 b))) ↔ b < a := by
  have hx : BitVec.ofNat 32 a ≤ 17#32 := by rw [BitVec.le_def]; simp; omega
  have hy : BitVec.ofNat 32 b ≤ 17#32 := by rw [BitVec.le_def]; simp; omega
  have key : (BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb =
        BitVec.ofBool ((BitVec.ofNat 32 a).ssubOverflow (BitVec.ofNat 32 b))) ↔
      BitVec.ofNat 32 b < BitVec.ofNat 32 a := by
    revert hx hy; generalize BitVec.ofNat 32 a = x; generalize BitVec.ofNat 32 b = y; bv_decide
  rw [key, BitVec.lt_def]; simp; omega

variable [SafeJIT.Holds emit_os_spec.Stmt]

set_option maxHeartbeats 16000000 in
theorem xsp_loop {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {Gr : Vector (BitVec 64) 16}
    {sp ra : Addr} {dq : DFrac} {pm : Perm} {T : Jit.JS} (hpm : pm.r = true) (hn : 38 ≤ n)
    (hal : sp.toNat % 16 = 8) (hn8 : 8 * n ≤ sp.toNat) :
    ∀ c l (s' : Jit.JS) (f : Regs), l + (c + 1) = min e.fi.fc.nlocals 4 →
      (Jit.jexec (Jit.spillN l (c + 1)) e.i s').2 = T → s'.buf.length + 10 * c + 16 < 2 ^ 29 →
      Cfg f → f .RIP = 0x40cc55#64 → (f .GPR)[4]! = sp - 24 → (f .GPR)[5]! = e.j →
      (f .GPR)[3]! = BitVec.ofNat 64 l → (∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = Gr[i]!) →
      ⊢ gP e Φ -∗ xgW e (n - 3) (sp - 24) s' -∗ (∃ w : BitVec (8 * 8), ptsN (sp - 24) (.own 1) rwPerm 8 w) -∗
        ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]! -∗
        bytesQ sp dq pm (qword ra) -∗
        retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp T)) -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
  intro l s' f hlc htg hbl hcfg hrip h4 h5 h3 hk
  have hl4 : l < 4 := by omega
  have hnl := e.hnl
  generalize hG : f .GPR = G0 at *
  iintro #HP HW Hs1 P3 P5 Hr Hk
  ihave #Hc := (gP_text.trans xspCode_code) $$ HP
  ihave #HC := gP_ctx $$ HP
  ihave %hpr := rtCtx_pm $$ HC
  ihave #Hnl := gP_nl $$ HP
  ihave #Hnb := (show ptsN (e.fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 e.fi.fc.nlocals) ⊢
      bytesQ (e.fp + 20#64) .discard rwPerm (bytesOf 4 (BitVec.ofNat 32 e.fi.fc.nlocals)) by
    rw [ptsN_eq_bytes]) $$ Hnl
  -- mov $0x89,%ecx; mov $1,%edx; xor %esi,%esi; mov %rbp,%rdi; lea 0(,%rbx,8),%eax
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have hvd : (BitVec.setWidth 64 (BitVec.setWidth 32 (G0[3]! <<< 3#2 + 0#64))).setWidth 32 =
      BitVec.ofInt 32 ((l : Int) * 8) := by
    rw [h3, show ((l : Int) * 8) = ((l * 8 : Nat) : Int) by push_cast; rfl, BitVec.ofInt_natCast]
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> decide
  generalize hvv : BitVec.setWidth 64 (BitVec.setWidth 32 (G0[3]! <<< 3#2 + 0#64)) = vd at *
  have hadr : G0[3]! <<< 2#2 + 4300256#64 = BitVec.ofNat 64 (0x419de0 + 4 * l) := by
    rw [h3]; rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> decide
  ihave #Hj := vscore_loc_ro (pm := e.pm) hl4 $$ HC
  xstep Hc with Hj (v := BitVec.ofNat 32 (Jit.locReg l))
  all_goals try (rw [hadr])
  all_goals try (simpa using (huser 0 (by simp [bytesOf])).canonical)
  all_goals try (simpa using hdat.readable hfit hpr (n := 4) (off := 0) (by simp [bytesOf]))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (simpa using hdat.load4 hfit)
  xstep Hc
  xstep Hc
  have q4 : (f .GPR)[4]! = sp - 24 := by xreg; exact h4
  have q0 : (f .GPR)[0]! = vd := by xreg
  have q1 : (f .GPR)[1]! = 137#64 := by xreg
  have q2 : (f .GPR)[2]! = 1#64 := by xreg
  have q3 : (f .GPR)[3]! = BitVec.ofNat 64 (l + 1) := by
    xreg; rw [h3]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  have q5 : (f .GPR)[5]! = e.j := by xreg; exact h5
  have q6 : (f .GPR)[6]! = 0#64 := by xreg
  have q7 : (f .GPR)[7]! = e.j := by xreg; exact h5
  have q8 : (f .GPR)[8]! = BitVec.setWidth 64 (BitVec.ofNat 32 (Jit.locReg l)) := by xreg
  have q9 : (f .GPR)[9]! = 1#64 := by xreg
  have qk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5'
    have hx : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 := by
      simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hk i hi h3' h5'
  clear hgpr hvv hadr
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨Hf2, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 3 - 2 = n - 6 + 1 by omega, show sp - 24 - BitVec.ofNat 64 (8 * 2) = sp - 40 by bv_omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%w1, P1⟩, Hf2⟩ := slots_succ.1 $$ Hf2
  ihave ⟨⟨%w2, P2⟩, Hf2⟩ := slots_succ.1 $$ Hf2
  rw [show sp - 40 + 8 = sp - 32 by bv_omega, show sp - 40 - 8 = sp - 48 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 32) w2]
  xstep Hc with P2 writes (bytesOf 8 vd)
  all_goals try (rw [show G1[4]! - 8 = sp - 32 by rw [q4]; bv_omega])
  all_goals try (rw [q0])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 40) w1]
  xstep Hc with P1 writes (bytesOf 8 (3 : BitVec 64))
  all_goals try (rw [show G1[4]! - 8 - 8 = sp - 40 by rw [q4]; bv_omega])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 48) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40cc85#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [show G1[4]! - 8 - 8 - 8 = sp - 48 by rw [q4]; bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; rw [q4]; bv_omega
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact q7⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (s := s') (va := 3) (vd := vd)
    (pfx := 0) (w := 1) (opc := 0x89) (reg := Jit.locReg l) (rm := 3) (mem := true) (disp := (l : Int) * 8)
    hce (by omega)
    (by xreg; rw [q6]; rfl) (by xreg; rw [q2]; rfl) (by xreg; rw [q1]; rfl) (by xreg; rw [q8]; simp)
    (by xreg; rw [q9]; rfl)
    (by decide) hvd (by decide) (by decide) (by decide) (vscore_locReg_lt l) (by decide)
    (by omega) (by omega) (by omega))
  ihave HM := M
  rw [show sp - 48 = sp - 40 - 8 by bv_omega]
  iapply (xgspecR_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW [P1 P2] P0
  · unfold emitArgs
    rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
    ihave P1 := ptsN_of_bytes $$ P1
    ihave P2 := ptsN_of_bytes $$ P2
    iframe P1 P2
  have hfk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G1[i]! := by
    intro i hi
    have hx : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨P1, P2⟩ HW
  rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
  clear hgpr hcfg hrip M hce
  subst hra1
  generalize hG2 : f2 .GPR = G2 at *
  have r5 : G2[5]! = e.j := by rw [hk2 5 (by simp [calleeSaved]), hfk 5 (by simp [calleeSaved]), q5]
  have r3 : G2[3]! = BitVec.ofNat 64 (l + 1) := by
    rw [hk2 3 (by simp [calleeSaved]), hfk 3 (by simp [calleeSaved]), q3]
  have r4 : G2[4]! = sp - 40 := by rw [h42]; bv_omega
  have rk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → G2[i]! = Gr[i]! := by
    intro i hi a b; rw [hk2 i hi, hfk i hi, qk i hi a b]
  clear hk2 hfk q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 qk h4d h42
  generalize hs1 : (Jit.jexec (Jit.emit 0 1 137 (Jit.locReg l) true 3 (↑l * 8)) e.i s').snd = s1 at *
  have hb1 : s1.buf.length ≤ s'.buf.length + 10 := by rw [← hs1]; exact xg_emit_len ..
  -- mov 0(%rbp),%rax
  ihave ⟨Hfn, HWc⟩ := xgW_fn $$ HW
  rw [ptsN_eq_bytes 8 e.j e.fp]
  xstep Hc with Hfn (v := e.fp)
  all_goals try (simp only [r5, BitVec.add_zero])
  all_goals try pside
  ihave HW := HWc $$ Hfn
  -- mov $4,%edx; mov 0x14(%rax),%eax
  xstep Hc
  have h0 : (f2 .GPR)[0]! = e.fp := by xreg
  xstep Hc with Hnb (v := BitVec.ofNat 32 e.fi.fc.nlocals)
  all_goals try (rw [h0])
  all_goals try pside
  have k0 : gpr32 f2 0 = BitVec.ofNat 32 e.fi.fc.nlocals := by unfold gpr32; xreg; simp
  have k2 : gpr32 f2 2 = 4#32 := by unfold gpr32; xreg; rfl
  -- cmp %edx,%eax; cmovg %edx,%eax
  xstep Hc
  rw [k0, k2] at hzf hsf hof
  have k0' : gpr32 f2 0 = BitVec.ofNat 32 e.fi.fc.nlocals := by unfold gpr32; xreg; simp
  have k2' : gpr32 f2 2 = 4#32 := by unfold gpr32; xreg; rfl
  clear k0 k2
  xstep Hc
  rw [k0', k2'] at hgpr
  have m0 : gpr32 f2 0 = BitVec.ofNat 32 (min e.fi.fc.nlocals 4) := by
    unfold gpr32; xreg; rw [vscore_min4 _ hnl]; simp
  have m3 : gpr32 f2 3 = BitVec.ofNat 32 (l + 1) := by
    unfold gpr32; xreg; rw [r3]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  replace m0 : (f2 .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (min e.fi.fc.nlocals 4) := m0
  replace m3 : (f2 .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 (l + 1) := m3
  have t4 : (f2 .GPR)[4]! = sp - 40 := by xreg; exact r4
  have t3 : (f2 .GPR)[3]! = BitVec.ofNat 64 (l + 1) := by xreg; exact r3
  have t5 : (f2 .GPR)[5]! = e.j := by xreg; exact r5
  have tk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi a b
    have hx : i ≠ 0 ∧ i ≠ 2 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact rk i hi a b
  clear hgpr r3 r4 r5 rk h0 k0' k2'
  generalize hG3 : f2 .GPR = G3 at *
  -- pop %rdx; pop %rcx
  rw [ptsN_eq_bytes 8 (sp - 40) 3]
  xstep Hc with P1 (v := (3 : BitVec 64))
  all_goals try (rw [t4])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 32) vd]
  xstep Hc with P2 (v := vd)
  all_goals try (rw [show G3[4]! + 8 = sp - 32 by rw [t4]; bv_omega])
  all_goals try (rw [t4])
  all_goals try mside
  have u0 : gpr32 f2 0 = BitVec.ofNat 32 (min e.fi.fc.nlocals 4) := by unfold gpr32; xreg; exact m0
  have u3 : gpr32 f2 3 = BitVec.ofNat 32 (l + 1) := by unfold gpr32; xreg; exact m3
  have u4 : (f2 .GPR)[4]! = sp - 24 := by xreg; rw [t4]; bv_omega
  have u3' : (f2 .GPR)[3]! = BitVec.ofNat 64 (l + 1) := by xreg; exact t3
  have u5 : (f2 .GPR)[5]! = e.j := by xreg; exact t5
  have uk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi a b
    have hx : i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact tk i hi a b
  clear hgpr m0 m3 t3 t4 t5 tk
  generalize hG4 : f2 .GPR = G4 at *
  -- cmp %ebx,%eax; jg
  xstep Hc
  rw [u0, u3] at hzf hsf hof
  xstep Hc
  have g4 : (f2 .GPR)[4]! = sp - 24 := by rw [hgpr]; exact u4
  have g3 : (f2 .GPR)[3]! = BitVec.ofNat 64 (l + 1) := by rw [hgpr]; exact u3'
  have g5 : (f2 .GPR)[5]! = e.j := by rw [hgpr]; exact u5
  have gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi a b; rw [hgpr]; exact uk i hi a b
  ihave P1 := ptsN_of_bytes $$ P1
  ihave P2 := ptsN_of_bytes $$ P2
  ihave HW := (xgW_pop (e := e) (n := n - 3) (s := s1) (sp := sp - 24) 2 (by omega) (by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega)) $$ [P1 P2 Hf2 HW]
  · rw [show sp - 24 - BitVec.ofNat 64 (8 * 2) = sp - 40 from by bv_omega, show n - 3 - 2 = n - 6 + 1 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [P1]
    · iexists _; iexact P1
    rw [show sp - 40 + 8 = sp - 32 by bv_omega]
    iapply slots_succ.2
    isplitl [P2]
    · iexists _; iexact P2
    iexact Hf2
  split at hrip <;> rename_i hc
  · rw [vscore_jg _ _ (by omega) (by omega)] at hc
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rw [xsp_step, hs1] at htg
    iapply (ih c' (by omega) (l + 1) s1 f2 (by omega) htg (by omega) hcfg hrip g4 g5 g3 gk) $$
      HP HW Hs1 P3 P5 Hr Hk
  · rw [vscore_jg _ _ (by omega) (by omega)] at hc
    obtain rfl : c = 0 := by omega
    rw [xsp_step, hs1] at htg
    rw [show (Jit.jexec (Jit.spillN (l + 1) 0) e.i s1).snd = s1 from rfl] at htg
    subst htg
    clear hgpr u0 u3 u4 u3' u5 uk
    generalize hG5 : f2 .GPR = G5 at *
    -- add $8,%rsp; pop %rbx; pop %rbp; ret
    xstep Hc
    have v4 : (f2 .GPR)[4]! = sp - 16 := by xreg; rw [g4]; bv_omega
    have vk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f2 .GPR)[i]! = Gr[i]! := by
      intro i hi a b
      have hx : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi a b
    clear hgpr g3 g4 g5 gk
    generalize hG6 : f2 .GPR = G6 at *
    rw [ptsN_eq_bytes 8 (sp - 16) Gr[3]!]
    xstep Hc with P3 (v := Gr[3]!)
    all_goals try (rw [v4])
    all_goals try mside
    rw [ptsN_eq_bytes 8 (sp - 8) Gr[5]!]
    xstep Hc with P5 (v := Gr[5]!)
    all_goals try (rw [show G6[4]! + 8 = sp - 8 by rw [v4]; bv_omega])
    all_goals try (rw [v4])
    all_goals try mside
    have w4 : (f2 .GPR)[4]! = sp := by xreg; rw [v4]; bv_omega
    have wk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := by
      intro i hi
      by_cases a : i = 3
      · subst a; xreg
      by_cases b : i = 5
      · subst b; xreg
      have hx : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact vk i hi a b
    clear hgpr v4 vk
    generalize hG7 : f2 .GPR = G7 at *
    xstep Hc with Hr (v := ra)
    all_goals try (rw [w4])
    all_goals try (exact hdat.load8 hfit)
    all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
    have hret : XRet Gr sp ra f2 := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, w4]
      · intro i hi
        have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
        rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), wk i hi]
    ihave P3 := ptsN_of_bytes $$ P3
    ihave P5 := ptsN_of_bytes $$ P5
    iapply Hk $$ %f2 %hret [HW Hs1 P3 P5] Hr
    isplitr
    · ipureintro; trivial
    iapply (xgW_pop (e := e) 3 (by omega) (by omega))
    rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 from rfl]
    iframe HW
    iapply slots_succ.2
    isplitl [Hs1]
    · iexact Hs1
    rw [show sp - 24 + 8 = sp - 16 by bv_omega]
    iapply slots_succ.2
    isplitl [P3]
    · iexists _; iexact P3
    rw [show sp - 16 + 8 = sp - 8 by bv_omega]
    iapply slots_succ.2
    isplitl [P5]
    · iexists _; iexact P5
    iapply slots_zero

theorem xsp_model (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec Jit.spillLocals i s).2 = (Jit.jexec (Jit.spillN 0 (min i.fc.nlocals 4)) i s).2 := rfl

set_option maxHeartbeats 16000000 in
spec_holds spill_locals_spec := by
  unfold XGSpec XGSpecR
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40cc40#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hnl := e.hnl
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal ⊢
  rw [xsp_model, e.hfc]
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xspCode_code) $$ HP
  ihave #HC := gP_ctx $$ HP
  ihave %hpr := rtCtx_pm $$ HC
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  ihave #Hnl := gP_nl $$ HP
  ihave #Hnb := (show ptsN (e.fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 e.fi.fc.nlocals) ⊢
      bytesQ (e.fp + 20#64) .discard rwPerm (bytesOf 4 (BitVec.ofNat 32 e.fi.fc.nlocals)) by
    rw [ptsN_eq_bytes]) $$ Hnl
  -- mov (%rdi),%rax; mov 0x14(%rax),%esi; test %esi,%esi; jle
  ihave ⟨Hfn, HWc⟩ := xgW_fn $$ HW
  rw [ptsN_eq_bytes 8 e.j e.fp]
  xstep Hc with Hfn (v := e.fp)
  all_goals try (rw [h7])
  all_goals try pside
  ihave HW := HWc $$ Hfn
  have h0 : (f .GPR)[0]! = e.fp := by xreg
  xstep Hc with Hnb (v := BitVec.ofNat 32 e.fi.fc.nlocals)
  all_goals try (rw [h0])
  all_goals try pside
  have k6 : gpr32 f 6 = BitVec.ofNat 32 e.fi.fc.nlocals := by unfold gpr32; xreg; simp
  xstep Hc
  rw [k6] at hzf hsf
  xstep Hc
  have g4 : (f .GPR)[4]! = sp := by xreg; exact hsp
  have g7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  have gk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    have hx : i ≠ 0 ∧ i ≠ 6 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have key : ∀ x : BitVec 32, x ≤ 65535#32 →
      ((BitVec.ofBool (x == 0) = 1#1 ∨ BitVec.ofBool x.msb ≠ 0#1) ↔ x = 0#32) := by
    intro x; bv_decide
  have hx : BitVec.ofNat 32 e.fi.fc.nlocals ≤ 65535#32 := by rw [BitVec.le_def]; simp; omega
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  split at hrip <;> rename_i hcnd
  · have h0 : e.fi.fc.nlocals = 0 := by
      have := congrArg BitVec.toNat ((key _ hx).1 hcnd); simp at this; omega
    rw [h0]
    xstep Hc with Hr (v := ra)
    all_goals try (rw [g4])
    all_goals try (exact hdat.load8 hfit)
    all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
    have hret : XRet Gr sp ra f := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4]
      · intro i hi
        have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
        rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), gk i hi]
    iapply Hk $$ %f %hret [HW] Hr
    isplitr
    · ipureintro; trivial
    rw [show (Jit.jexec (Jit.spillN 0 (min 0 4)) e.i s).snd = s from rfl]
    iexact HW
  · have h0 : e.fi.fc.nlocals ≠ 0 := by
      intro h0; apply hcnd; apply (key _ hx).2; rw [h0]
    ihave ⟨Hf, HW⟩ := xgW_push 3 (by omega) $$ HW
    ihave ⟨Hs1, Hf⟩ := slots_succ.1 $$ Hf
    ihave ⟨⟨%w1, P3⟩, Hf⟩ := slots_succ.1 $$ Hf
    ihave ⟨⟨%w2, P5⟩, Hf⟩ := slots_succ.1 $$ Hf
    rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 by rfl, show sp - 24 + 8 = sp - 16 by bv_omega,
      show sp - 16 + 8 = sp - 8 by bv_omega]
    -- push %rbp; mov %rdi,%rbp; push %rbx; xor %ebx,%ebx; sub $8,%rsp
    rw [ptsN_eq_bytes 8 (sp - 8) w2]
    xstep Hc with P5 writes (bytesOf 8 Gr[5]!)
    all_goals try (rw [g4])
    all_goals try (rw [gk 5 (by simp [calleeSaved])])
    all_goals try mside
    xstep Hc
    have y4 : (f .GPR)[4]! = sp - 8 := by xreg; rw [g4]
    have y3 : (f .GPR)[3]! = Gr[3]! := by xreg; exact gk 3 (by simp [calleeSaved])
    have y5 : (f .GPR)[5]! = e.j := by xreg; exact g7
    have yk : ∀ i ∈ calleeSaved, i ≠ 5 → (f .GPR)[i]! = Gr[i]! := by
      intro i hi a
      have hx : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi
    clear hgpr g4 g7 gk
    generalize hG2 : f .GPR = G2 at *
    rw [ptsN_eq_bytes 8 (sp - 16) w1]
    xstep Hc with P3 writes (bytesOf 8 Gr[3]!)
    all_goals try (rw [show G2[4]! - 8 = sp - 16 by rw [y4]; bv_omega])
    all_goals try (rw [y3])
    all_goals try mside
    xstep Hc
    xstep Hc
    have z4 : (f .GPR)[4]! = sp - 24 := by xreg; rw [y4]; bv_omega
    have z3 : (f .GPR)[3]! = BitVec.ofNat 64 0 := by xreg
    have z5 : (f .GPR)[5]! = e.j := by xreg; exact y5
    have zk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = Gr[i]! := by
      intro i hi a b
      have hx : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact yk i hi b
    ihave P3 := ptsN_of_bytes $$ P3
    ihave P5 := ptsN_of_bytes $$ P5
    have hc0 : 0 < min e.fi.fc.nlocals 4 := by omega
    obtain ⟨c, hcm⟩ : ∃ c, min e.fi.fc.nlocals 4 = 0 + (c + 1) := ⟨min e.fi.fc.nlocals 4 - 1, by omega⟩
    have hT := hcm
    rw [show 0 + (c + 1) = c + 1 by omega] at hT
    rw [hT]
    iapply (xsp_loop (Gr := Gr) hpm hn hal hn8 c 0 s f (by omega) rfl (by omega) hcfg hrip z4 z5 z3 zk) $$
      HP HW Hs1 P3 P5 Hr
    rw [← hT]
    iexact Hk

end SafeJIT.X86.Sep
