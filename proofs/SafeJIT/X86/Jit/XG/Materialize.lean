import SafeJIT.X86.Jit.XG.VsBase
import SafeJIT.X86.Jit.Intf.XGenLeaf

/-! `materialize` (`src/x86_64/jit.c`): proof of `materialize_spec`. The source register of the
store (`r8d`) is the pool register of `k` (`P_REG`, from the rodata table `0x419dd0`), a local
register (`P_LOCAL`, `arg ≤ 3`, table `0x419de0`), or `r10` after a frame load (`P_LOCAL`) or a
`load_const` (`P_CONST`/`P_MEM`); then the shared tail `0x40cedf` emits the store to the frame. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `materialize`, `0x40cec0`–`0x40cf8a`. -/
def xmtCode : List Byte :=
  [0x53, 0x89, 0xf3, 0x48, 0x83, 0xec, 0x10, 0x83, 0xfa, 0x01, 0x74, 0x64, 0x83, 0xfa, 0x02, 0x75,
   0x3f, 0x48, 0x83, 0xf9, 0x03, 0x7f, 0x79, 0x44, 0x8b, 0x04, 0x8d, 0xe0, 0x9d, 0x41, 0x00, 0x48,
   0x8b, 0x07, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0xb9, 0x89, 0x00, 0x00, 0x00, 0x31, 0xf6, 0xba,
   0x01, 0x00, 0x00, 0x00, 0x03, 0x58, 0x14, 0xc1, 0xe3, 0x03, 0x53, 0x6a, 0x03, 0xe8, 0x1e, 0xf4,
   0xff, 0xff, 0x48, 0x83, 0xc4, 0x20, 0x5b, 0xc3, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x89, 0xca, 0xbe, 0x0a, 0x00, 0x00, 0x00, 0x48, 0x89, 0x7c, 0x24, 0x08, 0xe8, 0xae, 0xfb,
   0xff, 0xff, 0x48, 0x8b, 0x7c, 0x24, 0x08, 0x41, 0xb8, 0x0a, 0x00, 0x00, 0x00, 0xeb, 0xb0, 0x90,
   0x89, 0xf2, 0xc1, 0xfa, 0x1f, 0xc1, 0xea, 0x1e, 0x8d, 0x04, 0x16, 0x83, 0xe0, 0x03, 0x29, 0xd0,
   0x48, 0x98, 0x44, 0x8b, 0x04, 0x85, 0xd0, 0x9d, 0x41, 0x00, 0xeb, 0x93, 0x0f, 0x1f, 0x40, 0x00,
   0x83, 0xfa, 0x02, 0x75, 0xbb, 0x8d, 0x14, 0xcd, 0x00, 0x00, 0x00, 0x00, 0x41, 0xb9, 0x01, 0x00,
   0x00, 0x00, 0x41, 0xb8, 0x0a, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x52, 0xb9, 0x8b, 0x00, 0x00, 0x00,
   0xba, 0x01, 0x00, 0x00, 0x00, 0x6a, 0x03, 0x48, 0x89, 0x7c, 0x24, 0x18, 0xe8, 0x9f, 0xf3, 0xff,
   0xff, 0x58, 0x5a, 0x48, 0x8b, 0x7c, 0x24, 0x08, 0xeb, 0x9d]

theorem xmt_m_reg (e : XGEnv) (k : Int) (a : BitVec 64) (s : Jit.JS) :
    Jit.jexec (Jit.materialize k 1 a) e.i s =
      Jit.jexec (Jit.emit 0 1 0x89 (Jit.preg k.toNat) true 3 ((e.fi.fc.nlocals + k) * 8)) e.i s := by
  simp only [Jit.materialize, Jit.P_REG, Jit.stackOff, Jit.STORE, Jit.R_SLOTS, Jit.RBX, if_true,
    Jit.jexec_bind, Jit.jexec_read, Jit.jexec_pure, e.hfc]

theorem xmt_m_loc (e : XGEnv) (k : Int) (a : BitVec 64) (s : Jit.JS) (ha : a.toNat < 4) :
    Jit.jexec (Jit.materialize k 2 a) e.i s =
      Jit.jexec (Jit.emit 0 1 0x89 (Jit.locReg a.toNat) true 3 ((e.fi.fc.nlocals + k) * 8)) e.i s := by
  simp only [Jit.materialize, Jit.P_REG, Jit.P_LOCAL, Jit.NLREG, Jit.stackOff, Jit.STORE, Jit.R_SLOTS,
    Jit.RBX, ha, Jit.jexec_bind, Jit.jexec_read, Jit.jexec_pure, e.hfc]
  simp [Jit.jexec_bind, e.hfc]

theorem xmt_m_frm (e : XGEnv) (k : Int) (a : BitVec 64) (s : Jit.JS) (ha : ¬ a.toNat < 4) :
    Jit.jexec (Jit.materialize k 2 a) e.i s =
      Jit.jexec (Jit.emit 0 1 0x89 10 true 3 ((e.fi.fc.nlocals + k) * 8)) e.i
        (Jit.jexec (Jit.emit 0 1 0x8b 10 true 3 ((a.toNat : Int) * 8)) e.i s).2 := by
  simp only [Jit.materialize, Jit.P_REG, Jit.P_LOCAL, Jit.NLREG, Jit.stackOff, Jit.STORE, Jit.LOAD,
    Jit.R_SLOTS, Jit.RBX, Jit.T1, Jit.R10, Jit.localOff, ha, Jit.jexec_bind, Jit.jexec_read, Jit.jexec_pure, e.hfc]
  simp [Jit.jexec_bind, e.hfc]

theorem xmt_m_cst (e : XGEnv) (k : Int) (kind : Nat) (a : BitVec 64) (s : Jit.JS) (h1 : kind ≠ 1) (h2 : kind ≠ 2) :
    Jit.jexec (Jit.materialize k kind a) e.i s =
      Jit.jexec (Jit.emit 0 1 0x89 10 true 3 ((e.fi.fc.nlocals + k) * 8)) e.i
        (Jit.jexec (Jit.loadConst 10 a) e.i s).2 := by
  simp only [Jit.materialize, Jit.P_REG, Jit.P_LOCAL, Jit.NLREG, Jit.stackOff, Jit.STORE,
    Jit.R_SLOTS, Jit.RBX, Jit.T1, Jit.R10, h1, h2, Jit.jexec_bind, Jit.jexec_read, Jit.jexec_pure, e.hfc]
  simp [Jit.jexec_bind, h1, h2, e.hfc]

theorem xmt_and3 (m : Nat) : BitVec.setWidth 64 (BitVec.ofNat 32 m &&& 3#32) <<< 2#2 + 4300240#64 =
    BitVec.ofNat 64 (0x419dd0 + 4 * (m % 4)) := by
  have h : BitVec.ofNat 32 m &&& 3#32 = BitVec.ofNat 32 (m % 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show 3 % 2 ^ 32 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [h]
  rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with h | h | h | h <;> rw [h] <;> decide

theorem xmt_msb (m : Nat) (h : m < 2 ^ 27) : (BitVec.ofNat 32 m).msb = false := by
  rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat]; omega

theorem xmt_ofInt (k : Int) (hk0 : 0 ≤ k) : BitVec.ofInt 32 k = BitVec.ofNat 32 k.toNat := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
  simp

theorem xmt_sar (x : BitVec 32) (h : x.msb = false) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (x.sshiftRight' 31#8)) = 0#32 := by bv_decide

theorem xmt_lea0 (y : BitVec 64) (z : BitVec 32) (hz : z = 0#32):
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (y + BitVec.setWidth 64 (z >>> (30#8 &&& 31#8))))) = BitVec.setWidth 32 y := by
  subst hz; bv_decide

theorem xmt_preg_addr (k : Int) (hk0 : 0 ≤ k) :
    BitVec.signExtend 64 (BitVec.ofInt 32 k &&& 3#32) <<< 2#2 + 4300240#64 =
      BitVec.ofNat 64 (0x419dd0 + 4 * (k.toNat % 4)) := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by rw [xmt_ofInt k hk0]; bv_decide), xmt_ofInt k hk0]
  exact xmt_and3 _

variable [G : EngineGS]

theorem xmtCode_code : textCode ⊢ codeAt 0x40cec0#64 xmtCode := textCode_code (by decide +kernel)

variable [SafeJIT.Holds emit_os_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- The shared tail `0x40cedf`: `STORE(j, R_SLOTS, stack_off(j, k), r8d)`, then the epilogue. -/
theorem xmt_tail {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n r : Nat} {k : Int} {s' : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {sp ra : Addr} {dq : DFrac} {pm : Perm} {a : Unit}
    (hn : 34 ≤ n) (hn8 : 8 * n ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hk0 : 0 ≤ k) (hk : k < 2 ^ 27)
    (hr : r < 16) (hl : s'.buf.length + 16 < 2 ^ 29)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40cedf#64) (h4 : (f .GPR)[4]! = sp - 24) (h7 : (f .GPR)[7]! = e.j)
    (h3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofInt 32 k) (h8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 r)
    (hcs : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true) :
    ⊢ gP e Φ -∗ xgW e (n - 3) (sp - 24) s' -∗ bytesQ (sp - 8) (.own 1) rwPerm (bytesOf 8 Gr[3]!) -∗
      (∃ w, ptsN (sp - 16) (.own 1) rwPerm 8 w) -∗ (∃ w, ptsN (sp - 24) (.own 1) rwPerm 8 w) -∗
      bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes a f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.emit 0 1 0x89 r true 3 ((e.fi.fc.nlocals + k) * 8)) e.i s').2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hnl := e.hnl
  generalize hG : f .GPR = G0 at *
  have g4 : G0[4]! = sp - 24 := h4
  iintro #HP HW P8 S16 S24 Hr Hk
  ihave #Hc := (gP_text.trans xmtCode_code) $$ HP
  ihave #Hnl := gP_nl $$ HP
  ihave #Hnb := (show ptsN (e.fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 e.fi.fc.nlocals) ⊢
      bytesQ (e.fp + 20#64) .discard rwPerm (bytesOf 4 (BitVec.ofNat 32 e.fi.fc.nlocals)) by
    rw [ptsN_eq_bytes]) $$ Hnl
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 3 - 2 = n - 6 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, -⟩ := slots_succ.1 $$ Hf
  ihave ⟨Hfn, HWc⟩ := xgW_fn $$ HW
  rw [show sp - 24 - BitVec.ofNat 64 (8 * 2) = sp - 40 by bv_omega, show sp - 40 - 8 = sp - 48 by bv_omega,
    show sp - 40 + 8 = sp - 32 by bv_omega]
  -- mov (%rdi),%rax
  rw [ptsN_eq_bytes 8 e.j e.fp]
  xstep Hc with Hfn (v := e.fp)
  all_goals try (rw [h7])
  all_goals try pside
  -- mov $1,%r9d; mov $0x89,%ecx; xor %esi,%esi; mov $1,%edx
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  -- add 0x14(%rax),%ebx
  have h0 : (f .GPR)[0]! = e.fp := by xreg
  have e3 : gpr32 f 3 = BitVec.ofInt 32 k := by unfold gpr32; xreg; exact h3
  xstep Hc with Hnb (v := BitVec.ofNat 32 e.fi.fc.nlocals)
  all_goals try (rw [h0])
  all_goals try pside
  rw [e3] at hgpr
  -- shl $3,%ebx
  have e3 : gpr32 f 3 = BitVec.ofInt 32 k + BitVec.ofNat 32 e.fi.fc.nlocals := by unfold gpr32; xreg; simp
  xstep Hc
  rw [e3, show (3#8 &&& 31#8) = 3#8 from rfl] at hgpr
  have hvd : (BitVec.setWidth 64 ((BitVec.ofInt 32 k + BitVec.ofNat 32 e.fi.fc.nlocals) <<< 3#8)).setWidth 32 =
      BitVec.ofInt 32 ((e.fi.fc.nlocals + k) * 8) := by
    rw [show ∀ x : BitVec 32, x <<< 3#8 = x <<< 3 from fun _ => rfl, xg_stackOff_bv]; simp
  generalize hvv : BitVec.setWidth 64 ((BitVec.ofInt 32 k + BitVec.ofNat 32 e.fi.fc.nlocals) <<< 3#8) = vd at *
  have h3v : (f .GPR)[3]! = vd := by xreg
  -- push %rbx; push $3; call emit
  rw [ptsN_eq_bytes 8 (sp - 32) w2]
  xstep Hc with P2 writes (bytesOf 8 vd)
  all_goals try (rw [h3v])
  all_goals try (rw [show (f .GPR)[4]! - 8 = sp - 32 by rw [h4]; bv_omega])
  all_goals try (rw [show G0[4]! - 8 = sp - 32 by rw [h4]; bv_omega])
  all_goals try mside
  have h4b : (f .GPR)[4]! = sp - 32 := by xreg; rw [h4]; bv_omega
  rw [ptsN_eq_bytes 8 (sp - 40) w1]
  xstep Hc with P1 writes (bytesOf 8 (3 : BitVec 64))
  all_goals try (rw [show G0[4]! - 8 - 8 = sp - 40 from by rw [g4]; bv_omega])
  all_goals try mside
  have h4c : (f .GPR)[4]! = sp - 40 := by xreg; rw [g4]; bv_omega
  rw [ptsN_eq_bytes 8 (sp - 48) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40cf02#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [show G0[4]! - 8 - 8 - 8 = sp - 48 from by rw [g4]; bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; rw [g4]; bv_omega
  have hfk : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3
    have hx : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 9 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hcs i hi h3
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h7⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (s := s') (va := 3) (vd := vd)
    (pfx := 0) (w := 1) (opc := 0x89) (reg := r) (rm := 3) (mem := true)
    (disp := (e.fi.fc.nlocals + k) * 8) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; exact h8) (by xreg; rfl)
    (by decide) hvd (by decide) (by decide) (by decide) hr (by decide) (by omega) (by omega)
    (by omega))
  ihave HM := M
  ihave HW := HWc $$ Hfn
  rw [show sp - 48 = sp - 40 - 8 by bv_omega]
  iapply (xgspecR_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW [P1 P2] P0
  · unfold emitArgs
    rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
    ihave P1 := ptsN_of_bytes $$ P1
    ihave P2 := ptsN_of_bytes $$ P2
    iframe P1 P2
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨P1, P2⟩ HW
  rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
  have gk : ∀ i ∈ calleeSaved, i ≠ 3 → (f2 .GPR)[i]! = Gr[i]! := fun i hi h3 => by
    rw [hk2 i hi, hfk i hi h3]
  clear hgpr hcfg hrip M hce hfk hk2
  subst hra1
  generalize hs1 : (Jit.jexec (Jit.emit 0 1 0x89 r true 3 ((e.fi.fc.nlocals + k) * 8)) e.i s').2 = s1 at *
  replace h42 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; bv_omega
  generalize hG2 : f2 .GPR = G2 at *
  -- add $0x20,%rsp; pop %rbx; ret
  xstep Hc
  have q4 : (f2 .GPR)[4]! = sp - 8 := by xreg; rw [h42]; bv_omega
  have qk : ∀ i ∈ calleeSaved, i ≠ 3 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3
    have hx : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi h3
  clear hgpr
  generalize hG3 : f2 .GPR = G3 at *
  xstep Hc with P8 (v := Gr[3]!)
  all_goals try (rw [q4])
  all_goals try mside
  have q4' : (f2 .GPR)[4]! = sp := by xreg; rw [q4]; bv_omega
  have qk' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    by_cases h3 : i = 3
    · subst h3; xreg
    have hx : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact qk i hi h3
  clear hgpr
  generalize hG4 : f2 .GPR = G4 at *
  xstep Hc with Hr (v := ra)
  all_goals try (rw [q4'])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f2 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, q4']
    · intro i hi
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), qk' i hi]
  ihave P8 := ptsN_of_bytes $$ P8
  iapply Hk $$ %f2 %hret [HW S16 S24 P1 P2 P8] Hr
  isplitr
  · ipureintro; trivial
  ihave HW := (xgW_pop (e := e) (n := n - 3) (s := s1) (sp := sp - 24) 2 (by omega) (by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega)) $$ [P1 P2 HW]
  · rw [show sp - 24 - BitVec.ofNat 64 (8 * 2) = sp - 40 from by bv_omega, show n - 3 - 2 = n - 6 + 1 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [P1]
    · iexists _; iexact P1
    rw [show sp - 40 + 8 = sp - 32 by bv_omega]
    iapply slots_succ.2
    isplitl [P2]
    · iexists _; iexact P2
    iapply slots_zero
  iapply (xgW_pop (e := e) 3 (by omega) (by omega))
  rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 from rfl]
  iframe HW
  iapply slots_succ.2
  isplitl [S24]
  · iexact S24
  rw [show sp - 24 + 8 = sp - 16 by bv_omega]
  iapply slots_succ.2
  isplitl [S16]
  · iexact S16
  rw [show sp - 16 + 8 = sp - 8 by bv_omega]
  iapply slots_succ.2
  isplitl [P8]
  · iexists _; iexact P8
  iapply slots_zero

theorem xmt_lea (x : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (x <<< 3#2 + 0#64))).setWidth 32 =
      BitVec.ofInt 32 ((x.toNat : Int) * 8) := by
  rw [show ((x.toNat : Int) * 8) = ((x.toNat * 8 : Nat) : Int) by push_cast; rfl, BitVec.ofInt_natCast,
    BitVec.shiftLeft_eq']
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, show (3#2).toNat = 3 from rfl]
  omega

theorem xmt_lc_len (a : BitVec 64) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.loadConst 10 a) i s).2.buf.length ≤ s.buf.length + 10 := by
  simp only [Jit.loadConst, Jit.jexec_LI, List.length_append]
  have := xg_liB_len 10 (Jit.constVal a).toInt; omega

variable [SafeJIT.Holds load_const_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `0x40cf10`: `load_const(j, T1, arg)`, then the shared tail with `r8d = T1`. -/
theorem xmt_cst {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {k : Int} {a : BitVec 64} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {sp ra : Addr} {dq : DFrac} {pm : Perm}
    (hn : 44 ≤ n) (hn8 : 8 * n ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hk0 : 0 ≤ k) (hk : k < 2 ^ 27)
    (hl : s.buf.length + 128 < 2 ^ 29)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40cf10#64) (h4 : (f .GPR)[4]! = sp - 24) (h7 : (f .GPR)[7]! = e.j)
    (h1 : (f .GPR)[1]! = a) (h3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofInt 32 k)
    (hcs : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true) :
    ⊢ gP e Φ -∗ xgW e (n - 3) (sp - 24) s -∗ bytesQ (sp - 8) (.own 1) rwPerm (bytesOf 8 Gr[3]!) -∗
      (∃ w, ptsN (sp - 16) (.own 1) rwPerm 8 w) -∗ (∃ w, ptsN (sp - 24) (.own 1) rwPerm 8 w) -∗
      bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.emit 0 1 0x89 10 true 3 ((e.fi.fc.nlocals + k) * 8)) e.i
          (Jit.jexec (Jit.loadConst 10 a) e.i s).2).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HP HW P8 ⟨%w16, S16⟩ S24 Hr Hk
  ihave #Hc := (gP_text.trans xmtCode_code) $$ HP
  -- mov %rcx,%rdx; mov $0xa,%esi; mov %rdi,0x8(%rsp)
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 16) w16]
  xstep Hc with S16 writes (bytesOf 8 e.j)
  all_goals try (rw [show G0[4]! + 8#64 = sp - 16 from by rw [h4]; bv_omega])
  all_goals try (rw [h7])
  all_goals try mside
  -- call load_const
  rw [show n - 3 = n - 4 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 24 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40cf22#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [show G0[4]! - 8 = sp - 24 - 8 from by rw [h4]])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 24 - 8 := by xreg; rw [h4]
  have hce : XGC e f &load_const#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h7⟩
  have M := load_const_spec (e := e) (Φ := Φ) (E := E) (n := n - 4) (s := s) (rd := 10) (v := a) hce
    (by omega) (by xreg; rfl) (by xreg; exact h1) (by decide) (by omega)
  ihave HM := M
  have hfk : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3
    have hx : i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hcs i hi h3
  have hf3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; exact h3
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have r3 : (f2 .GPR)[3]!.setWidth 32 = BitVec.ofInt 32 k := by rw [hk2 3 (by decide)]; exact hf3
  have rk : ∀ i ∈ calleeSaved, i ≠ 3 → (f2 .GPR)[i]! = Gr[i]! := fun i hi h3 => by
    rw [hk2 i hi, hfk i hi h3]
  clear hgpr hcfg hrip M hce hfk hk2 hf3
  subst hra1
  rw [show n - 4 + 1 = n - 3 by omega]
  have hb1 := xmt_lc_len a e.i s
  generalize hs1 : (Jit.jexec (Jit.loadConst 10 a) e.i s).snd = s1 at *
  replace h42 : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; bv_omega
  generalize hG2 : f2 .GPR = G2 at *
  -- mov 0x8(%rsp),%rdi; mov $0xa,%r8d; jmp
  xstep Hc with S16 (v := e.j)
  all_goals try (rw [show G2[4]! + 8#64 = sp - 16 from by rw [h42]; bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  have t4 : (f2 .GPR)[4]! = sp - 24 := by xreg; exact h42
  have t7 : (f2 .GPR)[7]! = e.j := by xreg
  have t3 : (f2 .GPR)[3]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; exact r3
  have t8 : (f2 .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 10 := by xreg; rfl
  have tk : ∀ i ∈ calleeSaved, i ≠ 3 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3
    have hx : i ≠ 7 ∧ i ≠ 8 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact rk i hi h3
  ihave S16 := ptsN_of_bytes $$ S16
  iapply (xmt_tail (Gr := Gr) (n := n) (r := 10) (s' := s1) (a := ()) (by omega) hn8 hal hk0 hk (by decide)
    (by omega) hcfg hrip t4 t7 t3 t8 tk hpm) $$ HP HW P8 [S16] S24 Hr Hk
  · iexists _; iexact S16

set_option maxHeartbeats 16000000 in
/-- `0x40cf50` (`P_LOCAL` in the frame): `LOAD(j, T1, R_SLOTS, local_off(arg))`, then the tail. -/
theorem xmt_frm {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {k : Int} {a : BitVec 64} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {sp ra : Addr} {dq : DFrac} {pm : Perm}
    (hn : 44 ≤ n) (hn8 : 8 * n ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hk0 : 0 ≤ k) (hk : k < 2 ^ 27)
    (ha : a.toNat < 65536) (hl : s.buf.length + 128 < 2 ^ 29)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40cf50#64) (h4 : (f .GPR)[4]! = sp - 24) (h7 : (f .GPR)[7]! = e.j)
    (h1 : (f .GPR)[1]! = a) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 2)
    (h3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofInt 32 k)
    (hcs : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true) :
    ⊢ gP e Φ -∗ xgW e (n - 3) (sp - 24) s -∗ bytesQ (sp - 8) (.own 1) rwPerm (bytesOf 8 Gr[3]!) -∗
      (∃ w, ptsN (sp - 16) (.own 1) rwPerm 8 w) -∗ (∃ w, ptsN (sp - 24) (.own 1) rwPerm 8 w) -∗
      bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.emit 0 1 0x89 10 true 3 ((e.fi.fc.nlocals + k) * 8)) e.i
          (Jit.jexec (Jit.emit 0 1 0x8b 10 true 3 ((a.toNat : Int) * 8)) e.i s).2).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HP HW P8 ⟨%w16, S16⟩ S24 Hr Hk
  ihave #Hc := (gP_text.trans xmtCode_code) $$ HP
  -- cmp $2,%edx; jne (not taken)
  have e2 : gpr32 f 2 = BitVec.ofNat 32 2 := by unfold gpr32; rw [hG]; exact h2
  xstep Hc
  rw [e2] at hzf
  xstep Hc
  split at hrip <;> rename_i hz
  all_goals try (exfalso; revert hz; decide)
  -- lea 0(,%rcx,8),%edx
  xstep Hc
  have hvd : (BitVec.setWidth 64 (BitVec.setWidth 32 (G0[1]! <<< 3#2 + 0#64))).setWidth 32 =
      BitVec.ofInt 32 ((a.toNat : Int) * 8) := by rw [h1]; exact xmt_lea a
  generalize hvv : BitVec.setWidth 64 (BitVec.setWidth 32 (G0[1]! <<< 3#2 + 0#64)) = vd at *
  have h2v : (f .GPR)[2]! = vd := by xreg
  -- mov $1,%r9d; mov $0xa,%r8d; xor %esi,%esi
  xstep Hc
  xstep Hc
  xstep Hc
  -- push %rdx; mov $0x8b,%ecx; mov $1,%edx; push $3; mov %rdi,0x18(%rsp); call emit
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 3 - 2 = n - 6 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 24 - BitVec.ofNat 64 (8 * 2) = sp - 40 by bv_omega, show sp - 40 - 8 = sp - 48 by bv_omega,
    show sp - 40 + 8 = sp - 32 by bv_omega]
  have k2 : (f .GPR)[2]! = vd := by xreg
  rw [ptsN_eq_bytes 8 (sp - 32) w2]
  xstep Hc with P2 writes (bytesOf 8 vd)
  all_goals try (rw [k2])
  all_goals try (rw [show G0[4]! - 8 = sp - 32 from by rw [h4]; bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 40) w1]
  xstep Hc with P1 writes (bytesOf 8 (3 : BitVec 64))
  all_goals try (rw [show G0[4]! - 8 - 8 = sp - 40 from by rw [h4]; bv_omega])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 16) w16]
  xstep Hc with S16 writes (bytesOf 8 e.j)
  all_goals try (rw [show G0[4]! - 8 - 8 + 24#64 = sp - 16 from by rw [h4]; bv_omega])
  all_goals try (rw [h7])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 48) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40cf81#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [show G0[4]! - 8 - 8 - 8 = sp - 48 from by rw [h4]; bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h4]; bv_omega
  have hfk : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3
    have hx : i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 8 ∧ i ≠ 9 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hcs i hi h3
  have hf3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; exact h3
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h7⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (s := s) (va := 3) (vd := vd)
    (pfx := 0) (w := 1) (opc := 0x8b) (reg := 10) (rm := 3) (mem := true)
    (disp := (a.toNat : Int) * 8) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
    (by omega))
  ihave HM := M
  ihave S16 := ptsN_of_bytes $$ S16
  rw [show sp - 48 = sp - 40 - 8 by bv_omega]
  iapply (xgspecR_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW [P1 P2] P0
  · unfold emitArgs
    rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
    ihave P1 := ptsN_of_bytes $$ P1
    ihave P2 := ptsN_of_bytes $$ P2
    iframe P1 P2
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨P1, P2⟩ HW
  rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
  have r3 : (f2 .GPR)[3]!.setWidth 32 = BitVec.ofInt 32 k := by rw [hk2 3 (by decide)]; exact hf3
  have rk : ∀ i ∈ calleeSaved, i ≠ 3 → (f2 .GPR)[i]! = Gr[i]! := fun i hi h3 => by
    rw [hk2 i hi, hfk i hi h3]
  clear hgpr hcfg hrip M hce hfk hk2 hf3
  subst hra1
  have hb1 := xg_emit_len 0 1 0x8b 10 true 3 ((a.toNat : Int) * 8) e.i s
  generalize hs1 : (Jit.jexec (Jit.emit 0 1 0x8b 10 true 3 ((a.toNat : Int) * 8)) e.i s).snd = s1 at *
  replace h42 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; bv_omega
  generalize hG2 : f2 .GPR = G2 at *
  -- pop %rax; pop %rdx; mov 0x8(%rsp),%rdi; jmp; mov $0xa,%r8d; jmp
  rw [ptsN_eq_bytes 8 (sp - 40) 3, ptsN_eq_bytes 8 (sp - 32) vd]
  xstep Hc with P1 (v := 3)
  all_goals try (rw [h42])
  all_goals try mside
  have q4 : (f2 .GPR)[4]! = sp - 32 := by xreg; rw [h42]; bv_omega
  have qk : ∀ i ∈ calleeSaved, i ≠ 3 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3
    have hx : i ≠ 0 ∧ i ≠ 4 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact rk i hi h3
  have q3 : (f2 .GPR)[3]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; exact r3
  clear hgpr
  generalize hG3 : f2 .GPR = G3 at *
  xstep Hc with P2 (v := vd)
  all_goals try (rw [q4])
  all_goals try mside
  have q4' : (f2 .GPR)[4]! = sp - 24 := by xreg; rw [q4]; bv_omega
  have qk' : ∀ i ∈ calleeSaved, i ≠ 3 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3
    have hx : i ≠ 2 ∧ i ≠ 4 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact qk i hi h3
  have q3' : (f2 .GPR)[3]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; exact q3
  clear hgpr
  generalize hG4 : f2 .GPR = G4 at *
  rw [ptsN_eq_bytes 8 (sp - 16) e.j]
  xstep Hc with S16 (v := e.j)
  all_goals try (rw [show G4[4]! + 8#64 = sp - 16 from by rw [q4']; bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  have t4 : (f2 .GPR)[4]! = sp - 24 := by xreg; exact q4'
  have t7 : (f2 .GPR)[7]! = e.j := by xreg
  have t3 : (f2 .GPR)[3]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; exact q3'
  have t8 : (f2 .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 10 := by xreg; rfl
  have tk : ∀ i ∈ calleeSaved, i ≠ 3 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3
    have hx : i ≠ 7 ∧ i ≠ 8 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact qk' i hi h3
  ihave P1 := ptsN_of_bytes $$ P1
  ihave P2 := ptsN_of_bytes $$ P2
  ihave HW := (xgW_pop (e := e) (n := n - 3) (s := s1) (sp := sp - 24) 2 (by omega) (by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega)) $$ [P1 P2 HW]
  · rw [show sp - 24 - BitVec.ofNat 64 (8 * 2) = sp - 40 from by bv_omega, show n - 3 - 2 = n - 6 + 1 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [P1]
    · iexists _; iexact P1
    rw [show sp - 40 + 8 = sp - 32 by bv_omega]
    iapply slots_succ.2
    isplitl [P2]
    · iexists _; iexact P2
    iapply slots_zero
  ihave S16 := ptsN_of_bytes $$ S16
  iapply (xmt_tail (Gr := Gr) (n := n) (r := 10) (s' := s1) (a := ()) (by omega) hn8 hal hk0 hk (by decide)
    (by omega) hcfg hrip t4 t7 t3 t8 tk hpm) $$ HP HW P8 [S16] S24 Hr Hk
  · iexists _; iexact S16


set_option maxHeartbeats 16000000 in
spec_holds materialize_spec := by
  unfold XGSpec XGSpecR
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40cec0#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal ⊢
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xmtCode_code) $$ HP
  ihave #HC := gP_ctx $$ HP
  ihave %hpr := rtCtx_pm $$ HC
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  ihave ⟨Hf, HW⟩ := xgW_push 3 (by omega) $$ HW
  rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 by rfl]
  ihave ⟨S24, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨S16, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w8, P8⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 24 + 8 = sp - 16 by bv_omega, show sp - 16 + 8 = sp - 8 by bv_omega]
  -- push %rbx; mov %esi,%ebx; sub $0x10,%rsp; cmp $1,%edx; je
  rw [ptsN_eq_bytes 8 (sp - 8) w8]
  xstep Hc with P8 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hsp])
  all_goals try mside
  have e6 : gpr32 f 6 = BitVec.ofInt 32 k := by unfold gpr32; xreg; exact h6
  xstep Hc
  xstep Hc
  have e2 : gpr32 f 2 = BitVec.ofNat 32 kind := by unfold gpr32; xreg; exact h2
  xstep Hc
  rw [e2] at hzf
  xstep Hc
  have g4 : (f .GPR)[4]! = sp - 24 := by xreg; rw [hsp]; bv_omega
  have g7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  have g3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; rw [e6]; simp
  have g1 : (f .GPR)[1]! = a := by xreg; exact h1
  have g6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; exact h6
  have g2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 kind := by xreg; exact h2
  have gk : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3
    have hx : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  split at hrip <;> rename_i hz1
  · have hk1 : kind = 1 := by
      rcases (by omega : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3) with rfl | rfl | rfl | rfl <;>
        first | rfl | (exfalso; revert hz1; decide)
    subst hk1
    rw [xmt_m_reg e k a s]
    have y6 : gpr32 f 6 = BitVec.ofInt 32 k := by unfold gpr32; rw [hG1]; exact g6
    have hmsb : (BitVec.ofInt 32 k).msb = false := by rw [xmt_ofInt k hk0]; exact xmt_msb _ (by omega)
    xstep Hc
    rw [y6] at hgpr
    have z1 : gpr32 f 2 = BitVec.ofInt 32 k := by unfold gpr32; xreg; simp
    xstep Hc
    rw [z1] at hgpr
    have z2 : gpr32 f 2 = 0#32 := by unfold gpr32; xreg; exact xmt_sar _ hmsb
    xstep Hc
    rw [z2] at hgpr
    have z3 : gpr32 f 2 = 0#32 := by unfold gpr32; xreg; decide
    xstep Hc
    have z4 : gpr32 f 0 = BitVec.ofInt 32 k := by
      unfold gpr32; xreg
      first | rw [xmt_lea0 _ _ rfl] | rw [xmt_lea0 _ _ z2] | rw [xmt_lea0 _ _ z3]
      exact g6
    have w4 : gpr32 f 2 = 0#32 := by unfold gpr32; xreg; decide
    xstep Hc
    have z5 : gpr32 f 0 = BitVec.ofInt 32 k &&& 3#32 := by unfold gpr32; xreg; rw [z4]; simp
    have w5 : gpr32 f 2 = 0#32 := by unfold gpr32; xreg; decide
    xstep Hc
    have z6 : gpr32 f 0 = BitVec.ofInt 32 k &&& 3#32 := by unfold gpr32; xreg; rw [z5, w5]; simp
    xstep Hc
    have r0 : (f .GPR)[0]! = BitVec.signExtend 64 (BitVec.ofInt 32 k &&& 3#32) := by xreg; rw [z6]
    have p4 : (f .GPR)[4]! = sp - 24 := by xreg; exact g4
    have p7 : (f .GPR)[7]! = e.j := by xreg; exact g7
    have p3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; exact g3
    have pk : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]! := by
      intro i hi h3
      have hx : i ≠ 0 ∧ i ≠ 2 := by simp [calleeSaved] at hi; omega
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi h3
    clear hgpr
    generalize hG2 : f .GPR = G2 at *
    have hk4 : k.toNat % 4 < 4 := Nat.mod_lt _ (by decide)
    ihave #Hj := vscore_pool_ro (pm := e.pm) hk4 $$ HC
    xstep Hc with Hj (v := BitVec.ofNat 32 (Jit.pool.getD (k.toNat % 4) 0))
    all_goals try (rw [r0])
    all_goals try (rw [xmt_preg_addr k hk0])
    all_goals try (simpa using (huser 0 (by simp [bytesOf])).canonical)
    all_goals try (rw [BitVec.add_zero]; exact hdat.load4 hfit)
    all_goals try (simpa using hdat.readable hfit hpr (n := 4) (off := 0) (by simp [bytesOf]))
    all_goals try (exact hdat.load4 hfit)
    all_goals try (simpa using hdat.load4 hfit)
    xstep Hc
    have t4 : (f .GPR)[4]! = sp - 24 := by xreg; exact p4
    have t7 : (f .GPR)[7]! = e.j := by xreg; exact p7
    have t3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; exact p3
    have t8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 (Jit.preg k.toNat) := by
      xreg; simp [Jit.preg, Jit.NPOOL]
    have tk : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]! := by
      intro i hi h3
      have hx : i ≠ 8 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact pk i hi h3
    iapply (xmt_tail (Gr := Gr) (n := n) (r := Jit.preg k.toNat) (s' := s) (a := ()) (by omega) hn8 hal
      hk0 hk (vscore_preg_lt _) (by omega) hcfg hrip t4 t7 t3 t8 tk hpm) $$ HP HW P8 S16 S24 Hr Hk
  · have hk1 : kind ≠ 1 := by rintro rfl; exact hz1 (by decide)
    have y2 : gpr32 f 2 = BitVec.ofNat 32 kind := by unfold gpr32; rw [hG1]; exact g2
    xstep Hc
    rw [y2] at hzf
    xstep Hc
    split at hrip <;> rename_i hz2
    · have hk2 : kind ≠ 2 := by rintro rfl; revert hz2; decide
      rw [xmt_m_cst e k kind a s hk1 hk2]
      iapply (xmt_cst (Gr := Gr) hn hn8 hal hk0 hk hl hcfg hrip (by rw [hgpr]; exact g4)
        (by rw [hgpr]; exact g7) (by rw [hgpr]; exact g1) (by rw [hgpr]; exact g3) (by rw [hgpr]; exact gk) hpm)
        $$ HP HW P8 S16 S24 Hr Hk
    · have hk2 : kind = 2 := by
        rcases (by omega : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3) with rfl | rfl | rfl | rfl <;>
          first | rfl | (exfalso; revert hz2; decide) | exact absurd rfl hk1
      subst hk2
      have han : a.toNat < 65536 := by have := ha rfl; have := e.hnl; omega
      xstep Hc
      try rw [g1] at hzf
      try rw [g1] at hsf
      try rw [g1] at hof
      xstep Hc
      have key : ∀ x : BitVec 64, x < 65536#64 → ((BitVec.ofBool (x - 3#64 == 0) = 0#1 ∧
          BitVec.ofBool (x - 3#64).msb = BitVec.ofBool (x.ssubOverflow 3#64)) ↔ 3#64 < x) := by
        intro x; bv_decide
      have hkey := key a (by rw [BitVec.lt_def]; simp; omega)
      rw [BitVec.lt_def, show (3#64).toNat = 3 from rfl] at hkey
      split at hrip <;> rename_i hz3
      · try simp only [g1] at hz3
        have ha4 : ¬ a.toNat < 4 := by have := hkey.1 hz3; omega
        rw [xmt_m_frm e k a s ha4]
        iapply (xmt_frm (Gr := Gr) hn hn8 hal hk0 hk han hl hcfg hrip (by rw [hgpr]; exact g4)
          (by rw [hgpr]; exact g7) (by rw [hgpr]; exact g1) (by rw [hgpr]; exact g2) (by rw [hgpr]; exact g3)
          (by rw [hgpr]; exact gk) hpm) $$ HP HW P8 S16 S24 Hr Hk
      · try simp only [g1] at hz3
        have ha4 : a.toNat < 4 := by have : ¬ 3 < a.toNat := fun h => hz3 (hkey.2 h); omega
        rw [xmt_m_loc e k a s ha4]
        have hadr : a <<< 2#2 + 4300256#64 = BitVec.ofNat 64 (0x419de0 + 4 * a.toNat) := by
          have hx : a = BitVec.ofNat 64 a.toNat := by simp
          generalize a.toNat = m at hx ha4 ⊢
          subst hx
          rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;> decide
        ihave #Hj := vscore_loc_ro (pm := e.pm) ha4 $$ HC
        xstep Hc with Hj (v := BitVec.ofNat 32 (Jit.locReg a.toNat))
        all_goals try (rw [g1])
        all_goals try (rw [hadr])
        all_goals try (simpa using (huser 0 (by simp [bytesOf])).canonical)
        all_goals try (rw [BitVec.add_zero]; exact hdat.load4 hfit)
        all_goals try (simpa using hdat.readable hfit hpr (n := 4) (off := 0) (by simp [bytesOf]))
        all_goals try (exact hdat.load4 hfit)
        all_goals try (simpa using hdat.load4 hfit)
        have t4 : (f .GPR)[4]! = sp - 24 := by xreg; exact g4
        have t7 : (f .GPR)[7]! = e.j := by xreg; exact g7
        have t3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; exact g3
        have t8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 (Jit.locReg a.toNat) := by xreg; simp
        have tk : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]! := by
          intro i hi h3
          have hx : i ≠ 8 := by rintro rfl; simp [calleeSaved] at hi
          rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi h3
        iapply (xmt_tail (Gr := Gr) (n := n) (r := Jit.locReg a.toNat) (s' := s) (a := ()) (by omega) hn8 hal
          hk0 hk (vscore_locReg_lt _) (by omega) hcfg hrip t4 t7 t3 t8 tk hpm) $$ HP HW P8 S16 S24 Hr Hk

end SafeJIT.X86.Sep
