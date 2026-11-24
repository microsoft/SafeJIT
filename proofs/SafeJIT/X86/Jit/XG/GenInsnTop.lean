import SafeJIT.X86.Jit.XG.GenInsnMain
import SafeJIT.X86.BridgeJmpIndRex

/-! `gen_insn` (`src/x86_64/jit.c`): `gen_insn_spec` (the prologue, the feedback check, and the
dispatch: object operations, deopt, jump table). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The feedback bytes (`fn->feedback`) out of `xgW`. -/
theorem xgins_W_fb {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ bytesQ e.fi.fbP (.own 1) rwPerm e.i.fb ∗ (bytesQ e.fi.fbP (.own 1) rwPerm e.i.fb -∗ xgW e n sp s) := by
  unfold xgW xgR
  iintro ⟨%hk, Hs, Hos, HS, Hfn, HL, Hfb, HV, %ht⟩
  iframe Hfb
  iintro Hfb
  iframe Hs Hos HS Hfn HL Hfb HV
  isplitr <;> ipureintro <;> assumption

theorem xgins_and63 (g : BitVec 64) (op : Nat) (h : g.setWidth 32 = BitVec.ofNat 32 op) (hop : op < 64) :
    g &&& 63#64 = BitVec.ofNat 64 op := by
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h'
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (63 : Nat) % 2 ^ 64 = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  have : g.toNat % 2 ^ 6 = g.toNat % 2 ^ 32 % 2 ^ 6 := (Nat.mod_mod_of_dvd _ (by decide)).symm
  omega

theorem xgins_bt (g : BitVec 64) (op : Nat) (h : g.setWidth 32 = BitVec.ofNat 32 op) (hop : op < 42) :
    BitVec.setWidth 1 (3908420239104#64 >>> (g &&& 63#64)) = BitVec.ofBool (Jit.collectsFeedback op) := by
  rw [xgins_and63 g op h (by omega)]
  have : ∀ op < 42, BitVec.setWidth 1 (3908420239104#64 >>> BitVec.ofNat 64 op) =
      BitVec.ofBool (Jit.collectsFeedback op) := by decide
  exact this op hop

theorem xgins_jt_addr {k : Nat} (hk : k < 42) :
    BitVec.ofNat 64 k <<< 3#2 + 4299440#64 = BitVec.ofNat 64 (0x419ab0 + 8 * k) := by
  rw [BitVec.shiftLeft_eq']
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  have : 2 ^ (3 % 2 ^ 2) = 8 := rfl
  rw [this]; omega

theorem xgins_zx (op : Nat) (h : op < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 op) = BitVec.ofNat 64 op := by
  apply BitVec.eq_of_toNat_eq; simp; omega

/-- The feedback byte at `pc`, out of `xgW`. -/
theorem xgins_W_fbr {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} {pc : Nat} (h : pc < e.fi.fc.len) :
    xgW e n sp s ⊢ bytesQ (e.fi.fbP + BitVec.ofNat 64 pc) (.own 1) rwPerm (bytesOf 1 (e.i.fb.getD pc 0)) ∗
      (bytesQ (e.fi.fbP + BitVec.ofNat 64 pc) (.own 1) rwPerm (bytesOf 1 (e.i.fb.getD pc 0)) -∗ xgW e n sp s) := by
  iintro HW
  ihave ⟨Hfb, Hw⟩ := xgins_W_fb $$ HW
  ihave ⟨Hb, Hbw⟩ := bytesQ_read _ pc _ (by rw [e.hfbl]; exact h) $$ Hfb
  ihave Hb := cell_ptsN1 $$ Hb
  rw [← ptsN_eq_bytes]
  iframe Hb
  iintro Hb
  ihave Hb := ptsN1_cell $$ Hb
  iapply Hw
  iapply Hbw
  iexact Hb

theorem xgins_mkfr {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq : DFrac} {pm : Perm}
    {Gr : Vector (BitVec 64) 16} {Q : Regs → IP} :
    slots (sp - 56) 2 ∗ bytesAt (sp - 8 - 8 - 8 - 8 - 8) rwPerm (bytesOf 8 Gr[3]!) ∗
      bytesAt (sp - 8 - 8 - 8 - 8) rwPerm (bytesOf 8 Gr[5]!) ∗ bytesAt (sp - 8 - 8 - 8) rwPerm (bytesOf 8 Gr[12]!) ∗
      bytesAt (sp - 8 - 8) rwPerm (bytesOf 8 Gr[13]!) ∗ bytesAt (sp - 8) rwPerm (bytesOf 8 Gr[14]!) ∗
      bytesQ sp dq pm (qword ra) ∗ retK E Φ sp ra dq pm Gr Q ⊢ xginsFr E Φ sp ra dq pm Gr Q := by
  unfold xginsFr
  rw [show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega, show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega,
    show sp - 8 - 8 - 8 = sp - 24 by bv_omega, show sp - 8 - 8 = sp - 16 by bv_omega]
  iintro ⟨Hs, P1, P2, P3, P4, P5, Hr, Hk⟩
  ihave P1 := ptsN_of_bytes $$ P1
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P4 := ptsN_of_bytes $$ P4
  ihave P5 := ptsN_of_bytes $$ P5
  iframe Hs P1 P2 P3 P4 P5 Hr Hk

variable [SafeJIT.Holds gen_obj_op_spec.Stmt] [SafeJIT.Holds deopt_if_spec.Stmt]
  [SafeJIT.Holds gen_binop_spec.Stmt] [SafeJIT.Holds gen_cond_jump_spec.Stmt]
  [SafeJIT.Holds gen_unop_spec.Stmt] [SafeJIT.Holds gen_get_length_spec.Stmt]
  [SafeJIT.Holds gen_set_local_spec.Stmt] [SafeJIT.Holds gen_dup2_spec.Stmt]
  [SafeJIT.Holds gen_get_local_spec.Stmt] [SafeJIT.Holds gen_get_elem_spec.Stmt]
  [SafeJIT.Holds gen_set_elem_spec.Stmt] [SafeJIT.Holds gen_get_global_spec.Stmt]
  [SafeJIT.Holds gen_set_global_spec.Stmt] [SafeJIT.Holds jump_to_pc_if_spec.Stmt]
  [SafeJIT.Holds gen_return_spec.Stmt] [SafeJIT.Holds gen_new_array_spec.Stmt]
  [SafeJIT.Holds gen_call_spec.Stmt] [SafeJIT.Holds gen_const_spec.Stmt]
  [SafeJIT.Holds gen_dup_spec.Stmt]

set_option maxHeartbeats 32000000 in
/-- From `0x411144` (after the feedback check) to the jump table. -/
theorem xgins_tail {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {R : Nat × Jit.JS}
    {pc op k : Nat}
    (hn : 64 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x411144#64)
    (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (h15 : (f .GPR)[15]! = Gr[15]!)
    (hpm : pm.r = true)
    (h0 : (f .GPR)[0]! = e.fp) (h1 : (f .GPR)[1]! = BitVec.ofNat 64 pc)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 op)
    (h3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 pc)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 (opArgBytes op))
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 (k : Int)) (h7 : (f .GPR)[7]! = e.j)
    (h9 : (f .GPR)[9]! = e.fi.codeP)
    (hop42 : op < 42) (hop : op = e.fi.fc.byte pc) (hcw : e.fi.fc.CodeWF) (hi : e.fi.fc.InstWF pc k)
    (hpc : pc < e.fi.fc.len)
    (hfb : ¬(Jit.collectsFeedback op ∧ Jit.fbAt e.i pc = 0))
    (ht : R = Jit.jexec (Jit.genInsn pc op k) e.i s)
    (hl : s.buf.length + 8192 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) :
    ⊢ codeAt 0x411100#64 xginsCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      xginsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes R.1 f'⌝ ∗ xgW e n sp R.2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Hf
  have hpc31 : pc < 2 ^ 31 := by have := e.hlen; omega
  generalize hG : f .GPR = G0 at *
  -- lea 0x1(%r9,%rcx,1),%rcx
  xstep Hc
  have r1 : (f .GPR)[1]! = e.fi.codeP + BitVec.ofNat 64 (pc + 1) := by
    xreg; rw [h9, h1]; bv_omega
  -- cmp $0x29,%edx; ja
  have e2 : gpr32 f 2 = BitVec.ofNat 32 op := by unfold gpr32; xreg; exact h2
  xstep Hc
  xstep Hc
  rw [e2] at hrip
  split at hrip
  · rename_i hja
    rw [xgins_ja] at hja; simp at hja; omega
  -- mov %edx,%r8d
  have e2 : gpr32 f 2 = BitVec.ofNat 32 op := by unfold gpr32; xreg; exact h2
  xstep Hc
  rw [e2, xgins_zx op (by omega)] at hgpr
  -- jmp *0x419ab0(,%r8,8)
  ihave #Hjt := (gP_ctx.trans (xgins_jt (pm := e.pm) hop42)) $$ HP
  have r8 : (f .GPR)[8]! = BitVec.ofNat 64 op := by xreg
  xstep Hc with Hjt (v := BitVec.ofNat 64 (xginsJt.getD op 0))
  all_goals try (rw [r8, xgins_jt_addr hop42])
  all_goals try (rw [xgins_jt_addr hop42])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit e.hpm (n := 8) (off := 0) (by simp [qword]))
  all_goals try (simpa using (huser 0 (by simp [qword])).canonical)
  iapply (xgins_disp hn hcfg hrip (by xreg; exact h4) hsp hs8 hal (by xreg; exact h15) hpm
    (by xreg; exact h0) (by xreg; rw [h9, h1]; bv_omega) (by xreg; exact h2) (by xreg; exact h3) (by xreg; exact h5)
    (by xreg; exact h6) (by xreg; exact h7) (by xreg; exact h9) hop42 hop hcw hi hpc hfb ht hl hF)
    $$ Hc HP HW Hf

set_option maxHeartbeats 64000000 in
spec_holds gen_insn_spec := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hd0
  unfold XGSpec XGSpecR
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x411100#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xgins_code) $$ HP
  ihave #Hfn := gP_fn $$ HP
  ihave %hro := xgins_fnro $$ Hfn
  have hi := xgins_wf hro.1 hd
  have hi' := hi
  obtain ⟨hop45, hsz, -⟩ := hi'
  replace hop45 : e.fi.fc.byte pc < 45 := hop45
  rw [← hop] at hop45 hsz
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  rw [hsp]
  ihave ⟨Hf, HW⟩ := xgW_push 7 (by omega) $$ HW
  rw [show sp - BitVec.ofNat 64 (8 * 7) = sp - 56 by rfl]
  have hs := slots_split (a := sp - 56) (b := sp - 40) 2 5 (by bv_omega)
  ihave ⟨Hs, Hf⟩ := hs.1 $$ Hf
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, P4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, P5⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 40 + 8 = sp - 32 by bv_omega, show sp - 32 + 8 = sp - 24 by bv_omega,
    show sp - 24 + 8 = sp - 16 by bv_omega, show sp - 16 + 8 = sp - 8 by bv_omega]
  -- push %r14 … push %rbx
  rw [ptsN_eq_bytes 8 (sp - 8) w5]
  xstep Hc with P5 writes (bytesOf 8 Gr[14]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  rw [ptsN_eq_bytes 8 (sp - 16) w4, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P4 writes (bytesOf 8 Gr[13]!)
  all_goals try (xreg; done)
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 24) w3, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P3 writes (bytesOf 8 Gr[12]!)
  all_goals try (xreg; done)
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 32) w2, show sp - 32 = sp - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; done)
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 40) w1, show sp - 40 = sp - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P1 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  ihave Hf := (xgins_mkfr (E := E) (Φ := Φ) (Q := fun f' => iprop(⌜eaxRes (Jit.jexec (Jit.genInsn pc op ↑k) e.i s).1 f'⌝ ∗
      xgW e n sp (Jit.jexec (Jit.genInsn pc op ↑k) e.i s).2))) $$ [Hs P1 P2 P3 P4 P5 Hr Hk]
  · iframe Hs P1 P2 P3 P4 P5 Hr Hk
  rw [hsp] at hn8
  have hpc31 : pc < 2 ^ 31 := by have := e.hlen; omega
  -- mov %esi,%ebx; mov %ecx,%esi; movslq %edx,%rcx; sub $0x10,%rsp
  have e6 : gpr32 f 6 = BitVec.ofNat 32 pc := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6] at hgpr
  have e1 : gpr32 f 1 = BitVec.ofInt 32 (k : Int) := by unfold gpr32; xreg; exact h1
  xstep Hc
  rw [e1] at hgpr
  have e2 : gpr32 f 2 = BitVec.ofNat 32 op := by unfold gpr32; xreg; exact h2
  xstep Hc
  rw [e2, xgins_sx op (by omega)] at hgpr
  xstep Hc
  -- mov (%rdi),%rax
  have r7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  ihave ⟨Hfj, HWc⟩ := xgW_fn $$ HW
  rw [ptsN_eq_bytes 8 e.j e.fp]
  xstep Hc with Hfj (v := e.fp)
  all_goals try (rw [h7])
  all_goals try pside
  ihave HW := HWc $$ Hfj
  -- mov 0x4190a0(,%rcx,4),%ebp
  ihave #Hob := (gP_ctx.trans (xgins_ob (pm := e.pm) hop45)) $$ HP
  have r1 : (f .GPR)[1]! = BitVec.ofNat 64 op := by xreg
  xstep Hc with Hob (v := BitVec.ofNat 32 (opArgBytes op))
  all_goals try (rw [r1, xgins_ob_addr hop45])
  all_goals try (rw [xgins_ob_addr hop45])
  all_goals try pside
  all_goals try (simpa using hdat.readable hfit e.hpm (n := 4) (off := 0) (by simp [bytesOf]))
  -- mov 0x20(%rax),%r9
  have hcp := xgins_fn_codeP (p := e.fp) (fi := e.fi)
  rw [ptsN_eq_bytes] at hcp
  ihave #Hcp := hcp $$ Hfn
  have r0 : (f .GPR)[0]! = e.fp := by xreg
  xstep Hc with Hcp (v := e.fi.codeP)
  all_goals try (rw [r0])
  all_goals try pside
  -- cmp $0x29,%edx; ja
  have e2 : gpr32 f 2 = BitVec.ofNat 32 op := by unfold gpr32; xreg; exact h2
  xstep Hc
  xstep Hc
  rw [e2] at hrip
  split at hrip
  · rename_i hja
    have hgt : 41 < op := by rw [xgins_ja] at hja; simp at hja; omega
    xstep Hc
    have e0 : gpr32 f 0 = BitVec.ofNat 32 op - BitVec.ofNat 32 42 := by
      unfold gpr32; xreg; exact xgins_leaw _ _ _ _ h2 (by decide)
    xstep Hc
    xstep Hc
    rw [e0] at hrip
    split at hrip
    · rename_i hj2
      rw [xgins_ja, xgins_jak _ _ _ (by omega) (by omega) (by omega)] at hj2
      omega
    have hob : 42 ≤ op ∧ op ≤ 44 := by omega
    have hfb : ¬(Jit.collectsFeedback op ∧ Jit.fbAt e.i pc = 0) := by
      have : Jit.collectsFeedback op = false := by
        obtain h | h | h : op = 42 ∨ op = 43 ∨ op = 44 := by omega
        all_goals (subst h; decide)
      simp [this]
    obtain ⟨-, -, hpop, hdm, hd', -⟩ := hi
    rw [xgins_eff hop] at hpop hd'
    iapply (xgins_dpc (T := 0x41116c#64) (c := 0x411170#64) (X := &gen_obj_op#64)
      (m := Jit.genObjOp pc (k : Int)) (r := noRes) (R := Jit.jexec (Jit.genInsn pc op ↑k) e.i s)
      (by simp [xginsDpc]) (by omega) hcfg hrip (by xreg; bv_omega) hsp hn8 (by xreg) hpm
      (by xreg; exact xgins_w32 _) (by xreg; exact xgins_w32 _) (by xreg; exact h7)
      (by rw [Jit.xgins_m_obj pc (k : Int) e.i s op hob hfb]) ?_) $$ Hc HP HW Hf
    intro f1 hc1 hr1 h41 h71 h61 h21
    refine gen_obj_op_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f1) (s := s)
      (xgins_xgc hc1 hr1 h41 hal (by omega) h71) (by omega) h61 h21 (by rw [← hop]; exact hsz)
      (by rw [← hop]; simp only [Op.NEW_OBJECT, Op.SET_PROP]; omega) ?_ (by omega)
    rw [← hop]
    obtain h | h | h : op = 42 ∨ op = 43 ∨ op = 44 := by omega
    all_goals (subst h; simp at hpop hd' ⊢; simp [Op.NEW_OBJECT, Op.GET_PROP]; omega)
  rename_i hja
  have hle : op ≤ 41 := by rw [xgins_ja] at hja; simp at hja; omega
  xstep Hc
  have e3 : gpr32 f 3 = BitVec.ofNat 32 pc := by unfold gpr32; xreg; exact xgins_w32 _
  xstep Hc
  rw [e3, xgins_sx pc hpc31] at hgpr
  xstep Hc
  rw [xgins_bt _ _ h2 (by omega)] at hcf
  xstep Hc
  try rw [hcf] at hrip
  split at hrip
  · rename_i hjae
    have hcf0 : Jit.collectsFeedback op = false := by
      cases h : Jit.collectsFeedback op
      · rfl
      · rw [h] at hjae; exact absurd hjae (by decide)
    have hfb : ¬(Jit.collectsFeedback op ∧ Jit.fbAt e.i pc = 0) := by simp [hcf0]
    iapply (xgins_tail (k := k) (R := Jit.jexec (Jit.genInsn pc op ↑k) e.i s) hn hcfg hrip (by xreg; bv_omega) hsp hn8 hal (by xreg) hpm
      (by xreg) (by xreg) (by xreg; exact h2) (by xreg; exact xgins_w32 _) (by xreg; exact xgins_w32 _)
      (by xreg; exact xgins_w32 _) (by xreg; exact h7) (by xreg) (by omega) hop hro.1 hi hpc hfb rfl hl hF)
      $$ Hc HP HW Hf
  rename_i hjae
  have hcf1 : Jit.collectsFeedback op = true := by
    cases h : Jit.collectsFeedback op
    · rw [h] at hjae; exact absurd rfl hjae
    · rfl
  -- mov 0x50(%rax),%r8
  have hfp := xgins_fn_fbP (p := e.fp) (fi := e.fi)
  rw [ptsN_eq_bytes] at hfp
  ihave #Hfp := hfp $$ Hfn
  have r0 : (f .GPR)[0]! = e.fp := by xreg
  xstep Hc with Hfp (v := e.fi.fbP)
  all_goals try (rw [r0])
  all_goals try pside
  -- cmpb $0x0,(%r8,%rcx,1)
  ihave ⟨Hb, HWb⟩ := xgins_W_fbr hpc $$ HW
  have r8 : (f .GPR)[8]! = e.fi.fbP := by xreg
  have r1 : (f .GPR)[1]! = BitVec.ofNat 64 pc := by xreg
  xstep Hc with Hb (v := e.i.fb.getD pc 0)
  all_goals try (rw [r8, r1])
  all_goals try (simp only [r8, r1])
  all_goals try pside
  ihave HW := HWb $$ Hb
  xstep Hc
  split at hrip
  · rename_i hje
    have hz : e.i.fb.getD pc 0 = 0 := by rw [xgins_ob1, beq_iff_eq] at hje; exact hje
    have hfb0 : Jit.fbAt e.i pc = 0 := by unfold Jit.fbAt; rw [hz]; rfl
    iapply (xgins_m1 (T := 0x411180#64) (c := 0x411185#64) (X := &deopt_if#64) (m := Jit.deoptIf none)
      (r := noRes) (R := Jit.jexec (Jit.genInsn pc op ↑k) e.i s)
      (by simp [xginsM1]) (by omega) hcfg hrip (by xreg; bv_omega) hsp hn8 (by xreg) hpm
      (by rw [Jit.xgins_m_fb pc op (k : Int) e.i s ⟨hcf1, hfb0⟩]) ?_) $$ Hc HP HW Hf
    intro f1 hc1 hr1 h41 hk1 h61
    exact deopt_if_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f1) (s := s) (cc := none)
      (xgins_xgc hc1 hr1 h41 hal (by omega) (by rw [hk1 7 (by decide) (by decide)]; xreg; exact h7))
      (by omega) (by rw [h61]) (by simp) (by omega)
  rename_i hje
  have hfb : ¬(Jit.collectsFeedback op ∧ Jit.fbAt e.i pc = 0) := by
    intro ⟨_, h0⟩
    apply hje
    unfold Jit.fbAt at h0
    rw [xgins_ob1, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simpa using h0
  iapply (xgins_tail (k := k) (R := Jit.jexec (Jit.genInsn pc op ↑k) e.i s) hn hcfg hrip (by xreg; bv_omega)
    hsp hn8 hal (by xreg) hpm
    (by xreg) (by xreg) (by xreg; exact h2) (by xreg; exact xgins_w32 _) (by xreg; exact xgins_w32 _)
    (by xreg; exact xgins_w32 _) (by xreg; exact h7) (by xreg) (by omega) hop hro.1 hi hpc hfb rfl hl hF)
    $$ Hc HP HW Hf

end SafeJIT.X86.Sep
