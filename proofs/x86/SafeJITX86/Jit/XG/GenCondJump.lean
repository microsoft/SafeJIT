import SafeJITX86.Jit.XG.GenUnop
import SafeJITX86.Jit.XG.Q5Len
import SafeJITX86.Jit.Intf.Helpers
import SafeJITX86.Jit.Intf.XGenLeaf

/-! `gen_cond_jump` (`src/x86_64/jit.c`): proof of `gen_cond_jump_spec`. The strategy
(`strategy.isra.0`, `strategy_spec`) and `load_stack`; then one of three paths (a boolean
guard, an int guard, or the `truthy` helper), each emitting a test; they join at `0x40ff16`
(`xcj_join`), which tail-calls `jump_to_pc_if`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `gen_cond_jump`, `0x40fe70`–`0x40ffac`. -/
def xcjCode : List Byte :=
  [0x41, 0x56, 0x41, 0x89, 0xd6, 0x89, 0xf2, 0x41, 0x55, 0x45, 0x89, 0xc5, 0x41, 0x54, 0x55, 0x8d,
   0x69, 0xff, 0x53, 0x48, 0x8b, 0x07, 0x48, 0x89, 0xfb, 0x48, 0x8b, 0x48, 0x50, 0x48, 0x8b, 0x78,
   0x20, 0x48, 0x89, 0xce, 0xe8, 0xc7, 0xbc, 0xff, 0xff, 0x89, 0xea, 0xbe, 0x07, 0x00, 0x00, 0x00,
   0x48, 0x89, 0xdf, 0x41, 0x89, 0xc4, 0xe8, 0x85, 0xd1, 0xff, 0xff, 0x41, 0x83, 0xfc, 0x03, 0x0f,
   0x84, 0x8b, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x93, 0x40, 0x01, 0x00, 0x00, 0x48, 0x63, 0xc5, 0x80,
   0x3c, 0x02, 0x03, 0x74, 0x7b, 0x41, 0x83, 0xfc, 0x01, 0x0f, 0x84, 0xa9, 0x00, 0x00, 0x00, 0xbe,
   0x02, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0xe8, 0x94, 0xc0, 0xff, 0xff, 0x6a, 0x00, 0x45, 0x31,
   0xc9, 0x45, 0x31, 0xc0, 0x6a, 0x00, 0xb9, 0xb6, 0x0f, 0x00, 0x00, 0x31, 0xd2, 0x31, 0xf6, 0x48,
   0x89, 0xdf, 0xe8, 0xc9, 0xc2, 0xff, 0xff, 0x6a, 0x00, 0x45, 0x31, 0xc9, 0x45, 0x31, 0xc0, 0x6a,
   0x00, 0xb9, 0x85, 0x00, 0x00, 0x00, 0x31, 0xd2, 0x31, 0xf6, 0x48, 0x89, 0xdf, 0xe8, 0xae, 0xc2,
   0xff, 0xff, 0x48, 0x83, 0xc4, 0x20, 0x31, 0xf6, 0x41, 0x83, 0xfe, 0x23, 0x44, 0x89, 0xea, 0x48,
   0x89, 0xdf, 0x40, 0x0f, 0x94, 0xc6, 0x5b, 0x5d, 0x83, 0xc6, 0x04, 0x41, 0x5c, 0x41, 0x5d, 0x41,
   0x5e, 0xe9, 0x0a, 0xbf, 0xff, 0xff, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x89, 0xea, 0xbe, 0x07, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0xe8, 0x41, 0xe6, 0xff, 0xff, 0x6a,
   0x00, 0xb9, 0x39, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x6a, 0x07, 0x45, 0x31, 0xc9, 0x41, 0xb8, 0x0f,
   0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0xe8, 0x50, 0xc2, 0xff, 0xff,
   0x59, 0x5e, 0xeb, 0xa2, 0x0f, 0x1f, 0x40, 0x00, 0x89, 0xea, 0xbe, 0x07, 0x00, 0x00, 0x00, 0x48,
   0x89, 0xdf, 0xe8, 0xd9, 0xde, 0xff, 0xff, 0x6a, 0x00, 0x31, 0xd2, 0x45, 0x31, 0xc9, 0x6a, 0x07,
   0x41, 0xb8, 0x07, 0x00, 0x00, 0x00, 0xb9, 0x85, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x48, 0x89, 0xdf,
   0xe8, 0x1b, 0xc2, 0xff, 0xff, 0x58, 0x5a, 0xe9, 0x6a, 0xff, 0xff, 0xff]

/-- The test emitted by `gen_cond_jump`, by strategy `sv` and slot type `st`. -/
def xcjMid (sv st : Nat) (k : Int) : Jit.JM Unit :=
  if sv = Jit.S_BOOL ∨ st = Jit.AT_BOOL then do
    Jit.guardBool Jit.RDI k
    Jit.ALU Jit.ALU_CMP 1 Jit.RDI Jit.R_FALSE
  else if sv = Jit.S_INT then do
    Jit.guardInt Jit.RDI k
    Jit.TEST 0 Jit.RDI Jit.RDI
  else do
    Jit.callHelper Jit.H_TRUTHY
    Jit.MOVZX8 Jit.RAX Jit.RAX
    Jit.TEST 0 Jit.RAX Jit.RAX

theorem xcj_m (pc op : Nat) (d : Int) (t : Nat) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.genCondJump pc op d t) i s =
      Jit.jexec (Jit.jumpToPcIf (some (if op = Sep.Op.JMP_IF_TRUE then Jit.CC_NE else Jit.CC_E)) t) i
        (Jit.jexec (xcjMid (Jit.strategy i pc)
          ((Jit.jexec (Jit.loadStack Jit.RDI (d - 1)) i s).2.stype.getD (d - 1).toNat 0) (d - 1)) i
          (Jit.jexec (Jit.loadStack Jit.RDI (d - 1)) i s).2).2 := by
  simp only [Jit.genCondJump, xcjMid, Jit.jexec_bind, Jit.jexec_read, Jit.stypeAt, Jit.jexec_get,
    Jit.jexec_pure]
  split <;> (try split) <;> simp only [Jit.jexec_bind]

variable [G : EngineGS]

theorem xcjCode_code : textCode ⊢ codeAt 0x40fe70#64 xcjCode := textCode_code (by decide +kernel)

variable [SafeJIT.Holds load_stack_spec.Stmt] [SafeJIT.Holds call_helper_spec.Stmt]
  [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds guard_int_spec.Stmt] [SafeJIT.Holds guard_bool_spec.Stmt]
  [SafeJIT.Holds jump_to_pc_if_spec.Stmt] [SafeJIT.Holds strategy_spec.Stmt]

/-- The condition code passed to `jump_to_pc_if`. -/
abbrev xcjCC (op : Nat) : Option Nat := some (if op = Sep.Op.JMP_IF_TRUE then Jit.CC_NE else Jit.CC_E)

theorem xcj_sete (op : Nat) (hop : op < 256) :
    BitVec.setWidth 32 (0#64 &&& ~~~255#64 ||| if BitVec.ofBool (BitVec.ofNat 32 op - 35#32 == 0) = 1#1 then 1 else 0)
      + 4#32 = ccW (xcjCC op) := by
  by_cases h : op = 35
  · subst h; decide
  · have : (BitVec.ofNat 32 op - 35#32 == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h'
      apply h; have := congrArg BitVec.toNat h'
      simp [BitVec.toNat_sub] at this; omega
    rw [this]; simp only [xcjCC, ccW, show ¬ op = Sep.Op.JMP_IF_TRUE from h, if_false]; decide

set_option maxHeartbeats 16000000 in
/-- The join point `0x40ff16`: `rbx = j`, `r13d = t`, `r14d = op`; `rbx`, `rbp`, `r12`, `r13`,
`r14` saved at `sp-40` … `sp-8`. -/
theorem xcj_join {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {op t : Nat}
    (hn : 50 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40ff16#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 t) (h14 : (f .GPR)[14]!.setWidth 32 = BitVec.ofNat 32 op)
    (h15 : (f .GPR)[15]! = Gr[15]!) (hop : op < 256) (ht : t < e.fi.fc.len)
    (hl : s.buf.length + 128 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) (hpm : pm.r = true) :
    ⊢ codeAt 0x40fe70#64 xcjCode -∗ gP e Φ -∗ xgW e (n - 5) (sp - 40) s -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[12]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[13]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[14]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.jumpToPcIf (xcjCC op) t) e.i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW P1 P2 P3 P4 P5 Hr Hk
  generalize hG : f .GPR = G0 at *
  -- xor %esi,%esi; cmp $0x23,%r14d; mov %r13d,%edx; mov %rbx,%rdi; sete %sil
  xstep Hc
  have e14 : gpr32 f 14 = BitVec.ofNat 32 op := by unfold gpr32; xreg; exact h14
  xstep Hc
  rw [e14] at hzf
  clear hsf hpf hcf hof
  have e13 : gpr32 f 13 = BitVec.ofNat 32 t := by unfold gpr32; xreg; exact h13
  xstep Hc
  rw [e13] at hgpr
  xstep Hc
  have hc6 : gprAt f 6 = 0#64 := by unfold gprAt; xreg
  xstep Hc
  rw [hc6] at hgpr
  -- pop %rbx; pop %rbp; add $4,%esi; pop %r12; pop %r13; pop %r14
  have hpa : sp - 40 + 8 = sp - 32 := by bv_omega
  have hpb : sp - 32 + 8 = sp - 24 := by bv_omega
  have hpc : sp - 24 + 8 = sp - 16 := by bv_omega
  have hpd : sp - 16 + 8 = sp - 8 := by bv_omega
  rw [ptsN_eq_bytes 8 (sp - 40) Gr[3]!, ptsN_eq_bytes 8 (sp - 32) Gr[5]!, ptsN_eq_bytes 8 (sp - 24) Gr[12]!,
    ptsN_eq_bytes 8 (sp - 16) Gr[13]!, ptsN_eq_bytes 8 (sp - 8) Gr[14]!]
  xstep Hc with P1 (v := Gr[3]!)
  all_goals try (xreg; rw [h4]; done)
  all_goals try (rw [h4])
  all_goals try mside
  xstep Hc with P2 (v := Gr[5]!)
  all_goals try (xreg; rw [h4, hpa]; done)
  all_goals try (simp only [h4, hpa])
  all_goals try mside
  have e6 : gpr32 f 6 + 4#32 = ccW (xcjCC op) := by
    rw [← xcj_sete op hop]; unfold gpr32; xreg
  xstep Hc
  rw [e6] at hgpr
  xstep Hc with P3 (v := Gr[12]!)
  all_goals try (xreg; rw [h4, hpa, hpb]; done)
  all_goals try (simp only [h4, hpa, hpb])
  all_goals try mside
  xstep Hc with P4 (v := Gr[13]!)
  all_goals try (xreg; rw [h4, hpa, hpb, hpc]; done)
  all_goals try (simp only [h4, hpa, hpb, hpc])
  all_goals try mside
  xstep Hc with P5 (v := Gr[14]!)
  all_goals try (xreg; rw [h4, hpa, hpb, hpc, hpd]; done)
  all_goals try (simp only [h4, hpa, hpb, hpc, hpd])
  all_goals try mside
  -- jmp jump_to_pc_if
  xstep Hc
  have hsp4 : (f .GPR)[4]! = Gr[4]! := by xreg; rw [h4, hsp]; bv_omega
  have hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      first | rfl | exact h15
  have hcs' : XGC e f &jump_to_pc_if#64 := ⟨hcfg, hrip, by rw [hsp4, hsp]; exact hal, by xreg; exact h3⟩
  ihave P1 := ptsN_of_bytes $$ P1
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P4 := ptsN_of_bytes $$ P4
  ihave P5 := ptsN_of_bytes $$ P5
  ihave HW := xgW_pop (e := e) (sp := sp) (n := n) (s := s) 5 (by omega) (by omega) $$ [HW P1 P2 P3 P4 P5]
  · rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 from rfl]
    iframe HW
    iapply slots_succ.2
    isplitl [P1]
    · iexists _; iexact P1
    rw [hpa]
    iapply slots_succ.2
    isplitl [P2]
    · iexists _; iexact P2
    rw [hpb]
    iapply slots_succ.2
    isplitl [P3]
    · iexists _; iexact P3
    rw [hpc]
    iapply slots_succ.2
    isplitl [P4]
    · iexists _; iexact P4
    rw [hpd]
    iapply slots_succ.2
    isplitl [P5]
    · iexists _; iexact P5
    iapply slots_zero
  have T := xgspec_tail (e := e) (Φ := Φ) (E := E) (n := n) (s := s) (G0 := Gr)
    (m := Jit.jumpToPcIf (xcjCC op) t) (r := noRes) (ra := ra) (dq' := dq) (pm' := pm)
    (R := fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (Jit.jexec (Jit.jumpToPcIf (xcjCC op) t) e.i s).2))
    hsp4 hcs hpm
  rw [hsp] at T
  ihave HS := jump_to_pc_if_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f) (s := s) (cc := xcjCC op) (t := t)
    hcs' (by omega) (by xreg; generalize ccW (xcjCC op) = x; bv_omega)
    (by xreg; generalize BitVec.ofNat 32 t = x; bv_omega)
    (by intro c hc; simp only [xcjCC, Option.some.injEq] at hc; subst hc; split <;> decide) ht (by omega) hF
  iapply T $$ HS HP HW Hr Hk
  iintro %f' %_ HW
  isplitr
  · ipureintro; trivial
  iexact HW

set_option maxHeartbeats 16000000 in
/-- The generic path `0x40fecf`: `truthy` (`call_helper`), then `movzx eax, al; test eax, eax`. -/
theorem xcj_gen {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {op t : Nat}
    (hn : 50 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40fecf#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 t) (h14 : (f .GPR)[14]!.setWidth 32 = BitVec.ofNat 32 op)
    (h15 : (f .GPR)[15]! = Gr[15]!) (hop : op < 256) (ht : t < e.fi.fc.len)
    (hl : s.buf.length + 512 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) (hpm : pm.r = true) :
    ⊢ codeAt 0x40fe70#64 xcjCode -∗ gP e Φ -∗ xgW e (n - 5) (sp - 40) s -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[12]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[13]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[14]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.jumpToPcIf (xcjCC op) t) e.i (Jit.jexec (do
          Jit.callHelper Jit.H_TRUTHY
          Jit.MOVZX8 Jit.RAX Jit.RAX
          Jit.TEST 0 Jit.RAX Jit.RAX) e.i s).2).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW P1 P2 P3 P4 P5 Hr Hk
  simp only [Jit.jexec_bind]
  rw [show Jit.MOVZX8 Jit.RAX Jit.RAX = Jit.emit 0 0 0xfb6 0 false 0 0 from rfl,
    show Jit.TEST 0 Jit.RAX Jit.RAX = Jit.emit 0 0 0x85 0 false 0 0 from rfl]
  generalize hG : f .GPR = G0 at *
  -- mov $2,%esi; mov %rbx,%rdi; call call_helper
  xstep Hc
  xstep Hc
  rw [show n - 5 = n - 6 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fedc#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (xreg; rw [h4]; done)
  all_goals try (rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h4]
  have hce : XGC e f &call_helper#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3⟩
  ihave HS := call_helper_spec (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f) (s := s)
    hce (by omega) (by xreg; rfl : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 Jit.H_TRUTHY) (by decide) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have gk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := by
    intro i hi
    have hx : i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hk2 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  replace h42 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; bv_omega
  clear hgpr hk2 hcfg hrip hce h4d
  subst hra1
  generalize hs1 : (Jit.jexec (Jit.callHelper Jit.H_TRUTHY) e.i s).2 = s1 at *
  have hl1 : s1.buf.length ≤ s.buf.length + 10 ∧ s1.fix = s.fix := by
    have := (Jit.qgr_callHelper Jit.H_TRUTHY).h e.i s; rw [hs1] at this; exact this
  clear hs1
  generalize hG2 : f2 .GPR = G2 at *
  -- push $0; xor %r9d,%r9d; xor %r8d,%r8d; push $0; mov $0xfb6,%ecx; xor %edx,%edx; xor %esi,%esi;
  -- mov %rbx,%rdi; call emit
  rw [show n - 6 + 1 = n - 7 + 2 by omega]
  ihave ⟨Hg, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 7 + 2 - 2 = n - 8 + 1 by omega]
  ihave ⟨⟨%v0, Q0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%v1, Q1⟩, Hg⟩ := slots_succ.1 $$ Hg
  ihave ⟨⟨%v2, Q2⟩, -⟩ := slots_succ.1 $$ Hg
  rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show sp - 56 - 8 = sp - 64 by bv_omega,
    show sp - 56 + 8 = sp - 48 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 48) v2, show sp - 48 = sp - 40 - 8 by bv_omega]
  xstep Hc with Q2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  rw [h42] at hgpr
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 56) v1, show sp - 56 = sp - 40 - 8 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 64) v0, show sp - 64 = sp - 40 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40fef7#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra2)
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f2 .GPR)[4]! = sp - 56 - 8 := by xreg; bv_omega
  have hfk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := by
    intro i hi
    rw [hgpr, ← gk i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hce : XGC e f2 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; rw [gk 3 (by decide)]; exact h3⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 8) (s := s1) (va := 0) (vd := 0)
    (pfx := 0) (w := 0) (opc := 0xfb6) (reg := 0) (rm := 0) (mem := false) (disp := 0) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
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
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Q1, Q2⟩ HW
  rw [h4d, show sp - 56 - 8 + 8#64 = sp - 56 by bv_omega, show sp - 56 - 8 + 16#64 = sp - 48 by bv_omega]
  replace h43 : (f3 .GPR)[4]! = sp - 56 := by rw [h43]; bv_omega
  have gk3 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G0[i]! := fun i hi => by rw [hk3 i hi, hfk i hi]
  clear hgpr hcfg hrip M hce hfk hk3 gk
  subst hra2
  generalize hs2 : (Jit.jexec (Jit.emit 0 0 0xfb6 0 false 0 0) e.i s1).2 = s2 at *
  have hl2 : s2.buf.length ≤ s1.buf.length + 10 := by
    have := xg_emit_len 0 0 0xfb6 0 false 0 0 e.i s1; rw [← hs2]; exact this
  have hF2 : s2.fix = s1.fix := by
    have := (Jit.qgr_emit 0 0 0xfb6 0 false 0 0).h e.i s1; rw [← hs2]; exact this.2
  clear hs2
  generalize hG3 : f3 .GPR = G3 at *
  -- the same with `test eax, eax`
  rw [show n - 8 + 1 = n - 9 + 2 by omega]
  ihave ⟨Hg, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 9 + 2 - 2 = n - 10 + 1 by omega]
  ihave ⟨⟨%u0, R0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%u1, R1⟩, Hg⟩ := slots_succ.1 $$ Hg
  ihave ⟨⟨%u2, R2⟩, -⟩ := slots_succ.1 $$ Hg
  rw [show sp - 56 - BitVec.ofNat 64 (8 * 2) = sp - 72 by bv_omega, show sp - 72 - 8 = sp - 80 by bv_omega,
    show sp - 72 + 8 = sp - 64 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 64) u2, show sp - 64 = sp - 56 - 8 by bv_omega]
  xstep Hc with R2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h43])
  all_goals try mside
  rw [h43] at hgpr
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 72) u1, show sp - 72 = sp - 56 - 8 - 8 by bv_omega]
  xstep Hc with R1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 80) u0, show sp - 80 = sp - 56 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40ff12#64 := ⟨_, rfl⟩
  xstep Hc with R0 writes (bytesOf 8 ra3)
  all_goals try (subst hra3; mside)
  rw [bytesOf_qword ra3]
  have h4d : (f3 .GPR)[4]! = sp - 72 - 8 := by xreg; bv_omega
  have hfk : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G0[i]! := by
    intro i hi
    rw [hgpr, ← gk3 i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hce : XGC e f3 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; rw [gk3 3 (by decide)]; exact h3⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 10) (s := s2) (va := 0) (vd := 0)
    (pfx := 0) (w := 0) (opc := 0x85) (reg := 0) (rm := 0) (mem := false) (disp := 0) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega))
  ihave HM := M
  rw [show sp - 56 - 8 - 8 - 8 = sp - 72 - 8 by bv_omega,
    show sp - 56 - 8 - 8 = sp - 72 by bv_omega, show sp - 56 - 8 = sp - 64 by bv_omega]
  iapply (xgspecR_call (ra := ra3) h4d (by bv_omega)) $$ HM HP HW [R1 R2] R0
  · unfold emitArgs
    rw [h4d, show sp - 72 - 8 + 8#64 = sp - 72 by bv_omega, show sp - 72 - 8 + 16#64 = sp - 64 by bv_omega]
    ihave R1 := ptsN_of_bytes $$ R1
    ihave R2 := ptsN_of_bytes $$ R2
    iframe R1 R2
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ ⟨R1, R2⟩ HW
  rw [h4d, show sp - 72 - 8 + 8#64 = sp - 72 by bv_omega, show sp - 72 - 8 + 16#64 = sp - 64 by bv_omega]
  replace h44 : (f4 .GPR)[4]! = sp - 72 := by rw [h44]; bv_omega
  have gk4 : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = G0[i]! := fun i hi => by rw [hk4 i hi, hfk i hi]
  clear hgpr hcfg hrip M hce hfk hk4 gk3
  subst hra3
  generalize hs3 : (Jit.jexec (Jit.emit 0 0 0x85 0 false 0 0) e.i s2).2 = s3 at *
  have hl3 : s3.buf.length ≤ s2.buf.length + 10 := by
    have := xg_emit_len 0 0 0x85 0 false 0 0 e.i s2; rw [← hs3]; exact this
  have hF3 : s3.fix = s2.fix := by
    have := (Jit.qgr_emit 0 0 0x85 0 false 0 0).h e.i s2; rw [← hs3]; exact this.2
  clear hs3
  generalize hG4 : f4 .GPR = G4 at *
  -- add $0x20,%rsp
  xstep Hc
  rw [show n - 10 + 1 = n - 9 by omega]
  ihave HW := xgW_pop (e := e) (sp := sp - 56) (n := n - 7) (s := s3) 2 (by omega) (by bv_omega) $$ [HW R1 R2]
  · rw [show sp - 56 - BitVec.ofNat 64 (8 * 2) = sp - 72 by bv_omega, show n - 7 - 2 = n - 9 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [R1]
    · iexists _; iexact R1
    rw [show sp - 72 + 8 = sp - 64 by bv_omega]
    iapply slots_succ.2
    isplitl [R2]
    · iexists _; iexact R2
    iapply slots_zero
  ihave HW := xgW_pop (e := e) (sp := sp - 40) (n := n - 5) (s := s3) 2 (by omega) (by bv_omega) $$ [HW Q1 Q2]
  · rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show n - 5 - 2 = n - 7 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [Q1]
    · iexists _; iexact Q1
    rw [show sp - 56 + 8 = sp - 48 by bv_omega]
    iapply slots_succ.2
    isplitl [Q2]
    · iexists _; iexact Q2
    iapply slots_zero
  iapply (xcj_join (e := e) (Φ := Φ) (E := E) (n := n) (f := f4) (s := s3) (Gr := Gr) (sp := sp) (ra := ra)
    (dq := dq) (pm := pm) (op := op) (t := t) hn hcfg hrip (by xreg; rw [h44]; bv_omega) hsp hal hs8
    (by xreg; rw [gk4 3 (by decide)]; exact h3) (by xreg; rw [gk4 13 (by decide)]; exact h13)
    (by xreg; rw [gk4 14 (by decide)]; exact h14) (by xreg; rw [gk4 15 (by decide)]; exact h15) hop ht
    (by omega) (by rw [hF3, hF2, hl1.2]; exact hF) hpm) $$ Hc HP HW P1 P2 P3 P4 P5 Hr Hk

set_option maxHeartbeats 16000000 in
/-- The bool path `0x40ff40`: `guard_bool`, then ``cmp edi, r15d``. -/
theorem xcj_bool {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {op t : Nat} {k : Int}
    (hn : 50 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40ff40#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k)
    (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 t) (h14 : (f .GPR)[14]!.setWidth 32 = BitVec.ofNat 32 op)
    (h15 : (f .GPR)[15]! = Gr[15]!) (hop : op < 256) (ht : t < e.fi.fc.len)
    (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack)
    (hl : s.buf.length + 512 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) (hpm : pm.r = true) :
    ⊢ codeAt 0x40fe70#64 xcjCode -∗ gP e Φ -∗ xgW e (n - 5) (sp - 40) s -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[12]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[13]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[14]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.jumpToPcIf (xcjCC op) t) e.i (Jit.jexec (do
          Jit.guardBool Jit.RDI k
          Jit.ALU Jit.ALU_CMP 1 Jit.RDI Jit.R_FALSE) e.i s).2).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW P1 P2 P3 P4 P5 Hr Hk
  simp only [Jit.jexec_bind]
  rw [show Jit.ALU Jit.ALU_CMP 1 Jit.RDI Jit.R_FALSE = Jit.emit 0 1 0x39 15 false 7 0 from rfl]
  generalize hG : f .GPR = G0 at *
  -- mov %ebp,%edx; mov $7,%esi; mov %rbx,%rdi; call guard_bool
  have e5 : gpr32 f 5 = BitVec.ofInt 32 k := by unfold gpr32; rw [hG]; exact h5
  xstep Hc
  rw [e5] at hgpr
  xstep Hc
  xstep Hc
  rw [show n - 5 = n - 6 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ff4f#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (xreg; rw [h4]; done)
  all_goals try (rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h4]
  have hce : XGC e f &guard_bool#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3⟩
  ihave HS := guard_bool_spec (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f) (s := s) (r := Jit.RDI) (k := k)
    hce (by omega) (by xreg; rfl) (by xreg; generalize BitVec.ofInt 32 k = x; bv_omega) (by decide) hk0 hk
    (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have gk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := by
    intro i hi
    have hx : i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 2 := by simp [calleeSaved] at hi; omega
    rw [hk2 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  replace h42 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; bv_omega
  clear hgpr hk2 hcfg hrip hce h4d
  subst hra1
  generalize hs1 : (Jit.jexec (Jit.guardBool Jit.RDI k) e.i s).2 = s1 at *
  have hl1 : s1.buf.length ≤ s.buf.length + 51 ∧ s1.fix = s.fix := by
    have := (Jit.qgr_guardBool Jit.RDI k).h e.i s; rw [hs1] at this; exact ⟨by omega, this.2⟩
  clear hs1
  generalize hG2 : f2 .GPR = G2 at *
  rw [show n - 6 + 1 = n - 7 + 2 by omega]
  ihave ⟨Hg, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 7 + 2 - 2 = n - 8 + 1 by omega]
  ihave ⟨⟨%v0, Q0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%v1, Q1⟩, Hg⟩ := slots_succ.1 $$ Hg
  ihave ⟨⟨%v2, Q2⟩, -⟩ := slots_succ.1 $$ Hg
  rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show sp - 56 - 8 = sp - 64 by bv_omega,
    show sp - 56 + 8 = sp - 48 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 48) v2, show sp - 48 = sp - 40 - 8 by bv_omega]
  xstep Hc with Q2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  rw [h42] at hgpr
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 56) v1, show sp - 56 = sp - 40 - 8 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 (7 : BitVec 64))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 64) v0, show sp - 64 = sp - 40 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40ff70#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra2)
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f2 .GPR)[4]! = sp - 56 - 8 := by xreg; bv_omega
  have hfk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := by
    intro i hi
    rw [hgpr, ← gk i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hce : XGC e f2 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; rw [gk 3 (by decide)]; exact h3⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 8) (s := s1) (va := 7#64) (vd := 0)
    (pfx := 0) (w := 1) (opc := 0x39) (reg := 15) (rm := 7) (mem := false) (disp := 0) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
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
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Q1, Q2⟩ HW
  rw [h4d, show sp - 56 - 8 + 8#64 = sp - 56 by bv_omega, show sp - 56 - 8 + 16#64 = sp - 48 by bv_omega]
  replace h43 : (f3 .GPR)[4]! = sp - 56 := by rw [h43]; bv_omega
  have gk3 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G0[i]! := fun i hi => by rw [hk3 i hi, hfk i hi]
  clear hgpr hcfg hrip M hce hfk hk3 gk
  subst hra2
  generalize hs2 : (Jit.jexec (Jit.emit 0 1 0x39 15 false 7 0) e.i s1).2 = s2 at *
  have hl2 : s2.buf.length ≤ s1.buf.length + 10 ∧ s2.fix = s1.fix := by
    have := (Jit.qgr_emit 0 1 0x39 15 false 7 0).h e.i s1; rw [← hs2]; exact this
  clear hs2
  generalize hG3 : f3 .GPR = G3 at *
  -- pop; pop
  rw [ptsN_eq_bytes 8 (sp - 56) (7#64), ptsN_eq_bytes 8 (sp - 48) (0 : BitVec 64)]
  xstep Hc with Q1 (v := 7#64)
  all_goals try (xreg; rw [h43]; done)
  all_goals try (rw [h43])
  all_goals try mside
  have hpa : sp - 56 + 8 = sp - 48 := by bv_omega
  xstep Hc with Q2 (v := (0 : BitVec 64))
  all_goals try (xreg; rw [h43, hpa]; done)
  all_goals try (simp only [h43, hpa])
  all_goals try mside
  -- jmp join
  xstep Hc
  ihave Q1 := ptsN_of_bytes $$ Q1
  ihave Q2 := ptsN_of_bytes $$ Q2
  rw [show n - 8 + 1 = n - 7 by omega]
  ihave HW := xgW_pop (e := e) (sp := sp - 40) (n := n - 5) (s := s2) 2 (by omega) (by bv_omega) $$ [HW Q1 Q2]
  · rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show n - 5 - 2 = n - 7 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [Q1]
    · iexists _; iexact Q1
    rw [hpa]
    iapply slots_succ.2
    isplitl [Q2]
    · iexists _; iexact Q2
    iapply slots_zero
  have hk3 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G0[i]! := by
    intro i hi
    rw [hgpr, ← gk3 i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  iapply (xcj_join (e := e) (Φ := Φ) (E := E) (n := n) (f := f3) (s := s2) (Gr := Gr) (sp := sp) (ra := ra)
    (dq := dq) (pm := pm) (op := op) (t := t) hn hcfg hrip (by xreg; rw [h43]; bv_omega) hsp hal hs8
    (by rw [hk3 3 (by decide)]; exact h3) (by rw [hk3 13 (by decide)]; exact h13)
    (by rw [hk3 14 (by decide)]; exact h14) (by rw [hk3 15 (by decide)]; exact h15) hop ht
    (by omega) (by rw [hl2.2, hl1.2]; exact hF) hpm) $$ Hc HP HW P1 P2 P3 P4 P5 Hr Hk

set_option maxHeartbeats 16000000 in
/-- The int path `0x40ff78`: `guard_int`, then ``test edi, edi``. -/
theorem xcj_int {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {op t : Nat} {k : Int}
    (hn : 50 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40ff78#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k)
    (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 t) (h14 : (f .GPR)[14]!.setWidth 32 = BitVec.ofNat 32 op)
    (h15 : (f .GPR)[15]! = Gr[15]!) (hop : op < 256) (ht : t < e.fi.fc.len)
    (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack)
    (hl : s.buf.length + 512 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) (hpm : pm.r = true) :
    ⊢ codeAt 0x40fe70#64 xcjCode -∗ gP e Φ -∗ xgW e (n - 5) (sp - 40) s -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[12]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[13]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[14]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.jumpToPcIf (xcjCC op) t) e.i (Jit.jexec (do
          Jit.guardInt Jit.RDI k
          Jit.TEST 0 Jit.RDI Jit.RDI) e.i s).2).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW P1 P2 P3 P4 P5 Hr Hk
  simp only [Jit.jexec_bind]
  rw [show Jit.TEST 0 Jit.RDI Jit.RDI = Jit.emit 0 0 0x85 7 false 7 0 from rfl]
  generalize hG : f .GPR = G0 at *
  -- mov %ebp,%edx; mov $7,%esi; mov %rbx,%rdi; call guard_int
  have e5 : gpr32 f 5 = BitVec.ofInt 32 k := by unfold gpr32; rw [hG]; exact h5
  xstep Hc
  rw [e5] at hgpr
  xstep Hc
  xstep Hc
  rw [show n - 5 = n - 6 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ff87#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (xreg; rw [h4]; done)
  all_goals try (rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h4]
  have hce : XGC e f &guard_int#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3⟩
  ihave HS := guard_int_spec (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f) (s := s) (r := Jit.RDI) (k := k)
    hce (by omega) (by xreg; rfl) (by xreg; generalize BitVec.ofInt 32 k = x; bv_omega) (by decide) hk0 hk
    (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have gk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := by
    intro i hi
    have hx : i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 2 := by simp [calleeSaved] at hi; omega
    rw [hk2 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  replace h42 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; bv_omega
  clear hgpr hk2 hcfg hrip hce h4d
  subst hra1
  generalize hs1 : (Jit.jexec (Jit.guardInt Jit.RDI k) e.i s).2 = s1 at *
  have hl1 : s1.buf.length ≤ s.buf.length + 51 ∧ s1.fix = s.fix := by
    have := (Jit.qgr_guardInt Jit.RDI k).h e.i s; rw [hs1] at this; exact ⟨by omega, this.2⟩
  clear hs1
  generalize hG2 : f2 .GPR = G2 at *
  rw [show n - 6 + 1 = n - 7 + 2 by omega]
  ihave ⟨Hg, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 7 + 2 - 2 = n - 8 + 1 by omega]
  ihave ⟨⟨%v0, Q0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%v1, Q1⟩, Hg⟩ := slots_succ.1 $$ Hg
  ihave ⟨⟨%v2, Q2⟩, -⟩ := slots_succ.1 $$ Hg
  rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show sp - 56 - 8 = sp - 64 by bv_omega,
    show sp - 56 + 8 = sp - 48 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 48) v2, show sp - 48 = sp - 40 - 8 by bv_omega]
  xstep Hc with Q2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  rw [h42] at hgpr
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 56) v1, show sp - 56 = sp - 40 - 8 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 (7 : BitVec 64))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 64) v0, show sp - 64 = sp - 40 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40ffa5#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra2)
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f2 .GPR)[4]! = sp - 56 - 8 := by xreg; bv_omega
  have hfk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := by
    intro i hi
    rw [hgpr, ← gk i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hce : XGC e f2 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; rw [gk 3 (by decide)]; exact h3⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 8) (s := s1) (va := 7#64) (vd := 0)
    (pfx := 0) (w := 0) (opc := 0x85) (reg := 7) (rm := 7) (mem := false) (disp := 0) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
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
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Q1, Q2⟩ HW
  rw [h4d, show sp - 56 - 8 + 8#64 = sp - 56 by bv_omega, show sp - 56 - 8 + 16#64 = sp - 48 by bv_omega]
  replace h43 : (f3 .GPR)[4]! = sp - 56 := by rw [h43]; bv_omega
  have gk3 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G0[i]! := fun i hi => by rw [hk3 i hi, hfk i hi]
  clear hgpr hcfg hrip M hce hfk hk3 gk
  subst hra2
  generalize hs2 : (Jit.jexec (Jit.emit 0 0 0x85 7 false 7 0) e.i s1).2 = s2 at *
  have hl2 : s2.buf.length ≤ s1.buf.length + 10 ∧ s2.fix = s1.fix := by
    have := (Jit.qgr_emit 0 0 0x85 7 false 7 0).h e.i s1; rw [← hs2]; exact this
  clear hs2
  generalize hG3 : f3 .GPR = G3 at *
  -- pop; pop
  rw [ptsN_eq_bytes 8 (sp - 56) (7#64), ptsN_eq_bytes 8 (sp - 48) (0 : BitVec 64)]
  xstep Hc with Q1 (v := 7#64)
  all_goals try (xreg; rw [h43]; done)
  all_goals try (rw [h43])
  all_goals try mside
  have hpa : sp - 56 + 8 = sp - 48 := by bv_omega
  xstep Hc with Q2 (v := (0 : BitVec 64))
  all_goals try (xreg; rw [h43, hpa]; done)
  all_goals try (simp only [h43, hpa])
  all_goals try mside
  -- jmp join
  xstep Hc
  ihave Q1 := ptsN_of_bytes $$ Q1
  ihave Q2 := ptsN_of_bytes $$ Q2
  rw [show n - 8 + 1 = n - 7 by omega]
  ihave HW := xgW_pop (e := e) (sp := sp - 40) (n := n - 5) (s := s2) 2 (by omega) (by bv_omega) $$ [HW Q1 Q2]
  · rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show n - 5 - 2 = n - 7 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [Q1]
    · iexists _; iexact Q1
    rw [hpa]
    iapply slots_succ.2
    isplitl [Q2]
    · iexists _; iexact Q2
    iapply slots_zero
  have hk3 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G0[i]! := by
    intro i hi
    rw [hgpr, ← gk3 i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  iapply (xcj_join (e := e) (Φ := Φ) (E := E) (n := n) (f := f3) (s := s2) (Gr := Gr) (sp := sp) (ra := ra)
    (dq := dq) (pm := pm) (op := op) (t := t) hn hcfg hrip (by xreg; rw [h43]; bv_omega) hsp hal hs8
    (by rw [hk3 3 (by decide)]; exact h3) (by rw [hk3 13 (by decide)]; exact h13)
    (by rw [hk3 14 (by decide)]; exact h14) (by rw [hk3 15 (by decide)]; exact h15) hop ht
    (by omega) (by rw [hl2.2, hl1.2]; exact hF) hpm) $$ Hc HP HW P1 P2 P3 P4 P5 Hr Hk

theorem xcj_s (s k : Nat) (hs : s < 6) (hk : k < 6) :
    BitVec.ofBool (BitVec.ofNat 32 s - BitVec.ofNat 32 k == 0) = 1#1 ↔ s = k := by
  have H : ∀ s < 6, ∀ k < 6, (BitVec.ofBool (BitVec.ofNat 32 s - BitVec.ofNat 32 k == 0) = 1#1 ↔ s = k) := by
    decide
  exact H s hs k hk

theorem xcj_b8 (x : Nat) (hx : x < 256) :
    BitVec.ofBool (BitVec.ofNat 8 x - 3#8 == 0) = 1#1 ↔ x = 3 := by
  by_cases h : x = 3
  · subst h; decide
  · have : (BitVec.ofNat 8 x - 3#8 == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h'
      apply h; have := congrArg BitVec.toNat h'
      simp [BitVec.toNat_sub] at this; omega
    rw [this]; simp only [h, iff_false]; decide

set_option hygiene false in
macro "xcjr" h:term : tactic => `(tactic| first
  | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact $h)
  | (rw [hgpr]; exact $h))

-- MAIN
set_option maxHeartbeats 16000000 in
spec_holds gen_cond_jump_spec := by
  unfold XGSpec XGSpecR
  rw [xcj_m]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40fe70#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hfbl := e.hfbl
  have hfc := e.hfc
  have hms := e.hms
  have hlen := e.hlen
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal ⊢
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xcjCode_code) $$ HP
  ihave #Hcp := (gP_codeP.trans (show ptsN (e.fp + 32#64) .discard rwPerm 8 e.fi.codeP ⊢
      bytesQ (e.fp + 32#64) .discard rwPerm (bytesOf 8 e.fi.codeP) by rw [ptsN_eq_bytes])) $$ HP
  ihave #Hfp := (gP_fbP.trans (show ptsN (e.fp + 80#64) .discard rwPerm 8 e.fi.fbP ⊢
      bytesQ (e.fp + 80#64) .discard rwPerm (bytesOf 8 e.fi.fbP) by rw [ptsN_eq_bytes])) $$ HP
  ihave #Hcd := gP_code $$ HP
  ihave #HR := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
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
  -- push r14; mov %edx,%r14d; mov %esi,%edx
  rw [ptsN_eq_bytes 8 (sp - 8) w5]
  xstep Hc with P5 writes (bytesOf 8 Gr[14]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  have e2 : gpr32 f 2 = BitVec.ofNat 32 op := by unfold gpr32; xreg; exact h2
  xstep Hc
  rw [e2] at hgpr
  have e6 : gpr32 f 6 = BitVec.ofNat 32 pc := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6] at hgpr
  -- push r13; mov %r8d,%r13d
  rw [ptsN_eq_bytes 8 (sp - 16) w4, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P4 writes (bytesOf 8 Gr[13]!)
  all_goals try (xreg; done)
  all_goals try mside
  have e8 : gpr32 f 8 = BitVec.ofNat 32 t := by unfold gpr32; xreg; exact h8
  xstep Hc
  rw [e8] at hgpr
  -- push r12; push rbp; lea -1(%rcx),%ebp; push rbx
  rw [ptsN_eq_bytes 8 (sp - 24) w3, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P3 writes (bytesOf 8 Gr[12]!)
  all_goals try (xreg; done)
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 32) w2, show sp - 32 = sp - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; done)
  all_goals try mside
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 40) w1, show sp - 40 = sp - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P1 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- mov (%rdi),%rax; mov %rdi,%rbx; mov 0x50(%rax),%rcx; mov 0x20(%rax),%rdi; mov %rcx,%rsi
  ihave ⟨Hfn, Hfb, HWc⟩ := xgW_fnfb $$ HW
  rw [ptsN_eq_bytes 8 e.j e.fp]
  xstep Hc with Hfn (v := e.fp)
  all_goals try (rw [h7])
  all_goals try pside
  xstep Hc
  xstep Hc with Hfp (v := e.fi.fbP)
  all_goals try (xreg; done)
  all_goals try pside
  xstep Hc with Hcp (v := e.fi.codeP)
  all_goals try (xreg; done)
  all_goals try pside
  xstep Hc
  -- call strategy
  have e5 : BitVec.setWidth 32 (Gr[1]! + 18446744073709551615#64) = BitVec.ofInt 32 (d - 1) := by
    have hx : BitVec.setWidth 32 (Gr[1]! + 18446744073709551615#64) = Gr[1]!.setWidth 32 - 1#32 := by
      generalize Gr[1]! = x; bv_omega
    rw [hx, h1]
    apply BitVec.eq_of_toInt_eq
    simp only [BitVec.toInt_ofInt, BitVec.toInt_sub]
    simp [Int.bmod_def]; omega
  rw [e5] at hgpr
  rw [ptsN_eq_bytes 8 (sp - 48) w0, show sp - 48 = sp - 8 - 8 - 8 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fe99#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 48 := by xreg; bv_omega
  have h7c : (f .GPR)[7]! = e.fi.codeP := by xreg
  have h6c : (f .GPR)[6]! = e.fi.fbP := by xreg
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 pc := by
    xreg; apply BitVec.eq_of_toNat_eq; simp
  have M := strategy_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := e.pm) (dqc := .discard) (dqf := .own 1) (i := e.i) (pc := pc)
    hcfg hrip rfl (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h2c
    (by rw [hfc]; exact hpc) (by rw [hfbl]; exact hpc) (by omega)
  rw [h4c, h7c, h6c, hfc] at M
  rw [show sp - 8 - 8 - 8 - 8 - 8 - 8 = sp - 48 by bv_omega]
  iapply M $$ HR HΦ Hcd Hfb P0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%⟨hst0, hpres⟩, -, Hfb⟩ P0
  subst hra1
  ihave HW := HWc $$ Hfn Hfb
  rw [show sp - 48 = sp - 40 - 8 by bv_omega]
  ihave HW := xgW_ret (c := sp - 40) (n := n - 6) (by bv_omega) $$ [P0 HW]
  · iframe P0 HW
  clear M
  have hP : ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 4 → k ≠ 7 → (f2 .GPR)[k]! = (f .GPR)[k]! := hpres
  have r5 : (f2 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 1)) := by
    rw [hP 5 (by decide) (by decide) (by decide) (by decide) (by decide)]; xreg
  have r3 : (f2 .GPR)[3]! = e.j := by
    rw [hP 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; xreg; exact h7
  have r13 : (f2 .GPR)[13]! = BitVec.setWidth 64 (BitVec.ofNat 32 t) := by
    rw [hP 13 (by decide) (by decide) (by decide) (by decide) (by decide)]; xreg
  have r14 : (f2 .GPR)[14]! = BitVec.setWidth 64 (BitVec.ofNat 32 op) := by
    rw [hP 14 (by decide) (by decide) (by decide) (by decide) (by decide)]; xreg
  have r15 : (f2 .GPR)[15]! = Gr[15]! := by
    rw [hP 15 (by decide) (by decide) (by decide) (by decide) (by decide)]; xreg
  replace h42 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; bv_omega
  clear hP hpres hk2 hgpr h4c h7c h6c h2c hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  -- mov %ebp,%edx; mov $7,%esi; mov %rbx,%rdi; mov %eax,%r12d; call load_stack
  have g5 : gpr32 f2 5 = BitVec.ofInt 32 (d - 1) := by
    unfold gpr32; rw [hG2, r5]; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega
  xstep Hc
  rw [g5] at hgpr
  xstep Hc
  xstep Hc
  have g0 : gpr32 f2 0 = BitVec.ofNat 32 (Jit.strategy e.i pc) := by unfold gpr32; xreg; exact hst0
  xstep Hc
  rw [g0] at hgpr
  ihave ⟨⟨%v0, Q0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) v0]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40feab#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra2)
  all_goals try xreg
  all_goals try rw [h42]
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f2 .GPR)[4]! = sp - 40 - 8 := by xreg; (try rw [h42])
  have hcl : XGC e f2 &load_stack#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact r3⟩
  ihave HS := load_stack_spec (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f2) (s := s) (rd := Jit.RDI) (k := d - 1)
    hcl (by omega) (by xreg; rfl) (by xreg; apply BitVec.eq_of_toNat_eq; simp)
    (by decide) (by omega) (by omega) (by omega)
  iapply (xgspec_call (ra := ra2) h4d (by bv_omega)) $$ HS HP HW Q0
  iintro %f3 %⟨⟨hcfg3, hrip3, h43, hk3⟩, -⟩ HW
  subst hra2
  have hq1 := (Jit.qgr_loadStack Jit.RDI (d - 1)).h e.i s
  generalize hs1 : (Jit.jexec (Jit.loadStack Jit.RDI (d - 1)) e.i s).2 = s1 at *
  replace h43 : (f3 .GPR)[4]! = sp - 40 := by rw [h43]; bv_omega
  have q3 : (f3 .GPR)[3]! = e.j := by rw [hk3 3 (by decide)]; xreg; exact r3
  have q5 : (f3 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 1)) := by rw [hk3 5 (by decide)]; xreg; exact r5
  have q12 : (f3 .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofNat 32 (Jit.strategy e.i pc)) := by
    rw [hk3 12 (by decide)]; xreg
  have q13 : (f3 .GPR)[13]! = BitVec.setWidth 64 (BitVec.ofNat 32 t) := by rw [hk3 13 (by decide)]; xreg; exact r13
  have q14 : (f3 .GPR)[14]! = BitVec.setWidth 64 (BitVec.ofNat 32 op) := by rw [hk3 14 (by decide)]; xreg; exact r14
  have q15 : (f3 .GPR)[15]! = Gr[15]! := by rw [hk3 15 (by decide)]; xreg; exact r15
  clear hk3 hgpr hcl h4d r3 r5 r13 r14 r15 g0 g5 hst0 h42 hcfg hrip
  generalize hG3 : f3 .GPR = G3 at *
  rw [show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega, show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega,
    show sp - 8 - 8 - 8 = sp - 24 by bv_omega, show sp - 8 - 8 = sp - 16 by bv_omega]
  ihave P1 := ptsN_of_bytes $$ P1
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P4 := ptsN_of_bytes $$ P4
  ihave P5 := ptsN_of_bytes $$ P5
  have hS := xgu_strategy_lt e.i pc
  have hk0 : 0 ≤ d - 1 := by omega
  have hk : d - 1 < e.fi.fc.maxStack := by omega
  have hl1 : s1.buf.length + 512 < 2 ^ 29 := by omega
  have hF1 : s1.fix.length < 2 ^ 26 := by rw [hq1.2]; exact hF
  have g5 : BitVec.setWidth 32 G3[5]! = BitVec.ofInt 32 (d - 1) := by
    rw [q5]; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega
  have g13 : BitVec.setWidth 32 G3[13]! = BitVec.ofNat 32 t := by
    rw [q13]; generalize BitVec.ofNat 32 t = x; bv_omega
  have g14 : BitVec.setWidth 32 G3[14]! = BitVec.ofNat 32 op := by
    rw [q14]; generalize BitVec.ofNat 32 op = x; bv_omega
  have g12' : BitVec.setWidth 32 G3[12]! = BitVec.ofNat 32 (Jit.strategy e.i pc) := by
    rw [q12]; generalize BitVec.ofNat 32 _ = x; bv_omega
  have g12 : gpr32 f3 12 = BitVec.ofNat 32 (Jit.strategy e.i pc) := by
    unfold gpr32; rw [hG3, q12]; generalize BitVec.ofNat 32 _ = x; bv_omega
  unfold xcjMid
  -- cmp $3,%r12d; je
  xstep Hc
  rw [g12] at hzf
  xstep Hc
  split at hrip
  · rename_i hb
    rw [xcj_s _ 3 hS (by decide)] at hb
    have hb' : Jit.strategy e.i pc = Jit.S_BOOL := hb
    simp only [hb', true_or, if_true, ↓reduceIte]
    rw [show n - 6 + 1 = n - 5 by omega]
    iapply (xcj_bool (f := f3) (s := s1) (Gr := Gr) (k := d - 1) hn hcfg hrip (by rw [hgpr, h43]) hsp hal hn8
      (by rw [hgpr, q3]) (by rw [hgpr]; exact g5) (by rw [hgpr]; exact g13) (by rw [hgpr]; exact g14)
      (by rw [hgpr, q15]) hop ht hk0 hk hl1 hF1 hpm) $$ Hc HP HW P1 P2 P3 P4 P5 Hr Hk
  rename_i hb
  rw [xcj_s _ 3 hS (by decide)] at hb
  -- mov 0x140(%rbx),%rdx; movslq %ebp,%rax; cmpb $3,(%rdx,%rax,1); je
  obtain ⟨kn, hkn⟩ : ∃ kn : Nat, (kn : Int) = d - 1 := ⟨(d - 1).toNat, by omega⟩
  have hkt : (d - 1).toNat = kn := by omega
  rw [hkt]
  ihave ⟨%htl, HT, HWt⟩ := xgW_types $$ HW
  unfold xjTypes
  ihave ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩ := HT
  rw [ptsN_eq_bytes 8 (e.j + 320#64) ps]
  xstep Hc with Pps (v := ps)
  all_goals try (rw [q3])
  all_goals try pside
  have e5 : gpr32 f3 5 = BitVec.ofNat 32 kn := by
    unfold gpr32; xreg; rw [g5, ← hkn, BitVec.ofInt_natCast]
  xstep Hc
  rw [e5, cs_sext_ofNat (by omega)] at hgpr
  have hks : kn < s1.stype.length := by rw [htl.1, hfc]; omega
  ihave ⟨Pk, Ms⟩ := xg_mset8 (k := kn) (by simp; omega) $$ Ms
  rw [ptsN_eq_bytes 1 (ps + BitVec.ofNat 64 kn) _]
  xstep Hc with Pk (v := ((s1.stype.map (BitVec.ofNat 8))[kn]'(by simp; omega) : BitVec (8 * 1)))
  all_goals try (xreg; done)
  all_goals try pside
  ihave Pk := ptsN_of_bytes $$ Pk
  ihave Ms := Ms $$ Pk
  rw [List.set_getElem_self]
  ihave Pps := ptsN_of_bytes $$ Pps
  ihave HW := HWt $$ %s1.stype %s1.ssrc %s1.ltype %⟨rfl, rfl, rfl⟩ [Pps Ppq Ppl Ms Mq Ml]
  · iexists ps; iexists pq; iexists pl
    isplitr
    · ipureintro; exact hinv
    iframe Pps Ppq Ppl Ms Mq Ml
  ihave HW := (xgW_congr (s' := s1) rfl rfl) $$ HW
  have hvt : (s1.stype.map (BitVec.ofNat 8))[kn]'(by simp; omega) = BitVec.ofNat 8 (s1.stype[kn]'hks) := by
    simp
  have hlt : s1.stype[kn]'hks < 256 := hinv.2.2.2.2.1 _ (List.getElem_mem hks)
  have hgd : s1.stype.getD kn 0 = s1.stype[kn]'hks := by simp [List.getD_eq_getElem?_getD, hks]
  rw [hvt] at hzf
  rw [show n - 6 + 1 = n - 5 by omega]
  xstep Hc
  split at hrip
  · rename_i hb2
    rw [xcj_b8 _ hlt] at hb2
    have hb' : s1.stype.getD kn 0 = Jit.AT_BOOL := by rw [hgd]; exact hb2
    simp only [hb', _root_.or_true, if_true, ↓reduceIte]
    iapply (xcj_bool (f := f3) (s := s1) (Gr := Gr) (k := d - 1) hn hcfg hrip (by xcjr h43) hsp hal hn8
      (by xcjr q3) (by xcjr g5) (by xcjr g13) (by xcjr g14)
      (by xcjr q15) hop ht hk0 hk hl1 hF1 hpm) $$ Hc HP HW P1 P2 P3 P4 P5 Hr Hk
  rename_i hb2
  rw [xcj_b8 _ hlt] at hb2
  have e1 : (Jit.strategy e.i pc = Jit.S_BOOL) ↔ False := ⟨hb, False.elim⟩
  have e2 : (s1.stype.getD kn 0 = Jit.AT_BOOL) ↔ False := ⟨fun h => hb2 (hgd ▸ h), False.elim⟩
  -- cmp $1,%r12d; je
  have g12'' : gpr32 f3 12 = BitVec.ofNat 32 (Jit.strategy e.i pc) := by unfold gpr32; xcjr g12'
  xstep Hc
  rw [g12''] at hzf
  xstep Hc
  split at hrip
  · rename_i hb3
    rw [xcj_s _ 1 hS (by decide)] at hb3
    have e3 : (Jit.strategy e.i pc = Jit.S_INT) ↔ True := ⟨fun _ => trivial, fun _ => hb3⟩
    simp only [e1, e2, e3, _root_.or_false, _root_.false_or, if_false, if_true, ↓reduceIte]
    iapply (xcj_int (f := f3) (s := s1) (Gr := Gr) (k := d - 1) hn hcfg hrip (by xcjr h43) hsp hal hn8
      (by xcjr q3) (by xcjr g5) (by xcjr g13) (by xcjr g14)
      (by xcjr q15) hop ht hk0 hk hl1 hF1 hpm) $$ Hc HP HW P1 P2 P3 P4 P5 Hr Hk
  rename_i hb3
  rw [xcj_s _ 1 hS (by decide)] at hb3
  have e3 : (Jit.strategy e.i pc = Jit.S_INT) ↔ False := ⟨hb3, False.elim⟩
  simp only [e1, e2, e3, _root_.or_false, _root_.false_or, if_false, if_true, ↓reduceIte]
  iapply (xcj_gen (f := f3) (s := s1) (Gr := Gr) hn hcfg hrip (by xcjr h43) hsp hal hn8
    (by xcjr q3) (by xcjr g13) (by xcjr g14)
    (by xcjr q15) hop ht hl1 hF1 hpm) $$ Hc HP HW P1 P2 P3 P4 P5 Hr Hk

end SafeJIT.X86.Sep
