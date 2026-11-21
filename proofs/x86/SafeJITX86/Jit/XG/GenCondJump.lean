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

end SafeJIT.X86.Sep
