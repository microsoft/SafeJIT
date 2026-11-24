import SafeJIT.X86.Jit.XGenBuf
import SafeJIT.X86.Jit.XG.Arr
import SafeJIT.X86.Jit.XG.Q5Len
import SafeJIT.X86.Jit.Intf.Helpers
import SafeJIT.X86.Jit.Intf.XGenLeaf
import SafeJIT.X86.Jit.Intf.XGenOps
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.CompState

/-! `gen_cond_jump` (`src/x86_64/jit.c`): proof of `gen_cond_jump_spec`. The strategy
(`strategy.isra.0`, `strategy_spec`), then one of three paths (`load_stack` and a boolean
guard, `load_stack` and an int guard, or `load_stack` and the `truthy` helper), each emitting a
test; they join at `0x410367` (`xcj_join`), which tail-calls `jump_to_pc_if`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `gen_cond_jump`, `0x4102c0`–`0x410420`. -/
def xcjCode : List Byte :=
  [0x41, 0x55, 0x41, 0x89, 0xd5, 0x89, 0xf2, 0x41, 0x54, 0x45, 0x89, 0xc4, 0x55, 0x8d, 0x69, 0xff,
   0x53, 0x48, 0x89, 0xfb, 0x48, 0x83, 0xec, 0x08, 0x48, 0x8b, 0x07, 0x48, 0x8b, 0x48, 0x50, 0x48,
   0x8b, 0x78, 0x20, 0x48, 0x89, 0xce, 0xe8, 0x45, 0xb9, 0xff, 0xff, 0x83, 0xf8, 0x03, 0x0f, 0x84,
   0x9c, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8b, 0x40, 0x01, 0x00, 0x00, 0x48, 0x63, 0xd5, 0x80, 0x3c,
   0x11, 0x03, 0x0f, 0x84, 0x88, 0x00, 0x00, 0x00, 0x89, 0xea, 0x83, 0xf8, 0x01, 0x0f, 0x84, 0xd5,
   0x00, 0x00, 0x00, 0xbe, 0x07, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0xe8, 0x50, 0xe7, 0xff, 0xff,
   0xbe, 0x02, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0xe8, 0x83, 0xc9, 0xff, 0xff, 0x6a, 0x00, 0x45,
   0x31, 0xc9, 0x45, 0x31, 0xc0, 0x6a, 0x00, 0xb9, 0xb6, 0x0f, 0x00, 0x00, 0x31, 0xd2, 0x31, 0xf6,
   0x48, 0x89, 0xdf, 0xe8, 0xd8, 0xbf, 0xff, 0xff, 0x6a, 0x00, 0x45, 0x31, 0xc9, 0x45, 0x31, 0xc0,
   0x6a, 0x00, 0xb9, 0x85, 0x00, 0x00, 0x00, 0x31, 0xd2, 0x31, 0xf6, 0x48, 0x89, 0xdf, 0xe8, 0xbd,
   0xbf, 0xff, 0xff, 0x48, 0x83, 0xc4, 0x20, 0x31, 0xf6, 0x41, 0x83, 0xfd, 0x23, 0x44, 0x89, 0xe2,
   0x48, 0x89, 0xdf, 0x40, 0x0f, 0x94, 0xc6, 0x48, 0x83, 0xc4, 0x08, 0x5b, 0x83, 0xc6, 0x04, 0x5d,
   0x41, 0x5c, 0x41, 0x5d, 0xe9, 0x67, 0xbe, 0xff, 0xff, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x89, 0xea, 0x31, 0xf6, 0x48, 0x89, 0xdf, 0xe8, 0xd4, 0xe6, 0xff, 0xff, 0x89, 0xea, 0x31, 0xf6,
   0x48, 0x89, 0xdf, 0xe8, 0xe8, 0xd1, 0xff, 0xff, 0xbe, 0x0b, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf,
   0x48, 0xba, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xfa, 0xff, 0xe8, 0xf1, 0xc3, 0xff, 0xff, 0x6a,
   0x00, 0xb9, 0x39, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x6a, 0x00, 0x45, 0x31, 0xc9, 0x41, 0xb8, 0x0b,
   0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0xe8, 0x40, 0xbf, 0xff, 0xff,
   0x59, 0x5e, 0xeb, 0x83, 0x0f, 0x1f, 0x40, 0x00, 0x31, 0xf6, 0x48, 0x89, 0xdf, 0xe8, 0x7e, 0xe6,
   0xff, 0xff, 0x89, 0xea, 0x31, 0xf6, 0x48, 0x89, 0xdf, 0xe8, 0x02, 0xcf, 0xff, 0xff, 0x6a, 0x00,
   0x31, 0xd2, 0x45, 0x31, 0xc9, 0x6a, 0x00, 0x45, 0x31, 0xc0, 0xb9, 0x85, 0x00, 0x00, 0x00, 0x31,
   0xf6, 0x48, 0x89, 0xdf, 0xe8, 0x07, 0xbf, 0xff, 0xff, 0x58, 0x5a, 0xe9, 0x47, 0xff, 0xff, 0xff]

/-- The test emitted by `gen_cond_jump`, by strategy `sv` and slot type `st`. -/
def xcjMid (sv st : Nat) (k : Int) : Jit.JM Unit :=
  if sv = Jit.S_BOOL ∨ st = Jit.AT_BOOL then do
    Jit.loadStack Jit.RAX k
    Jit.guardBool Jit.RAX k
    Jit.LI Jit.T0 Jit.V_FALSE.toInt
    Jit.ALU Jit.ALU_CMP 1 Jit.RAX Jit.T0
  else if sv = Jit.S_INT then do
    Jit.loadStack Jit.RAX k
    Jit.guardInt Jit.RAX k
    Jit.TEST 0 Jit.RAX Jit.RAX
  else do
    Jit.loadStack Jit.RDI k
    Jit.callHelper Jit.H_TRUTHY
    Jit.MOVZX8 Jit.RAX Jit.RAX
    Jit.TEST 0 Jit.RAX Jit.RAX

theorem xcj_m (pc op : Nat) (d : Int) (t : Nat) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.genCondJump pc op d t) i s =
      Jit.jexec (Jit.jumpToPcIf (some (if op = Sep.Op.JMP_IF_TRUE then Jit.CC_NE else Jit.CC_E)) t) i
        (Jit.jexec (xcjMid (Jit.strategy i pc) (s.stype.getD (d - 1).toNat 0) (d - 1)) i s).2 := by
  simp only [Jit.genCondJump, xcjMid, Jit.jexec_bind, Jit.jexec_read, Jit.stypeAt, Jit.jexec_get,
    Jit.jexec_pure]
  split <;> (try split) <;> simp only [Jit.jexec_bind]

theorem vsarith_cj_strategy_lt (i : Jit.JIn) (pc : Nat) : Jit.strategy i pc < 6 := by
  unfold Jit.strategy
  dsimp only
  repeat' split
  all_goals decide

variable [G : EngineGS]

theorem xcjCode_code : textCode ⊢ codeAt 0x4102c0#64 xcjCode := textCode_code (by decide +kernel)

/-- The call sites of `gen_cond_jump` (other than `strategy` and `emit`) and their targets. -/
def xcjCS : List (Addr × Addr) :=
  [(0x41031b#64, 0x40ea70#64), (0x410328#64, 0x40ccb0#64), (0x410397#64, 0x40ea70#64),
   (0x4103a3#64, 0x40d590#64), (0x4103ba#64, 0x40c7b0#64), (0x4103ed#64, 0x40ea70#64),
   (0x4103f9#64, 0x40d300#64)]

set_option maxHeartbeats 8000000 in
/-- A `call` of `gen_cond_jump`: the return address pushed below `c`. -/
theorem xcj_call {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {f : Regs} {k : Nat} {s : Jit.JS}
    {a t c : Addr} (ha : (a, t) ∈ xcjCS) (hcfg : Cfg f) (hrip : f .RIP = a) (h4 : (f .GPR)[4]! = c) :
    ⊢ codeAt 0x4102c0#64 xcjCode -∗ xgW e (k + 1) c s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = t ∧ f' .GPR = (f .GPR).set! 4 (c - 8)⌝ -∗ xgW e k (c - 8) s -∗
        bytesQ (c - 8) (.own 1) rwPerm (qword (a + 5#64)) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc HW K
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (c - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = a + 5#64 := ⟨_, rfl⟩
  simp only [xcjCS, List.mem_cons, List.mem_nil_iff, _root_.or_false, Prod.mk.injEq] at ha
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
  simp only [BitVec.reduceAdd] at hra1 ⊢
  rw [← h4]
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  subst hra1
  iapply K $$ %f %⟨hcfg, hrip, by rw [hgpr, h4]⟩ [HW] P0
  rw [h4]; iexact HW)

/-- A call of `gen_cond_jump` to a generator with spec `S`: the callee's result state in
the slots above `c - 8`, the callee-saved registers kept. -/
theorem xcj_cs {α} {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {f : Regs} {k : Nat} {s : Jit.JS}
    {m : Jit.JM α} {r : α → Regs → Prop} {a t c : Addr} (ha : (a, t) ∈ xcjCS) (hcfg : Cfg f)
    (hrip : f .RIP = a) (h4 : (f .GPR)[4]! = c) (h8 : 8 ≤ c.toNat)
    (S : ∀ f', Cfg f' → f' .RIP = t → f' .GPR = (f .GPR).set! 4 (c - 8) → ⊢ XGSpec e Φ E k f' s m r) :
    ⊢ codeAt 0x4102c0#64 xcjCode -∗ gP e Φ -∗ xgW e (k + 1) c s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = a + 5#64 ∧ (f' .GPR)[4]! = c ∧ ∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        xgW e (k + 1) c (Jit.jexec m e.i s).2 -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  iapply (xcj_call (e := e) (Φ := Φ) (E := E) (k := k) (s := s) ha hcfg hrip h4) $$ Hc HW
  iintro %f1 %⟨hc1, hr1, hg1⟩ HW Hr
  ihave HS := S f1 hc1 hr1 hg1
  iapply (xgspec_call (ra := a + 5#64) (by rw [hg1]; simp (disch := decide) only [vector_set!_getElem!_self]) h8)
    $$ HS HP HW Hr
  iintro %f' %⟨⟨hc', hr', h4', hk'⟩, -⟩ HW
  iapply K $$ %f' %⟨hc', hr', by rw [h4']; bv_omega, fun i hi => by
    rw [hk' i hi, hg1]
    have : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    simp (disch := omega) only [vector_set!_getElem!_ne]⟩ HW

variable [SafeJIT.Holds load_stack_spec.Stmt] [SafeJIT.Holds call_helper_spec.Stmt]
  [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds guard_int_spec.Stmt] [SafeJIT.Holds guard_bool_spec.Stmt]
  [SafeJIT.Holds jump_to_pc_if_spec.Stmt] [SafeJIT.Holds strategy_spec.Stmt] [SafeJIT.Holds li_spec.Stmt]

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
/-- The join point `0x410367`: `rbx = j`, `r12d = t`, `r13d = op`; a pad slot at `sp-40`, then
`rbx`, `rbp`, `r12`, `r13` saved at `sp-32` … `sp-8`. -/
theorem xcj_join {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w0 : BitVec 64} {op t : Nat}
    (hn : 50 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x410367#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 t) (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 op)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) (hop : op < 256) (ht : t < e.fi.fc.len)
    (hl : s.buf.length + 128 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) (hpm : pm.r = true) :
    ⊢ codeAt 0x4102c0#64 xcjCode -∗ gP e Φ -∗ xgW e (n - 5) (sp - 40) s -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 w0 -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[12]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[13]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.jumpToPcIf (xcjCC op) t) e.i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW P0 P1 P2 P3 P4 Hr Hk
  generalize hG : f .GPR = G0 at *
  -- xor %esi,%esi; cmp $0x23,%r13d; mov %r12d,%edx; mov %rbx,%rdi; sete %sil
  xstep Hc
  have e13 : gpr32 f 13 = BitVec.ofNat 32 op := by unfold gpr32; xreg; exact h13
  xstep Hc
  rw [e13] at hzf
  clear hsf hpf hcf hof
  have e12 : gpr32 f 12 = BitVec.ofNat 32 t := by unfold gpr32; xreg; exact h12
  xstep Hc
  rw [e12] at hgpr
  xstep Hc
  have hc6 : gprAt f 6 = 0#64 := by unfold gprAt; xreg
  xstep Hc
  rw [hc6] at hgpr
  -- add $8,%rsp; pop %rbx; add $4,%esi; pop %rbp; pop %r12; pop %r13
  xstep Hc
  have hpa : sp - 40 + 8#64 = sp - 32 := by bv_omega
  have hpb : sp - 32 + 8 = sp - 24 := by bv_omega
  have hpc : sp - 24 + 8 = sp - 16 := by bv_omega
  have hpd : sp - 16 + 8 = sp - 8 := by bv_omega
  rw [ptsN_eq_bytes 8 (sp - 32) Gr[3]!, ptsN_eq_bytes 8 (sp - 24) Gr[5]!, ptsN_eq_bytes 8 (sp - 16) Gr[12]!,
    ptsN_eq_bytes 8 (sp - 8) Gr[13]!]
  xstep Hc with P1 (v := Gr[3]!)
  all_goals try (xreg; rw [h4, hpa]; done)
  all_goals try (simp only [h4, hpa])
  all_goals try mside
  have e6 : gpr32 f 6 + 4#32 = ccW (xcjCC op) := by
    rw [← xcj_sete op hop]; unfold gpr32; xreg
  xstep Hc
  rw [e6] at hgpr
  xstep Hc with P2 (v := Gr[5]!)
  all_goals try (xreg; rw [h4, hpa, hpb]; done)
  all_goals try (simp only [h4, hpa, hpb])
  all_goals try mside
  xstep Hc with P3 (v := Gr[12]!)
  all_goals try (xreg; rw [h4, hpa, hpb, hpc]; done)
  all_goals try (simp only [h4, hpa, hpb, hpc])
  all_goals try mside
  xstep Hc with P4 (v := Gr[13]!)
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
      first | rfl | exact h14 | exact h15
  have hcs' : XGC e f &jump_to_pc_if#64 := ⟨hcfg, hrip, by rw [hsp4, hsp]; exact hal, by xreg; exact h3⟩
  ihave P1 := ptsN_of_bytes $$ P1
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P4 := ptsN_of_bytes $$ P4
  ihave HW := xgW_pop (e := e) (sp := sp) (n := n) (s := s) 5 (by omega) (by omega) $$ [HW P0 P1 P2 P3 P4]
  · rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 from rfl]
    iframe HW
    iapply slots_succ.2
    isplitl [P0]
    · iexists _; iexact P0
    rw [show sp - 40 + 8 = sp - 32 by bv_omega]
    iapply slots_succ.2
    isplitl [P1]
    · iexists _; iexact P1
    rw [hpb]
    iapply slots_succ.2
    isplitl [P2]
    · iexists _; iexact P2
    rw [hpc]
    iapply slots_succ.2
    isplitl [P3]
    · iexists _; iexact P3
    rw [hpd]
    iapply slots_succ.2
    isplitl [P4]
    · iexists _; iexact P4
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
/-- The generic path `0x410313`: `load_stack` (`rdi`), `truthy` (`call_helper`), then
`movzx eax, al; test eax, eax`. -/
theorem xcj_gen {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w0 : BitVec 64} {op t : Nat} {k : Int}
    (hn : 50 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x410313#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 k)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 t) (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 op)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) (hop : op < 256) (ht : t < e.fi.fc.len)
    (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack)
    (hl : s.buf.length + 512 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) (hpm : pm.r = true) :
    ⊢ codeAt 0x4102c0#64 xcjCode -∗ gP e Φ -∗ xgW e (n - 5) (sp - 40) s -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 w0 -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[12]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[13]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.jumpToPcIf (xcjCC op) t) e.i (Jit.jexec (do
          Jit.loadStack Jit.RDI k
          Jit.callHelper Jit.H_TRUTHY
          Jit.MOVZX8 Jit.RAX Jit.RAX
          Jit.TEST 0 Jit.RAX Jit.RAX) e.i s).2).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hms := e.hms
  iintro #Hc #HP HW P0 P1 P2 P3 P4 Hr Hk
  simp only [Jit.jexec_bind]
  rw [show Jit.MOVZX8 Jit.RAX Jit.RAX = Jit.emit 0 0 0xfb6 0 false 0 0 from rfl,
    show Jit.TEST 0 Jit.RAX Jit.RAX = Jit.emit 0 0 0x85 0 false 0 0 from rfl]
  generalize hG : f .GPR = G0 at *
  -- mov $7,%esi; mov %rbx,%rdi; call load_stack
  xstep Hc
  xstep Hc
  have z4 : (f .GPR)[4]! = sp - 40 := by xreg; exact h4
  have z7 : (f .GPR)[7]! = e.j := by xreg; exact h3
  have z6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 Jit.RDI := by xreg; rfl
  have z2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; exact h2
  have zk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have hx : i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  rw [show n - 5 = n - 6 + 1 by omega]
  iapply (xcj_cs (e := e) (Φ := Φ) (E := E) (k := n - 6) (s := s) (m := Jit.loadStack Jit.RDI k) (r := noRes)
    (a := 0x41031b#64) (t := 0x40ea70#64) (c := sp - 40) (by simp [xcjCS]) hcfg hrip (by rw [hG1, z4]) (by bv_omega)
    (fun f' hc' hr' hg' => load_stack_spec (by
        refine ⟨hc', hr', ?_, ?_⟩ <;> rw [hg', hG1] <;> simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        · bv_omega
        · exact z7) (by omega)
      (by rw [hg', hG1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact z6)
      (by rw [hg', hG1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact z2)
      (by decide) (by omega) (by omega) (fun _ _ => by omega) (by omega))) $$ Hc HP HW
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ HW
  replace hrip1 : f1 .RIP = 0x410320#64 := hrip1
  have gk1 : ∀ i ∈ calleeSaved, (f1 .GPR)[i]! = G0[i]! := fun i hi => by rw [hk1 i hi, hG1, zk i hi]
  have hq0 := (Jit.qgr_loadStack Jit.RDI k).h e.i s
  generalize hs0 : (Jit.jexec (Jit.loadStack Jit.RDI k) e.i s).2 = s0 at *
  clear hk1 zk z2 z4 z6 z7 hcfg hrip
  generalize hGa : f1 .GPR = Ga at *
  -- mov $2,%esi; mov %rbx,%rdi; call call_helper
  xstep Hc
  xstep Hc
  have z4 : (f1 .GPR)[4]! = sp - 40 := by xreg; exact h41
  have z7 : (f1 .GPR)[7]! = e.j := by xreg; rw [gk1 3 (by decide)]; exact h3
  have z6 : (f1 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 Jit.H_TRUTHY := by xreg; rfl
  have zk : ∀ i ∈ calleeSaved, (f1 .GPR)[i]! = G0[i]! := by
    intro i hi
    have hx : i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hgpr, ← gk1 i hi]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hGb : f1 .GPR = Gb at *
  iapply (xcj_cs (e := e) (Φ := Φ) (E := E) (k := n - 6) (s := s0) (m := Jit.callHelper Jit.H_TRUTHY) (r := noRes)
    (a := 0x410328#64) (t := 0x40ccb0#64) (c := sp - 40) (by simp [xcjCS]) hcfg hrip (by rw [hGb, z4]) (by bv_omega)
    (fun f' hc' hr' hg' => call_helper_spec (by
        refine ⟨hc', hr', ?_, ?_⟩ <;> rw [hg', hGb] <;> simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        · bv_omega
        · exact z7) (by omega)
      (by rw [hg', hGb]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact z6)
      (by decide) (by omega))) $$ Hc HP HW
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ HW
  replace hrip2 : f2 .RIP = 0x41032d#64 := hrip2
  have gk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => by rw [hk2 i hi, hGb, zk i hi]
  clear hk2 zk z4 z6 z7 hcfg hrip gk1
  have hq1 := (Jit.qgr_callHelper Jit.H_TRUTHY).h e.i s0
  generalize hs1 : (Jit.jexec (Jit.callHelper Jit.H_TRUTHY) e.i s0).2 = s1 at *
  have hl1 : s1.buf.length ≤ s.buf.length + 62 ∧ s1.fix = s.fix := ⟨by omega, by rw [hq1.2, hq0.2]⟩
  clear hs1 hs0 hq0 hq1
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
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x410348#64 := ⟨_, rfl⟩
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
  have hl2 : s2.buf.length ≤ s1.buf.length + 10 ∧ s2.fix = s1.fix := by
    have := (Jit.qgr_emit 0 0 0xfb6 0 false 0 0).h e.i s1; rw [← hs2]; exact this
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
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x410363#64 := ⟨_, rfl⟩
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
  have hl3 : s3.buf.length ≤ s2.buf.length + 10 ∧ s3.fix = s2.fix := by
    have := (Jit.qgr_emit 0 0 0x85 0 false 0 0).h e.i s2; rw [← hs3]; exact this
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
    (by xreg; rw [gk4 3 (by decide)]; exact h3) (by xreg; rw [gk4 12 (by decide)]; exact h12)
    (by xreg; rw [gk4 13 (by decide)]; exact h13) (by xreg; rw [gk4 14 (by decide)]; exact h14)
    (by xreg; rw [gk4 15 (by decide)]; exact h15) hop ht
    (by omega) (by rw [hl3.2, hl2.2, hl1.2]; exact hF) hpm) $$ Hc HP HW P0 P1 P2 P3 P4 Hr Hk

set_option maxHeartbeats 16000000 in
/-- The int path after `load_stack` (`0x4103f2`): `guard_int`, then `test eax, eax`. -/
theorem xcj_int2 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w0 : BitVec 64} {op t : Nat} {k : Int}
    (hn : 50 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x4103f2#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 t) (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 op)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) (hop : op < 256) (ht : t < e.fi.fc.len)
    (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack)
    (hl : s.buf.length + 256 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) (hpm : pm.r = true) :
    ⊢ codeAt 0x4102c0#64 xcjCode -∗ gP e Φ -∗ xgW e (n - 5) (sp - 40) s -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 w0 -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[12]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[13]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.jumpToPcIf (xcjCC op) t) e.i (Jit.jexec (Jit.TEST 0 Jit.RAX Jit.RAX) e.i (Jit.jexec (Jit.guardInt Jit.RAX k) e.i s).2).2).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hms := e.hms
  iintro #Hc #HP HW P0 P1 P2 P3 P4 Hr Hk
  rw [show Jit.TEST 0 Jit.RAX Jit.RAX = Jit.emit 0 0 0x85 0 false 0 0 from rfl]
  generalize hG : f .GPR = G0 at *
  have e5 : gpr32 f 5 = BitVec.ofInt 32 k := by unfold gpr32; rw [hG]; exact h5
  xstep Hc
  rw [e5] at hgpr
  xstep Hc
  xstep Hc
  have z4 : (f .GPR)[4]! = sp - 40 := by xreg; exact h4
  have z7 : (f .GPR)[7]! = e.j := by xreg; exact h3
  have z6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 Jit.RAX := by xreg; rfl
  have z2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; generalize BitVec.ofInt 32 k = x; bv_omega
  have zk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have hx : i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 2 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  rw [show n - 5 = n - 6 + 1 by omega]
  iapply (xcj_cs (e := e) (Φ := Φ) (E := E) (k := n - 6) (s := s) (m := Jit.guardInt Jit.RAX k) (r := noRes)
    (a := 0x4103f9#64) (t := 0x40d300#64) (c := sp - 40) (by simp [xcjCS]) hcfg hrip (by rw [hG1, z4]) (by bv_omega)
    (fun f' hc' hr' hg' => guard_int_spec (by
        refine ⟨hc', hr', ?_, ?_⟩ <;> rw [hg', hG1] <;> simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        · bv_omega
        · exact z7) (by omega)
      (by rw [hg', hG1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact z6)
      (by rw [hg', hG1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact z2)
      (by decide) hk0 hk (by omega))) $$ Hc HP HW
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ HW
  replace hrip1 : f1 .RIP = 0x4103fe#64 := hrip1
  have gk1 : ∀ i ∈ calleeSaved, (f1 .GPR)[i]! = G0[i]! := fun i hi => by rw [hk1 i hi, hG1, zk i hi]
  have hq1 := (Jit.qgr_guardInt Jit.RAX k).h e.i s
  generalize hs1 : (Jit.jexec (Jit.guardInt Jit.RAX k) e.i s).2 = s1 at *
  have hl1 : s1.buf.length ≤ s.buf.length + 51 ∧ s1.fix = s.fix := ⟨by omega, hq1.2⟩
  clear hs1 hq1 hk1 zk z2 z4 z6 z7 hcfg hrip
  have h42 := h41
  have hcfg2 := hcfg1
  have hrip2 := hrip1
  clear h41 hcfg1 hrip1
  have gk := gk1
  clear gk1
  generalize hG2 : f1 .GPR = G2 at *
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
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x410419#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra2)
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f1 .GPR)[4]! = sp - 56 - 8 := by xreg; bv_omega
  have hfk : ∀ i ∈ calleeSaved, (f1 .GPR)[i]! = G0[i]! := by
    intro i hi
    rw [hgpr, ← gk i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hce : XGC e f1 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; rw [gk 3 (by decide)]; exact h3⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 8) (s := s1) (va := 0) (vd := 0)
    (pfx := 0) (w := 0) (opc := 0x85) (reg := 0) (rm := 0) (mem := false) (disp := 0) hce (by omega)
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
  generalize hs2 : (Jit.jexec (Jit.emit 0 0 0x85 0 false 0 0) e.i s1).2 = s2 at *
  have hl2 : s2.buf.length ≤ s1.buf.length + 10 ∧ s2.fix = s1.fix := by
    have := (Jit.qgr_emit 0 0 0x85 0 false 0 0).h e.i s1; rw [← hs2]; exact this
  clear hs2
  generalize hG3 : f3 .GPR = G3 at *
  -- pop %rax; pop %rdx
  rw [ptsN_eq_bytes 8 (sp - 56) (0 : BitVec 64), ptsN_eq_bytes 8 (sp - 48) (0 : BitVec 64)]
  xstep Hc with Q1 (v := (0 : BitVec 64))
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
    (by rw [hk3 3 (by decide)]; exact h3) (by rw [hk3 12 (by decide)]; exact h12)
    (by rw [hk3 13 (by decide)]; exact h13) (by rw [hk3 14 (by decide)]; exact h14)
    (by rw [hk3 15 (by decide)]; exact h15) hop ht
    (by omega) (by rw [hl2.2, hl1.2]; exact hF) hpm) $$ Hc HP HW P0 P1 P2 P3 P4 Hr Hk

set_option maxHeartbeats 16000000 in
/-- The int path `0x4103e8`: `load_stack` (`rax`), then `xcj_int2`. -/
theorem xcj_int {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w0 : BitVec 64} {op t : Nat} {k : Int}
    (hn : 50 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x4103e8#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 k)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 t) (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 op)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) (hop : op < 256) (ht : t < e.fi.fc.len)
    (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack)
    (hl : s.buf.length + 512 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) (hpm : pm.r = true) :
    ⊢ codeAt 0x4102c0#64 xcjCode -∗ gP e Φ -∗ xgW e (n - 5) (sp - 40) s -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 w0 -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[12]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[13]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.jumpToPcIf (xcjCC op) t) e.i (Jit.jexec (do
          Jit.loadStack Jit.RAX k
          Jit.guardInt Jit.RAX k
          Jit.TEST 0 Jit.RAX Jit.RAX) e.i s).2).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hms := e.hms
  iintro #Hc #HP HW P0 P1 P2 P3 P4 Hr Hk
  simp only [Jit.jexec_bind]
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  have z4 : (f .GPR)[4]! = sp - 40 := by xreg; exact h4
  have z7 : (f .GPR)[7]! = e.j := by xreg; exact h3
  have z6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 Jit.RAX := by xreg; rfl
  have z2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; exact h2
  have zk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have hx : i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 2 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  rw [show n - 5 = n - 6 + 1 by omega]
  iapply (xcj_cs (e := e) (Φ := Φ) (E := E) (k := n - 6) (s := s) (m := Jit.loadStack Jit.RAX k) (r := noRes)
    (a := 0x4103ed#64) (t := 0x40ea70#64) (c := sp - 40) (by simp [xcjCS]) hcfg hrip (by rw [hG1, z4]) (by bv_omega)
    (fun f' hc' hr' hg' => load_stack_spec (by
        refine ⟨hc', hr', ?_, ?_⟩ <;> rw [hg', hG1] <;> simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        · bv_omega
        · exact z7) (by omega)
      (by rw [hg', hG1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact z6)
      (by rw [hg', hG1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact z2)
      (by decide) (by omega) (by omega) (fun _ _ => by omega) (by omega))) $$ Hc HP HW
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ HW
  replace hrip1 : f1 .RIP = 0x4103f2#64 := hrip1
  have gk1 : ∀ i ∈ calleeSaved, (f1 .GPR)[i]! = G0[i]! := fun i hi => by rw [hk1 i hi, hG1, zk i hi]
  have hq0 := (Jit.qgr_loadStack Jit.RAX k).h e.i s
  rw [show n - 6 + 1 = n - 5 by omega]
  iapply (xcj_int2 (s := (Jit.jexec (Jit.loadStack Jit.RAX k) e.i s).2) (Gr := Gr) (k := k) hn hcfg1 hrip1 h41 hsp hal hs8
    (by rw [gk1 3 (by decide)]; exact h3) (by rw [gk1 5 (by decide)]; exact h5)
    (by rw [gk1 12 (by decide)]; exact h12) (by rw [gk1 13 (by decide)]; exact h13)
    (by rw [gk1 14 (by decide)]; exact h14) (by rw [gk1 15 (by decide)]; exact h15) hop ht hk0 hk
    (by omega) (by rw [hq0.2]; exact hF) hpm) $$ Hc HP HW P0 P1 P2 P3 P4 Hr Hk

set_option maxHeartbeats 16000000 in
/-- The bool path after `load_stack` (`0x41039c`): `guard_bool`, `LI T0 V_FALSE`, then `cmp rax, T0`. -/
theorem xcj_bool2 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w0 : BitVec 64} {op t : Nat} {k : Int}
    (hn : 50 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x41039c#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 t) (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 op)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) (hop : op < 256) (ht : t < e.fi.fc.len)
    (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack)
    (hl : s.buf.length + 256 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) (hpm : pm.r = true) :
    ⊢ codeAt 0x4102c0#64 xcjCode -∗ gP e Φ -∗ xgW e (n - 5) (sp - 40) s -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 w0 -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[12]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[13]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.jumpToPcIf (xcjCC op) t) e.i (Jit.jexec (Jit.ALU Jit.ALU_CMP 1 Jit.RAX Jit.T0) e.i (Jit.jexec (Jit.LI Jit.T0 Jit.V_FALSE.toInt) e.i
          (Jit.jexec (Jit.guardBool Jit.RAX k) e.i s).2).2).2).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hms := e.hms
  iintro #Hc #HP HW P0 P1 P2 P3 P4 Hr Hk
  rw [show Jit.ALU Jit.ALU_CMP 1 Jit.RAX Jit.T0 = Jit.emit 0 1 0x39 11 false 0 0 from rfl]
  generalize hG : f .GPR = G0 at *
  have e5 : gpr32 f 5 = BitVec.ofInt 32 k := by unfold gpr32; rw [hG]; exact h5
  xstep Hc
  rw [e5] at hgpr
  xstep Hc
  xstep Hc
  have z4 : (f .GPR)[4]! = sp - 40 := by xreg; exact h4
  have z7 : (f .GPR)[7]! = e.j := by xreg; exact h3
  have z6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 Jit.RAX := by xreg; rfl
  have z2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; generalize BitVec.ofInt 32 k = x; bv_omega
  have zk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have hx : i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 2 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  rw [show n - 5 = n - 6 + 1 by omega]
  iapply (xcj_cs (e := e) (Φ := Φ) (E := E) (k := n - 6) (s := s) (m := Jit.guardBool Jit.RAX k) (r := noRes)
    (a := 0x4103a3#64) (t := 0x40d590#64) (c := sp - 40) (by simp [xcjCS]) hcfg hrip (by rw [hG1, z4]) (by bv_omega)
    (fun f' hc' hr' hg' => guard_bool_spec (by
        refine ⟨hc', hr', ?_, ?_⟩ <;> rw [hg', hG1] <;> simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        · bv_omega
        · exact z7) (by omega)
      (by rw [hg', hG1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact z6)
      (by rw [hg', hG1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact z2)
      (by decide) hk0 hk (by omega))) $$ Hc HP HW
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ HW
  replace hrip1 : f1 .RIP = 0x4103a8#64 := hrip1
  have gk1 : ∀ i ∈ calleeSaved, (f1 .GPR)[i]! = G0[i]! := fun i hi => by rw [hk1 i hi, hG1, zk i hi]
  have hq1 := (Jit.qgr_guardBool Jit.RAX k).h e.i s
  generalize hs0 : (Jit.jexec (Jit.guardBool Jit.RAX k) e.i s).2 = s0 at *
  have hl0 : s0.buf.length ≤ s.buf.length + 44 ∧ s0.fix = s.fix := ⟨by omega, hq1.2⟩
  clear hs0 hq1 hk1 zk z2 z4 z6 z7 hcfg hrip
  have h4a := h41
  have hcfga := hcfg1
  have hripa := hrip1
  clear h41 hcfg1 hrip1
  have gka := gk1
  clear gk1
  generalize hGa : f1 .GPR = Ga at *
  -- LI T0, V_FALSE
  xstep Hc
  xstep Hc
  xstep Hc
  have z4 : (f1 .GPR)[4]! = sp - 40 := by xreg; exact h4a
  have z7 : (f1 .GPR)[7]! = e.j := by xreg; rw [gka 3 (by decide)]; exact h3
  have z6 : (f1 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 11 := by xreg; rfl
  have z2 : (f1 .GPR)[2]! = BitVec.ofInt 64 Jit.V_FALSE.toInt := by xreg; rw [BitVec.ofInt_toInt]; rfl
  have zk : ∀ i ∈ calleeSaved, (f1 .GPR)[i]! = G0[i]! := by
    intro i hi
    have hx : i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 2 := by simp [calleeSaved] at hi; omega
    rw [hgpr, ← gka i hi]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hGb : f1 .GPR = Gb at *
  iapply (xcj_cs (e := e) (Φ := Φ) (E := E) (k := n - 6) (s := s0) (m := Jit.LI Jit.T0 Jit.V_FALSE.toInt)
    (r := noRes) (a := 0x4103ba#64) (t := 0x40c7b0#64) (c := sp - 40) (by simp [xcjCS]) hcfg hrip
    (by rw [hGb, z4]) (by bv_omega)
    (fun f' hc' hr' hg' => li_g (by
      refine ⟨hc', hr', ?_, ?_⟩ <;> rw [hg', hGb] <;> simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      · bv_omega
      · exact z7) (by omega)
      (by rw [hg', hGb]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact z6)
      (by rw [hg', hGb]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact z2)
      (by decide) (by have := @BitVec.le_toInt 64 Jit.V_FALSE; simpa using this)
      (by have := @BitVec.toInt_lt 64 Jit.V_FALSE; simpa using this) (by omega))) $$ Hc HP HW
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ HW
  replace hrip2 : f2 .RIP = 0x4103bf#64 := hrip2
  have gk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => by rw [hk2 i hi, hGb, zk i hi]
  have hq2 := (Jit.qgr_LI Jit.T0 Jit.V_FALSE.toInt).h e.i s0
  generalize hs1 : (Jit.jexec (Jit.LI Jit.T0 Jit.V_FALSE.toInt) e.i s0).2 = s1 at *
  have hl1 : s1.buf.length ≤ s.buf.length + 58 ∧ s1.fix = s.fix := ⟨by omega, by rw [hq2.2, hl0.2]⟩
  clear hs1 hq2 hk2 zk z2 z4 z6 z7 hcfg hrip hl0 gka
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
  xstep Hc with Q1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 64) v0, show sp - 64 = sp - 40 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x4103e0#64 := ⟨_, rfl⟩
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
    (pfx := 0) (w := 1) (opc := 0x39) (reg := 11) (rm := 0) (mem := false) (disp := 0) hce (by omega)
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
  generalize hs2 : (Jit.jexec (Jit.emit 0 1 0x39 11 false 0 0) e.i s1).2 = s2 at *
  have hl2 : s2.buf.length ≤ s1.buf.length + 10 ∧ s2.fix = s1.fix := by
    have := (Jit.qgr_emit 0 1 0x39 11 false 0 0).h e.i s1; rw [← hs2]; exact this
  clear hs2
  generalize hG3 : f3 .GPR = G3 at *
  -- pop %rcx; pop %rsi
  rw [ptsN_eq_bytes 8 (sp - 56) (0 : BitVec 64), ptsN_eq_bytes 8 (sp - 48) (0 : BitVec 64)]
  xstep Hc with Q1 (v := (0 : BitVec 64))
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
    (by rw [hk3 3 (by decide)]; exact h3) (by rw [hk3 12 (by decide)]; exact h12)
    (by rw [hk3 13 (by decide)]; exact h13) (by rw [hk3 14 (by decide)]; exact h14)
    (by rw [hk3 15 (by decide)]; exact h15) hop ht
    (by omega) (by rw [hl2.2, hl1.2]; exact hF) hpm) $$ Hc HP HW P0 P1 P2 P3 P4 Hr Hk

set_option maxHeartbeats 16000000 in
/-- The bool path `0x410390`: `load_stack` (`rax`), then `xcj_bool2`. -/
theorem xcj_bool {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w0 : BitVec 64} {op t : Nat} {k : Int}
    (hn : 50 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x410390#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 t) (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 op)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) (hop : op < 256) (ht : t < e.fi.fc.len)
    (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack)
    (hl : s.buf.length + 512 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) (hpm : pm.r = true) :
    ⊢ codeAt 0x4102c0#64 xcjCode -∗ gP e Φ -∗ xgW e (n - 5) (sp - 40) s -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 w0 -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[12]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[13]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.jumpToPcIf (xcjCC op) t) e.i (Jit.jexec (do
          Jit.loadStack Jit.RAX k
          Jit.guardBool Jit.RAX k
          Jit.LI Jit.T0 Jit.V_FALSE.toInt
          Jit.ALU Jit.ALU_CMP 1 Jit.RAX Jit.T0) e.i s).2).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hms := e.hms
  iintro #Hc #HP HW P0 P1 P2 P3 P4 Hr Hk
  simp only [Jit.jexec_bind]
  generalize hG : f .GPR = G0 at *
  have e5 : gpr32 f 5 = BitVec.ofInt 32 k := by unfold gpr32; rw [hG]; exact h5
  xstep Hc
  rw [e5] at hgpr
  xstep Hc
  xstep Hc
  have z4 : (f .GPR)[4]! = sp - 40 := by xreg; exact h4
  have z7 : (f .GPR)[7]! = e.j := by xreg; exact h3
  have z6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 Jit.RAX := by xreg; rfl
  have z2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; generalize BitVec.ofInt 32 k = x; bv_omega
  have zk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have hx : i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 2 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  rw [show n - 5 = n - 6 + 1 by omega]
  iapply (xcj_cs (e := e) (Φ := Φ) (E := E) (k := n - 6) (s := s) (m := Jit.loadStack Jit.RAX k) (r := noRes)
    (a := 0x410397#64) (t := 0x40ea70#64) (c := sp - 40) (by simp [xcjCS]) hcfg hrip (by rw [hG1, z4]) (by bv_omega)
    (fun f' hc' hr' hg' => load_stack_spec (by
        refine ⟨hc', hr', ?_, ?_⟩ <;> rw [hg', hG1] <;> simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        · bv_omega
        · exact z7) (by omega)
      (by rw [hg', hG1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact z6)
      (by rw [hg', hG1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact z2)
      (by decide) (by omega) (by omega) (fun _ _ => by omega) (by omega))) $$ Hc HP HW
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ HW
  replace hrip1 : f1 .RIP = 0x41039c#64 := hrip1
  have gk1 : ∀ i ∈ calleeSaved, (f1 .GPR)[i]! = G0[i]! := fun i hi => by rw [hk1 i hi, hG1, zk i hi]
  have hq0 := (Jit.qgr_loadStack Jit.RAX k).h e.i s
  rw [show n - 6 + 1 = n - 5 by omega]
  iapply (xcj_bool2 (s := (Jit.jexec (Jit.loadStack Jit.RAX k) e.i s).2) (Gr := Gr) (k := k) hn hcfg1 hrip1 h41 hsp hal hs8
    (by rw [gk1 3 (by decide)]; exact h3) (by rw [gk1 5 (by decide)]; exact h5)
    (by rw [gk1 12 (by decide)]; exact h12) (by rw [gk1 13 (by decide)]; exact h13)
    (by rw [gk1 14 (by decide)]; exact h14) (by rw [gk1 15 (by decide)]; exact h15) hop ht hk0 hk
    (by omega) (by rw [hq0.2]; exact hF) hpm) $$ Hc HP HW P0 P1 P2 P3 P4 Hr Hk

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

set_option hygiene false in
macro "xcjz" : tactic => `(tactic|
  (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
   generalize BitVec.ofInt 32 (d - 1) = x; bv_omega))

/-- The `fn` field and the feedback bytes (`fn->feedback`) in the state. -/
theorem vsarith_cj_fnfb {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ptsN e.j (.own 1) rwPerm 8 e.fp ∗ bytesQ e.fi.fbP (.own 1) rwPerm e.i.fb ∗
      (ptsN e.j (.own 1) rwPerm 8 e.fp -∗ bytesQ e.fi.fbP (.own 1) rwPerm e.i.fb -∗ xgW e n sp s) := by
  unfold xgW xgR
  iintro ⟨%hk, Hs, Hos, HS, Hfn, HL, Hfb, HV, %ht⟩
  iframe Hfn Hfb
  iintro Hfn Hfb
  iframe Hs Hos HS Hfn HL Hfb HV
  isplitr <;> ipureintro <;> assumption

theorem vsarith_cj_codeP {e : XGEnv} {Φ : Byte → IP} :
    gP e Φ ⊢ ptsN (e.fp + 32#64) .discard rwPerm 8 e.fi.codeP := by
  refine gP_fn.trans ?_
  unfold fnRo
  iintro ⟨-, -, -, -, Hp, -⟩
  iexact Hp

theorem vsarith_cj_fbP {e : XGEnv} {Φ : Byte → IP} :
    gP e Φ ⊢ ptsN (e.fp + 80#64) .discard rwPerm 8 e.fi.fbP := by
  refine gP_fn.trans ?_
  unfold fnRo
  iintro ⟨-, -, -, -, -, -, -, -, -, -, Hp, -⟩
  iexact Hp

theorem vsarith_cj_code {e : XGEnv} {Φ : Byte → IP} :
    gP e Φ ⊢ bytesQ e.fi.codeP .discard rwPerm e.fi.fc.code := by
  refine gP_fn.trans ?_
  unfold fnRo
  iintro ⟨-, -, -, -, -, -, -, -, -, -, -, Hp, -⟩
  iexact Hp

-- MAIN
set_option maxHeartbeats 16000000 in
spec_holds gen_cond_jump_spec := by
  unfold XGSpec XGSpecR
  rw [xcj_m]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x4102c0#64 := hc.rip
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
  ihave #Hcp := (vsarith_cj_codeP.trans (show ptsN (e.fp + 32#64) .discard rwPerm 8 e.fi.codeP ⊢
      bytesQ (e.fp + 32#64) .discard rwPerm (bytesOf 8 e.fi.codeP) by rw [ptsN_eq_bytes])) $$ HP
  ihave #Hfp := (vsarith_cj_fbP.trans (show ptsN (e.fp + 80#64) .discard rwPerm 8 e.fi.fbP ⊢
      bytesQ (e.fp + 80#64) .discard rwPerm (bytesOf 8 e.fi.fbP) by rw [ptsN_eq_bytes])) $$ HP
  ihave #Hcd := vsarith_cj_code $$ HP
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
  -- push r13; mov %edx,%r13d; mov %esi,%edx
  rw [ptsN_eq_bytes 8 (sp - 8) w5]
  xstep Hc with P5 writes (bytesOf 8 Gr[13]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  have e2 : gpr32 f 2 = BitVec.ofNat 32 op := by unfold gpr32; xreg; exact h2
  xstep Hc
  rw [e2] at hgpr
  have e6 : gpr32 f 6 = BitVec.ofNat 32 pc := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6] at hgpr
  -- push r12; mov %r8d,%r12d
  rw [ptsN_eq_bytes 8 (sp - 16) w4, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P4 writes (bytesOf 8 Gr[12]!)
  all_goals try (xreg; done)
  all_goals try mside
  have e8 : gpr32 f 8 = BitVec.ofNat 32 t := by unfold gpr32; xreg; exact h8
  xstep Hc
  rw [e8] at hgpr
  -- push rbp; lea -1(%rcx),%ebp; push rbx; mov %rdi,%rbx; sub $8,%rsp
  rw [ptsN_eq_bytes 8 (sp - 24) w3, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P3 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; done)
  all_goals try mside
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 32) w2, show sp - 32 = sp - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  xstep Hc
  xstep Hc
  -- mov (%rdi),%rax; mov 0x50(%rax),%rcx; mov 0x20(%rax),%rdi; mov %rcx,%rsi
  ihave ⟨Hfn, Hfb, HWc⟩ := vsarith_cj_fnfb $$ HW
  rw [ptsN_eq_bytes 8 e.j e.fp]
  xstep Hc with Hfn (v := e.fp)
  all_goals try (xreg; rw [h7]; done)
  all_goals try (rw [h7])
  all_goals try pside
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
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4102eb#64 := ⟨_, rfl⟩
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
  have r12 : (f2 .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofNat 32 t) := by
    rw [hP 12 (by decide) (by decide) (by decide) (by decide) (by decide)]; xreg
  have r13 : (f2 .GPR)[13]! = BitVec.setWidth 64 (BitVec.ofNat 32 op) := by
    rw [hP 13 (by decide) (by decide) (by decide) (by decide) (by decide)]; xreg
  have r14 : (f2 .GPR)[14]! = Gr[14]! := by
    rw [hP 14 (by decide) (by decide) (by decide) (by decide) (by decide)]; xreg
  have r15 : (f2 .GPR)[15]! = Gr[15]! := by
    rw [hP 15 (by decide) (by decide) (by decide) (by decide) (by decide)]; xreg
  replace h42 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; bv_omega
  clear hP hpres hk2 hgpr h4c h7c h6c h2c hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  rw [show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega,
    show sp - 8 - 8 - 8 = sp - 24 by bv_omega, show sp - 8 - 8 = sp - 16 by bv_omega]
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P4 := ptsN_of_bytes $$ P4
  ihave P5 := ptsN_of_bytes $$ P5
  have hS := vsarith_cj_strategy_lt e.i pc
  have hk0 : 0 ≤ d - 1 := by omega
  have hk : d - 1 < e.fi.fc.maxStack := by omega
  have hl1 : s.buf.length + 512 < 2 ^ 29 := by omega
  have g5 : BitVec.setWidth 32 G2[5]! = BitVec.ofInt 32 (d - 1) := by
    rw [r5]; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega
  have g12 : BitVec.setWidth 32 G2[12]! = BitVec.ofNat 32 t := by
    rw [r12]; generalize BitVec.ofNat 32 t = x; bv_omega
  have g13 : BitVec.setWidth 32 G2[13]! = BitVec.ofNat 32 op := by
    rw [r13]; generalize BitVec.ofNat 32 op = x; bv_omega
  have g0 : gpr32 f2 0 = BitVec.ofNat 32 (Jit.strategy e.i pc) := by unfold gpr32; rw [hG2]; exact hst0
  have hst0' : BitVec.setWidth 32 G2[0]! = BitVec.ofNat 32 (Jit.strategy e.i pc) := hst0
  rw [show n - 6 + 1 = n - 5 by omega]
  unfold xcjMid
  -- cmp $3,%eax; je
  xstep Hc
  rw [g0] at hzf
  xstep Hc
  split at hrip
  · rename_i hb
    rw [xcj_s _ 3 hS (by decide)] at hb
    have hb' : Jit.strategy e.i pc = Jit.S_BOOL := hb
    simp only [hb', true_or, if_true, ↓reduceIte]
    iapply (xcj_bool (f := f2) (s := s) (Gr := Gr) (k := d - 1) hn hcfg hrip (by rw [hgpr, h42]) hsp hal hn8
      (by rw [hgpr, r3]) (by rw [hgpr]; exact g5) (by rw [hgpr]; exact g12) (by rw [hgpr]; exact g13)
      (by rw [hgpr, r14]) (by rw [hgpr, r15]) hop ht hk0 hk hl1 hF hpm) $$ Hc HP HW P1 P2 P3 P4 P5 Hr Hk
  rename_i hb
  rw [xcj_s _ 3 hS (by decide)] at hb
  -- mov 0x140(%rbx),%rcx; movslq %ebp,%rdx; cmpb $3,(%rcx,%rdx,1); je
  obtain ⟨kn, hkn⟩ : ∃ kn : Nat, (kn : Int) = d - 1 := ⟨(d - 1).toNat, by omega⟩
  have hkt : (d - 1).toNat = kn := by omega
  rw [hkt]
  ihave ⟨%htl, HT, HWt⟩ := xgW_types $$ HW
  unfold xjTypes
  ihave ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩ := HT
  rw [ptsN_eq_bytes 8 (e.j + 320#64) ps]
  xstep Hc with Pps (v := ps)
  all_goals try (xcjr r3; done)
  all_goals try (rw [r3])
  all_goals try pside
  have e5 : gpr32 f2 5 = BitVec.ofNat 32 kn := by
    unfold gpr32; xreg; rw [g5, ← hkn, BitVec.ofInt_natCast]
  xstep Hc
  rw [e5, cs_sext_ofNat (by omega)] at hgpr
  have hks : kn < s.stype.length := by rw [htl.1, hfc]; omega
  ihave ⟨Pk, Ms⟩ := xg_mset8 (k := kn) (by simp; omega) $$ Ms
  rw [ptsN_eq_bytes 1 (ps + BitVec.ofNat 64 kn) _]
  xstep Hc with Pk (v := ((s.stype.map (BitVec.ofNat 8))[kn]'(by simp; omega) : BitVec (8 * 1)))
  all_goals try (xreg; done)
  all_goals try pside
  ihave Pk := ptsN_of_bytes $$ Pk
  ihave Ms := Ms $$ Pk
  rw [List.set_getElem_self]
  ihave Pps := ptsN_of_bytes $$ Pps
  ihave HW := HWt $$ %s.stype %s.ssrc %s.ltype %⟨rfl, rfl, rfl⟩ [Pps Ppq Ppl Ms Mq Ml]
  · iexists ps; iexists pq; iexists pl
    isplitr
    · ipureintro; exact hinv
    iframe Pps Ppq Ppl Ms Mq Ml
  ihave HW := (xgW_congr (s' := s) rfl rfl) $$ HW
  have hvt : (s.stype.map (BitVec.ofNat 8))[kn]'(by simp; omega) = BitVec.ofNat 8 (s.stype[kn]'hks) := by
    simp
  have hlt : s.stype[kn]'hks < 256 := hinv.2.2.2.2.1 _ (List.getElem_mem hks)
  have hgd : s.stype.getD kn 0 = s.stype[kn]'hks := by simp [List.getD_eq_getElem?_getD, hks]
  rw [hvt] at hzf
  xstep Hc
  split at hrip
  · rename_i hb2
    rw [xcj_b8 _ hlt] at hb2
    have hb' : s.stype.getD kn 0 = Jit.AT_BOOL := by rw [hgd]; exact hb2
    simp only [hb', _root_.or_true, if_true, ↓reduceIte]
    iapply (xcj_bool (f := f2) (s := s) (Gr := Gr) (k := d - 1) hn hcfg hrip (by xcjr h42) hsp hal hn8
      (by xcjr r3) (by xcjr g5) (by xcjr g12) (by xcjr g13)
      (by xcjr r14) (by xcjr r15) hop ht hk0 hk hl1 hF hpm) $$ Hc HP HW P1 P2 P3 P4 P5 Hr Hk
  rename_i hb2
  rw [xcj_b8 _ hlt] at hb2
  have e1 : (Jit.strategy e.i pc = Jit.S_BOOL) ↔ False := ⟨hb, False.elim⟩
  have e2 : (s.stype.getD kn 0 = Jit.AT_BOOL) ↔ False := ⟨fun h => hb2 (hgd ▸ h), False.elim⟩
  -- mov %ebp,%edx; cmp $1,%eax; je
  have g5' : gpr32 f2 5 = BitVec.ofInt 32 (d - 1) := by unfold gpr32; xcjr g5
  xstep Hc
  rw [g5'] at hgpr
  have g0' : gpr32 f2 0 = BitVec.ofNat 32 (Jit.strategy e.i pc) := by unfold gpr32; xcjr hst0'
  xstep Hc
  rw [g0'] at hzf
  xstep Hc
  split at hrip
  · rename_i hb3
    rw [xcj_s _ 1 hS (by decide)] at hb3
    have e3 : (Jit.strategy e.i pc = Jit.S_INT) ↔ True := ⟨fun _ => trivial, fun _ => hb3⟩
    simp only [e1, e2, e3, _root_.or_false, _root_.false_or, if_false, if_true, ↓reduceIte]
    iapply (xcj_int (f := f2) (s := s) (Gr := Gr) (k := d - 1) hn hcfg hrip (by xcjr h42) hsp hal hn8
      (by xcjr r3) (by xcjz) (by xcjr g5) (by xcjr g12) (by xcjr g13)
      (by xcjr r14) (by xcjr r15) hop ht hk0 hk hl1 hF hpm) $$ Hc HP HW P1 P2 P3 P4 P5 Hr Hk
  rename_i hb3
  rw [xcj_s _ 1 hS (by decide)] at hb3
  have e3 : (Jit.strategy e.i pc = Jit.S_INT) ↔ False := ⟨hb3, False.elim⟩
  simp only [e1, e2, e3, _root_.or_false, _root_.false_or, if_false, if_true, ↓reduceIte]
  iapply (xcj_gen (f := f2) (s := s) (Gr := Gr) (k := d - 1) hn hcfg hrip (by xcjr h42) hsp hal hn8
    (by xcjr r3) (by xcjz) (by xcjr g12) (by xcjr g13)
    (by xcjr r14) (by xcjr r15) hop ht hk0 hk hl1 hF hpm) $$ Hc HP HW P1 P2 P3 P4 P5 Hr Hk

end SafeJIT.X86.Sep
