import SafeJIT.X86.Jit.XG.GenInsn

/-! `gen_insn`: the register moves before the generator calls of the cases. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `mov %esi,%edx; mov %ebx,%esi; call` (code, call site, callee). -/
def xginsDpc : List (Addr × Addr × Addr) :=
  [(0x41126a#64, 0x41126e#64, &gen_get_elem#64), (0x41127a#64, 0x41127e#64, &gen_set_elem#64),
   (0x411228#64, 0x41122c#64, &gen_get_length#64), (0x41116c#64, 0x411170#64, &gen_obj_op#64)]

set_option maxHeartbeats 16000000 in
theorem xgins_dpc {α} {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra T c X : Addr} {dq : DFrac} {pm : Perm} {m : Jit.JM α}
    {r : α → Regs → Prop} {R : Nat × Jit.JS} {pc : Nat} {d : Int}
    (hT : (T, c, X) ∈ xginsDpc) (hn : 8 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = T) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (h15 : (f .GPR)[15]! = Gr[15]!) (hpm : pm.r = true)
    (h3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 pc) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 d)
    (h7 : (f .GPR)[7]! = e.j)
    (ht : R = (0, (Jit.jexec m e.i s).2))
    (hS : ∀ f1 : Regs, Cfg f1 → f1 .RIP = X → (f1 .GPR)[4]! = sp - 64 → (f1 .GPR)[7]! = e.j →
      (f1 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc →
      (f1 .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d → ⊢ XGSpec e Φ E (n - 8) f1 s m r) :
    ⊢ codeAt 0x411100#64 xginsCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      xginsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes R.1 f'⌝ ∗ xgW e n sp R.2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Hf
  generalize hG : f .GPR = G0 at *
  simp only [xginsDpc, List.mem_cons, List.mem_nil_iff, _root_.or_false, Prod.mk.injEq] at hT
  have hcX : (c, X) ∈ xginsCalls := by
    rcases hT with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> simp [xginsCalls]
  rcases hT with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    have e6 : gpr32 f 6 = BitVec.ofInt 32 d := by unfold gpr32; rw [hG]; exact h6
    xstep Hc
    rw [e6] at hgpr
    have e3 : gpr32 f 3 = BitVec.ofNat 32 pc := by unfold gpr32; xreg; exact h3
    xstep Hc
    rw [e3] at hgpr
    iapply (xgins_call hcX hn hcfg hrip (by xreg; exact h4) hsp hs8
      (by xreg; exact h15) hpm ht ?_) $$ Hc HP HW Hf
    intro f1 hc1 hr1 h41 hk1
    refine hS f1 hc1 hr1 h41 (by rw [hk1 7 (by decide)]; xreg; exact h7) ?_ ?_
    · rw [hk1 6 (by decide)]; xreg; exact xgins_w32 _
    · rw [hk1 2 (by decide)]; xreg; exact xgins_w32 _

/-- `mov %esi,%ecx; mov %ebx,%esi; call` (code, call site, callee). -/
def xginsEcx : List (Addr × Addr × Addr) :=
  [(0x411204#64, 0x411208#64, &gen_cond_jump#64), (0x411218#64, 0x41121c#64, &gen_unop#64)]

set_option maxHeartbeats 16000000 in
theorem xgins_ecx {α} {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra T c X : Addr} {dq : DFrac} {pm : Perm} {m : Jit.JM α}
    {r : α → Regs → Prop} {R : Nat × Jit.JS} {pc : Nat} {d : Int}
    (hT : (T, c, X) ∈ xginsEcx) (hn : 8 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = T) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (h15 : (f .GPR)[15]! = Gr[15]!) (hpm : pm.r = true)
    (h3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 pc) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 d)
    (ht : R = (0, (Jit.jexec m e.i s).2))
    (hS : ∀ f1 : Regs, Cfg f1 → f1 .RIP = X → (f1 .GPR)[4]! = sp - 64 →
      (∀ i, i ≠ 1 → i ≠ 4 → i ≠ 6 → (f1 .GPR)[i]! = (f .GPR)[i]!) →
      (f1 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc →
      (f1 .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 d → ⊢ XGSpec e Φ E (n - 8) f1 s m r) :
    ⊢ codeAt 0x411100#64 xginsCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      xginsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes R.1 f'⌝ ∗ xgW e n sp R.2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Hf
  generalize hG : f .GPR = G0 at *
  simp only [xginsEcx, List.mem_cons, List.mem_nil_iff, _root_.or_false, Prod.mk.injEq] at hT
  have hcX : (c, X) ∈ xginsCalls := by
    rcases hT with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> simp [xginsCalls]
  rcases hT with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    have e6 : gpr32 f 6 = BitVec.ofInt 32 d := by unfold gpr32; rw [hG]; exact h6
    xstep Hc
    rw [e6] at hgpr
    have e3 : gpr32 f 3 = BitVec.ofNat 32 pc := by unfold gpr32; xreg; exact h3
    xstep Hc
    rw [e3] at hgpr
    iapply (xgins_call hcX hn hcfg hrip (by xreg; exact h4) hsp hs8
      (by xreg; exact h15) hpm ht ?_) $$ Hc HP HW Hf
    intro f1 hc1 hr1 h41 hk1
    refine hS f1 hc1 hr1 h41 ?_ ?_ ?_
    · intro i i1 i4 i6
      rw [hk1 i i4, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    · rw [hk1 6 (by decide)]; xreg; exact xgins_w32 _
    · rw [hk1 1 (by decide)]; xreg; exact xgins_w32 _

/-- `mov $-1,%esi; call` (code, call site, callee). -/
def xginsM1 : List (Addr × Addr × Addr) :=
  [(0x411180#64, 0x411185#64, &deopt_if#64), (0x4112b3#64, 0x4112b8#64, &jump_to_pc_if#64)]

set_option maxHeartbeats 16000000 in
theorem xgins_m1 {α} {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra T c X : Addr} {dq : DFrac} {pm : Perm} {m : Jit.JM α}
    {r : α → Regs → Prop} {R : Nat × Jit.JS}
    (hT : (T, c, X) ∈ xginsM1) (hn : 8 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = T) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (h15 : (f .GPR)[15]! = Gr[15]!) (hpm : pm.r = true)
    (ht : R = (0, (Jit.jexec m e.i s).2))
    (hS : ∀ f1 : Regs, Cfg f1 → f1 .RIP = X → (f1 .GPR)[4]! = sp - 64 →
      (∀ i, i ≠ 4 → i ≠ 6 → (f1 .GPR)[i]! = (f .GPR)[i]!) →
      (f1 .GPR)[6]!.setWidth 32 = 0xffffffff#32 → ⊢ XGSpec e Φ E (n - 8) f1 s m r) :
    ⊢ codeAt 0x411100#64 xginsCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      xginsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes R.1 f'⌝ ∗ xgW e n sp R.2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Hf
  generalize hG : f .GPR = G0 at *
  simp only [xginsM1, List.mem_cons, List.mem_nil_iff, _root_.or_false, Prod.mk.injEq] at hT
  have hcX : (c, X) ∈ xginsCalls := by
    rcases hT with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> simp [xginsCalls]
  rcases hT with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    xstep Hc
    iapply (xgins_call hcX hn hcfg hrip (by xreg; exact h4) hsp hs8
      (by xreg; exact h15) hpm ht ?_) $$ Hc HP HW Hf
    intro f1 hc1 hr1 h41 hk1
    refine hS f1 hc1 hr1 h41 ?_ ?_
    · intro i i4 i6
      rw [hk1 i i4, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    · rw [hk1 6 (by decide)]; xreg; rfl

theorem xgins_code_1 {p : Addr} {fi : FnInfo} {i : Nat} (h : i < fi.fc.len) :
    fnRo p fi ⊢ bytesQ (fi.codeP + BitVec.ofNat 64 i) .discard rwPerm
      (bytesOf 1 (fi.fc.code.getD i 0)) := by
  iintro #Hf
  ihave #H := xgins_code_c h $$ Hf
  ihave H1 := cell_ptsN1 $$ H
  rw [← ptsN_eq_bytes]
  iexact H1

set_option maxHeartbeats 16000000 in
/-- `JMP_IF_FALSE`/`JMP_IF_TRUE` (`0x411200`): `movzwl (%rcx),%r8d`, then `xgins_ecx`. -/
theorem xgins_cond {α} {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {m : Jit.JM α}
    {r : α → Regs → Prop} {R : Nat × Jit.JS} {pc op : Nat} {d : Int}
    (hn : 8 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x411200#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (h15 : (f .GPR)[15]! = Gr[15]!) (hpm : pm.r = true)
    (h1 : (f .GPR)[1]! = e.fi.codeP + BitVec.ofNat 64 (pc + 1))
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 op)
    (h3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 pc) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 d)
    (h7 : (f .GPR)[7]! = e.j) (hpc : pc + 2 < e.fi.fc.len)
    (ht : R = (0, (Jit.jexec m e.i s).2))
    (hS : ∀ f1 : Regs, Cfg f1 → f1 .RIP = &gen_cond_jump#64 → (f1 .GPR)[4]! = sp - 64 → (f1 .GPR)[7]! = e.j →
      (f1 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc → (f1 .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 op →
      (f1 .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 d →
      (f1 .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 (e.fi.fc.u16 (pc + 1)) → ⊢ XGSpec e Φ E (n - 8) f1 s m r) :
    ⊢ codeAt 0x411100#64 xginsCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      xginsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes R.1 f'⌝ ∗ xgW e n sp R.2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Hf
  ihave #Hfn := gP_fn $$ HP
  ihave #Hu := xgins_code_u16 (i := pc + 1) (by omega) $$ Hfn
  have hu : e.fi.fc.u16 (pc + 1) < 2 ^ 16 := by
    unfold FnCode.u16 FnCode.byte
    have := (e.fi.fc.code.getD (pc + 1) 0).isLt; have := (e.fi.fc.code.getD (pc + 1 + 1) 0).isLt; omega
  generalize hG : f .GPR = G0 at *
  xstep Hc with Hu (v := BitVec.ofNat 16 (e.fi.fc.u16 (pc + 1)))
  all_goals try (rw [h1])
  all_goals try pside
  iapply (xgins_ecx (T := 0x411204#64) (c := 0x411208#64) (X := &gen_cond_jump#64) (by simp [xginsEcx]) hn hcfg hrip (by xreg; exact h4) hsp hs8
    (by xreg; exact h15) hpm (by xreg; exact h3) (by xreg; exact h6) ht ?_) $$ Hc HP HW Hf
  intro f1 hc1 hr1 h41 hk1 g6 g1
  refine hS f1 hc1 hr1 h41 (by rw [hk1 7 (by decide) (by decide) (by decide)]; xreg; exact h7) g6
    (by rw [hk1 2 (by decide) (by decide) (by decide)]; xreg; exact h2) g1 ?_
  rw [hk1 8 (by decide) (by decide) (by decide)]; xreg; exact xgins_zx16 _ hu

set_option maxHeartbeats 16000000 in
/-- `JMP` (`0x4112b0`): `movzwl (%rcx),%edx`, then `xgins_m1`. -/
theorem xgins_jmp {α} {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {m : Jit.JM α}
    {r : α → Regs → Prop} {R : Nat × Jit.JS} {pc : Nat}
    (hn : 8 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x4112b0#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (h15 : (f .GPR)[15]! = Gr[15]!) (hpm : pm.r = true)
    (h1 : (f .GPR)[1]! = e.fi.codeP + BitVec.ofNat 64 (pc + 1))
    (h7 : (f .GPR)[7]! = e.j) (hpc : pc + 2 < e.fi.fc.len)
    (ht : R = (0, (Jit.jexec m e.i s).2))
    (hS : ∀ f1 : Regs, Cfg f1 → f1 .RIP = &jump_to_pc_if#64 → (f1 .GPR)[4]! = sp - 64 → (f1 .GPR)[7]! = e.j →
      (f1 .GPR)[6]!.setWidth 32 = 0xffffffff#32 →
      (f1 .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 (e.fi.fc.u16 (pc + 1)) → ⊢ XGSpec e Φ E (n - 8) f1 s m r) :
    ⊢ codeAt 0x411100#64 xginsCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      xginsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes R.1 f'⌝ ∗ xgW e n sp R.2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Hf
  ihave #Hfn := gP_fn $$ HP
  ihave #Hu := xgins_code_u16 (i := pc + 1) (by omega) $$ Hfn
  have hu : e.fi.fc.u16 (pc + 1) < 2 ^ 16 := by
    unfold FnCode.u16 FnCode.byte
    have := (e.fi.fc.code.getD (pc + 1) 0).isLt; have := (e.fi.fc.code.getD (pc + 1 + 1) 0).isLt; omega
  generalize hG : f .GPR = G0 at *
  xstep Hc with Hu (v := BitVec.ofNat 16 (e.fi.fc.u16 (pc + 1)))
  all_goals try (rw [h1])
  all_goals try pside
  iapply (xgins_m1 (T := 0x4112b3#64) (c := 0x4112b8#64) (X := &jump_to_pc_if#64) (by simp [xginsM1]) hn hcfg hrip (by xreg; exact h4) hsp hs8
    (by xreg; exact h15) hpm ht ?_) $$ Hc HP HW Hf
  intro f1 hc1 hr1 h41 hk1 g6
  refine hS f1 hc1 hr1 h41 (by rw [hk1 7 (by decide) (by decide)]; xreg; exact h7) g6 ?_
  rw [hk1 2 (by decide) (by decide)]; xreg; exact xgins_zx16 _ hu

theorem xgins_zx8 (b : Byte) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (b : BitVec (8 * 1)))) = BitVec.ofNat 32 b.toNat := by
  apply BitVec.eq_of_toNat_eq; simp

set_option maxHeartbeats 16000000 in
/-- `CALL` (`0x4112e3`): `movzbl (%rcx),%eax; mov %esi,%edx; mov %eax,%esi; call gen_call`. -/
theorem xgins_callop {α} {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {m : Jit.JM α}
    {r : α → Regs → Prop} {R : Nat × Jit.JS} {pc : Nat} {d : Int}
    (hn : 8 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x4112e3#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (h15 : (f .GPR)[15]! = Gr[15]!) (hpm : pm.r = true)
    (h1 : (f .GPR)[1]! = e.fi.codeP + BitVec.ofNat 64 (pc + 1)) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 d)
    (h7 : (f .GPR)[7]! = e.j) (hpc : pc + 1 < e.fi.fc.len)
    (ht : R = (0, (Jit.jexec m e.i s).2))
    (hS : ∀ f1 : Regs, Cfg f1 → f1 .RIP = &gen_call#64 → (f1 .GPR)[4]! = sp - 64 → (f1 .GPR)[7]! = e.j →
      (f1 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 (e.fi.fc.byte (pc + 1)) →
      (f1 .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d → ⊢ XGSpec e Φ E (n - 8) f1 s m r) :
    ⊢ codeAt 0x411100#64 xginsCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      xginsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes R.1 f'⌝ ∗ xgW e n sp R.2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Hf
  ihave #Hfn := gP_fn $$ HP
  ihave #Hu := xgins_code_1 (i := pc + 1) hpc $$ Hfn
  generalize hG : f .GPR = G0 at *
  xstep Hc with Hu (v := e.fi.fc.code.getD (pc + 1) 0)
  all_goals try (rw [h1])
  all_goals try pside
  have e6 : gpr32 f 6 = BitVec.ofInt 32 d := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6] at hgpr
  have e0 : gpr32 f 0 = BitVec.ofNat 32 (e.fi.fc.byte (pc + 1)) := by
    unfold gpr32 FnCode.byte; xreg; exact xgins_zx8 _
  xstep Hc
  rw [e0] at hgpr
  iapply (xgins_call (c := 0x4112ea#64) (X := &gen_call#64) (by simp [xginsCalls]) hn hcfg hrip (by xreg; exact h4) hsp hs8
    (by xreg; exact h15) hpm ht ?_) $$ Hc HP HW Hf
  intro f1 hc1 hr1 h41 hk1
  refine hS f1 hc1 hr1 h41 (by rw [hk1 7 (by decide)]; xreg; exact h7) ?_ ?_
  · rw [hk1 6 (by decide)]; xreg; exact xgins_w32 _
  · rw [hk1 2 (by decide)]; xreg; exact xgins_w32 _

set_option maxHeartbeats 16000000 in
/-- The binary operations without a fused branch (`0x4111e0`): `mov %esi,%ecx; xor %r9d,%r9d;
mov $-1,%r8d; mov %ebx,%esi; call gen_binop`. -/
theorem xgins_binN {α} {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {m : Jit.JM α}
    {r : α → Regs → Prop} {R : Nat × Jit.JS} {pc op : Nat} {d : Int}
    (hn : 8 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x4111e0#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (h15 : (f .GPR)[15]! = Gr[15]!) (hpm : pm.r = true)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 op)
    (h3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 pc) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 d)
    (h7 : (f .GPR)[7]! = e.j)
    (ht : R = (0, (Jit.jexec m e.i s).2))
    (hS : ∀ f1 : Regs, Cfg f1 → f1 .RIP = &gen_binop#64 → (f1 .GPR)[4]! = sp - 64 → (f1 .GPR)[7]! = e.j →
      (f1 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc → (f1 .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 op →
      (f1 .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 d → (f1 .GPR)[8]!.setWidth 32 = 0xffffffff#32 →
      ⊢ XGSpec e Φ E (n - 8) f1 s m r) :
    ⊢ codeAt 0x411100#64 xginsCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      xginsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes R.1 f'⌝ ∗ xgW e n sp R.2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Hf
  generalize hG : f .GPR = G0 at *
  have e6 : gpr32 f 6 = BitVec.ofInt 32 d := by unfold gpr32; rw [hG]; exact h6
  xstep Hc
  rw [e6] at hgpr
  xstep Hc
  xstep Hc
  have e3 : gpr32 f 3 = BitVec.ofNat 32 pc := by unfold gpr32; xreg; exact h3
  xstep Hc
  rw [e3] at hgpr
  iapply (xgins_call (c := 0x4111ed#64) (X := &gen_binop#64) (by simp [xginsCalls]) hn hcfg hrip (by xreg; exact h4) hsp hs8
    (by xreg; exact h15) hpm ht ?_) $$ Hc HP HW Hf
  intro f1 hc1 hr1 h41 hk1
  refine hS f1 hc1 hr1 h41 (by rw [hk1 7 (by decide)]; xreg; exact h7) ?_
    (by rw [hk1 2 (by decide)]; xreg; exact h2) ?_ ?_
  · rw [hk1 6 (by decide)]; xreg; exact xgins_w32 _
  · rw [hk1 1 (by decide)]; xreg; exact xgins_w32 _
  · rw [hk1 8 (by decide)]; xreg; rfl

theorem xgins_sh3 (u : Nat) (h : u < 2 ^ 16) :
    BitVec.setWidth 64 (BitVec.ofNat 16 u) <<< 3#2 = BitVec.ofNat 64 (8 * u) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

set_option maxHeartbeats 16000000 in
/-- `CONST` (`0x4112f6`): `movzwl (%rcx),%edx; mov 0x30(%rax),%rax; mov (%rax,%rdx,8),%rax;
mov %esi,%edx; mov %rax,%rsi; call gen_const`. -/
theorem xgins_constop {α} {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {m : Jit.JM α}
    {r : α → Regs → Prop} {R : Nat × Jit.JS} {pc : Nat} {d : Int}
    (hn : 8 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x4112f6#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (h15 : (f .GPR)[15]! = Gr[15]!) (hpm : pm.r = true)
    (h0 : (f .GPR)[0]! = e.fp)
    (h1 : (f .GPR)[1]! = e.fi.codeP + BitVec.ofNat 64 (pc + 1)) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 d)
    (h7 : (f .GPR)[7]! = e.j) (hpc : pc + 2 < e.fi.fc.len) (hk : e.fi.fc.u16 (pc + 1) < e.fi.consts.length)
    (ht : R = (0, (Jit.jexec m e.i s).2))
    (hS : ∀ f1 : Regs, Cfg f1 → f1 .RIP = &gen_const#64 → (f1 .GPR)[4]! = sp - 64 → (f1 .GPR)[7]! = e.j →
      (f1 .GPR)[6]! = e.fi.consts[e.fi.fc.u16 (pc + 1)] →
      (f1 .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d → ⊢ XGSpec e Φ E (n - 8) f1 s m r) :
    ⊢ codeAt 0x411100#64 xginsCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      xginsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes R.1 f'⌝ ∗ xgW e n sp R.2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Hf
  ihave #Hfn := gP_fn $$ HP
  ihave #Hu := xgins_code_u16 (i := pc + 1) (by omega) $$ Hfn
  have hcp := xgins_fn_constsP (p := e.fp) (fi := e.fi)
  rw [ptsN_eq_bytes] at hcp
  ihave #Hcp := hcp $$ Hfn
  ihave #Hk := xgins_const hk $$ Hfn
  have hu : e.fi.fc.u16 (pc + 1) < 2 ^ 16 := by
    unfold FnCode.u16 FnCode.byte
    have := (e.fi.fc.code.getD (pc + 1) 0).isLt; have := (e.fi.fc.code.getD (pc + 1 + 1) 0).isLt; omega
  generalize hG : f .GPR = G0 at *
  xstep Hc with Hu (v := BitVec.ofNat 16 (e.fi.fc.u16 (pc + 1)))
  all_goals try (rw [h1])
  all_goals try pside
  xstep Hc with Hcp (v := e.fi.constsP)
  all_goals try (rw [h0])
  all_goals try pside
  xstep Hc with Hk (v := e.fi.consts[e.fi.fc.u16 (pc + 1)])
  all_goals try (rw [xgins_sh3 _ hu])
  all_goals try pside
  have e6 : gpr32 f 6 = BitVec.ofInt 32 d := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6] at hgpr
  xstep Hc
  iapply (xgins_call (c := 0x411306#64) (X := &gen_const#64) (by simp [xginsCalls]) hn hcfg hrip (by xreg; exact h4)
    hsp hs8 (by xreg; exact h15) hpm ht ?_) $$ Hc HP HW Hf
  intro f1 hc1 hr1 h41 hk1
  refine hS f1 hc1 hr1 h41 (by rw [hk1 7 (by decide)]; xreg; exact h7) ?_ ?_
  · rw [hk1 6 (by decide)]; xreg
  · rw [hk1 2 (by decide)]; xreg; exact xgins_w32 _

end SafeJIT.X86.Sep
