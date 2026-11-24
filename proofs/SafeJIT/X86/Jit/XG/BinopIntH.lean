import SafeJIT.X86.Jit.XG.BinopIntPatch
import SafeJIT.X86.Jit.XG.BinopIntT

/-! `gen_binop_int`: helpers for the arithmetic segments: two argument slots, and the calls of
`emit`, `deopt_if` and `branch_fwd` keeping the body registers (`XbiR`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- Two slots below `c` for the `emit` arguments. -/
theorem xbi_op2 {e : XGEnv} {N : Nat} {c : Addr} {s : Jit.JS} (hN : 2 ≤ N) :
    xgW e N c s ⊢ ∃ v0 v1 : BitVec 64, ptsN (c - 16) (.own 1) rwPerm 8 v0 ∗ ptsN (c - 8) (.own 1) rwPerm 8 v1 ∗
      xgW e (N - 2) (c - 16) s := by
  iintro HW
  ihave ⟨%hs, HW⟩ := xgW_sp $$ HW
  ihave ⟨Hf, HW⟩ := xgW_push 2 hN $$ HW
  ihave ⟨⟨%v0, Q0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%v1, Q1⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show c - BitVec.ofNat 64 (8 * 2) = c - 16 by rfl, show c - 16 + 8 = c - 8 by bv_omega]
  iexists v0, v1
  iframe Q0 Q1 HW

/-- Close the two slots of `xbi_op2`. -/
theorem xbi_cl2 {e : XGEnv} {N : Nat} {c : Addr} {s : Jit.JS} {v0 v1 : BitVec 64} (hN : 2 ≤ N)
    (hc : 16 ≤ c.toNat) :
    ⊢ xgW e (N - 2) (c - 16) s -∗ ptsN (c - 16) (.own 1) rwPerm 8 v0 -∗ ptsN (c - 8) (.own 1) rwPerm 8 v1 -∗
      xgW e N c s := by
  iintro HW Q0 Q1
  iapply (xgW_pop (e := e) (sp := c) (n := N) (s := s) 2 hN (by omega))
  rw [show c - BitVec.ofNat 64 (8 * 2) = c - 16 from rfl]
  iframe HW
  iapply slots_succ.2
  isplitl [Q0]
  · iexists _; iexact Q0
  iapply slots_succ.2
  isplitl [Q1]
  · iexists _; rw [show c - 16 + 8 = c - 8 by bv_omega]; iexact Q1
  iapply slots_zero

variable [SafeJIT.Holds emit_os_spec.Stmt]

/-- `xbi_ecs` with the body registers. -/
theorem xbi_em {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {f : Regs} {k : Nat} {s : Jit.JS}
    {a c : Addr} {d : Int} {va vd : BitVec 64} {pfx w opc reg rm : Nat} {mem : Bool} {disp : Int}
    (ha : (a, 0x40c320#64) ∈ xbiCS) (hcfg : Cfg f) (hrip : f .RIP = a) (h4 : (f .GPR)[4]! = c)
    (h8c : 8 ≤ c.toNat) (hal : c.toNat % 16 = 0) (hR : XbiR e d (f .GPR)) (hk : 28 ≤ k)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pfx)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 w) (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 opc)
    (h8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 reg)
    (h9 : (f .GPR)[9]!.setWidth 8 = if mem then 1#8 else 0#8) (h7 : (f .GPR)[7]! = e.j)
    (hva : va.setWidth 32 = BitVec.ofNat 32 rm) (hvd : vd.setWidth 32 = BitVec.ofInt 32 disp)
    (hpfx : pfx < 256) (hw : w < 2) (hopc : opc < 65536) (hreg : reg < 16) (hrm : rm < 16)
    (hd1 : -2 ^ 31 ≤ disp) (hd2 : disp < 2 ^ 31) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e (k + 1) c s -∗
      ptsN c (.own 1) rwPerm 8 va -∗ ptsN (c + 8#64) (.own 1) rwPerm 8 vd -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = a + 5#64 ∧ (f' .GPR)[4]! = c ∧ XbiR e d (f' .GPR)⌝ -∗
        xgW e (k + 1) c (Jit.jexec (Jit.emit pfx w opc reg mem rm disp) e.i s).2 -∗
        ptsN c (.own 1) rwPerm 8 va -∗ ptsN (c + 8#64) (.own 1) rwPerm 8 vd -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Q0 Q1 K
  iapply (xbi_ecs (e := e) (Φ := Φ) (E := E) (k := k) (s := s) ha hcfg hrip h4 h8c hal h7 hk h6 h2 h1 h8 h9
    hva hvd hpfx hw hopc hreg hrm hd1 hd2 hl) $$ Hc HP HW Q0 Q1
  iintro %f' %⟨hc', hr', h4', hk'⟩ HW Q0 Q1
  iapply K $$ %f' %⟨hc', hr', h4', xbiR_ret hk' hR⟩ HW Q0 Q1

/-- `xbi_em`, also keeping `rbp`. -/
theorem xbi_em5 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {f : Regs} {k : Nat} {s : Jit.JS}
    {a c : Addr} {d : Int} {va vd : BitVec 64} {pfx w opc reg rm : Nat} {mem : Bool} {disp : Int}
    (ha : (a, 0x40c320#64) ∈ xbiCS) (hcfg : Cfg f) (hrip : f .RIP = a) (h4 : (f .GPR)[4]! = c)
    (h8c : 8 ≤ c.toNat) (hal : c.toNat % 16 = 0) (hR : XbiR e d (f .GPR)) (hk : 28 ≤ k)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pfx)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 w) (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 opc)
    (h8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 reg)
    (h9 : (f .GPR)[9]!.setWidth 8 = if mem then 1#8 else 0#8) (h7 : (f .GPR)[7]! = e.j)
    (hva : va.setWidth 32 = BitVec.ofNat 32 rm) (hvd : vd.setWidth 32 = BitVec.ofInt 32 disp)
    (hpfx : pfx < 256) (hw : w < 2) (hopc : opc < 65536) (hreg : reg < 16) (hrm : rm < 16)
    (hd1 : -2 ^ 31 ≤ disp) (hd2 : disp < 2 ^ 31) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e (k + 1) c s -∗
      ptsN c (.own 1) rwPerm 8 va -∗ ptsN (c + 8#64) (.own 1) rwPerm 8 vd -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = a + 5#64 ∧ (f' .GPR)[4]! = c ∧ XbiR e d (f' .GPR) ∧ (f' .GPR)[5]! = (f .GPR)[5]!⌝ -∗
        xgW e (k + 1) c (Jit.jexec (Jit.emit pfx w opc reg mem rm disp) e.i s).2 -∗
        ptsN c (.own 1) rwPerm 8 va -∗ ptsN (c + 8#64) (.own 1) rwPerm 8 vd -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Q0 Q1 K
  iapply (xbi_ecs (e := e) (Φ := Φ) (E := E) (k := k) (s := s) ha hcfg hrip h4 h8c hal h7 hk h6 h2 h1 h8 h9
    hva hvd hpfx hw hopc hreg hrm hd1 hd2 hl) $$ Hc HP HW Q0 Q1
  iintro %f' %⟨hc', hr', h4', hk'⟩ HW Q0 Q1
  iapply K $$ %f' %⟨hc', hr', h4', xbiR_ret hk' hR, hk' 5 (by decide)⟩ HW Q0 Q1

variable [SafeJIT.Holds deopt_if_spec.Stmt]

/-- A call of `deopt_if(j, cc)` keeping the body registers. -/
theorem xbi_dp {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {f : Regs} {k : Nat} {s : Jit.JS}
    {a c : Addr} {d : Int} {cc : Nat}
    (ha : (a, 0x40c1a0#64) ∈ xbiCS) (hcfg : Cfg f) (hrip : f .RIP = a) (h4 : (f .GPR)[4]! = c)
    (h8c : 8 ≤ c.toNat) (hal : c.toNat % 16 = 0) (hR : XbiR e d (f .GPR)) (hk : 30 ≤ k)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 cc) (h7 : (f .GPR)[7]! = e.j) (hcc : cc < 16)
    (hl : s.buf.length + 128 < 2 ^ 29) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e (k + 1) c s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = a + 5#64 ∧ (f' .GPR)[4]! = c ∧ XbiR e d (f' .GPR)⌝ -∗
        xgW e (k + 1) c (Jit.jexec (Jit.deoptIf (some cc)) e.i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  have hS : ∀ f', Cfg f' → f' .RIP = 0x40c1a0#64 → f' .GPR = (f .GPR).set! 4 (c - 8) →
      ⊢ XGSpec e Φ E k f' s (Jit.deoptIf (some cc)) noRes := fun f' hc' hr' hg' =>
    deopt_if_spec ⟨hc', hr', by
        rw [hg']; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega,
      by rw [hg']; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h7⟩
      hk (by rw [hg']; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h6)
      (by intro c hc; simp only [Option.some.injEq] at hc; omega) hl
  iapply (xbi_cs (e := e) (Φ := Φ) (E := E) (k := k) (s := s) ha hcfg hrip h4 h8c hS) $$ Hc HP HW
  iintro %f' %⟨hc', hr', h4', hk'⟩ HW
  iapply K $$ %f' %⟨hc', hr', h4', xbiR_ret hk' hR⟩ HW

/-- `xbi_dp`, also keeping `rbp`. -/
theorem xbi_dp5 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {f : Regs} {k : Nat} {s : Jit.JS}
    {a c : Addr} {d : Int} {cc : Nat}
    (ha : (a, 0x40c1a0#64) ∈ xbiCS) (hcfg : Cfg f) (hrip : f .RIP = a) (h4 : (f .GPR)[4]! = c)
    (h8c : 8 ≤ c.toNat) (hal : c.toNat % 16 = 0) (hR : XbiR e d (f .GPR)) (hk : 30 ≤ k)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 cc) (h7 : (f .GPR)[7]! = e.j) (hcc : cc < 16)
    (hl : s.buf.length + 128 < 2 ^ 29) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e (k + 1) c s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = a + 5#64 ∧ (f' .GPR)[4]! = c ∧ XbiR e d (f' .GPR) ∧ (f' .GPR)[5]! = (f .GPR)[5]!⌝ -∗
        xgW e (k + 1) c (Jit.jexec (Jit.deoptIf (some cc)) e.i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  have hS : ∀ f', Cfg f' → f' .RIP = 0x40c1a0#64 → f' .GPR = (f .GPR).set! 4 (c - 8) →
      ⊢ XGSpec e Φ E k f' s (Jit.deoptIf (some cc)) noRes := fun f' hc' hr' hg' =>
    deopt_if_spec ⟨hc', hr', by
        rw [hg']; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega,
      by rw [hg']; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h7⟩
      hk (by rw [hg']; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h6)
      (by intro c hc; simp only [Option.some.injEq] at hc; omega) hl
  iapply (xbi_cs (e := e) (Φ := Φ) (E := E) (k := k) (s := s) ha hcfg hrip h4 h8c hS) $$ Hc HP HW
  iintro %f' %⟨hc', hr', h4', hk'⟩ HW
  iapply K $$ %f' %⟨hc', hr', h4', xbiR_ret hk' hR, hk' 5 (by decide)⟩ HW

variable [SafeJIT.Holds branch_fwd_spec.Stmt]

/-- A call of `branch_fwd(j, cc)` keeping the body registers; `eax` the offset of the `rel32`. -/
theorem xbi_bf {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {f : Regs} {k : Nat} {s : Jit.JS}
    {a c : Addr} {d : Int} {cc : Nat}
    (ha : (a, 0x40c020#64) ∈ xbiCS) (hcfg : Cfg f) (hrip : f .RIP = a) (h4 : (f .GPR)[4]! = c)
    (h8c : 8 ≤ c.toNat) (hal : c.toNat % 16 = 0) (hR : XbiR e d (f .GPR)) (hk : 24 ≤ k)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 cc) (h7 : (f .GPR)[7]! = e.j) (hcc : cc < 16)
    (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e (k + 1) c s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = a + 5#64 ∧ (f' .GPR)[4]! = c ∧ XbiR e d (f' .GPR) ∧
          (f' .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (Jit.jexec (Jit.branchFwd (some cc)) e.i s).1⌝ -∗
        xgW e (k + 1) c (Jit.jexec (Jit.branchFwd (some cc)) e.i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  have hS : ∀ f', Cfg f' → f' .RIP = 0x40c020#64 → f' .GPR = (f .GPR).set! 4 (c - 8) →
      ⊢ XGSpec e Φ E k f' s (Jit.branchFwd (some cc)) eaxRes := fun f' hc' hr' hg' =>
    branch_fwd_g ⟨hc', hr', by
        rw [hg']; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega,
      by rw [hg']; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h7⟩
      hk (by rw [hg']; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h6)
      (by intro c hc; simp only [Option.some.injEq] at hc; omega) hl
  iapply (xbi_csR (e := e) (Φ := Φ) (E := E) (k := k) (s := s) ha hcfg hrip h4 h8c hS) $$ Hc HP HW
  iintro %f' %⟨hc', hr', h4', hk', hres⟩ HW
  iapply K $$ %f' %⟨hc', hr', h4', xbiR_ret hk' hR, hres⟩ HW

end SafeJIT.X86.Sep
