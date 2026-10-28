/-
The process as an Iris language at instruction granularity.

`Proc.Lang` steps through the Sail model one event at a time.  For program
proofs we use a coarser language whose steps are whole instructions (and
whole syscalls), as given by the ISA bridge (`stepOK_instr`, `Instr.next`):

* an expression is the register file `⟨pc, x, f⟩` (or the exit code);
* the state is the memory and the kernel state;
* an instruction is fetched from *any* executable memory in the `TextPC`
  window, so the same step covers `.text` and JIT-generated code;
* the fetched word steps by the instruction it decodes to (`Instr.decode`).

`safeN_of_safeFrom` turns "every reachable configuration is not stuck" (the
conclusion of Iris adequacy) into `SafeN`, the safety notion of the process.
-/
import JuicySteak.Prog.WP
import JuicySteak.Sep.Decode
import Iris.ProgramLogic.Language

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris.ProgramLogic Iris.ProgramLogic.Language.Notation

/-- The architectural registers. -/
structure ARegs where
  pc : Addr
  x : Nat → BitVec 64
  f : Nat → BitVec 64

/-- The process: its registers, or its exit code. -/
inductive AExpr where
  | run (r : ARegs)
  | exited (c : Byte)

/-- The process's memory and kernel state. -/
structure AMem where
  mem : Mem
  os : OS

def ARegs.st (r : ARegs) (m : AMem) : AState := ⟨r.pc, r.x, r.f, m.mem, m.os⟩

/-- The registers of an abstract state. -/
def _root_.JuicySteak.Proc.AState.regs (s : AState) : ARegs := ⟨s.pc, s.x, s.f⟩

/-- The process fetches the word `w` at `pc`. -/
def Fetch (μ : Mem) (pc : Addr) (w : BitVec 32) : Prop :=
  TextPC pc ∧ μ.executable pc 4 ∧ μ.load pc 4 = some w

/-- One instruction or syscall. -/
inductive AStep : AExpr → AMem → AExpr → AMem → Prop where
  | insn {r : ARegs} {m : AMem} (i : Instr) (fl : BitVec 5) :
      Fetch m.mem r.pc i.encode → Instr.decode i.encode = some i → i.PreA (r.st m) →
      AStep (.run r) m (.run (AState.regs (i.next (r.st m) fl)))
        ⟨(i.next (r.st m) fl).mem, (i.next (r.st m) fl).os⟩
  | sysRet {r : ARegs} {m : AMem} (v : BitVec 64) (μ : Mem) (os : OS) :
      Fetch m.mem r.pc ecallInsn → sysStep (r.x 17) (sysArgA (r.st m)) m.mem m.os (.ret v μ os) →
      AStep (.run r) m (.run ⟨r.pc + 4, updX r.x 10 v, r.f⟩) ⟨μ, os⟩
  | sysExit {r : ARegs} {m : AMem} (c : Byte) :
      Fetch m.mem r.pc ecallInsn → sysStep (r.x 17) (sysArgA (r.st m)) m.mem m.os (.exit c) →
      AStep (.run r) m (.exited c) m

instance : PrimStep AExpr AMem (List Empty) where
  primStep | (e, m), obs, (e', m', efs) => obs = [] ∧ efs = [] ∧ AStep e m e' m'

instance : ToVal AExpr Byte where
  toVal | .exited c => some c | .run _ => none
  ofVal c := .exited c
  coe_of_toVal_eq_some {e v} h := by cases e <;> simp_all
  toVal_coe _ := rfl

instance : Language AExpr AMem Empty Byte where
  val_stuck {e σ obs e' σ' efs} h := by
    cases e with
    | run m => rfl
    | exited c => cases h.2.2

/-- The configuration of a process state. -/
def conf (σ : PState) : AExpr × AMem :=
  (.run ⟨σ.regs .PC, gpr σ.regs, fpr σ.regs⟩, ⟨σ.mem, σ.os⟩)

/-- Every configuration reachable from `c` is not stuck. -/
def SafeFrom (c : AExpr × AMem) : Prop :=
  ∀ t σ, ([c.1], c.2) -·->ₜₚ* (t, σ) → ∀ e ∈ t, PrimStep.NotStuck (e, σ)

theorem SafeFrom.step {e e' : AExpr} {m m' : AMem} (h : SafeFrom (e, m)) (hs : AStep e m e' m') :
    SafeFrom (e', m') := by
  intro t σ hr
  have hp : (e, m) -<([] : List Empty)>-> (e', m', []) := ⟨rfl, rfl, hs⟩
  have h1 := Language.Step.atomic hp [] []
  simp only [List.nil_append, List.append_nil] at h1
  exact h t σ (.head ⟨[], h1⟩ hr)

theorem SafeFrom.notStuck {c : AExpr × AMem} (h : SafeFrom c) : PrimStep.NotStuck c :=
  h [c.1] c.2 .refl c.1 (by simp)

theorem conf_syscall (σ : PState) (r : BitVec 64) (μ : Mem) (os : OS) :
    conf { regs := (σ.regs.set .x10 r).set .PC (σ.regs .PC + 4), mem := μ, os := os } =
      (.run ⟨σ.regs .PC + 4, updX (gpr σ.regs) 10 r, fpr σ.regs⟩, ⟨μ, os⟩) := by
  have he := of_syscall σ r μ os
  simp only [AState.of, AState.mk.injEq] at he
  simp only [conf]
  rw [he.1, he.2.1, he.2.2.1]

/-- A syscall at the PC: the process steps by `StepOK` as the configuration does. -/
theorem stepOK_sys {Inv : PState → Prop} (σ : PState) (hc : Cfg σ.regs) (hs : SafeFrom (conf σ))
    (hf : Fetch σ.mem (σ.regs .PC) ecallInsn) (o : SysOutcome)
    (ho : sysStep (σ.regs .x17) (sysArg σ.regs) σ.mem σ.os o)
    (hinv : ∀ σ', Cfg σ'.regs → SafeFrom (conf σ') → Inv σ') : StepOK Inv σ := by
  obtain ⟨htx, hx, hld⟩ := hf
  refine .inl ⟨⟨hx, hld⟩, ?_, ?_⟩
  · cases o with
    | exit c => exact ⟨_, _, .exit c, ho, rfl, rfl⟩
    | ret v μ os => exact ⟨_, _, .ret v μ os, ho, rfl, rfl⟩
  · rintro e' σ' ⟨o', ho', he⟩ hl
    cases o' with
    | exit c => exact absurd (he.1.symm.trans hl) (by simp [Loop])
    | ret r μ' os' =>
      obtain ⟨-, rfl⟩ := he
      refine hinv _ (cfg_syscall hc _ _) ?_
      rw [sysArg_of] at ho'
      rw [conf_syscall]
      exact hs.step (AStep.sysRet r μ' os' ⟨htx, hx, hld⟩ ho')

/-- **Adequacy of the instruction-level language**: safety of the configuration
gives `SafeN` of the process. -/
theorem safeN_of_safeFrom : ∀ n (σ : PState), Cfg σ.regs → SafeFrom (conf σ) → SafeN n σ
  | 0, _, _, _ => trivial
  | n + 1, σ, hc, hs => by
    rcases hs.notStuck with hv | ⟨obs, e', m', efs, -, -, hst⟩
    · simp [ToVal.toVal] at hv
    cases hst with
    | insn i fl hf hd hpre =>
      obtain ⟨htx, hx, hld⟩ := hf
      refine stepOK_instr i σ hc htx hld hx (i.preA_of σ hpre) fun σ' hc' hos hsem => ?_
      obtain ⟨fl', hn⟩ := i.sem_next σ σ'.regs σ'.mem hsem
      refine safeN_of_safeFrom n σ' hc' ?_
      have := hs.step (AStep.insn i fl' ⟨htx, hx, hld⟩ hd hpre)
      have h2 : ARegs.st ⟨σ.regs .PC, gpr σ.regs, fpr σ.regs⟩ ⟨σ.mem, σ.os⟩ = AState.of σ := rfl
      rw [h2, hn, ← hos] at this
      exact this
    | sysRet v μ os hf hsys =>
      exact stepOK_sys σ hc hs hf (.ret v μ os) (by rw [sysArg_of]; exact hsys)
        fun σ' hc' hs' => safeN_of_safeFrom n σ' hc' hs'
    | sysExit c hf hsys =>
      exact stepOK_sys σ hc hs hf (.exit c) (by rw [sysArg_of]; exact hsys)
        fun σ' hc' hs' => safeN_of_safeFrom n σ' hc' hs'

end JuicySteak.Sep
