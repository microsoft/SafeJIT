/-
Safety on a class of argument vectors, and start-up for it.

`SafeOn P entry segs` is `Safe` restricted to the argument vectors satisfying
`P` (as `SafeJIT.Proc.SafeOn` on RV64); `BinarySafeOn P` is it for the image.
`safeOn_of_main` is `safe_of_main` (`Start.lean`) with `P` threaded through to
`main`'s entry states (`MainEntryOn`).
-/
import SafeJIT.X86.Start

namespace SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open Iris.ProgramLogic
open SafeJIT.Proc (Addr Mem Byte Perm OS)

/-- **Safety on the argument vectors satisfying `P`**: from every initial state whose
`argv` satisfies `P`, every reachable configuration is not stuck. -/
def SafeOn (P : List (List Byte) → Prop) (entry : Addr) (segs : List Segment) : Prop :=
  ∀ argv fs σ₀, P argv → Init entry segs argv fs σ₀ →
    ∀ c, Reach (Loop, σ₀) c → PrimStep.NotStuck c

/-- The binary is safe on the argument vectors satisfying `P`. -/
def BinarySafeOn (P : List (List Byte) → Prop) : Prop := SafeOn P Image.entry Image.segments

/-- The binary is safe on all argument vectors. -/
def BinarySafe : Prop := BinarySafeOn fun _ => True

/-- **Adequacy of `SafeN`**, on the argument vectors satisfying `P`. -/
theorem safeOn_of_safeN {P : List (List Byte) → Prop} {entry : Addr} {segs : List Segment}
    (h : ∀ argv fs σ₀, P argv → Init entry segs argv fs σ₀ → ∀ n, SafeN n σ₀) :
    SafeOn P entry segs := by
  intro argv fs σ₀ hP h₀ c hr
  have hstep : ∀ σ, (fun σ => ∀ n, SafeN n σ) σ → StepOK (fun σ => ∀ n, SafeN n σ) σ :=
    fun _ hσ => stepOK_safeAll hσ
  suffices ∀ c c', Reach c c' → Good (fun σ => ∀ n, SafeN n σ) c →
      Good (fun σ => ∀ n, SafeN n σ) c' from
    good_notStuck hstep c (this _ _ hr (h argv fs σ₀ hP h₀))
  intro c c' hr
  induction hr with
  | refl => exact id
  | step hs _ ih => exact fun hg => ih (good_step hstep _ _ hg hs)

/-- `MainEntry`, for an `argv` satisfying `P`. -/
structure MainEntryOn (P : List (List Byte) → Prop) (σ : PState) : Prop where
  cfg : Cfg σ.regs
  rip : σ.regs .RIP = 0x401030#64
  rsp : (σ.regs .GPR)[4]! = stackTop - 24
  rbp : (σ.regs .GPR)[5]! = 0
  init : ∃ argv fs μ₀ sp₀ lo hi, P argv ∧
    (∀ seg ∈ Image.segments, seg.loaded μ₀) ∧
    StackFrame μ₀ sp₀ lo hi argv ∧ Sane μ₀ ∧ (∀ a ∈ argv, 0 ∉ a) ∧ σ.os = initOS fs ∧
    (σ.regs .GPR)[7]! = BitVec.ofNat 64 argv.length ∧
    (σ.regs .GPR)[6]! = sp₀ + 8 ∧
    σ.mem = ((μ₀.store (stackTop - 8) 8 0x40b931#64).store (stackTop - 16) 8 0#64).store
      (stackTop - 24) 8 0x40b87b#64

/-- **Start-up**, on the argument vectors satisfying `P` (see `safe_of_main`). -/
theorem safeOn_of_main {P : List (List Byte) → Prop} (h : ∀ n σ, MainEntryOn P σ → SafeN n σ) :
    BinarySafeOn P := by
  refine safeOn_of_safeN fun argv fs σ hP hi n => ?_
  obtain ⟨sp, lo, hi, hr, hs, hf, -, hsane, hz, hos⟩ := hi
  have hep := execPost_of_initRegs hr
  obtain ⟨f, μ, os⟩ := σ
  have hcfg := hep.cfg
  have hrip : f .RIP = 0x40b91a#64 := hep.RIP
  have hgpr := hep.GPR
  have hseg1 := hs Image.seg1 (by simp [Image.segments])
  have hseg3 := hs Image.seg3 (by simp [Image.segments])
  have hc1 := start_code hseg1
  have hc2 := startMain_code hseg1
  obtain ⟨hlo, hhi, -, hlsp, hsphi, hcells, hargc, -, -, -⟩ := id hf
  simp only at *
  -- xor %ebp,%ebp
  x86_step
  -- mov (%rsp),%rdi
  x86_step (v := BitVec.ofNat 64 argv.length)
  · exact canonical_of_lt (by unfold Sys.userTop at hhi; omega)
  · exact hargc
  · refine ⟨by unfold Sys.userTop at hhi; omega, fun i hi' => ?_⟩
    obtain ⟨v, hv⟩ := hcells (sp + BitVec.ofNat 64 i) (by simp; unfold Sys.userTop at hhi; omega)
      (by simp; unfold Sys.userTop at hhi; omega)
    exact ⟨_, hv, rfl⟩
  -- lea 0x8(%rsp),%rsi; lea __libc_stack_top(%rip),%rsp; call __libc_start_main
  x86_step
  x86_step
  x86_step
  · exact (stack_rw hseg3 0 (by decide)).1
  · exact (stack_rw hseg3 0 (by decide)).2
  -- push %rax
  x86_step
  · exact (Mem.can_store_iff _).2 (stack_rw hseg3 1 (by decide)).1
  · exact (Mem.can_store_iff _).2 (stack_rw hseg3 1 (by decide)).2
  -- pop %rax
  x86_step (v := 0)
  · exact Mem.load_store_same _ (mapped_of_readable ((Mem.can_store_iff _).2 (stack_rw hseg3 1 (by decide)).1))
  · exact (Mem.can_store_iff _).2 ((Mem.can_store_iff _).2 (stack_rw hseg3 1 (by decide)).1)
  -- sub $0x8,%rsp; call main
  x86_step
  x86_step
  · exact (Mem.can_store_iff _).2 ((Mem.can_store_iff _).2 (stack_rw hseg3 2 (by decide)).1)
  · exact (Mem.can_store_iff _).2 ((Mem.can_store_iff _).2 (stack_rw hseg3 2 (by decide)).2)
  refine h n _ ⟨hcfg, hrip, ?_, ?_, argv, fs, μ, sp, lo, hi, hP, hs, hf, hsane, hz, hos, ?_, ?_, rfl⟩ <;>
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl

end SafeJIT.X86
