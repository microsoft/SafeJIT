/-
Process start-up: from the kernel's exec state to `main`.

    4112ba <_start>:             411210 <__libc_start_main>:
      xor    %ebp,%ebp             push   %rax
      mov    (%rsp),%rdi           pop    %rax
      lea    0x8(%rsp),%rsi        sub    $0x8,%rsp
      lea    _end(%rip),%rsp       call   main
      call   __libc_start_main

`safe_of_main` executes these with `x86_step`, reducing `Safe` for the
binary to the safety of `main` from the `MainEntry` states.  Unlike RISC-V,
x86 `_start` calls `__libc_start_main` directly: `Init` already places the
initial stack frame and argument strings below `Sys.userTop`, so there is no
`__libc_start` check to run.
-/
import SafeJITX86.Bridges

namespace SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)

/-- `_start` up to its call of `__libc_start_main`. -/
def startCode : List Byte :=
  [0x31, 0xed, 0x48, 0x8b, 0x3c, 0x24, 0x48, 0x8d, 0x74, 0x24, 0x08, 0x48, 0x8d, 0x25, 0xc4, 0xbf,
   0x02, 0x04, 0xe8, 0x3f, 0xff, 0xff, 0xff]

/-- `__libc_start_main` up to its call of `main`. -/
def startMainCode : List Byte := [0x50, 0x58, 0x48, 0x83, 0xec, 0x08, 0xe8, 0x15, 0xfe, 0xfe, 0xff]

theorem start_code {μ : Mem} (h : Image.seg1.loaded μ) : (codeSeg 0x40b91a#64 startCode).loaded μ :=
  seg1_slice h 0x102ba startCode (by decide) (by decide +kernel)

theorem startMain_code {μ : Mem} (h : Image.seg1.loaded μ) :
    (codeSeg 0x40b870#64 startMainCode).loaded μ :=
  seg1_slice h 0x10210 startMainCode (by decide) (by decide +kernel)

/-- `__libc_stack_top` (`_end`): the top of the 64 MiB static stack in `.bss`. -/
abbrev stackTop : Addr := 0x4448290#64

theorem canonical_of_lt {a : Addr} (h : a.toNat < 2 ^ 47) : Canonical a :=
  .inl (by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftRight_eq_div_pow]
    rw [Nat.div_eq_of_lt (by omega)])

/-- The static stack's top three words are readable and writable. -/
theorem stack_rw {μ : Mem} (h : Image.seg3.loaded μ) (k : Nat) (hk : k < 3) :
    μ.readable (stackTop - BitVec.ofNat 64 (8 * (k + 1))) 8 ∧
      μ.writable (stackTop - BitVec.ofNat 64 (8 * (k + 1))) 8 := by
  have e : stackTop - BitVec.ofNat 64 (8 * (k + 1)) =
      Image.seg3.vaddr + BitVec.ofNat 64 (0x4026290 - 8 * (k + 1)) := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> decide
  rw [e]
  exact ⟨Segment.can h (by decide) (q := Proc.Perm.r) rfl (by simp [Image.seg3]; omega),
    Segment.can h (by decide) (q := Proc.Perm.w) rfl (by simp [Image.seg3]; omega)⟩

theorem mapped_of_readable {μ : Mem} {a : Addr} {n : Nat} (h : μ.readable a n) : μ.mapped a n :=
  ⟨h.1, fun i hi => let ⟨c, hc, _⟩ := h.2 i hi; ⟨c, hc, rfl⟩⟩

/-- The states in which `__libc_start_main` calls `main`. `μ₀` is the memory
the kernel set up; since then `_start` has switched to the static stack and
pushed its return address, and `__libc_start_main` has pushed and popped RAX
and pushed the return address `&__libc_start_main+0xb`. RDI = `argc`,
RSI = `argv`, RBP = 0. -/
structure MainEntry (σ : PState) : Prop where
  cfg : Cfg σ.regs
  rip : σ.regs .RIP = 0x401030#64
  rsp : (σ.regs .GPR)[4]! = stackTop - 24
  rbp : (σ.regs .GPR)[5]! = 0
  init : ∃ argv fs μ₀ sp₀ lo hi,
    (∀ seg ∈ Image.segments, seg.loaded μ₀) ∧
    StackFrame μ₀ sp₀ lo hi argv ∧ Sane μ₀ ∧ (∀ a ∈ argv, 0 ∉ a) ∧ σ.os = initOS fs ∧
    (σ.regs .GPR)[7]! = BitVec.ofNat 64 argv.length ∧
    (σ.regs .GPR)[6]! = sp₀ + 8 ∧
    σ.mem = ((μ₀.store (stackTop - 8) 8 0x40b931#64).store (stackTop - 16) 8 0#64).store
      (stackTop - 24) 8 0x40b87b#64

/-- **Start-up**: the binary is safe if `main` is safe from every `MainEntry` state. -/
theorem safe_of_main (h : ∀ n σ, MainEntry σ → SafeN n σ) : Safe Image.entry Image.segments := by
  refine safe_of_safeN fun argv fs σ hi n => ?_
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
  refine h n _ ⟨hcfg, hrip, ?_, ?_, argv, fs, μ, sp, lo, hi, hs, hf, hsane, hz, hos, ?_, ?_, rfl⟩ <;>
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
