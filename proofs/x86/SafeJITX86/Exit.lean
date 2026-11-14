/-
`_Exit` (at `0x4111b0`, `src/libc/syscall.c`): `exit_group(status)` in a loop;
the kernel never returns, so `_Exit` is safe from any state.

    4111b0: movslq %edi,%rdi
    4111b3: nopl   0x0(%rax,%rax,1)
    4111b8: mov    $0xe7,%eax
    4111bd: xor    %esi,%esi
    4111bf: xor    %edx,%edx
    4111c1: xor    %r10d,%r10d
    4111c4: xor    %r8d,%r8d
    4111c7: xor    %r9d,%r9d
    4111ca: syscall
    4111cc: jmp    4111b8
-/
import SafeJITX86.Bridges

namespace SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)

def exitCode : List Byte :=
  [0x48, 0x63, 0xff, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0xb8, 0xe7, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x31,
   0xd2, 0x45, 0x31, 0xd2, 0x45, 0x31, 0xc0, 0x45, 0x31, 0xc9, 0x0f, 0x05, 0xeb, 0xea]

theorem exit_code {μ : Mem} (h : Image.seg1.loaded μ) : (codeSeg 0x4111b0#64 exitCode).loaded μ :=
  seg1_slice h 0x101b0 exitCode (by decide) (by decide +kernel)

theorem exit_body {n : Nat} {f : Regs} {μ : Mem} {os : OS} {G : Vector (BitVec 64) 16}
    (hcode : (codeSeg 0x4111b0#64 exitCode).loaded μ) (hcfg : Cfg f) (hrip : f .RIP = 0x4111b0#64)
    (hgpr : f .GPR = G) : SafeN n ⟨f, μ, os⟩ := by
  x86_step; x86_step; x86_step; x86_step; x86_step; x86_step; x86_step; x86_step
  have h0 : f.gpr 0 = 0xe7#64 := by simp [Regs.gpr, hgpr]
  refine safeN_syscall hcode (by decide) hrip (by decide) (by decide +kernel) hcfg
    ⟨_, by simp [sysStep, h0, Sys.nr_exit_group]; rfl⟩ fun r μ' os' h => ?_
  simp [sysStep, h0, Sys.nr_exit_group] at h

/-- **`_Exit`.** Entered with the code loaded, `_Exit` is safe: it calls
`exit_group`, which the kernel never returns from. -/
theorem exit_spec {n : Nat} {σ : PState} (hcfg : Cfg σ.regs) (hrip : σ.regs .RIP = 0x4111b0#64)
    (hseg : Image.seg1.loaded σ.mem) : SafeN n σ :=
  exit_body (exit_code hseg) hcfg hrip rfl

end SafeJIT.X86
