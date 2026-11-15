/-
`_Exit` (at `0x4111b0`, `src/libc/syscall.c`) in the separation logic:
`exit_group(status)` in a loop; the kernel never returns, so `_Exit` exits with the
low byte of its argument, needing only its code.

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
import SafeJITX86.Sep.StepTac
import SafeJITX86.Bridges

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def exitCode : List Byte :=
  [0x48, 0x63, 0xff, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0xb8, 0xe7, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x31,
   0xd2, 0x45, 0x31, 0xd2, 0x45, 0x31, 0xc0, 0x45, 0x31, 0xc9, 0x0f, 0x05, 0xeb, 0xea]

variable [G : EngineGS]

/-- **`_Exit`.** `_Exit` exits with the low byte of RDI. -/
theorem exit_spec {E : CoPset} {Φ : Byte → IP} {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x4111b0#64) :
    ⊢ codeAt 0x4111b0#64 exitCode -∗ Φ ((f .GPR)[7]!.setWidth 8) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  iintro #Hc HΦ
  xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
  have h0 : f.gpr 0 = 0xe7#64 := by simp [Regs.gpr, hgpr]
  have hc : (sysArg f 0).setWidth 8 = Gr[7]!.setWidth 8 := by
    show ((f .GPR)[7]!).setWidth 8 = _
    rw [hgpr]
    simp [gpr32, hG]; bv_decide
  iapply (wp_exit (c := Gr[7]!.setWidth 8) ?hcall hcfg.TF ?hsys) $$ Hc HΦ
  case hcall =>
    intro μ os hcode
    have := code_fetch hcode (by decide) (x := 0x4111ca#64) (n := 2) (v := syscallInsn)
      (by decide) (by decide +kernel)
    simp only [atSyscall, hrip]
    exact ⟨this.2, this.1⟩
  case hsys =>
    intro μ os o
    simp [sysStep, h0, Sys.nr_exit_group, hc]
