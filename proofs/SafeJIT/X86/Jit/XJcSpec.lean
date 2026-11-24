import SafeJIT.X86.SpecParam
import SafeJIT.X86.Jit.XG.JitCompileE
import SafeJIT.X86.Sep.Intf.JitEntry

/-! # `jit_compile` (`0x411bc0`)

`xjit_compile` is `jit_compile_spec` (`Sep/Intf/JitEntry`) for the x86 JIT (`J := x86Jit`):
`Jit/XG/JitCompileE`'s `xjt_main` (the two-pass wrapper around `compile_pass`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
variable [SafeJIT.Holds free_spec.Stmt] [SafeJIT.Holds memset_spec.Stmt]
  [SafeJIT.Holds compile_pass_spec.Stmt] [SafeJIT.Holds xmalloc_spec.Stmt]

/-- **`jit_compile(fn)`** (`0x411bc0`) for the x86 JIT: `jit_compile_spec` with `J := x86Jit`. -/
theorem xjit_compile {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {nj : Nat} {pm : Perm} {Ee : Addr} {ob : List Byte} {p : Addr} {fi : FnInfo}
    (hcfg : Cfg f) (hrip : f .RIP = &jit_compile#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 8 * jcW ≤ (f .GPR)[4]!.toNat)
    (hp : (f .GPR)[7]! = p) (hnj : nj ≤ 1000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ vmRo Ee ob -∗ objAt p (.fn fi) -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * jcW)) jcW -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(jitOk (J := x86Jit) p fi (f' .GPR)[0]! ∗
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * jcW)) jcW ∗ rtWorld ∗ globalsInv ∗ joinSt nj)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} :=
  xjt_main hcfg (by rw [hrip]; try rfl) hpr' hal hsl hp hnj

section xjCompileHolds
attribute [local instance] x86Jit

spec_holds jit_compile_spec := xjit_compile hcfg hrip hpr' hal hsl hp hnj

end xjCompileHolds

end SafeJIT.X86.Sep
