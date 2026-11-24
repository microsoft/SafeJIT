import SafeJIT.X86.Jit.Intf.XJc
import SafeJIT.X86.Jit.XStart

/-! # `jit_compile`'s entry, second half (`0x40e895` → `0x40eb50`)

After the inlined `PUSH`es of the callee-saved registers (proved in `Jit/XJcEntC`), the entry
emits the rest of the prologue (`ALUI`, `MOV`, `LOAD`, the `LI`s, `JMP_R`), records the deopt
exit, emits the deopt stub, records the epilogue, emits it (including the inlined `POP`s and
`RET`) and stores `pc = 0`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-- The compiler state at `0x40e895`: initialized, the types forgotten, the `PUSH`es emitted. -/
def xjePushed (i : Jit.JIn) : Jit.JS :=
  { (Jit.jexec Jit.forgetAll i (Jit.initState i)).2 with
    buf := (Jit.savedRegs.map Jit.xjPushB).flatten }

/-- `jit_compile` from `0x40e895` (the `PUSH`es emitted, `rsp = S`, `r14 = fn`) to the main
loop's head `0x40eb50` at `pc = 0`. -/
spec_theorem xje_cd {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm} {S p pmp : Addr}
    {fi : FnInfo} {fb : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40e895#64) (h4 : (f .GPR)[4]! = S) (h14 : (f .GPR)[14]! = p)
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat) (hS3 : S.toNat + 0x1c8 < 2 ^ 47)
    (hfb : fb.length = fi.fc.len) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ slots (S - 2056#64) 257 -∗ slots S 12 -∗ xjOs os -∗
      xjSt (S + 0x60#64) pmp (xjePushed (xjcIn fi fb)) -∗
      (∀ g, ⌜XJcL g S p pmp ∧ g .RIP = 0x40eb50#64⌝ -∗
        slots (S - 2056#64) 257 -∗ xjcPc S 0 -∗ slots (S + 8#64) 11 -∗ xjOs os -∗
        xjSt (S + 0x60#64) pmp (Jit.xjStart (xjcIn fi fb)) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
