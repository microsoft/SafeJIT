import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.CompConst
import SafeJIT.X86.Sep.Intf.Heap
import SafeJIT.X86.Sep.Intf.Disasm
import SafeJIT.Sep.Model.CompFin

/-! The interface of `SafeJIT.X86.Sep.CompFin`, as on RV64 (`SafeJIT.Sep.Intf.CompFin`):
`finish_function`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The native stack (in words) `finish_function` needs below its return address: its frame
and `disasm_function`'s (`dfWx 0`, which covers `emit_const`'s). -/
def ffWx : Nat := dfWx 0 + 8

/-- `finish_function(c)` (`0x403d00`, `c` in RDI): emit `return undefined`, then publish the
function `p` of `c->fs = s` (returned in RAX) as a heap object (and print its bytecode if
`opt.dump_bytecode` is set). -/
spec_theorem finish_function_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac}
    {pm' : Perm} {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte} {s p nm : Addr} {e : Em}
    {cs : List (BitVec 64)} {ls : List Loc} {np : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &finish_function#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 8 * ffWx + 8 ≤ (f .GPR)[4]!.toNat)
    (hI : e.Inv []) (hn : e.nconsts = cs.length) (hnp : np ≤ e.nlocals) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * ffWx)) ffWx -∗ rtWorld -∗ globalsInv -∗
      ptsN ((f .GPR)[7]! + 128#64) (.own 1) rwPerm 8 s -∗ ptsN (s + 8#64) (.own 1) rwPerm 8 p -∗
      emAt s e -∗ csAt s cs e.nics -∗ lcAt s ls e.nlocals -∗ fnFresh p nm np -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(⌜(f' .GPR)[0]! = p⌝ ∗
        □ valOk (objTag ||| p) ∗ slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * ffWx)) ffWx ∗ rtWorld ∗
        globalsInv ∗ cpVarsF fa ∗
        ptsN ((f .GPR)[7]! + 128#64) (.own 1) rwPerm 8 s ∗ ptsN (s + 8#64) (.own 1) rwPerm 8 p ∗
        lcAt s ls e.nlocals ∗ fsShell s)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end heap

end SafeJIT.X86.Sep
