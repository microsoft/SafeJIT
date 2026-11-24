import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Text

/-! The interface of `SafeJIT.X86.Sep.Strlen`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `strlen`'s continuation: at `ra` with RAX = `s.length` and RSP popped. -/
abbrev strlenK (E : CoPset) (Φ : Byte → IP) (p sp ra : Addr) (s : List Byte) (dq dq' : DFrac)
    (pm pm' : Perm) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(∀ f', ⌜Cfg f' ∧ f' .RIP = ra ∧ f' .GPR = (Gr.set! 0 (BitVec.ofNat 64 s.length)).set! 4 (sp + 8)⌝ -∗
    bytesQ p dq pm (s ++ [0]) -∗ bytesQ sp dq' pm' (qword ra) -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

/-- **`strlen`.** Called with the C string `s` at RDI (`bytesQ`, any fraction, readable)
and the return address `ra` on the stack, `strlen` returns to `ra` with RAX =
`s.length`, RSP popped and the other general-purpose registers unchanged, giving the
resources back. -/
spec_theorem strlen_spec {E : CoPset} {Φ : Byte → IP} {s : List Byte} {ra : Addr} {dq dq' : DFrac}
    {pm pm' : Perm} {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = &strlen#64)
    (h0 : (0 : Byte) ∉ s) (hpr : pm.r = true) (hpr' : pm'.r = true) :
    ⊢ textCode -∗ bytesQ (f .GPR)[7]! dq pm (s ++ [0]) -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      strlenK E Φ (f .GPR)[7]! (f .GPR)[4]! ra s dq dq' pm pm' (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
