import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.Heap
import SafeJIT.X86.Sep.Intf.Vfprintf
import SafeJIT.X86.Sep.Intf.ToStr
import SafeJIT.Sep.Model.CompErr

/-! The interface of `SafeJIT.X86.Sep.CompErr`, as on RV64 (`SafeJIT.Sep.Intf.CompErr`): the
compiler's context `cCtx`, its globals `cpVarsF` and the error exit `syntax_error`.

`syntax_error(fmt, …)` is variadic: the format's arguments are fetched (`VaF`) from its register
save area (RSI … R9, and XMM0 … XMM7 if AL ≠ 0; `RsaOk f 1`), with no stack arguments.  It
never returns, so it does not own its return address. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `cur_filename = fa` and `cur_line`, and `to_string`'s join state at depth `0` (which
`finish_function` needs to print the bytecode). -/
def cpVarsF (fa : Addr) : IP :=
  iprop(ptsN &cur_filename#64 (.own 1) rwPerm 8 fa ∗
    (∃ w : BitVec 32, ptsN &cur_line#64 (.own 1) rwPerm 4 w) ∗ joinSt 0)

/-- The compiler's persistent context: the runtime's, and the NUL-terminated file name `fn` at
`fa` (`cur_filename`), and `opt.dump_bytecode`. -/
def cCtx (pm : Perm) (fa : Addr) (fn : List Byte) : IP :=
  iprop(rtCtx pm ∗ ⌜fa ≠ 0 ∧ 0 ∉ fn ∧ fn.length < 2 ^ 47⌝ ∗
    (∃ pq : Perm, ⌜pq.r = true⌝ ∗ bytesQ fa .discard pq (fn ++ [0])) ∗
    ∃ b : Byte, ptsN &opt+0xe#64 .discard rwPerm 1 b)
instance {pm fa fn} : Persistent (cCtx pm fa fn) := by unfold cCtx; infer_instance
theorem cCtx_rt {pm : Perm} {fa : Addr} {fn : List Byte} : cCtx pm fa fn ⊢ rtCtx pm := by
  unfold cCtx; iintro ⟨H, -⟩; iexact H

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `syntax_error(fmt, …)` (`0x401350`): print `file:line: SyntaxError: `, the formatted message
and a newline to `stderr`, and exit with status 1. -/
spec_theorem syntax_error_spec {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm pf : Perm} {dqf : DFrac}
    {fs : List Byte} {args : List (BitVec 64)} {ss : List StrR} {fa : Addr} {fn : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &syntax_error#64) (hal : (f .GPR)[4]!.toNat % 16 = 8)
    (hsl : 1800 ≤ (f .GPR)[4]!.toNat) (hpf : pf.r = true) (h0 : 0 ∉ fs) (hfs : fs.length < 2 ^ 64)
    (hva : ∀ R, RsaOk f 1 R → VaF R [] fs ⟨8, 48, 0⟩ args)
    (hV : ∃ mr, FmtS fs args ss mr ∧ mr < 2 ^ 64) :
    ⊢ □ cCtx pm fa fn -∗ cpVarsF fa -∗ slots ((f .GPR)[4]! - 1792) 224 -∗ rtWorld -∗
      bytesQ (f .GPR)[7]! dqf pf (fs ++ [0]) -∗ strsAt ss -∗ Φ 1 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `syntax_error(msg)` with a literal message `s` (no `%`) in `.rodata`. -/
spec_theorem syntax_error_lit {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &syntax_error#64) (hal : (f .GPR)[4]!.toNat % 16 = 8)
    (hsl : 1800 ≤ (f .GPR)[4]!.toNat) (hs : RoHas (f .GPR)[7]! (s ++ [0])) (h0 : 0 ∉ s)
    (h37 : 37 ∉ s) :
    ⊢ □ cCtx pm fa fn -∗ cpVarsF fa -∗ slots ((f .GPR)[4]! - 1792) 224 -∗ rtWorld -∗ Φ 1 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end heap

end SafeJIT.X86.Sep
