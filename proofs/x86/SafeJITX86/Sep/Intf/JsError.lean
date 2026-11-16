import SafeJIT.Holds
import SafeJITX86.Sep.Intf.Heap
import SafeJITX86.Sep.Intf.Vfprintf

/-! The interface of `js_error`, as on RV64 (`js_error_spec` and `js_error_lit` in
`SafeJIT.Sep.Intf.Runtime`).  (Stated here for its callers `global_index`, `prop_index` and
`rt_unop`; the proof belongs with `xrealloc` and the rest of the runtime.)

`js_error(fmt, ...)` (`0x405ff0`) is variadic: it spills RSI … R9 (and XMM0 … XMM7 if AL ≠ 0)
to a register save area and calls `vfprintf` with `gp_offset = 8`, `fp_offset = 48` and its
caller's stack arguments as overflow area.  Its read-only data (`fmtRo`, `rtRo`) is part of
`roImg`, hence the context `rtCtx`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `js_error(fmt, ...)` (`0x405ff0`): flush `stdout`, print `Uncaught ` and the formatted
message to `stderr`, and exit with status 1.  It never returns. -/
spec_theorem js_error_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {pm pf po : Perm} {dqf dqo : DFrac} {fs : List Byte} {O args : List (BitVec 64)}
    {ss : List StrR}
    (hcfg : Cfg f) (hrip : f .RIP = &js_error#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1560 ≤ (f .GPR)[4]!.toNat)
    (hpf : pf.r = true) (hpo : po.r = true) (h0 : 0 ∉ fs) (hfs : fs.length < 2 ^ 64)
    (hva : ∀ R, RsaOk f 1 R → VaF R O fs ⟨8, 48, 0⟩ args) (hV : ∃ mr, FmtS fs args ss mr ∧ mr < 2 ^ 64) :
    ⊢ □ rtCtx pm -∗ slots ((f .GPR)[4]! - 1552) 194 -∗ osIs os -∗
      stdStreams os -∗ bytesQ (f .GPR)[7]! dqf pf (fs ++ [0]) -∗ argsAt ((f .GPR)[4]! + 8) dqo po O -∗
      strsAt ss -∗ bnAt eBn -∗ anyBytes eDig 780 -∗ Φ 1 -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `js_error(fmt)` with a `%`-free format. -/
spec_theorem js_error_lit {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {pm pf : Perm} {dqf : DFrac} {fs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &js_error#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1560 ≤ (f .GPR)[4]!.toNat)
    (hpf : pf.r = true) (h0 : 0 ∉ fs) (hp : 37 ∉ fs) (hfs : fs.length < 2 ^ 64) :
    ⊢ □ rtCtx pm -∗ slots ((f .GPR)[4]! - 1552) 194 -∗ osIs os -∗
      stdStreams os -∗ bytesQ (f .GPR)[7]! dqf pf (fs ++ [0]) -∗ bnAt eBn -∗ anyBytes eDig 780 -∗ Φ 1 -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
