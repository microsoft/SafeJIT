import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.Printf

/-! The interface of `SafeJIT.X86.Sep.Vfprintf`, as on RV64 (`SafeJIT.Sep.Intf.Vfprintf`):
`vfprintf(f, fmt, ap)` and `fprintf(f, fmt, …)`.

`fprintf` spills its register arguments RDX … R9 (and, when AL ≠ 0, XMM0 … XMM7) to a register
save area on its stack and passes `vfprintf` a fresh `va_list` with `gp_offset = 16`,
`fp_offset = 48` and its caller's stack arguments as overflow area.  `RsaOk f gi R` says what
the register save area `R` holds; the specification only demands that the format's arguments
`args` are fetched from every such `R`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The 22 words of a variadic function's register save area: the integer argument registers
from the `gi`-th on (RDI, RSI, RDX, RCX, R8, R9), and, if AL ≠ 0, XMM0 … XMM7 (low halves) at
words `6, 8, …, 20`. -/
def RsaOk (f : Regs) (gi : Nat) (R : List (BitVec 64)) : Prop :=
  R.length = 22 ∧ (∀ i, gi ≤ i → i < 6 → R.getD i 0 = (f .GPR)[[7, 6, 2, 1, 8, 9].getD i 0]!) ∧
    ((f .GPR)[0]!.setWidth 8 ≠ 0 → ∀ j, j < 8 → R.getD (6 + 2 * j) 0 = (f .ZMM)[j]!.extractLsb' 0 64)

/-- `vfprintf(f, fmt, ap)`: `__fmt` into a stream sink on `f`, flushing it if unbuffered. -/
spec_theorem vfprintf_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {fd u af : BitVec 32} {pos m : Nat} {dqf : DFrac} {pf : Perm} {fs : List Byte}
    {dqr : DFrac} {pr : Perm} {dqa : DFrac} {pa : Perm} {rsa ov : Addr} {c : VaCur} {R O args : List (BitVec 64)} {ss : List StrR}
    {pm : Perm}
    (hcfg : Cfg f) (hrip : f .RIP = &vfprintf#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hpf : pf.r = true) (hprr : pr.r = true) (hpa : pa.r = true) (h0 : 0 ∉ fs)
    (hm : m < 2 ^ 64) (hfs : fs.length < 2 ^ 64) (hpm : pm.r = true)
    (hva : VaF R O fs c args) (hV : ∃ mr, FmtS fs args ss mr ∧ mr ≤ m) (hfp : (f .GPR)[7]! ≠ 0)
    (hout : OutFd os fd) (hsl : 1352 ≤ (f .GPR)[4]!.toNat) :
    ⊢ textCode -∗ □ fmtRo pm -∗ slots ((f .GPR)[4]! - 1344) 168 -∗ osIs os -∗
      fileAt (f .GPR)[7]! fd u af pos -∗ bytesQ (f .GPR)[6]! dqf pf (fs ++ [0]) -∗
      vaAt (f .GPR)[2]! rsa ov c dqr pr dqa pa R O -∗ strsAt ss -∗ bnAt eBn -∗ anyBytes eDig 780 -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(∃ os' c', ⌜SameFds os os'⌝ ∗
        slots ((f .GPR)[4]! - 1344) 168 ∗ osIs os' ∗
        (∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt (f .GPR)[7]! fd u af pos) ∗
        bytesQ (f .GPR)[6]! dqf pf (fs ++ [0]) ∗ vaAt (f .GPR)[2]! rsa ov c' dqr pr dqa pa R O ∗ strsAt ss ∗
        bnAt eBn ∗ anyBytes eDig 780)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `fprintf(f, fmt, …)`: the variadic arguments come from RDX … R9 / XMM0 … XMM7 and then from
the caller's stack arguments `O` at `RSP + 8`. -/
spec_theorem fprintf_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {fd u af : BitVec 32} {pos m : Nat} {dqf : DFrac} {pf : Perm} {fs : List Byte}
    {dqo : DFrac} {po : Perm} {O args : List (BitVec 64)} {ss : List StrR} {pm : Perm}
    (hcfg : Cfg f) (hrip : f .RIP = &fprintf#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hpf : pf.r = true) (hpo : po.r = true) (h0 : 0 ∉ fs)
    (hm : m < 2 ^ 64) (hfs : fs.length < 2 ^ 64) (hpm : pm.r = true)
    (hva : ∀ R, RsaOk f 2 R → VaF R O fs ⟨16, 48, 0⟩ args) (hV : ∃ mr, FmtS fs args ss mr ∧ mr ≤ m)
    (hfp : (f .GPR)[7]! ≠ 0) (hout : OutFd os fd) (hsl : 1576 ≤ (f .GPR)[4]!.toNat) :
    ⊢ textCode -∗ □ fmtRo pm -∗ slots ((f .GPR)[4]! - 1568) 196 -∗ osIs os -∗
      fileAt (f .GPR)[7]! fd u af pos -∗ bytesQ (f .GPR)[6]! dqf pf (fs ++ [0]) -∗
      argsAt ((f .GPR)[4]! + 8) dqo po O -∗ strsAt ss -∗ bnAt eBn -∗ anyBytes eDig 780 -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(∃ os', ⌜SameFds os os'⌝ ∗
        slots ((f .GPR)[4]! - 1568) 196 ∗ osIs os' ∗
        (∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt (f .GPR)[7]! fd u af pos) ∗
        bytesQ (f .GPR)[6]! dqf pf (fs ++ [0]) ∗ argsAt ((f .GPR)[4]! + 8) dqo po O ∗ strsAt ss ∗
        bnAt eBn ∗ anyBytes eDig 780)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
