import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.Vfprintf
import SafeJIT.Sep.Model.Snprintf

/-! The interface of `SafeJIT.X86.Sep.Snprintf`, as on RV64 (`SafeJIT.Sep.Intf.Snprintf`):
`snprintf(buf, cap, fmt, …)` and `sprintf(buf, fmt, …)`.

Both spill their register arguments into a register save area, build a buffer-mode sink on
their stack, run `__fmt` and NUL-terminate the buffer.  The variadic arguments are fetched as
by `fprintf` (see `RsaOk`), from the caller's stack arguments `O` at `RSP + 8` once the
registers run out.  The `int` result is the low half of RAX. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `snprintf(buf, cap, fmt, …)` with `cap ≠ 0`. -/
spec_theorem snprintf_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {m : Nat} {dqf : DFrac} {pf : Perm} {fs : List Byte}
    {dqo : DFrac} {po : Perm} {O args : List (BitVec 64)} {ss : List StrR} {pm : Perm} {ws0 : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &snprintf#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hpf : pf.r = true) (hpo : po.r = true) (h0 : 0 ∉ fs)
    (hfs : fs.length < 2 ^ 64) (hpm : pm.r = true)
    (hva : ∀ R, RsaOk f 3 R → VaF R O fs ⟨24, 48, 0⟩ args) (hV : ∃ mr, FmtS fs args ss mr ∧ mr ≤ m)
    (hcap : (f .GPR)[6]! ≠ 0) (hmc : m + (f .GPR)[6]!.toNat + 1 < 2 ^ 64)
    (hsl : 1576 ≤ (f .GPR)[4]!.toNat) (hws0 : ws0.length = (f .GPR)[6]!.toNat) :
    ⊢ textCode -∗ □ fmtRo pm -∗ slots ((f .GPR)[4]! - 1568) 196 -∗ osIs os -∗
      bytesAt (f .GPR)[7]! rwPerm ws0 -∗ bytesQ (f .GPR)[2]! dqf pf (fs ++ [0]) -∗
      argsAt ((f .GPR)[4]! + 8) dqo po O -∗ strsAt ss -∗ bnAt eBn -∗ anyBytes eDig 780 -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(∃ os' out ws,
        ⌜SameFds os os' ∧ out.length ≤ m ∧ (EObA fs args → (101#8 : Byte) ∈ out) ∧
          SnOut (f .GPR)[6]!.toNat out ws ∧ (f' .GPR)[0]!.setWidth 32 = (pfRet out.length).setWidth 32⌝ ∗
        slots ((f .GPR)[4]! - 1568) 196 ∗ osIs os' ∗ bytesAt (f .GPR)[7]! rwPerm ws ∗
        bytesQ (f .GPR)[2]! dqf pf (fs ++ [0]) ∗ argsAt ((f .GPR)[4]! + 8) dqo po O ∗ strsAt ss ∗
        bnAt eBn ∗ anyBytes eDig 780)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `sprintf`'s initial `{cap, len} = {SIZE_MAX, 0}` in `.rodata`. -/
abbrev sprRo (pm : Perm) : IP :=
  iprop(bytesQ &rodata+0x11a0#64 .discard pm (bytesOf 8 0xffffffffffffffff#64 ++ bytesOf 8 0#64))

/-- `sprintf(buf, fmt, …)` emitting at most `m` bytes into the `m + 1` bytes at `buf`. -/
spec_theorem sprintf_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {m : Nat} {dqf : DFrac} {pf : Perm} {fs : List Byte}
    {dqo : DFrac} {po : Perm} {O args : List (BitVec 64)} {ss : List StrR} {pm : Perm} {ws0 : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &sprintf#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hpf : pf.r = true) (hpo : po.r = true) (h0 : 0 ∉ fs)
    (hfs : fs.length < 2 ^ 64) (hpm : pm.r = true)
    (hva : ∀ R, RsaOk f 2 R → VaF R O fs ⟨16, 48, 0⟩ args) (hV : ∃ mr, FmtS fs args ss mr ∧ mr ≤ m)
    (hm : m + 2 < 2 ^ 64) (hsl : 1560 ≤ (f .GPR)[4]!.toNat) (hws0 : ws0.length = m + 1) :
    ⊢ textCode -∗ □ fmtRo pm -∗ □ sprRo pm -∗ slots ((f .GPR)[4]! - 1552) 194 -∗ osIs os -∗
      bytesAt (f .GPR)[7]! rwPerm ws0 -∗ bytesQ (f .GPR)[6]! dqf pf (fs ++ [0]) -∗
      argsAt ((f .GPR)[4]! + 8) dqo po O -∗ strsAt ss -∗ bnAt eBn -∗ anyBytes eDig 780 -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(∃ os' out ws,
        ⌜SameFds os os' ∧ out.length ≤ m ∧ (EObA fs args → (101#8 : Byte) ∈ out) ∧
          SnOut (m + 1) out ws ∧ (f' .GPR)[0]!.setWidth 32 = (pfRet out.length).setWidth 32⌝ ∗
        slots ((f .GPR)[4]! - 1552) 194 ∗ osIs os' ∗ bytesAt (f .GPR)[7]! rwPerm ws ∗
        bytesQ (f .GPR)[6]! dqf pf (fs ++ [0]) ∗ argsAt ((f .GPR)[4]! + 8) dqo po O ∗ strsAt ss ∗
        bnAt eBn ∗ anyBytes eDig 780)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
