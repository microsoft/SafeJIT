import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.FmtE
import SafeJIT.Sep.Model.Printf

/-! The interface of `SafeJIT.X86.Sep.Printf`, as on RV64 (`SafeJIT.Sep.Intf.Printf`): the
format-string interpreter `__fmt(o, fmt, ap)`.

As on RV64 its specification is phrased with the abstract directive parser `parseDir`, the
argument words `args` and the `%s` strings `ss` (`FmtS fs args ss m`: the format emits at most
`m` bytes).  On x86 `ap` points to a System V `va_list`
`{gp_offset, fp_offset, overflow_arg_area, reg_save_area}`: an integer argument comes from the
register save area while `gp_offset < 48`, a double while `fp_offset < 176`, and otherwise from
the overflow area.  `vaAt` owns the header and (fractionally) the two areas; `VaF` says that
fetching the arguments of the format's directives, in order, yields `args`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-! ## `va_list` -/

/-- A `va_list`'s cursor: the `gp_offset` and `fp_offset` into the register save area and the
number `k` of overflow words consumed. -/
structure VaCur where
  gp : Nat
  fp : Nat
  k : Nat

/-- Fetch the next argument from the register save area words `R` / overflow words `O`: a
double (`dbl`) or an integer word. -/
def vaNext (R O : List (BitVec 64)) (dbl : Bool) (c : VaCur) : BitVec 64 × VaCur :=
  if dbl then
    if c.fp < 176 then (R.getD (c.fp / 8) 0, ⟨c.gp, c.fp + 16, c.k⟩) else (O.getD c.k 0, ⟨c.gp, c.fp, c.k + 1⟩)
  else if c.gp < 48 then (R.getD (c.gp / 8) 0, ⟨c.gp + 8, c.fp, c.k⟩) else (O.getD c.k 0, ⟨c.gp, c.fp, c.k + 1⟩)

/-- Fetch arguments of the classes `cls` (`true` for a double). -/
def vaTake (R O : List (BitVec 64)) : List Bool → VaCur → List (BitVec 64) × VaCur
  | [], c => ([], c)
  | b :: bs, c =>
    ((vaNext R O b c).1 :: (vaTake R O bs (vaNext R O b c).2).1, (vaTake R O bs (vaNext R O b c).2).2)

/-- The classes of the arguments a directive reads: `*` width, `*` precision (integers), then
the value (a double for `%e`/`%E`). -/
def dirCls (d : Dir) : List Bool :=
  (if d.wstar then [false] else []) ++ (if d.prec = some none then [false] else []) ++
    (if d.hasArg then [d.conv == 101 || d.conv == 69] else [])

/-- Fetching the arguments of the format `fs` from the cursor `c` yields (a prefix of) `args`,
within the overflow words `O`. -/
inductive VaF (R O : List (BitVec 64)) : List Byte → VaCur → List (BitVec 64) → Prop
  | nil (c : VaCur) (args : List (BitVec 64)) : VaF R O [] c args
  | lit (b : Byte) (t : List Byte) (c : VaCur) (args : List (BitVec 64)) :
      b ≠ 37 → VaF R O t c args → VaF R O (b :: t) c args
  | dir (t : List Byte) (c c' : VaCur) (args : List (BitVec 64)) :
      vaTake R O (dirCls (parseDir t)) c = (args.take (parseDir t).nargs, c') →
      (parseDir t).nargs ≤ args.length → c'.k ≤ O.length →
      VaF R O (parseDir t).rest c' (args.drop (parseDir t).nargs) → VaF R O (37 :: t) c args

/-- A `va_list` at `ap` with cursor `c`, register save area `rsa` holding the 22 words `R`
(owned with `dqr`/`pr`) and overflow area `ov` holding `O` (owned with `dq`/`p`). -/
def vaAt (ap rsa ov : Addr) (c : VaCur) (dqr : DFrac) (pr : Perm) (dq : DFrac) (p : Perm)
    (R O : List (BitVec 64)) : IP :=
  iprop(⌜c.gp % 8 = 0 ∧ c.gp ≤ 48 ∧ c.fp % 16 = 0 ∧ 48 ≤ c.fp ∧ c.fp ≤ 176 ∧ R.length = 22 ∧
      c.k ≤ O.length⌝ ∗
    ptsN ap (.own 1) rwPerm 4 (BitVec.ofNat _ c.gp) ∗ ptsN (ap + 4) (.own 1) rwPerm 4 (BitVec.ofNat _ c.fp) ∗
    ptsN (ap + 8) (.own 1) rwPerm 8 (ov + BitVec.ofNat 64 (8 * c.k)) ∗ ptsN (ap + 8 + 8) (.own 1) rwPerm 8 rsa ∗
    argsAt rsa dqr pr R ∗ argsAt ov dq p O)

/-! ## Read-only data -/

/-- A jump table of 8-byte absolute addresses: `g 0`, …, `g (n - 1)`. -/
def tblQ (g : Nat → BitVec 64) : Nat → List Byte
  | 0 => []
  | n + 1 => tblQ g n ++ bytesOf 8 (g n)

/-- `__fmt`'s jump-table targets, indexed by the conversion byte `c` (`c - 88 ≤ 32`). -/
def tgtX (c : Byte) : BitVec 64 :=
  if c = 88 ∨ c = 117 ∨ c = 120 then &__fmt+0x23a#64 else if c = 99 then &__fmt+0x330#64
  else if c = 100 ∨ c = 105 then &__fmt+0x2c8#64 else if c = 115 then &__fmt+0x382#64
  else &__fmt+0x623#64

/-- The `.rodata` that `__fmt` and its callees read. -/
abbrev fmtRo (pm : Perm) : IP :=
  iprop(bytesQ &rodata+0x1550#64 .discard pm (tblQ (fun k => tgtX (BitVec.ofNat 8 (k + 88))) 33) ∗
    bytesQ &"%"#64 .discard pm [37] ∗ bytesQ &"[jit] OSR into %s at pc %d\n"+0x1b#64 .discard pm [0] ∗
    bytesQ &"(null)"#64 .discard pm [40, 110, 117, 108, 108, 41, 0] ∗
    (∃ du dl : List Byte, ⌜du.length = 16 ∧ dl.length = 16⌝ ∗
      bytesQ &"0123456789ABCDEF"#64 .discard pm du ∗ bytesQ &"0123456789abcdef"#64 .discard pm dl) ∗
    bytesQ &"--"+0x1#64 .discard pm [45] ∗ bytesQ &"."#64 .discard pm [46] ∗ eStrs pm ∗ padRo pm)

/-! ## `__fmt` -/

/-- `__fmt(o, fmt, ap)`: interpret the format `fs`, emitting at most `m` bytes (an `e` if it
reaches a lowercase `%e` of a finite double). -/
spec_theorem fmt_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {acc : List Byte} {r m : Nat} {dqf : DFrac} {pf : Perm} {fs : List Byte}
    {dqr : DFrac} {pr : Perm} {dqa : DFrac} {pa : Perm} {rsa ov : Addr} {c : VaCur} {R O args : List (BitVec 64)} {ss : List StrR}
    {pm : Perm}
    (hcfg : Cfg f) (hrip : f .RIP = &__fmt#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hpf : pf.r = true) (hprr : pr.r = true) (hpa : pa.r = true) (h0 : 0 ∉ fs)
    (hmr : m ≤ r) (hr64 : r < 2 ^ 64) (hfs : fs.length < 2 ^ 64) (hpm : pm.r = true)
    (hva : VaF R O fs c args) (hV : ∃ mr, FmtS fs args ss mr ∧ mr ≤ m) :
    ⊢ textCode -∗ □ fmtRo pm -∗ slots ((f .GPR)[4]! - 1296) 162 -∗ osIs os -∗
      sinkAt os (f .GPR)[7]! acc r -∗ bytesQ (f .GPR)[6]! dqf pf (fs ++ [0]) -∗
      vaAt (f .GPR)[2]! rsa ov c dqr pr dqa pa R O -∗ strsAt ss -∗ bnAt eBn -∗ anyBytes eDig 780 -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(∃ os' out c',
        ⌜SameFds os os' ∧ out.length ≤ m ∧ (EObA fs args → (101#8 : Byte) ∈ out)⌝ ∗
        slots ((f .GPR)[4]! - 1296) 162 ∗ osIs os' ∗ sinkAt os' (f .GPR)[7]! (acc ++ out) (r - out.length) ∗
        bytesQ (f .GPR)[6]! dqf pf (fs ++ [0]) ∗ vaAt (f .GPR)[2]! rsa ov c' dqr pr dqa pa R O ∗ strsAt ss ∗
        bnAt eBn ∗ anyBytes eDig 780)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
