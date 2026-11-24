import SafeJIT.Holds
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Jit.Intf.XJState
import SafeJIT.X86.Jit.Intf.Helpers

/-! # The `struct J` helpers of `jit_compile`

The interface of the helpers of `src/x86_64/jit.c` that `jit_compile` calls and that touch more
of the `struct J` than the code buffer: `forget_all`, `strategy.isra.0`, `jump_to_pc_if`,
`guard_int`, `guard_bool.part.0`, `guard_array.constprop.0`, `elem_addr`, `load_double`,
`gen_ic_check.constprop.0` and `gen_binop.constprop.0`.

Each runs its model in `SafeJIT.X86.Jit` (`forgetAll`, `strategy`, `jumpToPcIf`, …): the binary
takes the compiler state `s` (`xjSt`, or `xjBuf` for `gen_ic_check`) to `(jexec m i s).2` and
returns `(jexec m i s).1`. The helpers that read `j->fn` (`forget_all`, `load_double`,
`gen_binop`) take `fn` at `j + 0` (`p`), its read-only fields (`fnRo p fi`) and, for
`gen_binop`, its type feedback `fb`; the model's input `i` agrees with them (`i.fc = fi.fc`,
`i.fb = fb`). The other helpers do not read `i`.

The `slots` bounds are the depths of `proofs/tools/x86_stack.py` plus four slots of slack. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `forget_all(j)` (`0x40b940`): forget the abstract types of the stack slots and locals
(`Jit.forgetAll`). -/
spec_theorem xh_forget_all_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} {j p pmp : Addr} {dq : DFrac} {fi : FnInfo} {i : Jit.JIn} {s : Jit.JS}
    (hcfg : Cfg f) (hrip : f .RIP = &forget_all#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 56 ≤ (f .GPR)[4]!.toNat)
    (h7 : (f .GPR)[7]! = j) (hfc : i.fc = fi.fc)
    (hst : s.stype.length = fi.fc.maxStack) (hlt : s.ltype.length = max fi.fc.nlocals 1) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ slots ((f .GPR)[4]! - 48) 6 -∗ ptsN j dq rwPerm 8 p -∗
      xjSt j pmp s -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - 48) 6 ∗ ptsN j dq rwPerm 8 p ∗ xjSt j pmp (Jit.jexec Jit.forgetAll i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `strategy.isra.0(code, feedback, pc)` (`0x40b9b0`), `strategy(fn, pc)` with `fn->code` and
`fn->feedback` passed directly: the code-generation strategy of the instruction at `pc`
(`Jit.strategy`). A leaf; it writes only `rax`, `rcx`, `rdx` and `rdi`. -/
spec_theorem xh_strategy_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} {dqc dqf : DFrac} {i : Jit.JIn} {pc : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &strategy#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 8 ≤ (f .GPR)[4]!.toNat)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 pc)
    (hpc : pc < i.fc.code.length) (hpf : pc < i.fb.length) (hpc' : pc < 2 ^ 31) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ bytesQ (f .GPR)[7]! dqc rwPerm i.fc.code -∗ bytesQ (f .GPR)[6]! dqf rwPerm i.fb -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        ⌜(f' .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (Jit.strategy i pc) ∧
          ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 4 → k ≠ 7 → (f' .GPR)[k]! = (f .GPR)[k]!⌝ ∗
        bytesQ (f .GPR)[7]! dqc rwPerm i.fc.code ∗ bytesQ (f .GPR)[6]! dqf rwPerm i.fb)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `jump_to_pc_if(j, cc, target_pc)` (`0x40bbd0`): a jump (`cc = none`, `CC_ALWAYS = -1`) or
conditional jump to the code of `target_pc`, recorded in `fix` (`Jit.jumpToPcIf`). -/
spec_theorem xh_jump_to_pc_if_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {pm : Perm} {j pmp : Addr} {i : Jit.JIn} {s : Jit.JS} {cc : Option Nat} {t : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &jump_to_pc_if#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 264 ≤ (f .GPR)[4]!.toNat)
    (h7 : (f .GPR)[7]! = j)
    (h6 : (f .GPR)[6]!.setWidth 32 = match cc with | none => 0xffffffff#32 | some c => BitVec.ofNat 32 c)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 t)
    (hcc : ∀ c, cc = some c → c < 16) (ht : t < s.pcMap.length) (ht' : t < 2 ^ 31)
    (hF : s.fix.length + 1 < 2 ^ 27) (hl : s.buf.length + 1024 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 256) 32 -∗ xjOs os -∗ xjSt j pmp s -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - 256) 32 ∗ xjOs os ∗ xjSt j pmp (Jit.jexec (Jit.jumpToPcIf cc t) i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `guard_int(j, r, k)` (`0x40ca50`): `r` (from stack slot `k`) must be an int32; unbox it
(`Jit.guardInt`). -/
spec_theorem xh_guard_int_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {pm : Perm} {j pmp : Addr} {i : Jit.JIn} {s : Jit.JS} {r k : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &guard_int#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 360 ≤ (f .GPR)[4]!.toNat)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 r)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 k)
    (hr : r < 16) (hk : k < s.stype.length) (hl : s.buf.length + 1024 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 352) 44 -∗ xjOs os -∗ xjSt j pmp s -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - 352) 44 ∗ xjOs os ∗ xjSt j pmp (Jit.jexec (Jit.guardInt r (k : Int)) i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `guard_bool.part.0(j, r, k)` (`0x40cd20`), `guard_bool(j, r, k)` once `stype[k] ≠ AT_BOOL`
(the caller checks that): `r` must be a boolean (`Jit.guardBool`). -/
spec_theorem xh_guard_bool_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {pm : Perm} {j pmp : Addr} {i : Jit.JIn} {s : Jit.JS} {r k : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &guard_bool#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 328 ≤ (f .GPR)[4]!.toNat)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 r)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 k)
    (hr : r < 16) (hk : k < s.stype.length) (hb : s.stype.getD k 0 ≠ Jit.AT_BOOL)
    (hl : s.buf.length + 1024 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 320) 40 -∗ xjOs os -∗ xjSt j pmp s -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - 320) 40 ∗ xjOs os ∗ xjSt j pmp (Jit.jexec (Jit.guardBool r (k : Int)) i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `guard_array.constprop.0(j, k)` (`0x40d160`), `guard_array(j, RDI, k)`: `rdi` must be an
Array; replace it by the Array pointer (`Jit.guardArray`). -/
spec_theorem xh_guard_array_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {pm : Perm} {j pmp : Addr} {i : Jit.JIn} {s : Jit.JS} {k : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &guard_array#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 344 ≤ (f .GPR)[4]!.toNat)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 k)
    (hk : k < s.stype.length) (hl : s.buf.length + 1024 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 336) 42 -∗ xjOs os -∗ xjSt j pmp s -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - 336) 42 ∗ xjOs os ∗
        xjSt j pmp (Jit.jexec (Jit.guardArray Jit.RDI (k : Int)) i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `elem_addr(j)` (`0x40cbb0`): bounds-check the index in `rsi` against the Array in `rdi`, and
the element's address into `T0` (`Jit.elemAddr`). -/
spec_theorem xh_elem_addr_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {pm : Perm} {j pmp : Addr} {i : Jit.JIn} {s : Jit.JS}
    (hcfg : Cfg f) (hrip : f .RIP = &elem_addr#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 328 ≤ (f .GPR)[4]!.toNat)
    (h7 : (f .GPR)[7]! = j) (hl : s.buf.length + 1024 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 320) 40 -∗ xjOs os -∗ xjSt j pmp s -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - 320) 40 ∗ xjOs os ∗ xjSt j pmp (Jit.jexec Jit.elemAddr i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `load_double(j, x, k)` (`0x40d490`): load stack slot `k` as a double into `xmm x`
(`Jit.loadDouble`). -/
spec_theorem xh_load_double_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {pm : Perm} {j p pmp : Addr} {dq : DFrac} {fi : FnInfo} {i : Jit.JIn} {s : Jit.JS} {x k : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &load_double#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 344 ≤ (f .GPR)[4]!.toNat)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 x)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 k) (hfc : i.fc = fi.fc)
    (hx : x < 16) (hk : k < s.stype.length) (hnl : fi.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 1024 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ slots ((f .GPR)[4]! - 336) 42 -∗ ptsN j dq rwPerm 8 p -∗
      xjOs os -∗ xjSt j pmp s -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - 336) 42 ∗ ptsN j dq rwPerm 8 p ∗ xjOs os ∗
        xjSt j pmp (Jit.jexec (Jit.loadDouble x (k : Int)) i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `gen_ic_check.constprop.0(j, miss)` (`0x40ce50`), `gen_ic_check(j, RDI, RSI, miss)`: the
receiver check of the inline caches (`Jit.genIcCheck`). Stores its three branches to the miss
path (the model's result) in `miss[0..3)` and returns `3`. -/
spec_theorem xh_gen_ic_check_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {pm : Perm} {j m : Addr} {w0 w1 w2 : BitVec 32} {i : Jit.JIn} {s : Jit.JS}
    (hcfg : Cfg f) (hrip : f .RIP = &gen_ic_check#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 344 ≤ (f .GPR)[4]!.toNat)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]! = m) (hl : s.buf.length + 1024 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 336) 42 -∗ xjOs os -∗ xjBuf j s.buf -∗
      ptsN m (.own 1) rwPerm 4 w0 -∗ ptsN (m + 4#64) (.own 1) rwPerm 4 w1 -∗
      ptsN (m + 8#64) (.own 1) rwPerm 4 w2 -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        ⌜(f' .GPR)[0]!.setWidth 32 = 3#32⌝ ∗ slots ((f .GPR)[4]! - 336) 42 ∗ xjOs os ∗
        xjBuf j (Jit.jexec (Jit.genIcCheck Jit.RDI Jit.RSI) i s).2.buf ∗
        ptsN m (.own 1) rwPerm 4
          (BitVec.ofNat 32 ((Jit.jexec (Jit.genIcCheck Jit.RDI Jit.RSI) i s).1.getD 0 0)) ∗
        ptsN (m + 4#64) (.own 1) rwPerm 4
          (BitVec.ofNat 32 ((Jit.jexec (Jit.genIcCheck Jit.RDI Jit.RSI) i s).1.getD 1 0)) ∗
        ptsN (m + 8#64) (.own 1) rwPerm 4
          (BitVec.ofNat 32 ((Jit.jexec (Jit.genIcCheck Jit.RDI Jit.RSI) i s).1.getD 2 0)))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `gen_binop.constprop.0(j, pc, op, d, branch_op, branch_target)` (`0x40d8d0`): the binary
operator `op` at `pc` on the stack slots `d - 2`, `d - 1`, fused with the conditional jump
`branch = some (branch_op, branch_target)` (`branch_op = -1` if none) (`Jit.genBinop`). -/
spec_theorem xh_gen_binop_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {pm : Perm} {j p pmp : Addr} {dq dqf : DFrac} {fi : FnInfo} {fb : List Byte}
    {i : Jit.JIn} {s : Jit.JS} {pc op d : Nat} {br : Option (Nat × Nat)}
    (hcfg : Cfg f) (hrip : f .RIP = &gen_binop#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 440 ≤ (f .GPR)[4]!.toNat)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 op) (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 d)
    (h8 : match br with
      | none => (f .GPR)[8]!.setWidth 32 = 0xffffffff#32
      | some (o, t) => (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 o ∧ (f .GPR)[9]!.setWidth 32 = BitVec.ofNat 32 t)
    (hfc : i.fc = fi.fc) (hfb : i.fb = fb)
    (hop : Jit.isBinop op = true) (hpc : pc < fi.fc.len) (hpf : pc < fb.length) (hpc' : pc < 2 ^ 31)
    (hd : 2 ≤ d) (hds : d ≤ s.stype.length) (hnl : fi.fc.nlocals + d < 2 ^ 20)
    (hbr : ∀ o t, br = some (o, t) → Jit.isCompare op = true ∧
      (o = Op.JMP_IF_FALSE ∨ o = Op.JMP_IF_TRUE) ∧ t < s.pcMap.length ∧ t < 2 ^ 31)
    (hF : s.fix.length + 1 < 2 ^ 27) (hl : s.buf.length + 2048 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ slots ((f .GPR)[4]! - 432) 54 -∗ ptsN j dq rwPerm 8 p -∗
      bytesQ fi.fbP dqf rwPerm fb -∗ xjOs os -∗ xjSt j pmp s -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - 432) 54 ∗ ptsN j dq rwPerm 8 p ∗ bytesQ fi.fbP dqf rwPerm fb ∗ xjOs os ∗
        xjSt j pmp (Jit.jexec (Jit.genBinop pc op (d : Int) br) i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end heap

end SafeJIT.X86.Sep
