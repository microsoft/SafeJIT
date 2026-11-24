import SafeJIT.X86.SpecParam
import SafeJIT.X86.Jit.Intf.Inv

/-! The interface of helper calls in x86 JIT code (`SafeJIT.X86.Jit.XCall`): `callHelper h`
spills the register locals (`spillB`) and calls the runtime function `helpers[h]` through the
absolute address of its `helpers` entry (`call [disp32]`, bytes `ff 14 25 disp32`) on the native
stack below the JIT code's frame (`xjStk`), lending it the runtime's world. -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of the call `callHelper h` emits after the spills: `call [helpers + 8h]`. -/
def xjCallB (h : Nat) : List Byte := absB 0 0xff 2 (helpersAddr + BitVec.ofNat 64 (h * 8))

/-- The bytes `callHelper h` emits for `i`. -/
def xjHelperB (i : JIn) (h : Nat) : List Byte := spillB 0 (xjNl i) ++ xjCallB h

/-- The runtime function `helpers[h]` (`src/x86_64/jit.c`). -/
def xjHelperFn (h : Nat) : BitVec 64 :=
  [&rt_binop#64, &rt_unop#64, &rt_truthy#64, &rt_get_elem#64, &rt_set_elem#64, &rt_get_length#64,
   &rt_new_array#64, &rt_call#64, &rt_new_object#64, &rt_get_prop#64, &rt_set_prop#64].getD h 0

section
variable [G : EngineGS] [HG : HeapGS]

/-- The continuation of a helper called with registers `g` (returning to `ra`): it gives back a
valid value in `rax` satisfying `P`, the native stack it used and the world. -/
abbrev xjRtK (ε : XJEnv) (Φ : Byte → IP) (g : Regs) (ra : Addr) (W : Nat)
    (P : BitVec 64 → Prop) : IP :=
  retK ε.msk Φ (g .GPR)[4]! ra (.own 1) rwPerm (g .GPR) (fun f' => iprop(
    □ valOk (f' .GPR)[0]! ∗ ⌜P (f' .GPR)[0]!⌝ ∗
    slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * W)) W ∗ rtWorld ∗ joinSt ε.nj))

/-- **A call of the runtime helper `h`** at `jpc ε.B n` (after spilling the register locals),
whose specification (`hspec`, from the helper's entry state `g`: the registers of the call with
`rsp` pushed) uses `W` words of native stack below its return address and the world, and returns
a valid value satisfying `P`; `Q` are its preconditions on the arguments. The code continues
after the call with the callee-saved registers (the pinned ones and the register locals) intact. -/
spec_theorem xwp_rtCall {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {n h W : Nat}
    {Q : IP} {P : BitVec 64 → Prop} (hh : h < 11) (hW : W + 8 ≤ xjW ε)
    (hspec : ∀ g : Regs, Cfg g → g .RIP = xjHelperFn h → g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) →
      (g .GPR)[4]!.toNat % 16 = 8 → 8 * W ≤ (g .GPR)[4]!.toNat → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ Q -∗ slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * W)) W -∗ rtWorld -∗
        joinSt ε.nj -∗ bytesQ (g .GPR)[4]! (.own 1) rwPerm (qword (jpc ε.B (n + (xjHelperB ε.i h).length))) -∗
        xjRtK ε Φ g (jpc ε.B (n + (xjHelperB ε.i h).length)) W P -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }})
    (hr : XRegsOk ε f ls) (hls : ls.length = ε.i.fc.nlocals) (hrip : f .RIP = jpc ε.B n)
    (hs : JSeg (compile ε.i).buf n (xjHelperB ε.i h)) :
    ⊢ xjCtx ε Φ -∗ Q -∗ xjRes ε Φ ls st -∗
      ▷ (∀ f', ⌜XRegsOk ε f' ls ∧ (∀ r ∈ calleeSaved, (f' .GPR)[r]! = (f .GPR)[r]!) ∧
          f' .RIP = jpc ε.B (n + (xjHelperB ε.i h).length) ∧ P (f' .GPR)[0]!⌝ -∗ □ valOk (f' .GPR)[0]! -∗
        xjRes ε Φ ls st -∗ WP (AExpr.run f') @ Stuckness.NotStuck; ε.msk {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }}

end

end SafeJIT.X86.Jit
