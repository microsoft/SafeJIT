import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.InterpLoop

/-! The interface of `SafeJIT.Sep.InterpVC`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

section vc
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}

/-! ### After the prologue: the frame set up, before entering the JIT or the loop -/

/-- The spill slots of `s0`, `s4`, `s8`-`s11`, filled only on the way into the loop. -/
def vcSu (s : Addr) : IP := wordsAt s vcDeoptL
/-- `40005094`: calling a non-function: a `TypeError`. Never returns. -/
spec_theorem vc_tyerr {y g : Nat → BitVec 64} (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr)
    (hsp : (y 2).toNat % 16 = 0) (hsl : 1360 ≤ (y 2).toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (y 10) -∗ vcSu (y 2) -∗ word8 (y 2 + 128) -∗
      word8 (y 2 + 120) -∗ word8 (y 2 + 104) -∗ word8 (y 2 + 96) -∗
      slots (y 2 - 1360) 170 -∗ rtWorld -∗ WP (AExpr.run ⟨&vm_call_body+0xa24#64, y, g⟩) {{ Φ }}

/-- `400046b4`: calling a bytecode function: check the VM and native stacks, save registers,
and set up the arguments. -/
spec_theorem vc_fn {y g : Nat → BitVec 64} {vs : List (BitVec 64)} {n : Nat}
    (hx0 : x 0 = 0) (hx3 : x 3 = gpAddr) (hxa : x 11 = a) (hsp : (x 2).toNat % 16 = 0)
    (hsl : 8 * vcW nj d ≤ (x 2).toNat) (hnj : nj ≤ 1000) (hd : d ≤ 20000) (hvl : vs.length < 2 ^ 31)
    (hal : a.toNat % 8 = 0) (htop : a.toNat + 8 * m = E.toNat) (hm : vs.length + n = m)
    (h0 : y 0 = 0) (h3 : y 3 = gpAddr) (h2 : y 2 = x 2 - 160) (h9 : y 9 = a) (h11 : y 11 = a)
    (h12 : y 12 = BitVec.ofNat 64 vs.length) (h23 : y 23 = p)
    (hk : Clobbers x y (2 :: 9 :: 23 :: callerSaved)) (hg : FKeep f g) :
    ⊢ rcx pm Φ E ob p fi -∗ slots (x 2 - 160) 2 -∗ word8 (x 2 - 144) -∗ word8 (x 2 - 136) -∗
      word8 (x 2 - 128) -∗ word8 (x 2 - 120) -∗ slots (x 2 - 112) 1 -∗ vcSu (x 2 - 160) -∗
      word8 (x 2 - 160 + 96) -∗ word8 (x 2 - 160 + 104) -∗ word8 (x 2 - 160 + 120) -∗
      word8 (x 2 - 160 + 128) -∗ ptsN (x 2 - 160 + 88) (.own 1) rwPerm 8 (x 23) -∗
      ptsN (x 2 - 160 + 136) (.own 1) rwPerm 8 (x 9) -∗ ptsN (x 2 - 160 + 152) (.own 1) rwPerm 8 (x 1) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * vcW nj d)) (vcW nj d - vcF) -∗
      globalsInv -∗ joinSt nj -∗ cdIs d -∗ vcKR x f nj d p vs m Φ -∗ vstk a vs -∗
      slots (a + BitVec.ofNat 64 (8 * vs.length)) n -∗ rtWorld -∗
      WP (AExpr.run ⟨&vm_call_body+0x60#64, y, g⟩) {{ Φ }}

end vc

end SafeJIT.Sep
