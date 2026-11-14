import SafeJIT.Holds
import SafeJIT.Jit.Intf.JcElem

/-! The interface of `SafeJIT.Jit.JcSet`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-!
# `jit_compile`: `SET_ELEM`
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem shl2_nat (k : Nat) : BitVec.ofNat 64 k <<< 2 = BitVec.ofNat 64 (4 * k) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mul_comm, Nat.mul_mod]
variable [G : EngineGS]

/-- The continuation of `SET_ELEM`, which also gets back the spill slot at `S + 24`. -/
abbrev jcK24 (x f : Nat → BitVec 64) (os : OS) (S fp fbp : Addr) (fb : List Byte) (Φ : Byte → IP)
    (pc op : Nat) (r : Nat × JS) : IP :=
  iprop((∃ w : BitVec 64, ptsN (S + 24#64) (.own 1) rwPerm 8 w) -∗ jcK x f os S fp fbp fb Φ pc op r)
/-- `SET_ELEM` (`40007364`). -/
spec_theorem jc_selem {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc k : Nat}
    (h : JcR x y S fp fi.codeP pc Sep.Op.SET_ELEM (k + 3)) (hfc : i.fc = fi.fc) (hfb : i.fb = fb)
    (hpcl : pc < fi.fc.len) (hpfb : pc < fb.length) (hfz : fbAt i pc ≠ 0)
    (hk : k + 2 < s.stype.length) (hn : fi.fc.nlocals + k + 3 < 2 ^ 20) (hl : s.buf.length + 64 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fi.fbP fb s -∗
      (∃ w : BitVec 64, ptsN (S + 24#64) (.own 1) rwPerm 8 w) -∗
      jcK24 x f os S fp fi.fbP fb Φ pc Sep.Op.SET_ELEM (exec (genInsn pc Sep.Op.SET_ELEM ((k + 3 : Nat) : Int)) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0xc2c#64, y, f⟩) {{ Φ }}
