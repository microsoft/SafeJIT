import SafeJIT.Holds
import SafeJIT.Jit.Intf.JcFrame

/-! The interface of `SafeJIT.Jit.JcCall`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `jit_compile`: the `CALL` case. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem ext32_ofNat {m : Nat} (h : m < 2 ^ 32) :
    BitVec.extractLsb' 0 32 (BitVec.ofNat 64 m) = BitVec.ofNat 32 m := by
  apply BitVec.eq_of_toNat_eq; simp <;> omega
variable [G : EngineGS]

/-- `CALL argc` (`40007148`). -/
spec_theorem jc_call {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc k argc : Nat}
    (h : JcR x y S fp fi.codeP pc Sep.Op.CALL (k + argc + 1)) (hfc : i.fc = fi.fc)
    (hpcl : pc + 1 < fi.fc.code.length) (hb : fi.fc.byte (pc + 1) = argc)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k + argc + 1 < 2 ^ 20) (hl : s.buf.length + 30 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fbp fb s -∗
      jcK x f os S fp fbp fb Φ pc Sep.Op.CALL (exec (genInsn pc Sep.Op.CALL ((k + argc + 1 : Nat) : Int)) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0xb20#64, y, f⟩) {{ Φ }}
