import SafeJIT.Holds
import SafeJIT.Jit.Intf.JcLoop
import SafeJIT.Jit.Intf.JcSet

/-! The interface of `SafeJIT.Jit.JcHead`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `jit_compile`: the head of the main loop (`4000694c`), up to the dispatch on the opcode. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS]

theorem fnRo_ms {fp : Addr} {fi : FnInfo} :
    fnRo fp fi ⊢ ptsN (fp + 24#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.maxStack) := by
  unfold fnRo
  iintro ⟨-, -, -, Hp, -⟩
  iexact Hp
/-- A call of `forget_all(j)`. -/
spec_theorem w_forgetAll {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {i : JIn} {s : JS}
    {j fp : Addr} {dq : DFrac} {fi : FnInfo} {P : Addr}
    (hy0 : y 0 = 0) (hsp : (y 2).toNat % 16 = 0) (hj : j.toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (h10 : y 10 = j) (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) (hfc : i.fc = fi.fc)
    (hT : TL i s) :
    ⊢ textCode -∗ □ fnRo fp fi -∗ gbW os j fp dq (y 2) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gbW os j fp dq (y 2) (faState i s) -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&forget_all#64, y, f⟩) {{ Φ }}

/-- `4000694c`: the head of an iteration of the main loop. Unreachable instructions (`depth < 0`)
only clear their `pc_map` entries; the others (after resetting the types at jump targets) go to the
dispatch on the opcode, after the branch to the property instructions (`400072f4`, `400077e8`). -/
spec_theorem jc_head {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc : Nat} {t : JS} {Rf : IP}
    (h : JcH x y S fp pc) (hfc : i.fc = fi.fc) (hti : i.tgts = fi.tgts) (hbl : t.buf.length < 2 ^ 28) (hpc : pc < fi.fc.len) (hwk : fi.fc.Walk pc)
    (hpl : t.pcMap.length = fi.fc.len) (hT : TL i t)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ roImg pm -∗ □ fnRo fp fi -∗ jcW os S fp fi.fbP fb t -∗ Rf -∗
      (⌜fi.fc.depthAt pc < 0⌝ -∗ ∀ y', ⌜JcH x y' S fp (pc + opSize (fi.fc.byte pc))⌝ -∗ Rf -∗
        jcW os S fp fi.fbP fb (exec (clearPcMap (pc + 1) (opSize (fi.fc.byte pc) - 1)) i
          { t with pcMap := t.pcMap.set pc (-1) }).2 -∗
        WP (AExpr.run ⟨if pc + opSize (fi.fc.byte pc) < fi.fc.len then &jit_compile+0x288#64 else &jit_compile+0x3b0#64, y', f⟩)
          {{ Φ }}) -∗
      (⌜0 ≤ fi.fc.depthAt pc⌝ -∗ ∀ y', ⌜JcA x y' S fp fi.codeP pc (fi.fc.byte pc) (fi.fc.depthAt pc).toNat⌝ -∗ Rf -∗
        jcW os S fp fi.fbP fb (preInsn pc i t) -∗
        WP (AExpr.run ⟨if ¬ y' 22 < y' 23 then &jit_compile+0x2f8#64 else &jit_compile+0x7a4#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x288#64, y, f⟩) {{ Φ }}

end

end SafeJIT.Jit
