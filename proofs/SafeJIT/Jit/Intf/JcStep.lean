import SafeJIT.Holds
import SafeJIT.Jit.Intf.JcCase
import SafeJIT.Jit.Intf.JcObj
import SafeJIT.Jit.Intf.JcHead

/-! The interface of `SafeJIT.Jit.JcStep`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `jit_compile`: one iteration of the main loop (`genStep`), from the loop head back to it. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS]

/-- **One iteration of the main loop**: from the loop head (`4000694c`) at `pc` with state `t`, the
code that `genStep pc` emits is written, and control returns to the loop test with the new state. -/
spec_theorem jc_step {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc : Nat} {t : JS}
    (h : JcH x y S fp pc) (hfc : i.fc = fi.fc) (hti : i.tgts = fi.tgts) (hfb : i.fb = fb)
    (hcs : i.consts = fi.consts) (hics : i.ics = fi.icsP) (hwf : fi.fc.CodeWF) (hcn : fi.consts.length = fi.fc.nconsts)
    (hpc : pc < fi.fc.len) (hwk : fi.fc.Walk pc) (hfbl : fi.fc.len ≤ fb.length)
    (hpl : t.pcMap.length = fi.fc.len) (hT : TL i t) (hw : FixW t)
    (hl : t.buf.length + 200 < 2 ^ 28) (hde : t.deoptExit < 2 ^ 28) (hep : t.epilogue < 2 ^ 28)
    (hnx : pc + (exec (genStep pc) i t).1.1 ≤ fi.fc.len)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jTbl S -∗ jS24 S -∗
      jcW os S fp fi.fbP fb t -∗
      (∀ y', ⌜JcH x y' S fp (pc + (exec (genStep pc) i t).1.1)⌝ -∗ jTbl S -∗ jS24 S -∗
        jcW os S fp fi.fbP fb (exec (genStep pc) i t).2 -∗
        WP (AExpr.run ⟨if pc + (exec (genStep pc) i t).1.1 < fi.fc.len then &jit_compile+0x288#64 else &jit_compile+0x3b0#64,
          y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x288#64, y, f⟩) {{ Φ }}

end

end SafeJIT.Jit
