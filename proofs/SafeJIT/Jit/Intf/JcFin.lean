import SafeJIT.Holds
import SafeJIT.Jit.Intf.JcExit
import SafeJIT.Jit.Intf.JcEntry

/-! The interface of `SafeJIT.Jit.JcFin`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `jit_compile`: from the fixups to the return (`mmap`, the `struct JitCode`, the frees). -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS]

end

section
variable [G : EngineGS]

/-- `40006ad4` to the return of `jit_compile`: map and protect the code, build the `JitCode`. -/
spec_theorem jc_fin {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pr : Perm} {i : JIn} {fi : FnInfo}
    {fp : Addr} {fb : List Byte} (p : Addr)
    (hE : JcE x y (x 2 - 496) fp) (hsp : (x 2).toNat % 16 = 0) (hsl : 960 ≤ (x 2).toNat)
    (hfp : fp.toNat % 16 = 0) (hpr : pr.r = true) (hw : i.fc.CodeWF) (hfc : i.fc = fi.fc)
    (hji : (compile i).failed = false → 4 * (compile i).buf.length < 2 ^ 31 → jitIn fi i) :
    ⊢ textCode -∗ □ rtRo pr -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ □ ((&opt#64 + 12#64) ↦ₘ{.discard} ⟨rwPerm, 0⟩) -∗
      □ ((&opt#64 + 13#64) ↦ₘ{.discard} ⟨rwPerm, 0⟩) -∗ jcSv (x 2 - 496) x -∗
      (∃ w : BitVec 64, ptsN (x 2 - 496 + 8) (.own 1) rwPerm 8 w) -∗
      (∃ w : BitVec 64, ptsN (x 2 - 496 + 16) (.own 1) rwPerm 8 w) -∗ jS24 (x 2 - 496) -∗
      slots (x 2 - 496 + 384) 1 -∗ anyBytes (x 2 - 496 + 32 + 345#64) 7 -∗
      jcW os (x 2 - 496) fp fi.fbP fb (compile i) -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ jitOk p fi (x' 10) -∗ slots (x 2 - 960) 120 -∗ osIs os -∗
        stdStreams os -∗ errno -∗ allocInv -∗ bytesQ fi.fbP (.own 1) rwPerm fb -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x40c#64, y, f⟩) {{ Φ }}

end
end SafeJIT.Jit
