import SafeJIT.Holds
import SafeJIT.Jit.Intf.JcStep

/-! The interface of `SafeJIT.Jit.JcIter`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `jit_compile`: the main loop, by induction over the trajectory `traj`. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem TL.startState (i : JIn) : TL i (startState i) := by
  rw [startState_eq]; simp [TL, faState]
theorem traj_bounds {i : JIn} (hwf : i.fc.CodeWF) (n : Nat) :
    (traj i n).2.buf.length + 200 < 2 ^ 28 ∧ (traj i n).2.deoptExit < 2 ^ 28 ∧
      (traj i n).2.epilogue < 2 ^ 28 := by
  have h1 := compile_len i n
  have h0 := compile_len i 0
  have hs := compile_size i hwf.2.2.1 (by have := hwf.2.1; omega)
  have hl := hwf.2.1
  obtain ⟨e1, e2⟩ := traj_exits i n
  have hb : (startState i).deoptExit + 3 ≤ (traj i 0).2.buf.length + 3 ∧
      (startState i).epilogue ≤ (traj i 0).2.buf.length + 3 := by
    simp only [traj]; rw [startState_eq]; simp
  omega
section
variable [G : EngineGS]

/-- **The main loop** of `jit_compile`: from the loop head at `pc = 0` with the state after the
prologue, the code of every instruction is emitted, reaching the loop exit with `loopEnd i`. -/
spec_theorem jc_loop {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo}
    (h : JcH x y S fp 0) (hl0 : 0 < fi.fc.len)
    (hfc : i.fc = fi.fc) (hti : i.tgts = fi.tgts) (hfb : i.fb = fb)
    (hcs : i.consts = fi.consts) (hics : i.ics = fi.icsP) (hwf : fi.fc.CodeWF) (hcn : fi.consts.length = fi.fc.nconsts)
    (hWW : fi.fc.WalkWF) (hfbl : fi.fc.len ≤ fb.length)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jTbl S -∗ jS24 S -∗
      jcW os S fp fi.fbP fb (startState i) -∗
      (∀ y', ⌜JcH x y' S fp fi.fc.len⌝ -∗ jTbl S -∗ jS24 S -∗ jcW os S fp fi.fbP fb (loopEnd i) -∗
        WP (AExpr.run ⟨&jit_compile+0x3b0#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x288#64, y, f⟩) {{ Φ }}

end

end SafeJIT.Jit
