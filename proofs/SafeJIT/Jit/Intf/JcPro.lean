import SafeJIT.Holds
import SafeJIT.Jit.Intf.JcIter

/-! The interface of `SafeJIT.Jit.JcPro`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `jit_compile`: emitting the prologue, deopt exit and epilogue (`40006768`–`4000694c`). -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The registers before the main loop of `jit_compile` (entry registers `x`, stack pointer `S`,
function `fp`). -/
structure JcE (x y : Nat → BitVec 64) (S fp : Addr) : Prop where
  r0 : y 0 = 0
  r2 : y 2 = S
  r3 : y 3 = gpAddr
  r8 : y 8 = fp
  ro : ∀ j, j ∉ callerSaved → j ∉ jcSaved → y j = x j
def jeFree : List Nat := [1, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
  28, 29, 30, 31]
theorem JcE.upd {x y : Nat → BitVec 64} {S fp : Addr} (h : JcE x y S fp) {r : Nat}
    (v : BitVec 64) (hr : r ∈ jeFree) : JcE x (updX y r v) S fp := by
  have hn : ∀ j ∈ [0, 2, 3, 8], j ≠ r := (show ∀ r ∈ jeFree, ∀ j ∈ [0, 2, 3, 8], j ≠ r by decide) r hr
  have e : ∀ j ∈ [0, 2, 3, 8], updX y r v j = y j := fun j hj => by simp [updX, hn j hj]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e 0 (by decide)]; exact h.r0
  · rw [e 2 (by decide)]; exact h.r2
  · rw [e 3 (by decide)]; exact h.r3
  · rw [e 8 (by decide)]; exact h.r8
  · intro j h1 h2
    have : j ≠ r := by
      rintro rfl
      exact (show ∀ r ∈ jeFree, r ∈ callerSaved ∨ r ∈ jcSaved by decide) j hr |>.elim h1 h2
    simp [updX, this]; exact h.ro j h1 h2
theorem JcE.clob {x y y' : Nat → BitVec 64} {S fp : Addr} (h : JcE x y S fp)
    (hc : Clobbers y y' callerSaved) : JcE x y' S fp :=
  ⟨by rw [hc 0 (by decide)]; exact h.r0, by rw [hc 2 (by decide)]; exact h.r2,
   by rw [hc 3 (by decide)]; exact h.r3, by rw [hc 8 (by decide)]; exact h.r8,
   fun j h1 h2 => by rw [hc j h1]; exact h.ro j h1 h2⟩
/-- Peel register updates off a `JcE` goal. -/
macro "jce" : tactic => `(tactic| (repeat (apply JcE.upd <;> try decide)))
/-- The first `k` words of `saveCode 0 savedRegs`. -/
def svW (k : Nat) : List W := (List.range k).map fun k => wSD (savedRegs.getD k 0) SP (k * 8)
theorem svW_8 : svW 8 = saveCode 0 savedRegs := by decide
/-- The words of the prologue after the register saves. -/
def midCode (i : JIn) : List W :=
  [wADDI S5 A0 0, wLD S1 A0 F_SLOTS] ++ liCode S2 INT_BOX.toInt ++ liCode S3 V_FALSE.toInt ++
    liCode S4 TAG_INT ++ liCode S6 i.helpers.toInt ++ liCode S7 i.globals.toInt ++ [wJALR ZERO A1 0]
/-- The state after emitting the prologue, deopt exit and epilogue from `s`. -/
def proState (i : JIn) (s : JS) : JS :=
  { s with buf := s.buf ++ (proCode i ++ deoptCode ++ epiCode), deoptExit := s.buf.length + (proCode i).length,
           epilogue := s.buf.length + (proCode i).length + 3 }
theorem proCode_eq (i : JIn) : proCode i = [wADDI SP SP (-64)] ++ svW 8 ++ midCode i := by
  simp [proCode, midCode, svW_8]
theorem startState_pro (i : JIn) : startState i = proState i (faState i (initState i)) := by
  rw [startState_eq]; simp [proState, faState, initState]
section
variable [G : EngineGS]

/-- `40006768`–`40006a78`: the prologue emission and the main loop. -/
spec_theorem jc_body {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} (g : JcE x y S fp)
    (hh : i.helpers = helpersAddr) (hg : i.globals = globalsAddr)
    (hfc : i.fc = fi.fc) (hti : i.tgts = fi.tgts) (hfb : i.fb = fb) (hcs : i.consts = fi.consts) (hics : i.ics = fi.icsP)
    (hfbl : fi.fc.len ≤ fb.length) (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗
      (∃ w : BitVec 64, ptsN (S + 8) (.own 1) rwPerm 8 w) -∗
      (∃ w : BitVec 64, ptsN (S + 16) (.own 1) rwPerm 8 w) -∗ jS24 S -∗
      jcW os S fp fi.fbP fb (faState i (initState i)) -∗
      (∀ y', ⌜JcE x y' S fp⌝ -∗ (∃ w : BitVec 64, ptsN (S + 8) (.own 1) rwPerm 8 w) -∗
        (∃ w : BitVec 64, ptsN (S + 16) (.own 1) rwPerm 8 w) -∗ jS24 S -∗ jcW os S fp fi.fbP fb (loopEnd i) -∗
        WP (AExpr.run ⟨&jit_compile+0x3b0#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0xa4#64, y, f⟩) {{ Φ }}

end

end SafeJIT.Jit
