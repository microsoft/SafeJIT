import SafeJIT.Holds
import SafeJIT.Jit.Intf.JcPro

/-! The interface of `SafeJIT.Jit.JcEntry`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `jit_compile`: from the entry to the main loop (frame, `memset` of `struct J`, the allocations,
`forget_all` and the prologue). -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS]

/-- The registers `jit_compile` saves in its frame (`S` is its stack pointer, `x` the entry
registers), as read off its prologue. -/
def jcSv (S : Addr) (x : Nat → BitVec 64) : IP := savedAt S x (frameSaves &jit_compile)
theorem fnRo_bnd {fp : Addr} {fi : FnInfo} :
    fnRo fp fi ⊢ ⌜1 ≤ fi.fc.len ∧ fi.fc.len ≤ 65535 ∧ fi.fc.nlocals ≤ 65535 ∧ 1 ≤ fi.fc.maxStack ∧
      fi.fc.maxStack ≤ 30001⌝ := by
  unfold fnRo
  iintro ⟨%h, -⟩
  ipureintro
  obtain ⟨⟨h0, h1, h2, h3, -, -⟩, -, -, -, -, -, -, -, h8, -⟩ := h
  refine ⟨?_, h1, h2, h8, h3⟩
  rcases Nat.lt_or_ge fi.fc.len 1 with c | c
  · simp [FnCode.depthAt, show fi.fc.len = 0 by omega] at h0
  · exact c
theorem xm_sz {n : Nat} (h1 : 1 ≤ n) (h2 : n < 2 ^ 31) :
    xmSize (BitVec.signExtend 64 (BitVec.ofNat 32 n) <<< 2#6) = 4 * n ∧
    xmSize (BitVec.signExtend 64 (BitVec.ofNat 32 n)) = n := by
  rw [sext_ofNat h2]
  constructor
  · have : BitVec.ofNat 64 n <<< 2#6 = BitVec.ofNat 64 (4 * n) := by
      apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega
    rw [this]; unfold xmSize
    rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]; simp; omega
  · unfold xmSize
    rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]; simp; omega
/-- `jit_compile` from entry up to the start of the exit sequence (0x6a78). -/
spec_theorem jc_main {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {fp : Addr}
    {fi : FnInfo} {fb : List Byte}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 960 ≤ (x 2).toNat)
    (h10 : x 10 = fp) (hfp : fp.toNat % 16 = 0) (hpm : pm.r = true)
    (hh : i.helpers = helpersAddr) (hg : i.globals = globalsAddr)
    (hfc : i.fc = fi.fc) (hti : i.tgts = fi.tgts) (hfb : i.fb = fb) (hcs : i.consts = fi.consts) (hics : i.ics = fi.icsP)
    (hfbl : fi.fc.len ≤ fb.length) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ slots (x 2 - 960) 120 -∗ osIs os -∗
      stdStreams os -∗ errno -∗ allocInv -∗ bytesQ fi.fbP (.own 1) rwPerm fb -∗
      (∀ y, ⌜JcE x y (x 2 - 496) fp⌝ -∗ jcSv (x 2 - 496) x -∗
        (∃ w : BitVec 64, ptsN (x 2 - 496 + 8) (.own 1) rwPerm 8 w) -∗
        (∃ w : BitVec 64, ptsN (x 2 - 496 + 16) (.own 1) rwPerm 8 w) -∗ jS24 (x 2 - 496) -∗
        slots (x 2 - 496 + 384) 1 -∗ anyBytes (x 2 - 496 + 32 + 345#64) 7 -∗
        jcW os (x 2 - 496) fp fi.fbP fb (loopEnd i) -∗
        WP (AExpr.run ⟨&jit_compile+0x3b0#64, y, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile#64, x, f⟩) {{ Φ }}

end

end SafeJIT.Jit
