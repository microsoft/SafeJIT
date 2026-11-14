import SafeJIT.Holds
import SafeJIT.Jit.Intf.BinopTl

/-! The interface of `SafeJIT.Jit.BinopCmp`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `gen_binop`: the integer comparison blocks. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

omit G in
theorem exec_jtpU (f3 a b t : Nat) (i : JIn) (s : JS) :
    (exec (jumpToPcUnless f3 a b t) i s).2 = (exec (jumpToPc t) i (exec (put (encB 8 b a f3)) i s).2).2 := by
  simp only [jumpToPcUnless, exec_bind]
theorem bop_bv {bop : Int} (hb : bop = -1 ∨ (0 ≤ bop ∧ bop < 2 ^ 31)) :
    BitVec.ofInt 64 bop = 18446744073709551615#64 ↔ bop = -1 := by
  constructor
  · intro e; rcases hb with hb | ⟨h1, h2⟩
    · exact hb
    · exfalso; have := congrArg BitVec.toInt e; rw [BitVec.toInt_ofInt] at this
      simp [Int.bmod] at this; omega
  · rintro rfl; decide
/-- The non-fused result of a comparison: `SLT a3, x, y` (then `XORI a3, a3, 1` if `neg`) and box. -/
def sltS (w : W) (neg : Bool) (k : Nat) (i : JIn) (s : JS) : JS :=
  let s1 := (exec (put w) i s).2
  let s2 := if neg then (exec (put 0x16c693#32) i s1).2 else s1
  (exec (storeStack 13 (k : Int) 3) i (exec (put 0x136e6b3#32) i s2).2).2
/-- `40006324` (`GE`). -/
spec_theorem gb_cGE {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hb : bop = -1 ∨ (0 ≤ bop ∧ bop < 2 ^ 31)) (h25 : y 25 = if bop = 35 then 1#64 else 0#64)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (ht : tgt < 2 ^ 31) (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 10 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (if bop = -1 then sltS 0xb526b3#32 true k i s else
        (exec (jumpToPcUnless (if bop = 35 then 5 ^^^ 1 else 5) 10 11 tgt) i s).2) Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x49c#64, y, f⟩) {{ Φ }}

/-- `40006390` (`LE`). -/
spec_theorem gb_cLE {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hb : bop = -1 ∨ (0 ≤ bop ∧ bop < 2 ^ 31)) (h25 : y 25 = if bop = 35 then 1#64 else 0#64)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (ht : tgt < 2 ^ 31) (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 10 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (if bop = -1 then sltS 0xa5a6b3#32 true k i s else
        (exec (jumpToPcUnless (if bop = 35 then 5 ^^^ 1 else 5) 11 10 tgt) i s).2) Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x508#64, y, f⟩) {{ Φ }}

/-- `40006350` (`GT`). -/
spec_theorem gb_cGT {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hb : bop = -1 ∨ (0 ≤ bop ∧ bop < 2 ^ 31)) (h25 : y 25 = if bop = 35 then 1#64 else 0#64)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (ht : tgt < 2 ^ 31) (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 10 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (if bop = -1 then sltS 0xa5a6b3#32 false k i s else
        (exec (jumpToPcUnless (if bop = 35 then 4 ^^^ 1 else 4) 11 10 tgt) i s).2) Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x4c8#64, y, f⟩) {{ Φ }}

/-- `40006364` (`LT`). -/
spec_theorem gb_cLT {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hb : bop = -1 ∨ (0 ≤ bop ∧ bop < 2 ^ 31)) (h25 : y 25 = if bop = 35 then 1#64 else 0#64)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (ht : tgt < 2 ^ 31) (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 10 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (if bop = -1 then sltS 0xb526b3#32 false k i s else
        (exec (jumpToPcUnless (if bop = 35 then 4 ^^^ 1 else 4) 10 11 tgt) i s).2) Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x4dc#64, y, f⟩) {{ Φ }}

/-- `400062b8` (`EQ`). -/
spec_theorem gb_cEQ {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hb : bop = -1 ∨ (0 ≤ bop ∧ bop < 2 ^ 31)) (h25 : y 25 = if bop = 35 then 1#64 else 0#64)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (ht : tgt < 2 ^ 31) (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 10 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (if bop = -1 then sltS 0x16b693#32 false k i (exec (put 0xb546b3#32) i s).2 else
        (exec (jumpToPcUnless (if bop = 35 then 0 ^^^ 1 else 0) 10 11 tgt) i s).2) Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x430#64, y, f⟩) {{ Φ }}

/-- `40006594` (`NE`). -/
spec_theorem gb_cNE {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt) (h9 : y 9 = 1#64)
    (hb : bop = -1 ∨ (0 ≤ bop ∧ bop < 2 ^ 31)) (h25 : y 25 = if bop = 35 then 1#64 else 0#64)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (ht : tgt < 2 ^ 31) (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 10 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (if bop = -1 then sltS 0xd036b3#32 false k i (exec (put 0xb546b3#32) i s).2 else
        (exec (jumpToPcUnless (if bop = 35 then 1 ^^^ 1 else 1) 10 11 tgt) i s).2) Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x70c#64, y, f⟩) {{ Φ }}

end SafeJIT.Jit
