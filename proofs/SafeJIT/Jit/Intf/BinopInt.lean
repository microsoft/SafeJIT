import SafeJIT.Holds
import SafeJIT.Jit.Intf.BinopCmp
import SafeJIT.Jit.Intf.BinopMd

/-! The interface of `SafeJIT.Jit.BinopInt`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `gen_binop`: the integer path against the model. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The integer path of `genBinop` after the operand guards. -/
def intTail (op : Nat) (branch : Option (Nat × Nat)) (ka : Int) : JM Unit := do
  let jumpWhen := branch.map (·.1) = some Sep.Op.JMP_IF_TRUE
  if isCompare op then
    let f3 := (compareCond op).1
    let x := if (compareCond op).2 then A1 else A0
    let y := if (compareCond op).2 then A0 else A1
    match branch with
    | some (_, target) =>
      jumpToPcUnless (if jumpWhen then f3 ^^^ 1 else f3) x y target
    | none =>
      if f3 = BLT then SLT A3 x y
      else if f3 = BGE then
        SLT A3 x y
        XORI A3 A3 1
      else
        XOR A3 x y
        if f3 = BEQ then SLTIU A3 A3 1 else SLTU A3 ZERO A3
      boxBool A3
      storeStack A3 ka AT_BOOL
  else
    genIntArith op
    boxInt A3
    storeStack A3 ka AT_INT
/-- How `gen_binop`'s `bop`/`tgt` arguments encode the fused branch. -/
def BrRel (branch : Option (Nat × Nat)) (bop : Int) (tgt : Nat) : Prop :=
  (branch = none ∧ bop = -1) ∨ (∃ b, branch = some (b, tgt) ∧ bop = b ∧ b < 2 ^ 31)
/-- `gen_binop`'s jump table for the integer arithmetic ops `8..18`. -/
def giTgt (k : Nat) : BitVec 32 :=
  [&gen_binop+0x368, &gen_binop+0x368, &gen_binop+0x638, &gen_binop+0x5a8, &gen_binop+0x544, &gen_binop+0x530, &gen_binop+0x6e4, &gen_binop+0x6d0,
   &gen_binop+0x6f8, &gen_binop+0x51c, &gen_binop+0x6a8].getD k 0
/-- `gen_binop`'s jump table for the integer comparisons `19..25`. -/
def gcTgt (k : Nat) : BitVec 32 :=
  [&gen_binop+0x4dc, &gen_binop+0x508, &gen_binop+0x4c8, &gen_binop+0x49c, &gen_binop+0x430, &gen_binop+0x70c, &gen_binop+0x430].getD k 0
theorem giTgt_img : (postText.drop 7288).take (tblB giTgt 11).length = tblB giTgt 11 := by
  decide +kernel
theorem gcTgt_img : (postText.drop 7332).take (tblB gcTgt 7).length = tblB gcTgt 7 := by
  decide +kernel
theorem BrRel.hb {br : Option (Nat × Nat)} {bop : Int} {tgt : Nat} (hb : BrRel br bop tgt) :
    bop = -1 ∨ (0 ≤ bop ∧ bop < 2 ^ 31) := by
  rcases hb with ⟨-, rfl⟩ | ⟨b, -, rfl, hb⟩ <;> omega
variable [G : EngineGS]

omit G in
theorem ls_facts (rd k : Nat) (hrd : rd < 32) (i : JIn) (s : JS) (hn : i.fc.nlocals + k < 2 ^ 20)
    (hnl : i.fc.nlocals ≤ 65535) :
    (exec (loadStack rd (k : Int)) i s).2.stype = s.stype ∧ (exec (loadStack rd (k : Int)) i s).2.fix = s.fix ∧
    (exec (loadStack rd (k : Int)) i s).2.buf.length ≤ s.buf.length + 13 := by
  refine ⟨?_, ?_, (loadStack_grows rd k (by simp [SmallK]; omega)).le i s hnl⟩ <;>
    rw [loadStack_exec, exec_LDX hrd (by decide : S1 < 32) _ (by omega) (by omega)]
omit G in
theorem gi_facts (r k : Nat) (i : JIn) (s : JS) (hnl : i.fc.nlocals ≤ 65535) :
    (exec (guardInt r (k : Int)) i s).2.stype.length = s.stype.length ∧
    (exec (guardInt r (k : Int)) i s).2.fix = s.fix ∧
    (exec (guardInt r (k : Int)) i s).2.buf.length ≤ s.buf.length + 4 := by
  refine ⟨?_, guardInt_fix r k i s, (guardInt_grows r k).le i s hnl⟩
  by_cases h : s.stype.getD k 0 = AT_INT
  · rw [(guardInt_types_triv h).1]
  · rw [(guardInt_types h).1, List.length_set]
/-- The state after the integer path's operand loads and guards. -/
def giS (k : Nat) (i : JIn) (s : JS) : JS :=
  (exec (guardInt 11 ((k + 1 : Nat) : Int)) i (exec (guardInt 10 (k : Int)) i
    (exec (loadStack 11 ((k + 1 : Nat) : Int)) i (exec (loadStack 10 (k : Int)) i s).2).2).2).2
/-- `400060d0`: the integer path of `gen_binop`. -/
spec_theorem gb_int {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt op : Nat} {br : Option (Nat × Nat)}
    (h : GbR x y k bop tgt) (h19 : y 19 = BitVec.ofNat 64 op) (hop : op < 256) (h9 : y 9 = 1#64)
    (hb : BrRel br bop tgt) (h25 : y 25 = if bop = 35 then 1#64 else 0#64)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (ht : tgt < 2 ^ 31) (hk : k + 1 < s.stype.length) (hn : i.fc.nlocals + k + 1 < 2 ^ 20)
    (hnl : i.fc.nlocals ≤ 65535) (hl : s.buf.length + 56 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      □ bytesQ &rodata+0x1c78#64 .discard pm (tblB giTgt 11) -∗ □ bytesQ &rodata+0x1ca4#64 .discard pm (tblB gcTgt 7) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (intTail op br k) i (giS k i s)).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x248#64, y, f⟩) {{ Φ }}

end SafeJIT.Jit
