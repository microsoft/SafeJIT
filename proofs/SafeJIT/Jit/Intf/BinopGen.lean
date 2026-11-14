import SafeJIT.Holds
import SafeJIT.Jit.Intf.BinopDbl

/-! The interface of `SafeJIT.Jit.BinopGen`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- The generic path of `genBinop` after the helper call. -/
def genTail (op : Nat) (branch : Option (Nat × Nat)) (ka : Int) : JM Unit := do
  let jumpWhen := branch.map (·.1) = some Sep.Op.JMP_IF_TRUE
  match branch with
  | some (_, target) => jumpToPcUnless (if jumpWhen then BEQ else BNE) A0 S3 target
  | none => storeStack A0 ka (if isCompare op then AT_BOOL else AT_UNKNOWN)
variable [G : EngineGS]

omit G in
theorem li_facts (rd op : Nat) (hop : op < 2048) (i : JIn) (s : JS) :
    (exec (LI rd (op : Int)) i s).2.stype = s.stype ∧ (exec (LI rd (op : Int)) i s).2.fix = s.fix ∧
    (exec (LI rd (op : Int)) i s).2.buf.length ≤ s.buf.length + 1 := by
  have e : -2048 ≤ (op : Int) ∧ (op : Int) < 2048 := by omega
  rw [LI, if_pos e]; simp [ADDI, exec_put]
/-- The state after the generic path's argument setup and helper call. -/
def genS (op k : Nat) (i : JIn) (s : JS) : JS :=
  (exec (put 0x280e7#32) i (exec (put 0xb3283#32) i (exec (loadStack 12 ((k + 1 : Nat) : Int)) i
    (exec (loadStack 11 (k : Int)) i (exec (LI 10 (op : Int)) i s).2).2).2).2).2
/-- `40005f08`: the generic path: `LI a0, op`, load both operands, call the helper, then the tail. -/
spec_theorem gb_gen {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt op : Nat} {br : Option (Nat × Nat)}
    (h : GbR x y k bop tgt) (h19 : y 19 = BitVec.ofNat 64 op) (hop : op < 256)
    (hb : BrRel br bop tgt)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (ht : tgt < 2 ^ 31) (hk : k + 1 < s.stype.length) (hn : i.fc.nlocals + k + 1 < 2 ^ 20)
    (hnl : i.fc.nlocals ≤ 65535) (hl : s.buf.length + 40 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (genTail op br k) i (genS op k i s)).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x80#64, y, f⟩) {{ Φ }}

omit G in
theorem genBinop_eq (pc op k : Nat) (br : Option (Nat × Nat)) (i : JIn) (s : JS) :
    (exec (genBinop pc op ((k + 2 : Nat) : Int) br) i s).2 =
      if strategy i pc = 1 then (exec (intTail op br k) i (giS k i s)).2
      else if strategy i pc = 2 then (exec (dblTail op br k) i (dblS k i s)).2
      else (exec (genTail op br k) i (genS op k i s)).2 := by
  have e1 : ((k + 2 : Nat) : Int) - 2 = (k : Int) := by omega
  have e2 : ((k + 2 : Nat) : Int) - 1 = ((k + 1 : Nat) : Int) := by omega
  simp only [genBinop, exec_bind, exec_read, e1, e2, S_INT, S_DOUBLE]
  split
  · simp only [giS, intTail, exec_bind]; rfl
  split
  · simp only [dblS, dblTail, exec_bind]; rfl
  · simp only [genS, genTail, callHelper, exec_bind]; rfl
omit G in
theorem strat_dbl {i : JIn} {pc : Nat} (h8 : 8 ≤ i.fc.byte pc) (h26 : i.fc.byte pc ≤ 26)
    (h : strategy i pc = 2) : (8 ≤ i.fc.byte pc ∧ i.fc.byte pc ≤ 11) ∨ (19 ≤ i.fc.byte pc ∧ i.fc.byte pc ≤ 26) := by
  unfold strategy at h
  generalize i.fc.byte pc = op at h8 h26 h
  generalize fbAt i pc = fb at h
  simp only [S_NO_FEEDBACK, S_ARRAY, S_GENERIC, S_BOOL, S_INT, S_DOUBLE, Sep.Op.GET_ELEM, Sep.Op.SET_ELEM,
    Sep.Op.GET_LENGTH, Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE, Op.NOT] at h
  have n1 : ¬ (op = 39 ∨ op = 40 ∨ op = 41) := by omega
  have n2 : ¬ (op = 34 ∨ op = 35 ∨ op = 28) := by omega
  simp only [n1, n2, if_false] at h
  split at h; · omega
  split at h; · omega
  split at h
  · rename_i hd; have := hd.2
    simp [doubleOk, Sep.Op.ADD, Op.SUB, Op.MUL, Op.DIV, Op.LT, Op.LE, Op.GT, Op.GE, Op.EQ, Op.NE, Op.SEQ,
      Sep.Op.SNE, Sep.Op.NEG, Op.INC, Sep.Op.DEC, Op.TONUM] at this
    omega
  · omega
theorem gb_tbl1 {pm : Perm} : roImg pm ⊢ bytesQ &rodata+0x1c78#64 .discard pm (tblB giTgt 11) :=
  roImg_bytes (pm := pm) 7288 _ giTgt_img (by decide)
theorem gb_tbl2 {pm : Perm} : roImg pm ⊢ bytesQ &rodata+0x1ca4#64 .discard pm (tblB gcTgt 7) :=
  roImg_bytes (pm := pm) 7332 _ gcTgt_img (by decide)
end SafeJIT.Jit
