import SafeJIT.Holds
import SafeJIT.Jit.Intf.JcOps

/-! The interface of `SafeJIT.Jit.JcBinop`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- Whether the comparison at `pc` is fused with the conditional jump after it. -/
def fused (i : JIn) (pc op : Nat) : Prop :=
  isCompare op ∧ pc + 1 < i.fc.len ∧ (i.fc.byte (pc + 1) = 34 ∨
    i.fc.byte (pc + 1) = 35) ∧ i.tgts.getD (pc + 1) 0 = 0
instance (i : JIn) (pc op : Nat) : Decidable (fused i pc op) := by unfold fused; infer_instance
/-- `pc_map[k] = -1`. -/
def clrPc (s : JS) (k : Nat) : JS := { s with pcMap := s.pcMap.set k (-1) }
theorem exec_BINOP {pc op : Nat} {d : Int} {i : JIn} {s : JS} (h8 : 8 ≤ op) (h26 : op ≤ 26)
    (hfb : fbAt i pc ≠ 0) :
    exec (genInsn pc op d) i s =
      if fused i pc op then
        (opSize (i.fc.byte (pc + 1)),
          clrPc (exec (genBinop pc op d (some (i.fc.byte (pc + 1), i.fc.u16 (pc + 2)))) i s).2 (pc + 1))
      else (0, (exec (genBinop pc op d none) i s).2) := by
  have hs : opSize op = 1 := by
    unfold opSize opArgBytes; rw [if_neg (by omega), if_neg (by omega)]
  simp only [genInsn, exec_bind, exec_read, hs]
  rw [if_neg (by simp [hfb])]
  simp only [Sep.Op.CONST, Sep.Op.POP, Sep.Op.DUP, Sep.Op.DUP2, Sep.Op.GET_LOCAL, Sep.Op.SET_LOCAL,
    Sep.Op.GET_GLOBAL, Sep.Op.SET_GLOBAL, Sep.Op.JMP, Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE, Sep.Op.CALL,
    Sep.Op.RETURN, Sep.Op.NEW_ARRAY, Sep.Op.GET_ELEM, Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH]
  simp (disch := omega) only [if_neg, show isBinop op = true by simp [isBinop, Sep.Op.ADD, Sep.Op.SNE]; omega,
    if_true]
  by_cases hf : fused i pc op
  · rw [if_pos hf]; unfold fused at hf; rw [if_pos hf]
    simp [exec_bind, exec_map, clrPc]
  · rw [if_neg hf]; unfold fused at hf; rw [if_neg hf]
    simp [exec_map]
section
variable [G : EngineGS]

end

theorem sext_ext_ofNat {n : Nat} (h : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  rw [show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n by
    apply BitVec.eq_of_toNat_eq; simp, sext_ofNat h]
theorem addiw_sub (n m : Nat) (hm : m ≤ n) (hn : n < 2 ^ 31) (c : BitVec 64) (hc : c = BitVec.ofNat 64 (2 ^ 64 - m)) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n + c)) = BitVec.ofNat 64 (n - m) := by
  subst hc
  rw [show BitVec.ofNat 64 n + BitVec.ofNat 64 (2 ^ 64 - m) = BitVec.ofNat 64 (n - m) by
    apply BitVec.eq_of_toNat_eq; simp; omega]
  exact sext_ext_ofNat (by omega)
section
variable [G : EngineGS]

theorem fnRo_code {fp : Addr} {fi : FnInfo} : fnRo fp fi ⊢ bytesQ fi.codeP .discard rwPerm fi.fc.code := by
  unfold fnRo
  iintro ⟨-, -, -, -, -, -, -, -, -, -, -, Hc, -⟩
  iexact Hc
theorem fnRo_tgts {fp : Addr} {fi : FnInfo} :
    fnRo fp fi ⊢ ptsN (fp + 72#64) .discard rwPerm 8 fi.tgtP ∗ bytesQ fi.tgtP .discard rwPerm fi.tgts := by
  unfold fnRo
  iintro ⟨-, -, -, -, -, -, -, -, -, Hp, -, -, -, -, Ht, -⟩
  iframe Hp Ht
theorem fnRo_len {fp : Addr} {fi : FnInfo} :
    fnRo fp fi ⊢ ptsN (fp + 40#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.len) := by
  unfold fnRo
  iintro ⟨-, -, -, -, -, Hp, -⟩
  iexact Hp
theorem fnRo_pure {fp : Addr} {fi : FnInfo} :
    fnRo fp fi ⊢ ⌜fi.fc.CodeWF ∧ fi.tgts.length = fi.fc.len ∧ fi.fc.WalkWF⌝ := by
  unfold fnRo
  iintro ⟨%h, -⟩
  ipureintro; exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.2.2.1⟩
end

theorem shl2_ofNat' (k : Nat) : BitVec.ofNat 64 k <<< (2#6) = BitVec.ofNat 64 (4 * k) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mul_comm, Nat.mul_mod]
/-- `op_operand_bytes` at `4000fa20`. -/
def jcArgTbl (k : Nat) : BitVec 32 := BitVec.ofNat 32 (opArgBytes k)
theorem jcArgTbl_img : (postText.drop 6864).take (tblB jcArgTbl 45).length = tblB jcArgTbl 45 := by
  decide +kernel
section
variable [G : EngineGS]

end

section
variable [G : EngineGS]

/-- The binary operations (`4000792c`, ops `8..26`): fuse a comparison with a following conditional
jump that is not a jump target. -/
spec_theorem jc_binop {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat}
    (h : JcR x y S fp fi.codeP pc op (k + 2)) (hfc : i.fc = fi.fc) (hti : i.tgts = fi.tgts) (hfb : i.fb = fb)
    (hpcl : pc < fi.fc.len) (hW : fi.fc.Walk pc) (hpfb : pc < fb.length) (hop : fi.fc.byte pc = op)
    (h8 : 8 ≤ op) (h26 : op ≤ 26) (hfz : fbAt i pc ≠ 0)
    (hk : k + 1 < s.stype.length) (hn : fi.fc.nlocals + k + 1 < 2 ^ 20)
    (hl : s.buf.length + 58 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) (hw : FixW s) (hg : s.guards = [])
    (hpl : s.pcMap.length = fi.fc.len)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fi.fbP fb s -∗
      jcK x f os S fp fi.fbP fb Φ pc op (exec (genInsn pc op ((k + 2 : Nat) : Int)) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0x1154#64, y, f⟩) {{ Φ }}

end

end SafeJIT.Jit
