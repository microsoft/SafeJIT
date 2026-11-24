import SafeJIT.RV.Jit.StrategyBin
import SafeJIT.RV.Jit.GUnopD

/-! `virt_keep` as a function of bit vectors. -/

set_option linter.unusedSimpArgs false
namespace SafeJIT.Jit

/-- `collects_feedback`. -/
def cfBV (o : BitVec 8) : Bool := (8#8 ≤ o ∧ o ≤ 35#8 ∧ o ≠ 33#8) ∨ (39#8 ≤ o ∧ o ≤ 41#8)

/-- `virt_keep(j, pc, op, d)` for the opcode `o`, feedback `b`, `stype[d - 1]` `sb`, the next
opcode `nb` and its target flag `tb`, `lt` iff `pc + 1` is in the code, and `d` as `D`. -/
def vkBV (o b sb nb tb : BitVec 8) (lt : Bool) (D : BitVec 64) : BitVec 64 :=
  let st := stratBV o b
  if cfBV o ∧ b = 0#8 then -1#64
  else if o ≤ 7#8 then D
  else if o = 34#8 ∨ o = 35#8 then (if st = 3#64 ∨ st = 1#64 ∨ sb = 3#8 then 1#64 else -1#64)
  else if 39#8 ≤ o ∧ o ≤ 41#8 then (if st = 4#64 then D else -1#64)
  else if o = 33#8 ∨ (36#8 ≤ o ∧ o ≤ 38#8) ∨ (42#8 ≤ o ∧ o ≤ 44#8) then -1#64
  else if 8#8 ≤ o ∧ o ≤ 26#8 then
    (if st ≠ 1#64 ∧ st ≠ 2#64 then -1#64
     else if 19#8 ≤ o ∧ o ≤ 26#8 ∧ lt ∧ (nb = 34#8 ∨ nb = 35#8) ∧ tb = 0#8 then 2#64 else D)
  else if st = 1#64 ∨ st = 3#64 ∨ st = 2#64 then D else -1#64

theorem vk_bv (i : JIn) (s : JS) (pc op d : Nat) (o b : BitVec 8) (lt : Bool)
    (ho : i.fc.byte pc = o.toNat) (hb : fbAt i pc = b.toNat) (hop : op = o.toNat) (h45 : op < 45)
    (hsb : (op = 34 ∨ op = 35) → s.stype.getD (d - 1) 0 < 256) (hd : d < 2 ^ 62)
    (hlt : lt = decide (pc + 1 < i.fc.len)) :
    BitVec.ofInt 64 (exec (virtKeep pc op (d : Int)) i s).1 =
      vkBV o b (BitVec.ofNat 8 (s.stype.getD (d - 1) 0)) (i.fc.code.getD (pc + 1) 0)
        (i.tgts.getD (pc + 1) 0) lt (BitVec.ofNat 64 d) := by
  have hst := strategy_bv i pc o b ho hb
  have hsl := strategy_le i pc
  subst hop
  have hD : BitVec.ofInt 64 (d : Int) = BitVec.ofNat 64 d := by simp
  have hd1 : ((d : Int) - 1).toNat = d - 1 := by omega
  unfold vkBV
  simp only [← hst]
  simp only [virtKeep, exec_bind, exec_read, exec_get, exec_ite, exec_pure, stypeAt, hb, ho, cfBV,
    collectsFeedback, isBinop, isCompare, Sep.opSize, Sep.opArgBytes, Sep.FnCode.byte, Sep.Op.CONST, Sep.Op.POP, Sep.Op.DUP,
    Sep.Op.DUP2, Sep.Op.GET_LOCAL, Sep.Op.SET_LOCAL, Sep.Op.GET_GLOBAL, Sep.Op.SET_GLOBAL, Sep.Op.JMP_IF_FALSE,
    Sep.Op.JMP_IF_TRUE, Sep.Op.GET_ELEM, Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH, Sep.Op.JMP, Sep.Op.CALL,
    Sep.Op.RETURN, Sep.Op.NEW_ARRAY, Sep.Op.ADD, Sep.Op.SNE, Op.LT, Sep.Op.NEG, Sep.Op.DEC,
    S_BOOL, S_INT, S_DOUBLE, S_ARRAY, AT_BOOL, hd1, hlt]
  generalize strategy i pc = st at *
  conv => rhs; simp only [ne_eq, BitVec.toNat_eq, BitVec.le_def, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    Nat.mod_eq_of_lt (show st < 2 ^ 64 by omega)]
  simp only [apply_ite (BitVec.ofInt 64), apply_ite Prod.fst, hD, Sep.opSize, Sep.opArgBytes]
  generalize o.toNat = k at *
  generalize b.toNat = c at *
  have hc3 : (k = 34 ∨ k = 35) → s.stype.getD (d - 1) 0 % 256 = s.stype.getD (d - 1) 0 := fun h =>
    Nat.mod_eq_of_lt (hsb h)
  generalize s.stype.getD (d - 1) 0 = t at *
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 ∨ k = 35 ∨ k = 36 ∨ k = 37 ∨ k = 38 ∨ k = 39 ∨ k = 40 ∨ k = 41 ∨ k = 42 ∨ k = 43 ∨ k = 44 := by omega
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp (config := { decide := true }) only [if_true, if_false, true_and, and_true, false_and,
    and_false, true_or, or_true, false_or, or_false, Nat.add_zero, decide_true, decide_false, not_false_eq_true, not_true_eq_false]
  all_goals (repeat' split) <;> first | rfl | (exfalso; omega) | (exfalso; simp_all [BitVec.toNat_eq, decide_eq_true_eq]) | skip
  done

end SafeJIT.Jit
