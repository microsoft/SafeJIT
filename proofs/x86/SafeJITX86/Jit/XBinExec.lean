import SafeJITX86.Jit.OpDup

/-! # Which code `genInsn` emits for the binary and unary operators

`genInsn` at a binary operator emits `genBinop` (fused with a following conditional jump when
`xbFused`), and at a unary operator `genUnop`. -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

/-- `genInsn` fuses the comparison at `pc` with the conditional jump after it. -/
def xbFused (i : JIn) (pc op : Nat) : Prop :=
  isCompare op ∧ pc + opSize op < i.fc.len ∧
    (i.fc.byte (pc + opSize op) = Sep.Op.JMP_IF_FALSE ∨ i.fc.byte (pc + opSize op) = Sep.Op.JMP_IF_TRUE) ∧
    i.tgts.getD (pc + opSize op) 0 = 0

theorem jexec_genInsn_binN {pc op : Nat} {d : Int} {i : JIn} {s : JS} (hb : isBinop op)
    (hfb : fbAt i pc ≠ 0) (hn : ¬ xbFused i pc op) :
    jexec (genInsn pc op d) i s = (0, (jexec (genBinop pc op d none) i s).2) := by
  unfold xbFused at hn
  unfold isBinop at hb; simp only [Sep.Op.ADD, Sep.Op.SNE, decide_eq_true_eq] at hb
  have h : op = 8 ∨ op = 9 ∨ op = 10 ∨ op = 11 ∨ op = 12 ∨ op = 13 ∨ op = 14 ∨ op = 15 ∨ op = 16 ∨
    op = 17 ∨ op = 18 ∨ op = 19 ∨ op = 20 ∨ op = 21 ∨ op = 22 ∨ op = 23 ∨ op = 24 ∨ op = 25 ∨
    op = 26 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp_all +decide [genInsn, jexec_bind, jexec_map, opSize] <;>
    (rw [if_neg (fun h => hn h.1 h.2.1 h.2.2)]; rfl)

theorem jexec_genInsn_binF {pc op : Nat} {d : Int} {i : JIn} {s : JS} (hb : isBinop op)
    (hfb : fbAt i pc ≠ 0) (hu : xbFused i pc op) :
    jexec (genInsn pc op d) i s =
      (opSize (i.fc.byte (pc + opSize op)),
        { (jexec (genBinop pc op d (some (i.fc.byte (pc + opSize op), i.fc.u16 (pc + opSize op + 1)))) i s).2 with
          pcMap := (jexec (genBinop pc op d (some (i.fc.byte (pc + opSize op),
            i.fc.u16 (pc + opSize op + 1)))) i s).2.pcMap.set (pc + opSize op) (-1) }) := by
  unfold xbFused at hu
  unfold isBinop at hb; simp only [Sep.Op.ADD, Sep.Op.SNE, decide_eq_true_eq] at hb
  have h : op = 8 ∨ op = 9 ∨ op = 10 ∨ op = 11 ∨ op = 12 ∨ op = 13 ∨ op = 14 ∨ op = 15 ∨ op = 16 ∨
    op = 17 ∨ op = 18 ∨ op = 19 ∨ op = 20 ∨ op = 21 ∨ op = 22 ∨ op = 23 ∨ op = 24 ∨ op = 25 ∨
    op = 26 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp_all +decide [genInsn, jexec_bind, jexec_map, opSize] <;>
    first | rfl | (rw [if_pos ⟨hu.1, hu.2.1, hu.2.2⟩]; rfl)

theorem jexec_genInsn_un {pc op : Nat} {d : Int} {i : JIn} {s : JS} (h1 : Sep.Op.NEG ≤ op)
    (h2 : op ≤ Sep.Op.DEC) (hfb : fbAt i pc ≠ 0) :
    jexec (genInsn pc op d) i s = (0, (jexec (genUnop pc op d) i s).2) := by
  simp only [Sep.Op.NEG, Sep.Op.DEC] at h1 h2
  have h : op = 27 ∨ op = 28 ∨ op = 29 ∨ op = 30 ∨ op = 31 ∨ op = 32 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all +decide [genInsn, jexec_bind, jexec_map]

end SafeJIT.X86.Jit
