/-
`gen_binop`, integer path, DIV (`op = 11`): the model `Jit.genIntArith 11` as a composition of
the states after the code segments of `0x40aa18`–`0x40ac59`.
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopIH

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86

/-- `test r, r` (64-bit). -/
abbrev xgbi10T (r : Nat) : List Byte := Jit.emitB 0 1 0x85 r false r 0

/-- After `TEST rcx, rcx; deoptIf E` (`0x40aa18` → `0x40aa6e`). -/
def xgbi10sA (i : Jit.JIn) (s : Jit.JS) : Jit.JS :=
  (Jit.jexec (Jit.deoptIf (some 4)) i { s with buf := s.buf ++ xgbi10T 1 }).2

/-- After `TEST rax, rax; nonzero ← branchFwd NE; TEST rcx, rcx; deoptIf S` (`0x40aa6e` → `0x40aaf4`). -/
def xgbi10sB (i : Jit.JIn) (s : Jit.JS) : Jit.JS :=
  (Jit.jexec (Jit.deoptIf (some 8)) i
    { s with buf := s.buf ++ xgbi10T 0 ++ Jit.branchFwdB (some 5) ++ xgbi10T 1 }).2

/-- The four bytes `w` at `a`. -/
def xgbi10Set4 (bs : List Byte) (a : Nat) (w : BitVec 32) : List Byte :=
  (((bs.set a (w.extractLsb' 0 8)).set (a + 1) (w.extractLsb' 8 8)).set (a + 2) (w.extractLsb' 16 8)).set
    (a + 3) (w.extractLsb' 24 8)

/-- `patchHere nz` (`0x40aaf4` → `0x40ab19`). -/
def xgbi10sC (nz : Nat) (s : Jit.JS) : Jit.JS :=
  { s with buf := xgbi10Set4 s.buf nz (Jit.relTo nz s.buf.length) }

/-- After `CQO; IDIV rcx; TEST rdx, rdx; deoptIf NE` (`0x40ab19` → `0x40abe5`). -/
def xgbi10sF (i : Jit.JIn) (s : Jit.JS) : Jit.JS :=
  (Jit.jexec (Jit.deoptIf (some 5)) i
    { s with buf := s.buf ++ [0x48] ++ [0x99] ++ Jit.emitB 0 1 0xf7 7 false 1 0 ++ xgbi10T 2 }).2

/-- After `MOVSXD T0, rax; CMP T0, rax; deoptIf NE` (`0x40abe5` → `0x40a791`). -/
def xgbi10sG (i : Jit.JIn) (s : Jit.JS) : Jit.JS :=
  (Jit.jexec (Jit.deoptIf (some 5)) i
    { s with buf := s.buf ++ Jit.emitB 0 1 0x63 11 false 0 0 ++ Jit.emitB 0 1 0x39 0 false 11 0 }).2

theorem xgbi10_patchHere (a : Nat) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.patchHere a) i s = ((), { s with buf := xgbi10Set4 s.buf a (Jit.relTo a s.buf.length) }) := rfl

theorem xgbi10_model (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.genIntArith 11) i s).2 =
      xgbi10sG i (xgbi10sF i (xgbi10sC ((xgbi10sA i s).buf.length + 5) (xgbi10sB i (xgbi10sA i s)))) := by
  have hb : ∀ (s : Jit.JS), (s.buf ++ Jit.emitB 0 1 0x85 0 false 0 0 ++ Jit.branchFwdB (some 5)).length - 4 =
      s.buf.length + 5 := by
    intro s; simp [Jit.branchFwdB, Jit.le32, Jit.emitB, Jit.rexOf]
  unfold Jit.genIntArith
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  simp only [Jit.jexec_bind, xgbi10_patchHere,
    Jit.TEST, Jit.jexec_emit, Jit.jexec_branchFwdB, Jit.CQO, Jit.jexec_put8, Jit.IDIV, Jit.MOVSXD, Jit.ALU,
    Jit.RCX, Jit.RAX, Jit.RDX, Jit.T0, Jit.R11, Jit.ALU_CMP, Jit.CC_E, Jit.CC_S, Jit.CC_NE]
  simp only [hb]
  rfl

theorem xgbi10_rel (a L : Nat) : Jit.relTo a L = BitVec.ofNat 32 L - BitVec.ofNat 32 (a + 4) := by
  unfold Jit.relTo
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, BitVec.toNat_ofInt]
  omega

theorem xgbi10_sw (x : BitVec 32) : BitVec.setWidth 8 (BitVec.setWidth 64 x) = BitVec.setWidth 8 x := by
  bv_decide

theorem xgbi10_byteval (D : BitVec 32) {k : Nat} (hk : k < 4) :
    (D >>> (BitVec.setWidth 8 (BitVec.ofNat 64 (8 * k)) &&& 31#8)).setWidth 8 = D.extractLsb' (8 * k) 8 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> bv_decide

theorem xgbi10_cmp32 {k : Nat} (hk : k < 4) :
    (BitVec.ofBool (BitVec.ofNat 32 (8 * (k + 1)) - 32#32 == 0) = 0#1) ↔ k ≠ 3 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> decide

end SafeJIT.X86.Sep
