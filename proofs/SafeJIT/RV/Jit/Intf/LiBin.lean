import SafeJIT.Holds
import SafeJIT.RV.Jit.Intf.Put

/-! The interface of `SafeJIT.Jit.LiBin`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Jit

theorem ofNat32_of_lt {rd : Nat} (_h : rd < 32) : BitVec.ofNat 32 rd = (BitVec.ofNat 64 rd).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq; simp
theorem li_small_iff (V : BitVec 64) : V + 2048#64 < 4096#64 ↔ (-2048 ≤ V.toInt ∧ V.toInt < 2048) := by
  rw [BitVec.toInt_eq_toNat_cond]; constructor
  · intro h; have := BitVec.lt_def.1 h; split <;> bv_omega
  · intro h; apply BitVec.lt_def.2; split at h <;> bv_omega
theorem ofInt_sext (n : Nat) (q : Int) (h1 : -2 ^ 63 ≤ q) (h2 : q < 2 ^ 63) :
    BitVec.ofInt n q = (BitVec.ofInt 64 q).signExtend n := by
  show _ = BitVec.ofInt n (BitVec.ofInt 64 q).toInt
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
theorem li_32_iff (V : BitVec 64) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 V) = V ↔ (-2 ^ 31 ≤ V.toInt ∧ V.toInt < 2 ^ 31) := by
  have e : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 V) = V ↔ V + 0x80000000#64 < 0x100000000#64 := by
    bv_decide
  rw [e, BitVec.toInt_eq_toNat_cond]; constructor
  · intro h; have := BitVec.lt_def.1 h; split <;> bv_omega
  · intro h; apply BitVec.lt_def.2; split at h <;> bv_omega
theorem addiw1 (s : Nat) (h : s + 1 < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 s + 1#64)) = BitVec.ofNat 64 (s + 1) := by
  rw [show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 s + 1#64) = BitVec.ofNat 32 (s + 1) by
    apply BitVec.eq_of_toNat_eq; simp]
  exact sext_ofNat h
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- `m` only appends `L` to the code buffer. -/
def Emits (m : JM Unit) (L : List W) : Prop := ∀ i s, exec m i s = ((), { s with buf := s.buf ++ L })
variable [G : EngineGS]

/-- The continuation of a code emitter `m` that appends at most `c` words; it uses `n` stack slots. -/
abbrev emK (x f : Nat → BitVec 64) (os : OS) (n c : Nat) (ws : List W) (m : JM Unit) (Φ : Byte → IP) : IP :=
  iprop(∀ x' L, ⌜Clobbers x x' callerSaved ∧ Emits m L ∧ L.length ≤ c⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * n)) n -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
    jBuf (x 10) (ws ++ L) -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
/-- The stack slots `LI` needs at recursion depth `k`. -/
abbrev liN (k : Nat) : Nat := 30 + 6 * k
/-- `LI(j, rd, v)` at recursion depth at most `k`. -/
def LISpec (k : Nat) : Prop := ∀ (x f : Nat → BitVec 64) (os : OS) (Φ : Byte → IP) (pm : Perm) (ws : List W)
  (rd : Nat), x 0 = 0 → x 3 = gpAddr → (x 2).toNat % 16 = 0 → pm.r = true → (x 10).toNat % 8 = 0 →
  rd < 32 → x 11 = BitVec.ofNat 64 rd → (x 12).toInt.natAbs ≤ 2 ^ (30 + 12 * k) →
  ws.length + 2 + 3 * k < 2 ^ 28 →
  ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - BitVec.ofNat 64 (8 * liN k)) (liN k) -∗ osIs os -∗
    stdStreams os -∗ errno -∗ allocInv -∗ jBuf (x 10) ws -∗
    emK x f os (liN k) (2 + 3 * k) ws (LI rd (x 12).toInt) Φ -∗ WP (AExpr.run ⟨&LI#64, x, f⟩) {{ Φ }}
omit G in
theorem ofInt_sub64 (a b : Int) : BitVec.ofInt 64 (a - b) = BitVec.ofInt 64 a - BitVec.ofInt 64 b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_sub]
  omega
/-- The LI emitter binary refines the model for every recursion depth it reaches. -/
spec_theorem li_bin : ∀ k, k ≤ 3 → LISpec k

end SafeJIT.Jit
