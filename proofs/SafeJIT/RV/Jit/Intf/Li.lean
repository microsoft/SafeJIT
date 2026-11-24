import SafeJIT.Holds
import SafeJIT.RV.Jit.Code
import SafeJIT.RV.Jit.Trace

/-! The interface of `SafeJIT.Jit.Li`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-!
# Loading constants

`LI rd v` emits `liCode rd v` and running that code sets `rd` to `v` (`wp_li`).
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## Code segments -/

/-- The words `ws` are at `n` in `C`. -/
def Seg (C : List W) (n : Nat) (ws : List W) : Prop := ∀ k < ws.length, C[n + k]? = ws[k]?
theorem Seg.append {C : List W} {n : Nat} {a b : List W} :
    Seg C n (a ++ b) ↔ Seg C n a ∧ Seg C (n + a.length) b := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have := h k (by simp; omega); rwa [List.getElem?_append_left hk] at this
    · have := h (a.length + k) (by simp; omega)
      rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, ← Nat.add_assoc] at this
  · rintro ⟨h1, h2⟩ k hk
    by_cases hka : k < a.length
    · rw [List.getElem?_append_left hka]; exact h1 k hka
    · rw [List.getElem?_append_right (by omega)]
      have := h2 (k - a.length) (by simp at hk; omega)
      rwa [show n + a.length + (k - a.length) = n + k by omega] at this
theorem Seg.cons {C : List W} {n : Nat} {w : W} {ws : List W} :
    Seg C n (w :: ws) ↔ C[n]? = some w ∧ Seg C (n + 1) ws := by
  rw [show w :: ws = [w] ++ ws from rfl, Seg.append]
  simp only [Seg, List.length_singleton, Nat.lt_one_iff, forall_eq, Nat.add_zero,
    List.getElem?_cons_zero]
/-! ## Arithmetic of `LI` -/

theorem lo12_mod (v : Int) : (v - lo12 v) % 4096 = 0 := by
  unfold lo12; rw [BitVec.toInt_ofInt]; simp only [Int.bmod]; split <;> omega
theorem stripEven_spec (h : Int) (s : Nat) :
    s ≤ (stripEven h s).2 ∧ (stripEven h s).1 * 2 ^ ((stripEven h s).2 - s) = h ∧
      (h ≠ 0 → 2 ^ ((stripEven h s).2 - s) ≤ h.natAbs) := by
  induction h, s using stripEven.induct with
  | case1 h s hh ih =>
    rw [stripEven, dif_pos hh]
    obtain ⟨ih1, ih2, ih3⟩ := ih
    generalize stripEven (h / 2) (s + 1) = r at ih1 ih2 ih3
    have hk : r.2 - s = (r.2 - (s + 1)) + 1 := by omega
    rw [hk]
    generalize r.2 - (s + 1) = k at ih2 ih3
    have h3 := ih3 (by omega)
    refine ⟨by omega, ?_, fun _ => ?_⟩
    · rw [Int.pow_succ, ← Int.mul_assoc, ih2]; omega
    · rw [Nat.pow_succ]; omega
  | case2 h s hh =>
    rw [stripEven, dif_neg hh]
    exact ⟨Nat.le_refl _, by simp, fun h0 => by simp; omega⟩
theorem sext_12_64 (v : Int) (h1 : -2048 ≤ v) (h2 : v < 2048) :
    (BitVec.ofInt 12 v).signExtend 64 = BitVec.ofInt 64 v := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  simp only [Int.bmod]; split <;> split <;> omega
/-! ## The code of `LI` -/

/-- The words `LI rd v` emits. -/
def liCode (rd : Nat) (v : Int) : List W :=
  if -2048 ≤ v ∧ v < 2048 then [(Instr.addi (rg rd) (rg 0) (BitVec.ofInt 12 v)).encode]
  else if -2 ^ 31 ≤ v ∧ v < 2 ^ 31 then
    (Instr.lui (rg rd) (BitVec.ofInt 20 ((v - lo12 v) / 4096))).encode ::
      (if lo12 v ≠ 0 then [(Instr.addiw (rg rd) (rg rd) (BitVec.ofInt 12 (lo12 v))).encode] else [])
  else
    liCode rd (stripEven (liHi v) 12).1 ++
      [(Instr.slli (rg rd) (rg rd) (BitVec.ofInt 6 ((stripEven (liHi v) 12).2 : Int))).encode] ++
      (if lo12 v ≠ 0 then [(Instr.addi (rg rd) (rg rd) (BitVec.ofInt 12 (lo12 v))).encode] else [])
termination_by v.natAbs
decreasing_by
  have := stripEven_le (liHi v) 12
  have := liHi_le v
  have := lo12_bound v
  omega
theorem liHi_mul (v : Int) : BitVec.ofInt 64 (liHi v * 4096 + lo12 v) = BitVec.ofInt 64 v := by
  have hm := lo12_mod v
  apply BitVec.eq_of_toInt_eq
  simp only [BitVec.toInt_ofInt]
  unfold liHi Int.bmod
  simp only [show ((2 : Int) ^ 64) = 18446744073709551616 from rfl]
  split <;> split <;> split <;> omega
theorem liHi_eq (v : Int) (h1 : -2 ^ 63 ≤ v - lo12 v) (h2 : v - lo12 v < 2 ^ 63) :
    liHi v = (v - lo12 v) / 4096 := by
  unfold liHi; rw [Int.bmod_eq_of_le (by omega) (by omega)]
theorem liHi_ne (v : Int) (h1 : -2 ^ 63 ≤ v) (h2 : v < 2 ^ 63) (hn : ¬(-2 ^ 31 ≤ v ∧ v < 2 ^ 31)) :
    liHi v ≠ 0 := by
  have hb := lo12_bound v
  intro h0
  have e := liHi_mul v
  rw [h0] at e
  have e2 := congrArg BitVec.toInt e
  simp only [BitVec.toInt_ofInt, Int.zero_mul, Int.zero_add] at e2
  rw [Int.bmod_eq_of_le (by simp; omega) (by simp; omega),
    Int.bmod_eq_of_le (by simp; omega) (by simp; omega)] at e2
  omega
/-- The facts about the recursive case of `LI`, for a 64-bit `v`. -/
theorem li_rec (v : Int) (h1 : -2 ^ 63 ≤ v) (h2 : v < 2 ^ 63) (hn : ¬(-2 ^ 31 ≤ v ∧ v < 2 ^ 31))
    (r : Int × Nat) (hr : r = stripEven (liHi v) 12) :
    -2 ^ 63 ≤ r.1 ∧ r.1 < 2 ^ 63 ∧ r.2 < 64 ∧ BitVec.ofInt 64 (r.1 * 2 ^ r.2 + lo12 v) = BitVec.ofInt 64 v := by
  have hb := lo12_bound v
  have hm := lo12_mod v
  have hL := liHi_lt v
  obtain ⟨s1, s2, s3⟩ := stripEven_spec (liHi v) 12
  have h0 := liHi_ne v h1 h2 hn
  have s3 := s3 h0
  generalize hk : (stripEven (liHi v) 12).2 - 12 = k at s2 s3
  have hr2 : r.2 = k + 12 := by rw [hr]; omega
  have hk51 : k ≤ 51 := by
    rcases Nat.lt_or_ge 51 k with hc | hc
    · have : 2 ^ 52 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hc
      omega
    · exact hc
  have hp : (1 : Int) ≤ 2 ^ k := by have := Nat.one_le_two_pow (n := k); exact_mod_cast this
  have hr1 : r.1.natAbs ≤ (liHi v).natAbs := by
    rw [hr]; conv => rhs; rw [← s2, Int.natAbs_mul, Int.natAbs_pow]
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [hr2, Int.pow_add, ← Int.mul_assoc, hr, s2]; exact liHi_mul v
end SafeJIT.Jit

namespace SafeJIT.Jit
open SafeJIT.Proc

@[simp] theorem exec_put (w : W) (i : JIn) (s : JS) :
    exec (put w) i s = ((), { s with buf := s.buf ++ [w] }) := (Eq.trans rfl rfl)
theorem exec_LI {rd : Nat} (hrd : rd < 32) (v : Int) (h1 : -2 ^ 63 ≤ v) (h2 : v < 2 ^ 63)
    (i : JIn) (s : JS) : exec (LI rd v) i s = ((), { s with buf := s.buf ++ liCode rd v }) := by
  rw [LI, liCode, show ZERO = 0 from rfl]
  by_cases hs : -2048 ≤ v ∧ v < 2048
  · simp only [hs, and_self, if_true, ADDI_eq v hrd (show 0 < 32 by omega), exec_put]
  by_cases hm : -2 ^ 31 ≤ v ∧ v < 2 ^ 31
  · simp only [hs, hm, if_false, exec_bind, LUI_eq _ hrd, ADDIW_eq _ hrd hrd, exec_put, exec_ite,
      exec_pure]
    by_cases hl : lo12 v ≠ 0 <;> simp [hl]
  · obtain ⟨r1, r2, r3, -⟩ := li_rec v h1 h2 hm _ rfl
    have ih := exec_LI hrd (stripEven (liHi v) 12).1 r1 r2 i s
    simp only [hs, hm, if_false, exec_bind, ih, SLLI_eq (sh := ((stripEven (liHi v) 12).2 : Int)) hrd hrd ⟨by omega, by omega⟩, ADDI_eq _ hrd hrd, exec_put,
      exec_ite, exec_pure]
    by_cases hl : lo12 v ≠ 0 <;> simp [hl]
termination_by v.natAbs
decreasing_by
  have := stripEven_le (liHi v) 12
  have := liHi_le v
  have := lo12_bound v
  omega
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std SafeJIT.Sep SafeJIT.Image

variable [G : EngineGS]

spec_theorem wp_li {E : CoPset} {B : Addr} {C : List W} {rd : Nat} (hrd : rd < 32) (h0 : rd ≠ 0)
    (v : Int) (h1 : -2 ^ 63 ≤ v) (h2 : v < 2 ^ 63) {n : Nat} {x f : Nat → BitVec 64} {Φ : Byte → IP}
    (hs : Seg C n (liCode rd v)) (hx0 : x 0 = 0) :
    ⊢ codeAt B C -∗
      ▷ WP (AExpr.run ⟨ipc B (n + (liCode rd v).length), updX x rd (BitVec.ofInt 64 v), f⟩)
          @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B n, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.Jit
