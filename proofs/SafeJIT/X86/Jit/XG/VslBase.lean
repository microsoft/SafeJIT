import SafeJIT.X86.Jit.XG.Arr
import SafeJIT.X86.Jit.XG.LeafBase

/-! Shared lemmas of the virtual-stack generators (`gen_get_local`, `gen_dup`, `gen_dup2`,
`gen_set_local`, `gen_stub`): the invariant `XVInv` after `setPending`, and the flags of the
`pb` comparison. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem vsl_getD_set {α} (L : List α) (k j : Nat) (x d : α) :
    (L.set k x).getD j d = if j = k ∧ k < L.length then x else L.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : k = j
  · subst h; by_cases hk : k < L.length <;> simp [hk]
  · simp [h, Ne.symm h]

/-- `XVInv` after `setPending k kind a`. -/
theorem vsl_sp_inv {i : Jit.JIn} {s : Jit.JS} {k kind : Nat} {a : BitVec 64}
    (h : XVInv i s) (hkd : kind < 4) (ha : kind = Jit.P_LOCAL → a.toNat < i.fc.nlocals)
    (hk : k < 2 ^ 31) :
    XVInv i { s with pkind := s.pkind.set k kind, parg := s.parg.set k a,
                     pb := if k < s.pb then k else s.pb } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨?_, h2, by simp [h3], by simp [h4], h5, h6, ?_, h8, ?_, h10⟩
  · split <;> omega
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact h7 x hx
    · exact hkd
  · intro j hj
    simp only [vsl_getD_set] at hj ⊢
    have hl : s.pkind.length = s.parg.length := by rw [h3, h4]
    by_cases hjk : j = k ∧ k < s.pkind.length
    · rw [if_pos hjk] at hj; rw [if_pos ⟨hjk.1, hl ▸ hjk.2⟩]; exact ha hj
    · rw [if_neg hjk] at hj; rw [if_neg (by rw [← hl]; exact hjk)]; exact h9 j hj

/-- `jge` after `cmp pb, d` (`d - pb`, 32-bit, both below `2^31`). -/
theorem vsl_ge {d pb : Nat} (hd : d < 2 ^ 31) (hpb : pb < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 d - BitVec.ofNat 32 pb).msb =
      BitVec.ofBool ((BitVec.ofNat 32 d).ssubOverflow (BitVec.ofNat 32 pb))) ↔ pb ≤ d := by
  have key : ∀ x y : BitVec 32, x < 0x80000000#32 → y < 0x80000000#32 →
      ((BitVec.ofBool (x - y).msb = BitVec.ofBool (x.ssubOverflow y)) ↔ y ≤ x) := by
    intro x y; bv_decide
  rw [key _ _ (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega),
    BitVec.le_def]
  simp; omega

theorem vsl_pool_has : ∀ k, k < 4 →
    RoHas (BitVec.ofNat 64 (0x419dd0 + 4 * k)) (bytesOf 4 (BitVec.ofNat 32 (Jit.pool.getD k 0))) := by
  intro k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> decide +kernel

theorem vsl_loc_has : ∀ l, l < 4 →
    RoHas (BitVec.ofNat 64 (0x419de0 + 4 * l)) (bytesOf 4 (BitVec.ofNat 32 (Jit.locReg l))) := by
  intro l hl
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> decide +kernel

theorem vsl_preg (k : Nat) : Jit.preg k = Jit.pool.getD (k % 4) 0 := rfl

theorem vsl_preg_lt (k : Nat) : Jit.preg k < 16 := by
  unfold Jit.preg Jit.pool
  have : k % Jit.NPOOL < 4 := Nat.mod_lt _ (by decide)
  rcases h : k % Jit.NPOOL with _ | _ | _ | _ | m <;> simp [Jit.RSI, Jit.RDI, Jit.R8, Jit.R9] <;> omega

theorem vsl_sib4 {k : Nat} (b : Nat) (hk : 4 * k + b < 2 ^ 63) :
    BitVec.ofNat 64 k <<< 2#2 + BitVec.ofNat 64 b = BitVec.ofNat 64 (b + 4 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]; omega

theorem vsl_sar31 {d : Nat} (hd : d < 2 ^ 31) : (BitVec.ofNat 32 d).sshiftRight' 31#8 = 0 := by
  have key : ∀ x : BitVec 32, x < 0x80000000#32 → x.sshiftRight' 31#8 = 0 := by intro x; bv_decide
  exact key _ (by rw [BitVec.lt_def]; simp; omega)

theorem vsl_and3 {d : Nat} : BitVec.ofNat 32 d &&& 3#32 = BitVec.ofNat 32 (d % 4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (3 % 2 ^ 32 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem vsl_dec {x : BitVec 64} {d : Nat} (h : x.setWidth 32 = BitVec.ofInt 32 (d : Int)) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (x + 18446744073709551615#64))) =
      BitVec.ofInt 32 ((d : Int) - 1) := by
  have k : ∀ y : BitVec 64, BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (y + 18446744073709551615#64))) = y.setWidth 32 - 1#32 := by
    intro y; bv_decide
  rw [k, h, show (d : Int) - 1 = d + (-1) by omega, BitVec.ofInt_add]
  rw [show BitVec.ofInt 32 (-1) = -1#32 from rfl, BitVec.sub_eq_add_neg]

variable [G : EngineGS]

theorem vsl_pool_ro {pm : Perm} {k : Nat} (hk : k < 4) :
    rtCtx pm ⊢ bytesQ (BitVec.ofNat 64 (0x419dd0 + 4 * k)) .discard pm
      (bytesOf 4 (BitVec.ofNat 32 (Jit.pool.getD k 0))) :=
  rtCtx_ro.trans (roImg_bytes (vsl_pool_has k hk))

theorem vsl_loc_ro {pm : Perm} {l : Nat} (hl : l < 4) :
    rtCtx pm ⊢ bytesQ (BitVec.ofNat 64 (0x419de0 + 4 * l)) .discard pm
      (bytesOf 4 (BitVec.ofNat 32 (Jit.locReg l))) :=
  rtCtx_ro.trans (roImg_bytes (vsl_loc_has l hl))

end SafeJIT.X86.Sep
