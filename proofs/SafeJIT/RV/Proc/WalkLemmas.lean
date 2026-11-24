import SafeJIT.RV.Proc.Init
import SafeJIT.RV.Proc.WalkSimp

/-! `twalk_rw` lemmas about the fixed user configuration (PMA, PMP). -/

namespace SafeJIT.Proc
open LeanRV64D LeanRV64D.Functions

/-- The main-memory PMA region above the CLINT. -/
def pmaHi : PMA_Region :=
  { base := BitVec.ofNat 64 (Mem.clintBase + Mem.clintSize),
    size := BitVec.ofNat 64 (2 ^ 56 - (Mem.clintBase + Mem.clintSize)),
    attributes := mainAttrs, include_in_device_tree := false }

theorem matching_pma_region_userPMA_hi (a : BitVec 64) (w : Nat)
    (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8)
    (h1 : 0x20C0000 ≤ a.toNat) (h2 : a.toNat + w ≤ 2 ^ 56) :
    matching_pma_region userPMA (.Physaddr a) w = some pmaHi := by
  rcases hw with rfl | rfl | rfl | rfl
  all_goals
  · simp only [matching_pma_region, matching_pma_region_bits_range, userPMA, pmaHi,
      bits_of_physaddr, zero_extend_self, range_subset, Mem.clintBase, Mem.clintSize,
      zopz0zIzJ_u_eq, to_bits_eq]
    rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; bv_omega),
      if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; bv_omega),
      if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; bv_omega)]

/-- The main-memory PMA region below the CLINT. -/
def pmaLo : PMA_Region :=
  { base := 0#64, size := BitVec.ofNat 64 Mem.clintBase, attributes := mainAttrs,
    include_in_device_tree := false }

theorem matching_pma_region_userPMA_lo (a : BitVec 64) (w : Nat)
    (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) (h : a.toNat + w ≤ 0x2000000) :
    matching_pma_region userPMA (.Physaddr a) w = some pmaLo := by
  rcases hw with rfl | rfl | rfl | rfl
  all_goals
  · simp only [matching_pma_region, matching_pma_region_bits_range, userPMA, pmaLo,
      bits_of_physaddr, zero_extend_self, range_subset, Mem.clintBase, Mem.clintSize,
      zopz0zIzJ_u_eq, to_bits_eq]
    rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; bv_omega)]

@[twalk_rw] theorem pmpRangeMatch_match (b e a w : Nat) (hw : 0 < w)
    (h1 : b ≤ a) (h2 : a + w ≤ e) : pmpRangeMatch b e a w = .PMP_Match := by
  simp only [pmpRangeMatch]
  rw [if_neg (by simp; omega), if_pos (by simp; omega)]

/-- The main-memory region that contains `a`, as a constructor application.  The
two main-memory regions differ only in `base` and `size`, which `pmaCheck` does
not read, so with this a walk does not need to know which region matched and
one walk covers both. -/
def pmaMain (a : BitVec 64) (w : Nat) : PMA_Region :=
  { base := if a.toNat + w ≤ 0x2000000 then pmaLo.base else pmaHi.base,
    size := if a.toNat + w ≤ 0x2000000 then pmaLo.size else pmaHi.size,
    attributes := mainAttrs, include_in_device_tree := false }

@[twalk_rw] theorem matching_pma_region_userPMA_main (a : BitVec 64) (w : Nat)
    (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8)
    (h : a.toNat + w ≤ 0x2000000 ∨ (0x20C0000 ≤ a.toNat ∧ a.toNat + w ≤ 2 ^ 56)) :
    matching_pma_region userPMA (.Physaddr a) w = some (pmaMain a w) := by
  rcases h with h | ⟨h1, h2⟩
  · rw [matching_pma_region_userPMA_lo a w hw h]
    simp only [pmaMain, h, if_true, pmaLo]
  · rw [matching_pma_region_userPMA_hi a w hw h1 h2]
    have : ¬ a.toNat + w ≤ 0x2000000 := by omega
    simp only [pmaMain, this, if_false, pmaHi]

end SafeJIT.Proc
