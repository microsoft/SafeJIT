/-
The fixed-size big integers of `src/libc/bignum.c` in separation logic.  A `bn`
owns 128 little-endian 32-bit limbs (512 bytes) and the limb count `n ≤ 128` at
offset 512.  Only memory safety is specified: the limb values are arbitrary.
-/
import JuicySteak.Sep.Stdio

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

set_option linter.unusedSectionVars false

/-- A well-formed `bn` at `a`. -/
abbrev bnAt (a : Addr) : IP :=
  iprop(⌜a.toNat % 4 = 0 ∧ a.toNat + 516 < 2 ^ 64⌝ ∗
    (∃ ds : List Byte, ⌜ds.length = 512⌝ ∗ bytesAt a rwPerm ds) ∗
    ∃ k : BitVec (8 * 4), ⌜k.toNat ≤ 128⌝ ∗ ptsN (a + 512) (.own 1) rwPerm 4 k)

/-- Limb `i` of the limb bytes `ds`. -/
def limb (ds : List Byte) (i : Nat) (h : 4 * i + 4 ≤ ds.length) : BitVec (8 * 4) :=
  wordOf ((ds.drop (4 * i)).take 4) |>.cast (by simp; omega)

/-- `ds` with limb `i` replaced by `w`. -/
def setLimb (ds : List Byte) (i : Nat) (w : BitVec (8 * 4)) : List Byte :=
  ds.take (4 * i) ++ bytesOf 4 w ++ ds.drop (4 * i + 4)

omit G in
@[simp] theorem setLimb_length {ds : List Byte} {i : Nat} {w : BitVec (8 * 4)}
    (h : 4 * i + 4 ≤ ds.length) : (setLimb ds i w).length = ds.length :=
  bytes_set_word ds (4 * i) 4 w h

omit G in
theorem setLimb_limb (ds : List Byte) (i : Nat) (h : 4 * i + 4 ≤ ds.length) :
    setLimb ds i (limb ds i h) = ds := by
  have hl : ((ds.drop (4 * i)).take 4).length = 4 := by simp; omega
  unfold setLimb limb
  rw [bytesOf_cast _ _ hl, bytesOf_wordOf, List.append_assoc, ← List.drop_drop,
    List.take_append_drop, List.take_append_drop]

/-- Read/write access to limb `i`. -/
theorem limb_acc {a : Addr} (ds : List Byte) (i : Nat) (h : 4 * i + 4 ≤ ds.length) :
    bytesAt a rwPerm ds ⊢ ptsN (a + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 (limb ds i h) ∗
      (∀ w, ptsN (a + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 w -∗ bytesAt a rwPerm (setLimb ds i w)) := by
  iintro H
  ihave ⟨H1, Hw, H2⟩ := (bytes_word ds (4 * i) 4 a h).1 $$ H
  isplitl [Hw]; · unfold limb; iexact Hw
  iintro %w Hw
  unfold setLimb
  iapply (bytesQ_set_word ds (4 * i) 4 a w h).1
  isplitl [H1]; · iexact H1
  isplitl [Hw]; · iexact Hw
  iexact H2

theorem limbs_pack {a : Addr} {ds : List Byte} (h : ds.length = 512) :
    bytesAt a rwPerm ds ⊢ ∃ ds : List Byte, ⌜ds.length = 512⌝ ∗ bytesAt a rwPerm ds := by
  iintro H; iexists ds; isplitr; · ipureintro; exact h
  iexact H

theorem cnt_pack {a : Addr} {k : BitVec (8 * 4)} (h : k.toNat ≤ 128) :
    ptsN a (.own 1) rwPerm 4 k ⊢ ∃ k : BitVec (8 * 4), ⌜k.toNat ≤ 128⌝ ∗ ptsN a (.own 1) rwPerm 4 k := by
  iintro H; iexists k; isplitr; · ipureintro; exact h
  iexact H


/-- Packed limbs of a `bn` at `a`. -/
abbrev limbs (a : Addr) : IP := iprop(∃ ds : List Byte, ⌜ds.length = 512⌝ ∗ bytesAt a rwPerm ds)

/-- Packed limb count of a `bn` at `a`. -/
abbrev cnt (a : Addr) : IP :=
  iprop(∃ k : BitVec (8 * 4), ⌜k.toNat ≤ 128⌝ ∗ ptsN (a + 512) (.own 1) rwPerm 4 k)

/-- Read/write access to limb `i < 128` of packed limbs. -/
theorem limbs_acc {a : Addr} (i : Nat) (hi : i < 128) :
    limbs a ⊢ (∃ w, ptsN (a + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 w) ∗
      (∀ w, ptsN (a + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 w -∗ limbs a) := by
  iintro ⟨%ds, %hl, HD⟩
  ihave ⟨H0, HW⟩ := limb_acc ds i (by omega) $$ HD
  isplitl [H0]; · iexists _; iexact H0
  iintro %w Hw
  ihave HD := HW $$ %w Hw
  iexists _; isplitr; · ipureintro; rw [setLimb_length (ds := ds) (i := i) (w := w) (by omega)]; exact hl
  iexact HD

omit G in
theorem sext32_le128 {k : BitVec 32} (h : k.toNat ≤ 128) :
    BitVec.signExtend 64 k = BitVec.ofNat 64 k.toNat := by
  have : k ≤ 128#32 := by rw [BitVec.le_def]; simpa using h
  have e : BitVec.ofNat 64 k.toNat = k.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e]; bv_decide

omit G in
theorem decw_le128 {j : Nat} (hj : j + 1 ≤ 128) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (j + 1) + 18446744073709551615#64)) =
      BitVec.ofNat 64 j := by
  have key : ∀ w : BitVec 64, 1#64 ≤ w → w ≤ 128#64 →
      BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (w + 18446744073709551615#64)) = w - 1#64 := by
    intro w; bv_decide
  rw [key _ (by rw [BitVec.le_def]; simp; omega) (by rw [BitVec.le_def]; simp; omega)]; bv_omega

omit G in
theorem incw_le128 {j : Nat} (hj : j + 1 ≤ 128) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 j + 1#64)) = BitVec.ofNat 64 (j + 1) := by
  have key : ∀ w : BitVec 64, w ≤ 127#64 →
      BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (w + 1#64)) = w + 1#64 := by
    intro w; bv_decide
  rw [key _ (by rw [BitVec.le_def]; simp; omega)]; bv_omega

/-- The continuation of a `bn` routine on `a`. -/
abbrev bnK (x f : Nat → BitVec 64) (a : Addr) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ bnAt a -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

set_option hygiene false in
/-- Reassemble `bnAt` from `ha`, `HD` (limbs) and `HN` (count). -/
macro "bn_close" : tactic => `(tactic| (
  try unfold bnAt
  isplitr; · ipureintro; exact ha
  isplitl [HD]; · first | iexact HD | (iexists _; isplitr; (· ipureintro; simp [*]); iexact HD)
  iapply cnt_pack (by first | assumption | decide | (split <;> decide) | (simp; omega) | bv_decide) $$ HN))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `__bn_set(a, v)` (`4000abd4`). -/
theorem bn_set_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ bnAt (x 10) -∗ bnK x f (x 10) Φ -∗ WP (AExpr.run ⟨&__bn_set#64, x, f⟩) {{ Φ }} := by
  iintro #Hc ⟨%ha, ⟨%ds, %hl, HD⟩, ⟨%k, %hk, HN⟩⟩ K
  sl_step Hc
  sl_step Hc
  ihave ⟨H0, HW⟩ := limb_acc ds 0 (by omega) $$ HD
  sl_step Hc with H0
  ihave HD := HW $$ %_ H0
  ihave ⟨H1, HW⟩ := limb_acc _ 1 (by simp [hl]) $$ HD
  sl_step Hc with H1
  ihave HD := HW $$ %_ H1
  ihave HD := limbs_pack (by simp [hl]) $$ HD
  sl_step Hc
  sl_step Hc
  sl_cases hb
  · sl_step Hc with HN
    sl_step Hc
    sl_regs z hz
    iapply K $$ %z [] [HD HN]
    · ipureintro; subst hz; unfold callerSaved; clobbers
    bn_close
  sl_step Hc
  sl_step Hc with HN
  sl_step Hc
  sl_regs z hz
  iapply K $$ %z [] [HD HN]
  · ipureintro; subst hz; unfold callerSaved; clobbers
  bn_close

omit G in
theorem ofNat_shl2 (n : Nat) : BitVec.ofNat 64 n <<< 2#6 = BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega

omit G in
theorem slt0_ofNat {n : Nat} (h : n ≤ 128) : BitVec.slt 0 (BitVec.ofNat 64 n) = decide (0 < n) := by
  simp only [BitVec.slt, BitVec.toInt, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  by_cases h0 : 0 < n <;> simp [h0] <;> omega

section muladd
variable (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0)
  (ha : (x 10).toNat % 4 = 0 ∧ (x 10).toNat + 516 < 2 ^ 64)
include hx0 ha

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `__bn_muladd`'s trim loop (`4000ac54`): drop zero top limbs. -/
theorem muladd_trim :
    ⊢ textCode -∗ bnK x f (x 10) Φ -∗
      ∀ j y, ⌜Clobbers x y callerSaved ∧ y 10 = x 10 ∧
          y 15 = x 10 + BitVec.ofNat 64 (4 * j) ∧ y 16 = BitVec.ofNat 64 (j + 1) ∧ j < 128⌝ -∗
        limbs (x 10) -∗ cnt (x 10) -∗ WP (AExpr.run ⟨&__bn_muladd+0x5c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro K %j %y %⟨hy, h10, h15, h16, hj⟩ HD HN
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_acc j hj $$ HD
  sl_step Hc with H0
  ihave HD := HW $$ %_ H0
  sl_step Hc
  rw [h16, decw_le128 (by omega)]
  sl_step Hc
  sl_step Hc
  sl_cases hz
  · ihave ⟨%k, %hk, HN⟩ := HN
    sl_step Hc with HN
    sl_step Hc
    sl_step Hc
    sl_cases hj0
    · sl_step Hc; sl_step Hc
      rw [hy 1 (by decide)]
      sl_regs z hz
      iapply K $$ %z [] [HD HN]
      · ipureintro; subst hz; exact Clobbers.trans hy (by unfold callerSaved; clobbers)
      bn_close
    · iapply IH $$ K %(j - 1) %_ [] HD [HN]
      · ipureintro
        have : j ≠ 0 := fun h => hj0 (by subst h; rfl)
        refine ⟨Clobbers.trans hy (by unfold callerSaved; clobbers), ?_⟩
        sl_simp
        refine ⟨h10, ?_, ?_, by omega⟩
        · rw [h15]; bv_omega
        · congr 1; omega
      iapply cnt_pack (by simp; omega) $$ HN
  · sl_step Hc; sl_step Hc
    rw [hy 1 (by decide)]
    sl_regs z hz
    iapply K $$ %z [] [HD HN]
    · ipureintro; subst hz; exact Clobbers.trans hy (by unfold callerSaved; clobbers)
    unfold bnAt; isplitr; · ipureintro; exact ha
    isplitl [HD]; · iexact HD
    iexact HN

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `4000ac3c`: enter the trim loop with `n = j + 1`, `a3 = 4n`. -/
theorem muladd_ac3c :
    ⊢ textCode -∗ bnK x f (x 10) Φ -∗
      ∀ j y, ⌜Clobbers x y callerSaved ∧ y 10 = x 10 ∧
          y 13 = BitVec.ofNat 64 (4 * (j + 1)) ∧ y 16 = BitVec.ofNat 64 (j + 1) ∧ j < 128⌝ -∗
        limbs (x 10) -∗ cnt (x 10) -∗ WP (AExpr.run ⟨&__bn_muladd+0x44#64, y, f⟩) {{ Φ }} := by
  iintro #Hc K %j %y %⟨hy, h10, h13, h16, hj⟩ HD HN
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc; sl_step Hc; sl_step Hc
  iapply (muladd_trim x f Φ hx0 ha) $$ Hc K %j %_ [] HD HN
  ipureintro
  refine ⟨Clobbers.trans hy (by unfold callerSaved; clobbers), ?_⟩
  sl_simp
  refine ⟨h10, ?_, h16, hj⟩
  rw [h10, h13]; bv_omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `__bn_muladd`'s multiply loop (`4000ac1c`), before limb `i` of `n = nn + 1`. -/
theorem muladd_mul :
    ⊢ textCode -∗ bnK x f (x 10) Φ -∗
      ∀ i nn y, ⌜Clobbers x y callerSaved ∧ y 10 = x 10 ∧
          y 14 = x 10 + BitVec.ofNat 64 (4 * i) ∧ y 17 = x 10 + BitVec.ofNat 64 (4 * (nn + 1)) ∧
          y 13 = BitVec.ofNat 64 (4 * (nn + 1)) ∧ y 16 = BitVec.ofNat 64 (nn + 1) ∧
          i ≤ nn ∧ nn < 128⌝ -∗
        limbs (x 10) -∗ cnt (x 10) -∗ WP (AExpr.run ⟨&__bn_muladd+0x24#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro K %i %nn %y %⟨hy, h10, h14, h17, h13, h16, hi, hnn⟩ HD HN
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_acc i (by omega) $$ HD
  sl_step Hc with H0
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_step Hc with H0
  ihave HD := HW $$ %_ H0
  sl_step Hc
  sl_step Hc
  sl_cases hne
  · iapply IH $$ K %(i + 1) %nn %_ [] HD HN
    ipureintro
    refine ⟨Clobbers.trans hy (by unfold callerSaved; clobbers), ?_⟩
    sl_simp
    have : i ≠ nn := by rintro rfl; exact hne (by rw [h14, h17]; bv_omega)
    refine ⟨h10, ?_, h17, h13, h16, by omega, hnn⟩
    rw [h14]; bv_omega
  have hin : i = nn := by
    simp only [Decidable.not_not] at hne; rw [h14, h17] at hne; bv_omega
  subst hin
  sl_step Hc
  sl_cases hc
  · sl_step Hc; sl_step Hc
    rw [h16]
    sl_cases h128
    · sl_step Hc; sl_step Hc
      rw [hy 1 (by decide)]
      sl_regs z hz
      iapply K $$ %z [] [HD HN]
      · ipureintro; subst hz; exact Clobbers.trans hy (by unfold callerSaved; clobbers)
      unfold bnAt; isplitr; · ipureintro; exact ha
      isplitl [HD]; · iexact HD
      iexact HN
    have hn1 : i + 1 < 128 := by
      have : i + 1 ≠ 128 := by rintro h; exact h128 (by rw [h])
      omega
    sl_step Hc
    simp only [h16]
    rw [incw_le128 (by omega)]
    sl_step Hc
    ihave ⟨%k, %hk, HN⟩ := HN
    sl_step Hc with HN
    ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_acc (i + 1) hn1 $$ HD
    sl_step Hc with H0
    ihave HD := HW $$ %_ H0
    sl_step Hc
    sl_step Hc
    iapply (muladd_ac3c x f Φ hx0 ha) $$ Hc K %(i + 1) %_ [] HD [HN]
    · ipureintro
      refine ⟨Clobbers.trans hy (by unfold callerSaved; clobbers), ?_⟩
      sl_simp
      refine ⟨h10, ?_, trivial, hn1⟩
      apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega
    iapply cnt_pack (by simp; omega) $$ HN
  · iapply (muladd_ac3c x f Φ hx0 ha) $$ Hc K %i %_ [] HD HN
    ipureintro
    refine ⟨Clobbers.trans hy (by unfold callerSaved; clobbers), ?_⟩
    sl_simp
    exact ⟨h10, h13, h16, hnn⟩
end muladd

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `__bn_muladd(a, m, add)` (`4000abf8`): `a = a*m + add`, or `-1` on overflow. -/
theorem bn_muladd_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ bnAt (x 10) -∗ bnK x f (x 10) Φ -∗ WP (AExpr.run ⟨&__bn_muladd#64, x, f⟩) {{ Φ }} := by
  iintro #Hc ⟨%ha, HD, ⟨%k, %hk, HN⟩⟩ K
  sl_step Hc with HN
  rw [sext32_le128 hk]
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases hz
  · have hk0 : k.toNat = 0 := by
      rw [slt0_ofNat hk] at hz; simp at hz; omega
    simp only [hk0]
    sl_step Hc
    sl_cases hc
    · sl_step Hc; sl_step Hc
      sl_regs z hz
      iapply K $$ %z [] [HD HN]
      · ipureintro; subst hz; unfold callerSaved; clobbers
      bn_close
    sl_step Hc; sl_step Hc; sl_step Hc
    sl_step Hc with HN
    ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_acc 0 (by omega) $$ HD
    sl_step Hc with H0
    case haa => simp
    ihave HD := HW $$ %_ H0
    sl_step Hc; sl_step Hc
    sl_cases h1
    · sl_step Hc; sl_step Hc
      sl_regs z hz
      iapply K $$ %z [] [HD HN]
      · ipureintro; subst hz; unfold callerSaved; clobbers
      bn_close
    sl_step Hc; sl_step Hc; sl_step Hc
    iapply (muladd_ac3c x f Φ hx0 ha) $$ Hc K %0 %_ [] HD [HN]
    · ipureintro
      refine ⟨by unfold callerSaved; clobbers, ?_⟩
      sl_simp; exact ⟨trivial, trivial, trivial, by decide⟩
    iapply cnt_pack (by decide) $$ HN
  have hk1 : 1 ≤ k.toNat := by
    rw [slt0_ofNat hk] at hz; simp at hz; omega
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  iapply (muladd_mul x f Φ hx0 ha) $$ Hc K %0 %(k.toNat - 1) %_ [] HD [HN]
  · ipureintro
    refine ⟨by unfold callerSaved; clobbers, ?_⟩
    sl_simp
    rw [Nat.sub_add_cancel hk1, ofNat_shl2]
    exact ⟨trivial, by simp, rfl, rfl, rfl, by omega, by omega⟩
  iapply cnt_pack hk $$ HN

section mulpow
variable (x f : Nat → BitVec 64) (Φ : Byte → IP)

/-- The return continuation of `__bn_mulpow`. -/
abbrev mpK : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 48) 6 -∗ bnAt (x 10) -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

/-- The registers inside `__bn_mulpow`. -/
def mpRegs (y : Nat → BitVec 64) : Prop :=
  Clobbers x y (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: callerSaved) ∧ y 2 = x 2 - 48 ∧ y 19 = x 10

variable {x f Φ}

theorem mpRegs.trans {y z : Nat → BitVec 64} (h : mpRegs x y)
    (hc : Clobbers y z (1 :: 8 :: 9 :: 18 :: 20 :: callerSaved)) : mpRegs x z := by
  obtain ⟨hy, h2, h19⟩ := h
  refine ⟨fun j hj => (hc j fun h => hj ?_).trans (hy j hj), (hc 2 (by decide)).trans h2,
    (hc 19 (by decide)).trans h19⟩
  simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢
  omega

variable (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0)
include hx0 hsp

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `4000ad54`: restore the saved registers and tail-call `__bn_muladd(a, a1, 0)`. -/
theorem mp_tail :
    ⊢ textCode -∗ mpK x f Φ -∗ ∀ y, ⌜mpRegs x y⌝ -∗ flFrame x -∗ bnAt (x 10) -∗
      WP (AExpr.run ⟨&__bn_mulpow+0x94#64, y, f⟩) {{ Φ }} := by
  iintro #Hc K %y %⟨hy, h2, h19⟩ ⟨H0, H1, H2, H3, H4, H5⟩ HB
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc with H4
  sl_step Hc with H5
  sl_step Hc with H3
  sl_step Hc with H2
  sl_step Hc with H0
  sl_step Hc
  sl_step Hc with H1
  sl_step Hc; sl_step Hc; sl_step Hc
  rw [h19]
  sl_regs z hz
  have hz' : Clobbers x z callerSaved := by subst hz; restore_clob hy
  have P := bn_muladd_spec z f Φ ((hz' 0 (by decide)).trans hx0)
  have hz1 : z 1 = x 1 := by subst hz; sl_simp
  rw [show z 10 = x 10 by subst hz; sl_simp] at P
  iapply P $$ Hc HB
  iintro %x' %hc HB
  rw [hz1]
  iapply K $$ %x' [] [H0 H1 H2 H3 H4 H5] HB
  · ipureintro; exact Clobbers.trans hz' hc
  slots_close6

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `4000ad48`: compute `a1 = base^k` for a small `k`. -/
theorem mp_pow :
    ⊢ textCode -∗ mpK x f Φ -∗ ∀ y, ⌜mpRegs x y⌝ -∗ flFrame x -∗ bnAt (x 10) -∗
      WP (AExpr.run ⟨&__bn_mulpow+0x88#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro K %y %hy HF HB
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases hne
  · iapply IH $$ K %_ [] HF HB
    ipureintro; exact hy.trans (by unfold callerSaved; clobbers)
  iapply (mp_tail hx0 hsp) $$ Hc K %_ [] HF HB
  ipureintro; exact hy.trans (by unfold callerSaved; clobbers)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The main loop of `__bn_mulpow` at `4000acfc`: multiply by `s2` while `s0 ≥ s1`. -/
theorem mp_loop :
    ⊢ textCode -∗ mpK x f Φ -∗ ∀ y, ⌜mpRegs x y⌝ -∗ flFrame x -∗ bnAt (x 10) -∗
      WP (AExpr.run ⟨&__bn_mulpow+0x3c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro K %y %hy HF HB
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  sl_step Hc
  sl_cases hlt
  · sl_step Hc
    sl_cases h0
    · sl_step Hc; sl_step Hc
      iapply (mp_tail hx0 hsp) $$ Hc K %_ [] HF HB
      ipureintro; exact hy.trans (by unfold callerSaved; clobbers)
    sl_step Hc; sl_step Hc
    iapply (mp_pow hx0 hsp) $$ Hc K %_ [] HF HB
    ipureintro; exact hy.trans (by unfold callerSaved; clobbers)
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  rw [hy.2.2]
  sl_regs z hz
  have hz' : mpRegs x z := by subst hz; exact hy.trans (by unfold callerSaved; clobbers)
  have P := bn_muladd_spec z f Φ ((hz'.1 0 (by decide)).trans hx0)
  rw [show z 10 = x 10 by subst hz; sl_simp] at P
  iapply P $$ Hc HB
  iintro %x' %hc HB
  rw [show z 1 = 1073786128#64 by subst hz; sl_simp]
  have hx' : mpRegs x x' := hz'.trans (hc.mono fun j h => by
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega)
  have hx'0 : x' 0 = 0 := (hx'.1 0 (by decide)).trans hx0
  sl_simp
  sl_step Hc; sl_step Hc
  sl_cases ha0
  · iapply IH $$ K %_ [] HF HB
    ipureintro; exact hx'.trans (by unfold callerSaved; clobbers)
  obtain ⟨hyc, h2, h19⟩ := hx'
  icases HF with ⟨H0, H1, H2, H3, H4, H5⟩
  sl_step Hc with H5
  sl_step Hc with H4
  sl_step Hc with H3
  sl_step Hc with H2
  sl_step Hc with H1
  sl_step Hc with H0
  iterate 3 sl_step Hc
  iapply K $$ %_ [] [H0 H1 H2 H3 H4 H5] HB
  · ipureintro; restore_clob hyc
  slots_close6

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `__bn_mulpow(a, base, k)` (`4000acc0`): `a *= base^k`, or `-1` on overflow. -/
theorem bn_mulpow_spec :
    ⊢ textCode -∗ slots (x 2 - 48) 6 -∗ bnAt (x 10) -∗ mpK x f Φ -∗
      WP (AExpr.run ⟨&__bn_mulpow#64, x, f⟩) {{ Φ }} := by
  iintro #Hc Hs HB K
  simp only [slots]
  icases Hs with ⟨⟨%w0, H0⟩, ⟨%w1, H1⟩, ⟨%w2, H2⟩, ⟨%w3, H3⟩, ⟨%w4, H4⟩, ⟨%w5, H5⟩, -⟩
  sl_step Hc
  sl_step Hc with H4
  sl_step Hc with H1
  sl_step Hc with H0
  sl_step Hc with H5
  sl_step Hc with H3
  sl_step Hc with H2
  iterate 5 sl_step Hc
  sl_cases h5
  · iterate 4 sl_step Hc
    iapply (mp_loop hx0 hsp) $$ Hc K %_ [] [H0 H1 H2 H3 H4 H5] HB
    · ipureintro; refine ⟨by unfold callerSaved; clobbers, ?_⟩; sl_simp; exact ⟨by bv_omega, trivial⟩
    · isplitl [H0]; iexact H0
      isplitl [H1]; iexact H1
      isplitl [H2]; iexact H2
      isplitl [H3]; iexact H3
      isplitl [H4]; iexact H4
      iexact H5
  iterate 3 sl_step Hc
  iapply (mp_loop hx0 hsp) $$ Hc K %_ [] [H0 H1 H2 H3 H4 H5] HB
  · ipureintro; refine ⟨by unfold callerSaved; clobbers, ?_⟩; sl_simp; exact ⟨by bv_omega, trivial⟩
  · isplitl [H0]; iexact H0
    isplitl [H1]; iexact H1
    isplitl [H2]; iexact H2
    isplitl [H3]; iexact H3
    isplitl [H4]; iexact H4
    iexact H5

end mulpow

section shl
variable (x f : Nat → BitVec 64) (Φ : Byte → IP)

/-- `__bn_shl`'s registers after the limb shift `L` is known, with new length `T`. -/
def shlRegs (L T : Nat) (y : Nat → BitVec 64) : Prop :=
  Clobbers x y callerSaved ∧ y 10 = x 10 ∧ y 7 = BitVec.ofNat 64 L ∧ y 17 = BitVec.ofNat 64 L ∧
    y 31 = BitVec.ofNat 64 T ∧ L ≤ 127 ∧ T ≤ 128

/-- The head of `__bn_shl`'s limb loop, about to move limb `i` to `i + L`. -/
def shlInv (L T i : Nat) (y : Nat → BitVec 64) : Prop :=
  shlRegs x L T y ∧ y 13 = x 10 + BitVec.ofNat 64 (4 * i) ∧ y 14 = BitVec.ofNat 64 i + 18446744073709551615#64 ∧
    y 28 = 18446744073709551615#64 ∧ y 29 = y 30 + BitVec.ofNat 64 (4 * L) ∧ i + L ≤ 127

/-- The loop head of `__bn_shl` (`4000adec`) as a hypothesis. -/
abbrev shlLp : IP :=
  iprop(bnK x f (x 10) Φ -∗ ∀ L T i y, ⌜shlInv x L T i y⌝ -∗ limbs (x 10) -∗ cnt (x 10) -∗
    WP (AExpr.run ⟨&__bn_shl+0x58#64, y, f⟩) {{ Φ }})

variable {x f Φ}

theorem shlRegs.trans {L T : Nat} {y z : Nat → BitVec 64} (h : shlRegs x L T y)
    (hc : Clobbers y z [5, 6, 11, 12, 13, 14, 15, 16, 28, 29, 30]) : shlRegs x L T z := by
  obtain ⟨hy, h10, h7, h17, h31, hL, hT⟩ := h
  refine ⟨fun j hj => (hc j fun h => hj ?_).trans (hy j hj), (hc 10 (by decide)).trans h10,
    (hc 7 (by decide)).trans h7, (hc 17 (by decide)).trans h17, (hc 31 (by decide)).trans h31, hL, hT⟩
  simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢
  omega

omit G in
theorem shl4_ofNat {L : Nat} (h : L ≤ 127) :
    BitVec.ofNat 64 L <<< 32#6 >>> 30#6 = BitVec.ofNat 64 (4 * L) := by
  have hw : BitVec.ofNat 64 L ≤ 127#64 := by rw [BitVec.le_def]; simp; omega
  have e : BitVec.ofNat 64 (4 * L) = BitVec.ofNat 64 L * 4#64 := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [e]; generalize BitVec.ofNat 64 L = w at hw ⊢
  bv_decide

omit G in
theorem sextw_le127 {i : Nat} (h : i ≤ 127) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 i + 18446744073709551615#64)) =
      BitVec.ofNat 64 i + 18446744073709551615#64 := by
  have hw : BitVec.ofNat 64 i ≤ 127#64 := by rw [BitVec.le_def]; simp; omega
  generalize BitVec.ofNat 64 i = w at hw ⊢
  bv_decide

omit G in
theorem decw2_le127 {i : Nat} (h : i + 1 ≤ 127) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.ofNat 64 (i + 1) + 18446744073709551615#64 + 18446744073709551615#64)) =
      BitVec.ofNat 64 i + 18446744073709551615#64 := by
  have e : BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 i + 1#64 := by
    apply BitVec.eq_of_toNat_eq; simp
  have hw : BitVec.ofNat 64 i ≤ 127#64 := by rw [BitVec.le_def]; simp; omega
  rw [e]; generalize BitVec.ofNat 64 i = w at hw ⊢
  bv_decide

omit G in
theorem addw_le128 {p q : Nat} (hp : p ≤ 128) (hq : q ≤ 128) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 p) + BitVec.extractLsb' 0 32 (BitVec.ofNat 64 q)) =
      BitVec.ofNat 64 (p + q) := by
  have e : BitVec.ofNat 64 (p + q) = BitVec.ofNat 64 p + BitVec.ofNat 64 q := by
    apply BitVec.eq_of_toNat_eq; simp
  have hp' : BitVec.ofNat 64 p ≤ 128#64 := by rw [BitVec.le_def]; simp; omega
  have hq' : BitVec.ofNat 64 q ≤ 128#64 := by rw [BitVec.le_def]; simp; omega
  rw [e]; generalize BitVec.ofNat 64 p = u at hp' ⊢; generalize BitVec.ofNat 64 q = v at hq' ⊢
  bv_decide

variable (hx0 : x 0 = 0) (ha : (x 10).toNat % 4 = 0 ∧ (x 10).toNat + 516 < 2 ^ 64)
include hx0 ha

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `4000ae3c`: store the new length and return `0`. -/
theorem shl_fin :
    ⊢ textCode -∗ bnK x f (x 10) Φ -∗ ∀ L T y, ⌜shlRegs x L T y⌝ -∗ limbs (x 10) -∗ cnt (x 10) -∗
      WP (AExpr.run ⟨&__bn_shl+0xa8#64, y, f⟩) {{ Φ }} := by
  iintro #Hc K %L %T %y %⟨hy, h10, -, -, h31, -, hT⟩ HD ⟨%k, %hk, HN⟩
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc with HN
  sl_step Hc; sl_step Hc
  rw [hy 1 (by decide), h31]
  sl_regs z hz
  iapply K $$ %z [] [HD HN]
  · ipureintro; subst hz; exact hy.trans (by unfold callerSaved; clobbers)
  unfold bnAt; isplitr; · ipureintro; exact ha
  isplitl [HD]; · iexact HD
  iapply cnt_pack (by simp; omega) $$ HN

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `4000ae30`: zero the low limbs `j … L - 1`. -/
theorem shl_zero :
    ⊢ textCode -∗ bnK x f (x 10) Φ -∗ ∀ L T j y, ⌜shlRegs x L T y ∧
        y 15 = x 10 + BitVec.ofNat 64 (4 * j) ∧ y 14 = x 10 + BitVec.ofNat 64 (4 * L) ∧ j < L⌝ -∗
      limbs (x 10) -∗ cnt (x 10) -∗ WP (AExpr.run ⟨&__bn_shl+0x9c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro K %L %T %j %y %⟨hr, h15, h14, hj⟩ HD HN
  have hy0 : y 0 = 0 := (hr.1 0 (by decide)).trans hx0
  have hL := hr.2.2.2.2.2.1
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_acc j (by omega) $$ HD
  sl_step Hc with H0
  ihave HD := HW $$ %_ H0
  sl_step Hc; sl_step Hc
  sl_cases hne
  · iapply IH $$ K %L %T %(j + 1) %_ [] HD HN
    ipureintro
    have : j + 1 ≠ L := by rintro rfl; exact hne (by rw [h15, h14]; bv_omega)
    refine ⟨hr.trans (by clobbers), ?_, ?_, by omega⟩ <;> sl_simp
    · rw [h15]; bv_omega
    · exact h14
  iapply (shl_fin hx0 ha) $$ Hc K %L %T %_ [] HD HN
  ipureintro; exact hr.trans (by clobbers)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `4000ae1c`: after the limb moves, zero the low `L` limbs and finish. -/
theorem shl_ae1c :
    ⊢ textCode -∗ bnK x f (x 10) Φ -∗ ∀ L T y, ⌜shlRegs x L T y⌝ -∗ limbs (x 10) -∗ cnt (x 10) -∗
      WP (AExpr.run ⟨&__bn_shl+0x88#64, y, f⟩) {{ Φ }} := by
  iintro #Hc K %L %T %y %hr HD HN
  have hy0 : y 0 = 0 := (hr.1 0 (by decide)).trans hx0
  have ⟨_, h10, h7, h17, _, hL, _⟩ := hr
  sl_step Hc
  sl_cases hL0
  · iapply (shl_fin hx0 ha) $$ Hc K %L %T %_ [] HD HN
    ipureintro; exact hr.trans (by clobbers)
  have hL0' : L ≠ 0 := by rintro rfl; exact hL0 (by rw [h7]; rfl)
  iterate 4 sl_step Hc
  iapply (shl_zero hx0 ha) $$ Hc K %L %T %0 %_ [] HD HN
  ipureintro
  refine ⟨hr.trans (by clobbers), ?_, ?_, by omega⟩ <;> sl_simp
  · rw [h10]; simp
  · rw [h17, shl4_ofNat hL, h10]; bv_omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `4000adf8`: move limb `i` (or-ed with the carry `a5`) to `i + L`. -/
theorem shl_adf8 :
    ⊢ textCode -∗ shlLp x f Φ -∗ bnK x f (x 10) Φ -∗ ∀ L T i y,
      ⌜shlInv x L T i y ∧ y 6 = BitVec.ofNat 64 i + 18446744073709551615#64⌝ -∗
      limbs (x 10) -∗ cnt (x 10) -∗ WP (AExpr.run ⟨&__bn_shl+0x64#64, y, f⟩) {{ Φ }} := by
  iintro #Hc W K %L %T %i %y %⟨⟨hr, h13, h14, h28, h29, hi⟩, h6⟩ HD HN
  have hy0 : y 0 = 0 := (hr.1 0 (by decide)).trans hx0
  have h10 := hr.2.1
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_acc i (by omega) $$ HD
  sl_step Hc with H0
  ihave HD := HW $$ %_ H0
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_acc (i + L) (by omega) $$ HD
  sl_step Hc with H0
  ihave HD := HW $$ %_ H0
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases hne
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by
      have : i ≠ 0 := by rintro rfl; exact hne (by rw [h6, h28]; rfl)
      omega⟩
    rw [h14, decw2_le127 (by omega)]
    iapply W $$ K %L %T %j %_ [] HD HN
    ipureintro
    refine ⟨hr.trans (by clobbers), ?_, ?_, ?_, ?_, by omega⟩ <;> sl_simp
    · rw [h13]; bv_omega
    · exact h28
    · exact h29
  iapply (shl_ae1c hx0 ha) $$ Hc K %L %T %_ [] HD HN
  ipureintro; exact hr.trans (by clobbers)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The limb loop of `__bn_shl` at `4000adec`, from the top limb down. -/
theorem shl_loop : ⊢ textCode -∗ shlLp x f Φ := by
  iintro #Hc
  iloeb as IH
  iintro K %L %T %i %y %hI HD HN
  have ⟨hr, h13, h14, h28, h29, hi⟩ := hI
  have hy0 : y 0 = 0 := (hr.1 0 (by decide)).trans hx0
  have ⟨_, h10, h7, _, _, hL, _⟩ := hr
  sl_step Hc
  sl_cases hr0
  · sl_step Hc
    sl_cases hi0
    · have : i = 0 := by
        rw [h14, h28] at hi0
        have : BitVec.ofNat 64 i = 0#64 := by bv_omega
        have h' := congrArg BitVec.toNat this; simp at h'; omega
      subst this
      ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_acc 0 (by omega) $$ HD
      sl_step Hc with H0
      ihave HD := HW $$ %_ H0
      sl_step Hc; sl_step Hc; sl_step Hc
      rw [h7, ofNat_shl2]
      ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_acc L (by omega) $$ HD
      sl_step Hc with H0
      ihave HD := HW $$ %_ H0
      sl_step Hc
      iapply (shl_ae1c hx0 ha) $$ Hc K %L %T %_ [] HD HN
      ipureintro; exact hr.trans (by clobbers)
    have hi1 : i ≠ 0 := by rintro rfl; exact hi0 (by rw [h14, h28]; rfl)
    ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_acc (i - 1) (by omega) $$ HD
    sl_step Hc with H0
    ihave HD := HW $$ %_ H0
    sl_step Hc; sl_step Hc; sl_step Hc
    rw [h14, sextw_le127 (by omega)]
    iapply (shl_adf8 hx0 ha) $$ Hc IH K %L %T %i %_ [] HD HN
    ipureintro
    refine ⟨⟨hr.trans (by clobbers), ?_, ?_, ?_, ?_, hi⟩, ?_⟩ <;> sl_simp
    all_goals first | assumption | skip
  sl_step Hc; sl_step Hc
  rw [h14, sextw_le127 (by omega)]
  iapply (shl_adf8 hx0 ha) $$ Hc IH K %L %T %i %_ [] HD HN
  ipureintro
  refine ⟨⟨hr.trans (by clobbers), ?_, ?_, ?_, ?_, hi⟩, ?_⟩ <;> sl_simp
  all_goals first | assumption | skip

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `4000adc8`: set up the limb loop from limb `m` (the top limb). -/
theorem shl_adc8 :
    ⊢ textCode -∗ bnK x f (x 10) Φ -∗ ∀ L T m y,
      ⌜shlRegs x L T y ∧ y 14 = BitVec.ofNat 64 m ∧ m + L ≤ 127⌝ -∗
      limbs (x 10) -∗ cnt (x 10) -∗ WP (AExpr.run ⟨&__bn_shl+0x34#64, y, f⟩) {{ Φ }} := by
  iintro #Hc K %L %T %m %y %⟨hr, h14, hm⟩ HD HN
  have hy0 : y 0 = 0 := (hr.1 0 (by decide)).trans hx0
  have ⟨_, h10, h7, h17, _, hL, _⟩ := hr
  sl_step Hc
  sl_cases hneg
  · iapply (shl_ae1c hx0 ha) $$ Hc K %L %T %_ [] HD HN
    ipureintro; exact hr.trans (by clobbers)
  iterate 8 sl_step Hc
  rw [h14, h17, addw_le128 (by omega) (by omega), ofNat_shl2, ofNat_shl2]
  iapply (shl_loop hx0 ha) $$ Hc K %L %T %m %_ [] HD HN
  ipureintro
  refine ⟨hr.trans (by clobbers), ?_, ?_, ?_, ?_, hm⟩ <;> sl_simp
  · rw [h10]
  · exact sextw_le127 (by omega)
  · bv_omega

end shl

omit G in
theorem srliw5 {w : BitVec 64} (h : w < 4096#64) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 w >>> 5#5) = BitVec.ofNat 64 (w.toNat / 32) := by
  have e : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 w >>> 5#5) = w >>> 5 := by bv_decide
  rw [e]; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

omit G in
theorem subw1 {p : Nat} (h1 : 1 ≤ p) (h : p ≤ 1000) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 p + 18446744073709551615#64)) =
      BitVec.ofNat 64 (p - 1) := by
  have e : BitVec.ofNat 64 (p - 1) = BitVec.ofNat 64 p - 1#64 := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have h1' : 1#64 ≤ BitVec.ofNat 64 p := by rw [BitVec.le_def]; simp; omega
  have h' : BitVec.ofNat 64 p ≤ 1000#64 := by rw [BitVec.le_def]; simp; omega
  rw [e]; generalize BitVec.ofNat 64 p = w at h1' h' ⊢
  bv_decide

omit G in
theorem sextw_ofNat {p : Nat} (h : p ≤ 1000) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 p)) = BitVec.ofNat 64 p := by
  have h' : BitVec.ofNat 64 p ≤ 1000#64 := by rw [BitVec.le_def]; simp; omega
  generalize BitVec.ofNat 64 p = w at h' ⊢
  bv_decide

omit G in
theorem slt_ofNat {c p : Nat} (hc : c < 2 ^ 63) (h : p ≤ 1000) :
    BitVec.slt (BitVec.ofNat 64 c) (BitVec.ofNat 64 p) = decide (c < p) := by
  simp only [BitVec.slt, BitVec.toInt, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  by_cases h0 : c < p <;> simp [h0] <;> omega

/-- `__bn_shl`'s limb shift as computed by `srliw a7,a1,5`. -/
abbrev shlS (x : Nat → BitVec 64) : BitVec 64 := BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (x 11) >>> 5#5)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `4000adb4`: check for overflow, then move the limbs. -/
theorem shl_adb4 (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0)
    (ha : (x 10).toNat % 4 = 0 ∧ (x 10).toNat + 516 < 2 ^ 64) :
    ⊢ textCode -∗ bnK x f (x 10) Φ -∗ ∀ n y, ⌜Clobbers x y callerSaved ∧ y 10 = x 10 ∧ y 11 = x 11 ∧
        y 15 = BitVec.ofNat 64 n ∧ y 7 = shlS x ∧ y 17 = shlS x ∧
        y 31 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n) + BitVec.extractLsb' 0 32 (shlS x)) ∧
        y 6 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 31 + 18446744073709551615#64)) ∧
        1 ≤ n ∧ n ≤ 128⌝ -∗
      limbs (x 10) -∗ cnt (x 10) -∗ WP (AExpr.run ⟨&__bn_shl+0x20#64, y, f⟩) {{ Φ }} := by
  iintro #Hc K %n %y %⟨hy, h10, h11, h15, h7, h17, h31, h6, hn1, hn⟩ HD HN
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc; sl_step Hc
  sl_cases hbig
  · sl_step Hc; sl_step Hc
    rw [hy 1 (by decide)]
    sl_regs z hz
    iapply K $$ %z [] [HD HN]
    · ipureintro; subst hz; exact hy.trans (by unfold callerSaved; clobbers)
    unfold bnAt; isplitr; · ipureintro; exact ha
    isplitl [HD]; · iexact HD
    iexact HN
  simp only [Decidable.not_not] at hbig
  rw [h11] at hbig
  have hL := srliw5 hbig
  have hL' : (x 11).toNat / 32 ≤ 127 := by
    have := BitVec.lt_def.1 hbig; simp at this; omega
  dsimp only [shlS] at h6 h31 h7 h17
  rw [hL, addw_le128 hn (by omega)] at h31
  rw [h31, subw1 (by omega) (by omega)] at h6
  rw [hL] at h7 h17
  sl_step Hc; sl_step Hc
  rw [h6, slt_ofNat (by decide) (by omega)]
  sl_cases hov
  · sl_step Hc; sl_step Hc
    rw [hy 1 (by decide)]
    sl_regs z hz
    iapply K $$ %z [] [HD HN]
    · ipureintro; subst hz; exact hy.trans (by unfold callerSaved; clobbers)
    unfold bnAt; isplitr; · ipureintro; exact ha
    isplitl [HD]; · iexact HD
    iexact HN
  simp only [decide_eq_true_eq] at hov
  sl_step Hc
  rw [h15, subw1 hn1 (by omega)]
  iapply (shl_adc8 hx0 ha) $$ Hc K %((x 11).toNat / 32) %(n + (x 11).toNat / 32) %(n - 1) %_ [] HD HN
  ipureintro
  refine ⟨⟨hy.trans (by unfold callerSaved; clobbers), ?_, ?_, ?_, ?_, by omega, by omega⟩, ?_, by omega⟩ <;>
    sl_simp
  all_goals first | assumption | skip

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `__bn_shl(a, s)` (`4000ad94`): `a <<= s`, or `-1` on overflow. -/
theorem bn_shl_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ bnAt (x 10) -∗ bnK x f (x 10) Φ -∗ WP (AExpr.run ⟨&__bn_shl#64, x, f⟩) {{ Φ }} := by
  iintro #Hc ⟨%ha, HD, ⟨%k, %hk, HN⟩⟩ K
  sl_step Hc with HN
  rw [sext32_le128 hk]
  sl_step Hc
  sl_cases hn0
  · sl_step Hc; sl_step Hc
    sl_regs z hz
    iapply K $$ %z [] [HD HN]
    · ipureintro; subst hz; unfold callerSaved; clobbers
    bn_close
  have hn1 : 1 ≤ k.toNat := by
    rcases Nat.eq_zero_or_pos k.toNat with h | h
    · exact absurd (by rw [h]; rfl) hn0
    · exact h
  ihave HN := cnt_pack hk $$ HN
  iterate 6 sl_step Hc
  sl_cases hr0
  · sl_step Hc
    rw [subw1 hn1 (by omega)]
    sl_step Hc; sl_step Hc
    rw [ofNat_shl2]
    icases HD with ⟨%ds, %hl, HD⟩
    ihave HD := limbs_pack hl $$ HD
    ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_acc (k.toNat - 1) (by omega) $$ HD
    sl_step Hc with H0
    ihave HD := HW $$ %_ H0
    iterate 4 sl_step Hc
    sl_cases hc0
    · iapply (shl_adb4 x f Φ hx0 ha) $$ Hc K %k.toNat %_ [] HD HN
      ipureintro
      refine ⟨by unfold callerSaved; clobbers, ?_⟩
      sl_simp; simp only [true_and]; exact ⟨hn1, hk⟩
    sl_step Hc; sl_step Hc
    sl_cases hbig
    · sl_step Hc; sl_step Hc
      sl_regs z hz
      iapply K $$ %z [] [HD HN]
      · ipureintro; subst hz; unfold callerSaved; clobbers
      unfold bnAt; isplitr; · ipureintro; exact ha
      isplitl [HD]; · iexact HD
      iexact HN
    simp only [Decidable.not_not] at hbig
    have hL' : (x 11).toNat / 32 ≤ 127 := by
      have := BitVec.lt_def.1 hbig; simp at this; omega
    rw [srliw5 hbig, addw_le128 hk (by omega), subw1 (by omega) (by omega)]
    sl_step Hc; sl_step Hc
    rw [slt_ofNat (by decide) (by omega)]
    sl_cases hov
    · sl_step Hc; sl_step Hc
      sl_regs z hz
      iapply K $$ %z [] [HD HN]
      · ipureintro; subst hz; unfold callerSaved; clobbers
      unfold bnAt; isplitr; · ipureintro; exact ha
      isplitl [HD]; · iexact HD
      iexact HN
    simp only [decide_eq_true_eq] at hov
    sl_step Hc
    rw [sextw_ofNat (by omega)]
    sl_step Hc
    rw [ofNat_shl2]
    sl_step Hc
    ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_acc (k.toNat + (x 11).toNat / 32) (by omega) $$ HD
    sl_step Hc with H0
    ihave HD := HW $$ %_ H0
    sl_step Hc
    rw [incw_le128 (by omega)]
    sl_step Hc
    iapply (shl_adc8 hx0 ha) $$ Hc K %((x 11).toNat / 32) %(k.toNat + (x 11).toNat / 32 + 1) %(k.toNat - 1) %_ [] HD HN
    ipureintro
    refine ⟨⟨by unfold callerSaved; clobbers, ?_, ?_, ?_, ?_, by omega, by omega⟩, ?_, by omega⟩ <;>
      sl_simp
  iapply (shl_adb4 x f Φ hx0 ha) $$ Hc K %k.toNat %_ [] HD HN
  ipureintro
  refine ⟨by unfold callerSaved; clobbers, ?_⟩
  sl_simp; simp only [true_and]; exact ⟨hn1, hk⟩


section divsmall
variable (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0)
  (ha : (x 10).toNat % 4 = 0 ∧ (x 10).toNat + 516 < 2 ^ 64)
include hx0 ha

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `__bn_divsmall`'s trim loop (`4000afa0`): drop zero top limbs from limb `j`. -/
theorem ds_trim :
    ⊢ textCode -∗ bnK x f (x 10) Φ -∗
      ∀ j y, ⌜Clobbers x y callerSaved ∧ y 10 = x 10 ∧
          y 14 = x 10 + BitVec.ofNat 64 (4 * j) ∧ y 16 = BitVec.ofNat 64 j ∧ j < 128⌝ -∗
        limbs (x 10) -∗ cnt (x 10) -∗ WP (AExpr.run ⟨&__bn_divsmall+0x6c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro K %j %y %⟨hy, h10, h14, h16, hj⟩ HD HN
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_acc j hj $$ HD
  sl_step Hc with H0
  ihave HD := HW $$ %_ H0
  sl_step Hc
  rw [h16, sextw_ofNat (by omega)]
  sl_step Hc; sl_step Hc
  sl_cases hz
  · ihave ⟨%k, %hk, HN⟩ := HN
    sl_step Hc with HN
    rw [h16]
    sl_step Hc
    sl_cases hj0
    · sl_step Hc; sl_step Hc
      rw [hy 1 (by decide)]
      sl_regs z hz
      iapply K $$ %z [] [HD HN]
      · ipureintro; subst hz; exact Clobbers.trans hy (by unfold callerSaved; clobbers)
      bn_close
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · exact absurd (by rw [h]; rfl) hj0
      · exact h
    sl_step Hc
    rw [subw1 hj1 (by omega)]
    iapply IH $$ K %(j - 1) %_ [] HD [HN]
    · ipureintro
      refine ⟨Clobbers.trans hy (by unfold callerSaved; clobbers), ?_⟩
      sl_simp
      refine ⟨h10, ?_, trivial, by omega⟩
      rw [h14]; bv_omega
    iapply cnt_pack (by simp; omega) $$ HN
  · sl_step Hc; sl_step Hc
    rw [hy 1 (by decide)]
    sl_regs z hz
    iapply K $$ %z [] [HD HN]
    · ipureintro; subst hz; exact Clobbers.trans hy (by unfold callerSaved; clobbers)
    unfold bnAt; isplitr; · ipureintro; exact ha
    isplitl [HD]; · iexact HD
    iexact HN

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `__bn_divsmall`'s division loop (`4000af68`), dividing limb `i` of `n`. -/
theorem ds_loop :
    ⊢ textCode -∗ bnK x f (x 10) Φ -∗
      ∀ n i y, ⌜Clobbers x y callerSaved ∧ y 10 = x 10 ∧
          y 14 = x 10 + BitVec.ofNat 64 (4 * (i + 1)) ∧ y 17 = x 10 ∧
          y 13 = BitVec.ofNat 64 (4 * n) ∧ y 16 = BitVec.ofNat 64 (n - 1) ∧ i < n ∧ n ≤ 128⌝ -∗
        limbs (x 10) -∗ cnt (x 10) -∗ WP (AExpr.run ⟨&__bn_divsmall+0x34#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro K %n %i %y %⟨hy, h10, h14, h17, h13, h16, hi, hn⟩ HD HN
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_acc i (by omega) $$ HD
  sl_step Hc with H0
  ihave HD := HW $$ %_ H0
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_acc i (by omega) $$ HD
  sl_step Hc with H0
  ihave HD := HW $$ %_ H0
  sl_step Hc; sl_step Hc
  sl_cases hne
  · have hi0 : i ≠ 0 := by rintro rfl; exact hne (by rw [h14, h17]; bv_omega)
    iapply IH $$ K %n %(i - 1) %_ [] HD HN
    ipureintro
    refine ⟨Clobbers.trans hy (by unfold callerSaved; clobbers), ?_⟩
    sl_simp
    refine ⟨h10, ?_, h17, h13, h16, by omega, hn⟩
    rw [h14]; bv_omega
  sl_step Hc; sl_step Hc; sl_step Hc
  iapply (ds_trim x f Φ hx0 ha) $$ Hc K %(n - 1) %_ [] HD HN
  ipureintro
  refine ⟨Clobbers.trans hy (by unfold callerSaved; clobbers), ?_⟩
  sl_simp
  refine ⟨h10, ?_, h16, by omega⟩
  rw [h13, h10]; bv_omega

end divsmall

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `__bn_divsmall(a, d)` (`4000af34`): `a /= d`, returning the remainder. -/
theorem bn_divsmall_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ bnAt (x 10) -∗ bnK x f (x 10) Φ -∗ WP (AExpr.run ⟨&__bn_divsmall#64, x, f⟩) {{ Φ }} := by
  iintro #Hc ⟨%ha, HD, ⟨%k, %hk, HN⟩⟩ K
  sl_step Hc with HN
  rw [sext32_le128 hk]
  sl_step Hc
  sl_cases hz
  · sl_step Hc; sl_step Hc
    sl_regs z hz
    iapply K $$ %z [] [HD HN]
    · ipureintro; subst hz; unfold callerSaved; clobbers
    bn_close
  have hk1 : 1 ≤ k.toNat := by
    rw [slt0_ofNat hk] at hz; simp at hz; omega
  ihave HN := cnt_pack hk $$ HN
  sl_step Hc
  rw [subw1 hk1 (by omega)]
  iterate 10 sl_step Hc
  rw [ofNat_shl2, shl4_ofNat (by omega)]
  iapply (ds_loop x f Φ hx0 ha) $$ Hc K %k.toNat %(k.toNat - 1) %_ [] HD HN
  ipureintro
  refine ⟨by unfold callerSaved; clobbers, ?_⟩
  sl_simp
  refine ⟨trivial, by rw [Nat.sub_add_cancel hk1], ?_, trivial, trivial, by omega, hk⟩
  bv_omega

/-- Continuation for a routine that preserves two (separate) bignums `a` and `b`. -/
abbrev bn2K (x f : Nat → BitVec 64) (a b : Addr) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ bnAt a -∗ bnAt b -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

omit G in
theorem cmp_a2 {k : BitVec 32} (h : k.toNat ≤ 128) (h1 : 1 ≤ k.toNat) :
    (BitVec.signExtend 64 k - BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 k + 18446744073709551615#64)) <<< 32#6 >>> 32#6) <<< 2#6 +
      18446744073709551608#64 = 18446744073709551612#64 := by
  have : k ≤ 128#32 := by rw [BitVec.le_def]; simpa using h
  have : 1#32 ≤ k := by rw [BitVec.le_def]; simpa using h1
  bv_decide

section cmp
variable (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0)
  (ha : (x 10).toNat % 4 = 0 ∧ (x 10).toNat + 516 < 2 ^ 64)
  (hb : (x 11).toNat % 4 = 0 ∧ (x 11).toNat + 516 < 2 ^ 64)
include hx0 ha hb

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `__bn_cmp`'s limb loop (`4000b004`), comparing limb `i`. -/
theorem cmp_loop :
    ⊢ textCode -∗ bn2K x f (x 10) (x 11) Φ -∗
      ∀ i y, ⌜Clobbers x y callerSaved ∧ y 10 = x 10 ∧ y 11 = x 11 ∧
          y 15 = BitVec.ofNat 64 (4 * i) ∧ y 12 = 18446744073709551612#64 ∧ i < 128⌝ -∗
        limbs (x 10) -∗ cnt (x 10) -∗ limbs (x 11) -∗ cnt (x 11) -∗
        WP (AExpr.run ⟨&__bn_cmp+0x44#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro K %i %y %⟨hy, h10, h11, h15, h12, hi⟩ HDa HNa HDb HNb
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc; sl_step Hc
  rw [h10, h11, h15]
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_acc (a := x 10) i hi $$ HDa
  sl_step Hc with H0
  ihave HDa := HW $$ %_ H0
  ihave ⟨⟨%w', H0⟩, HW⟩ := limbs_acc (a := x 11) i hi $$ HDb
  sl_step Hc with H0
  ihave HDb := HW $$ %_ H0
  sl_step Hc; sl_step Hc
  sl_cases heq
  · sl_step Hc
    sl_cases hend
    · sl_step Hc; sl_step Hc
      rw [hy 1 (by decide)]
      sl_regs z hz
      iapply K $$ %z [] [HDa HNa] [HDb HNb]
      · ipureintro; subst hz; exact Clobbers.trans hy (by unfold callerSaved; clobbers)
      · unfold bnAt; isplitr; · ipureintro; exact ha
        isplitl [HDa]; · iexact HDa
        iexact HNa
      · unfold bnAt; isplitr; · ipureintro; exact hb
        isplitl [HDb]; · iexact HDb
        iexact HNb
    have hi0 : 1 ≤ i := by
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h; exfalso; apply hend; rw [h15, h12]; simp
      · exact h
    iapply IH $$ K %(i - 1) %_ [] HDa HNa HDb HNb
    ipureintro
    refine ⟨Clobbers.trans hy (by unfold callerSaved; clobbers), ?_⟩
    sl_simp
    refine ⟨h10, h11, ?_, h12, by omega⟩
    rw [h15]; bv_omega
  · sl_step Hc; sl_step Hc
    sl_cases hlt
    · sl_step Hc
      rw [hy 1 (by decide)]
      sl_regs z hz
      iapply K $$ %z [] [HDa HNa] [HDb HNb]
      · ipureintro; subst hz; exact Clobbers.trans hy (by unfold callerSaved; clobbers)
      · unfold bnAt; isplitr; · ipureintro; exact ha
        isplitl [HDa]; · iexact HDa
        iexact HNa
      · unfold bnAt; isplitr; · ipureintro; exact hb
        isplitl [HDb]; · iexact HDb
        iexact HNb
    · sl_step Hc; sl_step Hc
      rw [hy 1 (by decide)]
      sl_regs z hz
      iapply K $$ %z [] [HDa HNa] [HDb HNb]
      · ipureintro; subst hz; exact Clobbers.trans hy (by unfold callerSaved; clobbers)
      · unfold bnAt; isplitr; · ipureintro; exact ha
        isplitl [HDa]; · iexact HDa
        iexact HNa
      · unfold bnAt; isplitr; · ipureintro; exact hb
        isplitl [HDb]; · iexact HDb
        iexact HNb

end cmp

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `__bn_cmp(a, b)` (`4000afc0`): three-way comparison of two separate bignums. -/
theorem bn_cmp_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ bnAt (x 10) -∗ bnAt (x 11) -∗ bn2K x f (x 10) (x 11) Φ -∗
      WP (AExpr.run ⟨&__bn_cmp#64, x, f⟩) {{ Φ }} := by
  iintro #Hc ⟨%ha, HDa, ⟨%ka, %hka, HNa⟩⟩ ⟨%hb, HDb, ⟨%kb, %hkb, HNb⟩⟩ K
  sl_step Hc with HNa
  sl_step Hc with HNb
  sl_step Hc
  sl_cases heq
  · sl_step Hc
    sl_cases hpos
    · sl_step Hc; sl_step Hc
      sl_regs z hz
      iapply K $$ %z [] [HDa HNa] [HDb HNb]
      · ipureintro; subst hz; unfold callerSaved; clobbers
      · unfold bnAt; isplitr; · ipureintro; exact ha
        isplitl [HDa]; · iexact HDa
        iapply cnt_pack hka $$ HNa
      · unfold bnAt; isplitr; · ipureintro; exact hb
        isplitl [HDb]; · iexact HDb
        iapply cnt_pack hkb $$ HNb

    have hk1 : 1 ≤ ka.toNat := by
      rw [sext32_le128 hka, slt0_ofNat hka] at hpos; simp at hpos; omega
    iterate 9 sl_step Hc
    iapply (cmp_loop x f Φ hx0 ha hb) $$ Hc K %(ka.toNat - 1) %_ [] HDa [HNa] HDb [HNb]
    · ipureintro
      refine ⟨by unfold callerSaved; clobbers, ?_⟩
      sl_simp
      refine ⟨trivial, trivial, ?_, cmp_a2 hka hk1, by omega⟩
      rw [sext32_le128 hka, ofNat_shl2]; bv_omega
    · iapply cnt_pack hka $$ HNa
    · iapply cnt_pack hkb $$ HNb
  · sl_step Hc; sl_step Hc
    sl_cases hge
    · sl_step Hc; sl_step Hc
      sl_regs z hz
      iapply K $$ %z [] [HDa HNa] [HDb HNb]
      · ipureintro; subst hz; unfold callerSaved; clobbers
      · unfold bnAt; isplitr; · ipureintro; exact ha
        isplitl [HDa]; · iexact HDa
        iapply cnt_pack hka $$ HNa
      · unfold bnAt; isplitr; · ipureintro; exact hb
        isplitl [HDb]; · iexact HDb
        iapply cnt_pack hkb $$ HNb

    · sl_step Hc
      sl_regs z hz
      iapply K $$ %z [] [HDa HNa] [HDb HNb]
      · ipureintro; subst hz; unfold callerSaved; clobbers
      · unfold bnAt; isplitr; · ipureintro; exact ha
        isplitl [HDa]; · iexact HDa
        iapply cnt_pack hka $$ HNa
      · unfold bnAt; isplitr; · ipureintro; exact hb
        isplitl [HDb]; · iexact HDb
        iapply cnt_pack hkb $$ HNb


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `__bn_bitlen`'s register-only bit-count loop (`4000b0d8`). -/
theorem bl_loop (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ bnK x f (x 10) Φ -∗
      ∀ y, ⌜Clobbers x y callerSaved ∧ y 11 = 32⌝ -∗ bnAt (x 10) -∗
        WP (AExpr.run ⟨&__bn_bitlen+0x28#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro K %y %⟨hy, h11⟩ HB
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases h32
  · iterate 3 sl_step Hc
    rw [hy 1 (by decide)]
    sl_regs z hz
    iapply K $$ %z [] HB
    ipureintro; subst hz; exact Clobbers.trans hy (by unfold callerSaved; clobbers)
  sl_step Hc
  sl_cases hnz
  · iapply IH $$ K %_ [] HB
    ipureintro
    refine ⟨Clobbers.trans hy (by unfold callerSaved; clobbers), ?_⟩
    sl_simp; exact h11
  iterate 3 sl_step Hc
  rw [hy 1 (by decide)]
  sl_regs z hz
  iapply K $$ %z [] HB
  ipureintro; subst hz; exact Clobbers.trans hy (by unfold callerSaved; clobbers)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `__bn_bitlen(a)` (`4000b0b0`): the bit length of `a`. -/
theorem bn_bitlen_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ bnAt (x 10) -∗ bnK x f (x 10) Φ -∗ WP (AExpr.run ⟨&__bn_bitlen#64, x, f⟩) {{ Φ }} := by
  iintro #Hc ⟨%ha, HD, ⟨%k, %hk, HN⟩⟩ K
  sl_step Hc with HN
  rw [sext32_le128 hk]
  sl_step Hc
  sl_cases hz
  · sl_step Hc; sl_step Hc
    sl_regs z hz
    iapply K $$ %z [] [HD HN]
    · ipureintro; subst hz; unfold callerSaved; clobbers
    bn_close
  have hk1 : 1 ≤ k.toNat := by
    rcases Nat.eq_zero_or_pos k.toNat with h | h
    · exact absurd (by rw [h]; rfl) hz
    · exact h
  ihave HN := cnt_pack hk $$ HN
  sl_step Hc
  rw [subw1 hk1 (by omega)]
  sl_step Hc; sl_step Hc; sl_step Hc
  rw [ofNat_shl2]
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_acc (k.toNat - 1) (by omega) $$ HD
  sl_step Hc with H0
  ihave HD := HW $$ %_ H0
  sl_step Hc; sl_step Hc
  sl_cases hw
  · iterate 3 sl_step Hc
    sl_regs z hz
    iapply K $$ %z [] [HD HN]
    · ipureintro; subst hz; unfold callerSaved; clobbers
    unfold bnAt; isplitr; · ipureintro; exact ha
    isplitl [HD]; · iexact HD
    iexact HN
  sl_step Hc
  iapply (bl_loop x f Φ hx0) $$ Hc K %_ [] [HD HN]
  · ipureintro; refine ⟨by unfold callerSaved; clobbers, ?_⟩; sl_simp; rfl
  unfold bnAt; isplitr; · ipureintro; exact ha
  isplitl [HD]; · iexact HD
  iexact HN

section shr1
variable (x f : Nat → BitVec 64) (Φ : Byte → IP)

/-- `__bn_shr1`'s loop registers: `a0 = a`, `a1 = n`. -/
def shrRegs (n : Nat) (y : Nat → BitVec 64) : Prop :=
  Clobbers x y callerSaved ∧ y 10 = x 10 ∧ y 11 = BitVec.ofNat 64 n ∧ n ≤ 128

/-- The outer loop head of `__bn_shr1` (`4000aed4`) as a hypothesis. -/
abbrev shrLp : IP :=
  iprop(bnK x f (x 10) Φ -∗ ∀ n j y, ⌜shrRegs x n y ∧ y 15 = x 10 + BitVec.ofNat 64 (4 * j) ∧
    y 14 = BitVec.ofNat 64 j ∧ j < n⌝ -∗ limbs (x 10) -∗ cnt (x 10) -∗
    WP (AExpr.run ⟨&__bn_shr1+0x10#64, y, f⟩) {{ Φ }})

variable {x f Φ}

theorem shrRegs.trans {n : Nat} {y z : Nat → BitVec 64} (h : shrRegs x n y)
    (hc : Clobbers y z [5, 6, 7, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31]) : shrRegs x n z := by
  obtain ⟨hy, h10, h11, hn⟩ := h
  exact ⟨Clobbers.trans hy (hc.mono (by unfold callerSaved; decide)),
    (hc 10 (by decide)).trans h10, (hc 11 (by decide)).trans h11, hn⟩

variable (hx0 : x 0 = 0) (ha : (x 10).toNat % 4 = 0 ∧ (x 10).toNat + 516 < 2 ^ 64)
include hx0 ha

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `4000af04`: store the last shifted limb `m`, then loop or trim the top limb. -/
theorem shr_af04 :
    ⊢ textCode -∗ shrLp x f Φ -∗ bnK x f (x 10) Φ -∗ ∀ n m y,
      ⌜shrRegs x n y ∧ y 15 = x 10 + BitVec.ofNat 64 (4 * m) ∧ y 14 = BitVec.ofNat 64 (m + 1) ∧ m < n⌝ -∗
      limbs (x 10) -∗ cnt (x 10) -∗ WP (AExpr.run ⟨&__bn_shr1+0x40#64, y, f⟩) {{ Φ }} := by
  iintro #Hc W K %n %m %y %⟨hr, h15, h14, hm⟩ HD HN
  have hy0 : y 0 = 0 := (hr.1 0 (by decide)).trans hx0
  have ⟨hy, h10, h11, hn⟩ := hr
  sl_step Hc; sl_step Hc
  rw [h15]
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_acc m (by omega) $$ HD
  sl_step Hc with H0
  ihave HD := HW $$ %_ H0
  sl_step Hc
  sl_cases hne
  · have hm1 : m + 1 < n := by
      rcases Nat.lt_or_ge (m + 1) n with h | h
      · exact h
      · exfalso; apply hne; rw [h14, h11, show m + 1 = n by omega]
    iapply W $$ K %n %(m + 1) %_ [] HD HN
    ipureintro
    refine ⟨hr.trans (by clobbers), ?_, ?_, hm1⟩ <;> sl_simp
    · bv_omega
    · exact h14
  sl_step Hc
  rw [h14, decw_le128 (by omega)]
  sl_step Hc; sl_step Hc; sl_step Hc
  rw [ofNat_shl2]
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_acc m (by omega) $$ HD
  sl_step Hc with H0
  ihave HD := HW $$ %_ H0
  sl_step Hc
  sl_cases hz
  · sl_step Hc
    rw [hy 1 (by decide)]
    sl_regs z hz
    iapply K $$ %z [] [HD HN]
    · ipureintro; subst hz; exact Clobbers.trans hy (by unfold callerSaved; clobbers)
    unfold bnAt; isplitr; · ipureintro; exact ha
    isplitl [HD]; · iexact HD
    iexact HN
  ihave ⟨%k, %hk, HN⟩ := HN
  sl_step Hc with HN
  sl_step Hc
  rw [hy 1 (by decide)]
  sl_regs z hz
  iapply K $$ %z [] [HD HN]
  · ipureintro; subst hz; exact Clobbers.trans hy (by unfold callerSaved; clobbers)
  bn_close

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `__bn_shr1`'s inner loop (`4000aee0`): limb `m` gets bits from limb `m + 1`. -/
theorem shr_inner :
    ⊢ textCode -∗ shrLp x f Φ -∗ bnK x f (x 10) Φ -∗ ∀ n m y,
      ⌜shrRegs x n y ∧ y 15 = x 10 + BitVec.ofNat 64 (4 * m) ∧ y 14 = BitVec.ofNat 64 (m + 1) ∧ m + 1 < n⌝ -∗
      limbs (x 10) -∗ cnt (x 10) -∗ WP (AExpr.run ⟨&__bn_shr1+0x1c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc W
  iloeb as IH
  iintro K %n %m %y %⟨hr, h15, h14, hm⟩ HD HN
  have hy0 : y 0 = 0 := (hr.1 0 (by decide)).trans hx0
  have ⟨hy, h10, h11, hn⟩ := hr
  have e4 : x 10 + BitVec.ofNat 64 (4 * m) + 4#64 = x 10 + BitVec.ofNat 64 (4 * (m + 1)) := by bv_omega
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_acc (m + 1) (by omega) $$ HD
  sl_step Hc with H0
  ihave HD := HW $$ %_ H0
  iterate 4 sl_step Hc
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_acc m (by omega) $$ HD
  sl_step Hc with H0
  ihave HD := HW $$ %_ H0
  sl_step Hc
  rw [h14, incw_le128 (by omega)]
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_acc (m + 1) (by omega) $$ HD
  sl_step Hc with H0
  ihave HD := HW $$ %_ H0
  sl_step Hc
  rw [h11, slt_ofNat (by omega) (by omega : n ≤ 1000)]
  sl_cases hlt
  · iapply IH $$ W K %n %(m + 1) %_ [] HD HN
    ipureintro
    simp at hlt
    refine ⟨hr.trans (by clobbers), ?_, ?_, hlt⟩ <;> sl_simp
    rw [h15, e4]
  simp at hlt
  iapply (shr_af04 hx0 ha) $$ Hc W K %n %(m + 1) %_ [] HD HN
  ipureintro
  refine ⟨hr.trans (by clobbers), ?_, ?_, by omega⟩ <;> sl_simp
  rw [h15, e4]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `__bn_shr1`'s outer loop (`4000aed4`). -/
theorem shr_loop : ⊢ textCode -∗ shrLp x f Φ := by
  iintro #Hc
  iloeb as IH
  iintro K %n %j %y %⟨hr, h15, h14, hj⟩ HD HN
  have hy0 : y 0 = 0 := (hr.1 0 (by decide)).trans hx0
  have ⟨hy, h10, h11, hn⟩ := hr
  sl_step Hc
  rw [h14, incw_le128 (by omega)]
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_acc j (by omega) $$ HD
  sl_step Hc with H0
  ihave HD := HW $$ %_ H0
  sl_step Hc
  rw [h11, slt_ofNat (by omega) (by omega : n ≤ 1000)]
  sl_cases hge
  · simp at hge
    iapply (shr_af04 hx0 ha) $$ Hc IH K %n %j %_ [] HD HN
    ipureintro
    refine ⟨hr.trans (by clobbers), ?_, ?_, hj⟩ <;> sl_simp
    exact h15
  simp at hge
  iapply (shr_inner hx0 ha) $$ Hc IH K %n %j %_ [] HD HN
  ipureintro
  refine ⟨hr.trans (by clobbers), ?_, ?_, hge⟩ <;> sl_simp
  exact h15

end shr1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `__bn_shr1(a)` (`4000aec4`): `a >>= 1`. -/
theorem bn_shr1_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ bnAt (x 10) -∗ bnK x f (x 10) Φ -∗ WP (AExpr.run ⟨&__bn_shr1#64, x, f⟩) {{ Φ }} := by
  iintro #Hc ⟨%ha, HD, ⟨%k, %hk, HN⟩⟩ K
  sl_step Hc with HN
  rw [sext32_le128 hk]
  sl_step Hc; sl_step Hc; sl_step Hc
  rw [slt0_ofNat hk]
  sl_cases hz
  · sl_step Hc
    sl_regs z hz
    iapply K $$ %z [] [HD HN]
    · ipureintro; subst hz; unfold callerSaved; clobbers
    bn_close
  simp at hz
  ihave HN := cnt_pack hk $$ HN
  iapply (shr_loop hx0 ha) $$ Hc K %k.toNat %0 %_ [] HD HN
  ipureintro
  refine ⟨⟨by unfold callerSaved; clobbers, ?_, ?_, hk⟩, ?_, ?_, by omega⟩ <;> sl_simp
  · simp
  · rfl

section sub
variable (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0)
  (ha : (x 10).toNat % 4 = 0 ∧ (x 10).toNat + 516 < 2 ^ 64)
  (hb : (x 11).toNat % 4 = 0 ∧ (x 11).toNat + 516 < 2 ^ 64)
include hx0 ha hb

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `__bn_sub`'s trim loop (`4000b09c`): drop zero top limbs from limb `j`. -/
theorem sub_trim :
    ⊢ textCode -∗ bn2K x f (x 10) (x 11) Φ -∗
      ∀ j y, ⌜Clobbers x y callerSaved ∧ y 10 = x 10 ∧
          y 15 = x 10 + BitVec.ofNat 64 (4 * j) ∧ y 14 = BitVec.ofNat 64 (j + 1) ∧ j < 128⌝ -∗
        limbs (x 10) -∗ cnt (x 10) -∗ bnAt (x 11) -∗ WP (AExpr.run ⟨&__bn_sub+0x68#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro K %j %y %⟨hy, h10, h15, h14, hj⟩ HD HN HB
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_acc j hj $$ HD
  sl_step Hc with H0
  ihave HD := HW $$ %_ H0
  sl_step Hc
  rw [h14, decw_le128 (by omega)]
  sl_step Hc; sl_step Hc
  sl_cases hz
  · ihave ⟨%k, %hk, HN⟩ := HN
    sl_step Hc with HN
    sl_step Hc; sl_step Hc
    sl_cases hj0
    · sl_step Hc
      rw [hy 1 (by decide)]
      sl_regs z hz
      iapply K $$ %z [] [HD HN] HB
      · ipureintro; subst hz; exact Clobbers.trans hy (by unfold callerSaved; clobbers)
      bn_close
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h; exact absurd rfl hj0
      · exact h
    iapply IH $$ K %(j - 1) %_ [] HD [HN] HB
    · ipureintro
      refine ⟨Clobbers.trans hy (by unfold callerSaved; clobbers), ?_⟩
      sl_simp
      refine ⟨h10, ?_, by rw [Nat.sub_add_cancel hj1], by omega⟩
      rw [h15]; bv_omega
    iapply cnt_pack (by simp; omega) $$ HN
  sl_step Hc
  rw [hy 1 (by decide)]
  sl_regs z hz
  iapply K $$ %z [] [HD HN] HB
  · ipureintro; subst hz; exact Clobbers.trans hy (by unfold callerSaved; clobbers)
  unfold bnAt; isplitr; · ipureintro; exact ha
  isplitl [HD]; · iexact HD
  iexact HN

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `__bn_sub`'s limb loop (`4000b04c`): `a[i] -= b[i] + borrow`. -/
theorem sub_loop :
    ⊢ textCode -∗ bn2K x f (x 10) (x 11) Φ -∗
      ∀ n i y, ⌜Clobbers x y callerSaved ∧ y 10 = x 10 ∧
          y 16 = x 10 + BitVec.ofNat 64 (4 * i) ∧ y 11 = x 11 + BitVec.ofNat 64 (4 * i) ∧
          y 12 = BitVec.ofNat 64 i ∧ y 14 = BitVec.ofNat 64 n ∧ i < n ∧ n ≤ 128⌝ -∗
        limbs (x 10) -∗ cnt (x 10) -∗ limbs (x 11) -∗ cnt (x 11) -∗
        WP (AExpr.run ⟨&__bn_sub+0x18#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro K %n %i %y %⟨hy, h10, h16, h11, h12, h14, hi, hn⟩ HDa HNa HDb HNb
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc; sl_step Hc
  sl_cases hge
  case' neg =>
    ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_acc (a := x 11) i (by omega) $$ HDb
    sl_step Hc with H0
    ihave HDb := HW $$ %_ H0
  all_goals
    ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_acc (a := x 10) i (by omega) $$ HDa
    sl_step Hc with H0
    ihave HDa := HW $$ %_ H0
    sl_step Hc; sl_step Hc
    rw [h12, incw_le128 (by omega)]
    iterate 3 sl_step Hc
    ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_acc (a := x 10) i (by omega) $$ HDa
    sl_step Hc with H0
    ihave HDa := HW $$ %_ H0
    sl_step Hc; sl_step Hc; sl_step Hc
    rw [h14]
    sl_cases hne
    · iapply IH $$ K %n %(i + 1) %_ [] HDa HNa HDb HNb
      ipureintro
      refine ⟨Clobbers.trans hy (by unfold callerSaved; clobbers), ?_⟩
      sl_simp
      have hi1 : i + 1 < n := by
        rcases Nat.lt_or_ge (i + 1) n with h | h
        · exact h
        · exfalso; apply hne; rw [show i + 1 = n by omega]
      refine ⟨h10, ?_, ?_, trivial, h14, hi1, hn⟩
      · rw [h16]; bv_omega
      · rw [h11]; bv_omega
    sl_step Hc
    rw [h14, ofNat_shl2]
    iterate 3 sl_step Hc
    iapply (sub_trim x f Φ hx0 ha hb) $$ Hc K %(n - 1) %_ [] HDa HNa [HDb HNb]
    · ipureintro
      refine ⟨Clobbers.trans hy (by unfold callerSaved; clobbers), ?_⟩
      sl_simp
      refine ⟨h10, ?_, by rw [Nat.sub_add_cancel (by omega)]; exact h14, by omega⟩
      rw [h10]; bv_omega
    unfold bnAt; isplitr; · ipureintro; exact hb
    isplitl [HDb]; · iexact HDb
    iexact HNb
end sub

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `__bn_sub(a, b)` (`4000b034`): `a -= b` for separate bignums. -/
theorem bn_sub_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ bnAt (x 10) -∗ bnAt (x 11) -∗ bn2K x f (x 10) (x 11) Φ -∗
      WP (AExpr.run ⟨&__bn_sub#64, x, f⟩) {{ Φ }} := by
  iintro #Hc ⟨%ha, HDa, ⟨%ka, %hka, HNa⟩⟩ ⟨%hb, HDb, ⟨%kb, %hkb, HNb⟩⟩ K
  sl_step Hc with HNa
  rw [sext32_le128 hka]
  sl_step Hc
  rw [slt0_ofNat hka]
  sl_cases hz
  · sl_step Hc
    sl_regs z hz
    iapply K $$ %z [] [HDa HNa] [HDb HNb]
    · ipureintro; subst hz; unfold callerSaved; clobbers
    · unfold bnAt; isplitr; · ipureintro; exact ha
      isplitl [HDa]; · iexact HDa
      iapply cnt_pack hka $$ HNa
    · unfold bnAt; isplitr; · ipureintro; exact hb
      isplitl [HDb]; · iexact HDb
      iapply cnt_pack hkb $$ HNb
  simp at hz
  sl_step Hc with HNb
  iterate 3 sl_step Hc
  iapply (sub_loop x f Φ hx0 ha hb) $$ Hc K %ka.toNat %0 %_ [] HDa [HNa] HDb [HNb]
  · ipureintro
    refine ⟨by unfold callerSaved; clobbers, ?_⟩
    sl_simp
    exact ⟨trivial, by simp, by simp, rfl, trivial, by omega, hka⟩
  · iapply cnt_pack hka $$ HNa
  · iapply cnt_pack hkb $$ HNb

end JuicySteak.Sep
