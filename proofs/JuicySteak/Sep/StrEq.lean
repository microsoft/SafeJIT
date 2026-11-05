/-
`strcmp` returns `0` only on equal strings (`main` relies on it to recognize its options).
-/
import JuicySteak.Sep.String

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

omit G in
theorem take_succ_eq {sa sb : List Byte} {i : Nat} (ha : i < sa.length) (hb : i < sb.length)
    (ht : sa.take i = sb.take i) (he : (sa ++ [0]).getD i 0 = (sb ++ [0]).getD i 0) :
    sa.take (i + 1) = sb.take (i + 1) := by
  rw [List.take_add_one, List.take_add_one, ht]
  congr 1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left ha,
    List.getElem?_append_left hb] at he
  simp [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb] at he ⊢
  exact he

omit G in
theorem eq_of_take_len {sa sb : List Byte} {n : Nat} (ha : sa.length = n) (hb : sb.length = n)
    (ht : sa.take n = sb.take n) : sa = sb := by
  rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at ht; exact ht

theorem strcmp_eq_loop (x f : Nat → BitVec 64) (dqa dqb : DFrac) (pa pb : Perm) (hra : pa.r = true)
    (hrb : pb.r = true) (sa sb : List Byte) (h0a : 0 ∉ sa) (h0b : 0 ∉ sb) (hx0 : x 0 = 0)
    (Φ : Byte → IP) :
    ⊢ textCode -∗
      (bytesQ (x 10) dqa pa (sa ++ [0]) -∗ bytesQ (x 11) dqb pb (sb ++ [0]) -∗
        ∀ x', ⌜Clobbers x x' cmpRegs ∧ (x' 10 = 0 → sa = sb)⌝ -∗
          WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      ∀ i y, ⌜Clobbers x y cmpRegs ∧ y 10 = x 10 ∧ y 11 = x 11 ∧
          y 14 = BitVec.setWidth 64 ((sa ++ [0]).getD i 0) ∧ y 15 = BitVec.ofNat 64 i ∧
          i < sa.length ∧ i ≤ sb.length ∧ sa.take i = sb.take i⌝ -∗
        bytesQ (x 10) dqa pa (sa ++ [0]) -∗ bytesQ (x 11) dqb pb (sb ++ [0]) -∗
        WP (AExpr.run ⟨0x4000d4c0#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro K %i %y %⟨hy, h10, h11, h14, h15, hi1, hi2, ht⟩ HA HB
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc
  simp only [h11, h15]
  ihave ⟨Hb, Hw⟩ := bytesQ_read (sb ++ [0]) i (x 11) (by simp; omega) $$ HB
  sl_step Hc with Hb
  ihave HB := Hw $$ Hb
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases heq
  · rw [h14] at heq
    have hab := setWidth_byte_inj' heq
    have hib : i < sb.length := by
      rcases Nat.lt_or_eq_of_le hi2 with h | h
      · exact h
      · subst h; exact absurd (hab.symm.trans (cstr_getD_len sb)) (cstr_getD_lt h0a hi1)
    have ht' := take_succ_eq hi1 hib ht hab.symm
    try simp only [h10]
    ihave ⟨Ha, Hw⟩ := bytesQ_read (sa ++ [0]) (i + 1) (x 10) (by simp; omega) $$ HA
    sl_step Hc with Ha
    ihave HA := Hw $$ Ha
    sl_step Hc
    sl_cases hz
    · have hl := cstr_getD_zero h0a (by omega) ((setWidth_byte_eq_zero _).1 hz)
      sl_step Hc
      ihave ⟨Hb, Hw⟩ := bytesQ_read (sb ++ [0]) (i + 1) (x 11) (by simp; omega) $$ HB
      sl_step Hc with Hb
      ihave HB := Hw $$ Hb
      sl_step Hc; sl_step Hc; sl_step Hc
      rw [hy 1 (by decide)]
      iapply K $$ HA HB
      ipureintro
      refine ⟨Clobbers.trans hy (by clobbers), fun h => ?_⟩
      have hzb : (sb ++ [0]).getD (i + 1) 0 = 0 := by
        sl_simp at h
        generalize (sb ++ [0]).getD (i + 1) 0 = b at h ⊢
        bv_decide
      have hlb := cstr_getD_zero h0b (by omega) hzb
      exact eq_of_take_len hl.symm hlb.symm ht'
    · have hl : i + 1 < sa.length := by
        rcases Nat.lt_or_eq_of_le (show i + 1 ≤ sa.length by omega) with h | h
        · exact h
        · exact absurd (h ▸ cstr_getD_len sa) (fun h' => hz ((setWidth_byte_eq_zero _).2 h'))
      iapply IH $$ K %(i + 1) %_ [] HA HB
      ipureintro
      refine ⟨Clobbers.trans hy (by clobbers), ?_⟩
      sl_simp
      exact ⟨h10, h11, trivial, by rw [h15]; bv_omega, by omega, by omega, ht'⟩
  · sl_step Hc; sl_step Hc; sl_step Hc
    rw [hy 1 (by decide)]
    iapply K $$ HA HB
    ipureintro
    refine ⟨Clobbers.trans hy (by clobbers), fun h => absurd h ?_⟩
    sl_simp
    rw [h14] at heq ⊢
    clear h
    generalize (sa ++ [0]).getD i 0 = a at heq ⊢
    generalize (sb ++ [0]).getD i 0 = b at heq ⊢
    bv_decide

/-- `strcmp(a, b)` reads the two C strings and returns `0` only if they are equal. -/
theorem strcmp_eq_spec (x f : Nat → BitVec 64) (dqa dqb : DFrac) (pa pb : Perm) (hra : pa.r = true)
    (hrb : pb.r = true) (sa sb : List Byte) (hx0 : x 0 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ cstrQ (x 10) dqa pa sa -∗ cstrQ (x 11) dqb pb sb -∗
      (cstrQ (x 10) dqa pa sa -∗ cstrQ (x 11) dqb pb sb -∗
        ∀ x', ⌜Clobbers x x' cmpRegs ∧ (x' 10 = 0 → sa = sb)⌝ -∗
          WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x4000d4a8#64, x, f⟩) {{ Φ }} := by
  simp only [cstrQ]
  iintro #Hc ⟨%h0a, HA⟩ ⟨%h0b, HB⟩ K
  ihave ⟨Ha, Hw⟩ := bytesQ_read (sa ++ [0]) 0 (x 10) (by simp) $$ HA
  sl_step Hc with Ha
  ihave HA := Hw $$ Ha
  sl_step Hc; sl_step Hc
  sl_cases hz
  · have L := strcmp_eq_loop x f dqa dqb pa pb hra hrb sa sb h0a h0b hx0 Φ
    simp only [BitVec.reduceNot] at L
    iapply L $$ Hc [K] %0 %_ [] HA HB
    · iintro HA HB
      iapply K $$ [HA] [HB]
      · isplitr
        · ipureintro; exact h0a
        · iexact HA
      · isplitr
        · ipureintro; exact h0b
        · iexact HB
    ipureintro
    refine ⟨by clobbers, ?_⟩
    sl_simp
    refine ⟨trivial, trivial, trivial, rfl, ?_, Nat.zero_le _, by simp⟩
    rcases sa with _ | ⟨b, sa⟩
    · simp at hz
    · simp
  · have ha : sa = [] := by
      rcases sa with _ | ⟨b, sa⟩
      · rfl
      · exfalso; apply hz; sl_simp
        have : b ≠ 0 := fun h => h0a (h ▸ List.mem_cons_self ..)
        simp; bv_decide
    sl_step Hc
    ihave ⟨Hb, Hw⟩ := bytesQ_read (sb ++ [0]) 0 (x 11) (by simp) $$ HB
    sl_step Hc with Hb
    ihave HB := Hw $$ Hb
    sl_step Hc; sl_step Hc; sl_step Hc
    iapply K $$ [HA] [HB]
    · isplitr
      · ipureintro; exact h0a
      · iexact HA
    · isplitr
      · ipureintro; exact h0b
      · iexact HB
    ipureintro
    refine ⟨by clobbers, fun h => ?_⟩
    have hzb : (sb ++ [0]).getD 0 0 = 0 := by
      sl_simp at h
      generalize (sb ++ [0]).getD 0 0 = b at h ⊢
      bv_decide
    rw [ha]; exact (List.length_eq_zero_iff.1 (cstr_getD_zero h0b (Nat.zero_le _) hzb).symm).symm

end JuicySteak.Sep
