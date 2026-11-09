/-
The string functions of `src/libc/string.c` in separation logic.  Loops are
proved by Löb induction over an index into the owned byte ranges.  The
comparisons only describe safety (callers branch on the result).
-/
import JuicySteak.Prog.Spec
import JuicySteak.Sep.Tactic

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

omit G in
theorem setWidth_byte_inj' {b c : BitVec 8} (h : b.setWidth 64 = c.setWidth 64) : b = c := by
  bv_decide

omit G in
theorem cstr_getD_lt {s : List Byte} {i : Nat} (h0 : 0 ∉ s) (hi : i < s.length) :
    (s ++ [0]).getD i 0 ≠ 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  exact fun h => h0 (h ▸ List.getElem_mem hi)

omit G in
theorem cstr_getD_len (s : List Byte) : (s ++ [0]).getD s.length 0 = 0 := by
  simp [List.getD_eq_getElem?_getD]

omit G in
/-- A NUL inside `s ++ [0]` is the terminator. -/
theorem cstr_getD_zero {s : List Byte} {i : Nat} (h0 : 0 ∉ s) (hi : i ≤ s.length)
    (hz : (s ++ [0]).getD i 0 = 0) : i = s.length := by
  rcases Nat.lt_or_eq_of_le hi with h | h
  · exact absurd hz (cstr_getD_lt h0 h)
  · exact h

abbrev cmpRegs : List Nat := [10, 11, 12, 13, 14, 15]

/-! ## `strcmp`

```
4000d4a8: lbu  a4,0(a0)          4000d4c0: add  a3,a1,a5
          li   a5,0                        lbu  a3,0(a3)
          bnez a4,4000d4c0                 addi a5,a5,1
          j    4000d4e4                    add  a2,a0,a5
4000d4b8: lbu  a4,0(a2)                    beq  a3,a4,4000d4b8
          beqz a4,4000d4e0                 sext.w a0,a4; subw a0,a0,a3; ret
4000d4e0: add  a1,a1,a5
4000d4e4: lbu  a3,0(a1); li a0,0; subw a0,a0,a3; ret
```
-/

theorem strcmp_loop (x f : Nat → BitVec 64) (dqa dqb : DFrac) (pa pb : Perm) (hra : pa.r = true)
    (hrb : pb.r = true) (sa sb : List Byte) (h0a : 0 ∉ sa) (hx0 : x 0 = 0)
    (Φ : Byte → IP) :
    ⊢ textCode -∗
      (bytesQ (x 10) dqa pa (sa ++ [0]) -∗ bytesQ (x 11) dqb pb (sb ++ [0]) -∗
        ∀ x', ⌜Clobbers x x' cmpRegs⌝ -∗ WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      ∀ i y, ⌜Clobbers x y cmpRegs ∧ y 10 = x 10 ∧ y 11 = x 11 ∧
          y 14 = BitVec.setWidth 64 ((sa ++ [0]).getD i 0) ∧ y 15 = BitVec.ofNat 64 i ∧
          i < sa.length ∧ i ≤ sb.length⌝ -∗
        bytesQ (x 10) dqa pa (sa ++ [0]) -∗ bytesQ (x 11) dqb pb (sb ++ [0]) -∗
        WP (AExpr.run ⟨&strcmp+0x18#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro K %i %y %⟨hy, h10, h11, h14, h15, hi1, hi2⟩ HA HB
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
      ipureintro; exact Clobbers.trans hy (by clobbers)
    · have hl : i + 1 < sa.length := by
        rcases Nat.lt_or_eq_of_le (show i + 1 ≤ sa.length by omega) with h | h
        · exact h
        · exact absurd (h ▸ cstr_getD_len sa) (fun h' => hz ((setWidth_byte_eq_zero _).2 h'))
      iapply IH $$ K %(i + 1) %_ [] HA HB
      ipureintro
      refine ⟨Clobbers.trans hy (by clobbers), ?_⟩
      sl_simp
      exact ⟨h10, h11, trivial, by rw [h15]; bv_omega, by omega, by omega⟩
  · sl_step Hc; sl_step Hc; sl_step Hc
    rw [hy 1 (by decide)]
    iapply K $$ HA HB
    ipureintro; exact Clobbers.trans hy (by clobbers)

/-- `strcmp(a, b)` reads the two C strings. -/
theorem strcmp_spec (x f : Nat → BitVec 64) (dqa dqb : DFrac) (pa pb : Perm) (hra : pa.r = true)
    (hrb : pb.r = true) (sa sb : List Byte) (hx0 : x 0 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ cstrQ (x 10) dqa pa sa -∗ cstrQ (x 11) dqb pb sb -∗
      (cstrQ (x 10) dqa pa sa -∗ cstrQ (x 11) dqb pb sb -∗
        ∀ x', ⌜Clobbers x x' cmpRegs⌝ -∗ WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&strcmp#64, x, f⟩) {{ Φ }} := by
  simp only [cstrQ]
  iintro #Hc ⟨%h0a, HA⟩ ⟨%h0b, HB⟩ K
  ihave ⟨Ha, Hw⟩ := bytesQ_read (sa ++ [0]) 0 (x 10) (by simp) $$ HA
  sl_step Hc with Ha
  ihave HA := Hw $$ Ha
  sl_step Hc; sl_step Hc
  sl_cases hz
  · have L := strcmp_loop x f dqa dqb pa pb hra hrb sa sb h0a hx0 Φ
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
    refine ⟨trivial, trivial, trivial, rfl, ?_, Nat.zero_le _⟩
    rcases sa with _ | ⟨b, sa⟩
    · simp at hz
    · simp
  · sl_step Hc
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
    ipureintro; clobbers

/-! ## `strncmp`

```
4000d4f4: beqz a2,4000d524      4000d508: lbu  a5,0(a0)
          add  a2,a0,a2                   lbu  a4,0(a1)
          j    4000d508                   addi a0,a0,1
4000d500: beqz a5,4000d524                addi a1,a1,1
4000d504: beq  a0,a2,4000d524             beq  a5,a4,4000d500
                                          subw a0,a5,a4; ret
4000d524: li   a0,0; ret
```
-/

/-- `strncmp`'s result: `0` only if the strings agree on their first `n` bytes. -/
abbrev NcmpRes (n : Nat) (sa sb : List Byte) (r : BitVec 64) : Prop :=
  r = 0 → min n sa.length = min n sb.length

omit G in
theorem cstr_end_of_zero {s : List Byte} {i : Nat} (h0 : 0 ∉ s) (hi : i ≤ s.length)
    (hz : (s ++ [0]).getD i 0 = 0) : i = s.length := by
  rcases Nat.lt_or_eq_of_le hi with h | h
  · exact absurd hz (cstr_getD_lt h0 h)
  · exact h

theorem strncmp_loop (x f : Nat → BitVec 64) (dqa dqb : DFrac) (pa pb : Perm) (hra : pa.r = true)
    (hrb : pb.r = true) (sa sb : List Byte) (h0a : 0 ∉ sa) (h0b : 0 ∉ sb) (hx0 : x 0 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗
      (bytesQ (x 10) dqa pa (sa ++ [0]) -∗ bytesQ (x 11) dqb pb (sb ++ [0]) -∗
        ∀ x', ⌜Clobbers x x' cmpRegs ∧ NcmpRes (x 12).toNat sa sb (x' 10)⌝ -∗
          WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      ∀ i y, ⌜Clobbers x y cmpRegs ∧ y 10 = x 10 + BitVec.ofNat 64 i ∧
          y 11 = x 11 + BitVec.ofNat 64 i ∧ i ≤ sa.length ∧ i ≤ sb.length ∧ y 12 = x 10 + x 12 ∧
          i < (x 12).toNat⌝ -∗
        bytesQ (x 10) dqa pa (sa ++ [0]) -∗ bytesQ (x 11) dqb pb (sb ++ [0]) -∗
        WP (AExpr.run ⟨&strncmp+0x14#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro K %i %y %⟨hy, h10, h11, hi1, hi2, h12, hin⟩ HA HB
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  ihave ⟨Ha, Hw⟩ := bytesQ_read (sa ++ [0]) i (x 10) (by simp; omega) $$ HA
  sl_step Hc with Ha
  ihave HA := Hw $$ Ha
  ihave ⟨Hb, Hw⟩ := bytesQ_read (sb ++ [0]) i (x 11) (by simp; omega) $$ HB
  sl_step Hc with Hb
  ihave HB := Hw $$ Hb
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases heq
  · have hab := setWidth_byte_inj' heq
    sl_step Hc
    sl_cases hz
    · sl_step Hc; sl_step Hc
      rw [hy 1 (by decide)]
      iapply K $$ HA HB
      ipureintro
      refine ⟨Clobbers.trans hy (by clobbers), fun _ => ?_⟩
      have za : (sa ++ [0]).getD i 0 = 0 := (setWidth_byte_eq_zero _).1 hz
      have ea := cstr_end_of_zero h0a hi1 za
      have eb := cstr_end_of_zero h0b hi2 (hab ▸ za)
      omega
    have hia : i < sa.length := by
      rcases Nat.lt_or_eq_of_le hi1 with h | h
      · exact h
      · subst h; exact absurd ((setWidth_byte_eq_zero _).2 (cstr_getD_len sa)) hz
    have hib : i < sb.length := by
      rcases Nat.lt_or_eq_of_le hi2 with h | h
      · exact h
      · subst h; exact absurd (hab.trans (cstr_getD_len sb)) (cstr_getD_lt h0a hia)
    sl_step Hc
    sl_cases he
    · sl_step Hc; sl_step Hc
      rw [hy 1 (by decide)]
      iapply K $$ HA HB
      ipureintro
      refine ⟨Clobbers.trans hy (by clobbers), fun _ => ?_⟩
      have : i + 1 = (x 12).toNat := by
        simp only [h10, h12] at he
        have := (x 12).isLt
        have h' : BitVec.ofNat 64 (i + 1) = x 12 := by
          rw [show x 10 + BitVec.ofNat 64 i + 1#64 = x 10 + BitVec.ofNat 64 (i + 1) by bv_omega] at he
          exact (BitVec.add_right_inj _).1 he
        rw [← h']; simp; omega
      omega
    iapply IH $$ K %(i + 1) %_ [] HA HB
    ipureintro
    refine ⟨Clobbers.trans hy (by clobbers), ?_⟩
    sl_simp
    refine ⟨by rw [h10]; bv_omega, by rw [h11]; bv_omega, by omega, by omega, h12, ?_⟩
    rcases Nat.lt_or_ge (i + 1) (x 12).toNat with h | h
    · exact h
    exfalso; apply he; rw [h10, h12]
    have : i + 1 = (x 12).toNat := by omega
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  · sl_step Hc; sl_step Hc
    rw [hy 1 (by decide)]
    iapply K $$ HA HB
    ipureintro
    refine ⟨Clobbers.trans hy (by clobbers), fun h => absurd h ?_⟩
    sl_simp
    generalize (sa ++ [0]).getD i 0 = a at heq ⊢
    generalize (sb ++ [0]).getD i 0 = b at heq ⊢
    bv_decide

/-- `strncmp(a, b, n)` reads (prefixes of) the two C strings; it returns `0` only if they
agree on their first `n` bytes. -/
theorem strncmp_spec (x f : Nat → BitVec 64) (dqa dqb : DFrac) (pa pb : Perm) (hra : pa.r = true)
    (hrb : pb.r = true) (sa sb : List Byte) (hx0 : x 0 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ cstrQ (x 10) dqa pa sa -∗ cstrQ (x 11) dqb pb sb -∗
      (cstrQ (x 10) dqa pa sa -∗ cstrQ (x 11) dqb pb sb -∗
        ∀ x', ⌜Clobbers x x' cmpRegs ∧ NcmpRes (x 12).toNat sa sb (x' 10)⌝ -∗
          WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&strncmp#64, x, f⟩) {{ Φ }} := by
  simp only [cstrQ]
  iintro #Hc ⟨%h0a, HA⟩ ⟨%h0b, HB⟩ K
  sl_step Hc
  sl_cases hn
  · sl_step Hc; sl_step Hc
    iapply K $$ [HA] [HB]
    · isplitr
      · ipureintro; exact h0a
      · iexact HA
    · isplitr
      · ipureintro; exact h0b
      · iexact HB
    ipureintro
    refine ⟨by clobbers, fun _ => ?_⟩
    have : (x 12).toNat = 0 := by rw [show x 12 = 0 by simpa [hx0] using hn]; rfl
    omega
  sl_step Hc; sl_step Hc
  have L := strncmp_loop x f dqa dqb pa pb hra hrb sa sb h0a h0b hx0 Φ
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
  refine ⟨trivial, trivial, Nat.zero_le _, Nat.zero_le _, ?_, ?_⟩
  · bv_omega
  · have : x 12 ≠ 0 := by simpa [hx0] using hn
    have := (BitVec.toNat_ne_iff_ne).2 this
    simp at this; omega

/-! ## `memcmp`

```
4000d444: beqz a2,4000d478      4000d454: lbu  a4,0(a0)
          add  a2,a0,a2                   lbu  a5,0(a1)
          j    4000d454                   addi a0,a0,1
4000d450: beq  a0,a2,4000d478             addi a1,a1,1
                                          beq  a4,a5,4000d450
          li a0,1; bgeu a4,a5,4000d47c; li a0,-1; ret
4000d478: li   a0,0
4000d47c: ret
```
-/

theorem memcmp_loop (x f : Nat → BitVec 64) (dqa dqb : DFrac) (pa pb : Perm) (hra : pa.r = true)
    (hrb : pb.r = true) (sa sb : List Byte) (ha : (x 12).toNat ≤ sa.length)
    (hb : (x 12).toNat ≤ sb.length) (hx0 : x 0 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗
      (bytesQ (x 10) dqa pa sa -∗ bytesQ (x 11) dqb pb sb -∗
        ∀ x', ⌜Clobbers x x' cmpRegs⌝ -∗ WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      ∀ i y, ⌜Clobbers x y cmpRegs ∧ y 10 = x 10 + BitVec.ofNat 64 i ∧
          y 11 = x 11 + BitVec.ofNat 64 i ∧ y 12 = x 10 + x 12 ∧ i < (x 12).toNat⌝ -∗
        bytesQ (x 10) dqa pa sa -∗ bytesQ (x 11) dqb pb sb -∗
        WP (AExpr.run ⟨&memcmp+0x10#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro K %i %y %⟨hy, h10, h11, h12, hi⟩ HA HB
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  ihave ⟨Ha, Hw⟩ := bytesQ_read sa i (x 10) (by omega) $$ HA
  sl_step Hc with Ha
  ihave HA := Hw $$ Ha
  ihave ⟨Hb, Hw⟩ := bytesQ_read sb i (x 11) (by omega) $$ HB
  sl_step Hc with Hb
  ihave HB := Hw $$ Hb
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases heq
  · sl_step Hc
    sl_cases he
    · sl_step Hc; sl_step Hc
      rw [hy 1 (by decide)]
      iapply K $$ HA HB
      ipureintro; exact Clobbers.trans hy (by clobbers)
    iapply IH $$ K %(i + 1) %_ [] HA HB
    ipureintro
    refine ⟨Clobbers.trans hy (by clobbers), ?_⟩
    sl_simp
    rw [h10, h12] at he
    exact ⟨by rw [h10]; bv_omega, by rw [h11]; bv_omega, h12, by bv_omega⟩
  · sl_step Hc; sl_step Hc
    sl_cases hge
    · sl_step Hc
      rw [hy 1 (by decide)]
      iapply K $$ HA HB
      ipureintro; exact Clobbers.trans hy (by clobbers)
    · sl_step Hc; sl_step Hc
      rw [hy 1 (by decide)]
      iapply K $$ HA HB
      ipureintro; exact Clobbers.trans hy (by clobbers)

/-- `memcmp(a, b, n)` reads `n` bytes of each range. -/
theorem memcmp_spec (x f : Nat → BitVec 64) (dqa dqb : DFrac) (pa pb : Perm) (hra : pa.r = true)
    (hrb : pb.r = true) (sa sb : List Byte) (ha : (x 12).toNat ≤ sa.length)
    (hb : (x 12).toNat ≤ sb.length) (hx0 : x 0 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ bytesQ (x 10) dqa pa sa -∗ bytesQ (x 11) dqb pb sb -∗
      (bytesQ (x 10) dqa pa sa -∗ bytesQ (x 11) dqb pb sb -∗
        ∀ x', ⌜Clobbers x x' cmpRegs⌝ -∗ WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&memcmp#64, x, f⟩) {{ Φ }} := by
  iintro #Hc HA HB K
  sl_step Hc
  sl_cases hn
  · sl_step Hc; sl_step Hc
    iapply K $$ HA HB
    ipureintro; clobbers
  sl_step Hc; sl_step Hc
  have L := memcmp_loop x f dqa dqb pa pb hra hrb sa sb ha hb hx0 Φ
  simp only [BitVec.reduceNot] at L
  iapply L $$ Hc K %0 %_ [] HA HB
  ipureintro
  refine ⟨by clobbers, ?_⟩
  sl_simp
  exact ⟨trivial, trivial, trivial, by bv_omega⟩

/-! ## `memmove`

```
4000d3d8: sub  a3,a0,a1            4000d3f0: lbu  a3,0(a5)
          mv   a5,a1                         addi a5,a5,1
          mv   a4,a0                         addi a4,a4,1
          bltu a3,a2,4000d408                sb   a3,-1(a4)
          beqz a2,4000d420                   bne  a5,a2,4000d3f0
          add  a2,a1,a2                      ret
4000d408: addi a2,a2,-1; add a5,a1,a2; lbu a4,0(a5); add a5,a0,a2; sb a4,0(a5)
          bnez a2,4000d408
4000d420: ret
```
-/

abbrev mvRegs : List Nat := [12, 13, 14, 15]

omit G in
@[simp] theorem extract_setWidth_byte (b : Byte) : BitVec.extractLsb' 0 8 (BitVec.setWidth 64 b) = b := by
  bv_decide

omit G in
theorem mix_fwd (sb db : List Byte) (hl : sb.length = db.length) (i : Nat) (h : i < sb.length) :
    (sb.take i ++ db.drop i).set i (sb.getD i 0) = sb.take (i + 1) ++ db.drop (i + 1) := by
  have m1 : min i sb.length = i := Nat.min_eq_left (by omega)
  have m2 : min (i + 1) sb.length = i + 1 := Nat.min_eq_left (by omega)
  apply List.ext_getElem (by simp; omega)
  intro k h1 h2
  simp only [List.getElem_set, List.getElem_append, List.length_take, List.getElem_take,
    List.getElem_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some, m1, m2]
  by_cases hk : i = k
  · subst hk; simp
  · simp only [hk, if_false]
    by_cases hk' : k < i
    · simp [hk', show k < i + 1 by omega]
    · simp [hk', show ¬ k < i + 1 by omega]
      congr 1; omega

omit G in
theorem mix_bwd (sb db : List Byte) (hl : sb.length = db.length) (j : Nat) (h : j < sb.length) :
    (db.take (j + 1) ++ sb.drop (j + 1)).set j (sb.getD j 0) = db.take j ++ sb.drop j := by
  have m1 : min j db.length = j := Nat.min_eq_left (by omega)
  have m2 : min (j + 1) db.length = j + 1 := Nat.min_eq_left (by omega)
  apply List.ext_getElem (by simp; omega)
  intro k h1 h2
  simp only [List.getElem_set, List.getElem_append, List.length_take, List.getElem_take,
    List.getElem_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some, m1, m2]
  by_cases hk : j = k
  · subst hk; simp
  · simp only [hk, if_false]
    by_cases hk' : k < j
    · simp [hk', show k < j + 1 by omega]
    · simp [hk', show ¬ k < j + 1 by omega]
      congr 1; omega

theorem memmove_fwd (x f : Nat → BitVec 64) (dq : DFrac) (ps pd : Perm) (hsr : ps.r = true)
    (hdr : pd.r = true) (hdw : pd.w = true) (sb db : List Byte) (hl : sb.length = db.length)
    (hlen : sb.length < 2 ^ 64) (h12 : x 12 = BitVec.ofNat 64 sb.length) (hx0 : x 0 = 0)
    (Φ : Byte → IP) :
    ⊢ textCode -∗
      (bytesQ (x 11) dq ps sb -∗ bytesAt (x 10) pd sb -∗
        ∀ x', ⌜Clobbers x x' mvRegs⌝ -∗ WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      ∀ i y ds, ⌜Clobbers x y mvRegs ∧ y 15 = x 11 + BitVec.ofNat 64 i ∧
          y 14 = x 10 + BitVec.ofNat 64 i ∧ y 12 = x 11 + x 12 ∧ i < sb.length ∧
          ds = sb.take i ++ db.drop i⌝ -∗
        bytesQ (x 11) dq ps sb -∗ bytesAt (x 10) pd ds -∗
        WP (AExpr.run ⟨&memmove+0x18#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro K %i %y %ds %⟨hy, h15, h14, h12', hi, hds⟩ HS HD
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hdl : i < ds.length := by subst hds; simp; omega
  ihave ⟨Hs, Hw⟩ := bytesQ_read sb i (x 11) hi $$ HS
  sl_step Hc with Hs
  ihave HS := Hw $$ Hs
  sl_step Hc; sl_step Hc
  ihave ⟨Hd, Hw⟩ := bytesQ_write ds i (x 10) hdl $$ HD
  sl_step Hc with Hd
  ihave HD := Hw $$ Hd
  rw [hds, mix_fwd sb db hl i hi]
  sl_step Hc
  sl_cases hne
  · iapply IH $$ K %(i + 1) %_ %_ [] HS HD
    ipureintro
    refine ⟨Clobbers.trans hy (by clobbers), ?_⟩
    sl_simp
    rw [h15, h12', h12] at hne
    refine ⟨by rw [h15]; bv_omega, by rw [h14]; bv_omega, h12', ?_, trivial⟩
    bv_omega
  · sl_step Hc
    simp only [Decidable.not_not] at hne
    rw [h15, h12', h12] at hne
    have : i + 1 = sb.length := by bv_omega
    rw [this, List.take_length, List.drop_eq_nil_of_le (by omega), List.append_nil, hy 1 (by decide)]
    iapply K $$ HS HD
    ipureintro; exact Clobbers.trans hy (by clobbers)

theorem memmove_bwd (x f : Nat → BitVec 64) (dq : DFrac) (ps pd : Perm) (hsr : ps.r = true)
    (hdr : pd.r = true) (hdw : pd.w = true) (sb db : List Byte) (hl : sb.length = db.length)
    (hlen : sb.length < 2 ^ 64) (hx0 : x 0 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗
      (bytesQ (x 11) dq ps sb -∗ bytesAt (x 10) pd sb -∗
        ∀ x', ⌜Clobbers x x' mvRegs⌝ -∗ WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      ∀ j y ds, ⌜Clobbers x y mvRegs ∧ y 12 = BitVec.ofNat 64 j ∧ 0 < j ∧ j ≤ sb.length ∧
          ds = db.take j ++ sb.drop j⌝ -∗
        bytesQ (x 11) dq ps sb -∗ bytesAt (x 10) pd ds -∗
        WP (AExpr.run ⟨&memmove+0x30#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro K %j %y %ds %⟨hy, h12, hj0, hj, hds⟩ HS HD
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have h10 : y 10 = x 10 := hy 10 (by decide)
  have h11 : y 11 = x 11 := hy 11 (by decide)
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hk : k < sb.length := by omega
  have hdl : k < ds.length := by subst hds; simp; omega
  sl_step Hc; sl_step Hc
  ihave ⟨Hs, Hw⟩ := bytesQ_read sb k (x 11) hk $$ HS
  sl_step Hc with Hs
  ihave HS := Hw $$ Hs
  sl_step Hc
  ihave ⟨Hd, Hw⟩ := bytesQ_write ds k (x 10) hdl $$ HD
  sl_step Hc with Hd
  ihave HD := Hw $$ Hd
  rw [hds, mix_bwd sb db hl k hk]
  sl_step Hc
  sl_cases hne
  · iapply IH $$ K %k %_ %_ [] HS HD
    ipureintro
    refine ⟨Clobbers.trans hy (by clobbers), ?_⟩
    sl_simp
    rw [h12] at hne
    refine ⟨by rw [h12]; bv_omega, by bv_omega, by omega, trivial⟩
  · sl_step Hc
    simp only [Decidable.not_not] at hne
    rw [h12] at hne
    have : k = 0 := by bv_omega
    subst this
    rw [List.take_zero, List.drop_zero, List.nil_append, hy 1 (by decide)]
    iapply K $$ HS HD
    ipureintro; exact Clobbers.trans hy (by clobbers)

/-- `memmove(dst, src, n)` with separately owned source and destination. -/
theorem memmove_spec (x f : Nat → BitVec 64) (dq : DFrac) (ps pd : Perm) (hsr : ps.r = true)
    (hdr : pd.r = true) (hdw : pd.w = true) (sb db : List Byte) (hl : sb.length = db.length)
    (hlen : sb.length < 2 ^ 64) (h12 : x 12 = BitVec.ofNat 64 sb.length) (hx0 : x 0 = 0)
    (Φ : Byte → IP) :
    ⊢ textCode -∗ bytesQ (x 11) dq ps sb -∗ bytesAt (x 10) pd db -∗
      (bytesQ (x 11) dq ps sb -∗ bytesAt (x 10) pd sb -∗
        ∀ x', ⌜Clobbers x x' mvRegs⌝ -∗ WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&memmove#64, x, f⟩) {{ Φ }} := by
  iintro #Hc HS HD K
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases hb
  · have L := memmove_bwd x f dq ps pd hsr hdr hdw sb db hl hlen hx0 Φ
    simp only [BitVec.reduceNot] at L
    rw [h12] at hb
    iapply L $$ Hc K %sb.length %_ %db [] HS [HD]
    · ipureintro
      refine ⟨by clobbers, ?_⟩
      sl_simp
      refine ⟨h12, by bv_omega, Nat.le_refl _, ?_⟩
      simp [hl]
    · iexact HD
  sl_step Hc
  sl_cases hz
  · sl_step Hc
    rw [h12] at hz
    have h0 : sb.length = 0 := by bv_omega
    have e1 := List.eq_nil_of_length_eq_zero h0
    have e2 := List.eq_nil_of_length_eq_zero (hl ▸ h0)
    subst e1 e2
    iapply K $$ HS HD
    ipureintro; clobbers
  sl_step Hc
  have L := memmove_fwd x f dq ps pd hsr hdr hdw sb db hl hlen h12 hx0 Φ
  simp only [BitVec.reduceNot] at L
  rw [h12] at hz
  iapply L $$ Hc K %0 %_ %db [] HS HD
  ipureintro
  refine ⟨by clobbers, ?_⟩
  sl_simp
  refine ⟨trivial, trivial, trivial, by bv_omega, by simp⟩

/-! ## `strcpy`

```
4000d52c: lbu  a4,0(a1)            4000d538: add  a2,a0,a5
          beqz a4,4000d55c                   addi a5,a5,1
          li   a5,0                          add  a3,a1,a5
                                             sb   a4,0(a2)
                                             lbu  a4,0(a3)
                                             bnez a4,4000d538
          add a5,a0,a5; sb zero,0(a5); ret
4000d55c: mv  a5,a0;    sb zero,0(a5); ret
```
-/

theorem strcpy_loop (x f : Nat → BitVec 64) (dq : DFrac) (ps pd : Perm) (hsr : ps.r = true)
    (hdr : pd.r = true) (hdw : pd.w = true) (s ds : List Byte) (h0 : 0 ∉ s)
    (hl : ds.length = s.length + 1) (hx0 : x 0 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗
      (bytesQ (x 11) dq ps (s ++ [0]) -∗ bytesAt (x 10) pd (s ++ [0]) -∗
        ∀ x', ⌜Clobbers x x' mvRegs⌝ -∗ WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      ∀ i y d, ⌜Clobbers x y mvRegs ∧ y 14 = BitVec.setWidth 64 ((s ++ [0]).getD i 0) ∧
          y 15 = BitVec.ofNat 64 i ∧ i < s.length ∧ d = (s ++ [0]).take i ++ ds.drop i⌝ -∗
        bytesQ (x 11) dq ps (s ++ [0]) -∗ bytesAt (x 10) pd d -∗
        WP (AExpr.run ⟨&strcpy+0xc#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro K %i %y %d %⟨hy, h14, h15, hi, hd⟩ HS HD
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have h10 : y 10 = x 10 := hy 10 (by decide)
  have h11 : y 11 = x 11 := hy 11 (by decide)
  have hl' : (s ++ [0]).length = ds.length := by simp; omega
  have hdl : i < d.length := by subst hd; simp; omega
  sl_step Hc; sl_step Hc; sl_step Hc
  ihave ⟨Hd, Hw⟩ := bytesQ_write d i (x 10) hdl $$ HD
  sl_step Hc with Hd
  ihave HD := Hw $$ Hd
  rw [h14, extract_setWidth_byte, hd, mix_fwd (s ++ [0]) ds hl' i (by simp; omega)]
  ihave ⟨Hs, Hw⟩ := bytesQ_read (s ++ [0]) (i + 1) (x 11) (by simp; omega) $$ HS
  sl_step Hc with Hs
  ihave HS := Hw $$ Hs
  sl_step Hc
  sl_cases hz
  · have hz' : (s ++ [0]).getD (i + 1) 0 ≠ 0 := fun h => hz ((setWidth_byte_eq_zero _).2 h)
    have hi1 : i + 1 < s.length := by
      rcases Nat.lt_or_eq_of_le (show i + 1 ≤ s.length by omega) with h | h
      · exact h
      · exact absurd (h ▸ cstr_getD_len s) hz'
    iapply IH $$ K %(i + 1) %_ %_ [] HS HD
    ipureintro
    refine ⟨Clobbers.trans hy (by clobbers), ?_⟩
    sl_simp
    exact ⟨trivial, by rw [h15]; bv_omega, hi1, trivial⟩
  · simp only [Decidable.not_not, setWidth_byte_eq_zero] at hz
    have hn : i + 1 = s.length := cstr_getD_zero h0 (by omega) hz
    sl_step Hc
    have hdl' : i + 1 < ((s ++ [0]).take (i + 1) ++ ds.drop (i + 1)).length := by simp; omega
    ihave ⟨Hd, Hw⟩ := bytesQ_write _ (i + 1) (x 10) hdl' $$ HD
    sl_step Hc with Hd
    ihave HD := Hw $$ Hd
    sl_step Hc
    have e : ((s ++ [0]).take (i + 1) ++ ds.drop (i + 1)).set (i + 1) 0#8 = s ++ [0] := by
      have := mix_fwd (s ++ [0]) ds hl' (i + 1) (by simp; omega)
      rw [hz] at this
      refine this.trans ?_
      rw [List.take_of_length_le (by simp; omega), List.drop_of_length_le (by omega),
        List.append_nil]
    simp only [e, hy 1 (by decide)]
    iapply K $$ HS HD
    ipureintro; exact Clobbers.trans hy (by clobbers)

/-- `strcpy(dst, src)`: `dst` has room for `src` and its terminator. -/
theorem strcpy_spec (x f : Nat → BitVec 64) (dq : DFrac) (ps pd : Perm) (hsr : ps.r = true)
    (hdr : pd.r = true) (hdw : pd.w = true) (s ds : List Byte)
    (hl : ds.length = s.length + 1) (hx0 : x 0 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ cstrQ (x 11) dq ps s -∗ bytesAt (x 10) pd ds -∗
      (cstrQ (x 11) dq ps s -∗ bytesAt (x 10) pd (s ++ [0]) -∗
        ∀ x', ⌜Clobbers x x' mvRegs⌝ -∗ WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&strcpy#64, x, f⟩) {{ Φ }} := by
  simp only [cstrQ]
  iintro #Hc ⟨%h0, HS⟩ HD K
  ihave ⟨Hs, Hw⟩ := bytesQ_read (s ++ [0]) 0 (x 11) (by simp) $$ HS
  sl_step Hc with Hs
  ihave HS := Hw $$ Hs
  sl_step Hc
  sl_cases hz
  · simp only [setWidth_byte_eq_zero] at hz
    have hn : 0 = s.length := cstr_getD_zero h0 (Nat.zero_le _) hz
    sl_step Hc
    ihave ⟨Hd, Hw⟩ := bytesQ_write ds 0 (x 10) (by omega) $$ HD
    sl_step Hc with Hd
    ihave HD := Hw $$ Hd
    sl_step Hc
    have e1 := List.eq_nil_of_length_eq_zero hn.symm
    subst e1
    rcases ds with _ | ⟨c, _ | ⟨c', ds⟩⟩
    · simp at hl
    rotate_left; · simp at hl
    simp only [List.set_cons_zero, List.nil_append]
    iapply K $$ [HS] HD
    · isplitr
      · ipureintro; exact h0
      · iexact HS
    ipureintro; clobbers
  sl_step Hc
  have hs : 0 < s.length := by
    rcases s with _ | ⟨b, s⟩
    · simp at hz
    · simp
  have L := strcpy_loop x f dq ps pd hsr hdr hdw s ds h0 hl hx0 Φ
  simp only [BitVec.reduceNot] at L
  iapply L $$ Hc [K] %0 %_ %ds [] HS HD
  · iintro HS HD
    iapply K $$ [HS] HD
    isplitr
    · ipureintro; exact h0
    · iexact HS
  ipureintro
  refine ⟨by clobbers, ?_⟩
  sl_simp
  exact ⟨trivial, rfl, hs, by simp⟩

end JuicySteak.Sep
