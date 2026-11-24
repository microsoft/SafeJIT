/-
`parse_int` and its callers `atoi` and `strtoull` (`src/libc/strtod.c`) in
separation logic.  `parse_int` reads a C string and writes `*neg`, `*ovf`,
`*end` (when `end` is non-null) and `errno`; only safety is specified.
-/
import SafeJIT.RV.Sep.Intf.Strtol
import SafeJIT.RV.Sep.Intf.String
import SafeJIT.RV.Sep.Intf.Alloc

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

set_option linter.unusedSectionVars false

theorem endIn_at {e s : Addr} {n k : Nat} {v : BitVec (8 * 8)} (hal : e.toNat % 8 = 0) (hk : k ≤ n)
    (hv : v = s + BitVec.ofNat 64 k) : ptsN e (.own 1) rwPerm 8 v ⊢ endIn e s n := by
  iintro H; iright; isplitr; · ipureintro; exact hal
  iexists k; isplitr; · ipureintro; exact hk
  rw [← hv]; iexact H

theorem endIn_null {e s : Addr} {n : Nat} (h : e = 0) : ⊢ endIn e s n := by
  iintro; ileft; ipureintro; exact h

/-- `parse_int`'s out-locations: `*neg`, `*ovf`, `*end` and `errno`. -/
abbrev pOut (x : Nat → BitVec 64) : IP := iprop(word4 (x 13) ∗ word4 (x 15) ∗ endOut (x 11) ∗ errno)

/-- `parse_int`'s outputs on return: `*end` points into the string. -/
abbrev pOutE (x : Nat → BitVec 64) (n : Nat) : IP :=
  iprop(word4 (x 13) ∗ word4 (x 15) ∗ endIn (x 11) (x 10) n ∗ errno)

section parse
variable (x f : Nat → BitVec 64) (dq : DFrac) (ps : Perm) (str : List Byte) (Φ : Byte → IP)

/-- The return continuation of `parse_int`. -/
abbrev pK : IP :=
  iprop(bytesQ (x 10) dq ps (str ++ [0]) -∗ pOutE x str.length -∗
    ∀ x', ⌜Clobbers x x' callerSaved⌝ -∗
      WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

/-- The common register facts inside `parse_int`. -/
def pRegs (y : Nat → BitVec 64) : Prop :=
  Clobbers x y callerSaved ∧ y 11 = x 11 ∧ y 15 = x 15 ∧ y 30 = x 10

/-- The digit loop at `4000d5c8`, at index `j` of the string. -/
abbrev pLoop : IP :=
  iprop(pK x f dq ps str Φ -∗ ∀ j y, ⌜pRegs x y ∧ y 17 = x 10 + BitVec.ofNat 64 j ∧ y 28 = 25#64 ∧
      y 29 = 9#64 ∧ j ≤ str.length⌝ -∗
    bytesQ (x 10) dq ps (str ++ [0]) -∗ pOut x -∗ WP (AExpr.run ⟨&parse_int+0x60#64, y, f⟩) {{ Φ }})

/-- A point of `parse_int` before the digit loop, with `t1` at index `j`. -/
abbrev pAt (pc : BitVec 64) : IP :=
  iprop(pK x f dq ps str Φ -∗ ∀ j y, ⌜pRegs x y ∧ y 6 = x 10 + BitVec.ofNat 64 j ∧ j ≤ str.length⌝ -∗
    bytesQ (x 10) dq ps (str ++ [0]) -∗ pOut x -∗ WP (AExpr.run ⟨pc, y, f⟩) {{ Φ }})

variable {x f dq ps str Φ}

omit G in
theorem pRegs.trans {y z : Nat → BitVec 64} (h : pRegs x y) (hc : Clobbers y z callerSaved)
    (h11 : z 11 = y 11) (h15 : z 15 = y 15) (h30 : z 30 = y 30) : pRegs x z :=
  ⟨h.1.trans hc, h11.trans h.2.1, h15.trans h.2.2.1, h30.trans h.2.2.2⟩

variable (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hal13 : (x 13).toNat % 4 = 0)
  (hal15 : (x 15).toNat % 4 = 0) (hr : ps.r = true)
include hx0 hgp hal13 hal15 hr

/-- `4000d5f0`: report overflow through `errno`, return. -/
theorem parse_tail :
    ⊢ textCode -∗ pK x f dq ps str Φ -∗ ∀ y, ⌜pRegs x y⌝ -∗
      bytesQ (x 10) dq ps (str ++ [0]) -∗ pOutE x str.length -∗ WP (AExpr.run ⟨&parse_int+0x88#64, y, f⟩) {{ Φ }} := by
  iintro #Hc K %y %⟨hy, h11, h15, h30⟩ HS ⟨H13, ⟨%w, H15⟩, HE, Herr⟩
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy 3 (by decide)).trans hgp
  have hy1 : y 1 = x 1 := hy 1 (by decide)
  sl_step Hc
  sl_step Hc
  sl_cases hz
  · sl_step Hc
    ihave Herr := errno_open $$ Herr
    icases Herr with ⟨%e, Herr⟩
    sl_step Hc with Herr
    ihave Herr := errno_intro $$ Herr
    sl_step Hc; sl_step Hc
    rw [hy1]
    iapply K $$ HS [H13 H15 HE Herr]
    · pout_close
    ipureintro; exact hy.trans (by unfold callerSaved; clobbers)
  · sl_step Hc
    rw [hy1]
    iapply K $$ HS [H13 H15 HE Herr]
    · pout_close
    ipureintro; exact hy.trans (by unfold callerSaved; clobbers)

/-- `4000d5e4`: store `*end` (if non-null), then the tail. -/
theorem parse_exit :
    ⊢ textCode -∗ pK x f dq ps str Φ -∗ ∀ j y,
      ⌜pRegs x y ∧ y 17 = x 10 + BitVec.ofNat 64 j ∧ j ≤ str.length⌝ -∗
      bytesQ (x 10) dq ps (str ++ [0]) -∗ pOut x -∗ WP (AExpr.run ⟨&parse_int+0x7c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc K %j %y %⟨⟨hy, h11, h15, h30⟩, h17, hj⟩ HS ⟨H13, H15, HE, Herr⟩
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have T := parse_tail (f := f) (str := str) (dq := dq) (Φ := Φ) hx0 hgp hal13 hal15 hr
  sl_step Hc
  sl_cases hz
  · ihave HE : endIn (x 11) (x 10) str.length $$ []
    · ileft; ipureintro; rw [← h11]; simpa using hz
    iapply T $$ Hc K %y [] HS [H13 H15 HE Herr]
    · ipureintro; exact ⟨hy, h11, h15, h30⟩
    · pout_close
  icases HE with (%h0 | ⟨%hal8, %w8, HW⟩)
  · exact (hz (h11.trans h0)).elim
  sl_step Hc
  sl_cases he
  · sl_step Hc
    sl_step Hc
    ihave HE := endIn_at (s := x 10) (n := str.length) (k := 0) hal8 (Nat.zero_le _)
      (by sl_simp; first | exact h30 | (rw [h30]; bv_omega)) $$ HW
    sl_step Hc
    iapply T $$ Hc K %_ [] HS [H13 H15 HE Herr]
    · ipureintro; pregs
    · pout_close
  · sl_step Hc
    ihave HE := endIn_at (s := x 10) (n := str.length) (k := j) hal8 hj
      (by sl_simp; rw [h17]) $$ HW
    iapply T $$ Hc K %_ [] HS [H13 H15 HE Herr]
    · ipureintro; pregs
    · pout_close

/-- `4000d640`: accumulate a digit (or flag overflow), then loop. -/
theorem parse_digit :
    ⊢ textCode -∗ □ pLoop x f dq ps str Φ -∗ pK x f dq ps str Φ -∗ ∀ j y,
      ⌜pRegs x y ∧ y 17 = x 10 + BitVec.ofNat 64 j ∧ y 28 = 25#64 ∧ y 29 = 9#64 ∧ j < str.length⌝ -∗
      bytesQ (x 10) dq ps (str ++ [0]) -∗ pOut x -∗ WP (AExpr.run ⟨&parse_int+0xd8#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #L K %j %y %⟨⟨hy, h11, h15, h30⟩, h17, h28, h29, hj⟩ HS ⟨H13, ⟨%w, H15⟩, HE, Herr⟩
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc
  sl_cases hb
  · iapply (parse_exit (f := f) (str := str) (dq := dq) (Φ := Φ) hx0 hgp hal13 hal15 hr) $$
      Hc K %j %y [] HS [H13 H15 HE Herr]
    · ipureintro; exact ⟨⟨hy, h11, h15, h30⟩, h17, by omega⟩
    · pout_close
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases ho
  · sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
    iapply L $$ K %(j + 1) %_ [] HS [H13 H15 HE Herr]
    · ipureintro
      refine ⟨by pregs, ?_⟩
      sl_simp
      exact ⟨by rw [h17]; bv_omega, h28, h29, hj⟩
    · pout_close
  · sl_step Hc with H15
    sl_step Hc; sl_step Hc
    iapply L $$ K %(j + 1) %_ [] HS [H13 H15 HE Herr]
    · ipureintro
      refine ⟨by pregs, ?_⟩
      sl_simp
      exact ⟨by rw [h17]; bv_omega, h28, h29, hj⟩
    · pout_close

/-- The digit loop at `4000d5c8`. -/
theorem parse_loop : ⊢ textCode -∗ pLoop x f dq ps str Φ := by
  iintro #Hc
  iloeb as IH
  iintro K %j %y %⟨⟨hy, h11, h15, h30⟩, h17, h28, h29, hj⟩ HS HO
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have D := parse_digit (f := f) (str := str) (dq := dq) (Φ := Φ) hx0 hgp hal13 hal15 hr
  ihave ⟨Hb, Hw⟩ := bytesQ_read (str ++ [0]) j (x 10) (by simp; omega) $$ HS
  sl_step Hc with Hb
  ihave HS := Hw $$ Hb
  sl_step Hc; sl_step Hc
  sl_cases hpc
  · have hjl : j < str.length := by cstr_lt
    iapply D $$ Hc IH K %j %_ [] HS HO
    ipureintro
    refine ⟨?_, ?_, ?_, ?_, hjl⟩
    · pregs
    all_goals sl_simp; assumption
  sl_step Hc; sl_step Hc
  sl_cases hpc
  · have hjl : j < str.length := by cstr_lt
    sl_step Hc; sl_step Hc
    iapply D $$ Hc IH K %j %_ [] HS HO
    ipureintro
    refine ⟨?_, ?_, ?_, ?_, hjl⟩
    · pregs
    all_goals sl_simp; assumption
  sl_step Hc; sl_step Hc
  sl_cases hpc
  · have hjl : j < str.length := by cstr_lt
    sl_step Hc
    iapply D $$ Hc IH K %j %_ [] HS HO
    ipureintro
    refine ⟨?_, ?_, ?_, ?_, hjl⟩
    · pregs
    all_goals sl_simp; assumption
  iapply (parse_exit (f := f) (str := str) (dq := dq) (Φ := Φ) hx0 hgp hal13 hal15 hr) $$
    Hc K %j %_ [] HS HO
  ipureintro
  refine ⟨by pregs, ?_, hj⟩
  sl_simp; exact h17

/-- `4000d5b4`: initialise the digit loop. -/
theorem parse_digits : ⊢ textCode -∗ pAt x f dq ps str Φ &parse_int+0x4c#64 := by
  iintro #Hc K %j %y %⟨⟨hy, h11, h15, h30⟩, h6, hj⟩ HS HO
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  iapply (parse_loop (f := f) (str := str) (dq := dq) (Φ := Φ) hx0 hgp hal13 hal15 hr) $$
    Hc K %j %_ [] HS HO
  ipureintro
  refine ⟨by pregs, ?_⟩
  sl_simp
  exact ⟨h6, trivial, trivial, hj⟩

/-- `4000d6a4`: base 16 skips a `0x` prefix followed by a hex digit. -/
theorem parse_hex : ⊢ textCode -∗ pAt x f dq ps str Φ &parse_int+0x13c#64 := by
  iintro #Hc K %j %y %⟨⟨hy, h11, h15, h30⟩, h6, hj⟩ HS HO
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have D := parse_digits (f := f) (str := str) (dq := dq) (Φ := Φ) hx0 hgp hal13 hal15 hr
  pread j
  sl_step Hc; sl_step Hc
  sl_cases hpc
  · pdigits j
  have hj1 : j < str.length := by cstr_lt
  pread (j + 1)
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases hpc
  · pdigits j
  have hj2 : j + 1 < str.length := by cstr_lt (j + 1)
  pread (j + 2)
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases hpc
  · pdigits j
  iterate 8 sl_step Hc
  sl_cases hpc
  · sl_step Hc; sl_step Hc; sl_step Hc
    pdigits (j + 2)
  sl_step Hc
  pdigits j

/-- `4000d610`: an explicit base; `EINVAL` unless it is 16 or in `[2, 36]`. -/
theorem parse_base : ⊢ textCode -∗ pAt x f dq ps str Φ &parse_int+0xa8#64 := by
  iintro #Hc K %j %y %⟨⟨hy, h11, h15, h30⟩, h6, hj⟩ HS ⟨H13, H15, HE, Herr⟩
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy 3 (by decide)).trans hgp
  have hy1 : y 1 = x 1 := hy 1 (by decide)
  have D := parse_digits (f := f) (str := str) (dq := dq) (Φ := Φ) hx0 hgp hal13 hal15 hr
  sl_step Hc; sl_step Hc
  sl_cases hpc
  · iapply (parse_hex (f := f) (str := str) (dq := dq) (Φ := Φ) hx0 hgp hal13 hal15 hr) $$
      Hc K %j %_ [] HS [H13 H15 HE Herr]
    · ipureintro; exact ⟨by pregs, by sl_simp; exact h6, hj⟩
    · pout_close
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases hpc
  · iapply D $$ Hc K %j %_ [] HS [H13 H15 HE Herr]
    · ipureintro; exact ⟨by pregs, by sl_simp; exact h6, hj⟩
    · pout_close
  sl_step Hc
  ihave Herr := errno_open $$ Herr
  icases Herr with ⟨%e, Herr⟩
  sl_step Hc with Herr
  ihave Herr := errno_intro $$ Herr
  sl_step Hc
  sl_cases hz
  · sl_step Hc; sl_step Hc
    rw [hy1]
    ihave HE : endIn (x 11) (x 10) str.length $$ []
    · ileft; ipureintro; rw [← h11]; simpa using hz
    iapply K $$ HS [H13 H15 HE Herr]
    · pout_close
    ipureintro; exact hy.trans (by unfold callerSaved; clobbers)
  icases HE with (%h0 | ⟨%hal8, %w8, HW⟩)
  · exact (hz (h11.trans h0)).elim
  sl_step Hc with HW
  ihave HE := endIn_at (s := x 10) (n := str.length) (k := 0) hal8 (Nat.zero_le _)
    (by sl_simp; first | exact h30 | (rw [h30]; bv_omega)) $$ HW
  sl_step Hc; sl_step Hc
  rw [hy1]
  iapply K $$ HS [H13 H15 HE Herr]
  · pout_close
  ipureintro; exact hy.trans (by unfold callerSaved; clobbers)

/-- `4000d5a4`: base 0 picks hex (`0x` + hex digit), octal (leading `0`) or decimal. -/
theorem parse_base0 : ⊢ textCode -∗ pAt x f dq ps str Φ &parse_int+0x3c#64 := by
  iintro #Hc K %j %y %⟨⟨hy, h11, h15, h30⟩, h6, hj⟩ HS HO
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have D := parse_digits (f := f) (str := str) (dq := dq) (Φ := Φ) hx0 hgp hal13 hal15 hr
  pread j
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases hpc
  rotate_left
  · pdigits j
  have hj1 : j < str.length := by cstr_lt
  pread (j + 1)
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases hpc
  rotate_left
  · sl_step Hc; sl_step Hc
    pdigits j
  have hj2 : j + 1 < str.length := by cstr_lt (j + 1)
  pread (j + 2)
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases hpc
  · sl_step Hc; sl_step Hc; sl_step Hc
    sl_cases hpc
    · pdigits j
    sl_step Hc; sl_step Hc
    pdigits j
  iterate 8 sl_step Hc
  sl_cases hpc
  · sl_step Hc; sl_step Hc; sl_step Hc
    sl_cases hpc
    · pdigits j
    sl_step Hc; sl_step Hc
    pdigits j
  sl_step Hc; sl_step Hc; sl_step Hc
  pdigits (j + 2)

/-- `4000d588`: clear `*neg`/`*ovf`, handle a sign, dispatch on the base. -/
theorem parse_sign :
    ⊢ textCode -∗ pK x f dq ps str Φ -∗ ∀ j y,
      ⌜pRegs x y ∧ y 6 = x 10 + BitVec.ofNat 64 j ∧ y 12 = x 12 ∧ y 13 = x 13 ∧ j ≤ str.length⌝ -∗
      bytesQ (x 10) dq ps (str ++ [0]) -∗ pOut x -∗ WP (AExpr.run ⟨&parse_int+0x20#64, y, f⟩) {{ Φ }} := by
  iintro #Hc K %j %y %⟨⟨hy, h11, h15, h30⟩, h6, h12, h13, hj⟩ HS ⟨⟨%w13, H13⟩, ⟨%w15, H15⟩, HE, Herr⟩
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have B0 := parse_base0 (f := f) (str := str) (dq := dq) (Φ := Φ) hx0 hgp hal13 hal15 hr
  have B := parse_base (f := f) (str := str) (dq := dq) (Φ := Φ) hx0 hgp hal13 hal15 hr
  sl_step Hc with H13
  sl_step Hc with H15
  pread j
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases hpc
  · have hj1 : j < str.length := by cstr_lt
    sl_step Hc; sl_step Hc
    sl_step Hc with H13
    sl_step Hc; sl_step Hc
    sl_cases hb
    · iapply B0 $$ Hc K %(j + 1) %_ [] HS [H13 H15 HE Herr]
      · ipureintro; exact ⟨by pregs, by sl_simp; rw [h6]; bv_omega, by omega⟩
      · pout_close
    · iapply B $$ Hc K %(j + 1) %_ [] HS [H13 H15 HE Herr]
      · ipureintro; exact ⟨by pregs, by sl_simp; rw [h6]; bv_omega, by omega⟩
      · pout_close
  sl_step Hc
  sl_cases hb
  · iapply B $$ Hc K %j %_ [] HS [H13 H15 HE Herr]
    · ipureintro; exact ⟨by pregs, by sl_simp; exact h6, hj⟩
    · pout_close
  · iapply B0 $$ Hc K %j %_ [] HS [H13 H15 HE Herr]
    · ipureintro; exact ⟨by pregs, by sl_simp; exact h6, hj⟩
    · pout_close

/-- The whitespace loop at `4000d578`. -/
theorem parse_ws :
    ⊢ textCode -∗ (pK x f dq ps str Φ -∗ ∀ j y,
      ⌜pRegs x y ∧ y 6 = x 10 + BitVec.ofNat 64 j ∧ y 10 = 32#64 ∧ y 28 = 4#64 ∧ y 12 = x 12 ∧
        y 13 = x 13 ∧ j ≤ str.length⌝ -∗
      bytesQ (x 10) dq ps (str ++ [0]) -∗ pOut x -∗ WP (AExpr.run ⟨&parse_int+0x10#64, y, f⟩) {{ Φ }}) := by
  iintro #Hc
  iloeb as IH
  iintro K %j %y %⟨⟨hy, h11, h15, h30⟩, h6, h10, h28, h12, h13, hj⟩ HS HO
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have S := parse_sign (f := f) (str := str) (dq := dq) (Φ := Φ) hx0 hgp hal13 hal15 hr
  pread j
  sl_step Hc
  sl_step Hc
  sl_cases hpc
  · have hj1 : j < str.length := by cstr_lt
    sl_step Hc; sl_step Hc
    iapply IH $$ K %(j + 1) %_ [] HS HO
    ipureintro
    refine ⟨by pregs, ?_⟩
    sl_simp
    exact ⟨by rw [h6]; bv_omega, h10, h28, h12, h13, by omega⟩
  sl_step Hc
  sl_cases hpc
  · have hj1 : j < str.length := by cstr_lt
    sl_step Hc; sl_step Hc
    iapply IH $$ K %(j + 1) %_ [] HS HO
    ipureintro
    refine ⟨by pregs, ?_⟩
    sl_simp
    exact ⟨by rw [h6]; bv_omega, h10, h28, h12, h13, by omega⟩
  iapply S $$ Hc K %j %_ [] HS HO
  ipureintro
  refine ⟨by pregs, ?_⟩
  sl_simp
  exact ⟨h6, h12, h13, hj⟩

/-- `parse_int` (`4000d568`): parse an integer from the C string at `a0`. -/
theorem parse_int_spec :
    ⊢ textCode -∗ pK x f dq ps str Φ -∗ bytesQ (x 10) dq ps (str ++ [0]) -∗ pOut x -∗
      WP (AExpr.run ⟨&parse_int#64, x, f⟩) {{ Φ }} := by
  iintro #Hc K HS HO
  have hy : Clobbers x x callerSaved := fun _ _ => rfl
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  iapply (parse_ws (f := f) (str := str) (dq := dq) (Φ := Φ) hx0 hgp hal13 hal15 hr) $$
    Hc K %0 %_ [] HS HO
  ipureintro
  refine ⟨by pregs, ?_⟩
  sl_simp
  exact ⟨by bv_omega, trivial, trivial, trivial, trivial, Nat.zero_le _⟩

end parse

theorem word4_mv {a b : Addr} (h : a = b) : word4 a ⊢ word4 b := h ▸ .rfl

set_option maxHeartbeats 4000000 in

spec_holds atoi_spec := by
  iintro #Hc Hs Herr HS K
  ihave Hs := slots_succ.1 $$ Hs
  icases Hs with ⟨H0, Hs⟩
  ihave Hs := slots_succ.1 $$ Hs
  icases Hs with ⟨H1, Hs⟩
  ihave Hs := slots_succ.1 $$ Hs
  icases Hs with ⟨⟨%w2, H2⟩, Hs⟩
  ihave Hs := slots_succ.1 $$ Hs
  icases Hs with ⟨⟨%w3, H3⟩, -⟩
  ihave H1 := (word8_split _).1 $$ H1
  icases H1 with ⟨H13, H15⟩
  sl_step Hc; sl_step Hc
  iterate 6 sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have P := parse_int_spec (x := y) (f := f) (dq := dq) (ps := ps) (str := str) (Φ := Φ)
    (by subst hy; sl_simp <;> exact hx0) (by subst hy; sl_simp <;> exact hgp)
    (by subst hy; sl_simp; bv_omega) (by subst hy; sl_simp; bv_omega) hr
  subst hy
  simp (disch := decide) only [pK, pOut, pOutE, updX_same, updX_ne, BitVec.reduceAnd] at P
  ihave H13 := word4_mv (b := x 2 + 18446744073709551584#64 + 8#64) (by bv_omega) $$ H13
  ihave H15 := word4_mv (b := x 2 + 18446744073709551584#64 + 12#64) (by bv_omega) $$ H15
  iapply P $$ Hc [K H0 H2 H3] HS [H13 H15 Herr]
  rotate_left
  · isplitl [H13]; iexact H13
    isplitl [H15]; iexact H15
    isplitl []; ileft; ipureintro; rfl
    iexact Herr
  iintro HS ⟨⟨%v13, H13⟩, ⟨%v15, H15⟩, -, Herr⟩ %x' %hcl
  have e0 : x' 0 = 0 := (hcl 0 (by decide)).trans (by sl_simp)
  have e2 : x' 2 = x 2 - 32 := (hcl 2 (by decide)).trans (by sl_simp; bv_omega)
  have e3 : x' 3 = gpAddr := (hcl 3 (by decide)).trans (by sl_simp; exact hgp)
  have e8 : x' 8 = 18446744073709551615#64 := (hcl 8 (by decide)).trans (by sl_simp)
  have hc' : ∀ j, j ∉ 1 :: 2 :: 8 :: callerSaved → x' j = x j := fun j hj => by
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    rw [hcl j (by simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false, not_or]; omega)]
    simp only [updX]; simp [hj]
  clear P hcl
  ihave H13 := ptsN_mv (b := x' 2 + 8) (by rw [e2]; bv_omega) $$ H13
  ihave H2 := ptsN_mv (b := x' 2 + 16) (by rw [e2]; bv_omega) $$ H2
  ihave H3 := ptsN_mv (b := x' 2 + 24) (by rw [e2]; bv_omega) $$ H3
  sl_step Hc; sl_step Hc
  sl_cases hn
  · sl_step Hc
    sl_step Hc
    sl_cases he
    · sl_step Hc; sl_step Hc
      sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
      frame_ret
    sl_step Hc
    sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
    frame_ret
  sl_step Hc
  sl_cases hb
  · sl_step Hc; sl_step Hc; sl_step Hc
    ihave Herr := errno_open $$ Herr
    icases Herr with ⟨%e, Herr⟩
    sl_step Hc with Herr
    ihave Herr := errno_intro $$ Herr
    sl_step Hc; sl_step Hc; sl_step Hc
    frame_ret
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  frame_ret

set_option maxHeartbeats 4000000 in

spec_holds strtoull_spec := by
  iintro #Hc Hs Herr HE HS K
  ihave Hs := slots_succ.1 $$ Hs
  icases Hs with ⟨H0, Hs⟩
  ihave Hs := slots_succ.1 $$ Hs
  icases Hs with ⟨H1, Hs⟩
  ihave Hs := slots_succ.1 $$ Hs
  icases Hs with ⟨⟨%w2, H2⟩, Hs⟩
  ihave Hs := slots_succ.1 $$ Hs
  icases Hs with ⟨⟨%w3, H3⟩, -⟩
  ihave H1 := (word8_split _).1 $$ H1
  icases H1 with ⟨H13, H15⟩
  iterate 4 sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have P := parse_int_spec (x := y) (f := f) (dq := dq) (ps := ps) (str := str) (Φ := Φ)
    (by subst hy; sl_simp <;> exact hx0) (by subst hy; sl_simp <;> exact hgp)
    (by subst hy; sl_simp; bv_omega) (by subst hy; sl_simp; bv_omega) hr
  subst hy
  simp (disch := decide) only [pK, pOut, pOutE, updX_same, updX_ne, BitVec.reduceAnd] at P
  ihave H13 := word4_mv (b := x 2 + 18446744073709551584#64 + 8#64) (by bv_omega) $$ H13
  ihave H15 := word4_mv (b := x 2 + 18446744073709551584#64 + 12#64) (by bv_omega) $$ H15
  iapply P $$ Hc [K H0 H2 H3] HS [H13 H15 HE Herr]
  rotate_left
  · isplitl [H13]; iexact H13
    isplitl [H15]; iexact H15
    isplitl [HE]; iexact HE
    iexact Herr
  iintro HS ⟨⟨%v13, H13⟩, ⟨%v15, H15⟩, HE, Herr⟩ %x' %hcl
  have e0 : x' 0 = 0 := (hcl 0 (by decide)).trans (by sl_simp)
  have e2 : x' 2 = x 2 - 32 := (hcl 2 (by decide)).trans (by sl_simp; bv_omega)
  have hc' : ∀ j, j ∉ 1 :: 2 :: callerSaved → x' j = x j := fun j hj => by
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    rw [hcl j (by simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false, not_or]; omega)]
    simp only [updX]; simp [hj]
  clear P hcl
  ihave H13 := ptsN_mv (b := x' 2 + 8) (by rw [e2]; bv_omega) $$ H13
  ihave H15 := ptsN_mv (b := x' 2 + 12) (by rw [e2]; bv_omega) $$ H15
  ihave H3 := ptsN_mv (b := x' 2 + 24) (by rw [e2]; bv_omega) $$ H3
  sl_step Hc; sl_step Hc
  sl_cases hz
  · sl_step Hc; sl_step Hc; sl_step Hc
    frame_close
    iapply K $$ %_ [] Hs Herr HE HS
    ipureintro; ret_clob
  sl_step Hc; sl_step Hc
  sl_cases hz'
  · sl_step Hc; sl_step Hc; sl_step Hc
    frame_close
    iapply K $$ %_ [] Hs Herr HE HS
    ipureintro; ret_clob
  sl_step Hc
  sl_step Hc; sl_step Hc; sl_step Hc
  frame_close
  iapply K $$ %_ [] Hs Herr HE HS
  ipureintro; ret_clob

end SafeJIT.Sep
