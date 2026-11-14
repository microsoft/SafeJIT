import SafeJIT.Holds
import SafeJIT.Sep.Intf.String
import SafeJIT.Sep.Intf.Alloc

/-! The interface of `SafeJIT.Sep.Strtol`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

set_option linter.unusedSectionVars false

/-- An owned, writable 4-byte cell. -/
abbrev word4 (a : Addr) : IP := iprop(∃ w : BitVec (8 * 4), ptsN a (.own 1) rwPerm 4 w)
/-- An owned, writable 8-byte cell. -/
abbrev word8 (a : Addr) : IP := iprop(∃ w : BitVec (8 * 8), ptsN a (.own 1) rwPerm 8 w)
/-- The optional `char **end` out-pointer. -/
abbrev endOut (e : Addr) : IP := iprop(⌜e = 0⌝ ∨ (⌜e.toNat % 8 = 0⌝ ∗ word8 e))
/-- `*end = s + k` for some `k ≤ n` (or no `end`). -/
abbrev endIn (e s : Addr) (n : Nat) : IP :=
  iprop(⌜e = 0⌝ ∨ (⌜e.toNat % 8 = 0⌝ ∗ ∃ k, ⌜k ≤ n⌝ ∗ ptsN e (.own 1) rwPerm 8 (s + BitVec.ofNat 64 k)))
set_option hygiene false in
/-- Reassemble `pOut` from `H13`, `H15` (possibly opened), `HE` and `Herr`. -/
macro "pout_close" : tactic => `(tactic| (
  isplitl [H13]
  · first | iexact H13 | (iexists _; iexact H13)
  isplitl [H15]
  · first | iexact H15 | (iexists _; iexact H15)
  isplitl [HE]
  · iexact HE
  iexact Herr))
set_option hygiene false in
/-- Close a `pRegs x _` goal from `hy`, `h11`, `h15`. -/
macro "pregs" : tactic => `(tactic| (
  refine ⟨Clobbers.trans hy (by unfold callerSaved; clobbers), ?_, ?_, ?_⟩ <;> sl_simp <;> assumption))
section parse
variable (x f : Nat → BitVec 64) (dq : DFrac) (ps : Perm) (str : List Byte) (Φ : Byte → IP)

variable {x f dq ps str Φ}

variable (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hal13 : (x 13).toNat % 4 = 0)
  (hal15 : (x 15).toNat % 4 = 0) (hr : ps.r = true)
include hx0 hgp hal13 hal15 hr

set_option hygiene false in
/-- `j < str.length` from a branch condition `hpc` on the byte `str[j]` that fails for NUL. -/
macro "cstr_lt" j:(ppSpace colGt term)? : tactic => do
  let j ← match j with | some j => pure j | none => `(j)
  `(tactic| (
  rcases Nat.lt_or_ge $j str.length with hn | hn
  · exact hn
  rw [show $j = str.length by omega, cstr_getD_len] at hpc
  (try rw [h28] at hpc); (try rw [h29] at hpc); (try rw [h10] at hpc)
  exact absurd hpc (by decide)))
set_option hygiene false in
/-- Read `str[k]` at `t1 + (k - j)` via `HS`. -/
macro "pread" k:term : tactic => `(tactic| (
  ihave ⟨Hb, Hw⟩ := bytesQ_read (str ++ [0]) $k (x 10) (by simp; omega) $$ HS
  sl_step Hc with Hb
  ihave HS := Hw $$ Hb))
set_option hygiene false in
/-- Continue at the digit loop (`D`) with `t1` at index `k`. -/
macro "pdigits" k:term : tactic => `(tactic| (
  iapply D $$ Hc K %$k %_ [] HS HO
  ipureintro
  refine ⟨by pregs, ?_, by omega⟩
  sl_simp; rw [h6]; try bv_omega))
end parse

theorem ptsN_mv {a b : Addr} {dq : DFrac} {p : Perm} {n : Nat} {w : BitVec (8 * n)} (h : a = b) :
    ptsN a dq p n w ⊢ ptsN b dq p n w := h ▸ .rfl
/-- An 8-byte cell is two 4-byte cells. -/
theorem word8_split (a : Addr) : word8 a ⊣⊢ word4 a ∗ word4 (a + 4) := by
  constructor
  · iintro ⟨%w, H⟩
    rw [ptsN_eq_bytes]
    ihave ⟨H1, H2⟩ := (bytesQ_split (bytesOf 8 w) 4 a).1 $$ H
    obtain ⟨w1, h1⟩ := bytesOf_surj (n := 4) (bs := (bytesOf 8 w).take 4) (by simp)
    obtain ⟨w2, h2⟩ := bytesOf_surj (n := 4) (bs := (bytesOf 8 w).drop 4) (by simp)
    isplitl [H1]
    · iexists w1; rw [ptsN_eq_bytes, h1]; iexact H1
    · iexists w2; rw [ptsN_eq_bytes, h2]
      ihave H2 := bytesAt_mv (b := a + 4) (by simp only [bytesOf_length]; rfl) $$ H2
      iexact H2
  · iintro ⟨⟨%w1, H1⟩, ⟨%w2, H2⟩⟩
    obtain ⟨w, h⟩ := bytesOf_surj (n := 8) (bs := bytesOf 4 w1 ++ bytesOf 4 w2) (by simp)
    iexists w
    rw [ptsN_eq_bytes 8 a w, h]
    iapply (bytesQ_append _ _ a).2
    rw [ptsN_eq_bytes 4 (a + 4) w2]
    isplitl [H1]
    · rw [ptsN_eq_bytes 4 a w1]; iexact H1
    · ihave H2 := bytesAt_mv (b := a + BitVec.ofNat 64 (bytesOf 4 w1).length)
        (by simp only [bytesOf_length]; rfl) $$ H2
      iexact H2
set_option hygiene false in
/-- Close a `Clobbers x _ callerSaved` goal after an epilogue restoring `ra`, `s0`, `sp`,
given `hc'` for the call and `e2 : x' 2 = x 2 - 32`. -/
macro "ret_clob" : tactic => `(tactic| (
  intro j hj
  simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
  by_cases j1 : j = 1
  · subst j1; sl_simp
  by_cases j2 : j = 2
  · subst j2; sl_simp; rw [e2]; bv_omega
  by_cases j8 : j = 8
  · subst j8; sl_simp; try exact hc' 8 (by decide)
  simp [updX, hj, j1, j2, j8]
  exact hc' j (by simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or]; omega)))
set_option hygiene false in
/-- Reassemble the `atoi`/`strtoull` frame as `Hs` after the epilogue. -/
macro "frame_close" : tactic => `(tactic| (
  ihave H13 := ptsN_mv (b := x 2 - 32 + 8) (by rw [e2]) $$ H13
  ihave H15 := ptsN_mv (b := x 2 - 32 + 8 + 4) (by bv_omega) $$ H15
  ihave H2 := ptsN_mv (b := x 2 - 32 + 8 + 8) (by first | rfl | (rw [e2]; bv_omega)) $$ H2
  ihave H3 := ptsN_mv (b := x 2 - 32 + 8 + 8 + 8) (by rw [e2]; bv_omega) $$ H3
  ihave H1 : word8 (x 2 - 32 + 8) $$ [H13 H15]
  · iapply (word8_split _).2
    isplitl [H13]
    · iexists _; iexact H13
    · iexists _; iexact H15
  ihave Hs : slots (x 2 - 32) 4 $$ [H0 H1 H2 H3]
  · simp only [slots]; iframe H0 H1 H2 H3))
set_option hygiene false in
/-- Reassemble the frame and return to `K`. -/
macro "frame_ret" : tactic => `(tactic| (
  frame_close
  iapply K $$ %_ [] Hs Herr HS
  ipureintro; ret_clob))
/-- `atoi(s)` (`4000ddb0`): `parse_int(s, NULL, 10, ...)` with `*neg`/`*ovf` in its frame. -/
spec_theorem atoi_spec (x f : Nat → BitVec 64) (dq : DFrac) (ps : Perm) (str : List Byte) (Φ : Byte → IP)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hr : ps.r = true) :
    ⊢ textCode -∗ slots (x 2 - 32) 4 -∗ errno -∗ bytesQ (x 10) dq ps (str ++ [0]) -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 32) 4 -∗ errno -∗
        bytesQ (x 10) dq ps (str ++ [0]) -∗ WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&atoi#64, x, f⟩) {{ Φ }}

/-- `strtoull(s, end, base)` (`4000dd04`): `parse_int` with `*neg`/`*ovf` in its frame. -/
spec_theorem strtoull_spec (x f : Nat → BitVec 64) (dq : DFrac) (ps : Perm) (str : List Byte)
    (Φ : Byte → IP) (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
    (hr : ps.r = true) :
    ⊢ textCode -∗ slots (x 2 - 32) 4 -∗ errno -∗ endOut (x 11) -∗
      bytesQ (x 10) dq ps (str ++ [0]) -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 32) 4 -∗ errno -∗
        endIn (x 11) (x 10) str.length -∗
        bytesQ (x 10) dq ps (str ++ [0]) -∗ WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&strtoull#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
