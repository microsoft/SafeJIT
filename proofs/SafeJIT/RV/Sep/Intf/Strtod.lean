import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.StrtodTail

/-! The interface of `SafeJIT.Sep.Strtod`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! # `strtod` in separation logic: front end (whitespace, sign, `"Infinity"`, hex prefix,
decimal mantissa, exponent, trailing-zero strip) and the top-level spec. -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

set_option linter.unusedSectionVars false

section sdp
variable {x f : Nat → BitVec 64} {dq : DFrac} {ps : Perm} {str : List Byte} {Φ : Byte → IP}

variable (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
include hx0 hgp hsp

omit G hx0 hgp hsp in
theorem sd_sx_inc {nd : Nat} (h : nd ≤ 800) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 nd + 1#64)) = BitVec.ofNat 64 (nd + 1) := by
  have hv : (BitVec.ofNat 64 nd).toNat = nd := by simp; omega
  have : (BitVec.ofNat 64 (nd + 1)).toNat = nd + 1 := by simp; omega
  have e : BitVec.ofNat 64 (nd + 1) = BitVec.ofNat 64 nd + 1#64 := by bv_omega
  rw [e]
  generalize BitVec.ofNat 64 nd = v at hv
  have : v ≤ 800#64 := by bv_omega
  bv_decide
set_option hygiene false in
/-- From phase 1 to phase 2 after straight-line code. -/
macro "s2_up" hy:ident : tactic => `(tactic|
  exact ⟨(($hy).1.mono (by decide)).trans (by unfold callerSaved; clobbers), by sl_simp; exact ($hy).2⟩)
set_option hygiene false in
/-- `sdE` survives straight-line scratch code. -/
macro "sde_up" he:ident : tactic => `(tactic|
  exact ⟨⟨($he).1.1.trans (by unfold callerSaved; clobbers), by sl_simp; try exact ($he).1.2⟩,
    by sl_simp; try exact ($he).2.1, by sl_simp; try exact ($he).2.2.1, ($he).2.2.2.1, ($he).2.2.2.2⟩)
set_option hygiene false in
macro "sdm1_close" : tactic => `(tactic| (
  isplitl [HF]; · iexact HF
  isplitl [HS HE HO]; · isplitl [HS]; · iexact HS
                        isplitl [HE]; · iexact HE
                        iexact HO
  iexact K))
set_option hygiene false in
/-- Re-establish `sdD` after scratch code: try the obvious closers on each field. -/
macro "sdd_up" hy:ident : tactic => `(tactic| (
  refine ⟨⟨⟨($hy).1.trans (by unfold callerSaved; clobbers), ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try sl_simp) <;> first | assumption | exact ($hy).2 | omega | (rw [h15]; bv_omega) | rfl | (rw [h13]; exact sd_sx_inc hnd) | (simp; done) | skip))
set_option hygiene false in
macro "s1_up" hy:ident : tactic => `(tactic|
  exact ⟨($hy).1.trans (by unfold callerSaved; clobbers), by sl_simp; try exact ($hy).2⟩)
/-- `strtod(s, end)` (`4000d758`) is safe: it only touches its footprint and returns to its caller. -/
spec_theorem strtod_spec {ds : List Byte} {pm : Perm} (hr : ps.r = true) (hpm : pm.r = true)
    (hl : ds.length = 801) :
    ⊢ textCode -∗ □ sdRo pm -∗ slots (x 2 - 112) 14 -∗ sdOutW x dq ps str ds -∗ sdK x f dq ps str Φ -∗
      WP (AExpr.run ⟨&strtod#64, x, f⟩) {{ Φ }}

end sdp

end SafeJIT.Sep
