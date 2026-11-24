/-
`__fmt`: dispatch on the conversion byte (`0x409650`).
-/
import SafeJIT.X86.Sep.PrintfS4
import SafeJIT.X86.Sep.PrintfDflt

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.out_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.field_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.stdio_write_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.fmt_e_spec.Stmt]

omit G in
theorem tblQ_len (g : Nat → BitVec 64) : ∀ n, (tblQ g n).length = 8 * n
  | 0 => rfl
  | n + 1 => by simp [tblQ, tblQ_len g n]; omega

omit G in
theorem tblQ_drop (g : Nat → BitVec 64) : ∀ n j, j < n → ∃ R, (tblQ g n).drop (8 * j) = bytesOf 8 (g j) ++ R
  | 0, _, h => absurd h (by omega)
  | n + 1, j, h => by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | rfl
    · obtain ⟨R, hR⟩ := tblQ_drop g n j h
      refine ⟨R ++ bytesOf 8 (g n), ?_⟩
      simp only [tblQ]
      rw [List.drop_append_of_le_length (by rw [tblQ_len]; omega), hR, List.append_assoc]
    · exact ⟨[], by simp only [tblQ, List.append_nil]; exact List.drop_left' (tblQ_len g j)⟩

/-- A jump-table word. -/
theorem tblQ_rd {dq : DFrac} {p : Perm} (g : Nat → BitVec 64) (n j : Nat) (h : j < n) (B : Addr) :
    bytesQ B dq p (tblQ g n) ⊢ bytesQ (B + BitVec.ofNat 64 (8 * j)) dq p (bytesOf 8 (g j)) ∗ True := by
  obtain ⟨R, hR⟩ := tblQ_drop g n j h
  iintro H
  ihave ⟨-, H2⟩ := (bytesQ_split (tblQ g n) (8 * j) B).1 $$ H
  rw [hR, Nat.min_eq_left (by rw [tblQ_len]; omega)]
  ihave ⟨H3, -⟩ := (bytesQ_append (bytesOf 8 (g j)) R _).1 $$ H2
  isplitl [H3]; · iexact H3
  itrivial

omit G in
theorem ofNat64_8 (t : BitVec 8) : BitVec.ofNat 64 (8 * t.toNat) = t.setWidth 64 * 8#64 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega

omit G in
theorem disp_ea (x : BitVec 8) : BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32
    (BitVec.setWidth 64 x + 18446744073709551528#64)))) <<< 3#2 + 4298064#64 =
    4298064#64 + BitVec.ofNat 64 (8 * (x - 88#8).toNat) := by
  rw [ofNat64_8]; bv_decide

set_option maxHeartbeats 8000000 in
/-- `0x409650`: dispatch on the conversion byte in AL. -/
theorem f_disp {P : FP} (hP : FOk P) {i : Nat} (hIH : fIH P i) {k js : Nat} {out : List Byte} {c c' : VaCur}
    {s1 ss' : List StrR} {b m' : Nat} {os' : OS} {f : Regs} (hD : DS P i k js out c c' s1 ss' b m')
    (hos : SameFds P.os os') (hcfg : Cfg f) (hrip : f .RIP = 0x409650#64) (hF : FR P (f .GPR))
    (h7 : (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i)
    (h13 : (parseDir (P.fs.drop (i + 1))).conv ≠ 0 → (f .GPR)[13]! + 1 = P.fmt + BitVec.ofNat 64 (nxt P i))
    (h13z : (parseDir (P.fs.drop (i + 1))).conv = 0 → (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (h0 : (f .GPR)[0]! = BitVec.setWidth 64 (parseDir (P.fs.drop (i + 1))).conv) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fDirRes P i k out c os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  generalize hcv : (parseDir (P.fs.drop (i + 1))).conv = cv at *
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB Hres
  xstep Hc
  rw [h0] at hzf
  xstep Hc
  by_cases hz : cv = 0
  · subst hz
    rw [if_neg (by decide)] at hrip
    have hna : (parseDir (P.fs.drop (i + 1))).hasArg = false := by simp [Dir.hasArg, Dir.isInt, hcv]
    iapply (f_verb hP hD hos hIH hcfg hrip (by rw [hgpr]; exact hF) (by rw [hgpr]; exact h7) (by rw [hgpr]; exact h13z rfl) hna
      (by rw [hcv]; decide)) $$ Ht Hc HR HB Hres
  rw [if_pos (by revert hz; generalize cv = x; intro h; bv_decide)] at hrip
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [h0] at hrip
  by_cases hja : 32#8 < cv - 88#8
  · have key : ∀ x : BitVec 8, 32#8 < x - 88#8 → (BitVec.ofBool ((BitVec.setWidth 8 (BitVec.setWidth 64
        (BitVec.setWidth 32 (BitVec.setWidth 64 x + 18446744073709551528#64)))).usubOverflow 32#8) = 0#1 ∧
        BitVec.ofBool (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 x +
        18446744073709551528#64))) - 32#8 == 0) = 0#1) ∧ CDflt x := by
      intro x hx; unfold CDflt; bv_decide
    rw [if_pos (key _ hja).1] at hrip
    iapply (f_dflt hP hIH k js out c c' s1 ss' b m' os' f hD hos hcfg hrip (by xfr) (by pfxreg; exact h7)
      (by pfxreg; exact h13 hz) (by pfxreg; rw [hcv]; exact h0) (by rw [hcv]; exact (key _ hja).2)) $$ Ht Hc HR HB Hres
  have key : ∀ x : BitVec 8, ¬ 32#8 < x - 88#8 → ¬(BitVec.ofBool ((BitVec.setWidth 8 (BitVec.setWidth 64
      (BitVec.setWidth 32 (BitVec.setWidth 64 x + 18446744073709551528#64)))).usubOverflow 32#8) = 0#1 ∧
      BitVec.ofBool (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 x +
      18446744073709551528#64))) - 32#8 == 0) = 0#1) := by
    intro x hx; bv_decide
  rw [if_neg (key _ hja)] at hrip
  have hj : (cv - 88#8).toNat < 33 := by
    exact Nat.lt_succ_of_le (BitVec.le_def.1 (BitVec.not_lt.1 hja))
  xstep Hc
  ihave ⟨Htbl, -⟩ := HR
  ihave ⟨Htb, -⟩ := tblQ_rd _ 33 (cv - 88#8).toNat hj _ $$ Htbl
  rw [show tgtX (BitVec.ofNat 8 ((cv - 88#8).toNat + 88)) = tgtX cv by congr 1; bv_omega]
  have hea := disp_ea cv
  xstep Hc with Htb (v := tgtX cv)
  all_goals try rw [h0, hea]
  all_goals try mside
  all_goals try (simpa using hdat.readable hfit hP.pm (n := 8) (off := 0) (by simp [bytesOf_qword, qword]))
  have hcom : ∀ (pc : BitVec 64) (C : Byte → Prop), fHd P i pc C → f .RIP = pc → C cv →
      ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
        fDirRes P i k out c os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
    intro pc C hH hr hC
    exact hH k js out c c' s1 ss' b m' os' f hD hos hcfg hr (by xfr) (by pfxreg; exact h7) (by pfxreg; exact h13 hz)
      (by pfxreg; rw [hcv]; exact h0) (by rw [hcv]; exact hC)
  by_cases hu : cv = 88 ∨ cv = 117 ∨ cv = 120
  · rw [show tgtX cv = 0x40971a#64 by unfold tgtX; rw [if_pos hu]] at hrip
    iapply (hcom _ _ (f_uns hP hIH) hrip (by rcases hu with h | h | h <;> simp [CUns, h])) $$ Ht Hc HR HB Hres
  by_cases hc : cv = 99
  · rw [show tgtX cv = 0x409810#64 by unfold tgtX; rw [if_neg hu, if_pos hc]] at hrip
    iapply (hcom _ (· = 99) (f_chr hP hIH) hrip hc) $$ Ht Hc HR HB Hres
  by_cases hd : cv = 100 ∨ cv = 105
  · rw [show tgtX cv = 0x4097a8#64 by unfold tgtX; rw [if_neg hu, if_neg hc, if_pos hd]] at hrip
    iapply (hcom _ _ (f_sgn hP hIH) hrip hd) $$ Ht Hc HR HB Hres
  by_cases hs : cv = 115
  · rw [show tgtX cv = 0x409862#64 by unfold tgtX; rw [if_neg hu, if_neg hc, if_neg hd, if_pos hs]] at hrip
    iapply (hcom _ (· = 115) (f_str hP hIH) hrip hs) $$ Ht Hc HR HB Hres
  rw [show tgtX cv = 0x409b03#64 by unfold tgtX; rw [if_neg hu, if_neg hc, if_neg hd, if_neg hs]] at hrip
  have hC : CDflt cv := by
    unfold CDflt; intro h; rcases h with h | h | h | h | h | h | h <;> simp_all
  iapply (hcom _ _ (f_dflt hP hIH) hrip hC) $$ Ht Hc HR HB Hres

end SafeJIT.X86.Sep
