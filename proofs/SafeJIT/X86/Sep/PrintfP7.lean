/-
`__fmt`: the starred width's sign (`0x40968e`, `0x4098e9`).
-/
import SafeJIT.X86.Sep.PrintfP6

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
theorem cmp32 (x y : BitVec 32) : (BitVec.ofBool (x - y == 0) = 1#1) = (x = y) := by
  apply propext; bv_decide

omit G in
theorem wA_neg {d : Dir} {A : List (BitVec 64)} {w : BitVec 32} (hws : d.wstar = true) (hw : Dir.argW A 0 = w)
    (hneg : w.msb = true) :
    d.widthA A = BitVec.signExtend 64 (if w = 0x80000000#32 then 0x7fffffff#32 else 0 - w) := by
  have hs : w.slt 0#32 = true := by rw [BitVec.slt_zero_iff_msb_cond]; simp [hneg]
  unfold Dir.widthA; rw [hws, hw]; simp only [if_true, hs]
  congr 1; split
  · rfl
  · bv_decide

omit G in
theorem wA_pos {d : Dir} {A : List (BitVec 64)} {w : BitVec 32} (hws : d.wstar = true) (hw : Dir.argW A 0 = w)
    (hpos : w.msb = false) : d.widthA A = BitVec.signExtend 64 w := by
  have hs : ¬ (w.slt 0#32 = true) := by rw [BitVec.slt_zero_iff_msb_cond]; simp [hpos]
  unfold Dir.widthA; rw [hws, hw]; simp only [if_true]; split
  · exact absurd ‹_› hs
  · rfl

/-- Close the frame with `l = 1`. -/
theorem fFr_l1 {sp : Addr} {W : BitVec 64} {Pv : BitVec 32} {z : BitVec 32} :
    ptsN (sp - 72) (.own 1) rwPerm 4 1#32 ∗ ptsN (sp - 72 + 4) (.own 1) rwPerm 4 z ∗
      ptsN (sp - 72 + 8) (.own 1) rwPerm 8 W ∗ (ptsN (sp - 72 + 16) (.own 1) rwPerm 4 Pv ∗
    (∃ j : BitVec 32, ptsN (sp - 72 + 16 + 4) (.own 1) rwPerm 4 j) ∗
    word8 (sp - 88) ∗ word8 (sp - 80) ∗ word8 (sp - 48) ∗ word8 (sp - 40)) ⊢ fFr sp W Pv := by
  iintro ⟨Hl, Hz, Hw, Hfr⟩
  isplitl [Hl Hz Hw]
  · iexists 1#32, z
    isplitl [Hl]; · iexact Hl
    isplitl [Hz]; · iexact Hz
    iexact Hw
  iexact Hfr

set_option maxHeartbeats 8000000 in
/-- `0x4098e9`: a negative starred width `w` (in EAX); `rsi` at the `*` at `p`. -/
theorem f_wneg {P : FP} (hP : FOk P) {i : Nat} (hIH : fIH P i) {k js : Nat} {out : List Byte} {c c' : VaCur}
    {s1 ss' : List StrR} {b m' : Nat} {os' : OS} {f : Regs} (hD : DS P i k js out c c' s1 ss' b m')
    (hos : SameFds P.os os') (hcfg : Cfg f) (hrip : f .RIP = 0x4098e9#64) (hF : FR P (f .GPR))
    (h7 : (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i) {p : Nat} (hp : p < P.fs.length)
    (h6 : (f .GPR)[6]! = P.fmt + BitVec.ofNat 64 p) (hws : (parseDir (P.fs.drop (i + 1))).wstar = true)
    (h0 : (f .GPR)[0]!.setWidth 32 = Dir.argW (P.args.drop k) 0) (hneg : (Dir.argW (P.args.drop k) 0).msb = true)
    (hpw : (pw (P.fs.drop (i + 1))).2.2 = P.fs.drop (p + 1)) {W0 : BitVec 64} {Pv : BitVec 32}
    (hPv : Pv = 0xffffffff#32) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fFr P.sp W0 Pv -∗ fRes P out (vaTake P.R P.O (List.replicate (nW P i) false) c).2 os' -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  generalize hG : f .GPR = G1 at *
  generalize hw : Dir.argW (P.args.drop k) 0 = w at *
  have h4 := hF.s
  iintro #Ht #Hc #HR HB ⟨⟨%l, %z, Hl, Hz, Hw⟩, Hpv, Hfr⟩ Hrs
  rw [ptsN_eq_bytes 4 (P.sp - 72)]
  xstep Hc with Hl writes (bytesOf 4 1#32)
  all_goals try rw [h4, show P.sp - 88 + 16#64 = P.sp - 72 by bv_omega]
  all_goals try pfmside4
  ihave Hl := ptsN_of_bytes $$ Hl
  have g0 : gpr32 f Functions.RAX = w := by unfold gpr32; rw [hgpr, rax0]; exact h0
  xstep Hc
  xstep Hc
  simp only [g0, cmp32] at hrip
  by_cases hm : w = 0x80000000#32
  · rw [if_pos hm] at hrip
    xstep Hc
    xstep Hc
    xstep Hc
    iapply (f_wsend hP hIH hD hos hcfg hrip (by xfr) (by pfxreg; exact h7) hp (by pfxreg; exact h6)
      (by pfxreg; rw [wA_neg hws hw hneg, if_pos hm]; rfl) hpw hPv) $$ Ht Hc HR HB [Hl Hz Hw Hpv Hfr] Hrs
    iapply fFr_l1
    isplitl [Hl]; · iexact Hl
    isplitl [Hz]; · iexact Hz
    isplitl [Hw]; · iexact Hw
    isplitl [Hpv]; · iexact Hpv
    iexact Hfr
  · rw [if_neg hm] at hrip
    have g0 : gpr32 f 0 = w := by unfold gpr32; rw [hgpr]; exact h0
    xstep Hc
    rw [g0] at hgpr
    xstep Hc
    have g1 : gpr32 f 0 = 0 - w := by unfold gpr32; pfxreg; bv_decide
    xstep Hc
    rw [g1] at hgpr
    xstep Hc
    iapply (f_wsend hP hIH hD hos hcfg hrip (by xfr) (by pfxreg; exact h7) hp (by pfxreg; exact h6)
      (by pfxreg; rw [wA_neg hws hw hneg, if_neg hm]) hpw hPv) $$ Ht Hc HR HB [Hl Hz Hw Hpv Hfr] Hrs
    iapply fFr_l1
    isplitl [Hl]; · iexact Hl
    isplitl [Hz]; · iexact Hz
    isplitl [Hw]; · iexact Hw
    isplitl [Hpv]; · iexact Hpv
    iexact Hfr

set_option maxHeartbeats 8000000 in
/-- `0x40968e`: non-negative `*` width. -/
theorem f_wpos {P : FP} (hP : FOk P) {i : Nat} (hIH : fIH P i) {k js : Nat} {out : List Byte} {c c' : VaCur}
    {s1 ss' : List StrR} {b m' : Nat} {os' : OS} {f : Regs} (hD : DS P i k js out c c' s1 ss' b m')
    (hos : SameFds P.os os') (hcfg : Cfg f) (hrip : f .RIP = 0x40968e#64) (hF : FR P (f .GPR))
    (h7 : (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i) {p : Nat} (hp : p < P.fs.length)
    (h6 : (f .GPR)[6]! = P.fmt + BitVec.ofNat 64 p) (hws : (parseDir (P.fs.drop (i + 1))).wstar = true)
    (h0 : (f .GPR)[0]! = BitVec.signExtend 64 (Dir.argW (P.args.drop k) 0))
    (hpos : (Dir.argW (P.args.drop k) 0).msb = false)
    (hpw : (pw (P.fs.drop (i + 1))).2.2 = P.fs.drop (p + 1)) {W0 : BitVec 64} {Pv : BitVec 32}
    (hPv : Pv = 0xffffffff#32) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fFr P.sp W0 Pv -∗ fRes P out (vaTake P.R P.O (List.replicate (nW P i) false) c).2 os' -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  generalize hG : f .GPR = G1 at *
  have h4 := hF.s
  iintro #Ht #Hc #HR HB ⟨⟨%l, %z, Hl, Hz, Hw⟩, Hpv, Hfr⟩ Hrs
  rw [ptsN_eq_bytes 4 (P.sp - 72)]
  xstep Hc with Hl (v := l)
  all_goals try rw [h4, show P.sp - 88 + 16#64 = P.sp - 72 by bv_omega]
  all_goals try pfmside4
  ihave Hl := ptsN_of_bytes $$ Hl
  iapply (f_wsend hP hIH hD hos hcfg hrip (by xfr) (by pfxreg; exact h7) hp (by pfxreg; exact h6)
    (by pfxreg; rw [wA_pos hws rfl hpos]; exact h0) hpw hPv) $$ Ht Hc HR HB [Hl Hz Hw Hpv Hfr] Hrs
  isplitl [Hl Hz Hw]
  · iexists l, z
    isplitl [Hl]; · iexact Hl
    isplitl [Hz]; · iexact Hz
    iexact Hw
  isplitl [Hpv]; · iexact Hpv
  iexact Hfr

end SafeJIT.X86.Sep
