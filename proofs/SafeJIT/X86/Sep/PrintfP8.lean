/-
`__fmt`: the starred width's sign (`0x40968e`, `0x4098e9`).
-/
import SafeJIT.X86.Sep.PrintfP7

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


set_option maxHeartbeats 8000000 in
/-- `0x409668`: the `*` width. -/
theorem f_wstar {P : FP} (hP : FOk P) {i : Nat} (hIH : fIH P i) {k js : Nat} {out : List Byte} {c c' : VaCur}
    {s1 ss' : List StrR} {b m' : Nat} {os' : OS} {f : Regs} (hD : DS P i k js out c c' s1 ss' b m')
    (hos : SameFds P.os os') (hcfg : Cfg f) (hrip : f .RIP = 0x409668#64) (hF : FR P (f .GPR))
    (h7 : (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i) {p : Nat} (hp : p < P.fs.length)
    (h6 : (f .GPR)[6]! = P.fmt + BitVec.ofNat 64 p) (hst : (P.fs ++ [0]).getD p 0 = 42)
    (hf : (pflags (P.fs.drop (i + 1)) false false).2.2 = P.fs.drop p) {W0 : BitVec 64} {Pv : BitVec 32}
    (hPv : Pv = 0xffffffff#32) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fFr P.sp W0 Pv -∗ fRes P out c os' -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  generalize hG : f .GPR = G1 at *
  have hpw := pw_star hf hp hst
  have hws : (parseDir (P.fs.drop (i + 1))).wstar = true := by rw [pd_wstar, hpw]
  have hpw' : (pw (P.fs.drop (i + 1))).2.2 = P.fs.drop (p + 1) := by rw [hpw]
  have hn : nW P i = 1 := by simp only [nW, hws, if_true]
  obtain ⟨hval, hc', hkm⟩ := hD.va.star 0 (by unfold Dir.valSlot; rw [hws]; simp only [if_true]; split <;> omega)
  simp only [List.replicate, vaTake] at hval hc' hkm
  iintro #Ht #Hc #HR HB Hfr ⟨Hs, Hos, HK, Hva, Hkp⟩
  ihave ⟨%hvp, Hva⟩ := va_pure $$ Hva
  ihave ⟨Hg, Hb⟩ := va_peek_gp $$ Hva
  rw [ptsN_eq_bytes 4 P.ap]
  xstep Hc with Hg (v := BitVec.ofNat 32 c.gp)
  all_goals try rw [hF.a]
  all_goals try pfmside4
  ihave Hva := Hb $$ Hg
  have g2 : gpr32 f 0 = BitVec.ofNat 32 c.gp := by unfold gpr32; pfxreg; simp
  xstep Hc; xstep Hc
  rw [g2] at hrip
  have hc1 : (vaTake P.R P.O (List.replicate (nW P i) false) c).2 = (vaNext P.R P.O false c).2 := by
    rw [hn]; rfl
  by_cases hgp : c.gp < 48
  · simp only [vaNext_gp hgp] at hval hc' hkm
    have key : ∀ x : BitVec 32, x ≤ 47#32 →
        ¬(BitVec.ofBool (x.usubOverflow 47#32) = 0#1 ∧ BitVec.ofBool (x - 47#32 == 0) = 0#1) := by
      intro x; bv_decide
    rw [if_neg (key _ (gp_le _ hgp rfl))] at hrip
    ihave ⟨%-, Hg, Hr, Hw⟩ := va_gp hgp $$ Hva
    have a1 : gpr32 f 0 = BitVec.ofNat 32 c.gp := by unfold gpr32; pfxreg; simp
    xstep Hc
    rw [a1] at hgpr
    have a1 : gpr32 f 0 = BitVec.ofNat 32 c.gp := by unfold gpr32; pfxreg; simp
    xstep Hc
    rw [a1] at hgpr
    rw [ptsN_eq_bytes 8 (P.ap + 8 + 8)]
    xstep Hc with Hr (v := P.rsa)
    all_goals try rw [hF.a, show P.ap + 16#64 = P.ap + 8 + 8 by bv_omega]
    all_goals try mside
    rw [ptsN_eq_bytes 4 P.ap]
    have a1 : gpr32 f 0 = BitVec.ofNat 32 c.gp + 8#32 := by unfold gpr32; pfxreg; simp
    xstep Hc with Hg writes (bytesOf 4 (BitVec.ofNat 32 (c.gp + 8)))
    all_goals try rw [hF.a]
    all_goals try rw [a1, ofNat32_add8]
    all_goals try pfmside4
    ihave Hg := ptsN_of_bytes $$ Hg
    ihave ⟨Hx, Hw⟩ := Hw $$ Hg Hr
    rw [ptsN_eq_bytes 8 _ (P.R.getD (c.gp / 8) 0)]
    xstep Hc with Hx (v := (P.R.getD (c.gp / 8) 0).extractLsb' 0 32)
    all_goals try rw [rsa_gp _ _ hgp]
    all_goals try (simpa using hdat.readable hfit hP.prr (n := 4) (off := 0) (by simp [bytesOf_qword, qword]))
    all_goals try exact hdat.load4of8 hfit
    all_goals try mside
    ihave Hva := Hw $$ Hx
    have hA : Dir.argW (P.args.drop k) 0 = (P.R.getD (c.gp / 8) 0).extractLsb' 0 32 := by
      unfold Dir.argW; rw [hval]
    have g3 : gpr32 f 0 = Dir.argW (P.args.drop k) 0 := by unfold gpr32; pfxreg; rw [hA]; bv_decide
    xstep Hc
    xstep Hc
    rw [g3] at hrip
    simp only [vaNext_gp hgp] at hc1
    by_cases hm : (Dir.argW (P.args.drop k) 0).msb = true
    · rw [hm, if_pos (by decide)] at hrip
      have T := f_wneg hP hIH hD hos hcfg hrip (by xfr') (by pfxreg; exact h7) hp (by pfxreg; exact h6) hws
        (by pfxreg; rw [hA]; bv_decide) hm hpw' hPv (W0 := W0)
      rw [hc1] at T
      iapply T $$ Ht Hc HR HB Hfr
      isplitl [Hs]; · iexact Hs
      isplitl [Hos]; · iexact Hos
      isplitl [HK]; · iexact HK
      isplitl [Hva]; · iexact Hva
      iexact Hkp
    · rw [Bool.not_eq_true] at hm
      rw [hm, if_neg (by decide)] at hrip
      have T := f_wpos hP hIH hD hos hcfg hrip (by xfr') (by pfxreg; exact h7) hp (by pfxreg; exact h6) hws
        (by pfxreg; rw [hA]) hm hpw' hPv (W0 := W0)
      rw [hc1] at T
      iapply T $$ Ht Hc HR HB Hfr
      isplitl [Hs]; · iexact Hs
      isplitl [Hos]; · iexact Hos
      isplitl [HK]; · iexact HK
      isplitl [Hva]; · iexact Hva
      iexact Hkp
  · have hgp' : c.gp = 48 := by omega
    simp only [vaNext_gov hgp] at hval hc' hkm hc1
    have hk : c.k < P.O.length := by omega
    rw [hgp', if_pos (by decide)] at hrip
    ihave ⟨Ho, Hw⟩ := va_ov hk $$ Hva
    rw [ptsN_eq_bytes 8 (P.ap + 8)]
    xstep Hc with Ho (v := P.ov + BitVec.ofNat 64 (8 * c.k))
    all_goals try rw [hF.a, show P.ap + 8#64 = P.ap + 8 by bv_omega]
    all_goals try mside
    xstep Hc
    xstep Hc with Ho writes (bytesOf 8 (P.ov + BitVec.ofNat 64 (8 * c.k) + 8))
    all_goals try rw [hF.a, show P.ap + 8#64 = P.ap + 8 by bv_omega]
    all_goals try mside
    ihave Ho := ptsN_of_bytes $$ Ho
    ihave ⟨Hx, Hw⟩ := Hw $$ Ho
    rw [ptsN_eq_bytes 8 _ (P.O.getD c.k 0)]
    xstep Hc with Hx (v := (P.O.getD c.k 0).extractLsb' 0 32)
    all_goals try pfxreg
    all_goals try (simpa using hdat.readable hfit hP.pa (n := 4) (off := 0) (by simp [bytesOf_qword, qword]))
    all_goals try exact hdat.load4of8 hfit
    all_goals try mside
    ihave Hva := Hw $$ Hx
    have hA : Dir.argW (P.args.drop k) 0 = (P.O.getD c.k 0).extractLsb' 0 32 := by
      unfold Dir.argW; rw [hval]
    have g3 : gpr32 f 0 = Dir.argW (P.args.drop k) 0 := by unfold gpr32; pfxreg; rw [hA]; bv_decide
    xstep Hc
    xstep Hc
    rw [g3] at hrip
    by_cases hm : (Dir.argW (P.args.drop k) 0).msb = true
    · rw [hm, if_neg (by decide)] at hrip
      have T := f_wneg hP hIH hD hos hcfg hrip (by xfr') (by pfxreg; exact h7) hp (by pfxreg; exact h6) hws
        (by pfxreg; rw [hA]; bv_decide) hm hpw' hPv (W0 := W0)
      rw [hc1] at T
      iapply T $$ Ht Hc HR HB Hfr
      isplitl [Hs]; · iexact Hs
      isplitl [Hos]; · iexact Hos
      isplitl [HK]; · iexact HK
      isplitl [Hva]; · iexact Hva
      iexact Hkp
    · rw [Bool.not_eq_true] at hm
      rw [hm, if_pos (by decide)] at hrip
      have T := f_wpos hP hIH hD hos hcfg hrip (by xfr') (by pfxreg; exact h7) hp (by pfxreg; exact h6) hws
        (by pfxreg; rw [hA]) hm hpw' hPv (W0 := W0)
      rw [hc1] at T
      iapply T $$ Ht Hc HR HB Hfr
      isplitl [Hs]; · iexact Hs
      isplitl [Hos]; · iexact Hos
      isplitl [HK]; · iexact HK
      isplitl [Hva]; · iexact Hva
      iexact Hkp

end SafeJIT.X86.Sep
