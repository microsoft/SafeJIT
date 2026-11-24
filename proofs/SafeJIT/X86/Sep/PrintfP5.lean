/-
`__fmt`: the precision (`0x4096a8`).
-/
import SafeJIT.X86.Sep.PrintfP3
import SafeJIT.X86.Sep.PrintfP4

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
theorem ja_dig (b : BitVec 8) :
    (BitVec.ofBool ((BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.setWidth 64 b + 18446744073709551568#64)))).usubOverflow 9#8) = 0#1 ∧
      BitVec.ofBool (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.setWidth 64 b + 18446744073709551568#64))) - 9#8 == 0) = 0#1) = ¬IsDig b := by
  rw [← jbe_dig]
  apply propext
  generalize BitVec.ofBool ((BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.setWidth 64 b + 18446744073709551568#64)))).usubOverflow 9#8) = x
  generalize BitVec.ofBool (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.setWidth 64 b + 18446744073709551568#64))) - 9#8 == 0) = y
  revert x y; decide

/-- The number of width arguments of the directive at `i`. -/
abbrev nW (P : FP) (i : Nat) : Nat := if (parseDir (P.fs.drop (i + 1))).wstar then 1 else 0

/-- The resources at the precision: the width is stored and its argument fetched. -/
abbrev fWRes (P : FP) (i k : Nat) (out : List Byte) (c : VaCur) (os' : OS) (Pv : BitVec 32) : IP :=
  iprop(fFr P.sp ((parseDir (P.fs.drop (i + 1))).widthA (P.args.drop k)) Pv ∗
    fRes P out (vaTake P.R P.O (List.replicate (nW P i) false) c).2 os')

set_option maxHeartbeats 8000000 in
/-- `0x4096a8`: the precision after the `.` at `q`. -/
theorem f_prec {P : FP} (hP : FOk P) {i : Nat} (hIH : fIH P i) {k js : Nat} {out : List Byte} {c c' : VaCur}
    {s1 ss' : List StrR} {b m' : Nat} {os' : OS} {f : Regs} (hD : DS P i k js out c c' s1 ss' b m')
    (hos : SameFds P.os os') (hcfg : Cfg f) (hrip : f .RIP = 0x4096a8#64) (hF : FR P (f .GPR))
    (h7 : (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i) {q : Nat} (hq : q < P.fs.length)
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 q) (hdot : (P.fs ++ [0]).getD q 0 = 46#8)
    (hpw : (pw (P.fs.drop (i + 1))).2.2 = P.fs.drop q) {Pv : BitVec 32} :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fWRes P i k out c os' Pv -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB Hres
  xstep Hc with HB (v := (P.fs ++ [0]).getD (q + 1) 0)
  all_goals try rw [h13, adr_1]
  all_goals try (simpa using (huser (q + 1) (by simp; omega)).canonical)
  all_goals try (simpa using hdat.load1 (i := q + 1) (by simp; omega))
  all_goals try (simpa using hdat.readable hfit hP.pf (n := 1) (off := q + 1) (by simp; omega))
  xstep Hc
  xstep Hc
  simp (disch := decide) only [rax0, vector_set!_getElem!_self, sw8, cmp8] at hrip
  by_cases hs : (P.fs ++ [0]).getD (q + 1) 0 = 42#8
  · rw [if_pos hs] at hrip
    have hq1 : q + 1 < P.fs.length := fz_lt (by omega) (by rw [hs]; decide)
    have hpp := pprec_star hq1 hdot hs
    rw [← hpw] at hpp
    have hvs : (parseDir (P.fs.drop (i + 1))).valSlot = nW P i + 1 := by
      unfold Dir.valSlot; rw [pd_prec, hpp]; simp
    have hcs : cStar P i c = (vaTake P.R P.O (List.replicate (nW P i + 1) false) c).2 := by
      unfold cStar; rw [hvs]
    obtain ⟨hval, hc', hkm⟩ := hD.va.star (nW P i) (by omega)
    simp only [fWRes]
    icases Hres with ⟨Hfr, Hs, Hos, HK, Hva, Hkp⟩
    generalize hc0 : (vaTake P.R P.O (List.replicate (nW P i) false) c).2 = c0 at *
    ihave ⟨%hvp, Hva⟩ := va_pure $$ Hva
    ihave ⟨Hg, Hb⟩ := va_peek_gp $$ Hva
    rw [ptsN_eq_bytes 4 P.ap]
    xstep Hc with Hg (v := BitVec.ofNat 32 c0.gp)
    all_goals try rw [hF.a]
    all_goals try pfmside4
    ihave Hva := Hb $$ Hg
    have g2 : gpr32 f 0 = BitVec.ofNat 32 c0.gp := by unfold gpr32; pfxreg; simp
    xstep Hc; xstep Hc
    rw [g2] at hrip
    by_cases hgp : c0.gp < 48
    · simp only [vaNext_gp hgp] at hval hc' hkm
      have key : ∀ x : BitVec 32, x ≤ 47#32 →
          ¬(BitVec.ofBool (x.usubOverflow 47#32) = 0#1 ∧ BitVec.ofBool (x - 47#32 == 0) = 0#1) := by
        intro x; bv_decide
      rw [if_neg (key _ (gp_le _ hgp rfl))] at hrip
      ihave ⟨%-, Hg, Hr, Hw⟩ := va_gp hgp $$ Hva
      have a1 : gpr32 f 0 = BitVec.ofNat 32 c0.gp := by unfold gpr32; pfxreg; simp
      xstep Hc
      rw [a1] at hgpr
      have a1 : gpr32 f 0 = BitVec.ofNat 32 c0.gp := by unfold gpr32; pfxreg; simp
      xstep Hc
      rw [a1] at hgpr
      rw [ptsN_eq_bytes 8 (P.ap + 8 + 8)]
      xstep Hc with Hr (v := P.rsa)
      all_goals try rw [hF.a, show P.ap + 16#64 = P.ap + 8 + 8 by bv_omega]
      all_goals try mside
      rw [ptsN_eq_bytes 4 P.ap]
      have a1 : gpr32 f 0 = BitVec.ofNat 32 c0.gp + 8#32 := by unfold gpr32; pfxreg; simp
      xstep Hc with Hg writes (bytesOf 4 (BitVec.ofNat 32 (c0.gp + 8)))
      all_goals try rw [hF.a]
      all_goals try rw [a1, ofNat32_add8]
      all_goals try pfmside4
      ihave Hg := ptsN_of_bytes $$ Hg
      ihave ⟨Hx, Hw⟩ := Hw $$ Hg Hr
      have T := f_pst hP hIH hD hos hcfg hrip (by xfr') (by pfxreg; exact h7) (q := q) (by omega)
        (by pfxreg; exact h13) hpp (a := P.rsa + BitVec.ofNat 64 c0.gp) (dq := P.dqr) (p := P.pr)
        (v := P.R.getD (c0.gp / 8) 0) (by pfxreg; exact rsa_gp _ _ hgp) hP.prr hval (Pv := Pv)
      try rw [hcs] at T
      rw [← hc'] at T
      iapply T $$ Ht Hc HR HB
      isplitl [Hfr]; · iexact Hfr
      isplitl [Hs]; · iexact Hs
      isplitl [Hos]; · iexact Hos
      isplitl [HK]; · iexact HK
      isplitl [Hx]; · iexact Hx
      isplitl [Hw]; · iexact Hw
      iexact Hkp
    · have hgp' : c0.gp = 48 := by omega
      simp only [vaNext_gov hgp] at hval hc' hkm
      have hk : c0.k < P.O.length := by rw [← hc'] at hkm; simp at hkm; omega
      rw [hgp', if_pos (by decide)] at hrip
      ihave ⟨Ho, Hw⟩ := va_ov hk $$ Hva
      rw [ptsN_eq_bytes 8 (P.ap + 8)]
      xstep Hc with Ho (v := P.ov + BitVec.ofNat 64 (8 * c0.k))
      all_goals try rw [hF.a, show P.ap + 8#64 = P.ap + 8 by bv_omega]
      all_goals try mside
      xstep Hc
      xstep Hc with Ho writes (bytesOf 8 (P.ov + BitVec.ofNat 64 (8 * c0.k) + 8))
      all_goals try rw [hF.a, show P.ap + 8#64 = P.ap + 8 by bv_omega]
      all_goals try mside
      xstep Hc
      ihave Ho := ptsN_of_bytes $$ Ho
      ihave ⟨Hx, Hw⟩ := Hw $$ Ho
      have T := f_pst hP hIH hD hos hcfg hrip (by xfr') (by pfxreg; exact h7) (q := q) (by omega)
        (by pfxreg; exact h13) hpp (a := P.ov + BitVec.ofNat 64 (8 * c0.k)) (dq := P.dqa) (p := P.pa)
        (v := P.O.getD c0.k 0) (by pfxreg) hP.pa hval (Pv := Pv)
      try rw [hcs] at T
      rw [← hc'] at T
      iapply T $$ Ht Hc HR HB
      isplitl [Hfr]; · iexact Hfr
      isplitl [Hs]; · iexact Hs
      isplitl [Hos]; · iexact Hos
      isplitl [HK]; · iexact HK
      isplitl [Hx]; · iexact Hx
      isplitl [Hw]; · iexact Hw
      iexact Hkp
  · rw [if_neg hs] at hrip
    have hpp := pprec_num hq hdot hs
    rw [← hpw] at hpp
    have hvs : (parseDir (P.fs.drop (i + 1))).valSlot = nW P i := by
      unfold Dir.valSlot; rw [pd_prec, hpp]; simp
    have hcs : cStar P i c = (vaTake P.R P.O (List.replicate (nW P i) false) c).2 := by
      unfold cStar; rw [hvs]
    simp only [fWRes]; rw [← hcs]
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    simp only [ja_dig] at hrip
    by_cases hdg : IsDig ((P.fs ++ [0]).getD (q + 1) 0)
    · rw [if_neg (fun h => h hdg)] at hrip
      have hq' : q + 1 < P.fs.length := fz_lt (by omega) (by intro h; rw [h] at hdg; exact absurd hdg (by decide))
      have hd57 := hdg.2
      have hw' : (if 0 < 214748354 then 0 * 10 + (((P.fs ++ [0]).getD (q + 1) 0).toNat - 48) else 0) < 2 ^ 31 := by
        split <;> omega
      xstep Hc
      iapply (f_pbody (q := q + 1) (v := 0) (f_ploop hP hIH hD hos _ (q + 1) _ rfl hq' hw'
          (by rw [hpp, pnum_step (by omega), if_pos hdg])) hcfg hrip (by xfr) (by pfxreg; exact h7)
        (by pfxreg; rw [h13, adr_1]) (by pfxreg) hdg (by pfxreg <;> rfl) (by decide)) $$ Ht Hc HR HB Hres
    · rw [if_pos hdg] at hrip
      iapply (f_pend hP hIH hD hos hcfg hrip (by xfr) (by pfxreg; exact h7) (q := q + 1) (v := 0) (by omega)
        (by pfxreg; rw [h13, adr_1]) (by pfxreg) (by pfxreg <;> rfl)
        (by rw [hpp, pnum_step (by omega), if_neg hdg])) $$ Ht Hc HR HB Hres

end SafeJIT.X86.Sep
