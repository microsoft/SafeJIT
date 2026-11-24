/-
`__fmt`: fetching the `%s` argument (`0x409862`).
-/
import SafeJIT.X86.Sep.PrintfS3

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

omit G in
theorem s_hasArg {d : Dir} (h : d.conv = 115) : d.hasArg = true := by
  simp [Dir.hasArg, h]

omit G in
theorem s_ndbl {d : Dir} (h : d.conv = 115) : (d.conv == 101 || d.conv == 69) = false := by
  simp [h]

omit G in
theorem s_paddr (x s : BitVec 64) (h : x = s - 88) : x + 32#64 = s - 72 + 16 := by subst h; bv_decide

/-- The resources while the `%s` argument cell is open. -/
abbrev fSC (P : FP) (i k : Nat) (out : List Byte) (c' : VaCur) (os' : OS) (a : Addr) (dq : DFrac) (p : Perm)
    (v : BitVec 64) : IP :=
  iprop(fFr P.sp ((parseDir (P.fs.drop (i + 1))).widthA (P.args.drop k))
      ((parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k)) ∗
    slots (P.sp - 1296) 151 ∗ osIs os' ∗ sinkAt os' P.o (P.acc ++ out) (P.r - out.length) ∗
    ptsN a dq p 8 v ∗ (ptsN a dq p 8 v -∗ vaAt P.ap P.rsa P.ov c' P.dqr P.pr P.dqa P.pa P.R P.O) ∗ fKeep P)

set_option maxHeartbeats 8000000 in
/-- `0x409881`: load the `%s` argument (register save area) and test for NULL. -/
theorem f_sldg {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} {f : Regs} (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hcv : (parseDir (P.fs.drop (i + 1))).conv = 115)
    (hcfg : Cfg f) (hrip : f .RIP = 0x409881#64) (hF : FR P (f .GPR))
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (h1 : (f .GPR)[1]!.setWidth 32 = (parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k))
    {a : Addr} {dq : DFrac} {p : Perm} {v : BitVec 64} (h2 : (f .GPR)[2]! = a) (hp : p.r = true)
    (hv : v = (P.args.drop k).getD (parseDir (P.fs.drop (i + 1))).valSlot 0) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fSC P i k out c' os' a dq p v -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB ⟨Hfr, Hs, Hos, HK, Hx, Hw, Hkp⟩
  rw [ptsN_eq_bytes 8 a v]
  xstep Hc with Hx (v := v)
  all_goals try rw [h2]
  all_goals try (simpa using hdat.readable hfit hp (n := 8) (off := 0) (by simp [bytesOf_qword, qword]))
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [← ptsN_eq_bytes 8 a v]
  ihave Hva := Hw $$ Hx
  by_cases h0 : v = 0
  · subst h0
    rw [if_pos (by decide)] at hrip
    iapply (f_snull hP hD hos hIH hcv hcfg hrip (by xfr') (by pfxreg; exact h13) (by pfxreg; exact h1) hv.symm)
      $$ Ht Hc HR HB
    isplitl [Hfr]; · iexact Hfr
    isplitl [Hs]; · iexact Hs
    isplitl [Hos]; · iexact Hos
    isplitl [HK]; · iexact HK
    isplitl [Hva]; · iexact Hva
    iexact Hkp
  · rw [if_neg (by intro h; apply h0; revert h; bv_decide)] at hrip
    iapply (f_snn hP hD hos hIH hcv hcfg hrip (by xfr') (by pfxreg; exact h13) (by pfxreg; exact h1)
      (by pfxreg; exact hv) (hv ▸ h0)) $$ Ht Hc HR HB
    isplitl [Hfr]; · iexact Hfr
    isplitl [Hs]; · iexact Hs
    isplitl [Hos]; · iexact Hos
    isplitl [HK]; · iexact HK
    isplitl [Hva]; · iexact Hva
    iexact Hkp

set_option maxHeartbeats 8000000 in
/-- `0x4099a4`: load the `%s` argument (overflow area) and test for NULL. -/
theorem f_sldo {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} {f : Regs} (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hcv : (parseDir (P.fs.drop (i + 1))).conv = 115)
    (hcfg : Cfg f) (hrip : f .RIP = 0x4099a4#64) (hF : FR P (f .GPR))
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (h1 : (f .GPR)[1]!.setWidth 32 = (parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k))
    {a : Addr} {dq : DFrac} {p : Perm} {v : BitVec 64} (h2 : (f .GPR)[2]! = a) (hp : p.r = true)
    (hv : v = (P.args.drop k).getD (parseDir (P.fs.drop (i + 1))).valSlot 0) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fSC P i k out c' os' a dq p v -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB ⟨Hfr, Hs, Hos, HK, Hx, Hw, Hkp⟩
  rw [ptsN_eq_bytes 8 a v]
  xstep Hc with Hx (v := v)
  all_goals try rw [h2]
  all_goals try (simpa using hdat.readable hfit hp (n := 8) (off := 0) (by simp [bytesOf_qword, qword]))
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [← ptsN_eq_bytes 8 a v]
  ihave Hva := Hw $$ Hx
  by_cases h0 : v = 0
  · subst h0
    rw [if_neg (by decide)] at hrip
    iapply (f_snull hP hD hos hIH hcv hcfg hrip (by xfr') (by pfxreg; exact h13) (by pfxreg; exact h1) hv.symm)
      $$ Ht Hc HR HB
    isplitl [Hfr]; · iexact Hfr
    isplitl [Hs]; · iexact Hs
    isplitl [Hos]; · iexact Hos
    isplitl [HK]; · iexact HK
    isplitl [Hva]; · iexact Hva
    iexact Hkp
  · rw [if_pos (by revert h0; bv_decide)] at hrip
    iapply (f_snn hP hD hos hIH hcv hcfg hrip (by xfr') (by pfxreg; exact h13) (by pfxreg; exact h1)
      (by pfxreg; exact hv) (hv ▸ h0)) $$ Ht Hc HR HB
    isplitl [Hfr]; · iexact Hfr
    isplitl [Hs]; · iexact Hs
    isplitl [Hos]; · iexact Hos
    isplitl [HK]; · iexact HK
    isplitl [Hva]; · iexact Hva
    iexact Hkp

set_option maxHeartbeats 8000000 in
/-- `0x409866`: fetch the `%s` argument from the `va_list`. -/
theorem f_sf {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} {f : Regs}
    (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hcfg : Cfg f) (hrip : f .RIP = 0x409866#64) (hF : FR P (f .GPR))
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (hcv : (parseDir (P.fs.drop (i + 1))).conv = 115)
    (h2 : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (cStar P i c).gp) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fDirRes P i k out c os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  obtain ⟨hval, hc'⟩ := hD.va.val (s_hasArg hcv)
  have hkm := hD.va.kmid.2 (s_hasArg hcv)
  rw [s_ndbl hcv] at hval hc' hkm
  generalize hG : f .GPR = G1 at *
  have h4 := hF.s
  have hpa : G1[4]! + 32#64 = P.sp - 72 + 16 := s_paddr _ _ h4
  iintro #Ht #Hc #HR HB ⟨⟨Hsp, Hpv, Hj, H88, H80, H48, H40⟩, Hs, Hos, HK, Hva, Hkp⟩
  generalize hc0 : cStar P i c = c0 at *
  have hc0' : (vaTake P.R P.O (List.replicate (parseDir (P.fs.drop (i + 1))).valSlot false) c).2 = c0 := hc0
  rw [hc0'] at hval hc' hkm
  ihave ⟨%hvp, Hva⟩ := va_pure $$ Hva
  have g2 : gpr32 f 0 = BitVec.ofNat 32 c0.gp := by unfold gpr32; rw [hG]; exact h2
  xstep Hc; xstep Hc
  rw [g2] at hrip
  by_cases hgp : c0.gp < 48
  · simp only [vaNext_gp hgp] at hval hc' hkm
    have key : ∀ x : BitVec 32, x ≤ 47#32 →
        ¬(BitVec.ofBool (x.usubOverflow 47#32) = 0#1 ∧ BitVec.ofBool (x - 47#32 == 0) = 0#1) := by
      intro x; bv_decide
    rw [if_neg (key _ (gp_le _ hgp rfl))] at hrip
    ihave ⟨%-, Hg, Hr, Hw⟩ := va_gp hgp $$ Hva
    have a1 : gpr32 f 0 = BitVec.ofNat 32 c0.gp := by unfold gpr32; rw [hgpr]; exact h2
    xstep Hc
    rw [a1] at hgpr
    have a1 : gpr32 f 0 = BitVec.ofNat 32 c0.gp := by unfold gpr32; pfxreg; exact h2
    xstep Hc
    rw [a1] at hgpr
    rw [ptsN_eq_bytes 8 (P.ap + 8 + 8)]
    xstep Hc with Hr (v := P.rsa)
    all_goals try rw [hF.a, show P.ap + 16#64 = P.ap + 8 + 8 by bv_omega]
    all_goals try mside
    rw [ptsN_eq_bytes 4 (P.sp - 72 + 16)]
    xstep Hc with Hpv (v := (parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k))
    all_goals try rw [hpa]
    all_goals try pfmside4
    rw [ptsN_eq_bytes 4 P.ap]
    have a1 : gpr32 f 0 = BitVec.ofNat 32 c0.gp + 8#32 := by unfold gpr32; pfxreg; simp
    xstep Hc with Hg writes (bytesOf 4 (BitVec.ofNat 32 (c0.gp + 8)))
    all_goals try rw [hF.a]
    all_goals try rw [a1, ofNat32_add8]
    all_goals try pfmside4
    ihave Hg := ptsN_of_bytes $$ Hg
    rw [← ptsN_eq_bytes 4 (P.sp - 72 + 16)]
    ihave ⟨Hx, Hw⟩ := Hw $$ Hg Hr
    have T := f_sldg hP hD hos hIH hcv hcfg hrip (by xfr') (by pfxreg; exact h13) (by pfxreg; simp)
      (a := P.rsa + BitVec.ofNat 64 c0.gp) (dq := P.dqr) (p := P.pr) (v := P.R.getD (c0.gp / 8) 0)
      (by pfxreg; exact rsa_gp _ _ hgp) hP.prr (by first | exact hval | exact hval.symm)
    rw [← hc'] at T
    iapply T $$ Ht Hc HR HB
    isplitl [Hsp Hpv Hj H88 H80 H48 H40]
    · isplitl [Hsp]; · iexact Hsp
      isplitl [Hpv]; · iexact Hpv
      iframe Hj H88 H80 H48 H40
    isplitl [Hs]; · iexact Hs
    isplitl [Hos]; · iexact Hos
    isplitl [HK]; · iexact HK
    isplitl [Hx]; · iexact Hx
    isplitl [Hw]; · iexact Hw
    iexact Hkp
  · have hgp' : c0.gp = 48 := by omega
    simp only [vaNext_gov hgp] at hval hc' hkm
    have hk : c0.k < P.O.length := by omega
    rw [hgp', if_pos (by decide)] at hrip
    ihave ⟨Ho, Hw⟩ := va_ov hk $$ Hva
    rw [ptsN_eq_bytes 8 (P.ap + 8)]
    xstep Hc with Ho (v := P.ov + BitVec.ofNat 64 (8 * c0.k))
    all_goals try rw [hF.a, show P.ap + 8#64 = P.ap + 8 by bv_omega]
    all_goals try mside
    rw [ptsN_eq_bytes 4 (P.sp - 72 + 16)]
    xstep Hc with Hpv (v := (parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k))
    all_goals try rw [hpa]
    all_goals try pfmside4
    xstep Hc
    xstep Hc with Ho writes (bytesOf 8 (P.ov + BitVec.ofNat 64 (8 * c0.k) + 8))
    all_goals try rw [hF.a, show P.ap + 8#64 = P.ap + 8 by bv_omega]
    all_goals try mside
    ihave Ho := ptsN_of_bytes $$ Ho
    rw [← ptsN_eq_bytes 4 (P.sp - 72 + 16)]
    ihave ⟨Hx, Hw⟩ := Hw $$ Ho
    have T := f_sldo hP hD hos hIH hcv hcfg hrip (by xfr') (by pfxreg; exact h13) (by pfxreg; simp)
      (a := P.ov + BitVec.ofNat 64 (8 * c0.k)) (dq := P.dqa) (p := P.pa) (v := P.O.getD c0.k 0) (by pfxreg) hP.pa
      (by first | exact hval | exact hval.symm)
    rw [← hc'] at T
    iapply T $$ Ht Hc HR HB
    isplitl [Hsp Hpv Hj H88 H80 H48 H40]
    · isplitl [Hsp]; · iexact Hsp
      isplitl [Hpv]; · iexact Hpv
      iframe Hj H88 H80 H48 H40
    isplitl [Hs]; · iexact Hs
    isplitl [Hos]; · iexact Hos
    isplitl [HK]; · iexact HK
    isplitl [Hx]; · iexact Hx
    isplitl [Hw]; · iexact Hw
    iexact Hkp

set_option maxHeartbeats 8000000 in
/-- `%s`. -/
theorem f_str {P : FP} (hP : FOk P) {i : Nat} (hIH : fIH P i) : fHd P i 0x409862#64 (· = 115) := by
  intro k js out c c' s1 ss' b m' os' f hD hos hcfg hrip hF h7 h13 h0 hcv
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB ⟨Hfr, Hs, Hos, HK, Hva, Hkp⟩
  ihave ⟨Hg, Hb⟩ := va_peek_gp $$ Hva
  rw [ptsN_eq_bytes 4 P.ap]
  xstep Hc with Hg (v := BitVec.ofNat 32 (cStar P i c).gp)
  all_goals try rw [hF.a]
  all_goals try pfmside4
  ihave Hva := Hb $$ Hg
  ihave Hr : fDirRes P i k out c os' $$ [Hfr Hs Hos HK Hva Hkp]
  · isplitl [Hfr]; · iexact Hfr
    isplitl [Hs]; · iexact Hs
    isplitl [Hos]; · iexact Hos
    isplitl [HK]; · iexact HK
    isplitl [Hva]; · iexact Hva
    iexact Hkp
  iapply (f_sf hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hcv (by pfxreg; simp)) $$ Ht Hc HR HB Hr

end SafeJIT.X86.Sep
