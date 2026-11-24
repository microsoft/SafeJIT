/-
`__fmt`: fetching an integer directive's argument from the `va_list`.
-/
import SafeJIT.X86.Sep.PrintfIntH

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
variable [SafeJIT.Holds SafeJIT.X86.Sep.fmt_int_spec.Stmt]

omit G in
theorem int_hasArg {d : Dir} (h : d.isInt = true) : d.hasArg = true := by
  simp [Dir.hasArg, h]

omit G in
theorem int_ndbl {d : Dir} (h : d.isInt = true) : (d.conv == 101 || d.conv == 69) = false := by
  simp only [Dir.isInt, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (((h | h) | h) | h) | h <;> simp [h]

omit G in
theorem gp_le {x : BitVec 32} : ∀ n, n < 48 → x = BitVec.ofNat 32 n → x ≤ 47#32 := by
  intro n hn hx; subst hx; rw [BitVec.le_def, BitVec.toNat_ofNat]; simp; omega

omit G in
theorem ofNat32_add8 (n : Nat) : BitVec.ofNat 32 n + 8#32 = BitVec.ofNat 32 (n + 8) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

omit G in
theorem rsa_gp (rsa : Addr) (n : Nat) (hn : n < 48) :
    BitVec.setWidth 64 (BitVec.ofNat 32 n) + rsa = rsa + BitVec.ofNat 64 n := by
  rw [BitVec.add_comm]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega

set_option maxHeartbeats 8000000 in
/-- `0x40972d`: fetch a 32-bit `%u`/`%x`/`%X` argument; EDX is `gp_offset`. -/
theorem f_uf4 {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} {f : Regs}
    (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hcfg : Cfg f) (hrip : f .RIP = 0x40972d#64) (hF : FR P (f .GPR))
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (hint : (parseDir (P.fs.drop (i + 1))).isInt = true)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 (cStar P i c).gp) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fDirRes P i k out c os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  obtain ⟨hval, hc'⟩ := hD.va.val (int_hasArg hint)
  have hkm := hD.va.kmid.2 (int_hasArg hint)
  rw [int_ndbl hint] at hval hc' hkm
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB ⟨Hfr, Hs, Hos, HK, Hva, Hkp⟩
  generalize hc0 : cStar P i c = c0 at *
  have hc0' : (vaTake P.R P.O (List.replicate (parseDir (P.fs.drop (i + 1))).valSlot false) c).2 = c0 := hc0
  rw [hc0'] at hval hc' hkm
  ihave ⟨%hvp, Hva⟩ := va_pure $$ Hva
  have g2 : gpr32 f 2 = BitVec.ofNat 32 c0.gp := by unfold gpr32; rw [hG]; exact h2
  xstep Hc; xstep Hc
  rw [g2] at hrip
  by_cases hgp : c0.gp < 48
  · simp only [vaNext_gp hgp] at hval hc' hkm
    have key : ∀ x : BitVec 32, x ≤ 47#32 →
        ¬(BitVec.ofBool (x.usubOverflow 47#32) = 0#1 ∧ BitVec.ofBool (x - 47#32 == 0) = 0#1) := by
      intro x; bv_decide
    rw [if_neg (key _ (gp_le _ hgp rfl))] at hrip
    ihave ⟨%-, Hg, Hr, Hw⟩ := va_gp hgp $$ Hva
    have a1 : gpr32 f 2 = BitVec.ofNat 32 c0.gp := by unfold gpr32; rw [hgpr]; exact h2
    xstep Hc
    rw [a1] at hgpr
    have a1 : gpr32 f 2 = BitVec.ofNat 32 c0.gp := by unfold gpr32; pfxreg; exact h2
    xstep Hc
    rw [a1] at hgpr
    rw [ptsN_eq_bytes 8 (P.ap + 8 + 8)]
    xstep Hc with Hr (v := P.rsa)
    all_goals try rw [hF.a, show P.ap + 16#64 = P.ap + 8 + 8 by bv_omega]
    all_goals try mside
    rw [ptsN_eq_bytes 4 P.ap]
    have a1 : gpr32 f 2 = BitVec.ofNat 32 c0.gp + 8#32 := by unfold gpr32; pfxreg; simp
    xstep Hc with Hg writes (bytesOf 4 (BitVec.ofNat 32 (c0.gp + 8)))
    all_goals try rw [hF.a]
    all_goals try rw [a1, ofNat32_add8]
    all_goals try pfmside4
    ihave Hg := ptsN_of_bytes $$ Hg
    ihave ⟨Hx, Hw⟩ := Hw $$ Hg Hr
    have T := f_uld4 hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hint
      (a := P.rsa + BitVec.ofNat 64 c0.gp) (dq := P.dqr) (p := P.pr) (v := P.R.getD (c0.gp / 8) 0)
      (by pfxreg; exact rsa_gp _ _ hgp) hP.prr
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
    have hk : c0.k < P.O.length := by omega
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
    have T := f_uld4 hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hint
      (a := P.ov + BitVec.ofNat 64 (8 * c0.k)) (dq := P.dqa) (p := P.pa) (v := P.O.getD c0.k 0) (by pfxreg) hP.pa
    rw [← hc'] at T
    iapply T $$ Ht Hc HR HB
    isplitl [Hfr]; · iexact Hfr
    isplitl [Hs]; · iexact Hs
    isplitl [Hos]; · iexact Hos
    isplitl [HK]; · iexact HK
    isplitl [Hx]; · iexact Hx
    isplitl [Hw]; · iexact Hw
    iexact Hkp

set_option maxHeartbeats 8000000 in
/-- `0x409760`: fetch a 64-bit `%u`/`%x`/`%X` argument; EDX is `gp_offset`. -/
theorem f_uf8 {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} {f : Regs}
    (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hcfg : Cfg f) (hrip : f .RIP = 0x409760#64) (hF : FR P (f .GPR))
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (hint : (parseDir (P.fs.drop (i + 1))).isInt = true)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 (cStar P i c).gp) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fDirRes P i k out c os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  obtain ⟨hval, hc'⟩ := hD.va.val (int_hasArg hint)
  have hkm := hD.va.kmid.2 (int_hasArg hint)
  rw [int_ndbl hint] at hval hc' hkm
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB ⟨Hfr, Hs, Hos, HK, Hva, Hkp⟩
  generalize hc0 : cStar P i c = c0 at *
  have hc0' : (vaTake P.R P.O (List.replicate (parseDir (P.fs.drop (i + 1))).valSlot false) c).2 = c0 := hc0
  rw [hc0'] at hval hc' hkm
  ihave ⟨%hvp, Hva⟩ := va_pure $$ Hva
  have g2 : gpr32 f 2 = BitVec.ofNat 32 c0.gp := by unfold gpr32; rw [hG]; exact h2
  xstep Hc; xstep Hc
  rw [g2] at hrip
  by_cases hgp : c0.gp < 48
  · simp only [vaNext_gp hgp] at hval hc' hkm
    have key : ∀ x : BitVec 32, x ≤ 47#32 →
        (BitVec.ofBool (x.usubOverflow 47#32) = 1#1 ∨ BitVec.ofBool (x - 47#32 == 0) = 1#1) := by
      intro x; bv_decide
    rw [if_pos (key _ (gp_le _ hgp rfl))] at hrip
    ihave ⟨%-, Hg, Hr, Hw⟩ := va_gp hgp $$ Hva
    have a1 : gpr32 f 2 = BitVec.ofNat 32 c0.gp := by unfold gpr32; rw [hgpr]; exact h2
    xstep Hc
    rw [a1] at hgpr
    have a1 : gpr32 f 2 = BitVec.ofNat 32 c0.gp := by unfold gpr32; pfxreg; exact h2
    xstep Hc
    rw [a1] at hgpr
    rw [ptsN_eq_bytes 8 (P.ap + 8 + 8)]
    xstep Hc with Hr (v := P.rsa)
    all_goals try rw [hF.a, show P.ap + 16#64 = P.ap + 8 + 8 by bv_omega]
    all_goals try mside
    rw [ptsN_eq_bytes 4 P.ap]
    have a1 : gpr32 f 2 = BitVec.ofNat 32 c0.gp + 8#32 := by unfold gpr32; pfxreg; simp
    xstep Hc with Hg writes (bytesOf 4 (BitVec.ofNat 32 (c0.gp + 8)))
    all_goals try rw [hF.a]
    all_goals try rw [a1, ofNat32_add8]
    all_goals try pfmside4
    xstep Hc
    ihave Hg := ptsN_of_bytes $$ Hg
    ihave ⟨Hx, Hw⟩ := Hw $$ Hg Hr
    have T := f_uld8 hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hint
      (a := P.rsa + BitVec.ofNat 64 c0.gp) (dq := P.dqr) (p := P.pr) (v := P.R.getD (c0.gp / 8) 0)
      (by pfxreg; exact rsa_gp _ _ hgp) hP.prr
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
    have hk : c0.k < P.O.length := by omega
    rw [hgp', if_neg (by decide)] at hrip
    ihave ⟨Ho, Hw⟩ := va_ov hk $$ Hva
    rw [ptsN_eq_bytes 8 (P.ap + 8)]
    xstep Hc with Ho (v := P.ov + BitVec.ofNat 64 (8 * c0.k))
    all_goals try rw [hF.a, show P.ap + 8#64 = P.ap + 8 by bv_omega]
    all_goals try mside
    xstep Hc
    xstep Hc with Ho writes (bytesOf 8 (P.ov + BitVec.ofNat 64 (8 * c0.k) + 8))
    all_goals try rw [hF.a, show P.ap + 8#64 = P.ap + 8 by bv_omega]
    all_goals try mside
    ihave Ho := ptsN_of_bytes $$ Ho
    ihave ⟨Hx, Hw⟩ := Hw $$ Ho
    have T := f_uld8 hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hint
      (a := P.ov + BitVec.ofNat 64 (8 * c0.k)) (dq := P.dqa) (p := P.pa) (v := P.O.getD c0.k 0) (by pfxreg) hP.pa
    rw [← hc'] at T
    iapply T $$ Ht Hc HR HB
    isplitl [Hfr]; · iexact Hfr
    isplitl [Hs]; · iexact Hs
    isplitl [Hos]; · iexact Hos
    isplitl [HK]; · iexact HK
    isplitl [Hx]; · iexact Hx
    isplitl [Hw]; · iexact Hw
    iexact Hkp

set_option maxHeartbeats 8000000 in
/-- `0x409a00`: fetch a 64-bit `%d`/`%i` argument; EAX is `gp_offset`. -/
theorem f_sf8a {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} {f : Regs}
    (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hcfg : Cfg f) (hrip : f .RIP = 0x409a00#64) (hF : FR P (f .GPR))
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (hint : (parseDir (P.fs.drop (i + 1))).isInt = true)
    (h2 : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (cStar P i c).gp) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fDirRes P i k out c os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  obtain ⟨hval, hc'⟩ := hD.va.val (int_hasArg hint)
  have hkm := hD.va.kmid.2 (int_hasArg hint)
  rw [int_ndbl hint] at hval hc' hkm
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB ⟨Hfr, Hs, Hos, HK, Hva, Hkp⟩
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
    rw [ptsN_eq_bytes 4 P.ap]
    have a1 : gpr32 f 0 = BitVec.ofNat 32 c0.gp + 8#32 := by unfold gpr32; pfxreg; simp
    xstep Hc with Hg writes (bytesOf 4 (BitVec.ofNat 32 (c0.gp + 8)))
    all_goals try rw [hF.a]
    all_goals try rw [a1, ofNat32_add8]
    all_goals try pfmside4
    ihave Hg := ptsN_of_bytes $$ Hg
    ihave ⟨Hx, Hw⟩ := Hw $$ Hg Hr
    have T := f_sld8a hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hint
      (a := P.rsa + BitVec.ofNat 64 c0.gp) (dq := P.dqr) (p := P.pr) (v := P.R.getD (c0.gp / 8) 0)
      (by pfxreg; exact rsa_gp _ _ hgp) hP.prr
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
    have hk : c0.k < P.O.length := by omega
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
    have T := f_sld8a hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hint
      (a := P.ov + BitVec.ofNat 64 (8 * c0.k)) (dq := P.dqa) (p := P.pa) (v := P.O.getD c0.k 0) (by pfxreg) hP.pa
    rw [← hc'] at T
    iapply T $$ Ht Hc HR HB
    isplitl [Hfr]; · iexact Hfr
    isplitl [Hs]; · iexact Hs
    isplitl [Hos]; · iexact Hos
    isplitl [HK]; · iexact HK
    isplitl [Hx]; · iexact Hx
    isplitl [Hw]; · iexact Hw
    iexact Hkp

set_option maxHeartbeats 8000000 in
/-- `0x409acc`: fetch a 64-bit `%zd` argument; EAX is `gp_offset`. -/
theorem f_sf8b {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} {f : Regs}
    (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hcfg : Cfg f) (hrip : f .RIP = 0x409acc#64) (hF : FR P (f .GPR))
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (hint : (parseDir (P.fs.drop (i + 1))).isInt = true)
    (h2 : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (cStar P i c).gp) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fDirRes P i k out c os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  obtain ⟨hval, hc'⟩ := hD.va.val (int_hasArg hint)
  have hkm := hD.va.kmid.2 (int_hasArg hint)
  rw [int_ndbl hint] at hval hc' hkm
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB ⟨Hfr, Hs, Hos, HK, Hva, Hkp⟩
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
    rw [ptsN_eq_bytes 4 P.ap]
    have a1 : gpr32 f 0 = BitVec.ofNat 32 c0.gp + 8#32 := by unfold gpr32; pfxreg; simp
    xstep Hc with Hg writes (bytesOf 4 (BitVec.ofNat 32 (c0.gp + 8)))
    all_goals try rw [hF.a]
    all_goals try rw [a1, ofNat32_add8]
    all_goals try pfmside4
    ihave Hg := ptsN_of_bytes $$ Hg
    ihave ⟨Hx, Hw⟩ := Hw $$ Hg Hr
    have T := f_sld8b hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hint
      (a := P.rsa + BitVec.ofNat 64 c0.gp) (dq := P.dqr) (p := P.pr) (v := P.R.getD (c0.gp / 8) 0)
      (by pfxreg; exact rsa_gp _ _ hgp) hP.prr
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
    have hk : c0.k < P.O.length := by omega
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
    have T := f_sld8b hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hint
      (a := P.ov + BitVec.ofNat 64 (8 * c0.k)) (dq := P.dqa) (p := P.pa) (v := P.O.getD c0.k 0) (by pfxreg) hP.pa
    rw [← hc'] at T
    iapply T $$ Ht Hc HR HB
    isplitl [Hfr]; · iexact Hfr
    isplitl [Hs]; · iexact Hs
    isplitl [Hos]; · iexact Hos
    isplitl [HK]; · iexact HK
    isplitl [Hx]; · iexact Hx
    isplitl [Hw]; · iexact Hw
    iexact Hkp

set_option maxHeartbeats 8000000 in
/-- `0x4097c7`: fetch a 32-bit `%d`/`%i` argument; EAX is `gp_offset`. -/
theorem f_sf4 {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} {f : Regs}
    (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hcfg : Cfg f) (hrip : f .RIP = 0x4097c7#64) (hF : FR P (f .GPR))
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (hint : (parseDir (P.fs.drop (i + 1))).isInt = true)
    (h2 : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (cStar P i c).gp) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fDirRes P i k out c os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  obtain ⟨hval, hc'⟩ := hD.va.val (int_hasArg hint)
  have hkm := hD.va.kmid.2 (int_hasArg hint)
  rw [int_ndbl hint] at hval hc' hkm
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB ⟨Hfr, Hs, Hos, HK, Hva, Hkp⟩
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
        (BitVec.ofBool (x.usubOverflow 47#32) = 1#1 ∨ BitVec.ofBool (x - 47#32 == 0) = 1#1) := by
      intro x; bv_decide
    rw [if_pos (key _ (gp_le _ hgp rfl))] at hrip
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
    rw [ptsN_eq_bytes 4 P.ap]
    have a1 : gpr32 f 0 = BitVec.ofNat 32 c0.gp + 8#32 := by unfold gpr32; pfxreg; simp
    xstep Hc with Hg writes (bytesOf 4 (BitVec.ofNat 32 (c0.gp + 8)))
    all_goals try rw [hF.a]
    all_goals try rw [a1, ofNat32_add8]
    all_goals try pfmside4
    xstep Hc
    ihave Hg := ptsN_of_bytes $$ Hg
    ihave ⟨Hx, Hw⟩ := Hw $$ Hg Hr
    have T := f_sld4 hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hint
      (a := P.rsa + BitVec.ofNat 64 c0.gp) (dq := P.dqr) (p := P.pr) (v := P.R.getD (c0.gp / 8) 0)
      (by pfxreg; exact rsa_gp _ _ hgp) hP.prr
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
    have hk : c0.k < P.O.length := by omega
    rw [hgp', if_neg (by decide)] at hrip
    ihave ⟨Ho, Hw⟩ := va_ov hk $$ Hva
    rw [ptsN_eq_bytes 8 (P.ap + 8)]
    xstep Hc with Ho (v := P.ov + BitVec.ofNat 64 (8 * c0.k))
    all_goals try rw [hF.a, show P.ap + 8#64 = P.ap + 8 by bv_omega]
    all_goals try mside
    xstep Hc
    xstep Hc with Ho writes (bytesOf 8 (P.ov + BitVec.ofNat 64 (8 * c0.k) + 8))
    all_goals try rw [hF.a, show P.ap + 8#64 = P.ap + 8 by bv_omega]
    all_goals try mside
    ihave Ho := ptsN_of_bytes $$ Ho
    ihave ⟨Hx, Hw⟩ := Hw $$ Ho
    have T := f_sld4 hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hint
      (a := P.ov + BitVec.ofNat 64 (8 * c0.k)) (dq := P.dqa) (p := P.pa) (v := P.O.getD c0.k 0) (by pfxreg) hP.pa
    rw [← hc'] at T
    iapply T $$ Ht Hc HR HB
    isplitl [Hfr]; · iexact Hfr
    isplitl [Hs]; · iexact Hs
    isplitl [Hos]; · iexact Hos
    isplitl [HK]; · iexact HK
    isplitl [Hx]; · iexact Hx
    isplitl [Hw]; · iexact Hw
    iexact Hkp

/-- The unsigned conversions. -/
abbrev CUns (cv : Byte) : Prop := cv = 117 ∨ cv = 120 ∨ cv = 88

set_option maxHeartbeats 8000000 in
/-- `0x40971a`: `%u`/`%x`/`%X`. -/
theorem f_uns {P : FP} (hP : FOk P) {i : Nat} (hIH : fIH P i) : fHd P i 0x40971a#64 CUns := by
  intro k js out c c' s1 ss' b m' os' f hD hos hcfg hrip hF h7 h13 h0 hC
  have hint : (parseDir (P.fs.drop (i + 1))).isInt = true := by
    rcases hC with h | h | h <;> simp [Dir.isInt, h]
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
  have hg : ∀ G : Vector (BitVec 64) 16, G[2]! = BitVec.setWidth 64 (BitVec.ofNat 32 (cStar P i c).gp) →
      G[2]!.setWidth 32 = BitVec.ofNat 32 (cStar P i c).gp := by
    intro G h; rw [h]; simp
  xstep Hc; xstep Hc
  split at hrip
  · iapply (f_uf8 hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hint (hg _ (by pfxreg))) $$ Ht Hc HR HB Hr
  xstep Hc; xstep Hc
  split at hrip
  · iapply (f_uf8 hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hint (hg _ (by pfxreg))) $$ Ht Hc HR HB Hr
  xstep Hc; xstep Hc
  split at hrip
  · iapply (f_uf8 hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hint (hg _ (by pfxreg))) $$ Ht Hc HR HB Hr
  iapply (f_uf4 hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hint (hg _ (by pfxreg))) $$ Ht Hc HR HB Hr

/-- The signed conversions. -/
abbrev CSgn (cv : Byte) : Prop := cv = 100 ∨ cv = 105

set_option maxHeartbeats 8000000 in
/-- `0x4097a8`: `%d`/`%i`. -/
theorem f_sgn {P : FP} (hP : FOk P) {i : Nat} (hIH : fIH P i) : fHd P i 0x4097a8#64 CSgn := by
  intro k js out c c' s1 ss' b m' os' f hD hos hcfg hrip hF h7 h13 h0 hC
  have hint : (parseDir (P.fs.drop (i + 1))).isInt = true := by
    rcases hC with h | h <;> simp [Dir.isInt, h]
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
  have hg : ∀ G : Vector (BitVec 64) 16, G[0]! = BitVec.setWidth 64 (BitVec.ofNat 32 (cStar P i c).gp) →
      G[0]!.setWidth 32 = BitVec.ofNat 32 (cStar P i c).gp := by
    intro G h; rw [h]; simp
  xstep Hc; xstep Hc
  split at hrip
  · iapply (f_sf8a hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hint (hg _ (by pfxreg))) $$ Ht Hc HR HB Hr
  xstep Hc; xstep Hc
  split at hrip
  · iapply (f_sf8a hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hint (hg _ (by pfxreg))) $$ Ht Hc HR HB Hr
  xstep Hc; xstep Hc
  split at hrip
  · iapply (f_sf8b hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hint (hg _ (by pfxreg))) $$ Ht Hc HR HB Hr
  iapply (f_sf4 hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hint (hg _ (by pfxreg))) $$ Ht Hc HR HB Hr

end SafeJIT.X86.Sep
