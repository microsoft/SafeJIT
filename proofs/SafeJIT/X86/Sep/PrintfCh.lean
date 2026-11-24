/-
`__fmt`: the `%c` directive (`0x409810`).
-/
import SafeJIT.X86.Sep.PrintfC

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
theorem c_hasArg {d : Dir} (h : d.conv = 99) : d.hasArg = true := by
  simp [Dir.hasArg, h]

omit G in
theorem c_ndbl {d : Dir} (h : d.conv = 99) : (d.conv == 101 || d.conv == 69) = false := by
  simp [h]

omit G in
theorem ch_haddr (x s : BitVec 64) (h : x = s - 88) : x - 8#64 + 23#64 = s - 80 + 7 := by subst h; bv_decide
omit G in
theorem ch_haddr2 (x s : BitVec 64) (h : x = s - 88) : x - 8#64 - 8 = s - 104 := by subst h; bv_decide
omit G in
theorem ch_haddr3 (x s : BitVec 64) (h : x = s - 88) : x - 8#64 - 8 + 31#64 = s - 80 + 7 := by subst h; bv_decide
omit G in
theorem ch_haddr4 (x s : BitVec 64) (h : x = s - 88) : x - 8#64 - 8 = s - 104 := by subst h; bv_decide

set_option maxHeartbeats 8000000 in
/-- `0x40982b`: `%c` with the argument at RDX. -/
theorem f_cld {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} {f : Regs}
    (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hcfg : Cfg f) (hrip : f .RIP = 0x40982b#64) (hF : FR P (f .GPR))
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (hcv : (parseDir (P.fs.drop (i + 1))).conv = 99)
    {a : Addr} {dq : DFrac} {p : Perm} {v : BitVec 64} (h2 : (f .GPR)[2]! = a) (hp : p.r = true) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fCell P i k out c' os' a dq p v -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  have hbc : max ((parseDir (P.fs.drop (i + 1))).widthA (P.args.drop k)).toNat 1 ≤ b := hD.dirS.2.2.1 hcv
  have hne : (parseDir (P.fs.drop (i + 1))).conv ≠ 101 := by rw [hcv]; decide
  generalize hG : f .GPR = G1 at *
  have h4 := hF.s
  have haddr : G1[4]! - 8#64 + 23#64 = P.sp - 80 + 7 := ch_haddr _ _ h4
  have haddr2 : G1[4]! - 8#64 - 8 = P.sp - 104 := ch_haddr2 _ _ h4
  have haddr3 : G1[4]! - 8#64 - 8 + 31#64 = P.sp - 80 + 7 := ch_haddr3 _ _ h4
  have haddr4 : G1[4]! - 8#64 - 8 = P.sp - 104 := ch_haddr4 _ _ h4
  iintro #Ht #Hc #HR HB ⟨⟨⟨%l, %z, Hl, Hz, Hwd⟩, Hpv, Hj, H88, H80, H48, H40⟩, Hs, Hos, HK, Hx, Hw, Hkp⟩
  rw [ptsN_eq_bytes 8 a v]
  xstep Hc with Hx (v := v.extractLsb' 0 32)
  all_goals try rw [h2]
  all_goals try (simpa using hdat.readable hfit hp (n := 4) (off := 0) (by simp [bytesOf_qword, qword]))
  all_goals try exact hdat.load4of8 hfit
  all_goals try mside
  ihave Hva := Hw $$ Hx
  rw [ptsN_eq_bytes 4 (P.sp - 72 + 4)]
  xstep Hc with Hz writes (bytesOf 4 0#32)
  all_goals try rw [hF.s, show P.sp - 88 + 20#64 = P.sp - 72 + 4 by bv_omega]
  all_goals try pfmside4
  ihave Hz := ptsN_of_bytes $$ Hz
  xstep Hc
  ihave ⟨⟨%bs, %hl, H7⟩, ⟨%b0, H1⟩⟩ := (word8_last _).1 $$ H80
  obtain ⟨ch, hch⟩ : ∃ x : BitVec 8, x = BitVec.setWidth 8 (BitVec.setWidth 64 (v.extractLsb' 0 32)) := ⟨_, rfl⟩
  xstep Hc with H1 writes (bytesOf 1 ch)
  all_goals try rw [haddr]
  all_goals try (subst hch; exact writes_store _)
  all_goals try (simpa using (huser 0 (by simp [bytesOf])).canonical)
  all_goals try (simpa using hdat.writable hfit rfl (n := 1) (off := 0) (by simp [bytesOf]))
  all_goals try (have := hdat.readable hfit rfl (n := 1) (off := 0) (by simp); simpa using this)
  all_goals try (subst hch; exact hdat.store (n := 1) (by simp) (by decide) _)
  ihave ⟨Hs, Hs2⟩ := (slots_split (b := P.sp - 96) 150 1 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := P.sp - 104) 149 1 (by bv_omega)).1 $$ Hs
  ihave H96 := slots1_word _ $$ Hs2
  ihave ⟨%w1, H104⟩ := slots1_word _ $$ Hs1
  rw [ptsN_eq_bytes 8 (P.sp - 104) w1]
  xstep Hc with H104 writes (bytesOf 8 (1#64))
  all_goals try rw [haddr2]
  all_goals try mside
  ihave H104 := ptsN_of_bytes $$ H104
  xstep Hc
  have h9 : (f .GPR)[9]! = P.sp - 80 + 7 := by pfxreg; exact haddr3
  have hb1 : (bytesOf 1 ch).length = 1 := by simp [bytesOf]
  have hbo : bytesOf 1 ch = [ch] := by simp [bytesOf]
  iapply (f_fcall hP hD hos hIH hcfg hrip (by pfxreg; exact hF.o) (by pfxreg; exact haddr4)
    (by pfxreg; exact hF.z) (by pfxreg; exact hF.a) (by pfxreg; exact hF.r14) (by pfxreg; exact hF.r15)
    (by pfxreg; exact h13) hne (body := bytesOf 1 ch) (dqb := .own 1) (pb := rwPerm) (Q := iprop(bytesAt (P.sp - 80) rwPerm bs ∗ fKeep P))
    rfl (by rw [hb1]; exact hbc))
    $$ Ht Hc HR HB [Hl Hz Hwd] Hpv Hj H88 H48 H40 Hs [H104] H96 Hos HK Hva [H1] [H7 Hkp]
  · iexists l, 0#32; isplitl [Hl]; · iexact Hl
    isplitl [Hz]; · iexact Hz
    iexact Hwd
  · rw [hb1]; iexact H104
  · rw [h9]; iexact H1
  · iframe H7 Hkp
  iintro H1 ⟨H7, Hkp⟩
  isplitl [H7 H1]
  · iapply (word8_last _).2; isplitl [H7]
    · iexists bs; isplitr; · ipureintro; exact hl
      iexact H7
    · iexists ch; rw [h9, ← hbo]; iexact H1
  iexact Hkp

set_option maxHeartbeats 8000000 in
/-- `0x409814`: fetch a `%c` argument; EAX is `gp_offset`. -/
theorem f_cf {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} {f : Regs}
    (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hcfg : Cfg f) (hrip : f .RIP = 0x409814#64) (hF : FR P (f .GPR))
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (hcv : (parseDir (P.fs.drop (i + 1))).conv = 99)
    (h2 : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (cStar P i c).gp) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fDirRes P i k out c os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  obtain ⟨hval, hc'⟩ := hD.va.val (c_hasArg hcv)
  have hkm := hD.va.kmid.2 (c_hasArg hcv)
  rw [c_ndbl hcv] at hval hc' hkm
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
    have T := f_cld hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hcv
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
    have T := f_cld hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hcv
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

theorem f_chr {P : FP} (hP : FOk P) {i : Nat} (hIH : fIH P i) : fHd P i 0x409810#64 (· = 99) := by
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
  iapply (f_cf hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hcv (by pfxreg; simp)) $$ Ht Hc HR HB Hr

end SafeJIT.X86.Sep
