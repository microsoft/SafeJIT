/-
`__fmt`: the `%e`/`%E` directive (`0x409b69`).
-/
import SafeJIT.X86.Sep.PrintfDef
import SafeJIT.X86.Sep.Intf.FmtE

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
variable [SafeJIT.Holds SafeJIT.X86.Sep.fmt_e_spec.Stmt]

omit G in
theorem xmm0_d {n : Nat} (z : Vector (BitVec 512) n) (hn : 0 < n) (v : BitVec 64) :
    ((z.set! 0 (setXmm z[0]! (v.setWidth 128)))[0]!).extractLsb' 0 64 = v := by
  rw [vector_set!_getElem!_self _ _ _ hn]
  unfold setXmm
  generalize z[0]! = a
  bv_decide

set_option maxHeartbeats 8000000 in
/-- `0x409b87`: with the double's address in RDX, call `fmt_e`. -/
theorem f_e_tail {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} {f : Regs} (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hcfg : Cfg f) (hrip : f .RIP = 0x409b87#64) (hF : FR P (f .GPR))
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (hce : (parseDir (P.fs.drop (i + 1))).conv = 101 ∨ (parseDir (P.fs.drop (i + 1))).conv = 69)
    (h1 : (f .GPR)[1]!.setWidth 32 = if (parseDir (P.fs.drop (i + 1))).conv = 69 then 1#32 else 0#32)
    {a : Addr} {dq : DFrac} {p : Perm} (h2 : (f .GPR)[2]! = a) (hp : p.r = true) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fFr P.sp ((parseDir (P.fs.drop (i + 1))).widthA (P.args.drop k))
        ((parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k)) -∗
      slots (P.sp - 1296) 151 -∗ osIs os' -∗ sinkAt os' P.o (P.acc ++ out) (P.r - out.length) -∗
      ptsN a dq p 8 ((P.args.drop k).getD (parseDir (P.fs.drop (i + 1))).valSlot 0) -∗
      (ptsN a dq p 8 ((P.args.drop k).getD (parseDir (P.fs.drop (i + 1))).valSlot 0) -∗
        vaAt P.ap P.rsa P.ov c' P.dqr P.pr P.dqa P.pa P.R P.O) -∗
      fKeep P -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  have hb : eMax ((parseDir (P.fs.drop (i + 1))).widthA (P.args.drop k))
      ((parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k)) ≤ b := hD.dirS.2.2.2.2.2.1 hce
  have hm := hD.hm
  have hmr := hP.mr
  have hr64 := hP.r64
  have hal := hP.al
  generalize hv : (P.args.drop k).getD (parseDir (P.fs.drop (i + 1))).valSlot 0 = v
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB ⟨⟨%l, %z, Hsp⟩, Hpv, Hj, H88, H80, H48, H40⟩ Hs Hos HK Hx Hw ⟨Hsv, Hss, Hbn, Hdig, Hra0, HfK⟩
  rw [ptsN_eq_bytes 8 a v]
  xstep Hc with Hx (v := v)
  all_goals try rw [h2]
  all_goals try (simpa using hdat.readable hfit hp (n := 8) (off := 0) (by simp [bytesOf_qword, qword]))
  all_goals try mside
  have hx0 : ((f .ZMM)[0]!).extractLsb' 0 64 = v := by rw [hzmm]; exact xmm0_d _ (by decide) v
  clear hzmm
  xstep Hc
  have g1 : gpr32 f 1 = if (parseDir (P.fs.drop (i + 1))).conv = 69 then 1#32 else 0#32 := by
    unfold gpr32; pfxreg; exact h1
  xstep Hc
  rw [g1] at hgpr
  xstep Hc
  ihave ⟨Hs, Hs2⟩ := (slots_split (b := P.sp - 96) 150 1 (by bv_omega)).1 $$ Hs
  ihave ⟨%w, Hra⟩ := slots1_word _ $$ Hs2
  rw [ptsN_eq_bytes 8 (P.sp - 96) w]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x409b9a#64 := ⟨_, rfl⟩
  xstep Hc with Hra writes (bytesOf 8 ra1)
  all_goals try rw [hF.s, show P.sp - 88 - 8 = P.sp - 96 by bv_omega]
  all_goals try (subst hra1; mside)
  rw [← hzmm] at hx0
  have q4 : (f .GPR)[4]! = P.sp - 96 := by pfxreg; rw [hF.s]; bv_omega
  have q7 : (f .GPR)[7]! = P.o := by pfxreg; exact hF.o
  have q6 : (f .GPR)[6]! = P.sp - 72 := by pfxreg; rw [hF.s]; bv_omega
  have q2 : (f .GPR)[2]!.setWidth 32 = if (parseDir (P.fs.drop (i + 1))).conv = 69 then 1#32 else 0#32 := by
    pfxreg; split <;> rfl
  have qS : ∀ j ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[j]! = G1[j]! := by
    intro j hj; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> pfxreg
  have M := fmt_e_spec (E := P.E) (Φ := P.Φ) (os := os') (acc := P.acc ++ out) (r := P.r - out.length)
    (left := l) (zero := z) (width := (parseDir (P.fs.drop (i + 1))).widthA (P.args.drop k))
    (prec := (parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k)) (pm := P.pm) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl
    (by rw [q4]; bv_omega) hP.pm (by omega) (by omega)
  rw [q4, q7, q6, show P.sp - 96 - 1200 = P.sp - 1296 by bv_omega] at M
  ihave ⟨-, -, -, -, -, #Hm, #Hd, #He, #Hpad⟩ := HR
  ihave Hra : bytesQ (P.sp - 96) (.own 1) rwPerm (qword ra1) $$ [Hra]
  · rw [← bytesOf_qword]; iexact Hra
  iapply M $$ Ht Hd Hm He Hpad Hs Hos HK Hsp Hpv Hbn Hdig Hra
  iintro %f' %hx ⟨%os2, %o, %z', %⟨hs, hlen, hew⟩, Hs, Hos, HK, Hsp, Hpv, Hbn, Hdig⟩ Hra
  obtain ⟨hcfg', hrip', h4', hcs'⟩ := hx
  have hF' : FR P (f' .GPR) := FR.ret hF (by rw [h4']; bv_omega) (fun j hj => by
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
    rw [hcs' j (by simp [calleeSaved]; omega), qS j (by simp; omega)])
  have h13' : (f' .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i) := by
    rw [hcs' 13 (by simp [calleeSaved]), qS 13 (by simp), h13]
  have he : (parseDir (P.fs.drop (i + 1))).conv = 101 → v >>> 52#6 &&& 2047#64 ≠ 2047#64 → (101#8 : Byte) ∈ o :=
    fun h101 hfin => hew ⟨by rw [q2, if_neg (by rw [h101]; decide)]; rfl, by unfold xmm0d; rw [hx0]; exact hfin⟩
  rw [hra1] at hrip'
  clear M hgpr
  generalize hG2 : f' .GPR = G2 at *
  ihave Hra : slots (P.sp - 96) 1 $$ [Hra]
  · iapply slots_of_ptsN (w := ra1); rw [ptsN_eq_bytes, bytesOf_qword]; iexact Hra
  ihave Hs := slots_cat 150 1 (by bv_omega) $$ Hs Hra
  xstep Hc
  ihave Hfr : fFr P.sp ((parseDir (P.fs.drop (i + 1))).widthA (P.args.drop k))
      ((parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k)) $$ [Hsp Hpv Hj H88 H80 H48 H40]
  · isplitl [Hsp]; · iexists l, z'; iexact Hsp
    isplitl [Hpv]; · iexact Hpv
    iframe Hj H88 H80 H48 H40
  ihave Hfr := fFr_close _ _ _ $$ Hfr
  ihave Hva := Hw $$ Hx
  rw [← hv] at he
  iapply (f_fin hD hIH o (by omega) he (hos.trans hs) hcfg hrip (by rw [hgpr]; exact hF') (by rw [hgpr]; exact h13')) $$ Ht Hc HR HB Hfr
  isplitl [Hs]; · iexact Hs
  isplitl [Hos]; · iexact Hos
  isplitr [Hva Hsv Hss Hbn Hdig Hra0 HfK]
  · rw [List.append_assoc, show P.r - (out ++ o).length = P.r - out.length - o.length by rw [List.length_append]; omega]
    iexact HK
  isplitl [Hva]; · iexact Hva
  isplitl [Hsv]; · iexact Hsv
  isplitl [Hss]; · iexact Hss
  isplitl [Hbn]; · iexact Hbn
  isplitl [Hdig]; · iexact Hdig
  isplitl [Hra0]; · iexact Hra0
  iexact HfK

set_option maxHeartbeats 8000000 in
/-- `0x409b69`: `%e`/`%E` fetches a double and calls `fmt_e`. -/
theorem f_e {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} {f : Regs} (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hcfg : Cfg f) (hrip : f .RIP = 0x409b69#64) (hF : FR P (f .GPR))
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (hce : (parseDir (P.fs.drop (i + 1))).conv = 101 ∨ (parseDir (P.fs.drop (i + 1))).conv = 69)
    (h1 : (f .GPR)[1]!.setWidth 8 = if (parseDir (P.fs.drop (i + 1))).conv = 69 then 1#8 else 0#8) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fDirRes P i k out c os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  have hha : (parseDir (P.fs.drop (i + 1))).hasArg = true := by
    rcases hce with hc | hc <;> simp [Dir.hasArg, hc]
  obtain ⟨hval, hc'⟩ := hD.va.val hha
  have hkm := hD.va.kmid.2 hha
  have hdbl : ((parseDir (P.fs.drop (i + 1))).conv == 101 || (parseDir (P.fs.drop (i + 1))).conv == 69) = true := by
    rcases hce with hc | hc <;> simp [hc]
  rw [hdbl] at hval hc' hkm
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB ⟨Hfr, Hs, Hos, HK, Hva, Hkp⟩
  generalize hc0 : cStar P i c = c0 at *
  have hc0' : (vaTake P.R P.O (List.replicate (parseDir (P.fs.drop (i + 1))).valSlot false) c).2 = c0 := hc0
  rw [hc0'] at hval hc' hkm
  ihave ⟨%hvp, Hva⟩ := va_pure $$ Hva
  ihave ⟨Hf, Hb⟩ := va_peek_fp $$ Hva
  rw [ptsN_eq_bytes 4 (P.ap + 4)]
  xstep Hc with Hf (v := BitVec.ofNat 32 c0.fp)
  all_goals try rw [hF.a, show P.ap + 4#64 = P.ap + 4 by bv_omega]
  all_goals try pfmside4
  xstep Hc
  have ha32 : gpr32 f Functions.RAX = BitVec.ofNat 32 c0.fp := by
    unfold gpr32; rw [show (f .GPR)[Functions.RAX]! = (f .GPR)[0]! from rfl]; pfxreg; simp
  xstep Hc; xstep Hc
  rw [ha32] at hrip
  have h1' : ∀ G : Vector (BitVec 64) 16, G[1]! = BitVec.setWidth 64 (BitVec.setWidth 8 G1[1]!) →
      G[1]!.setWidth 32 = if (parseDir (P.fs.drop (i + 1))).conv = 69 then 1#32 else 0#32 := by
    intro G hG; rw [hG, h1]; split <;> rfl
  ihave Hva := Hb $$ Hf
  by_cases hfp : c0.fp < 176
  · simp only [vaNext_fp hfp] at hval hc' hkm
    have hle : BitVec.ofNat 32 c0.fp ≤ 175#32 := by
      rw [BitVec.le_def, BitVec.toNat_ofNat]; simp; omega
    have key : ∀ x : BitVec 32, x ≤ 175#32 →
        ¬(BitVec.ofBool (x.usubOverflow 175#32) = 0#1 ∧ BitVec.ofBool (x - 175#32 == 0) = 0#1) := by
      intro x; bv_decide
    rw [if_neg (key _ hle)] at hrip
    ihave ⟨%-, Hf, Hr, Hw⟩ := va_fp hfp $$ Hva
    have a1 : gpr32 f 0 = BitVec.ofNat 32 c0.fp := by unfold gpr32; pfxreg; simp
    xstep Hc
    rw [a1] at hgpr
    have a1 : gpr32 f 0 = BitVec.ofNat 32 c0.fp := by unfold gpr32; pfxreg; simp
    xstep Hc
    rw [a1] at hgpr
    rw [ptsN_eq_bytes 8 (P.ap + 8 + 8)]
    xstep Hc with Hr (v := P.rsa)
    all_goals try rw [hF.a, show P.ap + 16#64 = P.ap + 8 + 8 by bv_omega]
    all_goals try mside
    rw [ptsN_eq_bytes 4 (P.ap + 4)]
    have a1 : gpr32 f 0 = BitVec.ofNat 32 c0.fp + 16#32 := by unfold gpr32; pfxreg; simp
    xstep Hc with Hf writes (bytesOf 4 (BitVec.ofNat 32 (c0.fp + 16)))
    all_goals try rw [hF.a, show P.ap + 4#64 = P.ap + 4 by bv_omega]
    all_goals try rw [a1]
    all_goals try rw [show BitVec.ofNat 32 c0.fp + 16#32 = BitVec.ofNat 32 (c0.fp + 16) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
    all_goals try pfmside4
    ihave Hf := ptsN_of_bytes $$ Hf
    ihave ⟨Hx, Hw⟩ := Hw $$ Hf Hr
    have T := f_e_tail hP hD hos hIH hcfg hrip (by xfr) (by pfxreg; exact h13) hce (h1' _ (by pfxreg))
      (a := P.rsa + BitVec.ofNat 64 c0.fp) (dq := P.dqr) (p := P.pr)
      (by pfxreg; rw [BitVec.add_comm]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega) hP.prr
    rw [← hval, ← hc'] at T
    iapply T $$ Ht Hc HR HB Hfr Hs Hos HK Hx Hw Hkp
  · have hfp' : c0.fp = 176 := by omega
    simp only [vaNext_fov hfp] at hval hc' hkm
    have hk : c0.k < P.O.length := by omega
    rw [hfp', if_pos (by decide)] at hrip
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
    have T := f_e_tail hP hD hos hIH hcfg hrip (by xfr) (by pfxreg; exact h13) hce (h1' _ (by pfxreg))
      (a := P.ov + BitVec.ofNat 64 (8 * c0.k)) (dq := P.dqa) (p := P.pa) (by pfxreg) hP.pa
    rw [← hval, ← hc'] at T
    iapply T $$ Ht Hc HR HB Hfr Hs Hos HK Hx Hw Hkp

end SafeJIT.X86.Sep
