/-
`__fmt`: the integer conversions' call of `fmt_int` (`0x40977a`, `0x409a1d`).
-/
import SafeJIT.X86.Sep.PrintfDef

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option hygiene false in
/-- `xfr` trying `FR.set` before `hF` (avoids expensive defeq checks against `hF`). -/
macro "xfr'" : tactic => `(tactic| (rw [hgpr]; repeat (first | refine FR.set ?_ _ _ (by decide) | exact hF)))

variable [G : EngineGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.out_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.fmt_int_spec.Stmt]

/-- The resources of an integer directive once its argument is fetched. -/
abbrev fIntRes (P : FP) (i k : Nat) (out : List Byte) (c' : VaCur) (os' : OS) : IP :=
  iprop(fFr P.sp ((parseDir (P.fs.drop (i + 1))).widthA (P.args.drop k))
      ((parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k)) ∗ fRes P out c' os')

set_option maxHeartbeats 8000000 in
/-- The `call fmt_int` at `pc` (`0x40979e` or `0x409a3f`) and the jump back to the loop. -/
theorem f_icall {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} {f : Regs} {pc : BitVec 64} (hpc : pc = 0x40979e#64 ∨ pc = 0x409a3f#64)
    (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hcfg : Cfg f) (hrip : f .RIP = pc) (hF : FR P (f .GPR))
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (hint : (parseDir (P.fs.drop (i + 1))).isInt = true)
    (h7 : (f .GPR)[7]! = P.o) (h6 : (f .GPR)[6]! = P.sp - 72)
    (hneg : (f .GPR)[1]!.setWidth 32 = 0 ∨ (f .GPR)[1]!.setWidth 32 = 1)
    (hb1 : 0 < ((f .GPR)[8]!.setWidth 32).toNat) (hb2 : ((f .GPR)[8]!.setWidth 32).toNat ≤ 16) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fIntRes P i k out c' os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  have hb : intMax ((parseDir (P.fs.drop (i + 1))).widthA (P.args.drop k))
      ((parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k)) ≤ b := hD.dirS.2.1 hint
  have hm := hD.hm
  have hmr := hP.mr
  have hal := hP.al
  have hn101 : (parseDir (P.fs.drop (i + 1))).conv ≠ 101 := by
    intro h; simp [Dir.isInt, h] at hint
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB ⟨⟨⟨%l, %z, Hsp⟩, Hpv, Hj, H88, H80, H48, H40⟩, Hs, Hos, HK, Hva, Hkp⟩
  ihave ⟨-, -, -, -, ⟨%du, %dl, %hd, #Hdu, #Hdl⟩, #Hm, -, -, #Hpad⟩ := HR
  ihave ⟨Hs, Hs2⟩ := (slots_split (b := P.sp - 96) 150 1 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs0, Hs⟩ := (slots_split (b := P.sp - 432) 108 42 (by bv_omega)).1 $$ Hs
  ihave ⟨%w, Hra⟩ := slots1_word _ $$ Hs2
  rw [ptsN_eq_bytes 8 (P.sp - 96) w]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = pc + 5 := ⟨_, rfl⟩
  rcases hpc with rfl | rfl
  all_goals
    simp only [BitVec.reduceAdd] at hra1
    xstep Hc with Hra writes (bytesOf 8 ra1)
    all_goals try rw [hF.s, show P.sp - 88 - 8 = P.sp - 96 by bv_omega]
    all_goals try (subst hra1; mside)
    have q4 : (f .GPR)[4]! = P.sp - 96 := by pfxreg; rw [hF.s]; bv_omega
    have q7 : (f .GPR)[7]! = P.o := by pfxreg; exact h7
    have q6 : (f .GPR)[6]! = P.sp - 72 := by pfxreg; exact h6
    have qS : ∀ j ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[j]! = G1[j]! := by
      intro j hj; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> pfxreg
    have M := fmt_int_spec (E := P.E) (Φ := P.Φ) (os := os') (acc := P.acc ++ out) (r := P.r - out.length)
      (left := l) (zero := z) (width := (parseDir (P.fs.drop (i + 1))).widthA (P.args.drop k))
      (prec := (parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k)) (pm := P.pm) (ra := ra1) (dq' := .own 1)
      (pm' := rwPerm) hcfg hrip rfl (by rw [q4]; bv_omega) hP.pm hd.1 hd.2 (by pfxreg; exact hneg)
      (by pfxreg; exact hb1) (by pfxreg; exact hb2) (by omega)
    rw [q4, q7, q6, show P.sp - 96 - 336 = P.sp - 432 by bv_omega] at M
    ihave Hra : bytesQ (P.sp - 96) (.own 1) rwPerm (qword ra1) $$ [Hra]
    · rw [← bytesOf_qword]; iexact Hra
    iapply M $$ Ht Hdu Hdl Hm Hpad Hs Hos HK Hsp Hpv Hra
    iintro %f' %hx ⟨%os2, %o, %z', %⟨hs, hlen⟩, Hs, Hos, HK, Hsp, Hpv⟩ Hra
    obtain ⟨hcfg', hrip', h4', hcs'⟩ := hx
    have hF' : FR P (f' .GPR) := FR.ret hF (by rw [h4']; bv_omega) (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
      rw [hcs' j (by simp [calleeSaved]; omega), qS j (by simp; omega)])
    have h13' : (f' .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i) := by
      rw [hcs' 13 (by simp [calleeSaved]), qS 13 (by simp), h13]
    rw [hra1] at hrip'
    clear M hgpr
    generalize hG2 : f' .GPR = G2 at *
    ihave Hra : slots (P.sp - 96) 1 $$ [Hra]
    · iapply slots_of_ptsN (w := ra1); rw [ptsN_eq_bytes, bytesOf_qword]; iexact Hra
    ihave Hs := slots_cat 108 42 (by bv_omega) $$ Hs0 Hs
    ihave Hs := slots_cat 150 1 (by bv_omega) $$ Hs Hra
    xstep Hc
    ihave Hfr : fFr P.sp ((parseDir (P.fs.drop (i + 1))).widthA (P.args.drop k))
        ((parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k)) $$ [Hsp Hpv Hj H88 H80 H48 H40]
    · isplitl [Hsp]; · iexists l, z'; iexact Hsp
      isplitl [Hpv]; · iexact Hpv
      iframe Hj H88 H80 H48 H40
    ihave Hfr := fFr_close _ _ _ $$ Hfr
    iapply (f_fin hD hIH o (by omega) (fun h => absurd h hn101) (hos.trans hs) hcfg hrip
      (by rw [hgpr]; exact hF') (by rw [hgpr]; exact h13')) $$ Ht Hc HR HB Hfr
    isplitl [Hs]; · iexact Hs
    isplitl [Hos]; · iexact Hos
    isplitr [Hva Hkp]
    · rw [List.append_assoc, show P.r - (out ++ o).length = P.r - out.length - o.length by
        rw [List.length_append]; omega]
      iexact HK
    iframe Hva Hkp

set_option maxHeartbeats 8000000 in
/-- `0x40977a`: `%u`/`%x`/`%X` with the value in RDX. -/
theorem f_ucall {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} {f : Regs}
    (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hcfg : Cfg f) (hrip : f .RIP = 0x40977a#64) (hF : FR P (f .GPR))
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (hint : (parseDir (P.fs.drop (i + 1))).isInt = true) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fIntRes P i k out c' os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB Hres
  xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
  have a0 : gpr32 f 0 = 10#32 := by unfold gpr32; pfxreg; rfl
  have a8 : gpr32 f 8 = 16#32 := by unfold gpr32; pfxreg; rfl
  xstep Hc
  rw [a0, a8] at hgpr
  xstep Hc
  iapply (f_icall hP (Or.inl rfl) hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hint
    (by pfxreg; exact hF.o) (by pfxreg; rw [hF.s]; bv_omega) (Or.inl (by pfxreg; rfl))
    (by pfxreg; split <;> simp) (by pfxreg; split <;> simp)) $$ Ht Hc HR HB Hres

set_option maxHeartbeats 8000000 in
/-- `0x409a1d`: `%d`/`%i` with the value in RDX and its sign in RCX. -/
theorem f_scall {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} {f : Regs}
    (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hcfg : Cfg f) (hrip : f .RIP = 0x409a1d#64) (hF : FR P (f .GPR))
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (hint : (parseDir (P.fs.drop (i + 1))).isInt = true) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fIntRes P i k out c' os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB Hres
  xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
  iapply (f_icall hP (Or.inr rfl) hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hint
    (by pfxreg; exact hF.o) (by pfxreg; rw [hF.s]; bv_omega)
    (by pfxreg; generalize G1[1]! = x; bv_decide) (by pfxreg; simp) (by pfxreg; simp)) $$ Ht Hc HR HB Hres

end SafeJIT.X86.Sep
