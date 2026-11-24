/-
`__fmt`: the `%s` argument (`0x409862`): NULL and string cases.
-/
import SafeJIT.X86.Sep.PrintfS2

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

/-- The resources once the `%s` argument is fetched. -/
abbrev fSR (P : FP) (i k : Nat) (out : List Byte) (c' : VaCur) (os' : OS) : IP :=
  iprop(fFr P.sp ((parseDir (P.fs.drop (i + 1))).widthA (P.args.drop k))
      ((parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k)) ∗
    slots (P.sp - 1296) 151 ∗ osIs os' ∗ sinkAt os' P.o (P.acc ++ out) (P.r - out.length) ∗
    vaAt P.ap P.rsa P.ov c' P.dqr P.pr P.dqa P.pa P.R P.O ∗ fKeep P)

set_option maxHeartbeats 8000000 in
/-- `0x4099b0`: a NULL `%s` argument prints `(null)` (or nothing if the precision is below 6). -/
theorem f_snull {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} {f : Regs} (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hcv : (parseDir (P.fs.drop (i + 1))).conv = 115)
    (hcfg : Cfg f) (hrip : f .RIP = 0x4099b0#64) (hF : FR P (f .GPR))
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (h1 : (f .GPR)[1]!.setWidth 32 = (parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k))
    (hv : (P.args.drop k).getD (parseDir (P.fs.drop (i + 1))).valSlot 0 = 0) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fSR P i k out c' os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  have hb6 := ((hD.dirS.2.2.2.1 hcv).1 hv).2
  have hne : (parseDir (P.fs.drop (i + 1))).conv ≠ 101 := by rw [hcv]; decide
  generalize hPv : (parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k) = Pv at *
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB ⟨Hfr, Hs, Hos, HK, Hva, Hkp⟩
  have g1 : gpr32 f 1 = Pv := by unfold gpr32; rw [hG]; exact h1
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [g1] at hgpr
  ihave ⟨-, -, #Hj, #Hn, -⟩ := HR
  have hF' : ∀ x : BitVec 64, FR P (((G1.set! 9 4293529#64).set! 0 4293924#64).set! 9 x) := fun x =>
    ((hF.set 9 _ (by decide)).set 0 _ (by decide)).set 9 _ (by decide)
  by_cases h6 : BitVec.ofBool (Pv.usubOverflow 6#32) = 0#1
  · rw [if_pos h6] at hgpr
    iapply (f_s22d (a := &"(null)"#64) (dq := .discard) (p := P.pm) (bs := [40, 110, 117, 108, 108, 41])
      (Q := fKeep P) hP hD hos hIH hne (by decide) (by simpa using hb6) hP.pm hcfg hrip
      (by rw [hgpr]; exact hF' _) (by pfxreg; exact h13) (by pfxreg; rw [hPv]; exact h1) (by pfxreg)) $$ Ht Hc HR HB
    isplitl [Hfr]; · iexact Hfr
    isplitl [Hs]; · iexact Hs
    isplitl [Hos]; · iexact Hos
    isplitl [HK]; · iexact HK
    isplitl [Hva]; · iexact Hva
    isplitr; · simp only [List.cons_append, List.nil_append]; iexact Hn
    isplitl [Hkp]; · iexact Hkp
    iintro - H; iexact H
  · rw [if_neg h6] at hgpr
    iapply (f_s22d (a := &"[jit] OSR into %s at pc %d\n"+0x1b#64) (dq := .discard) (p := P.pm) (bs := [])
      (Q := fKeep P) hP hD hos hIH hne (by decide) (by simp; omega) hP.pm hcfg hrip
      (by rw [hgpr]; exact hF' _) (by pfxreg; exact h13) (by pfxreg; rw [hPv]; exact h1) (by pfxreg)) $$ Ht Hc HR HB
    isplitl [Hfr]; · iexact Hfr
    isplitl [Hs]; · iexact Hs
    isplitl [Hos]; · iexact Hos
    isplitl [HK]; · iexact HK
    isplitl [Hva]; · iexact Hva
    isplitr; · simp only [List.nil_append]; iexact Hj
    isplitl [Hkp]; · iexact Hkp
    iintro - H; iexact H

set_option maxHeartbeats 8000000 in
/-- `0x40988d` with a non-NULL `%s` argument in R9. -/
theorem f_snn {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} {f : Regs} (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hcv : (parseDir (P.fs.drop (i + 1))).conv = 115)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40988d#64) (hF : FR P (f .GPR))
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (h1 : (f .GPR)[1]!.setWidth 32 = (parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k))
    (h9 : (f .GPR)[9]! = (P.args.drop k).getD (parseDir (P.fs.drop (i + 1))).valSlot 0)
    (hv : (P.args.drop k).getD (parseDir (P.fs.drop (i + 1))).valSlot 0 ≠ 0) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fSR P i k out c' os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  obtain ⟨s, rfl, hsa, hsp, hs0, hsb⟩ := (hD.dirS.2.2.2.1 hcv).2 hv
  have hne : (parseDir (P.fs.drop (i + 1))).conv ≠ 101 := by rw [hcv]; decide
  have hss : P.ss.drop js = s :: ss' := hD.hss
  iintro #Ht #Hc #HR HB ⟨Hfr, Hs, Hos, HK, Hva, Hsv, Hst, Hbn, Han, Hra, HfK⟩
  ihave ⟨Hb, Hbw⟩ := strsAt_get P.ss js s ss' hss $$ Hst
  iapply (f_s22d (a := s.a) (dq := s.dq) (p := s.p) (bs := s.bs)
    (Q := iprop(fSaves P ∗ (bytesQ s.a s.dq s.p (s.bs ++ [0]) -∗ strsAt P.ss) ∗ bnAt eBn ∗ anyBytes eDig 780 ∗
      bytesQ P.sp P.dq' P.pm' (qword P.ra) ∗ fK P))
    hP hD hos hIH hne hs0 hsb hsp hcfg hrip hF h13 h1 (by rw [h9, hsa])) $$ Ht Hc HR HB
  isplitl [Hfr]; · iexact Hfr
  isplitl [Hs]; · iexact Hs
  isplitl [Hos]; · iexact Hos
  isplitl [HK]; · iexact HK
  isplitl [Hva]; · iexact Hva
  isplitl [Hb]; · iexact Hb
  isplitl [Hsv Hbw Hbn Han Hra HfK]; · iframe Hsv Hbw Hbn Han Hra HfK
  iintro Hb ⟨Hsv, Hbw, Hbn, Han, Hra, HfK⟩
  ihave Hst := Hbw $$ Hb
  isplitl [Hsv]; · iexact Hsv
  isplitl [Hst]; · iexact Hst
  isplitl [Hbn]; · iexact Hbn
  isplitl [Han]; · iexact Han
  isplitl [Hra]; · iexact Hra
  iexact HfK

end SafeJIT.X86.Sep
