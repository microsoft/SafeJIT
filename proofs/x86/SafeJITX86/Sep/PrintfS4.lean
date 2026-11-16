/-
`__fmt`: fetching the `%s` argument (`0x40f202`).
-/
import SafeJITX86.Sep.PrintfS3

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
    slots (P.sp - 1280) 149 ∗ osIs os' ∗ sinkAt os' P.o (P.acc ++ out) (P.r - out.length) ∗
    ptsN a dq p 8 v ∗ (ptsN a dq p 8 v -∗ vaAt P.ap P.rsa P.ov c' P.dqr P.pr P.dqa P.pa P.R P.O) ∗ fKeep P)

set_option maxHeartbeats 8000000 in
/-- `0x40f221`: load the `%s` argument (register save area) and test for NULL. -/
theorem f_sldg {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} {f : Regs} (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hcv : (parseDir (P.fs.drop (i + 1))).conv = 115)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40f221#64) (hF : FR P (f .GPR))
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (h1 : (f .GPR)[1]!.setWidth 32 = (parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k))
    {a : Addr} {dq : DFrac} {p : Perm} {v : BitVec 64} (h2 : (f .GPR)[2]! = a) (hp : p.r = true)
    (hv : v = (P.args.drop k).getD (parseDir (P.fs.drop (i + 1))).valSlot 0) :
    ⊢ textCode -∗ codeAt 0x40ee80#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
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
    iapply (f_snull hP hD hos hIH hcv hcfg hrip (by xfr') (by xreg; exact h13) (by xreg; exact h1) hv.symm)
      $$ Ht Hc HR HB
    isplitl [Hfr]; · iexact Hfr
    isplitl [Hs]; · iexact Hs
    isplitl [Hos]; · iexact Hos
    isplitl [HK]; · iexact HK
    isplitl [Hva]; · iexact Hva
    iexact Hkp
  · rw [if_neg (by intro h; apply h0; revert h; bv_decide)] at hrip
    iapply (f_snn hP hD hos hIH hcv hcfg hrip (by xfr') (by xreg; exact h13) (by xreg; exact h1)
      (by xreg; exact hv) (hv ▸ h0)) $$ Ht Hc HR HB
    isplitl [Hfr]; · iexact Hfr
    isplitl [Hs]; · iexact Hs
    isplitl [Hos]; · iexact Hos
    isplitl [HK]; · iexact HK
    isplitl [Hva]; · iexact Hva
    iexact Hkp

set_option maxHeartbeats 8000000 in
/-- `0x40f344`: load the `%s` argument (overflow area) and test for NULL. -/
theorem f_sldo {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} {f : Regs} (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hcv : (parseDir (P.fs.drop (i + 1))).conv = 115)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40f344#64) (hF : FR P (f .GPR))
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (h1 : (f .GPR)[1]!.setWidth 32 = (parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k))
    {a : Addr} {dq : DFrac} {p : Perm} {v : BitVec 64} (h2 : (f .GPR)[2]! = a) (hp : p.r = true)
    (hv : v = (P.args.drop k).getD (parseDir (P.fs.drop (i + 1))).valSlot 0) :
    ⊢ textCode -∗ codeAt 0x40ee80#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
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
    iapply (f_snull hP hD hos hIH hcv hcfg hrip (by xfr') (by xreg; exact h13) (by xreg; exact h1) hv.symm)
      $$ Ht Hc HR HB
    isplitl [Hfr]; · iexact Hfr
    isplitl [Hs]; · iexact Hs
    isplitl [Hos]; · iexact Hos
    isplitl [HK]; · iexact HK
    isplitl [Hva]; · iexact Hva
    iexact Hkp
  · rw [if_pos (by revert h0; bv_decide)] at hrip
    iapply (f_snn hP hD hos hIH hcv hcfg hrip (by xfr') (by xreg; exact h13) (by xreg; exact h1)
      (by xreg; exact hv) (hv ▸ h0)) $$ Ht Hc HR HB
    isplitl [Hfr]; · iexact Hfr
    isplitl [Hs]; · iexact Hs
    isplitl [Hos]; · iexact Hos
    isplitl [HK]; · iexact HK
    isplitl [Hva]; · iexact Hva
    iexact Hkp

end SafeJIT.X86.Sep
