/-
`__fmt`: the precision (`0x4096a8`).
-/
import SafeJIT.X86.Sep.PrintfP1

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

/-- The resources while parsing the precision: the width is stored, the precision is `Pv`. -/
abbrev fPR (P : FP) (i k : Nat) (out : List Byte) (c : VaCur) (os' : OS) (Pv : BitVec 32) : IP :=
  iprop(fFr P.sp ((parseDir (P.fs.drop (i + 1))).widthA (P.args.drop k)) Pv ∗ fRes P out c os')

set_option maxHeartbeats 1000000 in
/-- `0x4096ed`: store the numeric precision `v`. -/
theorem f_pend {P : FP} (hP : FOk P) {i : Nat} (hIH : fIH P i) {k js : Nat} {out : List Byte} {c c' : VaCur}
    {s1 ss' : List StrR} {b m' : Nat} {os' : OS} {f : Regs} (hD : DS P i k js out c c' s1 ss' b m')
    (hos : SameFds P.os os') (hcfg : Cfg f) (hrip : f .RIP = 0x4096ed#64) (hF : FR P (f .GPR))
    (h7 : (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i) {q v : Nat} (hq : q ≤ P.fs.length)
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 q) (h0 : (f .GPR)[0]! = BitVec.setWidth 64 ((P.fs ++ [0]).getD q 0))
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 v)
    (hpp : pprec (pw (P.fs.drop (i + 1))).2.2 = (some (some v), P.fs.drop q)) {Pv : BitVec 32} :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fPR P i k out (cStar P i c) os' Pv -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  have hpv : (parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k) = BitVec.ofNat 32 v := by
    unfold Dir.precVA; rw [pd_prec, hpp]
  generalize hG : f .GPR = G1 at *
  have h4 := hF.s
  iintro #Ht #Hc #HR HB ⟨⟨Hsp, Hpv, Hfr⟩, Hrs⟩
  rw [ptsN_eq_bytes 4 (P.sp - 72 + 16)]
  have g2 : gpr32 f 2 = BitVec.ofNat 32 v := by unfold gpr32; rw [hG]; exact h2
  xstep Hc with Hpv writes (bytesOf 4 (BitVec.ofNat 32 v))
  all_goals try rw [h4, s_paddr _ _ rfl]
  all_goals try rw [g2]
  all_goals try pfmside4
  ihave Hpv := ptsN_of_bytes $$ Hpv
  xstep Hc
  iapply (f_len hP hIH k js out c c' s1 ss' b m' os' f q hD hos hcfg hrip (by xfr) (by rw [hgpr]; exact h7)
    (by rw [hgpr]; exact h13) (by rw [hgpr]; exact h0) hq (by rw [hpp])) $$ Ht Hc HR HB
  isplitl [Hsp Hpv Hfr]
  · isplitl [Hsp]; · iexact Hsp
    rw [hpv]
    isplitl [Hpv]; · iexact Hpv
    iexact Hfr
  iexact Hrs

end SafeJIT.X86.Sep
