/-
`__fmt`: the starred precision (`0x40994b`).
-/
import SafeJIT.X86.Sep.PrintfP2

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
theorem cmovs_eq (x : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (if BitVec.ofBool x.msb = 1#1 then 4294967295#32 else x)) =
      if x.slt 0#32 then 0xffffffff#32 else x := by
  cases h : x.msb
  · have : ¬ x.slt 0#32 := by intro hs; rw [BitVec.slt_zero_iff_msb_cond] at hs; simp [h] at hs
    simp [this]
  · have : x.slt 0#32 := by rw [BitVec.slt_zero_iff_msb_cond]; simp [h]
    simp [this]

/-- The resources with a fetched argument cell at `a` and the precision slot `Pv`. -/
abbrev fPCell (P : FP) (i k : Nat) (out : List Byte) (c' : VaCur) (os' : OS) (Pv : BitVec 32) (a : Addr) (dq : DFrac)
    (p : Perm) (v : BitVec 64) : IP :=
  iprop(fFr P.sp ((parseDir (P.fs.drop (i + 1))).widthA (P.args.drop k)) Pv ∗
    slots (P.sp - 1296) 151 ∗ osIs os' ∗ sinkAt os' P.o (P.acc ++ out) (P.r - out.length) ∗
    ptsN a dq p 8 v ∗ (ptsN a dq p 8 v -∗ vaAt P.ap P.rsa P.ov c' P.dqr P.pr P.dqa P.pa P.R P.O) ∗ fKeep P)

set_option maxHeartbeats 8000000 in
/-- `0x40994b`: the starred precision argument at RDX. -/
theorem f_pst {P : FP} (hP : FOk P) {i : Nat} (hIH : fIH P i) {k js : Nat} {out : List Byte} {c c' : VaCur}
    {s1 ss' : List StrR} {b m' : Nat} {os' : OS} {f : Regs} (hD : DS P i k js out c c' s1 ss' b m')
    (hos : SameFds P.os os') (hcfg : Cfg f) (hrip : f .RIP = 0x40994b#64) (hF : FR P (f .GPR))
    (h7 : (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i) {q : Nat} (hq : q + 2 ≤ P.fs.length)
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 q)
    (hpp : pprec (pw (P.fs.drop (i + 1))).2.2 = (some none, P.fs.drop (q + 2)))
    {a : Addr} {dq : DFrac} {p : Perm} {v : BitVec 64} (h2 : (f .GPR)[2]! = a) (hp : p.r = true)
    (hv : v = (P.args.drop k).getD (if (parseDir (P.fs.drop (i + 1))).wstar then 1 else 0) 0) {Pv : BitVec 32} :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fPCell P i k out (cStar P i c) os' Pv a dq p v -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  generalize hG : f .GPR = G1 at *
  have h4 := hF.s
  iintro #Ht #Hc #HR HB ⟨⟨Hsp, Hpv, Hfr⟩, Hs, Hos, HK, Hx, Hw, Hkp⟩
  rw [ptsN_eq_bytes 8 a v]
  xstep Hc with Hx (v := v.extractLsb' 0 32)
  all_goals try rw [h2]
  all_goals try (simpa using hdat.readable hfit hp (n := 4) (off := 0) (by simp [bytesOf_qword, qword]))
  all_goals try exact hdat.load4of8 hfit
  all_goals try mside
  ihave Hva := Hw $$ Hx
  xstep Hc
  have a0 : gpr32 f 0 = v.extractLsb' 0 32 := by unfold gpr32; pfxreg; bv_decide
  xstep Hc
  rw [a0] at hsf
  have a0 : gpr32 f 0 = v.extractLsb' 0 32 := by unfold gpr32; pfxreg; bv_decide
  have a2 : gpr32 f 2 = 0xffffffff#32 := by unfold gpr32; pfxreg <;> rfl
  xstep Hc
  rw [a0, a2] at hgpr
  xstep Hc
  have hpv : gpr32 f 0 = (parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k) := by
    unfold gpr32 Dir.precVA Dir.argW; rw [pd_prec, hpp, ← hv]; dsimp only; pfxreg
    exact cmovs_eq _
  rw [ptsN_eq_bytes 4 (P.sp - 72 + 16)]
  xstep Hc with Hpv writes (bytesOf 4 ((parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k)))
  all_goals try rw [h4, s_paddr _ _ rfl]
  all_goals try rw [hpv]
  all_goals try pfmside4
  ihave Hpv := ptsN_of_bytes $$ Hpv
  xstep Hc with HB (v := (P.fs ++ [0]).getD (q + 2) 0)
  all_goals try rw [h13, BitVec.add_zero, adr_2]
  all_goals try (simpa using (huser (q + 2) (by simp; omega)).canonical)
  all_goals try (simpa using hdat.load1 (i := q + 2) (by simp; omega))
  all_goals try (simpa using hdat.readable hfit hP.pf (n := 1) (off := q + 2) (by simp; omega))
  xstep Hc
  iapply (f_len hP hIH k js out c c' s1 ss' b m' os' f (q + 2) hD hos hcfg hrip (by xfr) (by pfxreg; exact h7)
    (by pfxreg; rw [h13, adr_2]) (by pfxreg) hq (by rw [hpp])) $$ Ht Hc HR HB
  isplitl [Hsp Hpv Hfr]
  · isplitl [Hsp]; · iexact Hsp
    isplitl [Hpv]; · iexact Hpv
    iexact Hfr
  isplitl [Hs]; · iexact Hs
  isplitl [Hos]; · iexact Hos
  isplitl [HK]; · iexact HK
  isplitl [Hva]; · iexact Hva
  iexact Hkp

end SafeJIT.X86.Sep
