/-
`__fmt`: storing the width (`0x40960a`, `0x409693`).
-/
import SafeJIT.X86.Sep.PrintfP5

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

set_option maxHeartbeats 8000000 in
/-- `0x40960a`: store the numeric width `W` (in RDX); `r13` at `p`. -/
theorem f_wend {P : FP} (hP : FOk P) {i : Nat} (hIH : fIH P i) {k js : Nat} {out : List Byte} {c c' : VaCur}
    {s1 ss' : List StrR} {b m' : Nat} {os' : OS} {f : Regs} (hD : DS P i k js out c c' s1 ss' b m')
    (hos : SameFds P.os os') (hcfg : Cfg f) (hrip : f .RIP = 0x40960a#64) (hF : FR P (f .GPR))
    (h7 : (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i) {p : Nat} (hp : p ≤ P.fs.length)
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 p) (h0 : (f .GPR)[0]! = BitVec.setWidth 64 ((P.fs ++ [0]).getD p 0))
    (h2 : (f .GPR)[2]! = (parseDir (P.fs.drop (i + 1))).widthA (P.args.drop k))
    (hpw : (pw (P.fs.drop (i + 1))).2.2 = P.fs.drop p) {W0 : BitVec 64} {Pv : BitVec 32}
    (hPv : Pv = 0xffffffff#32) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fFr P.sp W0 Pv -∗ fRes P out (vaTake P.R P.O (List.replicate (nW P i) false) c).2 os' -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  generalize hG : f .GPR = G1 at *
  have h4 := hF.s
  iintro #Ht #Hc #HR HB ⟨⟨%l, %z, Hl, Hz, Hw⟩, Hpv, Hfr⟩ Hrs
  rw [ptsN_eq_bytes 8 (P.sp - 72 + 8)]
  xstep Hc with Hw writes (bytesOf 8 ((parseDir (P.fs.drop (i + 1))).widthA (P.args.drop k)))
  all_goals try rw [h4, show P.sp - 88 + 24#64 = P.sp - 72 + 8 by bv_omega]
  all_goals try rw [h2]
  all_goals try mside
  ihave Hw := ptsN_of_bytes $$ Hw
  rw [ptsN_eq_bytes 4 (P.sp - 72)]
  xstep Hc with Hl (v := l)
  all_goals try rw [h4, show P.sp - 88 + 16#64 = P.sp - 72 by bv_omega]
  all_goals try pfmside4
  ihave Hl := ptsN_of_bytes $$ Hl
  xstep Hc
  xstep Hc
  simp (disch := decide) only [rax0, vector_set!_getElem!_ne, h0, sw8, cmp8] at hrip
  by_cases hdot : (P.fs ++ [0]).getD p 0 = 46#8
  · rw [if_pos hdot] at hrip
    iapply (f_prec hP hIH hD hos hcfg hrip (by xfr) (by pfxreg; exact h7) (q := p)
      (fz_lt hp (by rw [hdot]; decide)) (by pfxreg; exact h13) hdot hpw) $$ Ht Hc HR HB
    isplitl [Hl Hz Hw Hpv Hfr]
    · isplitl [Hl Hz Hw]
      · iexists l, z
        isplitl [Hl]; · iexact Hl
        isplitl [Hz]; · iexact Hz
        iexact Hw
      isplitl [Hpv]; · iexact Hpv
      iexact Hfr
    iexact Hrs
  · rw [if_neg hdot] at hrip
    have hpp := pprec_none hp hdot
    rw [← hpw] at hpp
    have hvs : (parseDir (P.fs.drop (i + 1))).valSlot = nW P i := by
      unfold Dir.valSlot; rw [pd_prec, hpp]; simp
    have hcs : cStar P i c = (vaTake P.R P.O (List.replicate (nW P i) false) c).2 := by
      unfold cStar; rw [hvs]
    have hpv : (parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k) = Pv := by
      unfold Dir.precVA; rw [pd_prec, hpp, hPv]
    iapply (f_len hP hIH k js out c c' s1 ss' b m' os' f p hD hos hcfg hrip (by xfr) (by pfxreg; exact h7)
      (by pfxreg; exact h13) (by pfxreg; exact h0) hp (by rw [hpp]; exact hpw)) $$ Ht Hc HR HB
    isplitl [Hl Hz Hw Hpv Hfr]
    · isplitl [Hl Hz Hw]
      · iexists l, z
        isplitl [Hl]; · iexact Hl
        isplitl [Hz]; · iexact Hz
        iexact Hw
      rw [hpv]
      isplitl [Hpv]; · iexact Hpv
      iexact Hfr
    rw [hcs]
    iexact Hrs

set_option maxHeartbeats 8000000 in
/-- `0x409693`: store the starred width `W` (in RAX); `rsi` at the `*` at `p`. -/
theorem f_wsend {P : FP} (hP : FOk P) {i : Nat} (hIH : fIH P i) {k js : Nat} {out : List Byte} {c c' : VaCur}
    {s1 ss' : List StrR} {b m' : Nat} {os' : OS} {f : Regs} (hD : DS P i k js out c c' s1 ss' b m')
    (hos : SameFds P.os os') (hcfg : Cfg f) (hrip : f .RIP = 0x409693#64) (hF : FR P (f .GPR))
    (h7 : (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i) {p : Nat} (hp : p < P.fs.length)
    (h6 : (f .GPR)[6]! = P.fmt + BitVec.ofNat 64 p)
    (h0 : (f .GPR)[0]! = (parseDir (P.fs.drop (i + 1))).widthA (P.args.drop k))
    (hpw : (pw (P.fs.drop (i + 1))).2.2 = P.fs.drop (p + 1)) {W0 : BitVec 64} {Pv : BitVec 32}
    (hPv : Pv = 0xffffffff#32) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fFr P.sp W0 Pv -∗ fRes P out (vaTake P.R P.O (List.replicate (nW P i) false) c).2 os' -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  generalize hG : f .GPR = G1 at *
  have h4 := hF.s
  iintro #Ht #Hc #HR HB ⟨⟨%l, %z, Hl, Hz, Hw⟩, Hpv, Hfr⟩ Hrs
  rw [ptsN_eq_bytes 8 (P.sp - 72 + 8)]
  xstep Hc with Hw writes (bytesOf 8 ((parseDir (P.fs.drop (i + 1))).widthA (P.args.drop k)))
  all_goals try rw [h4, show P.sp - 88 + 24#64 = P.sp - 72 + 8 by bv_omega]
  all_goals try rw [h0]
  all_goals try mside
  ihave Hw := ptsN_of_bytes $$ Hw
  xstep Hc with HB (v := (P.fs ++ [0]).getD (p + 1) 0)
  all_goals try rw [h6, adr_1]
  all_goals try (simpa using (huser (p + 1) (by simp; omega)).canonical)
  all_goals try (simpa using hdat.load1 (i := p + 1) (by simp; omega))
  all_goals try (simpa using hdat.readable hfit hP.pf (n := 1) (off := p + 1) (by simp; omega))
  xstep Hc
  xstep Hc
  xstep Hc
  simp (disch := decide) only [rax0, vector_set!_getElem!_ne, vector_set!_getElem!_self, sw8, cmp8n] at hrip
  by_cases hdot : (P.fs ++ [0]).getD (p + 1) 0 = 46#8
  · rw [if_neg (fun h => h hdot)] at hrip
    iapply (f_prec hP hIH hD hos hcfg hrip (by xfr) (by pfxreg; exact h7) (q := p + 1)
      (fz_lt (by omega) (by rw [hdot]; decide)) (by pfxreg; rw [h6, adr_1]) hdot hpw) $$ Ht Hc HR HB
    isplitl [Hl Hz Hw Hpv Hfr]
    · isplitl [Hl Hz Hw]
      · iexists l, z
        isplitl [Hl]; · iexact Hl
        isplitl [Hz]; · iexact Hz
        iexact Hw
      isplitl [Hpv]; · iexact Hpv
      iexact Hfr
    iexact Hrs
  · rw [if_pos hdot] at hrip
    have hpp := pprec_none (show p + 1 ≤ P.fs.length by omega) hdot
    have hvs : (parseDir (P.fs.drop (i + 1))).valSlot = nW P i := by
      unfold Dir.valSlot; rw [pd_prec, hpw, hpp]; simp
    have hcs : cStar P i c = (vaTake P.R P.O (List.replicate (nW P i) false) c).2 := by
      unfold cStar; rw [hvs]
    have hpv : (parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k) = Pv := by
      unfold Dir.precVA; rw [pd_prec, hpw, hpp, hPv]
    iapply (f_len hP hIH k js out c c' s1 ss' b m' os' f (p + 1) hD hos hcfg hrip (by xfr) (by pfxreg; exact h7)
      (by pfxreg; rw [h6, adr_1]) (by pfxreg) (by omega) (by rw [hpw, hpp])) $$ Ht Hc HR HB
    isplitl [Hl Hz Hw Hpv Hfr]
    · isplitl [Hl Hz Hw]
      · iexists l, z
        isplitl [Hl]; · iexact Hl
        isplitl [Hz]; · iexact Hz
        iexact Hw
      rw [hpv]
      isplitl [Hpv]; · iexact Hpv
      iexact Hfr
    rw [hcs]
    iexact Hrs

end SafeJIT.X86.Sep
