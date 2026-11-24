/-
`__fmt`: the numeric width (`0x4095c0`–`0x409607`, `0x409a9c`).
-/
import SafeJIT.X86.Sep.PrintfP8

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
theorem sext_ofNat {w : Nat} (hw : w < 2 ^ 31) : BitVec.signExtend 64 (BitVec.ofNat 32 w) = BitVec.ofNat 64 w := by
  have hm : (BitVec.ofNat 32 w).msb = false := by
    rw [BitVec.msb_eq_toNat]; simp [BitVec.toNat_ofNat]; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
  apply BitVec.eq_of_toNat_eq; simp; omega

omit G in
theorem wA_num {d : Dir} {A : List (BitVec 64)} (hws : d.wstar = false) : d.widthA A = BitVec.ofNat 64 d.wlit := by
  unfold Dir.widthA; rw [hws]; rfl

/-- The continuation at `0x4095f4`: `rsi` at the digit `q`, `edx = w`. -/
def fWK (P : FP) (i _k : Nat) (out : List Byte) (c : VaCur) (os' : OS) (W0 : BitVec 64) (Pv : BitVec 32)
    (q w : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x4095f4#64 → FR P (f .GPR) → (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i →
    (f .GPR)[6]! = P.fmt + BitVec.ofNat 64 q → (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 w →
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fFr P.sp W0 Pv -∗ fRes P out c os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }}

set_option maxHeartbeats 8000000 in
/-- `0x4095e0`: one width digit. -/
theorem f_wbody {P : FP} {i k : Nat} {out : List Byte} {c : VaCur} {os' : OS} {W0 : BitVec 64} {Pv : BitVec 32}
    {q v : Nat} (hK : fWK P i k out c os' W0 Pv q
      (if v < 214748354 then v * 10 + (((P.fs ++ [0]).getD q 0).toNat - 48) else v))
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4095e0#64) (hF : FR P (f .GPR))
    (h7 : (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i) (h6 : (f .GPR)[6]! = P.fmt + BitVec.ofNat 64 q)
    (h0 : (f .GPR)[0]! = BitVec.setWidth 64 ((P.fs ++ [0]).getD q 0)) (hdg : IsDig ((P.fs ++ [0]).getD q 0))
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 v) (hv : v < 2 ^ 31) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fFr P.sp W0 Pv -∗ fRes P out c os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  generalize hG : f .GPR = G1 at *
  have g2 : gpr32 f 2 = BitVec.ofNat 32 v := by unfold gpr32; rw [hG]; exact h2
  iintro #Ht #Hc #HR HB Hfr Hres
  xstep Hc
  xstep Hc
  simp only [g2, jg_sat hv] at hrip
  by_cases hs : v < 214748354
  · rw [if_neg (fun h => h hs)] at hrip
    have g0 : gpr32 f 0 = BitVec.setWidth 32 ((P.fs ++ [0]).getD q 0) := by
      unfold gpr32; rw [hgpr, h0]
      generalize (P.fs ++ [0]).getD q 0 = b
      bv_decide
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    have h2' : (f .GPR)[2]!.setWidth 32 =
        BitVec.ofNat 32 (v * 10 + (((P.fs ++ [0]).getD q 0).toNat - 48)) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g0]
      exact dig_step _ _ hdg h2
    iapply (hK f hcfg hrip (by xfr) (by pfxreg; exact h7) (by pfxreg; exact h6)
      (by rw [if_pos hs]; exact h2')) $$ Ht Hc HR HB Hfr Hres
  · rw [if_pos hs] at hrip
    iapply (hK f hcfg hrip (by xfr) (by rw [hgpr]; exact h7) (by rw [hgpr]; exact h6)
      (by rw [hgpr, if_neg hs]; exact h2)) $$ Ht Hc HR HB Hfr Hres

set_option maxHeartbeats 8000000 in
/-- `0x4095f4`: the width digit loop. -/
theorem f_wloop {P : FP} (hP : FOk P) {i : Nat} (hIH : fIH P i) {k js : Nat} {out : List Byte} {c c' : VaCur}
    {s1 ss' : List StrR} {b m' : Nat} {os' : OS} (hD : DS P i k js out c c' s1 ss' b m')
    (hos : SameFds P.os os') {W0 : BitVec 64} {Pv : BitVec 32} (hPv : Pv = 0xffffffff#32) :
    ∀ (d q w : Nat), P.fs.length - q = d → q < P.fs.length → w < 2 ^ 31 →
    pw (P.fs.drop (i + 1)) = (false, pnum (P.fs.drop (q + 1)) w) →
    fWK P i k out c os' W0 Pv q w := by
  intro d
  induction d with
  | zero => intro q w hd hq; omega
  | succ d ih =>
  intro q w hd hq hw hpn f hcfg hrip hF h7 h6 h2
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB Hfr Hres
  xstep Hc with HB (v := (P.fs ++ [0]).getD (q + 1) 0)
  all_goals try rw [h6, adr_1]
  all_goals try (simpa using (huser (q + 1) (by simp; omega)).canonical)
  all_goals try (simpa using hdat.load1 (i := q + 1) (by simp; omega))
  all_goals try (simpa using hdat.readable hfit hP.pf (n := 1) (off := q + 1) (by simp; omega))
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  simp only [jbe_dig] at hrip
  by_cases hdg : IsDig ((P.fs ++ [0]).getD (q + 1) 0)
  · rw [if_pos hdg] at hrip
    have hq' : q + 1 < P.fs.length := fz_lt (by omega) (by intro h; rw [h] at hdg; exact absurd hdg (by decide))
    have hd57 := hdg.2
    have hw' : (if w < 214748354 then w * 10 + (((P.fs ++ [0]).getD (q + 1) 0).toNat - 48) else w) < 2 ^ 31 := by
      split <;> omega
    iapply (f_wbody (q := q + 1) (v := w) (ih (q + 1) _ (by omega) hq' hw'
        (by rw [hpn, pnum_step (by omega), if_pos hdg])) hcfg hrip (by xfr) (by pfxreg; exact h7)
      (by pfxreg; rw [h6, adr_1]) (by pfxreg) hdg (by pfxreg; exact h2) hw) $$ Ht Hc HR HB Hfr Hres
  · rw [if_neg hdg] at hrip
    have hpe : pw (P.fs.drop (i + 1)) = (false, w, P.fs.drop (q + 1)) := by
      rw [hpn, pnum_step (by omega), if_neg hdg]
    have hws : (parseDir (P.fs.drop (i + 1))).wstar = false := by rw [pd_wstar, hpe]
    have hn : (vaTake P.R P.O (List.replicate (nW P i) false) c).2 = c := by
      simp only [nW, hws]; rfl
    have g2 : gpr32 f 2 = BitVec.ofNat 32 w := by unfold gpr32; pfxreg; exact h2
    xstep Hc
    rw [g2] at hgpr
    xstep Hc
    have T := f_wend hP hIH hD hos hcfg hrip (by xfr) (by pfxreg; exact h7) (p := q + 1) (by omega)
      (by pfxreg; rw [h6, adr_1]) (by pfxreg)
      (by pfxreg; rw [wA_num hws, pd_wlit, hpe]; exact sext_ofNat hw) (by rw [hpe]) hPv (W0 := W0)
    rw [hn] at T
    iapply T $$ Ht Hc HR HB Hfr Hres

set_option maxHeartbeats 8000000 in
/-- `0x4095c0`: the width after the flags, at `p`. -/
theorem f_wsel {P : FP} (hP : FOk P) {i : Nat} (hIH : fIH P i) {k js : Nat} {out : List Byte} {c c' : VaCur}
    {s1 ss' : List StrR} {b m' : Nat} {os' : OS} {f : Regs} (hD : DS P i k js out c c' s1 ss' b m')
    (hos : SameFds P.os os') (hcfg : Cfg f) (hrip : f .RIP = 0x4095c0#64) (hF : FR P (f .GPR))
    (h7 : (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i) {p : Nat} (hp : p ≤ P.fs.length)
    (h6 : (f .GPR)[6]! = P.fmt + BitVec.ofNat 64 p) (h0 : (f .GPR)[0]! = BitVec.setWidth 64 ((P.fs ++ [0]).getD p 0))
    (hf : (pflags (P.fs.drop (i + 1)) false false).2.2 = P.fs.drop p) {W0 : BitVec 64} {Pv : BitVec 32}
    (hPv : Pv = 0xffffffff#32) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fFr P.sp W0 Pv -∗ fRes P out c os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB Hfr Hres
  xstep Hc
  xstep Hc
  simp only [rax0, h0, sw8, cmp8] at hrip
  by_cases hs : (P.fs ++ [0]).getD p 0 = 42#8
  · rw [if_pos hs] at hrip
    iapply (f_wstar hP hIH hD hos hcfg hrip (by xfr) (by rw [hgpr]; exact h7)
      (fz_lt hp (by rw [hs]; decide)) (by rw [hgpr]; exact h6) hs hf hPv) $$ Ht Hc HR HB Hfr Hres
  · rw [if_neg hs] at hrip
    have hpn := pw_num hf hp hs
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    simp only [rax0, h0, ja_dig] at hrip
    by_cases hdg : IsDig ((P.fs ++ [0]).getD p 0)
    · rw [if_neg (fun h => h hdg)] at hrip
      have hp' : p < P.fs.length := fz_lt hp (by intro h; rw [h] at hdg; exact absurd hdg (by decide))
      have hd57 := hdg.2
      have hw' : (if 0 < 214748354 then 0 * 10 + (((P.fs ++ [0]).getD p 0).toNat - 48) else 0) < 2 ^ 31 := by
        split <;> omega
      xstep Hc
      iapply (f_wbody (q := p) (v := 0) (f_wloop hP hIH hD hos hPv _ p _ rfl hp' hw'
          (by rw [hpn, pnum_step hp, if_pos hdg])) hcfg hrip (by xfr) (by pfxreg; exact h7)
        (by pfxreg; exact h6) (by pfxreg; exact h0) hdg (by pfxreg <;> rfl) (by decide)) $$ Ht Hc HR HB Hfr Hres
    · rw [if_pos hdg] at hrip
      have hpe : pw (P.fs.drop (i + 1)) = (false, 0, P.fs.drop p) := by
        rw [hpn, pnum_step hp, if_neg hdg]
      have hws : (parseDir (P.fs.drop (i + 1))).wstar = false := by rw [pd_wstar, hpe]
      have hn : (vaTake P.R P.O (List.replicate (nW P i) false) c).2 = c := by
        simp only [nW, hws]; rfl
      xstep Hc
      xstep Hc
      xstep Hc
      have T := f_wend hP hIH hD hos hcfg hrip (by xfr) (by pfxreg; exact h7) hp
        (by pfxreg; exact h6) (by pfxreg; exact h0)
        (by pfxreg; rw [wA_num hws, pd_wlit, hpe]) (by rw [hpe]) hPv (W0 := W0)
      rw [hn] at T
      iapply T $$ Ht Hc HR HB Hfr Hres

end SafeJIT.X86.Sep
