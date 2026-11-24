/-
`__fmt`: the unbounded `%s` scan and the scan entry `0x40988d`.
-/
import SafeJIT.X86.Sep.PrintfS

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

set_option maxHeartbeats 8000000 in
/-- The unbounded scan at `0x409898` (negative precision in ECX): RAX = `j`. -/
theorem f_sul {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hne : (parseDir (P.fs.drop (i + 1))).conv ≠ 101)
    {a : Addr} {dq : DFrac} {p : Perm} {bs : List Byte} {Q : IP}
    (h0s : (0 : Byte) ∉ bs) (hbb : max ((parseDir (P.fs.drop (i + 1))).widthA (P.args.drop k)).toNat bs.length ≤ b)
    (hp : p.r = true) :
    ∀ (d j : Nat) (f : Regs), bs.length - j = d → j ≤ bs.length → Cfg f → f .RIP = 0x409898#64 →
    FR P (f .GPR) → (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i) →
    (f .GPR)[0]! = BitVec.ofNat 64 j → ((f .GPR)[1]!.setWidth 32).msb = true → (f .GPR)[9]! = a →
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fSt P i k out c' os' a dq p bs Q -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  intro d
  induction d with
  | zero =>
    intro j f hd hjl hcfg hrip hF h13 h0 h1 h9
    generalize hG : f .GPR = G1 at *
    iintro #Ht #Hc #HR HB ⟨Hfr, Hs, Hos, HK, Hva, Hb, HQ, Hw⟩
    xstep Hc with Hb (v := (bs ++ [0]).getD j 0)
    all_goals try rw [h9, h0]
    all_goals try (simpa using (huser j (by simp; omega)).canonical)
    all_goals try (simpa using hdat.load1 (i := j) (by simp; omega))
    all_goals try (simpa using hdat.readable hfit hp (n := 1) (off := j) (by simp; omega))
    xstep Hc
    have hz := cstr_getD_eq_zero h0s (j := j) hjl
    rw [hz.2 (by omega), if_pos (by decide)] at hrip
    iapply (f_s320 (a := a) (dq := dq) (p := p) (bs := bs) (Q := Q) hP hD hos hIH hcfg hrip
      (by rw [hgpr]; try exact hF) (by rw [hgpr]; try exact h13) hne
      (by rw [hgpr]; try exact h0) (by rw [hgpr]; try exact h9) hjl (by omega) hp) $$ Ht Hc HR HB
    isplitl [Hfr]; · iexact Hfr
    isplitl [Hs]; · iexact Hs
    isplitl [Hos]; · iexact Hos
    isplitl [HK]; · iexact HK
    isplitl [Hva]; · iexact Hva
    isplitl [Hb]; · iexact Hb
    isplitl [HQ]; · iexact HQ
    iexact Hw
  | succ d ih =>
    intro j f hd hjl hcfg hrip hF h13 h0 h1 h9
    generalize hG : f .GPR = G1 at *
    iintro #Ht #Hc #HR HB ⟨Hfr, Hs, Hos, HK, Hva, Hb, HQ, Hw⟩
    xstep Hc with Hb (v := (bs ++ [0]).getD j 0)
    all_goals try rw [h9, h0]
    all_goals try (simpa using (huser j (by simp; omega)).canonical)
    all_goals try (simpa using hdat.load1 (i := j) (by simp; omega))
    all_goals try (simpa using hdat.readable hfit hp (n := 1) (off := j) (by simp; omega))
    xstep Hc
    have hz := cstr_getD_eq_zero h0s (j := j) hjl
    rw [if_neg (by rw [beq_eq_false_iff_ne.2 (mt hz.1 (by omega))]; decide)] at hrip
    xstep Hc
    have g1 : gpr32 f 1 = G1[1]!.setWidth 32 := by unfold gpr32; pfxreg
    xstep Hc
    xstep Hc
    rw [g1, h1, if_pos (by decide)] at hrip
    iapply (ih (j + 1) f (by omega) (by omega) hcfg hrip (by rw [hgpr]; exact hF.set 0 _ (by decide))
      (by pfxreg; exact h13) (by pfxreg; rw [h0, BitVec.ofNat_add]) (by pfxreg; exact h1)
      (by pfxreg; exact h9)) $$ Ht Hc HR HB
    isplitl [Hfr]; · iexact Hfr
    isplitl [Hs]; · iexact Hs
    isplitl [Hos]; · iexact Hos
    isplitl [HK]; · iexact HK
    isplitl [Hva]; · iexact Hva
    isplitl [Hb]; · iexact Hb
    isplitl [HQ]; · iexact HQ
    iexact Hw

omit G in
theorem sext_pos (x : BitVec 32) (h : x.msb = false) : x.signExtend 64 = BitVec.ofNat 64 x.toNat := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false h]; apply BitVec.eq_of_toNat_eq; simp

set_option maxHeartbeats 8000000 in
/-- `0x40988d`: scan the string at R9 (precision in ECX), then call `field`. -/
theorem f_s22d {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} {f : Regs} (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hne : (parseDir (P.fs.drop (i + 1))).conv ≠ 101)
    {a : Addr} {dq : DFrac} {p : Perm} {bs : List Byte} {Q : IP}
    (h0s : (0 : Byte) ∉ bs) (hbb : max ((parseDir (P.fs.drop (i + 1))).widthA (P.args.drop k)).toNat bs.length ≤ b)
    (hp : p.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x40988d#64) (hF : FR P (f .GPR))
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (h1 : (f .GPR)[1]!.setWidth 32 = (parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k))
    (h9 : (f .GPR)[9]! = a) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fSt P i k out c' os' a dq p bs Q -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  generalize hPv : (parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k) = Pv at *
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB H
  have g1a : gpr32 f 1 = Pv := by unfold gpr32; rw [hG]; exact h1
  xstep Hc
  xstep Hc
  xstep Hc
  have g1b : gpr32 f 1 = Pv := by unfold gpr32; pfxreg; exact h1
  xstep Hc
  xstep Hc
  rw [g1a] at hgpr
  rw [g1b] at hrip
  have hF' := (hF.set 2 (BitVec.signExtend 64 Pv) (by decide)).set 0 0#64 (by decide)
  cases hm : Pv.msb
  · rw [if_neg (by rw [hm]; decide)] at hrip
    xstep Hc
    iapply (f_sbl hP hD hos hIH hne (q := Pv.toNat) (by omega) h0s hbb hp Pv.toNat 0 f (by omega) (by omega)
      (by omega) hcfg hrip (by rw [hgpr]; exact hF') (by pfxreg; exact h13) (by pfxreg)
      (by pfxreg; exact sext_pos _ hm) (by pfxreg; exact h9)) $$ Ht Hc HR HB H
  · rw [if_pos (by rw [hm]; decide)] at hrip
    iapply (f_sul hP hD hos hIH hne h0s hbb hp bs.length 0 f (by omega) (by omega) hcfg hrip (by rw [hgpr]; exact hF')
      (by pfxreg; exact h13) (by pfxreg) (by pfxreg; rw [h1]; exact hm) (by pfxreg; exact h9)) $$ Ht Hc HR HB H

end SafeJIT.X86.Sep
