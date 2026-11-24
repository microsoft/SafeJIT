/-
`__fmt`: the precision digits (`0x4096c8`).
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
theorem jg_sat {v : Nat} (hv : v < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 v - 214748353#32 == 0) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 v - 214748353#32).msb =
        BitVec.ofBool ((BitVec.ofNat 32 v).ssubOverflow 214748353#32)) = ¬(v < 214748354) := by
  have key : ∀ x : BitVec 32, x.msb = false →
      ((BitVec.ofBool (x - 214748353#32 == 0) = 0#1 ∧
        BitVec.ofBool (x - 214748353#32).msb = BitVec.ofBool (x.ssubOverflow 214748353#32)) ↔ 214748353#32 < x) := by
    intro x; bv_decide
  have hm : (BitVec.ofNat 32 v).msb = false := by
    rw [BitVec.msb_eq_toNat]; simp [BitVec.toNat_ofNat]; omega
  apply propext; rw [key _ hm, BitVec.lt_def]; simp [BitVec.toNat_ofNat]; omega

omit G in
theorem dig_step (x : BitVec 64) (b : BitVec 8) (hd : IsDig b) {v : Nat} (hx : x.setWidth 32 = BitVec.ofNat 32 v) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.signExtend 32 (BitVec.setWidth 8
      (BitVec.setWidth 64 (BitVec.setWidth 32 b - 48#32)))) +
        BitVec.setWidth 64 (BitVec.setWidth 32 (x + x <<< 2#2)) <<< 1#2))) =
      BitVec.ofNat 32 (v * 10 + (b.toNat - 48)) := by
  have k : ∀ (x : BitVec 64) (b : BitVec 8), 48#8 ≤ b → b ≤ 57#8 →
      BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.signExtend 32 (BitVec.setWidth 8
        (BitVec.setWidth 64 (BitVec.setWidth 32 b - 48#32)))) +
          BitVec.setWidth 64 (BitVec.setWidth 32 (x + x <<< 2#2)) <<< 1#2))) =
        x.setWidth 32 * 10#32 + (b - 48#8).setWidth 32 := by
    intro x b; bv_decide
  have hb := b.isLt
  rw [k x b (by rw [BitVec.le_def]; simp; omega) (by rw [BitVec.le_def]; simp; omega), hx]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_setWidth]
  omega

omit G in
theorem jbe_dig (b : BitVec 8) :
    (BitVec.ofBool ((BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.setWidth 64 b + 18446744073709551568#64)))).usubOverflow 9#8) = 1#1 ∨
      BitVec.ofBool (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.setWidth 64 b + 18446744073709551568#64))) - 9#8 == 0) = 1#1) = IsDig b := by
  have k : ∀ b : BitVec 8, (BitVec.ofBool ((BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.setWidth 64 b + 18446744073709551568#64)))).usubOverflow 9#8) = 1#1 ∨
      BitVec.ofBool (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.setWidth 64 b + 18446744073709551568#64))) - 9#8 == 0) = 1#1) ↔ (48#8 ≤ b ∧ b ≤ 57#8) := by
    intro b; bv_decide
  apply propext; rw [k, BitVec.le_def, BitVec.le_def]; simp

/-- The continuation at `0x4096dc`: `r13` at the digit `q`, `edx = w`. -/
def fPK (P : FP) (i k : Nat) (out : List Byte) (c : VaCur) (os' : OS) (Pv : BitVec 32) (q w : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x4096dc#64 → FR P (f .GPR) → (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i →
    (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 q → (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 w →
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fPR P i k out c os' Pv -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }}

set_option maxHeartbeats 8000000 in
/-- `0x4096c8`: one precision digit. -/
theorem f_pbody {P : FP} {i k : Nat} {out : List Byte} {c : VaCur} {os' : OS} {Pv : BitVec 32} {q v : Nat}
    (hK : fPK P i k out c os' Pv q
      (if v < 214748354 then v * 10 + (((P.fs ++ [0]).getD q 0).toNat - 48) else v))
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4096c8#64) (hF : FR P (f .GPR))
    (h7 : (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i) (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 q)
    (h0 : (f .GPR)[0]! = BitVec.setWidth 64 ((P.fs ++ [0]).getD q 0)) (hdg : IsDig ((P.fs ++ [0]).getD q 0))
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 v) (hv : v < 2 ^ 31) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fPR P i k out c os' Pv -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  generalize hG : f .GPR = G1 at *
  have g2 : gpr32 f 2 = BitVec.ofNat 32 v := by unfold gpr32; rw [hG]; exact h2
  iintro #Ht #Hc #HR HB Hres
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
    iapply (hK f hcfg hrip (by xfr) (by pfxreg; exact h7) (by pfxreg; exact h13)
      (by rw [if_pos hs]; exact h2')) $$ Ht Hc HR HB Hres
  · rw [if_pos hs] at hrip
    iapply (hK f hcfg hrip (by xfr) (by rw [hgpr]; exact h7) (by rw [hgpr]; exact h13)
      (by rw [hgpr, if_neg hs]; exact h2)) $$ Ht Hc HR HB Hres

set_option maxHeartbeats 8000000 in
/-- `0x4096dc`: the precision digit loop. -/
theorem f_ploop {P : FP} (hP : FOk P) {i : Nat} (hIH : fIH P i) {k js : Nat} {out : List Byte} {c c' : VaCur}
    {s1 ss' : List StrR} {b m' : Nat} {os' : OS} (hD : DS P i k js out c c' s1 ss' b m')
    (hos : SameFds P.os os') {Pv : BitVec 32} : ∀ (d q w : Nat), P.fs.length - q = d → q < P.fs.length →
    w < 2 ^ 31 →
    pprec (pw (P.fs.drop (i + 1))).2.2 = (some (some (pnum (P.fs.drop (q + 1)) w).1), (pnum (P.fs.drop (q + 1)) w).2) →
    fPK P i k out (cStar P i c) os' Pv q w := by
  intro d
  induction d with
  | zero => intro q w hd hq; omega
  | succ d ih =>
  intro q w hd hq hw hpp f hcfg hrip hF h7 h13 h2
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB Hres
  xstep Hc with HB (v := (P.fs ++ [0]).getD (q + 1) 0)
  all_goals try rw [h13, adr_1]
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
    iapply (f_pbody (q := q + 1) (v := w) (ih (q + 1) _ (by omega) hq' hw'
        (by rw [hpp, pnum_step (by omega), if_pos hdg])) hcfg hrip (by xfr) (by pfxreg; exact h7)
      (by pfxreg; rw [h13, adr_1]) (by pfxreg) hdg (by pfxreg; exact h2) hw) $$ Ht Hc HR HB Hres
  · rw [if_neg hdg] at hrip
    iapply (f_pend hP hIH hD hos hcfg hrip (by xfr) (by pfxreg; exact h7) (q := q + 1) (v := w) (by omega)
      (by pfxreg; rw [h13, adr_1]) (by pfxreg) (by pfxreg; exact h2)
      (by rw [hpp, pnum_step (by omega), if_neg hdg])) $$ Ht Hc HR HB Hres

end SafeJIT.X86.Sep
