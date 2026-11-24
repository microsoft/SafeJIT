/-
`__fmt`: the directive entry and the flags (`0x409560`–`0x4095b8`).
-/
import SafeJIT.X86.Sep.PrintfP9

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
/-- `0x4095b4`: store the `-` flag. -/
theorem f_fl {P : FP} (hP : FOk P) {i : Nat} (hIH : fIH P i) {k js : Nat} {out : List Byte} {c c' : VaCur}
    {s1 ss' : List StrR} {b m' : Nat} {os' : OS} {f : Regs} (hD : DS P i k js out c c' s1 ss' b m')
    (hos : SameFds P.os os') (hcfg : Cfg f) (hrip : f .RIP = 0x4095b4#64) (hF : FR P (f .GPR))
    (h7 : (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i) {p : Nat} (hp : p ≤ P.fs.length)
    (h6 : (f .GPR)[6]! = P.fmt + BitVec.ofNat 64 p) (h0 : (f .GPR)[0]! = BitVec.setWidth 64 ((P.fs ++ [0]).getD p 0))
    (hf : (pflags (P.fs.drop (i + 1)) false false).2.2 = P.fs.drop p) {W0 : BitVec 64} {Pv : BitVec 32}
    (hPv : Pv = 0xffffffff#32) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fFr P.sp W0 Pv -∗ fRes P out c os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  generalize hG : f .GPR = G1 at *
  have h4 := hF.s
  iintro #Ht #Hc #HR HB ⟨⟨%l, %z, Hl, Hz, Hw⟩, Hpv, Hfr⟩ Hres
  xstep Hc
  xstep Hc
  by_cases hc : BitVec.ofBool (BitVec.setWidth 8 G1[1]! == 0) = 1#1
  · rw [if_pos hc] at hrip
    iapply (f_wsel hP hIH hD hos hcfg hrip (by xfr) (by rw [hgpr]; exact h7) hp (by rw [hgpr]; exact h6)
      (by rw [hgpr]; exact h0) hf hPv) $$ Ht Hc HR HB [Hl Hz Hw Hpv Hfr] Hres
    isplitl [Hl Hz Hw]
    · iexists l, z
      isplitl [Hl]; · iexact Hl
      isplitl [Hz]; · iexact Hz
      iexact Hw
    isplitl [Hpv]; · iexact Hpv
    iexact Hfr
  · rw [if_neg hc] at hrip
    rw [ptsN_eq_bytes 4 (P.sp - 72)]
    xstep Hc with Hl writes (bytesOf 4 1#32)
    all_goals try rw [h4, show P.sp - 88 + 16#64 = P.sp - 72 by bv_omega]
    all_goals try pfmside4
    ihave Hl := ptsN_of_bytes $$ Hl
    iapply (f_wsel hP hIH hD hos hcfg hrip (by xfr) (by rw [hgpr]; exact h7) hp (by rw [hgpr]; exact h6)
      (by rw [hgpr]; exact h0) hf hPv) $$ Ht Hc HR HB [Hl Hz Hw Hpv Hfr] Hres
    iapply fFr_l1
    isplitl [Hl]; · iexact Hl
    isplitl [Hz]; · iexact Hz
    isplitl [Hw]; · iexact Hw
    isplitl [Hpv]; · iexact Hpv
    iexact Hfr

set_option maxHeartbeats 8000000 in
/-- `0x4095a8`: store the `0` flag. -/
theorem f_fend {P : FP} (hP : FOk P) {i : Nat} (hIH : fIH P i) {k js : Nat} {out : List Byte} {c c' : VaCur}
    {s1 ss' : List StrR} {b m' : Nat} {os' : OS} {f : Regs} (hD : DS P i k js out c c' s1 ss' b m')
    (hos : SameFds P.os os') (hcfg : Cfg f) (hrip : f .RIP = 0x4095a8#64) (hF : FR P (f .GPR))
    (h7 : (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i) {p : Nat} (hp : p ≤ P.fs.length)
    (h6 : (f .GPR)[6]! = P.fmt + BitVec.ofNat 64 p) (h0 : (f .GPR)[0]! = BitVec.setWidth 64 ((P.fs ++ [0]).getD p 0))
    (hf : (pflags (P.fs.drop (i + 1)) false false).2.2 = P.fs.drop p) {W0 : BitVec 64} {Pv : BitVec 32}
    (hPv : Pv = 0xffffffff#32) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fFr P.sp W0 Pv -∗ fRes P out c os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  generalize hG : f .GPR = G1 at *
  have h4 := hF.s
  iintro #Ht #Hc #HR HB ⟨⟨%l, %z, Hl, Hz, Hw⟩, Hpv, Hfr⟩ Hres
  xstep Hc
  xstep Hc
  by_cases hc : BitVec.ofBool (BitVec.setWidth 8 G1[2]! == 0) = 1#1
  · rw [if_pos hc] at hrip
    iapply (f_fl hP hIH hD hos hcfg hrip (by xfr) (by rw [hgpr]; exact h7) hp (by rw [hgpr]; exact h6)
      (by rw [hgpr]; exact h0) hf hPv) $$ Ht Hc HR HB [Hl Hz Hw Hpv Hfr] Hres
    isplitl [Hl Hz Hw]
    · iexists l, z
      isplitl [Hl]; · iexact Hl
      isplitl [Hz]; · iexact Hz
      iexact Hw
    isplitl [Hpv]; · iexact Hpv
    iexact Hfr
  · rw [if_neg hc] at hrip
    rw [ptsN_eq_bytes 4 (P.sp - 72 + 4)]
    xstep Hc with Hz writes (bytesOf 4 1#32)
    all_goals try rw [h4, show P.sp - 88 + 20#64 = P.sp - 72 + 4 by bv_omega]
    all_goals try pfmside4
    ihave Hz := ptsN_of_bytes $$ Hz
    iapply (f_fl hP hIH hD hos hcfg hrip (by xfr) (by rw [hgpr]; exact h7) hp (by rw [hgpr]; exact h6)
      (by rw [hgpr]; exact h0) hf hPv) $$ Ht Hc HR HB [Hl Hz Hw Hpv Hfr] Hres
    isplitl [Hl Hz Hw]
    · iexists l, 1#32
      isplitl [Hl]; · iexact Hl
      isplitl [Hz]; · iexact Hz
      iexact Hw
    isplitl [Hpv]; · iexact Hpv
    iexact Hfr

/-- The flags loop head `0x409595`: `rsi` at `q`. -/
def fFK (P : FP) (i _k : Nat) (out : List Byte) (c : VaCur) (os' : OS) (W0 : BitVec 64) (Pv : BitVec 32)
    (q : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x409595#64 → FR P (f .GPR) → (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i →
    (f .GPR)[6]! = P.fmt + BitVec.ofNat 64 q →
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fFr P.sp W0 Pv -∗ fRes P out c os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }}

set_option maxHeartbeats 8000000 in
/-- One step of the flags loop. -/
theorem f_fstep {P : FP} (hP : FOk P) {i : Nat} (hIH : fIH P i) {k js : Nat} {out : List Byte} {c c' : VaCur}
    {s1 ss' : List StrR} {b m' : Nat} {os' : OS} (hD : DS P i k js out c c' s1 ss' b m')
    (hos : SameFds P.os os') {W0 : BitVec 64} {Pv : BitVec 32} (hPv : Pv = 0xffffffff#32) {q : Nat}
    (hq : q ≤ P.fs.length)
    (hf : (pflags (P.fs.drop (i + 1)) false false).2.2 = (pflags (P.fs.drop q) false false).2.2)
    (ih : q < P.fs.length → (P.fs ++ [0]).getD q 0 = 45 ∨ (P.fs ++ [0]).getD q 0 = 48 → fFK P i k out c os' W0 Pv (q + 1)) : fFK P i k out c os' W0 Pv q := by
  intro f hcfg hrip hF h7 h6
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB Hfr Hres
  xstep Hc with HB (v := (P.fs ++ [0]).getD q 0)
  all_goals try rw [h6]
  all_goals try rw [BitVec.add_zero]
  all_goals try (simpa using (huser q (by simp; omega)).canonical)
  all_goals try (simpa using hdat.load1 (i := q) (by simp; omega))
  all_goals try (simpa using hdat.readable hfit hP.pf (n := 1) (off := q) (by simp; omega))
  xstep Hc
  xstep Hc
  simp (disch := decide) only [rax0, vector_set!_getElem!_self, sw8, cmp8n] at hrip
  by_cases h45 : (P.fs ++ [0]).getD q 0 = 45#8
  · rw [if_neg (not_not_intro h45)] at hrip
    have hq' : q < P.fs.length := fz_lt hq (by rw [h45]; decide)
    xstep Hc
    xstep Hc
    xstep Hc
    iapply (ih hq' (Or.inl h45) f hcfg hrip (by xfr) (by pfxreg; exact h7) (by pfxreg; rw [h6, adr_1])) $$ Ht Hc HR HB Hfr Hres
  · rw [if_pos h45] at hrip
    xstep Hc
    xstep Hc
    simp (disch := decide) only [rax0, vector_set!_getElem!_ne, vector_set!_getElem!_self, sw8, cmp8n] at hrip
    by_cases h48 : (P.fs ++ [0]).getD q 0 = 48#8
    · rw [if_neg (not_not_intro h48)] at hrip
      have hq' : q < P.fs.length := fz_lt hq (by rw [h48]; decide)
      xstep Hc
      xstep Hc
      iapply (ih hq' (Or.inr h48) f hcfg hrip (by xfr) (by pfxreg; exact h7) (by pfxreg; rw [h6, adr_1])) $$ Ht Hc HR HB Hfr Hres
    · rw [if_pos h48] at hrip
      have hf' : (pflags (P.fs.drop (i + 1)) false false).2.2 = P.fs.drop q := by
        rw [hf, pflags_step hq, if_neg (by rintro (h | h) <;> contradiction)]
      iapply (f_fend hP hIH hD hos hcfg hrip (by xfr) (by pfxreg; exact h7) hq (by pfxreg; exact h6) (by pfxreg)
        hf' hPv) $$ Ht Hc HR HB Hfr Hres

/-- The flags loop. -/
theorem f_floop {P : FP} (hP : FOk P) {i : Nat} (hIH : fIH P i) {k js : Nat} {out : List Byte} {c c' : VaCur}
    {s1 ss' : List StrR} {b m' : Nat} {os' : OS} (hD : DS P i k js out c c' s1 ss' b m')
    (hos : SameFds P.os os') {W0 : BitVec 64} {Pv : BitVec 32} (hPv : Pv = 0xffffffff#32) :
    ∀ d q, P.fs.length - q = d → q ≤ P.fs.length →
      (pflags (P.fs.drop (i + 1)) false false).2.2 = (pflags (P.fs.drop q) false false).2.2 →
      fFK P i k out c os' W0 Pv q := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ihd =>
  intro q hd hq hf
  refine f_fstep hP hIH hD hos hPv hq hf (fun hq' h => ihd (P.fs.length - (q + 1)) (by omega) (q + 1) rfl
    (by omega) ?_)
  rw [hf, pflags_step hq, if_pos h]

theorem ptsN_gen {n : Nat} {a : Addr} {v : BitVec (8 * n)} :
    ptsN a (.own 1) rwPerm n v ⊢ ∃ x : BitVec (8 * n), ⌜x = v⌝ ∗ ptsN a (.own 1) rwPerm n x := by
  iintro H; iexists v; isplitr; · ipureintro; rfl
  iexact H

set_option maxHeartbeats 8000000 in
/-- `0x409560`: the directive entry. -/
theorem f_dir {P : FP} (hP : FOk P) {i : Nat} (hIH : fIH P i) : fDirAt P i := by
  intro k js out c os' f hI hos hcfg hrip hF h7 hi h37
  obtain ⟨c', s1, ss', b, m', hD⟩ := DS.of hI hi h37
  generalize hG : f .GPR = G1 at *
  have h4 := hF.s
  iintro #Ht #Hc #HR HB Hs Hres
  ihave ⟨H88, H80, H72, H64, H56, H48, H40⟩ := fFr_open _ $$ Hs
  icases H56 with ⟨%w56, H56⟩
  ihave ⟨Hp, Hj⟩ := (ptsN8_split _ _).1 $$ H56
  obtain ⟨Pv, hPv⟩ : ∃ v : BitVec 32, v = 0xffffffff#32 := ⟨_, rfl⟩
  rw [ptsN_eq_bytes 4 (P.sp - 56)]
  xstep Hc with Hp writes (bytesOf 4 Pv)
  all_goals try rw [h4, show P.sp - 88 + 32#64 = P.sp - 56 by bv_omega]
  all_goals try rw [← hPv]
  all_goals try pfmside4
  ihave Hp := ptsN_of_bytes $$ Hp
  xstep Hc
  xstep Hc
  xstep Hc
  icases H72 with ⟨%w72, H72⟩
  rw [ptsN_eq_bytes 8 (P.sp - 72)]
  xstep Hc with H72 writes (bytesOf 8 0#64)
  all_goals try rw [h4, show P.sp - 88 + 16#64 = P.sp - 72 by bv_omega]
  all_goals try mside
  ihave H72 := ptsN_of_bytes $$ H72
  icases H64 with ⟨%w64, H64⟩
  rw [ptsN_eq_bytes 8 (P.sp - 64)]
  xstep Hc with H64 writes (bytesOf 8 0#64)
  all_goals try rw [h4, show P.sp - 88 + 24#64 = P.sp - 64 by bv_omega]
  all_goals try mside
  ihave H64 := ptsN_of_bytes $$ H64
  ihave ⟨%W0, %-, H64⟩ := ptsN_gen $$ H64
  xstep Hc
  ihave ⟨Hl, Hz⟩ := (ptsN8_split _ _).1 $$ H72
  iapply (f_floop hP hIH hD hos (W0 := W0) (Pv := Pv) hPv _ (i + 1) rfl (by omega) rfl f hcfg hrip
    (by xfr) (by pfxreg; exact h7) (by pfxreg; rw [h7, adr_1])) $$ Ht Hc HR HB [Hl Hz H64 Hp Hj H88 H80 H48 H40] Hres
  isplitl [Hl Hz H64]
  · iexists _, _
    isplitl [Hl]; · iexact Hl
    isplitl [Hz]; · rw [show P.sp - 72 + 4 = P.sp - 72 + 4 from rfl]; iexact Hz
    rw [show P.sp - 72 + 8 = P.sp - 64 by bv_omega]; iexact H64
  isplitl [Hp]; · rw [show P.sp - 72 + 16 = P.sp - 56 by bv_omega]; iexact Hp
  isplitl [Hj]; · iexists _; rw [show P.sp - 72 + 16 + 4 = P.sp - 56 + 4 by bv_omega]; iexact Hj
  isplitl [H88]; · iexact H88
  isplitl [H80]; · iexact H80
  isplitl [H48]; · iexact H48
  iexact H40

end SafeJIT.X86.Sep
