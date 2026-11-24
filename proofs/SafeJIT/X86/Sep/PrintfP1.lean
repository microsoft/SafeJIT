/-
`__fmt`: the length modifiers (`0x40961c`).
-/
import SafeJIT.X86.Sep.PrintfDisp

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
theorem getD_ne0_lt {fs : List Byte} {q : Nat} (hq : q ≤ fs.length) (h : (fs ++ [0]).getD q 0 ≠ 0) :
    q < fs.length := fz_lt hq h

omit G in
/-- The conversion once the length modifier is parsed. -/
theorem pd_at {fs t : List Byte} (h0 : 0 ∉ fs) {q : Nat} (hq : q ≤ fs.length)
    (h : (plen (pprec (pw t).2.2).2).2 = fs.drop q) :
    (parseDir t).conv = (fs ++ [0]).getD q 0 ∧
    ((parseDir t).conv ≠ 0 → fs.length - (parseDir t).rest.length = q + 1) ∧
    ((parseDir t).conv = 0 → fs.length - (parseDir t).rest.length = q) := by
  rcases Nat.lt_or_eq_of_le hq with hl | rfl
  · have hc : (fs ++ [0]).getD q 0 ≠ 0 := by
      intro hz; apply h0
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hl, List.getElem?_eq_getElem hl] at hz
      simp only [Option.getD_some] at hz; rw [← hz]; exact List.getElem_mem hl
    rw [drop_cons0 hl] at h
    have e : parseDir t = ⟨(pw t).1, (pw t).2.1, (pprec (pw t).2.2).1, (plen (pprec (pw t).2.2).2).1,
        (fs ++ [0]).getD q 0, fs.drop (q + 1)⟩ := by
      unfold parseDir; simp only; rw [h]
    rw [e]
    refine ⟨rfl, fun _ => ?_, fun h => absurd h hc⟩
    simp only [List.length_drop]; omega
  · rw [List.drop_length] at h
    have e : parseDir t = ⟨(pw t).1, (pw t).2.1, (pprec (pw t).2.2).1, (plen (pprec (pw t).2.2).2).1, 0, []⟩ := by
      unfold parseDir; simp only; rw [h]
    rw [e, cstr_getD_len]; simp

omit G in
theorem plen_q_other {fs : List Byte} {q : Nat} (hq : q ≤ fs.length) (h1 : (fs ++ [0]).getD q 0 ≠ 104)
    (h2 : (fs ++ [0]).getD q 0 ≠ 108) (h3 : (fs ++ [0]).getD q 0 ≠ 122) :
    (plen (fs.drop q)).2 = fs.drop q := by
  rcases Nat.lt_or_eq_of_le hq with hl | rfl
  · rw [drop_cons0 hl]; exact plen_other _ h1 h2 h3
  · simp [plen]

omit G in
theorem plen_q_one {fs : List Byte} {q : Nat} (hq : q ≤ fs.length) {x : Byte} (hx : x = 104 ∨ x = 108 ∨ x = 122)
    (h1 : (fs ++ [0]).getD q 0 = x) (h2 : x = 122 ∨ (fs ++ [0]).getD (q + 1) 0 ≠ x) :
    (plen (fs.drop q)).2 = fs.drop (q + 1) := by
  have hl : q < fs.length := fz_lt hq (by rw [h1]; rcases hx with rfl | rfl | rfl <;> decide)
  rw [drop_cons0 hl, h1]
  rcases Nat.lt_or_eq_of_le (show q + 1 ≤ fs.length by omega) with hl2 | hl2
  · rw [drop_cons0 hl2]
    rcases hx with rfl | rfl | rfl
    · exact plen_h1 _ (h2.resolve_left (by decide))
    · exact plen_l1 _ (h2.resolve_left (by decide))
    · exact plen_z1 _ _
  · rw [show fs.drop (q + 1) = [] by simp; omega]
    rcases hx with rfl | rfl | rfl <;> rfl

omit G in
theorem plen_q_two {fs : List Byte} {q : Nat} (hq : q ≤ fs.length) {x : Byte} (hx : x = 104 ∨ x = 108)
    (h1 : (fs ++ [0]).getD q 0 = x) (h2 : (fs ++ [0]).getD (q + 1) 0 = x) :
    (plen (fs.drop q)).2 = fs.drop (q + 2) := by
  have hl : q < fs.length := fz_lt hq (by rw [h1]; rcases hx with rfl | rfl <;> decide)
  have hl2 : q + 1 < fs.length := fz_lt (by omega) (by rw [h2]; rcases hx with rfl | rfl <;> decide)
  rw [drop_cons0 hl, drop_cons0 hl2, h1, h2]
  rcases hx with rfl | rfl <;> rfl

omit G in
theorem adr_k (a : Addr) (q n : Nat) : a + BitVec.ofNat 64 q + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (q + n) := by
  apply BitVec.eq_of_toNat_eq; simp; omega

omit G in
theorem adr_1 (a : Addr) (q : Nat) : a + BitVec.ofNat 64 q + 1#64 = a + BitVec.ofNat 64 (q + 1) := by
  apply BitVec.eq_of_toNat_eq; simp; omega

omit G in
theorem adr_2 (a : Addr) (q : Nat) : a + BitVec.ofNat 64 q + 2#64 = a + BitVec.ofNat 64 (q + 2) := by
  apply BitVec.eq_of_toNat_eq; simp; omega

/-- Reaching the dispatch with `r13` at the conversion byte `q`. -/
theorem f_dispq {P : FP} (hP : FOk P) {i : Nat} (hIH : fIH P i) {k js : Nat} {out : List Byte} {c c' : VaCur}
    {s1 ss' : List StrR} {b m' : Nat} {os' : OS} {f : Regs} (hD : DS P i k js out c c' s1 ss' b m')
    (hos : SameFds P.os os') (hcfg : Cfg f) (hrip : f .RIP = 0x409650#64) (hF : FR P (f .GPR))
    (h7 : (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i) {q : Nat} (hq : q ≤ P.fs.length)
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 q) (h0 : (f .GPR)[0]! = BitVec.setWidth 64 ((P.fs ++ [0]).getD q 0))
    (hpl : (plen (pprec (pw (P.fs.drop (i + 1))).2.2).2).2 = P.fs.drop q) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fDirRes P i k out c os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  obtain ⟨e1, e2, e3⟩ := pd_at hP.h0 hq hpl
  exact f_disp hP hIH hD hos hcfg hrip hF h7 (fun h => by rw [h13, show nxt P i = q + 1 from e2 h]; apply BitVec.eq_of_toNat_eq; simp; omega)
    (fun h => by rw [h13, show nxt P i = q from e3 h]) (by rw [h0, e1])

omit G in
theorem cmp8 (x y : BitVec 8) : (BitVec.ofBool (x - y == 0) = 1#1) = (x = y) := by
  apply propext; bv_decide

omit G in
theorem cmp8n (x y : BitVec 8) : (BitVec.ofBool (x - y == 0) = 0#1) = ¬(x = y) := by
  apply propext; bv_decide

omit G in
theorem rax0 (G : Vector (BitVec 64) 16) : G[Functions.RAX]! = G[0]! := rfl

/-- The length-modifier stage at `pc`: `r13` at the byte `q` (in AL) after the precision. -/
def fLenAt (P : FP) (i : Nat) (pc : BitVec 64) : Prop :=
  ∀ (k js : Nat) (out : List Byte) (c c' : VaCur) (s1 ss' : List StrR) (b m' : Nat) (os' : OS) (f : Regs) (q : Nat),
    DS P i k js out c c' s1 ss' b m' → SameFds P.os os' → Cfg f → f .RIP = pc → FR P (f .GPR) →
    (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i → (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 q →
    (f .GPR)[0]! = BitVec.setWidth 64 ((P.fs ++ [0]).getD q 0) → q ≤ P.fs.length →
    (pprec (pw (P.fs.drop (i + 1))).2.2).2 = P.fs.drop q →
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fDirRes P i k out c os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }}

set_option maxHeartbeats 8000000 in
/-- `H` at `0x4098b0`. -/
theorem f_lenH {P : FP} (hP : FOk P) {i : Nat} (hIH : fIH P i) {k js : Nat} {out : List Byte} {c c' : VaCur}
    {s1 ss' : List StrR} {b m' : Nat} {os' : OS} {f : Regs} (hD : DS P i k js out c c' s1 ss' b m')
    (hos : SameFds P.os os') (hcfg : Cfg f) (hrip : f .RIP = 0x4098b0#64) (hF : FR P (f .GPR))
    (h7 : (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i) {q : Nat} (hq : q ≤ P.fs.length)
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 q) (hx : (P.fs ++ [0]).getD q 0 = 104#8)
    (hpp : (pprec (pw (P.fs.drop (i + 1))).2.2).2 = P.fs.drop q) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fDirRes P i k out c os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  have hql : q < P.fs.length := fz_lt hq (by rw [hx]; decide)
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB Hres
  xstep Hc with HB (v := (P.fs ++ [0]).getD (q + 1) 0)
  all_goals try rw [h13, adr_1]
  all_goals try (simpa using (huser (q + 1) (by simp; omega)).canonical)
  all_goals try (simpa using hdat.load1 (i := q + 1) (by simp; omega))
  all_goals try (simpa using hdat.readable hfit hP.pf (n := 1) (off := q + 1) (by simp; omega))
  xstep Hc
  xstep Hc
  simp (disch := decide) only [rax0, vector_set!_getElem!_self, sw8, cmp8] at hrip
  by_cases hxy : (P.fs ++ [0]).getD (q + 1) 0 = 104#8
  · rw [if_pos hxy] at hrip
    have hql2 : q + 1 < P.fs.length := fz_lt (by omega) (by rw [hxy]; decide)
    xstep Hc with HB (v := (P.fs ++ [0]).getD (q + 2) 0)
    all_goals try rw [h13, adr_2]
    all_goals try (simpa using (huser (q + 2) (by simp; omega)).canonical)
    all_goals try (simpa using hdat.load1 (i := q + 2) (by simp; omega))
    all_goals try (simpa using hdat.readable hfit hP.pf (n := 1) (off := q + 2) (by simp; omega))
    xstep Hc
    xstep Hc
    xstep Hc
    iapply (f_dispq hP hIH hD hos hcfg hrip (by xfr) (by pfxreg; exact h7) (q := q + 2) (by omega)
      (by pfxreg; rw [h13, adr_2]) (by pfxreg) (by rw [hpp]; exact plen_q_two hq (by decide) hx hxy)) $$ Ht Hc HR HB Hres
  · rw [if_neg hxy] at hrip
    xstep Hc
    xstep Hc
    xstep Hc
    iapply (f_dispq hP hIH hD hos hcfg hrip (by xfr) (by pfxreg; exact h7) (q := q + 1) (by omega)
      (by pfxreg; rw [h13, adr_1]) (by pfxreg) (by rw [hpp]; exact plen_q_one hq (by decide) hx (Or.inr hxy))) $$ Ht Hc HR HB Hres

set_option maxHeartbeats 8000000 in
/-- `L` at `0x409910`. -/
theorem f_lenL {P : FP} (hP : FOk P) {i : Nat} (hIH : fIH P i) {k js : Nat} {out : List Byte} {c c' : VaCur}
    {s1 ss' : List StrR} {b m' : Nat} {os' : OS} {f : Regs} (hD : DS P i k js out c c' s1 ss' b m')
    (hos : SameFds P.os os') (hcfg : Cfg f) (hrip : f .RIP = 0x409910#64) (hF : FR P (f .GPR))
    (h7 : (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i) {q : Nat} (hq : q ≤ P.fs.length)
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 q) (hx : (P.fs ++ [0]).getD q 0 = 108#8)
    (hpp : (pprec (pw (P.fs.drop (i + 1))).2.2).2 = P.fs.drop q) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fDirRes P i k out c os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  have hql : q < P.fs.length := fz_lt hq (by rw [hx]; decide)
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB Hres
  xstep Hc with HB (v := (P.fs ++ [0]).getD (q + 1) 0)
  all_goals try rw [h13, adr_1]
  all_goals try (simpa using (huser (q + 1) (by simp; omega)).canonical)
  all_goals try (simpa using hdat.load1 (i := q + 1) (by simp; omega))
  all_goals try (simpa using hdat.readable hfit hP.pf (n := 1) (off := q + 1) (by simp; omega))
  xstep Hc
  xstep Hc
  simp (disch := decide) only [rax0, vector_set!_getElem!_self, sw8, cmp8] at hrip
  by_cases hxy : (P.fs ++ [0]).getD (q + 1) 0 = 108#8
  · rw [if_pos hxy] at hrip
    have hql2 : q + 1 < P.fs.length := fz_lt (by omega) (by rw [hxy]; decide)
    xstep Hc with HB (v := (P.fs ++ [0]).getD (q + 2) 0)
    all_goals try rw [h13, adr_2]
    all_goals try (simpa using (huser (q + 2) (by simp; omega)).canonical)
    all_goals try (simpa using hdat.load1 (i := q + 2) (by simp; omega))
    all_goals try (simpa using hdat.readable hfit hP.pf (n := 1) (off := q + 2) (by simp; omega))
    xstep Hc
    xstep Hc
    xstep Hc
    iapply (f_dispq hP hIH hD hos hcfg hrip (by xfr) (by pfxreg; exact h7) (q := q + 2) (by omega)
      (by pfxreg; rw [h13, adr_2]) (by pfxreg) (by rw [hpp]; exact plen_q_two hq (by decide) hx hxy)) $$ Ht Hc HR HB Hres
  · rw [if_neg hxy] at hrip
    xstep Hc
    xstep Hc
    xstep Hc
    iapply (f_dispq hP hIH hD hos hcfg hrip (by xfr) (by pfxreg; exact h7) (q := q + 1) (by omega)
      (by pfxreg; rw [h13, adr_1]) (by pfxreg) (by rw [hpp]; exact plen_q_one hq (by decide) hx (Or.inr hxy))) $$ Ht Hc HR HB Hres

set_option maxHeartbeats 8000000 in
theorem f_len5 {P : FP} (hP : FOk P) {i : Nat} (hIH : fIH P i) : fLenAt P i 0x409625#64 := by
  intro k js out c c' s1 ss' b m' os' f q hD hos hcfg hrip hF h7 h13 h0 hq hpp
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB Hres
  xstep Hc
  xstep Hc
  simp only [rax0, h0, sw8, cmp8] at hrip
  by_cases hh : (P.fs ++ [0]).getD q 0 = 104#8
  · rw [if_pos hh] at hrip
    iapply (f_lenH hP hIH hD hos hcfg hrip (by xfr) (by rw [hgpr]; exact h7) hq (by rw [hgpr]; exact h13) hh hpp)
      $$ Ht Hc HR HB Hres
  rw [if_neg hh] at hrip
  xstep Hc
  xstep Hc
  simp only [rax0, h0, sw8, cmp8] at hrip
  by_cases hl : (P.fs ++ [0]).getD q 0 = 108#8
  · rw [if_pos hl] at hrip
    iapply (f_lenL hP hIH hD hos hcfg hrip (by xfr) (by rw [hgpr]; exact h7) hq (by rw [hgpr]; exact h13) hl hpp)
      $$ Ht Hc HR HB Hres
  rw [if_neg hl] at hrip
  xstep Hc
  xstep Hc
  xstep Hc
  simp (disch := decide) only [rax0, vector_set!_getElem!_ne, h0, sw8, cmp8n] at hrip
  by_cases hz : (P.fs ++ [0]).getD q 0 = 122#8
  · rw [if_neg (fun h => h hz)] at hrip
    have hql : q < P.fs.length := fz_lt hq (by rw [hz]; decide)
    xstep Hc with HB (v := (P.fs ++ [0]).getD (q + 1) 0)
    all_goals try rw [hgpr, vector_set!_getElem!_ne (by decide), h13, adr_1]
    all_goals try rw [h13, adr_1]
    all_goals try (simpa using (huser (q + 1) (by simp; omega)).canonical)
    all_goals try (simpa using hdat.load1 (i := q + 1) (by simp; omega))
    all_goals try (simpa using hdat.readable hfit hP.pf (n := 1) (off := q + 1) (by simp; omega))
    xstep Hc
    xstep Hc
    xstep Hc
    iapply (f_dispq hP hIH hD hos hcfg hrip (by xfr) (by pfxreg; exact h7) (q := q + 1) (by omega)
      (by pfxreg; rw [h13, adr_1]) (by pfxreg) (by rw [hpp]; exact plen_q_one hq (by decide) hz (Or.inl rfl)))
      $$ Ht Hc HR HB Hres
  rw [if_pos hz] at hrip
  iapply (f_dispq hP hIH hD hos hcfg hrip (by xfr) (by pfxreg; exact h7) hq
    (by pfxreg; exact h13) (by pfxreg; exact h0) (by rw [hpp]; exact plen_q_other hq hh hl hz)) $$ Ht Hc HR HB Hres

set_option maxHeartbeats 8000000 in
/-- `0x40961c`: the `-` flag clears the `0` flag. -/
theorem f_len {P : FP} (hP : FOk P) {i : Nat} (hIH : fIH P i) : fLenAt P i 0x40961c#64 := by
  intro k js out c c' s1 ss' b m' os' f q hD hos hcfg hrip hF h7 h13 h0 hq hpp
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB Hres
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (f_len5 hP hIH k js out c c' s1 ss' b m' os' f q hD hos hcfg hrip (by xfr) (by rw [hgpr]; exact h7)
      (by rw [hgpr]; exact h13) (by rw [hgpr]; exact h0) hq hpp) $$ Ht Hc HR HB Hres
  icases Hres with ⟨⟨⟨%l, %z, Hl, Hz, Hw⟩, Hfr⟩, Hrs⟩
  have g5 : gpr32 f 5 = 0#32 := by unfold gpr32; rw [hgpr, hF.z]; rfl
  rw [ptsN_eq_bytes 4 (P.sp - 72 + 4)]
  xstep Hc with Hz writes (bytesOf 4 0#32)
  all_goals try rw [hF.s, show P.sp - 88 + 20#64 = P.sp - 72 + 4 by bv_omega]
  all_goals try rw [g5]
  all_goals try pfmside4
  ihave Hz := ptsN_of_bytes $$ Hz
  iapply (f_len5 hP hIH k js out c c' s1 ss' b m' os' f q hD hos hcfg hrip (by xfr) (by rw [hgpr]; exact h7)
      (by rw [hgpr]; exact h13) (by rw [hgpr]; exact h0) hq hpp) $$ Ht Hc HR HB
  isplitl [Hl Hz Hw Hfr]
  · isplitl [Hl Hz Hw]
    · iexists l, 0#32
      isplitl [Hl]; · iexact Hl
      isplitl [Hz]; · iexact Hz
      iexact Hw
    iexact Hfr
  iexact Hrs

end SafeJIT.X86.Sep
