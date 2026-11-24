/-
`__fmt`: the `%s` directive (`0x409862`), the length scan and the `field` call.
-/
import SafeJIT.X86.Sep.PrintfCh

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

/-- The `%s` state: the frame, the loop resources and the string `bs` at `a` taken out of `Q`. -/
abbrev fSt (P : FP) (i k : Nat) (out : List Byte) (c' : VaCur) (os' : OS) (a : Addr) (dq : DFrac) (p : Perm)
    (bs : List Byte) (Q : IP) : IP :=
  iprop(fFr P.sp ((parseDir (P.fs.drop (i + 1))).widthA (P.args.drop k))
      ((parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k)) ∗
    slots (P.sp - 1296) 151 ∗ osIs os' ∗ sinkAt os' P.o (P.acc ++ out) (P.r - out.length) ∗
    vaAt P.ap P.rsa P.ov c' P.dqr P.pr P.dqa P.pa P.R P.O ∗
    bytesQ a dq p (bs ++ [0]) ∗ Q ∗ (bytesQ a dq p (bs ++ [0]) -∗ Q -∗ fKeep P))

omit G in
theorem s_haddr (x s : BitVec 64) (h : x = s - 88) : x + 20#64 = s - 72 + 4 := by subst h; bv_decide

set_option maxHeartbeats 8000000 in
/-- `0x409980`: the first `n` bytes of `bs` are the body. -/
theorem f_s320 {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} {f : Regs}
    (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hcfg : Cfg f) (hrip : f .RIP = 0x409980#64) (hF : FR P (f .GPR))
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (hne : (parseDir (P.fs.drop (i + 1))).conv ≠ 101)
    {a : Addr} {dq : DFrac} {p : Perm} {bs : List Byte} {Q : IP} {n : Nat}
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 n) (h9 : (f .GPR)[9]! = a) (hn : n ≤ bs.length)
    (hbn : max ((parseDir (P.fs.drop (i + 1))).widthA (P.args.drop k)).toNat n ≤ b) (hp : p.r = true) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fSt P i k out c' os' a dq p bs Q -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  generalize hG : f .GPR = G1 at *
  have haddr := s_haddr _ _ hF.s
  have haddr2 := ch_haddr2 _ _ hF.s
  iintro #Ht #Hc #HR HB ⟨⟨⟨%l, %z, Hl, Hz, Hwd⟩, Hpv, Hj, H88, H80, H48, H40⟩, Hs, Hos, HK, Hva, Hb, HQ, Hw⟩
  rw [ptsN_eq_bytes 4 (P.sp - 72 + 4)]
  xstep Hc with Hz writes (bytesOf 4 0#32)
  all_goals try rw [haddr]
  all_goals try pfmside4
  ihave Hz := ptsN_of_bytes $$ Hz
  xstep Hc
  ihave ⟨Hs, Hs2⟩ := (slots_split (b := P.sp - 96) 150 1 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := P.sp - 104) 149 1 (by bv_omega)).1 $$ Hs
  ihave H96 := slots1_word _ $$ Hs2
  ihave ⟨%w1, H104⟩ := slots1_word _ $$ Hs1
  rw [ptsN_eq_bytes 8 (P.sp - 104) w1]
  xstep Hc with H104 writes (bytesOf 8 (BitVec.ofNat 64 n))
  all_goals try rw [haddr2]
  all_goals try (rw [h0]; mside)
  all_goals try mside
  ihave H104 := ptsN_of_bytes $$ H104
  xstep Hc
  have hbl : ((bs ++ [0]).take n).length = n := by simp; omega
  have hmn : min n (bs ++ [0]).length = n := by simp; omega
  ihave ⟨Hb, Hr⟩ := (bytesQ_split (bs ++ [0]) n a).1 $$ Hb
  iapply (f_fcall hP hD hos hIH hcfg hrip (by pfxreg; exact hF.o) (by pfxreg; exact haddr2)
    (by pfxreg; exact hF.z) (by pfxreg; exact hF.a) (by pfxreg; exact hF.r14) (by pfxreg; exact hF.r15)
    (by pfxreg; exact h13) hne (body := (bs ++ [0]).take n) (dqb := dq) (pb := p)
    (Q := iprop(word8 (P.sp - 80) ∗ bytesQ (a + BitVec.ofNat 64 n) dq p ((bs ++ [0]).drop n) ∗ Q ∗
      (bytesQ a dq p (bs ++ [0]) -∗ Q -∗ fKeep P)))
    hp (by rw [hbl]; exact hbn))
    $$ Ht Hc HR HB [Hl Hz Hwd] Hpv Hj H88 H48 H40 Hs [H104] H96 Hos HK Hva [Hb] [H80 Hr HQ Hw]
  · iexists l, 0#32; isplitl [Hl]; · iexact Hl
    isplitl [Hz]; · iexact Hz
    iexact Hwd
  · rw [hbl]; iexact H104
  · have h9' : (f .GPR)[9]! = a := by pfxreg; exact h9
    rw [h9']; iexact Hb
  · rw [hmn]; iframe H80 Hr HQ Hw
  iintro Hb ⟨H80, Hr, HQ, Hw⟩
  isplitl [H80]; · iexact H80
  have h9' : (f .GPR)[9]! = a := by pfxreg; exact h9
  rw [h9']
  iapply Hw $$ [Hb Hr] HQ
  iapply (bytesQ_split (bs ++ [0]) n a).2
  rw [hmn]; iframe Hb Hr

omit G in
theorem usub_ofNat {j q : Nat} (hj : j < 2 ^ 64) (hq : q < 2 ^ 64) :
    (BitVec.ofBool ((BitVec.ofNat 64 j).usubOverflow (BitVec.ofNat 64 q)) = 1#1) ↔ j < q := by
  by_cases h : j < q
  · simp [BitVec.usubOverflow, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hq, h]
  · simp [BitVec.usubOverflow, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hq, h]

set_option maxHeartbeats 8000000 in
/-- The bounded scan at `0x40997b`: RAX = `j`, RDX = `q`. -/
theorem f_sbl {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hne : (parseDir (P.fs.drop (i + 1))).conv ≠ 101)
    {a : Addr} {dq : DFrac} {p : Perm} {bs : List Byte} {Q : IP} {q : Nat} (hq : q < 2 ^ 63)
    (h0s : (0 : Byte) ∉ bs) (hbb : max ((parseDir (P.fs.drop (i + 1))).widthA (P.args.drop k)).toNat bs.length ≤ b)
    (hp : p.r = true) :
    ∀ (d j : Nat) (f : Regs), q - j = d → j ≤ q → j ≤ bs.length → Cfg f → f .RIP = 0x40997b#64 →
    FR P (f .GPR) → (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i) →
    (f .GPR)[0]! = BitVec.ofNat 64 j → (f .GPR)[2]! = BitVec.ofNat 64 q → (f .GPR)[9]! = a →
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fSt P i k out c' os' a dq p bs Q -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  intro d
  induction d with
  | zero =>
    intro j f hd hjq hjl hcfg hrip hF h13 h0 h2 h9
    have hj : j = q := by omega
    subst hj
    generalize hG : f .GPR = G1 at *
    iintro #Ht #Hc #HR HB H
    xstep Hc
    xstep Hc
    rw [h0, h2, if_neg (by rw [usub_ofNat (by omega) (by omega)]; omega)] at hrip
    iapply (f_s320 (a := a) (dq := dq) (p := p) (bs := bs) (Q := Q) hP hD hos hIH hcfg hrip (by rw [hgpr]; exact hF) (by rw [hgpr]; exact h13) hne
      (by rw [hgpr]; exact h0) (by rw [hgpr]; exact h9) hjl (by omega) hp) $$ Ht Hc HR HB H
  | succ d ih =>
    intro j f hd hjq hjl hcfg hrip hF h13 h0 h2 h9
    generalize hG : f .GPR = G1 at *
    iintro #Ht #Hc #HR HB H
    xstep Hc
    xstep Hc
    rw [h0, h2, if_pos (by rw [usub_ofNat (by omega) (by omega)]; omega)] at hrip
    icases H with ⟨Hfr, Hs, Hos, HK, Hva, Hb, HQ, Hw⟩
    xstep Hc with Hb (v := (bs ++ [0]).getD j 0)
    all_goals try rw [h9, h0]
    all_goals try (simpa using (huser j (by simp; omega)).canonical)
    all_goals try (simpa using hdat.load1 (i := j) (by simp; omega))
    all_goals try (simpa using hdat.readable hfit hp (n := 1) (off := j) (by simp; omega))
    xstep Hc
    have hz := cstr_getD_eq_zero h0s (j := j) hjl
    by_cases hl : j = bs.length
    · rw [hz.2 hl, if_pos (by decide)] at hrip
      iapply (f_s320 (a := a) (dq := dq) (p := p) (bs := bs) (Q := Q) hP hD hos hIH hcfg hrip (by rw [hgpr]; exact hF) (by rw [hgpr]; exact h13) hne
        (by rw [hgpr]; try exact h0) (by rw [hgpr]; try exact h9) hjl (by omega) hp) $$ Ht Hc HR HB
      isplitl [Hfr]; · iexact Hfr
      isplitl [Hs]; · iexact Hs
      isplitl [Hos]; · iexact Hos
      isplitl [HK]; · iexact HK
      isplitl [Hva]; · iexact Hva
      isplitl [Hb]; · iexact Hb
      isplitl [HQ]; · iexact HQ
      iexact Hw
    rw [if_neg (by rw [beq_eq_false_iff_ne.2 (mt hz.1 hl)]; decide)] at hrip
    xstep Hc
    iapply (ih (j + 1) f (by omega) (by omega) (by omega) hcfg hrip (by rw [hgpr]; exact hF.set 0 _ (by decide))
      (by pfxreg; exact h13) (by pfxreg; rw [h0, BitVec.ofNat_add]) (by pfxreg; exact h2)
      (by pfxreg; exact h9)) $$ Ht Hc HR HB
    isplitl [Hfr]; · iexact Hfr
    isplitl [Hs]; · iexact Hs
    isplitl [Hos]; · iexact Hos
    isplitl [HK]; · iexact HK
    isplitl [Hva]; · iexact Hva
    isplitl [Hb]; · iexact Hb
    isplitl [HQ]; · iexact HQ
    iexact Hw

end SafeJIT.X86.Sep
