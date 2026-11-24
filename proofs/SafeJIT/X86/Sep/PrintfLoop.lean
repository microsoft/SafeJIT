/-
`__fmt`: the loop head, literal runs and the call to `out`.
-/
import SafeJIT.X86.Sep.PrintfBase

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

set_option maxHeartbeats 4000000 in
/-- `0x409534`: emit the `n` bytes at `fmt + i` with `out` and go back to the loop head. -/
theorem f_out {P : FP} (hP : FOk P) {i n k' js' : Nat} {out : List Byte} {c' : VaCur} {os' : OS} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = 0x409534#64) (hF : FR P (f .GPR))
    (h7 : (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 n)
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (i + n))
    (hin : i + n ≤ P.fs.length) (hm : out.length + n ≤ P.m) (hos : SameFds P.os os')
    (hI : FInv P (i + n) k' js' (out ++ (P.fs.drop i).take n) c') (hL : fLoopAt P (i + n)) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      slots (P.sp - 88) 7 -∗ fRes P out c' os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB Hfr ⟨Hs, Hos, Hk, Hva, HK⟩
  xstep Hc
  xstep Hc
  ihave ⟨Hs, Hs2⟩ := (slots_split (b := P.sp - 96) 150 1 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := P.sp - 208) 136 14 (by bv_omega)).1 $$ Hs
  ihave ⟨%w, Hra⟩ := slots1_word _ $$ Hs2
  rw [ptsN_eq_bytes 8 (P.sp - 96) w]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40953f#64 := ⟨_, rfl⟩
  xstep Hc with Hra writes (bytesOf 8 ra1)
  all_goals try rw [hF.s, show P.sp - 88 - 8 = P.sp - 96 by bv_omega]
  all_goals try (subst hra1; mside)
  have q4 : (f .GPR)[4]! = P.sp - 96 := by pfxreg; rw [hF.s]; bv_omega
  have q7 : (f .GPR)[7]! = P.o := by pfxreg; exact hF.o
  have q6 : (f .GPR)[6]! = P.fmt + BitVec.ofNat 64 i := by pfxreg; exact h7
  have q2 : (f .GPR)[2]! = BitVec.ofNat 64 n := by pfxreg; exact h2
  have qS : ∀ j ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[j]! = G1[j]! := by
    intro j hj; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> pfxreg
  have hsl := fs_seg_len hin
  have M := out_spec (E := P.E) (Φ := P.Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (os := os')
    (acc := P.acc ++ out) (dq := P.dqf) (p := P.pf) (bs := (P.fs.drop i).take n) (r := P.r - out.length)
    hcfg hrip rfl (by rw [hsl, q2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hP.fsl; omega)]) hP.pf (by have := hP.mr; omega)
  rw [q4, q7, q6, show P.sp - 96 - 112 = P.sp - 208 by bv_omega] at M
  ihave ⟨HB1, HB2⟩ := (bytesQ_split (P.fs ++ [0]) i P.fmt).1 $$ HB
  ihave ⟨HB2, HB3⟩ := (bytesQ_split ((P.fs ++ [0]).drop i) n _).1 $$ HB2
  rw [fs_seg hin]
  simp only [List.length_append, List.length_singleton, Nat.min_eq_left (show i ≤ P.fs.length + 1 by omega)]
  ihave Hra : bytesQ (P.sp - 96) (.own 1) rwPerm (qword ra1) $$ [Hra]
  · rw [← bytesOf_qword]; iexact Hra
  iapply M $$ Ht Hs1 Hos Hk HB2 Hra
  iintro %f' %hx ⟨%os2, %hs, Hs1, Hos, Hk, HB2⟩ Hra
  obtain ⟨hcfg', hrip', h4', hcs'⟩ := hx
  have hF' : FR P (f' .GPR) := FR.ret hF (by rw [h4']; bv_omega) (fun j hj => by
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
    rw [hcs' j (by simp [calleeSaved]; omega), qS j (by simp; omega)])
  have h13' : (f' .GPR)[13]! = P.fmt + BitVec.ofNat 64 (i + n) := by
    rw [hcs' 13 (by simp [calleeSaved]), qS 13 (by simp), h13]
  ihave HB2 := (bytesQ_split ((P.fs ++ [0]).drop i) n _).2 $$ [HB2 HB3]
  · rw [fs_seg hin]; iframe HB2; iexact HB3
  ihave HB := (bytesQ_split (P.fs ++ [0]) i P.fmt).2 $$ [HB1 HB2]
  · simp only [List.length_append, List.length_singleton, Nat.min_eq_left (show i ≤ P.fs.length + 1 by omega)]
    iframe HB1; iexact HB2
  ihave Hra : slots (P.sp - 96) 1 $$ [Hra]
  · iapply slots_of_ptsN (w := ra1); rw [ptsN_eq_bytes, bytesOf_qword]; iexact Hra
  ihave Hs := slots_cat 136 14 (by bv_omega) $$ Hs Hs1
  ihave Hs := slots_cat 150 1 (by bv_omega) $$ Hs Hra
  iapply (hL k' js' (out ++ (P.fs.drop i).take n) c' os2 f' hI (hos.trans hs) hcfg' (by rw [hrip', hra1]) hF' h13')
    $$ Ht Hc HR HB Hfr
  simp only [fRes, List.append_assoc, List.length_append, hsl,
    show P.r - out.length - n = P.r - (out.length + n) by omega]
  iframe

omit G in
theorem ofNat_addr (a : Addr) (i n : Nat) : a + BitVec.ofNat 64 i + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (i + n) := by
  apply BitVec.eq_of_toNat_eq; simp; omega

omit G in
theorem ofNat_addr1 (a : Addr) (i n : Nat) :
    a + BitVec.ofNat 64 i + (BitVec.ofNat 64 n + 1#64) = a + BitVec.ofNat 64 (i + (n + 1)) := by
  apply BitVec.eq_of_toNat_eq; simp; omega

omit G in
theorem sw8 (b : Byte) : (b.setWidth 64).setWidth 8 = b := by bv_decide

omit G in
theorem getD_app_lt {fs : List Byte} {j : Nat} (h : j < fs.length) : (fs ++ [0]).getD j 0 = fs.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

omit G in
/-- Skipping `n` literal bytes. -/
theorem FInv.lit {P : FP} {i k js n : Nat} {out : List Byte} {c : VaCur} (h : FInv P i k js out c)
    (hn : i + n ≤ P.fs.length) (hc : ∀ j, j < n → (P.fs ++ [0]).getD (i + j) 0 ≠ 37) :
    FInv P (i + n) k js (out ++ (P.fs.drop i).take n) c ∧ out.length + n ≤ P.m := by
  obtain ⟨hi, hk, hj, hv, ⟨mr, hf, hm⟩, he⟩ := h
  have hc' : ∀ j, j < n → (P.fs.drop i).getD j 0 ≠ 37 := by
    intro j hj
    have := hc j hj
    rw [getD_app_lt (by omega)] at this
    simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using this
  obtain ⟨h1, h2⟩ := FmtS.skip n _ mr (by simp; omega) hc' hf
  have hd : (P.fs.drop i).drop n = P.fs.drop (i + n) := by rw [List.drop_drop] <;> (congr 1; omega)
  refine ⟨⟨by omega, hk, hj, hd ▸ VaF.skip n _ hc' hv, ⟨mr - n, hd ▸ h2, by simp; omega⟩, ?_⟩, by omega⟩
  rcases he with h | h | h
  · exact .inl (List.mem_append_left _ h)
  · exact .inr (.inl (hd ▸ EObA.skip n _ hc' h))
  · exact .inr (.inr h)

set_option maxHeartbeats 4000000 in
/-- `0x409530`: the end of a literal run of `n` bytes. -/
theorem f_end {P : FP} (hP : FOk P) {i n k js : Nat} {out : List Byte} {c : VaCur} {os' : OS} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = 0x409530#64) (hF : FR P (f .GPR))
    (h7 : (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 n) (hn0 : 0 < n)
    (hin : i + n ≤ P.fs.length) (hc : ∀ j, j < n → (P.fs ++ [0]).getD (i + j) 0 ≠ 37)
    (hos : SameFds P.os os') (hI : FInv P i k js out c) (hIH : fIH P i) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      slots (P.sp - 88) 7 -∗ fRes P out c os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB Hfr HRs
  xstep Hc
  have hl := FInv.lit hI hin hc
  have hfs := hP.fsl
  iapply (f_out hP hcfg hrip (by rw [hgpr]; exact hF.set 13 _ (by decide)) (by pfxreg; exact h7) (by pfxreg; exact h2)
    (by pfxreg; rw [h7, h2, ofNat_addr]) hin hl.2 hos hl.1 (hIH _ (by omega))) $$ Ht Hc HR HB Hfr HRs

set_option maxHeartbeats 4000000 in
/-- The literal scan loop at `0x409520`: bytes `i ..= i + j` are literal. -/
theorem f_scan {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c : VaCur} {os' : OS}
    (hos : SameFds P.os os') (hI : FInv P i k js out c) (hIH : fIH P i) :
    ∀ (d j : Nat) (f : Regs), P.fs.length - (i + j) = d → Cfg f → f .RIP = 0x409520#64 → FR P (f .GPR) →
    (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i → (f .GPR)[2]! = BitVec.ofNat 64 j →
    i + j < P.fs.length → (∀ t, t ≤ j → (P.fs ++ [0]).getD (i + t) 0 ≠ 37) →
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      slots (P.sp - 88) 7 -∗ fRes P out c os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  intro d
  induction d with
  | zero => intro j f hd; omega
  | succ d ih =>
  intro j f hd hcfg hrip hF h7 h2 hin hc
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB Hfr HRs
  xstep Hc
  xstep Hc with HB (v := (P.fs ++ [0]).getD (i + (j + 1)) 0)
  all_goals try rw [h7, h2, ofNat_addr1]
  all_goals try (simpa using (huser (i + (j + 1)) (by simp; omega)).canonical)
  all_goals try (simpa using hdat.load1 (i := i + (j + 1)) (by simp; omega))
  all_goals try (simpa using hdat.readable hfit hP.pf (n := 1) (off := i + (j + 1)) (by simp; omega))
  xstep Hc
  xstep Hc
  have hz := cstr_getD_eq_zero hP.h0 (j := i + (j + 1)) (by omega)
  have hF' : FR P (f .GPR) := by rw [hgpr]; exact (hF.set 2 _ (by decide)).set 0 _ (by decide)
  have h7' : (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i := by pfxreg; exact h7
  have h2' : (f .GPR)[2]! = BitVec.ofNat 64 (j + 1) := by pfxreg; rw [h2]; apply BitVec.eq_of_toNat_eq; simp
  by_cases hl : i + (j + 1) = P.fs.length
  · rw [hz.2 hl, if_pos (by decide)] at hrip
    iapply (f_end hP hcfg hrip hF' h7' h2' (by omega) (by omega) (fun t ht => hc t (by omega)) hos hI hIH)
      $$ Ht Hc HR HB Hfr HRs
  rw [if_neg (by rw [beq_eq_false_iff_ne.2 (mt hz.1 hl)]; decide)] at hrip
  have h0' : (f .GPR)[0]! = BitVec.setWidth 64 ((P.fs ++ [0]).getD (i + (j + 1)) 0) := by pfxreg
  generalize hG2 : f .GPR = G2 at *
  xstep Hc
  xstep Hc
  simp only [show G2[Functions.RAX]! = G2[0]! from rfl, h0', sw8] at hrip
  rw [← hgpr] at hF' h7' h2'
  by_cases h37 : (P.fs ++ [0]).getD (i + (j + 1)) 0 = 37
  · rw [h37, if_neg (by decide)] at hrip
    iapply (f_end hP hcfg hrip hF' h7' h2' (by omega) (by omega) (fun t ht => hc t (by omega)) hos hI hIH)
      $$ Ht Hc HR HB Hfr HRs
  rw [if_pos (by revert h37; bv_decide)] at hrip
  have hc' : ∀ t, t ≤ j + 1 → (P.fs ++ [0]).getD (i + t) 0 ≠ 37 := by
    intro t ht
    rcases Nat.lt_or_eq_of_le ht with ht | rfl
    · exact hc t (by omega)
    · exact h37
  iapply (ih (j + 1) f (by omega) hcfg hrip hF' h7' h2' (by omega) hc')
    $$ Ht Hc HR HB Hfr HRs

/-- The directive entry `0x409560` at format position `i`, where `fs[i] = '%'`. -/
def fDirAt (P : FP) (i : Nat) : Prop :=
  ∀ (k js : Nat) (out : List Byte) (c : VaCur) (os' : OS) (f : Regs), FInv P i k js out c → SameFds P.os os' →
    Cfg f → f .RIP = 0x409560#64 → FR P (f .GPR) → (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i →
    i < P.fs.length → (P.fs ++ [0]).getD i 0 = 37 →
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      slots (P.sp - 88) 7 -∗ fRes P out c os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }}

set_option maxHeartbeats 4000000 in
/-- `0x409500`: a directive or a literal run at format position `i < |fs|`. -/
theorem f_body {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c : VaCur} {os' : OS} {f : Regs}
    (hos : SameFds P.os os') (hI : FInv P i k js out c) (hIH : fIH P i) (hD : fDirAt P i)
    (hcfg : Cfg f) (hrip : f .RIP = 0x409500#64) (hF : FR P (f .GPR))
    (h7 : (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i)
    (h0 : (f .GPR)[0]! = BitVec.setWidth 64 ((P.fs ++ [0]).getD i 0)) (hi : i < P.fs.length) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      slots (P.sp - 88) 7 -∗ fRes P out c os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB Hfr HRs
  xstep Hc
  xstep Hc
  simp only [show G1[Functions.RAX]! = G1[0]! from rfl, h0, sw8] at hrip
  by_cases h37 : (P.fs ++ [0]).getD i 0 = 37
  · rw [h37, if_pos (by decide)] at hrip
    iapply (hD k js out c os' f hI hos hcfg hrip (by rw [hgpr]; exact hF) (by rw [hgpr]; exact h7) hi h37)
      $$ Ht Hc HR HB Hfr HRs
  rw [if_neg (by revert h37; bv_decide)] at hrip
  clear hzmm
  xstep Hc with HB (v := (P.fs ++ [0]).getD i 0)
  all_goals try rw [hgpr, h7]
  all_goals try rw [h7]
  all_goals try (simpa using (huser i (by simp; omega)).canonical)
  all_goals try (simpa using hdat.load1 (i := i) (by simp; omega))
  all_goals try (simpa using hdat.readable hfit hP.pf (n := 1) (off := i) (by simp; omega))
  xstep Hc
  xstep Hc
  have hz := cstr_getD_eq_zero hP.h0 (j := i) (by omega)
  rw [if_neg (by rw [beq_eq_false_iff_ne.2 (mt hz.1 (by omega))]; decide)] at hrip
  xstep Hc
  xstep Hc
  simp (disch := decide) only [Functions.RAX, vector_set!_getElem!_self, sw8] at hrip
  rw [if_neg (by revert h37; bv_decide)] at hrip
  xstep Hc
  xstep Hc
  have hF' : FR P (f .GPR) := by rw [hgpr]; exact (hF.set 0 _ (by decide)).set 2 _ (by decide)
  iapply (f_scan hP hos hI hIH _ 0 f rfl hcfg hrip hF' (by pfxreg; exact h7) (by pfxreg) (by omega)
    (fun t ht => by rw [show t = 0 by omega]; exact h37)) $$ Ht Hc HR HB Hfr HRs

set_option maxHeartbeats 4000000 in
/-- The loop head `0x40953f`: the end of the format string returns, everything else goes to `f_body`. -/
theorem f_head {P : FP} (hP : FOk P) {i : Nat} (hIH : fIH P i) (hD : fDirAt P i) : fLoopAt P i := by
  intro k js out c os' f hI hos hcfg hrip hF h13
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB Hfr HRs
  have hi : i ≤ P.fs.length := hI.1
  xstep Hc with HB (v := (P.fs ++ [0]).getD i 0)
  all_goals try rw [h13]
  all_goals try (simpa using (huser i (by simp; omega)).canonical)
  all_goals try (simpa using hdat.load1 (i := i) (by simp; omega))
  all_goals try (simpa using hdat.readable hfit hP.pf (n := 1) (off := i) (by simp; omega))
  xstep Hc
  xstep Hc
  xstep Hc
  have hz := cstr_getD_eq_zero hP.h0 (j := i) (by omega)
  by_cases hl' : i < P.fs.length
  · have hl : i ≠ P.fs.length := by omega
    rw [if_pos (by rw [beq_eq_false_iff_ne.2 (mt hz.1 hl)]; decide)] at hrip
    have hF' : FR P (f .GPR) := by rw [hgpr]; exact (hF.set 0 _ (by decide)).set 7 _ (by decide)
    iapply (f_body hP hos hI hIH hD hcfg hrip hF' (by pfxreg; exact h13) (by pfxreg) (by omega))
      $$ Ht Hc HR HB Hfr HRs
  have hl : i = P.fs.length := by omega
  rw [hz.2 hl, if_neg (by decide)] at hrip
  subst hl
  icases HRs with ⟨Hs, Hos, Hk, Hva, ⟨⟨H8, H16, H24, H32⟩, Hstr, Hbn, Hd, Hra, K⟩⟩
  xstep Hc
  rw [ptsN_eq_bytes 8 (P.sp - 32) _, ptsN_eq_bytes 8 (P.sp - 24) _, ptsN_eq_bytes 8 (P.sp - 16) _,
    ptsN_eq_bytes 8 (P.sp - 8) _]
  xstep Hc with H32 (v := P.Gr[3]!)
  all_goals try (rw [hF.s, show (P.sp - 88 + 56#64 : BitVec 64) = P.sp - 32 by bv_omega])
  all_goals try mside
  xstep Hc with H24 (v := P.Gr[5]!)
  all_goals try (rw [hF.s, show (P.sp - 88 + 56#64 + 8 : BitVec 64) = P.sp - 24 by bv_omega])
  all_goals try mside
  xstep Hc with H16 (v := P.Gr[12]!)
  all_goals try (rw [hF.s, show (P.sp - 88 + 56#64 + 8 + 8 : BitVec 64) = P.sp - 16 by bv_omega])
  all_goals try mside
  xstep Hc with H8 (v := P.Gr[13]!)
  all_goals try (rw [hF.s, show (P.sp - 88 + 56#64 + 8 + 8 + 8 : BitVec 64) = P.sp - 8 by bv_omega])
  all_goals try mside
  xstep Hc with Hra (v := P.ra)
  all_goals try (rw [hF.s, show (P.sp - 88 + 56#64 + 8 + 8 + 8 + 8 : BitVec 64) = P.sp by bv_omega])
  all_goals try exact hdat.load8 hfit
  all_goals try (simpa using hdat.readable hfit hP.pr' (n := 8) (off := 0) (by simp [qword]))
  have hx : XRet P.Gr P.sp P.ra f := by
    refine ⟨hcfg, hrip, ?_, fun j hj => ?_⟩
    · pfxreg; rw [hF.s]; bv_omega
    · rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      · exact hF.r14
      · exact hF.r15
  ihave H32 := ptsN_of_bytes $$ H32
  ihave H24 := ptsN_of_bytes $$ H24
  ihave H16 := ptsN_of_bytes $$ H16
  ihave H8 := ptsN_of_bytes $$ H8
  ihave H32 := slots_of_ptsN $$ H32
  ihave H24 := slots_of_ptsN $$ H24
  ihave H16 := slots_of_ptsN $$ H16
  ihave H8 := slots_of_ptsN $$ H8
  ihave Hs := slots_cat 151 7 (by bv_omega) $$ Hs Hfr
  ihave Hs := slots_cat 158 1 (by bv_omega) $$ Hs H32
  ihave Hs := slots_cat 159 1 (by bv_omega) $$ Hs H24
  ihave Hs := slots_cat 160 1 (by bv_omega) $$ Hs H16
  ihave Hs := slots_cat 161 1 (by bv_omega) $$ Hs H8
  obtain ⟨-, -, -, -, ⟨mr, -, hm⟩, he⟩ := hI
  iapply K $$ %f %hx [Hs Hos Hk HB Hva Hstr Hbn Hd] Hra
  iexists os', out, c
  isplitr
  · ipureintro
    refine ⟨hos, by omega, fun h => ?_⟩
    rcases he with h' | h' | h'
    · exact h'
    · simp at h'; exact absurd h' EObA.not_nil
    · exact absurd h h'
  iframe
