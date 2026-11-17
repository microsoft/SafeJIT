/-
`fmt_e`: the output phase, from the exponent tail back to the epilogue.
-/
import SafeJITX86.Sep.FmtEPad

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
variable [SafeJIT.Holds SafeJIT.X86.Sep.bn_set_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.bn_shl_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.bn_mulpow_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.bn_divsmall_spec.Stmt]

theorem e_any_split (a : Addr) (m n : Nat) :
    anyBytes a (m + n) ⊣⊢ anyBytes a m ∗ anyBytes (a + BitVec.ofNat 64 m) n := by
  constructor
  · iintro H
    ihave ⟨%bs, %hbs, H⟩ := fd_anyBytes_open _ _ $$ H
    ihave ⟨H1, H2⟩ := (bytesQ_split bs m a).1 $$ H
    rw [show min m bs.length = m by omega]
    isplitl [H1]
    · iapply (anyBytes_of (ws := bs.take m) (n := m) (by simp; omega)); iexact H1
    · iapply (anyBytes_of (ws := bs.drop m) (n := n) (by simp; omega)); iexact H2
  · iintro ⟨H1, H2⟩
    ihave ⟨%b1, %hb1, H1⟩ := fd_anyBytes_open _ _ $$ H1
    ihave ⟨%b2, %hb2, H2⟩ := fd_anyBytes_open _ _ $$ H2
    iapply (anyBytes_of (ws := b1 ++ b2) (by simp; omega))
    iapply (bytesQ_append b1 b2 a).2
    isplitl [H1]; · iexact H1
    rw [hb1]; iexact H2

/-- The facts about the bytes `w` at `S + 48`: the first digit at `7`, the exponent tail (`nt` bytes)
at `8`, starting with `e` if `W`. -/
structure EW (P : EP) (nt : Nat) (w : List Byte) : Prop where
  len : w.length = 16
  nt1 : 1 ≤ nt
  nt8 : nt ≤ 8
  e : P.W → w.getD 8 0 = 101#8

/-- `fmt_e`'s frame in its output phase. -/
abbrev eOR (P : EP) (Pn neg nt : Nat) (w : List Byte) : IP :=
  iprop(slots (P.S - 280) 35 ∗ eRest P ∗ word8 (P.S + 8) ∗ word8 (P.S + 16) ∗
    ptsN (P.S + 28) (.own 1) rwPerm 4 (BitVec.ofNat 32 Pn) ∗ ptsN (P.S + 32) (.own 1) rwPerm 8 (BitVec.ofNat 64 neg) ∗
    ptsN (P.S + 40) (.own 1) rwPerm 8 (BitVec.ofNat 64 nt) ∗ bytesAt (P.S + 48) rwPerm w ∗
    anyBytes (P.S + 64) 32 ∗ anyBytes eDig 780)

/-- `0x40ea7d`: reaching the epilogue. -/
theorem e_fin {P : EP} {Pn neg nt : Nat} {w : List Byte} (hw : w.length = 16) {f : Regs} {os : OS}
    {acc : List Byte} {r B : Nat} {zero : BitVec 32} (hcfg : Cfg f) (hrip : f .RIP = 0x40ea7d#64)
    (h4 : (f .GPR)[4]! = P.S) :
    ⊢ eOR P Pn neg nt w -∗ osIs os -∗ sinkAt os P.o acc r -∗ specAt P.spc P.left zero P.width -∗
      eEnd P B False os acc r -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  iintro ⟨Hs, HR, H8, H16, H28, H32, H40, H48, H64, HD⟩ Hos Hk HS K
  ihave H48 := anyBytes_of hw $$ H48
  ihave H48 := (e_any_split (P.S + 48) 16 32).2 $$ [H48 H64]
  · isplitl [H48]; · iexact H48
    rw [show P.S + 48 + BitVec.ofNat 64 16 = P.S + 64 by bvo]; iexact H64
  iapply K $$ %f %os %([] : List Byte) %zero [] Hs HR H8 H16 [H28] [H32] [H40] H48 Hos [Hk] HS HD
  · ipureintro; exact ⟨hcfg, hrip, h4, SameFds.refl _, by simp, fun h => h.elim⟩
  · iexists _; iexact H28
  · iexists _; iexact H32
  · iexists _; iexact H40
  · simp only [List.append_nil, List.length_nil, Nat.sub_zero]; iexact Hk

set_option maxHeartbeats 4000000 in
/-- `movaps %xmm0, 0x40(%rsp); movaps %xmm0, 0x50(%rsp)`: fill `fmt_e`'s pad buffer. -/
theorem e_fill {P : EP} (hP : EOk P) {V : BitVec 128} {c : Byte}
    (hV : bytesOf 16 V = List.replicate 16 c) {pc : Addr}
    (hpc : pc = 0x40ecfa#64 ∨ pc = 0x40eca0#64 ∨ pc = 0x40ed6c#64 ∨ pc = 0x40edcd#64)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = pc) (h4 : (f .GPR)[4]! = P.S)
    (hx : ((f .ZMM)[0]!).extractLsb' 0 128 = V) :
    ⊢ codeAt 0x40e730#64 feCode -∗ anyBytes (P.S + 64) 32 -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = pc + 10 ∧ f' .GPR = f .GPR⌝ -∗
        bytesAt (P.S + 64) rwPerm (List.replicate 32 c) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; P.E {{ P.Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  iintro #Hc Hs K
  have hal := hP.al
  ihave ⟨H1, H2⟩ := (e_any_split (P.S + 64) 16 16).1 $$ Hs
  ihave ⟨%b1, %hb1, H1⟩ := fd_anyBytes_open _ _ $$ H1
  ihave ⟨%b2, %hb2, H2⟩ := fd_anyBytes_open _ _ $$ H2
  generalize hZ : f .ZMM = Z at *
  generalize hG : f .GPR = G0 at *
  rcases hpc with rfl | rfl | rfl | rfl
  all_goals
    xstep Hc with H1 writes (bytesOf 16 V)
    all_goals try rw [hx]
    all_goals try rw [h4]
    · apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat] at hal ⊢; omega
    · simpa using (huser 0 (by simp [hb1])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb1])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb1])
    · simpa [hb1] using writes_store (μ := μ) (a := P.S + 64) (n := 16) V
    · exact hdat.store hb1 (by decide) V
    · simp [hb1]
    xstep Hc with H2 writes (bytesOf 16 V)
    all_goals try rw [hx]
    all_goals try rw [h4, show P.S + 80#64 = P.S + 64 + BitVec.ofNat 64 16 by bvo]
    · apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat] at hal ⊢; omega
    · simpa using (huser 0 (by simp [hb2])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb2])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb2])
    · simpa [hb2] using writes_store (μ := μ) (a := P.S + 64 + BitVec.ofNat 64 16) (n := 16) V
    · exact hdat.store hb2 (by decide) V
    · simp [hb2]
    rw [hV]
    ihave Hb := (bytesAt_rep_add (P.S + 64) c 16 16).2 $$ [H1 H2]
    · isplitl [H1]; · iexact H1
      iexact H2
    iapply K $$ %f %⟨hcfg, by rw [hrip]; rfl, by rw [hgpr]⟩ Hb

set_option maxHeartbeats 4000000 in
/-- `0x40ed5f`: the trailing spaces (`fl` of them). -/
theorem e_rpad {P : EP} (hP : EOk P) {Pn neg nt fl : Nat} {w : List Byte} (hw : w.length = 16) {f : Regs}
    {os : OS} {acc : List Byte} {r B : Nat} {zero : BitVec 32} (hcfg : Cfg f) (hrip : f .RIP = 0x40ed5f#64)
    (h4 : (f .GPR)[4]! = P.S) (h15 : (f .GPR)[15]! = P.o) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 fl)
    (hB : fl ≤ B) (hBr : B ≤ r) (hr : r < 2 ^ 64) :
    ⊢ codeAt 0x40e730#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ eOR P Pn neg nt w -∗ osIs os -∗
      sinkAt os P.o acc r -∗ specAt P.spc P.left zero P.width -∗ eEnd P B False os acc r -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  iintro #Hc #Ht #Hro ⟨Hs, HR, H8, H16, H28, H32, H40, H48, H64, HD⟩ Hos Hk HS K
  ihave #⟨Hs1, -⟩ := Hro
  generalize hZ0 : f .ZMM = Z0 at *
  generalize hG : f .GPR = G0 at *
  xstep Hc with Hs1 (v := leBytes 16 fun j => (List.replicate 16 (32 : Byte)).getD j 0)
  all_goals try (simpa using hdat.load hfit (n := 16) (off := 0) (by simp))
  all_goals try (simpa using hdat.readable hfit hP.pm (n := 16) (off := 0) (by simp))
  rw [spc16_le] at hzmm
  xstep Hc
  have hx : ((f .ZMM)[0]!).extractLsb' 0 128 = spc16 := by rw [hzmm]; exact xmm0_lo _ (by decide) _
  clear hzmm
  iapply (e_fill hP spc16_bytes (pc := 0x40ed6c#64) (.inr (.inr (.inl rfl))) hcfg hrip (by xreg; exact h4) hx)
    $$ Hc H64
  iintro %f2 %⟨hcfg2, hrip2, hgpr2⟩ Hbuf
  rw [hgpr] at hgpr2
  simp only [BitVec.reduceAdd] at hrip2
  clear hx
  xstep Hc
  xstep Hc
  rw [h5] at hrip
  have hfl : fl < 2 ^ 64 := by omega
  by_cases h0 : fl = 0
  · subst h0
    rw [if_pos (by decide)] at hrip
    ihave Hbuf := anyBytes_of (n := 32) (by simp) $$ Hbuf
    iapply (e_fin (Pn := Pn) (neg := neg) (nt := nt) hw hcfg hrip (by xreg; exact h4)) $$ [Hs HR H8 H16 H28 H32 H40 H48 Hbuf HD] Hos Hk HS K
    · unfold eOR; iframe
  · rw [if_neg (by rw [show (BitVec.ofNat 64 fl == 0) = false by simp; bv_omega]; decide)] at hrip
    xstep Hc
    iapply (epadB_all (P := P) (G0 := f2 .GPR) (c := 32) (.inr rfl) (fl / 32 + 1) fl (by omega) (by omega) hfl
      os acc r f2 (by omega) hcfg hrip (by xreg; exact h4) (by xreg; exact h15) (by xreg; rw [h4]; rfl)
      (by xreg; exact h5) (fun _ _ => rfl)) $$ Hc Ht Hs H8 H16 Hbuf Hos Hk
    iintro %f' %os' %⟨hc', hr', h4', -, -, -, hs'⟩ Hs H8 H16 Hbuf Hos Hk
    have hE' := eEnd_step (P := P) (acc1 := acc) (r1 := r) (d := List.replicate fl 32) (B' := 0)
      (W := False) (W' := False) (B := B) hs' (by simp; omega) (fun h => h.elim)
    simp only [List.length_replicate] at hE'
    ihave K := hE' $$ K
    ihave Hbuf := anyBytes_of (n := 32) (by simp) $$ Hbuf
    iapply (e_fin (Pn := Pn) (neg := neg) (nt := nt) hw hc' hr' h4') $$ [Hs HR H8 H16 H28 H32 H40 H48 Hbuf HD] Hos Hk HS K
    · unfold eOR; iframe

end SafeJIT.X86.Sep
