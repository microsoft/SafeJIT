/-
`fmt_e`: the output phase, from the exponent tail back to the epilogue.
-/
import SafeJIT.X86.Sep.FmtEPad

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

/-- `0x4090dd`: reaching the epilogue. -/
theorem e_fin {P : EP} {Pn neg nt : Nat} {w : List Byte} (hw : w.length = 16) {f : Regs} {os : OS}
    {acc : List Byte} {r B : Nat} {zero : BitVec 32} (hcfg : Cfg f) (hrip : f .RIP = 0x4090dd#64)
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
    (hpc : pc = 0x40935a#64 ∨ pc = 0x409300#64 ∨ pc = 0x4093cc#64 ∨ pc = 0x40942d#64)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = pc) (h4 : (f .GPR)[4]! = P.S)
    (hx : ((f .ZMM)[0]!).extractLsb' 0 128 = V) :
    ⊢ codeAt 0x408d90#64 feCode -∗ anyBytes (P.S + 64) 32 -∗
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
/-- `0x4093bf`: the trailing spaces (`fl` of them). -/
theorem e_rpad {P : EP} (hP : EOk P) {Pn neg nt fl : Nat} {w : List Byte} (hw : w.length = 16) {f : Regs}
    {os : OS} {acc : List Byte} {r B : Nat} {zero : BitVec 32} (hcfg : Cfg f) (hrip : f .RIP = 0x4093bf#64)
    (h4 : (f .GPR)[4]! = P.S) (h15 : (f .GPR)[15]! = P.o) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 fl)
    (hB : fl ≤ B) (hBr : B ≤ r) (hr : r < 2 ^ 64) :
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ eOR P Pn neg nt w -∗ osIs os -∗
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
  iapply (e_fill hP spc16_bytes (pc := 0x4093cc#64) (.inr (.inr (.inl rfl))) hcfg hrip (by pfxreg; exact h4) hx)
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
    iapply (e_fin (Pn := Pn) (neg := neg) (nt := nt) hw hcfg hrip (by pfxreg; exact h4)) $$ [Hs HR H8 H16 H28 H32 H40 H48 Hbuf HD] Hos Hk HS K
    · unfold eOR; iframe
  · rw [if_neg (by rw [show (BitVec.ofNat 64 fl == 0) = false by simp; bv_omega]; decide)] at hrip
    xstep Hc
    iapply (epadB_all (P := P) (G0 := f2 .GPR) (c := 32) (.inr rfl) (fl / 32 + 1) fl (by omega) (by omega) hfl
      os acc r f2 (by omega) hcfg hrip (by pfxreg; exact h4) (by pfxreg; exact h15) (by pfxreg; rw [h4]; rfl)
      (by pfxreg; exact h5) (fun _ _ => rfl)) $$ Hc Ht Hs H8 H16 Hbuf Hos Hk
    iintro %f' %os' %⟨hc', hr', h4', -, -, -, hs'⟩ Hs H8 H16 Hbuf Hos Hk
    have hE' := eEnd_step (P := P) (acc1 := acc) (r1 := r) (d := List.replicate fl 32) (B' := 0)
      (W := False) (W' := False) (B := B) hs' (by simp; omega) (fun h => h.elim)
    simp only [List.length_replicate] at hE'
    ihave K := hE' $$ K
    ihave Hbuf := anyBytes_of (n := 32) (by simp) $$ Hbuf
    iapply (e_fin (Pn := Pn) (neg := neg) (nt := nt) hw hc' hr' h4') $$ [Hs HR H8 H16 H28 H32 H40 H48 Hbuf HD] Hos Hk HS K
    · unfold eOR; iframe

/-- The exponent tail `(w.drop 8).take nt`. -/
theorem e_w_split (a : Addr) (w : List Byte) (nt : Nat) (hw : w.length = 16) (hnt : nt ≤ 8) :
    bytesAt a rwPerm w ⊣⊢ bytesAt a rwPerm (w.take 8) ∗ bytesAt (a + 8) rwPerm ((w.drop 8).take nt) ∗
      bytesAt (a + 8 + BitVec.ofNat 64 nt) rwPerm ((w.drop 8).drop nt) := by
  have h8 : min 8 w.length = 8 := by omega
  have hn : min nt (w.drop 8).length = nt := by simp; omega
  constructor
  · iintro H
    ihave ⟨H1, H2⟩ := (bytesQ_split w 8 a).1 $$ H
    rw [h8]
    ihave ⟨H2, H3⟩ := (bytesQ_split (w.drop 8) nt (a + BitVec.ofNat 64 8)).1 $$ H2
    rw [hn]
    iframe
  · iintro ⟨H1, H2, H3⟩
    iapply (bytesQ_split w 8 a).2
    rw [h8]
    isplitl [H1]; · iexact H1
    iapply (bytesQ_split (w.drop 8) nt (a + BitVec.ofNat 64 8)).2
    rw [hn]
    iframe

theorem EW.mem {P : EP} {nt : Nat} {w : List Byte} (hw : EW P nt w) (h : P.W) :
    (101#8 : Byte) ∈ (w.drop 8).take nt := by
  have h1 := hw.e h
  have hl := hw.len
  have hn := hw.nt1
  have h2 : ((w.drop 8).take nt)[0]? = some 101#8 := by
    rw [List.getElem?_take, if_pos (by omega), List.getElem?_drop]
    rw [List.getD_eq_getElem?_getD, Option.getD_eq_iff] at h1
    rcases h1 with h1 | ⟨h1, -⟩
    · simpa using h1
    · rw [List.getElem?_eq_none_iff] at h1; omega
  exact List.mem_of_getElem? h2

set_option maxHeartbeats 4000000 in
/-- `0x4090c0`: the exponent tail, then the trailing spaces if left-justified. -/
theorem e_tail {P : EP} (hP : EOk P) {Pn neg nt fl : Nat} {w : List Byte} (hw : EW P nt w) {f : Regs}
    {os : OS} {acc : List Byte} {r B : Nat} {zero : BitVec 32} (hcfg : Cfg f) (hrip : f .RIP = 0x4090c0#64)
    (h4 : (f .GPR)[4]! = P.S) (h15 : (f .GPR)[15]! = P.o) (h14 : (f .GPR)[14]! = P.spc)
    (h5 : P.left ≠ 0 → (f .GPR)[5]! = BitVec.ofNat 64 fl)
    (hB : nt + fl ≤ B) (hBr : B ≤ r) (hr : r < 2 ^ 64) :
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ eOR P Pn neg nt w -∗ osIs os -∗
      sinkAt os P.o acc r -∗ specAt P.spc P.left zero P.width -∗ eEnd P B P.W os acc r -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  iintro #Hc #Ht #Hro ⟨Hs, HR, H8, H16, H28, H32, H40, H48, H64, HD⟩ Hos Hk ⟨HL, HZ, HW⟩ K
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hs0, Hs, ⟨%w0, H0⟩⟩ := e_slots_out P $$ Hs
  rw [ptsN_eq_bytes 8 (P.S - 8) w0]
  rw [ptsN_eq_bytes 8 (P.S + 40) _]
  xstep Hc with H40 (v := BitVec.ofNat 64 nt)
  all_goals try rw [h4]
  all_goals try mside
  xstep Hc
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4090d2#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try rw [h4]
  all_goals try (subst hra1; mside)
  have hnt := hw.nt8
  have hlen : ((w.drop 8).take nt).length = nt := by simp [hw.len]; omega
  ihave ⟨Hw1, Hw2, Hw3⟩ := (e_w_split (P.S + 48) w nt hw.len hnt).1 $$ H48
  have k4 : (f .GPR)[4]! = P.S - 8 := by pfxreg; rw [h4]
  have k6 : (f .GPR)[6]! = P.S + 48 + 8 := by pfxreg; rw [h4]; bvo
  have k7 : (f .GPR)[7]! = P.o := by pfxreg; exact h15
  ihave H0 : bytesQ (P.S - 8) (.own 1) rwPerm (qword ra1) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  iapply (e_out (P := P) (bs := (w.drop 8).take nt) (dq := .own 1) (p := rwPerm) hcfg hrip k4 k7
      (by rw [hlen]; pfxreg; simp; omega) rfl (by omega)) $$ Ht Hs0 Hs H0 Hos Hk [Hw2]
  · rw [k6]; iexact Hw2
  iintro %f' %os' %hx %hs Hs Hos Hk Hw2
  rw [k6]
  ihave H48 := (e_w_split (P.S + 48) w nt hw.len hnt).2 $$ [Hw1 Hw2 Hw3]
  · iframe
  obtain ⟨hcfg', hrip', h4', hcs'⟩ := hx
  have gC : ∀ j ∈ calleeSaved, (f' .GPR)[j]! = (f .GPR)[j]! := hcs'
  rw [hgpr] at gC
  clear hcfg hrip hzmm hgpr hcs'
  have hrip : f' .RIP = 0x4090d2#64 := by rw [hrip', hra1]
  have hcfg := hcfg'
  have e14 : (f' .GPR)[14]! = P.spc := by
    rw [gC 14 (by decide)]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h14
  have e4 : (f' .GPR)[4]! = P.S := by rw [h4']; bvo
  have e15 : (f' .GPR)[15]! = P.o := by
    rw [gC 15 (by decide)]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h15
  have e5 : P.left ≠ 0 → (f' .GPR)[5]! = BitVec.ofNat 64 fl := by
    intro h; rw [gC 5 (by decide)]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5 h
  clear gC h4' hrip' hcfg'
  generalize hG1 : f' .GPR = G1 at *
  rw [ptsN_eq_bytes 4 P.spc _]
  xstep Hc with HL (v := P.left)
  all_goals try rw [e14]
  · simpa using (huser 0 (by simp [bytesOf])).canonical
  · exact hdat.loadW hfit
  · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])
  have hax : gpr32 f' 0 = P.left := by simp [gpr32, hgpr]
  xstep Hc
  xstep Hc
  rw [hax] at hrip
  ihave HS : specAt P.spc P.left zero P.width $$ [HL HZ HW]
  · rw [← ptsN_eq_bytes]; unfold specAt; iframe
  rw [← ptsN_eq_bytes 8 (P.S + 40) _]
  rw [hlen]
  have hE := eEnd_step (P := P) (acc1 := acc) (r1 := r) (d := (w.drop 8).take nt) (B' := B - nt)
    (W := P.W) (W' := False) (B := B) hs (by omega) (fun h => .inr (hw.mem h))
  rw [hlen] at hE
  ihave K := hE $$ K
  by_cases hl : P.left = 0
  · simp [hl] at hrip
    iapply (e_fin (Pn := Pn) (neg := neg) (nt := nt) hw.len hcfg hrip (by pfxreg; exact e4)) $$
      [Hs HR H8 H16 H28 H32 H40 H48 H64 HD] Hos Hk HS K
    · unfold eOR; iframe
  · rw [if_pos (by rw [beq_eq_false_iff_ne.mpr hl]; rfl)] at hrip
    iapply (e_rpad hP (Pn := Pn) (neg := neg) (nt := nt) hw.len hcfg hrip (by pfxreg; exact e4)
      (by pfxreg; exact e15) (by pfxreg; exact e5 hl) (B := B - nt) (by omega) (by omega) (by omega)) $$
      Hc Ht Hro [Hs HR H8 H16 H28 H32 H40 H48 H64 HD] Hos Hk HS K
    · unfold eOR; iframe

set_option maxHeartbeats 4000000 in
/-- `0x4092f3`: the zeros after the fraction digits (`z` of them). -/
theorem e_zp2 {P : EP} (hP : EOk P) {Pn neg nt fl z : Nat} {w : List Byte} (hw : EW P nt w) {f : Regs}
    {os : OS} {acc : List Byte} {r B : Nat} {zero : BitVec 32} (hcfg : Cfg f) (hrip : f .RIP = 0x4092f3#64)
    (h4 : (f .GPR)[4]! = P.S) (h15 : (f .GPR)[15]! = P.o) (h14 : (f .GPR)[14]! = P.spc)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 z) (h5 : P.left ≠ 0 → (f .GPR)[5]! = BitVec.ofNat 64 fl)
    (hB : z + nt + fl ≤ B) (hBr : B ≤ r) (hr : r < 2 ^ 64) :
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ eOR P Pn neg nt w -∗ osIs os -∗
      sinkAt os P.o acc r -∗ specAt P.spc P.left zero P.width -∗ eEnd P B P.W os acc r -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  iintro #Hc #Ht #Hro ⟨Hs, HR, H8, H16, H28, H32, H40, H48, H64, HD⟩ Hos Hk HS K
  ihave #⟨-, Hz1⟩ := Hro
  generalize hZ0 : f .ZMM = Z0 at *
  generalize hG : f .GPR = G0 at *
  xstep Hc with Hz1 (v := leBytes 16 fun j => (List.replicate 16 (48 : Byte)).getD j 0)
  all_goals try (simpa using hdat.load hfit (n := 16) (off := 0) (by simp))
  all_goals try (simpa using hdat.readable hfit hP.pm (n := 16) (off := 0) (by simp))
  rw [zer16_le] at hzmm
  xstep Hc
  have hx : ((f .ZMM)[0]!).extractLsb' 0 128 = zer16 := by rw [hzmm]; exact xmm0_lo _ (by decide) _
  clear hzmm
  iapply (e_fill hP zer16_bytes (pc := 0x409300#64) (.inr (.inl rfl)) hcfg hrip (by pfxreg; exact h4) hx)
    $$ Hc H64
  iintro %f2 %⟨hcfg2, hrip2, hgpr2⟩ Hbuf
  rw [hgpr] at hgpr2
  simp only [BitVec.reduceAdd] at hrip2
  clear hx
  xstep Hc
  xstep Hc
  rw [h12] at hrip
  have hz : z < 2 ^ 64 := by omega
  by_cases h0 : z = 0
  · subst h0
    rw [if_pos (by decide)] at hrip
    ihave Hbuf := anyBytes_of (n := 32) (by simp) $$ Hbuf
    iapply (e_tail hP (Pn := Pn) (neg := neg) hw hcfg hrip (by pfxreg; exact h4) (by pfxreg; exact h15)
      (by pfxreg; exact h14) (fun h => by pfxreg; exact h5 h) (by omega) hBr hr) $$
      Hc Ht Hro [Hs HR H8 H16 H28 H32 H40 H48 Hbuf HD] Hos Hk HS K
    · unfold eOR; iframe
  · rw [if_neg (by rw [show (BitVec.ofNat 64 z == 0) = false by simp; bv_omega]; decide)] at hrip
    xstep Hc
    have k14 : (f2 .GPR)[14]! = P.spc := by pfxreg; exact h14
    have k5 : P.left ≠ 0 → (f2 .GPR)[5]! = BitVec.ofNat 64 fl := fun h => by pfxreg; exact h5 h
    iapply (epadB_all (P := P) (G0 := f2 .GPR) (c := 48) (.inl rfl) (z / 32 + 1) z (by omega) (by omega) hz
      os acc r f2 (by omega) hcfg hrip (by pfxreg; exact h4) (by pfxreg; exact h15) (by pfxreg; rw [h4]; rfl)
      (by pfxreg; exact h12) (fun _ _ => rfl)) $$ Hc Ht Hs H8 H16 Hbuf Hos Hk
    iintro %f' %os' %⟨hc', hr', h4', h15', -, hK, hs'⟩ Hs H8 H16 Hbuf Hos Hk
    have hE' := eEnd_step (P := P) (acc1 := acc) (r1 := r) (d := List.replicate z 48) (B' := B - z)
      (W := P.W) (W' := P.W) (B := B) hs' (by simp; omega) (fun h => .inl h)
    simp only [List.length_replicate] at hE'
    ihave K := hE' $$ K
    ihave Hbuf := anyBytes_of (n := 32) (by simp) $$ Hbuf
    iapply (e_tail hP (Pn := Pn) (neg := neg) hw hc' hr' h4' h15' ((hK 14 (by simp)).trans k14)
      (fun h => (hK 5 (by simp)).trans (k5 h)) (B := B - z) (by omega) (by omega) (by omega)) $$
      Hc Ht Hro [Hs HR H8 H16 H28 H32 H40 H48 Hbuf HD] Hos Hk HS K
    · unfold eOR; iframe

end SafeJIT.X86.Sep
