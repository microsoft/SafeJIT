/-
`lex`'s number literals: decimal through `strtod` (`0x4016c8`), hexadecimal through `strtoull`
(`0x4017f4`), both finishing at `0x4016d5` with a kind-1 token.
-/
import SafeJITX86.Sep.CompLexBase

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte}
  {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

set_option maxHeartbeats 8000000 in
/-- `0x4016d5`: the number ends at `*(rsp + 0x18) = src + o + k`; store the kind-1 token. -/
theorem lx_num_fin (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4016d5#64)
    (hP : LInv G0 (f .GPR)) {o k : Nat} {ln : BitVec 32}
    (h5 : (f .GPR)[5]! = src + BitVec.ofNat 64 o) (h13 : gpr32 f 13 = ln) (hk : o + k ≤ bs.length) :
    ⊢ codeAt 0x401430#64 lexCode -∗ (slots (G0[4]! - 88) 5 -∗ lxFr E Φ ra dq' pm' fa src bs G0) -∗
      slots (G0[4]! - 88) 3 -∗ bytesAt (G0[4]! - 64) rwPerm (qword (src + BitVec.ofNat 64 (o + k))) -∗
      slots (G0[4]! - 56) 1 -∗ tokW G0[7]! -∗ cpVarsF fa -∗ rtWorld -∗ lxAt G0[6]! src bs o ln -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HF Ha He Hb HT HV HW HL
  have h4 := hP.h4
  have h12 := hP.h12
  generalize hG : f .GPR = Gr at *
  simp only [gpr32, hG] at h13
  iunfold lxAt at HL
  icases HL with ⟨%hol, Hpos, Hln⟩
  rw [ptsN_eq_bytes 8 (G0[6]! + 8#64)]
  xstep Hc with He (v := src + BitVec.ofNat 64 (o + k))
  all_goals try sload h4
  all_goals try exact canonical_at (user_canonical0 (by simp [qword]) huser) (by rw [h4] <;> bv_omega)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc with Hpos writes (bytesOf 8 (src + BitVec.ofNat 64 (o + k)))
  all_goals try wside8 h12
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  ihave Hpos := ptsN_of_bytes $$ Hpos
  ihave He := p_slot_of_qword $$ He
  ihave Hs := slots_cat 3 1 (by bv_omega) $$ Ha He
  ihave Hs := slots_cat 4 1 (by bv_omega) $$ Hs Hb
  ihave HF := HF $$ Hs
  iapply (lx_fin (tk := ⟨1#32, o, k, ln, ((f .ZMM)[0]!).extractLsb' 0 64, 0#64, []⟩) hpr' hcfg hrip
    (by linv hP) ?_ ?_ ?_ ?_ ?_ ?_ rfl ⟨(by simp; omega), (by simp)⟩) $$ Hc HF HT HV HW [Hpos Hln]
  all_goals try (ileft; ipureintro; decide)
  all_goals try (simp (disch := decide) only [gpr32, hgpr, e1, e2, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h5, h13, lx_sub32 (Nat.le_add_right o k), Nat.add_sub_cancel_left, lx_sw32]
    <;> try rfl <;> done)
  iunfold lxAt; isplitr [Hpos Hln]
  · ipureintro; exact hk
  isplitl [Hpos]
  · iexact Hpos
  · iexact Hln
  ileft; ipureintro; decide

theorem lx_endQ {e s : Addr} {o k : Nat} :
    ptsN e (.own 1) rwPerm 8 (s + BitVec.ofNat 64 o + BitVec.ofNat 64 k) ⊢
      bytesAt e rwPerm (qword (s + BitVec.ofNat 64 (o + k))) := by
  rw [lx_addN, ptsN_eq_bytes, bytesOf_qword]

set_option maxRecDepth 100000 in
theorem lx_endQ2 {e s : Addr} {o k : Nat} :
    ptsN e (.own 1) rwPerm 8 (s + BitVec.ofNat 64 (o + 2) + BitVec.ofNat 64 k) ⊢
      bytesAt e rwPerm (qword (s + BitVec.ofNat 64 (o + (2 + k)))) := by
  rw [lx_addN, show o + 2 + k = o + (2 + k) by omega, ptsN_eq_bytes, bytesOf_qword]

set_option maxRecDepth 100000 in
theorem lx_text {pm : Perm} {fa : Addr} {fn : List Byte} : cCtx pm fa fn ⊢ textCode :=
  SafeJIT.X86.Sep.cCtx_rt.trans SafeJIT.X86.Sep.rtCtx_text

theorem lx_pm {pm : Perm} {fa : Addr} {fn : List Byte} : cCtx pm fa fn ⊢ ⌜pm.r = true⌝ :=
  SafeJIT.X86.Sep.cCtx_rt.trans SafeJIT.X86.Sep.rtCtx_pm

set_option maxRecDepth 100000 in
theorem lx_sdRo {pm : Perm} {fa : Addr} {fn : List Byte} : cCtx pm fa fn ⊢ sdRo pm := by
  refine (SafeJIT.X86.Sep.cCtx_rt.trans SafeJIT.X86.Sep.rtCtx_ro).trans ?_
  unfold sdRo
  exact roImg_bytes (by decide +kernel)

/-- Split `lex`'s scratch words around the end-pointer slot `rsp + 0x18`. -/
theorem lx_s5 (S : Addr) : ⊢ slots (S - 88) 5 -∗ slots (S - 88) 3 ∗
    (∃ w : BitVec (8 * 8), ptsN (S - 64) (.own 1) rwPerm 8 w) ∗ slots (S - 56) 1 :=
  slots_pick 3 1 rfl (by simp only [Nat.reduceMul]; bv_omega) (by bv_omega)

variable [SafeJIT.Holds SafeJIT.X86.Sep.strtod_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.strtoull_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x4016c8`: a decimal number, through `strtod(p, rsp + 0x18)`. -/
theorem lx_dec (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4016c8#64)
    (hP : LInv G0 (f .GPR)) {o : Nat} {ln : BitVec 32}
    (hal : G0[4]!.toNat % 16 = 8)
    (h5 : (f .GPR)[5]! = src + BitVec.ofNat 64 o) (h13 : gpr32 f 13 = ln) :
    ⊢ lxBody E Φ ra dq' pm' pm fa fn src bs G0 f o ln := by
  iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL
  ihave Hpm := lx_pm $$ HC
  icases Hpm with %hpm
  have h4 := hP.h4
  have h12 := hP.h12
  have h14 := hP.h14
  generalize hG : f .GPR = Gr at *
  simp only [gpr32, hG] at h13
  ihave #Ht := lx_text $$ HC
  ihave #Hsd := lx_sdRo $$ HC
  iunfold lxAt at HL
  icases HL with ⟨%hol, Hpos, Hln⟩
  ihave #Hd := cstr_dropQ o hol $$ Hsrc
  ihave #Hd := lx_cstr $$ Hd
  ihave ⟨Hs, H5, HF⟩ := lx_fr_open $$ HF
  ihave ⟨Ha, ⟨%we, He⟩, Hb⟩ := lx_s5 G0[4]! $$ H5
  ihave ⟨Hs, Hs10⟩ := (slots_split (b := G0[4]! - 176) 212 11 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs10, Hr⟩ := (slots_split (b := G0[4]! - 96) 10 1 (by bv_omega)).1 $$ Hs10
  ihave ⟨⟨%w3, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w3]
  unfold rtWorld
  icases HW with ⟨%os, Hos, HSt, Herr, HA, HH, Hx, Hed, Hdig, Hnum, Hden⟩
  iunfold anyBytes at Hdig
  icases Hdig with ⟨%ds, %hds, Hdig⟩
  xstep Hc
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4016d5#64 := ⟨_, rfl⟩
  have hs : (f .GPR)[4]! = G0[4]! - 88 := by kept h4
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (subst hra1; pside hs)
  rw [bytesOf_qword ra1]
  have c4 : (f .GPR)[4]! = G0[4]! - 96 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self] <;> rw [h4] <;> bv_omega
  have c6 : (f .GPR)[6]! = G0[4]! - 64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h4]; bv_omega
  have c7 : (f .GPR)[7]! = src + BitVec.ofNat 64 o := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h5
  have c5 : (f .GPR)[5]! = src + BitVec.ofNat 64 o := by kept h5
  have c12 : (f .GPR)[12]! = G0[6]! := by kept h12
  have c13 : (f .GPR)[13]! = Gr[13]! := by kept rfl
  have c14 : (f .GPR)[14]! = G0[7]! := by kept h14
  have M := strtod_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (dq := .discard) (ps := rwPerm) (pm := pm) (str := bs.drop o) (ds := ds) hcfg hrip rfl rfl hpm hds
  rw [c4, c6, c7] at M
  ihave Hs10 := slots_mv (b := G0[4]! - 96 - 80) (by bv_omega) $$ Hs10
  iapply M $$ Ht Hsd Hs10 Hd [He] Herr Hdig Hnum Hden Hr
  · iright; isplitr
    · ipureintro; bv_omega
    iexists we; iexact He
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs10, -, HE, Herr, ⟨%ds', %hds', Hdig⟩, Hnum, Hden⟩ Hr
  subst hra1
  clear M
  icases HE with (%hz | ⟨-, %k, %hk, He⟩)
  · exfalso; bv_omega
  ihave He := lx_endQ $$ He
  ihave Hs10 := slots_mv (b := G0[4]! - 176) (by bv_omega) $$ Hs10
  ihave Hr := p_slot_of_qword $$ Hr
  ihave Hs := slots_cat 212 10 (by bv_omega) $$ Hs Hs10
  ihave Hs := slots_cat 222 1 (by bv_omega) $$ Hs Hr
  ihave HF := HF $$ Hs
  have g5 : (f2 .GPR)[5]! = src + BitVec.ofNat 64 o := by
    rw [hk2 5 (by decide), c5]
  have gP : LInv G0 (f2 .GPR) := ⟨by rw [h42]; bv_omega,
    by rw [hk2 12 (by decide), c12], by rw [hk2 14 (by decide), c14]⟩
  have g13 : gpr32 f2 13 = ln := by
    simp only [gpr32]; rw [hk2 13 (by decide), c13, h13]
  iapply (lx_num_fin hpr' hcfg2 hrip2 gP g5 g13 (k := k) (by simp at hk; omega)) $$ Hc HF Ha He Hb HT HV
    [Hos HSt Herr HA HH Hx Hed Hdig Hnum Hden] [Hpos Hln]
  · unfold rtWorld
    iexists os
    iframe Hos HSt Herr HA HH Hx Hed
    isplitl [Hdig]
    · iunfold anyBytes
      iexists ds'
      iframe Hdig
      ipureintro; exact hds'
    isplitl [Hnum]
    · iexact Hnum
    · iexact Hden
  · iunfold lxAt; isplitr [Hpos Hln]
    · ipureintro; exact hol
    isplitl [Hpos]
    · iexact Hpos
    · iexact Hln

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x4017f4`: a digit; `0x`/`0X` goes through `strtoull(p + 2, rsp + 0x18, 16)`, else `lx_dec`. -/
theorem lx_hex (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4017f4#64)
    (hP : LInv G0 (f .GPR)) {o : Nat} {ln : BitVec 32}
    (hal : G0[4]!.toNat % 16 = 8)
    (h3 : BitVec.setWidth 8 (f .GPR)[3]! = (bs ++ [0]).getD o 0)
    (h5 : (f .GPR)[5]! = src + BitVec.ofNat 64 o) (h13 : gpr32 f 13 = ln) :
    ⊢ lxBody E Φ ra dq' pm' pm fa fn src bs G0 f o ln := by
  iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL
  ihave Hpm := lx_pm $$ HC
  icases Hpm with %hpm
  have h4 := hP.h4
  have h12 := hP.h12
  have h14 := hP.h14
  generalize hG : f .GPR = Gr at *
  simp only [gpr32, hG] at h13
  xstep Hc
  xstep Hc
  split at hrip
  · iapply lx_dec (G0 := G0) hpr' hcfg hrip (by linv hP) hal (by kept h5)
      (by simp only [gpr32]; kept h13) $$ Hc HC HΦ Hsrc HF HT HV HW HL
  rename_i hc0
  have hz : (bs ++ [0]).getD o 0 = 48#8 := by
    rw [← h3]; revert hc0; generalize BitVec.setWidth 8 Gr[3]! = x; bv_decide
  iunfold lxAt at HL
  icases HL with ⟨%hol, Hpos, Hln⟩
  have hlo : o < bs.length := lb_lt hol (by rw [hz]; decide)
  have ha1 : Gr[5]! + 1#64 = src + BitVec.ofNat 64 (o + 1) := by
    rw [h5, BitVec.ofNat_add, BitVec.add_assoc]
  ihave Hs := lx_cstr $$ Hsrc
  xstep Hc with Hs (v := (bs ++ [0]).getD (o + 1) 0)
  all_goals try rw [ha1]
  · exact (huser (o + 1) (by simp; omega)).canonical
  · exact hdat.load1 (by simp; omega)
  · exact hdat.readable hfit rfl (by simp; omega)
  generalize hv : (bs ++ [0]).getD (o + 1) 0 = c at *
  have e2 := hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  split at hrip
  · iapply lx_dec (G0 := G0) (ln := ln) hpr' hcfg hrip (by linv hP) hal (by kept h5)
      (by simp only [gpr32]; kept h13) $$ Hc HC HΦ Hsrc HF HT HV HW [Hpos Hln]
    iunfold lxAt; isplitr [Hpos Hln]
    · ipureintro; exact hol
    isplitl [Hpos]
    · iexact Hpos
    · iexact Hln
  rename_i hc1
  have hx : c &&& 0xdf#8 = 0x58#8 := by
    simp (disch := decide) only [gpr32, e2, vector_set!_getElem!_self] at hc1
    simp (disch := decide) only [Functions.RAX, vector_set!_getElem!_self] at hc1
    revert hc1; generalize c = x; bv_decide
  have hlo2 : o + 2 ≤ bs.length := by
    have := lb_lt (bs := bs) (j := o + 1) (by omega) (by rw [hv]; intro h; subst h; revert hx; decide)
    omega
  ihave #Hd := cstr_dropQ (o + 2) hlo2 $$ Hsrc
  ihave #Hd := lx_cstr $$ Hd
  ihave #Ht := lx_text $$ HC
  ihave ⟨Hs, H5, HF⟩ := lx_fr_open $$ HF
  ihave ⟨Ha, ⟨%we, He⟩, Hb⟩ := lx_s5 G0[4]! $$ H5
  ihave ⟨Hs, Hs6⟩ := (slots_split (b := G0[4]! - 144) 216 7 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs6, Hr⟩ := (slots_split (b := G0[4]! - 96) 6 1 (by bv_omega)).1 $$ Hs6
  ihave ⟨⟨%w3, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w3]
  unfold rtWorld
  icases HW with ⟨%os, Hos, HSt, Herr, HA, HH, Hx, Hed, Hsd, Hnum, Hden⟩
  xstep Hc
  xstep Hc
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40181f#64 := ⟨_, rfl⟩
  have hs : (f .GPR)[4]! = G0[4]! - 88 := by kept h4
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (subst hra1; pside hs)
  rw [bytesOf_qword ra1]
  have c4 : (f .GPR)[4]! = G0[4]! - 96 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self] <;> rw [h4] <;> bv_omega
  have c6 : (f .GPR)[6]! = G0[4]! - 64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h4]; bv_omega
  have c7 : (f .GPR)[7]! = src + BitVec.ofNat 64 (o + 2) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h5, BitVec.ofNat_add, BitVec.add_assoc]
  have c5 : (f .GPR)[5]! = src + BitVec.ofNat 64 o := by kept h5
  have c12 : (f .GPR)[12]! = G0[6]! := by kept h12
  have c13 : (f .GPR)[13]! = Gr[13]! := by kept rfl
  have c14 : (f .GPR)[14]! = G0[7]! := by kept h14
  have M := strtoull_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (dq := .discard) (ps := rwPerm) (str := bs.drop (o + 2)) hcfg hrip rfl rfl
  rw [c4, c6, c7] at M
  ihave Hs6 := slots_mv (b := G0[4]! - 96 - 48) (by bv_omega) $$ Hs6
  iapply M $$ Ht Hs6 Herr [He] Hd Hr
  · iright; isplitr
    · ipureintro; bv_omega
    iexists we; iexact He
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs6, Herr, HE, -⟩ Hr
  subst hra1
  clear M
  icases HE with (%hz | ⟨-, %k, %hk, He⟩)
  · exfalso; bv_omega
  ihave He := lx_endQ2 $$ He
  ihave Hs6 := slots_mv (b := G0[4]! - 144) (by bv_omega) $$ Hs6
  ihave Hr := p_slot_of_qword $$ Hr
  ihave Hs := slots_cat 216 6 (by bv_omega) $$ Hs Hs6
  ihave Hs := slots_cat 222 1 (by bv_omega) $$ Hs Hr
  ihave HF := HF $$ Hs
  have g5 : (f2 .GPR)[5]! = src + BitVec.ofNat 64 o := by
    rw [hk2 5 (by decide), c5]
  have g12 : (f2 .GPR)[12]! = G0[6]! := by rw [hk2 12 (by decide), c12]
  have g14 : (f2 .GPR)[14]! = G0[7]! := by rw [hk2 14 (by decide), c14]
  have g13 : (f2 .GPR)[13]! = Gr[13]! := by rw [hk2 13 (by decide), c13]
  have g4 : (f2 .GPR)[4]! = G0[4]! - 88 := by rw [h42]; bv_omega
  clear hk2
  generalize hG2 : f2 .GPR = G2 at *
  have g13' : BitVec.setWidth 32 G2[13]! = ln := by rw [g13]; exact h13
  have hk' : o + (2 + k) ≤ bs.length := by simp at hk; omega
  xstep Hc
  xstep Hc
  split at hrip
  · xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    iapply (lx_num_fin hpr' hcfg hrip ⟨by kept g4, by kept g12, by kept g14⟩ (by kept g5)
      (ln := ln) (by simp only [gpr32]; kept g13') (k := 2 + k) hk') $$ Hc HF Ha He Hb HT HV
      [Hos HSt Herr HA HH Hx Hed Hsd Hnum Hden] [Hpos Hln]
    · unfold rtWorld
      iexists os
      iframe Hos HSt Herr HA HH Hx Hed
      isplitl [Hsd]
      · iexact Hsd
      isplitl [Hnum]
      · iexact Hnum
      · iexact Hden
    · iunfold lxAt; isplitr [Hpos Hln]
      · ipureintro; exact hol
      isplitl [Hpos]
      · iexact Hpos
      · iexact Hln
  · xstep Hc
    xstep Hc
    xstep Hc
    iapply (lx_num_fin hpr' hcfg hrip ⟨by kept g4, by kept g12, by kept g14⟩ (by kept g5)
      (ln := ln) (by simp only [gpr32]; kept g13') (k := 2 + k) hk') $$ Hc HF Ha He Hb HT HV
      [Hos HSt Herr HA HH Hx Hed Hsd Hnum Hden] [Hpos Hln]
    · unfold rtWorld
      iexists os
      iframe Hos HSt Herr HA HH Hx Hed
      isplitl [Hsd]
      · iexact Hsd
      isplitl [Hnum]
      · iexact Hnum
      · iexact Hden
    · iunfold lxAt; isplitr [Hpos Hln]
      · ipureintro; exact hol
      isplitl [Hpos]
      · iexact Hpos
      · iexact Hln
  trace_state
  all_goals sorry

end

end SafeJIT.X86.Sep
