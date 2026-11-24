/-
`fprintf` in separation logic.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Vfprintf

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `fprintf`, `0x40a570`–`0x40a5ff`. -/
def fpCode : List Byte :=
  [0x48, 0x81, 0xec, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x54, 0x24, 0x30, 0x48, 0x89, 0x4c, 0x24,
   0x38, 0x4c, 0x89, 0x44, 0x24, 0x40, 0x4c, 0x89, 0x4c, 0x24, 0x48, 0x84, 0xc0, 0x74, 0x37, 0x0f,
   0x29, 0x44, 0x24, 0x50, 0x0f, 0x29, 0x4c, 0x24, 0x60, 0x0f, 0x29, 0x54, 0x24, 0x70, 0x0f, 0x29,
   0x9c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x0f, 0x29, 0xa4, 0x24, 0x90, 0x00, 0x00, 0x00, 0x0f, 0x29,
   0xac, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x0f, 0x29, 0xb4, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x0f, 0x29,
   0xbc, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8d, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8d,
   0x54, 0x24, 0x08, 0xc7, 0x44, 0x24, 0x08, 0x10, 0x00, 0x00, 0x00, 0x48, 0x89, 0x44, 0x24, 0x10,
   0x48, 0x8d, 0x44, 0x24, 0x20, 0xc7, 0x44, 0x24, 0x0c, 0x30, 0x00, 0x00, 0x00, 0x48, 0x89, 0x44,
   0x24, 0x18, 0xe8, 0x09, 0xff, 0xff, 0xff, 0x48, 0x81, 0xc4, 0xd8, 0x00, 0x00, 0x00, 0xc3, 0x90]

variable [G : EngineGS]

theorem fp_code : textCode ⊢ codeAt 0x40a570#64 fpCode := textCode_code (by decide +kernel)

theorem argsAt_append {dq : DFrac} {p : Perm} : ∀ (L1 L2 : List (BitVec 64)) (a : Addr),
    argsAt a dq p (L1 ++ L2) ⊣⊢ argsAt a dq p L1 ∗ argsAt (a + BitVec.ofNat 64 (8 * L1.length)) dq p L2
  | [], L2, a => by
    simp only [List.nil_append, argsAt, List.length_nil, Nat.mul_zero, BitVec.add_zero]; exact emp_sep.symm
  | v :: t, L2, a => by
    simp only [List.cons_append, argsAt, List.length_cons]
    rw [show a + BitVec.ofNat 64 (8 * (t.length + 1)) = a + 8 + BitVec.ofNat 64 (8 * t.length) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
    exact (sep_congr .rfl (argsAt_append t L2 (a + 8))).trans sep_assoc.symm

theorem argsAt_slots : ∀ (R : List (BitVec 64)) (a : Addr), argsAt a (.own 1) rwPerm R ⊢ slots a R.length
  | [], _ => .rfl
  | v :: t, a => by
    simp only [argsAt, slots, List.length_cons]
    refine sep_mono ?_ (argsAt_slots t _)
    iintro H; iexists v; iexact H

theorem slots_argsAt : ∀ (k : Nat) (a : Addr),
    slots a k ⊢ ∃ R : List (BitVec 64), ⌜R.length = k⌝ ∗ argsAt a (.own 1) rwPerm R
  | 0, _ => by iintro -; iexists []; isplitr; · ipureintro; rfl
               simp only [argsAt]; iempintro
  | k + 1, a => by
    simp only [slots]
    iintro ⟨⟨%w, H⟩, Hs⟩
    ihave ⟨%R, %hR, HR⟩ := slots_argsAt k (a + 8) $$ Hs
    iexists w :: R
    isplitr; · ipureintro; simp [hR]
    simp only [argsAt]; iframe H; iexact HR

theorem fp_any_open {a : Addr} {n : Nat} :
    anyBytes a n ⊢ ∃ bs : List Byte, ⌜bs.length = n⌝ ∗ bytesAt a rwPerm bs := by
  unfold anyBytes; exact .rfl

theorem argsAt_of_16 {a : Addr} {V : BitVec 128} :
    bytesAt a rwPerm (bytesOf 16 V) ⊢ argsAt a (.own 1) rwPerm [V.extractLsb' 0 64, V.extractLsb' 64 64] := by
  rw [bytesOf_16]
  iintro H
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ _).1 $$ H
  simp only [argsAt, bytesOf_length]
  rw [ptsN_eq_bytes, ptsN_eq_bytes]
  iframe H1; iframe H2

/-- The low and high words of `V 0`, …, `V (n - 1)`. -/
def xw (V : Nat → BitVec 128) : Nat → List (BitVec 64)
  | 0 => []
  | n + 1 => xw V n ++ [(V n).extractLsb' 0 64, (V n).extractLsb' 64 64]

theorem xw_length (V : Nat → BitVec 128) : ∀ n, (xw V n).length = 2 * n
  | 0 => rfl
  | n + 1 => by simp [xw, xw_length V n]; omega

theorem argsAt_xw (V : Nat → BitVec 128) (n : Nat) (a b : Addr) (hb : b = a + BitVec.ofNat 64 (16 * n)) :
    argsAt a (.own 1) rwPerm (xw V n) ∗ bytesAt b rwPerm (bytesOf 16 (V n)) ⊢
      argsAt a (.own 1) rwPerm (xw V (n + 1)) := by
  iintro ⟨H1, H2⟩
  simp only [xw]
  iapply (argsAt_append _ _ _).2
  ihave H2 := argsAt_of_16 $$ H2
  rw [xw_length, show a + BitVec.ofNat 64 (8 * (2 * n)) = b by rw [hb]; congr 2; omega]
  iframe H1; iexact H2

theorem ext_lo (x : BitVec 512) : (x.extractLsb' 0 128).extractLsb' 0 64 = x.extractLsb' 0 64 := by
  ext i; simp

theorem argsAt4 {a : Addr} {v0 v1 v2 v3 : BitVec 64} :
    ptsN a (.own 1) rwPerm 8 v0 ∗ ptsN (a + 8) (.own 1) rwPerm 8 v1 ∗ ptsN (a + 16) (.own 1) rwPerm 8 v2 ∗
      ptsN (a + 24) (.own 1) rwPerm 8 v3 ⊢ argsAt a (.own 1) rwPerm [v0, v1, v2, v3] := by
  simp only [argsAt]
  rw [show a + 8 + 8 = a + 16 by bv_omega, show a + 16 + 8 = a + 24 by bv_omega]
  iintro ⟨H0, H1, H2, H3⟩; iframe H0 H1 H2 H3

variable [SafeJIT.Holds SafeJIT.X86.Sep.vfprintf_spec.Stmt]

/-- `fprintf`'s postcondition. -/
abbrev fpPost (sp : Addr) (Gr : Vector (BitVec 64) 16) (os : OS) (dqf : DFrac) (pf : Perm) (fs : List Byte)
    (dqo : DFrac) (po : Perm) (O : List (BitVec 64)) (ss : List StrR) : IP :=
  iprop(∃ os', ⌜SameFds os os'⌝ ∗ slots (sp - 1568) 196 ∗ osIs os' ∗
    (∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt Gr[7]! fd u af pos) ∗
    bytesQ Gr[6]! dqf pf (fs ++ [0]) ∗ argsAt (sp + 8) dqo po O ∗ strsAt ss ∗ bnAt eBn ∗ anyBytes eDig 780)

set_option maxHeartbeats 8000000 in
/-- `fprintf` from `0x40a5c6`: build the `va_list`, call `vfprintf` and return. -/
theorem fp_tail {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {os : OS} {fd u af : BitVec 32} {pos m : Nat} {dqf : DFrac} {pf : Perm}
    {fs : List Byte} {dqo : DFrac} {po : Perm} {R O args : List (BitVec 64)} {ss : List StrR} {pm : Perm}
    (hpr' : pm'.r = true) (hpf : pf.r = true) (hpo : po.r = true) (h0 : 0 ∉ fs)
    (hm : m < 2 ^ 64) (hfs : fs.length < 2 ^ 64) (hpm : pm.r = true)
    (hvaR : VaF R O fs ⟨16, 48, 0⟩ args) (hV : ∃ mr, FmtS fs args ss mr ∧ mr ≤ m)
    (hfp : Gr[7]! ≠ 0) (hout : OutFd os fd) (hsl : 1576 ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (hR : R.length = 22) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40a5c6#64)
    (h4 : (f .GPR)[4]! = sp - 216) (h7 : (f .GPR)[7]! = Gr[7]!) (h6 : (f .GPR)[6]! = Gr[6]!)
    (hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) :
    ⊢ textCode -∗ codeAt 0x40a570#64 fpCode -∗ □ fmtRo pm -∗ slots (sp - 1568) 168 -∗ word8 (sp - 224) -∗
      word8 (sp - 216) -∗ word8 (sp - 208) -∗ word8 (sp - 200) -∗ word8 (sp - 192) -∗
      argsAt (sp - 184) (.own 1) rwPerm R -∗ word8 (sp - 8) -∗ osIs os -∗ fileAt Gr[7]! fd u af pos -∗
      bytesQ Gr[6]! dqf pf (fs ++ [0]) -∗ argsAt (sp + 8) dqo po O -∗ strsAt ss -∗ bnAt eBn -∗
      anyBytes eDig 780 -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => fpPost sp Gr os dqf pf fs dqo po O ss) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Ht #Hc #HR Hs Hra H216 H208 H200 H192 HA H8 Hos HF HB HO HSs Hbn Hd Hr K
  xstep Hc
  xstep Hc
  ihave H208 := slots_any 1 _ $$ [H208]
  · iapply slots_of_word $$ H208
  ihave ⟨%bs, %hbl, H208⟩ := fp_any_open $$ H208
  obtain ⟨b1, b2, rfl, hb1, hb2⟩ : ∃ b1 b2 : List Byte, bs = b1 ++ b2 ∧ b1.length = 4 ∧ b2.length = 4 :=
    ⟨bs.take 4, bs.drop 4, (List.take_append_drop _ _).symm, by simp; omega, by simp; omega⟩
  ihave ⟨H208, H204⟩ := (bytesQ_append _ _ _).1 $$ H208
  rw [hb1, show sp - 208 + BitVec.ofNat 64 4 = sp - 204 by bv_omega]
  xstep Hc with H208 writes (bytesOf 4 (16#32))
  all_goals try (rw [h4, show sp - 216 + 8#64 = sp - 208 by bv_omega])
  · simpa using (huser 0 (by simp [hb1])).canonical
  · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [hb1])
  · simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp [hb1])
  · simpa [hb1] using writes_store (μ := μ) (a := sp - 208) (n := 4) 16#32
  · exact hdat.store hb1 (by decide) _
  · simp [hb1]
  ihave ⟨%w200, H200⟩ := H200
  rw [ptsN_eq_bytes 8 (sp - 200) w200]
  xstep Hc with H200 writes (bytesOf 8 (sp + 8))
  all_goals try (rw [h4, show sp - 216 + 16#64 = sp - 200 by bv_omega])
  all_goals try (rw [show sp - 216 + 224#64 = sp + 8 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc with H204 writes (bytesOf 4 (48#32))
  all_goals try (rw [h4, show sp - 216 + 12#64 = sp - 204 by bv_omega])
  · simpa using (huser 0 (by simp [hb2])).canonical
  · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [hb2])
  · simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp [hb2])
  · simpa [hb2] using writes_store (μ := μ) (a := sp - 204) (n := 4) 48#32
  · exact hdat.store hb2 (by decide) _
  · simp [hb2]
  ihave ⟨%w192, H192⟩ := H192
  rw [ptsN_eq_bytes 8 (sp - 192) w192]
  xstep Hc with H192 writes (bytesOf 8 (sp - 184))
  all_goals try (rw [h4, show sp - 216 + 24#64 = sp - 192 by bv_omega])
  all_goals try (rw [show sp - 216 + 32#64 = sp - 184 by bv_omega])
  all_goals try mside
  ihave ⟨%w224, Hra⟩ := Hra
  rw [ptsN_eq_bytes 8 (sp - 224) w224]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40a5f7#64 := ⟨_, rfl⟩
  xstep Hc with Hra writes (bytesOf 8 ra1)
  all_goals try rw [h4, show sp - 216 - 8 = sp - 224 by bv_omega]
  all_goals try (subst hra1; mside)
  have k4 : (f .GPR)[4]! = sp - 224 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; bv_omega
  have k2 : (f .GPR)[2]! = sp - 208 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h4]; bv_omega
  have k : ∀ j, j ≠ 0 → j ≠ 2 → j ≠ 4 → (f .GPR)[j]! = G0[j]! := by
    intro j j0 j2 j4; rw [hgpr]
    simp only [vector_set!_getElem!_ne _ _ _ _ j4.symm, vector_set!_getElem!_ne _ _ _ _ j0.symm,
      vector_set!_getElem!_ne _ _ _ _ j2.symm]
  have hal' : (f .GPR)[4]!.toNat % 16 = 8 := by rw [k4]; bv_omega
  have M := vfprintf_spec (E := E) (Φ := Φ) (os := os) (fd := fd) (u := u) (af := af) (pos := pos) (m := m)
    (dqf := dqf) (pf := pf) (fs := fs) (dqr := .own 1) (pr := rwPerm) (dqa := dqo) (pa := po)
    (rsa := sp - 184) (ov := sp + 8) (c := ⟨16, 48, 0⟩) (R := R) (O := O) (args := args) (ss := ss)
    (pm := pm) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl hal' ‹pf.r = true› rfl hpo h0 hm hfs hpm
    hvaR hV (by rw [k 7 (by decide) (by decide) (by decide), h7]; exact hfp) hout (by rw [k4]; bv_omega)
  rw [k4, k2, k 7 (by decide) (by decide) (by decide), k 6 (by decide) (by decide) (by decide), h7, h6,
    show sp - 224 - 1344 = sp - 1568 by bv_omega] at M
  ihave Hra : bytesQ (sp - 224) (.own 1) rwPerm (qword ra1) $$ [Hra]
  · rw [← bytesOf_qword]; iexact Hra
  iapply M $$ Ht HR Hs Hos HF HB [H208 H204 H200 H192 HA HO] HSs Hbn Hd Hra
  · unfold vaAt
    dsimp only
    isplitr; · ipureintro; simp [hR]
    rw [ptsN_eq_bytes, ptsN_eq_bytes, ptsN_eq_bytes, ptsN_eq_bytes,
      show sp - 208 + 4 = sp - 204 by bv_omega, show sp - 208 + 8 + 8 = sp - 192 by bv_omega,
      show sp - 208 + 8 = sp - 200 by bv_omega, show sp + 8 + BitVec.ofNat 64 (8 * 0) = sp + 8 by bv_omega]
    iframe
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%os', %c', %hs, Hs, Hos, HF, HB, HA, HSs, Hbn, Hd⟩ Hra
  rw [hra1] at hrip2
  have e4 : (f2 .GPR)[4]! = sp - 216 := by rw [h42]; bv_omega
  have ecs : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    have hi' := hi
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi'
    rw [hk2 i hi, k i (by omega) (by omega) (by omega), hcs i hi]
  clear hk2 h42 k hgpr
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc with Hr (v := ra)
  all_goals try (rw [e4, show sp - 216 + 216#64 = sp by bv_omega])
  all_goals try exact hdat.load8 hfit
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  ihave Hra : slots (sp - 224) 1 $$ [Hra]
  · rw [← bytesOf_qword]; iapply bytes_slots 1 _ _ (by simp [bytesOf_length]) $$ Hra
  unfold vaAt
  ihave ⟨%-, Hgp, Hfp, Hov, Hrs, HR, HO⟩ := HA
  rw [ptsN_eq_bytes 4 (sp - 208), ptsN_eq_bytes 4 (sp - 208 + 4)]
  ihave Hh : slots (sp - 208) 1 $$ [Hgp Hfp]
  · iapply bytes_slots 1 _ (bytesOf 4 (BitVec.ofNat 32 c'.gp) ++ bytesOf 4 (BitVec.ofNat 32 c'.fp))
      (by simp [bytesOf_length])
    iapply (bytesQ_append _ _ _).2
    rw [bytesOf_length]; iframe Hgp; iexact Hfp
  ihave Hov := slots_of_ptsN $$ Hov
  ihave Hrs := slots_of_ptsN $$ Hrs
  ihave HR := argsAt_slots R _ $$ HR
  rw [hR]
  ihave H216 := slots_of_word $$ H216
  ihave H8 := slots_of_word $$ H8
  ihave Hs := slots_cat 168 1 (by bv_omega) $$ Hs Hra
  ihave Hs := slots_cat 169 1 (by bv_omega) $$ Hs H216
  ihave Hs := slots_cat 170 1 (by bv_omega) $$ Hs Hh
  ihave Hs := slots_cat 171 1 (by bv_omega) $$ Hs Hov
  ihave Hs := slots_cat 172 1 (by bv_omega) $$ Hs Hrs
  ihave Hs := slots_cat 173 22 (by bv_omega) $$ Hs HR
  ihave Hs := slots_cat 195 1 (by bv_omega) $$ Hs H8
  iapply K $$ %f2 %⟨hcfg, hrip, ?_, ?_⟩ [Hs Hos HF HB HO HSs Hbn Hd] Hr
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [e4]; bv_omega
  · intro i hi
    have hi' := hi
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi'
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (by omega), ecs i hi]
  · iexists os'
    isplitr; · ipureintro; exact hs
    iframe

set_option maxHeartbeats 16000000 in
spec_holds fprintf_spec := by
  replace hrip : f .RIP = 0x40a570#64 := hrip
  have hva' : ∀ R : List (BitVec 64), R.length = 22 →
      (∀ i, 2 ≤ i → i < 6 → R.getD i 0 = (f .GPR)[[7, 6, 2, 1, 8, 9].getD i 0]!) →
      ((f .GPR)[0]!.setWidth 8 ≠ 0 → ∀ j, j < 8 → R.getD (6 + 2 * j) 0 = (f .ZMM)[j]!.extractLsb' 0 64) →
      VaF R O fs ⟨16, 48, 0⟩ args := fun R a b c => hva R ⟨a, b, c⟩
  clear hva
  generalize hZ : f .ZMM = Z at *
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #Ht #HR Hs Hos HF HB HO HSs Hbn Hd Hr K
  ihave #Hc := fp_code $$ Ht
  ihave ⟨Hs, H8, -⟩ := slots_pick (b := sp - 8) 195 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, HX⟩ := (slots_split (a := sp - 1568) (b := sp - 136) 179 16 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, H144, -⟩ := slots_pick (b := sp - 144) 178 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H152, -⟩ := slots_pick (b := sp - 152) 177 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H160, -⟩ := slots_pick (b := sp - 160) 176 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H168, -⟩ := slots_pick (b := sp - 168) 175 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H01⟩ := (slots_split (a := sp - 1568) (b := sp - 184) 173 2 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, H192, -⟩ := slots_pick (b := sp - 192) 172 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H200, -⟩ := slots_pick (b := sp - 200) 171 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H208, -⟩ := slots_pick (b := sp - 208) 170 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H216, -⟩ := slots_pick (b := sp - 216) 169 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, Hra, -⟩ := slots_pick (b := sp - 224) 168 0 rfl (by bv_omega) rfl $$ Hs
  xstep Hc
  have g4 : (f .GPR)[4]! = sp - 216 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [hsp]; bv_omega
  have g : ∀ j, j ≠ 4 → (f .GPR)[j]! = Gr[j]! := by
    intro j j4; rw [hgpr]; simp only [vector_set!_getElem!_ne _ _ _ _ j4.symm]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨%w, H168⟩ := H168
  rw [ptsN_eq_bytes 8 (sp - 168) w]
  xstep Hc with H168 writes (bytesOf 8 G1[2]!)
  all_goals try rw [g4, show sp - 216 + 48#64 = sp - 168 by bv_omega]
  all_goals try mside
  ihave ⟨%w, H160⟩ := H160
  rw [ptsN_eq_bytes 8 (sp - 160) w]
  xstep Hc with H160 writes (bytesOf 8 G1[1]!)
  all_goals try rw [g4, show sp - 216 + 56#64 = sp - 160 by bv_omega]
  all_goals try mside
  ihave ⟨%w, H152⟩ := H152
  rw [ptsN_eq_bytes 8 (sp - 152) w]
  xstep Hc with H152 writes (bytesOf 8 G1[8]!)
  all_goals try rw [g4, show sp - 216 + 64#64 = sp - 152 by bv_omega]
  all_goals try mside
  ihave ⟨%w, H144⟩ := H144
  rw [ptsN_eq_bytes 8 (sp - 144) w]
  xstep Hc with H144 writes (bytesOf 8 G1[9]!)
  all_goals try rw [g4, show sp - 216 + 72#64 = sp - 144 by bv_omega]
  all_goals try mside
  xstep Hc
  xstep Hc
  ihave ⟨%W, %hW, H01⟩ := slots_argsAt 2 _ $$ H01
  ihave H168 := ptsN_of_bytes $$ H168
  ihave H160 := ptsN_of_bytes $$ H160
  ihave H152 := ptsN_of_bytes $$ H152
  ihave H144 := ptsN_of_bytes $$ H144
  ihave HGW := argsAt4 $$ [H168 H160 H152 H144]
  · rw [show sp - 168 + 8 = sp - 160 by bv_omega, show sp - 168 + 16 = sp - 152 by bv_omega,
      show sp - 168 + 24 = sp - 144 by bv_omega]
    iframe H168 H160 H152 H144
  ihave HW := (argsAt_append _ _ _).2 $$ [H01 HGW]
  · rw [hW, show sp - 184 + BitVec.ofNat 64 (8 * 2) = sp - 168 by bv_omega]; iframe H01 HGW
  have hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rw [hgpr, g i (by omega)]
  obtain ⟨w0, w1, rfl⟩ : ∃ w0 w1, W = [w0, w1] := by
    rcases W with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> simp at hW; exact ⟨w0, w1, rfl⟩
  have hgw : ∀ (X : List (BitVec 64)), ∀ i, 2 ≤ i → i < 6 →
      (([w0, w1] ++ [G1[2]!, G1[1]!, G1[8]!, G1[9]!]) ++ X).getD i 0 = Gr[[7, 6, 2, 1, 8, 9].getD i 0]! := by
    intro X i h2 h6
    rw [g 2 (by decide), g 1 (by decide), g 8 (by decide), g 9 (by decide)]
    rcases (by omega : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl <;> rfl
  by_cases hz : G1[0]!.setWidth 8 = 0
  · rw [if_pos (by rw [hz]; decide)] at hrip
    ihave ⟨%X, %hX, HX⟩ := slots_argsAt 16 _ $$ HX
    ihave HA := (argsAt_append _ _ _).2 $$ [HW HX]
    · rw [show sp - 184 + BitVec.ofNat 64 (8 * ([w0, w1] ++ [G1[2]!, G1[1]!, G1[8]!, G1[9]!]).length) =
        sp - 136 by simp; bv_omega]; iframe HW HX
    have hvaR := hva' _ (by simp [hX]) (hgw X) (fun h => absurd (by rw [← g 0 (by decide)]; exact hz) h)
    iapply (fp_tail ‹pm'.r = true› ‹pf.r = true› ‹po.r = true› h0 hm hfs hpm hvaR hV hfp hout hsl hal
      (by simp [hX]) hcfg hrip (by rw [hgpr, g4]) (by rw [hgpr, g 7 (by decide)])
      (by rw [hgpr, g 6 (by decide)]) hcs) $$ Ht Hc HR Hs Hra H216 H208 H200 H192 HA H8 Hos HF HB HO
      HSs Hbn Hd Hr K
  · rw [if_neg (by revert hz; bv_decide)] at hrip
    ihave ⟨HX0, HX⟩ := (slots_split (a := sp - 136) (b := sp - 120) 2 14 (by bv_omega)).1 $$ HX
    ihave ⟨HX1, HX⟩ := (slots_split (a := sp - 120) (b := sp - 104) 2 12 (by bv_omega)).1 $$ HX
    ihave ⟨HX2, HX⟩ := (slots_split (a := sp - 104) (b := sp - 88) 2 10 (by bv_omega)).1 $$ HX
    ihave ⟨HX3, HX⟩ := (slots_split (a := sp - 88) (b := sp - 72) 2 8 (by bv_omega)).1 $$ HX
    ihave ⟨HX4, HX⟩ := (slots_split (a := sp - 72) (b := sp - 56) 2 6 (by bv_omega)).1 $$ HX
    ihave ⟨HX5, HX⟩ := (slots_split (a := sp - 56) (b := sp - 40) 2 4 (by bv_omega)).1 $$ HX
    ihave ⟨HX6, HX7⟩ := (slots_split (a := sp - 40) (b := sp - 24) 2 2 (by bv_omega)).1 $$ HX
    ihave ⟨%b0, %hb0, HX0⟩ := fp_any_open $$ [HX0]
    · iapply slots_any $$ HX0
    xstep Hc with HX0 writes (bytesOf 16 (Z[0]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 216 + 80#64 = sp - 136 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 136).toNat = sp.toNat - 136 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb0])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb0])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb0])
    · simpa [hb0] using writes_store (μ := μ) (a := sp - 136) (n := 16) (Z[0]!.extractLsb' 0 128)
    · exact hdat.store hb0 (by decide) _
    · simp [hb0]
    ihave ⟨%b1, %hb1, HX1⟩ := fp_any_open $$ [HX1]
    · iapply slots_any $$ HX1
    xstep Hc with HX1 writes (bytesOf 16 (Z[1]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 216 + 96#64 = sp - 120 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 120).toNat = sp.toNat - 120 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb1])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb1])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb1])
    · simpa [hb1] using writes_store (μ := μ) (a := sp - 120) (n := 16) (Z[1]!.extractLsb' 0 128)
    · exact hdat.store hb1 (by decide) _
    · simp [hb1]
    ihave ⟨%b2, %hb2, HX2⟩ := fp_any_open $$ [HX2]
    · iapply slots_any $$ HX2
    xstep Hc with HX2 writes (bytesOf 16 (Z[2]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 216 + 112#64 = sp - 104 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 104).toNat = sp.toNat - 104 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb2])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb2])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb2])
    · simpa [hb2] using writes_store (μ := μ) (a := sp - 104) (n := 16) (Z[2]!.extractLsb' 0 128)
    · exact hdat.store hb2 (by decide) _
    · simp [hb2]
    ihave ⟨%b3, %hb3, HX3⟩ := fp_any_open $$ [HX3]
    · iapply slots_any $$ HX3
    xstep Hc with HX3 writes (bytesOf 16 (Z[3]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 216 + 128#64 = sp - 88 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 88).toNat = sp.toNat - 88 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb3])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb3])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb3])
    · simpa [hb3] using writes_store (μ := μ) (a := sp - 88) (n := 16) (Z[3]!.extractLsb' 0 128)
    · exact hdat.store hb3 (by decide) _
    · simp [hb3]
    ihave ⟨%b4, %hb4, HX4⟩ := fp_any_open $$ [HX4]
    · iapply slots_any $$ HX4
    xstep Hc with HX4 writes (bytesOf 16 (Z[4]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 216 + 144#64 = sp - 72 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 72).toNat = sp.toNat - 72 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb4])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb4])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb4])
    · simpa [hb4] using writes_store (μ := μ) (a := sp - 72) (n := 16) (Z[4]!.extractLsb' 0 128)
    · exact hdat.store hb4 (by decide) _
    · simp [hb4]
    ihave ⟨%b5, %hb5, HX5⟩ := fp_any_open $$ [HX5]
    · iapply slots_any $$ HX5
    xstep Hc with HX5 writes (bytesOf 16 (Z[5]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 216 + 160#64 = sp - 56 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 56).toNat = sp.toNat - 56 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb5])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb5])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb5])
    · simpa [hb5] using writes_store (μ := μ) (a := sp - 56) (n := 16) (Z[5]!.extractLsb' 0 128)
    · exact hdat.store hb5 (by decide) _
    · simp [hb5]
    ihave ⟨%b6, %hb6, HX6⟩ := fp_any_open $$ [HX6]
    · iapply slots_any $$ HX6
    xstep Hc with HX6 writes (bytesOf 16 (Z[6]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 216 + 176#64 = sp - 40 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 40).toNat = sp.toNat - 40 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb6])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb6])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb6])
    · simpa [hb6] using writes_store (μ := μ) (a := sp - 40) (n := 16) (Z[6]!.extractLsb' 0 128)
    · exact hdat.store hb6 (by decide) _
    · simp [hb6]
    ihave ⟨%b7, %hb7, HX7⟩ := fp_any_open $$ [HX7]
    · iapply slots_any $$ HX7
    xstep Hc with HX7 writes (bytesOf 16 (Z[7]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 216 + 192#64 = sp - 24 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 24).toNat = sp.toNat - 24 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb7])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb7])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb7])
    · simpa [hb7] using writes_store (μ := μ) (a := sp - 24) (n := 16) (Z[7]!.extractLsb' 0 128)
    · exact hdat.store hb7 (by decide) _
    · simp [hb7]
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 0 (sp - 136) (sp - 136) (by simp) $$ [HX0]
    · isplitr; · simp only [xw, argsAt]; iempintro
      iexact HX0
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 1 (sp - 136) (sp - 120) (by bv_omega) $$ [HX HX1]
    · iframe HX; iexact HX1
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 2 (sp - 136) (sp - 104) (by bv_omega) $$ [HX HX2]
    · iframe HX; iexact HX2
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 3 (sp - 136) (sp - 88) (by bv_omega) $$ [HX HX3]
    · iframe HX; iexact HX3
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 4 (sp - 136) (sp - 72) (by bv_omega) $$ [HX HX4]
    · iframe HX; iexact HX4
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 5 (sp - 136) (sp - 56) (by bv_omega) $$ [HX HX5]
    · iframe HX; iexact HX5
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 6 (sp - 136) (sp - 40) (by bv_omega) $$ [HX HX6]
    · iframe HX; iexact HX6
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 7 (sp - 136) (sp - 24) (by bv_omega) $$ [HX HX7]
    · iframe HX; iexact HX7
    ihave HA := (argsAt_append _ _ _).2 $$ [HW HX]
    · rw [show sp - 184 + BitVec.ofNat 64 (8 * ([w0, w1] ++ [G1[2]!, G1[1]!, G1[8]!, G1[9]!]).length) =
        sp - 136 by simp; bv_omega]; iframe HW HX
    have hvaR := hva' ([w0, w1] ++ [G1[2]!, G1[1]!, G1[8]!, G1[9]!] ++ xw (fun j => Z[j]!.extractLsb' 0 128) 8) (by simp [xw_length]) (hgw _) (fun _ j hj => by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [xw, ext_lo])
    iapply (fp_tail ‹pm'.r = true› ‹pf.r = true› ‹po.r = true› h0 hm hfs hpm hvaR hV hfp hout hsl hal
      (by simp [xw_length]) hcfg hrip (by rw [hgpr, g4]) (by rw [hgpr, g 7 (by decide)])
      (by rw [hgpr, g 6 (by decide)]) (fun i hi => by
        simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
        rw [hgpr, g i (by omega)])) $$ Ht Hc HR Hs Hra H216 H208 H200
      H192 HA H8 Hos HF HB HO HSs Hbn Hd Hr K

end SafeJIT.X86.Sep
