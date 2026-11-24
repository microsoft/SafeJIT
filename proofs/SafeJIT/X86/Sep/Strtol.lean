/-
The wrappers `strtoull` (`0x40b570`), `strtol` (`0x40b5b0`) and `atoi` (`0x40b620`) of
`parse_int` in the separation logic.  Each reserves 16 bytes of stack for `*neg`
(`sp - 8`) and `*ovf` (`sp - 4`), calls `parse_int` and reads the flags back; `strtol`
and `atoi` may also write `errno`.  Only safety is specified.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.StrtolParse

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `strtoull`, `0x40b570`–`0x40b5a2`. -/
def strtoullCode : List Byte :=
  [0x48, 0x83, 0xec, 0x10, 0x49, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0x48, 0x8d, 0x4c, 0x24, 0x08,
   0x4c, 0x8d, 0x4c, 0x24, 0x0c, 0xe8, 0x26, 0xf9, 0xff, 0xff, 0x8b, 0x4c, 0x24, 0x08, 0x85, 0xc9,
   0x74, 0x0b, 0x8b, 0x54, 0x24, 0x0c, 0x85, 0xd2, 0x75, 0x03, 0x48, 0xf7, 0xd8, 0x48, 0x83, 0xc4,
   0x10, 0xc3]

/-- The bytes of `strtol`, `0x40b5b0`–`0x40b619`. -/
def strtolCode : List Byte :=
  [0x49, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x48, 0x83, 0xec, 0x10, 0x4c, 0x8d,
   0x4c, 0x24, 0x0c, 0x48, 0x8d, 0x4c, 0x24, 0x08, 0xe8, 0xe3, 0xf8, 0xff, 0xff, 0x8b, 0x54, 0x24,
   0x08, 0x85, 0xd2, 0x75, 0x0b, 0x48, 0x85, 0xc0, 0x78, 0x26, 0x48, 0x83, 0xc4, 0x10, 0xc3, 0x90,
   0x48, 0xba, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x48, 0x39, 0xd0, 0x74, 0xeb, 0x48,
   0xf7, 0xd8, 0x48, 0x83, 0xc4, 0x10, 0xc3, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xc7, 0x05, 0x7a, 0xcc, 0x03, 0x00, 0x22, 0x00, 0x00, 0x00, 0x48, 0x83, 0xc4, 0x10, 0x48, 0xb8,
   0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f, 0xc3]

/-- The bytes of `atoi`, `0x40b620`–`0x40b698`. -/
def atoiCode : List Byte :=
  [0x48, 0x83, 0xec, 0x10, 0xba, 0x0a, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x49, 0xb8, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x80, 0x4c, 0x8d, 0x4c, 0x24, 0x0c, 0x48, 0x8d, 0x4c, 0x24, 0x08, 0xe8,
   0x6c, 0xf8, 0xff, 0xff, 0x8b, 0x54, 0x24, 0x08, 0x85, 0xd2, 0x75, 0x14, 0x48, 0x85, 0xc0, 0x78,
   0x2f, 0x48, 0x83, 0xc4, 0x10, 0xc3, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x48, 0xba, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x48, 0x39, 0xd0, 0x74, 0x25, 0xf7,
   0xd8, 0x48, 0x83, 0xc4, 0x10, 0xc3, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xc7, 0x05, 0xfa, 0xcb, 0x03, 0x00, 0x22, 0x00, 0x00, 0x00, 0xb8, 0xff, 0xff, 0xff, 0xff, 0x48,
   0x83, 0xc4, 0x10, 0xc3, 0x31, 0xc0, 0xeb, 0xb9]

variable [G : EngineGS]

theorem strtoull_code : textCode ⊢ codeAt 0x40b570#64 strtoullCode := textCode_code (by decide +kernel)
theorem strtol_code : textCode ⊢ codeAt 0x40b5b0#64 strtolCode := textCode_code (by decide +kernel)
theorem atoi_code : textCode ⊢ codeAt 0x40b620#64 atoiCode := textCode_code (by decide +kernel)

/-- The `add $0x10,%rsp; ret` epilogues of the wrappers. -/
abbrev wTails : List Addr := [0x40b59d#64, 0x40b5da#64, 0x40b5f2#64, 0x40b651#64, 0x40b671#64, 0x40b68f#64]

theorem w_tail_code {pc : Addr} (hpc : pc ∈ wTails) :
    textCode ⊢ codeAt pc [0x48, 0x83, 0xc4, 0x10, 0xc3] := by
  simp only [wTails, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact textCode_code (by decide +kernel)

theorem cs_set {G G0 : Vector (BitVec 64) 16} {j : Nat} {v : BitVec 64}
    (h : ∀ i ∈ calleeSaved, G[i]! = G0[i]!) (hj : j ∉ calleeSaved := by decide) :
    ∀ i ∈ calleeSaved, (G.set! j v)[i]! = G0[i]! := by
  intro i hi
  rw [vector_set!_getElem!_ne _ _ _ _ (by intro e; subst e; exact hj hi)]
  exact h i hi

set_option hygiene false in
/-- `∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!` from `hgpr` and `h`. -/
macro "csk" h:term : tactic => `(tactic| (
  rw [hgpr]; repeat (first | refine cs_set ?_ | exact $h)))

theorem endOut_null : ⊢ endOut (0 : Addr) := by
  iapply (or_intro_l (Q := iprop(⌜(0 : Addr).toNat % 8 = 0⌝ ∗ word8 (0 : Addr))))
  ipureintro; rfl

/-- Split the wrapper's 48 bytes of stack: `parse_int`'s 24, the return-address slot,
a spare slot and `*neg`, `*ovf`. -/
theorem w_open (sp : Addr) :
    ⊢ slots (sp - 48) 6 -∗ slots (sp - 48) 3 ∗ slots (sp - 24) 1 ∗ slots (sp - 16) 1 ∗
      word4 (sp - 8) ∗ word4 (sp - 4) := by
  iintro Hs
  ihave ⟨Ha, Hb⟩ := (slots_split (b := sp - 24) 3 3 (by bv_omega)).1 $$ Hs
  ihave ⟨H3, Hb⟩ := (slots_split (b := sp - 16) 1 2 (by bv_omega)).1 $$ Hb
  ihave ⟨H4, ⟨%w, H5⟩, -⟩ := slots_pick (b := sp - 8) 1 0 rfl (by bv_omega) rfl $$ Hb
  ihave H5 : word8 (sp - 8) $$ [H5]
  · iexists w; iexact H5
  ihave ⟨Hn, Ho⟩ := (word8_split (sp - 8)).1 $$ H5
  rw [show sp - 8 + 4 = sp - 4 by bv_omega]
  isplitl [Ha]; · iexact Ha
  isplitl [H3]; · iexact H3
  isplitl [H4]; · iexact H4
  isplitl [Hn]; · iexact Hn
  iexact Ho

theorem w_close (sp : Addr) {r : BitVec 64} :
    ⊢ slots (sp - 48) 3 -∗ bytesAt (sp - 24) rwPerm (qword r) -∗ slots (sp - 16) 1 -∗
      word4 (sp - 8) -∗ word4 (sp - 4) -∗ slots (sp - 48) 6 := by
  iintro Ha H3 H4 Hn Ho
  rw [show sp - 4 = sp - 8 + 4 by bv_omega]
  ihave ⟨%w, H5⟩ := (word8_split (sp - 8)).2 $$ [Hn Ho]
  · isplitl [Hn]; · iexact Hn
    iexact Ho
  ihave H5 := slots_of_ptsN $$ H5
  ihave H3 := p_slot_of_qword $$ H3
  ihave Hb := slots_cat (b := sp - 8) 1 1 (by bv_omega) $$ H4 H5
  ihave Hb := slots_cat (b := sp - 16) 1 2 (by bv_omega) $$ H3 Hb
  iapply (slots_cat (b := sp - 24) 3 3 (by bv_omega)) $$ Ha Hb

theorem w_ret_code : textCode ⊢ codeAt 0x40b618#64 [0xc3] := textCode_code (by decide +kernel)

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}

set_option maxHeartbeats 4000000 in
/-- `add $0x10,%rsp; ret`. -/
theorem w_tail (hpr' : pm'.r = true) {G0 : Vector (BitVec 64) 16} {P : IP} {f : Regs} {pc : Addr}
    (hpc : pc ∈ wTails) (hcfg : Cfg f) (hrip : f .RIP = pc) (h4 : (f .GPR)[4]! = G0[4]! - 16)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) :
    ⊢ textCode -∗ P -∗ bytesQ G0[4]! dq' pm' (qword ra) -∗
      retK E Φ G0[4]! ra dq' pm' G0 (fun _ => P) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Ht HP Hr K
  ihave #Hc := w_tail_code hpc $$ Ht
  generalize hG : f .GPR = Gr at *
  simp only [wTails, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · xstep Hc
    have h4' : (f .GPR)[4]! = G0[4]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self] <;> rw [h4] <;> bv_omega
    have hk' : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by csk hk
    generalize hG2 : f .GPR = G2 at *
    xstep Hc with Hr (v := ra)
    all_goals try sload h4'
    iapply K $$ %f %⟨hcfg, hrip, ?_, ?_⟩ HP Hr
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self] <;> rw [h4']
    · csk hk'

set_option maxHeartbeats 4000000 in
/-- The `ret` at `0x40b618` (`strtol`'s overflow path). -/
theorem w_ret (hpr' : pm'.r = true) {G0 : Vector (BitVec 64) 16} {P : IP} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40b618#64) (h4 : (f .GPR)[4]! = G0[4]!)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) :
    ⊢ textCode -∗ P -∗ bytesQ G0[4]! dq' pm' (qword ra) -∗
      retK E Φ G0[4]! ra dq' pm' G0 (fun _ => P) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Ht HP Hr K
  ihave #Hc := w_ret_code $$ Ht
  generalize hG : f .GPR = Gr at *
  xstep Hc with Hr (v := ra)
  all_goals try sload h4
  iapply K $$ %f %⟨hcfg, hrip, ?_, ?_⟩ HP Hr
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self] <;> rw [h4]
  · csk hk


/-- Reassemble the frame and return. -/
theorem w_fin {G0 : Vector (BitVec 64) 16} {f : Regs} {r : Addr} {wn wo : BitVec (8 * 4)} {R : IP}
    (T : ∀ P : IP, ⊢ textCode -∗ P -∗ bytesQ G0[4]! dq' pm' (qword ra) -∗
      retK E Φ G0[4]! ra dq' pm' G0 (fun _ => P) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}) :
    ⊢ textCode -∗ slots (G0[4]! - 48) 3 -∗ bytesAt (G0[4]! - 24) rwPerm (qword r) -∗
      slots (G0[4]! - 16) 1 -∗ bytesAt (G0[4]! - 8) rwPerm (bytesOf 4 wn) -∗
      bytesAt (G0[4]! - 4) rwPerm (bytesOf 4 wo) -∗ errno -∗ R -∗ bytesQ G0[4]! dq' pm' (qword ra) -∗
      retK E Φ G0[4]! ra dq' pm' G0 (fun _ => iprop(slots (G0[4]! - 48) 6 ∗ errno ∗ R)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Ht Ha H3 H4 Hn Ho Herr HR Hr K
  iapply T $$ Ht [Ha H3 H4 Hn Ho Herr HR] Hr K
  isplitl [Ha H3 H4 Hn Ho]
  · iapply w_close G0[4]! $$ Ha H3 H4 [Hn] [Ho]
    · iexists wn; rw [ptsN_eq_bytes]; iexact Hn
    · iexists wo; rw [ptsN_eq_bytes]; iexact Ho
  isplitl [Herr]; · iexact Herr
  iexact HR

end

variable [SafeJIT.Holds SafeJIT.X86.Sep.parse_int_spec.Stmt]

set_option hygiene false in
/-- Return through an `add $0x10,%rsp; ret` epilogue. -/
macro "wfin" : tactic => `(tactic|
  iapply w_fin (fun _ => w_tail hpr' (by decide) hcfg hrip (by kept g4) (by csk gk)) $$
    Ht Ha H3 H4 Hn Ho Herr HR Hr K)

set_option maxHeartbeats 8000000 in
spec_holds strtoull_spec := by
  replace hrip : f .RIP = 0x40b570#64 := hrip
  generalize hG : f .GPR = G0 at *
  iintro #Ht Hs Herr HE HS Hr K
  ihave #Hc := strtoull_code $$ Ht
  ihave ⟨Ha, H3, H4, Hn, Ho⟩ := w_open G0[4]! $$ Hs
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ H3
  rw [ptsN_eq_bytes 8 (G0[4]! - 24) w3]
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40b58a#64 := ⟨_, rfl⟩
  have hs : (f .GPR)[4]! = G0[4]! - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      bv_omega
  xstep Hc with H3 writes (bytesOf 8 ra1)
  all_goals try (subst hra1; pside hs)
  rw [bytesOf_qword ra1]
  have ck : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by csk (fun _ _ => rfl)
  have c4 : (f .GPR)[4]! = G0[4]! - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self] <;> bv_omega
  have c1 : (f .GPR)[1]! = G0[4]! - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      bv_omega
  have c9 : (f .GPR)[9]! = G0[4]! - 4 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      bv_omega
  have c6 : (f .GPR)[6]! = G0[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have c7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := parse_int_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (dq := dq) (ps := ps) (str := str) hcfg hrip rfl hr
  rw [c4, c1, c9, c6, c7] at M
  ihave Ha := slots_mv (b := G0[4]! - 24 - 24) (by bv_omega) $$ Ha
  iapply M $$ Ht Ha Herr HE Hn Ho HS H3
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Ha, Herr, HE, Hn, Ho, HS⟩ H3
  subst hra1
  have g4 : (f2 .GPR)[4]! = G0[4]! - 16 := by rw [h42]; bv_omega
  have gk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (ck i hi)
  clear M
  ihave Ha := slots_mv (b := G0[4]! - 48) (by bv_omega) $$ Ha
  clear hk2 ck h42 hgpr hrip c1 c4 c6 c7 c9 hs hcfg
  icases Hn with ⟨%wn, Hn⟩
  icases Ho with ⟨%wo, Ho⟩
  rw [ptsN_eq_bytes 4 _ wn, ptsN_eq_bytes 4 _ wo]
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc with Hn (v := wn)
  all_goals try wside g4
  ihave HR : iprop(endIn G0[6]! G0[7]! str.length ∗ bytesQ G0[7]! dq ps (str ++ [0])) $$ [HE HS]
  · isplitl [HE]; · iexact HE
    iexact HS
  xstep Hc
  xstep Hc
  split at hrip
  · wfin
  xstep Hc with Ho (v := wo)
  all_goals try wside g4
  xstep Hc
  xstep Hc
  split at hrip
  · wfin
  xstep Hc
  wfin

set_option maxHeartbeats 8000000 in
spec_holds strtol_spec := by
  replace hrip : f .RIP = 0x40b5b0#64 := hrip
  generalize hG : f .GPR = G0 at *
  iintro #Ht Hs Herr HE HS Hr K
  ihave #Hc := strtol_code $$ Ht
  ihave ⟨Ha, H3, H4, Hn, Ho⟩ := w_open G0[4]! $$ Hs
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ H3
  rw [ptsN_eq_bytes 8 (G0[4]! - 24) w3]
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40b5cd#64 := ⟨_, rfl⟩
  have hs : (f .GPR)[4]! = G0[4]! - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      bv_omega
  xstep Hc with H3 writes (bytesOf 8 ra1)
  all_goals try (subst hra1; pside hs)
  rw [bytesOf_qword ra1]
  have ck : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by csk (fun _ _ => rfl)
  have c4 : (f .GPR)[4]! = G0[4]! - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self] <;> bv_omega
  have c1 : (f .GPR)[1]! = G0[4]! - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      bv_omega
  have c9 : (f .GPR)[9]! = G0[4]! - 4 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      bv_omega
  have c6 : (f .GPR)[6]! = G0[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have c7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := parse_int_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (dq := dq) (ps := ps) (str := str) hcfg hrip rfl hr
  rw [c4, c1, c9, c6, c7] at M
  ihave Ha := slots_mv (b := G0[4]! - 24 - 24) (by bv_omega) $$ Ha
  iapply M $$ Ht Ha Herr HE Hn Ho HS H3
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Ha, Herr, HE, Hn, Ho, HS⟩ H3
  subst hra1
  have g4 : (f2 .GPR)[4]! = G0[4]! - 16 := by rw [h42]; bv_omega
  have gk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (ck i hi)
  clear M
  ihave Ha := slots_mv (b := G0[4]! - 48) (by bv_omega) $$ Ha
  clear hk2 ck h42 hgpr hrip c1 c4 c6 c7 c9 hs hcfg
  icases Hn with ⟨%wn, Hn⟩
  icases Ho with ⟨%wo, Ho⟩
  rw [ptsN_eq_bytes 4 _ wn, ptsN_eq_bytes 4 _ wo]
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc with Hn (v := wn)
  all_goals try wside g4
  ihave HR : iprop(endIn G0[6]! G0[7]! str.length ∗ bytesQ G0[7]! dq ps (str ++ [0])) $$ [HE HS]
  · isplitl [HE]; · iexact HE
    iexact HS
  xstep Hc
  xstep Hc
  split at hrip
  · xstep Hc
    xstep Hc
    xstep Hc
    split at hrip
    · wfin
    xstep Hc
    wfin
  xstep Hc
  xstep Hc
  split at hrip
  · ihave He := st_errno_open $$ Herr
    icases He with ⟨%e, He⟩
    xstep Hc with He writes (bytesOf 4 0x22#32)
    · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp)
    · simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp)
    · exact writes_store _
    · exact hdat.store (n := 4) (by simp) (by decide) _
    ihave Herr := st_errno_intro $$ He
    xstep Hc
    xstep Hc
    have h4 : (f2 .GPR)[4]! = G0[4]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        (try rw [g4]) <;> bv_omega
    iapply w_fin (fun _ => w_ret hpr' hcfg hrip h4 (by csk gk)) $$ Ht Ha H3 H4 Hn Ho Herr HR Hr K
  wfin

set_option maxHeartbeats 8000000 in
spec_holds atoi_spec := by
  replace hrip : f .RIP = 0x40b620#64 := hrip
  generalize hG : f .GPR = G0 at *
  iintro #Ht Hs Herr HS Hr K
  ihave #Hc := atoi_code $$ Ht
  ihave ⟨Ha, H3, H4, Hn, Ho⟩ := w_open G0[4]! $$ Hs
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ H3
  rw [ptsN_eq_bytes 8 (G0[4]! - 24) w3]
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40b644#64 := ⟨_, rfl⟩
  have hs : (f .GPR)[4]! = G0[4]! - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      bv_omega
  xstep Hc with H3 writes (bytesOf 8 ra1)
  all_goals try (subst hra1; pside hs)
  rw [bytesOf_qword ra1]
  have ck : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by csk (fun _ _ => rfl)
  have c4 : (f .GPR)[4]! = G0[4]! - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self] <;> bv_omega
  have c1 : (f .GPR)[1]! = G0[4]! - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      bv_omega
  have c9 : (f .GPR)[9]! = G0[4]! - 4 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      bv_omega
  have c6 : (f .GPR)[6]! = 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rfl
  have c7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := parse_int_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (dq := dq) (ps := ps) (str := str) hcfg hrip rfl hr
  rw [c4, c1, c9, c6, c7] at M
  ihave Ha := slots_mv (b := G0[4]! - 24 - 24) (by bv_omega) $$ Ha
  ihave HE := endOut_null
  iapply M $$ Ht Ha Herr HE Hn Ho HS H3
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Ha, Herr, -, Hn, Ho, HR⟩ H3
  subst hra1
  have g4 : (f2 .GPR)[4]! = G0[4]! - 16 := by rw [h42]; bv_omega
  have gk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (ck i hi)
  clear M
  ihave Ha := slots_mv (b := G0[4]! - 48) (by bv_omega) $$ Ha
  clear hk2 ck h42 hgpr hrip c1 c4 c6 c7 c9 hs hcfg
  icases Hn with ⟨%wn, Hn⟩
  icases Ho with ⟨%wo, Ho⟩
  rw [ptsN_eq_bytes 4 _ wn, ptsN_eq_bytes 4 _ wo]
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc with Hn (v := wn)
  all_goals try wside g4
  xstep Hc
  xstep Hc
  split at hrip
  · xstep Hc
    xstep Hc
    xstep Hc
    split at hrip
    · xstep Hc
      xstep Hc
      wfin
    xstep Hc
    wfin
  xstep Hc
  xstep Hc
  split at hrip
  · ihave He := st_errno_open $$ Herr
    icases He with ⟨%e, He⟩
    xstep Hc with He writes (bytesOf 4 0x22#32)
    · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp)
    · simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp)
    · exact writes_store _
    · exact hdat.store (n := 4) (by simp) (by decide) _
    ihave Herr := st_errno_intro $$ He
    xstep Hc
    wfin
  wfin

end SafeJIT.X86.Sep
