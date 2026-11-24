/-
`strtod`'s prefix parsing: the `"infinity"` match and the hex/decimal dispatch.
-/
import SafeJIT.X86.Sep.StrtodHex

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
variable {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}
  {Gr : Vector (BitVec 64) 16} {s e : Addr} {dq : DFrac} {ps : Perm} {str : List Byte}

variable [SafeJIT.Holds SafeJIT.X86.Sep.make_double_spec.Stmt]

set_option hygiene false in
/-- A register fact, through zero or more steps. -/
macro "sd_q" h:term : tactic => `(tactic| first | (sd_r; done) | (sd_r; exact $h) | (rw [hgpr]; exact $h) | exact $h)

set_option maxHeartbeats 8000000 in
/-- `0x40b0ae`: `"infinity"` matched; `*end = s + i + 8`, then the tail call. -/
theorem sd_a4e (hpr' : pm'.r = true) {ds : List Byte} (hl : ds.length = 801)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40b0ae#64) {i : Nat} (hi : i + 8 ≤ str.length)
    (h0 : (f .GPR)[0]! = s + BitVec.ofNat 64 i) (h8 : (f .GPR)[8]! = e)
    (h4 : (f .GPR)[4]! = sp - 40) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x40b040#64 strtodCode -∗ textCode -∗
      sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ bytesQ s dq ps (str ++ [0]) -∗ endOut e -∗
      bytesAt 0x447f60#64 rwPerm ds -∗ errno -∗ bnAt 0x447d40#64 -∗
      bnAt 0x447b20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht HF Hs Hr HS HE Hd He HN HM K
  xstep Hc; xstep Hc
  split at hrip
  · rename_i h
    have he : e = 0 := h8 ▸ sd_ofBool_beq_eq h
    iclear HE
    iapply (sd_t71 hpr' hcfg _ (.inl rfl) hrip (by sd_r) (by sd_r)) $$
      Hc Ht HF Hs Hr [HS Hd] He HN HM K
    unfold sdP; iframe HS; isplitr
    · ileft; ipureintro; exact he
    · iexists ds; iframe Hd; ipureintro; exact hl
  · icases HE with (%he | ⟨%ha, %w, Hw⟩)
    · rename_i h
      exfalso; apply h; rw [h8, he]; rfl
    xstep Hc
    rw [ptsN_eq_bytes]
    have hv : G0[0]! + 8#64 = s + BitVec.ofNat 64 (i + 8) := by rw [h0]; exact sd_adv s i 8
    xstep Hc with Hw writes (bytesOf 8 (s + BitVec.ofNat 64 (i + 8)))
    all_goals try rw [h8]
    all_goals try rw [hv]
    all_goals try mside
    ihave Hw := ptsN_of_bytes $$ Hw
    iapply (sd_t71 hpr' hcfg _ (.inl rfl) hrip (by sd_r) (by sd_r)) $$
      Hc Ht HF Hs Hr [HS Hd Hw] He HN HM K
    unfold sdP; iframe HS; isplitl [Hw]
    · iright; isplitr
      · ipureintro; exact ha
      iexists (i + 8); isplitr
      · ipureintro; exact hi
      · iexact Hw
    · iexists ds; iframe Hd; ipureintro; exact hl

variable [SafeJIT.Holds SafeJIT.X86.Sep.bn_set_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_muladd_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.bn_mulpow_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_shl_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.bn_shr1_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_bitlen_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.bn_cmp_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_sub_spec.Stmt]

/-- The prefix parser at `pc` with `rax = s + i` (`ds` is the untouched `dig` buffer). -/
abbrev sdPreL (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (s e : Addr) (dq : DFrac) (ps : Perm) (str : List Byte)
    (ds : List Byte) (pc : Addr) (i : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = pc →
    (f .GPR)[0]! = s + BitVec.ofNat 64 i → (f .GPR)[7]! = s → (f .GPR)[8]! = e →
    (f .GPR)[4]! = sp - 40 → (f .GPR)[15]! = Gr[15]! →
    ⊢ codeAt 0x40b040#64 strtodCode -∗ textCode -∗
      sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ bytesQ s dq ps (str ++ [0]) -∗ endOut e -∗
      bytesAt 0x447f60#64 rwPerm ds -∗ errno -∗ bnAt 0x447d40#64 -∗
      bnAt 0x447b20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

set_option maxHeartbeats 8000000 in
/-- `0x40b0e1`: start the decimal loop. -/
theorem sd_a81 (hpr' : pm'.r = true) (hr : ps.r = true) {ds : List Byte} (hl : ds.length = 801)
    {i : Nat} (hi : i ≤ str.length) :
    sdPreL E Φ sp ra dq' pm' Gr s e dq ps str ds 0x40b0e1#64 i := by
  intro f hcfg hrip h0 h7 h8 h4 h15
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht HF Hs Hr HS HE Hd He HN HM K
  xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
  iapply (sd_dec hpr' hr i hi ds 0 hl (by omega) (fun h => absurd h (Nat.lt_irrefl 0)) f hcfg
    hrip (by sd_r; exact h0) (by sd_r; exact h7) (by sd_r; exact h8) (by sd_r)
    (by sd_r) (by sd_r)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- `0x40b0d8`: `'0'` and the hex prefix check. -/
theorem sd_a78 (hpr' : pm'.r = true) (hr : ps.r = true) {ds : List Byte} (hl : ds.length = 801)
    {i : Nat} (hi : i ≤ str.length) :
    sdPreL E Φ sp ra dq' pm' Gr s e dq ps str ds 0x40b0d8#64 i := by
  intro f hcfg hrip h0 h7 h8 h4 h15
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht HF Hs Hr HS HE Hd He HN HM K
  xstep Hc with HS (v := (str ++ [0]).getD i 0)
  all_goals try rw [h0]
  · exact (huser i (by simp; omega)).canonical
  · exact hdat.load1 (by simp; omega)
  · exact hdat.readable hfit hr (by simp; omega)
  xstep Hc
  split at hrip
  · rename_i h
    have hc : (str ++ [0]).getD i 0 ≠ 0 := by
      intro hz; rw [hz] at h; revert h; decide
    have hi1 := sd_nz hi hc
    have ha1 : G0[0]! + 1#64 = s + BitVec.ofNat 64 (i + 1) := by rw [h0]; exact sd_adv s i 1
    xstep Hc with HS (v := (str ++ [0]).getD (i + 1) 0)
    all_goals try rw [ha1]
    · exact (huser (i + 1) (by simp; omega)).canonical
    · exact hdat.load1 (by simp; omega)
    · exact hdat.readable hfit hr (by simp; omega)
    have k2 : gpr32 f 2 = ((str ++ [0]).getD (i + 1) 0).setWidth 32 := by
      simp only [gpr32]; sd_r; simp
    xstep Hc
    rw [k2] at hgpr
    xstep Hc; xstep Hc
    split at hrip
    · iapply (sd_a81 hpr' hr hl hi f hcfg hrip (by sd_q h0) (by sd_q h7)
        (by sd_q h8) (by sd_q h4) (by sd_q h15)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K
    rename_i h2
    have hc2 : (str ++ [0]).getD (i + 1) 0 ≠ 0 := by
      intro hz; rw [hz] at h2; revert h2; decide
    have hi2 := sd_nz hi1 hc2
    have ha2 : G0[0]! + 2#64 = s + BitVec.ofNat 64 (i + 2) := by rw [h0]; exact sd_adv s i 2
    xstep Hc with HS (v := (str ++ [0]).getD (i + 2) 0)
    all_goals try rw [ha2]
    · exact (huser (i + 2) (by simp; omega)).canonical
    · exact hdat.load1 (by simp; omega)
    · exact hdat.readable hfit hr (by simp; omega)
    xstep Hc; xstep Hc; xstep Hc
    split at hrip
    · iapply (sd_a81 hpr' hr hl hi f hcfg hrip (by sd_q h0) (by sd_q h7)
        (by sd_q h8) (by sd_q h4) (by sd_q h15)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K
    xstep Hc; xstep Hc; xstep Hc
    split at hrip
    · iapply (sd_a81 hpr' hr hl hi f hcfg hrip (by sd_q h0) (by sd_q h7)
        (by sd_q h8) (by sd_q h4) (by sd_q h15)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K
    xstep Hc; xstep Hc; xstep Hc; xstep Hc
    iapply (sd_hex hpr' hr (i + 2) (by omega) ds hl f hcfg hrip
      (by sd_r; rw [h0]; exact sd_adv s i 2) (by sd_q h8) (by sd_q h4) (by sd_q h15)) $$
      Hc Ht HF Hs Hr HS HE Hd He HN HM K
  · iapply (sd_a81 hpr' hr hl hi f hcfg hrip (by sd_q h0) (by sd_q h7)
      (by sd_q h8) (by sd_q h4) (by sd_q h15)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K

theorem sd_ro_nz : ∀ d, d < 8 → ([73, 110, 102, 105, 110, 105, 116, 121] : List Byte).getD d 0 ≠ 0 := by
  decide

/-- The `"infinity"` compare loop at `0x40b098`, `rdx = d`. -/
abbrev sdInfL (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (s e : Addr) (dq : DFrac) (ps pm : Perm) (str : List Byte)
    (ds : List Byte) (i d : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x40b098#64 →
    (f .GPR)[0]! = s + BitVec.ofNat 64 i → (f .GPR)[2]! = BitVec.ofNat 64 d →
    (f .GPR)[7]! = s → (f .GPR)[8]! = e →
    (f .GPR)[4]! = sp - 40 → (f .GPR)[15]! = Gr[15]! →
    ⊢ □ sdRo pm -∗ codeAt 0x40b040#64 strtodCode -∗ textCode -∗
      sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ bytesQ s dq ps (str ++ [0]) -∗ endOut e -∗
      bytesAt 0x447f60#64 rwPerm ds -∗ errno -∗ bnAt 0x447d40#64 -∗
      bnAt 0x447b20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem sd_inf (hpr' : pm'.r = true) (hr : ps.r = true) {pm : Perm} (hpm : pm.r = true)
    {ds : List Byte} (hl : ds.length = 801) {i : Nat} (hi : i ≤ str.length) :
    ∀ d, d < 8 → i + d ≤ str.length → sdInfL E Φ sp ra dq' pm' Gr s e dq ps pm str ds i d
  | d, hd, hid => by
    intro f hcfg hrip h0 h2 h7 h8 h4 h15
    generalize hG : f .GPR = G0 at *
    iintro #HR #Hc #Ht HF Hs Hr HS HE Hd He HN HM K
    have ha : G0[2]! + 0x41840a#64 = &"-Infinity"+0x1#64 + BitVec.ofNat 64 d := by
      rw [h2, BitVec.add_comm]
    xstep Hc with HR (v := ([73, 110, 102, 105, 110, 105, 116, 121] : List Byte).getD d 0)
    all_goals try rw [ha]
    · exact (huser d (by simp; omega)).canonical
    · exact hdat.load1 (by simp; omega)
    · exact hdat.readable hfit hpm (by simp; omega)
    have ha2 : G0[0]! + G0[2]! = s + BitVec.ofNat 64 (i + d) := by
      rw [h0, h2]; exact sd_adv s i d
    xstep Hc with HS (v := (str ++ [0]).getD (i + d) 0)
    all_goals try rw [ha2]
    · exact (huser (i + d) (by simp; omega)).canonical
    · exact hdat.load1 (by simp; omega)
    · exact hdat.readable hfit hr (by simp; omega)
    xstep Hc
    split at hrip
    · iapply (sd_a78 hpr' hr hl hi f hcfg hrip (by sd_q h0) (by sd_q h7)
        (by sd_q h8) (by sd_q h4) (by sd_q h15)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K
    rename_i h
    have heq : (str ++ [0]).getD (i + d) 0 =
        ([73, 110, 102, 105, 110, 105, 116, 121] : List Byte).getD d 0 := by
      apply Classical.byContradiction; intro hne; apply h
      rw [beq_eq_false_iff_ne.2 (fun h' => hne (by bv_omega))]; rfl
    have hid' := sd_nz hid (heq ▸ sd_ro_nz d hd)
    xstep Hc; xstep Hc; xstep Hc
    split at hrip
    · rename_i h3
      rw [h2] at h3
      by_cases hd7 : d + 1 = 8
      · obtain rfl : d = 7 := by omega
        exfalso; revert h3; decide
      iapply (sd_inf hpr' hr hpm hl hi (d + 1) (by omega) (by omega) f hcfg hrip
        (by sd_q h0) (by sd_r; rw [h2]; apply BitVec.eq_of_toNat_eq; simp <;> omega)
        (by sd_q h7) (by sd_q h8) (by sd_q h4) (by sd_q h15)) $$
        [] Hc Ht HF Hs Hr HS HE Hd He HN HM K
      unfold sdRo; first | iexact HR | (imodintro; iexact HR)
    · rename_i h3
      rw [h2] at h3
      by_cases hd7 : d + 1 = 8
      · iapply (sd_a4e hpr' hl hcfg hrip (i := i) (by omega) (by sd_q h0) (by sd_q h8)
          (by sd_q h4) (by sd_q h15)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K
      · exfalso
        have : BitVec.ofNat 64 d + 1#64 - 8#64 = 0 := by
          apply Classical.byContradiction; intro hne; apply h3
          rw [beq_eq_false_iff_ne.2 hne]; rfl
        bv_omega
  termination_by d => 8 - d
  decreasing_by all_goals omega

/-- The whitespace/sign parser at `pc` with `rax = s + i`. -/
abbrev sdWsL (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (s e : Addr) (dq : DFrac) (ps pm : Perm) (str : List Byte)
    (ds : List Byte) (pc : Addr) (i : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = pc →
    (f .GPR)[0]! = s + BitVec.ofNat 64 i → (f .GPR)[7]! = s → (f .GPR)[8]! = e →
    (f .GPR)[4]! = sp - 40 → (f .GPR)[15]! = Gr[15]! →
    ⊢ □ sdRo pm -∗ codeAt 0x40b040#64 strtodCode -∗ textCode -∗
      sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ bytesQ s dq ps (str ++ [0]) -∗ endOut e -∗
      bytesAt 0x447f60#64 rwPerm ds -∗ errno -∗ bnAt 0x447d40#64 -∗
      bnAt 0x447b20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

set_option maxHeartbeats 8000000 in
/-- `0x40b090`: start the `"infinity"` compare. -/
theorem sd_a30 (hpr' : pm'.r = true) (hr : ps.r = true) {pm : Perm} (hpm : pm.r = true)
    {ds : List Byte} (hl : ds.length = 801) {i : Nat} (hi : i ≤ str.length) :
    sdWsL E Φ sp ra dq' pm' Gr s e dq ps pm str ds 0x40b090#64 i := by
  intro f hcfg hrip h0 h7 h8 h4 h15
  generalize hG : f .GPR = G0 at *
  iintro #HR #Hc #Ht HF Hs Hr HS HE Hd He HN HM K
  xstep Hc; xstep Hc
  iapply (sd_inf hpr' hr hpm hl hi 0 (by omega) (by omega) f hcfg hrip
    (by sd_q h0) (by sd_r) (by sd_q h7) (by sd_q h8) (by sd_q h4) (by sd_q h15)) $$
    [] Hc Ht HF Hs Hr HS HE Hd He HN HM K
  iexact HR

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- `0x40b072`: `' '` and the sign; `rcx` holds the current character. -/
theorem sd_a12 (hpr' : pm'.r = true) (hr : ps.r = true) {pm : Perm} (hpm : pm.r = true)
    {ds : List Byte} (hl : ds.length = 801) {i : Nat} (hi : i ≤ str.length)
    (IH : i < str.length → sdWsL E Φ sp ra dq' pm' Gr s e dq ps pm str ds 0x40b060#64 i)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40b072#64)
    (h0 : (f .GPR)[0]! = s + BitVec.ofNat 64 i) (h7 : (f .GPR)[7]! = s) (h8 : (f .GPR)[8]! = e)
    (h1 : (f .GPR)[1]! = BitVec.setWidth 64 ((str ++ [0]).getD i 0))
    (h4 : (f .GPR)[4]! = sp - 40) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ □ sdRo pm -∗ codeAt 0x40b040#64 strtodCode -∗ textCode -∗
      sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ bytesQ s dq ps (str ++ [0]) -∗ endOut e -∗
      bytesAt 0x447f60#64 rwPerm ds -∗ errno -∗ bnAt 0x447d40#64 -∗
      bnAt 0x447b20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HR #Hc #Ht HF Hs Hr HS HE Hd He HN HM K
  xstep Hc; xstep Hc
  split at hrip
  · rename_i h
    have hc : (str ++ [0]).getD i 0 ≠ 0 := by
      intro hz; rw [h1, hz] at h; revert h; decide
    iapply (IH (sd_nz hi hc) f hcfg hrip (by sd_q h0) (by sd_q h7)
      (by sd_q h8) (by sd_q h4) (by sd_q h15)) $$ [] Hc Ht HF Hs Hr HS HE Hd He HN HM K
    iexact HR
  xstep Hc
  rw [h1] at hgpr
  xstep Hc
  have k2 : gpr32 f 2 = BitVec.setWidth 32
      (BitVec.setWidth 64 ((str ++ [0]).getD i 0) + 18446744073709551573#64) := by
    simp only [gpr32]; sd_r; bv_omega
  xstep Hc; xstep Hc
  split at hrip
  · iapply (sd_a30 hpr' hr hpm hl hi f hcfg hrip (by sd_q h0) (by sd_q h7)
      (by sd_q h8) (by sd_q h4) (by sd_q h15)) $$ [] Hc Ht HF Hs Hr HS HE Hd He HN HM K
    iexact HR
  rename_i h
  rw [k2] at h
  have hc : (str ++ [0]).getD i 0 ≠ 0 := by
    intro hz; rw [hz] at h; revert h; decide
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  iapply (sd_a30 hpr' hr hpm hl (sd_nz hi hc) f hcfg hrip
    (by sd_r; rw [h0]; exact sd_adv s i 1) (by sd_q h7)
    (by sd_q h8) (by sd_q h4) (by sd_q h15)) $$ [] Hc Ht HF Hs Hr HS HE Hd He HN HM K
  iexact HR

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- The whitespace loop at `0x40b060`, after a whitespace character at `i`. -/
theorem sd_a00 (hpr' : pm'.r = true) (hr : ps.r = true) {pm : Perm} (hpm : pm.r = true)
    {ds : List Byte} (hl : ds.length = 801) :
    ∀ i, i < str.length → sdWsL E Φ sp ra dq' pm' Gr s e dq ps pm str ds 0x40b060#64 i
  | i, hi => by
    intro f hcfg hrip h0 h7 h8 h4 h15
    generalize hG : f .GPR = G0 at *
    iintro #HR #Hc #Ht HF Hs Hr HS HE Hd He HN HM K
    have ha1 : G0[0]! + 1#64 = s + BitVec.ofNat 64 (i + 1) := by rw [h0]; exact sd_adv s i 1
    xstep Hc with HS (v := (str ++ [0]).getD (i + 1) 0)
    all_goals try rw [ha1]
    · exact (huser (i + 1) (by simp; omega)).canonical
    · exact hdat.load1 (by simp; omega)
    · exact hdat.readable hfit hr (by simp; omega)
    xstep Hc
    have k2 : gpr32 f 2 = ((str ++ [0]).getD (i + 1) 0).setWidth 32 := by
      simp only [gpr32]; sd_r; simp
    xstep Hc
    rw [k2] at hgpr
    have k2' : gpr32 f 2 = ((str ++ [0]).getD (i + 1) 0).setWidth 32 := by
      simp only [gpr32]; sd_r; simp
    xstep Hc
    rw [k2'] at hgpr
    have k2'' : gpr32 f 2 = ((str ++ [0]).getD (i + 1) 0).setWidth 32 - 9#32 := by
      simp only [gpr32]; sd_r; simp
    xstep Hc; xstep Hc
    split at hrip
    · rename_i h
      rw [k2''] at h
      have hc : (str ++ [0]).getD (i + 1) 0 ≠ 0 := by
        intro hz; rw [hz] at h; revert h; decide
      iapply (sd_a00 hpr' hr hpm hl (i + 1) (sd_nz hi hc) f hcfg hrip
        (by sd_r; rw [h0]; exact sd_adv s i 1) (by sd_q h7)
        (by sd_q h8) (by sd_q h4) (by sd_q h15)) $$ [] Hc Ht HF Hs Hr HS HE Hd He HN HM K
      iexact HR
    · iapply (sd_a12 hpr' hr hpm hl (i := i + 1) hi (fun h => sd_a00 hpr' hr hpm hl (i + 1) h)
        hcfg hrip (by sd_r; rw [h0]; exact sd_adv s i 1) (by sd_q h7)
        (by sd_q h8) (by sd_r; bv_omega) (by sd_q h4) (by sd_q h15)) $$
        [] Hc Ht HF Hs Hr HS HE Hd He HN HM K
      iexact HR
  termination_by i => str.length - i
  decreasing_by all_goals omega

end

end SafeJIT.X86.Sep
