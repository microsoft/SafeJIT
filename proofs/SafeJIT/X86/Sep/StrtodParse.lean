/-
`strtod`'s parser: the digit loops, the exponent, and the stores to `*end`.
-/
import SafeJIT.X86.Sep.StrtodMid

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

omit G in
theorem sd_adv (s : Addr) (i d : Nat) :
    s + BitVec.ofNat 64 i + BitVec.ofNat 64 d = s + BitVec.ofNat 64 (i + d) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

omit G in
theorem sd_getD_len {str : List Byte} : (str ++ [0]).getD str.length 0 = 0 := by simp

omit G in
theorem sd_nz {str : List Byte} {i : Nat} (hi : i ≤ str.length) (h : (str ++ [0]).getD i 0 ≠ 0) :
    i < str.length := by
  rcases Nat.lt_or_eq_of_le hi with h' | h'
  · exact h'
  · subst h'; exact absurd sd_getD_len h

omit G in
theorem sd_ofBool_beq_eq {w : Nat} {b c : BitVec w} (h : BitVec.ofBool (b == c) = 1#1) : b = c :=
  Classical.byContradiction fun hbc => sd_ofBool_beq_ne hbc h

section
variable {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}
  {Gr : Vector (BitVec 64) 16} {s e : Addr} {dq : DFrac} {ps : Perm} {str : List Byte}

set_option maxHeartbeats 8000000 in
/-- `test %r8,%r8; je; mov %reg,(%r8)`: the store to `*end` (at `0x40b2dd`, `0x40b527` with
RAX, and `0x40b139` with RDI). -/
theorem sd_endst {f : Regs} (hcfg : Cfg f) (pc : Addr)
    (hpc : pc = 0x40b2dd#64 ∨ pc = 0x40b527#64 ∨ pc = 0x40b139#64) (hrip : f .RIP = pc)
    {k n : Nat} (hk : k ≤ n)
    (hv : (f .GPR)[if pc = 0x40b139#64 then 7 else 0]! = s + BitVec.ofNat 64 k)
    (h8 : (f .GPR)[8]! = e) :
    ⊢ codeAt 0x40b040#64 strtodCode -∗ endOut e -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = pc + 8#64 ∧ f' .GPR = f .GPR⌝ -∗ endIn e s n -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc HE K
  rcases hpc with rfl | rfl | rfl
  all_goals
    simp only [show (0x40b2dd#64 : Addr) ≠ 0x40b139#64 by decide,
      show (0x40b527#64 : Addr) ≠ 0x40b139#64 by decide, if_true, if_false] at hv
    xstep Hc; xstep Hc
    split at hrip
    · rename_i h
      have he : e = 0 := h8 ▸ sd_ofBool_beq_eq h
      iclear HE
      iapply K $$ %f %⟨hcfg, hrip, hgpr⟩
      ileft; ipureintro; exact he
    · icases HE with (%he | ⟨%ha, %w, Hw⟩)
      · rename_i h
        exfalso; apply h; rw [h8, he]; rfl
      rw [ptsN_eq_bytes]
      xstep Hc with Hw writes (bytesOf 8 (s + BitVec.ofNat 64 k))
      all_goals try rw [h8]
      all_goals try rw [hv]
      all_goals try mside
      ihave Hw := ptsN_of_bytes $$ Hw
      iapply K $$ %f %⟨hcfg, hrip, hgpr⟩
      iright
      isplitr
      · ipureintro; exact ha
      iexists k
      isplitr
      · ipureintro; exact hk
      · iexact Hw

variable [SafeJIT.Holds SafeJIT.X86.Sep.make_double_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x40b139`: no digits; `*end = s` and return `0.0`. -/
theorem sd_ad9 (hpr' : pm'.r = true) {ds : List Byte} (hl : ds.length = 801)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40b139#64)
    (h7 : (f .GPR)[7]! = s) (h8 : (f .GPR)[8]! = e)
    (h4 : (f .GPR)[4]! = sp - 40) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x40b040#64 strtodCode -∗
      sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ bytesQ s dq ps (str ++ [0]) -∗ endOut e -∗
      bytesAt 0x447f60#64 rwPerm ds -∗ errno -∗ bnAt 0x447d40#64 -∗
      bnAt 0x447b20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HF Hs Hr HS HE Hd He HN HM K
  iapply (sd_endst hcfg _ (.inr (.inr rfl)) hrip (s := s) (k := 0) (n := str.length) (Nat.zero_le _)
    (by rw [if_pos rfl, h7]; simp) h8) $$ Hc HE
  iintro %f' %⟨hc', hr', hg'⟩ HE
  iapply (sd_exit hpr' hc' _ (.inr rfl) (by rw [hr']; rfl) (by rw [hg']; exact h4)
    (by rw [hg']; exact h15)
    iprop(sdP s e dq ps str ∗ errno ∗ bnAt 0x447d40#64 ∗ bnAt 0x447b20#64)) $$ Hc HF Hs Hr
    [HS HE Hd He HN HM] K
  isplitl [HS HE Hd]
  · isplitl [HS]
    · iexact HS
    isplitl [HE]
    · iexact HE
    iexists ds
    isplitr
    · ipureintro; exact hl
    · iexact Hd
  iframe He; iframe HN; iexact HM

set_option maxHeartbeats 8000000 in
/-- `0x40b527`: the end of a hexadecimal mantissa; `*end`, then `__make_double`. -/
theorem sd_ec7 (hpr' : pm'.r = true) {ds : List Byte} (hl : ds.length = 801)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40b527#64) {k : Nat} (hk : k ≤ str.length)
    (h0 : (f .GPR)[0]! = s + BitVec.ofNat 64 k) (h8 : (f .GPR)[8]! = e)
    (h4 : (f .GPR)[4]! = sp - 40) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x40b040#64 strtodCode -∗ textCode -∗
      sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ bytesQ s dq ps (str ++ [0]) -∗ endOut e -∗
      bytesAt 0x447f60#64 rwPerm ds -∗ errno -∗ bnAt 0x447d40#64 -∗
      bnAt 0x447b20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Ht HF Hs Hr HS HE Hd He HN HM K
  iapply (sd_endst hcfg _ (.inr (.inl rfl)) hrip hk (by rw [if_neg (by decide)]; exact h0) h8)
    $$ Hc HE
  iintro %f %⟨hcfg, hrip, hg'⟩ HE
  generalize hG : f .GPR = G0 at *
  rw [← hg'] at h4 h15
  simp only [BitVec.reduceAdd] at hrip
  xstep Hc; xstep Hc; xstep Hc
  iapply (sd_call iprop(emp) hcfg _ 0x408910#64 (by simp [sdCalls]) hrip (by sd_r)
    (sdc_md _)) $$ Hc Ht Hs []
  · iempintro
  iintro %f2 %⟨hc2, hr2, h42, hk2⟩ Hs -
  have g15 : (f2 .GPR)[15]! = Gr[15]! := by rw [hk2 15 (by decide)]; sd_r
  clear hk2
  simp only [BitVec.reduceAdd] at hr2
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  iapply (sd_de2 hpr' hcfg hrip (by rw [hgpr]; exact h42) (by rw [hgpr]; exact g15)) $$
    Hc HF Hs Hr [HS HE Hd] He HN HM K
  isplitl [HS]
  · iexact HS
  isplitl [HE]
  · iexact HE
  iexists ds
  isplitr
  · ipureintro; exact hl
  · iexact Hd

variable [SafeJIT.Holds SafeJIT.X86.Sep.bn_set_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_muladd_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.bn_mulpow_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_shl_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.bn_shr1_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_bitlen_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.bn_cmp_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_sub_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x40b2dd`: `*end = s + k`, then the digit post-processing. -/
theorem sd_c7d (hpr' : pm'.r = true) {ds : List Byte} (hl : ds.length = 801) {nd : Nat}
    (hnd : nd ≤ 800) (hd0 : 0 < nd → ds.getD 0 0 ≠ 0)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40b2dd#64) {k : Nat} (hk : k ≤ str.length)
    (h0 : (f .GPR)[0]! = s + BitVec.ofNat 64 k) (h8 : (f .GPR)[8]! = e)
    (h1 : (f .GPR)[1]! = BitVec.ofNat 64 nd)
    (h4 : (f .GPR)[4]! = sp - 40) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x40b040#64 strtodCode -∗ textCode -∗
      sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ bytesQ s dq ps (str ++ [0]) -∗ endOut e -∗
      bytesAt 0x447f60#64 rwPerm ds -∗ errno -∗ bnAt 0x447d40#64 -∗
      bnAt 0x447b20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Ht HF Hs Hr HS HE Hd He HN HM K
  iapply (sd_endst hcfg _ (.inl rfl) hrip hk (by rw [if_neg (by decide)]; exact h0) h8) $$ Hc HE
  iintro %f' %⟨hc', hr', hg'⟩ HE
  iapply (sd_c85 hpr' hl hnd hd0 hc' (by rw [hr']; rfl) (by rw [hg']; exact h1)
    (by rw [hg']; exact h4) (by rw [hg']; exact h15)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K

/-- The exponent digit loop (`0x40b2a0` and `0x40b2b8`), at `rdi = s + j`. -/
abbrev sdExpL (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (s e : Addr) (dq : DFrac) (ps : Perm) (str : List Byte)
    (ds : List Byte) (nd : Nat) (pc : Addr) (j : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = pc →
    (f .GPR)[7]! = s + BitVec.ofNat 64 j → (f .GPR)[8]! = e →
    (f .GPR)[1]! = BitVec.ofNat 64 nd →
    (f .GPR)[4]! = sp - 40 → (f .GPR)[15]! = Gr[15]! →
    ⊢ codeAt 0x40b040#64 strtodCode -∗ textCode -∗
      sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ bytesQ s dq ps (str ++ [0]) -∗ endOut e -∗
      bytesAt 0x447f60#64 rwPerm ds -∗ errno -∗ bnAt 0x447d40#64 -∗
      bnAt 0x447b20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

set_option maxHeartbeats 8000000 in
theorem sd_c58 (hpr' : pm'.r = true) (hr : ps.r = true) {ds : List Byte} (hl : ds.length = 801)
    {nd : Nat} (hnd : nd ≤ 800) (hd0 : 0 < nd → ds.getD 0 0 ≠ 0) {j : Nat} (hj : j < str.length)
    (IH : j + 1 < str.length → sdExpL E Φ sp ra dq' pm' Gr s e dq ps str ds nd 0x40b2a0#64 (j + 1)) :
    sdExpL E Φ sp ra dq' pm' Gr s e dq ps str ds nd 0x40b2b8#64 j := by
  intro f hcfg hrip h7 h8 h1 h4 h15
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht HF Hs Hr HS HE Hd He HN HM K
  have ha : G0[7]! + 1#64 = s + BitVec.ofNat 64 (j + 1) := by rw [h7]; exact sd_adv s j 1
  xstep Hc with HS (v := (str ++ [0]).getD (j + 1) 0)
  all_goals try rw [ha]
  · exact (huser (j + 1) (by simp; omega)).canonical
  · exact hdat.load1 (by simp; omega)
  · exact hdat.readable hfit hr (by simp; omega)
  xstep Hc
  have ka : gpr32 f 0 = ((str ++ [0]).getD (j + 1) 0).setWidth 32 := by
    simp only [gpr32]; sd_r; simp
  xstep Hc
  rw [ka] at hgpr
  have ka' : gpr32 f 0 = ((str ++ [0]).getD (j + 1) 0).setWidth 32 := by
    simp only [gpr32]; sd_r; simp
  xstep Hc
  rw [ka'] at hgpr
  have kb : gpr32 f 0 = ((str ++ [0]).getD (j + 1) 0).setWidth 32 - 48#32 := by
    simp only [gpr32]; sd_r; simp
  xstep Hc
  rw [kb] at hzf hcf
  xstep Hc
  split at hrip
  · rename_i h
    have hc : (str ++ [0]).getD (j + 1) 0 ≠ 0 := by
      intro hz; rw [hz] at h; revert h; decide
    iapply (IH (sd_nz (by omega) hc) f hcfg hrip
      (by sd_r; rw [h7]; exact sd_adv s j 1) (by sd_r; exact h8) (by sd_r; exact h1)
      (by sd_r) (by sd_r)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K
  · xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
    iapply (sd_c7d hpr' hl hnd hd0 hcfg hrip (k := j + 1) (by omega)
      (by sd_r; rw [h7]; exact sd_adv s j 1) (by sd_r; exact h8) (by sd_r; exact h1)
      (by sd_r) (by sd_r)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K

set_option maxHeartbeats 8000000 in
theorem sd_c40 (hpr' : pm'.r = true) (hr : ps.r = true) {ds : List Byte} (hl : ds.length = 801)
    {nd : Nat} (hnd : nd ≤ 800) (hd0 : 0 < nd → ds.getD 0 0 ≠ 0) :
    ∀ j, j < str.length → sdExpL E Φ sp ra dq' pm' Gr s e dq ps str ds nd 0x40b2a0#64 j
  | j, hj => by
    intro f hcfg hrip h7 h8 h1 h4 h15
    have IH := fun h => sd_c40 hpr' hr hl hnd hd0 (j + 1) h
    generalize hG : f .GPR = G0 at *
    iintro #Hc #Ht HF Hs Hr HS HE Hd He HN HM K
    xstep Hc; xstep Hc
    split at hrip
    · iapply (sd_c58 hpr' hr hl hnd hd0 hj IH f hcfg hrip (by rw [hgpr]; exact h7)
        (by rw [hgpr]; exact h8) (by rw [hgpr]; exact h1) (by rw [hgpr]; exact h4)
        (by rw [hgpr]; exact h15)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K
    · xstep Hc; xstep Hc; xstep Hc; xstep Hc
      iapply (sd_c58 hpr' hr hl hnd hd0 hj IH f hcfg hrip (by sd_r; exact h7) (by sd_r; exact h8)
        (by sd_r; exact h1) (by sd_r) (by sd_r)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K
  termination_by j => str.length - j
  decreasing_by omega

set_option maxHeartbeats 8000000 in
/-- `0x40b289`: the first exponent digit at `rdi = s + j` (the mantissa ends at `s + i`). -/
theorem sd_c29 (hpr' : pm'.r = true) (hr : ps.r = true) {ds : List Byte} (hl : ds.length = 801)
    {nd : Nat} (hnd : nd ≤ 800) (hd0 : 0 < nd → ds.getD 0 0 ≠ 0) {i j : Nat}
    (hi : i ≤ str.length) (hj : j ≤ str.length)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40b289#64)
    (h0 : (f .GPR)[0]! = s + BitVec.ofNat 64 i) (h7 : (f .GPR)[7]! = s + BitVec.ofNat 64 j)
    (h2 : (f .GPR)[2]! = ((str ++ [0]).getD j 0).setWidth 64)
    (h8 : (f .GPR)[8]! = e) (h1 : (f .GPR)[1]! = BitVec.ofNat 64 nd)
    (h4 : (f .GPR)[4]! = sp - 40) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x40b040#64 strtodCode -∗ textCode -∗
      sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ bytesQ s dq ps (str ++ [0]) -∗ endOut e -∗
      bytesAt 0x447f60#64 rwPerm ds -∗ errno -∗ bnAt 0x447d40#64 -∗
      bnAt 0x447b20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht HF Hs Hr HS HE Hd He HN HM K
  xstep Hc
  have k6 : gpr32 f 6 = ((str ++ [0]).getD j 0).setWidth 32 := by
    simp only [gpr32]; sd_r; rw [h2]; simp
  xstep Hc
  rw [k6] at hgpr
  have k6' : gpr32 f 6 = ((str ++ [0]).getD j 0).setWidth 32 - 48#32 := by
    simp only [gpr32]; sd_r; simp
  xstep Hc
  rw [k6'] at hzf hcf
  xstep Hc
  split at hrip
  · iapply (sd_c7d hpr' hl hnd hd0 hcfg hrip (k := i) hi
      (by sd_r; exact h0) (by sd_r; exact h8) (by sd_r; exact h1)
      (by sd_r) (by sd_r)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K
  · rename_i h
    have hc : (str ++ [0]).getD j 0 ≠ 0 := by
      intro hz; rw [hz] at h; revert h; decide
    xstep Hc; xstep Hc
    iapply (sd_c40 hpr' hr hl hnd hd0 j (sd_nz hj hc) f hcfg hrip
      (by sd_r; exact h7) (by sd_r; exact h8) (by sd_r; exact h1)
      (by sd_r) (by sd_r)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K

set_option maxHeartbeats 8000000 in
/-- `0x40b267`: after the mantissa (ending at `s + i`, with the next character in EDX), an
optional exponent. -/
theorem sd_c07 (hpr' : pm'.r = true) (hr : ps.r = true) {ds : List Byte} (hl : ds.length = 801)
    {nd : Nat} (hnd : nd ≤ 800) (hd0 : 0 < nd → ds.getD 0 0 ≠ 0) {i : Nat}
    (hi : i ≤ str.length)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40b267#64)
    (h0 : (f .GPR)[0]! = s + BitVec.ofNat 64 i)
    (h2 : (f .GPR)[2]! = ((str ++ [0]).getD i 0).setWidth 64)
    (h8 : (f .GPR)[8]! = e) (h1 : (f .GPR)[1]! = BitVec.ofNat 64 nd)
    (h4 : (f .GPR)[4]! = sp - 40) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x40b040#64 strtodCode -∗ textCode -∗
      sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ bytesQ s dq ps (str ++ [0]) -∗ endOut e -∗
      bytesAt 0x447f60#64 rwPerm ds -∗ errno -∗ bnAt 0x447d40#64 -∗
      bnAt 0x447b20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have k2 : gpr32 f 2 = ((str ++ [0]).getD i 0).setWidth 32 := by
    simp only [gpr32]; rw [h2]; simp
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht HF Hs Hr HS HE Hd He HN HM K
  xstep Hc
  rw [k2] at hgpr
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (sd_c7d hpr' hl hnd hd0 hcfg hrip (k := i) hi
      (by sd_r; exact h0) (by sd_r; exact h8) (by sd_r; exact h1)
      (by sd_r) (by sd_r)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K
  rename_i h
  have hc : (str ++ [0]).getD i 0 ≠ 0 := by
    intro hz; rw [hz] at h; revert h; decide
  have hi' := sd_nz hi hc
  have ha1 : G0[0]! + 1#64 = s + BitVec.ofNat 64 (i + 1) := by rw [h0]; exact sd_adv s i 1
  have ha2 : G0[0]! + 2#64 = s + BitVec.ofNat 64 (i + 2) := by rw [h0]; exact sd_adv s i 2
  xstep Hc with HS (v := (str ++ [0]).getD (i + 1) 0)
  all_goals try rw [ha1]
  · exact (huser (i + 1) (by simp; omega)).canonical
  · exact hdat.load1 (by simp; omega)
  · exact hdat.readable hfit hr (by simp; omega)
  xstep Hc
  have k6 : gpr32 f 6 = ((str ++ [0]).getD (i + 1) 0).setWidth 32 - 43#32 := by
    simp only [gpr32]; sd_r; bv_omega
  xstep Hc
  rw [k6] at hzf
  xstep Hc
  split at hrip
  · rename_i h'
    have hc1 : (str ++ [0]).getD (i + 1) 0 ≠ 0 := by
      intro hz; rw [hz] at h'; revert h'; decide
    have hi'' := sd_nz hi' hc1
    xstep Hc; xstep Hc; xstep Hc
    xstep Hc with HS (v := (str ++ [0]).getD (i + 2) 0)
    all_goals try rw [ha2]
    · exact (huser (i + 2) (by simp; omega)).canonical
    · exact hdat.load1 (by simp; omega)
    · exact hdat.readable hfit hr (by simp; omega)
    xstep Hc; xstep Hc
    iapply (sd_c29 hpr' hr hl hnd hd0 (i := i) (j := i + 2) (by omega) (by omega) hcfg hrip
      (by sd_r; exact h0) (by sd_r; rw [ha2]) (by sd_r) (by sd_r; exact h8) (by sd_r; exact h1)
      (by sd_r) (by sd_r)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K
  · xstep Hc; xstep Hc
    iapply (sd_c29 hpr' hr hl hnd hd0 (i := i) (j := i + 1) (by omega) (by omega) hcfg hrip
      (by sd_r; exact h0) (by sd_r; rw [ha1]) (by sd_r) (by sd_r; exact h8) (by sd_r; exact h1)
      (by sd_r) (by sd_r)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K

end

end SafeJIT.X86.Sep
