/-
`strtod`'s digit post-processing (`0x40b2e5`–`0x40b325`): the sticky digit, trailing zero
stripping and the range checks.
-/
import SafeJIT.X86.Sep.StrtodMul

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
theorem sd_ofBool_beq_ne {w : Nat} {b c : BitVec w} (h : b ≠ c) : ¬BitVec.ofBool (b == c) = 1#1 := by
  rw [beq_eq_false_iff_ne.2 h]; decide

section
variable {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}
  {Gr : Vector (BitVec 64) 16} {s e : Addr} {dq : DFrac} {ps : Perm} {str : List Byte}

variable [SafeJIT.Holds SafeJIT.X86.Sep.make_double_spec.Stmt]

set_option maxHeartbeats 4000000 in
/-- `0x40b4d1` or `0x40b0ba`: the zero/infinity tail call, with everything packed. -/
theorem sd_t71 (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (pc : Addr)
    (hpc : pc = 0x40b0ba#64 ∨ pc = 0x40b4d1#64) (hrip : f .RIP = pc)
    (h4 : (f .GPR)[4]! = sp - 40) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x40b040#64 strtodCode -∗ textCode -∗ sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ sdP s e dq ps str -∗ errno -∗ bnAt 0x447d40#64 -∗
      bnAt 0x447b20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Ht HF Hs Hr HP He HN HM K
  iapply (sd_tail hpr' hcfg pc hpc hrip h4 h15
    iprop(sdP s e dq ps str ∗ errno ∗ bnAt 0x447d40#64 ∗ bnAt 0x447b20#64)) $$ Hc Ht HF Hs Hr
    [HP He HN HM] K
  iframe HP; iframe He; iframe HN; iexact HM

set_option maxHeartbeats 4000000 in
/-- `0x40b50f`/`0x40b4c7`: `errno = ERANGE`, then the tail call. -/
theorem sd_terr (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (pc : Addr)
    (hpc : pc = 0x40b50f#64 ∨ pc = 0x40b4c7#64) (hrip : f .RIP = pc)
    (h4 : (f .GPR)[4]! = sp - 40) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x40b040#64 strtodCode -∗ textCode -∗ sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ sdP s e dq ps str -∗ errno -∗ bnAt 0x447d40#64 -∗
      bnAt 0x447b20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht HF Hs Hr HP He HN HM K
  ihave He := errno_open $$ He
  icases He with ⟨%w, He⟩
  rcases hpc with rfl | rfl
  · xstep Hc with He writes (bytesOf 4 (0x22#32))
    · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp)
    · simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp)
    · exact writes_store _
    · exact hdat.store (n := 4) (by simp) (by decide) _
    ihave He := errno_intro $$ He
    xstep Hc
    iapply (sd_t71 hpr' hcfg _ (.inl rfl) hrip (by rw [hgpr]; exact h4) (by rw [hgpr]; exact h15))
      $$ Hc Ht HF Hs Hr HP He HN HM K
  · xstep Hc with He writes (bytesOf 4 (0x22#32))
    · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp)
    · simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp)
    · exact writes_store _
    · exact hdat.store (n := 4) (by simp) (by decide) _
    ihave He := errno_intro $$ He
    iapply (sd_t71 hpr' hcfg _ (.inr rfl) hrip (by rw [hgpr]; exact h4) (by rw [hgpr]; exact h15))
      $$ Hc Ht HF Hs Hr HP He HN HM K

variable [SafeJIT.Holds SafeJIT.X86.Sep.bn_set_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_muladd_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.bn_mulpow_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_shl_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.bn_shr1_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_bitlen_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.bn_cmp_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_sub_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x40b305`: `m` significant digits; the range checks. -/
theorem sd_ca5 (hpr' : pm'.r = true) {ds : List Byte} (hl : ds.length = 801) {m : Nat} (hm : m ≤ 801)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40b305#64)
    (h14 : ((f .GPR)[14]!).setWidth 32 = BitVec.ofNat 32 m)
    (h4 : (f .GPR)[4]! = sp - 40) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x40b040#64 strtodCode -∗ textCode -∗
      sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ bytesQ s dq ps (str ++ [0]) -∗ endIn e s str.length -∗
      bytesAt 0x447f60#64 rwPerm ds -∗ errno -∗ bnAt 0x447d40#64 -∗
      bnAt 0x447b20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have k14 : gpr32 f 14 = BitVec.ofNat 32 m := h14
  have hsx : BitVec.signExtend 64 (BitVec.ofNat 32 m) = BitVec.ofNat 64 m := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false (by
      rw [BitVec.msb_eq_decide]; simp; rw [Nat.mod_eq_of_lt (by omega)]; omega)]
    apply BitVec.eq_of_toNat_eq; simp; omega
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht HF Hs Hr HS HE Hd He HN HM K
  xstep Hc
  rw [k14, hsx] at hgpr
  xstep Hc; xstep Hc; xstep Hc
  split at hrip
  · iapply (sd_terr hpr' hcfg _ (.inl rfl) hrip (by sd_r) (by sd_r)) $$ Hc Ht HF Hs Hr [HS HE Hd] He
      HN HM K
    isplitl [HS]
    · iexact HS
    isplitl [HE]
    · iexact HE
    iexists ds
    isplitr
    · ipureintro; exact hl
    · iexact Hd
  xstep Hc; xstep Hc
  split at hrip
  · iapply (sd_terr hpr' hcfg _ (.inr rfl) hrip (by sd_r) (by sd_r)) $$ Hc Ht HF Hs Hr [HS HE Hd] He
      HN HM K
    isplitl [HS]
    · iexact HS
    isplitl [HE]
    · iexact HE
    iexists ds
    isplitr
    · ipureintro; exact hl
    · iexact Hd
  iapply (sd_mul hpr' hl hm hcfg hrip (by sd_r) (by sd_r; exact h14) (by sd_r) (by sd_r)) $$
    Hc Ht HF Hs Hr HS HE Hd He HN HM K

/-- The trailing-zero strip loop at `0x40b490`, at `rax = i`. -/
abbrev sdStripL (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (s e : Addr) (dq : DFrac) (ps : Perm) (str : List Byte)
    (ds : List Byte) (i : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x40b490#64 → (f .GPR)[0]! = BitVec.ofNat 64 i →
    (f .GPR)[4]! = sp - 40 → (f .GPR)[15]! = Gr[15]! →
    ⊢ codeAt 0x40b040#64 strtodCode -∗ textCode -∗
      sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ bytesQ s dq ps (str ++ [0]) -∗ endIn e s str.length -∗
      bytesAt 0x447f60#64 rwPerm ds -∗ errno -∗ bnAt 0x447d40#64 -∗
      bnAt 0x447b20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

set_option maxHeartbeats 8000000 in
theorem sd_strip (hpr' : pm'.r = true) {ds : List Byte} (hl : ds.length = 801)
    (hd0 : ds.getD 0 0 ≠ 0) :
    ∀ i, 1 ≤ i → i ≤ 800 → sdStripL E Φ sp ra dq' pm' Gr s e dq ps str ds i
  | i, hi1, hi => by
    intro f hcfg hrip h0 h4 h15
    generalize hG : f .GPR = G0 at *
    iintro #Hc #Ht HF Hs Hr HS HE Hd He HN HM K
    xstep Hc; xstep Hc
    have ha : G0[0]! - 1#64 + 0x447f60#64 = 0x447f60#64 + BitVec.ofNat 64 (i - 1) := by
      rw [h0, BitVec.add_comm]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_sub]; omega
    xstep Hc with Hd (v := ds.getD (i - 1) 0)
    · rw [ha]; exact (huser (i - 1) (by omega)).canonical
    · rw [ha]; exact hdat.load1 (by omega)
    · rw [ha]; exact hdat.readable hfit rfl (by omega)
    xstep Hc
    by_cases hz : ds.getD (i - 1) 0 = 0
    · have hi2 : i - 1 ≠ 0 := by intro h; rw [h] at hz; exact hd0 hz
      rw [if_pos (by rw [hz]; rfl)] at hrip
      iapply (sd_strip hpr' hl hd0 (i - 1) (by omega) (by omega) f hcfg hrip
        (by sd_r; rw [h0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega)
        (by sd_r) (by sd_r)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K
    · rw [if_neg (sd_ofBool_beq_ne hz)] at hrip
      xstep Hc
      have k2 : gpr32 f 2 = BitVec.ofNat 32 i := by
        simp only [gpr32]; sd_r; rw [h0]; simp
      xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
      iapply (sd_ca5 hpr' hl (m := i) (by omega) hcfg hrip (by sd_r; rw [k2]; simp) (by sd_r) (by sd_r))
        $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K
  termination_by i => i
  decreasing_by omega

set_option maxHeartbeats 8000000 in
/-- `0x40b2e5`: `nd` stored digits; drop out on zero, else add the sticky digit or strip
trailing zeros. -/
theorem sd_c85 (hpr' : pm'.r = true) {ds : List Byte} (hl : ds.length = 801) {nd : Nat}
    (hnd : nd ≤ 800) (hd0 : 0 < nd → ds.getD 0 0 ≠ 0)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40b2e5#64)
    (h1 : (f .GPR)[1]! = BitVec.ofNat 64 nd)
    (h4 : (f .GPR)[4]! = sp - 40) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x40b040#64 strtodCode -∗ textCode -∗
      sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ bytesQ s dq ps (str ++ [0]) -∗ endIn e s str.length -∗
      bytesAt 0x447f60#64 rwPerm ds -∗ errno -∗ bnAt 0x447d40#64 -∗
      bnAt 0x447b20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have k1 : gpr32 f 1 = BitVec.ofNat 32 nd := by simp only [gpr32]; rw [h1]; simp
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht HF Hs Hr HS HE Hd He HN HM K
  xstep Hc; xstep Hc
  rw [k1] at hrip
  by_cases h0 : nd = 0
  · subst h0
    rw [if_pos (by simp)] at hrip
    iapply (sd_t71 hpr' hcfg _ (.inr rfl) hrip (by sd_r) (by sd_r)) $$ Hc Ht HF Hs Hr [HS HE Hd] He
      HN HM K
    isplitl [HS]
    · iexact HS
    isplitl [HE]
    · iexact HE
    iexists ds
    isplitr
    · ipureintro; exact hl
    · iexact Hd
  have hne : BitVec.ofNat 32 nd ≠ 0 := by
    intro h; have := congrArg BitVec.toNat h; simp at this; omega
  rw [if_neg (sd_ofBool_beq_ne hne)] at hrip
  have hd0 := hd0 (by omega)
  xstep Hc; xstep Hc
  split at hrip
  · xstep Hc
    have k1' : gpr32 f 1 = BitVec.ofNat 32 nd := by simp only [gpr32]; sd_r; rw [h1]; simp
    have hm : BitVec.ofNat 64 nd + 18446744073709551615#64 = BitVec.ofNat 64 (nd - 1) := by
      bv_omega
    have k0 : gpr32 f 0 = BitVec.ofNat 32 (nd - 1) := by
      simp only [gpr32]; sd_r; rw [h1, hm]; simp
    xstep Hc
    rw [k1'] at hgpr
    have k0' : gpr32 f 0 = BitVec.ofNat 32 (nd - 1) := by
      simp only [gpr32]; sd_r; rw [h1, hm]; simp
    xstep Hc
    rw [k0'] at hgpr
    have hsx : BitVec.signExtend 64 (BitVec.ofNat 32 (nd - 1)) = BitVec.ofNat 64 (nd - 1) := by
      rw [BitVec.signExtend_eq_setWidth_of_msb_false (by
        rw [BitVec.msb_eq_decide]; simp; rw [Nat.mod_eq_of_lt (by omega)]; omega)]
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [hsx] at hgpr
    have ha : BitVec.ofNat 64 (nd - 1) + 0x447f60#64 = 0x447f60#64 + BitVec.ofNat 64 (nd - 1) :=
      BitVec.add_comm _ _
    xstep Hc with Hd (v := ds.getD (nd - 1) 0)
    all_goals try simp only [hgpr, Vector.getElem!_set!_ne, Vector.getElem!_set!_eq] 
    all_goals try rw [ha]
    · exact (huser (nd - 1) (by omega)).canonical
    · exact hdat.load1 (by omega)
    · exact hdat.readable hfit rfl (by omega)
    xstep Hc
    by_cases hz : ds.getD (nd - 1) 0 = 0
    · have hi2 : nd - 1 ≠ 0 := by intro h; rw [h] at hz; exact hd0 hz
      rw [if_neg (by rw [hz]; simp)] at hrip
      xstep Hc
      iapply (sd_strip hpr' hl hd0 (nd - 1) (by omega) (by omega) f hcfg hrip (by sd_r) (by sd_r)
        (by sd_r)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K
    · rw [if_pos (by rw [beq_eq_false_iff_ne.2 hz]; rfl)] at hrip
      iapply (sd_ca5 hpr' hl (m := nd) (by omega) hcfg hrip (by sd_r; simp) (by sd_r) (by sd_r))
        $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K
  · have ha2 : G0[1]! + 0x447f60#64 = 0x447f60#64 + BitVec.ofNat 64 nd := by
      rw [h1, BitVec.add_comm]
    xstep Hc with Hd writes (ds.set nd 1)
    all_goals try rw [ha2]
    · exact (huser nd (by omega)).canonical
    · exact hdat.readable hfit rfl (by omega)
    · exact hdat.writable hfit rfl (by omega)
    · exact writes_store1 (by omega) _
    · exact hdat.store1 (by simp at hfit ⊢; omega) (by omega) _
    xstep Hc
    xstep Hc
    iapply (sd_ca5 hpr' (by simp [hl]) (m := nd + 1) (by omega) hcfg hrip
      (by sd_r; rw [h1]; apply BitVec.eq_of_toNat_eq; simp; try omega) (by sd_r) (by sd_r))
      $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K

end

end SafeJIT.X86.Sep
