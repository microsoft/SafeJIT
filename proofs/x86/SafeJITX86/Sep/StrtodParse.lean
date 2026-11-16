/-
`strtod`'s parser: the digit loops, the exponent, and the stores to `*end`.
-/
import SafeJITX86.Sep.StrtodMid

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
theorem sd_ofBool_beq_eq {w : Nat} {b c : BitVec w} (h : BitVec.ofBool (b == c) = 1#1) : b = c :=
  Classical.byContradiction fun hbc => sd_ofBool_beq_ne hbc h

section
variable {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}
  {Gr : Vector (BitVec 64) 16} {s e : Addr} {dq : DFrac} {ps : Perm} {str : List Byte}

set_option maxHeartbeats 8000000 in
/-- `test %r8,%r8; je; mov %reg,(%r8)`: the store to `*end` (at `0x410c7d`, `0x410ec7` with
RAX, and `0x410ad9` with RDI). -/
theorem sd_endst {f : Regs} (hcfg : Cfg f) (pc : Addr)
    (hpc : pc = 0x410c7d#64 ∨ pc = 0x410ec7#64 ∨ pc = 0x410ad9#64) (hrip : f .RIP = pc)
    {k n : Nat} (hk : k ≤ n)
    (hv : (f .GPR)[if pc = 0x410ad9#64 then 7 else 0]! = s + BitVec.ofNat 64 k)
    (h8 : (f .GPR)[8]! = e) :
    ⊢ codeAt 0x4109e0#64 strtodCode -∗ endOut e -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = pc + 8#64 ∧ f' .GPR = f .GPR⌝ -∗ endIn e s n -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc HE K
  rcases hpc with rfl | rfl | rfl
  all_goals
    simp only [show (0x410c7d#64 : Addr) ≠ 0x410ad9#64 by decide,
      show (0x410ec7#64 : Addr) ≠ 0x410ad9#64 by decide, if_true, if_false] at hv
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
/-- `0x410ad9`: no digits; `*end = s` and return `0.0`. -/
theorem sd_ad9 (hpr' : pm'.r = true) {ds : List Byte} (hl : ds.length = 801)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x410ad9#64)
    (h7 : (f .GPR)[7]! = s) (h8 : (f .GPR)[8]! = e)
    (h4 : (f .GPR)[4]! = sp - 40) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x4109e0#64 strtodCode -∗
      sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ bytesQ s dq ps (str ++ [0]) -∗ endOut e -∗
      bytesAt 0x43cf60#64 rwPerm ds -∗ errno -∗ bnAt 0x43cd40#64 -∗
      bnAt 0x43cb20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HF Hs Hr HS HE Hd He HN HM K
  iapply (sd_endst hcfg _ (.inr (.inr rfl)) hrip (s := s) (k := 0) (n := str.length) (Nat.zero_le _)
    (by rw [if_pos rfl, h7]; simp) h8) $$ Hc HE
  iintro %f' %⟨hc', hr', hg'⟩ HE
  iapply (sd_exit hpr' hc' _ (.inr rfl) (by rw [hr']; rfl) (by rw [hg']; exact h4)
    (by rw [hg']; exact h15)
    iprop(sdP s e dq ps str ∗ errno ∗ bnAt 0x43cd40#64 ∗ bnAt 0x43cb20#64)) $$ Hc HF Hs Hr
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
/-- `0x410ec7`: the end of a hexadecimal mantissa; `*end`, then `__make_double`. -/
theorem sd_ec7 (hpr' : pm'.r = true) {ds : List Byte} (hl : ds.length = 801)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x410ec7#64) {k : Nat} (hk : k ≤ str.length)
    (h0 : (f .GPR)[0]! = s + BitVec.ofNat 64 k) (h8 : (f .GPR)[8]! = e)
    (h4 : (f .GPR)[4]! = sp - 40) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x4109e0#64 strtodCode -∗ textCode -∗
      sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ bytesQ s dq ps (str ++ [0]) -∗ endOut e -∗
      bytesAt 0x43cf60#64 rwPerm ds -∗ errno -∗ bnAt 0x43cd40#64 -∗
      bnAt 0x43cb20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Ht HF Hs Hr HS HE Hd He HN HM K
  iapply (sd_endst hcfg _ (.inr (.inl rfl)) hrip hk (by rw [if_neg (by decide)]; exact h0) h8)
    $$ Hc HE
  iintro %f %⟨hcfg, hrip, hg'⟩ HE
  generalize hG : f .GPR = G0 at *
  rw [← hg'] at h4 h15
  simp only [BitVec.reduceAdd] at hrip
  xstep Hc; xstep Hc; xstep Hc
  iapply (sd_call iprop(emp) hcfg _ 0x40e2b0#64 (by simp [sdCalls]) hrip (by sd_r)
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
/-- `0x410c7d`: `*end = s + k`, then the digit post-processing. -/
theorem sd_c7d (hpr' : pm'.r = true) {ds : List Byte} (hl : ds.length = 801) {nd : Nat}
    (hnd : nd ≤ 800) (hd0 : 0 < nd → ds.getD 0 0 ≠ 0)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x410c7d#64) {k : Nat} (hk : k ≤ str.length)
    (h0 : (f .GPR)[0]! = s + BitVec.ofNat 64 k) (h8 : (f .GPR)[8]! = e)
    (h1 : (f .GPR)[1]! = BitVec.ofNat 64 nd)
    (h4 : (f .GPR)[4]! = sp - 40) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x4109e0#64 strtodCode -∗ textCode -∗
      sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ bytesQ s dq ps (str ++ [0]) -∗ endOut e -∗
      bytesAt 0x43cf60#64 rwPerm ds -∗ errno -∗ bnAt 0x43cd40#64 -∗
      bnAt 0x43cb20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Ht HF Hs Hr HS HE Hd He HN HM K
  iapply (sd_endst hcfg _ (.inl rfl) hrip hk (by rw [if_neg (by decide)]; exact h0) h8) $$ Hc HE
  iintro %f' %⟨hc', hr', hg'⟩ HE
  iapply (sd_c85 hpr' hl hnd hd0 hc' (by rw [hr']; rfl) (by rw [hg']; exact h1)
    (by rw [hg']; exact h4) (by rw [hg']; exact h15)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K

end

end SafeJIT.X86.Sep
