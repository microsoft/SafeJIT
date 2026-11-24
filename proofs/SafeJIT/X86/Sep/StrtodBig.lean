/-
`strtod`'s bignum phase (`0x40b325`–): `num = digits * 10^e`, `den = 1`, scaled to 55
significant bits and divided bit by bit, then rounded by `__make_double`.
-/
import SafeJIT.X86.Sep.StrtodCall
import SafeJIT.X86.Sep.LibcSys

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
theorem sd_leBytes_bytesOf : ∀ (n : Nat) (w : BitVec (8 * n)),
    leBytes n (fun j => (bytesOf n w).getD j 0) = w
  | 0, w => by simp [leBytes]; exact (BitVec.eq_nil w).symm
  | n + 1, w => by
    simp only [leBytes, bytesOf, List.getD_cons_zero, List.getD_cons_succ, sd_leBytes_bytesOf n]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h : i < 8
    · simp [h]
    · rw [show 8 + (i - 8) = i by omega]
      simp [h, show i - 8 < 8 * n by omega]

section
variable {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}
  {Gr : Vector (BitVec 64) 16} {s e : Addr} {dq : DFrac} {ps : Perm} {str : List Byte}

set_option maxHeartbeats 4000000 in
/-- `movl $0x22,errno` at `0x40b460`, then the exit. -/
theorem sd_e00 (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40b460#64)
    (h4 : (f .GPR)[4]! = sp - 40) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x40b040#64 strtodCode -∗ sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ sdP s e dq ps str -∗ errno -∗ bnAt 0x447d40#64 -∗
      bnAt 0x447b20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc HF Hs Hr HP He HN HM K
  ihave He := errno_open $$ He
  icases He with ⟨%w, He⟩
  xstep Hc with He writes (bytesOf 4 (0x22#32))
  · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp)
  · simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp)
  · exact writes_store _
  · exact hdat.store (n := 4) (by simp) (by decide) _
  ihave He := errno_intro $$ He
  iapply (sd_exit hpr' hcfg _ (.inl rfl) hrip (by rw [hgpr]; exact h4) (by rw [hgpr]; exact h15)
    iprop(sdP s e dq ps str ∗ errno ∗ bnAt 0x447d40#64 ∗ bnAt 0x447b20#64)) $$ Hc HF Hs Hr [HP He HN HM] K
  iframe HP; iframe He; iframe HN; iexact HM
set_option maxHeartbeats 4000000 in
/-- `0x40b442`: `errno = ERANGE` unless the result is finite (the infinity check). -/
theorem sd_de2 (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40b442#64)
    (h4 : (f .GPR)[4]! = sp - 40) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x40b040#64 strtodCode -∗ sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ sdP s e dq ps str -∗ errno -∗ bnAt 0x447d40#64 -∗
      bnAt 0x447b20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc HF Hs Hr HP He HN HM K
  xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
  split at hrip
  · iapply (sd_e00 hpr' hcfg hrip (by rw [hgpr]; exact h4) (by rw [hgpr]; exact h15)) $$
      Hc HF Hs Hr HP He HN HM K
  xstep Hc
  split at hrip
  · iapply (sd_exit hpr' hcfg _ (.inl rfl) hrip (by rw [hgpr]; exact h4) (by rw [hgpr]; exact h15)
      iprop(sdP s e dq ps str ∗ errno ∗ bnAt 0x447d40#64 ∗ bnAt 0x447b20#64)) $$ Hc HF Hs Hr [HP He HN HM] K
    iframe HP; iframe He; iframe HN; iexact HM
  xstep Hc
  iapply (sd_e00 hpr' hcfg hrip (by rw [hgpr]; exact h4) (by rw [hgpr]; exact h15)) $$
    Hc HF Hs Hr HP He HN HM K

set_option maxHeartbeats 4000000 in
/-- After `__make_double` (`0x40b436`), or `0x40b51e` (overflow in the scaling). -/
theorem sd_fin (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (pc : Addr)
    (hpc : pc = 0x40b436#64 ∨ pc = 0x40b51e#64) (hrip : f .RIP = pc)
    (h4 : (f .GPR)[4]! = sp - 40) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x40b040#64 strtodCode -∗ sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ sdP s e dq ps str -∗ errno -∗ bnAt 0x447d40#64 -∗
      bnAt 0x447b20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc HF Hs Hr HP He HN HM K
  rcases hpc with rfl | rfl
  · xstep Hc; xstep Hc; xstep Hc
    split at hrip
    · iapply (sd_de2 hpr' hcfg hrip (by rw [hgpr]; exact h4) (by rw [hgpr]; exact h15)) $$
        Hc HF Hs Hr HP He HN HM K
    xstep Hc
    split at hrip
    · iapply (sd_e00 hpr' hcfg hrip (by rw [hgpr]; exact h4) (by rw [hgpr]; exact h15)) $$
        Hc HF Hs Hr HP He HN HM K
    · iapply (sd_de2 hpr' hcfg hrip (by rw [hgpr]; exact h4) (by rw [hgpr]; exact h15)) $$
        Hc HF Hs Hr HP He HN HM K
  · xstep Hc; xstep Hc
    iapply (sd_e00 hpr' hcfg hrip (by rw [hgpr]; exact h4) (by rw [hgpr]; exact h15)) $$
      Hc HF Hs Hr HP He HN HM K

set_option hygiene false in
/-- A register fact after some steps. -/
macro "sd_r" : tactic => `(tactic| (rw [hgpr]; simp (disch := decide) only
  [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4, h15]))

variable [SafeJIT.Holds SafeJIT.X86.Sep.make_double_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.bn_set_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_muladd_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.bn_mulpow_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_shl_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.bn_shr1_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_bitlen_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.bn_cmp_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_sub_spec.Stmt]

/-- The head of the division loop, `0x40b3e8`. -/
abbrev sdDivH (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (s e : Addr) (dq : DFrac) (ps : Perm) (str : List Byte) : IP :=
  iprop(∀ f : Regs, ⌜Cfg f ∧ f .RIP = 0x40b3e8#64 ∧ (f .GPR)[4]! = sp - 40 ∧
      (f .GPR)[15]! = Gr[15]!⌝ -∗
    sdFr sp Gr -∗ slots (sp - 80) 5 -∗ bytesQ sp dq' pm' (qword ra) -∗ sdP s e dq ps str -∗
    errno -∗ bnAt 0x447d40#64 -∗ bnAt 0x447b20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
    WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

set_option maxHeartbeats 8000000 in
/-- `0x40b411`: the loop counter; `den >>= 1` and loop, or round. -/
theorem sd_db1 (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40b411#64)
    (h4 : (f .GPR)[4]! = sp - 40) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x40b040#64 strtodCode -∗ textCode -∗ sdDivH E Φ sp ra dq' pm' Gr s e dq ps str -∗
      sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ sdP s e dq ps str -∗ errno -∗ bnAt 0x447d40#64 -∗
      bnAt 0x447b20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht IH HF Hs Hr HP He HN HM K
  xstep Hc; xstep Hc
  split at hrip
  · xstep Hc
    iapply (sd_call iprop(bnAt 0x447b20#64) hcfg _ 0x408710#64 (by simp [sdCalls]) hrip (by sd_r)
      (sdc_bn1 bn_shr1_spec (by sd_r) _)) $$ Hc Ht Hs HM
    iintro %f2 %⟨hc2, hr2, h42, hk2⟩ Hs HM
    have g15 : (f2 .GPR)[15]! = Gr[15]! := by rw [hk2 15 (by decide)]; sd_r
    clear hk2
    simp only [BitVec.reduceAdd] at hr2
    generalize hG2 : f2 .GPR = G2 at *
    xstep Hc
    iapply IH $$ %f2 %⟨hcfg, hrip, by rw [hgpr]; exact h42, by rw [hgpr]; exact g15⟩
      HF Hs Hr HP He HN HM K
  · icases HN with ⟨%hal, HNd, %k, %hk, HNk⟩
    ihave HNk := ptsN_mv (a := 0x447d40#64 + 512) (b := 0x447f40#64) (by decide) $$ HNk
    rw [ptsN_eq_bytes]
    xstep Hc with HNk (v := k)
    · have := hdat.load hfit (n := 4) (off := 0) (by simp)
      simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.zero_add, sd_leBytes_bytesOf] at this
      exact this.trans (congrArg some (sd_leBytes_bytesOf 4 k))
    · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp)
    xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
    iapply (sd_call iprop(emp) hcfg _ 0x408910#64 (by simp [sdCalls]) hrip (by sd_r)
      (sdc_md _)) $$ Hc Ht Hs []
    · iempintro
    iintro %f2 %⟨hc2, hr2, h42, hk2⟩ Hs -
    have g15 : (f2 .GPR)[15]! = Gr[15]! := by rw [hk2 15 (by decide)]; sd_r
    clear hk2
    simp only [BitVec.reduceAdd] at hr2
    rw [← ptsN_eq_bytes]
    ihave HNk := ptsN_mv (b := 0x447d40#64 + 512) (by decide) $$ HNk
    iapply sd_fin hpr' hc2 _ (Or.inl rfl) hr2 h42 g15 $$ Hc HF Hs Hr HP He [HNd HNk] HM K
    isplitr
    · ipureintro; exact hal
    isplitl [HNd]
    · iexact HNd
    iapply cnt_pack hk; iexact HNk

set_option maxHeartbeats 8000000 in
/-- The division loop at `0x40b3e8`. -/
theorem sd_div (hpr' : pm'.r = true) :
    ⊢ codeAt 0x40b040#64 strtodCode -∗ textCode -∗ sdDivH E Φ sp ra dq' pm' Gr s e dq ps str := by
  iintro #Hc #Ht
  iloeb as IH
  iintro %f %⟨hcfg, hrip, h4', h15'⟩ HF Hs Hr HP He HN HM K
  generalize hG : f .GPR = G0 at *
  have h4 := h4'; have h15 := h15'
  clear h4' h15'
  xstep Hc; xstep Hc; xstep Hc
  iapply (sd_call iprop(bnAt 0x447d40#64 ∗ bnAt 0x447b20#64) hcfg _ 0x4087f0#64
    (by simp [sdCalls]) hrip (by sd_r) (sdc_bn2 bn_cmp_spec (by sd_r) (by sd_r) _)) $$ Hc Ht Hs [HN HM]
  · isplitl [HN]
    · iexact HN
    · iexact HM
  iintro %f2 %⟨hc2, hr2, h42, hk2⟩ Hs ⟨HN, HM⟩
  have g15 : (f2 .GPR)[15]! = Gr[15]! := by rw [hk2 15 (by decide)]; sd_r
  clear hk2
  simp only [BitVec.reduceAdd] at hr2
  clear hgpr
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc; xstep Hc
  split at hrip
  · iapply (sd_db1 hpr' hcfg hrip (by rw [hgpr]; exact h42) (by rw [hgpr]; exact g15))
      $$ Hc Ht IH HF Hs Hr HP He HN HM K
  · xstep Hc; xstep Hc; xstep Hc
    have h4 := h42; have h15 := g15
    iapply (sd_call iprop(bnAt 0x447d40#64 ∗ bnAt 0x447b20#64) hcfg _ 0x408850#64
      (by simp [sdCalls]) hrip (by sd_r) (sdc_bn2 bn_sub_spec (by sd_r) (by sd_r) _)) $$ Hc Ht Hs [HN HM]
    · isplitl [HN]
      · iexact HN
      · iexact HM
    iintro %f3 %⟨hc3, hr3, h43, hk3⟩ Hs ⟨HN, HM⟩
    have g15' : (f3 .GPR)[15]! = Gr[15]! := by rw [hk3 15 (by decide)]; sd_r
    simp only [BitVec.reduceAdd] at hr3
    iapply (sd_db1 hpr' hc3 hr3 h43 g15') $$ Hc Ht IH HF Hs Hr HP He HN HM K

set_option maxHeartbeats 8000000 in
/-- `0x40b3c2`: shift `den` by 55; overflow gives 0, else divide. -/
theorem sd_d62 (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40b3c2#64)
    (h4 : (f .GPR)[4]! = sp - 40) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x40b040#64 strtodCode -∗ textCode -∗
      sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ sdP s e dq ps str -∗ errno -∗ bnAt 0x447d40#64 -∗
      bnAt 0x447b20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht HF Hs Hr HP He HN HM K
  xstep Hc; xstep Hc
  iapply (sd_call iprop(bnAt 0x447b20#64) hcfg _ 0x4085d0#64 (by simp [sdCalls]) hrip (by sd_r)
    (sdc_bnk 2 (by decide) bn_shl_spec (by sd_r) _)) $$ Hc Ht Hs HM
  iintro %f2 %⟨hc2, hr2, h42, hk2⟩ Hs HM
  have g15 : (f2 .GPR)[15]! = Gr[15]! := by rw [hk2 15 (by decide)]; sd_r
  clear hk2 hgpr
  simp only [BitVec.reduceAdd] at hr2
  generalize hG2 : f2 .GPR = G2 at *
  have h4 := h42; have h15 := g15
  xstep Hc; xstep Hc
  split at hrip
  · iapply (sd_fin hpr' hcfg _ (Or.inr rfl) hrip (by sd_r) (by sd_r)) $$ Hc HF Hs Hr HP He HN HM K
  · xstep Hc; xstep Hc; xstep Hc
    iapply (sd_div hpr') $$ Hc Ht %f2 %⟨hcfg, hrip, by sd_r, by sd_r⟩ HF Hs Hr HP He HN HM K

set_option maxHeartbeats 8000000 in
/-- `0x40b386`: scale `num`/`den` to 55 bits of quotient. -/
theorem sd_d26 (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40b386#64)
    (h4 : (f .GPR)[4]! = sp - 40) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x40b040#64 strtodCode -∗ textCode -∗
      sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ sdP s e dq ps str -∗ errno -∗ bnAt 0x447d40#64 -∗
      bnAt 0x447b20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht HF Hs Hr HP He HN HM K
  xstep Hc
  iapply (sd_call iprop(bnAt 0x447d40#64) hcfg _ 0x4088d0#64 (by simp [sdCalls]) hrip (by sd_r)
    (sdc_bn1 bn_bitlen_spec (by sd_r) _)) $$ Hc Ht Hs HN
  iintro %f2 %⟨hc2, hr2, h42, hk2⟩ Hs HN
  have g15 : (f2 .GPR)[15]! = Gr[15]! := by rw [hk2 15 (by decide)]; sd_r
  clear hk2 hgpr h4 h15
  simp only [BitVec.reduceAdd] at hr2
  generalize hG2 : f2 .GPR = G2 at *
  have h4 := h42; have h15 := g15
  clear h42 g15
  xstep Hc; xstep Hc
  iapply (sd_call iprop(bnAt 0x447b20#64) hcfg _ 0x4088d0#64 (by simp [sdCalls]) hrip (by sd_r)
    (sdc_bn1 bn_bitlen_spec (by sd_r) _)) $$ Hc Ht Hs HM
  iintro %f3 %⟨hc3, hr3, h43, hk3⟩ Hs HM
  have g15 : (f3 .GPR)[15]! = Gr[15]! := by rw [hk3 15 (by decide)]; sd_r
  clear hk3 hgpr h4 h15
  simp only [BitVec.reduceAdd] at hr3
  generalize hG3 : f3 .GPR = G3 at *
  have h4 := h43; have h15 := g15
  clear h43 g15
  xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
  split at hrip
  · xstep Hc; xstep Hc
    iapply (sd_call iprop(bnAt 0x447b20#64) hcfg _ 0x4085d0#64 (by simp [sdCalls]) hrip (by sd_r)
      (sdc_bnk 2 (by decide) bn_shl_spec (by sd_r) _)) $$ Hc Ht Hs HM
    iintro %f4 %⟨hc4, hr4, h44, hk4⟩ Hs HM
    have g15 : (f4 .GPR)[15]! = Gr[15]! := by rw [hk4 15 (by decide)]; sd_r
    clear hk4 hgpr h4 h15
    simp only [BitVec.reduceAdd] at hr4
    generalize hG4 : f4 .GPR = G4 at *
    have h4 := h44; have h15 := g15
    clear h44 g15
    xstep Hc; xstep Hc
    iapply (sd_d62 hpr' hcfg hrip (by sd_r) (by sd_r)) $$ Hc Ht HF Hs Hr HP He HN HM K
  · xstep Hc
    iapply (sd_call iprop(bnAt 0x447d40#64) hcfg _ 0x4085d0#64 (by simp [sdCalls]) hrip (by sd_r)
      (sdc_bnk 2 (by decide) bn_shl_spec (by sd_r) _)) $$ Hc Ht Hs HN
    iintro %f4 %⟨hc4, hr4, h44, hk4⟩ Hs HN
    have g15 : (f4 .GPR)[15]! = Gr[15]! := by rw [hk4 15 (by decide)]; sd_r
    clear hk4 hgpr h4 h15
    simp only [BitVec.reduceAdd] at hr4
    generalize hG4 : f4 .GPR = G4 at *
    have h4 := h44; have h15 := g15
    clear h44 g15
    xstep Hc
    iapply (sd_d62 hpr' hcfg hrip (by sd_r) (by sd_r)) $$ Hc Ht HF Hs Hr HP He HN HM K

set_option maxHeartbeats 8000000 in
/-- `0x40b36c`: `num *= 10^e` or `den *= 10^-e`. -/
theorem sd_d0c (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40b36c#64)
    (h4 : (f .GPR)[4]! = sp - 40) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x40b040#64 strtodCode -∗ textCode -∗
      sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ sdP s e dq ps str -∗ errno -∗ bnAt 0x447d40#64 -∗
      bnAt 0x447b20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht HF Hs Hr HP He HN HM K
  xstep Hc; xstep Hc; xstep Hc
  split at hrip
  · xstep Hc; xstep Hc; xstep Hc
    iapply (sd_call iprop(bnAt 0x447b20#64) hcfg _ 0x408530#64 (by simp [sdCalls]) hrip (by sd_r)
      (sdc_bnk 4 (by decide) bn_mulpow_spec (by sd_r) _)) $$ Hc Ht Hs HM
    iintro %f2 %⟨hc2, hr2, h42, hk2⟩ Hs HM
    have g15 : (f2 .GPR)[15]! = Gr[15]! := by rw [hk2 15 (by decide)]; sd_r
    clear hk2 hgpr h4 h15
    simp only [BitVec.reduceAdd] at hr2
    generalize hG2 : f2 .GPR = G2 at *
    have h4 := h42; have h15 := g15
    clear h42 g15
    xstep Hc
    iapply (sd_d26 hpr' hcfg hrip (by sd_r) (by sd_r)) $$ Hc Ht HF Hs Hr HP He HN HM K
  · xstep Hc; xstep Hc
    iapply (sd_call iprop(bnAt 0x447d40#64) hcfg _ 0x408530#64 (by simp [sdCalls]) hrip (by sd_r)
      (sdc_bnk 4 (by decide) bn_mulpow_spec (by sd_r) _)) $$ Hc Ht Hs HN
    iintro %f2 %⟨hc2, hr2, h42, hk2⟩ Hs HN
    have g15 : (f2 .GPR)[15]! = Gr[15]! := by rw [hk2 15 (by decide)]; sd_r
    clear hk2 hgpr h4 h15
    simp only [BitVec.reduceAdd] at hr2
    generalize hG2 : f2 .GPR = G2 at *
    have h4 := h42; have h15 := g15
    clear h42 g15
    iapply (sd_d26 hpr' hc2 hr2 (by rw [hG2]; exact h4) (by rw [hG2]; exact h15)) $$ Hc Ht HF Hs Hr HP He HN HM K

end

end SafeJIT.X86.Sep
