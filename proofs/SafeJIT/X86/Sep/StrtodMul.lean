/-
`strtod`'s digit accumulation (`0x40b325`–`0x40b36c`): `num = digits`, `den = 1`.
-/
import SafeJIT.X86.Sep.StrtodBig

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
  [SafeJIT.Holds SafeJIT.X86.Sep.bn_set_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_muladd_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.bn_mulpow_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_shl_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.bn_shr1_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_bitlen_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.bn_cmp_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_sub_spec.Stmt]

/-- `bn_muladd_spec` without the register facts in its postcondition. -/
theorem sd_muladd_weak {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = &__bn_muladd#64) (hpr' : pm'.r = true) :
    ⊢ textCode -∗ bnAt (f .GPR)[7]! -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(bnAt (f .GPR)[7]!)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have M := bn_muladd_spec (E := E) (Φ := Φ) (ra := ra) (dq' := dq') hcfg hrip hpr'
  iintro #Ht HA Hr K
  iapply M $$ Ht HA Hr
  iintro %f2 %hx ⟨HA, -⟩ Hr
  iapply K $$ %f2 %hx HA Hr

set_option maxHeartbeats 8000000 in
/-- `0x40b35d`: `den = 1`. -/
theorem sd_cfd (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40b35d#64)
    (h4 : (f .GPR)[4]! = sp - 40) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x40b040#64 strtodCode -∗ textCode -∗
      sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ sdP s e dq ps str -∗ errno -∗ bnAt 0x447d40#64 -∗
      bnAt 0x447b20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht HF Hs Hr HP He HN HM K
  xstep Hc; xstep Hc
  iapply (sd_call iprop(bnAt 0x447b20#64) hcfg _ 0x408440#64 (by simp [sdCalls]) hrip (by sd_r)
    (sdc_bn1 bn_set_spec (by sd_r) _)) $$ Hc Ht Hs HM
  iintro %f2 %⟨hc2, hr2, h42, hk2⟩ Hs HM
  have g15 : (f2 .GPR)[15]! = Gr[15]! := by rw [hk2 15 (by decide)]; sd_r
  simp only [BitVec.reduceAdd] at hr2
  iapply (sd_d0c hpr' hc2 hr2 h42 g15) $$ Hc Ht HF Hs Hr HP He HN HM K

/-- The `muladd` loop at `0x40b340`, at digit `j` of `n`. -/
abbrev sdMulL (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (s e : Addr) (dq : DFrac) (ps : Perm) (str : List Byte)
    (ds : List Byte) (n j : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x40b340#64 → (f .GPR)[12]! = 0x447f60#64 + BitVec.ofNat 64 j →
    (f .GPR)[13]! = 0x447f60#64 + BitVec.ofNat 64 n →
    (f .GPR)[4]! = sp - 40 → (f .GPR)[15]! = Gr[15]! →
    ⊢ codeAt 0x40b040#64 strtodCode -∗ textCode -∗
      sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ bytesQ s dq ps (str ++ [0]) -∗ endIn e s str.length -∗
      bytesAt 0x447f60#64 rwPerm ds -∗ errno -∗ bnAt 0x447d40#64 -∗
      bnAt 0x447b20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

set_option maxHeartbeats 8000000 in
theorem sd_mul_iter (hpr' : pm'.r = true) {ds : List Byte} (hl : ds.length = 801) {n j : Nat}
    (hn : n ≤ 801) (hj : j < n)
    (hnext : j + 1 < n → sdMulL E Φ sp ra dq' pm' Gr s e dq ps str ds n (j + 1)) :
    sdMulL E Φ sp ra dq' pm' Gr s e dq ps str ds n j := by
  intro f hcfg hrip h12 h13 h4 h15
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht HF Hs Hr HS HE Hd He HN HM K
  xstep Hc with Hd (v := ds.getD j 0)
  · rw [h12]; exact (huser j (by omega)).canonical
  · rw [h12]; exact hdat.load1 (by omega)
  · rw [h12]; exact hdat.readable hfit rfl (by omega)
  xstep Hc; xstep Hc; xstep Hc
  iapply (sd_call iprop(bnAt 0x447d40#64) hcfg _ 0x408460#64 (by simp [sdCalls]) hrip (by sd_r)
    (sdc_bn1 sd_muladd_weak (by sd_r) _)) $$ Hc Ht Hs HN
  iintro %f2 %⟨hc2, hr2, h42, hk2⟩ Hs HN
  have g15 : (f2 .GPR)[15]! = Gr[15]! := by rw [hk2 15 (by decide)]; sd_r
  have g12 : (f2 .GPR)[12]! = 0x447f60#64 + BitVec.ofNat 64 (j + 1) := by
    rw [hk2 12 (by decide)]; sd_r; rw [h12, BitVec.add_assoc, BitVec.ofNat_add]
  have g13 : (f2 .GPR)[13]! = 0x447f60#64 + BitVec.ofNat 64 n := by
    rw [hk2 13 (by decide)]; sd_r; exact h13
  clear hk2 hgpr h4 h15 h12 h13
  simp only [BitVec.reduceAdd] at hr2
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc; xstep Hc
  rw [g13, g12] at hrip
  by_cases hjn : j + 1 = n
  · rw [if_neg (by subst hjn; simp)] at hrip
    iapply (sd_cfd hpr' hcfg hrip (by rw [hgpr]; exact h42) (by rw [hgpr]; exact g15)) $$
      Hc Ht HF Hs Hr [HS HE Hd] He HN HM K
    isplitl [HS]
    · iexact HS
    isplitl [HE]
    · iexact HE
    iexists ds
    isplitr
    · ipureintro; exact hl
    · iexact Hd
  · have hne : (0x447f60#64 + BitVec.ofNat 64 n) - (0x447f60#64 + BitVec.ofNat 64 (j + 1)) ≠ 0 := by
      intro h; apply hjn
      have := congrArg BitVec.toNat h
      simp [BitVec.toNat_sub, BitVec.toNat_add] at this; omega
    split at hrip
    · iapply (hnext (by omega) f2 hcfg hrip (by rw [hgpr]; exact g12) (by rw [hgpr]; exact g13)
        (by rw [hgpr]; exact h42) (by rw [hgpr]; exact g15)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K
    · rename_i hc; exfalso
      revert hc hne
      generalize 0x447f60#64 + BitVec.ofNat 64 n - (0x447f60#64 + BitVec.ofNat 64 (j + 1)) = d
      intro hne hc; apply hc
      cases hb : (d == 0#64) <;> simp_all

theorem sd_mul_loop (hpr' : pm'.r = true) {ds : List Byte} (hl : ds.length = 801) {n : Nat}
    (hn : n ≤ 801) : ∀ k j, n = j + k + 1 → sdMulL E Φ sp ra dq' pm' Gr s e dq ps str ds n j
  | 0, j, h => sd_mul_iter hpr' hl hn (by omega) (fun _ => by omega)
  | k + 1, j, h => sd_mul_iter hpr' hl hn (by omega) (fun _ => sd_mul_loop hpr' hl hn k (j + 1) (by omega))

set_option maxHeartbeats 8000000 in
/-- `0x40b325`: `num = digits`, `den = 1`, for `n` digits in `dig`. -/
theorem sd_mul (hpr' : pm'.r = true) {ds : List Byte} (hl : ds.length = 801) {n : Nat} (hn : n ≤ 801)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40b325#64)
    (h13 : (f .GPR)[13]! = BitVec.ofNat 64 n) (h14 : ((f .GPR)[14]!).setWidth 32 = BitVec.ofNat 32 n)
    (h4 : (f .GPR)[4]! = sp - 40) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x40b040#64 strtodCode -∗ textCode -∗
      sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ bytesQ s dq ps (str ++ [0]) -∗ endIn e s str.length -∗
      bytesAt 0x447f60#64 rwPerm ds -∗ errno -∗ bnAt 0x447d40#64 -∗
      bnAt 0x447b20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht HF Hs Hr HS HE Hd He HN HM K
  xstep Hc; xstep Hc; xstep Hc
  iapply (sd_call iprop(bnAt 0x447d40#64) hcfg _ 0x408440#64 (by simp [sdCalls]) hrip (by sd_r)
    (sdc_bn1 bn_set_spec (by sd_r) _)) $$ Hc Ht Hs HN
  iintro %f2 %⟨hc2, hr2, h42, hk2⟩ Hs HN
  have g15 : (f2 .GPR)[15]! = Gr[15]! := by rw [hk2 15 (by decide)]; sd_r
  have g12 : (f2 .GPR)[12]! = 0x447f60#64 := by rw [hk2 12 (by decide)]; sd_r
  have g13 : (f2 .GPR)[13]! = BitVec.ofNat 64 n := by rw [hk2 13 (by decide)]; sd_r; exact h13
  have g14 : ((f2 .GPR)[14]!).setWidth 32 = BitVec.ofNat 32 n := by
    rw [hk2 14 (by decide)]; sd_r; exact h14
  clear hk2 hgpr h4 h15 h13 h14
  simp only [BitVec.reduceAdd] at hr2
  generalize hG2 : f2 .GPR = G2 at *
  have h4 := h42; have h15 := g15
  xstep Hc
  have k14 : ((f2 .GPR)[14]!).setWidth 32 = BitVec.ofNat 32 n := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g14
  xstep Hc; xstep Hc
  simp only [gpr32, k14] at hrip
  have hmsb : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [hmsb] at hrip
  by_cases h0 : n = 0
  · subst h0
    rw [if_pos (by decide)] at hrip
    iapply (sd_cfd hpr' hcfg hrip (by sd_r) (by sd_r)) $$ Hc Ht HF Hs Hr [HS HE Hd] He HN HM K
    isplitl [HS]
    · iexact HS
    isplitl [HE]
    · iexact HE
    iexists ds
    isplitr
    · ipureintro; exact hl
    · iexact Hd
  · rw [if_neg (by
      have : (BitVec.ofNat 32 n == 0#32) = false := by
        apply beq_false_of_ne; intro h; apply h0
        have := congrArg BitVec.toNat h; simp at this; omega
      simp [this])] at hrip
    xstep Hc
    iapply (sd_mul_loop hpr' hl hn (n - 1) 0 (by omega) _ hcfg hrip
      (by sd_r; rw [g12]; rfl) (by sd_r; rw [g13, g12, BitVec.add_comm])
      (by sd_r) (by sd_r)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K

end

end SafeJIT.X86.Sep
