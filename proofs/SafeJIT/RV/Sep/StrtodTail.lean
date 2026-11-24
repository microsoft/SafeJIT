import SafeJIT.RV.Sep.Intf.StrtodTail
import SafeJIT.RV.Sep.Intf.Math
import SafeJIT.RV.Sep.Intf.Printf

set_option linter.unusedSectionVars false

/-!
# `strtod`, part 1: state, frames, and the back end

The resources and frames of `strtod` (`4000d758`) in separation logic, and the code after the
digits have been parsed: the hex-float loop, the bignum setup (`num = digits`, `den = 1`,
scaling by `10^e`), the long division, and the epilogues building the double.
-/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

variable [Holds SafeJIT.Sep.bn_bitlen_spec.Stmt]
variable [Holds SafeJIT.Sep.bn_cmp_spec.Stmt]
variable [Holds SafeJIT.Sep.bn_muladd_spec.Stmt]
variable [Holds SafeJIT.Sep.bn_mulpow_spec.Stmt]
variable [Holds SafeJIT.Sep.bn_set_spec.Stmt]
variable [Holds SafeJIT.Sep.bn_shl_spec.Stmt]
variable [Holds SafeJIT.Sep.bn_shr1_spec.Stmt]
variable [Holds SafeJIT.Sep.bn_sub_spec.Stmt]
variable [Holds SafeJIT.Sep.make_double_spec.Stmt]
set_option linter.unusedSectionVars false

section sdk
variable (x f : Nat → BitVec 64) (dq : DFrac) (ps : Perm) (str : List Byte) (Φ : Byte → IP)

/-- The frame with everything saved. -/
abbrev sdF3 : IP :=
  iprop(slots (x 2 - 112) 6 ∗ sv (x 2 - 64) (x 22) ∗ sv (x 2 - 64 + 8) (x 21) ∗ sv (x 2 - 64 + 8 + 8) (x 20) ∗
    sv (x 2 - 64 + 8 + 8 + 8) (x 19) ∗ sv (x 2 - 64 + 8 + 8 + 8 + 8) (x 18) ∗
    sv (x 2 - 64 + 8 + 8 + 8 + 8 + 8) (x 9) ∗ sv (x 2 - 64 + 8 + 8 + 8 + 8 + 8 + 8) (x 8) ∗
    sv (x 2 - 64 + 8 + 8 + 8 + 8 + 8 + 8 + 8) (x 1))

abbrev sdM3 (ds : List Byte) : IP := iprop(sdF3 x ∗ sdOut x dq ps str ds ∗ sdK x f dq ps str Φ)

end sdk

/-- Borrow the count word of a `bn`. -/
theorem bnAt_cnt {a : Addr} : bnAt a ⊢ ∃ k : BitVec (8 * 4), ptsN (a + 512) (.own 1) rwPerm 4 k ∗
    (ptsN (a + 512) (.own 1) rwPerm 4 k -∗ bnAt a) := by
  iintro ⟨%ha, HD, ⟨%k, %hk, HN⟩⟩
  iexists k; iframe HN
  iintro HN
  isplitr; · ipureintro; exact ha
  iframe HD; iexists k; iframe HN; ipureintro; exact hk

section sdp
variable {x f : Nat → BitVec 64} {dq : DFrac} {ps : Perm} {str : List Byte} {Φ : Byte → IP}

variable (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
include hx0 hgp hsp

set_option maxHeartbeats 4000000 in
/-- `d878`: restore `ra`, `s3` and return. -/
theorem sd_ret {y g : Nat → BitVec 64} {ds : List Byte} (hy : S1 x y) (hg : FAgS f g) (hl : ds.length = 801) :
    ⊢ textCode -∗ sdM1 x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0x120#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hy, hy2⟩ := hy
  iintro #Hc ⟨⟨Hl, H0, H1, H2, H3, H4, H5, H6, H7⟩, HO, K⟩
  sl_step Hc with H7
  sl_step Hc with H3
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  iapply K $$ %z %g [] [Hl H0 H1 H2 H3 H4 H5 H6 H7] [HO]
  · ipureintro; exact ⟨by rw [← hz]; restore_clob hy, hg⟩
  · sd_close
  · iexists ds; isplitr; · ipureintro; exact hl
    iexact HO

/-- Registers in phase 3. -/
def S3 (x y : Nat → BitVec 64) : Prop :=
  Clobbers x y (1 :: 2 :: 19 :: 21 :: 9 :: 18 :: 20 :: 8 :: 22 :: callerSaved) ∧ y 2 = x 2 - 64

/-- The `num = num * 10 + dig[i]` loop's invariant at `d9d4`. -/
abbrev sdMaL (x f : Nat → BitVec 64) (dq : DFrac) (ps : Perm) (str : List Byte) (Φ : Byte → IP)
    (g : Nat → BitVec 64) (ds : List Byte) (k : Nat) : IP :=
  iprop(∀ i y, ⌜S3 x y ∧ y 20 = sdNum ∧ y 21 = sdDig ∧ i < k ∧ y 8 = sdDig + BitVec.ofNat 64 i ∧
      y 22 = sdDig + BitVec.ofNat 64 k⌝ -∗
    sdM3 x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0x27c#64, y, g⟩) {{ Φ }})

/-- The division loop's invariant (at `da78` or `daa0`). -/
abbrev sdDivL (x f : Nat → BitVec 64) (dq : DFrac) (ps : Perm) (str : List Byte) (Φ : Byte → IP)
    (g : Nat → BitVec 64) (ds : List Byte) (pc : BitVec 64) : IP :=
  iprop(∀ y, ⌜S3 x y ∧ y 20 = sdNum ∧ y 9 = sdDen ∧ y 21 = sdDig⌝ -∗
    sdM3 x f dq ps str Φ ds -∗ WP (AExpr.run ⟨pc, y, g⟩) {{ Φ }})

set_option maxHeartbeats 4000000 in

spec_holds sd_md := by
  obtain ⟨hy, hy2⟩ := hy
  iintro #Hc ⟨⟨Hl, H0, H1, H2, H3, H4, H5, H6, H7⟩, HO, K⟩
  sl_step Hc with H7
  sl_step Hc with H3
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hzc : Clobbers x z callerSaved := by rw [← hz]; restore_clob hy
  have ez1 : z 1 = x 1 := by rw [← hz]; sl_simp
  iapply make_double_spec z g Φ ((hzc 0 (by decide)).trans hx0) $$ Hc
  unfold mathK
  iintro %x' %r %hc
  rw [ez1]
  iapply K $$ %x' %(updF g 10 r) [] [Hl H0 H1 H2 H3 H4 H5 H6 H7] [HO]
  · ipureintro; exact ⟨hzc.trans (hc.mono (by unfold mathRegs callerSaved; decide)), hg.updF r⟩
  · sd_close
  · iexists ds; isplitr; · ipureintro; exact hl
    iexact HO

set_option maxHeartbeats 4000000 in

spec_holds sd_none := by
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #Hc ⟨HF, ⟨HS, HE, HO⟩, K⟩
  sl_step Hc
  sl_cases hz
  · sl_step Hc
    iapply sd_ret hx0 hgp hsp (hy := hy) (hg := hg.updF _) hl $$ Hc [HF HS HO K]
    isplitl [HF]; · iexact HF
    isplitl [HS HO]; · isplitl [HS]; · iexact HS
                       isplitr; · ileft; ipureintro; rw [← h11]; simpa using hz
                       iexact HO
    iexact K
  icases HE with (%h0 | ⟨%hal8, %w8, HW⟩)
  · exact (hz (h11.trans h0)).elim
  sl_step Hc
  sl_step Hc
  iapply sd_ret hx0 hgp hsp (hy := hy) (hg := hg.updF _) hl $$ Hc [HF HS HW HO K]
  isplitl [HF]; · iexact HF
  isplitl [HS HW HO]
  · isplitl [HS]; · iexact HS
    isplitl [HW]
    · iright; isplitr; · ipureintro; exact hal8
      iexists 0; isplitr; · ipureintro; omega
      end_val
    iexact HO
  iexact K

set_option maxHeartbeats 4000000 in
/-- `dae4`: restore everything and return. -/
theorem sd_epi {y g : Nat → BitVec 64} {ds : List Byte} (hy : S3 x y) (hg : FAgS f g) (hl : ds.length = 801) :
    ⊢ textCode -∗ sdM3 x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0x38c#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hy, hy2⟩ := hy
  iintro #Hc ⟨⟨Hl, H0, H1, H2, H3, H4, H5, H6, H7⟩, HO, K⟩
  sl_step Hc with H6
  sl_step Hc with H7
  sl_step Hc with H5
  sl_step Hc with H4
  sl_step Hc with H2
  sl_step Hc with H1
  sl_step Hc with H0
  sl_step Hc with H3
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  iapply K $$ %z %g [] [Hl H0 H1 H2 H3 H4 H5 H6 H7] [HO]
  · ipureintro; exact ⟨by rw [← hz]; restore_clob hy, hg⟩
  · sd_close
  · iexists ds; isplitr; · ipureintro; exact hl
    iexact HO

set_option maxHeartbeats 4000000 in
/-- `dadc`: set `errno` and return. -/
theorem sd_err {y g : Nat → BitVec 64} {ds : List Byte} (hy : S3 x y) (hg : FAgS f g) (hl : ds.length = 801) :
    ⊢ textCode -∗ sdM3 x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0x384#64, y, g⟩) {{ Φ }} := by
  have hy3 : y 3 = gpAddr := (hy.1 3 (by decide)).trans hgp
  iintro #Hc ⟨HF, ⟨HS, HE, Herr, HO⟩, K⟩
  sl_step Hc
  ihave ⟨%e, Herr⟩ := errno_open $$ Herr
  sl_step Hc with Herr
  ihave Herr := errno_intro $$ Herr
  iapply sd_epi hx0 hgp hsp (hy := ⟨hy.1.trans (by unfold callerSaved; clobbers), by sl_simp; exact hy.2⟩)
    (hg := hg) hl $$ Hc [HF HS HE Herr HO K]
  isplitl [HF]; · iexact HF
  isplitl [HS HE Herr HO]; · sdo_close
  iexact K

set_option maxHeartbeats 4000000 in
/-- `dc28`: restore, set `errno` and tail-call `__make_double`. -/
theorem sd_md2 {y g : Nat → BitVec 64} {ds : List Byte} (hy : S2 x y) (hg : FAgS f g) (hl : ds.length = 801) :
    ⊢ textCode -∗ sdM2 x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0x4d0#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hy, hy2⟩ := hy
  have hy3 : y 3 = gpAddr := (hy 3 (by decide)).trans hgp
  iintro #Hc ⟨⟨Hl, H0, H1, H2, H3, H4, H5, H6, H7⟩, ⟨HS, HE, Herr, HO⟩, K⟩
  sl_step Hc with H5
  sl_step Hc with H4
  sl_step Hc with H1
  sl_step Hc with H7
  sl_step Hc with H3
  sl_step Hc
  ihave ⟨%e, Herr⟩ := errno_open $$ Herr
  sl_step Hc with Herr
  ihave Herr := errno_intro $$ Herr
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hzc : Clobbers x z callerSaved := by rw [← hz]; restore_clob hy
  have ez1 : z 1 = x 1 := by rw [← hz]; sl_simp
  iapply make_double_spec z g Φ ((hzc 0 (by decide)).trans hx0) $$ Hc
  unfold mathK
  iintro %x' %r %hc
  rw [ez1]
  iapply K $$ %x' %(updF g 10 r) [] [Hl H0 H1 H2 H3 H4 H5 H6 H7] [HS HE Herr HO]
  · ipureintro; exact ⟨hzc.trans (hc.mono (by unfold mathRegs callerSaved; decide)), hg.updF r⟩
  · sd_close
  · iexists ds; isplitr; · ipureintro; exact hl
    sdo_close

set_option maxHeartbeats 4000000 in
/-- `daac`: build the double from the quotient; flag `0`/`inf` through `errno`. -/
theorem sd_final {y g : Nat → BitVec 64} {ds : List Byte} (hy : S3 x y) (hg : FAgS f g) (hl : ds.length = 801)
    (h21 : y 21 = sdDig) :
    ⊢ textCode -∗ sdM3 x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0x354#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #Hc ⟨HF, ⟨HS, HE, Herr, HD, HN, HM⟩, K⟩
  ihave ⟨%k, HNk, HNw⟩ := bnAt_cnt $$ HN
  sl_step Hc with HNk
  ihave HN := HNw $$ HNk
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs z hz
  have hyz : S3 x z := ⟨hy.1.trans (by rw [← hz]; unfold callerSaved; clobbers), by rw [← hz]; sl_simp; exact hy.2⟩
  have ez1 : z 1 = &strtod+0x36c#64 := by rw [← hz]; sl_simp
  iapply make_double_spec z g Φ ((hyz.1 0 (by decide)).trans hx0) $$ Hc
  unfold mathK
  iintro %x' %r %hc
  rw [ez1]; simp only [BitVec.reduceAnd]
  have hx' : S3 x x' := ⟨hyz.1.trans (hc.mono (by unfold mathRegs callerSaved; decide)),
    by rw [← hyz.2]; exact hc 2 (by decide)⟩
  have hg' := hg.updF r
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases h1
  · iapply sd_err hx0 hgp hsp (hy := ⟨hx'.1.trans (by unfold callerSaved; clobbers), by sl_simp; exact hx'.2⟩)
      (hg := hg'.upd 15 (by decide) _) hl $$ Hc [HF HS HE Herr HD HN HM K]
    isplitl [HF]; · iexact HF
    isplitl [HS HE Herr HD HN HM]; · sdo_close
    iexact K
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases h2
  · iapply sd_epi hx0 hgp hsp (hy := ⟨hx'.1.trans (by unfold callerSaved; clobbers), by sl_simp; exact hx'.2⟩)
      (hg := (hg'.upd 15 (by decide) _).upd 14 (by decide) _) hl $$ Hc [HF HS HE Herr HD HN HM K]
    isplitl [HF]; · iexact HF
    isplitl [HS HE Herr HD HN HM]; · sdo_close
    iexact K
  iapply sd_err hx0 hgp hsp (hy := ⟨hx'.1.trans (by unfold callerSaved; clobbers), by sl_simp; exact hx'.2⟩)
    (hg := (hg'.upd 15 (by decide) _).upd 14 (by decide) _) hl $$ Hc [HF HS HE Herr HD HN HM K]
  isplitl [HF]; · iexact HF
  isplitl [HS HE Herr HD HN HM]; · sdo_close
  iexact K

set_option maxHeartbeats 4000000 in
/-- `dca0`: the end of the hex path; store `*end`, build the double, flag `inf`. -/
theorem sd_hexend {y g : Nat → BitVec 64} {ds : List Byte} {i : Nat} (hy : S1 x y) (hg : FAgS f g)
    (hl : ds.length = 801) (h11 : y 11 = x 11) (hi : i ≤ str.length) (h15 : y 15 = x 10 + BitVec.ofNat 64 i) :
    ⊢ textCode -∗ sdM1W x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0x548#64, y, g⟩) {{ Φ }} := by
  have tail : ∀ y', S1 x y' → ⊢ textCode -∗ sdM1 x f dq ps str Φ ds -∗
      WP (AExpr.run ⟨&strtod+0x550#64, y', g⟩) {{ Φ }} := by
    intro y' hy'
    iintro #Hc ⟨HF, ⟨HS, HE, Herr, HO⟩, K⟩
    sl_step Hc; sl_step Hc; sl_step Hc
    sl_regs z hz
    have hyz : S1 x z := ⟨hy'.1.trans (by rw [← hz]; unfold callerSaved; clobbers), by rw [← hz]; sl_simp; exact hy'.2⟩
    have ez1 : z 1 = &strtod+0x55c#64 := by rw [← hz]; sl_simp
    iapply make_double_spec z g Φ ((hyz.1 0 (by decide)).trans hx0) $$ Hc
    unfold mathK
    iintro %x' %r %hc
    rw [ez1]; simp only [BitVec.reduceAnd]
    have hx' : S1 x x' := ⟨hyz.1.trans (hc.mono (by unfold mathRegs callerSaved; decide)),
      by rw [← hyz.2]; exact hc 2 (by decide)⟩
    have hx3 : x' 3 = gpAddr := (hx'.1 3 (by decide)).trans hgp
    have hg' := hg.updF r
    have hx0' : x' 0 = 0 := (hx'.1 0 (by decide)).trans hx0
    sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
    sl_cases h1
    · iapply sd_ret hx0 hgp hsp (hy := ⟨hx'.1.trans (by unfold callerSaved; clobbers), by sl_simp; exact hx'.2⟩)
        (hg := (hg'.upd 14 (by decide) _).upd 15 (by decide) _) hl $$ Hc [HF HS HE Herr HO K]
      isplitl [HF]; · iexact HF
      isplitl [HS HE Herr HO]; · sdo_close
      iexact K
    sl_step Hc
    ihave ⟨%e, Herr⟩ := errno_open $$ Herr
    sl_step Hc with Herr
    ihave Herr := errno_intro $$ Herr
    sl_step Hc
    iapply sd_ret hx0 hgp hsp (hy := ⟨hx'.1.trans (by unfold callerSaved; clobbers), by sl_simp; exact hx'.2⟩)
      (hg := (hg'.upd 14 (by decide) _).upd 15 (by decide) _) hl $$ Hc [HF HS HE Herr HO K]
    isplitl [HF]; · iexact HF
    isplitl [HS HE Herr HO]; · sdo_close
    iexact K
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #Hc ⟨HF, ⟨HS, HE, HO⟩, K⟩
  sl_step Hc
  sl_cases hz
  · iapply tail y hy $$ Hc [HF HS HO K]
    isplitl [HF]; · iexact HF
    isplitl [HS HO]; · isplitl [HS]; · iexact HS
                       isplitr; · ileft; ipureintro; rw [← h11]; simpa using hz
                       iexact HO
    iexact K
  icases HE with (%h0 | ⟨%hal8, %w8, HW⟩)
  · exact (hz (h11.trans h0)).elim
  sl_step Hc
  iapply tail _ ⟨hy.1.trans (by unfold callerSaved; clobbers), by sl_simp; exact hy.2⟩ $$ Hc [HF HS HW HO K]
  isplitl [HF]; · iexact HF
  isplitl [HS HW HO]
  · isplitl [HS]; · iexact HS
    isplitl [HW]
    · iright; isplitr; · ipureintro; exact hal8
      iexists i; isplitr; · ipureintro; exact hi
      end_val
    iexact HO
  iexact K

set_option maxHeartbeats 4000000 in

spec_holds sd_hex_loop := by
  iintro #Hc
  iloeb as IH
  iintro %i %y %⟨hy, hi, h15, h11, h17⟩ ⟨HF, ⟨HS, HE, HO⟩, K⟩
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  ihave ⟨Hb, Hw⟩ := bytesQ_read (str ++ [0]) i (x 10) (by simp; omega) $$ HS
  sl_step Hc with Hb
  ihave HS := Hw $$ Hb
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases hb
  · iapply sd_hexend hx0 hgp hsp (hy := ⟨hy.1.trans (by unfold callerSaved; clobbers), by sl_simp; exact hy.2⟩)
      (hg := hg) hl (by sl_simp; exact h11) (i := i) hi (by sl_simp; try exact h15) $$ Hc [HF HS HE HO K]
    isplitl [HF]; · iexact HF
    isplitl [HS HE HO]; · isplitl [HS]; · iexact HS
                          isplitl [HE]; · iexact HE
                          iexact HO
    iexact K
  have hil : i < str.length := by
    rcases Nat.lt_or_ge i str.length with hn | hn
    · exact hn
    rw [show i = str.length by omega, cstr_getD_len, h17] at hb; exact absurd hb (by decide)
  sl_run Hc Hv Hhi to &strtod+0x410, &strtod+0x548
  all_goals first
    | (iapply sd_hexend hx0 hgp hsp (hy := ⟨hy.1.trans (by unfold callerSaved; clobbers), by sl_simp; exact hy.2⟩)
          (hg := hg) hl (by sl_simp; exact h11) (i := i) hi (by sl_simp; try exact h15) $$ Hc [HF HS HE HO K]
       isplitl [HF]; · iexact HF
       isplitl [HS HE HO]; · isplitl [HS]; · iexact HS
                             isplitl [HE]; · iexact HE
                             iexact HO
       iexact K)
    | (iapply IH $$ %(i + 1) %_ [] [HF HS HE HO K]
       · ipureintro
         refine ⟨⟨hy.1.trans (by unfold callerSaved; clobbers), by sl_simp; exact hy.2⟩, hil, ?_, ?_, ?_⟩
         · sl_simp; rw [h15]; bv_omega
         all_goals sl_simp; assumption
       isplitl [HF]; · iexact HF
       isplitl [HS HE HO]; · isplitl [HS]; · iexact HS
                             isplitl [HE]; · iexact HE
                             iexact HO
       iexact K)

set_option maxHeartbeats 4000000 in
/-- `daa0`: count down; shift `den` right and loop, or build the result. -/
theorem sd_div_tail {g : Nat → BitVec 64} {ds : List Byte} (hg : FAgS f g) (hl : ds.length = 801) :
    ⊢ textCode -∗ □ sdDivL x f dq ps str Φ g ds &strtod+0x320#64 -∗ sdDivL x f dq ps str Φ g ds &strtod+0x348#64 := by
  iintro #Hc #IH %y %⟨hy, h20, h9, h21⟩ ⟨HF, ⟨HS, HE, Herr, HD, HN, HM⟩, K⟩
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases hs
  · sl_step Hc
    sl_regs z hz
    have Ps := bn_shr1_spec z g Φ (by subst hz; sl_simp; try exact hy0)
    have hz10 : z 10 = sdDen := by subst hz; sl_simp; exact h9
    have hz1 : z 1 = &strtod+0x4bc#64 := by subst hz; sl_simp
    rw [hz10] at Ps; simp only [bnK, hz1, BitVec.reduceAnd] at Ps
    iapply Ps $$ Hc HM
    iintro %x1 %hc HM
    clear Ps
    have hx1 : S3 x x1 := by s3_clob hy
    sl_step Hc
    iapply IH $$ %x1 [] [HF HS HE Herr HD HN HM K]
    · ipureintro; exact ⟨hx1, by s3_call 20, by s3_call 9, by s3_call 21⟩
    sdm_close
  iapply sd_final hx0 hgp hsp (hy := ⟨hy.1.trans (by unfold callerSaved; clobbers), by sl_simp; exact hy.2⟩)
    (hg := hg) hl (by sl_simp; exact h21) $$ Hc [HF HS HE Herr HD HN HM K]
  sdm_close

set_option maxHeartbeats 4000000 in
/-- The long division loop at `da78`. -/
theorem sd_div_loop {g : Nat → BitVec 64} {ds : List Byte} (hg : FAgS f g) (hl : ds.length = 801) :
    ⊢ textCode -∗ sdDivL x f dq ps str Φ g ds &strtod+0x320#64 := by
  iintro #Hc
  iloeb as IH
  iintro %y %⟨hy, h20, h9, h21⟩ ⟨HF, ⟨HS, HE, Herr, HD, HN, HM⟩, K⟩
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have T := sd_div_tail hx0 hgp hsp (dq := dq) (ps := ps) (str := str) (Φ := Φ) hg hl
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs z hz
  have Pc := bn_cmp_spec z g Φ (by subst hz; sl_simp; try exact hy0)
  have hz10 : z 10 = sdNum := by subst hz; sl_simp; exact h20
  have hz11 : z 11 = sdDen := by subst hz; sl_simp; exact h9
  have hz1 : z 1 = &strtod+0x32c#64 := by subst hz; sl_simp
  rw [hz10, hz11] at Pc; simp only [bn2K, hz1, BitVec.reduceAnd] at Pc
  iapply Pc $$ Hc HN HM
  iintro %x1 %hc HN HM
  clear Pc
  have hx1 : S3 x x1 := by s3_clob hy
  have e20 : x1 20 = sdNum := by s3_call 20
  have e9 : x1 9 = sdDen := by s3_call 9
  have e21 : x1 21 = sdDig := by s3_call 21
  have hx10 : x1 0 = 0 := (hx1.1 0 (by decide)).trans hx0
  clear hc hz hz10 hz11 hz1 z
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases hn
  · iapply T $$ Hc IH %_ [] [HF HS HE Herr HD HN HM K]
    · ipureintro
      refine ⟨⟨hx1.1.trans (by unfold callerSaved; clobbers), by sl_simp; exact hx1.2⟩, ?_, ?_, ?_⟩ <;>
        sl_simp <;> assumption
    sdm_close
  sl_step Hc
  sl_regs z hz
  have Pc := bn_sub_spec z g Φ (by subst hz; sl_simp; try exact hx10)
  have hz10 : z 10 = sdNum := by subst hz; sl_simp; exact e20
  have hz11 : z 11 = sdDen := by subst hz; sl_simp; exact e9
  have hz1 : z 1 = &strtod+0x344#64 := by subst hz; sl_simp
  rw [hz10, hz11] at Pc; simp only [bn2K, hz1, BitVec.reduceAnd] at Pc
  iapply Pc $$ Hc HN HM
  iintro %x2 %hc HN HM
  clear Pc
  have hx2 : S3 x x2 := ⟨hx1.1.trans (Clobbers.trans (by subst hz; unfold callerSaved; clobbers)
    (hc.mono (by unfold callerSaved; decide))), (hc 2 (by decide)).trans (by subst hz; sl_simp; exact hx1.2)⟩
  sl_step Hc
  iapply T $$ Hc IH %_ [] [HF HS HE Herr HD HN HM K]
  · ipureintro
    refine ⟨⟨hx2.1.trans (by unfold callerSaved; clobbers), by sl_simp; exact hx2.2⟩, ?_, ?_, ?_⟩ <;>
      sl_simp
    all_goals exact (hc _ (by decide)).trans (by subst hz; sl_simp; assumption)
  sdm_close

set_option maxHeartbeats 4000000 in
/-- `da58`: shift `den`, check for overflow, then divide. -/
theorem sd_da58 {y g : Nat → BitVec 64} {ds : List Byte} (hy : S3 x y) (hg : FAgS f g) (hl : ds.length = 801)
    (h20 : y 20 = sdNum) (h9 : y 9 = sdDen) (h21 : y 21 = sdDig) :
    ⊢ textCode -∗ sdM3 x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0x300#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #Hc ⟨HF, ⟨HS, HE, Herr, HD, HN, HM⟩, K⟩
  sl_step Hc; sl_step Hc; sl_step Hc
  sd_bn bn_shl_spec (&strtod+0x30c#64) at sdDen by exact h9
  iapply Ps $$ Hc HM
  clear Ps
  iintro %x1 %hc HM
  have hx1 : S3 x x1 := by s3_clob hy
  have e20 : x1 20 = sdNum := by s3_call 20
  have e9 : x1 9 = sdDen := by s3_call 9
  have e21 : x1 21 = sdDig := by s3_call 21
  have hx10 : x1 0 = 0 := (hx1.1 0 (by decide)).trans hx0
  clear hc hz z
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases ho
  · sl_step Hc; sl_step Hc
    iapply sd_err hx0 hgp hsp (hy := by s3_same hx1) (hg := hg.upd 10 (by decide) _) hl $$ Hc
      [HF HS HE Herr HD HN HM K]
    sdm_close
  sl_step Hc; sl_step Hc
  iapply sd_div_loop hx0 hgp hsp hg hl $$ Hc %_ [] [HF HS HE Herr HD HN HM K]
  · ipureintro; refine ⟨by s3_same hx1, ?_, ?_, ?_⟩ <;> sl_simp <;> assumption
  sdm_close

set_option maxHeartbeats 4000000 in
/-- `da10`: normalise `num/den` to a 56-bit quotient. -/
theorem sd_scale {y g : Nat → BitVec 64} {ds : List Byte} (hy : S3 x y) (hg : FAgS f g) (hl : ds.length = 801)
    (h20 : y 20 = sdNum) (h9 : y 9 = sdDen) (h21 : y 21 = sdDig) :
    ⊢ textCode -∗ sdM3 x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0x2b8#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #Hc ⟨HF, ⟨HS, HE, Herr, HD, HN, HM⟩, K⟩
  sl_step Hc; sl_step Hc
  sd_bn bn_bitlen_spec (&strtod+0x2c0#64) at sdNum by exact h20
  iapply Ps $$ Hc HN
  clear Ps
  iintro %x1 %hc HN
  have hx1 : S3 x x1 := by s3_clob hy
  have e20 : x1 20 = sdNum := by s3_call 20
  have e9 : x1 9 = sdDen := by s3_call 9
  have e21 : x1 21 = sdDig := by s3_call 21
  have hx10 : x1 0 = 0 := (hx1.1 0 (by decide)).trans hx0
  clear hc hz z
  sl_step Hc; sl_step Hc; sl_step Hc
  sd_bn bn_bitlen_spec (&strtod+0x2cc#64) at sdDen by exact e9
  iapply Ps $$ Hc HM
  clear Ps
  iintro %x2 %hc HM
  have hx2 : S3 x x2 := by s3_clob hx1
  have f20 : x2 20 = sdNum := by s3_call 20
  have f9 : x2 9 = sdDen := by s3_call 9
  have f21 : x2 21 = sdDig := by s3_call 21
  have hx20 : x2 0 = 0 := (hx2.1 0 (by decide)).trans hx0
  clear hc hz z
  iterate 9 sl_step Hc
  sl_cases hn
  · sl_step Hc; sl_step Hc; sl_step Hc
    sd_bn bn_shl_spec (&strtod+0x514#64) at sdDen by exact f9
    iapply Ps $$ Hc HM
    clear Ps
    iintro %x3 %hc HM
    have hx3 : S3 x x3 := by s3_clob hx2
    have g20 : x3 20 = sdNum := by s3_call 20
    have g9 : x3 9 = sdDen := by s3_call 9
    have g21 : x3 21 = sdDig := by s3_call 21
    clear hc hz z
    sl_step Hc; sl_step Hc
    iapply sd_da58 hx0 hgp hsp (hy := by s3_same hx3) hg hl (by sl_simp; exact g20) (by sl_simp; exact g9)
      (by sl_simp; exact g21) $$ Hc [HF HS HE Herr HD HN HM K]
    sdm_close
  sl_step Hc; sl_step Hc; sl_step Hc
  sd_bn bn_shl_spec (&strtod+0x2fc#64) at sdNum by exact f20
  iapply Ps $$ Hc HN
  clear Ps
  iintro %x3 %hc HN
  have hx3 : S3 x x3 := by s3_clob hx2
  have g20 : x3 20 = sdNum := by s3_call 20
  have g9 : x3 9 = sdDen := by s3_call 9
  have g21 : x3 21 = sdDig := by s3_call 21
  clear hc hz z
  sl_step Hc
  iapply sd_da58 hx0 hgp hsp (hy := by s3_same hx3) hg hl (by sl_simp; exact g20) (by sl_simp; exact g9)
    (by sl_simp; exact g21) $$ Hc [HF HS HE Herr HD HN HM K]
  sdm_close

set_option maxHeartbeats 4000000 in
/-- `d9ec`: `den = 1`, then scale by `10^|e|`. -/
theorem sd_d9ec {y g : Nat → BitVec 64} {ds : List Byte} (hy : S3 x y) (hg : FAgS f g) (hl : ds.length = 801)
    (h20 : y 20 = sdNum) (h21 : y 21 = sdDig) :
    ⊢ textCode -∗ sdM3 x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0x294#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #Hc ⟨⟨Hl, HR⟩, ⟨HS, HE, Herr, HD, HN, HM⟩, K⟩
  iterate 4 sl_step Hc
  sd_bn bn_set_spec (&strtod+0x2a4#64) at sdDen by (rw [h21]; rfl)
  iapply Ps $$ Hc HM
  clear Ps
  iintro %x1 %hc HM
  have hx1 : S3 x x1 := by s3_clob hy
  have e20 : x1 20 = sdNum := by s3_call 20
  have e9 : x1 9 = sdDen := (hc 9 (by decide)).trans (by subst hz; sl_simp; rw [h21]; rfl)
  have e21 : x1 21 = sdDig := by s3_call 21
  have hx10 : x1 0 = 0 := (hx1.1 0 (by decide)).trans hx0
  clear hc hz z
  sl_step Hc; sl_step Hc
  sl_cases hn
  · iterate 4 sl_step Hc
    sd_mp hx1 (&strtod+0x52c#64) at sdDen by exact e9
    iapply Ps $$ Hc Hl HM
    clear Ps
    iintro %x2 %hc Hl HM
    have hx2 : S3 x x2 := by s3_clob hx1
    have f20 : x2 20 = sdNum := by s3_call 20
    have f9 : x2 9 = sdDen := by s3_call 9
    have f21 : x2 21 = sdDig := by s3_call 21
    clear hc hz z
    sl_step Hc
    iapply sd_scale hx0 hgp hsp (hy := by s3_same hx2) hg hl (by sl_simp; exact f20) (by sl_simp; exact f9)
      (by sl_simp; exact f21) $$ Hc [Hl HR HS HE Herr HD HN HM K]
    isplitl [Hl HR]; · isplitl [Hl]; · iexact Hl
                       iexact HR
    isplitl [HS HE Herr HD HN HM]; · sdo_close
    iexact K
  iterate 3 sl_step Hc
  sd_mp hx1 (&strtod+0x2b8#64) at sdNum by exact e20
  iapply Ps $$ Hc Hl HN
  clear Ps
  iintro %x2 %hc Hl HN
  have hx2 : S3 x x2 := by s3_clob hx1
  have f20 : x2 20 = sdNum := by s3_call 20
  have f9 : x2 9 = sdDen := by s3_call 9
  have f21 : x2 21 = sdDig := by s3_call 21
  clear hc hz z
  iapply sd_scale hx0 hgp hsp (hy := hx2) hg hl f20 f9 f21 $$ Hc [Hl HR HS HE Herr HD HN HM K]
  isplitl [Hl HR]; · isplitl [Hl]; · iexact Hl
                     iexact HR
  isplitl [HS HE Herr HD HN HM]; · sdo_close
  iexact K

set_option maxHeartbeats 4000000 in
/-- The `num = num * 10 + dig[i]` loop at `d9d4`. -/
theorem sd_muladd {g : Nat → BitVec 64} {ds : List Byte} {k : Nat} (hg : FAgS f g) (hl : ds.length = 801)
    (hk : k ≤ 801) : ⊢ textCode -∗ sdMaL x f dq ps str Φ g ds k := by
  iintro #Hc
  iloeb as IH
  iintro %i %y %⟨hy, h20, h21, hik, h8, h22⟩ ⟨HF, ⟨HS, HE, Herr, HD, HN, HM⟩, K⟩
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  ihave ⟨Hb, Hw⟩ := bytesQ_read ds i sdDig (by omega) $$ HD
  sl_step Hc with Hb
  ihave HD := Hw $$ Hb
  iterate 4 sl_step Hc
  sd_bn bn_muladd_spec (&strtod+0x290#64) at sdNum by exact h20
  iapply Ps $$ Hc HN
  clear Ps
  iintro %x1 %hc HN
  have hx1 : S3 x x1 := by s3_clob hy
  have e20 : x1 20 = sdNum := by s3_call 20
  have e21 : x1 21 = sdDig := by s3_call 21
  have e8 : x1 8 = sdDig + BitVec.ofNat 64 (i + 1) :=
    (hc 8 (by decide)).trans (by subst hz; sl_simp; rw [h8, add_ofNat_add_one])
  have e22 : x1 22 = sdDig + BitVec.ofNat 64 k := by s3_call 22
  have hx10 : x1 0 = 0 := (hx1.1 0 (by decide)).trans hx0
  clear hc hz z
  sl_step Hc
  sl_cases hb
  · have hik' : i + 1 < k := by
      refine Nat.lt_of_le_of_ne hik fun h => hb ?_
      rw [e8, e22, h]
    iapply IH $$ %(i + 1) %_ [] [HF HS HE Herr HD HN HM K]
    · ipureintro; exact ⟨by s3_same hx1, e20, e21, hik', e8, e22⟩
    sdm_close
  iapply sd_d9ec hx0 hgp hsp (hy := hx1) hg hl e20 e21 $$ Hc [HF HS HE Herr HD HN HM K]
  sdm_close

set_option maxHeartbeats 4000000 in

spec_holds sd_main := by
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hy3 : S3 x y := ⟨hy.1.mono (by decide), hy.2⟩
  have hy2 := hy.2
  have e20 : y 20 = x 20 := hy.1 20 (by decide)
  have e8 : y 8 = x 8 := hy.1 8 (by decide)
  have e22 : y 22 = x 22 := hy.1 22 (by decide)
  iintro #Hc ⟨⟨Hl, H0, H1, H2, H3, H4, H5, H6, H7⟩, ⟨HS, HE, Herr, HD, HN, HM⟩, K⟩
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases hb
  · iterate 6 sl_step Hc
    iapply sd_md2 hx0 hgp hsp (hy := ⟨hy.1.trans (by unfold callerSaved; clobbers), by sl_simp; exact hy2⟩)
      hg hl $$ Hc [Hl H0 H1 H2 H3 H4 H5 H6 H7 HS HE Herr HD HN HM K]
    isplitl [Hl H0 H1 H2 H3 H4 H5 H6 H7]; · sdf_close
    isplitl [HS HE Herr HD HN HM]; · sdo_close
    iexact K
  sl_step Hc; sl_step Hc
  sl_cases hb
  · iterate 4 sl_step Hc
    iapply sd_md2 hx0 hgp hsp (hy := ⟨hy.1.trans (by unfold callerSaved; clobbers), by sl_simp; exact hy2⟩)
      hg hl $$ Hc [Hl H0 H1 H2 H3 H4 H5 H6 H7 HS HE Herr HD HN HM K]
    isplitl [Hl H0 H1 H2 H3 H4 H5 H6 H7]; · sdf_close
    isplitl [HS HE Herr HD HN HM]; · sdo_close
    iexact K
  icases H2 with ⟨%w2, H2⟩
  icases H6 with ⟨%w6, H6⟩
  icases H0 with ⟨%w0, H0⟩
  sl_step Hc
  iterate 3 sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc; sl_step Hc
  sd_bn bn_set_spec (&strtod+0x274#64) at sdNum by (rw [h21]; rfl)
  iapply Ps $$ Hc HN
  clear Ps
  iintro %x1 %hc HN
  have hx1 : S3 x x1 := by s3_clob hy3
  have f20 : x1 20 = sdNum := (hc 20 (by decide)).trans (by subst hz; sl_simp; rw [h21]; rfl)
  have f21 : x1 21 = sdDig := by s3_call 21
  have f9 : x1 9 = BitVec.ofNat 64 k := by s3_call 9
  have f8 : x1 8 = sdDig := (hc 8 (by decide)).trans (by subst hz; sl_simp; exact h21)
  have hx10 : x1 0 = 0 := (hx1.1 0 (by decide)).trans hx0
  clear hc hz z
  sl_step Hc; sl_step Hc
  sl_cases hb
  · exfalso
    rw [f9] at hb
    have hv : (BitVec.ofNat 64 k).toNat = k := by simp; omega
    generalize BitVec.ofNat 64 k = v at hb hv
    have h1 : 1#64 ≤ v := by bv_omega
    have h2 : v ≤ 801#64 := by bv_omega
    bv_decide
  iapply sd_muladd hx0 hgp hsp hg hl hk $$ Hc %0 %_ [] [Hl H0 H1 H2 H3 H4 H5 H6 H7 HS HE Herr HD HN HM K]
  · ipureintro
    refine ⟨by s3_same hx1, by sl_simp <;> exact f20, by sl_simp <;> exact f21, by omega, ?_, ?_⟩
    · sl_simp; rw [f8]; try rfl
    · sl_simp; rw [f21, f9]
  isplitl [Hl H0 H1 H2 H3 H4 H5 H6 H7]
  · rw [e20, e8, e22]; sdf_close
  isplitl [HS HE Herr HD HN HM]; · sdo_close
  iexact K

end sdp

end SafeJIT.Sep
