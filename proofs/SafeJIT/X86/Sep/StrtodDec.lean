/-
`strtod`'s decimal mantissa loop (`0x40b123`).
-/
import SafeJIT.X86.Sep.StrtodParse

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

/-- The decimal loop at `pc` (`0x40b123`, or `0x40b11f` one character earlier), at
`rax = s + i`, with `nd` digits stored in `ds`. -/
abbrev sdDecL (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (s e : Addr) (dq : DFrac) (ps : Perm) (str : List Byte)
    (ds : List Byte) (nd : Nat) (pc : Addr) (i : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = pc →
    (f .GPR)[0]! = s + BitVec.ofNat 64 i → (f .GPR)[7]! = s → (f .GPR)[8]! = e →
    (f .GPR)[1]! = BitVec.ofNat 64 nd →
    (f .GPR)[4]! = sp - 40 → (f .GPR)[15]! = Gr[15]! →
    ⊢ codeAt 0x40b040#64 strtodCode -∗ textCode -∗
      sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ bytesQ s dq ps (str ++ [0]) -∗ endOut e -∗
      bytesAt 0x447f60#64 rwPerm ds -∗ errno -∗ bnAt 0x447d40#64 -∗
      bnAt 0x447b20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

set_option maxHeartbeats 4000000 in
theorem sd_abf {ds : List Byte} {nd i : Nat}
    (IH : sdDecL E Φ sp ra dq' pm' Gr s e dq ps str ds nd 0x40b123#64 (i + 1)) :
    sdDecL E Φ sp ra dq' pm' Gr s e dq ps str ds nd 0x40b11f#64 i := by
  intro f hcfg hrip h0 h7 h8 h1 h4 h15
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht HF Hs Hr HS HE Hd He HN HM K
  xstep Hc
  iapply (IH f hcfg hrip (by sd_r; rw [h0]; exact sd_adv s i 1) (by sd_r; exact h7)
    (by sd_r; exact h8) (by sd_r; exact h1) (by sd_r) (by sd_r)) $$
    Hc Ht HF Hs Hr HS HE Hd He HN HM K

variable [SafeJIT.Holds SafeJIT.X86.Sep.make_double_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.bn_set_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_muladd_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.bn_mulpow_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_shl_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.bn_shr1_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_bitlen_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.bn_cmp_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_sub_spec.Stmt]

theorem sd_dig_nz (c : BitVec 8)
    (h : ¬(BitVec.ofBool ((BitVec.setWidth 32 c - 48#32).usubOverflow 9#32) = 0#1 ∧
      BitVec.ofBool (BitVec.setWidth 32 c - 48#32 - 9#32 == 0) = 0#1))
    (hnz : BitVec.ofBool (BitVec.ofNat 32 0 ||| BitVec.signExtend 32 c - 48#32 == 0) = 0#1) :
    BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.signExtend 32 c - 48#32)) ≠ 0 := by
  revert h hnz; revert c; decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem sd_dec (hpr' : pm'.r = true) (hr : ps.r = true) :
    ∀ i, i ≤ str.length → ∀ (ds : List Byte) (nd : Nat), ds.length = 801 → nd ≤ 800 →
      (0 < nd → ds.getD 0 0 ≠ 0) → sdDecL E Φ sp ra dq' pm' Gr s e dq ps str ds nd 0x40b123#64 i
  | i, hi => by
    intro ds nd hl hnd hd0 f hcfg hrip h0 h7 h8 h1 h4 h15
    have k1 : gpr32 f 1 = BitVec.ofNat 32 nd := by simp only [gpr32]; rw [h1]; simp
    generalize hG : f .GPR = G0 at *
    iintro #Hc #Ht HF Hs Hr HS HE Hd He HN HM K
    xstep Hc with HS (v := (str ++ [0]).getD i 0)
    all_goals try rw [h0]
    · exact (huser i (by simp; omega)).canonical
    · exact hdat.load1 (by simp; omega)
    · exact hdat.readable hfit hr (by simp; omega)
    xstep Hc; xstep Hc
    split at hrip
    · -- not '.'
      xstep Hc
      have k6 : gpr32 f 6 = ((str ++ [0]).getD i 0).setWidth 32 := by
        simp only [gpr32]; sd_r; simp
      xstep Hc
      rw [k6] at hgpr
      have k6' : gpr32 f 6 = ((str ++ [0]).getD i 0).setWidth 32 - 48#32 := by
        simp only [gpr32]; sd_r; simp
      xstep Hc
      rw [k6'] at hzf hcf
      xstep Hc
      split at hrip
      · xstep Hc; xstep Hc
        split at hrip
        · iapply (sd_ad9 hpr' hl hcfg hrip (by sd_r; exact h7) (by sd_r; exact h8)
            (by sd_r) (by sd_r)) $$ Hc HF Hs Hr HS HE Hd He HN HM K
        · iapply (sd_c07 hpr' hr hl hnd hd0 hi hcfg hrip (by sd_r; exact h0) (by sd_r)
            (by sd_r; exact h8) (by sd_r; exact h1) (by sd_r) (by sd_r)) $$
            Hc Ht HF Hs Hr HS HE Hd He HN HM K
      rename_i h
      have hc : (str ++ [0]).getD i 0 ≠ 0 := by
        intro hz; rw [hz] at h; revert h; decide
      have hi' := sd_nz hi hc
      xstep Hc
      have k1a : gpr32 f 1 = BitVec.ofNat 32 nd := by simp only [gpr32]; sd_r; rw [h1]; simp
      xstep Hc
      rw [k1a] at hgpr
      have k2 : gpr32 f 2 = BitVec.signExtend 32 ((str ++ [0]).getD i 0) := by
        simp only [gpr32]; sd_r; simp
      xstep Hc
      rw [k2] at hgpr
      have k6b : gpr32 f 6 = BitVec.ofNat 32 nd := by simp only [gpr32]; sd_r; simp
      have k2b : gpr32 f 2 = BitVec.signExtend 32 ((str ++ [0]).getD i 0) - 48#32 := by
        simp only [gpr32]; sd_r; simp
      xstep Hc
      rw [k6b, k2b] at hgpr hzf
      xstep Hc
      split at hrip
      · rename_i hnz
        have k1b : gpr32 f 1 = BitVec.ofNat 32 nd := by simp only [gpr32]; sd_r; rw [h1]; simp
        xstep Hc
        rw [k1b] at hzf hsf hof
        xstep Hc
        split at hrip
        · xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
          split at hrip
          · iapply (sd_abf (sd_dec hpr' hr (i + 1) hi' ds nd hl hnd hd0) f hcfg hrip
              (by sd_r; exact h0) (by sd_r; exact h7) (by sd_r; exact h8) (by sd_r; exact h1)
              (by sd_r) (by sd_r)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K
          · xstep Hc; xstep Hc; xstep Hc
            iapply (sd_abf (sd_dec hpr' hr (i + 1) hi' ds nd hl hnd hd0) f hcfg hrip
              (by sd_r; exact h0) (by sd_r; exact h7) (by sd_r; exact h8) (by sd_r; exact h1)
              (by sd_r) (by sd_r)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K
        rename_i hle
        have hnd' : nd < 800 := by
          rcases Nat.lt_or_eq_of_le hnd with h' | h'
          · exact h'
          · subst h'; revert hle; decide
        have ha2 : G0[1]! + 0x447f60#64 = 0x447f60#64 + BitVec.ofNat 64 nd := by
          rw [h1, BitVec.add_comm]
        xstep Hc with Hd writes (ds.set nd
          (BitVec.setWidth 8 (BitVec.setWidth 64
            (BitVec.signExtend 32 ((str ++ [0]).getD i 0) - 48#32))))
        all_goals try rw [ha2]
        · exact (huser nd (by omega)).canonical
        · exact hdat.readable hfit rfl (by omega)
        · exact hdat.writable hfit rfl (by omega)
        · exact writes_store1 (by omega) _
        · exact hdat.store1 (by simp at hfit ⊢; omega) (by omega) _
        have hd0' : 0 < nd + 1 → (ds.set nd (BitVec.setWidth 8 (BitVec.setWidth 64
            (BitVec.signExtend 32 ((str ++ [0]).getD i 0) - 48#32)))).getD 0 0 ≠ 0 := by
          intro _
          rcases Nat.eq_zero_or_pos nd with hz | hp
          · subst hz
            simp only [List.getD_eq_getElem?_getD, List.getElem?_set, hl]
            simp only [if_pos rfl, if_pos (show 0 < 801 by omega), Option.getD_some]
            exact sd_dig_nz _ h hnz
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_set, Nat.ne_of_gt hp,
              Nat.ne_of_lt hp, if_false]
            rw [← List.getD_eq_getElem?_getD]; exact hd0 hp
        have hl' : (ds.set nd (BitVec.setWidth 8 (BitVec.setWidth 64
            (BitVec.signExtend 32 ((str ++ [0]).getD i 0) - 48#32)))).length = 801 := by
          simp [hl]
        have hsx : BitVec.signExtend 64 (BitVec.ofNat 32 (nd + 1)) = BitVec.ofNat 64 (nd + 1) := by
          rw [BitVec.signExtend_eq_setWidth_of_msb_false (by
            rw [BitVec.msb_eq_decide]; simp; rw [Nat.mod_eq_of_lt (by omega)]; omega)]
          apply BitVec.eq_of_toNat_eq; simp; omega
        xstep Hc
        xstep Hc; xstep Hc
        split at hrip
        · have k6d : gpr32 f 6 = BitVec.ofNat 32 (nd + 1) := by
            simp only [gpr32]; sd_r; rw [h1]; bv_omega
          xstep Hc
          rw [k6d] at hgpr
          xstep Hc; xstep Hc
          iapply (sd_abf (sd_dec hpr' hr (i + 1) hi' _ (nd + 1) hl' (by omega) hd0') f hcfg hrip
            (by sd_r; exact h0) (by sd_r; exact h7) (by sd_r; exact h8) (by sd_r; exact hsx)
            (by sd_r) (by sd_r)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K
        · xstep Hc; xstep Hc
          have k6d : gpr32 f 6 = BitVec.ofNat 32 (nd + 1) := by
            simp only [gpr32]; sd_r; rw [h1]; bv_omega
          xstep Hc
          rw [k6d] at hgpr
          xstep Hc
          iapply (sd_abf (sd_dec hpr' hr (i + 1) hi' _ (nd + 1) hl' (by omega) hd0') f hcfg hrip
            (by sd_r; exact h0) (by sd_r; exact h7) (by sd_r; exact h8) (by sd_r; exact hsx)
            (by sd_r) (by sd_r)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K
      · xstep Hc; xstep Hc; xstep Hc; xstep Hc
        split at hrip
        · iapply (sd_abf (sd_dec hpr' hr (i + 1) hi' ds 0 hl (by omega) (by omega)) f hcfg hrip
            (by sd_r; exact h0) (by sd_r; exact h7) (by sd_r; exact h8) (by sd_r)
            (by sd_r) (by sd_r)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K
        · xstep Hc; xstep Hc
          iapply (sd_abf (sd_dec hpr' hr (i + 1) hi' ds 0 hl (by omega) (by omega)) f hcfg hrip
            (by sd_r; exact h0) (by sd_r; exact h7) (by sd_r; exact h8) (by sd_r)
            (by sd_r) (by sd_r)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K
    · -- '.'
      rename_i h
      have hc : (str ++ [0]).getD i 0 ≠ 0 := by
        intro hz; rw [hz] at h; revert h; decide
      have hi' := sd_nz hi hc
      xstep Hc; xstep Hc
      split at hrip
      · xstep Hc; xstep Hc
        iapply (sd_abf (sd_dec hpr' hr (i + 1) hi' ds nd hl hnd hd0) f hcfg hrip
          (by sd_r; exact h0) (by sd_r; exact h7) (by sd_r; exact h8) (by sd_r; exact h1)
          (by sd_r) (by sd_r)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K
      · xstep Hc; xstep Hc
        split at hrip
        · iapply (sd_c7d hpr' hl hnd hd0 hcfg hrip (k := i) (Nat.le_of_lt hi')
            (by sd_r; exact h0) (by sd_r; exact h8) (by sd_r; exact h1) (by sd_r) (by sd_r)) $$
            Hc Ht HF Hs Hr HS HE Hd He HN HM K
        · iapply (sd_ad9 hpr' hl hcfg hrip (by sd_r; exact h7) (by sd_r; exact h8)
            (by sd_r) (by sd_r)) $$ Hc HF Hs Hr HS HE Hd He HN HM K
  termination_by i => str.length - i
  decreasing_by all_goals omega

end

end SafeJIT.X86.Sep
