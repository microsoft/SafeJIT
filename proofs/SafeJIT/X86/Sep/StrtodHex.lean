/-
`strtod`'s hexadecimal mantissa loop (`0x40b200`).
-/
import SafeJIT.X86.Sep.StrtodDec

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

/-- The hex loop at `pc` with `rax = s + j`. -/
abbrev sdHexL (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (s e : Addr) (dq : DFrac) (ps : Perm) (str : List Byte)
    (ds : List Byte) (pc : Addr) (j : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = pc →
    (f .GPR)[0]! = s + BitVec.ofNat 64 j → (f .GPR)[8]! = e →
    (f .GPR)[4]! = sp - 40 → (f .GPR)[15]! = Gr[15]! →
    ⊢ codeAt 0x40b040#64 strtodCode -∗ textCode -∗
      sdFr sp Gr -∗ slots (sp - 80) 5 -∗
      bytesQ sp dq' pm' (qword ra) -∗ bytesQ s dq ps (str ++ [0]) -∗ endOut e -∗
      bytesAt 0x447f60#64 rwPerm ds -∗ errno -∗ bnAt 0x447d40#64 -∗
      bnAt 0x447b20#64 -∗ sdK E Φ sp ra dq' pm' Gr s e dq ps str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

theorem sd_bf8 {ds : List Byte} {j : Nat}
    (IH : sdHexL E Φ sp ra dq' pm' Gr s e dq ps str ds 0x40b200#64 (j + 1)) :
    sdHexL E Φ sp ra dq' pm' Gr s e dq ps str ds 0x40b258#64 j := by
  intro f hcfg hrip h0 h8 h4 h15
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht HF Hs Hr HS HE Hd He HN HM K
  xstep Hc; xstep Hc
  iapply (IH f hcfg hrip (by sd_r; rw [h0]; exact sd_adv s j 1)
    (by sd_r; exact h8) (by sd_r) (by sd_r)) $$
    Hc Ht HF Hs Hr HS HE Hd He HN HM K

theorem sd_bd2 {ds : List Byte} {j : Nat}
    (IH : sdHexL E Φ sp ra dq' pm' Gr s e dq ps str ds 0x40b200#64 (j + 1)) :
    sdHexL E Φ sp ra dq' pm' Gr s e dq ps str ds 0x40b232#64 j := by
  intro f hcfg hrip h0 h8 h4 h15
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht HF Hs Hr HS HE Hd He HN HM K
  xstep Hc; xstep Hc; xstep Hc
  split at hrip
  · xstep Hc; xstep Hc; xstep Hc; xstep Hc
    iapply (sd_bf8 IH f hcfg hrip (by sd_r; exact h0)
      (by sd_r; exact h8) (by sd_r) (by sd_r)) $$
      Hc Ht HF Hs Hr HS HE Hd He HN HM K
  · xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
    iapply (sd_bf8 IH f hcfg hrip (by sd_r; exact h0)
      (by sd_r; exact h8) (by sd_r) (by sd_r)) $$
      Hc Ht HF Hs Hr HS HE Hd He HN HM K

variable [SafeJIT.Holds SafeJIT.X86.Sep.make_double_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.bn_set_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_muladd_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.bn_mulpow_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_shl_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.bn_shr1_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_bitlen_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.bn_cmp_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_sub_spec.Stmt]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem sd_hex (hpr' : pm'.r = true) (hr : ps.r = true) :
    ∀ j, j ≤ str.length → ∀ (ds : List Byte), ds.length = 801 →
      sdHexL E Φ sp ra dq' pm' Gr s e dq ps str ds 0x40b200#64 j
  | j, hj => by
    intro ds hl f hcfg hrip h0 h8 h4 h15
    generalize hG : f .GPR = G0 at *
    iintro #Hc #Ht HF Hs Hr HS HE Hd He HN HM K
    xstep Hc with HS (v := (str ++ [0]).getD j 0)
    all_goals try rw [h0]
    · exact (huser j (by simp; omega)).canonical
    · exact hdat.load1 (by simp; omega)
    · exact hdat.readable hfit hr (by simp; omega)
    xstep Hc; xstep Hc; xstep Hc
    split at hrip
    · iapply (sd_ec7 hpr' hl hcfg hrip hj (by sd_r; exact h0) (by sd_r; exact h8)
        (by sd_r) (by sd_r)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K
    rename_i h
    have hc : (str ++ [0]).getD j 0 ≠ 0 := by
      intro hz; rw [hz] at h; revert h; decide
    have hj' := sd_nz hj hc
    have IH := sd_hex hpr' hr (j + 1) hj' ds hl
    xstep Hc; xstep Hc
    split at hrip
    · iapply (sd_ec7 hpr' hl hcfg hrip hj (by sd_r; exact h0) (by sd_r; exact h8)
        (by sd_r) (by sd_r)) $$ Hc Ht HF Hs Hr HS HE Hd He HN HM K
    xstep Hc; xstep Hc; xstep Hc
    split at hrip
    · iapply (sd_bd2 IH f hcfg hrip (by sd_r; exact h0)
        (by sd_r; exact h8) (by sd_r) (by sd_r)) $$
        Hc Ht HF Hs Hr HS HE Hd He HN HM K
    xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
    iapply (sd_bd2 IH f hcfg hrip (by sd_r; exact h0)
      (by sd_r; exact h8) (by sd_r) (by sd_r)) $$
      Hc Ht HF Hs Hr HS HE Hd He HN HM K
  termination_by j => str.length - j
  decreasing_by all_goals omega

end

end SafeJIT.X86.Sep
