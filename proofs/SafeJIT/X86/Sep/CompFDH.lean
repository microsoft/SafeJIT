/-
`function_declaration` (`0x403df0`): the stack probe loop (`0x403dfe`), which touches one word
of each page of the 24 KiB frame.
-/
import SafeJIT.X86.Sep.CompFDA

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- The probe loop at `0x403dfe`, `k` pages above its end `b + 200` (the frame is the 3097
words at `b`). -/
theorem xfd_probe {E : CoPset} {Φ : Byte → IP} {b : Addr} (hb : b.toNat + 24776 < 2 ^ 64) :
    ∀ (k : Nat), 1 ≤ k → k ≤ 6 → ∀ {f : Regs}, Cfg f → f .RIP = 0x403dfe#64 →
    (f .GPR)[4]! = b + BitVec.ofNat 64 (200 + 4096 * k) → (f .GPR)[11]! = b + 200#64 →
    ⊢ codeAt 0x403df0#64 xfdCode -∗ slots b 3097 -∗
      (∀ f' : Regs, ⌜Cfg f' ∧ f' .RIP = 0x403e0f#64 ∧ (f' .GPR)[4]! = b + 200#64 ∧
          ∀ i, i ≠ 4 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        slots b 3097 -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
  intro _ hk6 f hcfg hrip h4 h11
  iintro #Hc S K
  ihave ⟨Sl, ⟨%w, Sw⟩, Sr⟩ := slots_pick (a := b) (b := b + BitVec.ofNat 64 (200 + 4096 * k))
    (c := b + BitVec.ofNat 64 (200 + 4096 * k) + 8) (25 + 512 * k) (3097 - (25 + 512 * k) - 1)
    (by omega) (by rw [show 8 * (25 + 512 * k) = 200 + 4096 * k by omega]) rfl $$ S
  generalize hG0 : f .GPR = Gr at *
  xstep Hc
  have hsp' : Gr[4]! - 4096#64 = b + BitVec.ofNat 64 (200 + 4096 * k) := by
    rw [h4]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hsp : (f .GPR)[4]! = b + BitVec.ofNat 64 (200 + 4096 * k) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact hsp'
  rw [ptsN_eq_bytes 8 _ w]
  xstep Hc with Sw writes (bytesOf 8 (w ||| 0#64)) (v := w)
  all_goals try (rw [hsp'])
  all_goals try mside
  rw [BitVec.or_zero]
  ihave Sw := ptsN_of_bytes $$ Sw
  obtain ⟨J, hJ⟩ : ∃ J, J = 3097 - (25 + 512 * k) - 1 := ⟨_, rfl⟩
  rw [← hJ]
  ihave S : slots b 3097 $$ [Sl Sw Sr]
  · rw [show 3097 = (25 + 512 * k) + (J + 1) by omega]
    iapply (slots_split (b := b + BitVec.ofNat 64 (200 + 4096 * k)) _ _
      (by rw [show 8 * (25 + 512 * k) = 200 + 4096 * k by omega])).2
    iframe Sl
    iapply slots_succ.2
    isplitl [Sw]
    · iexists w; iexact Sw
    · iexact Sr
  xstep Hc
  xstep Hc
  have h11' : (f .GPR)[11]! = b + 200#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h11
  have h4n : (f .GPR)[4]! = b + BitVec.ofNat 64 (200 + 4096 * k) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact hsp'
  have hrest : ∀ i, i ≠ 4 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  rw [hsp', h11, show b + BitVec.ofNat 64 (200 + 4096 * k) - (b + 200#64) =
    BitVec.ofNat 64 (4096 * k) by bv_omega] at hrip
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp at hrip
    have h4' : (f .GPR)[4]! = b + 200#64 := by rw [h4n]
    iapply K $$ %f %⟨hcfg, hrip, h4', hrest⟩ S
  · have hne : BitVec.ofNat 64 (4096 * k) ≠ 0 := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    rw [(beq_eq_false_iff_ne).mpr hne, if_pos (by decide)] at hrip
    iapply (ih (by omega) (by omega) hcfg hrip h4n h11') $$ Hc S
    iintro %f' %⟨hc', hr', h4'', hi'⟩ S
    iapply K $$ %f' %⟨hc', hr', h4'', fun i hi => by rw [hi' i hi]; exact hrest i hi⟩ S
