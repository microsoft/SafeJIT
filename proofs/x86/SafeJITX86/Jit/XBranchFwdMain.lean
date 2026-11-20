/-
`branch_fwd` (`0x40ba50`, `src/x86_64/jit.c`): the zero-`rel32` loop and the main proof.
-/
import SafeJITX86.Jit.XBranchFwd

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] {os : OS}
variable {E : CoPset} {Φ : Byte → IP}

/-- The callee-saved registers other than `rbp` agree with `Gr`. -/
def xbfK (Gr : Vector (BitVec 64) 16) (f : Regs) : Prop :=
  ∀ i ∈ calleeSaved, i ≠ 5 → (f .GPR)[i]! = Gr[i]!

set_option maxHeartbeats 8000000 in
/-- The loop `put8(j, 0)` ×`k` at `0x40baa1`, with `ebp = k`. -/
theorem xbf_loop (k : Nat) : ∀ {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte},
    1 ≤ k → k ≤ 4 → Cfg f → f .RIP = 0x40baa1#64 → (f .GPR)[4]! = s → Gr[3]! = j →
    Gr[5]! = BitVec.ofNat 64 k → xpK Gr f → bs.length + k < 2 ^ 29 →
    ⊢ codeAt 0x40ba50#64 xbfCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40bac1#64 ∧ (f' .GPR)[4]! = s ∧ (f' .GPR)[3]! = j ∧ xbfK Gr f'⌝ -∗
        slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j (bs ++ List.replicate k 0#8) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  induction k with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ k ih =>
  intro Gr f pm s j bs hk1 hk2 hcfg hrip h4 hj h5 hr hl
  iintro #Hc #HR #HΦ Hs HW HB K
  iapply xbf_s4 (Gr := Gr) (pm := pm) (bs := bs) hcfg hrip h4 hj hr (by omega) $$ Hc HR HΦ Hs HW HB
  iintro %f1 %⟨hc1, hr1, h41, hk1'⟩ Hs HW HB
  clear hcfg hrip
  have hrip : f1 .RIP = 0x40babc#64 := hr1
  have hcfg := hc1
  unfold xpK at hk1'
  generalize hG : f1 .GPR = G1 at *
  have h51 : gpr32 f1 5 = BitVec.ofNat 32 (k + 1) := by
    simp only [gpr32, hG, hk1' 5 (by decide), h5]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [h51] at hzf hgpr
  xstep Hc
  have e : BitVec.setWidth 64 (BitVec.ofNat 32 (k + 1) - 1#32) = BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  have hz : (BitVec.ofNat 32 (k + 1) - 1#32 == 0) = (k == 0) := by
    by_cases h : k = 0
    · subst h; decide
    · have h' : BitVec.ofNat 32 (k + 1) - 1#32 ≠ 0 := by
        intro h'; have := congrArg BitVec.toNat h'
        simp [BitVec.toNat_sub] at this; omega
      rw [beq_eq_false_iff_ne.mpr h']; simp [h]
  rw [e] at hgpr
  rw [hz] at hrip
  have hk3 : (f .GPR)[3]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hk1' 3 (by decide), hj]
  have hk4 : (f .GPR)[4]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h41
  have hK : xbfK Gr f := by
    intro i hi h5'
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl h5' |
      (simp (disch := decide) only [vector_set!_getElem!_ne]; exact hk1' _ (by decide))
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · iapply K $$ %f %⟨hcfg, by rw [hrip]; decide, hk4, hk3, hK⟩ Hs HW [HB]
    rw [show bs ++ List.replicate (0 + 1) (0#8) = bs ++ [0#8] from rfl]; iexact HB
  · rw [show (k == 0) = false from beq_eq_false_iff_ne.mpr (by omega), if_pos (by decide)] at hrip
    iapply (ih (Gr := (f .GPR : Vector (BitVec 64) 16)) (bs := bs ++ [0#8]) hpos (by omega) hcfg hrip hk4
      hk3 (by rw [hgpr]; exact vector_set!_getElem!_self _ _ _ (by decide))
      (fun _ _ => rfl) (by simp; omega)) $$ Hc HR HΦ Hs HW HB
    iintro %f' %⟨h1, h2, h3, h4', h5'⟩ Hs HW HB
    have e : (bs ++ [0#8]) ++ List.replicate k 0#8 = bs ++ List.replicate (k + 1) 0#8 := by
      simp [List.replicate_succ]
    iapply K $$ %f' %⟨h1, h2, h3, h4', fun i hi hi5 => (h5' i hi hi5).trans (hK i hi hi5)⟩ Hs HW [HB]
    rw [← e]; iexact HB
