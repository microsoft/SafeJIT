/-
`rep stosq` (`f3 48 ab`) with RAX = 0 in the separation logic: zero `8 * N` owned bytes that
already hold zeros (`function_declaration` re-zeroes the block `xmalloc` returned zeroed).
-/
import SafeJIT.X86.Sep.RepMovs

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xfd_stosEvs_succ (d : Addr) (n : Nat) (w : BitVec (8 * n)) (k : Nat) :
    stosEvs d n w (k + 1) = stosEvs d n w k ++ [.write (d + BitVec.ofNat 64 (n * k)) n w] := by
  simp [stosEvs, List.range_succ]

/-- The stores of `rep stosq` with RAX = 0 over zeros. -/
theorem xfd_stos_serves {μ : Mem} {d : Addr} {pd : Perm} {N : Nat}
    (hpr : pd.r = true) (hpw : pd.w = true) (hd : Holds μ d pd (List.replicate (8 * N) 0))
    (hfd : d.toNat + 8 * N < 2 ^ 64) :
    ∀ k ≤ N, ∃ μ', Serves μ (stosEvs d 8 0 k) μ' ∧ Writes d (8 * N) μ μ' ∧
      Holds μ' d pd (List.replicate (8 * N) 0)
  | 0, _ => ⟨μ, rfl, fun _ _ => rfl, hd⟩
  | k + 1, hk => by
    obtain ⟨μ1, h1, hw1, hd1⟩ := xfd_stos_serves hpr hpw hd hfd k (by omega)
    refine ⟨μ1.store (d + BitVec.ofNat 64 (8 * k)) 8 0, ?_, ?_, ?_⟩
    · rw [xfd_stosEvs_succ]
      exact rm_serves_append μ1 h1
        ⟨hd1.readable (by simp; omega) hpr (by simp; omega),
         hd1.writable (by simp; omega) hpw (by simp; omega), rfl⟩
    · intro x hx
      rw [Mem.store_apply, if_neg, hw1 x hx]
      simp only [Mem.inRange, decide_eq_true_eq]
      intro hl
      apply hx (8 * k + (x - (d + BitVec.ofNat 64 (8 * k))).toNat) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact rm_of_sub _ _
    · intro j hj
      rw [Mem.store_apply]
      split
      · rw [hd1 j hj]; simp only [List.length_replicate] at hj; simp [List.getElem?_replicate, hj]
      · exact hd1 j hj

/-- The registers after `rep stosq` storing `N` quadwords. -/
def stosPost (f f' : Regs) (pc d : Addr) (N : Nat) : Prop :=
  Cfg f' ∧ f' .RIP = pc + 3 ∧
    f' .GPR = vectorUpdate (vectorUpdate (f .GPR) Functions.RDI (d + BitVec.ofNat 64 (8 * N)))
      Functions.RCX 0#64 ∧
    f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
    f' .ZMM = f .ZMM

variable [G : EngineGS]

/-- **`rep stosq`** with RAX = 0 over `8 * N` owned zero bytes. -/
theorem wp_stosq0 {E : CoPset} {Φ : Byte → IP} {f : Regs} {a pc : Addr} {bs : List Byte}
    {d : Addr} {N : Nat} {pd : Perm}
    (hcfg : Cfg f) (hrip : f .RIP = pc) (htx : TextPC pc)
    (hdi : (f .GPR)[Functions.RDI]! = d) (hax : (f .GPR)[Functions.RAX]! = 0)
    (hcx : ((f .GPR)[Functions.RCX]!).toNat = N)
    (hw : a.toNat + bs.length ≤ 2 ^ 64) (hk0 : (pc - a).toNat + 1 ≤ bs.length)
    (hv0 : leBytes 1 (fun j => bs.getD ((pc - a).toNat + j) 0) = 0xf3#8)
    (hk1 : (pc + 1 - a).toNat + 1 ≤ bs.length)
    (hv1 : leBytes 1 (fun j => bs.getD ((pc + 1 - a).toNat + j) 0) = 0x48#8)
    (hk2 : (pc + 2 - a).toNat + 1 ≤ bs.length)
    (hv2 : leBytes 1 (fun j => bs.getD ((pc + 2 - a).toNat + j) 0) = 0xab#8)
    (hpr : pd.r = true) (hpw : pd.w = true) :
    ⊢ codeAt a bs -∗ bytesAt d pd (List.replicate (8 * N) 0) -∗
      ▷ (bytesAt d pd (List.replicate (8 * N) 0) -∗ ∀ f', ⌜stosPost f f' pc d N⌝ -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hd H
  have hS : ∀ μ os, (∀ k ∈ [(⟨a, .discard, ⟨true, false, true⟩, bs⟩ : Chunk)], k.Holds μ) →
      Holds μ d pd (List.replicate (8 * N) 0) →
      d.toNat + (List.replicate (8 * N) (0 : Byte)).length < 2 ^ 64 →
      (∀ i < (List.replicate (8 * N) (0 : Byte)).length, UserAddr (d + BitVec.ofNat 64 i)) →
      StepS f μ os fun f' μ' => Writes d (List.replicate (8 * N) (0 : Byte)).length μ μ' ∧
        Holds μ' d pd (List.replicate (8 * N) 0) ∧ stosPost f f' pc d N := by
    intro μ os hk hd hfd hud
    have hc : (codeSeg a bs).loaded μ := (hk _ (.head _)).1
    simp only [List.length_replicate] at hfd hud ⊢
    refine stepS_cycle (not_atSyscall_of hrip (code_fetch hc hw hk0 hv0).1 (by decide))
      (fun orc => cycle_rep_stos_q f pc orc hcfg hrip htx fun k hk =>
        (by rw [hdi]; exact (hud (8 * k) (by omega)).canonical)) ?_
    rintro f' evs ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    rw [hdi, hax, hcx] at h10
    rw [hdi, hcx] at h3
    obtain ⟨μ', hs, hw', hd'⟩ := xfd_stos_serves hpr hpw hd hfd N (Nat.le_refl _)
    refine ⟨μ', ?_, hw', hd', ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩
    rw [h10]
    refine rm_serves_append μ ?_ hs
    exact serves_cons_ifetch (code_fetch hc hw hk0 hv0).1 (code_fetch hc hw hk0 hv0).2 <|
      serves_cons_ifetch (code_fetch hc hw hk1 hv1).1 (code_fetch hc hw hk1 hv1).2 <|
      serves_cons_ifetch (code_fetch hc hw hk2 hv2).1 (code_fetch hc hw hk2 hv2).2 rfl
  iapply (wp_cycle_w [⟨a, .discard, ⟨true, false, true⟩, bs⟩] d pd _ _ rfl hS) $$ [Hc] Hd
  · simp only [chunks]; isplitl [Hc]
    · iexact Hc
    · iempintro
  iintro !> - Hd %f' %hp
  iapply H $$ Hd %f' %hp

end SafeJIT.X86.Sep
