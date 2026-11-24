/-
`rep stosl` (`f3 ab`) with EAX = 0 in the separation logic: zero `4 * N` owned bytes of any
content (`statement_inner`'s `while` clears its `Loop` on the stack).
-/
import SafeJIT.X86.Sep.CompFDStos

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The stores of `rep stosl` with EAX = 0 over `dst`. -/
theorem xws_serves {μ : Mem} {d : Addr} {pd : Perm} {dst : List Byte} {N : Nat}
    (hld : dst.length = 4 * N) (hpr : pd.r = true) (hpw : pd.w = true) (hd : Holds μ d pd dst)
    (hfd : d.toNat + dst.length < 2 ^ 64) :
    ∀ k ≤ N, ∃ μ', Serves μ (stosEvs d 4 0 k) μ' ∧ Writes d dst.length μ μ' ∧
      Holds μ' d pd (rmMix (List.replicate (4 * N) 0) dst (4 * k))
  | 0, _ => ⟨μ, rfl, fun _ _ => rfl, by simpa [rmMix] using hd⟩
  | k + 1, hk => by
    obtain ⟨μ1, h1, hw1, hd1⟩ := xws_serves hld hpr hpw hd hfd k (by omega)
    have hml : (rmMix (List.replicate (4 * N) 0) dst (4 * k)).length = dst.length := by
      simp [rmMix]; rw [hld]; omega
    have hld' : 4 * k + 4 ≤ (rmMix (List.replicate (4 * N) 0) dst (4 * k)).length := by
      rw [hml, hld]; omega
    refine ⟨μ1.store (d + BitVec.ofNat 64 (4 * k)) 4 0, ?_, ?_, ?_⟩
    · rw [xfd_stosEvs_succ]
      exact rm_serves_append μ1 h1
        ⟨hd1.readable (by rw [hml]; exact hfd) hpr hld',
         hd1.writable (by rw [hml]; exact hfd) hpw hld', rfl⟩
    · intro x hx
      rw [Mem.store_apply, if_neg, hw1 x hx]
      simp only [Mem.inRange, decide_eq_true_eq]
      intro hl
      apply hx (4 * k + (x - (d + BitVec.ofNat 64 (4 * k))).toNat) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact rm_of_sub _ _
    · intro j hj
      have hj' : j < dst.length := by
        simp [rmMix] at hj; rw [hld] at *; omega
      have hjd : j < 2 ^ 64 := by omega
      have hrl : (List.replicate (4 * N) (0 : Byte)).length = dst.length := by simp [hld]
      rw [Mem.store_apply, rmMix_getD hrl hj']
      by_cases hr : 4 * k ≤ j ∧ j < 4 * k + 4
      · rw [if_pos (by simp only [Mem.inRange, decide_eq_true_eq]; rw [rm_sub_toNat d hjd hr.1]; omega),
          hd1 j (by rw [hml]; exact hj'), if_pos (by omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, show j < 4 * N by omega]
      · rw [if_neg, hd1 j (by rw [hml]; exact hj'), rmMix_getD hrl hj']
        · by_cases hjk : j < 4 * k
          · rw [if_pos hjk, if_pos (by omega)]
          · rw [if_neg hjk, if_neg (by omega)]
        simp only [Mem.inRange, decide_eq_true_eq]
        by_cases hjk : j < 4 * k
        · exact rm_sub_toNat_lt d hjk (by omega)
        · rw [rm_sub_toNat d hjd (by omega)]; omega

theorem xws_mix_all {dst : List Byte} {N : Nat} (hld : dst.length = 4 * N) :
    rmMix (List.replicate (4 * N) 0) dst (4 * N) = List.replicate (4 * N) 0 := by
  simp [rmMix, hld]

/-- The registers after `rep stosl` storing `N` doublewords. -/
def stosPostL (f f' : Regs) (pc d : Addr) (N : Nat) : Prop :=
  Cfg f' ∧ f' .RIP = pc + 2 ∧
    f' .GPR = vectorUpdate (vectorUpdate (f .GPR) Functions.RDI (d + BitVec.ofNat 64 (4 * N)))
      Functions.RCX 0#64 ∧
    f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
    f' .ZMM = f .ZMM

variable [G : EngineGS]

/-- **`rep stosl`** with EAX = 0 over `4 * N` owned bytes. -/
theorem wp_stosl0 {E : CoPset} {Φ : Byte → IP} {f : Regs} {a pc : Addr} {bs : List Byte}
    {d : Addr} {N : Nat} {pd : Perm} {dst : List Byte} (hld : dst.length = 4 * N)
    (hcfg : Cfg f) (hrip : f .RIP = pc) (htx : TextPC pc)
    (hdi : (f .GPR)[Functions.RDI]! = d) (hax : ((f .GPR)[Functions.RAX]!).setWidth 32 = 0)
    (hcx : ((f .GPR)[Functions.RCX]!).toNat = N)
    (hw : a.toNat + bs.length ≤ 2 ^ 64) (hk0 : (pc - a).toNat + 1 ≤ bs.length)
    (hv0 : leBytes 1 (fun j => bs.getD ((pc - a).toNat + j) 0) = 0xf3#8)
    (hk1 : (pc + 1 - a).toNat + 1 ≤ bs.length)
    (hv1 : leBytes 1 (fun j => bs.getD ((pc + 1 - a).toNat + j) 0) = 0xab#8)
    (hpr : pd.r = true) (hpw : pd.w = true) :
    ⊢ codeAt a bs -∗ bytesAt d pd dst -∗
      ▷ (bytesAt d pd (List.replicate (4 * N) 0) -∗ ∀ f', ⌜stosPostL f f' pc d N⌝ -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hd H
  have hS : ∀ μ os, (∀ k ∈ [(⟨a, .discard, ⟨true, false, true⟩, bs⟩ : Chunk)], k.Holds μ) →
      Holds μ d pd dst → d.toNat + dst.length < 2 ^ 64 →
      (∀ i < dst.length, UserAddr (d + BitVec.ofNat 64 i)) →
      StepS f μ os fun f' μ' => Writes d dst.length μ μ' ∧
        Holds μ' d pd (List.replicate (4 * N) 0) ∧ stosPostL f f' pc d N := by
    intro μ os hk hd hfd hud
    have hc : (codeSeg a bs).loaded μ := (hk _ (.head _)).1
    refine stepS_cycle (not_atSyscall_of hrip (code_fetch hc hw hk0 hv0).1 (by decide))
      (fun orc => cycle_rep_stos_l f pc orc hcfg hrip htx fun k hk =>
        (by rw [hdi]; exact (hud (4 * k) (by omega)).canonical)) ?_
    rintro f' evs ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    rw [hdi, hax, hcx] at h10
    rw [hdi, hcx] at h3
    obtain ⟨μ', hs, hw', hd'⟩ := xws_serves hld hpr hpw hd hfd N (Nat.le_refl _)
    rw [xws_mix_all hld] at hd'
    refine ⟨μ', ?_, hw', hd', ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩
    rw [h10]
    refine rm_serves_append μ ?_ hs
    exact serves_cons_ifetch (code_fetch hc hw hk0 hv0).1 (code_fetch hc hw hk0 hv0).2 <|
      serves_cons_ifetch (code_fetch hc hw hk1 hv1).1 (code_fetch hc hw hk1 hv1).2 rfl
  iapply (wp_cycle_w [⟨a, .discard, ⟨true, false, true⟩, bs⟩] d pd _ _ (by simp [hld]) hS) $$ [Hc] Hd
  · simp only [chunks]; isplitl [Hc]
    · iexact Hc
    · iempintro
  iintro !> - Hd %f' %hp
  iapply H $$ Hd %f' %hp

end SafeJIT.X86.Sep
