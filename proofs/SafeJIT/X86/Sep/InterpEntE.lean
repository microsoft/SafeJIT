/-
The interpreter's prologue, part 5: filling the locals past the arguments with `undefined`
(`0x405463`).
-/
import SafeJIT.X86.Sep.InterpEntD

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

set_option maxRecDepth 100000

theorem vb_undef_ok : ⊢ valOk (HG := HG) 0xfffa000000000003#64 := by
  unfold valOk
  iright; ileft; ipureintro; unfold IsSpecial ptrMask; constructor <;> decide

/-- The register file in the fill loop at `0x4054a0`, at word `i` from `b`. -/
abbrev vbFG (Gr : Vector (BitVec 64) 16) (b : Addr) (i : Nat) : Vector (BitVec 64) 16 :=
  Gr.set! 0 (b + BitVec.ofNat 64 (8 * i))

/-- The fill loop's continuation. -/
def vbFillK (E : CoPset) (Φ : Byte → IP) (Gr : Vector (BitVec 64) 16) (b : Addr) (N : Nat)
    (u : BitVec 64) : IP :=
  iprop(∀ f', ⌜Cfg f' ∧ f' .RIP = 0x4054b0#64 ∧ f' .GPR = vbFG Gr b N⌝ -∗
    vstk b (List.replicate N u) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

/-- The fill loop at `0x4054a0`, at word `i` of `N`. -/
abbrev vbFillL (E : CoPset) (Φ : Byte → IP) (Gr : Vector (BitVec 64) 16) (b : Addr) (N i : Nat)
    (u : BitVec 64) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x4054a0#64 → f .GPR = vbFG Gr b i →
    ⊢ codeAt 0x4053c0#64 vcbCode -∗ □ valOk u -∗ vstk b (List.replicate i u) -∗
      slots (b + BitVec.ofNat 64 (8 * i)) (N - i) -∗
      vbFillK E Φ Gr b N u -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

section
variable {E : CoPset} {Φ : Byte → IP} {Gr : Vector (BitVec 64) 16} {b : Addr} {N : Nat}
  {u : BitVec 64}

theorem vb_vstk_snoc {i : Nat} {c : Addr} (hc : c = b + BitVec.ofNat 64 (8 * i)) :
    vstk b (List.replicate i u) ∗ ptsN c (.own 1) rwPerm 8 u ∗ □ valOk u ⊢
      vstk b (List.replicate (i + 1) u) := by
  rw [List.replicate_succ']
  exact vstk_push (by rw [hc, List.length_replicate])

set_option maxHeartbeats 8000000 in
theorem vb_fill_iter (hn : b.toNat + 8 * N < 2 ^ 64) (h1 : Gr[1]! = b + BitVec.ofNat 64 (8 * N))
    (h2 : Gr[2]! = u) (i : Nat) (hi : i + 2 ≤ N)
    (hnext : i + 2 < N → vbFillL E Φ Gr b N (i + 2) u) : vbFillL E Φ Gr b N i u := by
  intro f hcfg hrip hgpr
  iintro #Hc #Hu Hw Hz K
  rw [show N - i = (N - i - 2) + 1 + 1 by omega]
  ihave ⟨⟨%w0, H0⟩, Hz⟩ := slots_succ.1 $$ Hz
  ihave ⟨⟨%w1, H1⟩, Hz⟩ := slots_succ.1 $$ Hz
  rw [ptsN_eq_bytes 8 (b + BitVec.ofNat 64 (8 * i)) w0, ptsN_eq_bytes 8 (b + BitVec.ofNat 64 (8 * i) + 8) w1]
  xstep Hc with H0 writes (bytesOf 8 u)
  all_goals vc_side (try rw [h2])
  all_goals vc_side (try pside)
  xstep Hc
  have ha : b + BitVec.ofNat 64 (8 * i) + 16#64 + 18446744073709551608#64 =
      b + BitVec.ofNat 64 (8 * i) + 8#64 := by bv_decide
  xstep Hc with H1 writes (bytesOf 8 u)
  all_goals vc_side (try rw [ha])
  all_goals vc_side (try rw [h2])
  all_goals vc_side (try pside)
  xstep Hc
  xstep Hc
  have hc : b + BitVec.ofNat 64 (8 * i) + 16#64 = b + BitVec.ofNat 64 (8 * (i + 2)) := by
    rw [show 8 * (i + 2) = 8 * i + 16 by omega, BitVec.ofNat_add, BitVec.add_assoc]
  have hd : b + BitVec.ofNat 64 (8 * (i + 2)) - Gr[1]! =
      BitVec.ofNat 64 (8 * (i + 2)) - BitVec.ofNat 64 (8 * N) := by
    rw [h1]
    generalize BitVec.ofNat 64 (8 * (i + 2)) = x
    generalize BitVec.ofNat 64 (8 * N) = y
    bv_omega
  rw [hc, hd] at hrip
  rw [hc] at hgpr
  try simp only [bytesAt]
  rw [← ptsN_eq_bytes 8 (b + BitVec.ofNat 64 (8 * i)) u,
    ← ptsN_eq_bytes 8 (b + BitVec.ofNat 64 (8 * i) + 8) u]
  ihave Hw := vb_vstk_snoc rfl $$ [Hw H0]
  · iframe; iexact Hu
  ihave Hw := vb_vstk_snoc (i := i + 1) (c := b + BitVec.ofNat 64 (8 * i) + 8)
    (by rw [show 8 * (i + 1) = 8 * i + 8 by omega, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl) $$ [Hw H1]
  · iframe; iexact Hu
  by_cases hl : i + 2 = N
  · rw [if_neg fun h => (ofBool_sub_eq_zero (a := 8 * (i + 2)) (b := 8 * N) (by omega) (by omega)).1 h
      (by omega)] at hrip
    subst hl
    unfold vbFillK
    iapply K $$ %f %⟨hcfg, hrip, by rw [hgpr]⟩ Hw
  · rw [if_pos ((ofBool_sub_eq_zero (a := 8 * (i + 2)) (b := 8 * N) (by omega) (by omega)).2
      (by omega))] at hrip
    iapply (hnext (by omega) f hcfg hrip hgpr) $$ Hc Hu Hw [Hz] K
    rw [show N - (i + 2) = N - i - 2 by omega,
      show 8 * (i + 2) = 8 * i + 8 + 8 by omega, BitVec.ofNat_add, BitVec.ofNat_add]
    simp only [← BitVec.add_assoc]
    iexact Hz

theorem vb_fill_loop (hn : b.toNat + 8 * N < 2 ^ 64) (h1 : Gr[1]! = b + BitVec.ofNat 64 (8 * N))
    (h2 : Gr[2]! = u) : ∀ k i, i + 2 * k + 2 = N → vbFillL E Φ Gr b N i u := by
  intro k
  induction k with
  | zero =>
    intro i hi
    exact vb_fill_iter hn h1 h2 i (by omega) fun h => absurd h (by omega)
  | succ k ih =>
    intro i hi
    exact vb_fill_iter hn h1 h2 i (by omega) fun _ => ih (i + 2) (by omega)

end

end SafeJIT.X86.Sep
