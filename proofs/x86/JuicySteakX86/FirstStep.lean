/-
The first instruction of `_start`, from the exec hypotheses: every initial
state runs `xor %ebp,%ebp` (bytes `31 ed`, fetched from the loaded text
segment), leaving `RIP = entry + 2`, `RBP = 0`, and memory and kernel state
unchanged.  The pipeline for the full proof in miniature: `ExecPost` from
`InitRegs`, `twalk` over `cycle` with a symbolic oracle and stack pointer,
and the fetches served by `Segment.load`/`Segment.can`.
-/
import JuicySteakX86.TWalkTac
import JuicySteakX86.ExecPost
import JuicySteakX86.Step
import JuicySteakX86.ImageFacts

namespace JuicySteak.X86.FirstStep

open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register
open JuicySteak.Proc (Mem Perm)
open JuicySteak.X86.Image

/-- The two bytes at `_start`, fetchable. -/
theorem fetch_start (μ : Mem) (h : seg1.loaded μ) :
    (μ.load entry 1 = some 0x31#8 ∧ μ.executable entry 1) ∧
    (μ.load (entry + 1) 1 = some 0xed#8 ∧ μ.executable (entry + 1) 1) := by
  have l0 := Segment.load h (by decide) (off := 0xee32) (n := 1) (by decide)
  have x0 := Segment.can h (q := Perm.x) (by decide) rfl (off := 0xee32) (n := 1) (by decide)
  have l1 := Segment.load h (by decide) (off := 0xee33) (n := 1) (by decide)
  have x1 := Segment.can h (q := Perm.x) (by decide) rfl (off := 0xee33) (n := 1) (by decide)
  rw [show seg1.vaddr + BitVec.ofNat 64 0xee32 = entry from rfl] at l0 x0
  rw [show seg1.vaddr + BitVec.ofNat 64 0xee33 = entry + 1 from rfl] at l1 x1
  refine ⟨⟨?_, x0⟩, ⟨?_, x1⟩⟩
  all_goals
    rw [‹μ.load _ 1 = _›]; congr 1
    simp only [leBytes, seg1, s1Data, s1Pages, Nat.reduceAdd]
    rw [paged_getD' s1Page_length _ (by decide)]
    simp only [s1Page, Nat.reduceDiv, Nat.reduceMod]
    rw [mkPage_getD _ (by decide)]
    decide +kernel

theorem first_step (σ : PState) (argv : List (List JuicySteak.Proc.Byte))
    (fs : List JuicySteak.Proc.Byte → Option (List JuicySteak.Proc.Byte))
    (h : Init entry segments argv fs σ) :
    wpS σ cycle (fun _ σ' => σ'.regs .RIP = entry + 2 ∧ (σ'.regs .GPR)[5] = 0#64 ∧
      σ'.mem = σ.mem ∧ σ'.os = σ.os) := by
  obtain ⟨sp, lo, hi, hr, hseg, -⟩ := h
  have hp := execPost_of_initRegs hr
  have h1 : seg1.loaded σ.mem := hseg _ (by simp [segments])
  apply wpS_cycle_of_tfin (ans := [⟨1, 0x31#8⟩, ⟨1, 0xed#8⟩])
    (P := fun f' evs => (f' .RIP = entry + 2 ∧ (f' .GPR)[5] = 0#64) ∧
      evs = [.read (.AK_ifetch ()) entry 1 0x31#8, .read (.AK_ifetch ()) (entry + 1) 1 0xed#8])
  · intro orc
    cases hp
    unfold entry at *
    twalk
    all_goals
      simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
      refine ⟨⟨by decide +kernel, ?_⟩, by with_unfolding_all rfl⟩
      twalk_fold
      simp [vectorUpdate, Functions.zero_extend, Sail.BitVec.zeroExtend]
  · rintro f' evs ⟨⟨hrip, hrbp⟩, rfl⟩
    refine ⟨σ.mem, ?_, hrip, hrbp, rfl, rfl⟩
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := fetch_start σ.mem h1
    simpa [serves_read, accessOk_ifetch, a1, a2] using ⟨b1, b2⟩

end JuicySteak.X86.FirstStep
