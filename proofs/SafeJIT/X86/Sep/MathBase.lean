/-
Shared machinery for `SafeJIT.X86.Sep.Math` (`src/libc/math.c`): the pure `double`
functions own no memory, so their proofs only track that RSP and the callee-saved
registers are those of the entry (`MInv`) and step to the `ret`.
-/
import SafeJIT.X86.Sep.Intf.Math
import SafeJIT.X86.Sep.Lemmas
import SafeJIT.X86.Bridges
namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The stack pointer and the callee-saved registers of `G` are those of `Gr`. -/
def MInv (Gr G : Vector (BitVec 64) 16) : Prop :=
  G[3]! = Gr[3]! ∧ G[4]! = Gr[4]! ∧ G[5]! = Gr[5]! ∧ G[12]! = Gr[12]! ∧ G[13]! = Gr[13]! ∧
    G[14]! = Gr[14]! ∧ G[15]! = Gr[15]!

theorem MInv.rfl' (Gr : Vector (BitVec 64) 16) : MInv Gr Gr :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem MInv.xret {Gr G : Vector (BitVec 64) 16} {f : Regs} {ra : Addr} (hI : MInv Gr G)
    (hc : Cfg f) (hr : f .RIP = ra) (hg : f .GPR = G.set! 4 (G[4]! + 8)) :
    XRet Gr Gr[4]! ra f := by
  obtain ⟨h3, h4, h5, h12, h13, h14, h15⟩ := hI
  refine ⟨hc, hr, ?_, ?_⟩
  · rw [hg, vector_set!_getElem!_self _ _ _ (by decide), h4]
  · intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [hg, vector_set!_getElem!_ne, h3, h5, h12, h13, h14, h15]

set_option hygiene false in
/-- Return from the function at a `ret`. -/
macro "mexit" : tactic => `(tactic| (
  xstep Hc with Hr (v := ra)
  · rw [hI.2.1]; exact hdat.load8 hfit
  · rw [hI.2.1]; simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  have hx := MInv.xret hI hcfg hrip hgpr
  iapply K $$ %f %hx [] Hr
  iempintro))

set_option hygiene false in
/-- Carry `hI : MInv Gr (f .GPR)` over a step that does not write RSP or a callee-saved
register. -/
macro "minv" : tactic => `(tactic| (
  replace hI : MInv Gr (f .GPR) := by
    rw [hgpr]
    obtain ⟨h3, h4, h5, h12, h13, h14, h15⟩ := hI
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, h3, h4, h5, h12, h13, h14, h15]
  clear hgpr
  try clear hzf
  try clear hsf
  try clear hpf
  try clear hcf
  try clear hof
  try clear hzmm))

set_option hygiene false in
/-- Step an SSE instruction whose ModRM byte `b` the bridge lemma reads twice (given as a
non-literal, so that `xstep` does not match it against the next code byte). -/
macro "msse " b:num : tactic => `(tactic| (
  xstep Hc (b := (0 : BitVec 8) + ($b : BitVec 8))
  minv))

set_option hygiene false in
/-- Step an instruction, splitting on a branch. -/
macro "mstep" : tactic => `(tactic| (
  xstep Hc
  minv
  try split at hrip))

set_option hygiene false in
/-- Continue at a join point `pc` with `h : codeAt … ⊢ mathAt … pc`. -/
macro "mjump " pc:term:max h:term:max : tactic => `(tactic| (
  guard_hyp hrip : f .RIP = $pc
  ihave H := ($h) $$ Hc
  iapply H $$ %f %⟨hcfg, hrip, hI⟩ Hr K))

set_option hygiene false in
/-- Close a loop at its head `pc` with the Löb hypothesis `IH`. -/
macro "mloop " pc:term:max : tactic => `(tactic| (
  guard_hyp hrip : f .RIP = $pc
  iapply IH $$ %f %⟨hcfg, hrip, hI⟩ Hr K))

variable [G : EngineGS]

/-- At `pc` inside a function, with RSP and the callee-saved registers as on entry (`Gr`),
the function returns to `ra`. -/
abbrev mathAt (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (pc : Addr) : IP :=
  iprop(∀ f, ⌜Cfg f ∧ f .RIP = pc ∧ MInv Gr (f .GPR)⌝ -∗ bytesQ Gr[4]! dq' pm' (qword ra) -∗
    retK E Φ Gr[4]! ra dq' pm' Gr (fun _ => emp) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

end SafeJIT.X86.Sep
