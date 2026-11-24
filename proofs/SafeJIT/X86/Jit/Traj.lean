import SafeJIT.X86.Jit.Exec

/-! # The trajectory of the x86 compile model's main loop

The states the main loop of `compile` goes through (as `SafeJIT.Jit.traj` on RV64):
`xjTraj i m` is the (pc, state) pair after `m` steps; `xjPreInsn` is the state at the entry of
a step (before the checks of the loop facts), `xjPreBody` the state right before `genInsn`; `xjLab i t` is the byte offset of the code of bytecode `t` in the final
code (`pc_map[t]`). -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

/-- `forgetAll`'s state. -/
def xjFaState (i : JIn) (s : JS) : JS :=
  { s with stype := List.replicate i.fc.maxStack AT_UNKNOWN
           ltype := List.replicate (max i.fc.nlocals 1) AT_UNKNOWN
           ssrc := List.replicate i.fc.maxStack (-1) }

/-- The state before `genInsn` in a reachable step at `pc` from `s`. -/
def xjPreInsn (pc : Nat) (i : JIn) (s : JS) : JS :=
  let d := i.fc.depthAt pc
  let s1 := { s with pcMap := s.pcMap.set pc (-1), guards := [] }
  let s2 := if d < (s1.pb : Int) then { s1 with pb := d.toNat } else s1
  let s3 := if i.tgts.getD pc 0 ≠ 0 then xjFaState i { s2 with pb := d.toNat } else s2
  { s3 with pcMap := s3.pcMap.set pc s3.buf.length }

/-- The state before `genInsn` in a reachable step at `pc` from `s`: after the checks of the loop
facts (at a target) and the recording of the loop head (the start of the body). -/
def xjPreBody (pc : Nat) (i : JIn) (s : JS) : JS :=
  let s0 := xjPreInsn pc i s
  let s1 := if i.tgts.getD pc 0 ≠ 0 then (jexec (checkFacts (i.lf.getD pc 0)) i s0).2 else s0
  { s1 with head := s1.head.set pc s1.buf.length }

/-- The state after the prologue, where the main loop starts. -/
def xjStart (i : JIn) : JS := (jexec genPrologue i (xjFaState i (initState i))).2

/-- The state after the main loop. -/
def xjLoopEnd (i : JIn) : JS := (jexec (genFrom i.fc.len 0) i (xjStart i)).2

/-- The (pc, state) pairs of the main loop: the state after `n` steps (it stays put once the
pc is past the end). -/
def xjTraj (i : JIn) : Nat → Nat × JS
  | 0 => (0, xjStart i)
  | n + 1 =>
    let p := xjTraj i n
    if p.1 < i.fc.len then (p.1 + (jexec (genStep p.1) i p.2).1.1, (jexec (genStep p.1) i p.2).2)
    else p

/-- The byte offset of the code of bytecode `t` in the final code. -/
def xjLab (i : JIn) (t : Nat) : Nat := ((xjLoopEnd i).pcMap.getD t (-1)).toNat

/-- `jumpToPcIf` jumps straight to the head of the loop at `t`: its head is known and the local
types imply its loop facts. -/
def xjHead (i : JIn) (s : JS) (t : Nat) : Prop :=
  0 ≤ s.head.getD t (-1) ∧ impliesF s.ltype (nfact i) (i.lf.getD t 0) = true

instance (i : JIn) (s : JS) (t : Nat) : Decidable (xjHead i s t) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Where `jumpToPcIf … t` from the state `s` ends up in the final code: the head of `t` or its
entry. -/
def xjDest (i : JIn) (s : JS) (t : Nat) : Nat :=
  if xjHead i s t then (s.head.getD t (-1)).toNat else xjLab i t

@[simp] theorem jexec_forgetAll (i : JIn) (s : JS) : jexec forgetAll i s = ((), xjFaState i s) := rfl

theorem xj_compile_eq (i : JIn) :
    compile i = (jexec (genFixups (xjLoopEnd i).fix) i (xjLoopEnd i)).2 := by
  show (jexec compileM i (initState i)).2 = _
  simp only [compileM, jexec_bind, jexec_forgetAll, jexec_read, jexec_get, xjLoopEnd, xjStart]

end SafeJIT.X86.Jit
