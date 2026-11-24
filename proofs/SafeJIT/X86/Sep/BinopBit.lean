/-
`rt_binop`'s bitwise operators `&`, `|`, `^`, `<<`, `>>`, `>>>`: both operands as `int32`
(directly for an `int32` value, else via `to_int32.part.0`), then the boxed `int32` (or, for
`>>>`, `mk_number` of the unsigned result).
-/
import SafeJIT.X86.Sep.BinopBase
import SafeJIT.Sep.Model.Natives

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS] [J : SafeJIT.Sep.JitModel]
variable [SafeJIT.Holds to_number_spec.Stmt] [SafeJIT.Holds to_int32_spec.Stmt]
variable [SafeJIT.Holds mk_number_spec.Stmt]

set_option hygiene false in
/-- A register fact carried over the last steps (`hgpr`). -/
macro "bo_reg " h:term : tactic => `(tactic| first
  | exact $h
  | (rw [hgpr]; exact $h)
  | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact $h))

section heap
set_option maxRecDepth 100000

set_option maxHeartbeats 32000000 in
/-- The second operand of the bitwise operators (at `pc`), then the result. -/
theorem bo_bitB {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {b op : BitVec 64} {pc : Addr}
    (hpc : pc = 0x4074a1#64 ∨ pc = 0x4074e9#64 ∨ pc = 0x407539#64 ∨ pc = 0x407589#64 ∨
      pc = 0x4075d9#64 ∨ pc = 0x407629#64)
    (hpr' : pm'.r = true) (hop : ¬(19 ≤ op.toNat ∧ op.toNat ≤ 26)) (hsl : 8 * boWx nj ≤ sp.toNat)
    (hal : sp.toNat % 16 = 8) (hcfg : Cfg f) (hrip : f .RIP = pc) (h4 : (f .GPR)[4]! = sp - 88)
    (h5 : (f .GPR)[5]! = b) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x407310#64 boCode -∗ □ valOk b -∗ boFr sp nj Gr -∗
      rtWorld -∗ joinSt nj -∗ bytesQ sp dq' pm' (qword ra) -∗ boK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Hb ⟨A, B, Fr⟩ HW HJ Hra K
  generalize hF : f .GPR = F0 at *
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl
  · xstep Hc; xstep Hc; xstep Hc; xstep Hc
    have q4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
    have q5 : (f .GPR)[5]! = b := by bo_reg h5
    split at hrip
    · xstep Hc; xstep Hc
      xstep Hc; xstep Hc; xstep Hc; xstep Hc
      have s4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
      have s0 : (f .GPR)[0]! >>> 48 = 0xFFF9#64 := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; bv_decide
      iapply (bo_ret (op := op) hpr' hcfg hrip s4 (fun h => absurd h hop)) $$ Hc [] [A B Fr] HW HJ Hra K
      · iapply int_valOk s0
      · unfold boFr; iframe

    · xstep Hc
      have r4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
      have r7 : (f .GPR)[7]! = b := by bo_reg h5
      clear hgpr
      iapply (bo_t32 (E := E) (pc := 0x4074b7#64) (by simp) hsl hal hcfg hrip r4 r7) $$ HC HΦ Hc Hb A B HW HJ
      iintro %f %⟨hcfg, hrip, h4, -⟩ A B HW HJ
      simp only [BitVec.reduceAdd] at hrip
      generalize hF1 : f .GPR = F1 at *
      xstep Hc; xstep Hc; xstep Hc; xstep Hc
      have s4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
      have s0 : (f .GPR)[0]! >>> 48 = 0xFFF9#64 := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; bv_decide
      iapply (bo_ret (op := op) hpr' hcfg hrip s4 (fun h => absurd h hop)) $$ Hc [] [A B Fr] HW HJ Hra K
      · iapply int_valOk s0
      · unfold boFr; iframe

  · xstep Hc; xstep Hc; xstep Hc; xstep Hc
    have q4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
    have q5 : (f .GPR)[5]! = b := by bo_reg h5
    split at hrip
    · xstep Hc; xstep Hc
      xstep Hc; xstep Hc; xstep Hc; xstep Hc
      have s4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
      have s0 : (f .GPR)[0]! >>> 48 = 0xFFF9#64 := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; bv_decide
      iapply (bo_ret (op := op) hpr' hcfg hrip s4 (fun h => absurd h hop)) $$ Hc [] [A B Fr] HW HJ Hra K
      · iapply int_valOk s0
      · unfold boFr; iframe

    · xstep Hc
      have r4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
      have r7 : (f .GPR)[7]! = b := by bo_reg h5
      clear hgpr
      iapply (bo_t32 (E := E) (pc := 0x4074ff#64) (by simp) hsl hal hcfg hrip r4 r7) $$ HC HΦ Hc Hb A B HW HJ
      iintro %f %⟨hcfg, hrip, h4, -⟩ A B HW HJ
      simp only [BitVec.reduceAdd] at hrip
      generalize hF1 : f .GPR = F1 at *
      xstep Hc; xstep Hc; xstep Hc; xstep Hc
      have s4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
      have s0 : (f .GPR)[0]! >>> 48 = 0xFFF9#64 := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; bv_decide
      iapply (bo_ret (op := op) hpr' hcfg hrip s4 (fun h => absurd h hop)) $$ Hc [] [A B Fr] HW HJ Hra K
      · iapply int_valOk s0
      · unfold boFr; iframe

  · xstep Hc; xstep Hc; xstep Hc; xstep Hc
    have q4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
    have q5 : (f .GPR)[5]! = b := by bo_reg h5
    split at hrip
    · xstep Hc; xstep Hc
      xstep Hc; xstep Hc; xstep Hc; xstep Hc
      have s4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
      have s0 : (f .GPR)[0]! >>> 48 = 0xFFF9#64 := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; bv_decide
      iapply (bo_ret (op := op) hpr' hcfg hrip s4 (fun h => absurd h hop)) $$ Hc [] [A B Fr] HW HJ Hra K
      · iapply int_valOk s0
      · unfold boFr; iframe

    · xstep Hc
      have r4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
      have r7 : (f .GPR)[7]! = b := by bo_reg h5
      clear hgpr
      iapply (bo_t32 (E := E) (pc := 0x40754f#64) (by simp) hsl hal hcfg hrip r4 r7) $$ HC HΦ Hc Hb A B HW HJ
      iintro %f %⟨hcfg, hrip, h4, -⟩ A B HW HJ
      simp only [BitVec.reduceAdd] at hrip
      generalize hF1 : f .GPR = F1 at *
      xstep Hc; xstep Hc; xstep Hc; xstep Hc
      have s4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
      have s0 : (f .GPR)[0]! >>> 48 = 0xFFF9#64 := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; bv_decide
      iapply (bo_ret (op := op) hpr' hcfg hrip s4 (fun h => absurd h hop)) $$ Hc [] [A B Fr] HW HJ Hra K
      · iapply int_valOk s0
      · unfold boFr; iframe

  · xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
    have q4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
    have q5 : (f .GPR)[5]! = b := by bo_reg h5
    split at hrip
    · xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
      have s4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
      have s0 : (f .GPR)[0]! >>> 48 = 0xFFF9#64 := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; bv_decide
      iapply (bo_ret (op := op) hpr' hcfg hrip s4 (fun h => absurd h hop)) $$ Hc [] [A B Fr] HW HJ Hra K
      · iapply int_valOk s0
      · unfold boFr; iframe

    · xstep Hc
      have r4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
      have r7 : (f .GPR)[7]! = b := by bo_reg h5
      clear hgpr
      iapply (bo_t32 (E := E) (pc := 0x40759d#64) (by simp) hsl hal hcfg hrip r4 r7) $$ HC HΦ Hc Hb A B HW HJ
      iintro %f %⟨hcfg, hrip, h4, -⟩ A B HW HJ
      simp only [BitVec.reduceAdd] at hrip
      generalize hF1 : f .GPR = F1 at *
      xstep Hc
      xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
      have s4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
      have s0 : (f .GPR)[0]! >>> 48 = 0xFFF9#64 := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; bv_decide
      iapply (bo_ret (op := op) hpr' hcfg hrip s4 (fun h => absurd h hop)) $$ Hc [] [A B Fr] HW HJ Hra K
      · iapply int_valOk s0
      · unfold boFr; iframe

  · xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
    have q4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
    have q5 : (f .GPR)[5]! = b := by bo_reg h5
    split at hrip
    · xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
      have s4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
      have s0 : (f .GPR)[0]! >>> 48 = 0xFFF9#64 := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; bv_decide
      iapply (bo_ret (op := op) hpr' hcfg hrip s4 (fun h => absurd h hop)) $$ Hc [] [A B Fr] HW HJ Hra K
      · iapply int_valOk s0
      · unfold boFr; iframe

    · xstep Hc
      have r4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
      have r7 : (f .GPR)[7]! = b := by bo_reg h5
      clear hgpr
      iapply (bo_t32 (E := E) (pc := 0x4075ed#64) (by simp) hsl hal hcfg hrip r4 r7) $$ HC HΦ Hc Hb A B HW HJ
      iintro %f %⟨hcfg, hrip, h4, -⟩ A B HW HJ
      simp only [BitVec.reduceAdd] at hrip
      generalize hF1 : f .GPR = F1 at *
      xstep Hc
      xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
      have s4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
      have s0 : (f .GPR)[0]! >>> 48 = 0xFFF9#64 := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; bv_decide
      iapply (bo_ret (op := op) hpr' hcfg hrip s4 (fun h => absurd h hop)) $$ Hc [] [A B Fr] HW HJ Hra K
      · iapply int_valOk s0
      · unfold boFr; iframe

  · xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
    have q4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
    have q5 : (f .GPR)[5]! = b := by bo_reg h5
    split at hrip
    · xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
      have s4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
      iapply (bo_mk hpr' hop hcfg hrip s4) $$ HC Hc [A B Fr] HW HJ Hra K
      unfold boFr; iframe

    · xstep Hc
      have r4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
      have r7 : (f .GPR)[7]! = b := by bo_reg h5
      clear hgpr
      iapply (bo_t32 (E := E) (pc := 0x40763d#64) (by simp) hsl hal hcfg hrip r4 r7) $$ HC HΦ Hc Hb A B HW HJ
      iintro %f %⟨hcfg, hrip, h4, -⟩ A B HW HJ
      simp only [BitVec.reduceAdd] at hrip
      generalize hF1 : f .GPR = F1 at *
      xstep Hc
      xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
      have s4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
      iapply (bo_mk hpr' hop hcfg hrip s4) $$ HC Hc [A B Fr] HW HJ Hra K
      unfold boFr; iframe


set_option maxHeartbeats 32000000 in
/-- The bitwise operators (at `pc`, from the jump table). -/
theorem bo_bit {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {a b op : BitVec 64} {pc : Addr}
    (hpc : pc = 0x407488#64 ∨ pc = 0x4074d0#64 ∨ pc = 0x407520#64 ∨ pc = 0x407570#64 ∨
      pc = 0x4075c0#64 ∨ pc = 0x407610#64)
    (hpr' : pm'.r = true) (hop : ¬(19 ≤ op.toNat ∧ op.toNat ≤ 26)) (hsl : 8 * boWx nj ≤ sp.toNat)
    (hal : sp.toNat % 16 = 8) (hcfg : Cfg f) (hrip : f .RIP = pc) (h4 : (f .GPR)[4]! = sp - 88)
    (h5 : (f .GPR)[5]! = b) (h6 : (f .GPR)[6]! = a) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x407310#64 boCode -∗ □ valOk a -∗ □ valOk b -∗ boFr sp nj Gr -∗
      rtWorld -∗ joinSt nj -∗ bytesQ sp dq' pm' (qword ra) -∗ boK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Ha #Hb ⟨A, B, Fr⟩ HW HJ Hra K
  generalize hF : f .GPR = F0 at *
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl
  · xstep Hc; xstep Hc; xstep Hc; xstep Hc
    have q4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
    have q5 : (f .GPR)[5]! = b := by bo_reg h5
    have q6 : (f .GPR)[6]! = a := by bo_reg h6
    split at hrip
    · iapply (bo_bitB (b := b) (pc := 0x4074a1#64) (by simp) hpr' hop hsl hal hcfg hrip q4 q5) $$ HC HΦ Hc Hb [A B Fr] HW HJ Hra K
      unfold boFr; iframe
    · xstep Hc
      have r4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
      have r5 : (f .GPR)[5]! = b := by bo_reg h5
      have r7 : (f .GPR)[7]! = a := by bo_reg h6
      clear hgpr
      iapply (bo_t32 (E := E) (pc := 0x40749a#64) (by simp) hsl hal hcfg hrip r4 r7) $$ HC HΦ Hc Ha A B HW HJ
      iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ A B HW HJ
      simp only [BitVec.reduceAdd] at hrip1
      have h51 : (f1 .GPR)[5]! = b := (hk1 5 (by decide)).trans r5
      clear hk1
      generalize hF1 : f1 .GPR = F1 at *
      xstep Hc
      have s4 : (f1 .GPR)[4]! = sp - 88 := by bo_reg h41
      have s5 : (f1 .GPR)[5]! = b := by bo_reg h51
      iapply (bo_bitB (b := b) (pc := 0x4074a1#64) (by simp) hpr' hop hsl hal hcfg hrip s4 s5) $$ HC HΦ Hc Hb [A B Fr] HW HJ Hra K
      unfold boFr; iframe
  · xstep Hc; xstep Hc; xstep Hc; xstep Hc
    have q4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
    have q5 : (f .GPR)[5]! = b := by bo_reg h5
    have q6 : (f .GPR)[6]! = a := by bo_reg h6
    split at hrip
    · iapply (bo_bitB (b := b) (pc := 0x4074e9#64) (by simp) hpr' hop hsl hal hcfg hrip q4 q5) $$ HC HΦ Hc Hb [A B Fr] HW HJ Hra K
      unfold boFr; iframe
    · xstep Hc
      have r4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
      have r5 : (f .GPR)[5]! = b := by bo_reg h5
      have r7 : (f .GPR)[7]! = a := by bo_reg h6
      clear hgpr
      iapply (bo_t32 (E := E) (pc := 0x4074e2#64) (by simp) hsl hal hcfg hrip r4 r7) $$ HC HΦ Hc Ha A B HW HJ
      iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ A B HW HJ
      simp only [BitVec.reduceAdd] at hrip1
      have h51 : (f1 .GPR)[5]! = b := (hk1 5 (by decide)).trans r5
      clear hk1
      generalize hF1 : f1 .GPR = F1 at *
      xstep Hc
      have s4 : (f1 .GPR)[4]! = sp - 88 := by bo_reg h41
      have s5 : (f1 .GPR)[5]! = b := by bo_reg h51
      iapply (bo_bitB (b := b) (pc := 0x4074e9#64) (by simp) hpr' hop hsl hal hcfg hrip s4 s5) $$ HC HΦ Hc Hb [A B Fr] HW HJ Hra K
      unfold boFr; iframe
  · xstep Hc; xstep Hc; xstep Hc; xstep Hc
    have q4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
    have q5 : (f .GPR)[5]! = b := by bo_reg h5
    have q6 : (f .GPR)[6]! = a := by bo_reg h6
    split at hrip
    · iapply (bo_bitB (b := b) (pc := 0x407539#64) (by simp) hpr' hop hsl hal hcfg hrip q4 q5) $$ HC HΦ Hc Hb [A B Fr] HW HJ Hra K
      unfold boFr; iframe
    · xstep Hc
      have r4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
      have r5 : (f .GPR)[5]! = b := by bo_reg h5
      have r7 : (f .GPR)[7]! = a := by bo_reg h6
      clear hgpr
      iapply (bo_t32 (E := E) (pc := 0x407532#64) (by simp) hsl hal hcfg hrip r4 r7) $$ HC HΦ Hc Ha A B HW HJ
      iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ A B HW HJ
      simp only [BitVec.reduceAdd] at hrip1
      have h51 : (f1 .GPR)[5]! = b := (hk1 5 (by decide)).trans r5
      clear hk1
      generalize hF1 : f1 .GPR = F1 at *
      xstep Hc
      have s4 : (f1 .GPR)[4]! = sp - 88 := by bo_reg h41
      have s5 : (f1 .GPR)[5]! = b := by bo_reg h51
      iapply (bo_bitB (b := b) (pc := 0x407539#64) (by simp) hpr' hop hsl hal hcfg hrip s4 s5) $$ HC HΦ Hc Hb [A B Fr] HW HJ Hra K
      unfold boFr; iframe
  · xstep Hc; xstep Hc; xstep Hc; xstep Hc
    have q4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
    have q5 : (f .GPR)[5]! = b := by bo_reg h5
    have q6 : (f .GPR)[6]! = a := by bo_reg h6
    split at hrip
    · iapply (bo_bitB (b := b) (pc := 0x407589#64) (by simp) hpr' hop hsl hal hcfg hrip q4 q5) $$ HC HΦ Hc Hb [A B Fr] HW HJ Hra K
      unfold boFr; iframe
    · xstep Hc
      have r4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
      have r5 : (f .GPR)[5]! = b := by bo_reg h5
      have r7 : (f .GPR)[7]! = a := by bo_reg h6
      clear hgpr
      iapply (bo_t32 (E := E) (pc := 0x407582#64) (by simp) hsl hal hcfg hrip r4 r7) $$ HC HΦ Hc Ha A B HW HJ
      iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ A B HW HJ
      simp only [BitVec.reduceAdd] at hrip1
      have h51 : (f1 .GPR)[5]! = b := (hk1 5 (by decide)).trans r5
      clear hk1
      generalize hF1 : f1 .GPR = F1 at *
      xstep Hc
      have s4 : (f1 .GPR)[4]! = sp - 88 := by bo_reg h41
      have s5 : (f1 .GPR)[5]! = b := by bo_reg h51
      iapply (bo_bitB (b := b) (pc := 0x407589#64) (by simp) hpr' hop hsl hal hcfg hrip s4 s5) $$ HC HΦ Hc Hb [A B Fr] HW HJ Hra K
      unfold boFr; iframe
  · xstep Hc; xstep Hc; xstep Hc; xstep Hc
    have q4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
    have q5 : (f .GPR)[5]! = b := by bo_reg h5
    have q6 : (f .GPR)[6]! = a := by bo_reg h6
    split at hrip
    · iapply (bo_bitB (b := b) (pc := 0x4075d9#64) (by simp) hpr' hop hsl hal hcfg hrip q4 q5) $$ HC HΦ Hc Hb [A B Fr] HW HJ Hra K
      unfold boFr; iframe
    · xstep Hc
      have r4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
      have r5 : (f .GPR)[5]! = b := by bo_reg h5
      have r7 : (f .GPR)[7]! = a := by bo_reg h6
      clear hgpr
      iapply (bo_t32 (E := E) (pc := 0x4075d2#64) (by simp) hsl hal hcfg hrip r4 r7) $$ HC HΦ Hc Ha A B HW HJ
      iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ A B HW HJ
      simp only [BitVec.reduceAdd] at hrip1
      have h51 : (f1 .GPR)[5]! = b := (hk1 5 (by decide)).trans r5
      clear hk1
      generalize hF1 : f1 .GPR = F1 at *
      xstep Hc
      have s4 : (f1 .GPR)[4]! = sp - 88 := by bo_reg h41
      have s5 : (f1 .GPR)[5]! = b := by bo_reg h51
      iapply (bo_bitB (b := b) (pc := 0x4075d9#64) (by simp) hpr' hop hsl hal hcfg hrip s4 s5) $$ HC HΦ Hc Hb [A B Fr] HW HJ Hra K
      unfold boFr; iframe
  · xstep Hc; xstep Hc; xstep Hc; xstep Hc
    have q4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
    have q5 : (f .GPR)[5]! = b := by bo_reg h5
    have q6 : (f .GPR)[6]! = a := by bo_reg h6
    split at hrip
    · iapply (bo_bitB (b := b) (pc := 0x407629#64) (by simp) hpr' hop hsl hal hcfg hrip q4 q5) $$ HC HΦ Hc Hb [A B Fr] HW HJ Hra K
      unfold boFr; iframe
    · xstep Hc
      have r4 : (f .GPR)[4]! = sp - 88 := by bo_reg h4
      have r5 : (f .GPR)[5]! = b := by bo_reg h5
      have r7 : (f .GPR)[7]! = a := by bo_reg h6
      clear hgpr
      iapply (bo_t32 (E := E) (pc := 0x407622#64) (by simp) hsl hal hcfg hrip r4 r7) $$ HC HΦ Hc Ha A B HW HJ
      iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ A B HW HJ
      simp only [BitVec.reduceAdd] at hrip1
      have h51 : (f1 .GPR)[5]! = b := (hk1 5 (by decide)).trans r5
      clear hk1
      generalize hF1 : f1 .GPR = F1 at *
      xstep Hc
      have s4 : (f1 .GPR)[4]! = sp - 88 := by bo_reg h41
      have s5 : (f1 .GPR)[5]! = b := by bo_reg h51
      iapply (bo_bitB (b := b) (pc := 0x407629#64) (by simp) hpr' hop hsl hal hcfg hrip s4 s5) $$ HC HΦ Hc Hb [A B Fr] HW HJ Hra K
      unfold boFr; iframe

end heap

end SafeJIT.X86.Sep
