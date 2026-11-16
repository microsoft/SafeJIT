/-
`rt_binop`'s relational operators (`<`, `>`, `<=`, `>=`): two strings by `memcmp`, anything
else through `to_number`; the result is a boolean.
-/
import SafeJITX86.Sep.BinopEq
import SafeJITX86.Sep.BinopNum
import SafeJITX86.Sep.Intf.Memcmp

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
variable [SafeJIT.Holds loose_eq_spec.Stmt] [SafeJIT.Holds strict_eq_spec.Stmt]
variable [SafeJIT.Holds memcmp_spec.Stmt]

set_option hygiene false in
/-- A register fact carried over the last steps (`hgpr`). -/
macro "bc_reg " h:term : tactic => `(tactic| first
  | exact $h
  | (rw [hgpr]; exact $h)
  | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact $h))

section heap
set_option maxRecDepth 100000

set_option maxHeartbeats 16000000 in
/-- `0x4073c0`: `false`. -/
theorem bo_false {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {op : BitVec 64}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x4073c0#64) (h4 : (f .GPR)[4]! = sp - 88) :
    ⊢ codeAt 0x407310#64 boCode -∗ boFr sp nj Gr -∗ rtWorld -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ boK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Fr HW HJ Hra K
  generalize hF : f .GPR = F0 at *
  xstep Hc; xstep Hc
  have s4 : (f .GPR)[4]! = sp - 88 := by bc_reg h4
  have s0 : (f .GPR)[0]! = 0xFFFA000000000000#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  iapply (bo_retb (op := op) hpr' hcfg hrip s4 (Or.inr s0)) $$ Hc Fr HW HJ Hra K

set_option hygiene false in
/-- Close a branch of the relational result at `true` (`0x4073eb`) or `false` (`0x4073c0`). -/
macro "bc_fin" : tactic => `(tactic| first
  | (iapply (bo_retb (op := op) hpr' hcfg hrip (by bc_reg h4) (Or.inl (by
       rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])))
       $$ Hc Fr HW HJ Hra K)
  | (iapply (bo_false (op := op) hpr' hcfg hrip (by bc_reg h4)) $$ Hc Fr HW HJ Hra K))

set_option maxHeartbeats 32000000 in
/-- `0x40738f`: the comparison result (`EDX` = -1, 0, 1) turned into a boolean. -/
theorem bo_cmpfin {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {op : BitVec 64}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x40738f#64) (h4 : (f .GPR)[4]! = sp - 88) :
    ⊢ codeAt 0x407310#64 boCode -∗ boFr sp nj Gr -∗ rtWorld -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ boK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Fr HW HJ Hra K
  generalize hF : f .GPR = F0 at *
  repeat' first
    | bc_fin
    | (xstep Hc; try split at hrip)

set_option maxHeartbeats 32000000 in
/-- `0x407353`: both operands through `to_number`, then the comparison. -/
theorem bo_cmpnum {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {a b op : BitVec 64}
    (hpr' : pm'.r = true) (hsl : 8 * boWx nj ≤ sp.toNat)
    (hal : sp.toNat % 16 = 8) (hcfg : Cfg f) (hrip : f .RIP = 0x407353#64)
    (h4 : (f .GPR)[4]! = sp - 88) (h3 : (f .GPR)[3]! = a) (h5 : (f .GPR)[5]! = b) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x407310#64 boCode -∗ □ valOk a -∗ □ valOk b -∗ boFr sp nj Gr -∗
      rtWorld -∗ joinSt nj -∗ bytesQ sp dq' pm' (qword ra) -∗ boK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Ha #Hb ⟨A, B, L, Sv⟩ HW HJ Hra K
  ihave ⟨W0, W1, W2, W3, W4⟩ := bo_L_open $$ L
  ihave ⟨%w1, W1⟩ := bo_word $$ W1
  generalize hF : f .GPR = F0 at *
  xstep Hc
  have q4 : (f .GPR)[4]! = sp - 88 := by bc_reg h4
  have q7 : (f .GPR)[7]! = a := by bc_reg h3
  have q5 : (f .GPR)[5]! = b := by bc_reg h5
  clear hgpr
  iapply (bo_tn (E := E) (pc := 0x407356#64) (by simp) hsl hal hcfg hrip q4 q7) $$ HC HΦ Hc Ha A B HW HJ
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ A B HW HJ
  simp only [BitVec.reduceAdd] at hrip1
  have h51 : (f1 .GPR)[5]! = b := (hk1 5 (by decide)).trans q5
  clear hk1 q4 q5 q7
  generalize hF1 : f1 .GPR = F1 at *
  obtain ⟨V, hV⟩ : ∃ V : BitVec 64, V = ((f1 .ZMM)[0]!).extractLsb' 0 64 := ⟨_, rfl⟩
  xstep Hc
  xstep Hc with W1 writes (bytesOf 8 V)
  all_goals try (rw [← hV])
  all_goals bo_noniris (try (rw [show F1[4]! + 8#64 = sp - 80 by rw [h41]; bv_omega]))
  all_goals bo_noniris (try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h41, show sp - 88 + 8#64 = sp - 80 by bv_omega]))
  all_goals bo_noniris (try mside)
  have q4 : (f1 .GPR)[4]! = sp - 88 := by bc_reg h41
  have q7 : (f1 .GPR)[7]! = b := by bc_reg h51
  clear hgpr
  iapply (bo_tn (E := E) (pc := 0x407364#64) (by simp) hsl hal hcfg hrip q4 q7) $$ HC HΦ Hc Hb A B HW HJ
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ A B HW HJ
  simp only [BitVec.reduceAdd] at hrip2
  clear hk2
  generalize hF2 : f2 .GPR = F2 at *
  xstep Hc with W1 (v := V)
  all_goals bo_noniris (try (rw [show F2[4]! + 8#64 = sp - 80 by rw [h42]; bv_omega]))
  all_goals bo_noniris (try mside)
  rw [bytesOf_qword V]
  ihave W1 := bo_slot $$ W1
  ihave Fr : boFr sp nj Gr $$ [A B W0 W1 W2 W3 W4 Sv]
  · unfold boFr; iframe; iapply bo_L_close; iframe
  clear hV
  have h4 := h42
  clear h42
  repeat' first
    | bc_fin
    | (iapply (bo_cmpfin (op := op) hpr' hcfg hrip (by bc_reg h4)) $$ Hc Fr HW HJ Hra K)
    | (xstep Hc; try split at hrip)

end heap

end SafeJIT.X86.Sep
