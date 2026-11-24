/-
`rt_binop`'s `+` from `0x407718`: dispatch on the operands' tags and types to the numeric
sum (`bo_muladd`) or the string concatenation (`bo_cat`).
-/
import SafeJIT.X86.Sep.BinopCat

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
variable [SafeJIT.Holds mk_number_spec.Stmt] [SafeJIT.Holds to_string_spec.Stmt]
variable [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds memcpy_spec.Stmt]
variable [SafeJIT.Holds gc_add_spec.Stmt] [SafeJIT.Holds js_error_lit.Stmt]
variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
variable [SafeJIT.Holds strict_eq_spec.Stmt]

theorem ba_tag (v : BitVec 64)
    (hc : BitVec.ofBool (v >>> (48#8 &&& 63#8) - 65532#64 == 0) = 1#1) : v >>> 48 = 0xFFFC#64 := by
  revert hc; bv_decide

section heap
set_option maxRecDepth 100000

set_option hygiene false in
/-- Carry the register facts across one step. -/
macro "ba_upd" : tactic => `(tactic| (
  (try (replace q2 : (f .GPR)[2]! = 0xffffffffffff#64 := by bs_reg q2))
  (try (replace q3 : (f .GPR)[3]! = a := by bs_reg q3))
  (try (replace q4 : (f .GPR)[4]! = sp - 88 := by bs_reg q4))
  (try (replace q5 : (f .GPR)[5]! = b := by bs_reg q5))
  (try (replace q6 : (f .GPR)[6]! = a := by bs_reg q6))
  (try clear hgpr)))

set_option hygiene false in
/-- Finish a branch of the dispatch: concatenation, numeric sum, or one more step. -/
macro "ba_fin" : tactic => `(tactic|
  repeat' first
    | (iapply (bo_cat hpr' hop hsl hal hcfg hrip q4 q3 q5) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K)
    | (iapply (bo_muladd (pc := 0x40773a#64) (Or.inr rfl) hpr' hop hsl hal hcfg hrip q4 q3 q5 q6) $$
        HC HΦ Hc Ha Hb Fr HW HJ Hra K)
    | (xstep Hc; ba_upd; try split at hrip))

set_option maxHeartbeats 16000000 in
/-- `0x4078e8`: only `b` is an object; strings and booleans-as-objects concatenate. -/
theorem bo_addb {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {a b op : BitVec 64}
    (hpr' : pm'.r = true) (hop : ¬(19 ≤ op.toNat ∧ op.toNat ≤ 26)) (hsl : 8 * boWx nj ≤ sp.toNat)
    (hal : sp.toNat % 16 = 8) (hcfg : Cfg f) (hrip : f .RIP = 0x4078e8#64) (hb : b >>> 48 = 0xFFFC#64)
    (q4 : (f .GPR)[4]! = sp - 88) (q3 : (f .GPR)[3]! = a) (q5 : (f .GPR)[5]! = b)
    (q6 : (f .GPR)[6]! = a) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x407310#64 boCode -∗ □ valOk a -∗ □ valOk b -∗ boFr sp nj Gr -∗
      rtWorld -∗ joinSt nj -∗ bytesQ sp dq' pm' (qword ra) -∗ boK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Ha #Hb Fr HW HJ Hra K
  ihave ⟨%kb, #Hob⟩ := le_valOk hb $$ Hb
  xstep Hc
  have k0 : (f .GPR)[0]! = 0xffffffffffff#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  ba_upd; xstep Hc
  have m0 : (f .GPR)[0]! = b &&& ptrMask := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [k0, q5]; unfold ptrMask; bv_decide
  ba_upd
  ihave ⟨HH, Hwc⟩ := rtWorld_heap $$ HW
  ihave ⟨%dq, V, Hret⟩ := heap_view $$ HH Hob
  ihave ⟨T, Tr⟩ := objView_ty $$ V
  simp only [ptsN_eq_bytes]
  xstep Hc with T (v := kb.code)
  all_goals try (rw [m0])
  all_goals try pside
  ba_upd
  ihave V := Tr $$ T
  ihave HH := Hret $$ V
  ihave HW := Hwc $$ HH
  ba_fin

set_option maxHeartbeats 16000000 in
/-- `0x40793d`: both operands are objects; `EDX` = type of `b` decides first. -/
theorem bo_add2 {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {a b op : BitVec 64}
    (hpr' : pm'.r = true) (hop : ¬(19 ≤ op.toNat ∧ op.toNat ≤ 26)) (hsl : 8 * boWx nj ≤ sp.toNat)
    (hal : sp.toNat % 16 = 8) (hcfg : Cfg f) (hrip : f .RIP = 0x40793d#64) (hb : b >>> 48 = 0xFFFC#64)
    (q2 : (f .GPR)[2]! = 0xffffffffffff#64)
    (q4 : (f .GPR)[4]! = sp - 88) (q3 : (f .GPR)[3]! = a) (q5 : (f .GPR)[5]! = b)
    (q6 : (f .GPR)[6]! = a) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x407310#64 boCode -∗ □ valOk a -∗ □ valOk b -∗ boFr sp nj Gr -∗
      rtWorld -∗ joinSt nj -∗ bytesQ sp dq' pm' (qword ra) -∗ boK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Ha #Hb Fr HW HJ Hra K
  ihave ⟨%kb, #Hob⟩ := le_valOk hb $$ Hb
  xstep Hc
  have m2 : (f .GPR)[2]! = b &&& ptrMask := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [q2, q5]; unfold ptrMask; bv_decide
  ba_upd
  ihave ⟨HH, Hwc⟩ := rtWorld_heap $$ HW
  ihave ⟨%dq, V, Hret⟩ := heap_view $$ HH Hob
  ihave ⟨T, Tr⟩ := objView_ty $$ V
  simp only [ptsN_eq_bytes]
  xstep Hc with T (v := kb.code)
  all_goals try (rw [m2])
  all_goals try pside
  ba_upd
  ihave V := Tr $$ T
  ihave HH := Hret $$ V
  ihave HW := Hwc $$ HH
  ba_fin

set_option maxHeartbeats 16000000 in
/-- `0x4077a6`: `a` is a non-string object; check whether `b` is an object too. -/
theorem bo_adda2 {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {a b op : BitVec 64}
    (hpr' : pm'.r = true) (hop : ¬(19 ≤ op.toNat ∧ op.toNat ≤ 26)) (hsl : 8 * boWx nj ≤ sp.toNat)
    (hal : sp.toNat % 16 = 8) (hcfg : Cfg f) (hrip : f .RIP = 0x4077a6#64)
    (q2 : (f .GPR)[2]! = 0xffffffffffff#64)
    (q4 : (f .GPR)[4]! = sp - 88) (q3 : (f .GPR)[3]! = a) (q5 : (f .GPR)[5]! = b)
    (q6 : (f .GPR)[6]! = a) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x407310#64 boCode -∗ □ valOk a -∗ □ valOk b -∗ boFr sp nj Gr -∗
      rtWorld -∗ joinSt nj -∗ bytesQ sp dq' pm' (qword ra) -∗ boK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Ha #Hb Fr HW HJ Hra K
  xstep Hc
  have k1 : (f .GPR)[1]! = b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact q5
  ba_upd
  xstep Hc
  have k1' : (f .GPR)[1]! = b >>> (48#8 &&& 63#8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [k1]
  ba_upd
  xstep Hc
  ba_upd
  xstep Hc
  ba_upd
  split at hrip
  · rename_i hc
    have hb : b >>> 48 = 0xFFFC#64 := by
      rw [k1'] at hc; exact ba_tag b hc
    iapply (bo_add2 hpr' hop hsl hal hcfg hrip hb q2 q4 q3 q5 q6) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K
  ba_upd
  ba_fin

set_option maxHeartbeats 16000000 in
/-- `0x407790`: `a` is an object; strings concatenate, otherwise look at `b`. -/
theorem bo_adda {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {a b op : BitVec 64}
    (hpr' : pm'.r = true) (hop : ¬(19 ≤ op.toNat ∧ op.toNat ≤ 26)) (hsl : 8 * boWx nj ≤ sp.toNat)
    (hal : sp.toNat % 16 = 8) (hcfg : Cfg f) (hrip : f .RIP = 0x407790#64) (ha : a >>> 48 = 0xFFFC#64)
    (q4 : (f .GPR)[4]! = sp - 88) (q3 : (f .GPR)[3]! = a) (q5 : (f .GPR)[5]! = b)
    (q6 : (f .GPR)[6]! = a) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x407310#64 boCode -∗ □ valOk a -∗ □ valOk b -∗ boFr sp nj Gr -∗
      rtWorld -∗ joinSt nj -∗ bytesQ sp dq' pm' (qword ra) -∗ boK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Ha #Hb Fr HW HJ Hra K
  ihave ⟨%ka, #Hoa⟩ := le_valOk ha $$ Ha
  xstep Hc
  have k2 : (f .GPR)[2]! = 0xffffffffffff#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  ba_upd
  xstep Hc
  have k0 : (f .GPR)[0]! = a := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact q6
  have q2 : (f .GPR)[2]! = 0xffffffffffff#64 := by bs_reg k2
  ba_upd
  xstep Hc
  have m0 : (f .GPR)[0]! = a &&& ptrMask := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [k0, q2]; unfold ptrMask; bv_decide
  ba_upd
  ihave ⟨HH, Hwc⟩ := rtWorld_heap $$ HW
  ihave ⟨%dq, V, Hret⟩ := heap_view $$ HH Hoa
  ihave ⟨T, Tr⟩ := objView_ty $$ V
  simp only [ptsN_eq_bytes]
  xstep Hc with T (v := ka.code)
  all_goals try (rw [m0])
  all_goals try pside
  ba_upd
  ihave V := Tr $$ T
  ihave HH := Hret $$ V
  ihave HW := Hwc $$ HH
  xstep Hc; ba_upd; xstep Hc; ba_upd
  split at hrip
  · iapply (bo_cat hpr' hop hsl hal hcfg hrip q4 q3 q5) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K
  iapply (bo_adda2 hpr' hop hsl hal hcfg hrip q2 q4 q3 q5 q6) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K

set_option maxHeartbeats 16000000 in
/-- `0x407718`: the `+` dispatch on the operands' tags. -/
theorem bo_add {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {a b op : BitVec 64}
    (hpr' : pm'.r = true) (hop : ¬(19 ≤ op.toNat ∧ op.toNat ≤ 26)) (hsl : 8 * boWx nj ≤ sp.toNat)
    (hal : sp.toNat % 16 = 8) (hcfg : Cfg f) (hrip : f .RIP = 0x407718#64)
    (q4 : (f .GPR)[4]! = sp - 88) (q3 : (f .GPR)[3]! = a) (q5 : (f .GPR)[5]! = b)
    (q6 : (f .GPR)[6]! = a) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x407310#64 boCode -∗ □ valOk a -∗ □ valOk b -∗ boFr sp nj Gr -∗
      rtWorld -∗ joinSt nj -∗ bytesQ sp dq' pm' (qword ra) -∗ boK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Ha #Hb Fr HW HJ Hra K
  xstep Hc
  have k0 : (f .GPR)[0]! = a := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact q6
  ba_upd
  xstep Hc
  have k0' : (f .GPR)[0]! = a >>> (48#8 &&& 63#8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [k0]
  ba_upd
  xstep Hc; ba_upd; xstep Hc; ba_upd
  split at hrip
  · rename_i hc
    have ha : a >>> 48 = 0xFFFC#64 := by simp only [Functions.RAX] at hc; rw [k0'] at hc; exact ba_tag a hc
    iapply (bo_adda hpr' hop hsl hal hcfg hrip ha q4 q3 q5 q6) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K
  clear k0 k0'
  xstep Hc
  have k0 : (f .GPR)[0]! = b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact q5
  ba_upd
  xstep Hc
  have k0' : (f .GPR)[0]! = b >>> (48#8 &&& 63#8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [k0]
  ba_upd
  xstep Hc; ba_upd; xstep Hc; ba_upd
  split at hrip
  · rename_i hc
    have hb : b >>> 48 = 0xFFFC#64 := by simp only [Functions.RAX] at hc; rw [k0'] at hc; exact ba_tag b hc
    iapply (bo_addb hpr' hop hsl hal hcfg hrip hb q4 q3 q5 q6) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K
  iapply (bo_muladd (pc := 0x40773a#64) (Or.inr rfl) hpr' hop hsl hal hcfg hrip q4 q3 q5 q6) $$
    HC HΦ Hc Ha Hb Fr HW HJ Hra K

end heap
end SafeJIT.X86.Sep
