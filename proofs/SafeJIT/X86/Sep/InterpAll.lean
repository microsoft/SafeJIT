/-
The interpreter loop as a whole: every opcode's handler, and (by Löb induction) the loop at its
dispatch `0x405570`.
-/
import SafeJIT.X86.Sep.InterpArr
import SafeJIT.X86.Sep.InterpBin
import SafeJIT.X86.Sep.InterpCall
import SafeJIT.X86.Sep.InterpDupPair
import SafeJIT.X86.Sep.InterpElem
import SafeJIT.X86.Sep.InterpJif
import SafeJIT.X86.Sep.InterpJmp
import SafeJIT.X86.Sep.InterpLen
import SafeJIT.X86.Sep.InterpPropG
import SafeJIT.X86.Sep.InterpPropN
import SafeJIT.X86.Sep.InterpPropS
import SafeJIT.X86.Sep.InterpSetElem
import SafeJIT.X86.Sep.InterpUn
import SafeJIT.X86.Sep.InterpDisp

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]

variable [SafeJIT.Holds jit_has_entry_spec.Stmt] [SafeJIT.Holds jit_enter_spec.Stmt] [SafeJIT.Holds fprintf_spec.Stmt]
  [SafeJIT.Holds jit_compile_spec.Stmt] [SafeJIT.Holds rt_binop_spec.Stmt]
  [SafeJIT.Holds rt_unop_spec.Stmt] [SafeJIT.Holds rt_truthy_spec.Stmt]
  [SafeJIT.Holds rt_get_length_spec.Stmt] [SafeJIT.Holds rt_get_prop_spec.Stmt]
  [SafeJIT.Holds rt_set_prop_spec.Stmt] [SafeJIT.Holds rt_new_array_spec.Stmt]
  [SafeJIT.Holds rt_new_object_spec.Stmt] [SafeJIT.Holds rt_get_elem_spec.Stmt]
  [SafeJIT.Holds rt_set_elem_spec.Stmt] [SafeJIT.Holds gc_spec.Stmt]

/-- Every opcode's handler. -/
theorem vb_hall {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ ∀ op, ⌜op < 45⌝ -∗ vbH HG0 E Φ A p fi op := by
  iintro #HX #IH %op %hop
  rcases (by omega : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 ∨
      (8 ≤ op ∧ op ≤ 26) ∨ (27 ≤ op ∧ op ≤ 32) ∨ op = 33 ∨ (op = 34 ∨ op = 35) ∨ op = 36 ∨
      op = 37 ∨ op = 38 ∨ op = 39 ∨ op = 40 ∨ op = 41 ∨ op = 42 ∨ op = 43 ∨ op = 44) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [show op = Op.CONST from h]; iapply vb_const hfx $$ HX IH
  · rw [show op = Op.POP from h]; iapply vb_pop hfx $$ HX IH
  · rw [show op = Op.DUP from h]; iapply vb_dup hfx $$ HX IH
  · rw [show op = Op.DUP2 from h]; iapply vb_dup2 hfx $$ HX IH
  · rw [show op = Op.GET_LOCAL from h]; iapply vb_get_local hfx $$ HX IH
  · rw [show op = Op.SET_LOCAL from h]; iapply vb_set_local hfx $$ HX IH
  · rw [show op = Op.GET_GLOBAL from h]; iapply vb_get_global hfx $$ HX IH
  · rw [show op = Op.SET_GLOBAL from h]; iapply vb_set_global hfx $$ HX IH
  · iapply vb_binop hfx h $$ HX IH
  · iapply vb_unop hfx h $$ HX IH
  · rw [show op = Op.JMP from h]; iapply vb_jmp hfx $$ HX IH
  · iapply vb_jif hfx h $$ HX IH
  · rw [show op = Op.CALL from h]; iapply vb_call hfx $$ HX IH
  · rw [show op = Op.RETURN from h]; iapply vb_return hfx $$ HX IH
  · rw [show op = Op.NEW_ARRAY from h]; iapply vb_new_array hfx $$ HX IH
  · rw [show op = Op.GET_ELEM from h]; iapply vb_get_elem hfx $$ HX IH
  · rw [show op = Op.SET_ELEM from h]; iapply vb_set_elem hfx $$ HX IH
  · rw [show op = Op.GET_LENGTH from h]; iapply vb_get_length hfx $$ HX IH
  · rw [show op = Op.NEW_OBJECT from h]; iapply vb_new_object hfx $$ HX IH
  · rw [show op = Op.GET_PROP from h]; iapply vb_get_prop hfx $$ HX IH
  · rw [show op = Op.SET_PROP from h]; iapply vb_set_prop hfx $$ HX IH

/-- **The interpreter loop**, by Löb induction. -/
theorem vb_loop {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi := by
  iintro #HX
  iloeb as IH
  imodintro
  iapply vb_disp hfx $$ HX
  imodintro
  inext
  iapply vb_hall hfx $$ HX IH

end SafeJIT.X86.Sep
