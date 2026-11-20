/-
`gen_binop`, integer path, `ADD`/`SUB`: `spec_holds xgbi14_as_spec` (one `emit`, then the inlined
`deopt_if(O)` at `0x40e1ef`).
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopIL14
import SafeJITX86.Jit.XhGenBinopIL14As1

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xgbi14a_jx (op : Nat) (hop : op = 8 ∨ op = 9) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.genIntArith op) i s).2 = (Jit.jexec (Jit.deoptIf (some 0)) i
      { s with buf := s.buf ++ Jit.emitB 0 0 (if op = 8 then 1 else 0x29) 1 false 0 0 }).2 := by
  rcases hop with rfl | rfl <;>
  simp only [Jit.genIntArith, Sep.Op.ADD, Jit.Op.SUB, Jit.jexec_bind, Jit.ALU, Jit.ALU_ADD, Jit.ALU_SUB,
    Jit.jexec_emit, Jit.CC_O, Jit.RAX, Jit.RCX, if_pos (show 8 = 8 from rfl), if_neg (show ¬ (9 = 8) by decide),
    if_pos (show 9 = 9 from rfl), if_pos trivial] <;>
  rfl

section main
variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 8000000 in
spec_holds xgbi14_as_spec := by
  have hE := xa8_emitB_len 0 0 (if op = 8 then 1 else 0x29) 1 false 0 0
  rw [xgbi14a_jx op hop]
  have ha : (xgbiTgt op, if op = 8 then 1 else 0x29) = (0x40e1d1#64, 0x29) ∨
      (xgbiTgt op, if op = 8 then 1 else 0x29) = (0x40e361#64, 1) := by
    rcases hop with rfl | rfl <;> simp [xgbiTgt]
  unfold xgboF
  iintro #Hc #HR #HΦ ⟨Hp, Pj, Hos, HS⟩ K
  iapply xgbi14a_a ha hR hrip $$ Hc Hp
  iintro %f1 %⟨hR1, hrip1, hk1, r7, r6, r2, r1, r8, r9⟩ Hp
  iapply xgbo_ec (s := s) (l := []) (va := 0#64) (vd := 0#64) (pfx := 0) (w := 0)
    (opc := if op = 8 then 1 else 0x29) (reg := 1)
    (mem := false) (rm := 0) (disp := 0) (by simp [xgboES]) hR1 hrip1 (Or.inl rfl) hal hsl r7 r6 r2 r1 r8 r9
    rfl rfl (by decide) (by decide) (by split <;> decide) (by decide) (by decide)
    (by omega) (by omega) (by omega) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f2 %⟨hR2, hrip2, hc2⟩ HF
  iapply xgbi14a_c hR2 (by rw [hrip2]; rfl) $$ Hc HF
  iintro %f3 %⟨hR3, hrip3, r5, hc3⟩ HF
  iapply xgbi15_dc (a0 := 0x40e1ef#64) (ca := 0x40e20f#64) (c := 0) (e := 0x40dc91#64)
    (by simp [xgbiDP]) hR3 hrip3 r5 hal hsl (by simp; omega) $$ Hc HR HΦ HF
  iintro %f4 %⟨hR4, hrip4, hc4⟩ HF
  unfold xgboF
  iapply K $$ %f4 %⟨hR4, hrip4, ?_⟩ HF
  rw [hc4 12 (by decide), hc3 12 (by decide) (by decide), hc2 12 (by decide), hk1 12 (by decide)]

end main

end SafeJIT.X86.Sep
