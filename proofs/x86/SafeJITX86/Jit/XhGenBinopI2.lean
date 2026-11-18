/-
`gen_binop`, integer path, arithmetic ops: model facts about `xgbiArP`.
-/
import SafeJITX86.Jit.XhGenBinopI1
import SafeJITX86.Jit.XhGenBinopI
import SafeJITX86.Jit.XSize
import Std.Tactic.Do

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Jit
open Std.Do

/-- The predicate "the stack types are `T`". -/
def xgbi15St (T : List Nat) (s : JS) : Prop := s.stype = T

namespace xgbi15St

macro "xgbi15st" : tactic => `(tactic| all_goals (try (simp_all +zetaDelta [xgbi15St]; done)))

attribute [local spec] MOV MOV32 LOAD LOAD32 STORE STORE32 LEA ALU ALUI TEST IMUL IDIV CQO NEG Jit.NOT
  SHIFT_CL SHIFTI BTC MOVSXD SETCC MOVZX8 PUSH POP Jit.RET JMP_R CALL_M MOVQ_XR MOVQ_RX ADDSD MULSD SUBSD
  DIVSD CVTSI2SD32 UCOMISD len stackOff stypeAt localOff

theorem put8_spec (T) (b : BitVec 8) :
    ⦃fun _ s => ⌜xgbi15St T s⌝⦄ (put8 b : JM Unit) ⦃⇓ _ _ s => ⌜xgbi15St T s⌝⦄ := by
  mvcgen [put8] <;> xgbi15st
attribute [local spec] put8_spec
theorem put32_spec (T) (v : BitVec 32) :
    ⦃fun _ s => ⌜xgbi15St T s⌝⦄ (put32 v : JM Unit) ⦃⇓ _ _ s => ⌜xgbi15St T s⌝⦄ := by
  mvcgen [put32] <;> xgbi15st
attribute [local spec] put32_spec
theorem put64_spec (T) (v : BitVec 64) :
    ⦃fun _ s => ⌜xgbi15St T s⌝⦄ (put64 v : JM Unit) ⦃⇓ _ _ s => ⌜xgbi15St T s⌝⦄ := by
  mvcgen [put64] <;> xgbi15st
attribute [local spec] put64_spec
theorem emit_spec (T) (pfx w opc reg mem rm disp) :
    ⦃fun _ s => ⌜xgbi15St T s⌝⦄ (emit pfx w opc reg mem rm disp) ⦃⇓ _ _ s => ⌜xgbi15St T s⌝⦄ := by
  mvcgen [emit] <;> xgbi15st
theorem fail_spec (T) : ⦃fun _ s => ⌜xgbi15St T s⌝⦄ (fail : JM Unit) ⦃⇓ _ _ s => ⌜xgbi15St T s⌝⦄ := by
  mvcgen [fail] <;> xgbi15st
theorem patchTo_spec (T) (a t) :
    ⦃fun _ s => ⌜xgbi15St T s⌝⦄ (patchTo a t : JM Unit) ⦃⇓ _ _ s => ⌜xgbi15St T s⌝⦄ := by
  mvcgen [patchTo] <;> xgbi15st
attribute [local spec] emit_spec fail_spec patchTo_spec
theorem branchFwd_spec (T) (cc) :
    ⦃fun _ s => ⌜xgbi15St T s⌝⦄ (branchFwd cc) ⦃⇓ _ _ s => ⌜xgbi15St T s⌝⦄ := by
  mvcgen [branchFwd] <;> xgbi15st
theorem patchHere_spec (T) (a) :
    ⦃fun _ s => ⌜xgbi15St T s⌝⦄ (patchHere a : JM Unit) ⦃⇓ _ _ s => ⌜xgbi15St T s⌝⦄ := by
  mvcgen [patchHere] <;> xgbi15st
attribute [local spec] branchFwd_spec patchHere_spec
theorem deoptIf_spec (T) (cc) : ⦃fun _ s => ⌜xgbi15St T s⌝⦄ (deoptIf cc) ⦃⇓ _ _ s => ⌜xgbi15St T s⌝⦄ := by
  mvcgen [deoptIf] <;> xgbi15st
attribute [local spec] deoptIf_spec
theorem genIntArith_spec (T) (op) :
    ⦃fun _ s => ⌜xgbi15St T s⌝⦄ (genIntArith op) ⦃⇓ _ _ s => ⌜xgbi15St T s⌝⦄ := by
  mvcgen [genIntArith] <;> xgbi15st

end xgbi15St

theorem xgbi15_ia_st (op : Nat) (i : JIn) (s : JS) : (jexec (genIntArith op) i s).2.stype = s.stype := by
  have := xgbi15St.genIntArith_spec s.stype op i s rfl
  simp [wp] at this
  exact this

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep

theorem xgbi15_ia_len (op : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.genIntArith op) i s).2.buf.length ≤ s.buf.length + 256 :=
  (Jit.xg_genIntArith op).le i s

theorem xgbi15_jar {op d : Nat} {i : Jit.JIn} {s : Jit.JS} (hd : 2 ≤ d) :
    (Jit.jexec (xgbiArP op (d : Int)) i s).2 =
      { (Jit.jexec (Jit.genIntArith op) i s).2 with
        buf := (Jit.jexec (Jit.genIntArith op) i s).2.buf ++ Jit.boxIntB Jit.RAX ++
          xgboStB i.fc.nlocals (d - 2),
        stype := (Jit.jexec (Jit.genIntArith op) i s).2.stype.set (d - 2) 1,
        ssrc := (Jit.jexec (Jit.genIntArith op) i s).2.ssrc.set (d - 2) (-1) } := by
  have e1 : ((i.fc.nlocals : Int) + ((d : Int) - 2)) * 8 = (((i.fc.nlocals + (d - 2)) * 8 : Nat) : Int) := by
    push_cast; omega
  have e3 : ((d : Int) - 2).toNat = d - 2 := by omega
  have hm : ∀ (g : Jit.JS → Jit.JS) (i : Jit.JIn) (s : Jit.JS), Jit.jexec (modify g : Jit.JM PUnit) i s = ((), g s) :=
    fun _ _ _ => rfl
  simp only [xgbiArP, Jit.jexec_bind, Jit.jexec_boxInt, Jit.stackOff, Jit.jexec_emit,
    Jit.jexec_read, Jit.jexec_pure, e1, e3, xgboStB, List.append_assoc, Jit.storeStack, Jit.STORE, hm]
  rfl

end SafeJIT.X86.Sep
