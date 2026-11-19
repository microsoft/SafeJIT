/-
`gen_binop`, integer path: model facts about the guarded operand loads `xgbiLd`.
-/
import SafeJITX86.Jit.XhGenBinopI
import SafeJITX86.Jit.XSize
import Std.Tactic.Do

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Jit
open Std.Do
set_option mvcgen.warning false

/-- The facts `guardInt` preserves. -/
def xgbi15Q (s0 s : JS) : Prop :=
  s.stype.length = s0.stype.length ∧ s.pcMap = s0.pcMap ∧ s.fix = s0.fix

namespace xgbi15Q

macro "xgbi15q" : tactic => `(tactic| all_goals (try (simp_all +zetaDelta [xgbi15Q]; done)))

attribute [local spec] MOV MOV32 LOAD LOAD32 STORE STORE32 LEA ALU ALUI TEST IMUL IDIV CQO NEG Jit.NOT
  SHIFT_CL SHIFTI BTC MOVSXD SETCC MOVZX8 PUSH POP Jit.RET JMP_R CALL_M MOVQ_XR MOVQ_RX ADDSD MULSD SUBSD
  DIVSD CVTSI2SD32 UCOMISD len stackOff stypeAt localOff tagOf refine

variable (s0 : JS)

theorem put8_spec (b : BitVec 8) :
    ⦃fun _ s => ⌜xgbi15Q s0 s⌝⦄ (put8 b : JM Unit) ⦃⇓ _ _ s => ⌜xgbi15Q s0 s⌝⦄ := by
  mvcgen [put8] <;> xgbi15q
attribute [local spec] put8_spec
theorem put32_spec (v : BitVec 32) :
    ⦃fun _ s => ⌜xgbi15Q s0 s⌝⦄ (put32 v : JM Unit) ⦃⇓ _ _ s => ⌜xgbi15Q s0 s⌝⦄ := by
  mvcgen [put32] <;> xgbi15q
attribute [local spec] put32_spec
theorem put64_spec (v : BitVec 64) :
    ⦃fun _ s => ⌜xgbi15Q s0 s⌝⦄ (put64 v : JM Unit) ⦃⇓ _ _ s => ⌜xgbi15Q s0 s⌝⦄ := by
  mvcgen [put64] <;> xgbi15q
attribute [local spec] put64_spec
theorem emit_spec (pfx w opc reg mem rm disp) :
    ⦃fun _ s => ⌜xgbi15Q s0 s⌝⦄ (emit pfx w opc reg mem rm disp) ⦃⇓ _ _ s => ⌜xgbi15Q s0 s⌝⦄ := by
  mvcgen [emit] <;> xgbi15q
theorem fail_spec : ⦃fun _ s => ⌜xgbi15Q s0 s⌝⦄ (fail : JM Unit) ⦃⇓ _ _ s => ⌜xgbi15Q s0 s⌝⦄ := by
  mvcgen [fail] <;> xgbi15q
attribute [local spec] emit_spec fail_spec
theorem branchFwd_spec (cc) :
    ⦃fun _ s => ⌜xgbi15Q s0 s⌝⦄ (branchFwd cc) ⦃⇓ _ _ s => ⌜xgbi15Q s0 s⌝⦄ := by
  mvcgen [branchFwd] <;> xgbi15q
attribute [local spec] branchFwd_spec
theorem deoptIf_spec (cc) : ⦃fun _ s => ⌜xgbi15Q s0 s⌝⦄ (deoptIf cc) ⦃⇓ _ _ s => ⌜xgbi15Q s0 s⌝⦄ := by
  mvcgen [deoptIf] <;> xgbi15q
attribute [local spec] deoptIf_spec
theorem guardInt_spec (r k) :
    ⦃fun _ s => ⌜xgbi15Q s0 s⌝⦄ (guardInt r k) ⦃⇓ _ _ s => ⌜xgbi15Q s0 s⌝⦄ := by
  mvcgen [guardInt] <;> xgbi15q

end xgbi15Q

theorem xgbi15_gi_q (r : Nat) (k : Int) (i : JIn) (s : JS) :
    (jexec (guardInt r k) i s).2.stype.length = s.stype.length ∧
    (jexec (guardInt r k) i s).2.pcMap = s.pcMap ∧ (jexec (guardInt r k) i s).2.fix = s.fix := by
  have := xgbi15Q.guardInt_spec s r k i s ⟨rfl, rfl, rfl⟩
  simp [wp] at this
  exact this

theorem xgbi15_gi_len (r : Nat) (k : Int) (i : JIn) (s : JS) :
    (jexec (guardInt r k) i s).2.buf.length ≤ s.buf.length + 64 :=
  (xg_guardInt r k).le i s

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep

theorem xgbi15_jld {d : Nat} {i : Jit.JIn} {s : Jit.JS} (hd : 2 ≤ d) :
    (Jit.jexec (xgbiLd (d : Int)) i s).2 =
      (Jit.jexec (Jit.guardInt 1 ((d - 1 : Nat) : Int)) i
        (Jit.jexec (Jit.guardInt 0 ((d - 2 : Nat) : Int)) i
          { s with buf := s.buf ++ Jit.emitB 0 1 0x8b 0 true 3 (((i.fc.nlocals + (d - 2)) * 8 : Nat) : Int) ++
              Jit.emitB 0 1 0x8b 1 true 3 (((i.fc.nlocals + (d - 1)) * 8 : Nat) : Int) }).2).2 := by
  have e1 : ((i.fc.nlocals : Int) + ((d : Int) - 2)) * 8 = (((i.fc.nlocals + (d - 2)) * 8 : Nat) : Int) := by
    push_cast; omega
  have e2 : ((i.fc.nlocals : Int) + ((d : Int) - 1)) * 8 = (((i.fc.nlocals + (d - 1)) * 8 : Nat) : Int) := by
    push_cast; omega
  have e3 : ((d : Int) - 2) = ((d - 2 : Nat) : Int) := by omega
  have e4 : ((d : Int) - 1) = ((d - 1 : Nat) : Int) := by omega
  simp only [xgbiLd, Jit.jexec_bind, Jit.loadStack, Jit.stackOff, Jit.LOAD, Jit.jexec_emit, Jit.jexec_read,
    Jit.jexec_pure, e1, e2, List.append_assoc]
  rw [e3, e4]; rfl

end SafeJIT.X86.Sep
