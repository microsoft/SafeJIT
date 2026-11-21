import SafeJITX86.Jit.XHeadKeep
import Std.Tactic.Do
open Std.Do
set_option mvcgen.warning false
set_option maxHeartbeats 1000000

/-! # `checkFacts` keeps the fixups (for `gen_step`, `XG/GenStep`) -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

attribute [local spec] MOV MOV32 LOAD LOAD32 STORE STORE32 LEA ALU ALUI TEST IMUL IDIV CQO NEG Jit.NOT
  SHIFT_CL SHIFTI BTC MOVSXD SETCC MOVZX8 PUSH POP Jit.RET JMP_R CALL_M MOVQ_XR MOVQ_RX ADDSD MULSD SUBSD
  DIVSD CVTSI2SD32 UCOMISD len stackOff stypeAt localOff

namespace XFK
variable (F : List (Nat × Nat))

macro "fk" : tactic => `(tactic| all_goals (try simp_all +zetaDelta))

theorem put8_spec (b : BitVec 8) :
    ⦃fun _ s => ⌜s.fix = F⌝⦄ (put8 b) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by mvcgen [put8] <;> fk
attribute [local spec] put8_spec
theorem put32_spec (v : BitVec 32) :
    ⦃fun _ s => ⌜s.fix = F⌝⦄ (put32 v) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by mvcgen [put32] <;> fk
theorem put64_spec (v : BitVec 64) :
    ⦃fun _ s => ⌜s.fix = F⌝⦄ (put64 v) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by mvcgen [put64] <;> fk
attribute [local spec] put32_spec put64_spec
theorem emit_spec (pfx w opc reg mem rm disp) :
    ⦃fun _ s => ⌜s.fix = F⌝⦄ (emit pfx w opc reg mem rm disp) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  mvcgen [emit] <;> fk
theorem fail_spec : ⦃fun _ s => ⌜s.fix = F⌝⦄ (fail : JM Unit) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  mvcgen [fail] <;> fk
attribute [local spec] emit_spec fail_spec
theorem branchFwd_spec (cc) :
    ⦃fun _ s => ⌜s.fix = F⌝⦄ (branchFwd cc) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  mvcgen [branchFwd] <;> fk
attribute [local spec] branchFwd_spec
theorem deoptIf_spec (cc) : ⦃fun _ s => ⌜s.fix = F⌝⦄ (deoptIf cc) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  mvcgen [deoptIf] <;> fk
theorem tagOf_spec (r) : ⦃fun _ s => ⌜s.fix = F⌝⦄ (tagOf r) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  mvcgen [tagOf] <;> fk
attribute [local spec] deoptIf_spec tagOf_spec
theorem checkOne_spec (l t) : ⦃fun _ s => ⌜s.fix = F⌝⦄ (checkOne l t) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  mvcgen [checkOne] <;> fk
attribute [local spec] checkOne_spec
theorem checkN_spec (f n l) : ⦃fun _ s => ⌜s.fix = F⌝⦄ (checkN f l n) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  induction n generalizing l with
  | zero => mvcgen [checkN] <;> fk
  | succ n ih => mvcgen [checkN, ih] <;> fk
attribute [local spec] checkN_spec
theorem checkFacts_spec (f) : ⦃fun _ s => ⌜s.fix = F⌝⦄ (checkFacts f) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  mvcgen [checkFacts] <;> fk

end XFK

theorem xgs_checkFacts_fix (f : BitVec 64) (i : JIn) (s : JS) : (jexec (checkFacts f) i s).2.fix = s.fix := by
  have := XFK.checkFacts_spec s.fix f i s rfl
  simp [wp] at this
  exact this

end SafeJIT.X86.Jit
