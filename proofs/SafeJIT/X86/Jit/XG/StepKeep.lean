import SafeJIT.X86.Jit.XHeadKeep
import Std.Tactic.Do
open Std.Do
set_option mvcgen.warning false
set_option maxHeartbeats 1000000

/-! # The emitters before `genInsn` in a step keep the fixups (for `gen_step`, `XG/GenStep`) -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

attribute [local spec] MOV MOV32 LOAD LOAD32 STORE STORE32 LEA ALU ALUI TEST IMUL IDIV CQO NEG Jit.NOT
  SHIFT_CL SHIFTI BTC MOVSXD SETCC MOVZX8 PUSH POP Jit.RET JMP_R CALL_ABS LOAD_ABS STORE_ABS MOVQ_XR MOVQ_RX ADDSD MULSD SUBSD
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
theorem patchTo_spec (a t) :
    ⦃fun _ s => ⌜s.fix = F⌝⦄ (patchTo a t : JM Unit) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  mvcgen [patchTo] <;> fk
attribute [local spec] emit_spec fail_spec patchTo_spec
theorem branchFwd_spec (cc) :
    ⦃fun _ s => ⌜s.fix = F⌝⦄ (branchFwd cc) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  mvcgen [branchFwd] <;> fk
theorem setPcMap_spec (j v) :
    ⦃fun _ s => ⌜s.fix = F⌝⦄ (setPcMap j v) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  mvcgen [setPcMap] <;> fk
theorem patchHere_spec (a) :
    ⦃fun _ s => ⌜s.fix = F⌝⦄ (patchHere a : JM Unit) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  mvcgen [patchHere] <;> fk
attribute [local spec] branchFwd_spec setPcMap_spec patchHere_spec
theorem LI_spec (rd : Nat) (v : Int) :
    ⦃fun _ s => ⌜s.fix = F⌝⦄ (LI rd v) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by mvcgen [LI] <;> fk
theorem jumpFwd_spec : ⦃fun _ s => ⌜s.fix = F⌝⦄ jumpFwd ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  mvcgen [jumpFwd] <;> fk
attribute [local spec] LI_spec jumpFwd_spec
theorem jumpBack_spec (t) : ⦃fun _ s => ⌜s.fix = F⌝⦄ (jumpBack t) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  mvcgen [jumpBack] <;> fk
theorem deoptIf_spec (cc) : ⦃fun _ s => ⌜s.fix = F⌝⦄ (deoptIf cc) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  mvcgen [deoptIf] <;> fk
attribute [local spec] jumpBack_spec deoptIf_spec
theorem emitAbs_spec (w opc reg addr) :
    ⦃fun _ s => ⌜s.fix = F⌝⦄ (emitAbs w opc reg addr) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  mvcgen [emitAbs] <;> fk
attribute [local spec] emitAbs_spec
theorem spillN_spec (l n) : ⦃fun _ s => ⌜s.fix = F⌝⦄ (spillN l n) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  induction n generalizing l with
  | zero => mvcgen [spillN] <;> fk
  | succ n ih => mvcgen [spillN, ih] <;> fk
theorem fillN_spec (l n) : ⦃fun _ s => ⌜s.fix = F⌝⦄ (fillN l n) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  induction n generalizing l with
  | zero => mvcgen [fillN] <;> fk
  | succ n ih => mvcgen [fillN, ih] <;> fk
attribute [local spec] spillN_spec fillN_spec
theorem spillLocals_spec : ⦃fun _ s => ⌜s.fix = F⌝⦄ spillLocals ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  mvcgen [spillLocals, nlreg] <;> fk
theorem loadLocal_spec (r l) : ⦃fun _ s => ⌜s.fix = F⌝⦄ (loadLocal r l) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  mvcgen [loadLocal] <;> fk
theorem loadConst_spec (r v) : ⦃fun _ s => ⌜s.fix = F⌝⦄ (loadConst r v) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  unfold loadConst; generalize (constVal v).toInt = c; mvcgen <;> fk
theorem setPending_spec (k kind a) :
    ⦃fun _ s => ⌜s.fix = F⌝⦄ (setPending k kind a) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  mvcgen [setPending] <;> fk
attribute [local spec] spillLocals_spec loadLocal_spec loadConst_spec setPending_spec
theorem materialize_spec (k kind a) :
    ⦃fun _ s => ⌜s.fix = F⌝⦄ (materialize k kind a) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  mvcgen [materialize] <;> fk
attribute [local spec] materialize_spec
theorem flushN_spec (k n) : ⦃fun _ s => ⌜s.fix = F⌝⦄ (flushN k n) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [flushN] <;> fk
  | succ n ih => mvcgen [flushN, ih] <;> fk
theorem stubN_spec (k n) : ⦃fun _ s => ⌜s.fix = F⌝⦄ (stubN k n) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [stubN] <;> fk
  | succ n ih => mvcgen [stubN, ih] <;> fk
theorem snapN_spec (k n) : ⦃fun _ s => ⌜s.fix = F⌝⦄ (snapN k n) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [snapN] <;> fk
  | succ n ih => mvcgen [snapN, ih] <;> fk
theorem convLocal_spec (l k n) :
    ⦃fun _ s => ⌜s.fix = F⌝⦄ (convLocal l k n) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [convLocal] <;> fk
  | succ n ih => mvcgen [convLocal, ih] <;> fk
attribute [local spec] flushN_spec stubN_spec snapN_spec convLocal_spec
theorem flushBelow_spec (n) : ⦃fun _ s => ⌜s.fix = F⌝⦄ (flushBelow n) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  mvcgen [flushBelow] <;> fk
theorem virtKeep_spec (pc op d) :
    ⦃fun _ s => ⌜s.fix = F⌝⦄ (virtKeep pc op d) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  mvcgen [virtKeep] <;> fk
attribute [local spec] flushBelow_spec virtKeep_spec
theorem tagOf_spec (r) : ⦃fun _ s => ⌜s.fix = F⌝⦄ (tagOf r) ⦃⇓ _ _ s => ⌜s.fix = F⌝⦄ := by
  mvcgen [tagOf] <;> fk
attribute [local spec] tagOf_spec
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

theorem xgs_flushBelow_fix (n : Int) (i : JIn) (s : JS) : (jexec (flushBelow n) i s).2.fix = s.fix := by
  have := XFK.flushBelow_spec s.fix n i s rfl
  simp [wp] at this
  exact this

theorem xgs_virtKeep_fix (pc op : Nat) (d : Int) (i : JIn) (s : JS) :
    (jexec (virtKeep pc op d) i s).2.fix = s.fix := by
  have := XFK.virtKeep_spec s.fix pc op d i s rfl
  simp [wp] at this
  exact this

theorem xgs_snapN_fix (k n : Nat) (i : JIn) (s : JS) : (jexec (snapN k n) i s).2.fix = s.fix := by
  have := XFK.snapN_spec s.fix k n i s rfl
  simp [wp] at this
  exact this

end SafeJIT.X86.Jit
