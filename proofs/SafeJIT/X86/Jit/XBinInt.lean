import SafeJIT.X86.Jit.XBinDbl

/-! # x86 JIT: the int-feedback binary operators

`genBinop` with int feedback: `genIntArith` (overflow / zero-divisor / inexact-result guards),
int compares into a bool, and the fused compare-and-branch. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xap_fwd2 {c : Nat} {m1 m2 : JM Unit} {k : JM Unit} (h1 : XAp m1) (h2 : XAp m2) (hk : XAp k) :
    XAp (branchFwd (some c) >>= fun a => m1 >>= fun _ => m2 >>= fun _ => patchHere a >>= fun _ => k) := by
  have e : (branchFwd (some c) >>= fun a => m1 >>= fun _ => m2 >>= fun _ => patchHere a >>= fun _ => k) =
      xbFwd c (m1 >>= fun _ => m2) >>= fun _ => k := by simp only [xbFwd, bind_assoc]
  rw [e]; exact XAp.bind (xap_xbFwd c (XAp.bind h1 fun _ => h2)) fun _ => hk

theorem xap_fwd3 {c : Nat} {m1 m2 m3 : JM Unit} {k : JM Unit} (h1 : XAp m1) (h2 : XAp m2) (h3 : XAp m3)
    (hk : XAp k) :
    XAp (branchFwd (some c) >>= fun a => m1 >>= fun _ => m2 >>= fun _ => m3 >>= fun _ => patchHere a >>= fun _ => k) := by
  have e : (branchFwd (some c) >>= fun a => m1 >>= fun _ => m2 >>= fun _ => m3 >>= fun _ => patchHere a >>= fun _ => k) =
      xbFwd c (m1 >>= fun _ => m2 >>= fun _ => m3) >>= fun _ => k := by simp only [xbFwd, bind_assoc]
  rw [e]; exact XAp.bind (xap_xbFwd c (XAp.bind h1 fun _ => XAp.bind h2 fun _ => h3)) fun _ => hk

/-- `xap`, also through `xbFwd` and `xbIte`. -/
macro "xapx" : tactic => `(tactic| repeat (with_reducible first
  | apply xap_xbFwd | apply xap_xbIte | apply xap_fwd3 | apply xap_fwd2
  | exact xap_emit _ _ _ _ _ _ _ | exact xap_put8 _ | exact xap_put32 _ | exact xap_deoptIf _
  | exact xap_refine _ _ | exact xap_storeStack _ _ _ | exact xap_loadStack _ _ | exact xap_stypeAt _
  | apply xap_MOV | apply xap_MOV32 | apply xap_ALU | apply xap_TEST | apply xap_IMUL
  | apply xap_IDIV | apply xap_NEG | apply xap_NOT | apply xap_SHIFT_CL | apply xap_MOVSXD
  | apply xap_SETCC | apply xap_MOVZX8 | apply xap_MOVQ_XR | apply xap_MOVQ_RX
  | apply xap_ADDSD | apply xap_MULSD | apply xap_SUBSD | apply xap_DIVSD
  | apply xap_CVTSI2SD32 | apply xap_UCOMISD | apply xap_ALUI | apply xap_SHIFTI
  | apply xap_BTC | exact xap_CQO | apply xap_LI | apply xap_tagOf
  | exact XAp.pure _ | apply XAp.bind | apply XAp.ite | apply XAp.map | intro _))

theorem xb_sx_ne_min {v : BitVec 64} (h : xbSx v) : v ≠ BitVec.intMin 64 := by
  intro e; rw [e] at h; revert h; unfold xbSx; decide

section
variable [G : EngineGS]

set_option maxHeartbeats 8000000 in
theorem xtr_inog {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} {m : JM Unit}
    (hm : m = TEST 0 RAX RAX ∨ m = TEST 0 RDX RDX ∨ m = TEST 1 RAX RAX ∨ m = TEST 1 RDX RDX ∨ m = TEST 1 T0 T0 ∨ m = TEST 1 RCX RCX ∨ m = ALU ALU_CMP 1 T0 RAX ∨ m = ALU ALU_CMP 1 RAX RCX)
    (hA : XFr [] A) : XTr ε I q s m R A A := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    xjplain
    obtain ⟨hr', F⟩ := xb_fin (rs := []) hr hcfg hgpr (by xjfr <;> rfl) (by decide)
    iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf⟩ HR

set_option maxHeartbeats 8000000 in
theorem xtr_irax {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} {m : JM Unit}
    (hm : m = ALU ALU_ADD 0 RAX RCX ∨ m = ALU ALU_SUB 0 RAX RCX ∨ m = ALU ALU_AND 0 RAX RCX ∨ m = ALU ALU_OR 0 RAX RCX ∨ m = ALU ALU_XOR 0 RAX RCX ∨ m = SHIFT_CL SH_SHL 0 RAX ∨ m = SHIFT_CL SH_SAR 0 RAX ∨ m = SHIFT_CL SH_SHR 0 RAX ∨ m = MOV RAX RDX)
    (hA : XFr [RAX] A) : XTr ε I q s m R A A := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    xjplain
    obtain ⟨hr', F⟩ := xb_fin (rs := [RAX]) hr hcfg hgpr (by xjfr <;> rfl) (by decide)
    iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf⟩ HR

set_option maxHeartbeats 8000000 in
theorem xtr_irdx {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} {m : JM Unit}
    (hm : m = MOV RDX RAX ∨ m = IMUL 0 RDX RCX)
    (hA : XFr [RDX] A) : XTr ε I q s m R A A := by
  rcases hm with rfl | rfl
  all_goals
    xjplain
    obtain ⟨hr', F⟩ := xb_fin (rs := [RDX]) hr hcfg hgpr (by xjfr <;> rfl) (by decide)
    iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf⟩ HR

set_option maxHeartbeats 8000000 in
theorem xtr_it0 {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} {m : JM Unit}
    (hm : m = MOV T0 RAX ∨ m = ALU ALU_OR 0 T0 RCX ∨ m = MOVSXD T0 RAX)
    (hA : XFr [T0] A) : XTr ε I q s m R A A := by
  rcases hm with rfl | rfl | rfl
  all_goals
    xjplain
    obtain ⟨hr', F⟩ := xb_fin (rs := [T0]) hr hcfg hgpr (by xjfr <;> rfl) (by decide)
    iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf⟩ HR

theorem xtr_testRcx {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} (hA : XFr [] A) :
    XTr ε I q s (TEST 1 RCX RCX) R A (fun g => A g ∧ ((g .GPR)[RCX]! = 0 → g .ZF = 1#1)) := by
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := []) hr hcfg hgpr (by xjfr <;> rfl) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_⟩ HR
  simp only [hzf, hgpr]; xjget
  rw [show ∀ b : Bool, (BitVec.ofBool b = 1#1 ↔ b = true) from by decide]
  simp

theorem xtr_cqo {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} (hA : XFr [RDX] A) :
    XTr ε I q s CQO R A (fun g => A g ∧ (g .GPR)[RDX]! = ((g .GPR)[RAX]!.extractLsb' 63 1).signExtend 64) := by
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := [RDX]) hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_⟩ HR
  simp only [hgpr]; xjget

theorem xtr_idiv {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} (hA : XFr [RAX, RDX] A) :
    XTr ε I q s (IDIV 1 RCX) R (fun g => A g ∧ (g .GPR)[RDX]! = ((g .GPR)[RAX]!.extractLsb' 63 1).signExtend 64 ∧
      (g .GPR)[RCX]! ≠ 0 ∧ ¬((g .GPR)[RAX]! = BitVec.intMin 64 ∧ (g .GPR)[RCX]! = -1)) A := by
  xjplain
  case hd => exact hAf.2.1
  case hc => exact hAf.2.2.1
  case ho => exact hAf.2.2.2
  obtain ⟨hr', F⟩ := xb_fin (rs := [RAX, RDX]) hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf.1⟩ HR

theorem xtr_deoptE {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} (hA : XFr [] A) :
    XTr ε I q s (deoptIf (some CC_E)) R (fun g => A g ∧ ((g .GPR)[RCX]! = 0 → g .ZF = 1#1))
      (fun g => A g ∧ (g .GPR)[RCX]! ≠ 0) := by
  refine XTr.conseq (xtr_deoptIf (by decide) ?_) (fun _ h => h) ?_
  · exact fun f g hg hz hs hp hc ho hm ⟨h1, h2⟩ =>
      ⟨hA.stab f g hg hz hs hp hc ho hm h1, by rw [hz, hg]; exact h2⟩
  rintro g ⟨⟨h1, h2⟩, hn⟩
  rw [show (128#8 ||| BitVec.ofNat 8 CC_E).extractLsb' 0 4 = 4#4 by decide, ccHolds_e] at hn
  exact ⟨h1, fun h0 => hn (h2 h0)⟩

theorem xtr_of_meq {ε : XJEnv} {q : Nat} {s : JS} {α} {m m' : JM α} {R : IP} {I P Q : Regs → Prop}
    (h : m = m') (t : XTr ε I q s m' R P Q) : XTr ε I q s m R P Q := h ▸ t

/-- The int fast path of a binary arithmetic operation is safe (it deopts on overflow, zero
divisors and inexact results). -/
theorem xtr_genIntArith {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I : Regs → Prop} {op : Nat} :
    XTr ε I q s (genIntArith op) R (fun g => xbSx (g .GPR)[RAX]! ∧ xbSx (g .GPR)[RCX]!) (fun _ => True) := by
  have T : ∀ {rs}, XFr rs (fun _ => True) := fun _ _ _ h => h
  unfold genIntArith
  split
  · exact XTr.bind (by xap) (fun _ => by xap) (xtr_irax (by simp) T |>.conseq (fun _ _ => trivial) (fun _ h => h)) (xtr_deoptT (by decide))
  split
  · exact XTr.bind (by xap) (fun _ => by xap) (xtr_irax (by simp) T |>.conseq (fun _ _ => trivial) (fun _ h => h)) (xtr_deoptT (by decide))
  split
  · refine xtr_of_meq (m' := MOV RDX RAX >>= fun _ => IMUL 0 RDX RCX >>= fun _ => deoptIf (some CC_O) >>= fun _ =>
      TEST 0 RDX RDX >>= fun _ => xbFwd CC_NE (MOV T0 RAX >>= fun _ => ALU ALU_OR 0 T0 RCX >>= fun _ =>
        deoptIf (some CC_S)) >>= fun _ => MOV RAX RDX) (by simp only [xbFwd, bind_assoc]) ?_
    refine XTr.conseq (P' := fun _ => True) ?_ (fun _ _ => trivial) (fun _ h => h)
    refine XTr.bind (by xap) (fun _ => by xapx) (xtr_irdx (by simp) T) ?_
    refine XTr.bind (by xap) (fun _ => by xapx) (xtr_irdx (by simp) T) ?_
    refine XTr.bind (by xap) (fun _ => by xapx) (xtr_deoptT (by decide)) ?_
    refine XTr.bind (by xap) (fun _ => by xapx) (xtr_inog (by simp) T) ?_
    refine XTr.bind (by xapx) (fun _ => by xap) ?_ (xtr_irax (by simp) T)
    refine xtr_fwd (P' := fun _ => True) (by decide) (by xap) (fun _ _ _ _ _ _ _ _ _ h => h) ?_
      (fun _ h _ => h) (fun _ h _ => h)
    refine XTr.bind (by xap) (fun _ => by xap) (xtr_it0 (by simp) T) ?_
    exact XTr.bind (by xap) (fun _ => by xap) (xtr_it0 (by simp) T) (xtr_deoptT (by decide))
  split
  · refine xtr_of_meq (m' := TEST 1 RCX RCX >>= fun _ => deoptIf (some CC_E) >>= fun _ => TEST 1 RAX RAX >>= fun _ =>
      xbFwd CC_NE (TEST 1 RCX RCX >>= fun _ => deoptIf (some CC_S)) >>= fun _ => CQO >>= fun _ =>
      IDIV 1 RCX >>= fun _ => TEST 1 RDX RDX >>= fun _ => deoptIf (some CC_NE) >>= fun _ =>
      MOVSXD T0 RAX >>= fun _ => ALU ALU_CMP 1 T0 RAX >>= fun _ => deoptIf (some CC_NE))
      (by simp only [xbFwd, bind_assoc]) ?_
    have A2 : XFr [RDX, T0] (fun g => xbSx (g .GPR)[RAX]! ∧ (g .GPR)[RCX]! ≠ 0) := by
      intro f g hfg ⟨h1, h2⟩
      rw [hfg RAX (by decide) (by decide), hfg RCX (by decide) (by decide)]; exact ⟨h1, h2⟩
    refine XTr.bind (by xap) (fun _ => by xapx) ((xtr_testRcx (A := fun g => xbSx (g .GPR)[RAX]!) ?_).conseq (fun _ h => h.1) (fun _ h => h)) ?_
    · intro f g hfg h; rw [hfg RAX (by decide) (by decide)]; exact h
    refine XTr.bind (by xap) (fun _ => by xapx) (xtr_deoptE ?_) ?_
    · intro f g hfg h; rw [hfg RAX (by decide) (by decide)]; exact h
    refine XTr.bind (by xap) (fun _ => by xapx) (xtr_inog (by simp) (A2.mono (by simp))) ?_
    refine XTr.bind (by xapx) (fun _ => by xap) (xtr_fwd (P' := _) (by decide) (by xap) (A2.mono (rs := []) (by simp)).stab
      (XTr.bind (by xap) (fun _ => by xap) (xtr_inog (by simp) (A2.mono (by simp)))
        (xtr_deoptIf (P := fun g => xbSx (g .GPR)[RAX]! ∧ (g .GPR)[RCX]! ≠ 0) (by decide) (A2.mono (rs := []) (by simp)).stab
          |>.conseq (fun _ h => h) (fun _ h => h.1)))
      (fun _ h _ => h) (fun _ h _ => h)) ?_
    refine XTr.bind (by xap) (fun _ => by xap) (xtr_cqo (A2.mono (by simp))) ?_
    refine XTr.bind (by xap) (fun _ => by xap) (XTr.conseq (xtr_idiv (A := fun _ => True) (fun _ _ _ h => h)) ?_ (fun _ h => h)) ?_
    · rintro g ⟨⟨h1, h2⟩, h3⟩; exact ⟨trivial, h3, h2, fun h => xb_sx_ne_min h1 h.1⟩
    refine XTr.bind (by xap) (fun _ => by xap) (xtr_inog (by simp) T) ?_
    refine XTr.bind (by xap) (fun _ => by xap) (xtr_deoptT (by decide)) ?_
    refine XTr.bind (by xap) (fun _ => by xap) (xtr_it0 (by simp) T) ?_
    exact XTr.bind (by xap) (fun _ => by xap) (xtr_inog (by simp) T) (xtr_deoptT (by decide))
  split
  · refine xtr_of_meq (m' := TEST 1 RCX RCX >>= fun _ => deoptIf (some CC_E) >>= fun _ => MOV T0 RAX >>= fun _ =>
      CQO >>= fun _ => IDIV 1 RCX >>= fun _ => TEST 1 RDX RDX >>= fun _ =>
      xbFwd CC_NE (TEST 1 T0 T0 >>= fun _ => deoptIf (some CC_S)) >>= fun _ => MOV RAX RDX)
      (by simp only [xbFwd, bind_assoc]) ?_
    have A2 : XFr [RDX, T0] (fun g => xbSx (g .GPR)[RAX]! ∧ (g .GPR)[RCX]! ≠ 0) := by
      intro f g hfg ⟨h1, h2⟩
      rw [hfg RAX (by decide) (by decide), hfg RCX (by decide) (by decide)]; exact ⟨h1, h2⟩
    refine XTr.bind (by xap) (fun _ => by xapx) ((xtr_testRcx (A := fun g => xbSx (g .GPR)[RAX]!) ?_).conseq (fun _ h => h.1) (fun _ h => h)) ?_
    · intro f g hfg h; rw [hfg RAX (by decide) (by decide)]; exact h
    refine XTr.bind (by xap) (fun _ => by xapx) (xtr_deoptE ?_) ?_
    · intro f g hfg h; rw [hfg RAX (by decide) (by decide)]; exact h
    refine XTr.bind (by xap) (fun _ => by xapx) (xtr_it0 (by simp) (A2.mono (by simp))) ?_
    refine XTr.bind (by xap) (fun _ => by xapx) (xtr_cqo (A2.mono (by simp))) ?_
    refine XTr.bind (by xap) (fun _ => by xapx) (XTr.conseq (xtr_idiv (A := fun _ => True) (fun _ _ _ h => h)) ?_ (fun _ h => h)) ?_
    · rintro g ⟨⟨h1, h2⟩, h3⟩; exact ⟨trivial, h3, h2, fun h => xb_sx_ne_min h1 h.1⟩
    refine XTr.bind (by xap) (fun _ => by xapx) (xtr_inog (by simp) T) ?_
    refine XTr.bind (by xapx) (fun _ => by xap) ?_ (xtr_irax (by simp) T)
    refine xtr_fwd (P' := fun _ => True) (by decide) (by xap) (fun _ _ _ _ _ _ _ _ _ h => h) ?_
      (fun _ h _ => h) (fun _ h _ => h)
    exact XTr.bind (by xap) (fun _ => by xap) (xtr_inog (by simp) T) (xtr_deoptT (by decide))
  all_goals refine XTr.conseq (P' := fun _ => True) ?_ (fun _ _ => trivial) (fun _ h => h)
  split
  · exact xtr_irax (by simp) T
  split
  · exact xtr_irax (by simp) T
  split
  · exact xtr_irax (by simp) T
  split
  · exact xtr_irax (by simp) T
  split
  · exact xtr_irax (by simp) T
  split
  · refine XTr.bind (by xap) (fun _ => by xap) (xtr_irax (by simp) T) ?_
    exact XTr.bind (by xap) (fun _ => by xap) (xtr_inog (by simp) T) (xtr_deoptT (by decide))
  · exact XTr.nocode (by simp)

/-- The int-feedback loads of a binop: both operands, unboxed and guarded. -/
def xbBinIntLd (ka kb : Int) : JM Unit := do
  loadStack RAX ka
  loadStack RCX kb
  guardInt RAX ka
  guardInt RCX kb

/-- The int-feedback operation of a non-fused binop. -/
def xbBinIntOp (op : Nat) : JM Unit :=
  if isCompare op then ALU ALU_CMP 1 RAX RCX >>= fun _ => setBool (compareCc op)
  else genIntArith op >>= fun _ => boxInt RAX

theorem jexec_genBinop_int {pc op : Nat} {d : Int} {i : JIn} {s : JS} (hst : strategy i pc = S_INT) :
    (jexec (genBinop pc op d none) i s).2 = (jexec ((xbBinIntLd (d - 2) (d - 1) >>= fun _ => xbBinIntOp op)
      >>= fun _ => storeStack RAX (d - 2) (if isCompare op then AT_BOOL else AT_INT)) i s).2 := by
  simp only [genBinop, genBinopInt, jexec_bind, jexec_read, hst, if_true, xbBinIntLd, xbBinIntOp, bind_assoc]
  by_cases h : isCompare op = true
  · simp only [h, if_true]; simp [jexec_bind]
  · simp only [h, if_false, Bool.false_eq_true]; simp [jexec_bind]

theorem xap_xbBinIntLd (ka kb : Int) : XAp (xbBinIntLd ka kb) := by
  unfold xbBinIntLd
  exact XAp.bind (xap_loadStack _ _) fun _ => XAp.bind (xap_loadStack _ _) fun _ =>
    XAp.bind (xap_guardInt _ _) fun _ => xap_guardInt _ _

theorem xap_genIntArith (op : Nat) : XAp (genIntArith op) := by
  unfold genIntArith; xapx

theorem xap_xbBinIntOp (op : Nat) : XAp (xbBinIntOp op) := by
  unfold xbBinIntOp setBool boxBool boxInt
  split
  · xap
  · exact XAp.bind (xap_genIntArith op) fun _ => by xap

theorem xtk_xbBinIntOp (op : Nat) : XTk (xbBinIntOp op) := by
  unfold xbBinIntOp genIntArith setBool boxBool boxInt; xtk

theorem xb_compareCc (op : Nat) : compareCc op = CC_E ∨ compareCc op = CC_NE ∨ compareCc op = CC_L ∨
    compareCc op = CC_GE ∨ compareCc op = CC_LE ∨ compareCc op = CC_G := by
  unfold compareCc; repeat' split
  all_goals decide

theorem xtr_xbBinIntOp {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I : Regs → Prop} {op : Nat} :
    XTr ε I q s (xbBinIntOp op) R (fun g => xbSx (g .GPR)[RAX]! ∧ xbSx (g .GPR)[RCX]!)
      (fun g => (isCompare op → xbBool (g .GPR)[RAX]!) ∧ (isCompare op = false → IsNum (g .GPR)[RAX]!)) := by
  have F : XFr [RAX, T0] (fun _ => True) := fun _ _ _ h => h
  unfold xbBinIntOp
  split
  · rename_i h
    refine XTr.bind (xap_ALU _ _ _ _) (fun _ => by unfold setBool boxBool; xap)
      ((xtr_inog (A := fun _ => True) (by simp) (fun _ _ _ h => h)).conseq (fun _ _ => trivial) (fun _ h => h)) ?_
    exact XTr.conseq (xtr_setBool (xb_compareCc op) F) (fun _ h => h)
      (fun _ hg => ⟨fun _ => hg.2, fun hn => by rw [hn] at h; cases h⟩)
  · rename_i h
    refine XTr.bind (xap_genIntArith op) (fun _ => by unfold boxInt; xap) xtr_genIntArith ?_
    exact XTr.conseq (xtr_boxInt F) (fun _ h => h) (fun g hg => ⟨fun hn => absurd hn h, fun _ => hg.2⟩)


theorem xwp_jumpToPcIfL_head {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I : Regs → Prop} {c t : Nat} {E : CoPset}
    {Φ : Byte → IP} {f : Regs} (hc16 : c < 16)
    (hc : XCF ε.i q s (jexec (jumpToPcIf (some c) t) ε.i s).2) (hs : XStB s)
    (hfit : x86JitFits ε.B (compile ε.i).buf.length) (hlen : (compile ε.i).buf.length < 2 ^ 31)
    (hlab : xjLab ε.i t < 2 ^ 31) (hr : XRk ε I f) (hrip : f .RIP = jpc ε.B s.buf.length) (hjh : xjHead ε.i s t) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ R -∗
      (▷ (∀ g, ⌜XRk ε I g ∧ g .RIP = jpc ε.B (xjDest ε.i s t) ∧
            (¬ xjHead ε.i s t → 0 ≤ (xjLoopEnd ε.i).pcMap.getD t (-1))⌝ -∗ R -∗
          WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) ∧
       (∀ g, ⌜XRk ε I g ∧ g .RIP = jpc ε.B (jexec (jumpToPcIf (some c) t) ε.i s).2.buf.length⌝ -∗ R -∗
          WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }})) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hcfg := hr.1.1
  rw [xb_jexec_jumpToPcIf_head _ _ _ _ hjh] at hc ⊢
  have hj := XCF.seg (bs := [0x0f, 128#8 ||| BitVec.ofNat 8 c] ++ le32 (relTo (s.buf.length + 2)
    (s.head.getD t (-1)).toNat)) hc rfl rfl rfl hs (by simp)
  have hlt := (hc.2 (s.buf.length + 5) (by omega) (by simp [le32])).1
  have hd : xjDest ε.i s t = (s.head.getD t (-1)).toNat := if_pos hjh
  have hhb := hs.2.2 t
  have hh0 := hjh.1
  have hh : (s.head.getD t (-1)).toNat < 2 ^ 31 := by omega
  iintro #Hc HR HK
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨
    c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [BitVec.reduceOr] at hj
    xjstep Hc hj
    have hr' := xb_regs_same hr hcfg hgpr
    split at hrip
    · icases HK with ⟨HJ, -⟩
      iapply HJ $$ %f %⟨hr', by
        rw [hrip, hd, show s.buf.length + 6 = s.buf.length + 2 + 4 by omega, xb_jpc_rel _ (by omega) hh],
        fun h => absurd hjh h⟩ HR
    · icases HK with ⟨-, HK⟩
      iapply HK $$ %f %⟨hr', by simp [hrip, le32]⟩ HR

theorem xwp_jumpToPcIfL_fix {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I : Regs → Prop} {c t : Nat} {E : CoPset}
    {Φ : Byte → IP} {f : Regs} (hc16 : c < 16)
    (hc : XCF ε.i q s (jexec (jumpToPcIf (some c) t) ε.i s).2) (hs : XStB s)
    (hfit : x86JitFits ε.B (compile ε.i).buf.length) (hlen : (compile ε.i).buf.length < 2 ^ 31)
    (hlab : xjLab ε.i t < 2 ^ 31) (hr : XRk ε I f) (hrip : f .RIP = jpc ε.B s.buf.length) (hjh : ¬ xjHead ε.i s t) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ R -∗
      (▷ (∀ g, ⌜XRk ε I g ∧ g .RIP = jpc ε.B (xjDest ε.i s t) ∧
            (¬ xjHead ε.i s t → 0 ≤ (xjLoopEnd ε.i).pcMap.getD t (-1))⌝ -∗ R -∗
          WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) ∧
       (∀ g, ⌜XRk ε I g ∧ g .RIP = jpc ε.B (jexec (jumpToPcIf (some c) t) ε.i s).2.buf.length⌝ -∗ R -∗
          WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }})) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hcfg := hr.1.1
  rw [xb_jexec_jumpToPcIf _ _ _ _ hjh] at hc ⊢
  have hd : xjDest ε.i s t = xjLab ε.i t := if_neg hjh
  obtain ⟨hpm, hj⟩ := xb_seg_fix hc hs
  have hlt := (hc.2 (s.buf.length + 5) (by omega) (by simp)).1
  iintro #Hc HR HK
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨
    c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [BitVec.reduceOr] at hj
    xjstep Hc hj
    have hr' := xb_regs_same hr hcfg hgpr
    split at hrip
    · icases HK with ⟨HJ, -⟩
      iapply HJ $$ %f %⟨hr', by
        rw [hrip, hd, show s.buf.length + 6 = s.buf.length + 2 + 4 by omega, xb_jpc_rel _ (by omega) hlab],
        fun _ => hpm⟩ HR
    · icases HK with ⟨-, HK⟩
      iapply HK $$ %f %⟨hr', by simp [hrip, le32]⟩ HR

/-- `xwp_jumpToPcIf` with a later on the taken edge (paid by the jump itself). -/
theorem xwp_jumpToPcIfL {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I : Regs → Prop} {c t : Nat} {E : CoPset}
    {Φ : Byte → IP} {f : Regs} (hc16 : c < 16)
    (hc : XCF ε.i q s (jexec (jumpToPcIf (some c) t) ε.i s).2) (hs : XStB s)
    (hfit : x86JitFits ε.B (compile ε.i).buf.length) (hlen : (compile ε.i).buf.length < 2 ^ 31)
    (hlab : xjLab ε.i t < 2 ^ 31) (hr : XRk ε I f) (hrip : f .RIP = jpc ε.B s.buf.length) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ R -∗
      (▷ (∀ g, ⌜XRk ε I g ∧ g .RIP = jpc ε.B (xjDest ε.i s t) ∧
            (¬ xjHead ε.i s t → 0 ≤ (xjLoopEnd ε.i).pcMap.getD t (-1))⌝ -∗ R -∗
          WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) ∧
       (∀ g, ⌜XRk ε I g ∧ g .RIP = jpc ε.B (jexec (jumpToPcIf (some c) t) ε.i s).2.buf.length⌝ -∗ R -∗
          WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }})) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  by_cases hjh : xjHead ε.i s t
  · exact xwp_jumpToPcIfL_head hc16 hc hs hfit hlen hlab hr hrip hjh
  · exact xwp_jumpToPcIfL_fix hc16 hc hs hfit hlen hlab hr hrip hjh

section
variable [HG : HeapGS]

/-- `loadStack` in a state `s1` with the pending state of `s`. -/
theorem xtr_loadStackP {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {q : Nat} {s s1 : JS}
    {A : Regs → Prop} {rd : Nat} {k : Int} (hpe : xbPend s1 = xbPend s)
    (hrd : rd = RAX ∨ rd = RCX ∨ rd = RDX ∨ rd = T0 ∨ rd = T1) (hA : XFr [rd] A)
    (hnv : s.virt = false → st.length ≤ s.pb)
    (hls : ls.length = ε.i.fc.nlocals) (hk0 : 0 ≤ k) (hk : k.toNat < st.length) (hN : 8 * ε.N ≤ 0x800000) :
    XTr ε (xbI s ls st) q s1 (loadStack rd k) (xjRes ε Φ0 ls (st.take s.pb)) A
      (fun g => A g ∧ (g .GPR)[rd]! = st[k.toNat]) := by
  simp only [xbPend, Prod.mk.injEq] at hpe
  obtain ⟨p1, p2, p3, p4⟩ := hpe
  have := xtr_loadStack (Φ0 := Φ0) (q := q) (s := s1) (I := xbI s ls st) (rd := rd) (k := k)
    (by rcases hrd with h | h | h | h | h <;> simp [h])
    (Or.inl (by rcases hrd with h | h | h | h | h <;> subst h <;> decide)) hA
    (fun g h => by rw [p1, p2, p3]; exact h) (by rw [p4, p3]; exact hnv) hls hk0 hk hN
  rwa [p3] at this

theorem xtr_xbBinIntLd {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {q : Nat} {s : JS} {ka kb : Int}
    (hnv : s.virt = false → st.length ≤ s.pb)
    (hls : ls.length = ε.i.fc.nlocals) (ha0 : 0 ≤ ka) (hka : ka.toNat < st.length) (hb0 : 0 ≤ kb)
    (hkb : kb.toNat < st.length) (hN : 8 * ε.N ≤ 0x800000) :
    XTr ε (xbI s ls st) q s (xbBinIntLd ka kb) (xjRes ε Φ0 ls (st.take s.pb)) (fun _ => True)
      (fun g => xbSx (g .GPR)[RAX]! ∧ xbSx (g .GPR)[RCX]!) := by
  have T : ∀ {rs}, XFr rs (fun _ => True) := fun _ _ _ h => h
  unfold xbBinIntLd
  refine XTr.bind (xap_loadStack _ _) (fun _ => XAp.bind (xap_loadStack _ _) fun _ =>
      XAp.bind (xap_guardInt _ _) fun _ => xap_guardInt _ _)
    ((xtr_loadStackP rfl (rd := RAX) (by simp) T hnv hls ha0 hka hN).conseq
      (fun _ h => h) (fun _ _ => trivial)) ?_
  refine XTr.bind (xap_loadStack _ _) (fun _ => XAp.bind (xap_guardInt _ _) fun _ => xap_guardInt _ _)
    ((xtr_loadStackP ((xtk_loadStack RAX ka).pend ε.i s) (rd := RCX) (by simp) T hnv hls hb0 hkb hN).conseq
      (fun _ h => h) (fun _ _ => trivial)) ?_
  refine XTr.bind (xap_guardInt _ _) (fun _ => xap_guardInt _ _) (xtr_guardInt (Or.inl rfl) T) ?_
  refine XTr.conseq (xtr_guardInt (Or.inr rfl) (T.and_reg (by decide) (by decide))) (fun _ h => h) ?_
  rintro g ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩

theorem xtym_xbBinIntLd {ls st : List (BitVec 64)} {ka kb : Int} (hka : ka.toNat < st.length)
    (hkb : kb.toNat < st.length) : XTyM ls st (xbBinIntLd ka kb) := by
  unfold xbBinIntLd
  exact XTyM.bind (XTyM.of_tk (xtk_loadStack _ _)) fun _ => XTyM.bind (XTyM.of_tk (xtk_loadStack _ _)) fun _ =>
    XTyM.bind (xtym_guardInt RAX hka) fun _ => xtym_guardInt RCX hkb

theorem xpk_xbBinIntLd (ka kb : Int) : XPk (xbBinIntLd ka kb) := by
  unfold xbBinIntLd
  exact XPk.bind (XPk.of_tk (xtk_loadStack _ _)) fun _ => XPk.bind (XPk.of_tk (xtk_loadStack _ _)) fun _ =>
    XPk.bind (xpk_guardInt _ _) fun _ => xpk_guardInt _ _

/-- **Non-fused binop with int feedback.** -/
theorem xwp_binInt {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {q pc op : Nat}
    {d : Int} {s : JS} (hst : strategy ε.i pc = S_INT) (hd2 : 2 ≤ d) (hd : st.length = d.toNat)
    (hq : q < 2 ^ 31) (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hs : XStW s) (hpk : (d - 2).toNat < s.pkind.length)
    (hnv : s.virt = false → st.length ≤ s.pb) (hc : XCF ε.i q s (jexec (genBinop pc op d none) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKFP ε Φ (jexec (genBinop pc op d none) ε.i s).2 (d.toNat - 1) -∗
      xjKDP ε Φ q (jexec (genBinop pc op d none) ε.i s).2 s ls st -∗ xtyOk s ls st -∗
      xjResP ε Φ s.pkind s.parg s.pb f ls st -∗
      ▷ VC (G := G) (J := x86Jit) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  rw [jexec_genBinop_int hst] at hc ⊢
  have hka : (d - 2).toNat < st.length := by omega
  have hkb : (d - 1).toNat < st.length := by omega
  have e : d.toNat - 1 = (d - 2).toNat + 1 := by omega
  rw [e]
  refine xwp_tyStore (kb := 0) (P := fun _ => True)
    (Q := fun g => (isCompare op → xbBool (g .GPR)[RAX]!) ∧ (isCompare op = false → IsNum (g .GPR)[RAX]!))
    (fun hN => XTr.bind (xap_xbBinIntLd _ _) (fun _ => xap_xbBinIntOp op)
      (xtr_xbBinIntLd hnv hls (by omega) hka (by omega) hkb hN) xtr_xbBinIntOp)
    (XAp.bind (xap_xbBinIntLd _ _) fun _ => xap_xbBinIntOp op)
    ((XPk.bind (xpk_xbBinIntLd _ _) fun _ => XPk.of_tk (xtk_xbBinIntOp op)) ε.i s) ?_
    (fun g h => ?_) (fun g h ht => ?_) (by split <;> decide) (fun _ => trivial) (by simp) (by omega) hka
    hpk hnv hq hr hrip hls hs hc
  · intro g _ ha
    exact XTyM.bind (xtym_xbBinIntLd hka hkb) (fun _ => XTyM.of_tk (xtk_xbBinIntOp op)) ε.i s ha
  · cases hn : isCompare op
    · exact xb_valOk_num (h.2 hn)
    · exact xb_valOk_bool (h.1 hn)
  · cases hn : isCompare op
    · rw [hn] at ht; exact absurd ht (by decide)
    · exact h.1 hn

theorem xb_res_takeLe {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} {n pb : Nat} (h : n ≤ pb)
    (hn : n ≤ st.length) : xjRes ε Φ ls (st.take pb) ⊢ xjRes ε Φ ls (st.take n) := by
  have := xb_res_pop (ε := ε) (Φ := Φ) (ls := ls) (st := st.take pb) (k := n) (by simp; omega)
  rwa [List.take_take, Nat.min_eq_left h] at this

/-- A typed operation `m` followed by a conditional jump to the bytecode `t` (with the stack
popped to `n` entries on both edges; the popped slots may be pending, those below may not). -/
theorem xwp_tyJump {α} {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {q : Nat} {s : JS}
    {m : JM α} {P Q : Regs → Prop} {cc t n : Nat}
    (hm : 8 * ε.N ≤ 0x800000 → XTr ε (xbI s ls st) q s m (xjRes ε Φ ls (st.take s.pb)) P Q) (ha : XAp m)
    (hty : ∀ g, Q g → xbAl ls st s → XTyW ls st s (jexec m ε.i s).2) {kb : Nat}
    (hP : (∀ v, st[kb]? = some v → s.stype.getD kb 0 = AT_BOOL → xbBool v) → P f)
    (hcc16 : cc < 16) (hn : n ≤ st.length) (hnb : n ≤ s.pb) (hdep : ε.i.fc.depthAt t = n)
    (hlab : xjLab ε.i t < 2 ^ 31)
    (hq : q < 2 ^ 31) (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hs : XStW s)
    (hc : XCF ε.i q s (jexec (m >>= fun _ => jumpToPcIf (some cc) t) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKF ε Φ (jexec (m >>= fun _ => jumpToPcIf (some cc) t) ε.i s).2 n -∗
      ▷ xjKJ ε Φ t s.head -∗ xjKDP ε Φ q (jexec (m >>= fun _ => jumpToPcIf (some cc) t) ε.i s).2 s ls st -∗
      xtyOk s ls st -∗ xjResP ε Φ s.pkind s.parg s.pb f ls st -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  obtain ⟨c1, c2⟩ := XCF.bind ha (fun _ => xap_jumpToPcIf _ _) hc
  rw [jexec_bind]
  have x1 := ha ε.i s
  have T0 := hm
  generalize hs1 : (jexec m ε.i s).2 = s1 at c1 c2 x1 hty ⊢
  have hs1B : XStB s1 := x1.stB hs.stB
  iintro #Hx HKF HKJ HKD Hty HR HVC
  ihave ⟨%hx, #Hc⟩ := xb_ctx $$ Hx
  obtain ⟨hin, hfit, hEe, hnj⟩ := hx
  have hlen := hin.2.2.2.2.2.2.2
  ihave ⟨%hpend, HR, #HPV⟩ := xb_resP $$ HR
  ihave ⟨%hN, HR⟩ := xb_res_hN hEe $$ HR
  ihave %hal := xb_ty_al $$ Hty
  ihave %hB := xb_ty_boolAt (kb := kb) $$ Hty
  have T := T0 hN ε.msk Φ f (by rw [hs1]; exact c1) hs.stB hfit hlen hq (XRk.of_pend hr hpend) hrip (hP hB)
  rw [hs1] at T
  iapply T $$ Hc HR
  isplit
  · iapply (xb_kdp rfl (xap_jumpToPcIf cc t ε.i _)) $$ HKD HPV
  iintro %g1 %⟨hr1, hrip1, hQ⟩ HR
  iapply (xwp_jumpToPcIfL (R := xjRes ε Φ ls (st.take s.pb)) hcc16 c2 hs1B hfit hlen hlab hr1 hrip1) $$ Hc HR
  isplit
  · inext
    iintro %g %⟨hrg, hripg, hpm⟩ HR
    ihave HR := xb_res_takeLe hnb hn $$ HR
    ihave Hty := xb_ty_W (hty g1 hQ hal) $$ Hty
    ihave L := xtyOk_ltV $$ Hty
    unfold xjKJ
    iapply HKJ $$ %s1 %g %ls %(st.take n) %⟨hs1 ▸ x1.head, hrg.pend_regs, hripg, hls, by rw [List.length_take, Nat.min_eq_left hn]; exact hdep, hpm⟩ L HR
    inext; iexact HVC
  · iintro %g %⟨hrg, hripg⟩ HR
    ihave HR := xb_res_takeLe hnb hn $$ HR
    ihave Hty := xb_ty_W (hty g1 hQ hal) $$ Hty
    ihave Hty := xb_ty_W (XTyW.of_tys (ls := ls) (st := st) (xtk_jumpToPcIf (some cc) t ε.i s1)) $$ Hty
    ihave Hty := xb_ty_pop n $$ Hty
    unfold xjKF
    iapply HKF $$ %g %ls %(st.take n) %⟨hrg.pend_regs, hripg, hls, by rw [List.length_take, Nat.min_eq_left hn]⟩ Hty HR
    inext; iexact HVC

theorem jexec_genBinop_intF {pc op b t : Nat} {d : Int} {i : JIn} {s : JS} (hst : strategy i pc = S_INT)
    (hcmp : isCompare op) :
    (jexec (genBinop pc op d (some (b, t))) i s).2 = (jexec ((xbBinIntLd (d - 2) (d - 1) >>= fun _ =>
      ALU ALU_CMP 1 RAX RCX) >>= fun _ => jumpToPcIf (some (if b = Sep.Op.JMP_IF_TRUE then compareCc op
        else compareCc op ^^^ 1)) t) i s).2 := by
  simp only [genBinop, genBinopInt, jexec_bind, jexec_read, hst, if_true, xbBinIntLd, bind_assoc, hcmp]
  simp

/-- **Fused int compare-and-branch.** -/
theorem xwp_binIntF {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {q pc op b t : Nat}
    {d : Int} {s : JS} (hst : strategy ε.i pc = S_INT) (hcmp : isCompare op) (hd2 : 2 ≤ d)
    (hd : st.length = d.toNat) (hq : q < 2 ^ 31) (hdep : ε.i.fc.depthAt t = d.toNat - 2)
    (hlab : xjLab ε.i t < 2 ^ 31) (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hs : XStW s) (hpb : d.toNat ≤ s.pb + 2)
    (hnv : s.virt = false → st.length ≤ s.pb)
    (hc : XCF ε.i q s (jexec (genBinop pc op d (some (b, t))) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKF ε Φ (jexec (genBinop pc op d (some (b, t))) ε.i s).2 (d.toNat - 2) -∗
      ▷ xjKJ ε Φ t s.head -∗ xjKDP ε Φ q (jexec (genBinop pc op d (some (b, t))) ε.i s).2 s ls st -∗
      xtyOk s ls st -∗ xjResP ε Φ s.pkind s.parg s.pb f ls st -∗
      ▷ VC (G := G) (J := x86Jit) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  rw [jexec_genBinop_intF hst hcmp] at hc ⊢
  have hka : (d - 2).toNat < st.length := by omega
  have hkb : (d - 1).toNat < st.length := by omega
  refine xwp_tyJump (kb := 0) (P := fun _ => True) (Q := fun _ => True)
    (fun hN => XTr.bind (xap_xbBinIntLd _ _) (fun _ => xap_ALU _ _ _ _)
      (xtr_xbBinIntLd hnv hls (by omega) hka (by omega) hkb hN)
      ((xtr_inog (A := fun _ => True) (by simp) (fun _ _ _ h => h)).conseq (fun _ _ => trivial) (fun _ h => h)))
    (XAp.bind (xap_xbBinIntLd _ _) fun _ => xap_ALU _ _ _ _) ?_ (fun _ => trivial) ?_ (by omega) (by omega)
    (by rw [hdep]; omega) hlab hq hr hrip hls hs hc
  · intro g _ ha
    exact XTyM.bind (xtym_xbBinIntLd hka hkb) (fun _ => XTyM.of_tk (by xtk)) ε.i s ha
  · rcases xb_compareCc op with h | h | h | h | h | h <;> rw [h] <;> split <;> decide

end
end

end SafeJIT.X86.Jit
