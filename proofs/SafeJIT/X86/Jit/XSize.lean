import SafeJIT.X86.Jit.Traj

/-! # The size of the x86 JIT code

Each bytecode instruction compiles to a bounded number of bytes, so the code of a function with
at most `65535` bytecode bytes is small (`xjc_compile_size`). The C code relies on this: `len`,
`cap` and the `pc_map` entries are `int`s. Ported from RV64 (`SafeJIT.Jit.Size`). -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

/-- `m` appends at most `c` bytes to the code buffer. -/
structure XGrows {α} (m : JM α) (c : Nat) : Prop where
  le : ∀ i s, (jexec m i s).2.buf.length ≤ s.buf.length + c

namespace XGrows

theorem mono {α} {m : JM α} {a b : Nat} (h : XGrows m a) (hab : a ≤ b) : XGrows m b :=
  ⟨fun i s => Nat.le_trans (h.le i s) (by omega)⟩

theorem pure' {α} (a : α) : XGrows (pure a : JM α) 0 := ⟨fun i s => by simp⟩

theorem bind' {α β} {m : JM α} {f : α → JM β} {a b : Nat} (h1 : XGrows m a) (h2 : ∀ x, XGrows (f x) b) :
    XGrows (m >>= f) (a + b) := ⟨fun i s => by
  rw [jexec_bind]; have := h1.le i s; have := (h2 (jexec m i s).1).le i (jexec m i s).2; omega⟩

theorem read_bind {β} {f : JIn → JM β} {b : Nat} (h : ∀ x : JIn, XGrows (f x) b) :
    XGrows (read >>= f) b := ⟨fun i s => by
  rw [jexec_bind]; exact (h i).le i s⟩

theorem get_bind {β} {f : JS → JM β} {b : Nat} (h : ∀ x : JS, XGrows (f x) b) :
    XGrows (get >>= f) b := ⟨fun i s => by
  rw [jexec_bind]; exact (h s).le i s⟩

theorem ite' {α} {c : Prop} [Decidable c] {t e : JM α} {a b : Nat} (h1 : XGrows t a) (h2 : XGrows e b) :
    XGrows (if c then t else e) (max a b) := by
  split
  · exact h1.mono (Nat.le_max_left _ _)
  · exact h2.mono (Nat.le_max_right _ _)

theorem dite' {α} {c : Prop} [Decidable c] {t : c → JM α} {e : ¬c → JM α} {a b : Nat}
    (h1 : ∀ h, XGrows (t h) a) (h2 : ∀ h, XGrows (e h) b) :
    XGrows (if h : c then t h else e h) (max a b) := by
  split
  · exact (h1 _).mono (Nat.le_max_left _ _)
  · exact (h2 _).mono (Nat.le_max_right _ _)

theorem put8' (b : BitVec 8) : XGrows (put8 b) 1 := ⟨fun i s => by simp⟩

theorem modify' {f : JS → JS} (h : ∀ s, (f s).buf.length = s.buf.length) : XGrows (modify f : JM Unit) 0 :=
  ⟨fun i s => by
    rw [show jexec (modify f : JM Unit) i s = ((), f s) from rfl]; simp [h]⟩

theorem get' : XGrows (get : JM JS) 0 := ⟨fun i s => by simp⟩
theorem read' : XGrows (read : JM JIn) 0 := ⟨fun i s => by simp⟩

end XGrows

theorem xg_len : XGrows len 0 := ⟨fun i s => Nat.le_of_eq (rfl : (jexec len i s).2.buf.length = s.buf.length + 0)⟩
theorem xg_fail : XGrows fail 0 := by unfold fail; exact XGrows.modify' (fun _ => rfl)

theorem xg_match_opt {α β} (o : Option α) {n : JM β} {s : α → JM β} {a b : Nat}
    (h1 : XGrows n a) (h2 : ∀ x, XGrows (s x) b) :
    XGrows (match o with | none => n | some x => s x) (max a b) := by
  cases o
  · exact h1.mono (Nat.le_max_left _ _)
  · exact (h2 _).mono (Nat.le_max_right _ _)

theorem xg_match_opt2 {α γ β} (o : Option (α × γ)) {n : JM β} {s : α → γ → JM β} {a b : Nat}
    (h1 : XGrows n a) (h2 : ∀ x y, XGrows (s x y) b) :
    XGrows (match o with | none => n | some (x, y) => s x y) (max a b) := by
  rcases o with _ | ⟨x, y⟩
  · exact h1.mono (Nat.le_max_left _ _)
  · exact (h2 _ _).mono (Nat.le_max_right _ _)

macro "xgrows_side" : tactic => `(tactic| first | assumption | omega | decide)

syntax "xgrows" (" [" term,* "]")? : tactic
macro_rules
  | `(tactic| xgrows) => `(tactic| xgrows [])
  | `(tactic| xgrows [$ts,*]) => do
    let user ← ts.getElems.mapM fun t => `(tactic| with_reducible apply $t)
    let core ← #[`(tactic| with_reducible apply XGrows.put8'), `(tactic| with_reducible apply XGrows.get'),
      `(tactic| with_reducible apply SafeJIT.X86.Jit.xg_fail), `(tactic| with_reducible apply XGrows.read'),
      `(tactic| with_reducible apply SafeJIT.X86.Jit.xg_len), `(tactic| (with_reducible apply XGrows.modify'; intro; simp; done)),
      `(tactic| with_reducible apply XGrows.pure'), `(tactic| with_reducible apply XGrows.read_bind),
      `(tactic| with_reducible apply XGrows.get_bind),
      `(tactic| with_reducible apply XGrows.bind'), `(tactic| with_reducible apply XGrows.ite'),
      `(tactic| with_reducible apply XGrows.dite'), `(tactic| with_reducible apply SafeJIT.X86.Jit.xg_match_opt2),
      `(tactic| with_reducible apply SafeJIT.X86.Jit.xg_match_opt),
      `(tactic| (intro)), `(tactic| (dsimp only))].mapM id
    let alts := user ++ core
    `(tactic| repeat' (first $[| $alts:tactic]*))

/-- Prove `XGrows m c` by synthesizing a bound and comparing. -/
syntax "xgrows_le" (" [" term,* "]")? : tactic
macro_rules
  | `(tactic| xgrows_le) => `(tactic| xgrows_le [])
  | `(tactic| xgrows_le [$ts,*]) =>
    `(tactic| (apply XGrows.mono; (· xgrows [$ts,*]); all_goals (first | xgrows_side | (simp; done) | (simp; omega) | skip)))

theorem xg_put32 (v : BitVec 32) : XGrows (put32 v) 4 := by unfold put32; xgrows_le
theorem xg_put64 (v : BitVec 64) : XGrows (put64 v) 8 := by unfold put64; xgrows_le [xg_put32]
theorem xg_emit (pfx w opc reg : Nat) (mem : Bool) (rm : Nat) (disp : Int) :
    XGrows (emit pfx w opc reg mem rm disp) 12 := by
  unfold emit; xgrows_le [xg_put32]
theorem xg_ALUI (op w d : Nat) (imm : Int) : XGrows (ALUI op w d imm) 16 := by
  unfold ALUI; xgrows_le [xg_callHelper, xg_convLocalm, xg_emitAbs, xg_LI, xg_emit, xg_put32]
theorem xg_LI (d : Nat) (v : Int) : XGrows (LI d v) 16 := by
  unfold LI; xgrows_le [xg_callHelper, xg_convLocalm, xg_emitAbs, xg_LI, xg_emit, xg_put32, xg_put64]
theorem xg_emitAbs (w opc reg : Nat) (addr : BitVec 64) : XGrows (emitAbs w opc reg addr) 8 := by
  unfold emitAbs; xgrows_le [xg_put32]
theorem xg_PUSH (r : Nat) : XGrows (PUSH r) 2 := by unfold PUSH; xgrows_le
theorem xg_POP (r : Nat) : XGrows (POP r) 2 := by unfold POP; xgrows_le
theorem xg_SHIFTI (k w r sh : Nat) : XGrows (SHIFTI k w r sh) 16 := by unfold SHIFTI; xgrows_le [xg_callHelper, xg_convLocalm, xg_emitAbs, xg_LI, xg_emit]
theorem xg_BTC (r b : Nat) : XGrows (BTC r b) 16 := by unfold BTC; xgrows_le [xg_callHelper, xg_convLocalm, xg_emitAbs, xg_LI, xg_emit]
theorem xg_CQO : XGrows CQO 2 := by unfold CQO; xgrows_le
theorem xg_branchFwd (cc : Option Nat) : XGrows (branchFwd cc) 6 := by
  unfold branchFwd; cases cc <;> xgrows_le [xg_put32]
theorem xg_patchTo (a t : Nat) : XGrows (patchTo a t) 0 := by
  unfold patchTo; exact XGrows.modify' (fun _ => by simp)
theorem xg_patchHere (a : Nat) : XGrows (patchHere a) 0 := by unfold patchHere; xgrows_le [xg_patchTo]
theorem xg_jumpBack (t : Nat) : XGrows (jumpBack t) 6 := by
  unfold jumpBack jumpFwd; xgrows_le [xg_branchFwd, xg_patchTo]
theorem xg_jumpToPcIf (cc : Option Nat) (t : Nat) : XGrows (jumpToPcIf cc t) 6 := by
  unfold jumpToPcIf; xgrows_le [xg_branchFwd, xg_patchTo]
theorem xg_deoptIf (cc : Option Nat) : XGrows (deoptIf cc) 6 := by
  unfold deoptIf; xgrows_le [xg_branchFwd]
theorem xg_patchAll : ∀ gs : List Nat, XGrows (patchAll gs) 0
  | [] => by unfold patchAll; xgrows_le
  | g :: gs => by unfold patchAll; xgrows_le [xg_patchHere, xg_patchAll gs]

/-- The one-instruction emitters, unfolded to `emit`. -/
macro "xunfold_emit" : tactic => `(tactic| try simp only [MOV, MOV32, LOAD, LOAD32, STORE, STORE32,
  LEA, ALU, TEST, IMUL, IDIV, NEG, NOT, SHIFT_CL, MOVSXD, SETCC, MOVZX8, «RET», JMP_R, CALL_ABS,
  LOAD_ABS, STORE_ABS, loadLocal, loadConst, setPending,
  MOVQ_XR, MOVQ_RX, ADDSD, MULSD, SUBSD, DIVSD, CVTSI2SD32, UCOMISD, jumpFwd,
  loadStack, stackOff, stypeAt, storeStack, refine, tagOf, boxInt, boxBool, setBool, genBinopInt,
  genBinopDouble, genBinopGeneric, genUnopInt, genUnopBool, genUnopDouble, genUnopGeneric, genConst,
  genDup, genDup2, genGetLocal, genSetLocal, genGetGlobal, genSetGlobal, genCall, genReturn,
  genNewArray])

theorem xg_spillN : ∀ l n, XGrows (spillN l n) (12 * n)
  | _, 0 => by unfold spillN; xgrows_le
  | l, n + 1 => by unfold spillN; xunfold_emit; xgrows_le [xg_callHelper, xg_convLocalm, xg_emitAbs, xg_LI, xg_emit, xg_spillN (l + 1) n]
theorem xg_fillN : ∀ l n, XGrows (fillN l n) (12 * n)
  | _, 0 => by unfold fillN; xgrows_le
  | l, n + 1 => by unfold fillN; xunfold_emit; xgrows_le [xg_callHelper, xg_convLocalm, xg_emitAbs, xg_LI, xg_emit, xg_fillN (l + 1) n]
theorem xg_spillLocals : XGrows spillLocals 48 := ⟨fun i s => by
  rw [show jexec spillLocals i s = jexec (spillN 0 (min i.fc.nlocals NLREG)) i s from rfl]
  have := (xg_spillN 0 (min i.fc.nlocals NLREG)).le i s
  have : min i.fc.nlocals NLREG ≤ 4 := Nat.min_le_right _ _
  omega⟩
theorem xg_fillLocals : XGrows fillLocals 48 := ⟨fun i s => by
  rw [show jexec fillLocals i s = jexec (fillN 0 (min i.fc.nlocals NLREG)) i s from rfl]
  have := (xg_fillN 0 (min i.fc.nlocals NLREG)).le i s
  have : min i.fc.nlocals NLREG ≤ 4 := Nat.min_le_right _ _
  omega⟩
theorem xg_callHelper (h : Nat) : XGrows (callHelper h) 64 := by
  unfold callHelper CALL_ABS; xgrows_le [xg_spillLocals, xg_emitAbs]
theorem xg_materialize (k : Int) (kind : Nat) (a : BitVec 64) : XGrows (materialize k kind a) 32 := by
  unfold materialize; xunfold_emit; xgrows_le [xg_callHelper, xg_convLocalm, xg_emitAbs, xg_LI, xg_emit, xg_LI]
theorem xg_flushN : ∀ k c, XGrows (flushN k c) (32 * c)
  | _, 0 => by unfold flushN; xgrows_le
  | k, c + 1 => by unfold flushN; xgrows_le [xg_materialize, xg_flushN (k + 1) c]
theorem xg_flushNm (k c : Nat) : XGrows (flushN k (min c NPOOL)) 128 :=
  (xg_flushN k _).mono (by have : min c NPOOL ≤ 4 := Nat.min_le_right _ _; omega)
theorem xg_flushBelow (n : Int) : XGrows (flushBelow n) 128 := by
  unfold flushBelow; xgrows_le [xg_flushNm]
theorem xg_stubN : ∀ k c, XGrows (stubN k c) (32 * c)
  | _, 0 => by unfold stubN; xgrows_le
  | k, c + 1 => by unfold stubN; xgrows_le [xg_materialize, xg_stubN (k + 1) c]
theorem xg_convLocal (l : Nat) : ∀ k c, XGrows (convLocal l k c) (16 * c)
  | _, 0 => by unfold convLocal; xgrows_le
  | k, c + 1 => by unfold convLocal; xunfold_emit; xgrows_le [xg_callHelper, xg_convLocalm, xg_emitAbs, xg_LI, xg_emit, xg_convLocal l (k + 1) c]
theorem xg_stubNm (k c : Nat) : XGrows (stubN k (min c NPOOL)) 128 :=
  (xg_stubN k _).mono (by have : min c NPOOL ≤ 4 := Nat.min_le_right _ _; omega)
theorem xg_convLocalm (l k c : Nat) : XGrows (convLocal l k (min c NPOOL)) 64 :=
  (xg_convLocal l k _).mono (by have : min c NPOOL ≤ 4 := Nat.min_le_right _ _; omega)
theorem xg_snapN : ∀ k c, XGrows (snapN k c) 0
  | _, 0 => by unfold snapN; xgrows_le
  | k, c + 1 => by unfold snapN; xgrows_le [xg_snapN (k + 1) c]

theorem xg_guardInt (r : Nat) (k : Int) : XGrows (guardInt r k) 64 := by
  unfold guardInt; xunfold_emit; xgrows_le [xg_callHelper, xg_convLocalm, xg_emitAbs, xg_LI, xg_emit, xg_SHIFTI, xg_ALUI, xg_deoptIf]
theorem xg_guardBool (r : Nat) (k : Int) : XGrows (guardBool r k) 64 := by
  unfold guardBool; xunfold_emit; xgrows_le [xg_callHelper, xg_convLocalm, xg_emitAbs, xg_LI, xg_emit, xg_ALUI, xg_deoptIf]
theorem xg_guardArray (r : Nat) (k : Int) : XGrows (guardArray r k) 128 := by
  unfold guardArray; xunfold_emit; xgrows_le [xg_callHelper, xg_convLocalm, xg_emitAbs, xg_LI, xg_emit, xg_SHIFTI, xg_ALUI, xg_deoptIf]
theorem xg_loadDouble (x : Nat) (k : Int) : XGrows (loadDouble x k) 128 := by
  unfold loadDouble; xunfold_emit
  xgrows_le [xg_callHelper, xg_convLocalm, xg_emitAbs, xg_LI, xg_emit, xg_SHIFTI, xg_ALUI, xg_deoptIf, xg_branchFwd, xg_patchHere]
theorem xg_canonNan (r : Nat) : XGrows (canonNan r) 64 := by
  unfold canonNan; xunfold_emit; xgrows_le [xg_callHelper, xg_convLocalm, xg_emitAbs, xg_LI, xg_emit, xg_branchFwd, xg_LI, xg_patchHere]
theorem xg_genIntArith (op : Nat) : XGrows (genIntArith op) 256 := by
  unfold genIntArith; xunfold_emit
  xgrows_le [xg_callHelper, xg_convLocalm, xg_emitAbs, xg_LI, xg_emit, xg_deoptIf, xg_branchFwd, xg_patchHere, xg_CQO]
theorem xg_genDblCompare (op : Nat) : XGrows (genDblCompare op) 64 := by
  unfold genDblCompare; xunfold_emit; xgrows_le [xg_callHelper, xg_convLocalm, xg_emitAbs, xg_LI, xg_emit]

set_option maxHeartbeats 2000000 in
theorem xg_genBinop (pc op : Nat) (d : Int) (br : Option (Nat × Nat)) :
    XGrows (genBinop pc op d br) 1024 := by
  unfold genBinop; xunfold_emit
  rcases br with _ | ⟨_, _⟩ <;> dsimp only <;> xgrows_le [xg_callHelper, xg_convLocalm, xg_emitAbs, xg_LI, xg_emit, xg_guardInt, xg_jumpToPcIf, xg_genIntArith, xg_loadDouble, xg_canonNan,
    xg_genDblCompare, xg_ALUI, xg_LI]

set_option maxHeartbeats 2000000 in
theorem xg_genUnop (pc op : Nat) (d : Int) : XGrows (genUnop pc op d) 1024 := by
  unfold genUnop; xunfold_emit
  xgrows_le [xg_callHelper, xg_convLocalm, xg_emitAbs, xg_LI, xg_emit, xg_guardInt, xg_guardBool, xg_deoptIf, xg_ALUI, xg_SHIFTI, xg_loadDouble,
    xg_BTC, xg_LI, xg_canonNan]

theorem xg_genCondJump (pc op : Nat) (d : Int) (t : Nat) : XGrows (genCondJump pc op d t) 256 := by
  unfold genCondJump; xunfold_emit
  xgrows_le [xg_callHelper, xg_convLocalm, xg_emitAbs, xg_LI, xg_emit, xg_guardInt, xg_guardBool, xg_jumpToPcIf]

theorem xg_elemAddr : XGrows elemAddr 128 := by
  unfold elemAddr; xunfold_emit; xgrows_le [xg_callHelper, xg_convLocalm, xg_emitAbs, xg_LI, xg_emit, xg_deoptIf, xg_SHIFTI]

theorem xg_genGetElem (pc : Nat) (d : Int) : XGrows (genGetElem pc d) 512 := by
  unfold genGetElem; xunfold_emit
  xgrows_le [xg_callHelper, xg_convLocalm, xg_emitAbs, xg_LI, xg_emit, xg_guardInt, xg_guardArray, xg_elemAddr]

theorem xg_genSetElem (pc : Nat) (d : Int) : XGrows (genSetElem pc d) 512 := by
  unfold genSetElem; xunfold_emit
  xgrows_le [xg_callHelper, xg_convLocalm, xg_emitAbs, xg_LI, xg_emit, xg_guardInt, xg_guardArray, xg_elemAddr]

theorem xg_genIcCheck (a b : Nat) : XGrows (genIcCheck a b) 256 := by
  unfold genIcCheck; xunfold_emit; xgrows_le [xg_callHelper, xg_convLocalm, xg_emitAbs, xg_LI, xg_emit, xg_SHIFTI, xg_ALUI, xg_branchFwd]

theorem xg_genGetProp (pc : Nat) (d : Int) : XGrows (genGetProp pc d) 512 := by
  unfold genGetProp; xunfold_emit
  xgrows_le [xg_callHelper, xg_convLocalm, xg_emitAbs, xg_LI, xg_emit, xg_LI, xg_genIcCheck, xg_branchFwd, xg_SHIFTI, xg_patchAll, xg_patchHere]

theorem xg_genSetProp (pc : Nat) (d : Int) : XGrows (genSetProp pc d) 512 := by
  unfold genSetProp; xunfold_emit
  xgrows_le [xg_callHelper, xg_convLocalm, xg_emitAbs, xg_LI, xg_emit, xg_LI, xg_genIcCheck, xg_branchFwd, xg_SHIFTI, xg_patchAll, xg_patchHere]

theorem xg_genObjOp (pc : Nat) (d : Int) : XGrows (genObjOp pc d) 512 := by
  unfold genObjOp; xunfold_emit; xgrows_le [xg_callHelper, xg_convLocalm, xg_emitAbs, xg_LI, xg_emit, xg_genGetProp, xg_genSetProp]

theorem xg_genGetLength (pc : Nat) (d : Int) : XGrows (genGetLength pc d) 512 := by
  unfold genGetLength; xunfold_emit; xgrows_le [xg_callHelper, xg_convLocalm, xg_emitAbs, xg_LI, xg_emit, xg_guardArray]

theorem xg_setPcMap (pc : Nat) (v : Int) : XGrows (setPcMap pc v) 0 := by
  unfold setPcMap; xgrows_le

set_option maxHeartbeats 4000000 in
theorem xg_genInsn (pc op : Nat) (d : Int) : XGrows (genInsn pc op d) 1024 := by
  unfold genInsn; xunfold_emit
  xgrows_le [xg_callHelper, xg_convLocalm, xg_emitAbs, xg_LI, xg_emit, xg_LI, xg_deoptIf, xg_jumpToPcIf, xg_genCondJump, xg_jumpBack, xg_ALUI,
    xg_genGetElem, xg_genSetElem, xg_genGetLength, xg_genObjOp, xg_genBinop, xg_genUnop, xg_setPcMap]

theorem xg_clearPcMap (a : Nat) : ∀ n, XGrows (clearPcMap a n) 0
  | 0 => by unfold clearPcMap; xgrows_le
  | n + 1 => by unfold clearPcMap; xgrows_le [xg_setPcMap, xg_clearPcMap (a + 1) n]

theorem xg_genStub (pc : Nat) : XGrows (genStub pc) 256 := by
  unfold genStub; xunfold_emit
  xgrows_le [xg_branchFwd, xg_patchAll, xg_stubNm, xg_LI, xg_jumpBack, xg_patchHere]

theorem xg_virtKeep (pc op : Nat) (d : Int) : XGrows (virtKeep pc op d) 0 := by
  unfold virtKeep stypeAt; xgrows_le

theorem xg_genBody (pc op : Nat) (d : Int) : XGrows (genBody pc op d) 1536 := by
  unfold genBody
  xgrows_le [xg_virtKeep, xg_flushBelow, xg_snapN, xg_genInsn, xg_genStub]

theorem xg_forgetAll : XGrows forgetAll 0 := by unfold forgetAll; xgrows_le

theorem xg_checkOne (l t : Nat) : XGrows (checkOne l t) 128 := by
  unfold checkOne; xunfold_emit; xgrows_le [xg_callHelper, xg_convLocalm, xg_emitAbs, xg_LI, xg_emit, xg_ALUI, xg_SHIFTI, xg_deoptIf]

theorem xg_checkN (f : BitVec 64) : ∀ n l, XGrows (checkN f l n) (128 * n)
  | 0, l => by unfold checkN; xgrows_le
  | n + 1, l => by
    unfold checkN
    xgrows_le [xg_checkOne, xg_checkN f n (l + 1)]

theorem xg_checkFacts (f : BitVec 64) : XGrows (checkFacts f) 2048 := by
  unfold checkFacts
  exact XGrows.read_bind fun i => (xg_checkN f _ 0).mono
    (by have : nfact i ≤ 16 := Nat.min_le_right _ _; omega)

theorem xg_setHead (pc : Nat) (v : Int) : XGrows (setHead pc v) 0 := by
  unfold setHead; xgrows_le

theorem xg_genStep (pc : Nat) : XGrows (genStep pc) 4096 := by
  unfold genStep
  xgrows_le [xg_setPcMap, xg_clearPcMap, xg_forgetAll, xg_checkFacts, xg_setHead, xg_genBody]

theorem xg_genFrom (L : Nat) : ∀ n pc, L - pc = n → XGrows (genFrom L pc) (4096 * n)
  | n, pc, hn => by
    rw [genFrom]
    by_cases h : pc < L
    · rw [if_pos h]
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have := XGrows.bind' (xg_genStep pc)
        (fun k => xg_genFrom L (L - (pc + k.1)) (pc + k.1) rfl |>.mono
          (Nat.mul_le_mul_left _ (show L - (pc + k.1) ≤ n' by have := k.2; omega)))
      exact this.mono (by omega)
    · rw [if_neg h]; exact (XGrows.pure' _).mono (by omega)
termination_by n => n

theorem xg_pushAll : ∀ rs : List Nat, XGrows (pushAll rs) (2 * rs.length)
  | [] => by unfold pushAll; xgrows_le
  | r :: rs => by unfold pushAll; xgrows_le [xg_PUSH, xg_pushAll rs]

theorem xg_popAll : ∀ rs : List Nat, XGrows (popAll rs) (2 * rs.length)
  | [] => by unfold popAll; xgrows_le
  | r :: rs => by unfold popAll; xgrows_le [xg_POP, xg_popAll rs]

theorem xg_genPrologue : XGrows genPrologue 256 := by
  unfold genPrologue; xunfold_emit
  xgrows_le [xg_pushAll, xg_popAll, xg_ALUI, xg_fillLocals, xg_spillLocals, xg_emit, xg_LI]

theorem xg_genFixups : ∀ fs : List (Nat × Nat), XGrows (genFixups fs) 0
  | [] => by unfold genFixups; xgrows_le
  | f :: fs => by unfold genFixups; xgrows_le [xg_patchTo, xg_genFixups fs]

/-- The JIT code of a function is at most `256 + 4096 * len` bytes (an instruction compiles to at
most `1024` bytes, plus up to `2048` bytes of loop-fact checks at a merge point). -/
theorem xjc_compile_size (i : JIn) : (compile i).buf.length ≤ 256 + 4096 * i.fc.len := by
  have e : compile i = (jexec compileM i (initState i)).2 := rfl
  rw [e]; unfold compileM; simp only [jexec_bind, jexec_read, jexec_get]
  have h1 := xg_forgetAll.le i (initState i)
  have h2 := xg_genPrologue.le i (jexec forgetAll i (initState i)).2
  have h3 := (xg_genFrom i.fc.len i.fc.len 0 (by omega)).le i
    (jexec genPrologue i (jexec forgetAll i (initState i)).snd).snd
  have h4 := (xg_genFixups (jexec (genFrom i.fc.len 0) i (jexec genPrologue i
    (jexec forgetAll i (initState i)).snd).snd).snd.fix).le i
    (jexec (genFrom i.fc.len 0) i (jexec genPrologue i (jexec forgetAll i (initState i)).snd).snd).snd
  have h0 : (initState i).buf.length = 0 := rfl
  omega

theorem xjc_compile_size_lt (i : JIn) (hL : i.fc.len ≤ 65535) :
    (compile i).buf.length < 2 ^ 28 := by
  have := xjc_compile_size i; omega

end SafeJIT.X86.Jit
