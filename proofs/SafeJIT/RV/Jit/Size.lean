import SafeJIT.RV.Jit.Trace

/-! # The size of the JIT code

Each bytecode instruction compiles to a bounded number of machine instructions, so the code
of a function with at most `65535` bytecode bytes is small (`compile_size`). The C code
relies on this: `len`, `cap` and the `pc_map` entries are `int`s. -/

namespace SafeJIT.Jit

/-- `m` appends at most `c` words to the code buffer. -/
structure Grows {α} (m : JM α) (c : Nat) : Prop where
  le : ∀ i s, i.fc.nlocals ≤ 65535 → (exec m i s).2.buf.length ≤ s.buf.length + c

namespace Grows

theorem mono {α} {m : JM α} {a b : Nat} (h : Grows m a) (hab : a ≤ b) : Grows m b :=
  ⟨fun i s hi => Nat.le_trans (h.le i s hi) (by omega)⟩

theorem pure' {α} (a : α) : Grows (pure a : JM α) 0 := ⟨fun i s _ => by simp⟩

theorem bind' {α β} {m : JM α} {f : α → JM β} {a b : Nat} (h1 : Grows m a) (h2 : ∀ x, Grows (f x) b) :
    Grows (m >>= f) (a + b) := ⟨fun i s hi => by
  rw [exec_bind]; have := h1.le i s hi; have := (h2 (exec m i s).1).le i (exec m i s).2 hi; omega⟩

theorem read_bind {β} {f : JIn → JM β} {b : Nat} (h : ∀ x : JIn, x.fc.nlocals ≤ 65535 → Grows (f x) b) :
    Grows (read >>= f) b := ⟨fun i s hi => by
  rw [exec_bind]; exact (h i hi).le i s hi⟩

theorem ite' {α} {c : Prop} [Decidable c] {t e : JM α} {a b : Nat} (h1 : Grows t a) (h2 : Grows e b) :
    Grows (if c then t else e) (max a b) := by
  split
  · exact h1.mono (Nat.le_max_left _ _)
  · exact h2.mono (Nat.le_max_right _ _)

theorem dite' {α} {c : Prop} [Decidable c] {t : c → JM α} {e : ¬c → JM α} {a b : Nat}
    (h1 : ∀ h, Grows (t h) a) (h2 : ∀ h, Grows (e h) b) :
    Grows (if h : c then t h else e h) (max a b) := by
  split
  · exact (h1 _).mono (Nat.le_max_left _ _)
  · exact (h2 _).mono (Nat.le_max_right _ _)

theorem put' (w : W) : Grows (put w) 1 := ⟨fun i s _ => by simp [put]⟩

theorem modify' {f : JS → JS} (h : ∀ s, (f s).buf.length = s.buf.length) : Grows (modify f : JM Unit) 0 :=
  ⟨fun i s _ => by simp [h]⟩

theorem get' : Grows (get : JM JS) 0 := ⟨fun i s _ => by simp⟩
theorem read' : Grows (read : JM JIn) 0 := ⟨fun i s _ => by simp⟩
theorem len' : Grows len 0 := ⟨fun i s _ => by simp⟩

theorem fail' : Grows fail 0 := by unfold fail; exact modify' (fun _ => rfl)

end Grows

theorem depthAt_abs (m : Sep.FnCode) (pc : Nat) : (m.depthAt pc).natAbs ≤ 2 ^ 15 := by
  unfold Sep.FnCode.depthAt; split
  · have h1 := (m.depth.getD pc 0).toInt_lt; have h2 := (m.depth.getD pc 0).le_toInt
    simp only [Nat.reduceSub] at h1 h2; omega
  · decide

macro "grows_side" : tactic =>
  `(tactic| first | assumption | omega | (simp only [SafeJIT.Sep.FnCode.u16, SafeJIT.Sep.FnCode.byte, localOff] at *; omega) | (simp only [List.length_cons, TAG_INT] at *; omega) | (apply Nat.lt_of_le_of_lt (depthAt_abs _ _); decide) | (apply Int.lt_of_le_of_lt (Int.ofNat_le.mpr (depthAt_abs _ _)); decide) | ((repeat' split) <;> omega))

syntax "grows" (" [" term,* "]")? : tactic
macro_rules
  | `(tactic| grows) => `(tactic| grows [])
  | `(tactic| grows [$ts,*]) => do
    let user ← ts.getElems.mapM fun t => `(tactic| with_reducible apply $t)
    let core ← #[`(tactic| (show _ ≤ _; grows_side)), `(tactic| (show _ < _; grows_side)), `(tactic| with_reducible apply Grows.put'), `(tactic| with_reducible apply Grows.get'), `(tactic| with_reducible apply Grows.fail'), `(tactic| with_reducible apply Grows.read'),
      `(tactic| with_reducible apply Grows.len'), `(tactic| (with_reducible apply Grows.modify'; intro; simp; done)),
      `(tactic| with_reducible apply Grows.pure'), `(tactic| with_reducible apply Grows.read_bind), `(tactic| with_reducible apply Grows.bind'), `(tactic| with_reducible apply Grows.ite'),
      `(tactic| with_reducible apply Grows.dite'), `(tactic| (intro)), `(tactic| (dsimp only)), `(tactic| with_reducible apply $(Lean.mkIdent `SafeJIT.Jit.LI_grows))].mapM id
    let alts := user ++ core
    `(tactic| repeat' (first $[| $alts:tactic]*))

/-- Prove `Grows m c` by synthesizing a bound and comparing. -/
syntax "grows_le" (" [" term,* "]")? : tactic
macro_rules
  | `(tactic| grows_le) => `(tactic| grows_le [])
  | `(tactic| grows_le [$ts,*]) =>
    `(tactic| (apply Grows.mono; (· grows [$ts,*]); all_goals (first | grows_side | decide)))

theorem LD_grows (a b : Nat) (o : Int) : Grows (LD a b o) 1 := by unfold LD; grows

theorem patchTo_grows (a t : Nat) : Grows (patchTo a t) 0 := by
  unfold patchTo; grows_le

/-- Unfold the one-instruction emitters. -/
macro "unfold_emit" : tactic => `(tactic| try simp only [ADD, SUB, SLT, SLTU, XOR, OR, AND, MUL, DIV, REM,
  ADDW, SUBW, SLLW, SRLW, SRAW, ADDI, SLTIU, XORI, ANDI, SLLI, SRLI, ADDIW, LD, LWU, SD, SW, LUI, JALR,
  SEXT_W, FADD_D, FSUB_D, FMUL_D, FDIV_D, FNEG_D, FLE_D, FLT_D, FEQ_D, FCVT_D_W, FMV_X_D, FMV_D_X])

theorem lo12_mod' (v : Int) : (v - lo12 v) % 4096 = 0 := by
  unfold lo12; rw [BitVec.toInt_ofInt]; simp only [Int.bmod]; split <;> omega

theorem LI_grows' (rd : Nat) : ∀ (k : Nat) (v : Int), v.natAbs ≤ 2 ^ (30 + 12 * k) →
    Grows (LI rd v) (2 + 3 * k) := by
  intro k
  induction k with
  | zero =>
    intro v hv
    rw [LI]; unfold_emit
    by_cases h1 : -2048 ≤ v ∧ v < 2048
    · rw [if_pos h1]; grows_le
    · have : (2 : Nat) ^ (30 + 12 * 0) = 2 ^ 30 := rfl
      rw [if_neg h1, if_pos (by omega)]; grows_le
  | succ k ih =>
    intro v hv
    rw [LI]; unfold_emit
    have := lo12_bound v
    have h2 := stripEven_le (liHi v) 12
    have h3 := ih (stripEven (liHi v) 12).1 (by
      have : (liHi v).natAbs ≤ 2 ^ (30 + 12 * k) := by
        rw [show 30 + 12 * (k + 1) = (30 + 12 * k) + 12 by omega, Nat.pow_add] at hv
        have := Nat.two_pow_pos (30 + 12 * k)
        have := lo12_mod' v
        have := liHi_le v
        omega
      omega)
    grows_le [h3]

theorem LI_grows (rd : Nat) (v : Int) (h : v.natAbs ≤ 2 ^ 66) : Grows (LI rd v) 11 :=
  LI_grows' rd 3 v h

theorem LI_grows64 (rd : Nat) (v : Int) (h : v.natAbs ≤ 2 ^ 66) : Grows (LI rd v) 11 := LI_grows rd v h

theorem LDX_grows (a b : Nat) (o : Int) (h : o.natAbs ≤ 2 ^ 66) : Grows (LDX a b o) 13 := by
  unfold LDX; unfold_emit; grows_le

theorem SDX_grows (a b : Nat) (o : Int) (h : o.natAbs ≤ 2 ^ 66) : Grows (SDX a b o) 13 := by
  unfold SDX; unfold_emit; grows_le

theorem branchFwd_grows (f a b : Nat) : Grows (branchFwd f a b) 1 := by unfold branchFwd; grows_le
theorem jumpFwd_grows : Grows jumpFwd 1 := by unfold jumpFwd; grows_le
theorem patchHere_grows (a : Nat) : Grows (patchHere a) 0 := by unfold patchHere; grows_le [patchTo_grows]
theorem jumpBack_grows (t : Nat) : Grows (jumpBack t) 1 := by unfold jumpBack; grows_le [patchTo_grows]
theorem jumpToPc_grows (t : Nat) : Grows (jumpToPc t) 1 := by unfold jumpToPc; grows_le [jumpBack_grows]
theorem jumpToPcUnless_grows (f a b t : Nat) : Grows (jumpToPcUnless f a b t) 2 := by
  unfold jumpToPcUnless; grows_le [jumpToPc_grows]
theorem deoptIf_grows (f a b : Nat) : Grows (deoptIf f a b) 1 := by
  unfold deoptIf; grows_le [branchFwd_grows]
theorem spillN_grows : ∀ l n, Grows (spillN l n) n
  | _, 0 => by unfold spillN; grows_le
  | l, n + 1 => by unfold spillN; unfold_emit; grows_le [spillN_grows (l + 1) n]
theorem fillN_grows : ∀ l n, Grows (fillN l n) n
  | _, 0 => by unfold fillN; grows_le
  | l, n + 1 => by unfold fillN; unfold_emit; grows_le [fillN_grows (l + 1) n]
theorem spillLocals_grows : Grows spillLocals 5 := ⟨fun i s hi => by
  simp only [spillLocals, nlreg, exec_bind, exec_read, exec_pure]
  have := (spillN_grows 0 (min i.fc.nlocals NLREG)).le i s hi
  have : min i.fc.nlocals NLREG ≤ 5 := Nat.min_le_right _ _
  omega⟩
theorem fillLocals_grows : Grows fillLocals 5 := ⟨fun i s hi => by
  simp only [fillLocals, nlreg, exec_bind, exec_read, exec_pure]
  have := (fillN_grows 0 (min i.fc.nlocals NLREG)).le i s hi
  have : min i.fc.nlocals NLREG ≤ 5 := Nat.min_le_right _ _
  omega⟩
theorem callHelper_grows (h : Nat) : Grows (callHelper h) 7 := by
  unfold callHelper; unfold_emit; grows_le [spillLocals_grows]

/-- A small stack slot index. -/
abbrev SmallK (k : Int) : Prop := k.natAbs < 2 ^ 20

theorem stackOff_bind {β} {k : Int} {f : Int → JM β} {b : Nat}
    (h : ∀ o : Int, o.natAbs ≤ 2 ^ 66 → Grows (f o) b) (hk : SmallK k) : Grows (stackOff k >>= f) b := ⟨fun i s hi => by
  rw [exec_bind]
  exact (h _ (by simp only [stackOff, exec_bind, exec_read, exec_pure]; omega)).le i _ hi⟩

theorem LI_bv {w : Nat} (r : Nat) (v : BitVec w) (hw : w ≤ 64) : Grows (LI r v.toInt) 11 :=
  LI_grows r _ (by
    have h1 := v.toInt_lt; have h2 := v.le_toInt
    have : 2 ^ (w - 1) ≤ 2 ^ 66 := Nat.pow_le_pow_right (by decide) (by omega)
    have : (2 : Int) ^ (w - 1) ≤ 2 ^ 66 := by exact_mod_cast this
    omega)

theorem boxInt_grows (r : Nat) : Grows (boxInt r) 3 := by unfold boxInt; unfold_emit; grows_le
theorem loadLocal_grows (r : Nat) (l : Int) (hl : l.natAbs ≤ 2 ^ 40) : Grows (loadLocal r l) 13 := by
  unfold loadLocal; unfold_emit; grows_le [LDX_grows]
theorem loadLocal_bv (r : Nat) (a : BitVec 64) : Grows (loadLocal r (a.setWidth 32).toInt) 13 :=
  loadLocal_grows r _ (by have := (a.setWidth 32).toInt_lt; have := (a.setWidth 32).le_toInt; omega)
theorem loadConst_grows (r : Nat) (v : BitVec 64) : Grows (loadConst r v) 14 := by
  unfold loadConst
  grows_le [boxInt_grows, LI_bv]
theorem loadStack_grows (r : Nat) (k : Int) (hk : SmallK k) : Grows (loadStack r k) 14 := by
  unfold loadStack; unfold_emit; grows_le [stackOff_bind, LDX_grows, loadLocal_bv, loadConst_grows]
theorem setPending_grows (k : Int) (t : Nat) (a : BitVec 64) : Grows (setPending k t a) 0 := by
  unfold setPending; grows_le
theorem storeStack_grows (r : Nat) (k : Int) (t : Nat) (hk : SmallK k) : Grows (storeStack r k t) 13 := by
  unfold storeStack setPending; unfold_emit; grows_le [stackOff_bind, SDX_grows]
theorem materialize_grows (k : Int) (t : Nat) (a : BitVec 64) (hk : SmallK k) :
    Grows (materialize k t a) 27 := by
  unfold materialize; grows_le [stackOff_bind, SDX_grows, loadLocal_bv, loadConst_grows]
theorem flushN_grows : ∀ (k c : Nat), k + c ≤ 2 ^ 20 → Grows (flushN k c) (27 * c)
  | _, 0, _ => by unfold flushN; grows_le
  | k, c + 1, h => by
    unfold flushN
    grows_le [materialize_grows, flushN_grows (k + 1) c (by omega)]
theorem flushBelow_grows (n : Int) (hn : n ≤ 2 ^ 16) : Grows (flushBelow n) 216 := ⟨fun i s hi => by
  simp only [flushBelow, exec_bind, exec_get, exec_ite, exec_modify, exec_pure]
  have : (exec (flushN s.pb (min (n - s.pb).toNat NPOOL)) i s).2.buf.length ≤ s.buf.length + 216 := by
    by_cases h : (s.pb : Int) < n
    · have := (flushN_grows s.pb (min (n - s.pb).toNat NPOOL) (by simp only [NPOOL]; omega)).le i s hi
      simp only [NPOOL] at this ⊢; omega
    · rw [show min (n - s.pb).toNat NPOOL = 0 by omega]; simp [flushN]
  split <;> simpa using this⟩
theorem flushBelow_depth (m : Sep.FnCode) (pc : Nat) : Grows (flushBelow (m.depthAt pc)) 216 :=
  flushBelow_grows _ (by have := depthAt_abs m pc; omega)
theorem stubN_grows : ∀ (k c : Nat), k + c ≤ 2 ^ 20 → Grows (stubN k c) (27 * c)
  | _, 0, _ => by unfold stubN; grows_le
  | k, c + 1, h => by
    unfold stubN
    grows_le [materialize_grows, stubN_grows (k + 1) c (by omega)]
theorem snapN_grows : ∀ (k c : Nat), Grows (snapN k c) 0
  | _, 0 => by unfold snapN; grows_le
  | k, c + 1 => by unfold snapN; grows_le [snapN_grows (k + 1) c]
theorem convLocal_grows (l : Nat) (hl : l < 2 ^ 20) : ∀ (k c : Nat), Grows (convLocal l k c) (13 * c)
  | _, 0 => by unfold convLocal; grows_le
  | k, c + 1 => by
    unfold convLocal
    grows_le [loadLocal_grows, convLocal_grows l hl (k + 1) c]
theorem convLocal_min (l : Nat) (hl : l < 2 ^ 20) (k n : Nat) : Grows (convLocal l k (min n NPOOL)) 104 :=
  (convLocal_grows l hl k _).mono (by simp only [NPOOL]; omega)
theorem stypeAt_grows (k : Int) : Grows (stypeAt k) 0 := by unfold stypeAt; grows_le
theorem refine_grows (k : Int) (t : Nat) : Grows (refine k t) 0 := by unfold refine; grows_le
theorem forgetAll_grows : Grows forgetAll 0 := by unfold forgetAll; grows_le
theorem guardInt_grows (r : Nat) (k : Int) : Grows (guardInt r k) 4 := by
  unfold guardInt; unfold_emit; grows_le [stypeAt_grows, deoptIf_grows, refine_grows]
theorem guardBool_grows (r : Nat) (k : Int) : Grows (guardBool r k) 3 := by
  unfold guardBool; unfold_emit; grows_le [stypeAt_grows, deoptIf_grows, refine_grows]
theorem guardArray_grows (r : Nat) (k : Int) : Grows (guardArray r k) 8 := by
  unfold guardArray; unfold_emit; grows_le [stypeAt_grows, deoptIf_grows, refine_grows]
theorem loadDouble_grows (r : Nat) (k : Int) (hk : SmallK k) : Grows (loadDouble r k) 22 := by
  unfold loadDouble; unfold_emit
  grows_le [loadStack_grows, stypeAt_grows, deoptIf_grows, branchFwd_grows, jumpFwd_grows,
    patchHere_grows]
theorem canonNan_grows (r : Nat) : Grows (canonNan r) 3 := by
  unfold canonNan; unfold_emit; grows_le [branchFwd_grows, patchHere_grows]
theorem boxBool_grows (r : Nat) : Grows (boxBool r) 1 := by unfold boxBool; unfold_emit; grows_le

theorem LI_depth (r : Nat) (m : Sep.FnCode) (pc : Nat) : Grows (LI r (m.depthAt pc)) 11 :=
  LI_grows r _ (by have := depthAt_abs m pc; omega)

theorem genIntArith_grows (op : Nat) : Grows (genIntArith op) 10 := by
  unfold genIntArith; unfold_emit; grows_le [deoptIf_grows, branchFwd_grows, patchHere_grows]

theorem genBinop_grows (pc op : Nat) (d : Int) (br : Option (Nat × Nat)) (hop : op < 256)
    (hd : d.natAbs < 2 ^ 16) : Grows (genBinop pc op d br) 80 := by
  unfold genBinop; unfold_emit
  rcases br with _ | ⟨_, _⟩ <;> dsimp only <;> grows_le [loadStack_grows, storeStack_grows, guardInt_grows, jumpToPcUnless_grows, boxBool_grows,
    genIntArith_grows, boxInt_grows, loadDouble_grows, canonNan_grows, callHelper_grows]

theorem genUnop_grows (pc op : Nat) (d : Int) (hop : op < 256) (hd : d.natAbs < 2 ^ 16) :
    Grows (genUnop pc op d) 80 := by
  unfold genUnop; unfold_emit
  grows_le [loadStack_grows, storeStack_grows, guardInt_grows, guardBool_grows, boxBool_grows,
    deoptIf_grows, boxInt_grows, loadDouble_grows, canonNan_grows, callHelper_grows, stypeAt_grows]

theorem genCondJump_grows (pc op : Nat) (d : Int) (t : Nat) (hd : d.natAbs < 2 ^ 16) :
    Grows (genCondJump pc op d t) 40 := by
  unfold genCondJump; unfold_emit
  grows_le [loadStack_grows, guardInt_grows, guardBool_grows, jumpToPcUnless_grows, callHelper_grows,
    stypeAt_grows]

theorem genGetElem_grows (pc : Nat) (d : Int) (hd : d.natAbs < 2 ^ 16) :
    Grows (genGetElem pc d) 80 := by
  unfold genGetElem; unfold_emit
  grows_le [loadStack_grows, storeStack_grows, guardInt_grows, guardArray_grows, deoptIf_grows,
    callHelper_grows]

theorem genSetElem_grows (pc : Nat) (d : Int) (hd : d.natAbs < 2 ^ 16) :
    Grows (genSetElem pc d) 90 := by
  unfold genSetElem; unfold_emit
  grows_le [loadStack_grows, storeStack_grows, guardInt_grows, guardArray_grows, deoptIf_grows,
    callHelper_grows, stypeAt_grows]

theorem genGetLength_grows (pc : Nat) (d : Int) (hd : d.natAbs < 2 ^ 16) :
    Grows (genGetLength pc d) 50 := by
  unfold genGetLength; unfold_emit
  grows_le [loadStack_grows, storeStack_grows, guardArray_grows, boxInt_grows, callHelper_grows]

theorem setPcMap_grows (pc : Nat) (v : Int) : Grows (setPcMap pc v) 0 := by unfold setPcMap; grows_le

theorem patchAll_grows : ∀ gs : List Nat, Grows (patchAll gs) 0
  | [] => by unfold patchAll; grows_le
  | g :: gs => by unfold patchAll; grows_le [patchHere_grows, patchAll_grows gs]

theorem genIcCheck_grows (a b : Nat) : Grows (genIcCheck a b) 11 := by
  unfold genIcCheck; unfold_emit; grows_le [branchFwd_grows]

theorem LI_icAddr_bind {β} {r : Nat} {f : Unit → JM β} {b : Nat} (pc : Nat) (h : ∀ x, Grows (f x) b) :
    Grows (read >>= fun i => LI r (icAddr i pc) >>= f) (11 + b) :=
  Grows.read_bind fun x _ => Grows.bind' (by unfold icAddr; exact LI_bv r _ (by decide)) h

theorem genGetProp_grows (pc : Nat) (d : Int) (hd : d.natAbs < 2 ^ 16) :
    Grows (genGetProp pc d) 70 := by
  unfold genGetProp; unfold_emit
  grows_le [LI_icAddr_bind, loadStack_grows, storeStack_grows, genIcCheck_grows, branchFwd_grows, jumpFwd_grows,
    patchAll_grows, patchHere_grows, callHelper_grows]

theorem setPropTail_grows (ms : List Nat) : Grows (setPropTail ms) 20 := by
  unfold setPropTail setPropHit; unfold_emit
  grows_le [branchFwd_grows, jumpFwd_grows, patchAll_grows, patchHere_grows, callHelper_grows]

theorem setPropHead_grows (pc : Nat) (d : Int) (hd : d.natAbs < 2 ^ 16) :
    Grows (setPropHead pc d) 50 := by
  unfold setPropHead
  grows_le [LI_icAddr_bind, loadStack_grows, genIcCheck_grows]

theorem genObjOp_grows (pc : Nat) (d : Int) (hd : d.natAbs < 2 ^ 16) :
    Grows (genObjOp pc d) 100 := by
  unfold genObjOp genSetProp
  grows_le [genGetProp_grows, setPropHead_grows, setPropTail_grows, storeStack_grows, stypeAt_grows,
    callHelper_grows]

set_option maxHeartbeats 2000000 in
theorem genInsn_grows (pc op : Nat) (d : Int) (hop : op < 256) (hd : d.natAbs < 2 ^ 16) :
    Grows (genInsn pc op d) 200 := by
  unfold genInsn; unfold_emit
  grows_le [LI_bv, convLocal_min, setPending_grows, loadStack_grows, storeStack_grows, stackOff_bind, LDX_grows, SDX_grows, boxInt_grows,
    deoptIf_grows, jumpToPc_grows, genCondJump_grows, callHelper_grows, jumpBack_grows, genGetElem_grows,
    genSetElem_grows, genGetLength_grows, genObjOp_grows, genBinop_grows, genUnop_grows, setPcMap_grows]

theorem clearPcMap_grows (a : Nat) : ∀ n, Grows (clearPcMap a n) 0
  | 0 => by unfold clearPcMap; grows_le
  | n + 1 => by unfold clearPcMap; grows_le [setPcMap_grows, clearPcMap_grows (a + 1) n]

theorem genStub_grows (pc : Nat) (hp : pc < 2 ^ 20) : Grows (genStub pc) 240 := ⟨fun i s hi => by
  unfold genStub
  simp only [exec_bind, exec_get, exec_read, exec_ite, exec_pure]
  split
  rotate_left
  · simp
  · have h1 := jumpFwd_grows.le i s hi
    generalize exec jumpFwd i s = r1 at h1
    have h2 := (patchAll_grows r1.2.guards).le i r1.2 hi
    generalize exec (patchAll r1.2.guards) i r1.2 = r2 at h2
    have h3 : (exec (stubN r2.2.spb (min (i.fc.depthAt pc - r2.2.spb).toNat NPOOL)) i r2.2).2.buf.length
        ≤ r2.2.buf.length + 216 := by
      by_cases h : (r2.2.spb : Int) < i.fc.depthAt pc
      · have := depthAt_abs i.fc pc
        have := (stubN_grows r2.2.spb (min (i.fc.depthAt pc - r2.2.spb).toNat NPOOL)
          (by simp only [NPOOL]; omega)).le i r2.2 hi
        simp only [NPOOL] at this ⊢; omega
      · rw [show min (i.fc.depthAt pc - r2.2.spb).toNat NPOOL = 0 by omega]; simp [stubN]
    generalize exec (stubN _ _) i r2.2 = r3 at h3
    have h4 := (LI_grows T0 pc (by omega)).le i r3.2 hi
    generalize exec (LI T0 pc) i r3.2 = r4 at h4
    have h5 := (LI_depth T1 i.fc pc).le i r4.2 hi
    generalize exec (LI T1 _) i r4.2 = r5 at h5
    have h6 := (jumpBack_grows r5.2.deoptExit).le i r5.2 hi
    generalize exec (jumpBack _) i r5.2 = r6 at h6
    have h7 := (patchHere_grows r1.1).le i r6.2 hi
    omega⟩

theorem virtKeep_grows (pc op : Nat) (d : Int) : Grows (virtKeep pc op d) 0 := by
  unfold virtKeep; grows_le [stypeAt_grows]

theorem genBody_grows (pc op : Nat) (d : Int) (hp : pc < 2 ^ 20) (hop : op < 256)
    (hd : d.natAbs < 2 ^ 16) : Grows (genBody pc op d) 872 := by
  unfold genBody
  grows_le [virtKeep_grows, flushBelow_depth, flushBelow_grows, snapN_grows, genInsn_grows, genStub_grows]

theorem checkOne_grows (l t : Nat) (hl : l ≤ 2 ^ 40) : Grows (checkOne l t) 30 := by
  unfold checkOne; unfold_emit
  grows_le [loadLocal_grows A0 (l : Int) (by omega), deoptIf_grows]

theorem checkN_grows (f : BitVec 64) : ∀ n l, l + n ≤ 2 ^ 40 → Grows (checkN f l n) (30 * n)
  | 0, _, _ => by unfold checkN; grows_le
  | n + 1, l, h => by
    unfold checkN
    grows_le [checkOne_grows l (factOf f l) (by omega), checkN_grows f n (l + 1) (by omega)]

theorem checkFacts_grows (f : BitVec 64) : Grows (checkFacts f) 480 := ⟨fun i s hi => by
  simp only [checkFacts, exec_bind, exec_read]
  have : nfact i ≤ 16 := by unfold nfact NFACT; omega
  have := (checkN_grows f (nfact i) 0 (by omega)).le i s hi
  omega⟩

theorem setHead_grows (pc : Nat) (v : Int) : Grows (setHead pc v) 0 := by unfold setHead; grows_le

theorem genStep_grows (pc : Nat) (hp : pc < 2 ^ 20) : Grows (genStep pc) 1400 := by
  unfold genStep
  grows_le [setPcMap_grows, clearPcMap_grows, forgetAll_grows, genBody_grows, checkFacts_grows, setHead_grows]

theorem genFrom_grows (L : Nat) (hL : L ≤ 2 ^ 20) : ∀ n pc, L - pc = n → Grows (genFrom L pc) (1400 * n)
  | n, pc, hn => by
    rw [genFrom]
    by_cases h : pc < L
    · rw [if_pos h]
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have := Grows.bind' (genStep_grows pc (by omega))
        (fun k => genFrom_grows L hL (L - (pc + k.1)) (pc + k.1) rfl |>.mono
          (Nat.mul_le_mul_left _ (show L - (pc + k.1) ≤ n' by have := k.2; omega)))
      exact this.mono (by omega)
    · rw [if_neg h]; exact (Grows.pure' _).mono (by omega)
termination_by n => n

theorem saveRegs_grows : ∀ i (rs : List Nat), Grows (saveRegs i rs) rs.length
  | _, [] => by unfold saveRegs; grows_le
  | i, r :: rs => by unfold saveRegs; unfold_emit; grows_le [saveRegs_grows (i + 1) rs]

theorem restoreRegs_grows : ∀ i (rs : List Nat), Grows (restoreRegs i rs) rs.length
  | _, [] => by unfold restoreRegs; grows_le
  | i, r :: rs => by unfold restoreRegs; unfold_emit; grows_le [restoreRegs_grows (i + 1) rs]

theorem genPrologue_grows : Grows genPrologue 100 := by
  unfold genPrologue; unfold_emit
  grows_le [saveRegs_grows, restoreRegs_grows, LI_bv, spillLocals_grows, fillLocals_grows]

theorem genFixups_grows : ∀ fs : List (Nat × Nat), Grows (genFixups fs) 0
  | [] => by unfold genFixups; grows_le
  | f :: fs => by unfold genFixups; grows_le [patchTo_grows, genFixups_grows fs]

theorem compile_size (i : JIn) (hn : i.fc.nlocals ≤ 65535) (hL : i.fc.len ≤ 2 ^ 20) :
    (compile i).buf.length ≤ 100 + 1400 * i.fc.len := by
  have e : compile i = (exec compileM i (initState i)).2 := rfl
  rw [e]; unfold compileM; simp only [exec_bind, exec_read, exec_get]
  have h1 := forgetAll_grows.le i (initState i) hn
  have h2 := genPrologue_grows.le i (exec forgetAll i (initState i)).2 hn
  have h3 := (genFrom_grows _ hL i.fc.len 0 (by omega)).le i
    (exec genPrologue i (exec forgetAll i (initState i)).snd).snd hn
  have h4 := (genFixups_grows (exec (genFrom i.fc.len 0) i (exec genPrologue i (exec forgetAll i (initState i)).snd).snd).snd.fix).le i
    (exec (genFrom i.fc.len 0) i (exec genPrologue i (exec forgetAll i (initState i)).snd).snd).snd hn
  have h0 : (initState i).buf.length = 0 := rfl
  omega

/-- The code of a well-formed function fits easily in the `int`-indexed buffer. -/
theorem compile_size_lt (i : JIn) (hn : i.fc.nlocals ≤ 65535) (hL : i.fc.len ≤ 65535) :
    4 * (compile i).buf.length < 2 ^ 31 := by
  have := compile_size i hn (by omega); omega

end SafeJIT.Jit
