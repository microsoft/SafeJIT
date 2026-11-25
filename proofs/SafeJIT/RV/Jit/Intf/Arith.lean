import SafeJIT.Holds
import SafeJIT.RV.Jit.Intf.Cond

/-! The interface of `SafeJIT.Jit.Arith`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-!
# Arithmetic in JIT code

Calls of the runtime functions `rt_binop`/`rt_unop` (which use the world and native stack) and
the step proofs of the binary and unary operators.
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## Calls of runtime functions that use the world -/

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

/-- The usual continuation of a runtime function using `W` words of native stack. -/
abbrev rtK (x f : Nat → BitVec 64) (W nj : Nat) (Φ : Byte → IP) (P : BitVec 64 → Prop) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FKeep f f'⌝ -∗ □ valOk (x' 10) -∗ ⌜P (x' 10)⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * W)) W -∗ rtWorld -∗ joinSt nj -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
theorem jCtx_sp : jCtx ε Φ ⊢ ⌜(ε.x0 SP).toNat % 16 = 0 ∧ 8 * (jeW + vcW ε.nj (ε.d + 1)) ≤ (ε.x0 SP).toNat ∧
    ε.nj ≤ 1000 ∧ ε.x0 3 = gpAddr⌝ := by
  unfold jCtx; iintro ⟨%h, -⟩; ipureintro
  exact ⟨h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
theorem jCtx_Φ1 : jCtx ε Φ ⊢ □ Φ 1 := by
  unfold jCtx; iintro ⟨-, -, -, -, #H, -⟩; iexact H
/-- A call of the runtime helper `h`, whose specification uses `W` words of native stack and
the world and returns a valid value; `Q` are its preconditions on the arguments. -/
spec_theorem wp_rtCall {h W : Nat} {Q : IP} {P : BitVec 64 → Prop} [Persistent Q] (hh : h < 11)
    (hW : W ≤ jeW - 14 + vcW ε.nj (ε.d + 1))
    (hspec : ∀ y g, y 0 = 0 → y 3 = gpAddr → (y 2).toNat % 16 = 0 → 8 * W ≤ (y 2).toNat →
      y 10 = x 10 → y 11 = x 11 → y 12 = x 12 → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ Q -∗ slots (y 2 - BitVec.ofNat 64 (8 * W)) W -∗ rtWorld -∗
        joinSt ε.nj -∗ rtK y g W ε.nj Φ P -∗ WP (AExpr.run ⟨helperFn h, y, g⟩) {{ Φ }})
    (hr : RegsOk ε x ls) (hls : ls.length = ε.i.fc.nlocals) (hs : StW s)
    (hc : CF ε.i q s (exec (callHelper h) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ Q -∗ jRes ε Φ ls st -∗
      ▷ (∀ x' f', ⌜RegsOk ε x' ls ∧ FKeep f f' ∧ P (x' A0)⌝ -∗ □ valOk (x' A0) -∗ jRes ε Φ ls st -∗
        WP (AExpr.run ⟨ipc ε.B (exec (callHelper h) ε.i s).2.buf.length, x', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

end

/-! ## The generic paths of `genBinop` and `genUnop` (calling the runtime) -/

/-- `genInsn` fuses the comparison at `pc` with the conditional jump after it. -/
def binFused (i : JIn) (pc op : Nat) : Prop :=
  isCompare op ∧ pc + 1 < i.fc.len ∧ (i.fc.byte (pc + 1) = Op.JMP_IF_FALSE ∨ i.fc.byte (pc + 1) = Op.JMP_IF_TRUE) ∧
    i.tgts.getD (pc + 1) 0 = 0
theorem exec_BinN {pc op : Nat} {d : Int} {i : JIn} {s : JS} (hb : isBinop op) (hfb : fbAt i pc ≠ 0)
    (hn : ¬ binFused i pc op) : exec (genInsn pc op d) i s = (0, (exec (genBinop pc op d none) i s).2) := by
  unfold binFused at hn
  unfold isBinop at hb; simp only [Sep.Op.ADD, Sep.Op.SNE, decide_eq_true_eq] at hb
  obtain ⟨hb1, hb2⟩ := hb
  have h : op = 8 ∨ op = 9 ∨ op = 10 ∨ op = 11 ∨ op = 12 ∨ op = 13 ∨ op = 14 ∨ op = 15 ∨ op = 16 ∨ op = 17 ∨ op = 18 ∨ op = 19 ∨ op = 20 ∨ op = 21 ∨ op = 22 ∨ op = 23 ∨ op = 24 ∨ op = 25 ∨ op = 26 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all +decide [genInsn, exec_bind, exec_read, exec_map, opSize, opArgBytes]
theorem exec_BinF {pc op : Nat} {d : Int} {i : JIn} {s : JS} (hb : isBinop op) (hfb : fbAt i pc ≠ 0)
    (hu : binFused i pc op) : exec (genInsn pc op d) i s =
      (1 + opArgBytes (i.fc.byte (pc + 1)), { (exec (genBinop pc op d (some (i.fc.byte (pc + 1), i.fc.u16 (pc + 2)))) i s).2 with
        pcMap := (exec (genBinop pc op d (some (i.fc.byte (pc + 1), i.fc.u16 (pc + 2)))) i s).2.pcMap.set (pc + 1) (-1) }) := by
  unfold binFused at hu
  unfold isBinop at hb; simp only [Sep.Op.ADD, Sep.Op.SNE, decide_eq_true_eq] at hb
  obtain ⟨hb1, hb2⟩ := hb
  have h : op = 8 ∨ op = 9 ∨ op = 10 ∨ op = 11 ∨ op = 12 ∨ op = 13 ∨ op = 14 ∨ op = 15 ∨ op = 16 ∨ op = 17 ∨ op = 18 ∨ op = 19 ∨ op = 20 ∨ op = 21 ∨ op = 22 ∨ op = 23 ∨ op = 24 ∨ op = 25 ∨ op = 26 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all +decide [genInsn, exec_bind, exec_read, exec_map, opSize, opArgBytes]
theorem exec_Un {pc op : Nat} {d : Int} {i : JIn} {s : JS} (h1 : 27 ≤ op) (h2 : op ≤ 32) (hfb : fbAt i pc ≠ 0) :
    exec (genInsn pc op d) i s = (0, (exec (genUnop pc op d) i s).2) := by
  have h : op = 27 ∨ op = 28 ∨ op = 29 ∨ op = 30 ∨ op = 31 ∨ op = 32 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all +decide [genInsn, exec_bind, exec_read, exec_map]
section
open Std.Do

end

theorem callHelper_virt (h : Nat) (i : JIn) (s : JS) : (exec (callHelper h) i s).2.virt = s.virt := by
  simp [callHelper, exec_bind, exec_spillLocals, LD, JALR, exec_put]
theorem exec_storeStackM {rs : Nat} (h1 : rs < 32) (k : Int) (t : Nat) {i : JIn} {s : JS} (hv : s.virt = false)
    (o1 : -2 ^ 63 ≤ ((i.fc.nlocals : Int) + k) * 8) (o2 : ((i.fc.nlocals : Int) + k) * 8 < 2 ^ 63) :
    exec (storeStack rs k t) i s = ((), { s with
      buf := s.buf ++ sdxCode rs S1 (((i.fc.nlocals : Int) + k) * 8),
      stype := s.stype.set k.toNat t, ssrc := s.ssrc.set k.toNat (-1) }) := by
  simp [storeStack, exec_bind, stackOff_exec, hv, exec_SDX h1 (show S1 < 32 by decide) _ o1 o2, exec_modify]
section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

theorem KF_pcMap (p : List Int) (n : Nat) (R : List (BitVec 64) → List (BitVec 64) → Prop) :
    KF ε Φ { s with pcMap := p } n R = KF ε Φ s n R := rfl
/-- A binary operator compiled to a call of `rt_binop` (no feedback-based strategy). -/
spec_theorem wp_BinGN {pc op : Nat} {a b : BitVec 64} (hb : isBinop op) (hfb : fbAt ε.i pc ≠ 0)
    (hn : ¬ binFused ε.i pc op) (h1 : strategy ε.i pc ≠ S_INT) (h2 : strategy ε.i pc ≠ S_DOUBLE)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals) (hvf : s.virt = false)
    (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 (st.length + 1) (RRes ls st (Bc.BinRes op a b)) -∗
      tyOk s ls (st ++ [a, b]) -∗ jRes ε Φ ls (st ++ [a, b]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

/-- A comparison compiled to a call of `rt_binop`, fused with the following conditional jump. -/
spec_theorem wp_BinGF {pc op : Nat} {a b : BitVec 64} (hb : isBinop op) (hfb : fbAt ε.i pc ≠ 0)
    (hu : binFused ε.i pc op) (h1 : strategy ε.i pc ≠ S_INT) (h2 : strategy ε.i pc ≠ S_DOUBLE)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals) (hvf : s.virt = false)
    (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hd : ε.i.fc.depthAt (ε.i.fc.u16 (pc + 2)) = st.length) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 st.length
        (RCmp op a b (!decide (ε.i.fc.byte (pc + 1) = Sep.Op.JMP_IF_TRUE)) ls st) -∗
      ▷ KJ ε Φ (ε.i.fc.u16 (pc + 2)) s.head (RCmp op a b (decide (ε.i.fc.byte (pc + 1) = Sep.Op.JMP_IF_TRUE)) ls st) -∗
      tyOk s ls (st ++ [a, b]) -∗ jRes ε Φ ls (st ++ [a, b]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

/-- A unary operator compiled to a call of `rt_unop` (no feedback-based strategy). -/
spec_theorem wp_UnG {pc op : Nat} {a : BitVec 64} (ho1 : 27 ≤ op) (ho2 : op ≤ 32) (hfb : fbAt ε.i pc ≠ 0)
    (h1 : strategy ε.i pc ≠ S_INT) (h2 : strategy ε.i pc ≠ S_BOOL) (h3 : strategy ε.i pc ≠ S_DOUBLE)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals) (hvf : s.virt = false)
    (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [a]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc op (st ++ [a]).length) ε.i s).2 (st.length + 1) (RRes ls st (Bc.UnRes op a)) -∗
      tyOk s ls (st ++ [a]) -∗ jRes ε Φ ls (st ++ [a]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

end

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)}

/-- Borrow `W` words of native stack below `sp`, the runtime's world and the join state. -/
theorem jResM_rt {W : Nat} (hW : W ≤ jeW - 14 + vcW ε.nj (ε.d + 1)) :
    jResM ε Φ ls st ⊢ slots (ε.x0 SP - 112 - BitVec.ofNat 64 (8 * W)) W ∗ rtWorld ∗ joinSt ε.nj ∗
      (slots (ε.x0 SP - 112 - BitVec.ofNat 64 (8 * W)) W -∗ rtWorld -∗ joinSt ε.nj -∗ jResM ε Φ ls st) := by
  unfold jResM jStk
  iintro ⟨%hN, Hw, Hs, F0, F8, F16, F24, Hv, Hsl, ⟨HW, HG, HJ, HD⟩, HK⟩
  generalize hM : jeW - 14 + vcW ε.nj (ε.d + 1) = M at hW ⊢
  have e : M = (M - W) + W := by omega
  rw [e]
  ihave ⟨Hs1, Hs2⟩ := (slots_split (b := ε.x0 SP - 112 - BitVec.ofNat 64 (8 * W)) (M - W) W (by
    rw [show 8 * (M - W + W) = 8 * (M - W) + 8 * W by omega, BitVec.ofNat_add]; bv_omega)).1 $$ Hs
  iframe
  iintro Hs2 HW HJ
  isplitl []; · ipureintro; exact hN
  iframe
  isplitl [Hs1 Hs2]
  · iapply (slots_split (b := ε.x0 SP - 112 - BitVec.ofNat 64 (8 * W)) (M - W) W (by
      rw [show 8 * (M - W + W) = 8 * (M - W) + 8 * W by omega, BitVec.ofNat_add]; bv_omega)).2
    iframe
  isplitl [HW]; · iexact HW
  isplitl [HG]; · iexact HG
  isplitl [HJ]; · iexact HJ
  iexact HD

end

end SafeJIT.Jit
