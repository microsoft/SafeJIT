import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.InterpArr
import SafeJIT.RV.Jit.Intf.IntOps

/-! The interface of `SafeJIT.Jit.NewArr`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-!
# JIT code for `NEW_ARRAY`
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
open Std.Do
end

theorem li_ext (rd : Nat) (v : Int) (i : JIn) {s : JS} (h : StW s) : Ext s (exec (LI rd v) i s).2 :=
  ext_exec (fun σ => LI_spec rd v σ) i h
theorem ch_ext (h : Nat) (i : JIn) {s : JS} (hs : StW s) : Ext s (exec (callHelper h) i s).2 :=
  ext_exec (fun σ => callHelper_spec h σ) i hs
theorem ty_LI (rd : Nat) (v : Int) (i : JIn) (s : JS) (h1 : rd < 32) (o1 : -2 ^ 63 ≤ v) (o2 : v < 2 ^ 63) :
    (exec (LI rd v) i s).2.stype = s.stype ∧
    (exec (LI rd v) i s).2.ssrc = s.ssrc ∧ (exec (LI rd v) i s).2.ltype = s.ltype := by
  rw [exec_LI h1 v o1 o2]; simp
section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

/-- A call of the runtime helper `h` whose specification takes the (not necessarily persistent)
resources `Q` and returns `Q2`, using `W` words of native stack and the world. -/
spec_theorem wp_rtCallG {h W : Nat} {Q : IP} {Q2 : (Nat → BitVec 64) → IP} (hh : h < 11)
    (hW : W ≤ jeW - 14 + vcW ε.nj (ε.d + 1))
    (hspec : ∀ y, y 0 = 0 → y 3 = gpAddr → (y 2).toNat % 16 = 0 → 8 * W ≤ (y 2).toNat →
      y 10 = x 10 → y 11 = x 11 → y 12 = x 12 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ Q -∗ slots (y 2 - BitVec.ofNat 64 (8 * W)) W -∗ rtWorld -∗
        (∀ x', ⌜Clobbers y x' callerSaved⌝ -∗ Q2 x' -∗ slots (y 2 - BitVec.ofNat 64 (8 * W)) W -∗ rtWorld -∗
          WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨helperFn h, y, f⟩) {{ Φ }})
    (hr : RegsOk ε x ls) (hls : ls.length = ε.i.fc.nlocals) (hs : StW s)
    (hc : CF ε.i q s (exec (callHelper h) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls st -∗
      ▷ (jResM ε Φ ls st ==∗ Q ∗ slots (ε.x0 SP - 112 - BitVec.ofNat 64 (8 * W)) W ∗ rtWorld ∗ joinSt ε.nj ∗
        (∀ x', ⌜RegsOk ε x' ls⌝ -∗ Q2 x' -∗ slots (ε.x0 SP - 112 - BitVec.ofNat 64 (8 * W)) W -∗ rtWorld -∗
          joinSt ε.nj -∗ WP (AExpr.run ⟨ipc ε.B (exec (callHelper h) ε.i s).2.buf.length, x', f⟩) {{ Φ }})) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

/-- `jRes_frame` that also borrows `W` words of native stack, the world and the join state. -/
theorem jResM_frameRt {W : Nat} (hW : W ≤ jeW - 14 + vcW ε.nj (ε.d + 1)) :
    jResM ε Φ ls st ⊢ ⌜ls.length + st.length ≤ ε.N⌝ ∗ vstk ε.a (ls ++ st) ∗
      slots (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (ε.N - (ls.length + st.length)) ∗
      slots (ε.x0 SP - 112 - BitVec.ofNat 64 (8 * W)) W ∗ rtWorld ∗ joinSt ε.nj ∗
      (∀ ls' st', ⌜ls'.length + st'.length ≤ ε.N⌝ -∗ vstk ε.a (ls' ++ st') -∗
        slots (ε.a + BitVec.ofNat 64 (8 * (ls'.length + st'.length))) (ε.N - (ls'.length + st'.length)) -∗
        slots (ε.x0 SP - 112 - BitVec.ofNat 64 (8 * W)) W -∗ rtWorld -∗ joinSt ε.nj -∗
        jResM ε Φ ls' st') := by
  unfold jResM jStk
  iintro ⟨%hN, Hw, Hs, F0, F8, F16, F24, Hv, Hsl, ⟨HW, HG, HJ, HD⟩, HK⟩
  generalize hM : jeW - 14 + vcW ε.nj (ε.d + 1) = M at hW ⊢
  have e : M = (M - W) + W := by omega
  rw [e]
  ihave ⟨Hs1, Hs2⟩ := (slots_split (b := ε.x0 SP - 112 - BitVec.ofNat 64 (8 * W)) (M - W) W (by
    rw [show 8 * (M - W + W) = 8 * (M - W) + 8 * W by omega, BitVec.ofNat_add]; bv_omega)).1 $$ Hs
  isplitl []; · ipureintro; exact hN
  iframe Hv Hsl Hs2 HW HJ
  iintro %ls' %st' %h' Hv Hsl Hs2 HW HJ
  isplitl []; · ipureintro; exact h'
  iframe
  isplitl [Hs1 Hs2]
  · iapply (slots_split (b := ε.x0 SP - 112 - BitVec.ofNat 64 (8 * W)) (M - W) W (by
      rw [show 8 * (M - W + W) = 8 * (M - W) + 8 * W by omega, BitVec.ofNat_add]; bv_omega)).2
    iframe
  isplitl [HW]; · iexact HW
  isplitl [HG]; · iexact HG
  isplitl [HJ]; · iexact HJ
  iexact HD

theorem tyOk_drop {s : JS} {ls : List (BitVec 64)} : ∀ {st : List (BitVec 64)} (es : List (BitVec 64)),
    tyOk (G := G) (HG := HG) s ls (st ++ es) ⊢ tyOk s ls st
  | st, [] => by simp only [List.append_nil]; exact .rfl
  | st, e :: es => by
    rw [show st ++ e :: es = (st ++ [e]) ++ es by simp]
    exact (tyOk_drop es).trans tyOk_pop
/-- `NEW_ARRAY n` on the stack `st ++ es` with `es.length = n`. -/
spec_theorem wp_NA {pc : Nat} {es : List (BitVec 64)} (hu : ε.i.fc.u16 (pc + 1) = es.length)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + es.length ≤ ε.i.fc.maxStack) (hms1 : st.length + 1 ≤ ε.i.fc.maxStack) (hs : StW s) (hvf : s.virt = false)
    (hc : CF ε.i q s (exec (genInsn pc Sep.Op.NEW_ARRAY (st ++ es).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc Sep.Op.NEW_ARRAY (st ++ es).length) ε.i s).2 (st.length + 1) (RAny ls st) -∗
      tyOk s ls (st ++ es) -∗ jRes ε Φ ls (st ++ es) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

end

end SafeJIT.Jit
