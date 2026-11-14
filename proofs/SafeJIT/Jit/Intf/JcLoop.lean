import SafeJIT.Holds
import SafeJIT.Jit.TyLen
import SafeJIT.Jit.Intf.ForgetAllBin
import SafeJIT.Jit.Intf.JcBinop

/-! The interface of `SafeJIT.Jit.JcLoop`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `jit_compile`: the deopt stub and the main loop. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem halfsBytes_split (hs : List (BitVec 16)) (k : Nat) (h : k < hs.length) :
    halfsBytes hs = halfsBytes (hs.take k) ++ bytesOf 2 hs[k] ++ halfsBytes (hs.drop (k + 1)) := by
  have e := List.take_append_drop k hs
  rw [List.drop_eq_getElem_cons h] at e
  conv => lhs; rw [← e]
  simp only [halfsBytes, List.flatMap_append, List.flatMap_cons, List.append_assoc]
theorem halfsBytes_length (hs : List (BitVec 16)) : (halfsBytes hs).length = 2 * hs.length := by
  induction hs with
  | nil => rfl
  | cons h t ih =>
    simp only [halfsBytes, List.flatMap_cons, List.length_append, bytesOf_length] at *
    rw [ih]; simp; omega
theorem sext16_nonneg (v : BitVec 16) (h : 0 ≤ v.toInt) :
    BitVec.signExtend 64 v = BitVec.ofNat 64 v.toInt.toNat := by
  have hm : v.msb = false := by
    rcases hb : v.msb with _ | _
    · rfl
    · rw [BitVec.toInt_eq_msb_cond, hb] at h; simp at h; have := v.isLt; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toInt_eq_msb_cond, hm]; simp
/-- The registers at the join `40006a28` (after the stub, `s3` is gone). -/
structure JcQ (x y : Nat → BitVec 64) (S fp : Addr) (pc nx : Nat) : Prop where
  r0 : y 0 = 0
  r2 : y 2 = S
  r3 : y 3 = gpAddr
  r8 : y 8 = fp
  r9 : y 9 = BitVec.ofNat 64 (4 * pc)
  r20 : y 20 = &op_operand_bytes#64
  r21 : y 21 = fbMask
  r22 : y 22 = 41#64
  r25 : y 25 = BitVec.ofNat 64 pc
  r26 : y 26 = 18446744073709551615#64
  r18 : y 18 = BitVec.ofNat 64 nx
  ro : ∀ j, j ∉ callerSaved → j ∉ jcSaved → y j = x j
theorem JcQ.upd {x y : Nat → BitVec 64} {S fp : Addr} {pc nx : Nat} (h : JcQ x y S fp pc nx) {r : Nat}
    (v : BitVec 64) (hr : r ∈ [1, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 19, 23, 24, 27, 28, 29, 30, 31]) :
    JcQ x (updX y r v) S fp pc nx := by
  have hn : ∀ j ∈ [0, 2, 3, 8, 9, 18, 20, 21, 22, 25, 26], j ≠ r := by
    simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have e : ∀ j ∈ [0, 2, 3, 8, 9, 18, 20, 21, 22, 25, 26], updX y r v j = y j := fun j hj => by
    simp [updX, hn j hj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e 0 (by decide)]; exact h.r0
  · rw [e 2 (by decide)]; exact h.r2
  · rw [e 3 (by decide)]; exact h.r3
  · rw [e 8 (by decide)]; exact h.r8
  · rw [e 9 (by decide)]; exact h.r9
  · rw [e 20 (by decide)]; exact h.r20
  · rw [e 21 (by decide)]; exact h.r21
  · rw [e 22 (by decide)]; exact h.r22
  · rw [e 25 (by decide)]; exact h.r25
  · rw [e 26 (by decide)]; exact h.r26
  · rw [e 18 (by decide)]; exact h.r18
  · intro j h1 h2
    have : j ≠ r := by
      rintro rfl; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [callerSaved, jcSaved]
    simp [updX, this]; exact h.ro j h1 h2
macro "jcq" : tactic => `(tactic| (repeat (apply JcQ.upd <;> try decide)))
/-- `pc_map` after `clearPcMap a n`. -/
def clrL : Nat → Nat → List Int → List Int
  | _, 0, P => P
  | a, n + 1, P => clrL (a + 1) n (P.set a (-1))
theorem exec_clearPcMap (a n : Nat) (i : JIn) (s : JS) :
    exec (clearPcMap a n) i s = ((), { s with pcMap := clrL a n s.pcMap }) := by
  induction n generalizing a s with
  | zero => rfl
  | succ n ih => simp only [clearPcMap, exec_bind, exec_setPcMap, ih]; rfl
theorem clrL_length (a n : Nat) (P : List Int) : (clrL a n P).length = P.length := by
  induction n generalizing a P with
  | zero => rfl
  | succ n ih => simp [clrL, ih]
/-- The registers at the loop head `4000694c` (about to compile the instruction at `pc`). -/
structure JcH (x y : Nat → BitVec 64) (S fp : Addr) (pc : Nat) : Prop where
  r0 : y 0 = 0
  r2 : y 2 = S
  r3 : y 3 = gpAddr
  r8 : y 8 = fp
  r20 : y 20 = &op_operand_bytes#64
  r21 : y 21 = fbMask
  r22 : y 22 = 41#64
  r25 : y 25 = BitVec.ofNat 64 pc
  r26 : y 26 = 18446744073709551615#64
  ro : ∀ j, j ∉ callerSaved → j ∉ jcSaved → y j = x j
def jhFree : List Nat := [1, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 27, 28, 29, 30, 31]
theorem JcH.upd {x y : Nat → BitVec 64} {S fp : Addr} {pc : Nat} (h : JcH x y S fp pc) {r : Nat}
    (v : BitVec 64) (hr : r ∈ jhFree) : JcH x (updX y r v) S fp pc := by
  have hn : ∀ j ∈ [0, 2, 3, 8, 20, 21, 22, 25, 26], j ≠ r :=
    (show ∀ r ∈ jhFree, ∀ j ∈ [0, 2, 3, 8, 20, 21, 22, 25, 26], j ≠ r by decide) r hr
  have e : ∀ j ∈ [0, 2, 3, 8, 20, 21, 22, 25, 26], updX y r v j = y j := fun j hj => by
    simp [updX, hn j hj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e 0 (by decide)]; exact h.r0
  · rw [e 2 (by decide)]; exact h.r2
  · rw [e 3 (by decide)]; exact h.r3
  · rw [e 8 (by decide)]; exact h.r8
  · rw [e 20 (by decide)]; exact h.r20
  · rw [e 21 (by decide)]; exact h.r21
  · rw [e 22 (by decide)]; exact h.r22
  · rw [e 25 (by decide)]; exact h.r25
  · rw [e 26 (by decide)]; exact h.r26
  · intro j h1 h2
    have : j ≠ r := by
      rintro rfl
      rcases (show ∀ r ∈ jhFree, r ∈ callerSaved ∨ r ∈ jcSaved by decide) j hr with h | h <;> contradiction
    simp [updX, this]; exact h.ro j h1 h2
theorem JcH.setpc {x y : Nat → BitVec 64} {S fp : Addr} {pc : Nat} (h : JcH x y S fp pc) (n : Nat) :
    JcH x (updX y 25 (BitVec.ofNat 64 n)) S fp n := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [updX]
  all_goals first
    | exact h.r0 | exact h.r2 | exact h.r3 | exact h.r8 | exact h.r20 | exact h.r21 | exact h.r22
    | exact h.r26 | skip
  intro j h1 h2
  have : j ≠ 25 := by rintro rfl; exact h2 (by decide)
  simp [this]; exact h.ro j h1 h2
theorem JcH.agree {x y y' : Nat → BitVec 64} {S fp : Addr} {pc : Nat} (h : JcH x y S fp pc) {r : Nat}
    (hr : r ∈ jhFree) (e : ∀ j, j ≠ r → y' j = y j) : JcH x y' S fp pc := by
  have : y' = updX y r (y' r) := funext fun j => by
    by_cases hj : j = r
    · subst hj; have : j ≠ 0 := by rintro rfl; exact absurd hr (by decide)
      simp [updX, this]
    · simp [updX, hj, e j hj]
  rw [this]; exact h.upd _ hr
macro "jch" : tactic => `(tactic| (repeat (apply JcH.upd <;> try decide)))
variable [G : EngineGS]

theorem halfs_elem {dq : DFrac} {p : Perm} (hs : List (BitVec 16)) (k : Nat) (a : Addr) (h : k < hs.length) :
    bytesQ a dq p (halfsBytes hs) ⊢ ptsN (a + BitVec.ofNat 64 (2 * k)) dq p 2 hs[k] := by
  have hl : (halfsBytes (hs.take k)).length = 2 * k := by rw [halfsBytes_length]; simp; omega
  rw [halfsBytes_split hs k h, List.append_assoc]
  iintro H
  ihave ⟨-, H2⟩ := (bytesQ_append _ _ a).1 $$ H
  ihave ⟨H2, -⟩ := (bytesQ_append _ _ _).1 $$ H2
  rw [hl, ← ptsN_eq_bytes]
  iexact H2
theorem code_upd0 (ws : List W) (b : Addr) (i : Nat) (hi : i < ws.length) :
    bytesAt b rwPerm (codeBytes ws) ⊢
      ptsN (b + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 ws[i] ∗
      (∀ w : W, ptsN (b + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 w -∗
        bytesAt b rwPerm (codeBytes (ws.set i w))) := by
  have := code_upd ws [] b i hi
  simp only [List.append_nil] at this
  exact this
/-- `40006a70`: the loop test, `pc < fn->len`. -/
spec_theorem jc_test {x y f : Nat → BitVec 64} {Φ : Byte → IP} {S fp : Addr} {fi : FnInfo} {pc : Nat}
    (h : JcH x y S fp pc) (hpc : pc < 2 ^ 31) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ fnRo fp fi -∗
      (∀ y', ⌜JcH x y' S fp pc⌝ -∗
        WP (AExpr.run ⟨if pc < fi.fc.len then &jit_compile+0x288#64 else &jit_compile+0x3b0#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x3a8#64, y, f⟩) {{ Φ }}

theorem gbW_pm {os : OS} {j fp sp : Addr} {dq : DFrac} {s : JS} {P : List Int} :
    gbW os j fp dq sp s ⊢ gbW os j fp dq sp { s with pcMap := P } := .rfl
omit G in
theorem TL.genStep_exec (pc : Nat) (i : JIn) (s : JS) (h : TL i s) : TL i (exec (genStep pc) i s).2 := by
  have := TL.genStep_spec pc i s h
  simpa [exec, Std.Do.wp, Std.Do.Triple] using this
/-- After the code of an instruction (`jcK`'s target): the stub (if any guards), `pc_map` clearing and the
loop test. -/
spec_theorem jc_post {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc nx : Nat} {t : JS}
    (h : JcP x y S fp pc nx) (hfc : i.fc = fi.fc) (hpn : pc < nx) (hnl : nx ≤ fi.fc.len)
    (hpl : t.pcMap.length = fi.fc.len) (hw : StW t) (hd : 0 ≤ fi.fc.depthAt pc)
    (hl : t.buf.length + 7 < 2 ^ 28) (hde : t.deoptExit < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fi.fbP fb t -∗
      (∀ y', ⌜JcH x y' S fp nx⌝ -∗
        jcW os S fp fi.fbP fb (exec (clearPcMap (pc + 1) (nx - pc - 1)) i (exec (genStub pc) i t).2).2 -∗
        WP (AExpr.run ⟨if nx < fi.fc.len then &jit_compile+0x288#64 else &jit_compile+0x3b0#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨if t.guards.length = 0 then &jit_compile+0x364#64 else &jit_compile+0x870#64, y, f⟩) {{ Φ }}

end SafeJIT.Jit
