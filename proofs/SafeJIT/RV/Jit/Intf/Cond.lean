import SafeJIT.Holds
import SafeJIT.RV.Jit.Intf.Ops

/-! The interface of `SafeJIT.Jit.Cond`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-!
# Conditional jumps and runtime helper calls in JIT code

The step proof of `JMP_IF_FALSE`/`JMP_IF_TRUE`: the condition is loaded from the stack, then
either guarded as a boolean (`S_BOOL`) or an int (`S_INT`), or passed to `rt_truthy`; the code
either falls through (with the condition popped and its type refined) or jumps to the target.
Also the guards `guardBool`/`guardInt` and calls of runtime helpers through the `helpers` table.
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## Conditional jumps -/

/-- The branch of `JMP_IF_FALSE`/`JMP_IF_TRUE` that skips the jump. -/
def cjF (op : Nat) : Nat := if op = Op.JMP_IF_TRUE then BEQ else BNE
theorem exec_CJ {pc op : Nat} {d : Int} {i : JIn} {s : JS} (hop : op = Op.JMP_IF_FALSE ∨ op = Op.JMP_IF_TRUE)
    (hfb : fbAt i pc ≠ 0) :
    exec (genInsn pc op d) i s = (0, (exec (genCondJump pc op d (i.fc.u16 (pc + 1))) i s).2) := by
  rcases hop with rfl | rfl <;>
  simp +decide [genInsn, exec_bind, exec_read, exec_map, hfb]
theorem exec_refine (k : Int) (t : Nat) (i : JIn) (s : JS) :
    (exec (refine k t) i s).2 = { s with
      stype := s.stype.set k.toNat t
      ltype := (if 0 ≤ s.ssrc.getD k.toNat (-1) then s.ltype.set (s.ssrc.getD k.toNat (-1)).toNat t
        else s.ltype) } := by
  simp only [refine, exec_bind]
  split <;> simp_all [exec_get, exec_modify] <;> intro h <;> omega
theorem exec_genCJ {pc op : Nat} {d : Int} {t : Nat} {i : JIn} {s : JS} (hk : SmallS i (d - 1)) :
    exec (genCondJump pc op d t) i s =
      if strategy i pc = S_BOOL ∨ s.stype.getD (d - 1).toNat 0 = AT_BOOL then
        exec (guardBool A0 (d - 1) >>= fun _ => jumpToPcUnless (cjF op) A0 S3 t) i
          { s with buf := s.buf ++ lsW i.fc.nlocals s A0 (d - 1) }
      else if strategy i pc = S_INT then
        exec (guardInt A0 (d - 1) >>= fun _ => jumpToPcUnless (cjF op) A0 ZERO t) i
          { s with buf := s.buf ++ lsW i.fc.nlocals s A0 (d - 1) }
      else
        exec (callHelper H_TRUTHY >>= fun _ => ANDI A0 A0 0xff >>= fun _ => jumpToPcUnless (cjF op) A0 ZERO t) i
          { s with buf := s.buf ++ lsW i.fc.nlocals s A0 (d - 1) } := by
  simp only [genCondJump, exec_bind, exec_read, exec_loadStack (show A0 < 32 by decide) i hk, stypeAt, cjF]
  repeat' split
  all_goals simp_all [exec_bind, exec_get]
/-! ## Calls into the runtime -/

/-- The entries of the `helpers` table of `safejit`. -/
def helperFn (h : Nat) : BitVec 64 :=
  [&rt_binop#64, &rt_unop#64, &rt_truthy#64, &rt_get_elem#64, &rt_set_elem#64, &rt_get_length#64,
   &rt_new_array#64, &rt_call#64, &rt_new_object#64, &rt_get_prop#64, &rt_set_prop#64].getD h 0
section
variable [G : EngineGS] [HG : HeapGS]

end

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}

theorem jCtx_rt : jCtx ε Φ ⊢ rtCtx ε.pm := by
  unfold jCtx; iintro ⟨-, -, -, H, -⟩; iexact H
open Std.Do in
/-- `callHelper h`: spill the register locals, load the address of the runtime function `h`
and call it. -/
spec_theorem wp_callHelper {h : Nat} (hh : h < 11) (hr : RegsOk ε x ls) (hls : ls.length = ε.i.fc.nlocals)
    (hs : StW s) (hc : CF ε.i q s (exec (callHelper h) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls st -∗
      ▷ (jResM ε Φ ls st -∗ WP (AExpr.run ⟨helperFn h, updX (updX x T0 (helperFn h)) RA
          (ipc ε.B (exec (callHelper h) ε.i s).2.buf.length), f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

end

/-! ## Guards -/

theorem exec_guardBool_triv {r : Nat} {k : Int} {i : JIn} {s : JS} (h : s.stype.getD k.toNat 0 = AT_BOOL) :
    exec (guardBool r k) i s = ((), s) := by
  simp only [List.getD_eq_getElem?_getD] at h
  simp [guardBool, exec_bind, exec_get, stypeAt, h]
theorem guardBool_eq {r : Nat} {k : Int} {i : JIn} {s : JS} (h : s.stype.getD k.toNat 0 ≠ AT_BOOL) :
    exec (guardBool r k) i s =
      exec (XOR T0 r S3 >>= fun _ => SLTIU T0 T0 2 >>= fun _ => deoptIf BEQ T0 ZERO >>= fun _ =>
        refine k AT_BOOL) i s := by
  simp only [List.getD_eq_getElem?_getD] at h
  simp [guardBool, exec_bind, exec_get, stypeAt, h]
@[simp] theorem refine_buf (k : Int) (t : Nat) (i : JIn) (s : JS) :
    (exec (refine k t) i s).2.buf = s.buf := by rw [exec_refine]
theorem Ext.guards_ne {s s' : JS} (h : Ext s s') (hg : s.guards ≠ []) : s'.guards ≠ [] := by
  intro e
  have := h.2.1
  simp only [snapE, e] at this
  exact hg (List.eq_nil_of_prefix_nil this)
open Std.Do in
theorem guardBool_guards {r : Nat} {k : Int} {i : JIn} {q : Nat} {s : JS} (h : s.stype.getD k.toNat 0 ≠ AT_BOOL)
    (hc : CF i q s (exec (guardBool r k) i s).2) : (exec (guardBool r k) i s).2.guards ≠ [] := by
  rw [guardBool_eq h] at hc ⊢
  simp only [exec_bind] at hc ⊢
  generalize (exec (SLTIU T0 T0 2) i (exec (XOR T0 r S3) i s).2).2 = s2 at hc ⊢
  rw [exec_refine]
  by_cases h64 : s2.guards.length = 64
  · exfalso; have := hc.1; simp [exec_refine, deoptIf, exec_bind, h64, fail] at this
  · rw [exec_deoptIf _ _ _ _ _ h64]; simp
section
variable [G : EngineGS]
variable {i : JIn} {q : Nat} {s : JS} {E : CoPset} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP}

open Std.Do in
/-- `guardBool r k` (for a value not known to be a boolean): deoptimize unless `x r` is one. -/
spec_theorem wp_guardBool {r : Nat} {k : Int} (h1 : r < 32) (hb : s.stype.getD k.toNat 0 ≠ AT_BOOL)
    (hx0 : x 0 = 0) (h3 : x S3 = V_FALSE) (hs : StW s) (hc : CF i q s (exec (guardBool r k) i s).2) :
    ⊢ codeAt B (compile i).buf -∗
      ▷ (if x r = V_TRUE ∨ x r = V_FALSE then
          WP (AExpr.run ⟨ipc B (exec (guardBool r k) i s).2.buf.length, updX x T0 1, f⟩) @ Stuckness.NotStuck; E {{ Φ }}
         else WP (AExpr.run ⟨ipc B q, updX x T0 0, f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}

end

/-- The checking part of `guardInt`. -/
def gIntChk (r : Nat) (k : Int) : JM Unit := do
  SRLI T0 r 48
  deoptIf BNE T0 S4
  refine k AT_INT
theorem guardInt_eq {r : Nat} {k : Int} {i : JIn} {s : JS} :
    exec (guardInt r k) i s =
      exec (SEXT_W r r) i (if s.stype.getD k.toNat 0 = AT_INT then s else (exec (gIntChk r k) i s).2) := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : s.stype[k.toNat]?.getD 0 = AT_INT <;>
    simp [guardInt, gIntChk, exec_bind, exec_get, stypeAt, h]
section
variable [G : EngineGS]
variable {i : JIn} {q : Nat} {s : JS} {E : CoPset} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP}

open Std.Do in
/-- `guardInt r k`: deoptimize unless `x r` is an int (when not statically known), then sign-extend. -/
spec_theorem wp_guardInt {r : Nat} {k : Int} (h1 : r < 32) (hT : r ≠ T0) (hs : StW s)
    (h4 : x S4 = BitVec.ofInt 64 TAG_INT) (hc : CF i q s (exec (guardInt r k) i s).2) :
    ⊢ codeAt B (compile i).buf -∗
      ▷ ((Iris.BI.BIBase.pure ((exec (guardInt r k) i s).2.guards ≠ []) -∗
            WP (AExpr.run ⟨ipc B q, updX x T0 (x r >>> BitVec.ofInt 6 (48 : Int)), f⟩)
              @ Stuckness.NotStuck; E {{ Φ }}) ∧
         (Iris.BI.BIBase.pure (s.stype.getD k.toNat 0 = AT_INT ∨ Sep.Bc.IsInt (x r)) -∗ WP (AExpr.run ⟨ipc B (exec (guardInt r k) i s).2.buf.length,
            updX (if s.stype.getD k.toNat 0 = AT_INT then x else updX x T0 (x r >>> BitVec.ofInt 6 (48 : Int)))
              r ((x r).extractLsb' 0 32 |>.signExtend 64), f⟩) @ Stuckness.NotStuck; E {{ Φ }})) -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}

end

/-! ## Refinement of the type of the popped stack top -/

theorem src_refine {s s' : JS} {ls st : List (BitVec 64)} {v : BitVec 64} (hS : s'.ssrc = s.ssrc)
    (h : SrcOk s ls (st ++ [v])) : SrcOk s' ls st := by
  intro k hk h0
  rw [hS] at h0 ⊢
  exact src_pop h k hk h0
theorem wit_refineS {s s' : JS} {ls st : List (BitVec 64)} {v : BitVec 64} {t : Nat}
    (hT : s'.stype = s.stype.set st.length t) :
    ∀ k v', st[k]? = some v' → Wit s ls (st ++ [v]) (s'.stype.getD k 0) v' ∨
      (s'.stype.getD k 0 = t ∧ v' = v) := by
  intro k v' h
  have hk : k < st.length := by
    rcases Nat.lt_or_ge k st.length with hk | hk
    · exact hk
    · rw [List.getElem?_eq_none hk] at h; cases h
  left
  rw [hT, show (s.stype.set st.length t).getD k 0 = s.stype.getD k 0 by
    simp [List.getD_eq_getElem?_getD, (Nat.ne_of_lt hk).symm]]
  exact wit_pop k v' h
theorem wit_refineL {s s' : JS} {ls st : List (BitVec 64)} {v : BitVec 64} {t : Nat}
    (hsrc : SrcOk s ls (st ++ [v]))
    (hL : s'.ltype = if 0 ≤ s.ssrc.getD st.length (-1) then
      s.ltype.set (s.ssrc.getD st.length (-1)).toNat t else s.ltype) :
    ∀ j v', ls[j]? = some v' → Wit s ls (st ++ [v]) (s'.ltype.getD j 0) v' ∨
      (s'.ltype.getD j 0 = t ∧ v' = v) := by
  intro j v' h
  rw [hL]
  split
  · rename_i h0
    by_cases hj : j = (s.ssrc.getD st.length (-1)).toNat
    · have e := hsrc st.length (by simp) h0
      rw [List.getElem?_concat_length, ← hj, h] at e
      cases e
      subst hj
      rcases getD_set_self s.ltype (s.ssrc.getD st.length (-1)).toNat t 0 with e | e <;> rw [e]
      · right; exact ⟨rfl, rfl⟩
      · left; left; rfl
    · rw [show (s.ltype.set (s.ssrc.getD st.length (-1)).toNat t).getD j 0 = s.ltype.getD j 0 by
        simp only [List.getD_eq_getElem?_getD] at hj ⊢; simp [Ne.symm hj]]
      left; right; right; exact ⟨j, h, rfl⟩
  · left; right; right; exact ⟨j, h, rfl⟩
section
variable [G : EngineGS] [HG : HeapGS]

/-- Pop the stack top `v`, refining its static type (and that of its source local) to `t`. -/
theorem tyOk_refine {s s' : JS} {ls st : List (BitVec 64)} {v : BitVec 64} {t : Nat}
    (hT : s'.stype = s.stype.set st.length t)
    (hL : s'.ltype = if 0 ≤ s.ssrc.getD st.length (-1) then
      s.ltype.set (s.ssrc.getD st.length (-1)).toNat t else s.ltype)
    (hS : s'.ssrc = s.ssrc) :
    tyOk (G := G) (HG := HG) s ls (st ++ [v]) ∗ tyV t v ⊢ tyOk s' ls st := by
  iintro ⟨#Ht, #Hv⟩
  ihave %hsrc := tyOk_src $$ Ht
  iapply (tyOk_mono t v (src_refine hS hsrc) (wit_refineS hT) (wit_refineL hsrc hL))
  iframe Ht Hv
end

/-! ## Calls of runtime helpers -/

section
variable [G : EngineGS] [HG : HeapGS]

theorem RegsOk.clob {ε : JEnv} {x x' : Nat → BitVec 64} {ls : List (BitVec 64)} (h : RegsOk ε x ls) (hc : Clobbers x x' callerSaved) :
    RegsOk ε x' ls := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hl⟩ := h
  have e : ∀ j, j ∉ callerSaved → x' j = x j := hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj hs hp => (e j hj).trans (h9 j hj hs hp), hl.agree e⟩ <;>
    (rw [e _ (by simp [callerSaved, SP, S1, S2, S3, S4, S5, S6, S7])]; assumption)
theorem RegsOk.ra {ε : JEnv} {x : Nat → BitVec 64} {ls : List (BitVec 64)} (h : RegsOk ε x ls) (v : BitVec 64) :
    RegsOk ε (updX x RA v) ls := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hl⟩ := h
  refine ⟨by rw [updX_ne _ _ _ _ (by decide), h0], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k hk hs hp => ?_,
    hl.agree' fun j hj => updX_ne _ _ _ _ (by rcases locReg_cases hj with e | e | e | e | e <;> rw [e] <;> decide)⟩ <;>
    (try rw [updX_ne _ _ _ _ (by decide)]) <;> try assumption
  rw [updX_ne _ _ _ _ (by rintro rfl; exact hs (by simp [savedRegs]))]; exact h9 k hk hs hp
end
theorem ipc_even {B : Addr} {n m : Nat} (h : TextPC (ipc B n)) :
    ipc B m &&& 18446744073709551614#64 = ipc B m := by
  have h4 := h.1
  simp only [ipc] at h4 ⊢
  rw [show BitVec.ofNat 64 (4 * n) = 4#64 * BitVec.ofNat 64 n by
      apply BitVec.eq_of_toNat_eq; simp [Nat.mul_mod]] at h4
  rw [show BitVec.ofNat 64 (4 * m) = 4#64 * BitVec.ofNat 64 m by
      apply BitVec.eq_of_toNat_eq; simp [Nat.mul_mod]]
  generalize BitVec.ofNat 64 n = a at h4; generalize BitVec.ofNat 64 m = b
  revert h4; bv_decide
theorem callHelper_len (h : Nat) (i : JIn) (s : JS) :
    (exec (callHelper h) i s).2.buf.length = s.buf.length + nlr i + 2 := by
  simp [callHelper, exec_bind, exec_spillLocals, LD_eq _ (show T0 < 32 by decide) (show S6 < 32 by decide),
    JALR_eq _ (show RA < 32 by decide) (show T0 < 32 by decide)]
  omega

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {q : Nat} {s : JS}

end

/-! ## The step of a conditional jump -/

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

/-- The frame after a conditional jump on `v` that the truthiness `b` of `v` takes. -/
def RCJ (ls st : List (BitVec 64)) (v : BitVec 64) (b : Bool) (ls' st' : List (BitVec 64)) : Prop :=
  ls' = ls ∧ st' = st ∧ Bc.Truthy v b

/-- The final jump of a conditional jump: fall through (with the condition popped) or jump. -/
spec_theorem wp_cjTail {F a b t : Nat} {RF RJ : List (BitVec 64) → List (BitVec 64) → Prop}
    (ha : a < 32) (hb : b < 32) (hF : BrF3 F) (hr : RegsOk ε x ls)
    (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals) (hd : ε.i.fc.depthAt t = st.length) (hs : StW s)
    {hd' : List Int} (hh : s.head = hd') (hc : CF ε.i q s (exec (jumpToPcUnless F a b t) ε.i s).2)
    (hRF : brCond F (x a) (x b) = true → RF ls st) (hRJ : brCond F (x a) (x b) = false → RJ ls st) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (jumpToPcUnless F a b t) ε.i s).2 st.length RF -∗ ▷ KJ ε Φ t hd' RJ -∗
      tyOk s ls st -∗ jRes ε Φ ls st -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

end

/-! ## Type states after guards -/

theorem deoptIf_types (F a b : Nat) (i : JIn) (s : JS) :
    (exec (deoptIf F a b) i s).2.stype = s.stype ∧ (exec (deoptIf F a b) i s).2.ssrc = s.ssrc ∧
    (exec (deoptIf F a b) i s).2.ltype = s.ltype := by
  by_cases h : s.guards.length = 64
  · simp [deoptIf, exec_bind, h, fail, exec_modify]
  · rw [exec_deoptIf _ _ _ _ _ h]; simp
/-- `s'` refines the type of the stack slot `k` (and of its source local) of `s` to `t`. -/
def Refined (s s' : JS) (k : Nat) (t : Nat) : Prop :=
  s'.stype = s.stype.set k t ∧
  s'.ltype = (if 0 ≤ s.ssrc.getD k (-1) then s.ltype.set (s.ssrc.getD k (-1)).toNat t else s.ltype) ∧
  s'.ssrc = s.ssrc
theorem guardBool_types {r : Nat} {k : Nat} {i : JIn} {s : JS} (h : s.stype.getD k 0 ≠ AT_BOOL) :
    Refined s (exec (guardBool r (k : Int)) i s).2 k AT_BOOL := by
  rw [guardBool_eq (by simpa using h)]
  simp only [exec_bind, exec_refine, XOR, SLTIU, exec_put, Int.toNat_natCast]
  obtain ⟨e1, e2, e3⟩ := deoptIf_types BEQ T0 ZERO i
    { s with buf := s.buf ++ [encR 0 S3 r 4 T0 0x33] ++ [encI 2 T0 3 T0 0x13] }
  refine ⟨?_, ?_, ?_⟩ <;> simp only [e1, e2, e3]
theorem guardInt_types {r : Nat} {k : Nat} {i : JIn} {s : JS} (h : s.stype.getD k 0 ≠ AT_INT) :
    Refined s (exec (guardInt r (k : Int)) i s).2 k AT_INT := by
  rw [guardInt_eq, if_neg (by simpa using h)]
  simp only [gIntChk, exec_bind, exec_refine, SEXT_W, ADDIW, SRLI, exec_put, Int.toNat_natCast]
  obtain ⟨e1, e2, e3⟩ := deoptIf_types BNE T0 S4 i { s with buf := s.buf ++ [encI 48 r 5 T0 0x13] }
  refine ⟨?_, ?_, ?_⟩ <;> simp only [e1, e2, e3]
theorem guardInt_types_triv {r : Nat} {k : Nat} {i : JIn} {s : JS} (h : s.stype.getD k 0 = AT_INT) :
    (exec (guardInt r (k : Int)) i s).2.stype = s.stype ∧ (exec (guardInt r (k : Int)) i s).2.ssrc = s.ssrc ∧
    (exec (guardInt r (k : Int)) i s).2.ltype = s.ltype := by
  rw [guardInt_eq, if_pos (by simpa using h)]
  simp [SEXT_W, ADDIW, exec_put]
section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

theorem tyOk_refined {s s' : JS} {ls st : List (BitVec 64)} {v : BitVec 64} {t : Nat}
    (h : Refined s s' st.length t) :
    tyOk (G := G) (HG := HG) s ls (st ++ [v]) ∗ tyV t v ⊢ tyOk s' ls st :=
  tyOk_refine h.1 h.2.1 h.2.2
end

theorem callHelper_types (h : Nat) (i : JIn) (s : JS) :
    (exec (callHelper h) i s).2.stype = s.stype ∧ (exec (callHelper h) i s).2.ssrc = s.ssrc ∧
    (exec (callHelper h) i s).2.ltype = s.ltype := by
  simp [callHelper, exec_bind, exec_spillLocals, LD, JALR, exec_put]
section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

end

section
open Std.Do

end

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}

open Std.Do in
/-- `JMP_IF_FALSE t`/`JMP_IF_TRUE t` (with feedback). The condition may be pending (only if the
instruction is compiled virtually, i.e. with a fast strategy); the rest of the stack is not. -/
spec_theorem wp_CJ {op : Nat} {v : BitVec 64} (hop : op = Op.JMP_IF_FALSE ∨ op = Op.JMP_IF_TRUE)
    (hfb : fbAt ε.i pc ≠ 0) (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hd : ε.i.fc.depthAt (ε.i.fc.u16 (pc + 1)) = st.length) (hms : st.length < ε.i.fc.maxStack) (hs : StW s)
    (hpb : st.length ≤ s.pb) (hvf : s.virt = false → st.length + 1 ≤ s.pb)
    (hvs : s.virt = true → strategy ε.i pc = S_BOOL ∨ strategy ε.i pc = S_INT ∨
      s.stype.getD st.length 0 = AT_BOOL)
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [v]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KDP ε Φ q (exec (genInsn pc op (st ++ [v]).length) ε.i s).2 s ls (st ++ [v]) -∗
      KF ε Φ (exec (genInsn pc op (st ++ [v]).length) ε.i s).2 st.length
        (RCJ ls st v (!decide (op = Op.JMP_IF_TRUE))) -∗
      ▷ KJ ε Φ (ε.i.fc.u16 (pc + 1)) s.head (RCJ ls st v (decide (op = Op.JMP_IF_TRUE))) -∗ tyOk s ls (st ++ [v]) -∗
      jResP ε Φ s.pkind s.parg s.pb x ls (st ++ [v]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

end

end SafeJIT.Jit
