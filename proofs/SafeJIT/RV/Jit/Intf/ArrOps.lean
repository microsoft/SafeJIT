import SafeJIT.Holds
import SafeJIT.RV.Jit.Intf.UnOps

/-! The interface of `SafeJIT.Jit.ArrOps`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-!
# JIT code for the array operations

`GET_ELEM`, `SET_ELEM` and `GET_LENGTH`, with the `S_ARRAY` strategy (guarded inline accesses) or
calls of the runtime.
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## `guardArray` -/

def gaTag (r : Nat) : JM Unit :=
  SRLI T0 r 48 >>= fun _ => ADDI T1 S4 (TAG_OBJ - TAG_INT) >>= fun _ => deoptIf BNE T0 T1
def gaMask (r : Nat) : JM Unit := SLLI r r 16 >>= fun _ => SRLI r r 16
def gaTy (r : Nat) (k : Int) : JM Unit :=
  LWU T0 r AR_TYPE >>= fun _ => ADDI T1 ZERO OBJ_ARRAY >>= fun _ => deoptIf BNE T0 T1 >>= fun _ =>
    refine k AT_ARRAY
theorem stype_SLLI (a b : Nat) (c : Int) (i : JIn) (s : JS) : (exec (SLLI a b c) i s).2.stype = s.stype := by
  simp [SLLI, exec_put]
theorem stype_SRLI (a b : Nat) (c : Int) (i : JIn) (s : JS) : (exec (SRLI a b c) i s).2.stype = s.stype := by
  simp [SRLI, exec_put]
theorem stype_ADDI (a b : Nat) (c : Int) (i : JIn) (s : JS) : (exec (ADDI a b c) i s).2.stype = s.stype := by
  simp [ADDI, exec_put]
theorem stype_deoptIf (F a b : Nat) (i : JIn) (s : JS) : (exec (deoptIf F a b) i s).2.stype = s.stype :=
  (deoptIf_types F a b i s).1
theorem guardArray_eq {r : Nat} {k : Int} {i : JIn} {s : JS} :
    exec (guardArray r k) i s = if s.stype.getD k.toNat 0 = AT_ARRAY then exec (gaMask r) i s
      else exec (gaTag r >>= fun _ => gaMask r >>= fun _ => gaTy r k) i s := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : s.stype[k.toNat]?.getD 0 = AT_ARRAY
  · simp [guardArray, gaMask, exec_bind, exec_get, stypeAt, h, SLLI, SRLI, exec_put]
  · simp [guardArray, gaTag, gaMask, gaTy, exec_bind, exec_get, stypeAt, h, stype_SLLI, stype_SRLI,
      stype_ADDI, stype_deoptIf]
theorem ty_SLLI (a b : Nat) (c : Int) (i : JIn) (s : JS) :
    (exec (SLLI a b c) i s).2.ssrc = s.ssrc ∧ (exec (SLLI a b c) i s).2.ltype = s.ltype := by
  simp [SLLI, exec_put]
theorem ty_SRLI (a b : Nat) (c : Int) (i : JIn) (s : JS) :
    (exec (SRLI a b c) i s).2.ssrc = s.ssrc ∧ (exec (SRLI a b c) i s).2.ltype = s.ltype := by
  simp [SRLI, exec_put]
theorem ty_ADDI (a b : Nat) (c : Int) (i : JIn) (s : JS) :
    (exec (ADDI a b c) i s).2.ssrc = s.ssrc ∧ (exec (ADDI a b c) i s).2.ltype = s.ltype := by
  simp [ADDI, exec_put]
theorem ty_LWU (a b : Nat) (c : Int) (i : JIn) (s : JS) :
    (exec (LWU a b c) i s).2.stype = s.stype ∧
    (exec (LWU a b c) i s).2.ssrc = s.ssrc ∧ (exec (LWU a b c) i s).2.ltype = s.ltype := by
  simp [LWU, exec_put]
theorem guardArray_types {r : Nat} {k : Nat} {i : JIn} {s : JS} (h : s.stype.getD k 0 ≠ AT_ARRAY) :
    Refined s (exec (guardArray r (k : Int)) i s).2 k AT_ARRAY := by
  rw [guardArray_eq, if_neg (by simpa using h)]
  simp only [gaTag, gaMask, gaTy, exec_bind, exec_refine, Int.toNat_natCast, stype_SLLI, stype_SRLI,
    stype_ADDI, stype_deoptIf, (ty_SLLI _ _ _ _ _).1, (ty_SLLI _ _ _ _ _).2, (ty_SRLI _ _ _ _ _).1,
    (ty_SRLI _ _ _ _ _).2, (ty_ADDI _ _ _ _ _).1, (ty_ADDI _ _ _ _ _).2, (ty_LWU _ _ _ _ _).1,
    (ty_LWU _ _ _ _ _).2.1, (ty_LWU _ _ _ _ _).2.2, (deoptIf_types _ _ _ _ _).2.1,
    (deoptIf_types _ _ _ _ _).2.2]
  exact ⟨rfl, rfl, rfl⟩
theorem guardArray_types_triv {r : Nat} {k : Nat} {i : JIn} {s : JS} (h : s.stype.getD k 0 = AT_ARRAY) :
    (exec (guardArray r (k : Int)) i s).2.stype = s.stype ∧ (exec (guardArray r (k : Int)) i s).2.ssrc = s.ssrc ∧
    (exec (guardArray r (k : Int)) i s).2.ltype = s.ltype := by
  rw [guardArray_eq, if_pos (by simpa using h)]
  simp [gaMask, SLLI, SRLI, exec_bind, exec_put]
theorem guardArray_ssrc (r k : Nat) (i : JIn) (s : JS) :
    (exec (guardArray r (k : Int)) i s).2.ssrc = s.ssrc := by
  by_cases h : s.stype.getD k 0 = AT_ARRAY
  · exact (guardArray_types_triv (r := r) (i := i) h).2.1
  · exact (guardArray_types (r := r) (i := i) h).2.2

theorem preg_nT01 (k : Nat) : preg k ≠ T0 ∧ preg k ≠ T1 :=
  ⟨fun h => absurd (h ▸ preg_mem k) (by decide), fun h => absurd (h ▸ preg_mem k) (by decide)⟩

theorem pk_LWU (rd b : Nat) (o : Int) : PK (LWU rd b o) := by unfold LWU; pk_tac

theorem pk_guardArray (r : Nat) (k : Int) : PK (guardArray r k) := by
  unfold guardArray stypeAt SRLI ADDI SLLI LWU; pk_tac

section
open Std.Do

end

section
variable [G : EngineGS]
variable {i : JIn} {q : Nat} {s : JS} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP}

end

section
variable [G : EngineGS] [HG : HeapGS]
variable {i : JIn} {q : Nat} {s : JS} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP}

end

theorem deoptIf_guards' {F a b : Nat} {i : JIn} {q : Nat} {s : JS}
    (hc : CF i q s (exec (deoptIf F a b) i s).2) : (exec (deoptIf F a b) i s).2.guards ≠ [] := by
  by_cases hg : s.guards.length = 64
  · exfalso; have := hc.1; simp [SafeJIT.Jit.deoptIf, exec_bind, hg, fail] at this
  · rw [exec_deoptIf _ _ _ _ _ hg]; simp
section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {q : Nat} {s : JS} {ls st : List (BitVec 64)}

/-- `guardArray r k`: deoptimize unless `x r` is an array (when not statically known), and strip
its tag. -/
spec_theorem wp_guardArray {r : Nat} {k : Int} (h1 : r < 32) (hrc : r ∈ callerSaved) (hr0 : r ≠ 0)
    (hT0 : r ≠ T0) (hT1 : r ≠ T1) (hr : RegsOk ε x ls) (hs : StW s)
    (hc : CF ε.i q s (exec (guardArray r k) ε.i s).2) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ □ valOk (x r) -∗ □ tyV (s.stype.getD k.toNat 0) (x r) -∗ rtWorld -∗
      ((∀ x', ⌜RegsOk ε x' ls ∧ (exec (guardArray r k) ε.i s).2.guards ≠ [] ∧
            ∀ j, j ≠ r → j ≠ T0 → j ≠ T1 → x' j = x j⌝ -∗ rtWorld -∗
          WP (AExpr.run ⟨ipc ε.B q, x', f⟩) {{ Φ }}) ∧
       (∀ x', ⌜RegsOk ε x' ls ∧ x' r = x r &&& ptrMask ∧ ∀ j, j ≠ r → j ≠ T0 → j ≠ T1 → x' j = x j⌝ -∗
          □ arrV (x r) -∗ rtWorld -∗
          WP (AExpr.run ⟨ipc ε.B (exec (guardArray r k) ε.i s).2.buf.length, x', f⟩) {{ Φ }})) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

end

/-! ## `GET_LENGTH` -/

def glG (k : Int) : JM Unit := callHelper H_GET_LENGTH >>= fun _ => storeStack A0 k AT_UNKNOWN
def glB (k : Int) : JM Unit := boxInt A3 >>= fun _ => storeStack A3 k AT_INT
def glT (k : Int) : JM Unit := LWU A3 A0 AR_LEN >>= fun _ => glB k
def glA (k : Int) : JM Unit := guardArray A0 k >>= fun _ => glT k
theorem exec_GL {pc : Nat} {d : Int} {i : JIn} {s : JS} (hfb : fbAt i pc ≠ 0) :
    exec (genInsn pc Sep.Op.GET_LENGTH d) i s = (0, (exec (genGetLength pc d) i s).2) := by
  simp_all +decide [genInsn, exec_bind, exec_read, exec_map]
theorem exec_genGetLength {pc k : Nat} {d : Int} {i : JIn} {s : JS} (hd : d = (k : Int) + 1)
    (hn : i.fc.nlocals + k + 1 < 2 ^ 40) :
    exec (genGetLength pc d) i s = exec (if strategy i pc = S_ARRAY then glA k else glG k) i
      { s with buf := s.buf ++ lsW i.fc.nlocals s A0 k } := by
  subst hd
  have e1 : (k : Int) + 1 - 1 = k := by omega
  simp only [genGetLength, exec_bind, exec_read, e1,
    exec_loadStack (show A0 < 32 by decide) i (show SmallS i (k : Int) by unfold SmallS; omega)]
  by_cases h : strategy i pc = S_ARRAY
  · simp [h, glA, glT, glB, exec_bind]
  · simp [h, glG, exec_bind]
section
open Std.Do
end

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

end

section
open Std.Do
end

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

/-- `tyV AT_ARRAY` of an array. -/
theorem tyV_arr {v : BitVec 64} : arrV v ⊢ tyV (G := G) (HG := HG) AT_ARRAY v := by
  unfold tyV; simp only [if_true]; iintro #H; isplitl; · iexact H
  ipureintro; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
/-- The type facts after `guardArray` on the top of the stack, which holds the array `v`. -/
theorem tyOk_guardArray {r : Nat} {i : JIn} {v : BitVec 64} :
    tyOk (G := G) (HG := HG) s ls (st ++ [v]) ∗ arrV v ⊢ tyOk (exec (guardArray r (st.length : Int)) i s).2 ls st := by
  iintro ⟨#Ht, #Ha⟩
  by_cases h : s.stype.getD st.length 0 = AT_ARRAY
  · obtain ⟨e1, e2, e3⟩ := guardArray_types_triv (r := r) (i := i) h
    iapply (tyOk_congr e1 e2 e3)
    iapply tyOk_pop $$ Ht
  · iapply (tyOk_refined (guardArray_types (r := r) (i := i) h))
    isplitl []; · iexact Ht
    iapply tyV_arr $$ Ha
end

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

/-- `GET_LENGTH` with the `S_ARRAY` strategy (on the virtual stack). -/
spec_theorem wp_GL {pc : Nat} {a : BitVec 64} (hfb : fbAt ε.i pc ≠ 0) (hA : strategy ε.i pc = S_ARRAY)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hs : StW s) (hV : VOk ε.i s (st.length + 1))
    (hc : CF ε.i q s (exec (genInsn pc Sep.Op.GET_LENGTH (st ++ [a]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KDP ε Φ q (exec (genInsn pc Sep.Op.GET_LENGTH (st ++ [a]).length) ε.i s).2 s ls (st ++ [a]) -∗
      KFP ε Φ (exec (genInsn pc Sep.Op.GET_LENGTH (st ++ [a]).length) ε.i s).2 (st.length + 1) (RAny ls st) -∗
      tyOk s ls (st ++ [a]) -∗ jResP ε Φ s.pkind s.parg s.pb x ls (st ++ [a]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

/-- `GET_LENGTH` compiled to a call of `rt_get_length`. -/
spec_theorem wp_GLG {pc : Nat} {a : BitVec 64} (hfb : fbAt ε.i pc ≠ 0) (hA : strategy ε.i pc ≠ S_ARRAY)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals) (hvf : s.virt = false)
    (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc Sep.Op.GET_LENGTH (st ++ [a]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc Sep.Op.GET_LENGTH (st ++ [a]).length) ε.i s).2 (st.length + 1) (RAny ls st) -∗
      tyOk s ls (st ++ [a]) -∗ jRes ε Φ ls (st ++ [a]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

end

end SafeJIT.Jit
