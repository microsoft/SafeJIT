import SafeJIT.Holds
import SafeJIT.RV.Jit.Intf.ArrOps

/-! The interface of `SafeJIT.Jit.ArrElem`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-!
# JIT code for `GET_ELEM` and `SET_ELEM`

With the `S_ARRAY` strategy: guards, a bounds check and an inline access; otherwise calls of the
runtime.
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## The element address -/

def aiD : JM Unit := LD T0 A0 AR_DATA >>= fun _ => SLLI A1 A1 3 >>= fun _ => ADD T0 T0 A1
/-- The bounds check and the address of element `A1` of the array `A0` (untagged), into `T0`. -/
def arrIdx : JM Unit :=
  LWU T0 A0 AR_LEN >>= fun _ => SLLI A1 A1 32 >>= fun _ => SRLI A1 A1 32 >>= fun _ =>
    deoptIf BGEU A1 T0 >>= fun _ => aiD
section
open Std.Do
theorem arrIdx_spec (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ arrIdx ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold arrIdx aiD; mvcgen
end

theorem shl3_ofNat (u : BitVec 64) : u <<< BitVec.ofInt 6 (3:Int) = BitVec.ofNat 64 (8 * u.toNat) := by
  rw [show BitVec.ofInt 6 (3:Int) = 3#6 by decide]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega
section
variable [G : EngineGS]
variable {i : JIn} {q : Nat} {s : JS} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP}

spec_theorem wp_arrIdx {p dd : Addr} {n : Nat} (hn : n < 2 ^ 28) (hp : x A0 = p)
    (hal : p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat < 2 ^ 47) (hs : StW s) (hc : CF i q s (exec arrIdx i s).2) :
    ⊢ codeAt B (compile i).buf -∗ ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 dd -∗
      (ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗ ptsN (p + 16#64) (.own 1) rwPerm 8 dd -∗
        ((∀ y, ⌜(exec arrIdx i s).2.guards ≠ [] ∧ ∀ r, r ≠ T0 → r ≠ A1 → y r = x r⌝ -∗
            WP (AExpr.run ⟨ipc B q, y, f⟩) {{ Φ }}) ∧
         (∀ y (j : Nat), ⌜j < n ∧ y T0 = dd + BitVec.ofNat 64 (8 * j) ∧ ∀ r, r ≠ T0 → r ≠ A1 → y r = x r⌝ -∗
            WP (AExpr.run ⟨ipc B (exec arrIdx i s).2.buf.length, y, f⟩) {{ Φ }}))) -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) {{ Φ }}

end

theorem preg_nA1 (k : Nat) : preg k ≠ A1 := fun h => absurd (h ▸ preg_mem k) (by decide)

theorem preg_nA2 (k : Nat) : preg k ≠ A2 := fun h => absurd (h ▸ preg_mem k) (by decide)

theorem pk_arrIdx : PK arrIdx := by unfold arrIdx aiD LWU SLLI SRLI LD ADD; pk_tac
theorem pk_LD (rd b : Nat) (o : Int) : PK (LD rd b o) := by unfold LD; pk_tac

theorem ne_T0A1 {j : Nat} (h : j ∉ callerSaved) : j ≠ T0 ∧ j ≠ A1 :=
  ⟨fun e => h (e ▸ by decide), fun e => h (e ▸ by decide)⟩
/-! ## `GET_ELEM` -/

def geG (k : Int) : JM Unit := callHelper H_GET_ELEM >>= fun _ => storeStack A0 k AT_UNKNOWN
def geL (k : Int) : JM Unit := LD A3 T0 0 >>= fun _ => storeStack A3 k AT_UNKNOWN
def geT (k : Int) : JM Unit := arrIdx >>= fun _ => geL k
def geI (ka ki : Int) : JM Unit := guardInt A1 ki >>= fun _ => geT ka
def geA (ka ki : Int) : JM Unit := guardArray A0 ka >>= fun _ => geI ka ki
theorem exec_GE {pc : Nat} {d : Int} {i : JIn} {s : JS} (hfb : fbAt i pc ≠ 0) :
    exec (genInsn pc Sep.Op.GET_ELEM d) i s = (0, (exec (genGetElem pc d) i s).2) := by
  simp_all +decide [genInsn, exec_bind, exec_read, exec_map]
theorem exec_genGetElem {pc k : Nat} {d : Int} {i : JIn} {s : JS} (hd : d = (k : Int) + 2)
    (hn : i.fc.nlocals + k + 2 < 2 ^ 40) :
    exec (genGetElem pc d) i s = exec (if strategy i pc = S_ARRAY then geA k ((k : Int) + 1) else geG k) i
      { s with buf := s.buf ++ lsW i.fc.nlocals s A0 k ++ lsW i.fc.nlocals s A1 ((k : Int) + 1) } := by
  subst hd
  have e1 : (k : Int) + 2 - 2 = k := by omega
  have e2 : (k : Int) + 2 - 1 = (k : Int) + 1 := by omega
  simp only [genGetElem, exec_bind, exec_read, e1, e2,
    exec_loadStack (show A0 < 32 by decide) i (show SmallS i (k : Int) by unfold SmallS; omega),
    exec_loadStack (show A1 < 32 by decide) i (show SmallS i ((k : Int) + 1) by unfold SmallS; omega), lsW_buf]
  by_cases h : strategy i pc = S_ARRAY
  · simp [h, geA, geI, geT, geL, arrIdx, aiD, exec_bind]
  · simp [h, geG, exec_bind]
section
open Std.Do
end

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

end

theorem gA_ext (k : Int) (i : JIn) {s : JS} (h : StW s) : Ext s (exec (guardArray A0 k) i s).2 :=
  ext_exec (fun σ => guardArray_spec A0 k σ) i h
theorem gI_ext (k : Int) (i : JIn) {s : JS} (h : StW s) : Ext s (exec (guardInt A1 k) i s).2 :=
  ext_exec (fun σ => guardInt_spec A1 k σ) i h
theorem arrIdx_ext (i : JIn) {s : JS} (h : StW s) : Ext s (exec arrIdx i s).2 := ext_exec arrIdx_spec i h
theorem arrIdx_types (i : JIn) (s : JS) :
    (exec arrIdx i s).2.stype = s.stype ∧ (exec arrIdx i s).2.ssrc = s.ssrc ∧ (exec arrIdx i s).2.ltype = s.ltype := by
  simp [arrIdx, aiD, exec_bind, LWU, SLLI, SRLI, LD, ADD, exec_put, (deoptIf_types _ _ _ _ _).1,
    (deoptIf_types _ _ _ _ _).2.1, (deoptIf_types _ _ _ _ _).2.2]
section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

end

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

/-- `GET_ELEM` with the `S_ARRAY` strategy (on the virtual stack). -/
spec_theorem wp_GE {pc : Nat} {a b : BitVec 64} (hfb : fbAt ε.i pc ≠ 0) (hA : strategy ε.i pc = S_ARRAY)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hs : StW s) (hV : VOk ε.i s (st.length + 2))
    (hc : CF ε.i q s (exec (genInsn pc Sep.Op.GET_ELEM (st ++ [a, b]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KDP ε Φ q (exec (genInsn pc Sep.Op.GET_ELEM (st ++ [a, b]).length) ε.i s).2 s ls (st ++ [a, b]) -∗
      KFP ε Φ (exec (genInsn pc Sep.Op.GET_ELEM (st ++ [a, b]).length) ε.i s).2 (st.length + 1) (RAny ls st) -∗
      tyOk s ls (st ++ [a, b]) -∗ jResP ε Φ s.pkind s.parg s.pb x ls (st ++ [a, b]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

/-- `GET_ELEM` compiled to a call of `rt_get_elem`. -/
spec_theorem wp_GEG {pc : Nat} {a b : BitVec 64} (hfb : fbAt ε.i pc ≠ 0) (hA : strategy ε.i pc ≠ S_ARRAY)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals) (hvf : s.virt = false)
    (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc Sep.Op.GET_ELEM (st ++ [a, b]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc Sep.Op.GET_ELEM (st ++ [a, b]).length) ε.i s).2 (st.length + 1) (RAny ls st) -∗
      tyOk s ls (st ++ [a, b]) -∗ jRes ε Φ ls (st ++ [a, b]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

end

end SafeJIT.Jit
