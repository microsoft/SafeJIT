import SafeJIT.Holds
import SafeJIT.RV.Jit.Intf.ArrElem

/-! The interface of `SafeJIT.Jit.ArrSet`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-!
# JIT code for `SET_ELEM`
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def seG (k : Int) (t : Nat) : JM Unit := callHelper H_SET_ELEM >>= fun _ => storeStack A0 k t
def seL (k : Int) (t : Nat) : JM Unit := SD A2 T0 0 >>= fun _ => storeStack A2 k t
def seT (k : Int) (t : Nat) : JM Unit := arrIdx >>= fun _ => seL k t
def seI (ka ki : Int) (t : Nat) : JM Unit := guardInt A1 ki >>= fun _ => seT ka t
def seA (ka ki : Int) (t : Nat) : JM Unit := guardArray A0 ka >>= fun _ => seI ka ki t
theorem exec_SE {pc : Nat} {d : Int} {i : JIn} {s : JS} (hfb : fbAt i pc ≠ 0) :
    exec (genInsn pc Sep.Op.SET_ELEM d) i s = (0, (exec (genSetElem pc d) i s).2) := by
  simp_all +decide [genInsn, exec_bind, exec_read, exec_map]
theorem exec_genSetElem {pc k : Nat} {d : Int} {i : JIn} {s : JS} (hd : d = (k : Int) + 3)
    (hn : i.fc.nlocals + k + 3 < 2 ^ 40) :
    exec (genSetElem pc d) i s = exec (if strategy i pc = S_ARRAY
        then seA k ((k : Int) + 1) (s.stype.getD (k + 2) 0) else seG k (s.stype.getD (k + 2) 0)) i
      { s with buf := (s.buf ++ lsW i.fc.nlocals s A0 k ++ lsW i.fc.nlocals s A1 ((k : Int) + 1) ++
          lsW i.fc.nlocals s A2 ((k : Int) + 2)) } := by
  subst hd
  have e1 : (k : Int) + 3 - 3 = k := by omega
  have e2 : (k : Int) + 3 - 2 = (k : Int) + 1 := by omega
  have e3 : (k : Int) + 3 - 1 = (k : Int) + 2 := by omega
  have e4 : ((k : Int) + 2).toNat = k + 2 := by omega
  simp only [genSetElem, exec_bind, exec_read, e1, e2, e3, stypeAt, exec_get, e4,
    exec_loadStack (show A0 < 32 by decide) i (show SmallS i (k : Int) by unfold SmallS; omega),
    exec_loadStack (show A1 < 32 by decide) i (show SmallS i ((k : Int) + 1) by unfold SmallS; omega),
    exec_loadStack (show A2 < 32 by decide) i (show SmallS i ((k : Int) + 2) by unfold SmallS; omega), lsW_buf]
  by_cases h : strategy i pc = S_ARRAY
  · simp [h, seA, seI, seT, seL, arrIdx, aiD, exec_bind, exec_pure]
  · simp [h, seG, exec_bind, exec_pure]
theorem pk_SD (rs b : Nat) (o : Int) : PK (SD rs b o) := by unfold SD; pk_tac

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

/-- `SET_ELEM` with the `S_ARRAY` strategy (on the virtual stack). -/
spec_theorem wp_SE {pc : Nat} {a b v : BitVec 64} (hfb : fbAt ε.i pc ≠ 0) (hA : strategy ε.i pc = S_ARRAY)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 3 ≤ ε.i.fc.maxStack) (hs : StW s) (hV : VOk ε.i s (st.length + 3))
    (hc : CF ε.i q s (exec (genInsn pc Sep.Op.SET_ELEM (st ++ [a, b, v]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KDP ε Φ q (exec (genInsn pc Sep.Op.SET_ELEM (st ++ [a, b, v]).length) ε.i s).2 s ls (st ++ [a, b, v]) -∗
      KFP ε Φ (exec (genInsn pc Sep.Op.SET_ELEM (st ++ [a, b, v]).length) ε.i s).2 (st.length + 1) (RPush ls st [v]) -∗
      tyOk s ls (st ++ [a, b, v]) -∗ jResP ε Φ s.pkind s.parg s.pb x ls (st ++ [a, b, v]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

/-- `SET_ELEM` compiled to a call of `rt_set_elem`. -/
spec_theorem wp_SEG {pc : Nat} {a b v : BitVec 64} (hfb : fbAt ε.i pc ≠ 0) (hA : strategy ε.i pc ≠ S_ARRAY)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals) (hvf : s.virt = false)
    (hms : st.length + 3 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc Sep.Op.SET_ELEM (st ++ [a, b, v]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc Sep.Op.SET_ELEM (st ++ [a, b, v]).length) ε.i s).2 (st.length + 1) (RPush ls st [v]) -∗
      tyOk s ls (st ++ [a, b, v]) -∗ jRes ε Φ ls (st ++ [a, b, v]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

end

end SafeJIT.Jit
