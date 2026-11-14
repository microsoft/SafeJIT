import SafeJIT.Holds
import SafeJIT.Jit.Intf.ObjRt

/-! The interface of `SafeJIT.Jit.PropRt`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-!
# JIT code for `GET_PROP` and `SET_PROP`
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep

open Iris Iris.BI Iris.ProgramLogic Iris.Std Std SafeJIT.Image

section
variable [G : EngineGS]
variable {E : CoPset} {B : Addr} {C : List W} {n : Nat} {x f : Nat → BitVec 64} {Φ : Byte → IP}

end

section
variable [G : EngineGS] [HG : HeapGS]

end

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

set_option hygiene false in
/-- The `GET_PROP` miss after opening the object. -/
macro "gp_miss" : tactic => `(tactic| (
  ihave HW := Hcl $$ [Hcap Hsh Hdp Hm]
  · iexists sh, ns, vs; isplitl [Hcap Hsh Hdp Hm]
    · iexists cap, d, rest; iframe; ipureintro; exact hc
    isplit
    · iexact Hsa
    · iexact Hvs
  icases K with ⟨K, -⟩
  iapply K $$ %_ %(fun j h1 h2 h3 => by simp [updX, h1, h2, h3]) [Hi0 Hi1 Hi2 Hi3] HW
  unfold icCell; iexists w0, w1, w3; iframe; iexact Hok))
set_option hygiene false in
macro "gpc " k:num : tactic => `(tactic| (rw [hS $k (by decide)]; first | decide | (simp only [Int.natCast_add, Int.add_sub_add_left]; decide)))
end

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

/-- `GET_PROP` on the stack `st ++ [v]`. -/
spec_theorem wp_GP {pc : Nat} {v : BitVec 64} (hop : ε.i.fc.byte pc = 43) (hd : 0 ≤ ε.i.fc.depthAt pc)
    (hr : RegsOk ε x) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc 43 (st ++ [v]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc 43 (st ++ [v]).length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls (st ++ [v]) -∗ jRes ε Φ ls (st ++ [v]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

end

set_option hygiene false in
macro "spc " k:num : tactic => `(tactic| (rw [hS $k (by decide)]; first | decide | (simp only [Int.natCast_add, Int.add_sub_add_left]; decide)))
section
variable [G : EngineGS] [HG : HeapGS]
variable {x f : Nat → BitVec 64} {Φ : Byte → IP}

set_option hygiene false in
/-- The `SET_PROP` miss after opening the object. -/
macro "sp_miss" : tactic => `(tactic| (
  ihave HW := Hcl $$ [Hcap Hsh Hdp Hm]
  · iexists sh, ns, vs; isplitl [Hcap Hsh Hdp Hm]
    · iexists cap, d, rest; iframe; ipureintro; exact hc
    isplit
    · iexact Hsa
    · iexact Hvs
  icases K with ⟨K, -⟩
  iapply K $$ %_ %(fun j h1 h2 h3 => by simp [updX, h1, h2, h3]) [Hi0 Hi1 Hi2 Hi3] HW
  unfold icCell; iexists w0, w1, w3; iframe; iexact Hok))
end

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

/-- `SET_PROP` on the stack `st ++ [o, w]`. -/
spec_theorem wp_SP {pc : Nat} {o w : BitVec 64} (hop : ε.i.fc.byte pc = 44) (hd : 0 ≤ ε.i.fc.depthAt pc)
    (hr : RegsOk ε x) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc 44 (st ++ [o, w]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc 44 (st ++ [o, w]).length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls (st ++ [o, w]) -∗ jRes ε Φ ls (st ++ [o, w]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

end
end SafeJIT.Jit
