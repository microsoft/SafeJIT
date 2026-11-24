import SafeJIT.Holds
import SafeJIT.RV.Jit.Intf.ObjRt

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

def gpH : List W := [0x3055293#32, 0x3a0313#32, 73568867#32, 0x1051293#32, 0x102d293#32, 0x2e303#32,
  0x400693#32, 47388771#32, 0x82b303#32, 0x5b683#32, 47387235#32, 0x85b683#32, 433763#32, 0x145e683#32,
  0x102b283#32, 0x369693#32, 0xd282b3#32, 0x2b503#32]

def gpW (n : Nat) : List W :=
  gpH ++ encJ (((3 + n : Nat) : Int) * 4) 0 :: spillCode 0 n ++ [0x48b3283#32, 0x280e7#32]

theorem retJ_111 (off : Int) : retJ 111#32 off = encJ off 0 := by
  simp only [retJ, encJ]; generalize BitVec.ofInt 21 off = b; unfold W; bv_decide

def spH : List W := [0x3055293#32, 0x3a0313#32, 73569891#32, 0x1051293#32, 0x102d293#32, 0x2e303#32,
  0x400693#32, 47389795#32, 0x82b303#32, 0x5b683#32, 47388259#32, 0x145e683#32, 0x102b303#32, 0x369693#32,
  0xd30333#32, 0xc33023#32, 0x85b683#32, 427107#32, 0xd2b423#32, 0x60513#32]

def spW (n : Nat) : List W :=
  spH ++ encJ (((3 + n : Nat) : Int) * 4) 0 :: spillCode 0 n ++ [0x50b3283#32, 0x280e7#32]

theorem spW_split (n : Nat) : spW n = (spH ++ [encJ (((3 + n : Nat) : Int) * 4) 0]) ++ (spillCode 0 n ++
    [(Instr.ld (rg T0) (rg S6) (BitVec.ofInt 12 ((H_SET_PROP * 8 : Nat) : Int))).encode,
     (Instr.jalr (rg RA) (rg T0) (BitVec.ofInt 12 0)).encode]) := by
  have e1 : (Instr.ld (rg T0) (rg S6) (BitVec.ofInt 12 ((H_SET_PROP * 8 : Nat) : Int))).encode = 0x50b3283#32 := by decide
  have e2 : (Instr.jalr (rg RA) (rg T0) (BitVec.ofInt 12 0)).encode = 0x280e7#32 := by decide
  rw [e1, e2]; simp [spW]

@[simp] theorem gpW_length (n : Nat) : (gpW n).length = 21 + n := by simp [gpW, gpH]; omega

@[simp] theorem spW_length (n : Nat) : (spW n).length = 23 + n := by simp [spW, spH]; omega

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
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hs : StW s) (hvf : s.virt = false)
    (hc : CF ε.i q s (exec (genInsn pc 43 (st ++ [v]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc 43 (st ++ [v]).length) ε.i s).2 (st.length + 1) (RAny ls st) -∗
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
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hs : StW s) (hvf : s.virt = false)
    (hc : CF ε.i q s (exec (genInsn pc 44 (st ++ [o, w]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc 44 (st ++ [o, w]).length) ε.i s).2 (st.length + 1) (RAny ls st) -∗
      tyOk s ls (st ++ [o, w]) -∗ jRes ε Φ ls (st ++ [o, w]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

end
end SafeJIT.Jit
