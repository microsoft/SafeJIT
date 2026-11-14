import SafeJIT.Holds
import SafeJIT.Jit.Intf.JcBinop

/-! The interface of `SafeJIT.Jit.JcUnop`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem exec_UNOP {pc op : Nat} {d : Int} {i : JIn} {s : JS} (h27 : 27 ≤ op) (h32 : op ≤ 32)
    (hfb : fbAt i pc ≠ 0) :
    exec (genInsn pc op d) i s = (0, (exec (genUnop pc op d) i s).2) := by
  have hs : opSize op = 1 := by
    unfold opSize opArgBytes; rw [if_neg (by omega), if_neg (by omega)]
  simp only [genInsn, exec_bind, exec_read, hs]
  rw [if_neg (by simp [hfb])]
  simp only [Sep.Op.CONST, Sep.Op.POP, Sep.Op.DUP, Sep.Op.DUP2, Sep.Op.GET_LOCAL, Sep.Op.SET_LOCAL,
    Sep.Op.GET_GLOBAL, Sep.Op.SET_GLOBAL, Sep.Op.JMP, Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE, Sep.Op.CALL,
    Sep.Op.RETURN, Sep.Op.NEW_ARRAY, Sep.Op.GET_ELEM, Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH]
  simp (disch := omega) only [if_neg, show isBinop op = false by simp [isBinop, Sep.Op.ADD, Sep.Op.SNE]; omega]
  simp [exec_map]
theorem exec_unG {pc op k : Nat} {d : Int} {i : JIn} {s : JS}
    (h1 : strategy i pc ≠ S_INT) (h2 : strategy i pc ≠ S_BOOL) (h3 : strategy i pc ≠ S_DOUBLE)
    (hd : d = (k : Int) + 1) :
    (exec (genUnop pc op d) i s).2 =
      (exec (storeStack 10 (k : Int) (if op = 28 then 3 else 0)) i (exec (put 0x280e7#32) i
        (exec (put 0x8b3283#32) i (exec (loadStack 11 (k : Int)) i (exec (LI 10 (op : Int)) i s).2).2).2).2).2 := by
  subst hd
  have e1 : (k : Int) + 1 - 1 = k := by omega
  simp only [genUnop, exec_bind, exec_read, if_neg h1, if_neg h2, if_neg h3, e1, callHelper]
  rfl
section
variable [G : EngineGS]

theorem fnRo_nl {fp : Addr} {fi : FnInfo} :
    fnRo fp fi ⊢ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.nlocals) := by
  unfold fnRo
  iintro ⟨-, -, Hp, -⟩
  iexact Hp
/-- A `lui a1; addi a1; addi a0,sp,32; jal put` sequence of the unary paths. -/
spec_theorem jc_put4 {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp : Addr} {pc : Nat} {P : Addr} {w : W}
    (g : JcB x y S fp pc) (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hl : s.buf.length + 1 < 2 ^ 28)
    (hw : (P = &jit_compile+0x1628#64 ∧ w = 0x50693#32) ∨ (P = &jit_compile+0x1698#64 ∧ w = 0xfff54693#32) ∨ (P = &jit_compile+0x1708#64 ∧ w = 0x153693#32) ∨ (P = &jit_compile+0x1718#64 ∧ w = 0x136e6b3#32) ∨ (P = &jit_compile+0x176c#64 ∧ w = 0x40a00633#32) ∨ (P = &jit_compile+0x17bc#64 ∧ w = 0xd20280d3#32) ∨ (P = &jit_compile+0x17d8#64 ∧ w = 0xa107053#32) ∨ (P = &jit_compile+0x17e8#64 ∧ w = 0xe20006d3#32) ∨ (P = &jit_compile+0x17f8#64 ∧ w = 0x126e063#32) ∨ (P = &jit_compile+0x1820#64 ∧ w = 0x2469693#32) ∨ (P = &jit_compile+0x1898#64 ∧ w = 0x154693#32) ∨ (P = &jit_compile+0x18e0#64 ∧ w = 0x22001053#32) ∨ (P = &jit_compile+0x18f4#64 ∧ w = 0x2107053#32)) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os (S + 32) fp (.own 1) S s -∗
      (∀ y', ⌜JcB x y' S fp pc ∧ ∀ r, r ∉ callerSaved → r ≠ 1 → y' r = y r⌝ -∗
        gbW os (S + 32) fp (.own 1) S (exec (put w) i s).2 -∗
        WP (AExpr.run ⟨P + 16#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨P, y, f⟩) {{ Φ }}

/-- The generic unary operator: `LI A0 op; load_stack A1; call H_UNOP; store_stack A0`. -/
spec_theorem jc_un_gen {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat}
    (g : JcB x y S fp pc) (h18 : y 18 = BitVec.ofNat 64 (pc + 1)) (h24 : y 24 = BitVec.ofNat 64 k)
    (h27 : y 27 = BitVec.ofNat 64 k) (h23 : y 23 = BitVec.ofNat 64 op) (h28 : y 28 = BitVec.ofNat 64 op)
    (hfc : i.fc = fi.fc) (h27o : 27 ≤ op) (h32 : op ≤ 32)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k + 1 < 2 ^ 20) (hl : s.buf.length + 40 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0)
    (kp1 : (exec (put 0x280e7#32) i (exec (put 0x8b3283#32) i
      (exec (loadStack 11 (k : Int)) i (exec (LI 10 (op : Int)) i s).2).2).2).2.pcMap = s.pcMap)
    (kp2 : (exec (put 0x280e7#32) i (exec (put 0x8b3283#32) i
      (exec (loadStack 11 (k : Int)) i (exec (LI 10 (op : Int)) i s).2).2).2).2.deoptExit = s.deoptExit)
    (kp3 : (exec (put 0x280e7#32) i (exec (put 0x8b3283#32) i
      (exec (loadStack 11 (k : Int)) i (exec (LI 10 (op : Int)) i s).2).2).2).2.epilogue = s.epilogue) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fi.fbP fb s -∗
      jcK x f os S fp fi.fbP fb Φ pc op (0, (exec (storeStack 10 (k : Int) (if op = 28 then 3 else 0)) i
        (exec (put 0x280e7#32) i (exec (put 0x8b3283#32) i
          (exec (loadStack 11 (k : Int)) i (exec (LI 10 (op : Int)) i s).2).2).2).2).2) -∗
      WP (AExpr.run ⟨&jit_compile+0x1538#64, y, f⟩) {{ Φ }}

end

theorem deoptIf_keep (f3 a b : Nat) (i : JIn) (s : JS) :
    (exec (deoptIf f3 a b) i s).2.pcMap = s.pcMap ∧ (exec (deoptIf f3 a b) i s).2.deoptExit = s.deoptExit ∧
      (exec (deoptIf f3 a b) i s).2.epilogue = s.epilogue := by
  rw [exec_deoptIf']; unfold deoptRes; split <;> simp
theorem guardInt_keep (r k : Nat) (i : JIn) (s : JS) :
    (exec (guardInt r k) i s).2.pcMap = s.pcMap ∧ (exec (guardInt r k) i s).2.deoptExit = s.deoptExit ∧
      (exec (guardInt r k) i s).2.epilogue = s.epilogue := by
  by_cases h : s.stype.getD k 0 = AT_INT
  · rw [exec_guardInt_triv' _ _ _ _ h]; simp
  · rw [exec_guardInt' _ _ _ _ h]; unfold giRes refineRes deoptRes; repeat' split
    all_goals simp
section
variable [G : EngineGS]

/-- The S_INT `NOT` case at `&jit_compile+0x1708`: `SLTIU A3 A0 1; boxBool A3; store_stack(A3, k)`. -/
spec_theorem jc_ui_not {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s s0 : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat}
    (g : JcB x y S fp pc) (h18 : y 18 = BitVec.ofNat 64 (pc + opSize op))
    (h24 : y 24 = BitVec.ofNat 64 k) (h27 : y 27 = BitVec.ofNat 64 k) (h23 : y 23 = BitVec.ofNat 64 (4 * k))
    (hfc : i.fc = fi.fc)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 9 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0)
    (k1 : s.pcMap = s0.pcMap) (k2 : s.deoptExit = s0.deoptExit) (k3 : s.epilogue = s0.epilogue) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ gbW os (S + 32) fp (.own 1) S s -∗ jcX S fbp fb s0 -∗
      jcK x f os S fp fbp fb Φ pc op
        (0, (exec (SLTIU A3 A0 1 >>= fun _ => boxBool A3 >>= fun _ => storeStack A3 (k : Int) AT_BOOL) i s).2) -∗
      WP (AExpr.run ⟨&jit_compile+0x1708#64, y, f⟩) {{ Φ }}

/-- The S_INT `TONUM` case at `&jit_compile+0x1628`. -/
spec_theorem jc_ui_tonum {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s s0 : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat}
    (g : JcB x y S fp pc) (h18 : y 18 = BitVec.ofNat 64 (pc + opSize op))
    (h24 : y 24 = BitVec.ofNat 64 k) (h27 : y 27 = BitVec.ofNat 64 k) (h23 : y 23 = BitVec.ofNat 64 (4 * k))
    (hfc : i.fc = fi.fc) (hop : op = 30)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 16 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0)
    (k1 : s.pcMap = s0.pcMap) (k2 : s.deoptExit = s0.deoptExit) (k3 : s.epilogue = s0.epilogue) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ gbW os (S + 32) fp (.own 1) S s -∗ jcX S fbp fb s0 -∗
      jcK x f os S fp fbp fb Φ pc op
        (0, (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i (exec (unIArith op) i s).2).2) -∗
      WP (AExpr.run ⟨&jit_compile+0x1628#64, y, f⟩) {{ Φ }}

/-- The S_INT `BNOT` case at `&jit_compile+0x1698`. -/
spec_theorem jc_ui_bnot {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s s0 : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat}
    (g : JcB x y S fp pc) (h18 : y 18 = BitVec.ofNat 64 (pc + opSize op))
    (h24 : y 24 = BitVec.ofNat 64 k) (h27 : y 27 = BitVec.ofNat 64 k) (h23 : y 23 = BitVec.ofNat 64 (4 * k))
    (hfc : i.fc = fi.fc) (hop : op = 29)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 16 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0)
    (k1 : s.pcMap = s0.pcMap) (k2 : s.deoptExit = s0.deoptExit) (k3 : s.epilogue = s0.epilogue) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ gbW os (S + 32) fp (.own 1) S s -∗ jcX S fbp fb s0 -∗
      jcK x f os S fp fbp fb Φ pc op
        (0, (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i (exec (unIArith op) i s).2).2) -∗
      WP (AExpr.run ⟨&jit_compile+0x1698#64, y, f⟩) {{ Φ }}

/-- The S_INT `NEG` case at `&jit_compile+0x1758`. -/
spec_theorem jc_ui_neg {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s s0 : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat}
    (g : JcB x y S fp pc) (h18 : y 18 = BitVec.ofNat 64 (pc + opSize op))
    (h24 : y 24 = BitVec.ofNat 64 k) (h27 : y 27 = BitVec.ofNat 64 k) (h23 : y 23 = BitVec.ofNat 64 (4 * k))
    (hfc : i.fc = fi.fc) (hop : op = 27)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 16 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0)
    (k1 : s.pcMap = s0.pcMap) (k2 : s.deoptExit = s0.deoptExit) (k3 : s.epilogue = s0.epilogue) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ gbW os (S + 32) fp (.own 1) S s -∗ jcX S fbp fb s0 -∗
      jcK x f os S fp fbp fb Φ pc op
        (0, (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i (exec (unIArith op) i s).2).2) -∗
      WP (AExpr.run ⟨&jit_compile+0x1758#64, y, f⟩) {{ Φ }}

/-- The S_INT `INC`/`DEC` case at `&jit_compile+0x16ac`. -/
spec_theorem jc_ui_incdec {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s s0 : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat}
    (g : JcB x y S fp pc) (h18 : y 18 = BitVec.ofNat 64 (pc + opSize op))
    (h24 : y 24 = BitVec.ofNat 64 k) (h27 : y 27 = BitVec.ofNat 64 k) (h23 : y 23 = BitVec.ofNat 64 (4 * k))
    (hfc : i.fc = fi.fc) (hop : op = 31 ∨ op = 32) (h28 : y 28 = BitVec.ofNat 64 op)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 16 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0)
    (k1 : s.pcMap = s0.pcMap) (k2 : s.deoptExit = s0.deoptExit) (k3 : s.epilogue = s0.epilogue) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ gbW os (S + 32) fp (.own 1) S s -∗ jcX S fbp fb s0 -∗
      jcK x f os S fp fbp fb Φ pc op
        (0, (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i (exec (unIArith op) i s).2).2) -∗
      WP (AExpr.run ⟨&jit_compile+0x16ac#64, y, f⟩) {{ Φ }}

end
