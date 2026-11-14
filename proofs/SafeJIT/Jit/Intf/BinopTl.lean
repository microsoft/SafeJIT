import SafeJIT.Holds
import SafeJIT.Jit.Intf.BinopFr

/-! The interface of `SafeJIT.Jit.BinopTl`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `gen_binop`: the tails shared by its paths. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `40006174`: restore the frame and tail-call `jump_to_pc(j, target)`. -/
spec_theorem gb_jtp {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS} {fp : Addr}
    {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt) (hsp : (x 2).toNat % 16 = 0)
    (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (ht : tgt < 2 ^ 31) (hl : s.buf.length + 1 < 2 ^ 28)
    (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os (x 10) fp dq (y 2) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (jumpToPc tgt) i s).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x2ec#64, y, f⟩) {{ Φ }}

/-- Run a wrapped callee from the body, keeping the register facts. -/
theorem g_lift {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {s Q : JS} {fp : Addr} {dq : DFrac}
    {k : Nat} {bop : Int} {tgt : Nat} {pc P : Addr} (g : GbR x y k bop tgt) :
    ⊢ (gbW os (x 10) fp dq (y 2) s -∗ (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gbW os (x 10) fp dq (y 2) Q -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗ WP (AExpr.run ⟨pc, y, f⟩) {{ Φ }}) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗
      (∀ y', ⌜GbR x y' k bop tgt⌝ -∗ ⌜∀ j, j ∉ callerSaved → y' j = y j⌝ -∗
        gbW os (x 10) fp dq (x 2 - 96) Q -∗ WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨pc, y, f⟩) {{ Φ }} := by
  iintro W HW K
  rw [← g.r2]
  iapply W $$ HW
  iintro %y' %hc HW
  iapply K $$ %y' %(g.clob hc) %hc
  iexact HW
omit G in
theorem exec_boxInt_st (k t : Nat) (i : JIn) (s : JS) :
    (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) t) i s).2 =
      (exec (storeStack A3 (k : Int) t) i (exec (put 0x126e6b3#32) i (exec (put 0x206d693#32) i
        (exec (put 0x2069693#32) i s).2).2).2).2 := by
  simp only [boxInt, SLLI, SRLI, OR, exec_bind, exec_put]
  rfl
/-- `4000622c`: box the integer result in `a3` and store it. -/
spec_theorem gb_boxInt {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 10 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i s).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x3a4#64, y, f⟩) {{ Φ }}

/-- `400062e0`: box the boolean result in `a3` and store it. -/
spec_theorem gb_boxBool {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 8 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (storeStack 13 (k : Int) 3) i (exec (put 0x136e6b3#32) i s).2).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x458#64, y, f⟩) {{ Φ }}

/-- `400062d8`: put the word in `a1`, then box the boolean. -/
spec_theorem gb_putBool {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} {w : W} (h : GbR x y k bop tgt)
    (h11 : (y 11).setWidth 32 = w)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 9 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (storeStack 13 (k : Int) 3) i
        (exec (put 0x136e6b3#32) i (exec (put w) i s).2).2).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x450#64, y, f⟩) {{ Φ }}

/-- `40006168`: put the (sign-extended) branch word in `a1`, then emit the jump. -/
spec_theorem gb_br {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} {w : W} (h : GbR x y k bop tgt)
    (h11 : (y 11).setWidth 32 = w)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (ht : tgt < 2 ^ 31)
    (hl : s.buf.length + 2 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (jumpToPc tgt) i (exec (put w) i s).2).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x2e0#64, y, f⟩) {{ Φ }}

omit G in
theorem deoptIf_len (f3 a b : Nat) (i : JIn) (s : JS) :
    (exec (deoptIf f3 a b) i s).2.buf.length ≤ s.buf.length + 1 ∧
      (exec (deoptIf f3 a b) i s).2.stype = s.stype := by
  rw [exec_deoptIf']; unfold deoptRes; split <;> simp
/-- `40006218`: overflow guard `deopt_if(BNE, a2, a3)`, then box. -/
spec_theorem gb_ovf {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 11 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i
        (exec (deoptIf 1 12 13) i s).2).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x390#64, y, f⟩) {{ Φ }}

/-- The one-instruction integer operations (`AND`/`OR`/`XOR`/`SLLW`/`SRAW`): put, then box. -/
spec_theorem gb_op1 {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} {pc : Addr} {w : W} (h : GbR x y k bop tgt)
    (hpc : (pc = &gen_binop+0x530#64 ∧ w = 0xb576b3#32) ∨ (pc = &gen_binop+0x6e4#64 ∧ w = 0xb566b3#32) ∨
      (pc = &gen_binop+0x6d0#64 ∧ w = 0xb546b3#32) ∨ (pc = &gen_binop+0x6f8#64 ∧ w = 0xb516bb#32) ∨
      (pc = &gen_binop+0x51c#64 ∧ w = 0x40b556bb#32))
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 11 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i
        (exec (put w) i s).2).2 Φ -∗
      WP (AExpr.run ⟨pc, y, f⟩) {{ Φ }}

/-- `ADD`/`SUB`: two puts, then the overflow guard. -/
spec_theorem gb_op2 {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} {pc : Addr} {w1 w2 : W} (h : GbR x y k bop tgt)
    (hpc : (pc = &gen_binop+0x810#64 ∧ w1 = 0xb50633#32 ∧ w2 = 0xb506bb#32) ∨
      (pc = &gen_binop+0x370#64 ∧ w1 = 0x40b50633#32 ∧ w2 = 0x40b506bb#32))
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 13 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i
        (exec (deoptIf 1 12 13) i (exec (put w2) i (exec (put w1) i s).2).2).2).2 Φ -∗
      WP (AExpr.run ⟨pc, y, f⟩) {{ Φ }}

/-- `40006530` (`USHR`): put, `deopt_if(BLT, a3, zero)`, then box. -/
spec_theorem gb_ushr {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 13 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i
        (exec (deoptIf 4 13 0) i (exec (put 0xb556bb#32) i s).2).2).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x6a8#64, y, f⟩) {{ Φ }}

end SafeJIT.Jit
