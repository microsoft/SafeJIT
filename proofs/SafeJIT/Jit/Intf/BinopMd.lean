import SafeJIT.Holds
import SafeJIT.Jit.Intf.BinopTl

/-! The interface of `SafeJIT.Jit.BinopMd`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `gen_binop`: the integer `MUL`/`DIV`/`MOD` blocks. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The `len` field of `struct J`, borrowed from `gbW`. -/
theorem gbW_len {os : OS} {j fp sp : Addr} {dq : DFrac} {s : JS} :
    gbW os j fp dq sp s ⊢ ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) ∗
      (ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗ gbW os j fp dq sp s) := by
  unfold gbW jCore jBuf
  iintro ⟨Hs, Hos, HS, He, HA, ⟨⟨%b, %cap, %rest, %hinv, Hbp, Hlen, Hcap, Hold⟩, HF, HG, HT⟩, HX, Hfn⟩
  isplitl [Hlen]
  · iexact Hlen
  iintro Hlen
  iframe Hs Hos HS He HA HF HG HT HX Hfn
  iexists b; iexists cap; iexists rest
  isplitr
  · exact BI.pure_intro hinv
  iframe Hbp Hlen Hcap Hold
omit G in
theorem patchTo_stype (a t : Nat) (i : JIn) (s : JS) : (exec (patchTo a t) i s).2.stype = s.stype := by
  simp [exec_patchTo]
/-- The state after `MOD`'s first part: guard `b ≠ 0`, `REM`, forward branch. -/
def modS (i : JIn) (s : JS) : JS :=
  (exec (put 0x69063#32) i (exec (put 0x2b566b3#32) i (exec (deoptIf 0 11 0) i s).2).2).2
/-- `400063cc` (`MOD`). -/
spec_theorem gb_mod {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 16 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i
        (exec (patchTo ((modS i s).buf.length - 1) (exec (deoptIf 4 10 0) i (modS i s)).2.buf.length) i
          (exec (deoptIf 4 10 0) i (modS i s)).2).2).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x544#64, y, f⟩) {{ Φ }}

/-- The state after `MUL`'s first part: `MUL`, `SEXT.W`, overflow guard, forward branch. -/
def mulS (i : JIn) (s : JS) : JS :=
  (exec (put 0x69063#32) i (exec (deoptIf 1 12 13) i (exec (put 0x6069b#32) i
    (exec (put 0x2b50633#32) i s).2).2).2).2
/-- `400064c0` (`MUL`). -/
spec_theorem gb_mul {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 18 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i
        (exec (patchTo ((mulS i s).buf.length - 1)
            (exec (deoptIf 4 5 0) i (exec (put 0xb562b3#32) i (mulS i s)).2).2.buf.length) i
          (exec (deoptIf 4 5 0) i (exec (put 0xb562b3#32) i (mulS i s)).2).2).2).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x638#64, y, f⟩) {{ Φ }}

omit G in
theorem put_len' (w : W) (i : JIn) (s : JS) :
    (exec (put w) i s).2.buf.length = s.buf.length + 1 ∧ (exec (put w) i s).2.stype = s.stype := by
  simp [exec_put]
/-- The state after `DIV`'s first part: guard `b ≠ 0`, `REM`, guard exact, forward branch. -/
def divS (i : JIn) (s : JS) : JS :=
  (exec (put 0x51063#32) i (exec (deoptIf 1 12 0) i (exec (put 0x2b56633#32) i
    (exec (deoptIf 0 11 0) i s).2).2).2).2
/-- `DIV` after the `-0` guard and patch. -/
def divP (i : JIn) (s : JS) : JS :=
  (exec (patchTo ((divS i s).buf.length - 1) (exec (deoptIf 4 11 0) i (divS i s)).2.buf.length) i
    (exec (deoptIf 4 11 0) i (divS i s)).2).2
/-- `40006430` (`DIV`). -/
spec_theorem gb_div {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 22 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i
        (exec (deoptIf 1 12 13) i (exec (put 0x6069b#32) i
          (exec (put 0x2b54633#32) i (divP i s)).2).2).2).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x5a8#64, y, f⟩) {{ Φ }}

end SafeJIT.Jit
