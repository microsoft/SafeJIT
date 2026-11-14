import SafeJIT.Holds
import SafeJIT.Jit.Intf.JcFrame
import SafeJIT.Jit.Intf.BinopTop

/-! The interface of `SafeJIT.Jit.JcOps`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `jit_compile`: the simple cases. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem u16_bv0 (m : FnCode) (j : Nat) :
    BitVec.setWidth 64 (m.code.getD (j + 1) 0) <<< 8#6 ||| BitVec.setWidth 64 (m.code.getD j 0) =
      BitVec.ofNat 64 (m.u16 j) := by
  have e : ∀ a b : BitVec 8, BitVec.setWidth 64 b <<< 8#6 ||| BitVec.setWidth 64 a =
      BitVec.setWidth 64 a + BitVec.setWidth 64 b * 256#64 := by intro a b; bv_decide
  rw [e]
  unfold FnCode.u16 FnCode.byte
  apply BitVec.eq_of_toNat_eq
  have := (m.code.getD j 0).isLt; have := (m.code.getD (j + 1) 0).isLt
  simp; omega
variable [G : EngineGS]

/-- A call of `jump_to_pc(j, t)`. -/
spec_theorem w_jtp {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {j fp : Addr} {dq : DFrac} {t : Nat} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : j.toNat % 8 = 0) (h10 : y 10 = j) (h11 : y 11 = BitVec.ofNat 64 t) (ht : t < 2 ^ 31)
    (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 1 < 2 ^ 28)
    (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os j fp dq (y 2) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gbW os j fp dq (y 2) (exec (jumpToPc t) i s).2 -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jump_to_pc#64, y, f⟩) {{ Φ }}

/-- `JMP`. -/
spec_theorem jc_jmp {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc d : Nat}
    (h : JcR x y S fp fi.codeP pc Op.JMP d) (hfc : i.fc = fi.fc) (hpcl : pc + 2 < fi.fc.code.length)
    (hl : s.buf.length + 1 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fbp fb s -∗
      jcK x f os S fp fbp fb Φ pc Op.JMP (exec (genInsn pc Op.JMP d) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0xe24#64, y, f⟩) {{ Φ }}

/-- `SET_GLOBAL`. -/
spec_theorem jc_setg {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc n : Nat}
    (h : JcR x y S fp fi.codeP pc Op.SET_GLOBAL (n + 1)) (hfc : i.fc = fi.fc)
    (hpcl : pc + 2 < fi.fc.code.length) (hn : fi.fc.nlocals + n < 2 ^ 20) (hl : s.buf.length + 14 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fbp fb s -∗
      jcK x f os S fp fbp fb Φ pc Op.SET_GLOBAL (exec (genInsn pc Op.SET_GLOBAL ((n + 1 : Nat) : Int)) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0xe48#64, y, f⟩) {{ Φ }}

/-- Read/write element `k` of an `int32` `mblock`. -/
theorem mb32_rw (p : Addr) (l : List Int) (k : Nat) (hk : k < l.length) :
    mblock p (4 * l.length) (codeBytes (l.map (BitVec.ofInt 32))) ⊢
      ⌜p.toNat % 4 = 0⌝ ∗ ptsN (p + BitVec.ofNat 64 (4 * k)) (.own 1) rwPerm 4 (BitVec.ofInt 32 (l.getD k (-1))) ∗
      ∀ v : Int, ptsN (p + BitVec.ofNat 64 (4 * k)) (.own 1) rwPerm 4 (BitVec.ofInt 32 v) -∗
        mblock p (4 * l.length) (codeBytes ((l.set k v).map (BitVec.ofInt 32))) := by
  unfold mblock
  iintro ⟨%hm, M1, M2, Hq⟩
  ihave ⟨Hw4, Hqk⟩ := code_upd (l.map (BitVec.ofInt 32)) [] p k (by simpa using hk) $$ [Hq]
  · rw [List.append_nil]; iexact Hq
  isplitr; · ipureintro; omega
  have e : (l.map (BitVec.ofInt 32))[k]'(by simpa using hk) = BitVec.ofInt 32 (l.getD k (-1)) := by
    simp [List.getD_eq_getElem?_getD, hk]
  rw [e]; iframe Hw4
  iintro %v Hw4
  isplitr; · ipureintro; simp only [List.length_set, codeBytes_length, List.length_map] at hm ⊢; omega
  try simp only [List.length_set]
  iframe M1 M2
  ihave Hq := Hqk $$ %(BitVec.ofInt 32 v) Hw4
  rw [← List.map_set, List.append_nil]; iexact Hq
/-- `GET_LOCAL`. -/
spec_theorem jc_getl {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc d : Nat}
    (h : JcR x y S fp fi.codeP pc Op.GET_LOCAL d) (hfc : i.fc = fi.fc) (hpcl : pc + 2 < fi.fc.code.length)
    (hd : d < s.stype.length) (hu : fi.fc.u16 (pc + 1) < s.ltype.length) (hn : fi.fc.nlocals + d < 2 ^ 20)
    (hl : s.buf.length + 14 < 2 ^ 28) (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fbp fb s -∗
      jcK x f os S fp fbp fb Φ pc Op.GET_LOCAL (exec (genInsn pc Op.GET_LOCAL d) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0xfa4#64, y, f⟩) {{ Φ }}

/-- `DUP`. -/
spec_theorem jc_dup {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc n : Nat}
    (h : JcR x y S fp fi.codeP pc Op.DUP (n + 1)) (hfc : i.fc = fi.fc)
    (hd : n + 1 < s.stype.length) (hn : fi.fc.nlocals + (n + 1) < 2 ^ 20) (hl : s.buf.length + 14 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fbp fb s -∗
      jcK x f os S fp fbp fb Φ pc Op.DUP (exec (genInsn pc Op.DUP ((n + 1 : Nat) : Int)) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0x108c#64, y, f⟩) {{ Φ }}

omit G in
theorem addiw_p1 {n : Nat} (h : n + 1 < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n + 1#64)) = BitVec.ofNat 64 (n + 1) := by
  have e : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
    apply BitVec.eq_of_toNat_eq; simp
  have hv : BitVec.ofNat 64 (n + 1) < 2147483648#64 := by
    rw [BitVec.lt_def]; simp; omega
  rw [e]; generalize BitVec.ofNat 64 (n + 1) = v at hv ⊢; bv_decide
/-- `DUP2`. -/
spec_theorem jc_dup2 {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc n : Nat}
    (h : JcR x y S fp fi.codeP pc Op.DUP2 (n + 2)) (hfc : i.fc = fi.fc)
    (hd : n + 3 < s.stype.length) (hn : fi.fc.nlocals + (n + 3) < 2 ^ 20) (hl : s.buf.length + 22 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fbp fb s -∗
      jcK x f os S fp fbp fb Φ pc Op.DUP2 (exec (genInsn pc Op.DUP2 ((n + 2 : Nat) : Int)) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0x101c#64, y, f⟩) {{ Φ }}

omit G in
theorem sext_ofInt32 (v : Int) (h1 : -2 ^ 31 ≤ v) (h2 : v < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 v) = BitVec.ofInt 64 v := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega)]
  simp [BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]
omit G in
theorem sw_m1 : BitVec.extractLsb' 0 32 (18446744073709551615#64) = BitVec.ofInt 32 (-1) := by decide
/-- `SET_LOCAL`. -/
spec_theorem jc_setl {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc n : Nat}
    (h : JcR x y S fp fi.codeP pc Op.SET_LOCAL (n + 1)) (hfc : i.fc = fi.fc)
    (hpcl : pc + 2 < fi.fc.code.length) (hd : n < s.stype.length) (hu : fi.fc.u16 (pc + 1) < s.ltype.length)
    (hn : fi.fc.nlocals + n < 2 ^ 20) (hl : s.buf.length + 14 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fbp fb s -∗
      jcK x f os S fp fbp fb Φ pc Op.SET_LOCAL (exec (genInsn pc Op.SET_LOCAL ((n + 1 : Nat) : Int)) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0xf00#64, y, f⟩) {{ Φ }}

/-- `LI` of any 64-bit value from the main loop of `jit_compile`: its 48 stack slots take the 12 slots
of `jcX` besides the 46 of `gbW`. -/
spec_theorem w_lix {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {rd : Nat} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy2 : y 2 = S) (hS : S.toNat % 16 = 0) (hpm : pm.r = true)
    (h10 : y 10 = S + 32#64) (h11 : y 11 = BitVec.ofNat 64 rd) (hrd : rd < 32)
    (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 11 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ jcW os S fp fbp fb s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ jcW os S fp fbp fb (exec (LI rd (y 12).toInt) i s).2 -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&LI#64, y, f⟩) {{ Φ }}

omit G in
theorem liCode_le {w : Nat} (hw : w ≤ 64) (rd : Nat) (hrd : rd < 32) (v : BitVec w) (i : JIn) (s : JS) :
    (liCode rd v.toInt).length ≤ 11 := by
  have h1 := BitVec.le_toInt v
  have h2 := BitVec.toInt_lt (x := v)
  have p0 : 2 ^ (w - 1) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have p1 : (2 : Int) ^ (w - 1) ≤ 2 ^ 63 := by exact_mod_cast p0
  have := (LI_bv rd v hw).le { i with fc := { i.fc with nlocals := 0 } } s (by simp)
  rw [exec_LI hrd _ (by omega) (by omega)] at this
  simp at this; omega
/-- `400078c4` (`CONST`). -/
spec_theorem jc_const {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc d : Nat}
    (h : JcR x y S fp fi.codeP pc Op.CONST d) (hfc : i.fc = fi.fc) (hcs : i.consts = fi.consts)
    (hpcl : pc + 2 < fi.fc.code.length) (hk : fi.fc.u16 (pc + 1) < fi.consts.length)
    (hd : d < s.stype.length) (hn : fi.fc.nlocals + d < 2 ^ 20) (hl : s.buf.length + 25 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fbp fb s -∗
      jcK x f os S fp fbp fb Φ pc Op.CONST (exec (genInsn pc Op.CONST d) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0x10ec#64, y, f⟩) {{ Φ }}

/-- `40006a28` (`POP`): nothing to emit; the case is the loop's join point itself. -/
theorem jc_pop {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {i : JIn} {s : JS}
    {S fp fbp codeP : Addr} {fb : List Byte} {pc d : Nat}
    (h : JcR x y S fp codeP pc Op.POP d) (hg : s.guards.length = 0) :
    ⊢ jcW os S fp fbp fb s -∗
      jcK x f os S fp fbp fb Φ pc Op.POP (exec (genInsn pc Op.POP d) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0x364#64, y, f⟩) {{ Φ }} := by
  rw [exec_POP]
  unfold jcK
  rw [if_pos hg]
  iintro HW K
  iapply K $$ %y %⟨h.toJcB, by simpa using h.r18⟩ HW
end SafeJIT.Jit
