import SafeJIT.Holds
import SafeJIT.Sep.Intf.CompState

/-! The interface of `SafeJIT.Sep.CompOps`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-- `op_pops(op)` as compiled. -/
def cPops (op : Nat) : Nat :=
  if 44 < op then 1
  else if op = 0 ∨ op = 4 ∨ op = 6 ∨ op = 33 ∨ op = 42 then 0
  else if op = 3 ∨ op = 39 ∨ op = 44 then 2
  else if op = 40 then 3
  else if 8 ≤ op ∧ op ≤ 26 then 2 else 1
/-- `op_pushes(op)` as compiled. -/
def cPushes (op : Nat) : Nat :=
  if op = 1 ∨ op = 5 ∨ op = 7 ∨ op = 33 ∨ op = 34 ∨ op = 35 ∨ op = 37 then 0
  else if op = 2 then 2 else if op = 3 then 4 else 1
/-- A jump to `emit_op_effect` after setting up caller-saved argument registers. -/
spec_theorem eo_jump {x v f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {op pops pushes : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1520 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0) (hcl : Clobbers x v callerSaved)
    (h10 : v 10 = x 10) (h11 : v 11 = BitVec.ofNat 64 op) (h12 : v 12 = BitVec.ofNat 64 pops)
    (h13 : v 13 = BitVec.ofNat 64 pushes) (hop : op < 256) (hpo : pops ≤ e.sp) (hpu : pushes ≤ 4) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1520) 190 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      (⌜e.sp - pops + pushes ≤ 30000⌝ -∗ eoK x f fa s (e.emitOpEffect op pops pushes) Φ) -∗
      WP (AExpr.run ⟨&emit_op_effect#64, v, f⟩) {{ Φ }}

omit G HG in
theorem cs_upd {x y : Nat → BitVec 64} {j : Nat} {w : BitVec 64}
    (h : Clobbers x y callerSaved) (hj : j ∈ callerSaved) : Clobbers x (updX y j w) callerSaved := by
  intro i hi
  have : i ≠ j := fun e => hi (e ▸ hj)
  simp only [updX, this, _root_.false_and, if_false]; exact h i hi
macro "cs_clob" h:term : tactic =>
  `(tactic| repeat' (first | exact $h | refine cs_upd ?_ (by decide)))
macro "cp_tac" : tactic => `(tactic| ((simp only [cPops, cPushes]; repeat' split) <;> omega))
/-- `emit_op(c, op)` (`40000cb0`). -/
spec_theorem emit_op_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {op : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1520 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (h11 : x 11 = BitVec.ofNat 64 op) (hop : op < 256) (hpo : cPops op ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1520) 190 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      (⌜e.sp - cPops op + cPushes op ≤ 30000⌝ -∗ eoK x f fa s (e.emitOpEffect op (cPops op) (cPushes op)) Φ) -∗
      WP (AExpr.run ⟨&emit_op#64, x, f⟩) {{ Φ }}

/-! ## Bytes, jumps -/

theorem emAt_len {s : Addr} {e : Em} :
    emAt s e ⊢ ⌜e.len < 0x10000⌝ ∗ ptsN (s + 24#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.len) ∗
      (ptsN (s + 24#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.len) -∗ emAt s e) := by
  unfold emAt bufAt Em.len
  iintro ⟨%hb, ⟨%pc, %pd, %pt, %cap, %hinv, Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt⟩, H1, H2, H3, H4, H5, H6⟩
  isplitr
  · ipureintro; omega
  isplitl [Hlen]; · iexact Hlen
  iintro Hlen
  isplitr; · ipureintro; exact hb
  isplitl [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt]
  · iexists pc, pd, pt, cap; isplitr; · ipureintro; exact hinv
    iframe
  iframe
/-- `emit_byte(fs, b)` on the whole emitter state. -/
spec_theorem emit_byte_em {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
    {e : Em} (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1472 ≤ (x 2).toNat)
    (hal : (x 10).toNat % 8 = 0) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1472) 184 -∗ rtWorld -∗ emAt (x 10) e -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 1472) 184 -∗ rtWorld -∗ cpVarsF fa -∗
        emAt (x 10) (e.emitByte ((x 11).setWidth 8)) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&emit_byte#64, x, f⟩) {{ Φ }}

omit G HG in
theorem cs_addw2 {L : Nat} (h1 : 2 ≤ L) (h2 : L < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.ofNat 32 L) + 18446744073709551614#64)) = BitVec.ofNat 64 (L - 2) := by
  have e1 : ∀ v : BitVec 32, 2#32 ≤ v → v < 0x80000000#32 → BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 v + 18446744073709551614#64)) = BitVec.setWidth 64 (v - 2#32) := by
    intro v; bv_decide
  rw [e1 _ (by apply BitVec.le_def.2; simp; omega) (by apply BitVec.lt_def.2; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
/-- `emit_jump(c, op)` (`40000d74`): a jump with a placeholder operand; returns the operand's
position. -/
spec_theorem emit_jump_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {op : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1536 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (h11 : x 11 = BitVec.ofNat 64 op) (hop : op < 256) (hpo : cPops op ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1536) 192 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ ⌜x' 10 = BitVec.ofNat 64 (e.len + 1)⌝ -∗
        ⌜e.sp - cPops op + cPushes op ≤ 30000⌝ -∗
        slots (x 2 - 1536) 192 -∗ rtWorld -∗ cpVarsF fa -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗
        emAt s (e.emitIns op (cPops op) (cPushes op) (Em.u16b 65535)) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&emit_jump#64, x, f⟩) {{ Φ }}

omit HG in
/-- Overwrite one byte inside the contents of a growable buffer. -/
theorem gbuf_setB {p : Addr} {cap : Nat} {bs : List Byte} (i : Nat) (h : i < bs.length) (hc : bs.length ≤ cap) :
    gbuf p cap bs ⊢ ∃ w : BitVec (8 * 1),
      ⌜(p + BitVec.ofNat 64 i).toNat = p.toNat + i⌝ ∗
      ptsN (p + BitVec.ofNat 64 i) (.own 1) rwPerm 1 w ∗
      ∀ w' : Byte, ptsN (p + BitVec.ofNat 64 i) (.own 1) rwPerm 1 w' -∗ gbuf p cap (bs.set i w') := by
  iintro H
  ihave ⟨%w, %⟨h1, -, -⟩, Hw, K⟩ := gbuf_set i 1 (by omega) (by omega) hc $$ H
  iexists w
  isplitr
  · ipureintro; exact h1
  iframe Hw
  iintro %w' Hw'
  ihave HB := K $$ %w' Hw'
  rw [show bs.take i ++ bytesOf 1 w' ++ bs.drop (i + 1) = bs.set i w' by
    rw [List.set_eq_take_append_cons_drop, if_pos h]; simp [bytesOf]]
  iexact HB
omit G HG in
theorem cs_b0 {L : Nat} (h : L < 2 ^ 16) :
    BitVec.extractLsb' 0 8 (BitVec.signExtend 64 (BitVec.ofNat 32 L)) = BitVec.ofNat 8 L := by
  have e1 : ∀ v : BitVec 32, BitVec.extractLsb' 0 8 (BitVec.signExtend 64 v) = BitVec.extractLsb' 0 8 v := by
    intro v; bv_decide
  rw [e1]; apply BitVec.eq_of_toNat_eq; simp; try omega
omit G HG in
theorem cs_b1 {L : Nat} (h : L < 2 ^ 16) :
    BitVec.extractLsb' 0 8 (BitVec.signExtend 64
      ((BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 L))).sshiftRight 8)) =
      BitVec.ofNat 8 (L / 256) := by
  have e1 : ∀ v : BitVec 32, v < 0x10000#32 → BitVec.extractLsb' 0 8 (BitVec.signExtend 64
      ((BitVec.extractLsb' 0 32 (BitVec.signExtend 64 v)).sshiftRight 8)) = BitVec.extractLsb' 8 8 v := by
    intro v; bv_decide
  rw [e1 _ (by apply BitVec.lt_def.2; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]; omega
/-- `patch_jump(c, at)` (`40000438`). -/
spec_theorem patch_jump_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {a : Nat}
    (hx0 : x 0 = 0) (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (h11 : x 11 = BitVec.ofNat 64 a) (ha : a + 1 < e.len) :
    ⊢ □ cCtx pm fa fn -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗
        emAt s (e.patch a) -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&patch_jump#64, x, f⟩) {{ Φ }}

omit G HG in
theorem cs_zb0 (n : Nat) : BitVec.setWidth 8 (BitVec.ofNat 64 n &&& 255#64) = BitVec.ofNat 8 n := by
  have e1 : ∀ v : BitVec 64, BitVec.setWidth 8 (v &&& 255#64) = BitVec.setWidth 8 v := by intro v; bv_decide
  rw [e1]; apply BitVec.eq_of_toNat_eq; simp; try omega
omit G HG in
theorem cs_zb1 (n : Nat) : BitVec.setWidth 8 (BitVec.signExtend 64
    ((BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n)).sshiftRight 8) &&& 255#64) = BitVec.ofNat 8 (n / 256) := by
  have e1 : ∀ v : BitVec 64, BitVec.setWidth 8 (BitVec.signExtend 64
      ((BitVec.extractLsb' 0 32 v).sshiftRight 8) &&& 255#64) = BitVec.extractLsb' 8 8 v := by intro v; bv_decide
  rw [e1]; apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]; omega
/-- `emit_jump_back(c, t)` (`40000dbc`): a jump to `t`, which becomes a jump target. -/
spec_theorem emit_jump_back_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {tg : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1552 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (h11 : x 11 = BitVec.ofNat 64 tg) (ht : tg < e.len + 3) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1552) 194 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ ⌜e.sp ≤ 30000⌝ -∗
        slots (x 2 - 1552) 194 -∗ rtWorld -∗ cpVarsF fa -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗
        emAt s (e.jumpBack tg) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&emit_jump_back#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
