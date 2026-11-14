import SafeJIT.Holds
import SafeJIT.Sep.Intf.CompErr
import SafeJIT.Sep.CompEm

/-! The interface of `SafeJIT.Sep.CompState`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-! ## Growable buffers -/

omit HG in
/-- The bytes of a non-empty old block, to be put back with the same length. -/
theorem oldBlk_bytes {p : Addr} {bs : List Byte} (hne : bs ≠ []) :
    oldBlk p bs ⊢ ⌜p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat + bs.length < 2 ^ 64⌝ ∗
      bytesAt p rwPerm bs ∗ ∀ bs', ⌜bs'.length = bs.length⌝ -∗ bytesAt p rwPerm bs' -∗ oldBlk p bs' := by
  iintro (%h | Hm)
  · exact absurd h.2 hne
  unfold mblock
  icases Hm with ⟨%hm, H1, H2, Hb⟩
  isplitr; · ipureintro; exact ⟨hm.1, hm.2.1, hm.2.2.1⟩
  iframe Hb
  iintro %bs' %hl Hb
  iright
  unfold mblock
  isplitr; · ipureintro; exact ⟨hm.1, hm.2.1, by rw [hl]; exact hm.2.2.1, rfl⟩
  rw [hl]
  iframe H1; iframe H2; iexact Hb
/-- A growable buffer at `p` with capacity `cap` holding `bs`; the block may be larger. -/
def gbuf (p : Addr) (cap : Nat) (bs : List Byte) : IP :=
  iprop(∃ rest : List Byte, ⌜bs.length ≤ cap ∧ cap ≤ bs.length + rest.length⌝ ∗ oldBlk p (bs ++ rest))
omit HG in
/-- The `n` bytes at offset `i` of a growable buffer, within its capacity. -/
theorem gbuf_word {p : Addr} {cap : Nat} {bs : List Byte} (i n : Nat) (h : i + n ≤ cap) (hn : 0 < n) :
    gbuf p cap bs ⊢ ∃ (rest : List Byte) (w : BitVec (8 * n)),
      ⌜bs.length ≤ cap ∧ i + n ≤ bs.length + rest.length ∧ (p + BitVec.ofNat 64 i).toNat = p.toNat + i ∧
        p.toNat % 16 = 0 ∧ bytesOf n w = ((bs ++ rest).drop i).take n⌝ ∗
      ptsN (p + BitVec.ofNat 64 i) (.own 1) rwPerm n w ∗
      ∀ bs' (w' : BitVec (8 * n)), ⌜bs.length ≤ bs'.length ∧ bs'.length ≤ cap ∧
          bs' ++ ((bs ++ rest).drop bs'.length) = (bs ++ rest).take i ++ bytesOf n w' ++ (bs ++ rest).drop (i + n)⌝ -∗
        ptsN (p + BitVec.ofNat 64 i) (.own 1) rwPerm n w' -∗ gbuf p cap bs' := by
  unfold gbuf
  iintro ⟨%rest, %hr, Ho⟩
  have hne : bs ++ rest ≠ [] := by intro e; have := congrArg List.length e; simp only [List.length_append, List.length_nil] at this; omega
  ihave ⟨%hm, Hb, K⟩ := oldBlk_bytes hne $$ Ho
  simp only [List.length_append] at hm
  ihave ⟨H1, Hw, H3⟩ := (bytes_word (bs ++ rest) i n p (by simp only [List.length_append]; omega)).1 $$ Hb
  have hl : ((bs ++ rest).drop i |>.take n).length = n := by
    simp only [List.length_take, List.length_drop, List.length_append]; omega
  iexists rest, (wordOf ((bs ++ rest).drop i |>.take n)).cast (by rw [hl])
  isplitr
  · ipureintro; refine ⟨hr.1, by omega, ?_, hm.1, ?_⟩
    · simp [BitVec.toNat_add]; omega
    · rw [bytesOf_cast _ (by rw [hl]) hl, bytesOf_wordOf]
  iframe Hw
  iintro %bs' %w %⟨h1, h2, he⟩ Hw
  ihave Hb := (bytesQ_set_word (bs ++ rest) i n p w (by simp only [List.length_append]; omega)).1 $$ [H1 Hw H3]
  · iframe H1; iframe Hw; iexact H3
  rw [← he]
  ihave Ho := K $$ %(bs' ++ (bs ++ rest).drop bs'.length) %(by
      rw [he]; simp only [List.length_append, List.length_take, List.length_drop, bytesOf_length]; omega) Hb
  iexists (bs ++ rest).drop bs'.length
  isplitr
  · ipureintro; have := congrArg List.length he
    simp only [List.length_append, List.length_take, List.length_drop, bytesOf_length] at this ⊢; omega
  iexact Ho
omit HG in
/-- Append `n` bytes to a growable buffer with room for them. -/
theorem gbuf_push {p : Addr} {cap : Nat} {bs : List Byte} (n : Nat) (h : bs.length + n ≤ cap) (hn : 0 < n) :
    gbuf p cap bs ⊢ ∃ w : BitVec (8 * n),
      ⌜(p + BitVec.ofNat 64 bs.length).toNat = p.toNat + bs.length ∧ p.toNat % 16 = 0⌝ ∗
      ptsN (p + BitVec.ofNat 64 bs.length) (.own 1) rwPerm n w ∗
      ∀ w' : BitVec (8 * n), ptsN (p + BitVec.ofNat 64 bs.length) (.own 1) rwPerm n w' -∗
        gbuf p cap (bs ++ bytesOf n w') := by
  iintro H
  ihave ⟨%rest, %w, %⟨h1, h2, h3, h4, -⟩, Hw, K⟩ := gbuf_word bs.length n h hn $$ H
  iexists w
  isplitr; · ipureintro; exact ⟨h3, h4⟩
  iframe Hw
  iintro %w' Hw'
  iapply K $$ %(bs ++ bytesOf n w') %w' %⟨by simp, by simp; omega, ?_⟩ Hw'
  simp [List.take_left', List.drop_append]
omit HG in
/-- Overwrite `n` bytes at offset `i` of the contents of a growable buffer. -/
theorem gbuf_set {p : Addr} {cap : Nat} {bs : List Byte} (i n : Nat) (h : i + n ≤ bs.length) (hn : 0 < n)
    (hc : bs.length ≤ cap) :
    gbuf p cap bs ⊢ ∃ w : BitVec (8 * n),
      ⌜(p + BitVec.ofNat 64 i).toNat = p.toNat + i ∧ p.toNat % 16 = 0 ∧ bytesOf n w = (bs.drop i).take n⌝ ∗
      ptsN (p + BitVec.ofNat 64 i) (.own 1) rwPerm n w ∗
      ∀ w' : BitVec (8 * n), ptsN (p + BitVec.ofNat 64 i) (.own 1) rwPerm n w' -∗
        gbuf p cap (bs.take i ++ bytesOf n w' ++ bs.drop (i + n)) := by
  iintro H
  ihave ⟨%rest, %w, %⟨h1, h2, h3, h4, h5⟩, Hw, K⟩ := gbuf_word i n (by omega) hn $$ H
  iexists w
  isplitr
  · ipureintro; refine ⟨h3, h4, ?_⟩
    rw [h5, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  iframe Hw
  iintro %w' Hw'
  iapply K $$ %(bs.take i ++ bytesOf n w' ++ bs.drop (i + n)) %w' %⟨by simp; omega, by simp; omega, ?_⟩ Hw'
  have e1 : (bs.take i ++ bytesOf n w' ++ bs.drop (i + n)).length = bs.length := by simp; omega
  rw [e1, List.drop_left, List.take_append_of_le_length (by omega),
    List.drop_append_of_le_length (by omega)]
  simp only [List.append_assoc]
/-! ## `int16_t` arrays -/

omit G HG in
theorem hB_length (hs : List (BitVec 16)) : (halfsBytes hs).length = 2 * hs.length := by
  induction hs with
  | nil => rfl
  | cons h t ih =>
    simp only [halfsBytes, List.flatMap_cons, List.length_append, bytesOf_length] at *
    rw [ih]; simp; omega
omit G HG in
theorem hB_set (hs : List (BitVec 16)) (j : Nat) (h : BitVec 16) (hj : j < hs.length) :
    halfsBytes (hs.set j h) = (halfsBytes hs).take (2 * j) ++ bytesOf 2 h ++ (halfsBytes hs).drop (2 * j + 2) := by
  induction hs generalizing j with
  | nil => simp at hj
  | cons a t ih =>
    cases j with
    | zero => simp [halfsBytes, List.drop_append]
    | succ j =>
      simp only [List.length_cons] at hj
      have := ih j (by omega)
      simp only [halfsBytes, List.set_cons_succ, List.flatMap_cons] at this ⊢
      rw [this, show 2 * (j + 1) = 2 + 2 * j by omega, show 2 + 2 * j + 2 = 2 + (2 * j + 2) by omega,
        List.take_append, List.drop_append]
      simp only [bytesOf_length, List.take_of_length_le (show (bytesOf 2 a).length ≤ 2 + 2 * j by simp),
        List.drop_of_length_le (show (bytesOf 2 a).length ≤ 2 + (2 * j + 2) by simp),
        show 2 + 2 * j - 2 = 2 * j by omega, show 2 + (2 * j + 2) - 2 = 2 * j + 2 by omega,
        List.nil_append, List.append_assoc]
omit G HG in
theorem hB_get (hs : List (BitVec 16)) (j : Nat) (hj : j < hs.length) (w : BitVec 16)
    (h : bytesOf 2 w = ((halfsBytes hs).drop (2 * j)).take 2) : w = hs.getD j 0 := by
  induction hs generalizing j with
  | nil => simp at hj
  | cons a t ih =>
    cases j with
    | zero =>
      simp only [halfsBytes, List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.getD_cons_zero] at h ⊢
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)] at h
      simp only [bytesOf, List.cons.injEq] at h
      obtain ⟨h1, h2, -⟩ := h
      bv_decide
    | succ j =>
      simp only [List.length_cons] at hj
      simp only [halfsBytes, List.flatMap_cons, List.getD_cons_succ] at h ⊢
      rw [show 2 * (j + 1) = 2 + 2 * j by omega, List.drop_append, bytesOf_length,
        List.drop_of_length_le (by simp), List.nil_append, show 2 + 2 * j - 2 = 2 * j by omega] at h
      exact ih j (by omega) h
/-- A growable buffer as `free` takes it. -/
theorem gbuf_old {p : Addr} {cap : Nat} {bs : List Byte} : gbuf p cap bs ⊢ freeable p := by
  unfold gbuf
  iintro ⟨%rest, -, H⟩
  iapply oldBlk_freeable $$ H
omit HG in
theorem rtCtx_code {pm : Perm} : rtCtx pm ⊢ textCode := by
  unfold rtCtx; iintro ⟨-, H, -⟩; iexact H
/-- `xrealloc(p, n)` (`4000832c`) on a growable buffer, `0 < n`. -/
spec_theorem xrealloc_gbuf {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {p : Addr} {cap n : Nat}
    {bs : List Byte} (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (h10 : x 10 = p)
    (h11 : x 11 = BitVec.ofNat 64 n) (hn : bs.length ≤ n) (hn0 : 0 < n) (hn1 : n < 2 ^ 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (x 2 - 160) 20 -∗ rtWorld -∗ gbuf p cap bs -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 160) 20 -∗ rtWorld -∗ gbuf (x' 10) n bs -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&xrealloc#64, x, f⟩) {{ Φ }}

/-! ## Machine arithmetic -/

omit HG in
theorem ptsN_cong {a b : Addr} {dq : DFrac} {p : Perm} {n : Nat} {w w' : BitVec (8 * n)} (h : a = b)
    (hw : w = w') : ptsN a dq p n w ⊢ ptsN b dq p n w' := h ▸ hw ▸ .rfl
omit G HG in
theorem cs_sext_ofNat {a : Nat} (ha : a < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 a) = BitVec.ofNat 64 a := by
  have e : ∀ v : BitVec 32, v < 0x80000000#32 → BitVec.signExtend 64 v = BitVec.setWidth 64 v := by
    intro v hv; bv_decide
  rw [e _ (by apply BitVec.lt_def.2; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp; omega
omit G HG in
theorem cs_lw_ofNat {a : Nat} (ha : a < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a)) = BitVec.ofNat 64 a := by
  rw [show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a) = BitVec.ofNat 32 a by
    apply BitVec.eq_of_toNat_eq; simp <;> omega]
  exact cs_sext_ofNat ha
theorem cs_slliw {n : Nat} (hn : n < 2 ^ 28) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 n)) <<< 1#5) =
      BitVec.ofNat 64 (2 * n) := by
  have e : ∀ v : BitVec 32, BitVec.extractLsb' 0 32 (BitVec.signExtend 64 v) = v := by intro v; bv_decide
  rw [e, show BitVec.ofNat 32 n <<< 1#5 = BitVec.ofNat 32 (2 * n) by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega]
  exact cs_sext_ofNat (by omega)
theorem cs_ext32 (v : BitVec 32) : BitVec.extractLsb' 0 32 (BitVec.signExtend 64 v) = v := by
  bv_decide
/-! ## The code buffers of a `FnState` -/

/-- The code buffers of the `FnState` at `s`: `code`, `len`, `cap`, `depth` and `is_target`. -/
def bufAt (s : Addr) (code : List Byte) (depth : List (BitVec 16)) (tgt : List Byte) : IP :=
  iprop(∃ (pc pd pt : Addr) (cap : Nat),
    ⌜code.length ≤ cap ∧ cap < 2 ^ 17 ∧ code.length ≤ 0xffff ∧ depth.length = code.length ∧ tgt.length = code.length⌝ ∗
    ptsN (s + 16#64) (.own 1) rwPerm 8 pc ∗ ptsN (s + 24#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) ∗
    ptsN (s + 28#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ ptsN (s + 32#64) (.own 1) rwPerm 8 pd ∗
    ptsN (s + 40#64) (.own 1) rwPerm 8 pt ∗
    gbuf pc cap code ∗ gbuf pd (2 * cap) (halfsBytes depth) ∗ gbuf pt cap tgt)
/-- A byte list from a string literal. -/
def cMsg (s : String) : List Byte := s.toList.map fun ch => BitVec.ofNat 8 ch.toNat
/-- The continuation of `emit_byte(s, b)` for its callers. -/
abbrev emitK (x f : Nat → BitVec 64) (fa s : Addr) (code : List Byte) (depth : List (BitVec 16))
    (tgt : List Byte) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 1472) 184 -∗ rtWorld -∗ cpVarsF fa -∗
    bufAt s (code ++ [(x 11).setWidth 8]) (depth ++ [-1]) (tgt ++ [0]) -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
/-- `emit_byte(s, b)` (`40000b08`): append `b` to the code (with an unknown depth and no jump
target), growing the buffers if full; a syntax error once the function has `0xffff` bytes. -/
spec_theorem emit_byte_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
    {code tgt : List Byte} {depth : List (BitVec 16)}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1472 ≤ (x 2).toNat)
    (hal : (x 10).toNat % 8 = 0) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1472) 184 -∗ rtWorld -∗
      bufAt (x 10) code depth tgt -∗ emitK x f fa (x 10) code depth tgt Φ -∗
      WP (AExpr.run ⟨&emit_byte#64, x, f⟩) {{ Φ }}

/-! ## The emitter state -/

/-- The emitter part of the `FnState` at `s` holding `e` (all but the constants and locals). -/
def emAt (s : Addr) (e : Em) : IP :=
  iprop(⌜e.sp ≤ 30000 ∧ e.maxSp ≤ 30000 ∧ -1 ≤ e.lastOp ∧ e.lastOp < 2 ^ 16 ∧ -1 ≤ e.prevOp ∧
      e.prevOp < 2 ^ 16 ∧ e.barrier < 2 ^ 16⌝ ∗
    bufAt s e.code e.depth e.tgt ∗
    ptsN (s + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.sp) ∗
    ptsN (s + 52#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.maxSp) ∗
    ptsN (s + 56#64) (.own 1) rwPerm 1 (if e.pt then 1#8 else 0#8) ∗
    ptsN (s + 24680#64) (.own 1) rwPerm 4 (BitVec.ofInt 32 e.lastOp) ∗
    ptsN (s + 24684#64) (.own 1) rwPerm 4 (BitVec.ofInt 32 e.prevOp) ∗
    ptsN (s + 24688#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.barrier))
omit G HG in
theorem cs_join8 (v : BitVec (8 * 8)) :
    ((BitVec.extractLsb' 32 32 v ++ BitVec.extractLsb' 0 32 v).cast (by decide) : BitVec (8 * 8)) = v := by
  have : ∀ v : BitVec 64, ((BitVec.extractLsb' 32 32 v ++ BitVec.extractLsb' 0 32 v).cast (by decide) : BitVec 64) = v := by
    intro v; bv_decide
  exact this v
theorem cs_split8 {dq : DFrac} {p : Perm} (a : Addr) (v : BitVec (8 * 8)) :
    ptsN a dq p 8 v ⊢ ptsN a dq p 4 (v.extractLsb' 0 32) ∗ ptsN (a + 4) dq p 4 (v.extractLsb' 32 32) := by
  refine .trans ?_ (spec_join a _ _).2
  rw [cs_join8]
omit G HG in
theorem cs_slt {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = decide (a < b) := by
  have h1 : (BitVec.ofNat 64 a).toInt = a := by
    rw [BitVec.toInt_eq_toNat_of_lt] <;> simp <;> omega
  have h2 : (BitVec.ofNat 64 b).toInt = b := by
    rw [BitVec.toInt_eq_toNat_of_lt] <;> simp <;> omega
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, h1, h2]; simp
/-- The continuation of `emit_op_effect(c, op, pops, pushes)`. -/
abbrev eoK (x f : Nat → BitVec 64) (fa s : Addr) (e : Em) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 1520) 190 -∗ rtWorld -∗ cpVarsF fa -∗
    ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
/-- `emit_op_effect(c, op, pops, pushes)` (`40000bec`): emit `op`, recording the depth before it
and the pending jump target; a syntax error if the depth after it exceeds `30000`. -/
spec_theorem emit_op_effect_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {op pops pushes : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1520 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (h11 : x 11 = BitVec.ofNat 64 op) (h12 : x 12 = BitVec.ofNat 64 pops)
    (h13 : x 13 = BitVec.ofNat 64 pushes) (hop : op < 256) (hpo : pops ≤ e.sp) (hpu : pushes ≤ 4) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1520) 190 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      (⌜e.sp - pops + pushes ≤ 30000⌝ -∗ eoK x f fa s (e.emitOpEffect op pops pushes) Φ) -∗
      WP (AExpr.run ⟨&emit_op_effect#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
