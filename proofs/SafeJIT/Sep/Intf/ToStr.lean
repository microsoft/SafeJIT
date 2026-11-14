import SafeJIT.Holds
import SafeJIT.Sep.Intf.Value
import SafeJIT.Sep.Intf.Snprintf

/-! The interface of `SafeJIT.Sep.ToStr`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

/-! ## `to_string`'s state -/

abbrev njA : Addr := &njoining#64
abbrev joinA : Addr := &joining#64
/-- `njoining = nj` and the `joining` stack. -/
def joinSt (nj : Nat) : IP :=
  iprop(⌜nj ≤ 1000⌝ ∗ ptsN njA (.own 1) rwPerm 4 (BitVec.ofNat 32 nj) ∗ slots joinA 1000)
/-- The stack words `to_string` needs at join depth `nj`. -/
def tsW (nj : Nat) : Nat := 202 + 32 * (1000 - nj)
omit G HG in
theorem tsW_ge (nj : Nat) : 202 ≤ tsW nj := by unfold tsW; omega
/-- The continuation of `to_string`. -/
abbrev tsK (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) : IP :=
  iprop(∀ x' f' cs, ⌜Clobbers x x' callerSaved ∧ FAgS f f'⌝ -∗ objAt (x' 10) (.str cs) -∗
    slots (x 2 - BitVec.ofNat 64 (8 * tsW nj)) (tsW nj) -∗ rtWorld -∗ joinSt nj -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
/-- `to_string`'s frame: 28 scratch words and the saved `s2`, `s1`, `s0`, `ra`. -/
abbrev tsF (x : Nat → BitVec 64) : IP :=
  iprop(slots (x 2 - 256) 28 ∗ sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗
    sv (x 2 - 8) (x 1))
/-- The state inside `to_string`. -/
abbrev tsM (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) : IP :=
  iprop(tsF x ∗ slots (x 2 - BitVec.ofNat 64 (8 * tsW nj)) (tsW nj - 32) ∗ rtWorld ∗ joinSt nj ∗
    tsK x f nj Φ)
/-- Registers inside `to_string`. -/
def TS (x y : Nat → BitVec 64) : Prop :=
  Clobbers x y (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) ∧ y 2 = x 2 - 256
omit HG in
/-- Take one word out of `slots`, with a wand to put it back. -/
theorem slot_at {a b : Addr} (i k : Nat) (hi : i < k) (hb : b = a + BitVec.ofNat 64 (8 * i)) :
    slots a k ⊢ word8 b ∗ (word8 b -∗ slots a k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = i + (j + 1) := ⟨k - i - 1, by omega⟩
  iintro H
  ihave ⟨H1, H2⟩ := (slots_split (a := a) (b := b) i (j + 1) hb).1 $$ H
  ihave ⟨Hw, H2⟩ := slots_succ.1 $$ H2
  iframe Hw
  iintro Hw
  iapply (slots_split (a := a) (b := b) i (j + 1) hb).2
  iframe H1
  iapply slots_succ.2
  iframe
/-- `40008c04`: `to_string`'s out-of-memory exit. -/
spec_theorem ts_c04 {y g : Nat → BitVec 64} {os : OS} {pm : Perm} {Φ : Byte → IP}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hsl : 128 ≤ (y 2).toNat) :
    ⊢ textCode -∗ □ rtRo pm -∗ slots (y 2 - 128) 16 -∗ word8 (y 2 + 136) -∗ osIs os -∗ stdStreams os -∗
      Φ 1 -∗ WP (AExpr.run ⟨&to_string+0x710#64, y, g⟩) {{ Φ }}

set_option hygiene false in
/-- Store into word `i` of the frame slots `HF`. -/
macro "ts_st" i:num : tactic => `(tactic| (
  ihave ⟨⟨%w, Hw⟩, HF⟩ := slot_at (a := y 2) (b := y 2 + BitVec.ofNat 64 (8 * $i)) $i 28 (by omega) rfl $$ HF
  sl_step Hc with Hw
  ihave HF := HF $$ [Hw]
  · iexists _; iexact Hw))
omit G HG in
theorem nul_split : ∀ (ws : List Byte), (∃ i, i < ws.length ∧ ws.getD i 0 = 0) →
    ∃ s r, 0 ∉ s ∧ ws = s ++ 0 :: r
  | [], ⟨i, hi, _⟩ => absurd hi (by simp)
  | b :: ws, ⟨i, hi, h⟩ => by
    by_cases hb : b = 0
    · exact ⟨[], ws, by simp, by simp [hb]⟩
    · cases i with
      | zero => simp at h; exact absurd h hb
      | succ i =>
        obtain ⟨s, r, h0, rfl⟩ := nul_split ws ⟨i, by simpa using hi, by simpa using h⟩
        exact ⟨b :: s, r, by simp only [List.mem_cons, not_or]; exact ⟨fun e => hb e.symm, h0⟩, rfl⟩
omit HG in
theorem stdStreams_same {os os' : OS} (h : SameFds os os') : stdStreams os ⊢ stdStreams os' := by
  iintro ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %⟨ho, he, hnz⟩⟩
  iexists po, pe, fo, uo, ao, fe, ue, ae, qo, qe
  iframe; ipureintro; exact ⟨ho.of_same h, he.of_same h, hnz⟩
omit G HG in
theorem fmt_d (a : List (BitVec 64)) (h : 1 ≤ a.length) : ∃ mr, FmtS [37, 100] a [] mr ∧ mr ≤ 64 := by
  have hd := FmtS.dir [100] a [] [] 26 0 ?_ (FmtS.nil _)
  · exact ⟨_, hd, by decide⟩
  · simp [DirS, parseDir, pw, pflags, pnum, pprec, plen, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA,
      Dir.nargs, intMax, h]
/-- The rest of `"function %s() { [bytecode] }"` after `%s(`. -/
def fnQ : List Byte := [41, 32, 123, 32, 91, 98, 121, 116, 101, 99, 111, 100, 101, 93, 32, 125]
/-- The rest of `"function %s() { [native code] }"` after `%s(`. -/
def natQ : List Byte := [41, 32, 123, 32, 91, 110, 97, 116, 105, 118, 101, 32, 99, 111, 100, 101, 93, 32, 125]
section ts
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * tsW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

omit HG hx0 hgp hsp hsl in
theorem ts_close (x : Nat → BitVec 64) (W : Nat) (hW : 32 ≤ W) (hsl : 8 * W ≤ (x 2).toNat) :
    slots (x 2 - BitVec.ofNat 64 (8 * W)) (W - 32) ∗ slots (x 2 - 256) 28 ∗ sv (x 2 - 32) (x 18) ∗
      sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1) ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * W)) W := by
  iintro ⟨Hl, Hs, H0, H1, H2, H3⟩
  obtain ⟨V, rfl⟩ : ∃ V, W = V + 32 := ⟨W - 32, by omega⟩
  rw [show V + 32 - 32 = V by omega]
  iapply (slots_split (a := x 2 - BitVec.ofNat 64 (8 * (V + 32))) (b := x 2 - 256) V 32 (by bv_omega)).2
  iframe Hl
  iapply (slots_split (a := x 2 - 256) (b := x 2 - 32) 28 4 (by bv_omega)).2
  iframe Hs
  iapply slots_succ.2; isplitl [H0]; · iexists _; iexact H0
  iapply slots_succ.2; isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
  iapply slots_succ.2; isplitl [H2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H2
  iapply slots_succ.2; isplitl [H3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H3
  simp only [slots]; iempintro
/-- `400086dc`: return `s0`. -/
spec_theorem ts_ret {y g : Nat → BitVec 64} {cs : List Byte} (hy : TS x y) (hg : FAgS f g) :
    ⊢ textCode -∗ objAt (y 8) (.str cs) -∗ tsM x f nj Φ -∗
      WP (AExpr.run ⟨&to_string+0x1ec#64, y, g⟩) {{ Φ }}

omit HG hx0 hgp hsp hsl in
theorem tsB_open (x : Nat → BitVec 64) :
    slots (x 2 - 256) 28 ⊢ slots (x 2 - 256) 8 ∗ anyBytes (x 2 - 192) 64 ∗ slots (x 2 - 128) 12 := by
  iintro H
  ihave ⟨H0, H⟩ := (slots_split (a := x 2 - 256) (b := x 2 - 192) 8 20 (by bv_omega)).1 $$ H
  ihave ⟨H1, H2⟩ := (slots_split (a := x 2 - 192) (b := x 2 - 128) 8 12 (by bv_omega)).1 $$ H
  ihave H1 := slots_any 8 _ $$ H1
  iframe
/-- The state with the buffer at `sp + 64` holding `buf`. -/
abbrev tsMB (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) (buf : List Byte) : IP :=
  iprop((slots (x 2 - 256) 8 ∗ bytesAt (x 2 - 192) rwPerm buf ∗ slots (x 2 - 128) 12) ∗
    (sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1)) ∗
    slots (x 2 - BitVec.ofNat 64 (8 * tsW nj)) (tsW nj - 32) ∗ rtWorld ∗ joinSt nj ∗ tsK x f nj Φ)
/-- `400086a0`: `return str_new(buf, strlen(buf))`, inlined. -/
spec_theorem ts_tail {y g : Nat → BitVec 64} {s r : List Byte} (hy : TS x y) (hg : FAgS f g)
    (h9 : y 9 = x 2 - 192) (hs : 0 ∉ s) (hl : s.length + 1 + r.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsMB x f nj Φ (s ++ 0 :: r) -∗
      WP (AExpr.run ⟨&to_string+0x1a8#64, y, g⟩) {{ Φ }}

omit HG hx0 hgp hsp hsl in
/-- Read/write access to the `n`-byte word at offset `i` of a byte range. -/
theorem buf_acc {a : Addr} (bs : List Byte) (i n : Nat) (h : i + n ≤ bs.length) :
    bytesAt a rwPerm bs ⊢ ptsN (a + BitVec.ofNat 64 i) (.own 1) rwPerm n
        (wordOf ((bs.drop i).take n) |>.cast (by simp; omega)) ∗
      (∀ w, ptsN (a + BitVec.ofNat 64 i) (.own 1) rwPerm n w -∗
        bytesAt a rwPerm (bs.take i ++ bytesOf n w ++ bs.drop (i + n))) := by
  iintro H
  ihave ⟨H1, Hw, H2⟩ := (bytes_word bs i n a h).1 $$ H
  iframe Hw
  iintro %w Hw
  iapply (bytesQ_set_word bs i n a w h).1
  iframe
omit hx0 hgp hsp hsl in
theorem tsM_open : tsM x f nj Φ ⊢ ∃ bs, ⌜bs.length = 64⌝ ∗ tsMB x f nj Φ bs := by
  iintro ⟨⟨Hs, HSv⟩, Hl, HW, HJ, K⟩
  ihave ⟨H0, Hb, H2⟩ := tsB_open x $$ Hs
  unfold anyBytes
  icases Hb with ⟨%bs, %hl, Hb⟩
  iexists bs; isplitr; · ipureintro; exact hl
  isplitl [H0 Hb H2]; · iframe
  iframe
/-- `400086f8`: `"true"`. -/
spec_theorem ts_true {y g : Nat → BitVec 64} (hy : TS x y) (hg : FAgS f g) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsM x f nj Φ -∗ WP (AExpr.run ⟨&to_string+0x208#64, y, g⟩) {{ Φ }}

/-- `4000879c`: `"false"`. -/
spec_theorem ts_false {y g : Nat → BitVec 64} (hy : TS x y) (hg : FAgS f g) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsM x f nj Φ -∗ WP (AExpr.run ⟨&to_string+0x308#64, y, g⟩) {{ Φ }}

/-- `4000884c`: `"null"`. -/
spec_theorem ts_null {y g : Nat → BitVec 64} (hy : TS x y) (hg : FAgS f g) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsM x f nj Φ -∗ WP (AExpr.run ⟨&to_string+0x3b8#64, y, g⟩) {{ Φ }}

/-- `40008904`: `"0"`. -/
spec_theorem ts_zero {y g : Nat → BitVec 64} (hy : TS x y) (hg : FAgS f g) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsM x f nj Φ -∗ WP (AExpr.run ⟨&to_string+0x444#64, y, g⟩) {{ Φ }}

/-- `400088c4`: `"undefined"`, copied from the read-only data. -/
spec_theorem ts_undef {y g : Nat → BitVec 64} (hy : TS x y) (hg : FAgS f g) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsM x f nj Φ -∗ WP (AExpr.run ⟨&to_string+0x404#64, y, g⟩) {{ Φ }}

/-- `40008684`: `snprintf(buf, 64, "%d", (int)v)`. -/
spec_theorem ts_int {y g : Nat → BitVec 64} (hy : TS x y) (hg : FAgS f g) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsM x f nj Φ -∗ WP (AExpr.run ⟨&to_string+0x18c#64, y, g⟩) {{ Φ }}

/-- `40008914`: `"NaN"`. -/
spec_theorem ts_nan {y g : Nat → BitVec 64} (hy : TS x y) (hg : FAgS f g) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsM x f nj Φ -∗ WP (AExpr.run ⟨&to_string+0x454#64, y, g⟩) {{ Φ }}

/-- `400088b8`: `"Infinity"`. -/
spec_theorem ts_inf {y g : Nat → BitVec 64} (hy : TS x y) (hg : FAgS f g) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsM x f nj Φ -∗ WP (AExpr.run ⟨&to_string+0x3f8#64, y, g⟩) {{ Φ }}

/-- `40008bc4`: `"-Infinity"`. -/
spec_theorem ts_ninf {y g : Nat → BitVec 64} (hy : TS x y) (hg : FAgS f g) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsM x f nj Φ -∗ WP (AExpr.run ⟨&to_string+0x6c0#64, y, g⟩) {{ Φ }}

/-- `400088e4` / `40008870`: `snprintf(buf, 64, "function %s() { … }", name)`. -/
spec_theorem ts_named {y g : Nat → BitVec 64} {pc fa nm : Addr} {q s : List Byte} {pn : Perm}
    (hy : TS x y) (hg : FAgS f g)
    (hk : (pc = &to_string+0x424#64 ∧ fa = &"function %s() { [bytecode] }"#64 ∧ q = fnQ) ∨
      (pc = &to_string+0x94#64 ∧ fa = &"function %s() { [native code] }"#64 ∧ q = natQ))
    (hpn : pn.r = true) (hnm : nm ≠ 0) (hsn : s.length < 2 ^ 32) (h0s : 0 ∉ s)
    (hp8 : (y 8).toNat % 16 = 0) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ptsN (y 8 + 8#64) .discard rwPerm 8 nm -∗
      □ bytesQ nm .discard pn (s ++ [0]) -∗ tsM x f nj Φ -∗ WP (AExpr.run ⟨pc, y, g⟩) {{ Φ }}

end ts
end SafeJIT.Sep
