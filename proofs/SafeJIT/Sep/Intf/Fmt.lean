import SafeJIT.Holds
import SafeJIT.Sep.Intf.Stdio

/-! The interface of `SafeJIT.Sep.Fmt`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-!
# Separation-logic specs for the formatting sink (`src/libc/fmt.c`)

A `sink` either buffers into a caller-owned byte array (`snprintf`/`sprintf`) or writes to a
`FILE` (`vfprintf`).  `sinkAt os o acc r` owns the sink, which has emitted `acc`, and a
budget of `r` more bytes.  A buffer holds the prefix of `acc` that fits.
-/
namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
variable [G : EngineGS]
set_option linter.unusedSectionVars false

/-- Half ownership of a sink header field. -/
abbrev sinkQ : DFrac := .own (Qp.half 1)
theorem ptsC_halves {a : Addr} {c : Cell} : a ↦ₘ c ⊣⊢ (a ↦ₘ{sinkQ} c) ∗ (a ↦ₘ{sinkQ} c) := by
  unfold ptsC
  have := (ghost_map_elem_fractional (GF := EngineS) (H := MemF) G.γm a c).fractional (Qp.half 1) (Qp.half 1)
  rw [Qp.half_add_half] at this
  exact this
theorem ptsN_halves {p : Perm} : ∀ (n : Nat) (a : Addr) (w : BitVec (8 * n)),
    ptsN a (.own 1) p n w ⊣⊢ ptsN a sinkQ p n w ∗ ptsN a sinkQ p n w
  | 0, _, _ => by
    simp only [ptsN]; constructor
    · iintro -; isplitl []; · iempintro
      iempintro
    · iintro -; iempintro
  | n + 1, a, w => by
    simp only [ptsN]; constructor
    · iintro ⟨H, R⟩
      ihave ⟨H1, H2⟩ := ptsC_halves.1 $$ H
      ihave ⟨R1, R2⟩ := (ptsN_halves n _ _).1 $$ R
      isplitl [H1 R1]
      · isplitl [H1]; · iexact H1
        iexact R1
      · isplitl [H2]; · iexact H2
        iexact R2
    · iintro ⟨H, H'⟩
      icases H with ⟨H1, R1⟩
      icases H' with ⟨H2, R2⟩
      isplitl [H1 H2]
      · iapply ptsC_halves.2; isplitl [H1]; · iexact H1
        iexact H2
      · iapply (ptsN_halves n _ _).2; isplitl [R1]; · iexact R1
        iexact R2
omit G in
theorem bv_eq_of_pieces {n : Nat} {w1 w2 : BitVec (8 * (n + 1))}
    (h0 : w1.extractLsb' 0 8 = w2.extractLsb' 0 8) (h1 : w1.extractLsb' 8 (8 * n) = w2.extractLsb' 8 (8 * n)) :
    w1 = w2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h : i < 8
  · have := congrArg (·.getLsbD i) h0; simpa [h] using this
  · have := congrArg (·.getLsbD (i - 8)) h1
    simp [show i - 8 < 8 * n by omega, show 8 + (i - 8) = i by omega] at this; exact this
theorem ptsN_agree {p : Perm} {dq1 dq2 : DFrac} : ∀ (n : Nat) (a : Addr) (w1 w2 : BitVec (8 * n)),
    ptsN a dq1 p n w1 ∗ ptsN a dq2 p n w2 ⊢ ⌜w1 = w2⌝
  | 0, _, w1, w2 => by
    iintro -; ipureintro; apply BitVec.eq_of_getLsbD_eq; intro i hi; omega
  | n + 1, a, w1, w2 => by
    simp only [ptsN]
    iintro ⟨H, H'⟩
    icases H with ⟨H1, R1⟩
    icases H' with ⟨H2, R2⟩
    unfold ptsC
    ihave %h1 := ghost_map_elem_agree (GF := EngineS) (H := MemF) $$ [$H1 $H2]
    ihave %h2 := ptsN_agree n _ _ _ $$ [$R1 $R2]
    ipureintro
    exact bv_eq_of_pieces (Cell.mk.inj h1).2 h2
/-- The buffer of a buffer-mode sink that has emitted `acc` and has room for `r` more bytes:
`buf[0, min (|acc| + r) (cap - 1))` may still be written and starts with the part of `acc`
that fits; nothing wraps around. -/
abbrev sinkBuf (o : Addr) (acc : List Byte) (r : Nat) : IP :=
  iprop(∃ (buf cap : BitVec 64) (ws : List Byte), ptsN (o + 8) sinkQ rwPerm 8 buf ∗
    ptsN (o + 8 + 8) sinkQ rwPerm 8 cap ∗
    ⌜acc.length + r + 1 < 2 ^ 64 ∧ ws.length = min (acc.length + r) (cap.toNat - 1) ∧
      ∀ j, j < acc.length → j < cap.toNat - 1 → ws.getD j 0 = acc.getD j 0⌝ ∗ bytesAt buf rwPerm ws)
/-- The stream of a `FILE`-mode sink: an output descriptor of `os`. -/
abbrev sinkFile (os : OS) (o fp : Addr) : IP :=
  iprop(word8 (o + 8) ∗ word8 (o + 8 + 8) ∗ ∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt fp fd u af pos)
/-- A `sink {FILE *f; char *buf; size_t cap; size_t len}` at `o` that has emitted `acc` and can
take `r` more bytes. -/
def sinkAt (os : OS) (o : Addr) (acc : List Byte) (r : Nat) : IP :=
  iprop(⌜o.toNat % 8 = 0 ∧ o.toNat + 32 < 2 ^ 64⌝ ∗ ∃ fp : BitVec 64,
    ptsN o sinkQ rwPerm 8 fp ∗ ptsN (o + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 acc.length) ∗
    ((⌜fp = 0⌝ ∗ sinkBuf o acc r) ∨ (⌜fp ≠ 0⌝ ∗ sinkFile os o fp)))
omit G in
theorem getD_append_l {l l' : List Byte} {j : Nat} (h : j < l.length) : (l ++ l').getD j 0 = l.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
omit G in
theorem getD_append_r {l l' : List Byte} {j : Nat} (h : l.length ≤ j) :
    (l ++ l').getD j 0 = l'.getD (j - l.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]
omit G in
theorem getD_set_ext {ws L : List Byte} {k : Nat} {b : Byte} {Q : Nat → Prop} (hk : k < ws.length)
    (h : ∀ j, j < k → Q j → ws.getD j 0 = L.getD j 0) (hb : b = L.getD k 0) :
    ∀ j, j < k + 1 → Q j → (ws.set k b).getD j 0 = L.getD j 0 := by
  intro j hj hq
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : k = j
  · subst e; simp [hk, hb, List.getD_eq_getElem?_getD]
  · simp only [e, if_false]; rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
    exact h j (by omega) hq
theorem anyBytes_of {a : Addr} {n : Nat} {ws : List Byte} (h : ws.length = n) :
    bytesAt a rwPerm ws ⊢ anyBytes a n := by
  iintro H; unfold anyBytes; iexists ws; isplitr; · ipureintro; exact h
  iexact H
section out
variable (x f : Nat → BitVec 64) (os : OS) (acc : List Byte) (dq : DFrac) (p : Perm) (bs : List Byte) (r : Nat)
  (Φ : Byte → IP)

/-- The continuation of `out(o, p, n)`. -/
abbrev outK : IP :=
  iprop(∀ os' x', ⌜Clobbers x x' callerSaved ∧ SameFds os os'⌝ -∗ slots (x 2 - 128) 16 -∗
    osIs os' -∗ sinkAt os' (x 10) (acc ++ bs) (r - bs.length) -∗ bytesQ (x 11) dq p bs -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
variable {x f os acc dq p bs r Φ}

set_option hygiene false in
/-- Reassemble `out`'s `slots (x 2 - 128) 16` from `HL` and `H0` … `H3`. -/
macro "out_slots" : tactic => `(tactic| (
  iapply (slots_split (a := x 2 - 128) (b := x 2 - 32) 12 4 (by bv_omega)).2
  isplitl [HL]; · iexact HL
  iapply slots_succ.2; isplitl [H0]; · first | iexact H0 | (iexists _; iexact H0)
  iapply slots_succ.2; isplitl [H1]; · first | iexact H1 | (iexists _; iexact H1)
  iapply slots_succ.2; isplitl [H2]; · first | iexact H2 | (iexists _; iexact H2)
  iapply slots_succ.2; isplitl [H3]; · first | iexact H3 | (iexists _; iexact H3)
  iempintro))
/-- `out(o, p, n)` (`4000b21c`): emit `p[0..n)` to the sink `o`. -/
spec_theorem out_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hlen : bs.length = (x 12).toNat)
    (hpr : p.r = true) (hr : bs.length ≤ r) :
    ⊢ textCode -∗ slots (x 2 - 128) 16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ bytesQ (x 11) dq p bs -∗
      outK x f os acc dq p bs r Φ -∗ WP (AExpr.run ⟨&out#64, x, f⟩) {{ Φ }}

end out
theorem bytesAt_rep_add (a : Addr) (c : Byte) (m k : Nat) :
    bytesAt a rwPerm (List.replicate (m + k) c) ⊣⊢
      bytesAt a rwPerm (List.replicate m c) ∗
      bytesAt (a + BitVec.ofNat 64 m) rwPerm (List.replicate k c) := by
  rw [← List.replicate_append_replicate]
  have := bytesQ_append (dq := .own 1) (p := rwPerm) (List.replicate m c) (List.replicate k c) a
  simp only [List.length_replicate] at this
  exact this
section pad
variable (f : Nat → BitVec 64) (Φ : Byte → IP) (s o : Addr) (c : Byte)

variable {f Φ s o c}

end pad

omit G in
theorem bytesOf_join (l z : BitVec 32) :
    bytesOf 8 ((z ++ l).cast (by decide)) = bytesOf 4 l ++ bytesOf 4 z := by
  simp only [bytesOf, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide
omit G in
theorem join_zero (l z : BitVec 32) :
    ((z ++ l).cast (by decide) : BitVec (8 * 8)) = 0 ↔ l = 0 ∧ z = 0 := by
  constructor
  · intro h; constructor <;> bv_decide
  · rintro ⟨rfl, rfl⟩; bv_decide
/-- `left` and `zero` of a format spec read as one word. -/
theorem spec_join {dq : DFrac} {p : Perm} (a : Addr) (l z : BitVec 32) :
    ptsN a dq p 4 l ∗ ptsN (a + 4) dq p 4 z ⊣⊢ ptsN a dq p 8 ((z ++ l).cast (by decide)) := by
  rw [ptsN_eq_bytes 8, bytesOf_join, ptsN_eq_bytes 4 a, ptsN_eq_bytes 4 (a + 4)]
  have := bytesQ_append (dq := dq) (p := p) (bytesOf 4 l) (bytesOf 4 z) a
  simp only [bytesOf_length] at this
  exact this.symm
/-- Bytes in multiples of 8 are stack slots. -/
theorem bytes_slots : ∀ (k : Nat) (a : Addr) (bs : List Byte), bs.length = 8 * k →
    bytesAt a rwPerm bs ⊢ slots a k
  | 0, _, bs, h => by
    rw [List.length_eq_zero_iff.1 (by omega : bs.length = 0)]; exact .rfl
  | k + 1, a, bs, h => by
    refine (bytesQ_split bs 8 a).1.trans ?_
    simp only [slots]
    obtain ⟨w, hw⟩ := bytesOf_surj (n := 8) (bs := bs.take 8) (by simp; omega)
    refine sep_mono ?_ ?_
    · rw [← hw, ← ptsN_eq_bytes]; iintro H; iexists w; iexact H
    · rw [Nat.min_eq_left (by omega)]
      exact bytes_slots k _ _ (by simp; omega)
/-- Four stores of the word `w = c c c c c c c c` fill a 32-byte chunk with `c`. -/
theorem chunk_fill (a w : BitVec 64) (c : Byte) (hw : bytesOf 8 w = List.replicate 8 c) :
    ptsN a (.own 1) rwPerm 8 w ∗ ptsN (a + 8) (.own 1) rwPerm 8 w ∗ ptsN (a + 8 + 8) (.own 1) rwPerm 8 w ∗
      ptsN (a + 8 + 8 + 8) (.own 1) rwPerm 8 w ⊢ bytesAt a rwPerm (List.replicate 32 c) := by
  simp only [ptsN_eq_bytes 8, hw]
  refine .trans ?_ (bytesAt_rep_add a c 8 24).2
  refine sep_mono .rfl ?_
  refine .trans ?_ (bytesAt_rep_add _ c 8 16).2
  refine sep_mono .rfl ?_
  refine .trans ?_ (bytesAt_rep_add _ c 8 8).2
  refine sep_mono (bytesAt_mv (by bv_omega)) (bytesAt_mv (by bv_omega))
/-! ## `field` -/

set_option hygiene false in
/-- `Clobbers x z callerSaved` after `field`'s epilogue, from `hy : Clobbers x y fdClob` and `h2`. -/
macro "fd_clob" hy:ident : tactic => `(tactic| (
  intro j hj
  by_cases hj' : j ∈ fdClob
  · simp only [fdClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj hj'
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
    all_goals first
      | (exfalso; omega)
      | (simp (disch := decide) only [updX_same, updX_ne]; done)
      | (simp (disch := decide) only [updX_same, updX_ne]; rw [h2]; bv_omega)
  · simp only [fdClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj'
    simp (disch := omega) only [updX_ne]
    exact $hy j (by simp only [fdClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or]; omega)))
def padIf (p : Prop) [Decidable p] (k : Nat) (c : Byte) : List Byte := if p then List.replicate k c else []
/-- `width - len` if positive. -/
def fieldFill (width : BitVec 64) (pre : List Byte) (zeros : Nat) (body : List Byte) : Nat :=
  width.toNat - (pre.length + zeros + body.length)
/-- What `field` emits. -/
def fieldOut (left zero : BitVec 32) (width : BitVec 64) (pre : List Byte) (zeros : Nat) (body : List Byte) :
    List Byte :=
  padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32 ++ pre ++
    padIf (left = 0 ∧ zero ≠ 0) (fieldFill width pre zeros body) 48 ++ List.replicate zeros 48 ++ body ++
    padIf (left ≠ 0) (fieldFill width pre zeros body) 32
/-- A format spec's `left`, `zero` and `width`. -/
abbrev specAt (a : Addr) (left zero : BitVec 32) (width : BitVec 64) : IP :=
  iprop(ptsN a (.own 1) rwPerm 4 left ∗ ptsN (a + 4) (.own 1) rwPerm 4 zero ∗
    ptsN (a + 8) (.own 1) rwPerm 8 width)
/-- The registers `field` may change before restoring. -/
abbrev fdClob : List Nat := 1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: 22 :: 23 :: 24 :: 25 :: 26 :: callerSaved
section field
variable (x f : Nat → BitVec 64) (os : OS) (acc : List Byte) (r : Nat) (left zero : BitVec 32) (width : BitVec 64)
  (dqp : DFrac) (pp : Perm) (pre : List Byte) (zeros : Nat) (dqb : DFrac) (pb : Perm) (body : List Byte)
  (Φ : Byte → IP)

/-- The continuation of `field`. -/
abbrev fieldK : IP :=
  iprop(∀ os' x', ⌜Clobbers x x' callerSaved ∧ SameFds os os'⌝ -∗ slots (x 2 - 272) 34 -∗
    osIs os' -∗
    sinkAt os' (x 10) (acc ++ fieldOut left zero width pre zeros body)
      (r - (fieldOut left zero width pre zeros body).length) -∗
    specAt (x 11) left zero width -∗ bytesQ (x 12) dqp pp pre -∗ bytesQ (x 15) dqb pb body -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
variable {x f os acc r left zero width dqp pp pre zeros dqb pb body Φ}

theorem slots_four (a : Addr) : slots a 4 ⊢ word8 a ∗ word8 (a + 8) ∗ word8 (a + 8 + 8) ∗ word8 (a + 8 + 8 + 8) := by
  simp only [slots]; iintro ⟨H0, H1, H2, H3, -⟩; iframe H0 H1 H2 H3
theorem slots_four_close (a : Addr) : word8 a ∗ word8 (a + 8) ∗ word8 (a + 8 + 8) ∗ word8 (a + 8 + 8 + 8) ⊢ slots a 4 := by
  simp only [slots]; iintro ⟨H0, H1, H2, H3⟩; iframe H0 H1 H2 H3
theorem slots_two (a : Addr) : slots a 2 ⊣⊢ word8 a ∗ word8 (a + 8) := by
  simp only [slots]
  constructor
  · iintro ⟨H0, H1, -⟩; iframe H0 H1
  · iintro ⟨H0, H1⟩; iframe H0 H1
spec_theorem field_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0)
    (hpp : pp.r = true) (hpb : pb.r = true) (hp : x 13 = BitVec.ofNat 64 pre.length)
    (hz : x 14 = BitVec.ofNat 64 zeros) (hb : x 16 = BitVec.ofNat 64 body.length)
    (hn : pre.length + zeros + body.length < 2 ^ 64) (hr : (fieldOut left zero width pre zeros body).length ≤ r) :
    ⊢ textCode -∗ slots (x 2 - 272) 34 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗
      specAt (x 11) left zero width -∗ bytesQ (x 12) dqp pp pre -∗ bytesQ (x 15) dqb pb body -∗
      fieldK x f os acc r left zero width dqp pp pre zeros dqb pb body Φ -∗
      WP (AExpr.run ⟨&field#64, x, f⟩) {{ Φ }}

end field

section fmtint
variable (f : Nat → BitVec 64) (Φ : Byte → IP) (sp : Addr)

variable {f Φ sp}

omit G in
theorem fieldOut_len' (left zero : BitVec 32) (width : BitVec 64) (pre : List Byte) (zeros : Nat)
    (body : List Byte) : (fieldOut left zero width pre zeros body).length =
      pre.length + zeros + body.length + fieldFill width pre zeros body := by
  simp only [fieldOut, padIf, List.length_append, List.length_replicate]
  by_cases h : left = 0#32 <;> by_cases h' : zero = 0#32 <;> simp [h, h'] <;> omega
/-- A bound on the length of `fmt_int`'s output. -/
def intMax (width : BitVec 64) (prec : BitVec 32) : Nat := max width.toNat (26 + prec.toInt.toNat)
theorem slots_any : ∀ (k : Nat) (a : Addr), slots a k ⊢ anyBytes a (8 * k)
  | 0, a => by
    iintro -; unfold anyBytes; iexists []; isplitr
    · ipureintro; rfl
    · simp only [bytesQ_nil]; iempintro
  | k + 1, a => by
    iintro H
    ihave ⟨⟨%w, Hw⟩, Hr⟩ := slots_succ.1 $$ H
    ihave Hr := slots_any k (a + 8) $$ Hr
    unfold anyBytes
    icases Hr with ⟨%bs, %hbs, Hb⟩
    iexists bytesOf 8 w ++ bs
    isplitr
    · ipureintro; simp [bytesOf_length, hbs]; omega
    iapply (bytesQ_append _ _ a).2
    rw [ptsN_eq_bytes] 
    isplitl [Hw]
    · iexact Hw
    · rw [bytesOf_length]; iexact Hb
section intk
variable (x f : Nat → BitVec 64) (os : OS) (acc : List Byte) (r : Nat) (left : BitVec 32) (width : BitVec 64)
  (prec : BitVec 32) (Φ : Byte → IP)

/-- The continuation of `fmt_int`. -/
abbrev intK : IP :=
  iprop(∀ os' x' out zero', ⌜Clobbers x x' callerSaved ∧ SameFds os os' ∧ out.length ≤ intMax width prec⌝ -∗
    slots (x 2 - 320) 40 -∗ osIs os' -∗ sinkAt os' (x 10) (acc ++ out) (r - out.length) -∗
    specAt (x 11) left zero' width -∗ ptsN (x 11 + 16) (.own 1) rwPerm 4 prec -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
variable {x f os acc r left width prec Φ} {zero : BitVec 32}

/-- `fmt_int(o, spec, v, neg, base, upper)` (`&fmt_int`) emits at most `intMax width prec` bytes. -/
spec_theorem fmt_int_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm pd : Perm)
    (hpm : pm.r = true) (hpd : pd.r = true) (du dl : List Byte) (hdu : du.length = 16) (hdl : dl.length = 16)
    (hneg : x 13 = 0 ∨ x 13 = 1) (hb1 : 0 < (x 14).toNat) (hb2 : (x 14).toNat ≤ 16)
    (hr : intMax width prec ≤ r) :
    ⊢ textCode -∗ □ bytesQ &"0123456789ABCDEF"#64 .discard pd du -∗ □ bytesQ &"0123456789abcdef"#64 .discard pd dl -∗
      □ bytesQ &"-"#64 .discard pm [45] -∗ slots (x 2 - 320) 40 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗
      specAt (x 11) left zero width -∗ ptsN (x 11 + 16) (.own 1) rwPerm 4 prec -∗
      intK x f os acc r left width prec Φ -∗ WP (AExpr.run ⟨&fmt_int#64, x, f⟩) {{ Φ }}

end intk
end fmtint

end SafeJIT.Sep
