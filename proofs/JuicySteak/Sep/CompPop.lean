/-
`emit_pop` and its peepholes, with forward `memmove` in the separation logic.
-/
import JuicySteak.Sep.CompOps

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]

/-! ## Forward `memmove`

The destination `d` lies `k > 0` bytes below the source; the `n` bytes are copied front to
back, so each source byte is read before it is overwritten. The region from `d` to the end of
the source, `R`, ends up as `R.drop k ++ R.drop n`. -/

omit G HG in
theorem mm_step {R : List Byte} {k i : Nat} (h : k + i < R.length) :
    (((R.drop k).take i ++ R.drop i).set i (R.getD (k + i) 0)) = (R.drop k).take (i + 1) ++ R.drop (i + 1) := by
  have hl : ((R.drop k).take i).length = i := by simp; omega
  rw [List.set_append_right _ _ (by omega), hl, Nat.sub_self]
  rw [List.drop_eq_getElem_cons (show i < R.length by omega), List.set_cons_zero,
    List.take_add_one, List.append_assoc]
  congr 1
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop, show k + i < R.length from h]

omit HG in
theorem memmove_fwd_loop (f : Nat → BitVec 64) (Φ : Byte → IP) (d : Addr) (k n : Nat) (R : List Byte)
    (hR : R.length = k + n) (hov : d.toNat + k + n < 2 ^ 64) :
    ∀ m i (x : Nat → BitVec 64), n - i = m → i < n → x 0 = 0 →
    x 15 = d + BitVec.ofNat 64 (k + i) → x 14 = d + BitVec.ofNat 64 i →
    x 12 = d + BitVec.ofNat 64 (k + n) →
    ⊢ textCode -∗ bytesAt d rwPerm ((R.drop k).take i ++ R.drop i) -∗
      (bytesAt d rwPerm (R.drop k ++ R.drop n) -∗ ∀ x', ⌜Clobbers x x' [13, 14, 15]⌝ -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&memmove+0x18#64, x, f⟩) {{ Φ }}
  | 0, i, x, hm, hi, _, _, _, _ => absurd hm (by omega)
  | m + 1, i, x, hm, hi, hx0, h15, h14, h12 => by
    iintro #Hc Hb K
    have hl : ((R.drop k).take i ++ R.drop i).length = k + n := by simp; omega
    have hg : ((R.drop k).take i ++ R.drop i).getD (k + i) 0 = R.getD (k + i) 0 := by
      have h1 : ((R.drop k).take i).length = i := by simp; omega
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (show ((R.drop k).take i).length ≤ k + i by omega), h1, List.getElem?_drop]
      congr 2; omega
    ihave ⟨Hr, Kr⟩ := bytesQ_read _ (k + i) d (by omega) $$ Hb
    rw [hg]
    sl_step Hc with Hr
    all_goals try (rw [h15])
    ihave Hb := Kr $$ Hr
    sl_step Hc
    sl_step Hc
    ihave ⟨Hw, Kw⟩ := bytesQ_write _ i d (by omega) $$ Hb
    sl_step Hc with Hw
    all_goals try (rw [h14]; bv_omega)
    ihave Hb := Kw $$ %_ Hw
    rw [mm_step (by omega)]
    sl_step Hc
    by_cases hn : i + 1 = n
    · subst hn
      rw [if_neg (by simp only [Decidable.not_not]; rw [h15, h12]; bv_omega)]
      sl_step Hc
      rw [List.take_of_length_le (by simp; omega)]
      iapply K $$ Hb
      ipureintro
      clobbers
    · rw [if_pos (by rw [h15, h12]; bv_omega)]
      have IH := memmove_fwd_loop f Φ d k n R hR hov m (i + 1)
        (updX (updX (updX x 13 (BitVec.setWidth 64 (R.getD (k + i) 0))) 15 (x 15 + 1#64)) 14 (x 14 + 1#64))
        (by omega) (by omega) (by simpa using hx0) (by simp [h15]; bv_omega) (by simp [h14]; bv_omega)
        (by simp [h12])
      simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot] at IH
      iapply IH $$ Hc Hb
      iintro Hb %x' %hx'
      iapply K $$ Hb
      ipureintro
      exact Clobbers.trans (by clobbers) (hx'.mono (by simp))

omit HG in
/-- `memmove(d, d + k, n)` with `0 < k`: a forward copy within the region `R` from `d`. -/
theorem memmove_fwd_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) (d : Addr) (k n : Nat) (R : List Byte)
    (hR : R.length = k + n) (hk : 0 < k) (hn : 0 < n) (hov : d.toNat + k + n < 2 ^ 64) (hx0 : x 0 = 0)
    (h10 : x 10 = d) (h11 : x 11 = d + BitVec.ofNat 64 k) (h12 : x 12 = BitVec.ofNat 64 n) :
    ⊢ textCode -∗ bytesAt d rwPerm R -∗
      (bytesAt d rwPerm (R.drop k ++ R.drop n) -∗ ∀ x', ⌜Clobbers x x' [12, 13, 14, 15]⌝ -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&memmove#64, x, f⟩) {{ Φ }} := by
  iintro #Hc Hb K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [if_neg (by rw [h10, h11, h12]; bv_omega)]
  sl_step Hc
  rw [if_neg (by rw [h12]; bv_omega)]
  sl_step Hc
  have L := memmove_fwd_loop f Φ d k n R hR hov n 0
    (updX (updX (updX (updX x 13 (x 10 - x 11)) 15 (x 11)) 14 (x 10)) 12 (x 11 + x 12))
    (by omega) hn (by simpa using hx0) (by simp [h11]) (by simp [h10]) (by simp [h11, h12]; bv_omega)
  simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot] at L
  simp only [List.take_zero, List.drop_zero, List.nil_append] at L
  iapply L $$ Hc Hb
  iintro Hb %x' %hx'
  iapply K $$ Hb
  ipureintro
  exact Clobbers.trans (by clobbers) (hx'.mono (by simp))

/-! ## Buffer access -/

omit HG in
/-- A range of `n` bytes at offset `i` of the contents of a growable buffer. -/
theorem gbuf_range {p : Addr} {cap : Nat} {bs : List Byte} (i n : Nat) (h : i + n ≤ bs.length) (hn : 0 < n) :
    gbuf p cap bs ⊢ ⌜(p + BitVec.ofNat 64 i).toNat = p.toNat + i ∧ p.toNat + i + n < 2 ^ 64⌝ ∗
      bytesAt (p + BitVec.ofNat 64 i) rwPerm ((bs.drop i).take n) ∗
      ∀ R, ⌜R.length = n⌝ -∗ bytesAt (p + BitVec.ofNat 64 i) rwPerm R -∗
        gbuf p cap (bs.take i ++ R ++ bs.drop (i + n)) := by
  unfold gbuf
  iintro ⟨%rest, %hr, Ho⟩
  have hne : bs ++ rest ≠ [] := by intro e; have := congrArg List.length e; simp only [List.length_append, List.length_nil] at this; omega
  ihave ⟨%hm, Hb, K⟩ := oldBlk_bytes hne $$ Ho
  simp only [List.length_append] at hm
  ihave ⟨Hr, KR⟩ := bytesQ_mid (bs ++ rest) i n p (by simp only [List.length_append]; omega) $$ Hb
  isplitr
  · ipureintro; refine ⟨?_, by omega⟩; simp [BitVec.toNat_add]; omega
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  iframe Hr
  iintro %R %hl HR
  ihave Hb := KR $$ %R %hl HR
  iexists rest
  isplitr
  · ipureintro; simp only [List.length_append, List.length_take, List.length_drop]; omega
  rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
  simp only [List.append_assoc]
  iapply K $$ %_ %(by simp only [List.length_append, List.length_take, List.length_drop]; omega) Hb

omit HG in
/-- Read access to byte `i` of the contents of a growable buffer. -/
theorem gbuf_read {p : Addr} {cap : Nat} {bs : List Byte} (i : Nat) (h : i < bs.length) :
    gbuf p cap bs ⊢ ⌜(p + BitVec.ofNat 64 i).toNat = p.toNat + i⌝ ∗
      (p + BitVec.ofNat 64 i) ↦ₘ ⟨rwPerm, bs.getD i 0⟩ ∗
      ((p + BitVec.ofNat 64 i) ↦ₘ ⟨rwPerm, bs.getD i 0⟩ -∗ gbuf p cap bs) := by
  iintro H
  ihave ⟨%⟨h1, -⟩, Hr, K⟩ := gbuf_range i 1 (by omega) (by omega) $$ H
  have e1 : (bs.drop i).take 1 = [bs.getD i 0] := by
    rw [List.drop_eq_getElem_cons h, List.take_succ_cons, List.take_zero, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h]; rfl
  rw [e1]
  simp only [bytesQ]
  icases Hr with ⟨Hr, -⟩
  isplitr; · ipureintro; exact h1
  iframe Hr
  iintro Hr
  ihave HB := K $$ %([bs.getD i 0]) %rfl [Hr]
  · simp only [bytesQ]; iframe Hr
  have e2 : bs.take i ++ (bs.drop i).take 1 ++ bs.drop (i + 1) = bs := by
    rw [List.append_assoc, show bs.drop (i + 1) = (bs.drop i).drop 1 by simp [List.drop_drop]; try (congr 1; omega),
      List.take_append_drop, List.take_append_drop]
  rw [← e1, e2]
  iexact HB

omit HG in
theorem gbuf_take {p : Addr} {cap : Nat} {bs : List Byte} (n : Nat) (h : n ≤ bs.length) :
    gbuf p cap bs ⊢ gbuf p cap (bs.take n) := by
  unfold gbuf
  iintro ⟨%rest, %hr, Ho⟩
  iexists bs.drop n ++ rest
  isplitr
  · ipureintro; simp only [List.length_take, List.length_append, List.length_drop]; omega
  rw [← List.append_assoc, List.take_append_drop]
  iexact Ho

omit G HG in
theorem hB_take (hs : List (BitVec 16)) (j : Nat) :
    halfsBytes (hs.take j) = (halfsBytes hs).take (2 * j) := by
  induction hs generalizing j with
  | nil => simp [halfsBytes]
  | cons a t ih =>
    cases j with
    | zero => simp [halfsBytes]
    | succ j =>
      simp only [List.take_succ_cons, halfsBytes, List.flatMap_cons] at ih ⊢
      rw [ih, show 2 * (j + 1) = 2 + 2 * j by omega, List.take_append, bytesOf_length,
        List.take_of_length_le (show (bytesOf 2 a).length ≤ 2 + 2 * j by simp), show 2 + 2 * j - 2 = 2 * j by omega]

omit HG in
/-- Read and write access to the `int16_t` at index `j` of a buffer. -/
theorem gbuf_setH {p : Addr} {cap : Nat} {hs : List (BitVec 16)} (j : Nat) (hj : j < hs.length)
    (hc : 2 * hs.length ≤ cap) :
    gbuf p cap (halfsBytes hs) ⊢
      ⌜(p + BitVec.ofNat 64 (2 * j)).toNat = p.toNat + 2 * j ∧ p.toNat % 16 = 0⌝ ∗
      ptsN (p + BitVec.ofNat 64 (2 * j)) (.own 1) rwPerm 2 (hs.getD j 0) ∗
      ∀ w' : BitVec 16, ptsN (p + BitVec.ofNat 64 (2 * j)) (.own 1) rwPerm 2 w' -∗
        gbuf p cap (halfsBytes (hs.set j w')) := by
  iintro H
  ihave ⟨%w, %⟨h1, h2, h3⟩, Hw, K⟩ := gbuf_set (2 * j) 2 (by rw [hB_length]; omega) (by omega)
    (by rw [hB_length]; omega) $$ H
  have := hB_get hs j hj w h3
  subst this
  isplitr; · ipureintro; exact ⟨h1, h2⟩
  iframe Hw
  iintro %w' Hw'
  ihave HB := K $$ %w' Hw'
  rw [hB_set _ _ _ hj]
  iexact HB

/-! ## The opened emitter state -/

/-- `emAt` with the buffer pointers and capacity fixed, without its pure part. -/
def emAtU (s : Addr) (e : Em) (pc pd pt : Addr) (cap : Nat) : IP :=
  iprop(ptsN (s + 16#64) (.own 1) rwPerm 8 pc ∗ ptsN (s + 24#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.code.length) ∗
    ptsN (s + 28#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ ptsN (s + 32#64) (.own 1) rwPerm 8 pd ∗
    ptsN (s + 40#64) (.own 1) rwPerm 8 pt ∗
    gbuf pc cap e.code ∗ gbuf pd (2 * cap) (halfsBytes e.depth) ∗ gbuf pt cap e.tgt ∗
    ptsN (s + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.sp) ∗
    ptsN (s + 52#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.maxSp) ∗
    ptsN (s + 56#64) (.own 1) rwPerm 1 (if e.pt then 1#8 else 0#8) ∗
    ptsN (s + 24680#64) (.own 1) rwPerm 4 (BitVec.ofInt 32 e.lastOp) ∗
    ptsN (s + 24684#64) (.own 1) rwPerm 4 (BitVec.ofInt 32 e.prevOp) ∗
    ptsN (s + 24688#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.barrier))

/-- The pure part of `emAt`. -/
def emOk (e : Em) (cap : Nat) : Prop :=
  (e.sp ≤ 30000 ∧ e.maxSp ≤ 30000 ∧ -1 ≤ e.lastOp ∧ e.lastOp < 2 ^ 16 ∧ -1 ≤ e.prevOp ∧
      e.prevOp < 2 ^ 16 ∧ e.barrier < 2 ^ 16) ∧
  (e.code.length ≤ cap ∧ cap < 2 ^ 17 ∧ e.code.length ≤ 0xffff ∧ e.depth.length = e.code.length ∧
    e.tgt.length = e.code.length)

omit HG in
theorem emAt_open {s : Addr} {e : Em} :
    emAt s e ⊢ ∃ pc pd pt cap, ⌜emOk e cap⌝ ∗ emAtU s e pc pd pt cap := by
  unfold emAt bufAt emAtU
  iintro ⟨%hb, ⟨%pc, %pd, %pt, %cap, %hinv, Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt⟩, H1, H2, H3, H4, H5, H6⟩
  iexists pc, pd, pt, cap
  isplitr; · ipureintro; exact ⟨hb, hinv⟩
  iframe

omit HG in
theorem emAt_close {s : Addr} {e : Em} {pc pd pt : Addr} {cap : Nat} (h : emOk e cap) :
    emAtU s e pc pd pt cap ⊢ emAt s e := by
  unfold emAt bufAt emAtU
  iintro ⟨Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt, H1, H2, H3, H4, H5, H6⟩
  isplitr; · ipureintro; exact h.1
  isplitl [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt]
  · iexists pc, pd, pt, cap; isplitr; · ipureintro; exact h.2
    iframe
  iframe

omit HG in
theorem emAtU_lastOp {s : Addr} {e : Em} {pc pd pt : Addr} {cap : Nat} :
    emAtU s e pc pd pt cap ⊢ ptsN (s + 24680#64) (.own 1) rwPerm 4 (BitVec.ofInt 32 e.lastOp) ∗
      (ptsN (s + 24680#64) (.own 1) rwPerm 4 (BitVec.ofInt 32 e.lastOp) -∗ emAtU s e pc pd pt cap) := by
  unfold emAtU
  iintro ⟨Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt, H1, H2, H3, H4, H5, H6⟩
  iframe H4; iintro H4; iframe

omit HG in
theorem emAtU_prevOp {s : Addr} {e : Em} {pc pd pt : Addr} {cap : Nat} :
    emAtU s e pc pd pt cap ⊢ ptsN (s + 24684#64) (.own 1) rwPerm 4 (BitVec.ofInt 32 e.prevOp) ∗
      (ptsN (s + 24684#64) (.own 1) rwPerm 4 (BitVec.ofInt 32 e.prevOp) -∗ emAtU s e pc pd pt cap) := by
  unfold emAtU
  iintro ⟨Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt, H1, H2, H3, H4, H5, H6⟩
  iframe H5; iintro H5; iframe

omit HG in
theorem emAtU_barrier {s : Addr} {e : Em} {pc pd pt : Addr} {cap : Nat} :
    emAtU s e pc pd pt cap ⊢ ptsN (s + 24688#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.barrier) ∗
      (ptsN (s + 24688#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.barrier) -∗ emAtU s e pc pd pt cap) := by
  unfold emAtU
  iintro ⟨Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt, H1, H2, H3, H4, H5, H6⟩
  iframe H6; iintro H6; iframe

omit HG in
theorem emAtU_pc {s : Addr} {e : Em} {pc pd pt : Addr} {cap : Nat} :
    emAtU s e pc pd pt cap ⊢ ptsN (s + 16#64) (.own 1) rwPerm 8 pc ∗
      (ptsN (s + 16#64) (.own 1) rwPerm 8 pc -∗ emAtU s e pc pd pt cap) := by
  unfold emAtU
  iintro ⟨Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt, H1, H2, H3, H4, H5, H6⟩
  iframe Hpc; iintro Hpc; iframe

omit HG in
theorem emAtU_byte {s : Addr} {e : Em} {pc pd pt : Addr} {cap : Nat} (i : Nat) (h : i < e.code.length) :
    emAtU s e pc pd pt cap ⊢ ⌜(pc + BitVec.ofNat 64 i).toNat = pc.toNat + i⌝ ∗
      (pc + BitVec.ofNat 64 i) ↦ₘ ⟨rwPerm, e.code.getD i 0⟩ ∗
      ((pc + BitVec.ofNat 64 i) ↦ₘ ⟨rwPerm, e.code.getD i 0⟩ -∗ emAtU s e pc pd pt cap) := by
  unfold emAtU
  iintro ⟨Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt, H1, H2, H3, H4, H5, H6⟩
  ihave ⟨%h1, Hr, K⟩ := gbuf_read i h $$ Bc
  isplitr; · ipureintro; exact h1
  iframe Hr; iintro Hr
  ihave Bc := K $$ Hr
  iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- The end of `emit_pop` without a peephole (`400010c8`): restore the frame and emit `POP`. -/
theorem pop_tail {x v f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {w0 w1 : BitVec (8 * 8)}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1520 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (hcl : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → v k = x k)
    (hv0 : v 0 = 0) (h2 : v 2 = x 2 - 48) (h10 : v 10 = x 10) (hs1 : 1 ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1520) 184 -∗
      ptsN (x 2 - 48) (.own 1) rwPerm 8 w0 -∗ ptsN (x 2 - 48 + 8) (.own 1) rwPerm 8 w1 -∗
      ptsN (x 2 - 48 + 8 + 8) (.own 1) rwPerm 8 (x 18) -∗ ptsN (x 2 - 48 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 9) -∗
      ptsN (x 2 - 48 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 8) -∗
      ptsN (x 2 - 48 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1) -∗
      rtWorld -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 1520) 190 -∗ rtWorld -∗ cpVarsF fa -∗
        ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s (e.emitIns Op.POP 1 0 []) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&emit_pop+0x5c#64, v, f⟩) {{ Φ }} := by
  iintro #HC #HΦ HV Hs S0 S1 S2 S3 S4 S5 HW Hfs HE K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc with S4
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S5
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S3
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S2
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have hcu : Clobbers x u callerSaved := by
    intro k hk
    rw [← hu]
    by_cases a1 : k = 1
    · subst a1; sl_simp
    by_cases a2 : k = 2
    · subst a2; sl_simp; rw [h2]; bv_omega
    by_cases a8 : k = 8
    · subst a8; sl_simp
    by_cases a9 : k = 9
    · subst a9; sl_simp
    by_cases a18 : k = 18
    · subst a18; sl_simp
    have : k ≠ 5 ∧ k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 ∧ k ≠ 14 ∧ k ≠ 15 ∧ k ≠ 16 ∧ k ≠ 17 ∧ k ≠ 28 ∧ k ≠ 29 ∧ k ≠ 30 ∧ k ≠ 31 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact hk (by decide))
    simp only [updX, a1, a2, a8, a9, a18, this, _root_.false_and, if_false]
    exact hcl k hk a1 a2 a8 a9 a18
  iapply eo_jump (v := u) (op := 1) (pops := 1) (pushes := 0) hx0 hgp hsp hsl hc hal hcu
    (by rw [← hu]; sl_simp; exact h10) (by rw [← hu]; sl_simp) (by rw [← hu]; sl_simp)
    (by rw [← hu]; sl_simp; try rfl) (by decide) hs1 (by omega) $$ HC HΦ HV [Hs S0 S1 S2 S3 S4 S5] HW Hfs HE
  · iapply (slots_split (a := x 2 - 1520) (b := x 2 - 48) 184 6 (by bv_omega)).2
    iframe Hs
    iapply slots_succ.2; isplitl [S0]; · iexists _; iexact S0
    iapply slots_succ.2; isplitl [S1]; · iexists _; iexact S1
    iapply slots_succ.2; isplitl [S2]; · iexists _; iexact S2
    iapply slots_succ.2; isplitl [S3]; · iexists _; iexact S3
    iapply slots_succ.2; isplitl [S4]; · iexists _; iexact S4
    iapply slots_succ.2; isplitl [S5]; · iexists _; iexact S5
    iempintro
  iintro %hp %x' %hcx Hs HW HV Hfs HE
  rw [show e.emitIns Op.POP 1 0 [] = e.emitOpEffect 1 1 0 by rfl]
  iapply K $$ %x' %hcx Hs HW HV Hfs HE

omit G HG in
theorem cs_sext_ofNat32 {n : Nat} (h : n < 2 ^ 16) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (n : Int)) = BitVec.ofNat 64 n := by
  have : BitVec.ofInt 32 (n : Int) = BitVec.ofNat 32 n := by simp
  rw [this, cs_sext_ofNat (by omega)]

omit G HG in
theorem cs_sext_m1 : BitVec.signExtend 64 (BitVec.ofInt 32 (-1)) = 18446744073709551615#64 := by decide

omit G HG in
theorem pr_upd {x v : Nat → BitVec 64} {j : Nat} {w : BitVec 64}
    (h : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → v k = x k)
    (hj : j ∈ [1, 2, 8, 9, 18] ∨ j ∈ callerSaved) :
    ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → updX v j w k = x k := by
  intro k hk a1 a2 a8 a9 a18
  have : k ≠ j := by
    rintro rfl; rcases hj with hj | hj
    · simp at hj; omega
    · exact hk hj
  simp only [updX, this, _root_.false_and, if_false]
  exact h k hk a1 a2 a8 a9 a18

open Classical in
omit G HG in
theorem emitPop_pop {e : Em} (h1 : ¬ e.P1) (h2 : ¬ e.P2) : e.emitPop = e.emitIns Op.POP 1 0 [] := by
  unfold Em.emitPop; rw [if_neg h1, if_neg h2]

omit G HG in
theorem pp_ext32 {n : Nat} (h : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  rw [show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n by
    apply BitVec.eq_of_toNat_eq; simp; try omega, cs_sext_ofNat h]

omit G HG in
theorem pp_inj {n m : Nat} (hn : n < 2 ^ 64) (hm : m < 2 ^ 64) :
    BitVec.ofNat 64 n = BitVec.ofNat 64 m ↔ n = m := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · rintro rfl; try rfl

omit G HG in
theorem pp_b {b : BitVec 8} {c : Nat} (hc : c < 256) :
    BitVec.setWidth 64 b = BitVec.ofNat 64 c ↔ b.toNat = c := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · intro h; apply BitVec.eq_of_toNat_eq; simp; omega

omit G HG in
theorem pp_set (b : BitVec 8) :
    (BitVec.setWidth 64 b &&& 253#64 = 5#64) ↔ Em.IsSet b.toNat := by
  have : (BitVec.setWidth 64 b &&& 253#64 = 5#64) ↔ (b = 5#8 ∨ b = 7#8) := by bv_decide
  rw [this, Em.IsSet, Op.SET_LOCAL, Op.SET_GLOBAL]
  constructor
  · rintro (rfl | rfl) <;> simp
  · rintro (h | h)
    · left; apply BitVec.eq_of_toNat_eq; simpa using h
    · right; apply BitVec.eq_of_toNat_eq; simpa using h

omit G HG in
theorem pp_size {op : Nat} (h : Em.IsSet op) : opSize op = 3 := by
  rcases h with rfl | rfl <;> decide

open Classical in
omit G HG in
theorem emitPop_p2 {e : Em} {p : Nat} (h1 : ¬ e.P1) (h2 : e.P2) (hp : e.prevOp = p) :
    e.emitPop = e.peep2 p := by
  unfold Em.emitPop; rw [if_neg h1, if_pos h2, hp]; rfl

omit G HG in
theorem pp_dec {n m k : Nat} (hk : m + k = 2 ^ 64) (h1 : k ≤ n) (h : n < 2 ^ 31) :
    BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.ofNat 32 n) + BitVec.ofNat 64 m))) = BitVec.ofNat 32 (n - k) := by
  have e : ∀ v : BitVec 32, BitVec.extractLsb' 0 32 (BitVec.signExtend 64 v) = v := by intro v; bv_decide
  rw [cs_sext_ofNat h, e]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

omit G HG in
theorem pp_lo {n : Nat} (h : n < 2 ^ 31) :
    BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n) = BitVec.ofInt 32 (n : Int) := by
  apply BitVec.eq_of_toNat_eq; simp; try omega

omit G HG in
theorem pp_take2 {α : Type} (c : List α) (p : Nat) (h : c.length = p + 4) :
    (c.take p ++ (((c.drop p).take 4).drop 1 ++ ((c.drop p).take 4).drop 3) ++ c.drop (p + 4)).take (p + 3) =
      c.take p ++ c.drop (p + 1) := by
  have e1 : (c.drop p).take 4 = c.drop p := List.take_of_length_le (by simp; omega)
  rw [e1, List.drop_drop, List.drop_drop, List.drop_eq_nil_of_le (by omega : c.length ≤ p + 4), List.append_nil,
    ← List.append_assoc]
  apply List.take_left'
  simp; omega

omit G HG in
theorem pp_dset2 {α : Type} (d : List α) (a : α) (p : Nat) (h : d.length = p + 4) :
    ((d.set (p + 2) a).set (p + 1) a).take (p + 3) = d.take (p + 1) ++ [a, a] := by
  obtain ⟨A, B, rfl, hA⟩ : ∃ A B, d = A ++ B ∧ A.length = p + 1 :=
    ⟨d.take (p + 1), d.drop (p + 1), by simp, by simp; omega⟩
  simp only [List.length_append, hA] at h
  rcases B with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, B⟩⟩⟩⟩
  all_goals simp only [List.length_cons, List.length_nil] at h
  all_goals try omega
  rw [List.set_append_right _ _ (by omega), List.set_append_right _ _ (by omega), hA,
    show p + 2 - (p + 1) = 1 by omega, show p + 1 - (p + 1) = 0 by omega,
    List.take_left' hA]
  rw [show p + 3 = A.length + 2 by omega, List.take_append, List.take_of_length_le (by omega)]
  simp

omit G HG in
theorem pp_shl {p : Nat} (h : p < 2 ^ 16) :
    (BitVec.ofNat 64 p + 2#64) <<< 1#6 = BitVec.ofNat 64 (2 * (p + 2)) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq]; omega

omit G HG in
theorem pp_dec6 {α : Type} {c : List α} {n : Nat} (h : c.length = n + 6) :
    ∃ A b0 b1 b2 b3 b4 b5, c = A ++ [b0, b1, b2, b3, b4, b5] ∧ A.length = n := by
  refine ⟨c.take n, ?_⟩
  have hd : (c.drop n).length = 6 := by simp; omega
  match hc : c.drop n, hd with
  | [b0, b1, b2, b3, b4, b5], _ =>
    exact ⟨b0, b1, b2, b3, b4, b5, by rw [← hc, List.take_append_drop], by simp; omega⟩

omit G HG in
theorem pp1_code {α : Type} (c : List α) (n : Nat) (z : α) (h : c.length = n + 6) :
    let C := c.set n (c.getD (n + 2) z)
    (C.take (n + 1) ++ (((C.drop (n + 1)).take 5).drop 2 ++ ((C.drop (n + 1)).take 5).drop 3) ++
      C.drop (n + 1 + 5)).take (n + 4) = c.take n ++ [c.getD (n + 2) z] ++ c.drop (n + 3) := by
  obtain ⟨A, b0, b1, b2, b3, b4, b5, rfl, hA⟩ := pp_dec6 h
  subst hA
  simp [List.set_append_right, List.getD_eq_getElem?_getD, List.take_append, List.drop_append,
    List.take_of_length_le, List.drop_eq_nil_of_le]

omit G HG in
theorem pp1_dep {α : Type} (d : List α) (n : Nat) (z m : α) (h : d.length = n + 6) :
    (((d.set (n + 3) m).set (n + 1) (d.getD n z)).set (n + 2) m).take (n + 4) =
      d.take (n + 1) ++ [d.getD n z, m, m] := by
  obtain ⟨A, b0, b1, b2, b3, b4, b5, rfl, hA⟩ := pp_dec6 h
  subst hA
  simp [List.set_append_right, List.getD_eq_getElem?_getD, List.take_append]

omit G HG in
theorem pp_set_self {α : Type} (l : List α) (i : Nat) (z : α) : l.set i (l.getD i z) = l := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => show a :: l.set i ((a :: l).getD (i + 1) z) = _; rw [List.getD_cons_succ, ih]

omit G HG in
theorem pp_shl1 {p : Nat} (h : p < 2 ^ 16) : BitVec.ofNat 64 p <<< 1#6 = BitVec.ofNat 64 (2 * p) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

omit G HG in
theorem pp_incdec (b : BitVec 8) :
    (1#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.setWidth 64 b + 18446744073709551585#64)) &&&
      255#64) ↔ ¬(b.toNat = Op.INC ∨ b.toNat = Op.DEC) := by
  have : (1#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.setWidth 64 b + 18446744073709551585#64)) &&&
      255#64) ↔ ¬(b = 31#8 ∨ b = 32#8) := by bv_decide
  rw [this, Op.INC, Op.DEC]
  constructor
  · intro h h'; apply h; rcases h' with h' | h'
    · left; apply BitVec.eq_of_toNat_eq; simpa using h'
    · right; apply BitVec.eq_of_toNat_eq; simpa using h'
  · intro h h'; apply h; rcases h' with rfl | rfl <;> simp

omit G HG in
theorem pr_upd19 {x v : Nat → BitVec 64} {j : Nat} {w : BitVec 64}
    (h : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → k ≠ 19 → v k = x k)
    (hj : j ∈ [1, 2, 8, 9, 18, 19] ∨ j ∈ callerSaved) :
    ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → k ≠ 19 → updX v j w k = x k := by
  intro k hk a1 a2 a8 a9 a18 a19
  have : k ≠ j := by
    rintro rfl; rcases hj with hj | hj
    · simp at hj; omega
    · exact hk hj
  simp only [updX, this, _root_.false_and, if_false]
  exact h k hk a1 a2 a8 a9 a18 a19

omit G HG in
theorem pr_19 {x v : Nat → BitVec 64} (h19 : v 19 = x 19)
    (h : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → k ≠ 19 → v k = x k) :
    ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → v k = x k := by
  intro k hk a1 a2 a8 a9 a18
  by_cases a19 : k = 19
  · subst a19; exact h19
  · exact h k hk a1 a2 a8 a9 a18 a19

/-- Discharges the register side condition of `pop_body1` after register writes. -/
macro "pr_tac19" : tactic => `(tactic| ((repeat (refine pr_upd19 ?_ (by decide))); first | assumption | exact fun _ _ _ _ _ _ _ _ => rfl))

/-- Discharges the register side condition of `pop_tail` after register writes. -/
macro "pr_tac" : tactic => `(tactic| ((repeat (refine pr_upd ?_ (by decide))); first | assumption | exact fun _ _ _ _ _ _ _ => rfl))

/-- The frame of `emit_pop`. -/
abbrev popFr (x : Nat → BitVec 64) (w0 w1 : BitVec (8 * 8)) : IP :=
  iprop(ptsN (x 2 - 48) (.own 1) rwPerm 8 w0 ∗ ptsN (x 2 - 48 + 8) (.own 1) rwPerm 8 w1 ∗
      ptsN (x 2 - 48 + 8 + 8) (.own 1) rwPerm 8 (x 18) ∗ ptsN (x 2 - 48 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 9) ∗
      ptsN (x 2 - 48 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 8) ∗
      ptsN (x 2 - 48 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- The second peephole of `emit_pop` (`400011e8`): `DUP SET x` → `SET x`. -/
theorem pop_body2 {x v f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s pc pd pt : Addr} {cap : Nat} {e : Em} {w0 w1 : BitVec (8 * 8)} {p : Nat}
    (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsl : 1520 ≤ (x 2).toNat) (hal : s.toNat % 8 = 0)
    (hcl : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → v k = x k)
    (hv0 : v 0 = 0) (h2 : v 2 = x 2 - 48) (h18 : v 18 = s) (h8 : v 8 = s + 24576#64)
    (h14 : v 14 = pc + BitVec.ofNat 64 p) (h11 : v 11 = pc + BitVec.ofNat 64 (p + 1))
    (hok : emOk e cap) (hp : e.prevOp = p) (hl : e.lastOp = (p + 1 : Nat)) (hlen : e.len = p + 4)
    (hs1 : 1 ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1520) 184 -∗ popFr x w0 w1 -∗
      rtWorld -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAtU s e pc pd pt cap -∗
      eoK x f fa s (e.peep2 p) Φ -∗
      WP (AExpr.run ⟨&emit_pop+0x17c#64, v, f⟩) {{ Φ }} := by
  iintro #HC #HΦ HV Hs ⟨S0, S1, S2, S3, S4, S5⟩ HW Hfs HU K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  have hb := hok.1
  have hinv := hok.2
  unfold Em.len at hlen
  unfold emAtU
  icases HU with ⟨Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt, H1, H2, H3, H4, H5, H6⟩
  ihave ⟨%⟨hpa, hov⟩, Hr, KR⟩ := gbuf_range p 4 (by omega) (by omega) $$ Bc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  iapply memmove_fwd_spec y f Φ (pc + BitVec.ofNat 64 p) 1 3 ((e.code.drop p).take 4) (by simp; omega)
    (by omega) (by omega) (by omega) (by rw [← hy]; simp [updX]; exact hv0) (by rw [← hy]; simp [updX]; exact h14)
    (by rw [← hy]; simp [updX]; rw [h11]; bv_omega) (by rw [← hy]; simp [updX]) $$ Hc Hr
  iintro Hr %y' %hy'
  ihave Bc := KR $$ %_ %(by simp; omega) Hr
  have hra : y 1 &&& ~~~1#64 = &emit_pop+0x188#64 := by rw [← hy]; simp [updX]
  rw [hra]
  have ey : ∀ k, k ≠ 12 → k ≠ 13 → k ≠ 14 → k ≠ 15 → y' k = y k := fun k a b c d =>
    hy' k (by simp; omega)
  have hy8 : y' 8 = s + 24576#64 := by rw [ey 8 (by decide) (by decide) (by decide) (by decide), ← hy]; simp [updX]; exact h8
  have hy18 : y' 18 = s := by rw [ey 18 (by decide) (by decide) (by decide) (by decide), ← hy]; simp [updX]; exact h18
  have hy0 : y' 0 = 0 := by rw [ey 0 (by decide) (by decide) (by decide) (by decide), ← hy]; simp [updX]; exact hv0
  sl_step Hc with H5
  all_goals try (rw [hy8]; bv_omega)
  rw [hp, cs_sext_ofNat32 (by omega)]
  sl_step Hc with Hpd
  all_goals try (rw [hy18]; bv_omega)
  sl_step Hc with Hlen
  all_goals try (rw [hy18]; bv_omega)
  sl_step Hc with H1
  all_goals try (rw [hy18]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  ihave ⟨%⟨hd1, hd2⟩, Hd, KD⟩ := gbuf_setH (p + 2) (by omega) (by omega) $$ Bd
  sl_step Hc with Hd
  all_goals try (rw [pp_shl (by omega)])
  all_goals try (rw [hd1]; omega)
  ihave Bd := KD $$ Hd
  ihave ⟨%⟨hd1', -⟩, Hd, KD⟩ := gbuf_setH (p + 1) (by simp; omega) (by simp; omega) $$ Bd
  sl_step Hc with Hd
  all_goals try (rw [pp_shl (by omega)]; bv_omega)
  all_goals try (rw [hd1']; omega)
  ihave Bd := KD $$ Hd
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hlen
  all_goals try (rw [hy18]; bv_omega)
  sl_step Hc with H1
  all_goals try (rw [hy18]; bv_omega)
  sl_step Hc with H4
  all_goals try (rw [hy8]; bv_omega)
  sl_step Hc with H5
  all_goals try (rw [hy8]; bv_omega)
  sl_step Hc
  sl_step Hc with S5
  all_goals try (rw [ey 2 (by decide) (by decide) (by decide) (by decide), ← hy]; simp [updX]; rw [h2]; bv_omega)
  sl_step Hc with S4
  all_goals try (rw [ey 2 (by decide) (by decide) (by decide) (by decide), ← hy]; simp [updX]; rw [h2]; bv_omega)
  sl_step Hc with S3
  all_goals try (rw [ey 2 (by decide) (by decide) (by decide) (by decide), ← hy]; simp [updX]; rw [h2]; bv_omega)
  sl_step Hc with S2
  all_goals try (rw [ey 2 (by decide) (by decide) (by decide) (by decide), ← hy]; simp [updX]; rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hyy : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → y' k = x k := by
    intro k hk a1 a2 a8 a9 a18
    have : k ≠ 5 ∧ k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 ∧ k ≠ 14 ∧ k ≠ 15 ∧ k ≠ 16 ∧ k ≠ 17 ∧ k ≠ 28 ∧ k ≠ 29 ∧ k ≠ 30 ∧ k ≠ 31 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact hk (by decide))
    rw [hy' k (by simp; omega), ← hy]
    simp only [updX, a1, this, _root_.false_and, if_false]
    exact hcl k hk a1 a2 a8 a9 a18
  have hcz : Clobbers x z callerSaved := by
    intro k hk
    rw [← hz]
    by_cases a1 : k = 1
    · subst a1; sl_simp
    by_cases a2 : k = 2
    · subst a2; sl_simp; rw [ey 2 (by decide) (by decide) (by decide) (by decide), ← hy]; simp [updX]; rw [h2]; bv_omega
    by_cases a8 : k = 8
    · subst a8; sl_simp
    by_cases a9 : k = 9
    · subst a9; sl_simp
    by_cases a18 : k = 18
    · subst a18; sl_simp
    have : k ≠ 5 ∧ k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 ∧ k ≠ 14 ∧ k ≠ 15 ∧ k ≠ 16 ∧ k ≠ 17 ∧ k ≠ 28 ∧ k ≠ 29 ∧ k ≠ 30 ∧ k ≠ 31 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact hk (by decide))
    simp only [updX, a1, a2, a8, a9, a18, this, _root_.false_and, if_false]
    exact hyy k hk a1 a2 a8 a9 a18
  have hlen' : (e.peep2 p).code.length = p + 3 := by simp [Em.peep2]; omega
  have eLen : BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.ofNat 32 e.code.length) + 18446744073709551615#64))) =
      BitVec.ofNat 32 (e.peep2 p).code.length := by
    rw [hlen', ← show e.code.length - 1 = p + 3 by omega]; exact pp_dec (by decide) (by omega) (by omega)
  have eSp : BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.ofNat 32 e.sp) + 18446744073709551615#64))) =
      BitVec.ofNat 32 (e.peep2 p).sp := by
    rw [pp_dec (k := 1) (by decide) hs1 (by omega)]; rfl
  have eLo : BitVec.extractLsb' 0 32 (BitVec.ofNat 64 p) = BitVec.ofInt 32 (e.peep2 p).lastOp :=
    pp_lo (by omega)
  have eM1 : (4294967295#32 : BitVec 32) = BitVec.ofInt 32 (e.peep2 p).prevOp := by
    simp [Em.peep2]
  rw [eLen, eSp, eLo, eM1]
  ihave Bc := gbuf_take (p + 3) (by simp; omega) $$ Bc
  ihave Bd := gbuf_take (2 * (p + 3)) (by simp [hB_length]; omega) $$ Bd
  ihave Bt := gbuf_take (p + 3) (by omega) $$ Bt
  rw [pp_take2 _ _ hlen, ← hB_take, pp_dset2 _ _ _ (by omega), show (65535#16 : BitVec 16) = -1 by decide]
  iapply K $$ %z %hcz [Hs S0 S1 S2 S3 S4 S5] HW HV Hfs [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt H1 H2 H3 H4 H5 H6]
  · iapply (slots_split (a := x 2 - 1520) (b := x 2 - 48) 184 6 (by bv_omega)).2
    iframe Hs
    iapply slots_succ.2; isplitl [S0]; · iexists _; iexact S0
    iapply slots_succ.2; isplitl [S1]; · iexists _; iexact S1
    iapply slots_succ.2; isplitl [S2]; · iexists _; iexact S2
    iapply slots_succ.2; isplitl [S3]; · iexists _; iexact S3
    iapply slots_succ.2; isplitl [S4]; · iexists _; iexact S4
    iapply slots_succ.2; isplitl [S5]; · iexists _; iexact S5
    iempintro
  · have hok' : emOk (e.peep2 p) cap := by
      obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7⟩, i1, i2, i3, i4, i5⟩ := hok
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Em.peep2] <;> omega
    iapply emAt_close hok'
    unfold emAtU
    simp only [Em.peep2]
    iframe
    iapply ptsN_cong rfl (by simp) $$ H3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- The first peephole of `emit_pop` (`40001144`) at `last_op = n + 3`:
`TONUM DUP INC SET x` → `INC SET x`. -/
theorem pop_body1 {x v f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s pc pd pt : Addr} {cap : Nat} {e : Em} {w0 : BitVec (8 * 8)} {n : Nat}
    (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsl : 1520 ≤ (x 2).toNat) (hal : s.toNat % 8 = 0)
    (hcl : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → k ≠ 19 → v k = x k)
    (hv0 : v 0 = 0) (h2 : v 2 = x 2 - 48) (h18 : v 18 = s) (h8 : v 8 = s + 24576#64)
    (h9 : v 9 = BitVec.ofNat 64 (n + 3)) (h13 : v 13 = BitVec.setWidth 64 (e.code.getD (n + 2) 0))
    (h14 : v 14 = pc + BitVec.ofNat 64 n) (h16 : v 16 = BitVec.ofNat 64 (n + 1))
    (h19 : v 19 = BitVec.ofNat 64 (n + 1))
    (hok : emOk e cap) (hl : e.lastOp = (n + 3 : Nat)) (hlen : e.len = n + 6) (hs1 : 1 ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1520) 184 -∗ popFr x w0 (x 19) -∗
      rtWorld -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAtU s e pc pd pt cap -∗
      eoK x f fa s (e.peep1 (n + 3)) Φ -∗
      WP (AExpr.run ⟨&emit_pop+0xd8#64, v, f⟩) {{ Φ }} := by
  iintro #HC #HΦ HV Hs ⟨S0, S1, S2, S3, S4, S5⟩ HW Hfs HU K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  have hb := hok.1
  have hinv := hok.2
  unfold Em.len at hlen
  unfold emAtU
  icases HU with ⟨Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt, H1, H2, H3, H4, H5, H6⟩
  ihave ⟨%wb, %hb1, Hb, KB⟩ := gbuf_setB n (by omega) (by omega) $$ Bc
  sl_step Hc with Hb
  all_goals try (rw [h14])
  ihave Bc := KB $$ Hb
  rw [show BitVec.extractLsb' 0 8 (v 13) = e.code.getD (n + 2) 0 by rw [h13]; bv_decide]
  sl_step Hc with Hpc
  all_goals try (rw [h18]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  ihave ⟨%⟨hpa, hov⟩, Hr, KR⟩ := gbuf_range (n + 1) 5 (by simp; omega) (by omega) $$ Bc
  sl_step Hc
  sl_regs y hy
  iapply memmove_fwd_spec y f Φ (pc + BitVec.ofNat 64 (n + 1)) 2 3 _ (by simp; omega)
    (by omega) (by omega) (by omega) (by rw [← hy]; simp [updX]; exact hv0)
    (by rw [← hy]; simp [updX]; rw [h16])
    (by rw [← hy]; simp [updX]; rw [h9]; bv_omega) (by rw [← hy]; simp [updX]) $$ Hc Hr
  iintro Hr %y' %hy'
  ihave Bc := KR $$ %_ %(by simp; omega) Hr
  have hra : y 1 &&& ~~~1#64 = &emit_pop+0xf0#64 := by rw [← hy]; simp [updX]
  rw [hra]
  have ey : ∀ k, k ≠ 12 → k ≠ 13 → k ≠ 14 → k ≠ 15 → y' k = y k := fun k a b c d =>
    hy' k (by simp; omega)
  have hy8 : y' 8 = s + 24576#64 := by rw [ey 8 (by decide) (by decide) (by decide) (by decide), ← hy]; simp [updX]; exact h8
  have hy18 : y' 18 = s := by rw [ey 18 (by decide) (by decide) (by decide) (by decide), ← hy]; simp [updX]; exact h18
  have hy9 : y' 9 = BitVec.ofNat 64 (n + 3) := by rw [ey 9 (by decide) (by decide) (by decide) (by decide), ← hy]; simp [updX]; exact h9
  have hy0 : y' 0 = 0 := by rw [ey 0 (by decide) (by decide) (by decide) (by decide), ← hy]; simp [updX]; exact hv0
  sl_step Hc with Hpd
  all_goals try (rw [hy18]; bv_omega)
  sl_step Hc
  sl_step Hc with Hlen
  all_goals try (rw [hy18]; bv_omega)
  sl_step Hc
  sl_step Hc with H1
  all_goals try (rw [hy18]; bv_omega)
  ihave ⟨%⟨hd1, hd2⟩, Hd, KD⟩ := gbuf_setH n (by omega) (by omega) $$ Bd
  sl_step Hc with Hd
  all_goals try (rw [hy9, pp_shl1 (by omega)]; try bv_omega)
  ihave Bd := KD $$ Hd
  rw [pp_set_self]
  sl_step Hc
  ihave ⟨%⟨hd1, -⟩, Hd, KD⟩ := gbuf_setH (n + 3) (by omega) (by omega) $$ Bd
  sl_step Hc with Hd
  all_goals try (rw [hy9, pp_shl1 (by omega)]; try bv_omega)
  ihave Bd := KD $$ Hd
  ihave ⟨%⟨hd1, -⟩, Hd, KD⟩ := gbuf_setH (n + 1) (by simp; omega) (by simp; omega) $$ Bd
  sl_step Hc with Hd
  all_goals try (rw [hy9, pp_shl1 (by omega)]; try bv_omega)
  ihave Bd := KD $$ Hd
  ihave ⟨%⟨hd1, -⟩, Hd, KD⟩ := gbuf_setH (n + 2) (by simp; omega) (by simp; omega) $$ Bd
  sl_step Hc with Hd
  all_goals try (rw [hy9, pp_shl1 (by omega)]; try bv_omega)
  ihave Bd := KD $$ Hd
  rw [show ∀ w : BitVec 16, BitVec.extractLsb' 0 16 (BitVec.signExtend 64 w) = w by intro w; bv_decide]
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hlen
  all_goals try (rw [hy18]; bv_omega)
  sl_step Hc with H1
  all_goals try (rw [hy18]; bv_omega)
  sl_step Hc with H4
  all_goals try (rw [hy8]; bv_omega)
  sl_step Hc with S1
  all_goals try (rw [ey 2 (by decide) (by decide) (by decide) (by decide), ← hy]; simp [updX]; rw [h2]; bv_omega)
  sl_step Hc with H5
  all_goals try (rw [hy8]; bv_omega)
  sl_step Hc with S5
  all_goals try (rw [ey 2 (by decide) (by decide) (by decide) (by decide), ← hy]; simp [updX]; rw [h2]; bv_omega)
  sl_step Hc with S4
  all_goals try (rw [ey 2 (by decide) (by decide) (by decide) (by decide), ← hy]; simp [updX]; rw [h2]; bv_omega)
  sl_step Hc with S3
  all_goals try (rw [ey 2 (by decide) (by decide) (by decide) (by decide), ← hy]; simp [updX]; rw [h2]; bv_omega)
  sl_step Hc with S2
  all_goals try (rw [ey 2 (by decide) (by decide) (by decide) (by decide), ← hy]; simp [updX]; rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hyy : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → k ≠ 19 → y' k = x k := by
    intro k hk a1 a2 a8 a9 a18 a19
    have : k ≠ 5 ∧ k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 ∧ k ≠ 14 ∧ k ≠ 15 ∧ k ≠ 16 ∧ k ≠ 17 ∧ k ≠ 28 ∧ k ≠ 29 ∧ k ≠ 30 ∧ k ≠ 31 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact hk (by decide))
    rw [hy' k (by simp; omega), ← hy]
    simp only [updX, a1, this, _root_.false_and, if_false]
    exact hcl k hk a1 a2 a8 a9 a18 a19
  have hcz : Clobbers x z callerSaved := by
    intro k hk
    rw [← hz]
    by_cases a1 : k = 1
    · subst a1; sl_simp
    by_cases a2 : k = 2
    · subst a2; sl_simp; rw [ey 2 (by decide) (by decide) (by decide) (by decide), ← hy]; simp [updX]; rw [h2]; bv_omega
    by_cases a8 : k = 8
    · subst a8; sl_simp
    by_cases a9 : k = 9
    · subst a9; sl_simp
    by_cases a18 : k = 18
    · subst a18; sl_simp
    by_cases a19 : k = 19
    · subst a19; sl_simp
    have : k ≠ 5 ∧ k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 ∧ k ≠ 14 ∧ k ≠ 15 ∧ k ≠ 16 ∧ k ≠ 17 ∧ k ≠ 28 ∧ k ≠ 29 ∧ k ≠ 30 ∧ k ≠ 31 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact hk (by decide))
    simp only [updX, a1, a2, a8, a9, a18, a19, this, _root_.false_and, if_false]
    exact hyy k hk a1 a2 a8 a9 a18 a19
  have hlen' : (e.peep1 (n + 3)).code.length = n + 4 := by simp [Em.peep1]; omega
  have eLen : BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.ofNat 32 e.code.length) + 18446744073709551614#64))) =
      BitVec.ofNat 32 (e.peep1 (n + 3)).code.length := by
    rw [hlen', ← show e.code.length - 2 = n + 4 by omega]; exact pp_dec (by decide) (by omega) (by omega)
  have eSp : BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.ofNat 32 e.sp) + 18446744073709551615#64))) =
      BitVec.ofNat 32 (e.peep1 (n + 3)).sp := by
    rw [pp_dec (k := 1) (by decide) hs1 (by omega)]; rfl
  have eLo : BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (n + 1)) = BitVec.ofInt 32 (e.peep1 (n + 3)).lastOp := by
    rw [pp_lo (by omega)]; simp only [Em.peep1]; congr 1; omega
  have eM1 : (4294967295#32 : BitVec 32) = BitVec.ofInt 32 (e.peep1 (n + 3)).prevOp := by
    simp [Em.peep1]
  have hy19 : y' 19 = BitVec.ofNat 64 (n + 1) := by
    rw [ey 19 (by decide) (by decide) (by decide) (by decide), ← hy]; simp [updX]; exact h19
  rw [hy19, eLen, eSp, eLo, eM1]
  ihave Bc := gbuf_take (n + 4) (by simp; omega) $$ Bc
  ihave Bd := gbuf_take (2 * (n + 4)) (by simp [hB_length]; omega) $$ Bd
  ihave Bt := gbuf_take (n + 4) (by omega) $$ Bt
  rw [pp1_code _ _ _ hlen, ← hB_take, pp1_dep _ _ _ _ (by omega), show (65535#16 : BitVec 16) = -1 by decide]
  iapply K $$ %z %hcz [Hs S0 S1 S2 S3 S4 S5] HW HV Hfs [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt H1 H2 H3 H4 H5 H6]
  · iapply (slots_split (a := x 2 - 1520) (b := x 2 - 48) 184 6 (by bv_omega)).2
    iframe Hs
    iapply slots_succ.2; isplitl [S0]; · iexists _; iexact S0
    iapply slots_succ.2; isplitl [S1]; · iexists _; iexact S1
    iapply slots_succ.2; isplitl [S2]; · iexists _; iexact S2
    iapply slots_succ.2; isplitl [S3]; · iexists _; iexact S3
    iapply slots_succ.2; isplitl [S4]; · iexists _; iexact S4
    iapply slots_succ.2; isplitl [S5]; · iexists _; iexact S5
    iempintro
  · have hok' : emOk (e.peep1 (n + 3)) cap := by
      obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7⟩, i1, i2, i3, i4, i5⟩ := hok
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Em.peep1] <;> omega
    iapply emAt_close hok'
    unfold emAtU
    simp only [Em.peep1, show n + 3 - 3 = n by omega, show n + 3 - 1 = n + 2 by omega,
      show n + 3 - 2 = n + 1 by omega, show n + 3 + 1 = n + 4 by omega]
    iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_pop` from the second peephole check on (`400010b0`). -/
theorem pop_p2 {x v f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {w0 w1 : BitVec (8 * 8)} {opn : List (Nat × Nat)}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1520 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (hcl : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → v k = x k)
    (hv0 : v 0 = 0) (h2 : v 2 = x 2 - 48) (h10 : v 10 = x 10) (h18 : v 18 = s)
    (h9 : v 9 = BitVec.ofInt 64 e.lastOp) (hs1 : 1 ≤ e.sp) (hI : e.Inv opn) (hn1 : ¬ e.P1) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1520) 184 -∗ popFr x w0 w1 -∗
      rtWorld -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ eoK x f fa s e.emitPop Φ -∗
      WP (AExpr.run ⟨&emit_pop+0x44#64, v, f⟩) {{ Φ }} := by
  iintro #HC #HΦ HV Hs ⟨S0, S1, S2, S3, S4, S5⟩ HW Hfs HE K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%pc, %pd, %pt, %cap, %hok, HU⟩ := emAt_open $$ HE
  ihave ⟨Hpo, KU⟩ := emAtU_prevOp $$ HU
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hpo
  all_goals try (rw [h18]; bv_omega)
  rcases hI.2.2.2.2.2.2.2.2.2.2.1 with hp | ⟨p, hp, hpl, hpd, hps⟩
  · rw [hp, cs_sext_m1]
    sl_step Hc
    rw [if_pos (by decide)]
    ihave HE := emAt_close hok $$ (KU $$ Hpo)
    rw [emitPop_pop hn1 (by rintro ⟨p, hp', -⟩; rw [hp] at hp'; omega)]
    iapply pop_tail hx0 hgp hsp hsl hc hal (pr_upd (pr_upd hcl (by decide)) (by decide))
      (by simp [updX]; exact hv0) (by simp [updX]; exact h2) (by simp [updX]; exact h10) hs1
      $$ HC HΦ HV Hs S0 S1 S2 S3 S4 S5 HW Hfs HE K
  · have hp16 : p < 2 ^ 16 := by have := hI.2.2.1; unfold Em.len at *; omega
    rw [hp, cs_sext_ofNat32 hp16]
    sl_step Hc
    rw [if_neg (by have := cs_slt (a := p) (b := 0) (by omega) (by omega); simp at this; simp [this])]
    sl_step Hc
    sl_step Hc
    rcases hI.2.2.2.2.2.2.2.2.2.1 with ⟨-, hl0⟩ | ⟨l, hl, hll, hld, hls⟩
    · omega
    rw [show BitVec.ofNat 64 p + 1#64 = BitVec.ofNat 64 (p + 1) by bv_omega, pp_ext32 (by omega),
      h9, hl, show BitVec.ofInt 64 (l : Int) = BitVec.ofNat 64 l by simp]
    have hl16 : l < 2 ^ 16 := by have := hI.2.2.1; unfold Em.len at *; omega
    by_cases hpl1 : p + 1 ≠ l
    · rw [if_neg (by rw [pp_inj (by omega) (by omega)]; exact hpl1)]
      ihave HE := emAt_close hok $$ (KU $$ Hpo)
      rw [emitPop_pop hn1 (by rintro ⟨p', hp', hl', -⟩; rw [hp] at hp'; rw [hl] at hl'; omega)]
      iapply pop_tail hx0 hgp hsp hsl hc hal (pr_upd (pr_upd (pr_upd hcl (by decide)) (by decide)) (by decide))
        (by simp [updX]; exact hv0) (by simp [updX]; exact h2) (by simp [updX]; exact h10) hs1
        $$ HC HΦ HV Hs S0 S1 S2 S3 S4 S5 HW Hfs HE K
    have hpl1 : p + 1 = l := by omega
    rw [if_pos (by rw [hpl1])]
    subst hpl1
    ihave HU := KU $$ Hpo
    ihave ⟨Hpc, KU⟩ := emAtU_pc $$ HU
    sl_step Hc with Hpc
    all_goals try (rw [h18]; bv_omega)
    ihave HU := KU $$ Hpc
    ihave ⟨%hpa, Hb, KU⟩ := emAtU_byte p (by unfold Em.len at hpl; omega) $$ HU
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hb
    sl_step Hc
    have hb2 : BitVec.setWidth 64 (e.code.getD p 0) = 2#64 ↔ e.byte p = Op.DUP := pp_b (by decide)
    by_cases hd : e.byte p ≠ Op.DUP
    · rw [if_pos (by rw [hb2]; exact hd)]
      ihave HE := emAt_close hok $$ (KU $$ Hb)
      rw [emitPop_pop hn1 (by rintro ⟨p', hp', -, hd', -⟩; rw [hp] at hp'; have : p' = p := (by omega); subst this; exact hd hd')]
      iapply pop_tail hx0 hgp hsp hsl hc hal (by pr_tac)
        (by simp [updX]; exact hv0) (by simp [updX]; exact h2) (by simp [updX]; exact h10) hs1
        $$ HC HΦ HV Hs S0 S1 S2 S3 S4 S5 HW Hfs HE K
    rw [if_neg (by rw [hb2]; exact hd)]
    have hd := Decidable.not_not.mp hd
    ihave HU := KU $$ Hb
    ihave ⟨Hbar, KU⟩ := emAtU_barrier $$ HU
    sl_step Hc with Hbar
    all_goals try (rw [h18]; bv_omega)
    have hb16 := hok.1.2.2.2.2.2.2
    rw [cs_sext_ofNat (by omega)]
    sl_step Hc
    rw [cs_slt (by omega) (by omega)]
    by_cases hbp : p < e.barrier
    · rw [if_pos (by simp [hbp])]
      ihave HE := emAt_close hok $$ (KU $$ Hbar)
      rw [emitPop_pop hn1 (by rintro ⟨p', hp', -, -, hb', -⟩; rw [hp] at hp'; have : p' = p := (by omega); subst this; omega)]
      iapply pop_tail hx0 hgp hsp hsl hc hal (by pr_tac)
        (by simp [updX]; exact hv0) (by simp [updX]; exact h2) (by simp [updX]; exact h10) hs1
        $$ HC HΦ HV Hs S0 S1 S2 S3 S4 S5 HW Hfs HE K
    rw [if_neg (by simp [hbp])]
    ihave HU := KU $$ Hbar
    ihave ⟨%hpa1, Hb, KU⟩ := emAtU_byte (p + 1) (by unfold Em.len at hll; omega) $$ HU
    sl_step Hc
    sl_step Hc with Hb
    all_goals try (rw [show v 9 = BitVec.ofNat 64 (p + 1) by rw [h9, hl]; simp]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    have hs2 := pp_set (e.code.getD (p + 1) 0)
    by_cases hst : ¬ Em.IsSet (e.byte (p + 1))
    · rw [if_pos (by rw [hs2]; exact hst)]
      ihave HE := emAt_close hok $$ (KU $$ Hb)
      rw [emitPop_pop hn1 (by rintro ⟨p', hp', -, -, -, hs'⟩; rw [hp] at hp'; have : p' = p := (by omega); subst this; exact hst hs')]
      iapply pop_tail hx0 hgp hsp hsl hc hal (by pr_tac)
        (by simp [updX]; exact hv0) (by simp [updX]; exact h2) (by simp [updX]; exact h10) hs1
        $$ HC HΦ HV Hs S0 S1 S2 S3 S4 S5 HW Hfs HE K
    rw [if_neg (by rw [hs2]; exact hst)]
    have hst := Decidable.not_not.mp hst
    ihave HU := KU $$ Hb
    have hP2 : e.P2 := ⟨p, hp, hl, hd, by omega, hst⟩
    rw [emitPop_p2 hn1 hP2 hp]
    sl_regs u hu
    iapply pop_body2 (x := x) (v := u) (p := p) (w0 := w0) (w1 := w1) hx0 hsp hsl hal (by rw [← hu]; pr_tac)
      (by rw [← hu]; simp [updX]; exact hv0) (by rw [← hu]; simp [updX]; exact h2)
      (by rw [← hu]; simp [updX]; exact h18) (by rw [← hu]; simp [updX]; rw [h18])
      (by rw [← hu]; simp [updX]) (by rw [← hu]; simp [updX]; rw [h9, hl]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]; omega)
      hok hp hl (by have := pp_size hst; unfold Em.byte at *; omega) hs1
      $$ HC HΦ HV Hs [S0 S1 S2 S3 S4 S5] HW Hfs HU K
    unfold popFr; iframe


set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_pop(c)` (`4000106c`): emit a `POP`, applying the two peepholes. -/
theorem emit_pop_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1520 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0) (hI : e.Inv opn) (hs1 : 1 ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1520) 190 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ eoK x f fa s e.emitPop Φ -∗
      WP (AExpr.run ⟨&emit_pop#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ HV Hs HW Hfs HE K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨Hs, H6⟩ := (slots_split (a := x 2 - 1520) (b := x 2 - 48) 184 6 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w1, S1⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w2, S2⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w3, S3⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w4, S4⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w5, S5⟩, -⟩ := slots_succ.1 $$ H6
  sl_step Hc
  sl_step Hc with S2
  all_goals try bv_omega
  sl_step Hc with Hfs
  sl_step Hc with S4
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc with S3
  all_goals try bv_omega
  ihave ⟨%pc, %pd, %pt, %cap, %hok, HU⟩ := emAt_open $$ HE
  ihave ⟨Hlo, KU⟩ := emAtU_lastOp $$ HU
  sl_step Hc with Hlo
  all_goals try bv_omega
  sl_step Hc with S5
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  rcases hI.2.2.2.2.2.2.2.2.2.1 with ⟨hl, -⟩ | ⟨l, hl, hll, hld, hls⟩
  · rw [hl, cs_sext_m1, if_pos (by decide)]
    sl_step Hc
    rw [if_pos (by decide)]
    ihave HE := emAt_close hok $$ (KU $$ Hlo)
    rw [emitPop_pop (by rintro ⟨l, hl', -⟩; rw [hl] at hl'; omega)
      (by rintro ⟨p, -, hl', -⟩; rw [hl] at hl'; omega)]
    iapply pop_tail hx0 hgp hsp hsl hc hal (by pr_tac) (by simp [updX]; exact hx0) (by simp [updX]; bv_omega)
      (by simp [updX]) hs1 $$ HC HΦ HV Hs S0 S1 S2 S3 S4 S5 HW Hfs HE K
  have hl16 : l < 2 ^ 16 := by have := hI.2.2.1; unfold Em.len at *; omega
  rw [hl, cs_sext_ofNat32 hl16, cs_slt (by omega) (by omega)]
  by_cases hl3 : l < 3
  · rw [if_pos (by simp; omega)]
    sl_step Hc
    rw [if_neg (by have := cs_slt (a := l) (b := 0) (by omega) (by omega); simp at this; simp [this])]
    sl_step Hc
    ihave HE := emAt_close hok $$ (KU $$ Hlo)
    iapply pop_p2 (opn := opn) (w0 := w0) (w1 := w1) hx0 hgp hsp hsl hc hal (by pr_tac) (by simp [updX]; exact hx0)
      (by simp [updX]; bv_omega) (by simp [updX]) (by simp [updX]) (by simp [updX, hl]) hs1 hI
      (by rintro ⟨l', hl', h3, -⟩; rw [hl] at hl'; omega)
      $$ HC HΦ HV Hs [S0 S1 S2 S3 S4 S5] HW Hfs HE K
    unfold popFr; iframe
  rw [if_neg (by simp; omega)]
  ihave ⟨Hbar, KB⟩ := emAtU_barrier $$ (KU $$ Hlo)
  sl_step Hc with Hbar
  all_goals try bv_omega
  sl_step Hc with S1
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  have hb16 : e.barrier < 2 ^ 16 := by have := hI.2.2.1; have := hI.2.2.2.2.2.2.1; unfold Em.len at *; omega
  rw [show BitVec.ofNat 64 l + 18446744073709551614#64 = BitVec.ofNat 64 (l - 2) by bv_omega,
    pp_ext32 (by omega), cs_sext_ofNat (by omega)]
  sl_step Hc
  rw [cs_slt (by omega) (by omega)]
  by_cases hbl : e.barrier < l - 2
  rotate_left
  · rw [if_neg (by simp [hbl])]
    sl_step Hc with S1
    all_goals try bv_omega
    ihave HE := emAt_close hok $$ (KB $$ Hbar)
    iapply pop_p2 (opn := opn) (w0 := w0) (w1 := x 19) hx0 hgp hsp hsl hc hal (pr_19 (by simp [updX]) (by pr_tac19))
      (by simp [updX]; exact hx0)
      (by simp [updX]; bv_omega) (by simp [updX]) (by simp [updX]) (by simp [updX, hl]) hs1 hI
      (by rintro ⟨l', hl', h3, hb, -⟩; rw [hl] at hl'; omega)
      $$ HC HΦ HV Hs [S0 S1 S2 S3 S4 S5] HW Hfs HE K
    unfold popFr; iframe
  rw [if_pos (by simp [hbl])]
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 3 := ⟨l - 3, by omega⟩
  have h9e : BitVec.ofInt 64 e.lastOp = BitVec.ofNat 64 (n + 3) := by
    rw [hl]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]; omega
  have hn1 : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → k ≠ 19 → x k = x k :=
    fun _ _ _ _ _ _ _ _ => rfl
  ihave HU := KB $$ Hbar
  ihave ⟨Hpc, KU⟩ := emAtU_pc $$ HU
  sl_step Hc with Hpc
  all_goals try bv_omega
  ihave HU := KU $$ Hpc
  sl_step Hc
  sl_step Hc
  ihave ⟨%hpa, Hb, KU⟩ := emAtU_byte (n + 3) (by unfold Em.len at hll; omega) $$ HU
  sl_step Hc with Hb
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  by_cases c1 : Em.IsSet (e.byte (n + 3))
  rotate_left
  · rw [if_pos (by rw [pp_set]; exact c1)]
    ihave HE := emAt_close hok $$ (KU $$ Hb)
    sl_step Hc with S1
    all_goals try bv_omega
    iapply pop_p2 (opn := opn) (w0 := w0) (w1 := x 19) hx0 hgp hsp hsl hc hal (pr_19 (by simp [updX]) (by pr_tac19))
      (by simp [updX]; exact hx0)
      (by simp [updX]; bv_omega) (by simp [updX]) (by simp [updX]) (by rw [h9e]; simp [updX]) hs1 hI
      (by rintro ⟨l', hl', -, -, hs, h0, h1, h2⟩; rw [hl] at hl'; obtain rfl : l' = n + 3 := (by omega); exact c1 hs)
      $$ HC HΦ HV Hs [S0 S1 S2 S3 S4 S5] HW Hfs HE K
    unfold popFr; iframe
  rw [if_neg (by rw [pp_set]; exact Decidable.not_not.mpr c1)]
  ihave HU := KU $$ Hb
  sl_step Hc
  sl_step Hc
  ihave ⟨%hpa0, Hb, KU⟩ := emAtU_byte n (by unfold Em.len at hll; omega) $$ HU
  sl_step Hc with Hb
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  by_cases c2 : e.byte n = Op.TONUM
  rotate_left
  · rw [if_pos (by rw [pp_b (by decide)]; exact c2)]
    ihave HE := emAt_close hok $$ (KU $$ Hb)
    sl_step Hc with S1
    all_goals try bv_omega
    iapply pop_p2 (opn := opn) (w0 := w0) (w1 := x 19) hx0 hgp hsp hsl hc hal (pr_19 (by simp [updX]) (by pr_tac19))
      (by simp [updX]; exact hx0)
      (by simp [updX]; bv_omega) (by simp [updX]) (by simp [updX]) (by rw [h9e]; simp [updX]) hs1 hI
      (by rintro ⟨l', hl', -, -, hs, h0, h1, h2⟩; rw [hl] at hl'; obtain rfl : l' = n + 3 := (by omega); exact c2 (by simpa using h0))
      $$ HC HΦ HV Hs [S0 S1 S2 S3 S4 S5] HW Hfs HE K
    unfold popFr; iframe
  rw [if_neg (by rw [pp_b (by decide)]; exact Decidable.not_not.mpr c2)]
  ihave HU := KU $$ Hb
  sl_step Hc
  sl_step Hc
  ihave ⟨%hpa1, Hb, KU⟩ := emAtU_byte (n + 1) (by unfold Em.len at hll; omega) $$ HU
  sl_step Hc with Hb
  all_goals try bv_omega
  sl_step Hc
  by_cases c3 : e.byte (n + 1) = Op.DUP
  rotate_left
  · rw [if_pos (by rw [pp_b (by decide)]; exact c3)]
    ihave HE := emAt_close hok $$ (KU $$ Hb)
    sl_step Hc with S1
    all_goals try bv_omega
    iapply pop_p2 (opn := opn) (w0 := w0) (w1 := x 19) hx0 hgp hsp hsl hc hal (pr_19 (by simp [updX]) (by pr_tac19))
      (by simp [updX]; exact hx0)
      (by simp [updX]; bv_omega) (by simp [updX]) (by simp [updX]) (by rw [h9e]; simp [updX]) hs1 hI
      (by rintro ⟨l', hl', -, -, hs, h0, h1, h2⟩; rw [hl] at hl'; obtain rfl : l' = n + 3 := (by omega); exact c3 (by simpa using h1))
      $$ HC HΦ HV Hs [S0 S1 S2 S3 S4 S5] HW Hfs HE K
    unfold popFr; iframe
  rw [if_neg (by rw [pp_b (by decide)]; exact Decidable.not_not.mpr c3)]
  ihave HU := KU $$ Hb
  ihave ⟨%hpa2, Hb, KU⟩ := emAtU_byte (n + 2) (by unfold Em.len at hll; omega) $$ HU
  sl_step Hc with Hb
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  by_cases c4 : e.byte (n + 2) = Op.INC ∨ e.byte (n + 2) = Op.DEC
  rotate_left
  · rw [if_pos (by rw [pp_incdec]; exact c4)]
    ihave HE := emAt_close hok $$ (KU $$ Hb)
    sl_step Hc with S1
    all_goals try bv_omega
    iapply pop_p2 (opn := opn) (w0 := w0) (w1 := x 19) hx0 hgp hsp hsl hc hal (pr_19 (by simp [updX]) (by pr_tac19))
      (by simp [updX]; exact hx0)
      (by simp [updX]; bv_omega) (by simp [updX]) (by simp [updX]) (by rw [h9e]; simp [updX]) hs1 hI
      (by rintro ⟨l', hl', -, -, hs, h0, h1, h2⟩; rw [hl] at hl'; obtain rfl : l' = n + 3 := (by omega); exact c4 (by simpa using h2))
      $$ HC HΦ HV Hs [S0 S1 S2 S3 S4 S5] HW Hfs HE K
    unfold popFr; iframe
  rw [if_neg (by rw [pp_incdec]; exact Decidable.not_not.mpr c4)]
  ihave HU := KU $$ Hb
  have hP1 : e.P1 := ⟨n + 3, hl, by omega, by omega, c1, by simpa using c2, by simpa using c3, by simpa using c4⟩
  have hlen : e.len = n + 6 := by rw [← hls, pp_size c1]
  rw [show e.emitPop = e.peep1 (n + 3) by
    unfold Em.emitPop; rw [if_pos hP1, hl]; rfl]
  iapply pop_body1 (w0 := w0) (n := n) hx0 hsp hsl hal (by pr_tac19) (by simp [updX]; exact hx0)
    (by simp [updX]; bv_omega) (by simp [updX]) (by simp [updX]) (by simp [updX]) (by simp [updX])
    (by simp [updX]; try bv_omega) (by simp [updX]; try bv_omega) (by simp [updX]; try bv_omega) hok hl hlen hs1
    $$ HC HΦ HV Hs [S0 S1 S2 S3 S4 S5] HW Hfs HU K
  unfold popFr; iframe
