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
      WP (AExpr.run ⟨0x4000d3f0#64, x, f⟩) {{ Φ }}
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
      WP (AExpr.run ⟨0x4000d3d8#64, x, f⟩) {{ Φ }} := by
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
      ptsN (p + BitVec.ofNat 64 (2 * j)) (.own 1) rwPerm 2 (hs.getD j 0) ∗
      ∀ w' : BitVec 16, ptsN (p + BitVec.ofNat 64 (2 * j)) (.own 1) rwPerm 2 w' -∗
        gbuf p cap (halfsBytes (hs.set j w')) := by
  iintro H
  ihave ⟨%w, %⟨-, -, h3⟩, Hw, K⟩ := gbuf_set (2 * j) 2 (by rw [hB_length]; omega) (by omega)
    (by rw [hB_length]; omega) $$ H
  have := hB_get hs j hj w h3
  subst this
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
      WP (AExpr.run ⟨0x400010c8#64, v, f⟩) {{ Φ }} := by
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

end JuicySteak.Sep
