import JuicySteak.Sep.Stdio

/-!
# Separation-logic specs for the formatting sink (`src/libc/fmt.c`)

A `sink` either buffers into a caller-owned byte array (`snprintf`/`sprintf`) or writes to a
`FILE` (`vfprintf`).  `sinkAt os o acc r` owns the sink, which has emitted `acc`, and a
budget of `r` more bytes.  A buffer holds the prefix of `acc` that fits.
-/
namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
variable [G : JuicyGS]
set_option linter.unusedSectionVars false

/-- Half ownership of a sink header field. -/
abbrev sinkQ : DFrac := .own (Qp.half 1)

theorem ptsC_halves {a : Addr} {c : Cell} : a ↦ₘ c ⊣⊢ (a ↦ₘ{sinkQ} c) ∗ (a ↦ₘ{sinkQ} c) := by
  unfold ptsC
  have := (ghost_map_elem_fractional (GF := JuicyS) (H := MemF) G.γm a c).fractional (Qp.half 1) (Qp.half 1)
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
    ihave %h1 := ghost_map_elem_agree (GF := JuicyS) (H := MemF) $$ [$H1 $H2]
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
/-- The buffer facts after the loop of `out` has copied all of `bs`. -/
theorem sinkBuf_fin {acc bs ws : List Byte} {r cap : Nat} (hr : bs.length ≤ r)
    (hlr : acc.length + r + 1 < 2 ^ 64) (hws : ws.length = min (acc.length + r) (cap - 1))
    (hpre : ∀ j, j < acc.length + bs.length → j < cap - 1 → ws.getD j 0 = (acc ++ bs).getD j 0) :
    (acc ++ bs).length + (r - bs.length) + 1 < 2 ^ 64 ∧
      ws.length = min ((acc ++ bs).length + (r - bs.length)) (cap - 1) ∧
      ∀ j, j < (acc ++ bs).length → j < cap - 1 → ws.getD j 0 = (acc ++ bs).getD j 0 := by
  simp only [List.length_append]
  exact ⟨by omega, by rw [hws]; congr 1; omega, hpre⟩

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


/-- `out`'s saved registers and `__stdio_write`'s frame below. -/
abbrev outFrame : IP :=
  iprop(word8 (x 2 - 32) ∗ ptsN (x 2 - 32 + 8) (.own 1) rwPerm 8 (x 9) ∗
    ptsN (x 2 - 32 + 8 + 8) (.own 1) rwPerm 8 (x 8) ∗
    ptsN (x 2 - 32 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1) ∗ slots (x 2 - 128) 12)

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

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `out`'s exit (`4000b244` or `4000b2a0`): `len += n`, restore and return. -/
theorem out_exit (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) {pc : Addr} (hpc : pc = &out+0x28#64 ∨ pc = &out+0x84#64)
    {y : Nat → BitVec 64} {os' : OS} {fp len : BitVec 64}
    (hy : Clobbers x y (1 :: 2 :: 8 :: 9 :: callerSaved)) (h2 : y 2 = x 2 - 32) (h8 : y 8 = x 10)
    (h9 : y 9 = x 12) (h13 : y 13 = len) (hs : SameFds os os') (hlen : bs.length = (x 12).toNat)
    (hl : len = BitVec.ofNat 64 acc.length) (ho : (x 10).toNat % 8 = 0 ∧ (x 10).toNat + 32 < 2 ^ 64) :
    ⊢ textCode -∗ outFrame x -∗ osIs os' -∗ ptsN (x 10) sinkQ rwPerm 8 fp -∗
      ptsN (x 10 + 8 + 8 + 8) (.own 1) rwPerm 8 len -∗
      ((⌜fp = 0⌝ ∗ sinkBuf (x 10) (acc ++ bs) (r - bs.length)) ∨ (⌜fp ≠ 0⌝ ∗ sinkFile os' (x 10) fp)) -∗
      bytesQ (x 11) dq p bs -∗ outK x f os acc dq p bs r Φ -∗ WP (AExpr.run ⟨pc, y, f⟩) {{ Φ }} := by
  iintro #Hc ⟨H0, H1, H2, H3, HL⟩ Hos Hfp Hlen HT HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  rcases hpc with rfl | rfl
  all_goals
    sl_step Hc
    rw [h9, h13]
    sl_step Hc with Hlen
    sl_step Hc with H3
    sl_step Hc with H2
    sl_step Hc with H1
    sl_step Hc; sl_step Hc
    iapply K $$ %os' %_ [] [H0 H1 H2 H3 HL] Hos [Hfp Hlen HT] HS
    · ipureintro; exact ⟨by restore_clob hy, hs⟩
    · out_slots
    · unfold sinkAt
      isplitr; · ipureintro; exact ho
      iexists fp
      isplitl [Hfp]; · iexact Hfp
      have e : x 12 + len = BitVec.ofNat 64 (acc ++ bs).length := by
        apply BitVec.eq_of_toNat_eq
        simp only [hl, BitVec.toNat_add, BitVec.toNat_ofNat, List.length_append]; omega
      isplitl [Hlen]; · rw [← e]; iexact Hlen
      iexact HT

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `out`'s buffer loop (`4000b270`): copy `p[i]` to `buf[len + i]` if `len + i + 1 < cap`. -/
theorem out_bloop (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hlen : bs.length = (x 12).toNat)
    (hpr : p.r = true) (hr : bs.length ≤ r) {len buf cap : BitVec 64} (hl : len = BitVec.ofNat 64 acc.length)
    (hlr : acc.length + r + 1 < 2 ^ 64)
    (ho : (x 10).toNat % 8 = 0 ∧ (x 10).toNat + 32 < 2 ^ 64) :
    ⊢ textCode -∗ ∀ i y (ws : List Byte), ⌜Clobbers x y (1 :: 2 :: 8 :: 9 :: callerSaved) ∧
        y 2 = x 2 - 32 ∧ y 8 = x 10 ∧ y 9 = x 12 ∧ y 13 = len ∧ y 16 = x 11 ∧
        y 15 = BitVec.ofNat 64 i ∧ i < bs.length ∧ ws.length = min (acc.length + r) (cap.toNat - 1) ∧
        ∀ j, j < acc.length + i → j < cap.toNat - 1 → ws.getD j 0 = (acc ++ bs).getD j 0⌝ -∗
      outFrame x -∗ osIs os -∗ ptsN (x 10) sinkQ rwPerm 8 0 -∗
      ptsN (x 10 + 8 + 8 + 8) (.own 1) rwPerm 8 len -∗ ptsN (x 10 + 8) sinkQ rwPerm 8 buf -∗
      ptsN (x 10 + 8 + 8) sinkQ rwPerm 8 cap -∗ bytesAt buf rwPerm ws -∗
      bytesQ (x 11) dq p bs -∗ outK x f os acc dq p bs r Φ -∗ WP (AExpr.run ⟨&out+0x54#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro %i %y %ws %⟨hy, h2, h8, h9, h13, h16, h15, hi, hws, hpre⟩ HF Hos Hfp Hlen Hbuf Hcap Hws HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hlt : len.toNat = acc.length := by rw [hl, BitVec.toNat_ofNat]; omega
  sl_step Hc with Hcap
  iterate 5 sl_step Hc
  have hn64 : bs.length < 2 ^ 64 := by have := (x 12).isLt; omega
  have hi64 : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; omega
  have hsum : (BitVec.ofNat 64 i + len + 1#64).toNat = i + len.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hi64]; simp; omega
  sl_cases hc
  · -- no room: skip the store
    have hpre' : ∀ j, j < acc.length + (i + 1) → j < cap.toNat - 1 → ws.getD j 0 = (acc ++ bs).getD j 0 := by
      rw [h15, h13] at hc; simp only [BitVec.lt_def, hsum] at hc
      intro j h1 h2; exact hpre j (by omega) h2
    sl_step Hc
    try rw [h15]
    sl_cases hne
    · have hi1 : i + 1 < bs.length := by
        rcases Nat.lt_or_ge (i + 1) bs.length with h | h
        · exact h
        · exfalso; apply hne; rw [h9]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, hi64]; simp; omega
      iapply IH $$ %(i + 1) %_ %_ [] HF Hos Hfp Hlen Hbuf Hcap Hws HS K
      ipureintro
      refine ⟨Clobbers.trans hy (by unfold callerSaved; clobbers), ?_⟩
      sl_simp
      refine ⟨h2, h8, h9, h13, h16, ?_, hi1, hws, hpre'⟩
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hi64]; simp; try omega
    · have hin : i + 1 = bs.length := by
        have := congrArg BitVec.toNat (Decidable.not_not.1 hne); rw [h9, BitVec.toNat_add, hi64] at this; simp at this; omega
      iapply out_exit (fp := 0) (len := len) hx0 hsp (Or.inr rfl) (Clobbers.trans hy (by unfold callerSaved; clobbers))
        (by sl_simp; exact h2) (by sl_simp; exact h8) (by sl_simp; exact h9) (by sl_simp <;> exact h13) (SameFds.refl os)
        hlen hl ho
        $$ Hc HF Hos Hfp Hlen [Hbuf Hcap Hws] HS K
      ileft
      isplitr; · ipureintro; rfl
      iexists buf, cap, ws
      isplitl [Hbuf]; · iexact Hbuf
      isplitl [Hcap]; · iexact Hcap
      isplitr; · ipureintro; exact sinkBuf_fin hr hlr hws (by rw [← hin]; exact hpre')
      iexact Hws
  · sl_step Hc with Hbuf
    rw [h16, h15]
    ihave ⟨Hb, Hw⟩ := bytesQ_read bs i (x 11) hi $$ HS
    sl_step Hc with Hb
    ihave HS := Hw $$ Hb
    sl_step Hc
    rw [h13]
    have hwi : len.toNat + i < ws.length := by
      rw [h15, h13] at hc; simp only [Decidable.not_not, BitVec.lt_def, hsum] at hc; rw [hws]; omega
    have ea : buf + (BitVec.ofNat 64 i + len) = buf + BitVec.ofNat 64 (len.toNat + i) := by
      congr 1; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hi64]; simp; omega
    rw [ea]
    ihave ⟨Hd, Hw⟩ := bytesQ_write ws (len.toNat + i) buf hwi $$ Hws
    sl_step Hc with Hd
    ihave Hws := Hw $$ Hd
    have hpre' := getD_set_ext (b := bs.getD i 0) (Q := fun j => j < cap.toNat - 1) hwi
      (L := acc ++ bs) (fun j h1 h2 => hpre j (by omega) h2)
      (by rw [getD_append_r (by omega)]; congr 1; omega)
    sl_step Hc with Hlen
    sl_step Hc
    try rw [h15]
    sl_cases hne
    · have hi1 : i + 1 < bs.length := by
        rcases Nat.lt_or_ge (i + 1) bs.length with h | h
        · exact h
        · exfalso; apply hne; rw [h9]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, hi64]; simp; omega
      iapply IH $$ %(i + 1) %_ %_ [] HF Hos Hfp Hlen Hbuf Hcap Hws HS K
      ipureintro
      refine ⟨Clobbers.trans hy (by unfold callerSaved; clobbers), ?_⟩
      sl_simp
      refine ⟨h2, h8, h9, trivial, h16, ?_, hi1, by rw [List.length_set]; exact hws,
        fun j h1 h2 => hpre' j (by omega) h2⟩
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hi64]; simp; try omega
    · have hin : i + 1 = bs.length := by
        have := congrArg BitVec.toNat (Decidable.not_not.1 hne); rw [h9, BitVec.toNat_add, hi64] at this; simp at this; omega
      iapply out_exit (fp := 0) (len := len) hx0 hsp (Or.inr rfl) (Clobbers.trans hy (by unfold callerSaved; clobbers))
        (by sl_simp; exact h2) (by sl_simp; exact h8) (by sl_simp; exact h9) (by sl_simp) (SameFds.refl os)
        hlen hl ho
        $$ Hc HF Hos Hfp Hlen [Hbuf Hcap Hws] HS K
      have hfin := sinkBuf_fin hr hlr (by rw [List.length_set]; exact hws)
        (fun j h1 h2 => hpre' j (by omega) h2)
      ileft
      isplitr; · ipureintro; rfl
      iexists buf, cap, _
      isplitl [Hbuf]; · iexact Hbuf
      isplitl [Hcap]; · iexact Hcap
      isplitr; · ipureintro; exact hfin
      iexact Hws

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `out(o, p, n)` (`4000b21c`): emit `p[0..n)` to the sink `o`. -/
theorem out_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hlen : bs.length = (x 12).toNat)
    (hpr : p.r = true) (hr : bs.length ≤ r) :
    ⊢ textCode -∗ slots (x 2 - 128) 16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ bytesQ (x 11) dq p bs -∗
      outK x f os acc dq p bs r Φ -∗ WP (AExpr.run ⟨&out#64, x, f⟩) {{ Φ }} := by
  iintro #Hc Hs Hos HK HS K
  unfold sinkAt
  icases HK with ⟨%ho, %fp, Hfp, Hlen, HT⟩
  ihave ⟨HL, Hs⟩ := (slots_split (a := x 2 - 128) (b := x 2 - 32) 12 4 (by bv_omega)).1 $$ Hs
  ihave ⟨H0, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w2, H2⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ Hs
  sl_step Hc
  sl_step Hc with H2
  sl_step Hc
  sl_step Hc with Hfp
  sl_step Hc with H1
  sl_step Hc with H3
  sl_step Hc
  sl_step Hc
  sl_cases hf
  · have hf0 : fp = 0 := by sl_simp at hf; exact hf
    subst hf0
    icases HT with (⟨%-, HB⟩ | ⟨%hne, -⟩)
    all_goals first | (exfalso; exact hne rfl) | skip
    sl_step Hc with Hlen
    sl_step Hc; sl_step Hc; sl_step Hc
    sl_cases hn
    · have hx12 : x 12 = 0 := by sl_simp at hn; exact hn
      have hn0 : bs.length = 0 := by rw [hlen, hx12]; rfl
      iapply out_exit (fp := 0) (len := BitVec.ofNat 64 acc.length) hx0 hsp (Or.inl rfl) (by unfold callerSaved; clobbers)
        (by sl_simp; bv_omega) (by sl_simp) (by sl_simp) (by sl_simp) (SameFds.refl os) hlen rfl ho
        $$ Hc [H0 H1 H2 H3 HL] Hos Hfp Hlen [HB] HS K
      · isplitl [H0]; · iexact H0
        isplitl [H1]; · iexact H1
        isplitl [H2]; · iexact H2
        isplitl [H3]; · iexact H3
        iexact HL
      · ileft; isplitr; · ipureintro; rfl
        rw [List.eq_nil_of_length_eq_zero hn0, List.append_nil, List.length_nil, Nat.sub_zero]; iexact HB
    · icases HB with ⟨%buf, %cap, %ws, Hbuf, Hcap, %⟨hlr, hws, hpre⟩, Hws⟩
      have hn0 : 0 < bs.length := by
        rw [hlen]; have : x 12 ≠ 0 := by intro h; apply hn; sl_simp; exact h
        bv_omega
      iapply out_bloop (x := x) (len := BitVec.ofNat 64 acc.length) (buf := buf) (cap := cap) hx0 hsp hlen hpr hr rfl hlr ho
        $$ Hc %0 %_ %ws [] [H0 H1 H2 H3 HL] Hos Hfp Hlen Hbuf Hcap Hws HS K
      · ipureintro
        refine ⟨by unfold callerSaved; clobbers, ?_⟩
        sl_simp
        refine ⟨by bv_omega, trivial, trivial, trivial, trivial, rfl, hn0, hws, fun j h1 h2 => ?_⟩
        rw [hpre j (by omega) h2, getD_append_l (by omega)]
      · isplitl [H0]; · iexact H0
        isplitl [H1]; · iexact H1
        isplitl [H2]; · iexact H2
        isplitl [H3]; · iexact H3
        iexact HL
  · icases HT with (⟨%hne, -⟩ | ⟨%hne, Hw1, Hw2, %fd, %u, %af, %pos, %hout, HF⟩)
    · exfalso; apply hf; sl_simp; exact hne
    sl_step Hc
    sl_regs z hz
    have P := stdio_write_spec (x := z) (f := f) (os := os) (fd := fd) (u := u) (af := af)
      (dq := dq) (p := p) (bs := bs) (Φ := Φ)
      (by subst hz; sl_simp <;> exact hx0) (by subst hz; sl_simp; bv_omega)
      (by subst hz; sl_simp; exact hlen) hpr hout (pos := pos)
    subst hz
    simp (disch := decide) only [swK, updX_same, updX_ne, BitVec.reduceAnd] at P
    ihave HL := slots_mv (b := x 2 + 18446744073709551584#64 - 96) (by bv_omega) $$ HL
    iapply P $$ Hc HL Hos HF HS
    iintro %os' %x' %pos' %⟨hcl, hs'⟩ HL Hos HF HS
    have hy : Clobbers x x' (1 :: 2 :: 8 :: 9 :: callerSaved) :=
      Clobbers.trans (by unfold callerSaved; clobbers) (hcl.mono fun j h => by
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega)
    have e0 : x' 0 = 0 := (hy 0 (by decide)).trans hx0
    have e2 : x' 2 = x 2 - 32 := (hcl 2 (by decide)).trans (by sl_simp; bv_omega)
    have e8 : x' 8 = x 10 := (hcl 8 (by decide)).trans (by sl_simp)
    have e9 : x' 9 = x 12 := (hcl 9 (by decide)).trans (by sl_simp)
    clear P
    ihave HL := slots_mv (b := x 2 - 128) (by bv_omega) $$ HL
    ihave Hlen : ptsN (x' 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 acc.length) $$ [Hlen]
    · rw [e8]; iexact Hlen
    sl_step Hc with Hlen
    ihave Hlen : ptsN (x 10 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 acc.length) $$ [Hlen]
    · rw [e8]; iexact Hlen
    iapply out_exit (fp := fp) (len := BitVec.ofNat 64 acc.length) hx0 hsp (Or.inl rfl)
      (Clobbers.trans hy (by unfold callerSaved; clobbers))
      (by first | exact e2 | (sl_simp; exact e2)) (by first | exact e8 | (sl_simp; exact e8))
      (by first | exact e9 | (sl_simp; exact e9)) (by sl_simp) hs' hlen rfl ho
      $$ Hc [H0 H1 H2 H3 HL] Hos Hfp Hlen [Hw1 Hw2 HF] HS K
    · isplitl [H0]; · iexact H0
      isplitl [H1]; · iexact H1
      isplitl [H2]; · iexact H2
      isplitl [H3]; · iexact H3
      iexact HL
    · iright; isplitr; · ipureintro; intro h; apply hf; sl_simp; exact h
      isplitl [Hw1]; · iexact Hw1
      isplitl [Hw2]; · iexact Hw2
      iexists fd, u, af, pos'
      isplitr; · ipureintro; exact hout.of_same hs'
      iexact HF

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

/-- The continuation of a `pad` loop that emits `m` more copies of `c`. -/
abbrev padK (exit : Addr) (cnt : Nat) (y : Nat → BitVec 64) (os : OS) (acc : List Byte) (r m : Nat)
    (k : Nat) : IP :=
  iprop(∀ y' os', ⌜Clobbers y y' (1 :: cnt :: k :: callerSaved) ∧ SameFds os os' ∧ y' cnt = 0⌝ -∗
    bytesAt s rwPerm (List.replicate 32 c) -∗ slots (s - 128) 16 -∗ osIs os' -∗
    sinkAt os' o (acc ++ List.replicate m c) (r - m) -∗ WP (AExpr.run ⟨exit, y', f⟩) {{ Φ }})

variable {f Φ s o c}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `field`'s zero pad loop (`4000b378`): `out(o, chunk, k)` for `k = min n 32` until `n = 0`. -/
theorem pad_b378 (hs : s.toNat % 16 = 0) :
    ⊢ textCode -∗ ∀ m y acc r os, ⌜y 0 = 0 ∧ y 2 = s ∧ y 18 = o ∧ y 20 = s ∧ y 21 = 32 ∧
        y 8 = BitVec.ofNat 64 m ∧ 0 < m ∧ m < 2 ^ 64 ∧ m ≤ r⌝ -∗
      bytesAt s rwPerm (List.replicate 32 c) -∗ slots (s - 128) 16 -∗ osIs os -∗ sinkAt os o acc r -∗
      padK f Φ s o c &field+0xe0#64 8 y os acc r m 9 -∗ WP (AExpr.run ⟨&field+0xbc#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro %m %y %acc %r %os %⟨hy0, h2, h18, h20, h21, h8, hm0, hm64, hmr⟩ Hch Hsl Hos Hk K
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_step Hc
  sl_cases hb
  · have hm32 : m ≤ 32 := by
      rw [h21, h8] at hb; simp [BitVec.lt_def] at hb; omega
    obtain ⟨kk, hkk⟩ : ∃ kk, kk = m := ⟨m, rfl⟩
    have hk9 : y 8 = BitVec.ofNat 64 kk := by rw [hkk]; exact h8
    have hkm : kk ≤ m ∧ kk ≤ 32 ∧ 0 < kk := by omega
    · skip
      sl_step Hc; sl_step Hc; sl_step Hc
      sl_regs z hz
      have P := out_spec (x := z) (f := f) (os := os) (acc := acc) (dq := .own 1) (p := rwPerm)
        (bs := List.replicate kk c) (r := r) (Φ := Φ)
        (by subst hz; sl_simp <;> exact hy0) (by subst hz; sl_simp; rw [h2]; exact hs)
        (by subst hz; sl_simp; simp [hk9] <;> omega) rfl (by simp; omega)
      subst hz
      simp (disch := decide) only [outK, updX_same, updX_ne, BitVec.reduceAnd, List.length_replicate] at P
      have e : List.replicate 32 c = List.replicate (kk + (32 - kk)) c := by congr 1; omega
      ihave Hch : bytesAt s rwPerm (List.replicate (kk + (32 - kk)) c) $$ [Hch]
      · rw [← e]; iexact Hch
      ihave ⟨Hc1, Hc2⟩ := (bytesAt_rep_add s c kk (32 - kk)).1 $$ Hch
      ihave Hsl : slots (y 2 - 128) 16 $$ [Hsl]
      · rw [h2]; iexact Hsl
      ihave Hk : sinkAt os (y 18) acc r $$ [Hk]
      · rw [h18]; iexact Hk
      ihave Hc1 : bytesQ (y 20) (DFrac.own 1) rwPerm (List.replicate kk c) $$ [Hc1]
      · rw [h20]; iexact Hc1
      iapply P $$ Hc Hsl Hos Hk Hc1
      iintro %os' %x' %⟨hcl, hs'⟩ Hsl Hos Hk Hc1
      rw [h2, h18, h20]
      clear P
      ihave Hch : bytesAt s rwPerm (List.replicate 32 c) $$ [Hc1 Hc2]
      · rw [e]; iapply (bytesAt_rep_add s c kk (32 - kk)).2; isplitl [Hc1]; · iexact Hc1
        iexact Hc2
      have hz : Clobbers y x' (1 :: 8 :: 9 :: callerSaved) :=
        Clobbers.trans (by unfold callerSaved; clobbers) (hcl.mono fun j h => by
          simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega)
      have e0 : x' 0 = 0 := (hz 0 (by decide)).trans hy0
      have e2 : x' 2 = s := (hcl 2 (by decide)).trans (by sl_simp; exact h2)
      have e18 : x' 18 = o := (hcl 18 (by decide)).trans (by sl_simp; exact h18)
      have e20 : x' 20 = s := (hcl 20 (by decide)).trans (by sl_simp; exact h20)
      have e21 : x' 21 = 32 := (hcl 21 (by decide)).trans (by sl_simp; exact h21)
      have e8 : x' 8 = BitVec.ofNat 64 (m - kk) := (hcl 8 (by decide)).trans (by
        sl_simp; simp only [hk9]; (try simp only [h8]); apply BitVec.eq_of_toNat_eq; simp <;> omega)
      sl_step Hc
      sl_cases hne
      · iapply IH $$ %(m - kk) %x' %(acc ++ List.replicate kk c) %(r - kk) %os' [] Hch Hsl Hos Hk [K]
        · ipureintro
          refine ⟨e0, e2, e18, e20, e21, e8, ?_, by omega, by omega⟩
          rcases Nat.eq_zero_or_pos (m - kk) with h | h
          · exfalso; apply hne; rw [e8, h]; rfl
          · exact h
        iintro %y' %os'' %⟨hc2, hs2, h8'⟩ Hch Hsl Hos Hk
        iapply K $$ %y' %os'' [] Hch Hsl Hos [Hk]
        · ipureintro; exact ⟨Clobbers.trans hz hc2, hs'.trans hs2, h8'⟩
        rw [List.append_assoc, List.replicate_append_replicate, Nat.sub_sub, Nat.add_sub_cancel' (by omega)]
        iexact Hk
      · have hm : m - kk = 0 := by
          have := congrArg BitVec.toNat (Decidable.not_not.1 hne); rw [e8] at this; simp at this; omega
        iapply K $$ %x' %os' [] Hch Hsl Hos [Hk]
        · ipureintro; exact ⟨hz, hs', by rw [e8, hm]; rfl⟩
        rw [show kk = m by omega]
        iexact Hk
  · have hm32 : 32 < m := by
      rw [h21, h8] at hb; simp [BitVec.lt_def] at hb; omega
    obtain ⟨kk, hkk⟩ : ∃ kk, kk = 32 := ⟨32, rfl⟩
    have hk9 : (32#64 : BitVec 64) = BitVec.ofNat 64 kk := by rw [hkk]
    have hkm : kk ≤ m ∧ kk ≤ 32 ∧ 0 < kk := by omega
    sl_step Hc
    · skip
      sl_step Hc; sl_step Hc; sl_step Hc
      sl_regs z hz
      have P := out_spec (x := z) (f := f) (os := os) (acc := acc) (dq := .own 1) (p := rwPerm)
        (bs := List.replicate kk c) (r := r) (Φ := Φ)
        (by subst hz; sl_simp <;> exact hy0) (by subst hz; sl_simp; rw [h2]; exact hs)
        (by subst hz; sl_simp; simp [hk9] <;> omega) rfl (by simp; omega)
      subst hz
      simp (disch := decide) only [outK, updX_same, updX_ne, BitVec.reduceAnd, List.length_replicate] at P
      have e : List.replicate 32 c = List.replicate (kk + (32 - kk)) c := by congr 1; omega
      ihave Hch : bytesAt s rwPerm (List.replicate (kk + (32 - kk)) c) $$ [Hch]
      · rw [← e]; iexact Hch
      ihave ⟨Hc1, Hc2⟩ := (bytesAt_rep_add s c kk (32 - kk)).1 $$ Hch
      ihave Hsl : slots (y 2 - 128) 16 $$ [Hsl]
      · rw [h2]; iexact Hsl
      ihave Hk : sinkAt os (y 18) acc r $$ [Hk]
      · rw [h18]; iexact Hk
      ihave Hc1 : bytesQ (y 20) (DFrac.own 1) rwPerm (List.replicate kk c) $$ [Hc1]
      · rw [h20]; iexact Hc1
      iapply P $$ Hc Hsl Hos Hk Hc1
      iintro %os' %x' %⟨hcl, hs'⟩ Hsl Hos Hk Hc1
      rw [h2, h18, h20]
      clear P
      ihave Hch : bytesAt s rwPerm (List.replicate 32 c) $$ [Hc1 Hc2]
      · rw [e]; iapply (bytesAt_rep_add s c kk (32 - kk)).2; isplitl [Hc1]; · iexact Hc1
        iexact Hc2
      have hz : Clobbers y x' (1 :: 8 :: 9 :: callerSaved) :=
        Clobbers.trans (by unfold callerSaved; clobbers) (hcl.mono fun j h => by
          simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega)
      have e0 : x' 0 = 0 := (hz 0 (by decide)).trans hy0
      have e2 : x' 2 = s := (hcl 2 (by decide)).trans (by sl_simp; exact h2)
      have e18 : x' 18 = o := (hcl 18 (by decide)).trans (by sl_simp; exact h18)
      have e20 : x' 20 = s := (hcl 20 (by decide)).trans (by sl_simp; exact h20)
      have e21 : x' 21 = 32 := (hcl 21 (by decide)).trans (by sl_simp; exact h21)
      have e8 : x' 8 = BitVec.ofNat 64 (m - kk) := (hcl 8 (by decide)).trans (by
        sl_simp; simp only [hk9]; (try simp only [h8]); apply BitVec.eq_of_toNat_eq; simp <;> omega)
      sl_step Hc
      sl_cases hne
      · iapply IH $$ %(m - kk) %x' %(acc ++ List.replicate kk c) %(r - kk) %os' [] Hch Hsl Hos Hk [K]
        · ipureintro
          refine ⟨e0, e2, e18, e20, e21, e8, ?_, by omega, by omega⟩
          rcases Nat.eq_zero_or_pos (m - kk) with h | h
          · exfalso; apply hne; rw [e8, h]; rfl
          · exact h
        iintro %y' %os'' %⟨hc2, hs2, h8'⟩ Hch Hsl Hos Hk
        iapply K $$ %y' %os'' [] Hch Hsl Hos [Hk]
        · ipureintro; exact ⟨Clobbers.trans hz hc2, hs'.trans hs2, h8'⟩
        rw [List.append_assoc, List.replicate_append_replicate, Nat.sub_sub, Nat.add_sub_cancel' (by omega)]
        iexact Hk
      · have hm : m - kk = 0 := by
          have := congrArg BitVec.toNat (Decidable.not_not.1 hne); rw [e8] at this; simp at this; omega
        iapply K $$ %x' %os' [] Hch Hsl Hos [Hk]
        · ipureintro; exact ⟨hz, hs', by rw [e8, hm]; rfl⟩
        rw [show kk = m by omega]
        iexact Hk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `field`'s pad loop (`4000b434`): `out(o, chunk, k)` for `k = min n 32` until `n = 0`. -/
theorem pad_b434 (hs : s.toNat % 16 = 0) :
    ⊢ textCode -∗ ∀ m y acc r os, ⌜y 0 = 0 ∧ y 2 = s ∧ y 18 = o ∧ y 20 = s ∧ y 27 = 32 ∧
        y 9 = BitVec.ofNat 64 m ∧ 0 < m ∧ m < 2 ^ 64 ∧ m ≤ r⌝ -∗
      bytesAt s rwPerm (List.replicate 32 c) -∗ slots (s - 128) 16 -∗ osIs os -∗ sinkAt os o acc r -∗
      padK f Φ s o c &field+0x19c#64 9 y os acc r m 21 -∗ WP (AExpr.run ⟨&field+0x178#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro %m %y %acc %r %os %⟨hy0, h2, h18, h20, hT, hC, hm0, hm64, hmr⟩ Hch Hsl Hos Hk K
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_step Hc
  sl_cases hb
  · have hm32 : m ≤ 32 := by
      rw [hT, hC] at hb; simp [BitVec.lt_def] at hb; omega
    obtain ⟨kk, hkk⟩ : ∃ kk, kk = m := ⟨m, rfl⟩
    have hk9 : y 9 = BitVec.ofNat 64 kk := by rw [hkk]; exact hC
    have hkm : kk ≤ m ∧ kk ≤ 32 ∧ 0 < kk := by omega
    · skip
      sl_step Hc; sl_step Hc; sl_step Hc
      sl_regs z hz
      have P := out_spec (x := z) (f := f) (os := os) (acc := acc) (dq := .own 1) (p := rwPerm)
        (bs := List.replicate kk c) (r := r) (Φ := Φ)
        (by subst hz; sl_simp <;> exact hy0) (by subst hz; sl_simp; rw [h2]; exact hs)
        (by subst hz; sl_simp; simp [hk9] <;> omega) rfl (by simp; omega)
      subst hz
      simp (disch := decide) only [outK, updX_same, updX_ne, BitVec.reduceAnd, List.length_replicate] at P
      have e : List.replicate 32 c = List.replicate (kk + (32 - kk)) c := by congr 1; omega
      ihave Hch : bytesAt s rwPerm (List.replicate (kk + (32 - kk)) c) $$ [Hch]
      · rw [← e]; iexact Hch
      ihave ⟨Hc1, Hc2⟩ := (bytesAt_rep_add s c kk (32 - kk)).1 $$ Hch
      ihave Hsl : slots (y 2 - 128) 16 $$ [Hsl]
      · rw [h2]; iexact Hsl
      ihave Hk : sinkAt os (y 18) acc r $$ [Hk]
      · rw [h18]; iexact Hk
      ihave Hc1 : bytesQ (y 20) (DFrac.own 1) rwPerm (List.replicate kk c) $$ [Hc1]
      · rw [h20]; iexact Hc1
      iapply P $$ Hc Hsl Hos Hk Hc1
      iintro %os' %x' %⟨hcl, hs'⟩ Hsl Hos Hk Hc1
      rw [h2, h18, h20]
      clear P
      ihave Hch : bytesAt s rwPerm (List.replicate 32 c) $$ [Hc1 Hc2]
      · rw [e]; iapply (bytesAt_rep_add s c kk (32 - kk)).2; isplitl [Hc1]; · iexact Hc1
        iexact Hc2
      have hz : Clobbers y x' (1 :: 9 :: 21 :: callerSaved) :=
        Clobbers.trans (by unfold callerSaved; clobbers) (hcl.mono fun j h => by
          simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega)
      have e0 : x' 0 = 0 := (hz 0 (by decide)).trans hy0
      have e2 : x' 2 = s := (hcl 2 (by decide)).trans (by sl_simp; exact h2)
      have e18 : x' 18 = o := (hcl 18 (by decide)).trans (by sl_simp; exact h18)
      have e20 : x' 20 = s := (hcl 20 (by decide)).trans (by sl_simp; exact h20)
      have eT : x' 27 = 32 := (hcl 27 (by decide)).trans (by sl_simp; exact hT)
      have eC : x' 9 = BitVec.ofNat 64 (m - kk) := (hcl 9 (by decide)).trans (by
        sl_simp; simp only [hk9]; (try simp only [hC]); apply BitVec.eq_of_toNat_eq; simp <;> omega)
      sl_step Hc
      sl_cases hne
      · iapply IH $$ %(m - kk) %x' %(acc ++ List.replicate kk c) %(r - kk) %os' [] Hch Hsl Hos Hk [K]
        · ipureintro
          refine ⟨e0, e2, e18, e20, eT, eC, ?_, by omega, by omega⟩
          rcases Nat.eq_zero_or_pos (m - kk) with h | h
          · exfalso; apply hne; rw [eC, h]; rfl
          · exact h
        iintro %y' %os'' %⟨hc2, hs2, hC'⟩ Hch Hsl Hos Hk
        iapply K $$ %y' %os'' [] Hch Hsl Hos [Hk]
        · ipureintro; exact ⟨Clobbers.trans hz hc2, hs'.trans hs2, hC'⟩
        rw [List.append_assoc, List.replicate_append_replicate, Nat.sub_sub, Nat.add_sub_cancel' (by omega)]
        iexact Hk
      · have hm : m - kk = 0 := by
          have := congrArg BitVec.toNat (Decidable.not_not.1 hne); rw [eC] at this; simp at this; omega
        iapply K $$ %x' %os' [] Hch Hsl Hos [Hk]
        · ipureintro; exact ⟨hz, hs', by rw [eC, hm]; rfl⟩
        rw [show kk = m by omega]
        iexact Hk
  · have hm32 : 32 < m := by
      rw [hT, hC] at hb; simp [BitVec.lt_def] at hb; omega
    obtain ⟨kk, hkk⟩ : ∃ kk, kk = 32 := ⟨32, rfl⟩
    have hk9 : (32#64 : BitVec 64) = BitVec.ofNat 64 kk := by rw [hkk]
    have hkm : kk ≤ m ∧ kk ≤ 32 ∧ 0 < kk := by omega
    sl_step Hc
    · skip
      sl_step Hc; sl_step Hc; sl_step Hc
      sl_regs z hz
      have P := out_spec (x := z) (f := f) (os := os) (acc := acc) (dq := .own 1) (p := rwPerm)
        (bs := List.replicate kk c) (r := r) (Φ := Φ)
        (by subst hz; sl_simp <;> exact hy0) (by subst hz; sl_simp; rw [h2]; exact hs)
        (by subst hz; sl_simp; simp [hk9] <;> omega) rfl (by simp; omega)
      subst hz
      simp (disch := decide) only [outK, updX_same, updX_ne, BitVec.reduceAnd, List.length_replicate] at P
      have e : List.replicate 32 c = List.replicate (kk + (32 - kk)) c := by congr 1; omega
      ihave Hch : bytesAt s rwPerm (List.replicate (kk + (32 - kk)) c) $$ [Hch]
      · rw [← e]; iexact Hch
      ihave ⟨Hc1, Hc2⟩ := (bytesAt_rep_add s c kk (32 - kk)).1 $$ Hch
      ihave Hsl : slots (y 2 - 128) 16 $$ [Hsl]
      · rw [h2]; iexact Hsl
      ihave Hk : sinkAt os (y 18) acc r $$ [Hk]
      · rw [h18]; iexact Hk
      ihave Hc1 : bytesQ (y 20) (DFrac.own 1) rwPerm (List.replicate kk c) $$ [Hc1]
      · rw [h20]; iexact Hc1
      iapply P $$ Hc Hsl Hos Hk Hc1
      iintro %os' %x' %⟨hcl, hs'⟩ Hsl Hos Hk Hc1
      rw [h2, h18, h20]
      clear P
      ihave Hch : bytesAt s rwPerm (List.replicate 32 c) $$ [Hc1 Hc2]
      · rw [e]; iapply (bytesAt_rep_add s c kk (32 - kk)).2; isplitl [Hc1]; · iexact Hc1
        iexact Hc2
      have hz : Clobbers y x' (1 :: 9 :: 21 :: callerSaved) :=
        Clobbers.trans (by unfold callerSaved; clobbers) (hcl.mono fun j h => by
          simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega)
      have e0 : x' 0 = 0 := (hz 0 (by decide)).trans hy0
      have e2 : x' 2 = s := (hcl 2 (by decide)).trans (by sl_simp; exact h2)
      have e18 : x' 18 = o := (hcl 18 (by decide)).trans (by sl_simp; exact h18)
      have e20 : x' 20 = s := (hcl 20 (by decide)).trans (by sl_simp; exact h20)
      have eT : x' 27 = 32 := (hcl 27 (by decide)).trans (by sl_simp; exact hT)
      have eC : x' 9 = BitVec.ofNat 64 (m - kk) := (hcl 9 (by decide)).trans (by
        sl_simp; simp only [hk9]; (try simp only [hC]); apply BitVec.eq_of_toNat_eq; simp <;> omega)
      sl_step Hc
      sl_cases hne
      · iapply IH $$ %(m - kk) %x' %(acc ++ List.replicate kk c) %(r - kk) %os' [] Hch Hsl Hos Hk [K]
        · ipureintro
          refine ⟨e0, e2, e18, e20, eT, eC, ?_, by omega, by omega⟩
          rcases Nat.eq_zero_or_pos (m - kk) with h | h
          · exfalso; apply hne; rw [eC, h]; rfl
          · exact h
        iintro %y' %os'' %⟨hc2, hs2, hC'⟩ Hch Hsl Hos Hk
        iapply K $$ %y' %os'' [] Hch Hsl Hos [Hk]
        · ipureintro; exact ⟨Clobbers.trans hz hc2, hs'.trans hs2, hC'⟩
        rw [List.append_assoc, List.replicate_append_replicate, Nat.sub_sub, Nat.add_sub_cancel' (by omega)]
        iexact Hk
      · have hm : m - kk = 0 := by
          have := congrArg BitVec.toNat (Decidable.not_not.1 hne); rw [eC] at this; simp at this; omega
        iapply K $$ %x' %os' [] Hch Hsl Hos [Hk]
        · ipureintro; exact ⟨hz, hs', by rw [eC, hm]; rfl⟩
        rw [show kk = m by omega]
        iexact Hk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `field`'s pad loop (`4000b498`): `out(o, chunk, k)` for `k = min n 32` until `n = 0`. -/
theorem pad_b498 (hs : s.toNat % 16 = 0) :
    ⊢ textCode -∗ ∀ m y acc r os, ⌜y 0 = 0 ∧ y 2 = s ∧ y 18 = o ∧ y 20 = s ∧ y 9 = 32 ∧
        y 19 = BitVec.ofNat 64 m ∧ 0 < m ∧ m < 2 ^ 64 ∧ m ≤ r⌝ -∗
      bytesAt s rwPerm (List.replicate 32 c) -∗ slots (s - 128) 16 -∗ osIs os -∗ sinkAt os o acc r -∗
      padK f Φ s o c &field+0x200#64 19 y os acc r m 8 -∗ WP (AExpr.run ⟨&field+0x1dc#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro %m %y %acc %r %os %⟨hy0, h2, h18, h20, hT, hC, hm0, hm64, hmr⟩ Hch Hsl Hos Hk K
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_step Hc
  sl_cases hb
  · have hm32 : m ≤ 32 := by
      rw [hT, hC] at hb; simp [BitVec.lt_def] at hb; omega
    obtain ⟨kk, hkk⟩ : ∃ kk, kk = m := ⟨m, rfl⟩
    have hk9 : y 19 = BitVec.ofNat 64 kk := by rw [hkk]; exact hC
    have hkm : kk ≤ m ∧ kk ≤ 32 ∧ 0 < kk := by omega
    · skip
      sl_step Hc; sl_step Hc; sl_step Hc
      sl_regs z hz
      have P := out_spec (x := z) (f := f) (os := os) (acc := acc) (dq := .own 1) (p := rwPerm)
        (bs := List.replicate kk c) (r := r) (Φ := Φ)
        (by subst hz; sl_simp <;> exact hy0) (by subst hz; sl_simp; rw [h2]; exact hs)
        (by subst hz; sl_simp; simp [hk9] <;> omega) rfl (by simp; omega)
      subst hz
      simp (disch := decide) only [outK, updX_same, updX_ne, BitVec.reduceAnd, List.length_replicate] at P
      have e : List.replicate 32 c = List.replicate (kk + (32 - kk)) c := by congr 1; omega
      ihave Hch : bytesAt s rwPerm (List.replicate (kk + (32 - kk)) c) $$ [Hch]
      · rw [← e]; iexact Hch
      ihave ⟨Hc1, Hc2⟩ := (bytesAt_rep_add s c kk (32 - kk)).1 $$ Hch
      ihave Hsl : slots (y 2 - 128) 16 $$ [Hsl]
      · rw [h2]; iexact Hsl
      ihave Hk : sinkAt os (y 18) acc r $$ [Hk]
      · rw [h18]; iexact Hk
      ihave Hc1 : bytesQ (y 20) (DFrac.own 1) rwPerm (List.replicate kk c) $$ [Hc1]
      · rw [h20]; iexact Hc1
      iapply P $$ Hc Hsl Hos Hk Hc1
      iintro %os' %x' %⟨hcl, hs'⟩ Hsl Hos Hk Hc1
      rw [h2, h18, h20]
      clear P
      ihave Hch : bytesAt s rwPerm (List.replicate 32 c) $$ [Hc1 Hc2]
      · rw [e]; iapply (bytesAt_rep_add s c kk (32 - kk)).2; isplitl [Hc1]; · iexact Hc1
        iexact Hc2
      have hz : Clobbers y x' (1 :: 19 :: 8 :: callerSaved) :=
        Clobbers.trans (by unfold callerSaved; clobbers) (hcl.mono fun j h => by
          simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega)
      have e0 : x' 0 = 0 := (hz 0 (by decide)).trans hy0
      have e2 : x' 2 = s := (hcl 2 (by decide)).trans (by sl_simp; exact h2)
      have e18 : x' 18 = o := (hcl 18 (by decide)).trans (by sl_simp; exact h18)
      have e20 : x' 20 = s := (hcl 20 (by decide)).trans (by sl_simp; exact h20)
      have eT : x' 9 = 32 := (hcl 9 (by decide)).trans (by sl_simp; exact hT)
      have eC : x' 19 = BitVec.ofNat 64 (m - kk) := (hcl 19 (by decide)).trans (by
        sl_simp; simp only [hk9]; (try simp only [hC]); apply BitVec.eq_of_toNat_eq; simp <;> omega)
      sl_step Hc
      sl_cases hne
      · iapply IH $$ %(m - kk) %x' %(acc ++ List.replicate kk c) %(r - kk) %os' [] Hch Hsl Hos Hk [K]
        · ipureintro
          refine ⟨e0, e2, e18, e20, eT, eC, ?_, by omega, by omega⟩
          rcases Nat.eq_zero_or_pos (m - kk) with h | h
          · exfalso; apply hne; rw [eC, h]; rfl
          · exact h
        iintro %y' %os'' %⟨hc2, hs2, hC'⟩ Hch Hsl Hos Hk
        iapply K $$ %y' %os'' [] Hch Hsl Hos [Hk]
        · ipureintro; exact ⟨Clobbers.trans hz hc2, hs'.trans hs2, hC'⟩
        rw [List.append_assoc, List.replicate_append_replicate, Nat.sub_sub, Nat.add_sub_cancel' (by omega)]
        iexact Hk
      · have hm : m - kk = 0 := by
          have := congrArg BitVec.toNat (Decidable.not_not.1 hne); rw [eC] at this; simp at this; omega
        iapply K $$ %x' %os' [] Hch Hsl Hos [Hk]
        · ipureintro; exact ⟨hz, hs', by rw [eC, hm]; rfl⟩
        rw [show kk = m by omega]
        iexact Hk
  · have hm32 : 32 < m := by
      rw [hT, hC] at hb; simp [BitVec.lt_def] at hb; omega
    obtain ⟨kk, hkk⟩ : ∃ kk, kk = 32 := ⟨32, rfl⟩
    have hk9 : (32#64 : BitVec 64) = BitVec.ofNat 64 kk := by rw [hkk]
    have hkm : kk ≤ m ∧ kk ≤ 32 ∧ 0 < kk := by omega
    sl_step Hc
    · skip
      sl_step Hc; sl_step Hc; sl_step Hc
      sl_regs z hz
      have P := out_spec (x := z) (f := f) (os := os) (acc := acc) (dq := .own 1) (p := rwPerm)
        (bs := List.replicate kk c) (r := r) (Φ := Φ)
        (by subst hz; sl_simp <;> exact hy0) (by subst hz; sl_simp; rw [h2]; exact hs)
        (by subst hz; sl_simp; simp [hk9] <;> omega) rfl (by simp; omega)
      subst hz
      simp (disch := decide) only [outK, updX_same, updX_ne, BitVec.reduceAnd, List.length_replicate] at P
      have e : List.replicate 32 c = List.replicate (kk + (32 - kk)) c := by congr 1; omega
      ihave Hch : bytesAt s rwPerm (List.replicate (kk + (32 - kk)) c) $$ [Hch]
      · rw [← e]; iexact Hch
      ihave ⟨Hc1, Hc2⟩ := (bytesAt_rep_add s c kk (32 - kk)).1 $$ Hch
      ihave Hsl : slots (y 2 - 128) 16 $$ [Hsl]
      · rw [h2]; iexact Hsl
      ihave Hk : sinkAt os (y 18) acc r $$ [Hk]
      · rw [h18]; iexact Hk
      ihave Hc1 : bytesQ (y 20) (DFrac.own 1) rwPerm (List.replicate kk c) $$ [Hc1]
      · rw [h20]; iexact Hc1
      iapply P $$ Hc Hsl Hos Hk Hc1
      iintro %os' %x' %⟨hcl, hs'⟩ Hsl Hos Hk Hc1
      rw [h2, h18, h20]
      clear P
      ihave Hch : bytesAt s rwPerm (List.replicate 32 c) $$ [Hc1 Hc2]
      · rw [e]; iapply (bytesAt_rep_add s c kk (32 - kk)).2; isplitl [Hc1]; · iexact Hc1
        iexact Hc2
      have hz : Clobbers y x' (1 :: 19 :: 8 :: callerSaved) :=
        Clobbers.trans (by unfold callerSaved; clobbers) (hcl.mono fun j h => by
          simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega)
      have e0 : x' 0 = 0 := (hz 0 (by decide)).trans hy0
      have e2 : x' 2 = s := (hcl 2 (by decide)).trans (by sl_simp; exact h2)
      have e18 : x' 18 = o := (hcl 18 (by decide)).trans (by sl_simp; exact h18)
      have e20 : x' 20 = s := (hcl 20 (by decide)).trans (by sl_simp; exact h20)
      have eT : x' 9 = 32 := (hcl 9 (by decide)).trans (by sl_simp; exact hT)
      have eC : x' 19 = BitVec.ofNat 64 (m - kk) := (hcl 19 (by decide)).trans (by
        sl_simp; simp only [hk9]; (try simp only [hC]); apply BitVec.eq_of_toNat_eq; simp <;> omega)
      sl_step Hc
      sl_cases hne
      · iapply IH $$ %(m - kk) %x' %(acc ++ List.replicate kk c) %(r - kk) %os' [] Hch Hsl Hos Hk [K]
        · ipureintro
          refine ⟨e0, e2, e18, e20, eT, eC, ?_, by omega, by omega⟩
          rcases Nat.eq_zero_or_pos (m - kk) with h | h
          · exfalso; apply hne; rw [eC, h]; rfl
          · exact h
        iintro %y' %os'' %⟨hc2, hs2, hC'⟩ Hch Hsl Hos Hk
        iapply K $$ %y' %os'' [] Hch Hsl Hos [Hk]
        · ipureintro; exact ⟨Clobbers.trans hz hc2, hs'.trans hs2, hC'⟩
        rw [List.append_assoc, List.replicate_append_replicate, Nat.sub_sub, Nat.add_sub_cancel' (by omega)]
        iexact Hk
      · have hm : m - kk = 0 := by
          have := congrArg BitVec.toNat (Decidable.not_not.1 hne); rw [eC] at this; simp at this; omega
        iapply K $$ %x' %os' [] Hch Hsl Hos [Hk]
        · ipureintro; exact ⟨hz, hs', by rw [eC, hm]; rfl⟩
        rw [show kk = m by omega]
        iexact Hk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `field`'s pad loop (`4000b4fc`): `out(o, chunk, k)` for `k = min n 32` until `n = 0`. -/
theorem pad_b4fc (hs : s.toNat % 16 = 0) :
    ⊢ textCode -∗ ∀ m y acc r os, ⌜y 0 = 0 ∧ y 2 = s ∧ y 18 = o ∧ y 20 = s ∧ y 25 = 32 ∧
        y 9 = BitVec.ofNat 64 m ∧ 0 < m ∧ m < 2 ^ 64 ∧ m ≤ r⌝ -∗
      bytesAt s rwPerm (List.replicate 32 c) -∗ slots (s - 128) 16 -∗ osIs os -∗ sinkAt os o acc r -∗
      padK f Φ s o c &field+0x264#64 9 y os acc r m 21 -∗ WP (AExpr.run ⟨&field+0x240#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro %m %y %acc %r %os %⟨hy0, h2, h18, h20, hT, hC, hm0, hm64, hmr⟩ Hch Hsl Hos Hk K
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_step Hc
  sl_cases hb
  · have hm32 : m ≤ 32 := by
      rw [hT, hC] at hb; simp [BitVec.lt_def] at hb; omega
    obtain ⟨kk, hkk⟩ : ∃ kk, kk = m := ⟨m, rfl⟩
    have hk9 : y 9 = BitVec.ofNat 64 kk := by rw [hkk]; exact hC
    have hkm : kk ≤ m ∧ kk ≤ 32 ∧ 0 < kk := by omega
    · skip
      sl_step Hc; sl_step Hc; sl_step Hc
      sl_regs z hz
      have P := out_spec (x := z) (f := f) (os := os) (acc := acc) (dq := .own 1) (p := rwPerm)
        (bs := List.replicate kk c) (r := r) (Φ := Φ)
        (by subst hz; sl_simp <;> exact hy0) (by subst hz; sl_simp; rw [h2]; exact hs)
        (by subst hz; sl_simp; simp [hk9] <;> omega) rfl (by simp; omega)
      subst hz
      simp (disch := decide) only [outK, updX_same, updX_ne, BitVec.reduceAnd, List.length_replicate] at P
      have e : List.replicate 32 c = List.replicate (kk + (32 - kk)) c := by congr 1; omega
      ihave Hch : bytesAt s rwPerm (List.replicate (kk + (32 - kk)) c) $$ [Hch]
      · rw [← e]; iexact Hch
      ihave ⟨Hc1, Hc2⟩ := (bytesAt_rep_add s c kk (32 - kk)).1 $$ Hch
      ihave Hsl : slots (y 2 - 128) 16 $$ [Hsl]
      · rw [h2]; iexact Hsl
      ihave Hk : sinkAt os (y 18) acc r $$ [Hk]
      · rw [h18]; iexact Hk
      ihave Hc1 : bytesQ (y 20) (DFrac.own 1) rwPerm (List.replicate kk c) $$ [Hc1]
      · rw [h20]; iexact Hc1
      iapply P $$ Hc Hsl Hos Hk Hc1
      iintro %os' %x' %⟨hcl, hs'⟩ Hsl Hos Hk Hc1
      rw [h2, h18, h20]
      clear P
      ihave Hch : bytesAt s rwPerm (List.replicate 32 c) $$ [Hc1 Hc2]
      · rw [e]; iapply (bytesAt_rep_add s c kk (32 - kk)).2; isplitl [Hc1]; · iexact Hc1
        iexact Hc2
      have hz : Clobbers y x' (1 :: 9 :: 21 :: callerSaved) :=
        Clobbers.trans (by unfold callerSaved; clobbers) (hcl.mono fun j h => by
          simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega)
      have e0 : x' 0 = 0 := (hz 0 (by decide)).trans hy0
      have e2 : x' 2 = s := (hcl 2 (by decide)).trans (by sl_simp; exact h2)
      have e18 : x' 18 = o := (hcl 18 (by decide)).trans (by sl_simp; exact h18)
      have e20 : x' 20 = s := (hcl 20 (by decide)).trans (by sl_simp; exact h20)
      have eT : x' 25 = 32 := (hcl 25 (by decide)).trans (by sl_simp; exact hT)
      have eC : x' 9 = BitVec.ofNat 64 (m - kk) := (hcl 9 (by decide)).trans (by
        sl_simp; simp only [hk9]; (try simp only [hC]); apply BitVec.eq_of_toNat_eq; simp <;> omega)
      sl_step Hc
      sl_cases hne
      · iapply IH $$ %(m - kk) %x' %(acc ++ List.replicate kk c) %(r - kk) %os' [] Hch Hsl Hos Hk [K]
        · ipureintro
          refine ⟨e0, e2, e18, e20, eT, eC, ?_, by omega, by omega⟩
          rcases Nat.eq_zero_or_pos (m - kk) with h | h
          · exfalso; apply hne; rw [eC, h]; rfl
          · exact h
        iintro %y' %os'' %⟨hc2, hs2, hC'⟩ Hch Hsl Hos Hk
        iapply K $$ %y' %os'' [] Hch Hsl Hos [Hk]
        · ipureintro; exact ⟨Clobbers.trans hz hc2, hs'.trans hs2, hC'⟩
        rw [List.append_assoc, List.replicate_append_replicate, Nat.sub_sub, Nat.add_sub_cancel' (by omega)]
        iexact Hk
      · have hm : m - kk = 0 := by
          have := congrArg BitVec.toNat (Decidable.not_not.1 hne); rw [eC] at this; simp at this; omega
        iapply K $$ %x' %os' [] Hch Hsl Hos [Hk]
        · ipureintro; exact ⟨hz, hs', by rw [eC, hm]; rfl⟩
        rw [show kk = m by omega]
        iexact Hk
  · have hm32 : 32 < m := by
      rw [hT, hC] at hb; simp [BitVec.lt_def] at hb; omega
    obtain ⟨kk, hkk⟩ : ∃ kk, kk = 32 := ⟨32, rfl⟩
    have hk9 : (32#64 : BitVec 64) = BitVec.ofNat 64 kk := by rw [hkk]
    have hkm : kk ≤ m ∧ kk ≤ 32 ∧ 0 < kk := by omega
    sl_step Hc
    · skip
      sl_step Hc; sl_step Hc; sl_step Hc
      sl_regs z hz
      have P := out_spec (x := z) (f := f) (os := os) (acc := acc) (dq := .own 1) (p := rwPerm)
        (bs := List.replicate kk c) (r := r) (Φ := Φ)
        (by subst hz; sl_simp <;> exact hy0) (by subst hz; sl_simp; rw [h2]; exact hs)
        (by subst hz; sl_simp; simp [hk9] <;> omega) rfl (by simp; omega)
      subst hz
      simp (disch := decide) only [outK, updX_same, updX_ne, BitVec.reduceAnd, List.length_replicate] at P
      have e : List.replicate 32 c = List.replicate (kk + (32 - kk)) c := by congr 1; omega
      ihave Hch : bytesAt s rwPerm (List.replicate (kk + (32 - kk)) c) $$ [Hch]
      · rw [← e]; iexact Hch
      ihave ⟨Hc1, Hc2⟩ := (bytesAt_rep_add s c kk (32 - kk)).1 $$ Hch
      ihave Hsl : slots (y 2 - 128) 16 $$ [Hsl]
      · rw [h2]; iexact Hsl
      ihave Hk : sinkAt os (y 18) acc r $$ [Hk]
      · rw [h18]; iexact Hk
      ihave Hc1 : bytesQ (y 20) (DFrac.own 1) rwPerm (List.replicate kk c) $$ [Hc1]
      · rw [h20]; iexact Hc1
      iapply P $$ Hc Hsl Hos Hk Hc1
      iintro %os' %x' %⟨hcl, hs'⟩ Hsl Hos Hk Hc1
      rw [h2, h18, h20]
      clear P
      ihave Hch : bytesAt s rwPerm (List.replicate 32 c) $$ [Hc1 Hc2]
      · rw [e]; iapply (bytesAt_rep_add s c kk (32 - kk)).2; isplitl [Hc1]; · iexact Hc1
        iexact Hc2
      have hz : Clobbers y x' (1 :: 9 :: 21 :: callerSaved) :=
        Clobbers.trans (by unfold callerSaved; clobbers) (hcl.mono fun j h => by
          simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega)
      have e0 : x' 0 = 0 := (hz 0 (by decide)).trans hy0
      have e2 : x' 2 = s := (hcl 2 (by decide)).trans (by sl_simp; exact h2)
      have e18 : x' 18 = o := (hcl 18 (by decide)).trans (by sl_simp; exact h18)
      have e20 : x' 20 = s := (hcl 20 (by decide)).trans (by sl_simp; exact h20)
      have eT : x' 25 = 32 := (hcl 25 (by decide)).trans (by sl_simp; exact hT)
      have eC : x' 9 = BitVec.ofNat 64 (m - kk) := (hcl 9 (by decide)).trans (by
        sl_simp; simp only [hk9]; (try simp only [hC]); apply BitVec.eq_of_toNat_eq; simp <;> omega)
      sl_step Hc
      sl_cases hne
      · iapply IH $$ %(m - kk) %x' %(acc ++ List.replicate kk c) %(r - kk) %os' [] Hch Hsl Hos Hk [K]
        · ipureintro
          refine ⟨e0, e2, e18, e20, eT, eC, ?_, by omega, by omega⟩
          rcases Nat.eq_zero_or_pos (m - kk) with h | h
          · exfalso; apply hne; rw [eC, h]; rfl
          · exact h
        iintro %y' %os'' %⟨hc2, hs2, hC'⟩ Hch Hsl Hos Hk
        iapply K $$ %y' %os'' [] Hch Hsl Hos [Hk]
        · ipureintro; exact ⟨Clobbers.trans hz hc2, hs'.trans hs2, hC'⟩
        rw [List.append_assoc, List.replicate_append_replicate, Nat.sub_sub, Nat.add_sub_cancel' (by omega)]
        iexact Hk
      · have hm : m - kk = 0 := by
          have := congrArg BitVec.toNat (Decidable.not_not.1 hne); rw [eC] at this; simp at this; omega
        iapply K $$ %x' %os' [] Hch Hsl Hos [Hk]
        · ipureintro; exact ⟨hz, hs', by rw [eC, hm]; rfl⟩
        rw [show kk = m by omega]
        iexact Hk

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

omit G in
theorem padIf_pos {p : Prop} [Decidable p] {k : Nat} {c : Byte} (h : p) : padIf p k c = List.replicate k c := by
  simp [padIf, h]

omit G in
theorem padIf_neg {p : Prop} [Decidable p] {k : Nat} {c : Byte} (h : ¬p) : padIf p k c = [] := by
  simp [padIf, h]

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

/-- `field`'s saved registers `s10` … `ra` at `sp + 48` … `sp + 136`. -/
abbrev fdFrame : IP :=
  iprop(ptsN (x 2 - 144 + 48) (.own 1) rwPerm 8 (x 26) ∗ ptsN (x 2 - 144 + 56) (.own 1) rwPerm 8 (x 25) ∗
    ptsN (x 2 - 144 + 64) (.own 1) rwPerm 8 (x 24) ∗ ptsN (x 2 - 144 + 72) (.own 1) rwPerm 8 (x 23) ∗
    ptsN (x 2 - 144 + 80) (.own 1) rwPerm 8 (x 22) ∗ ptsN (x 2 - 144 + 88) (.own 1) rwPerm 8 (x 21) ∗
    ptsN (x 2 - 144 + 96) (.own 1) rwPerm 8 (x 20) ∗ ptsN (x 2 - 144 + 104) (.own 1) rwPerm 8 (x 19) ∗
    ptsN (x 2 - 144 + 112) (.own 1) rwPerm 8 (x 18) ∗ ptsN (x 2 - 144 + 120) (.own 1) rwPerm 8 (x 9) ∗
    ptsN (x 2 - 144 + 128) (.own 1) rwPerm 8 (x 8) ∗ ptsN (x 2 - 144 + 136) (.own 1) rwPerm 8 (x 1))

/-- The registers of `field`'s body. -/
def fdRegs (y : Nat → BitVec 64) : Prop :=
  Clobbers x y fdClob ∧ y 2 = x 2 - 144 ∧ y 18 = x 10 ∧ y 22 = x 11 ∧ y 23 = x 16 ∧ y 24 = x 15

variable {x f os acc r left zero width dqp pp pre zeros dqb pb body Φ}

theorem fdFrame_slots : fdFrame x ⊢ slots (x 2 - 144 + 48) 12 := by
  simp only [slots, BitVec.add_assoc, BitVec.reduceAdd]
  iintro ⟨H0, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩
  isplitl [H0]; · iexists _; iexact H0
  isplitl [H1]; · iexists _; iexact H1
  isplitl [H2]; · iexists _; iexact H2
  isplitl [H3]; · iexists _; iexact H3
  isplitl [H4]; · iexists _; iexact H4
  isplitl [H5]; · iexists _; iexact H5
  isplitl [H6]; · iexists _; iexact H6
  isplitl [H7]; · iexists _; iexact H7
  isplitl [H8]; · iexists _; iexact H8
  isplitl [H9]; · iexists _; iexact H9
  isplitl [H10]; · iexists _; iexact H10
  isplitl [H11]; · iexists _; iexact H11
  iempintro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `4000b3b4`: restore and return. -/
theorem fd_exit (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) :
    ⊢ textCode -∗ ∀ y os', ⌜fdRegs x y ∧ SameFds os os'⌝ -∗ fdFrame x -∗ slots (x 2 - 144) 4 -∗
      slots (x 2 - 144 + 32) 2 -∗ slots (x 2 - 272) 16 -∗ osIs os' -∗
      sinkAt os' (x 10) (acc ++ fieldOut left zero width pre zeros body)
        (r - (fieldOut left zero width pre zeros body).length) -∗
      specAt (x 11) left zero width -∗ bytesQ (x 12) dqp pp pre -∗ bytesQ (x 15) dqb pb body -∗
      fieldK x f os acc r left zero width dqp pp pre zeros dqb pb body Φ -∗
      WP (AExpr.run ⟨&field+0xf8#64, y, f⟩) {{ Φ }} := by
  iintro #Hc %y %os' %⟨⟨hy, h2, -⟩, hs⟩ ⟨H0, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ HC HW HL Hos Hk HS HP HB K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc with H11
  sl_step Hc with H10
  sl_step Hc with H9
  sl_step Hc with H8
  sl_step Hc with H7
  sl_step Hc with H6
  sl_step Hc with H5
  sl_step Hc with H4
  sl_step Hc with H3
  sl_step Hc with H2
  sl_step Hc with H1
  sl_step Hc with H0
  sl_step Hc; sl_step Hc
  iapply K $$ %os' %_ [] [HL HC HW H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11] Hos Hk HS HP HB
  · ipureintro; refine ⟨?_, hs⟩
    fd_clob hy
  · iapply (slots_split (a := x 2 - 272) (b := x 2 - 144) 16 18 (by bv_omega)).2
    isplitl [HL]; · iexact HL
    iapply (slots_split (a := x 2 - 144) (b := x 2 - 144 + 48) 6 12 (by bv_omega)).2
    isplitl [HC HW]
    · iapply (slots_split (a := x 2 - 144) (b := x 2 - 144 + 32) 4 2 (by bv_omega)).2
      isplitl [HC]; · iexact HC
      iexact HW
    iapply fdFrame_slots
    isplitl [H0]; · iexact H0
    isplitl [H1]; · iexact H1
    isplitl [H2]; · iexact H2
    isplitl [H3]; · iexact H3
    isplitl [H4]; · iexact H4
    isplitl [H5]; · iexact H5
    isplitl [H6]; · iexact H6
    isplitl [H7]; · iexact H7
    isplitl [H8]; · iexact H8
    isplitl [H9]; · iexact H9
    isplitl [H10]; · iexact H10
    iexact H11

/-- What `field` emits before `body`. -/
abbrev fdHead (left zero : BitVec 32) (width : BitVec 64) (pre : List Byte) (zeros : Nat) (body : List Byte) :
    List Byte :=
  padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32 ++ pre ++
    padIf (left = 0 ∧ zero ≠ 0) (fieldFill width pre zeros body) 48 ++ List.replicate zeros 48

theorem slots_four (a : Addr) : slots a 4 ⊢ word8 a ∗ word8 (a + 8) ∗ word8 (a + 8 + 8) ∗ word8 (a + 8 + 8 + 8) := by
  simp only [slots]; iintro ⟨H0, H1, H2, H3, -⟩; iframe H0 H1 H2 H3

theorem slots_four_close (a : Addr) : word8 a ∗ word8 (a + 8) ∗ word8 (a + 8 + 8) ∗ word8 (a + 8 + 8 + 8) ⊢ slots a 4 := by
  simp only [slots]; iintro ⟨H0, H1, H2, H3⟩; iframe H0 H1 H2 H3

omit G in
theorem fieldOut_len (left zero : BitVec 32) (width : BitVec 64) (pre : List Byte) (zeros : Nat)
    (body : List Byte) : (fieldOut left zero width pre zeros body).length =
      (fdHead left zero width pre zeros body).length + body.length +
        (if left ≠ 0 then fieldFill width pre zeros body else 0) := by
  simp only [fieldOut, fdHead, padIf, List.length_append]
  by_cases h : left = 0#32 <;> simp [h]

omit G in
theorem fieldOut_eq (left zero : BitVec 32) (width : BitVec 64) (pre : List Byte) (zeros : Nat)
    (body : List Byte) : fieldOut left zero width pre zeros body =
      fdHead left zero width pre zeros body ++ body ++ padIf (left ≠ 0) (fieldFill width pre zeros body) 32 := by
  simp only [fieldOut, fdHead]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `4000b39c`: `out(o, body, nbody)`, then right-pad with spaces if `left`. -/
theorem fd_b39c (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0)
    (hpb : pb.r = true) (hb : x 16 = BitVec.ofNat 64 body.length)
    (hn : pre.length + zeros + body.length < 2 ^ 64) (hr : (fieldOut left zero width pre zeros body).length ≤ r) :
    ⊢ textCode -∗ ∀ y os', ⌜fdRegs x y ∧ y 19 = BitVec.ofNat 64 (fieldFill width pre zeros body) ∧
        SameFds os os'⌝ -∗ fdFrame x -∗ slots (x 2 - 144) 4 -∗
      slots (x 2 - 144 + 32) 2 -∗ slots (x 2 - 272) 16 -∗ osIs os' -∗
      sinkAt os' (x 10) (acc ++ fdHead left zero width pre zeros body)
        (r - (fdHead left zero width pre zeros body).length) -∗
      specAt (x 11) left zero width -∗ bytesQ (x 12) dqp pp pre -∗ bytesQ (x 15) dqb pb body -∗
      fieldK x f os acc r left zero width dqp pp pre zeros dqb pb body Φ -∗
      WP (AExpr.run ⟨&field+0xe0#64, y, f⟩) {{ Φ }} := by
  iintro #Hc %y %os1 %⟨⟨hy, h2, h18, h22, h23, h24⟩, h19, hs⟩ HF HC HW HL Hos Hk ⟨HSl, HSz, HSw⟩ HP HB K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs z hz
  have P := out_spec (x := z) (f := f) (os := os1) (acc := acc ++ fdHead left zero width pre zeros body)
    (dq := dqb) (p := pb) (bs := body) (r := r - (fdHead left zero width pre zeros body).length) (Φ := Φ)
    (by subst hz; sl_simp <;> exact hy0) (by subst hz; sl_simp; rw [h2]; bv_omega)
    (by subst hz; sl_simp; rw [h23, hb]; simp; omega) hpb (by rw [fieldOut_len] at hr; omega)
  subst hz
  simp (disch := decide) only [outK, updX_same, updX_ne, BitVec.reduceAnd] at P
  ihave HL : slots (y 2 - 128) 16 $$ [HL]
  · iapply slots_mv (a := x 2 - 272) (by rw [h2]; bv_omega); iexact HL
  ihave Hk : sinkAt os1 (y 18) (acc ++ fdHead left zero width pre zeros body)
      (r - (fdHead left zero width pre zeros body).length) $$ [Hk]
  · rw [h18]; iexact Hk
  ihave HB : bytesQ (y 24) dqb pb body $$ [HB]
  · rw [h24]; iexact HB
  iapply P $$ Hc HL Hos Hk HB
  iintro %os2 %x' %⟨hcl, hs2⟩ HL Hos Hk HB
  clear P
  rw [h18, h24]
  ihave HL : slots (x 2 - 272) 16 $$ [HL]
  · iapply slots_mv (a := y 2 - 128) (by rw [h2]; bv_omega); iexact HL
  have hy' : Clobbers x x' fdClob := Clobbers.trans hy (Clobbers.trans (by unfold fdClob callerSaved; clobbers)
    (hcl.mono fun j h => by
      simp only [fdClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega))
  have e0 : x' 0 = 0 := (hy' 0 (by decide)).trans hx0
  have e2 : x' 2 = x 2 - 144 := (hcl 2 (by decide)).trans (by sl_simp; exact h2)
  have e18 : x' 18 = x 10 := (hcl 18 (by decide)).trans (by sl_simp; exact h18)
  have e19 : x' 19 = _ := (hcl 19 (by decide)).trans (by sl_simp; exact h19)
  have e22 : x' 22 = x 11 := (hcl 22 (by decide)).trans (by sl_simp; exact h22)
  have e23 : x' 23 = x 16 := (hcl 23 (by decide)).trans (by sl_simp; exact h23)
  have e24 : x' 24 = x 15 := (hcl 24 (by decide)).trans (by sl_simp; exact h24)
  sl_step Hc with HSl
  sl_step Hc
  have hsx : (BitVec.signExtend 64 left = 0) ↔ left = 0 := by constructor <;> intro h <;> bv_decide
  have hro := fieldOut_eq left zero width pre zeros body
  sl_cases hl
  · have hl' : left ≠ 0 := fun h => hl (hsx.2 h)
    sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
    icases slots_four $$ HC with ⟨⟨%w0, H0⟩, ⟨%w1, H1⟩, ⟨%w2, H2⟩, ⟨%w3, H3⟩⟩
    sl_step Hc with H0; sl_step Hc with H1; sl_step Hc with H2; sl_step Hc with H3
    ihave HC := chunk_fill (x 2 - 144) (((269488128#64 <<< 4#6 + 257#64) <<< 16#6 + 257#64) <<< 13#6 + 32#64) 32 (by decide) $$ [H0 H1 H2 H3]
    · iframe H0 H1 H2 H3
    have hF : fieldFill width pre zeros body < 2 ^ 64 := by
      unfold fieldFill; have := width.isLt; omega
    have hFr : (fdHead left zero width pre zeros body).length + body.length + fieldFill width pre zeros body ≤ r := by
      rw [fieldOut_len, if_pos hl'] at hr; omega
    sl_step Hc
    sl_cases hF0
    · have hF0' : fieldFill width pre zeros body = 0 := by
        have := congrArg BitVec.toNat hF0; rw [e19] at this; simp at this; omega
      ihave HC := bytes_slots 4 _ _ (by simp) $$ HC
      iapply (fd_exit hx0 hsp) $$ Hc %_ %os2 [] HF HC HW HL Hos [Hk] [HSl HSz HSw] HP HB K
      · ipureintro; exact ⟨⟨Clobbers.trans hy' (by unfold fdClob callerSaved; clobbers), by sl_simp; exact e2,
          by sl_simp; exact e18, by sl_simp; exact e22, by sl_simp; exact e23, by sl_simp; exact e24⟩,
          hs.trans hs2⟩
      · have e : acc ++ fieldOut left zero width pre zeros body = acc ++ fdHead left zero width pre zeros body ++ body := by
          rw [hro, padIf, if_pos hl', hF0']; simp
        have e' : r - (fieldOut left zero width pre zeros body).length =
            r - (fdHead left zero width pre zeros body).length - body.length := by
          rw [fieldOut_len, if_pos hl', hF0']; omega
        rw [e, e']; iexact Hk
      · isplitl [HSl]; · iexact HSl
        isplitl [HSz]; · iexact HSz
        iexact HSw
    · sl_step Hc; sl_step Hc
      ihave HL : slots (x 2 - 144 - 128) 16 $$ [HL]
      · iapply slots_mv (a := x 2 - 272) (by bv_omega); iexact HL
      iapply (pad_b498 (o := x 10) (c := 32) (Φ := Φ) (f := f) (by bv_omega)) $$ Hc
        %(fieldFill width pre zeros body) %_ %(acc ++ fdHead left zero width pre zeros body ++ body)
        %(r - (fdHead left zero width pre zeros body).length - body.length) %os2 [] HC HL Hos Hk
      · ipureintro
        refine ⟨by sl_simp <;> exact e0, by sl_simp <;> exact e2, by sl_simp <;> exact e18,
          by sl_simp <;> exact e2, by sl_simp <;> rfl, by sl_simp <;> exact e19, ?_, hF, by omega⟩
        rcases Nat.eq_zero_or_pos (fieldFill width pre zeros body) with h | h
        · exfalso; apply hF0; rw [e19, h]; rfl
        · exact h
      iintro %y' %os3 %⟨hc3, hs3, -⟩ HC HL Hos Hk
      sl_step Hc
      ihave HL : slots (x 2 - 272) 16 $$ [HL]
      · iapply slots_mv (a := x 2 - 144 - 128) (by bv_omega); iexact HL
      ihave HC := bytes_slots 4 _ _ (by simp) $$ HC
      have hy3 : Clobbers x y' fdClob := Clobbers.trans hy' (Clobbers.trans (by unfold fdClob callerSaved; clobbers)
        (hc3.mono fun j h => by
          simp only [fdClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega))
      iapply (fd_exit hx0 hsp) $$ Hc %_ %os3 [] HF HC HW HL Hos [Hk] [HSl HSz HSw] HP HB K
      · ipureintro; exact ⟨⟨hy3, (hc3 2 (by decide)).trans (by sl_simp; exact e2),
          (hc3 18 (by decide)).trans (by sl_simp; exact e18), (hc3 22 (by decide)).trans (by sl_simp; exact e22),
          (hc3 23 (by decide)).trans (by sl_simp; exact e23), (hc3 24 (by decide)).trans (by sl_simp; exact e24)⟩,
          (hs.trans hs2).trans hs3⟩
      · have e : acc ++ fieldOut left zero width pre zeros body = acc ++ fdHead left zero width pre zeros body ++ body ++
            List.replicate (fieldFill width pre zeros body) 32 := by
          rw [hro, padIf, if_pos hl']; simp
        have e' : r - (fieldOut left zero width pre zeros body).length =
            r - (fdHead left zero width pre zeros body).length - body.length - fieldFill width pre zeros body := by
          rw [fieldOut_len, if_pos hl']; omega
        rw [e, e']; iexact Hk
      · isplitl [HSl]; · iexact HSl
        isplitl [HSz]; · iexact HSz
        iexact HSw
  · have hl' : left = 0 := hsx.1 (Decidable.not_not.1 hl)
    iapply (fd_exit hx0 hsp) $$ Hc %_ %os2 [] HF HC HW HL Hos [Hk] [HSl HSz HSw] HP HB K
    · ipureintro; exact ⟨⟨Clobbers.trans hy' (by unfold fdClob callerSaved; clobbers), by sl_simp; exact e2,
        by sl_simp; exact e18, by sl_simp; exact e22, by sl_simp; exact e23, by sl_simp; exact e24⟩,
        hs.trans hs2⟩
    · have e : acc ++ fieldOut left zero width pre zeros body = acc ++ fdHead left zero width pre zeros body ++ body := by
        rw [hro]; simp [padIf, hl']
      have e' : r - (fieldOut left zero width pre zeros body).length =
          r - (fdHead left zero width pre zeros body).length - body.length := by
        rw [hro]; simp [padIf, hl']; omega
      rw [e, e']; iexact Hk
    · isplitl [HSl]; · iexact HSl
      isplitl [HSz]; · iexact HSz
      iexact HSw

/-- What `field` emits before the zeros. -/
abbrev fdMid (left zero : BitVec 32) (width : BitVec 64) (pre : List Byte) (zeros : Nat) (body : List Byte) :
    List Byte :=
  padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32 ++ pre ++
    padIf (left = 0 ∧ zero ≠ 0) (fieldFill width pre zeros body) 48

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `4000b340`: `zeros` zeros, then `fd_b39c`. -/
theorem fd_b340 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0)
    (hpb : pb.r = true) (hb : x 16 = BitVec.ofNat 64 body.length)
    (hn : pre.length + zeros + body.length < 2 ^ 64) (hr : (fieldOut left zero width pre zeros body).length ≤ r) :
    ⊢ textCode -∗ ∀ y os', ⌜fdRegs x y ∧ y 19 = BitVec.ofNat 64 (fieldFill width pre zeros body) ∧
        y 8 = BitVec.ofNat 64 zeros ∧ SameFds os os'⌝ -∗ fdFrame x -∗ slots (x 2 - 144) 4 -∗
      slots (x 2 - 144 + 32) 2 -∗ slots (x 2 - 272) 16 -∗ osIs os' -∗
      sinkAt os' (x 10) (acc ++ fdMid left zero width pre zeros body)
        (r - (fdMid left zero width pre zeros body).length) -∗
      specAt (x 11) left zero width -∗ bytesQ (x 12) dqp pp pre -∗ bytesQ (x 15) dqb pb body -∗
      fieldK x f os acc r left zero width dqp pp pre zeros dqb pb body Φ -∗
      WP (AExpr.run ⟨&field+0x84#64, y, f⟩) {{ Φ }} := by
  iintro #Hc %y %os1 %⟨⟨hy, h2, h18, h22, h23, h24⟩, h19, h8, hs⟩ HF HC HW HL Hos Hk HS HP HB K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hro := fieldOut_len left zero width pre zeros body
  have hhd : (fdHead left zero width pre zeros body).length = (fdMid left zero width pre zeros body).length + zeros := by
    simp [fdHead, fdMid]; omega
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  icases slots_four $$ HC with ⟨⟨%w0, H0⟩, ⟨%w1, H1⟩, ⟨%w2, H2⟩, ⟨%w3, H3⟩⟩
  sl_step Hc with H0; sl_step Hc with H1; sl_step Hc with H2; sl_step Hc with H3
  ihave HC := chunk_fill (x 2 - 144) (((808464384#64 <<< 4#6 + 771#64) <<< 16#6 + 771#64) <<< 12#6 + 48#64) 48 (by decide) $$ [H0 H1 H2 H3]
  · iframe H0 H1 H2 H3
  have hZr : (fdMid left zero width pre zeros body).length + zeros ≤ r := by omega
  sl_step Hc
  sl_cases hZ0
  · have hZ0' : zeros = 0 := by
      have := congrArg BitVec.toNat hZ0; rw [h8] at this; simp at this; omega
    ihave HC := bytes_slots 4 _ _ (by simp) $$ HC
    iapply (fd_b39c hx0 hsp hsa hpb hb hn hr) $$ Hc %_ %os1 [] HF HC HW HL Hos [Hk] HS HP HB K
    · ipureintro; exact ⟨⟨Clobbers.trans hy (by unfold fdClob callerSaved; clobbers), by sl_simp; exact h2,
        by sl_simp; exact h18, by sl_simp; exact h22, by sl_simp; exact h23, by sl_simp; exact h24⟩,
        by sl_simp; exact h19, hs⟩
    · have e : acc ++ fdHead left zero width pre zeros body = acc ++ fdMid left zero width pre zeros body := by
        simp [fdHead, fdMid, hZ0']
      rw [e, hhd, hZ0', Nat.add_zero]; iexact Hk
  · sl_step Hc; sl_step Hc
    ihave HL : slots (x 2 - 144 - 128) 16 $$ [HL]
    · iapply slots_mv (a := x 2 - 272) (by bv_omega); iexact HL
    iapply (pad_b378 (o := x 10) (c := 48) (Φ := Φ) (f := f) (by bv_omega)) $$ Hc
      %zeros %_ %(acc ++ fdMid left zero width pre zeros body)
      %(r - (fdMid left zero width pre zeros body).length) %os1 [] HC HL Hos Hk
    · ipureintro
      refine ⟨by sl_simp <;> exact hy0, by sl_simp <;> exact h2, by sl_simp <;> exact h18,
        by sl_simp <;> exact h2, by sl_simp <;> rfl, by sl_simp <;> exact h8, ?_, by omega, by omega⟩
      rcases Nat.eq_zero_or_pos zeros with h | h
      · exfalso; apply hZ0; rw [h8, h]; rfl
      · exact h
    iintro %y' %os3 %⟨hc3, hs3, -⟩ HC HL Hos Hk
    ihave HL : slots (x 2 - 272) 16 $$ [HL]
    · iapply slots_mv (a := x 2 - 144 - 128) (by bv_omega); iexact HL
    ihave HC := bytes_slots 4 _ _ (by simp) $$ HC
    have hy3 : Clobbers x y' fdClob := Clobbers.trans hy (Clobbers.trans (by unfold fdClob callerSaved; clobbers)
      (hc3.mono fun j h => by
        simp only [fdClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega))
    iapply (fd_b39c hx0 hsp hsa hpb hb hn hr) $$ Hc %_ %os3 [] HF HC HW HL Hos [Hk] HS HP HB K
    · ipureintro; exact ⟨⟨hy3, (hc3 2 (by decide)).trans (by sl_simp; exact h2),
        (hc3 18 (by decide)).trans (by sl_simp; exact h18), (hc3 22 (by decide)).trans (by sl_simp; exact h22),
        (hc3 23 (by decide)).trans (by sl_simp; exact h23), (hc3 24 (by decide)).trans (by sl_simp; exact h24)⟩,
        (hc3 19 (by decide)).trans (by sl_simp; exact h19), hs.trans hs3⟩
    · rw [hhd, ← Nat.sub_sub, show acc ++ fdHead left zero width pre zeros body =
          acc ++ fdMid left zero width pre zeros body ++ List.replicate zeros 48 by simp [fdHead, fdMid]]
      iexact Hk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `4000b320`: `out(o, pre, npre)`, zero-pad if `!left && zero`, then `fd_b340`. -/
theorem fd_b320 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0)
    (hpp : pp.r = true) (hpb : pb.r = true) (hp : x 13 = BitVec.ofNat 64 pre.length)
    (hb : x 16 = BitVec.ofNat 64 body.length)
    (hn : pre.length + zeros + body.length < 2 ^ 64) (hr : (fieldOut left zero width pre zeros body).length ≤ r) :
    ⊢ textCode -∗ ∀ y os', ⌜fdRegs x y ∧ y 19 = BitVec.ofNat 64 (fieldFill width pre zeros body) ∧
        y 8 = BitVec.ofNat 64 zeros ∧ y 25 = x 13 ∧ y 26 = x 12 ∧ SameFds os os'⌝ -∗ fdFrame x -∗
      slots (x 2 - 144) 4 -∗ slots (x 2 - 144 + 32) 2 -∗ slots (x 2 - 272) 16 -∗ osIs os' -∗
      sinkAt os' (x 10) (acc ++ padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32)
        (r - (padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32).length) -∗
      specAt (x 11) left zero width -∗ bytesQ (x 12) dqp pp pre -∗ bytesQ (x 15) dqb pb body -∗
      fieldK x f os acc r left zero width dqp pp pre zeros dqb pb body Φ -∗
      WP (AExpr.run ⟨&field+0x64#64, y, f⟩) {{ Φ }} := by
  iintro #Hc %y %os1 %⟨⟨hy, h2, h18, h22, h23, h24⟩, h19, h8, h25, h26, hs⟩ HF HC HW HL Hos Hk
    ⟨HSl, HSz, HSw⟩ HP HB K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hro := fieldOut_len left zero width pre zeros body
  have hmd : (fdMid left zero width pre zeros body).length =
      (padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32).length + pre.length +
      (padIf (left = 0 ∧ zero ≠ 0) (fieldFill width pre zeros body) 48).length := by
    simp [fdMid]; omega
  have hhd : (fdHead left zero width pre zeros body).length = (fdMid left zero width pre zeros body).length + zeros := by
    simp [fdHead, fdMid]; omega
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs z hz
  have P := out_spec (x := z) (f := f) (os := os1)
    (acc := acc ++ padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32)
    (dq := dqp) (p := pp) (bs := pre)
    (r := r - (padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32).length) (Φ := Φ)
    (by subst hz; sl_simp <;> exact hy0) (by subst hz; sl_simp; rw [h2]; bv_omega)
    (by subst hz; sl_simp; rw [h25, hp]; simp; omega) hpp (by omega)
  subst hz
  simp (disch := decide) only [outK, updX_same, updX_ne, BitVec.reduceAnd] at P
  ihave HL : slots (y 2 - 128) 16 $$ [HL]
  · iapply slots_mv (a := x 2 - 272) (by rw [h2]; bv_omega); iexact HL
  ihave Hk : sinkAt os1 (y 18) (acc ++ padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32)
      (r - (padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32).length) $$ [Hk]
  · rw [h18]; iexact Hk
  ihave HP : bytesQ (y 26) dqp pp pre $$ [HP]
  · rw [h26]; iexact HP
  iapply P $$ Hc HL Hos Hk HP
  iintro %os2 %x' %⟨hcl, hs2⟩ HL Hos Hk HP
  clear P
  rw [h18, h26]
  ihave HL : slots (x 2 - 272) 16 $$ [HL]
  · iapply slots_mv (a := y 2 - 128) (by rw [h2]; bv_omega); iexact HL
  have hy' : Clobbers x x' fdClob := Clobbers.trans hy (Clobbers.trans (by unfold fdClob callerSaved; clobbers)
    (hcl.mono fun j h => by
      simp only [fdClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega))
  have e0 : x' 0 = 0 := (hy' 0 (by decide)).trans hx0
  have e2 : x' 2 = x 2 - 144 := (hcl 2 (by decide)).trans (by sl_simp; exact h2)
  have e8 : x' 8 = _ := (hcl 8 (by decide)).trans (by sl_simp; exact h8)
  have e18 : x' 18 = x 10 := (hcl 18 (by decide)).trans (by sl_simp; exact h18)
  have e19 : x' 19 = _ := (hcl 19 (by decide)).trans (by sl_simp; exact h19)
  have e22 : x' 22 = x 11 := (hcl 22 (by decide)).trans (by sl_simp; exact h22)
  have e23 : x' 23 = x 16 := (hcl 23 (by decide)).trans (by sl_simp; exact h23)
  have e24 : x' 24 = x 15 := (hcl 24 (by decide)).trans (by sl_simp; exact h24)
  have hsx : ∀ v : BitVec 32, (BitVec.signExtend 64 v = 0) ↔ v = 0 := by
    intro v; constructor <;> intro h <;> bv_decide
  sl_step Hc with HSl
  sl_step Hc
  sl_cases hl
  · -- left ≠ 0
    have hl' : left ≠ 0 := fun h => hl ((hsx _).2 h)
    iapply (fd_b340 hx0 hsp hsa hpb hb hn hr) $$ Hc %_ %os2 [] HF HC HW HL Hos [Hk] [HSl HSz HSw] HP HB K
    · ipureintro; exact ⟨⟨Clobbers.trans hy' (by unfold fdClob callerSaved; clobbers), by sl_simp; exact e2,
        by sl_simp; exact e18, by sl_simp; exact e22, by sl_simp; exact e23, by sl_simp; exact e24⟩,
        by sl_simp; exact e19, by sl_simp; exact e8, hs.trans hs2⟩
    · have e : acc ++ fdMid left zero width pre zeros body =
          acc ++ padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32 ++ pre := by
        simp only [fdMid, padIf_neg (p := left = 0 ∧ zero ≠ 0) (fun h => hl' h.1), List.append_nil, List.append_assoc]
      rw [e, hmd, padIf_neg (p := left = 0 ∧ zero ≠ 0) (fun h => hl' h.1), List.length_nil, Nat.add_zero,
        ← Nat.sub_sub]
      iexact Hk
    · isplitl [HSl]; · iexact HSl
      isplitl [HSz]; · iexact HSz
      iexact HSw
  have hl' : left = 0 := (hsx _).1 (Decidable.not_not.1 hl)
  sl_step Hc with HSz
  sl_step Hc
  sl_cases hzr
  · -- zero ≠ 0: b4c0
    have hz' : zero ≠ 0 := fun h => hzr ((hsx _).2 h)
    sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
    icases slots_four $$ HC with ⟨⟨%w0, H0⟩, ⟨%w1, H1⟩, ⟨%w2, H2⟩, ⟨%w3, H3⟩⟩
    sl_step Hc with H0; sl_step Hc with H1; sl_step Hc with H2; sl_step Hc with H3
    ihave HC := chunk_fill (x 2 - 144) (((808464384#64 <<< 4#6 + 771#64) <<< 16#6 + 771#64) <<< 12#6 + 48#64) 48 (by decide) $$ [H0 H1 H2 H3]
    · iframe H0 H1 H2 H3
    have hF : fieldFill width pre zeros body < 2 ^ 64 := by
      unfold fieldFill; have := width.isLt; omega
    have hP2 : padIf (left = 0 ∧ zero ≠ 0) (fieldFill width pre zeros body) 48 =
        List.replicate (fieldFill width pre zeros body) 48 := padIf_pos ⟨hl', hz'⟩
    have hP1 : padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32 = [] := padIf_neg (fun h => hz' h.2)
    have hFr : pre.length + fieldFill width pre zeros body ≤ r - (padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32).length := by
      have := hmd; rw [hP1, hP2] at this; simp only [List.length_nil, List.length_replicate] at this
      rw [hP1, List.length_nil]; omega
    sl_step Hc
    sl_cases hF0
    · have hF0' : fieldFill width pre zeros body = 0 := by
        have := congrArg BitVec.toNat hF0; rw [e19] at this; simp at this; omega
      ihave HC := bytes_slots 4 _ _ (by simp) $$ HC
      iapply (fd_b340 hx0 hsp hsa hpb hb hn hr) $$ Hc %_ %os2 [] HF HC HW HL Hos [Hk] [HSl HSz HSw] HP HB K
      · ipureintro; exact ⟨⟨Clobbers.trans hy' (by unfold fdClob callerSaved; clobbers), by sl_simp; exact e2,
          by sl_simp; exact e18, by sl_simp; exact e22, by sl_simp; exact e23, by sl_simp; exact e24⟩,
          by sl_simp; exact e19, by sl_simp; exact e8, hs.trans hs2⟩
      · have e : acc ++ fdMid left zero width pre zeros body =
            acc ++ padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32 ++ pre := by
          simp only [fdMid]; rw [hP2, hF0']; simp
        rw [e, hmd, hP2, hF0', List.length_replicate, Nat.add_zero, ← Nat.sub_sub]
        iexact Hk
      · isplitl [HSl]; · iexact HSl
        isplitl [HSz]; · iexact HSz
        iexact HSw
    · sl_step Hc; sl_step Hc; sl_step Hc
      ihave HL : slots (x 2 - 144 - 128) 16 $$ [HL]
      · iapply slots_mv (a := x 2 - 272) (by bv_omega); iexact HL
      iapply (pad_b4fc (o := x 10) (c := 48) (Φ := Φ) (f := f) (by bv_omega)) $$ Hc
        %(fieldFill width pre zeros body) %_
        %(acc ++ padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32 ++ pre)
        %(r - (padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32).length - pre.length)
        %os2 [] HC HL Hos Hk
      · ipureintro
        refine ⟨by sl_simp <;> exact e0, by sl_simp <;> exact e2, by sl_simp <;> exact e18,
          by sl_simp <;> exact e2, by sl_simp <;> rfl, by sl_simp <;> exact e19, ?_, hF, by omega⟩
        rcases Nat.eq_zero_or_pos (fieldFill width pre zeros body) with h | h
        · exfalso; apply hF0; rw [e19, h]; rfl
        · exact h
      iintro %y' %os3 %⟨hc3, hs3, -⟩ HC HL Hos Hk
      sl_step Hc
      ihave HL : slots (x 2 - 272) 16 $$ [HL]
      · iapply slots_mv (a := x 2 - 144 - 128) (by bv_omega); iexact HL
      ihave HC := bytes_slots 4 _ _ (by simp) $$ HC
      have hy3 : Clobbers x y' fdClob := Clobbers.trans hy' (Clobbers.trans (by unfold fdClob callerSaved; clobbers)
        (hc3.mono fun j h => by
          simp only [fdClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega))
      iapply (fd_b340 hx0 hsp hsa hpb hb hn hr) $$ Hc %_ %os3 [] HF HC HW HL Hos [Hk] [HSl HSz HSw] HP HB K
      · ipureintro; exact ⟨⟨hy3, (hc3 2 (by decide)).trans (by sl_simp; exact e2),
          (hc3 18 (by decide)).trans (by sl_simp; exact e18), (hc3 22 (by decide)).trans (by sl_simp; exact e22),
          (hc3 23 (by decide)).trans (by sl_simp; exact e23), (hc3 24 (by decide)).trans (by sl_simp; exact e24)⟩,
          (hc3 19 (by decide)).trans (by sl_simp; exact e19), (hc3 8 (by decide)).trans (by sl_simp; exact e8),
          (hs.trans hs2).trans hs3⟩
      · have e : acc ++ fdMid left zero width pre zeros body =
            acc ++ padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32 ++ pre ++
              List.replicate (fieldFill width pre zeros body) 48 := by
          simp only [fdMid]; rw [hP2]; simp only [List.append_assoc]
        rw [e, hmd, hP2, List.length_replicate, ← Nat.sub_sub, ← Nat.sub_sub]
        iexact Hk
      · isplitl [HSl]; · iexact HSl
        isplitl [HSz]; · iexact HSz
        iexact HSw
  · -- zero = 0
    have hz' : zero = 0 := (hsx _).1 (Decidable.not_not.1 hzr)
    iapply (fd_b340 hx0 hsp hsa hpb hb hn hr) $$ Hc %_ %os2 [] HF HC HW HL Hos [Hk] [HSl HSz HSw] HP HB K
    · ipureintro; exact ⟨⟨Clobbers.trans hy' (by unfold fdClob callerSaved; clobbers), by sl_simp; exact e2,
        by sl_simp; exact e18, by sl_simp; exact e22, by sl_simp; exact e23, by sl_simp; exact e24⟩,
        by sl_simp; exact e19, by sl_simp; exact e8, hs.trans hs2⟩
    · have e : acc ++ fdMid left zero width pre zeros body =
          acc ++ padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32 ++ pre := by
        simp only [fdMid, padIf_neg (p := left = 0 ∧ zero ≠ 0) (fun h => h.2 hz'), List.append_nil, List.append_assoc]
      rw [e, hmd, padIf_neg (p := left = 0 ∧ zero ≠ 0) (fun h => h.2 hz'), List.length_nil, Nat.add_zero,
        ← Nat.sub_sub]
      iexact Hk
    · isplitl [HSl]; · iexact HSl
      isplitl [HSz]; · iexact HSz
      iexact HSw

theorem fd_open (a : Addr) : slots (a + 48) 12 ⊢ word8 (a + 48) ∗ word8 (a + 56) ∗ word8 (a + 64) ∗
    word8 (a + 72) ∗ word8 (a + 80) ∗ word8 (a + 88) ∗ word8 (a + 96) ∗ word8 (a + 104) ∗ word8 (a + 112) ∗
    word8 (a + 120) ∗ word8 (a + 128) ∗ word8 (a + 136) := by
  simp only [slots, BitVec.add_assoc, BitVec.reduceAdd]
  iintro ⟨H0, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, -⟩
  iframe H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11

theorem slots_two (a : Addr) : slots a 2 ⊣⊢ word8 a ∗ word8 (a + 8) := by
  simp only [slots]
  constructor
  · iintro ⟨H0, H1, -⟩; iframe H0 H1
  · iintro ⟨H0, H1⟩; iframe H0 H1

set_option maxHeartbeats 4000000 in
theorem field_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0)
    (hpp : pp.r = true) (hpb : pb.r = true) (hp : x 13 = BitVec.ofNat 64 pre.length)
    (hz : x 14 = BitVec.ofNat 64 zeros) (hb : x 16 = BitVec.ofNat 64 body.length)
    (hn : pre.length + zeros + body.length < 2 ^ 64) (hr : (fieldOut left zero width pre zeros body).length ≤ r) :
    ⊢ textCode -∗ slots (x 2 - 272) 34 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗
      specAt (x 11) left zero width -∗ bytesQ (x 12) dqp pp pre -∗ bytesQ (x 15) dqb pb body -∗
      fieldK x f os acc r left zero width dqp pp pre zeros dqb pb body Φ -∗
      WP (AExpr.run ⟨&field#64, x, f⟩) {{ Φ }} := by
  iintro #Hc HS Hos Hk ⟨HSl, HSz, HSw⟩ HP HB K
  icases (slots_split (b := x 2 - 144) 16 18 (by bv_omega)).1 $$ HS with ⟨HL, HS⟩
  icases (slots_split (b := x 2 - 144 + 32) 4 14 (by bv_omega)).1 $$ HS with ⟨HC, HS⟩
  icases (slots_split (b := x 2 - 144 + 48) 2 12 (by bv_omega)).1 $$ HS with ⟨HW, HS⟩
  icases fd_open (x 2 - 144) $$ HS with ⟨⟨%w0, H0⟩, ⟨%w1, H1⟩, ⟨%w2, H2⟩, ⟨%w3, H3⟩, ⟨%w4, H4⟩, ⟨%w5, H5⟩,
    ⟨%w6, H6⟩, ⟨%w7, H7⟩, ⟨%w8, H8⟩, ⟨%w9, H9⟩, ⟨%w10, H10⟩, ⟨%w11, H11⟩⟩
  have hlen : x 14 + x 16 + x 13 = BitVec.ofNat 64 (pre.length + zeros + body.length) := by
    rw [hz, hb, hp]; apply BitVec.eq_of_toNat_eq; simp; omega
  sl_step Hc
  sl_step Hc with H7
  sl_step Hc with HSw
  sl_step Hc with H10
  sl_step Hc; sl_step Hc
  sl_step Hc with H8
  sl_step Hc with H4
  sl_step Hc with H3
  sl_step Hc with H2
  sl_step Hc with H1
  sl_step Hc with H0
  sl_step Hc with H11
  sl_step Hc with H9
  sl_step Hc with H6
  sl_step Hc with H5
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_step Hc
  ihave HF : fdFrame x $$ [H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11]
  · isplitl [H0]; · iexact H0
    isplitl [H1]; · iexact H1
    isplitl [H2]; · iexact H2
    isplitl [H3]; · iexact H3
    isplitl [H4]; · iexact H4
    isplitl [H5]; · iexact H5
    isplitl [H6]; · iexact H6
    isplitl [H7]; · iexact H7
    isplitl [H8]; · iexact H8
    isplitl [H9]; · iexact H9
    isplitl [H10]; · iexact H10
    iexact H11
  have hFv : ∀ w : BitVec 64, x 14 + x 16 + x 13 < w →
      w - (x 14 + x 16 + x 13) = BitVec.ofNat 64 (fieldFill w pre zeros body) := by
    intro w hw; rw [hlen] at hw ⊢; unfold fieldFill
    apply BitVec.eq_of_toNat_eq; simp [BitVec.lt_def] at hw ⊢
    rw [Nat.mod_eq_of_lt hn] at hw ⊢; omega
  sl_cases hw
  · ihave HSj := (spec_join (x 11) left zero).1 $$ [HSl HSz]
    · isplitl [HSl]; · iexact HSl
      iexact HSz
    sl_step Hc with HSj
    sl_step Hc
    sl_step Hc
    sl_cases hj
    · icases (spec_join (x 11) left zero).2 $$ HSj with ⟨HSl, HSz⟩
      have hP1 : padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32 = [] :=
        padIf_neg (fun h => hj ((join_zero left zero).2 h))
      sl_regs y hy
      iapply (fd_b320 hx0 hsp hsa hpp hpb hp hb hn hr) $$ Hc %y %os [] HF HC HW HL Hos [Hk] [HSl HSz HSw] HP HB K
      · ipureintro; subst hy
        refine ⟨⟨by unfold fdClob callerSaved; clobbers, by sl_simp; bv_omega, by sl_simp, by sl_simp, by sl_simp, by sl_simp⟩,
          by sl_simp; exact hFv width hw, by sl_simp; exact hz, by sl_simp, by sl_simp, SameFds.refl os⟩
      · rw [hP1, List.append_nil, List.length_nil, Nat.sub_zero]; iexact Hk
      · isplitl [HSl]; · iexact HSl
        isplitl [HSz]; · iexact HSz
        iexact HSw
    · icases (spec_join (x 11) left zero).2 $$ HSj with ⟨HSl, HSz⟩
      have hlz := (join_zero left zero).1 (Decidable.not_not.1 hj)
      have hP1 : padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32 =
          List.replicate (fieldFill width pre zeros body) 32 := padIf_pos hlz
      have hF : fieldFill width pre zeros body < 2 ^ 64 := by
        unfold fieldFill; have := width.isLt; omega
      have hFp : 0 < fieldFill width pre zeros body := by
        rw [hlen] at hw; unfold fieldFill
        simp [BitVec.lt_def] at hw; rw [Nat.mod_eq_of_lt hn] at hw; omega
      have hFr : fieldFill width pre zeros body ≤ r := by
        have := fieldOut_len left zero width pre zeros body
        simp only [fdHead, List.length_append, hP1, List.length_replicate] at this; omega
      sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
      icases (slots_two _).1 $$ HW with ⟨HW0, ⟨%v, HW1⟩⟩
      sl_step Hc with HW1
      icases slots_four $$ HC with ⟨⟨%c0, H0⟩, ⟨%c1, H1⟩, ⟨%c2, H2⟩, ⟨%c3, H3⟩⟩
      sl_step Hc with H0; sl_step Hc with H1; sl_step Hc with H2; sl_step Hc with H3
      ihave HC := chunk_fill (x 2 - 144) (((269488128#64 <<< 4#6 + 257#64) <<< 16#6 + 257#64) <<< 13#6 + 32#64) 32
        (by decide) $$ [H0 H1 H2 H3]
      · iframe H0 H1 H2 H3
      sl_step Hc; sl_step Hc; sl_step Hc
      sl_regs yB hyB
      have eB : Clobbers x yB (27 :: fdClob) := by subst hyB; unfold fdClob callerSaved; clobbers
      have eB2 : yB 2 = x 2 - 144 := by subst hyB; sl_simp; bv_omega
      ihave HL : slots (x 2 - 144 - 128) 16 $$ [HL]
      · iapply slots_mv (a := x 2 - 272) (by bv_omega); iexact HL
      iapply (pad_b434 (o := x 10) (c := 32) (Φ := Φ) (f := f) (by bv_omega)) $$ Hc
        %(fieldFill width pre zeros body) %yB %acc %r %os [] HC HL Hos Hk
      · ipureintro; subst hyB
        refine ⟨by sl_simp <;> exact hx0, by sl_simp; bv_omega, by sl_simp, by sl_simp; bv_omega, by sl_simp; rfl,
          by sl_simp; exact hFv width hw, hFp, hF, hFr⟩
      iintro %y' %os3 %⟨hc3, hs3, -⟩ HC HL Hos Hk
      have e2 : y' 2 = x 2 - 144 := (hc3 2 (by decide)).trans eB2
      sl_step Hc with HW1
      sl_step Hc
      ihave HL : slots (x 2 - 272) 16 $$ [HL]
      · iapply slots_mv (a := x 2 - 144 - 128) (by bv_omega); iexact HL
      ihave HC := bytes_slots 4 _ _ (by simp) $$ HC
      ihave HW := (slots_two _).2 $$ [HW0 HW1]
      · isplitl [HW0]; · iexact HW0
        iexists _; iexact HW1
      sl_regs z hzz
      have hcz : Clobbers x z fdClob := by
        intro j hj; subst hzz
        by_cases h27 : j = 27
        · subst h27; sl_simp
        · rw [updX_ne _ _ _ _ h27]
          exact (hc3 j (by
            simp only [fdClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega)).trans
            (eB j (by simp only [List.mem_cons, not_or] at hj ⊢; exact ⟨h27, hj⟩))
      iapply (fd_b320 hx0 hsp hsa hpp hpb hp hb hn hr) $$ Hc %z %os3 [] HF HC HW HL Hos [Hk] [HSl HSz HSw] HP HB K
      · ipureintro
        have hzy : ∀ j, j ∉ 1 :: 9 :: 21 :: callerSaved → j ≠ 27 → z j = yB j := by
          intro j h1 h2; subst hzz; rw [updX_ne _ _ _ _ h2]; exact hc3 j h1
        refine ⟨⟨hcz, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, hs3⟩
        · exact (hzy 2 (by decide) (by decide)).trans eB2
        all_goals first
          | exact (hzy 18 (by decide) (by decide)).trans (by subst hyB; sl_simp)
          | exact (hzy 22 (by decide) (by decide)).trans (by subst hyB; sl_simp)
          | exact (hzy 23 (by decide) (by decide)).trans (by subst hyB; sl_simp)
          | exact (hzy 24 (by decide) (by decide)).trans (by subst hyB; sl_simp)
          | exact (hzy 19 (by decide) (by decide)).trans (by subst hyB; sl_simp; exact hFv width hw)
          | exact (hzy 8 (by decide) (by decide)).trans (by subst hyB; sl_simp; exact hz)
          | exact (hzy 25 (by decide) (by decide)).trans (by subst hyB; sl_simp)
          | exact (hzy 26 (by decide) (by decide)).trans (by subst hyB; sl_simp)
      · rw [hP1, List.length_replicate]; iexact Hk
      · isplitl [HSl]; · iexact HSl
        isplitl [HSz]; · iexact HSz
        iexact HSw
  · sl_step Hc
    have hF0 : fieldFill width pre zeros body = 0 := by
      rw [hlen] at hw; unfold fieldFill
      simp [BitVec.lt_def] at hw; rw [Nat.mod_eq_of_lt hn] at hw; omega
    have hP1 : padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32 = [] := by
      rw [hF0]; unfold padIf; split <;> rfl
    sl_regs y hy
    iapply (fd_b320 hx0 hsp hsa hpp hpb hp hb hn hr) $$ Hc %y %os [] HF HC HW HL Hos [Hk] [HSl HSz HSw] HP HB K
    · ipureintro; subst hy
      refine ⟨⟨by unfold fdClob callerSaved; clobbers, by sl_simp; bv_omega, by sl_simp, by sl_simp, by sl_simp, by sl_simp⟩,
        by sl_simp; rw [hF0]; rfl, by sl_simp; exact hz, by sl_simp, by sl_simp, SameFds.refl os⟩
    · rw [hP1, List.append_nil, List.length_nil, Nat.sub_zero]; iexact Hk
    · isplitl [HSl]; · iexact HSl
      isplitl [HSz]; · iexact HSz
      iexact HSw

end field

section fmtint
variable (f : Nat → BitVec 64) (Φ : Byte → IP) (sp : Addr)

/-- The registers `fmt_int`'s digit loop changes. -/
abbrev intL : List Nat := [6, 12, 14, 15, 16, 17, 28]

/-- `fmt_int`'s exit to `&fmt_int+0x64` with `n` digits at `sp + 32 - n`. -/
abbrev intLK (y0 : Nat → BitVec 64) : IP :=
  iprop(∀ y' ws n, ⌜Clobbers y0 y' intL ∧ y' 16 = BitVec.ofNat 64 n ∧ y' 15 = sp + 32 - BitVec.ofNat 64 n ∧
    n ≤ 24 ∧ ws.length = 24⌝ -∗ bytesAt (sp + 8) rwPerm ws -∗ WP (AExpr.run ⟨&fmt_int+0x64#64, y', f⟩) {{ Φ }})

variable {f Φ sp}

set_option maxHeartbeats 4000000 in
/-- The digit loop at `&fmt_int+0x30`. -/
theorem int_loop (T : Addr) (dq : DFrac) (pd : Perm) (ds : List Byte) (hpd : pd.r = true) (hds : ds.length = 16)
    (hsp : sp.toNat % 16 = 0) (y0 : Nat → BitVec 64) (hb1 : 0 < (y0 14).toNat) (hb2 : (y0 14).toNat ≤ 16) :
    ⊢ textCode -∗ □ bytesQ T dq pd ds -∗ ∀ i y ws, ⌜Clobbers y0 y intL ∧ y 0 = 0 ∧ y 2 = sp ∧ y 14 = y0 14 ∧ y 15 = sp + 8 ∧
        y 12 = sp + 8 + BitVec.ofNat 64 i ∧ i < 24 ∧ y 29 = T ∧ ws.length = 24⌝ -∗
      bytesAt (sp + 8) rwPerm ws -∗ intLK f Φ sp y0 -∗ WP (AExpr.run ⟨&fmt_int+0x30#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HT
  iloeb as IH
  iintro %i %y %ws %⟨hy, hy0, h2, h14, h15, h12, hi, h29, hws⟩ HB K
  have hk : (y 16 % y 14).toNat < 16 := by
    have := BitVec.umod_lt (y 16) (y := y 14) (by rw [h14]; bv_omega); rw [h14] at this ⊢; bv_omega
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  have ea : y 29 + y 16 % y 14 = T + BitVec.ofNat 64 (y 16 % y 14).toNat := by
    rw [h29, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [ea]
  ihave ⟨Hd, Hw⟩ := bytesQ_read ds (y 16 % y 14).toNat T (by omega) $$ HT
  sl_step Hc with Hd
  iclear Hw
  sl_step Hc
  rw [h12]
  ihave ⟨Hd, Hw⟩ := bytesQ_write ws i (sp + 8) (by omega) $$ HB
  sl_step Hc with Hd
  ihave HB := Hw $$ Hd
  sl_step Hc
  sl_cases hm
  · sl_step Hc
    sl_cases he
    · have hi0 : i = 0 := by
        rw [h15, h12] at he; have : (BitVec.ofNat 64 i).toNat = 0 := by bv_omega
        simp at this; omega
      subst hi0
      sl_step Hc; sl_step Hc
      iapply K $$ %_ %_ %24 [] HB
      ipureintro
      refine ⟨Clobbers.trans hy (by unfold intL; clobbers), by sl_simp, by sl_simp; rw [h15]; bv_omega, by omega, by simp [hws]⟩
    · have hi0 : i ≠ 0 := by
        intro e; subst e; apply he; rw [h15, h12]; simp
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      sl_step Hc
      iapply IH $$ %i' %_ %_ [] HB K
      ipureintro
      refine ⟨Clobbers.trans hy (by unfold intL; clobbers), by sl_simp <;> exact hy0, by sl_simp; exact h2,
        by sl_simp; exact h14, by sl_simp; exact h15, ?_, by omega, by sl_simp; exact h29, by simp [hws]⟩
      sl_simp; bv_omega
  · sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
    iapply K $$ %_ %_ %(24 - i) [] HB
    ipureintro
    refine ⟨Clobbers.trans hy (by unfold intL; clobbers), ?_, ?_, by omega, by simp [hws]⟩
    · sl_simp; rw [h15, h12]; bv_omega
    · sl_simp; rw [h15, h12]; bv_omega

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

/-- `fmt_int`'s frame: the unused slot, the digit buffer, a pad slot and `ra`. -/
abbrev intFr (a : Addr) (ws : List Byte) (ra : BitVec 64) : IP :=
  iprop(word8 a ∗ bytesAt (a + 8) rwPerm ws ∗ word8 (a + 32) ∗ ptsN (a + 40) (.own 1) rwPerm 8 ra)

theorem intFr_close (a : Addr) (ws : List Byte) (ra : BitVec 64) (h : ws.length = 24) :
    intFr a ws ra ⊢ slots a 6 := by
  iintro ⟨H0, HB, H4, H5⟩
  ihave HB := bytes_slots 3 _ _ (by simp [h]) $$ HB
  iapply (slots_split (b := a + 8) 1 5 (by bv_omega)).2
  isplitl [H0]
  · iapply slots_succ.2; isplitl [H0]; · iexact H0
    simp only [slots]; iempintro
  iapply (slots_split (b := a + 32) 3 2 (by bv_omega)).2
  isplitl [HB]; · iexact HB
  iapply (slots_two _).2
  isplitl [H4]; · iexact H4
  iexists _; rw [show a + 32 + 8 = a + 40 by bv_omega]; iexact H5

theorem intFr_open (a : Addr) : slots a 6 ⊢ ∃ ws ra, ⌜ws.length = 24⌝ ∗ intFr a ws ra := by
  iintro H
  ihave ⟨H0, H⟩ := (slots_split (b := a + 8) 1 5 (by bv_omega)).1 $$ H
  ihave ⟨HB, H⟩ := (slots_split (b := a + 32) 3 2 (by bv_omega)).1 $$ H
  ihave ⟨H4, ⟨%ra, H5⟩⟩ := (slots_two _).1 $$ H
  ihave ⟨H0, -⟩ := slots_succ.1 $$ H0
  ihave HB := slots_any 3 _ $$ HB
  unfold anyBytes
  icases HB with ⟨%ws, %hws, HB⟩
  iexists ws, ra
  isplitr; · ipureintro; exact hws
  isplitl [H0]; · iexact H0
  isplitl [HB]; · iexact HB
  isplitl [H4]; · iexact H4
  rw [show a + 40 = a + 32 + 8 by bv_omega]; iexact H5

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

set_option maxHeartbeats 4000000 in
/-- `fmt_int` at `&fmt_int+0x7c`: `field(o, sp, "-", neg, zeros, body, n)` and return. -/
theorem int_b5a0 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (hneg : x 13 = 0 ∨ x 13 = 1) (hr : intMax width prec ≤ r) :
    ⊢ textCode -∗ □ bytesQ &"-"#64 .discard pm [45] -∗ ∀ y ws n zeros zv,
      ⌜Clobbers x y (2 :: 29 :: intL) ∧ y 2 = x 2 - 48 ∧ y 14 = BitVec.ofNat 64 zeros ∧ y 16 = BitVec.ofNat 64 n ∧
        y 15 = x 2 - 48 + 32 - BitVec.ofNat 64 n ∧ n ≤ 24 ∧ ws.length = 24 ∧
        (x 13).toNat + zeros + n ≤ 26 + prec.toInt.toNat⌝ -∗
      intFr (x 2 - 48) ws (x 1) -∗ slots (x 2 - 320) 34 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗
      specAt (x 11) left zv width -∗ ptsN (x 11 + 16) (.own 1) rwPerm 4 prec -∗
      intK x f os acc r left width prec Φ -∗ WP (AExpr.run ⟨&fmt_int+0x7c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM %y %ws %n %zeros %zv %⟨hy, h2, h14, h16, h15, hn, hws, hb⟩ ⟨H0, HB, H4, H5⟩ HF Hos Hk HS Hp K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hnl : (x 13).toNat ≤ 1 := by rcases hneg with h | h <;> rw [h] <;> decide
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs z hz
  have e1 : z 1 = &fmt_int+0x88#64 := by subst hz; sl_simp
  have e2 : z 2 = x 2 - 48 := by subst hz; sl_simp; exact h2
  have e10 : z 10 = x 10 := by subst hz; sl_simp <;> exact hy 10 (by decide)
  have e11 : z 11 = x 11 := by subst hz; sl_simp <;> exact hy 11 (by decide)
  have e12 : z 12 = &"-"#64 := by subst hz; sl_simp
  have e13 : z 13 = x 13 := by subst hz; sl_simp <;> exact hy 13 (by decide)
  have hzc : Clobbers x z (1 :: 2 :: 12 :: 29 :: intL) := Clobbers.trans
    (hy.mono fun j h => by simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega)
    (by subst hz; unfold intL; clobbers)
  have hFL := fieldOut_len' left zv width (List.replicate (x 13).toNat 45) zeros (ws.drop (24 - n))
  have hpt := BitVec.toInt_lt (x := prec)
  have P := field_spec (x := z) (f := f) (os := os) (acc := acc) (r := r) (left := left) (zero := zv)
    (width := width) (dqp := .discard) (pp := pm) (pre := List.replicate (x 13).toNat 45) (zeros := zeros)
    (dqb := .own 1) (pb := rwPerm) (body := ws.drop (24 - n)) (Φ := Φ)
    (by subst hz; sl_simp <;> exact hy0) (by rw [e2]; bv_omega) (by rw [e11]; exact hsa) hpm rfl
    (by rw [e13]; rcases hneg with h | h <;> rw [h] <;> simp)
    (by subst hz; sl_simp; exact h14) (by subst hz; sl_simp; rw [h16]; simp [hws]; congr 1; omega)
    (by simp [hws]; omega)
    (by rw [hFL]; simp only [List.length_replicate, List.length_drop, hws, fieldFill]; unfold intMax at hr; omega)
  ihave HF : slots (z 2 - 272) 34 $$ [HF]
  · rw [e2, show x 2 - 48 - 272 = x 2 - 320 by bv_omega]; iexact HF
  ihave Hk : sinkAt os (z 10) acc r $$ [Hk]
  · rw [e10]; iexact Hk
  ihave HP : bytesQ (z 12) .discard pm (List.replicate (x 13).toNat 45) $$ []
  · rw [e12]; rcases hneg with h | h <;> rw [h]
    · rw [show List.replicate (BitVec.toNat (0 : BitVec 64)) (45 : Byte) = [] from rfl, bytesQ_nil]; iempintro
    · rw [show List.replicate (BitVec.toNat (1 : BitVec 64)) (45 : Byte) = [45] from rfl]; iexact HM
  ihave ⟨HB1, HB2⟩ := (bytesQ_split ws (24 - n) (x 2 - 48 + 8)).1 $$ HB
  ihave HB2 : bytesQ (z 15) (.own 1) rwPerm (ws.drop (24 - n)) $$ [HB2]
  · subst hz; sl_simp; rw [h15, show x 2 - 48 + 32 - BitVec.ofNat 64 n = x 2 - 48 + 8 + BitVec.ofNat 64 (min (24 - n) ws.length) by
      rw [hws]; apply BitVec.eq_of_toNat_eq; simp; bv_omega]
    iexact HB2
  ihave HS : specAt (z 11) left zv width $$ [HS]
  · rw [e11]; iexact HS
  iapply P $$ Hc HF Hos Hk HS HP HB2
  iintro %os' %x' %⟨hc, hs⟩ HF Hos Hk HS HP HB2
  clear P
  rw [e1, e10, e11]
  have f2 : x' 2 = x 2 - 48 := (hc 2 (by decide)).trans e2
  simp only [BitVec.reduceAnd]
  sl_step Hc with H5
  sl_step Hc; sl_step Hc
  ihave HB := (bytesQ_split ws (24 - n) (x 2 - 48 + 8)).2 $$ [HB1 HB2]
  · isplitl [HB1]; · iexact HB1
    rw [show x 2 - 48 + 8 + BitVec.ofNat 64 (min (24 - n) ws.length) = z 15 by
      subst hz; sl_simp; rw [h15, hws]; apply BitVec.eq_of_toNat_eq; simp; bv_omega]
    iexact HB2
  ihave HFr := intFr_close (x 2 - 48) ws (x 1) hws $$ [H0 HB H4 H5]
  · isplitl [H0]; · iexact H0
    isplitl [HB]; · iexact HB
    isplitl [H4]; · iexact H4
    iexact H5
  ihave HF : slots (x 2 - 320) 34 $$ [HF]
  · iapply slots_mv (a := z 2 - 272) (by rw [e2]; bv_omega); iexact HF
  ihave HS40 := (slots_split (a := x 2 - 320) (b := x 2 - 48) 34 6 (by bv_omega)).2 $$ [HF HFr]
  · isplitl [HF]; · iexact HF
    iexact HFr
  sl_regs w hw
  have hfin : Clobbers x w callerSaved := by
    intro j hj; subst hw
    by_cases h1 : j = 1
    · subst h1; sl_simp
    by_cases h2 : j = 2
    · subst h2; sl_simp; rw [f2]; bv_omega
    rw [updX_ne _ _ _ _ h2, updX_ne _ _ _ _ h1]
    exact (hc j hj).trans (hzc j (by
      simp only [intL, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega))
  iapply K $$ %os' %w %(fieldOut left zv width (List.replicate (x 13).toNat 45) zeros (ws.drop (24 - n))) %zv []
    HS40 Hos Hk HS Hp
  ipureintro
  refine ⟨hfin, hs, ?_⟩
  rw [hFL]; simp only [List.length_replicate, List.length_drop, hws, fieldFill]; unfold intMax; omega

set_option maxHeartbeats 4000000 in
/-- `fmt_int` at `&fmt_int+0x64`: `zeros` from the precision. -/
theorem int_b588 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (hneg : x 13 = 0 ∨ x 13 = 1) (hr : intMax width prec ≤ r) :
    ⊢ textCode -∗ □ bytesQ &"-"#64 .discard pm [45] -∗ ∀ y ws n,
      ⌜Clobbers x y (2 :: 29 :: intL) ∧ y 2 = x 2 - 48 ∧ y 16 = BitVec.ofNat 64 n ∧
        y 15 = x 2 - 48 + 32 - BitVec.ofNat 64 n ∧ n ≤ 24 ∧ ws.length = 24⌝ -∗
      intFr (x 2 - 48) ws (x 1) -∗ slots (x 2 - 320) 34 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗
      specAt (x 11) left zero width -∗ ptsN (x 11 + 16) (.own 1) rwPerm 4 prec -∗
      intK x f os acc r left width prec Φ -∗ WP (AExpr.run ⟨&fmt_int+0x64#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM %y %ws %n %⟨hy, h2, h16, h15, hn, hws⟩ HFr HF Hos Hk ⟨HSl, HSz, HSw⟩ Hp K
  have e11 : y 11 = x 11 := hy 11 (by decide)
  have hnl : (x 13).toNat ≤ 1 := by rcases hneg with h | h <;> rw [h] <;> decide
  sl_step Hc with Hp
  sl_step Hc; sl_step Hc
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hcz : ∀ z, Clobbers y z (2 :: 29 :: intL) → Clobbers x z (2 :: 29 :: intL) := fun z h => Clobbers.trans hy h
  sl_cases hpn
  · sl_regs z hz
    iapply (int_b5a0 hx0 hsp hsa pm hpm hneg hr) $$ Hc HM %z %ws %n %(if n = 0 then 1 else 0) %zero []
      HFr HF Hos Hk [HSl HSz HSw] Hp K
    · ipureintro
      refine ⟨hcz z (by subst hz; unfold intL; clobbers), by subst hz; sl_simp; exact h2, ?_,
        by subst hz; sl_simp; exact h16, by subst hz; sl_simp; exact h15, hn, hws, by split <;> omega⟩
      subst hz; sl_simp; rw [h16]
      by_cases h0 : n = 0
      · subst h0; simp
      · rw [if_neg h0, if_neg (by bv_omega)]; rfl
    · isplitl [HSl]; · iexact HSl
      isplitl [HSz]; · iexact HSz
      iexact HSw
  · rw [hy0] at hpn
    have hm : prec.msb = false := by revert hpn; bv_decide
    have hp1 : prec.toNat < 2 ^ 31 := by rw [BitVec.msb_eq_false_iff_two_mul_lt] at hm; omega
    have hsx : (BitVec.signExtend 64 prec).toNat = prec.toNat := by
      rw [BitVec.toNat_signExtend]; simp [hm, BitVec.toNat_setWidth]; omega
    have hpi : prec.toInt.toNat = prec.toNat := by rw [BitVec.toInt_eq_toNat_of_msb hm]; simp
    sl_step Hc; sl_step Hc
    sl_cases hlt
    · have hnp : n < prec.toNat := by
        rw [h16] at hlt; simp only [BitVec.lt_def, hsx] at hlt; simp at hlt; omega
      sl_step Hc; sl_step Hc
      sl_step Hc with HSz
      sl_regs z hz
      iapply (int_b5a0 hx0 hsp hsa pm hpm hneg hr) $$ Hc HM %z %ws %n %(prec.toNat - n) %0 []
        HFr HF Hos Hk [HSl HSz HSw] Hp K
      · ipureintro
        refine ⟨hcz z (by subst hz; unfold intL; clobbers), by subst hz; sl_simp; exact h2, ?_,
          by subst hz; sl_simp; exact h16, by subst hz; sl_simp; exact h15, hn, hws, by rw [hpi]; omega⟩
        subst hz; sl_simp; rw [h16]
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, hsx]; simp; omega
      · isplitl [HSl]; · iexact HSl
        isplitl [HSz]; · iexact HSz
        iexact HSw
    · sl_step Hc with HSz
      sl_regs z hz
      iapply (int_b5a0 hx0 hsp hsa pm hpm hneg hr) $$ Hc HM %z %ws %n %0 %0 []
        HFr HF Hos Hk [HSl HSz HSw] Hp K
      · ipureintro
        refine ⟨hcz z (by subst hz; unfold intL; clobbers), by subst hz; sl_simp; exact h2, by subst hz; sl_simp; rfl,
          by subst hz; sl_simp; exact h16, by subst hz; sl_simp; exact h15, hn, hws, by omega⟩
      · isplitl [HSl]; · iexact HSl
        isplitl [HSz]; · iexact HSz
        iexact HSw

set_option maxHeartbeats 4000000 in
/-- `fmt_int` at `&fmt_int+0x18`, with the digit table `T`. -/
theorem int_b53c (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (hneg : x 13 = 0 ∨ x 13 = 1) (hr : intMax width prec ≤ r)
    (hb1 : 0 < (x 14).toNat) (hb2 : (x 14).toNat ≤ 16)
    (T : Addr) (pd : Perm) (ds : List Byte) (hpd : pd.r = true) (hds : ds.length = 16) :
    ⊢ textCode -∗ □ bytesQ T .discard pd ds -∗ □ bytesQ &"-"#64 .discard pm [45] -∗ ∀ y ws,
      ⌜Clobbers x y [2, 16, 29] ∧ y 2 = x 2 - 48 ∧ y 16 = x 12 ∧ y 29 = T ∧ ws.length = 24⌝ -∗
      intFr (x 2 - 48) ws (x 1) -∗ slots (x 2 - 320) 34 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗
      specAt (x 11) left zero width -∗ ptsN (x 11 + 16) (.own 1) rwPerm 4 prec -∗
      intK x f os acc r left width prec Φ -∗ WP (AExpr.run ⟨&fmt_int+0x18#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HT #HM %y %ws %⟨hy, h2, h16, h29, hws⟩ ⟨H0, HB, H4, H5⟩ HF Hos Hk HS Hp K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hcl : ∀ z, Clobbers y z (2 :: 29 :: intL) → Clobbers x z (2 :: 29 :: intL) := fun z h =>
    Clobbers.trans (hy.mono fun j h => by
      simp only [intL, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega) h
  sl_step Hc
  sl_cases hv
  · sl_step Hc; sl_step Hc
    sl_regs z hz
    iapply (int_b588 hx0 hsp hsa pm hpm hneg hr) $$ Hc HM %z %ws %0 [] [H0 HB H4 H5] HF Hos Hk HS Hp K
    · ipureintro
      refine ⟨hcl z (by subst hz; unfold intL; clobbers), by subst hz; sl_simp; exact h2, by subst hz; sl_simp; exact hv,
        by subst hz; sl_simp; rw [h2]; bv_omega, by omega, hws⟩
    · isplitl [H0]; · iexact H0
      isplitl [HB]; · iexact HB
      isplitl [H4]; · iexact H4
      iexact H5
  · sl_step Hc; sl_step Hc; sl_step Hc
    sl_regs z hz
    iapply (int_loop (f := f) (Φ := Φ) (sp := x 2 - 48) T .discard pd ds hpd hds (by bv_omega) z
      (by subst hz; sl_simp; exact hy 14 (by decide) ▸ hb1) (by subst hz; sl_simp; exact hy 14 (by decide) ▸ hb2))
      $$ Hc HT %23 %z %ws [] HB
    · ipureintro
      refine ⟨fun _ _ => rfl, by subst hz; sl_simp <;> exact hy0, by subst hz; sl_simp; exact h2, rfl,
        by subst hz; sl_simp; rw [h2]; rfl, by subst hz; sl_simp; rw [h2]; bv_omega, by omega,
        by subst hz; sl_simp; exact h29, hws⟩
    iintro %y' %ws' %n %⟨hc, h16', h15', hn, hws'⟩ HB
    iapply (int_b588 hx0 hsp hsa pm hpm hneg hr) $$ Hc HM %y' %ws' %n [] [H0 HB H4 H5] HF Hos Hk HS Hp K
    · ipureintro
      have hzc : Clobbers x z (2 :: 29 :: intL) := hcl z (by subst hz; unfold intL; clobbers)
      refine ⟨Clobbers.trans hzc (hc.mono fun j h => by
          simp only [intL, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega),
        (hc 2 (by decide)).trans (by subst hz; sl_simp; exact h2), h16', ?_, hn, hws'⟩
      exact h15'
    · isplitl [H0]; · iexact H0
      isplitl [HB]; · iexact HB
      isplitl [H4]; · iexact H4
      iexact H5

set_option maxHeartbeats 4000000 in
/-- `fmt_int(o, spec, v, neg, base, upper)` (`&fmt_int`) emits at most `intMax width prec` bytes. -/
theorem fmt_int_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm pd : Perm)
    (hpm : pm.r = true) (hpd : pd.r = true) (du dl : List Byte) (hdu : du.length = 16) (hdl : dl.length = 16)
    (hneg : x 13 = 0 ∨ x 13 = 1) (hb1 : 0 < (x 14).toNat) (hb2 : (x 14).toNat ≤ 16)
    (hr : intMax width prec ≤ r) :
    ⊢ textCode -∗ □ bytesQ &"0123456789ABCDEF"#64 .discard pd du -∗ □ bytesQ &"0123456789abcdef"#64 .discard pd dl -∗
      □ bytesQ &"-"#64 .discard pm [45] -∗ slots (x 2 - 320) 40 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗
      specAt (x 11) left zero width -∗ ptsN (x 11 + 16) (.own 1) rwPerm 4 prec -∗
      intK x f os acc r left width prec Φ -∗ WP (AExpr.run ⟨&fmt_int#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #HU #HL #HM HS Hos Hk HSp Hp K
  icases (slots_split (b := x 2 - 48) 34 6 (by bv_omega)).1 $$ HS with ⟨HF, HS⟩
  icases intFr_open _ $$ HS with ⟨%ws, %ra, %hws, H0, HB, H4, H5⟩
  sl_step Hc
  sl_step Hc with H5
  sl_step Hc; sl_step Hc
  sl_cases hu
  · sl_step Hc; sl_step Hc; sl_step Hc
    sl_regs y hy
    iapply (int_b53c hx0 hsp hsa pm hpm hneg hr hb1 hb2 _ pd dl hpd hdl) $$ Hc HL HM %y %ws [] [H0 HB H4 H5]
      HF Hos Hk HSp Hp K
    · ipureintro
      exact ⟨by subst hy; clobbers, by subst hy; sl_simp; bv_omega, by subst hy; sl_simp, by subst hy; sl_simp, hws⟩
    · isplitl [H0]; · iexact H0
      isplitl [HB]; · iexact HB
      isplitl [H4]; · iexact H4
      iexact H5
  · sl_step Hc; sl_step Hc
    sl_regs y hy
    iapply (int_b53c hx0 hsp hsa pm hpm hneg hr hb1 hb2 _ pd du hpd hdu) $$ Hc HU HM %y %ws [] [H0 HB H4 H5]
      HF Hos Hk HSp Hp K
    · ipureintro
      exact ⟨by subst hy; clobbers, by subst hy; sl_simp; bv_omega, by subst hy; sl_simp, by subst hy; sl_simp, hws⟩
    · isplitl [H0]; · iexact H0
      isplitl [HB]; · iexact HB
      isplitl [H4]; · iexact H4
      iexact H5

end intk
end fmtint

end JuicySteak.Sep
