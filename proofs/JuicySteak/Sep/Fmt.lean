import JuicySteak.Sep.Bignum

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

/-- The buffer of a buffer-mode sink that has emitted `acc` and has room for `r` more bytes:
`buf[0, min (|acc| + r) (cap - 1))` may still be written and starts with the part of `acc`
that fits; nothing wraps around. -/
abbrev sinkBuf (o : Addr) (acc : List Byte) (r : Nat) : IP :=
  iprop(∃ (buf cap : BitVec 64) (ws : List Byte), ptsN (o + 8) (.own 1) rwPerm 8 buf ∗
    ptsN (o + 8 + 8) (.own 1) rwPerm 8 cap ∗
    ⌜acc.length + r + 1 < 2 ^ 64 ∧ ws.length = min (acc.length + r) (cap.toNat - 1) ∧
      ∀ j, j < acc.length → j < cap.toNat - 1 → ws.getD j 0 = acc.getD j 0⌝ ∗ bytesAt buf rwPerm ws)

/-- The stream of a `FILE`-mode sink: an output descriptor of `os`. -/
abbrev sinkFile (os : OS) (o fp : Addr) : IP :=
  iprop(word8 (o + 8) ∗ word8 (o + 8 + 8) ∗ ∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt fp fd u af pos)

/-- A `sink {FILE *f; char *buf; size_t cap; size_t len}` at `o` that has emitted `acc` and can
take `r` more bytes. -/
def sinkAt (os : OS) (o : Addr) (acc : List Byte) (r : Nat) : IP :=
  iprop(⌜o.toNat % 8 = 0 ∧ o.toNat + 32 < 2 ^ 64⌝ ∗ ∃ fp : BitVec 64,
    ptsN o (.own 1) rwPerm 8 fp ∗ ptsN (o + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 acc.length) ∗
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
theorem out_exit (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) {pc : Addr} (hpc : pc = 0x4000b244#64 ∨ pc = 0x4000b2a0#64)
    {y : Nat → BitVec 64} {os' : OS} {fp len : BitVec 64}
    (hy : Clobbers x y (1 :: 2 :: 8 :: 9 :: callerSaved)) (h2 : y 2 = x 2 - 32) (h8 : y 8 = x 10)
    (h9 : y 9 = x 12) (h13 : y 13 = len) (hs : SameFds os os') (hlen : bs.length = (x 12).toNat)
    (hl : len = BitVec.ofNat 64 acc.length) (ho : (x 10).toNat % 8 = 0 ∧ (x 10).toNat + 32 < 2 ^ 64) :
    ⊢ textCode -∗ outFrame x -∗ osIs os' -∗ ptsN (x 10) (.own 1) rwPerm 8 fp -∗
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
      outFrame x -∗ osIs os -∗ ptsN (x 10) (.own 1) rwPerm 8 0 -∗
      ptsN (x 10 + 8 + 8 + 8) (.own 1) rwPerm 8 len -∗ ptsN (x 10 + 8) (.own 1) rwPerm 8 buf -∗
      ptsN (x 10 + 8 + 8) (.own 1) rwPerm 8 cap -∗ bytesAt buf rwPerm ws -∗
      bytesQ (x 11) dq p bs -∗ outK x f os acc dq p bs r Φ -∗ WP (AExpr.run ⟨0x4000b270#64, y, f⟩) {{ Φ }} := by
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
      outK x f os acc dq p bs r Φ -∗ WP (AExpr.run ⟨0x4000b21c#64, x, f⟩) {{ Φ }} := by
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
end JuicySteak.Sep
