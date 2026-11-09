import JuicySteak.Prog.FmtDir
namespace JuicySteak.Image
open JuicySteak.Proc Mem

/-! # `__fmt`: the conversions

From `bf24` (the spec parsed) the dispatch on the length modifier and the conversion calls a
handler (`fmt_int`, `fmt_e`, `field`, `out`), which returns to the loop head `be2c`. -/

/-- What a handler's callee may write (with `sp = psp`, `spec = pspec`). -/
def CFoot (x : Nat → BitVec 64) (s : Sink) (a : Addr) : Prop :=
  InR (psp x - 1072#64) 1072 a ∨ s.foot a ∨ InR (pspec x + 4#64) 4 a ∨ InR eStatic 1300 a ∨
    InR (psp x) 8 a

/-- Registers a handler may change, other than `s2` and `s7`. -/
abbrev hClob : List Nat := callerSaved ++ [1, 8, 25]

section
variable {x : Nat → BitVec 64} {s : Sink} {μ : Mem} {os0 : OS} {fs acc : List Byte} {m : Nat}
  {y : Nat → BitVec 64} {ν : Mem} {os : OS} {i : Nat} {out : List Byte}

/-- After a directive: the loop state at `j`, `e` emitted. -/
theorem PLoop.post (C : PCtx x s μ fs) (L : PLoop x s μ os0 fs acc m y ν os i out) {j : Nat} (hj : j ≤ fs.length)
    {ap' : Addr} {mr' : Nat} {e : List Byte} (hV : FmtV s μ (x 2) (fs.drop j) ap' mr')
    (hm : out.length + e.length + mr' ≤ m) {x' : Nat → BitVec 64} {ν' : Mem} {os' : OS}
    (hcl : ∀ r, r ∉ hClob → r ≠ 18 → r ≠ 23 → x' r = y r) (h18 : x' 18 = ap')
    (h23 : x' 23 = x 11 + BitVec.ofNat 64 j)
    (hF : Frame ν ν' (CFoot x s)) (hK : KeepPerm ν ν') (ht : textSegment.loaded ν')
    (hso : SinkOk ν' os' s (acc ++ out ++ e)) (hfs : os'.fs = os.fs) (hfds : os'.fds = os.fds)
    (heo : EOb μ (fs.drop i) (y 18) → (101#8 : Byte) ∈ acc ++ out ++ e ∨ EOb μ (fs.drop j) ap') :
    PLoop x s μ os0 fs acc m x' ν' os' j (out ++ e) := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hOl := L.so.1.1.1.lt
  have hf : s.fp ≠ 0 → FilePtr s.fp := fun h0 => (L.so.1.2.2.1 h0).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hj, L.F.trans (hF.mono fun a h => ?_), L.K.trans hK, ht,
    p_sv_keep C.sp L.sv hF fun a h h1 h2 => ?_, by rw [← List.append_assoc]; exact hso,
    ⟨mr', by rw [h18]; exact hV, by simp only [List.length_append]; omega⟩, L.room, ?_, hfs.trans L.fs,
    hfds.trans L.fds⟩
  · intro r hr
    by_cases h18' : r = 18
    · subst h18'; exact absurd (by decide) hr
    by_cases h23' : r = 23
    · subst h23'; exact absurd (by decide) hr
    have : r ∉ hClob := fun h => hr (by
      simp only [callerSaved, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega)
    rw [hcl r this h18' h23']; exact L.cl r hr
  · rw [hcl 0 (by decide) (by decide) (by decide)]; exact L.y0
  · rw [hcl 2 (by decide) (by decide) (by decide)]; exact L.y2
  · rw [hcl 9 (by decide) (by decide) (by decide)]; exact L.y9
  · rw [hcl 19 (by decide) (by decide) (by decide)]; exact L.y19
  · rw [hcl 20 (by decide) (by decide) (by decide)]; exact L.y20
  · rw [hcl 21 (by decide) (by decide) (by decide)]; exact L.y21
  · rw [hcl 22 (by decide) (by decide) (by decide)]; exact L.y22
  · exact h23
  · rw [hcl 24 (by decide) (by decide) (by decide)]; exact L.y24
  · unfold CFoot at h; unfold fmtFoot
    rcases h with h | h | h | h | h
    · left; unfold InR psp at *; bv_omega
    · exact .inr (.inl h)
    · left; unfold InR pspec psp at *; bv_omega
    · exact .inr (.inr h)
    · left; unfold InR psp at *; bv_omega
  · unfold CFoot at h
    rcases h with h | h | h | h | h
    · unfold InR psp at *; bv_omega
    · exact (p_hi_nf C.sp C.ok hf hOl h1 h2).1 h
    · unfold InR pspec psp at *; bv_omega
    · exact (p_hi_nf C.sp C.ok hf hOl h1 h2).2 h
    · unfold InR psp at *; bv_omega
  · rcases L.eo with h | h | h
    · exact .inl (by rw [← List.append_assoc]; exact List.mem_append_left _ h)
    · rcases heo h with h | h
      · exact .inl (by rw [← List.append_assoc]; exact h)
      · exact .inr (.inl (by rw [h18]; exact h))
    · exact .inr (.inr h)

/-- A directive other than `%e` passes the `'e'` obligation on. -/
theorem eo_pass {E P Q R : Prop} {c : Byte} (hc : c ≠ 101) (heo : E → (c = 101 ∧ P) ∨ Q) : E → R ∨ Q :=
  fun h => (heo h).elim (fun h' => absurd h'.1 hc) .inr

/-- The loop continuation after a directive at `i`. -/
def HK (n : Nat) (f x : Nat → BitVec 64) (s : Sink) (μ : Mem) (os0 : OS) (fs acc : List Byte) (m i : Nat) : Prop :=
  ∀ j (y' : Nat → BitVec 64) ν' os' out', i < j → PLoop x s μ os0 fs acc m y' ν' os' j out' →
    Wp n ⟨&__fmt+0x94#64, y', f, ν', os'⟩

/-- At a handler: the directive `%…` at `i` ends at `j`, its spec is stored; `s9 = fmt + j`,
`s0` points at the value slot. -/
structure PH (x : Nat → BitVec 64) (s : Sink) (μ : Mem) (os0 : OS) (fs acc : List Byte) (m : Nat)
    (y : Nat → BitVec 64) (ν : Mem) (os : OS) (i : Nat) (out : List Byte) (j : Nat) : Prop where
  A : PA x s μ os0 fs acc m y ν os i out ((parseDir (fs.drop (i + 1))).width μ (y 18))
    ((parseDir (fs.drop (i + 1))).precV μ (y 18))
  hi : i < fs.length
  h37 : fs.getD i 0 = 37
  hij : i < j
  hj : j ≤ fs.length
  rest : fs.drop j = (parseDir (fs.drop (i + 1))).rest
  y25 : y 25 = x 11 + BitVec.ofNat 64 j
  y8 : y 8 = y 18 + BitVec.ofNat 64 (8 * (parseDir (fs.drop (i + 1))).valSlot)

theorem PH.clob {j : Nat} (H : PH x s μ os0 fs acc m y ν os i out j) {y' : Nat → BitVec 64}
    (h : Clobbers y y' pTmp) (h25 : y' 25 = x 11 + BitVec.ofNat 64 j) (h8 : y' 8 = y 8) :
    PH x s μ os0 fs acc m y' ν os i out j := by
  have e18 : y' 18 = y 18 := h 18 (by decide)
  refine ⟨?_, H.hi, H.h37, H.hij, H.hj, H.rest, h25, by rw [h8, e18]; exact H.y8⟩
  rw [e18]; exact H.A.clob h

/-- The directive's bound `b` and the rest's `m'`. -/
theorem PH.dir {j : Nat} (H : PH x s μ os0 fs acc m y ν os i out j) : ∃ b m',
    out.length + b + m' ≤ m ∧ DirOk s μ (x 2) (fs.drop (i + 1)) (y 18) b ∧
    FmtV s μ (x 2) (fs.drop j) (y 18 + BitVec.ofNat 64 (8 * (parseDir (fs.drop (i + 1))).nargs)) m' ∧
    (EOb μ (fs.drop i) (y 18) → ((parseDir (fs.drop (i + 1))).conv = 101 ∧
        (μ.load (y 18 + BitVec.ofNat 64 (8 * (parseDir (fs.drop (i + 1))).valSlot)) 8).getD 0 >>> 52#6 &&&
          2047#64 ≠ 2047#64) ∨
      EOb μ (fs.drop j) (y 18 + BitVec.ofNat 64 (8 * (parseDir (fs.drop (i + 1))).nargs))) := by
  obtain ⟨mr, hV, hm⟩ := H.A.L.V
  rw [drop_getD H.hi, H.h37] at hV
  obtain ⟨b, m', rfl, hDO, hV'⟩ := hV.dir_inv
  refine ⟨b, m', by omega, hDO, by rw [H.rest]; exact hV', fun h => ?_⟩
  rw [drop_getD H.hi, H.h37] at h
  rcases h.dir_inv with h | h
  · exact .inr (by rw [H.rest]; exact h)
  · exact .inl h

theorem PH.len {j : Nat} (H : PH x s μ os0 fs acc m y ν os i out j) :
    1 + (fs.drop (i + 1)).length - (parseDir (fs.drop (i + 1))).rest.length = j - i := by
  rw [← H.rest, List.length_drop, List.length_drop]; have := H.hi; have := H.hj; have := H.hij; omega

set_option maxHeartbeats 8000000 in
/-- `c060`, an unknown conversion: `out(f, fmt + i, j - i)`. -/
theorem pB_c060 (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {j : Nat}
    (H : PH x s μ os0 fs acc m y ν os i out j) (ha : (parseDir (fs.drop (i + 1))).hasArg = false)
    (hc : (parseDir (fs.drop (i + 1))).conv ≠ 37) (hN : HK n f x s μ os0 fs acc m i) :
    Wp n ⟨&__fmt+0x2c8#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have L := H.A.L
  have hy0 := L.y0; have hy2 := L.y2; have hy9 := L.y9; have hy23 := L.y23; have hy25 := H.y25
  have hy8 := H.y8
  have hOl := L.so.1.1.1.lt
  have hf : s.fp ≠ 0 → FilePtr s.fp := fun h0 => (L.so.1.2.2.1 h0).1
  have hB0 : s.fp = 0 → s.buf.toNat + s.lim < 2 ^ 64 := fun h0 => (L.so.1.2.2.2 h0).2.2.1.1.lt
  have hfl := C.fmtR.1.lt
  have hBy : Bytes ν (x 11) (fs ++ [0]) := C.fmtB.frame L.F L.K fun j hj =>
    C.fmtR.nf C.sp hOl hf hB0 j (by simpa using hj)
  have hi := H.hi; have hj := H.hj; have hij := H.hij
  obtain ⟨b, m', hm, hDO, hV', heo⟩ := H.dir
  have hb : 1 + (fs.drop (i + 1)).length - (parseDir (fs.drop (i + 1))).rest.length ≤ b :=
    hDO.2.2.2.2.2.2.2 (by simp [ha]) hc
  rw [H.len] at hb
  have hna : (parseDir (fs.drop (i + 1))).nargs = (parseDir (fs.drop (i + 1))).valSlot := by
    simp [Dir.nargs, Dir.valSlot, ha]
  rw [hna, ← hy8] at hV' heo
  have hD' := C.D.keep L.K
  have hlen : ((fs.drop i).take (j - i)).length = j - i := by simp; omega
  wp_step; wp_step; wp_step; wp_step
  refine out_spec' n _ f ν os (by reg_simp; exact hy0) hD' L.text ?_ s (C.ok.mono ?_) (acc ++ out) L.so
    (by reg_simp; exact hy9) ((fs.drop i).take (j - i)) ?_ ?_ ?_ ?_ ?_
  · reg_simp; rw [hy2]; unfold SpOk psp
    rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  · reg_simp; rw [hy2]; unfold psp; bv_omega
  · reg_simp; rw [hy25, hy23, hlen]; bv_omega
  · reg_simp; rw [hy23]
    have := hBy.sub i (j - i) (by simp; omega)
    rwa [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)] at this
  · reg_simp; rw [hy23, hlen]
    exact C.fmtR.2.2.1.sub hfl (by rw [hy2]; unfold psp; bv_omega) i (j - i) (by omega)
  · exact L.room.mono (by simp only [List.length_append, hlen]; omega)
  intro x' ν' os'' hx' hF' hK' ht' hso' hfs hfds
  pc_simp
  wp_step; wp_step; wp_step
  refine hN j _ ν' os'' _ hij (PLoop.post C L hj hV' (by simp only [hlen]; omega) ?_ ?_ ?_
    (hF'.mono fun a h => ?_) hK' ht' hso' hfs hfds (eo_pass (fun h => by simp [Dir.hasArg, h] at ha) heo))
  · intro r h1 h2 h3
    simp only [updX, h2, h3, false_and, if_false]
    rw [hx' r (fun h => h1 (by simp only [List.mem_append]; exact .inl h))]
    simp only [hClob, callerSaved, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
    simp only [updX, show r ≠ 1 by omega, show r ≠ 10 by omega, show r ≠ 11 by omega, show r ≠ 12 by omega,
      false_and, if_false]
  · reg_simp; rw [hx' 8 (by decide)]; reg_simp
  · reg_simp; rw [hx' 25 (by decide)]; reg_simp; exact hy25
  · unfold outFoot at h; unfold CFoot
    reg_simp at h; rw [hy2] at h
    rcases h with h | h
    · left; unfold InR psp at *; bv_omega
    · exact .inr (.inl h)

/-! ## Appending one byte inline (`%%`) -/

/-- `len = |acc|` (a store into the sink's `len` field). -/
theorem sink_len {ν : Mem} {os : OS} {s : Sink} {sp : Addr} {acc : List Byte} (hs : s.Ok sp)
    (h : SinkData ν os s acc) :
    SinkOk (ν.store (s.o + 24#64) 8 (BitVec.ofNat 64 acc.length)) os s acc ∧
    Frame ν (ν.store (s.o + 24#64) 8 (BitVec.ofNat 64 acc.length)) s.foot ∧
    KeepPerm ν (ν.store (s.o + 24#64) 8 (BitVec.ofNat 64 acc.length)) ∧
    (textSegment.loaded ν → textSegment.loaded (ν.store (s.o + 24#64) 8 (BitVec.ofNat 64 acc.length))) := by
  have hO := h.1
  have hOl := hO.1.lt
  have hal := hs.1
  have hw : ν.writable (s.o + 24#64) 8 := can_in hO.2.2 (by bv_omega) (by bv_omega)
  have hF : Frame ν (ν.store (s.o + 24#64) 8 (BitVec.ofNat 64 acc.length)) (InR (s.o + 24#64) 8) :=
    frame_store _ _ _ fun a h => inRange_InR (by bv_omega) h
  refine ⟨⟨h.frame hF (keepPerm_store _ _ _ _) (fun a ha => Sink.keep_len hs h ha) rfl,
    load_store_eq _ rfl (can_in hO.2.1 (by bv_omega) (by bv_omega))⟩, hF.mono fun a h => .inl h,
    keepPerm_store _ _ _ _, fun ht => Segment.loaded_store textSegment_perm_w ht _ hw⟩

/-- Buffer mode, full: only `len` grows. -/
theorem sink_put_skip {ν : Mem} {os : OS} {s : Sink} {sp : Addr} {acc : List Byte} (b : Byte) (hs : s.Ok sp)
    (h : SinkOk ν os s acc) (h0 : s.fp = 0) (hc : s.cap.toNat ≤ acc.length + 1) :
    SinkOk (ν.store (s.o + 24#64) 8 (BitVec.ofNat 64 acc.length + 1#64)) os s (acc ++ [b]) ∧
    Frame ν (ν.store (s.o + 24#64) 8 (BitVec.ofNat 64 acc.length + 1#64)) s.foot ∧
    KeepPerm ν (ν.store (s.o + 24#64) 8 (BitVec.ofNat 64 acc.length + 1#64)) ∧
    (textSegment.loaded ν → textSegment.loaded (ν.store (s.o + 24#64) 8 (BitVec.ofNat 64 acc.length + 1#64))) := by
  have := sink_len hs (h.1.skip b h0 hc)
  simp only [List.length_append, List.length_singleton, BitVec.ofNat_add] at this
  exact this

/-- Buffer mode, room: `buf[len] = b`, then `len` grows. -/
theorem sink_put_buf {ν : Mem} {os : OS} {s : Sink} {sp : Addr} {acc : List Byte} (b : Byte) (hs : s.Ok sp)
    (h : SinkOk ν os s acc) (h0 : s.fp = 0) (hc : acc.length + 1 < s.cap.toNat) (hl : acc.length < s.lim) :
    (ν.store (s.buf + BitVec.ofNat 64 acc.length) 1 b).load (s.o + 24#64) 8 =
      some (BitVec.ofNat 64 acc.length) ∧
    SinkOk ((ν.store (s.buf + BitVec.ofNat 64 acc.length) 1 b).store (s.o + 24#64) 8
      (BitVec.ofNat 64 acc.length + 1#64)) os s (acc ++ [b]) ∧
    Frame ν ((ν.store (s.buf + BitVec.ofNat 64 acc.length) 1 b).store (s.o + 24#64) 8
      (BitVec.ofNat 64 acc.length + 1#64)) s.foot ∧
    KeepPerm ν ((ν.store (s.buf + BitVec.ofNat 64 acc.length) 1 b).store (s.o + 24#64) 8
      (BitVec.ofNat 64 acc.length + 1#64)) ∧
    (textSegment.loaded ν → textSegment.loaded ((ν.store (s.buf + BitVec.ofNat 64 acc.length) 1 b).store
      (s.o + 24#64) 8 (BitVec.ofNat 64 acc.length + 1#64))) := by
  have hd2 := h.1.push b hs h0 hc hl
  have hO := h.1.1
  have hOl := hO.1.lt
  obtain ⟨-, -, hB, -, -⟩ := h.1.2.2.2 h0
  have hBl := hB.1.lt
  have hd := (hs.2.2.2 h0).2; unfold Disj at hd
  have hw1 : ν.writable (s.buf + BitVec.ofNat 64 acc.length) 1 := can_in hB.2.2 (by bv_omega) (by bv_omega)
  obtain ⟨P2, F2, K2, T2⟩ := sink_len hs hd2
  simp only [List.length_append, List.length_singleton, BitVec.ofNat_add] at P2 F2 K2 T2
  refine ⟨?_, P2, (frame_store (S := s.foot) _ _ _ fun a h => .inr (.inr ⟨h0, ?_⟩)).trans F2,
    (keepPerm_store _ _ _ _).trans K2, fun ht => T2 (Segment.loaded_store textSegment_perm_w ht _ hw1)⟩
  · rw [Mem.load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega)]; exact h.2
  · have := inRange_InR (by bv_omega) h; unfold InR at this ⊢; bv_omega

/-- File mode: after `__stdio_write(fp, p, 1)` from a frame at `sp`, `len` grows. -/
theorem sink_put_file {ν ν2 : Mem} {os os2 : OS} {s : Sink} {sp : Addr} {acc : List Byte} (b : Byte)
    (hs : s.Ok sp) (hsp : SpOk 96 sp) (h : SinkOk ν os s acc) (h0 : s.fp ≠ 0)
    (hF2 : Frame ν ν2 (writeFoot sp s.fp)) (hK2 : KeepPerm ν ν2) (hpos2 : PosOk ν2 s.fp)
    (hfds2 : os2.fds = os.fds) :
    ν2.load (s.o + 24#64) 8 = some (BitVec.ofNat 64 acc.length) ∧
    SinkOk (ν2.store (s.o + 24#64) 8 (BitVec.ofNat 64 acc.length + 1#64)) os2 s (acc ++ [b]) ∧
    Frame ν2 (ν2.store (s.o + 24#64) 8 (BitVec.ofNat 64 acc.length + 1#64)) s.foot ∧
    KeepPerm ν2 (ν2.store (s.o + 24#64) 8 (BitVec.ofNat 64 acc.length + 1#64)) ∧
    (textSegment.loaded ν2 → textSegment.loaded (ν2.store (s.o + 24#64) 8 (BitVec.ofNat 64 acc.length + 1#64))) := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  obtain ⟨hfp, -, hout⟩ := h.1.2.2.1 h0
  have hfp' := hfp; unfold FilePtr at hfp'
  have hO := h.1.1
  have hOl := hO.1.lt
  have hdf := hs.2.2.1 h0; unfold Disj at hdf
  have hoa := hs.2.1; unfold AboveSp at hoa
  have nf : ∀ {a : Addr} {m : Nat}, (a.toNat + m ≤ sp.toNat - 96 ∨ sp.toNat ≤ a.toNat) →
      (a.toNat + m ≤ s.fp.toNat + 12 ∨ s.fp.toNat + 4120 ≤ a.toNat) → a.toNat + m < 2 ^ 64 →
      ∀ i < m, ¬ writeFoot sp s.fp (a + BitVec.ofNat 64 i) := by
    intro a m h1 h2 h3 i hi h
    unfold writeFoot InR at h; rcases h with h | h <;> bv_omega
  have hlen2 : ν2.load (s.o + 24#64) 8 = some (BitVec.ofNat 64 acc.length) :=
    hF2.load h.2 (nf (by bv_omega) (by bv_omega) (by bv_omega))
  have hd2 : SinkData ν2 os2 s (acc ++ [b]) :=
    ⟨hO.keep hK2, hF2.load h.1.2.1 (nf (by bv_omega) (by bv_omega) (by bv_omega)),
      fun _ => ⟨hfp, hpos2, hout.frame hF2 (nf (by bv_omega) (by bv_omega) (by bv_omega)) hfds2⟩,
      fun h => absurd h h0⟩
  have := sink_len hs hd2
  simp only [List.length_append, List.length_singleton, BitVec.ofNat_add] at this
  exact ⟨hlen2, this⟩

theorem dir37_nargs {t : List Byte} (h : (parseDir t).conv = 37) : (parseDir t).nargs = (parseDir t).valSlot := by
  simp [Dir.nargs, Dir.valSlot, Dir.hasArg, Dir.isInt, h]

set_option maxHeartbeats 8000000 in
/-- `c23c`, `%%`: one `%` byte, inline. -/
theorem pB_c23c (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {j : Nat}
    (H : PH x s μ os0 fs acc m y ν os i out j) (hc : (parseDir (fs.drop (i + 1))).conv = 37)
    (hN : HK n f x s μ os0 fs acc m i) :
    Wp n ⟨&__fmt+0x4a4#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have L := H.A.L
  have hy0 := L.y0; have hy2 := L.y2; have hy9 := L.y9; have hy21 := L.y21; have hy25 := H.y25
  have hy8 := H.y8
  have hO := L.so.1.1
  have hOl := hO.1.lt
  have hal := C.ok.1
  have hj := H.hj; have hij := H.hij
  obtain ⟨b, m', hm, hDO, hV', heo⟩ := H.dir
  have hb : 1 ≤ b := hDO.2.2.2.2.2.2.1 hc
  rw [dir37_nargs hc, ← hy8] at hV' heo
  have hok : s.Ok (psp x) := C.ok.mono (by unfold psp; bv_omega)
  have hroom : s.Room (acc ++ out) 1 := L.room.mono (by simp only [List.length_append]; omega)
  -- the common tail: from `c260` (`len` stored) back to the loop head
  have fin : ∀ (z : Nat → BitVec 64) ν' os', Clobbers y z (hClob ++ [23]) → z 8 = y 8 →
      z 23 = x 11 + BitVec.ofNat 64 j →
      Frame ν ν' (CFoot x s) → KeepPerm ν ν' → textSegment.loaded ν' →
      SinkOk ν' os' s (acc ++ out ++ [37#8]) → os'.fs = os.fs → os'.fds = os.fds →
      Wp n ⟨&__fmt+0x4cc#64, z, f, ν', os'⟩ := by
    intro z ν' os' hz hz8 hz23 hF hK ht hso hfs hfds
    wp_step; wp_step
    refine hN j _ ν' os' _ hij (PLoop.post C L hj hV' (by simp only [List.length_singleton]; omega) ?_ ?_ ?_
      hF hK ht hso hfs hfds (eo_pass (by rw [hc]; decide) heo))
    · intro r h1 h2 h3
      simp only [updX, h2, false_and, if_false]
      exact hz r fun h => (List.mem_append.mp h).elim h1 fun h => h3 (List.mem_singleton.mp h)
    · reg_simp; rw [hz8]
    · reg_simp; exact hz23
  wp_step
  rotate_left
  · have sf := sink_field hO hal 0 (by decide); simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at sf
    rw [hy9]; exact ⟨sf.1, ⟨_, L.so.1.2.1⟩, sf.2.1⟩
  rw [hy9, L.so.1.2.1]; simp only [Option.getD_some]
  have hcl : ∀ r ∈ [5, 13, 14, 15, 10, 11, 12, 23], r ∈ hClob ++ [23] := by decide
  wp_step; wp_step
  pc_cases
  · -- buffer mode
    have h0 : s.fp = 0 := hpc
    obtain ⟨hbuf, hcap, hB, -, -⟩ := L.so.1.2.2.2 hpc
    have hr := hroom hpc
    wp_step
    rotate_left
    · rw [hy9]; exact ⟨(sink_field hO hal 24 (by decide)).1, ⟨_, L.so.2⟩, (sink_field hO hal 24 (by decide)).2.1⟩
    rw [hy9, L.so.2]; simp only [Option.getD_some]
    wp_step
    rotate_left
    · rw [hy9]; exact ⟨(sink_field hO hal 16 (by decide)).1, ⟨_, hcap⟩, (sink_field hO hal 16 (by decide)).2.1⟩
    rw [hy9, hcap]; simp only [Option.getD_some]
    have hL := hr.2
    wp_step; wp_step
    pc_cases
    · -- full
      have hc : s.cap.toNat ≤ (acc ++ out).length + 1 := by bv_omega
      obtain ⟨P2, F2, K2, T2⟩ := sink_put_skip 37#8 hok L.so h0 hc
      wp_step
      rotate_left
      · rw [hy9]; exact sink_field hO hal 24 (by decide)
      rw [hy9]
      exact fin _ _ _ (by simp only [hClob, callerSaved, List.cons_append, List.nil_append]; clobbers)
        (by reg_simp) (by reg_simp; rw [hy25]) (F2.mono fun a h => .inr (.inl h)) K2 (T2 L.text) P2 rfl rfl
    · have hc : (acc ++ out).length + 1 < s.cap.toNat := by bv_omega
      have hl : (acc ++ out).length < s.lim := by have := hr.1; omega
      have hBl := hB.1.lt
      obtain ⟨hlen1, P2, F2, K2, T2⟩ := sink_put_buf 37#8 hok L.so h0 hc hl
      wp_step
      rotate_left
      · rw [hy9]; exact ⟨(sink_field hO hal 8 (by decide)).1, ⟨_, hbuf⟩, (sink_field hO hal 8 (by decide)).2.1⟩
      rw [hy9, hbuf]; simp only [Option.getD_some]
      wp_step; wp_step
      rotate_left
      · have hb2 : (s.buf + BitVec.ofNat 64 (acc ++ out).length).toNat = s.buf.toNat + (acc ++ out).length := by
          bv_omega
        exact RW.access hB (by omega) (by rw [hb2]; omega) (by decide) (by simp)
      rw [show BitVec.extractLsb' 0 8 37#64 = 37#8 from rfl]
      have hO1 := hO.keep (keepPerm_store ν (s.buf + BitVec.ofNat 64 (acc ++ out).length) 1 37#8)
      wp_step
      rotate_left
      · rw [hy9]; exact ⟨(sink_field hO1 hal 24 (by decide)).1, ⟨_, hlen1⟩, (sink_field hO1 hal 24 (by decide)).2.1⟩
      rw [hy9, hlen1]; simp only [Option.getD_some]
      wp_step; wp_step; wp_step
      rotate_left
      · rw [hy9]; exact sink_field hO1 hal 24 (by decide)
      rw [hy9]
      exact fin _ _ _ (by simp only [hClob, callerSaved, List.cons_append, List.nil_append]; clobbers)
        (by reg_simp) (by reg_simp; rw [hy25]) (F2.mono fun a h => .inr (.inl h)) K2 (T2 L.text) P2 rfl rfl
  · have h0 : s.fp ≠ 0 := hpc
    obtain ⟨hfp, hpos, hout⟩ := L.so.1.2.2.1 h0
    have hD := C.D.keep L.K
    have hdot := rodata_access L.text (a := &"%"#64) (by decide) (by decide)
    have hspw : SpOk 96 (psp x) := by
      unfold SpOk psp; rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl]
      bv_omega
    wp_step; wp_step; wp_step; wp_step
    refine stdio_write_spec n _ f _ os (by reg_simp; exact hy0) hD L.text ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · reg_simp; rw [hy2]; exact hspw
    · reg_simp; exact hfp
    · reg_simp; exact hpos
    · reg_simp; exact hout
    · reg_simp; unfold DataRange; decide
    · reg_simp; exact hdot.2.2
    intro z2 ν2 os2 hc hF2 hK2 ht2 hpos2 hfs2 hfds2
    rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
    reg_simp
    simp only [BitVec.reduceAnd, BitVec.reduceNot]
    reg_simp at hF2 hpos2
    rw [hy2] at hF2
    obtain ⟨hlen2, P2, F2, K2, T2⟩ := sink_put_file 37#8 hok hspw L.so h0 hF2 hK2 hpos2 hfds2
    have hO2 := hO.keep hK2
    wp_step
    rotate_left
    · rw [hy9]; exact ⟨(sink_field hO2 hal 24 (by decide)).1, ⟨_, hlen2⟩, (sink_field hO2 hal 24 (by decide)).2.1⟩
    rw [hy9, hlen2]; simp only [Option.getD_some]
    wp_step; wp_step
    rotate_left
    · rw [hy9]; exact sink_field hO2 hal 24 (by decide)
    rw [hy9]
    refine fin _ _ _ (by simp only [hClob, callerSaved, List.cons_append, List.nil_append]; clobbers)
      (by reg_simp) (by reg_simp; rw [hy25]) ((hF2.mono fun a h => ?_).trans (F2.mono fun a h => .inr (.inl h)))
      (hK2.trans K2) (T2 ht2) P2 hfs2 hfds2
    unfold writeFoot at h; unfold CFoot
    rcases h with h | h
    · left; unfold InR psp at *; bv_omega
    · exact .inr (.inl (.inr (.inl ⟨h0, h⟩)))

/-! ## Integers -/

theorem dirInt_nargs {t : List Byte} (h : (parseDir t).isInt = true) :
    (parseDir t).nargs = (parseDir t).valSlot + 1 := by
  simp [Dir.nargs, Dir.valSlot, Dir.hasArg, h]

/-- The spec at `pspec`, read by a callee. -/
theorem PA.spec (C : PCtx x s μ fs) {w : BitVec 64} {p : BitVec 32} (A : PA x s μ os0 fs acc m y ν os i out w p) :
    RW ν (pspec x) 24 ∧ (pspec x).toNat % 8 = 0 ∧ s.Away (pspec x) 24 (psp x) ∧
    (∃ v, ν.load (pspec x) 4 = some v) ∧ (∃ v, ν.load (pspec x + 4#64) 4 = some v) := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := C.D.keep A.L.K; unfold dataLo dataLen at hD'
  have hf : s.fp ≠ 0 → FilePtr s.fp := fun h0 => (A.L.so.1.2.2.1 h0).1
  refine ⟨hD'.sub (by unfold pspec psp; bv_omega) (by unfold pspec psp; bv_omega), ?_,
    p_spec_away C.sp C.ok hf, load_isSome (A.L.rd C (Nat.le_refl _) (by omega)),
    load_isSome (A.L.rd C (by unfold pspec psp; bv_omega) (by unfold pspec psp; bv_omega))⟩
  have := C.ok.1; unfold pspec psp; bv_omega

set_option maxHeartbeats 8000000 in
/-- The call `fmt_int(o, spec, v, neg, base, upper)` of an integer conversion. -/
theorem pB_int (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {j : Nat}
    (H : PH x s μ os0 fs acc m y ν os i out j) (hint : (parseDir (fs.drop (i + 1))).isInt = true)
    (z : Nat → BitVec 64) (hz : ∀ r, r ∉ hClob → r ≠ 18 → r ≠ 23 → z r = y r)
    (h1 : z 1 = &__fmt+0x3a8#64 ∨ z 1 = &__fmt+0x3e8#64) (h18 : z 18 = y 8 + 8#64)
    (h23 : z 23 = x 11 + BitVec.ofNat 64 j) (h10 : z 10 = s.o) (h11 : z 11 = pspec x)
    (h13 : z 13 = 0#64 ∨ z 13 = 1#64) (h14a : 0 < (z 14).toNat) (h14b : (z 14).toNat ≤ 16)
    (hN : HK n f x s μ os0 fs acc m i) :
    Wp n ⟨&fmt_int#64, z, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have L := H.A.L
  have hj := H.hj; have hij := H.hij
  obtain ⟨b, m', hm, hDO, hV', heo⟩ := H.dir
  have hb := hDO.2.2.1 hint
  rw [dirInt_nargs hint] at hV' heo
  have e18 : y 18 + BitVec.ofNat 64 (8 * ((parseDir (fs.drop (i + 1))).valSlot + 1)) = z 18 := by
    rw [h18, H.y8, Nat.mul_add, ← ofNat_add_ofNat, BitVec.add_assoc]
  rw [e18] at hV' heo
  have hz2 : z 2 = psp x := by rw [hz 2 (by decide) (by decide) (by decide)]; exact L.y2
  have hz0 : z 0 = 0 := by rw [hz 0 (by decide) (by decide) (by decide)]; exact L.y0
  obtain ⟨spRW, spAl, spA, ⟨left, hl⟩, ⟨zero, hzr⟩⟩ := H.A.spec C
  have hD' := C.D.keep L.K
  refine fmt_int_spec n z f ν os s (acc ++ out) left zero ((parseDir (fs.drop (i + 1))).width μ (y 18))
    ((parseDir (fs.drop (i + 1))).precV μ (y 18)) hz0 hD' L.text ?_ ?_ L.so h10 ?_ ?_ ?_ ?_ ?_
    ?_ ?_ h13 h14a h14b (L.room.mono (m' := intMax ((parseDir (fs.drop (i + 1))).width μ (y 18))
      ((parseDir (fs.drop (i + 1))).precV μ (y 18))) ?_) ?_
  · rw [hz2]; unfold SpOk psp
    rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  · rw [hz2]; exact C.ok.mono (by unfold psp; bv_omega)
  · rw [h11]; exact spRW
  · rw [h11]; exact spAl
  · rw [h11, hz2]; exact spA
  · rw [h11]; exact hl
  · rw [h11]; exact hzr
  · rw [h11]; exact H.A.w
  · rw [h11]; exact H.A.p
  · simp only [List.length_append]; omega
  intro x' ν' os' e hc hF hK ht hso hlen hfs hfds
  have hpost := PLoop.post C L hj hV' (e := e) (by omega) (x' := x') (fun r h1 h2 h3 => by
      rw [hc r (fun h => h1 (List.mem_append_left _ h))]; exact hz r h1 h2 h3)
    (by rw [hc 18 (by decide)]) (by rw [hc 23 (by decide)]; exact h23)
    (hF.mono fun a h => ?_) hK ht hso hfs hfds (eo_pass (fun h => by simp [Dir.isInt, h] at hint) heo)
  · rcases h1 with h | h <;> rw [h] <;> simp only [BitVec.reduceAnd, BitVec.reduceNot] <;> wp_step <;>
      exact hN j _ ν' os' _ hij hpost
  · unfold intFoot at h; unfold CFoot
    rw [hz2, h11] at h
    rcases h with h | h | h
    · left; unfold InR psp at *; bv_omega
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))

theorem notin_hClob {r : Nat} (h : r ∉ hClob) : r ≠ 1 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 10 ∧ r ≠ 11 ∧
    r ≠ 12 ∧ r ≠ 13 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 17 ∧ r ≠ 25 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 30 ∧ r ≠ 31 := by
  simp only [hClob, callerSaved, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  omega

/-- The value slot of a conversion with an argument. -/
theorem PH.val (C : PCtx x s μ fs) {j : Nat} (H : PH x s μ os0 fs acc m y ν os i out j)
    (ha : (parseDir (fs.drop (i + 1))).hasArg = true) {k : Nat} (hk : k = 4 ∨ k = 8) :
    ν.load (y 8) k = some ((μ.load (y 8) k).getD 0) ∧ DataAddr (y 8) k ∧ ν.readable (y 8) k := by
  have L := H.A.L
  obtain ⟨b, m', -, hDO, -⟩ := H.dir
  have hOl := L.so.1.1.1.lt
  have hf : s.fp ≠ 0 → FilePtr s.fp := fun h0 => (L.so.1.2.2.1 h0).1
  have hB0 : s.fp = 0 → s.buf.toNat + s.lim < 2 ^ 64 := fun h0 => (L.so.1.2.2.2 h0).2.2.1.1.lt
  rw [H.y8]
  exact hDO.2.1.slot hDO.1 C.sp hOl hf hB0 L.F L.K (by simp [Dir.nargs, Dir.valSlot, ha]) hk

set_option maxHeartbeats 8000000 in
/-- `c120`: a signed value in `a3`: `fmt_int(o, spec, |v|, v < 0, 10, 0)`. -/
theorem pB_c120 (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {j : Nat}
    (H : PH x s μ os0 fs acc m y ν os i out j) (hint : (parseDir (fs.drop (i + 1))).isInt = true)
    (z : Nat → BitVec 64) (hz : ∀ r, r ∉ hClob → r ≠ 18 → r ≠ 23 → z r = y r) (h18 : z 18 = y 8 + 8#64)
    (h23 : z 23 = x 11 + BitVec.ofNat 64 j) (hN : HK n f x s μ os0 fs acc m i) :
    Wp n ⟨&__fmt+0x388#64, z, f, ν, os⟩ := by
  have key : ∀ z' : Nat → BitVec 64, (∀ r, r ∉ hClob → r ≠ 18 → r ≠ 23 → z' r = y r) →
      z' 18 = y 8 + 8#64 → z' 23 = x 11 + BitVec.ofNat 64 j → Wp n ⟨&__fmt+0x390#64, z', f, ν, os⟩ := by
    intro z' hz' h18' h23'
    have hz9 : z' 9 = s.o := by rw [hz' 9 (by decide) (by decide) (by decide)]; exact H.A.L.y9
    have hz2 : z' 2 = psp x := by rw [hz' 2 (by decide) (by decide) (by decide)]; exact H.A.L.y2
    have hz0 : z' 0 = 0 := by rw [hz' 0 (by decide) (by decide) (by decide)]; exact H.A.L.y0
    wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
    refine pB_int n f C H hint _ ?_ (by reg_simp; simp) (by reg_simp; exact h18') (by reg_simp; exact h23')
      (by reg_simp; exact hz9) (by reg_simp; rw [hz2]) ?_ (by reg_simp; decide)
      (by reg_simp; decide) hN
    · intro r h1 h2 h3; have := notin_hClob h1; simp only [updX, this, false_and, if_false]; exact hz' r h1 h2 h3
    · reg_simp
      generalize z' 13 = v
      by_cases hv : v >>> 63 = 0#64
      · exact .inl hv
      · exact .inr (by bv_decide)
  wp_step
  pc_cases
  · exact key z hz h18 h23
  · wp_step
    refine key _ (fun r h1 h2 h3 => ?_) (by reg_simp; exact h18) (by reg_simp; exact h23)
    have := notin_hClob h1; simp only [updX, this, false_and, if_false]; exact hz r h1 h2 h3

set_option maxHeartbeats 8000000 in
/-- `c158`: an unsigned value in `a2`: `fmt_int(o, spec, v, 0, conv == 'u' ? 10 : 16, conv == 'X')`. -/
theorem pB_c158 (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {j : Nat}
    (H : PH x s μ os0 fs acc m y ν os i out j) (hint : (parseDir (fs.drop (i + 1))).isInt = true)
    (z : Nat → BitVec 64) (hz : ∀ r, r ∉ hClob → r ≠ 18 → r ≠ 23 → z r = y r) (h18 : z 18 = y 8 + 8#64)
    (h23 : z 23 = x 11 + BitVec.ofNat 64 j) (hN : HK n f x s μ os0 fs acc m i) :
    Wp n ⟨&__fmt+0x3c0#64, z, f, ν, os⟩ := by
  have key : ∀ z' : Nat → BitVec 64, (∀ r, r ∉ hClob → r ≠ 18 → r ≠ 23 → z' r = y r) →
      z' 18 = y 8 + 8#64 → z' 23 = x 11 + BitVec.ofNat 64 j → (z' 14 = 10#64 ∨ z' 14 = 16#64) →
      Wp n ⟨&__fmt+0x3d0#64, z', f, ν, os⟩ := by
    intro z' hz' h18' h23' h14
    have hz9 : z' 9 = s.o := by rw [hz' 9 (by decide) (by decide) (by decide)]; exact H.A.L.y9
    have hz2 : z' 2 = psp x := by rw [hz' 2 (by decide) (by decide) (by decide)]; exact H.A.L.y2
    have hz0 : z' 0 = 0 := by rw [hz' 0 (by decide) (by decide) (by decide)]; exact H.A.L.y0
    wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
    refine pB_int n f C H hint _ ?_ (by reg_simp; simp) (by reg_simp; exact h18') (by reg_simp; exact h23')
      (by reg_simp; exact hz9) (by reg_simp; rw [hz2]) (by reg_simp; simp) ?_ ?_ hN
    · intro r h1 h2 h3; have := notin_hClob h1; simp only [updX, this, false_and, if_false]; exact hz' r h1 h2 h3
    · reg_simp; rcases h14 with h | h <;> rw [h] <;> decide
    · reg_simp; rcases h14 with h | h <;> rw [h] <;> decide
  have hz0 : z 0 = 0 := by rw [hz 0 (by decide) (by decide) (by decide)]; exact H.A.L.y0
  wp_step; wp_step; wp_step
  pc_cases
  · refine key _ (fun r h1 h2 h3 => ?_) (by reg_simp; exact h18) (by reg_simp; exact h23) (by reg_simp; simp)
    have := notin_hClob h1; simp only [updX, this, false_and, if_false]; exact hz r h1 h2 h3
  · wp_step
    refine key _ (fun r h1 h2 h3 => ?_) (by reg_simp; exact h18) (by reg_simp; exact h23) (by reg_simp; simp)
    have := notin_hClob h1; simp only [updX, this, false_and, if_false]; exact hz r h1 h2 h3

/-- Registers on entry to a conversion loader: the handler-entry `y`, up to scratch, with
`s0 = y 8` (the value slot) and `s9 = x11 + j`. -/
def LdRegs (y z : Nat → BitVec 64) (x11 : BitVec 64) (j : Nat) : Prop :=
  (∀ r, r ∉ hClob → z r = y r) ∧ z 8 = y 8 ∧ z 25 = x11 + BitVec.ofNat 64 j

/-- Tail of a signed loader: `s2 = s0 + 8`, `s7 = s9`, then `c120`. -/
theorem pB_ld_tail (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {j : Nat}
    (H : PH x s μ os0 fs acc m y ν os i out j) (hint : (parseDir (fs.drop (i + 1))).isInt = true)
    (z : Nat → BitVec 64) (hz : ∀ r, r ∉ hClob → r ≠ 18 → r ≠ 23 → z r = y r) (h18 : z 18 = y 8 + 8#64)
    (h23 : z 23 = x 11 + BitVec.ofNat 64 j) (hN : HK n f x s μ os0 fs acc m i) :
    Wp n ⟨&__fmt+0x388#64, z, f, ν, os⟩ := pB_c120 n f C H hint z hz h18 h23 hN

/-- The load fact for a value slot. -/
theorem LdRegs.val (C : PCtx x s μ fs) {j : Nat} (H : PH x s μ os0 fs acc m y ν os i out j)
    (hint : (parseDir (fs.drop (i + 1))).isInt = true) {z : Nat → BitVec 64} (hz : LdRegs y z (x 11) j)
    {k : Nat} (hk : k = 4 ∨ k = 8) :
    DataAddr (z 8) k ∧ (∃ v, ν.load (z 8) k = some v) ∧ ν.readable (z 8) k := by
  have hv := H.val C (by simp [Dir.hasArg, hint]) hk
  rw [← hz.2.1] at hv
  exact ⟨hv.2.1, ⟨_, hv.1⟩, hv.2.2⟩

theorem LdRegs.z0 {j : Nat} (H : PH x s μ os0 fs acc m y ν os i out j) {z : Nat → BitVec 64}
    (hz : LdRegs y z (x 11) j) : z 0 = 0 := by rw [hz.1 0 (by decide)]; exact H.A.L.y0

macro "ld_fin" C:term:max H:term:max hint:term:max hz:term:max hN:term:max : tactic => `(tactic| (
  refine pB_c120 _ _ $C $H $hint _ (fun r h1 h2 h3 => ?_) (by reg_simp; rw [$(hz).2.1]) (by reg_simp; rw [$(hz).2.2.symm]) $hN
  all_goals try (have := notin_hClob h1; simp only [updX, this, h2, h3, false_and, if_false]; exact $(hz).1 r h1)))

set_option maxHeartbeats 8000000 in
theorem pB_c108 (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {j : Nat}
    (H : PH x s μ os0 fs acc m y ν os i out j) (hint : (parseDir (fs.drop (i + 1))).isInt = true)
    (z : Nat → BitVec 64) (hz : LdRegs y z (x 11) j) (hN : HK n f x s μ os0 fs acc m i) :
    Wp n ⟨&__fmt+0x370#64, z, f, ν, os⟩ := by
  have hz0 := hz.z0 H
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  ld_fin C H hint hz hN
  exact hz.val C H hint (.inl rfl)

set_option maxHeartbeats 8000000 in
/-- `%ld`/`%li`: `ld`. -/
theorem pB_c184 (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {j : Nat}
    (H : PH x s μ os0 fs acc m y ν os i out j) (hint : (parseDir (fs.drop (i + 1))).isInt = true)
    (z : Nat → BitVec 64) (hz : LdRegs y z (x 11) j) (hN : HK n f x s μ os0 fs acc m i) :
    Wp n ⟨&__fmt+0x3ec#64, z, f, ν, os⟩ := by
  have hz0 := hz.z0 H
  wp_step; wp_step; wp_step; wp_step; wp_step
  ld_fin C H hint hz hN
  all_goals first | exact hz.val C H hint (.inl rfl) | exact hz.val C H hint (.inr rfl)

set_option maxHeartbeats 8000000 in
/-- `%zd`: `ld`. -/
theorem pB_c1d4 (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {j : Nat}
    (H : PH x s μ os0 fs acc m y ν os i out j) (hint : (parseDir (fs.drop (i + 1))).isInt = true)
    (z : Nat → BitVec 64) (hz : LdRegs y z (x 11) j) (hN : HK n f x s μ os0 fs acc m i) :
    Wp n ⟨&__fmt+0x43c#64, z, f, ν, os⟩ := by
  have hz0 := hz.z0 H
  wp_step; wp_step; wp_step; wp_step; wp_step
  ld_fin C H hint hz hN
  all_goals first | exact hz.val C H hint (.inl rfl) | exact hz.val C H hint (.inr rfl)

set_option maxHeartbeats 8000000 in
/-- `%lld`: `ld`. -/
theorem pB_c228 (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {j : Nat}
    (H : PH x s μ os0 fs acc m y ν os i out j) (hint : (parseDir (fs.drop (i + 1))).isInt = true)
    (z : Nat → BitVec 64) (hz : LdRegs y z (x 11) j) (hN : HK n f x s μ os0 fs acc m i) :
    Wp n ⟨&__fmt+0x490#64, z, f, ν, os⟩ := by
  have hz0 := hz.z0 H
  wp_step; wp_step; wp_step; wp_step; wp_step
  ld_fin C H hint hz hN
  all_goals first | exact hz.val C H hint (.inl rfl) | exact hz.val C H hint (.inr rfl)

set_option maxHeartbeats 8000000 in
/-- `%d`: `lw`. -/
theorem pB_c30c (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {j : Nat}
    (H : PH x s μ os0 fs acc m y ν os i out j) (hint : (parseDir (fs.drop (i + 1))).isInt = true)
    (z : Nat → BitVec 64) (hz : LdRegs y z (x 11) j) (hN : HK n f x s μ os0 fs acc m i) :
    Wp n ⟨&__fmt+0x574#64, z, f, ν, os⟩ := by
  have hz0 := hz.z0 H
  wp_step; wp_step; wp_step; wp_step; wp_step
  ld_fin C H hint hz hN
  all_goals first | exact hz.val C H hint (.inl rfl) | exact hz.val C H hint (.inr rfl)

set_option maxHeartbeats 8000000 in
/-- `%hhd`: `lw`, sign-extend a byte. -/
theorem pB_c1b0 (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {j : Nat}
    (H : PH x s μ os0 fs acc m y ν os i out j) (hint : (parseDir (fs.drop (i + 1))).isInt = true)
    (z : Nat → BitVec 64) (hz : LdRegs y z (x 11) j) (hN : HK n f x s μ os0 fs acc m i) :
    Wp n ⟨&__fmt+0x418#64, z, f, ν, os⟩ := by
  have hz0 := hz.z0 H
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  ld_fin C H hint hz hN
  all_goals first | exact hz.val C H hint (.inl rfl) | exact hz.val C H hint (.inr rfl)

set_option maxHeartbeats 8000000 in
/-- `%hi`/`%hhi`: `lw`, sign-extend a byte or a half. -/
theorem pB_c2c0 (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {j : Nat}
    (H : PH x s μ os0 fs acc m y ν os i out j) (hint : (parseDir (fs.drop (i + 1))).isInt = true)
    (z : Nat → BitVec 64) (hz : LdRegs y z (x 11) j) (hN : HK n f x s μ os0 fs acc m i) :
    Wp n ⟨&__fmt+0x528#64, z, f, ν, os⟩ := by
  have hz0 := hz.z0 H
  wp_step; wp_step; wp_step; wp_step
  pc_cases
  · wp_step; wp_step
    rw [if_neg (by decide)]
    wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
    ld_fin C H hint hz hN
    all_goals first | exact hz.val C H hint (.inl rfl) | exact hz.val C H hint (.inr rfl)
  · wp_step; wp_step; wp_step; wp_step; wp_step
    ld_fin C H hint hz hN
  all_goals first | exact hz.val C H hint (.inl rfl) | exact hz.val C H hint (.inr rfl)

set_option maxHeartbeats 8000000 in
/-- `%i`: dispatch on the length. -/
theorem pB_c3e8 (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {j : Nat}
    (H : PH x s μ os0 fs acc m y ν os i out j) (hint : (parseDir (fs.drop (i + 1))).isInt = true)
    (z : Nat → BitVec 64) (hz : LdRegs y z (x 11) j) (hN : HK n f x s μ os0 fs acc m i) :
    Wp n ⟨&__fmt+0x650#64, z, f, ν, os⟩ := by
  have hz0 := hz.z0 H
  wp_step; wp_step; wp_step
  pc_cases
  · wp_step; wp_step; wp_step; wp_step
    ld_fin C H hint hz hN
    all_goals first | exact hz.val C H hint (.inl rfl) | exact hz.val C H hint (.inr rfl)
  · wp_step; wp_step
    pc_cases
    · wp_step; wp_step; wp_step; wp_step
      ld_fin C H hint hz hN
      all_goals first | exact hz.val C H hint (.inl rfl) | exact hz.val C H hint (.inr rfl)
    · wp_step; wp_step; wp_step; wp_step
      pc_cases
      · wp_step; wp_step; wp_step
        ld_fin C H hint hz hN
        all_goals first | exact hz.val C H hint (.inl rfl) | exact hz.val C H hint (.inr rfl)
      · exact absurd trivial hpc
      all_goals first | exact hz.val C H hint (.inl rfl) | exact hz.val C H hint (.inr rfl)
  all_goals first | exact hz.val C H hint (.inl rfl) | exact hz.val C H hint (.inr rfl)

macro "ldu_fin" C:term:max H:term:max hint:term:max hz:term:max hN:term:max : tactic => `(tactic| (
  refine pB_c158 _ _ $C $H $hint _ (fun r h1 h2 h3 => ?_) (by reg_simp; rw [$(hz).2.1]) (by reg_simp; rw [$(hz).2.2.symm]) $hN
  all_goals try (have := notin_hClob h1; simp only [updX, this, h2, h3, false_and, if_false]; exact $(hz).1 r h1)))

set_option maxHeartbeats 8000000 in
/-- `%u`/`%x`/`%X` without `h`: `ld` for `l`/`ll`/`z`, else `lwu`. -/
theorem pB_c144 (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {j : Nat}
    (H : PH x s μ os0 fs acc m y ν os i out j) (hint : (parseDir (fs.drop (i + 1))).isInt = true)
    (z : Nat → BitVec 64) (hz : LdRegs y z (x 11) j) (hN : HK n f x s μ os0 fs acc m i) :
    Wp n ⟨&__fmt+0x3ac#64, z, f, ν, os⟩ := by
  have hz0 := hz.z0 H
  wp_step; wp_step; wp_step
  pc_cases
  · wp_step; wp_step
    pc_cases
    · wp_step; wp_step
      ldu_fin C H hint hz hN
      all_goals first | exact hz.val C H hint (.inl rfl) | exact hz.val C H hint (.inr rfl)
    · wp_step; wp_step; wp_step
      ldu_fin C H hint hz hN
      all_goals first | exact hz.val C H hint (.inl rfl) | exact hz.val C H hint (.inr rfl)
  · wp_step; wp_step
    ldu_fin C H hint hz hN
    all_goals first | exact hz.val C H hint (.inl rfl) | exact hz.val C H hint (.inr rfl)

set_option maxHeartbeats 8000000 in
/-- `%hu`/`%hhu` etc.: `lw`, zero-extend a half or a byte. -/
theorem pB_c26c (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {j : Nat}
    (H : PH x s μ os0 fs acc m y ν os i out j) (hint : (parseDir (fs.drop (i + 1))).isInt = true)
    (z : Nat → BitVec 64) (hz : LdRegs y z (x 11) j) (hN : HK n f x s μ os0 fs acc m i) :
    Wp n ⟨&__fmt+0x4d4#64, z, f, ν, os⟩ := by
  have hz0 := hz.z0 H
  wp_step; wp_step; wp_step; wp_step
  pc_cases
  · wp_step; wp_step; wp_step
    ldu_fin C H hint hz hN
    all_goals first | exact hz.val C H hint (.inl rfl) | exact hz.val C H hint (.inr rfl)
  · wp_step; wp_step; wp_step; wp_step
    ldu_fin C H hint hz hN
    all_goals first | exact hz.val C H hint (.inl rfl) | exact hz.val C H hint (.inr rfl)
  all_goals first | exact hz.val C H hint (.inl rfl) | exact hz.val C H hint (.inr rfl)

set_option maxHeartbeats 8000000 in
/-- `%lu` etc.: `ld`. -/
theorem pB_c2b0 (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {j : Nat}
    (H : PH x s μ os0 fs acc m y ν os i out j) (hint : (parseDir (fs.drop (i + 1))).isInt = true)
    (z : Nat → BitVec 64) (hz : LdRegs y z (x 11) j) (hN : HK n f x s μ os0 fs acc m i) :
    Wp n ⟨&__fmt+0x518#64, z, f, ν, os⟩ := by
  have hz0 := hz.z0 H
  wp_step; wp_step; wp_step; wp_step
  ldu_fin C H hint hz hN
  all_goals first | exact hz.val C H hint (.inl rfl) | exact hz.val C H hint (.inr rfl)

theorem dirArg_nargs {t : List Byte} (h : (parseDir t).hasArg = true) :
    (parseDir t).nargs = (parseDir t).valSlot + 1 := by
  simp [Dir.nargs, Dir.valSlot, h]

set_option maxHeartbeats 16000000 in
/-- `%e`/`%E`: `fld fa0` of the value, then `fmt_e(o, spec, v, conv == 'E')`. -/
theorem pB_c28c (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {j : Nat}
    (H : PH x s μ os0 fs acc m y ν os i out j)
    (hE : (parseDir (fs.drop (i + 1))).conv = 101 ∨ (parseDir (fs.drop (i + 1))).conv = 69)
    (z : Nat → BitVec 64) (hz : LdRegs y z (x 11) j)
    (h13 : z 13 = (parseDir (fs.drop (i + 1))).conv.setWidth 64)
    (hN : ∀ v, HK n (updF f 10 v) x s μ os0 fs acc m i) :
    Wp n ⟨&__fmt+0x4f4#64, z, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have L := H.A.L
  have hj := H.hj; have hij := H.hij
  have ha : (parseDir (fs.drop (i + 1))).hasArg = true := by
    rcases hE with h | h <;> simp [Dir.hasArg, h]
  obtain ⟨b, m', hm, hDO, hV', heo⟩ := H.dir
  have hb := hDO.2.2.2.2.2.1 hE
  rw [dirArg_nargs ha] at hV' heo
  have e18 : y 18 + BitVec.ofNat 64 (8 * ((parseDir (fs.drop (i + 1))).valSlot + 1)) = y 8 + 8#64 := by
    rw [H.y8, Nat.mul_add, ← ofNat_add_ofNat, BitVec.add_assoc]
  rw [e18] at hV' heo
  have hz2 : z 2 = psp x := by rw [hz.1 2 (by decide)]; exact L.y2
  have hz9 : z 9 = s.o := by rw [hz.1 9 (by decide)]; exact L.y9
  have hz0 := hz.z0 H
  have hv := H.val C ha (k := 8) (.inr rfl)
  rw [← hz.2.1] at hv
  obtain ⟨spRW, spAl, spA, ⟨left, hl⟩, ⟨zero, hzr⟩⟩ := H.A.spec C
  have hD' := C.D.keep L.K
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  rotate_left
  · exact ⟨hv.2.1, ⟨_, hv.1⟩, hv.2.2⟩
  refine fmt_e_spec n _ _ ν os s (acc ++ out) left zero ((parseDir (fs.drop (i + 1))).width μ (y 18))
    ((parseDir (fs.drop (i + 1))).precV μ (y 18)) (by reg_simp; exact hz0) hD' L.text ?_ ?_ L.so ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ (L.room.mono (m' := eMax ((parseDir (fs.drop (i + 1))).width μ (y 18))
      ((parseDir (fs.drop (i + 1))).precV μ (y 18))) ?_) ?_
  · reg_simp; rw [hz2]; unfold SpOk psp
    rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  · reg_simp; rw [hz2]; exact C.ok.mono (by unfold psp; bv_omega)
  · reg_simp; exact hz9
  · reg_simp; rw [hz2]; exact spRW
  · reg_simp; rw [hz2]; exact spAl
  · reg_simp; rw [hz2]; exact spA
  · reg_simp; rw [hz2]; unfold Disj eStatic psp; bv_omega
  · reg_simp; rw [hz2]; exact C.stA.mono (by unfold psp; bv_omega)
  · reg_simp; rw [hz2]; exact hl
  · reg_simp; rw [hz2]; exact hzr
  · reg_simp; rw [hz2]; exact H.A.w
  · reg_simp; rw [hz2]; exact H.A.p
  · simp only [List.length_append]; omega
  intro x' ν' os' e hc hF hK ht hso hlen hfs hfds _he
  have hpost := PLoop.post C L hj hV' (e := e) (by omega) (x' := x') (fun r h1 h2 h3 => by
      rw [hc r (fun h => h1 (List.mem_append_left _ h))]
      have := notin_hClob h1; simp only [updX, this, h2, h3, false_and, if_false]; exact hz.1 r h1)
    (by rw [hc 18 (by decide)]; reg_simp; rw [hz.2.1]) (by rw [hc 23 (by decide)]; reg_simp; rw [hz.2.2])
    (hF.mono fun a h => ?_) hK ht hso hfs hfds (fun h => by
      rcases heo h with ⟨h1, h2⟩ | h
      · refine .inl (_he ⟨?_, ?_⟩)
        · reg_simp; rw [h13, h1]; decide
        · rw [← H.y8, ← hz.2.1] at h2; simpa [updF, hv.1] using h2
      · exact .inr h)
  · reg_simp; simp only [BitVec.reduceAnd, BitVec.reduceNot]
    wp_step
    exact hN _ j _ ν' os' _ hij hpost
  · unfold eFoot at h; unfold CFoot
    reg_simp at h; rw [hz2] at h
    rcases h with h | h | h | h <;> simp only [h, true_or, or_true]

/-- Bytes of `__fmt`'s frame (above `psp`) are away from the sink. -/
theorem p_frame_away (hsp : SpOk 1200 (x 2)) (hs : s.Ok (x 2)) (hf : s.fp ≠ 0 → FilePtr s.fp) :
    s.Away (psp x) 128 (psp x) := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  exact Sink.away_stack hs hf (by unfold psp; bv_omega) (by unfold psp; bv_omega)

set_option maxHeartbeats 16000000 in
/-- `%c`: store the low byte of the value at `sp + 7`, `field` it. -/
theorem pB_c390 (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {j : Nat}
    (H : PH x s μ os0 fs acc m y ν os i out j)
    (hc : (parseDir (fs.drop (i + 1))).conv = 99)
    (z : Nat → BitVec 64) (hz : LdRegs y z (x 11) j) (hN : HK n f x s μ os0 fs acc m i) :
    Wp n ⟨&__fmt+0x5f8#64, z, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have L := H.A.L
  have hj := H.hj; have hij := H.hij
  have ha : (parseDir (fs.drop (i + 1))).hasArg = true := by simp [Dir.hasArg, hc]
  obtain ⟨b, m', hm, hDO, hV', heo⟩ := H.dir
  have hb := hDO.2.2.2.1 hc
  have hne : (parseDir (fs.drop (i + 1))).conv ≠ 101 := by rw [hc]; decide
  rw [dirArg_nargs ha] at hV' heo
  have e18 : y 18 + BitVec.ofNat 64 (8 * ((parseDir (fs.drop (i + 1))).valSlot + 1)) = y 8 + 8#64 := by
    rw [H.y8, Nat.mul_add, ← ofNat_add_ofNat, BitVec.add_assoc]
  rw [e18] at hV' heo
  have hz2 : z 2 = psp x := by rw [hz.1 2 (by decide)]; exact L.y2
  have hz9 : z 9 = s.o := by rw [hz.1 9 (by decide)]; exact L.y9
  have hz0 := hz.z0 H
  have hv := H.val C ha (k := 4) (.inl rfl)
  rw [← hz.2.1] at hv
  obtain ⟨spRW, spAl, spA, ⟨left, hl⟩, ⟨zero, hzr⟩⟩ := H.A.spec C
  have hD' := C.D.keep L.K; unfold dataLo dataLen at hD'
  have hOl := L.so.1.1.1.lt
  have hf : s.fp ≠ 0 → FilePtr s.fp := fun h0 => (L.so.1.2.2.1 h0).1
  have hfa := p_frame_away C.sp C.ok hf
  have hzb : &__libc_stack + 1072 ≤ (z 2).toNat ∧ (z 2).toNat + 128 ≤ (x 2).toNat ∧ (z 2).toNat % 16 = 0 := by
    rw [hz2]; unfold psp; bv_omega
  have hfr : RW ν (z 2) 128 := by rw [hz2]; exact hD'.sub (by unfold psp; bv_omega) (by unfold psp; bv_omega)
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  wps hfr; wps hfr; wp_step
  rotate_left
  · exact ⟨hv.2.1, ⟨_, hv.1⟩, hv.2.2⟩
  mem_let ν2
  have hF2 : Frame ν ν2 (fun a => InR (psp x) 8 a ∨ InR (pspec x + 4#64) 4 a) := by
    refine Frame.trans (frame_store _ _ _ ?_) (frame_store _ _ _ ?_) <;>
      (intro a h; simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega)
  have hK2 : KeepPerm ν ν2 := (keepPerm_store _ _ _ _).trans (keepPerm_store _ _ _ _)
  have hin : ∀ a, (InR (psp x) 8 a ∨ InR (pspec x + 4#64) 4 a) → InR (psp x) 128 a := by
    intro a h; rcases h with h | h <;> unfold InR at * <;> bv_omega
  have hso2 : SinkOk ν2 os s (acc ++ out) := L.so.frame' hF2 hK2 fun a ha =>
    let h := hfa.keep (by unfold psp; bv_omega) hOl hf (hin a ha); ⟨h.1, h.2.1⟩
  have ht2 : textSegment.loaded ν2 := Frame.text L.text hF2 fun a h => by
    rcases h with h | h <;> unfold InR at h <;> bv_omega
  refine field_spec n _ f ν2 os s (acc ++ out) left 0#32 ((parseDir (fs.drop (i + 1))).width μ (y 18))
    [] 0 [BitVec.extractLsb' 0 8 (BitVec.signExtend 64 ((ν.load (z 8) 4).getD 0))]
    (by reg_simp; exact hz0) (RW.keep hK2 (C.D.keep L.K)) ht2 ?_ ?_ hso2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ (by simp) (L.room.mono ?_) ?_
  · reg_simp; rw [hz2]; unfold SpOk psp
    rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  · reg_simp; rw [hz2]; exact C.ok.mono (by unfold psp; bv_omega)
  · reg_simp; exact hz9
  · reg_simp; rw [hz2]; exact RW.keep hK2 spRW
  · reg_simp; rw [hz2]; exact spAl
  · reg_simp; rw [hz2]; exact spA
  · reg_simp; rw [hz2]; exact hF2.load hl (fun i hi h => by rcases h with h | h <;> unfold InR at h <;> bv_omega)
  · reg_simp; simp only [ν2]
    exact load_store_eq _ (by bv_omega)
      ((keepPerm_store _ _ _ _).can (hfr.sub (b := z 2 + 12#64) (m := 4) (by bv_omega) (by bv_omega)).2.1)
  · reg_simp; rw [hz2]; exact hF2.load H.A.w (fun i hi h => by rcases h with h | h <;> unfold InR at h <;> bv_omega)
  · reg_simp; exact ⟨by unfold DataRange; decide, ⟨by decide, fun i hi => absurd hi (by simp)⟩,
      fun i hi => absurd hi (by simp)⟩
  · reg_simp; refine ⟨by unfold AboveSp; left; decide, .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl⟩
  · reg_simp; rfl
  · reg_simp; rfl
  · reg_simp
    refine ⟨(hfr.sub (b := z 2 + 7#64) (m := 1) (by bv_omega) (by bv_omega)).1,
      hK2.can (hfr.sub (b := z 2 + 7#64) (m := 1) (by bv_omega) (by bv_omega)).2.1, fun i hi => ?_⟩
    have : i = 0 := by simpa using hi
    subst this; simp only [ν2]
    mem_simp hfr
    rfl
  · reg_simp; rw [hz2]
    exact (Sink.away_stack C.ok hf (a := psp x + 7#64) (n := 1) (by unfold psp; bv_omega)
      (by unfold psp; bv_omega)).mono (by unfold psp; bv_omega)
  · reg_simp; rfl
  · rw [fieldOut_length]; simp only [List.length_append, List.length_nil, List.length_cons]; omega
  intro x' ν' os' hc hF hK ht hso hfs hfds
  have hpost := PLoop.post C L hj hV' (e := fieldOut left 0#32 ((parseDir (fs.drop (i + 1))).width μ (y 18))
      [] 0 [BitVec.extractLsb' 0 8 (BitVec.signExtend 64 ((ν.load (z 8) 4).getD 0))])
    (by rw [fieldOut_length]; simp only [List.length_nil, List.length_cons]; omega) (x' := x')
    (fun r h1 h2 h3 => by
      rw [hc r (fun h => h1 (List.mem_append_left _ h))]
      have := notin_hClob h1; simp only [updX, this, h2, h3, false_and, if_false]; exact hz.1 r h1)
    (by rw [hc 18 (by decide)]; reg_simp; rw [hz.2.1]) (by rw [hc 23 (by decide)]; reg_simp; rw [hz.2.2])
    ((hF2.mono fun a h => ?_).trans (hF.mono fun a h => ?_)) (hK2.trans hK) ht hso hfs hfds
    (eo_pass hne heo)
  · reg_simp; simp only [BitVec.reduceAnd, BitVec.reduceNot]
    wp_step
    exact hN j _ ν' os' _ hij hpost
  · unfold CFoot; rcases h with h | h <;> simp only [h, true_or, or_true]
  · unfold fieldBig at h; unfold CFoot
    reg_simp at h; rw [hz2] at h
    rcases h with h | h
    · left; unfold InR psp at *; bv_omega
    · exact .inr (.inl h)

/-! ## `%s` -/

/-- The string scanned by `%s`'s length loop: `N` nonzero bytes at `a`, then (unless the
precision `p` stops the scan first) a NUL. -/
def SAcc (ν : Mem) (a : Addr) (N : Nat) (p : BitVec 32) : Prop :=
  (¬ p.slt 0 → N ≤ p.toNat) ∧
  (∀ i < N, DataAddr (a + BitVec.ofNat 64 i) 1 ∧ ν.readable (a + BitVec.ofNat 64 i) 1 ∧
    ∃ c, ν.load (a + BitVec.ofNat 64 i) 1 = some c ∧ c ≠ 0) ∧
  ((p.slt 0 ∨ N < p.toNat) → DataAddr (a + BitVec.ofNat 64 N) 1 ∧ ν.readable (a + BitVec.ofNat 64 N) 1 ∧
    ν.load (a + BitVec.ofNat 64 N) 1 = some 0)

/-- The continuation of the length loop: at `c370` with `a6 = N`. -/
def SK (n : Nat) (f : Nat → BitVec 64) (ν : Mem) (os : OS) (N : Nat) (z : Nat → BitVec 64) : Prop :=
  ∀ z', Clobbers z z' [13, 16] → z' 16 = BitVec.ofNat 64 N → Wp n ⟨&__fmt+0x5d8#64, z', f, ν, os⟩

theorem SK.step {n : Nat} {f : Nat → BitVec 64} {ν : Mem} {os : OS} {N : Nat} {z z₁ : Nat → BitVec 64}
    (k : SK n f ν os N z) (h : Clobbers z z₁ [13, 16]) : SK n f ν os N z₁ :=
  fun z' h' h16 => k z' (h.trans h') h16

set_option maxHeartbeats 4000000 in
/-- The unbounded loop (`p < 0`) at `c344`. -/
theorem s_loopU (n : Nat) (f : Nat → BitVec 64) (ν : Mem) (os : OS) (a : Addr) (N : Nat) (p : BitVec 32)
    (hp : p.slt 0) (S : SAcc ν a N p) :
    ∀ d k (z : Nat → BitVec 64), N - k = d → k ≤ N → z 0 = 0 → z 15 = a → z 16 = BitVec.ofNat 64 k →
      z 14 = BitVec.signExtend 64 p → SK n f ν os N z → Wp n ⟨&__fmt+0x5ac#64, z, f, ν, os⟩ := by
  intro d
  induction d with
  | zero =>
    intro k z hd hk hz0 h15 h16 h14 K
    have hkN : k = N := by omega
    subst hkN
    obtain ⟨hA, hR, hL⟩ := S.2.2 (.inl hp)
    wp_step; wp_step
    rotate_left
    · rw [h15, h16]; exact ⟨hA, ⟨_, hL⟩, hR⟩
    rw [h15, h16, hL]; simp only [Option.getD_some]
    wp_step
    rw [if_pos (by decide)]
    exact K _ (by clobbers) (by reg_simp; exact h16)
  | succ d ih =>
    intro k z hd hk hz0 h15 h16 h14 K
    have hkN : k < N := by omega
    obtain ⟨hA, hR, c, hL, hc⟩ := S.2.1 k hkN
    wp_step; wp_step
    rotate_left
    · rw [h15, h16]; exact ⟨hA, ⟨_, hL⟩, hR⟩
    rw [h15, h16, hL]; simp only [Option.getD_some]
    wp_step
    rw [if_neg (by rw [setWidth_byte_eq_zero]; exact hc)]
    wp_step; wp_step
    rw [if_pos (by rw [h14]; bv_decide)]
    refine ih (k + 1) _ (by omega) (by omega) (by reg_simp; exact hz0) (by reg_simp; exact h15)
      (by reg_simp; rw [h16, ofNat_add_one]) (by reg_simp; exact h14) (K.step (by clobbers))

theorem sext32_nonneg (p : BitVec 32) (hp : ¬ p.slt 0) : (BitVec.signExtend 64 p).toNat = p.toNat := by
  have : BitVec.signExtend 64 p = BitVec.setWidth 64 p := by bv_decide
  rw [this, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := p.isLt; omega)

theorem p_lt_2_31 (p : BitVec 32) (hp : ¬ p.slt 0) : p.toNat < 2 ^ 31 := by
  have : p < 0x80000000#32 := by bv_decide
  exact this

set_option maxHeartbeats 4000000 in
/-- The bounded loop (`p ≥ 0`) at `c35c`. -/
theorem s_loopB (n : Nat) (f : Nat → BitVec 64) (ν : Mem) (os : OS) (a : Addr) (N : Nat) (p : BitVec 32)
    (hp : ¬ p.slt 0) (S : SAcc ν a N p) :
    ∀ d k (z : Nat → BitVec 64), N - k = d → k ≤ N → k < p.toNat → z 0 = 0 → z 15 = a →
      z 16 = BitVec.ofNat 64 k →
      z 14 = BitVec.signExtend 64 p → SK n f ν os N z → Wp n ⟨&__fmt+0x5c4#64, z, f, ν, os⟩ := by
  have hpN := S.1 hp
  have hp31 := p_lt_2_31 p hp
  have hsx := sext32_nonneg p hp
  intro d
  induction d with
  | zero =>
    intro k z hd hk hkp hz0 h15 h16 h14 K
    have hkN : k = N := by omega
    subst hkN
    obtain ⟨hA, hR, hL⟩ := S.2.2 (.inr hkp)
    wp_step; wp_step
    rotate_left
    · rw [h15, h16]; exact ⟨hA, ⟨_, hL⟩, hR⟩
    rw [h15, h16, hL]; simp only [Option.getD_some]
    wp_step
    rw [if_pos (by decide)]
    exact K _ (by clobbers) (by reg_simp; exact h16)
  | succ d ih =>
    intro k z hd hk hkp hz0 h15 h16 h14 K
    have hkN : k < N := by omega
    obtain ⟨hA, hR, c, hL, hc⟩ := S.2.1 k hkN
    wp_step; wp_step
    rotate_left
    · rw [h15, h16]; exact ⟨hA, ⟨_, hL⟩, hR⟩
    rw [h15, h16, hL]; simp only [Option.getD_some]
    wp_step
    rw [if_neg (by rw [setWidth_byte_eq_zero]; exact hc)]
    wp_step; wp_step
    by_cases hk1 : k + 1 < p.toNat
    · rw [if_pos (by
        rw [BitVec.lt_def, h14, h16, hsx, BitVec.toNat_add, BitVec.toNat_ofNat]
        simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (a := k) (by omega)]
        rw [Nat.mod_eq_of_lt (by omega)]; exact hk1)]
      exact ih (k + 1) _ (by omega) (by omega) hk1 (by reg_simp; exact hz0) (by reg_simp; exact h15)
        (by reg_simp; rw [h16, ofNat_add_one]) (by reg_simp; exact h14) (K.step (by clobbers))
    · rw [if_neg (by
        rw [BitVec.lt_def, h14, h16, hsx, BitVec.toNat_add, BitVec.toNat_ofNat]
        simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (a := k) (by omega)]
        rw [Nat.mod_eq_of_lt (by omega)]; exact hk1)]
      have : N = k + 1 := by omega
      subst this
      exact K _ (by clobbers) (by reg_simp; rw [h16, ofNat_add_one])

set_option maxHeartbeats 4000000 in
/-- The length computation from `c340` with `a6 = 0`. -/
theorem s_len (n : Nat) (f : Nat → BitVec 64) (ν : Mem) (os : OS) (a : Addr) (N : Nat) (p : BitVec 32)
    (S : SAcc ν a N p) (z : Nat → BitVec 64) (hz0 : z 0 = 0) (h15 : z 15 = a) (h16 : z 16 = 0)
    (h14 : z 14 = BitVec.signExtend 64 p) (K : SK n f ν os N z) :
    Wp n ⟨&__fmt+0x5a8#64, z, f, ν, os⟩ := by
  wp_step
  by_cases hp : p.slt 0
  · rw [if_neg (by rw [h14]; bv_decide)]
    exact s_loopU n f ν os a N p hp S N 0 z (by omega) (by omega) hz0 h15 (by rw [h16]; rfl) h14 K
  · rw [if_pos (by rw [h14]; bv_decide)]
    have hpN := S.1 hp
    have hsx := sext32_nonneg p hp
    wp_step
    by_cases h0 : p.toNat = 0
    · rw [if_pos (by rw [BitVec.lt_def, h14, hsx]; simp [h0])]
      have : N = 0 := by omega
      subst this
      exact K z (fun _ _ => rfl) h16
    · rw [if_neg (by rw [BitVec.lt_def, h14, hsx]; simp; omega)]
      exact s_loopB n f ν os a N p hp S N 0 z (by omega) (by omega) (by omega) hz0 h15 (by rw [h16]; rfl)
        h14 K

theorem load_byte_eq {μ : Mem} {a : Addr} {c : Cell} (h : μ a = some c) : μ.load a 1 = some c.val := by
  obtain ⟨v, hv⟩ := load_one_some h
  have := load_one h; rw [hv] at this; simp only [Option.getD_some] at this
  rw [hv]; congr 1
  apply BitVec.eq_of_toNat_eq
  have h' := congrArg BitVec.toNat this
  simp only [BitVec.toNat_setWidth] at h'
  have h1 := v.isLt; have h2 := c.val.isLt
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'

theorem rodata_ld {μ : Mem} (hs : textSegment.loaded μ) (j : Nat) (hj : j < 18560) {a : Addr}
    (ha : a = &_etext#64 + BitVec.ofNat 64 j) : μ.load a 1 = some (postText.getD j 0) := by
  rw [ha]; exact load_byte_eq (rodata_byte hs j hj)

theorem bytes_of {ν : Mem} {a : Addr} {N : Nat} (h1 : DataRange a N) (h2 : ν.readable a N) :
    ∃ bs : List Byte, bs.length = N ∧ Bytes ν a bs := by
  refine ⟨List.ofFn (n := N) fun i => (ν.load (a + BitVec.ofNat 64 i.1) 1).getD 0, by simp,
    by simpa using h1, by simpa using h2, ?_⟩
  intro i hi
  simp only [List.length_ofFn] at hi
  obtain ⟨c, hc, -⟩ := h2.2 i hi
  obtain ⟨v, hv⟩ := load_one_some hc
  rw [hv]; simp [List.getD_eq_getElem?_getD, hi, hv]

theorem rodata_away {ν : Mem} {os : OS} {s : Sink} {acc : List Byte} (hso : SinkOk ν os s acc)
    (ht : textSegment.loaded ν) {a : Addr} {n : Nat} (sp : Addr)
    (h1 : &_etext ≤ a.toNat) (h2 : a.toNat + n ≤ &_etext + 18560) : s.Away a n sp := by
  have hf : s.fp ≠ 0 → FilePtr s.fp := fun h0 => (hso.1.2.2.1 h0).1
  refine ⟨Or.inl (by omega), rodata_disj ht h1 h2 hso.1.1.2.2, fun h0 => ?_,
    fun h0 => rodata_disj ht h1 h2 ((hso.1.2.2.2 h0).2.2.1.2.2)⟩
  have := hf h0; unfold FilePtr at this; unfold Disj; omega

theorem StrOk.sacc (C : PCtx x s μ fs) (L : PLoop x s μ os0 fs acc m y ν os i out) {v : Addr}
    {p : BitVec 32} {N : Nat} (h : StrOk s μ (x 2) v p N) : SAcc ν v N p := by
  have hOl := L.so.1.1.1.lt
  have hf : s.fp ≠ 0 → FilePtr s.fp := fun h0 => (L.so.1.2.2.1 h0).1
  have hB0 : s.fp = 0 → s.buf.toNat + s.lim < 2 ^ 64 := fun h0 => (L.so.1.2.2.2 h0).2.2.1.1.lt
  refine ⟨h.1, fun i hi => ?_, fun hp => ?_⟩
  · have hl := h.2.1.1.lt
    have hA := h.2.1.access L.K (b := v + BitVec.ofNat 64 i) (m := 1) (by bv_omega) (by bv_omega)
      ⟨by omega, by omega⟩ (by bv_decide)
    obtain ⟨c, hc, -⟩ := h.2.1.2.1.2 i hi
    obtain ⟨w, hw⟩ := load_one_some hc
    exact ⟨hA.1, hA.2, w, h.2.1.load C.sp hOl hf hB0 L.F (j := i) (m := 1) (by omega) hw,
      fun h0 => h.2.2.1 i hi (h0 ▸ hw)⟩
  · obtain ⟨hR, h0⟩ := h.2.2.2 hp
    have hl := hR.1.lt
    have hA := hR.access L.K (b := v + BitVec.ofNat 64 N) (m := 1) (by bv_omega) (by bv_omega)
      ⟨by omega, by omega⟩ (by bv_decide)
    exact ⟨hA.1, hA.2, hR.load C.sp hOl hf hB0 L.F (j := N) (m := 1) (by omega) h0⟩

set_option maxHeartbeats 8000000 in
/-- `c370`: `field(o, spec, "", 0, 0, a5, a6)` and back to the loop. -/
theorem s_tail (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {j : Nat}
    (H : PH x s μ os0 fs acc m y ν os i out j) {b m' : Nat} (hm : out.length + b + m' ≤ m)
    (hV' : FmtV s μ (x 2) (fs.drop j) (y 8 + 8#64) m')
    (heo : EOb μ (fs.drop i) (y 18) → EOb μ (fs.drop j) (y 8 + 8#64))
    (z : Nat → BitVec 64) (hzc : ∀ r, r ∉ hClob → r ≠ 18 → r ≠ 23 → z r = y r)
    (h18 : z 18 = y 8 + 8#64) (h23 : z 23 = x 11 + BitVec.ofNat 64 j) (h12 : z 12 = &"%sw"#64)
    (a : Addr) (body : List Byte) (h15 : z 15 = a) (h16 : z 16 = BitVec.ofNat 64 body.length)
    (hB : Bytes ν a body) (hA : s.Away a body.length (x 2))
    (hb : max ((parseDir (fs.drop (i + 1))).width μ (y 18)).toNat body.length ≤ b)
    (hN : HK n f x s μ os0 fs acc m i) :
    Wp n ⟨&__fmt+0x5d8#64, z, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have L := H.A.L
  have hj := H.hj; have hij := H.hij
  have hz2 : z 2 = psp x := by rw [hzc 2 (by decide) (by decide) (by decide)]; exact L.y2
  have hz9 : z 9 = s.o := by rw [hzc 9 (by decide) (by decide) (by decide)]; exact L.y9
  have hz0 : z 0 = 0 := by rw [hzc 0 (by decide) (by decide) (by decide)]; exact L.y0
  obtain ⟨spRW, spAl, spA, ⟨left, hl⟩, ⟨zero, hzr⟩⟩ := H.A.spec C
  have hD' := C.D.keep L.K; unfold dataLo dataLen at hD'
  have hOl := L.so.1.1.1.lt
  have hf : s.fp ≠ 0 → FilePtr s.fp := fun h0 => (L.so.1.2.2.1 h0).1
  have hfa := p_frame_away C.sp C.ok hf
  have hzb : &__libc_stack + 1072 ≤ (z 2).toNat ∧ (z 2).toNat + 128 ≤ (x 2).toNat ∧ (z 2).toNat % 16 = 0 := by
    rw [hz2]; unfold psp; bv_omega
  have hfr : RW ν (z 2) 128 := by rw [hz2]; exact hD'.sub (by unfold psp; bv_omega) (by unfold psp; bv_omega)
  have hBl := hB.1.lt
  have hAs := hA.1; unfold AboveSp at hAs
  wp_step; wp_step; wp_step; wp_step; wp_step
  wps hfr; wp_step
  mem_let ν2
  have hF2 : Frame ν ν2 (fun a => InR (pspec x + 4#64) 4 a) := by
    refine frame_store _ _ _ ?_
    intro a h; simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega
  have hK2 : KeepPerm ν ν2 := keepPerm_store _ _ _ _
  have hso2 : SinkOk ν2 os s (acc ++ out) := L.so.frame' hF2 hK2 fun a ha =>
    let h := hfa.keep (by unfold psp; bv_omega) hOl hf (by unfold InR at *; bv_omega); ⟨h.1, h.2.1⟩
  have ht2 : textSegment.loaded ν2 := Frame.text L.text hF2 fun a h => by
    unfold InR at h; bv_omega
  refine field_spec n _ f ν2 os s (acc ++ out) left 0#32 ((parseDir (fs.drop (i + 1))).width μ (y 18))
    [] 0 body
    (by reg_simp; exact hz0) (RW.keep hK2 (C.D.keep L.K)) ht2 ?_ ?_ hso2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ (by simp only [List.length_nil]; omega) (L.room.mono ?_) ?_
  · reg_simp; rw [hz2]; unfold SpOk psp
    rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  · reg_simp; rw [hz2]; exact C.ok.mono (by unfold psp; bv_omega)
  · reg_simp; exact hz9
  · reg_simp; rw [hz2]; exact RW.keep hK2 spRW
  · reg_simp; rw [hz2]; exact spAl
  · reg_simp; rw [hz2]; exact spA
  · reg_simp; rw [hz2]; exact hF2.load hl (fun i hi h => by unfold InR at h; bv_omega)
  · reg_simp; simp only [ν2]
    exact load_store_eq _ (by bv_omega)
      (hfr.sub (b := z 2 + 12#64) (m := 4) (by bv_omega) (by bv_omega)).2.1
  · reg_simp; rw [hz2]; exact hF2.load H.A.w (fun i hi h => by unfold InR at h; bv_omega)
  · reg_simp; exact ⟨by unfold DataRange; decide, ⟨by decide, fun i hi => absurd hi (by simp)⟩,
      fun i hi => absurd hi (by simp)⟩
  · reg_simp; exact ⟨by unfold AboveSp; left; decide, .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl⟩
  · reg_simp; rfl
  · reg_simp; rfl
  · reg_simp; rw [h15]
    exact hB.frame hF2 hK2 fun i hi h => by unfold InR at h; bv_omega
  · reg_simp; rw [h15, hz2]; exact hA.mono (by unfold psp; bv_omega)
  · reg_simp; exact h16
  · rw [fieldOut_length]; simp only [List.length_append, List.length_nil]; omega
  intro x' ν' os' hc hF hK ht hso hfs hfds
  have hpost := PLoop.post C L hj hV' (e := fieldOut left 0#32 ((parseDir (fs.drop (i + 1))).width μ (y 18))
      [] 0 body)
    (by rw [fieldOut_length]; simp only [List.length_nil]; omega) (x' := x')
    (fun r h1 h2 h3 => by
      rw [hc r (fun h => h1 (List.mem_append_left _ h))]
      have := notin_hClob h1; simp only [updX, this, h2, h3, false_and, if_false]; exact hzc r h1 h2 h3)
    (by rw [hc 18 (by decide)]; reg_simp; exact h18) (by rw [hc 23 (by decide)]; reg_simp; exact h23)
    ((hF2.mono fun a h => ?_).trans (hF.mono fun a h => ?_)) (hK2.trans hK) ht hso hfs hfds
    (fun h => .inr (heo h))
  · reg_simp; simp only [BitVec.reduceAnd, BitVec.reduceNot]
    wp_step
    exact hN j _ ν' os' _ hij hpost
  · unfold CFoot; simp only [h, true_or, or_true]
  · unfold fieldBig at h; unfold CFoot
    reg_simp at h; rw [hz2] at h
    rcases h with h | h
    · left; unfold InR psp at *; bv_omega
    · exact .inr (.inl h)

theorem null_bytes : ∀ i < 6, postText.getD (5028 + i) 0 ≠ 0 := by decide +kernel
theorem null_nul : postText.getD 5034 0 = 0 := by decide +kernel
theorem empty_nul : postText.getD 2060 0 = 0 := by decide +kernel

set_option maxHeartbeats 16000000 in
/-- `c324`, `%s`: the length scan (`"(null)"` or `""` for `NULL`) and `field`. -/
theorem pB_c324 (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {j : Nat}
    (H : PH x s μ os0 fs acc m y ν os i out j)
    (hc : (parseDir (fs.drop (i + 1))).conv = 115)
    (z : Nat → BitVec 64) (hz : LdRegs y z (x 11) j) (hN : HK n f x s μ os0 fs acc m i) :
    Wp n ⟨&__fmt+0x58c#64, z, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have L := H.A.L
  have ht := L.text
  have ha : (parseDir (fs.drop (i + 1))).hasArg = true := by simp [Dir.hasArg, hc]
  obtain ⟨b, m', hm, hDO, hV', heo⟩ := H.dir
  obtain ⟨nS, hS1, hS0, hSb⟩ := hDO.2.2.2.2.1 hc
  have hne : (parseDir (fs.drop (i + 1))).conv ≠ 101 := by rw [hc]; decide
  rw [← H.y8] at hS1 hS0
  rw [dirArg_nargs ha] at hV' heo
  have e18 : y 18 + BitVec.ofNat 64 (8 * ((parseDir (fs.drop (i + 1))).valSlot + 1)) = y 8 + 8#64 := by
    rw [H.y8, Nat.mul_add, ← ofNat_add_ofNat, BitVec.add_assoc]
  rw [e18] at hV' heo
  have hz2 : z 2 = psp x := by rw [hz.1 2 (by decide)]; exact L.y2
  have hz0 := hz.z0 H
  have hv := H.val C ha (k := 8) (.inr rfl)
  rw [← hz.2.1] at hv
  have hD' := C.D.keep L.K; unfold dataLo dataLen at hD'
  have hzb : &__libc_stack + 1072 ≤ (z 2).toNat ∧ (z 2).toNat + 128 ≤ (x 2).toNat ∧ (z 2).toNat % 16 = 0 := by
    rw [hz2]; unfold psp; bv_omega
  have hfr : RW ν (z 2) 128 := by rw [hz2]; exact hD'.sub (by unfold psp; bv_omega) (by unfold psp; bv_omega)
  have hp4 : ν.load (z 2 + 24#64) 4 = some ((parseDir (fs.drop (i + 1))).precV μ (y 18)) := by
    rw [hz2, show psp x + 24#64 = pspec x + 16#64 by unfold pspec; bv_omega]; exact H.A.p
  have hpA := hfr.access (b := z 2 + 24#64) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩
    (by bvo)
  generalize hP : (parseDir (fs.drop (i + 1))).precV μ (y 18) = p at hp4 hS1
  wp_step; wp_step; wp_step
  all_goals first | exact ⟨hv.2.1, ⟨_, hv.1⟩, hv.2.2⟩ | exact ⟨hpA.1, ⟨_, hp4⟩, hpA.2.1⟩ | skip
  rw [hv.1, hp4]; simp only [Option.getD_some]
  rw [hz.2.1]
  wp_step; wp_step; wp_step
  by_cases hv0 : (μ.load (y 8) 8).getD 0 = 0
  · rw [if_pos hv0]
    have hn6 := hS0 hv0
    wp_step; wp_step; wp_step
    have hzc : ∀ z' : Nat → BitVec 64, Clobbers z z' [13, 16] → ∀ r, r ∉ hClob → r ≠ 18 → r ≠ 23 →
        z' r = updX (updX (updX (updX (updX (updX (updX z 15 0) 14 0) 23 0) 18 0) 12 0) 13 0) 15 0 r → z' r = y r := by
      intro z' _ r h1 h2 h3 e; have := notin_hClob h1
      rw [e]; simp only [updX, this, h2, h3, false_and, if_false]; exact hz.1 r h1
    by_cases hq : 5#64 < BitVec.signExtend 64 p
    · rw [if_neg (by simp [hq])]
      wp_step; wp_step; wp_step; wp_step
      have SA : SAcc ν &"(null)"#64 6 p := by
        refine ⟨fun hp => ?_, fun i hi => ?_, fun _ => ?_⟩
        · have : 6#32 ≤ p := by bv_decide
          have := BitVec.le_def.mp this; simpa using this
        · obtain ⟨h1, -, h3⟩ := rodata_access ht (a := &"(null)"#64 + BitVec.ofNat 64 i) (by bv_omega)
            (by bv_omega)
          exact ⟨h1, h3, _, rodata_ld ht (5028 + i) (by omega) (by bv_omega), null_bytes i hi⟩
        · obtain ⟨h1, -, h3⟩ := rodata_access ht (a := &"(null)"#64 + BitVec.ofNat 64 6) (by decide)
            (by decide)
          exact ⟨h1, h3, null_nul ▸ rodata_ld ht 5034 (by omega) (by decide)⟩
      obtain ⟨bs, hbl, hbB⟩ := rodata_bytes ht &"(null)"#64 6 (by decide) (by decide)
      refine s_len n f ν os _ 6 p SA _ (by reg_simp; exact hz0) (by reg_simp) (by reg_simp) (by reg_simp) ?_
      intro z' hcl h16
      refine s_tail n f C H hm hV' (fun h => (heo h).elim (fun h' => absurd h'.1 hne) id) z' ?_ ?_ ?_ ?_ _ bs ?_ (by rw [hbl]; exact h16) hbB
        (by rw [hbl]; exact rodata_away L.so ht _ (by decide) (by decide)) (by rw [hbl]; omega) hN
      · intro r h1 h2 h3; have := notin_hClob h1
        rw [hcl r (by simp [this])]; simp only [updX, this, h2, h3, false_and, if_false]; exact hz.1 r h1
      · rw [hcl 18 (by decide)]; reg_simp; rw [hz.2.1]
      · rw [hcl 23 (by decide)]; reg_simp; exact hz.2.2
      · rw [hcl 12 (by decide)]; reg_simp
      · rw [hcl 15 (by decide)]; reg_simp
    · rw [if_pos (by simp [hq])]
      wp_step
      have SA : SAcc ν &"    %4x:  %08x  "+0x10#64 0 p := by
        refine ⟨fun _ => Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ => ?_⟩
        obtain ⟨h1, -, h3⟩ := rodata_access ht (a := &"    %4x:  %08x  "+0x10#64 + BitVec.ofNat 64 0) (by decide)
          (by decide)
        exact ⟨h1, h3, empty_nul ▸ rodata_ld ht 2060 (by omega) (by decide)⟩
      refine s_len n f ν os _ 0 p SA _ (by reg_simp; exact hz0) (by reg_simp) (by reg_simp) (by reg_simp) ?_
      intro z' hcl h16
      refine s_tail n f C H hm hV' (fun h => (heo h).elim (fun h' => absurd h'.1 hne) id) z' ?_ ?_ ?_ ?_ &"    %4x:  %08x  "+0x10#64 [] ?_ (by rw [h16]; rfl)
        ⟨by unfold DataRange; decide, ⟨by decide, fun i hi => absurd hi (by simp)⟩,
          fun i hi => absurd hi (by simp)⟩
        ⟨by unfold AboveSp; left; decide, .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl⟩
        (by simp only [List.length_nil]; omega) hN
      · intro r h1 h2 h3; have := notin_hClob h1
        rw [hcl r (by simp [this])]; simp only [updX, this, h2, h3, false_and, if_false]; exact hz.1 r h1
      · rw [hcl 18 (by decide)]; reg_simp; rw [hz.2.1]
      · rw [hcl 23 (by decide)]; reg_simp; exact hz.2.2
      · rw [hcl 12 (by decide)]; reg_simp
      · rw [hcl 15 (by decide)]; reg_simp
  · rw [if_neg hv0]
    have Sk := hS1 hv0
    have SA := StrOk.sacc C L Sk
    obtain ⟨bs, hbl, hbB⟩ := bytes_of Sk.2.1.1 (L.K.can Sk.2.1.2.1)
    wp_step
    refine s_len n f ν os _ nS p SA _ (by reg_simp; exact hz0) (by reg_simp) (by reg_simp) (by reg_simp) ?_
    intro z' hcl h16
    refine s_tail n f C H hm hV' (fun h => (heo h).elim (fun h' => absurd h'.1 hne) id) z' ?_ ?_ ?_ ?_ _ bs ?_ (by rw [hbl]; exact h16) hbB
      (by rw [hbl]; exact Sk.2.1.2.2.1) (by rw [hbl]; exact hSb) hN
    · intro r h1 h2 h3; have := notin_hClob h1
      rw [hcl r (by simp [this])]; simp only [updX, this, h2, h3, false_and, if_false]; exact hz.1 r h1
    · rw [hcl 18 (by decide)]; reg_simp; rw [hz.2.1]
    · rw [hcl 23 (by decide)]; reg_simp; exact hz.2.2
    · rw [hcl 12 (by decide)]; reg_simp
    · rw [hcl 15 (by decide)]; reg_simp

end

end JuicySteak.Image
