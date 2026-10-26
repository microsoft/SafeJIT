import JuicySteak.Prog.FmtDir
namespace JuicySteak.Image
open JuicySteak.Proc Mem

/-! # `__fmt`: the conversions

From `bf24` (the spec parsed) the dispatch on the length modifier and the conversion calls a
handler (`fmt_int`, `fmt_e`, `field`, `out`), which returns to the loop head `be2c`. -/

/-- What a handler's callee may write (with `sp = psp`, `spec = pspec`). -/
def CFoot (x : Nat → BitVec 64) (s : Sink) (a : Addr) : Prop :=
  InR (psp x - 1072#64) 1072 a ∨ s.foot a ∨ InR (pspec x + 4#64) 4 a ∨ InR eStatic 1300 a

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
    (hso : SinkOk ν' os' s (acc ++ out ++ e)) (hfs : os'.fs = os.fs) (hfds : os'.fds = os.fds) :
    PLoop x s μ os0 fs acc m x' ν' os' j (out ++ e) := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp'
  have hOl := L.so.1.1.1.lt
  have hf : s.fp ≠ 0 → FilePtr s.fp := fun h0 => (L.so.1.2.2.1 h0).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hj, L.F.trans (hF.mono fun a h => ?_), L.K.trans hK, ht,
    p_sv_keep C.sp L.sv hF fun a h h1 h2 => ?_, by rw [← List.append_assoc]; exact hso,
    ⟨mr', by rw [h18]; exact hV, by simp only [List.length_append]; omega⟩, L.room, hfs.trans L.fs,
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
    rcases h with h | h | h | h
    · left; unfold InR psp at *; bv_omega
    · exact .inr (.inl h)
    · left; unfold InR pspec psp at *; bv_omega
    · exact .inr (.inr h)
  · unfold CFoot at h
    rcases h with h | h | h | h
    · unfold InR psp at *; bv_omega
    · exact (p_hi_nf C.sp C.ok hf hOl h1 h2).1 h
    · unfold InR pspec psp at *; bv_omega
    · exact (p_hi_nf C.sp C.ok hf hOl h1 h2).2 h

/-- The loop continuation after a directive at `i`. -/
def HK (n : Nat) (f x : Nat → BitVec 64) (s : Sink) (μ : Mem) (os0 : OS) (fs acc : List Byte) (m i : Nat) : Prop :=
  ∀ j (y' : Nat → BitVec 64) ν' os' out', i < j → PLoop x s μ os0 fs acc m y' ν' os' j out' →
    Wp n ⟨0x4000be2c#64, y', f, ν', os'⟩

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
    FmtV s μ (x 2) (fs.drop j) (y 18 + BitVec.ofNat 64 (8 * (parseDir (fs.drop (i + 1))).nargs)) m' := by
  obtain ⟨mr, hV, hm⟩ := H.A.L.V
  rw [drop_getD H.hi, H.h37] at hV
  obtain ⟨b, m', rfl, hDO, hV'⟩ := hV.dir_inv
  exact ⟨b, m', by omega, hDO, by rw [H.rest]; exact hV'⟩

theorem PH.len {j : Nat} (H : PH x s μ os0 fs acc m y ν os i out j) :
    1 + (fs.drop (i + 1)).length - (parseDir (fs.drop (i + 1))).rest.length = j - i := by
  rw [← H.rest, List.length_drop, List.length_drop]; have := H.hi; have := H.hj; have := H.hij; omega

set_option maxHeartbeats 8000000 in
/-- `c060`, an unknown conversion: `out(f, fmt + i, j - i)`. -/
theorem pB_c060 (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {j : Nat}
    (H : PH x s μ os0 fs acc m y ν os i out j) (ha : (parseDir (fs.drop (i + 1))).hasArg = false)
    (hc : (parseDir (fs.drop (i + 1))).conv ≠ 37) (hN : HK n f x s μ os0 fs acc m i) :
    Wp n ⟨0x4000c060#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp'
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
  obtain ⟨b, m', hm, hDO, hV'⟩ := H.dir
  have hb : 1 + (fs.drop (i + 1)).length - (parseDir (fs.drop (i + 1))).rest.length ≤ b :=
    hDO.2.2.2.2.2.2.2 (by simp [ha]) hc
  rw [H.len] at hb
  have hna : (parseDir (fs.drop (i + 1))).nargs = (parseDir (fs.drop (i + 1))).valSlot := by
    simp [Dir.nargs, Dir.valSlot, ha]
  rw [hna, ← hy8] at hV'
  have hD' := C.D.keep L.K
  have hlen : ((fs.drop i).take (j - i)).length = j - i := by simp; omega
  wp_step; wp_step; wp_step; wp_step
  refine out_spec' n _ f ν os (by reg_simp; exact hy0) hD' L.text ?_ s (C.ok.mono ?_) (acc ++ out) L.so
    (by reg_simp; exact hy9) ((fs.drop i).take (j - i)) ?_ ?_ ?_ ?_ ?_
  · reg_simp; rw [hy2]; unfold SpOk psp
    rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl]; bv_omega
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
    (hF'.mono fun a h => ?_) hK' ht' hso' hfs hfds)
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
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp'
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
    Wp n ⟨0x4000c23c#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp'
  have L := H.A.L
  have hy0 := L.y0; have hy2 := L.y2; have hy9 := L.y9; have hy21 := L.y21; have hy25 := H.y25
  have hy8 := H.y8
  have hO := L.so.1.1
  have hOl := hO.1.lt
  have hal := C.ok.1
  have hj := H.hj; have hij := H.hij
  obtain ⟨b, m', hm, hDO, hV'⟩ := H.dir
  have hb : 1 ≤ b := hDO.2.2.2.2.2.2.1 hc
  rw [dir37_nargs hc, ← hy8] at hV'
  have hok : s.Ok (psp x) := C.ok.mono (by unfold psp; bv_omega)
  have hroom : s.Room (acc ++ out) 1 := L.room.mono (by simp only [List.length_append]; omega)
  -- the common tail: from `c260` (`len` stored) back to the loop head
  have fin : ∀ (z : Nat → BitVec 64) ν' os', Clobbers y z (hClob ++ [23]) → z 8 = y 8 →
      z 23 = x 11 + BitVec.ofNat 64 j →
      Frame ν ν' (CFoot x s) → KeepPerm ν ν' → textSegment.loaded ν' →
      SinkOk ν' os' s (acc ++ out ++ [37#8]) → os'.fs = os.fs → os'.fds = os.fds →
      Wp n ⟨0x4000c264#64, z, f, ν', os'⟩ := by
    intro z ν' os' hz hz8 hz23 hF hK ht hso hfs hfds
    wp_step; wp_step
    refine hN j _ ν' os' _ hij (PLoop.post C L hj hV' (by simp only [List.length_singleton]; omega) ?_ ?_ ?_
      hF hK ht hso hfs hfds)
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
    have hdot := rodata_access L.text (a := 0x4000e530#64) (by decide) (by decide)
    have hspw : SpOk 96 (psp x) := by
      unfold SpOk psp; rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl]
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

end

end JuicySteak.Image
