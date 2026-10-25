/-
The formatter of `src/libc/fmt.c`: output to a `sink` (a `FILE` or a bounded buffer),
field padding, integer and `%e` conversion, and `__fmt` itself.
-/
import JuicySteak.Prog.Stdio
namespace JuicySteak.Image
open JuicySteak.Proc Mem

/-! ## Sinks and `out` -/

/-- `[a, a+n)` and `[b, b+m)` are disjoint. -/
def Disj (a : Addr) (n : Nat) (b : Addr) (m : Nat) : Prop := a.toNat + n ≤ b.toNat ∨ b.toNat + m ≤ a.toNat

/-- `[a, a+n)` lies outside the stack below `sp`. -/
def AboveSp (a : Addr) (n : Nat) (sp : Addr) : Prop := a.toNat + n ≤ 0x40030ec0 ∨ sp.toNat ≤ a.toNat

/-- A `sink {FILE *f; char *buf; size_t cap; size_t len}` at `o`. In buffer mode
(`fp = 0`) the bytes of `buf` that may be written are `[buf, buf + lim)`. -/
structure Sink where
  o : Addr
  fp : Addr
  buf : Addr
  cap : Addr
  lim : Nat

/-- What output to a sink may write: `len`, and the `FILE` or the buffer. -/
def Sink.foot (s : Sink) (a : Addr) : Prop :=
  InR (s.o + 24#64) 8 a ∨ (s.fp ≠ 0 ∧ InR (s.fp + 12#64) 4108 a) ∨ (s.fp = 0 ∧ InR s.buf s.lim a)

/-- The memory-independent facts about a sink, relative to the stack pointer `sp`. -/
def Sink.Ok (s : Sink) (sp : Addr) : Prop :=
  s.o.toNat % 8 = 0 ∧ AboveSp s.o 32 sp ∧ (s.fp ≠ 0 → Disj s.o 32 s.fp 4120) ∧
  (s.fp = 0 → AboveSp s.buf s.lim sp ∧ Disj s.o 32 s.buf s.lim)

/-- Addresses whose change preserves the sink's contents (other than `len`). -/
def Sink.Keep (s : Sink) (a : Addr) : Prop :=
  ¬ InR s.o 24 a ∧ (s.fp ≠ 0 → ¬ InR s.fp 4 a ∧ ¬ InR (s.fp + 16#64) 8 a) ∧ (s.fp = 0 → ¬ InR s.buf s.lim a)

/-- The sink holds the output `acc` (apart from `len`): in buffer mode the first
`min |acc| (cap - 1)` bytes of `buf` are those of `acc`. -/
def SinkData (μ : Mem) (os : OS) (s : Sink) (acc : List Byte) : Prop :=
  RW μ s.o 32 ∧ μ.load s.o 8 = some s.fp ∧
  (s.fp ≠ 0 → FilePtr s.fp ∧ PosOk μ s.fp ∧ FileOut μ os s.fp) ∧
  (s.fp = 0 → μ.load (s.o + 8#64) 8 = some s.buf ∧ μ.load (s.o + 16#64) 8 = some s.cap ∧
    RW μ s.buf s.lim ∧ min acc.length (s.cap.toNat - 1) ≤ s.lim ∧
    ∀ j < min acc.length (s.cap.toNat - 1), μ.load (s.buf + BitVec.ofNat 64 j) 1 = some (acc.getD j 0))

/-- The sink holds the output `acc`, and `len = |acc|`. -/
def SinkOk (μ : Mem) (os : OS) (s : Sink) (acc : List Byte) : Prop :=
  SinkData μ os s acc ∧ μ.load (s.o + 24#64) 8 = some (BitVec.ofNat 64 acc.length)

theorem SinkData.frame {μ ν : Mem} {os os' : OS} {s : Sink} {acc : List Byte} {S : Addr → Prop}
    (h : SinkData μ os s acc) (hF : Frame μ ν S) (hK : KeepPerm μ ν) (hS : ∀ a, S a → s.Keep a)
    (hfds : os'.fds = os.fds) : SinkData ν os' s acc := by
  obtain ⟨hO, hfp, hf, hb⟩ := h
  have hOl := hO.1.lt
  refine ⟨hO.keep hK, hF.load hfp fun i hi h => (hS _ h).1 (by unfold InR; bv_omega), fun h0 => ?_, fun h0 => ?_⟩
  · obtain ⟨hfp, ⟨pos, hpos, hp⟩, w, st, hw, hst⟩ := hf h0
    have := hfp; unfold FilePtr at this
    refine ⟨hfp, ⟨pos, hF.load hpos fun i hi h => ((hS _ h).2.1 h0).2 (by unfold InR; bv_omega), hp⟩,
      w, st, hF.load hw fun i hi h => ((hS _ h).2.1 h0).1 (by unfold InR; bv_omega), by rw [hfds]; exact hst⟩
  · obtain ⟨hbuf, hcap, hB, hl, hj⟩ := hb h0
    have hBl := hB.1.lt
    refine ⟨hF.load hbuf fun i hi h => (hS _ h).1 (by unfold InR; bv_omega),
      hF.load hcap fun i hi h => (hS _ h).1 (by unfold InR; bv_omega), hB.keep hK, hl, fun j hj' => ?_⟩
    exact hF.load (hj j hj') fun i hi h => ((hS _ h).2.2 h0) (by unfold InR; bv_omega)



def outAddr : Addr := 0x4000b21c#64

theorem Sink.keep_len {s : Sink} {sp : Addr} {μ : Mem} {os : OS} {acc : List Byte} (hs : s.Ok sp)
    (hd : SinkData μ os s acc) {a : Addr} (ha : InR (s.o + 24#64) 8 a) : s.Keep a := by
  have hOl := hd.1.1.lt
  obtain ⟨-, -, hfm, hbm⟩ := hs
  unfold InR at ha
  refine ⟨fun h => by unfold InR at h; bv_omega, fun h0 => ?_, fun h0 => ?_⟩
  · have hf := (hd.2.2.1 h0).1; unfold FilePtr at hf
    have := hfm h0; unfold Disj at this
    exact ⟨fun h => by unfold InR at h; bv_omega, fun h => by unfold InR at h; bv_omega⟩
  · have := (hbm h0).2; unfold Disj at this
    exact fun h => by unfold InR at h; bv_omega

theorem sink_field {μ : Mem} {o : Addr} (h : RW μ o 32) (hal : o.toNat % 8 = 0) (off : Nat)
    (hoff : off + 8 ≤ 32 ∧ off % 8 = 0) :
    DataAddr (o + BitVec.ofNat 64 off) 8 ∧ μ.readable (o + BitVec.ofNat 64 off) 8 ∧
      μ.writable (o + BitVec.ofNat 64 off) 8 := by
  have hl := h.1.lt
  have hb : (o + BitVec.ofNat 64 off).toNat = o.toNat + off := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine RW.access h ?_ ?_ ⟨by omega, by omega⟩ ?_
  · rw [hb]; omega
  · rw [hb]; omega
  · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_umod, hb, BitVec.toNat_ofNat]; simp; omega

/-- What `out` may write: its frame and `__stdio_write`'s, and the sink. -/
def outFoot (sp : Addr) (s : Sink) (a : Addr) : Prop := InR (sp - 128#64) 128 a ∨ s.foot a

/-- The continuation of `out(o, p, n)` appending `bs` to a sink holding `acc`. -/
def OutK (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (s : Sink) (acc bs : List Byte) : Prop :=
  ∀ x' μ' os', Clobbers x x' callerSaved → Frame μ μ' (outFoot (x 2) s) → KeepPerm μ μ' →
    textSegment.loaded μ' → SinkOk μ' os' s (acc ++ bs) → os'.fs = os.fs → os'.fds = os.fds →
    Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os'⟩

set_option maxHeartbeats 1000000 in
/-- The common exit of `out`: `len += n` and the epilogue. -/
theorem out_tail (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (hsp : SpOk 128 (x 2)) (s : Sink) (hs : s.Ok (x 2))
    (acc bs : List Byte) (hn : x 12 = BitVec.ofNat 64 bs.length) (ho : x 10 = s.o)
    (k : OutK n x f μ os s acc bs) (pc : Addr) (hpc : pc = 0x4000b244#64 ∨ pc = 0x4000b2a0#64)
    (y : Nat → BitVec 64) (ν : Mem) (os' : OS)
    (hy : Clobbers x y (callerSaved ++ [1, 2, 8, 9])) (hy2 : y 2 = x 2 + 18446744073709551584#64)
    (hy8 : y 8 = x 10) (hy9 : y 9 = x 12) (hy13 : y 13 = BitVec.ofNat 64 acc.length)
    (hra : ν.load (x 2 + 18446744073709551584#64 + 24#64) 8 = some (x 1))
    (hs0 : ν.load (x 2 + 18446744073709551584#64 + 16#64) 8 = some (x 8))
    (hs1 : ν.load (x 2 + 18446744073709551584#64 + 8#64) 8 = some (x 9))
    (hF : Frame μ ν (outFoot (x 2) s)) (hK : KeepPerm μ ν) (htext : textSegment.loaded ν)
    (hd : SinkData ν os' s (acc ++ bs)) (hfs : os'.fs = os.fs) (hfds : os'.fds = os.fds) :
    Wp n ⟨pc, y, f, ν, os'⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp'
  have hD' := hD.keep hK
  unfold dataLo dataLen at hD'
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hO := hd.1
  have hOl := hO.1.lt
  have hs' := hs
  obtain ⟨hal, hoa, -, -⟩ := hs
  unfold AboveSp at hoa
  have hst : (y 8 + 24#64) = s.o + 24#64 := by rw [hy8, ho]
  have hw : ν.writable (s.o + 24#64) 8 := hO.2.2 |> fun h => can_in h (by bv_omega) (by bv_omega)
  have hz := hy; have hz2 := hy2; have hz8 := hy8; have hz9 := hy9; have hz13 := hy13
  rcases hpc with rfl | rfl <;> (
    wp_step
    wp_step <;> try simp only [hz8, hz9, hz13, ho]
    rotate_left
    · exact sink_field hO hal 24 (by decide)
    have hK1 : KeepPerm μ (ν.store (s.o + 24#64) 8 (x 12 + BitVec.ofNat 64 acc.length)) :=
      hK.trans (keepPerm_store _ _ _ _)
    have hD1 := hD.keep hK1
    unfold dataLo dataLen at hD1
    wps hD1; wps hD1; wps hD1
    mem_simp hD'
    rw [hz2]; simp only [hra, hs0, hs1, Option.getD_some]
    wp_step; wp_step
    refine k _ _ _ (clobbers_restore hz ?_ ?_) ?_ hK1 (Segment.loaded_store textSegment_perm_w htext _ hw) ?_ hfs hfds
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> reg_simp <;> try rfl
      rw [hz2]; bv_omega
    · clobbers
    · exact hF.trans (frame_store _ _ _ fun a h => .inr (.inl (inRange_InR (by bv_omega) h)))
    · refine ⟨hd.frame (frame_store (S := InR (s.o + 24#64) 8) _ _ _ fun a h => inRange_InR (by bv_omega) h)
        (keepPerm_store _ _ _ _) ?_ rfl, ?_⟩
      · exact fun a ha => Sink.keep_len hs' hd ha
      · rw [List.length_append, Nat.add_comm, BitVec.ofNat_add, ← hn]
        exact load_store_eq _ rfl (can_in hO.2.1 (by bv_omega) (by bv_omega))
  )

theorem take_succ_getD (l : List Byte) (i : Nat) (h : i < l.length) :
    l.take (i + 1) = l.take i ++ [l.getD i 0] := by
  rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem getD_append_left' (l l' : List Byte) (j : Nat) (h : j < l.length) :
    (l ++ l').getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_length (l : List Byte) (b : Byte) : (l ++ [b]).getD l.length 0 = b := by
  simp [List.getD_eq_getElem?_getD]

/-- Buffer mode, room left: the byte is stored. -/
theorem SinkData.push {μ : Mem} {os : OS} {s : Sink} {sp : Addr} {acc : List Byte} (b : Byte)
    (hs : s.Ok sp) (h : SinkData μ os s acc) (h0 : s.fp = 0) (hc : acc.length + 1 < s.cap.toNat)
    (hl : acc.length < s.lim) :
    SinkData (μ.store (s.buf + BitVec.ofNat 64 acc.length) 1 b) os s (acc ++ [b]) := by
  obtain ⟨hO, hfp, -, hb⟩ := h
  obtain ⟨hbuf, hcap, hB, -, hj⟩ := hb h0
  have hOl := hO.1.lt
  have hBl := hB.1.lt
  have hd := (hs.2.2.2 h0).2; unfold Disj at hd
  have ha : (s.buf + BitVec.ofNat 64 acc.length).toNat = s.buf.toNat + acc.length := by bv_omega
  have hK := keepPerm_store μ (s.buf + BitVec.ofNat 64 acc.length) 1 b
  refine ⟨hO.keep hK, ?_, fun h => absurd h0 h, fun _ => ⟨?_, ?_, hB.keep hK, ?_, fun j hj' => ?_⟩⟩
  · rw [Mem.load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega)]; exact hfp
  · rw [Mem.load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega)]; exact hbuf
  · rw [Mem.load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega)]; exact hcap
  · simp only [List.length_append, List.length_singleton]; omega
  · simp only [List.length_append, List.length_singleton] at hj'
    by_cases hje : j = acc.length
    · subst hje; rw [getD_append_length]
      exact load_store_eq _ rfl (can_in hB.2.1 (by omega) (by omega))
    · have hjl : j < acc.length := by omega
      have hjb : (s.buf + BitVec.ofNat 64 j).toNat = s.buf.toNat + j := by bv_omega
      rw [Mem.load_store_disjoint _ (by bv_omega) (by bv_omega) (by omega), getD_append_left' _ _ _ hjl]
      exact hj j (by omega)

/-- Buffer mode, buffer full: the byte is dropped. -/
theorem SinkData.skip {μ : Mem} {os : OS} {s : Sink} {acc : List Byte} (b : Byte)
    (h : SinkData μ os s acc) (h0 : s.fp = 0) (hc : s.cap.toNat ≤ acc.length + 1) :
    SinkData μ os s (acc ++ [b]) := by
  obtain ⟨hO, hfp, hf, hb⟩ := h
  obtain ⟨hbuf, hcap, hB, hl, hj⟩ := hb h0
  refine ⟨hO, hfp, hf, fun _ => ⟨hbuf, hcap, hB, ?_, fun j hj' => ?_⟩⟩
  · simp only [List.length_append, List.length_singleton]; omega
  · simp only [List.length_append, List.length_singleton] at hj'
    rw [getD_append_left' _ _ _ (by omega)]; exact hj j (by omega)

theorem byte_lsb (b : Byte) : BitVec.extractLsb' 0 8 (BitVec.setWidth 64 b) = b := by bv_decide

structure OutInv (x : Nat → BitVec 64) (μ : Mem) (os : OS) (s : Sink) (acc bs : List Byte) (i : Nat)
    (y : Nat → BitVec 64) (ν : Mem) : Prop where
  hy : Clobbers x y (callerSaved ++ [1, 2, 8, 9])
  y2 : y 2 = x 2 + 18446744073709551584#64
  y8 : y 8 = x 10
  y9 : y 9 = x 12
  y13 : y 13 = BitVec.ofNat 64 acc.length
  y15 : y 15 = BitVec.ofNat 64 i
  y16 : y 16 = x 11
  hi : i ≤ bs.length
  ra : ν.load (x 2 + 18446744073709551584#64 + 24#64) 8 = some (x 1)
  s0 : ν.load (x 2 + 18446744073709551584#64 + 16#64) 8 = some (x 8)
  s1 : ν.load (x 2 + 18446744073709551584#64 + 8#64) 8 = some (x 9)
  len : ν.load (s.o + 24#64) 8 = some (BitVec.ofNat 64 acc.length)
  F : Frame μ ν (outFoot (x 2) s)
  K : KeepPerm μ ν
  text : textSegment.loaded ν
  d : SinkData ν os s (acc ++ bs.take i)

set_option maxHeartbeats 4000000 in
theorem out_loop (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (hsp : SpOk 128 (x 2)) (s : Sink) (hs : s.Ok (x 2))
    (acc bs : List Byte) (hn : x 12 = BitVec.ofNat 64 bs.length) (ho : x 10 = s.o) (h0 : s.fp = 0)
    (hp : DataRange (x 11) bs.length) (hrd : μ.readable (x 11) bs.length)
    (hpa : AboveSp (x 11) bs.length (x 2)) (hpo : Disj (x 11) bs.length s.o 32)
    (hbs : ∀ i < bs.length, μ.load (x 11 + BitVec.ofNat 64 i) 1 = some (bs.getD i 0))
    (hlim : min (acc.length + bs.length) (s.cap.toNat - 1) ≤ s.lim)
    (hov : acc.length + bs.length + 1 < 2 ^ 64) (hpb : Disj (x 11) bs.length s.buf s.lim)
    (k : OutK n x f μ os s acc bs) :
    ∀ j i y ν, i + j = bs.length → i < bs.length → OutInv x μ os s acc bs i y ν →
      Wp n ⟨0x4000b270#64, y, f, ν, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp'
  have hal := hs.1
  intro j
  induction j with
  | zero => intro i y ν hj hi I; omega
  | succ j ih =>
  intro i y ν hj hi I
  have hD' := hD.keep I.K
  unfold dataLo dataLen at hD'
  have hy0 : y 0 = 0 := (I.hy 0 (by decide)).trans hx0
  have hrd' := I.K.can hrd
  have hO := I.d.1
  obtain ⟨hbuf, hcap, hB, -, -⟩ := I.d.2.2.2 h0
  wp_step <;> try simp only [I.y8, ho]
  rotate_left
  · exact ⟨(sink_field hO hal 16 (by decide)).1, ⟨_, hcap⟩, (sink_field hO hal 16 (by decide)).2.1⟩
  rw [hcap]; simp only [Option.getD_some]
  wp_step; wp_step; wp_step; wp_step; wp_step
  simp only [I.y15, I.y13, I.y16]
  have hBl := hB.1.lt
  have hil := I.hi
  have hpos : (BitVec.ofNat 64 i + BitVec.ofNat 64 acc.length + 1#64).toNat = i + acc.length + 1 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hli : (acc ++ bs.take i).length = acc.length + i := by
    simp only [List.length_append, List.length_take]; omega
  have back : ∀ z ν', OutInv x μ os s acc bs (i + 1) z ν' → Wp n ⟨0x4000b29c#64, z, f, ν', os⟩ := by
    intro z ν' J
    wp_step
    pc_cases
    · refine ih (i + 1) z ν' (by omega) ?_ J
      refine Nat.lt_of_le_of_ne J.hi fun he => hpc ?_
      rw [J.y9, J.y15, hn, he]
    · have he : i + 1 = bs.length := by
        have := Decidable.of_not_not hpc
        rw [J.y9, J.y15, hn] at this
        have := congrArg BitVec.toNat this
        simp only [BitVec.toNat_ofNat] at this; omega
      have hd := J.d
      rw [he, List.take_length] at hd
      exact out_tail n x f μ os hx0 hD hsp s hs acc bs hn ho k _ (.inr rfl) z ν' os J.hy J.y2 J.y8 J.y9
        J.y13 J.ra J.s0 J.s1 J.F J.K J.text hd rfl rfl
  pc_cases
  · have hc : s.cap.toNat ≤ i + acc.length + 1 := by
      rw [← hpos]; exact Nat.le_of_not_lt fun h => hpc (BitVec.lt_def.mpr h)
    refine back _ ν ⟨by clob I.hy, by reg_eq I.y2, by reg_eq I.y8, by reg_eq I.y9, by reg_eq I.y13,
      by reg_simp; rw [BitVec.ofNat_add], by reg_eq I.y16, by omega, I.ra, I.s0, I.s1, I.len, I.F, I.K,
      I.text, ?_⟩
    rw [take_succ_getD _ _ hi, ← List.append_assoc]
    exact I.d.skip _ h0 (by omega)
  · have hc : i + acc.length + 1 < s.cap.toNat := by
      rw [← hpos]; exact BitVec.lt_def.mp (Decidable.of_not_not hpc)
    have hpi : ν.load (x 11 + BitVec.ofNat 64 i) 1 = some (bs.getD i 0) := by
      have hpl := hp.lt
      have hOl := hO.1.lt
      have hsa := hs.2.1; have hoa := hpa; have hpb' := hpb; have hpo' := hpo
      unfold AboveSp at hsa hoa; unfold Disj at hpb' hpo'
      refine I.F.load (hbs i hi) fun t ht h => ?_
      unfold outFoot Sink.foot InR at h
      rcases h with h | h | ⟨h1, -⟩ | ⟨-, h⟩
      · bv_omega
      · bv_omega
      · exact h1 h0
      · bv_omega
    wp_step <;> try simp only [I.y8, ho]
    rotate_left
    · exact ⟨(sink_field hO hal 8 (by decide)).1, ⟨_, hbuf⟩, (sink_field hO hal 8 (by decide)).2.1⟩
    rw [hbuf]; simp only [Option.getD_some]
    wp_step
    rotate_left
    · exact readable_byte hp hrd' hi
    rw [hpi]; simp only [Option.getD_some]
    wp_step
    wp_step
    rotate_left
    · have hb2 : (s.buf + (BitVec.ofNat 64 i + BitVec.ofNat 64 acc.length)).toNat = s.buf.toNat + (i + acc.length) := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      exact RW.access hB (by omega) (by rw [hb2]; omega) (by decide) (by simp)
    have hadr : s.buf + (BitVec.ofNat 64 i + BitVec.ofNat 64 acc.length) =
        s.buf + BitVec.ofNat 64 (acc ++ bs.take i).length := by rw [hli]; bv_omega
    rw [hadr, byte_lsb]
    have hl2 : (acc ++ bs.take i).length < s.lim := by rw [hli]; omega
    have hd2 := I.d.push (bs.getD i 0) hs h0 (by rw [hli]; omega) hl2
    mem_let μ2
    have hOl := hO.1.lt
    have hd := (hs.2.2.2 h0).2; unfold Disj at hd
    have hab : (s.buf + BitVec.ofNat 64 (acc ++ bs.take i).length).toNat = s.buf.toNat + (acc ++ bs.take i).length := by
      bv_omega
    have hsa := (hs.2.2.2 h0).1; unfold AboveSp at hsa
    have l0 : ∀ {a : Addr} {m : Nat} {v : BitVec (8 * m)}, a.toNat + m ≤ s.buf.toNat ∨ s.buf.toNat + s.lim ≤ a.toNat →
        a.toNat + m ≤ 2 ^ 64 → ν.load a m = some v → μ2.load a m = some v := by
      intro a m v h1 h2 h3
      simp only [μ2]; rw [Mem.load_store_disjoint _ h2 (by omega) (by omega)]; exact h3
    have hK2 : KeepPerm μ μ2 := I.K.trans (keepPerm_store _ _ _ _)
    have hF2 : Frame μ μ2 (outFoot (x 2) s) :=
      I.F.trans (frame_store _ _ _ fun a h => .inr (.inr (.inr ⟨h0, by
        simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega⟩)))
    wp_step <;> try simp only [I.y8, ho]
    rotate_left
    · exact ⟨(sink_field hd2.1 hal 24 (by decide)).1, ⟨_, l0 (by bv_omega) (by bv_omega) I.len⟩,
        (sink_field hd2.1 hal 24 (by decide)).2.1⟩
    rw [l0 (by bv_omega) (by bv_omega) I.len]; simp only [Option.getD_some]
    refine back _ μ2 ⟨by clob I.hy, by reg_eq I.y2, by reg_eq I.y8, by reg_eq I.y9, by reg_simp,
      by reg_simp; rw [BitVec.ofNat_add], by reg_eq I.y16, by omega, l0 (by bv_omega) (by bv_omega) I.ra,
      l0 (by bv_omega) (by bv_omega) I.s0, l0 (by bv_omega) (by bv_omega) I.s1,
      l0 (by bv_omega) (by bv_omega) I.len, hF2, hK2,
      Segment.loaded_store textSegment_perm_w I.text _ (can_in hB.2.2 (by omega) (by omega)), ?_⟩
    rw [take_succ_getD _ _ hi, ← List.append_assoc]
    exact hd2

set_option maxHeartbeats 4000000 in
/-- `out(o, p, n)`: appends `p[0..n)` to the sink. -/
theorem out_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ)
    (hsp : SpOk 128 (x 2)) (s : Sink) (hs : s.Ok (x 2)) (acc : List Byte) (hso : SinkOk μ os s acc)
    (ho : x 10 = s.o) (bs : List Byte) (hn : x 12 = BitVec.ofNat 64 bs.length)
    (hp : DataRange (x 11) bs.length) (hrd : μ.readable (x 11) bs.length)
    (hpa : AboveSp (x 11) bs.length (x 2)) (hpo : Disj (x 11) bs.length s.o 32)
    (hbs : ∀ i < bs.length, μ.load (x 11 + BitVec.ofNat 64 i) 1 = some (bs.getD i 0))
    (hb : s.fp = 0 → min (acc.length + bs.length) (s.cap.toNat - 1) ≤ s.lim ∧
      acc.length + bs.length + 1 < 2 ^ 64 ∧ Disj (x 11) bs.length s.buf s.lim)
    (k : OutK n x f μ os s acc bs) :
    Wp n ⟨outAddr, x, f, μ, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp'
  have hD' := hD
  unfold dataLo dataLen at hD'
  obtain ⟨hd, hlen⟩ := hso
  have hO := hd.1
  have hOl := hO.1.lt
  have hal := hs.1
  have hoa := hs.2.1; unfold AboveSp at hoa
  unfold outAddr
  wp_step; wps hD'; wp_step
  have hK0 := keepPerm_store μ (x 2 + 18446744073709551584#64 + 16#64) 8 (x 8)
  have hl0 : (μ.store (x 2 + 18446744073709551584#64 + 16#64) 8 (x 8)).load s.o 8 = some s.fp := by
    rw [Mem.load_store_disjoint _ (by omega) (by bv_omega) (by bv_omega)]; exact hd.2.1
  wp_step <;> try simp only [ho]
  rotate_left
  · exact ⟨(RW.access (hO.keep hK0) (by omega) (by omega) (by decide) (by bvo)).1, ⟨_, hl0⟩,
      (RW.access (hO.keep hK0) (by omega) (by omega) (by decide) (by bvo)).2.1⟩
  rw [hl0]; simp only [Option.getD_some]
  wps hD'; wps hD'; wp_step
  mem_let μ1
  have hK1 : KeepPerm μ μ1 := by
    simp only [μ1]
    exact (keepPerm_store _ _ _ _).trans <| (keepPerm_store _ _ _ _).trans (keepPerm_store _ _ _ _)
  have hF1s : Frame μ μ1 (InR (x 2 - 32) 32) := by stack_frame
  have hF1 : Frame μ μ1 (outFoot (x 2) s) := hF1s.mono fun a h => .inl (by unfold InR at *; bv_omega)
  have ht1 : textSegment.loaded μ1 := Frame.text htext hF1s fun a h => by unfold InR at h; bv_omega
  have hd1 : SinkData μ1 os s acc := hd.frame hF1s hK1 (fun a h => by
    unfold InR at h
    refine ⟨fun h' => by unfold InR at h'; bv_omega, fun h0 => ?_, fun h0 => ?_⟩
    · have hf := (hd.2.2.1 h0).1; unfold FilePtr at hf
      exact ⟨fun h' => by unfold InR at h'; bv_omega, fun h' => by unfold InR at h'; bv_omega⟩
    · have := (hs.2.2.2 h0).1; unfold AboveSp at this
      exact fun h' => by unfold InR at h'; bv_omega) rfl
  have hlen1 : μ1.load (s.o + 24#64) 8 = some (BitVec.ofNat 64 acc.length) :=
    hF1s.load hlen fun i hi h => by unfold InR at h; bv_omega
  have l1 : μ1.load (x 2 + 18446744073709551584#64 + 24#64) 8 = some (x 1) := by simp only [μ1]; mem_simp hD'
  have l2 : μ1.load (x 2 + 18446744073709551584#64 + 16#64) 8 = some (x 8) := by simp only [μ1]; mem_simp hD'
  have l3 : μ1.load (x 2 + 18446744073709551584#64 + 8#64) 8 = some (x 9) := by simp only [μ1]; mem_simp hD'
  wp_step
  pc_cases
  · -- buffer mode
    have h0 : s.fp = 0 := by (try reg_simp at hpc); exact hpc
    obtain ⟨hlim, hov, hpb⟩ := hb h0
    wp_step
    rotate_left
    · (try reg_simp)
      exact ⟨(sink_field hd1.1 hal 24 (by decide)).1, ⟨_, hlen1⟩, (sink_field hd1.1 hal 24 (by decide)).2.1⟩
    (try reg_simp)
    rw [hlen1]; simp only [Option.getD_some]
    wp_step; wp_step; wp_step
    pc_cases
    · have hbn : bs = [] := by
        (try reg_simp at hpc); rw [hn] at hpc
        have := congrArg BitVec.toNat hpc
        simp only [BitVec.toNat_ofNat, Nat.reducePow, show BitVec.toNat (0 : BitVec 64) = 0 from rfl] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hbn
      exact out_tail n x f μ os hx0 hD hsp s hs acc [] hn ho k _ (.inl rfl) _ μ1 os (by clob (fun _ _ => rfl))
        (by reg_simp) (by reg_simp; exact ho.symm) (by reg_simp) (by reg_simp) l1 l2 l3 hF1 hK1 ht1
        (by rw [List.append_nil]; exact hd1) rfl rfl
    · have hlt : 0 < bs.length := by
        (try reg_simp at hpc); rw [hn] at hpc
        exact Nat.pos_of_ne_zero fun h => hpc (by rw [h]; rfl)
      refine out_loop n x f μ os hx0 hD hsp s hs acc bs hn ho h0 hp hrd hpa hpo hbs hlim hov hpb k
        bs.length 0 _ μ1 (by omega) hlt ⟨by clob (fun _ _ => rfl), by reg_simp, by reg_simp; exact ho.symm,
          by reg_simp, by reg_simp, by reg_simp; rfl, by reg_simp, by omega, l1, l2, l3, hlen1, hF1, hK1, ht1, ?_⟩
      rw [List.take_zero, List.append_nil]; exact hd1
  · have h0 : s.fp ≠ 0 := by (try reg_simp at hpc); exact hpc
    obtain ⟨hfp, hpos, hout⟩ := hd1.2.2.1 h0
    have hfp' := hfp; unfold FilePtr at hfp'
    have hdf := hs.2.2.1 h0; unfold Disj at hdf
    have hD1 := hD.keep hK1
    have hD1' := hD1; unfold dataLo dataLen at hD1'
    wp_step
    refine stdio_write_spec n _ f μ1 os (by reg_eq hx0) hD1 ht1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · reg_simp; unfold SpOk; rw [show stackLo.toNat = 0x40030ec0 from rfl,
        show stackTop.toNat = 0x44030ec0 from rfl]; bv_omega
    · reg_simp; exact hfp
    · reg_simp; exact hpos
    · reg_simp; exact hout
    · reg_simp; rw [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hp.lt; omega)]; exact hp
    · reg_simp; rw [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hp.lt; omega)]; exact hK1.can hrd
    intro x2 μ2 os2 hc hF2 hK2 ht2 hpos2 hfs2 hfds2
    rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
    reg_simp
    simp only [BitVec.reduceAnd, BitVec.reduceNot]
    reg_simp at hF2 hpos2
    have nf : ∀ {a : Addr} {m : Nat}, (a.toNat + m ≤ (x 2).toNat - 128 ∨ (x 2).toNat - 32 ≤ a.toNat) →
        (a.toNat + m ≤ s.fp.toNat + 12 ∨ s.fp.toNat + 4120 ≤ a.toNat) → a.toNat + m < 2 ^ 64 →
        ∀ i < m, ¬ writeFoot (x 2 + 18446744073709551584#64) s.fp (a + BitVec.ofNat 64 i) := by
      intro a m h1 h2 h3 i hi h
      unfold writeFoot InR at h; rcases h with h | h <;> bv_omega
    have hlen2 : μ2.load (s.o + 24#64) 8 = some (BitVec.ofNat 64 acc.length) :=
      hF2.load hlen1 (nf (by bv_omega) (by bv_omega) (by bv_omega))
    have hO2 := hd1.1.keep hK2
    have hK := hK1.trans hK2
    wp_step
    rotate_left
    · exact ⟨(sink_field hO2 hal 24 (by decide)).1, ⟨_, hlen2⟩, (sink_field hO2 hal 24 (by decide)).2.1⟩
    rw [hlen2]; simp only [Option.getD_some]
    refine out_tail n x f μ os hx0 hD hsp s hs acc bs hn ho k _ (.inl rfl) _ μ2 os2 (by clob (fun _ _ => rfl))
      (by reg_simp) (by reg_simp; exact ho.symm) (by reg_simp) (by reg_simp)
      (hF2.load l1 (nf (by bv_omega) (by bv_omega) (by bv_omega)))
      (hF2.load l2 (nf (by bv_omega) (by bv_omega) (by bv_omega)))
      (hF2.load l3 (nf (by bv_omega) (by bv_omega) (by bv_omega)))
      (hF1.trans (hF2.mono fun a h => by
        unfold writeFoot at h; unfold outFoot Sink.foot
        rcases h with h | h
        · left; unfold InR at *; bv_omega
        · exact .inr (.inr (.inl ⟨h0, h⟩))))
      hK ht2 ⟨hO2, hF2.load hd1.2.1 (nf (by bv_omega) (by bv_omega) (by bv_omega)),
        fun _ => ⟨hfp, hpos2, hout.frame hF2 (nf (by bv_omega) (by bv_omega) (by bv_omega)) hfds2⟩,
        fun h => absurd h h0⟩ hfs2 hfds2

end JuicySteak.Image
