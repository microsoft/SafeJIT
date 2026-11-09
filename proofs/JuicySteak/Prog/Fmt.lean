/-
The formatter of `src/libc/fmt.c`: output to a `sink` (a `FILE` or a bounded buffer),
field padding, integer and `%e` conversion, and `__fmt` itself.
-/
import JuicySteak.Prog.Stdio
namespace JuicySteak.Image
open JuicySteak.Proc Mem

/-! ## Sinks and `out` -/

/-- `[a, a+n)` and `[b, b+m)` are disjoint. -/
def Disj (a : Addr) (n : Nat) (b : Addr) (m : Nat) : Prop :=
  n = 0 ∨ m = 0 ∨ a.toNat + n ≤ b.toNat ∨ b.toNat + m ≤ a.toNat

/-- `[a, a+n)` lies outside the stack below `sp`. -/
def AboveSp (a : Addr) (n : Nat) (sp : Addr) : Prop := a.toNat + n ≤ &__libc_stack ∨ sp.toNat ≤ a.toNat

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



def outAddr : Addr := &out#64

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
    (k : OutK n x f μ os s acc bs) (pc : Addr) (hpc : pc = &out+0x28#64 ∨ pc = &out+0x84#64)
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
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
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
      Wp n ⟨&out+0x54#64, y, f, ν, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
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
  have back : ∀ z ν', OutInv x μ os s acc bs (i + 1) z ν' → Wp n ⟨&out+0x80#64, z, f, ν', os⟩ := by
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
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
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
    · reg_simp; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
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

/-! ## Field padding: `field` -/

set_option linter.unusedSimpArgs false

/-- `[a, a+n)` is untouched by output to the sink and by frames below `sp`. -/
def Sink.Away (s : Sink) (a : Addr) (n : Nat) (sp : Addr) : Prop :=
  AboveSp a n sp ∧ Disj a n s.o 32 ∧ (s.fp ≠ 0 → Disj a n s.fp 4120) ∧ (s.fp = 0 → Disj a n s.buf s.lim)

/-- In buffer mode, there is room to append `m` more bytes to `acc`. -/
def Sink.Room (s : Sink) (acc : List Byte) (m : Nat) : Prop :=
  s.fp = 0 → min (acc.length + m) (s.cap.toNat - 1) ≤ s.lim ∧ acc.length + m + 1 < 2 ^ 64

theorem Sink.Room.mono {s : Sink} {acc : List Byte} {m : Nat} (h : s.Room acc m) {acc' : List Byte}
    {m' : Nat} (hm : acc'.length + m' ≤ acc.length + m) : s.Room acc' m' := fun h0 =>
  let ⟨h1, h2⟩ := h h0; ⟨by omega, by omega⟩

theorem AboveSp.mono {a : Addr} {n : Nat} {sp sp' : Addr} (h : AboveSp a n sp) (hs : sp'.toNat ≤ sp.toNat) :
    AboveSp a n sp' := by unfold AboveSp at *; omega

theorem Sink.Ok.mono {s : Sink} {sp sp' : Addr} (h : s.Ok sp) (hs : sp'.toNat ≤ sp.toNat) : s.Ok sp' :=
  ⟨h.1, h.2.1.mono hs, h.2.2.1, fun h0 => ⟨(h.2.2.2 h0).1.mono hs, (h.2.2.2 h0).2⟩⟩

theorem Sink.Away.mono {s : Sink} {a : Addr} {n : Nat} {sp sp' : Addr} (h : s.Away a n sp)
    (hs : sp'.toNat ≤ sp.toNat) : s.Away a n sp' := ⟨h.1.mono hs, h.2⟩

/-- `Away` bytes are not in `out`'s footprint. -/
theorem Sink.Away.not_outFoot {s : Sink} {a : Addr} {n : Nat} {sp : Addr} (h : s.Away a n sp)
    (hsp : SpOk 128 sp) (hl : a.toNat + n < 2 ^ 64) (hOl : s.o.toNat + 32 < 2 ^ 64)
    (hf : s.fp ≠ 0 → FilePtr s.fp) : ∀ i < n, ¬ outFoot sp s (a + BitVec.ofNat 64 i) := by
  intro i hi hF
  unfold SpOk at hsp
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold AboveSp at h1; unfold Disj at h2
  unfold outFoot Sink.foot InR at hF
  rcases hF with hF | hF | ⟨h0, hF⟩ | ⟨h0, hF⟩
  · bv_omega
  · bv_omega
  · have := h3 h0; have := hf h0; unfold Disj at *; unfold FilePtr at *; bv_omega
  · have := h4 h0; unfold Disj at *; bv_omega

/-- The bytes `bs` are at `p`. -/
def Bytes (μ : Mem) (p : Addr) (bs : List Byte) : Prop :=
  DataRange p bs.length ∧ μ.readable p bs.length ∧
    ∀ i < bs.length, μ.load (p + BitVec.ofNat 64 i) 1 = some (bs.getD i 0)

theorem Bytes.frame {μ ν : Mem} {p : Addr} {bs : List Byte} {S : Addr → Prop} (h : Bytes μ p bs)
    (hF : Frame μ ν S) (hK : KeepPerm μ ν) (hS : ∀ i < bs.length, ¬ S (p + BitVec.ofNat 64 i)) :
    Bytes ν p bs :=
  ⟨h.1, hK.can h.2.1, fun i hi => hF.load (h.2.2 i hi) fun j hj => by
    have : j = 0 := by omega
    subst this
    simpa using hS i hi⟩

set_option maxHeartbeats 1000000 in
/-- `out_spec` in terms of `Away`, `Bytes` and `Room`. -/
theorem out_spec' (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ)
    (hsp : SpOk 128 (x 2)) (s : Sink) (hs : s.Ok (x 2)) (acc : List Byte) (hso : SinkOk μ os s acc)
    (ho : x 10 = s.o) (bs : List Byte) (hn : x 12 = BitVec.ofNat 64 bs.length)
    (hbs : Bytes μ (x 11) bs) (hw : s.Away (x 11) bs.length (x 2)) (hr : s.Room acc bs.length)
    (k : OutK n x f μ os s acc bs) :
    Wp n ⟨outAddr, x, f, μ, os⟩ :=
  out_spec n x f μ os hx0 hD htext hsp s hs acc hso ho bs hn hbs.1 hbs.2.1 hw.1 hw.2.1 hbs.2.2
    (fun h0 => ⟨(hr h0).1, (hr h0).2, hw.2.2.2 h0⟩) k

theorem Sink.away_stack {s : Sink} {X a : Addr} {n : Nat} (hs : s.Ok X) (hf : s.fp ≠ 0 → FilePtr s.fp)
    (h1 : &__libc_stack ≤ a.toNat) (h2 : a.toNat + n ≤ X.toNat) : s.Away a n a := by
  obtain ⟨-, ho, hfd, hb⟩ := hs
  unfold AboveSp at ho
  refine ⟨Or.inr (Nat.le_refl _), by unfold Disj; omega, fun h0 => ?_, fun h0 => ?_⟩
  · have := hf h0; unfold FilePtr at this; unfold Disj; omega
  · have := (hb h0).1; unfold AboveSp at this; unfold Disj; omega

theorem Sink.Away.mono_n {s : Sink} {a : Addr} {n m : Nat} {sp : Addr} (h : s.Away a n sp) (hm : m ≤ n) :
    s.Away a m sp := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold AboveSp at h1; unfold Disj at h2
  refine ⟨by unfold AboveSp; omega, by unfold Disj; omega, fun h0 => ?_, fun h0 => ?_⟩
  · have := h3 h0; unfold Disj at *; omega
  · have := h4 h0; unfold Disj at *; omega

theorem replicate_split (r k : Nat) (c : Byte) (hk : k ≤ r) :
    List.replicate k c ++ List.replicate (r - k) c = List.replicate r c := by
  rw [List.replicate_append_replicate]; congr 1; omega

/-- `field`'s stack pointer. -/
abbrev fsp (x : Nat → BitVec 64) : Addr := x 2 + 18446744073709551472#64

/-- What `field` writes after its prologue: `out`'s frames below it, its `chunk` and
`s11` slot, and the sink. -/
def fieldFoot (sp : Addr) (s : Sink) (a : Addr) : Prop := InR (sp - 128#64) 176 a ∨ s.foot a

theorem outFoot_field {sp : Addr} {s : Sink} {a : Addr} (hsp : SpOk 128 sp) (h : outFoot sp s a) :
    fieldFoot sp s a := by
  unfold SpOk at hsp
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
  rcases h with h | h
  · left; unfold InR at *; bv_omega
  · exact .inr h

/-- The state of a `field` pad loop: the sink holds `acc`, `chunk` holds `c`. -/
structure PadSt (x : Nat → BitVec 64) (s : Sink) (c : Byte) (ν0 : Mem) (os0 : OS) (acc : List Byte)
    (ν : Mem) (os : OS) : Prop where
  F : Frame ν0 ν (fieldFoot (fsp x) s)
  K : KeepPerm ν0 ν
  text : textSegment.loaded ν
  so : SinkOk ν os s acc
  chunk : ∀ j < 32, ν.load (fsp x + BitVec.ofNat 64 j) 1 = some c
  fs : os.fs = os0.fs
  fds : os.fds = os0.fds

set_option maxHeartbeats 4000000 in
/-- The `field` pad loop at &field+0xbc: `pad(o, '0', zeros)`. -/
theorem field_pad_b378 (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (c : Byte) (ν0 : Mem) (os0 : OS)
    (hD : RW ν0 dataLo dataLen) (hsp : SpOk 272 (x 2)) (hs : s.Ok (x 2)) :
    ∀ r y ν os acc, 0 < r → r < 2 ^ 64 → y 0 = 0 → y 8 = BitVec.ofNat 64 r → y 20 = fsp x → y 21 = 32#64 → y 18 = s.o →
      y 2 = fsp x → s.Room acc r → PadSt x s c ν0 os0 acc ν os →
      (∀ y' ν' os', Clobbers y y' (callerSaved ++ [1, 8, 9]) → y' 8 = 0 →
        PadSt x s c ν0 os0 (acc ++ List.replicate r c) ν' os' → Wp n ⟨&field+0xe0#64, y', f, ν', os'⟩) →
      Wp n ⟨&field+0xbc#64, y, f, ν, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hsp1 : SpOk 128 (fsp x) := by
    unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl]
    bv_omega
  have hs1 : s.Ok (fsp x) := hs.mono (by bv_omega)
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
  intro y ν os acc hr hrl hy0 hy8 hy20 hy21 hy18 hy2 hroom P k
  have hD' := hD.keep P.K
  have hD'' := hD'; unfold dataLo dataLen at hD''
  have hsk := Sink.away_stack (a := fsp x) (n := 32) hs (fun h0 => (P.so.1.2.2.1 h0).1) (by bv_omega) (by bv_omega)
  have mid : ∀ (kk : Nat) (z : Nat → BitVec 64), kk = min r 32 → Clobbers y z (callerSaved ++ [1, 8, 9]) →
      z 0 = 0 → z 2 = fsp x → z 8 = y 8 → z 9 = BitVec.ofNat 64 kk → z 10 = s.o → z 11 = fsp x →
      Wp n ⟨&field+0xd0#64, z, f, ν, os⟩ := by
    intro kk z hkk hz hz0 hz2 hz8 hz9 hz10 hz11
    wp_step; wp_step; wp_step
    refine out_spec' n _ f ν os (by reg_eq hz0) hD' P.text ?_ s ?_ acc P.so (by reg_eq hz10)
      (List.replicate kk c) ?_ ?_ ?_ ?_ ?_
    · reg_simp; rw [hz2]; exact hsp1
    · reg_simp; rw [hz2]; exact hs1
    · reg_simp; rw [List.length_replicate]; exact hz9
    · reg_simp; rw [hz11]
      have hR := hD'.sub (b := fsp x) (m := kk) (by unfold dataLo; bv_omega) (by unfold dataLo dataLen; bv_omega)
      refine ⟨by simpa using hR.1, by simpa using hR.2.1, fun i hi => ?_⟩
      simp only [List.length_replicate] at hi
      rw [P.chunk i (by omega)]; simp [List.getD_eq_getElem?_getD, hi]
    · reg_simp; rw [hz11, hz2, List.length_replicate]; exact hsk.mono_n (by omega)
    · exact hroom.mono (by simp only [List.length_replicate]; omega)
    intro z2 ν2 os2 hc hF2 hK2 ht2 hso2 hfs2 hfds2
    rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
    reg_simp
    simp only [BitVec.reduceAnd, BitVec.reduceNot]
    reg_simp at hF2
    rw [hz2] at hF2
    have hOl := P.so.1.1.1.lt
    have P2 : PadSt x s c ν0 os0 (acc ++ List.replicate kk c) ν2 os2 :=
      { F := P.F.trans (hF2.mono fun a h => outFoot_field hsp1 h)
        K := P.K.trans hK2
        text := ht2
        so := hso2
        chunk := fun j hj => hF2.load (P.chunk j hj) (fun i hi => by
          have : i = 0 := by omega
          subst this
          simpa using hsk.not_outFoot hsp1 (by bv_omega) hOl (fun h0 => (P.so.1.2.2.1 h0).1) j hj)
        fs := hfs2.trans P.fs
        fds := hfds2.trans P.fds }
    have hkr : kk ≤ r := by omega
    have h8 : (BitVec.ofNat 64 r - BitVec.ofNat 64 kk : BitVec 64) = BitVec.ofNat 64 (r - kk) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hz20 : z 20 = fsp x := (hz 20 (by decide)).trans hy20
    have hz21 : z 21 = 32#64 := (hz 21 (by decide)).trans hy21
    have hz18 : z 18 = s.o := (hz 18 (by decide)).trans hy18
    wp_step
    pc_cases
    · rw [hz8, hy8, hz9, h8] at hpc
      have hrk : r - kk ≠ 0 := fun e => hpc (by rw [e]; rfl)
      refine ih (r - kk) (by omega) _ ν2 os2 _ (by omega) (by omega) (by reg_simp; exact hz0)
        (by reg_simp; rw [hz8, hy8, hz9, h8]) (by reg_simp; exact hz20) (by reg_simp; exact hz21)
        (by reg_simp; exact hz18) (by reg_simp; exact hz2)
        (hroom.mono (by simp only [List.length_append, List.length_replicate]; omega)) P2 ?_
      intro y' ν' os' hc' h8' P'
      rw [List.append_assoc, replicate_split r kk c hkr] at P'
      exact k y' ν' os' (Clobbers.trans (by clob hz) hc') h8' P'
    · rw [hz8, hy8, hz9, h8] at hpc
      have hrk : r - kk = 0 := by
        have := congrArg BitVec.toNat (Classical.not_not.mp hpc)
        simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; exact this
      have hkr' : kk = r := by omega
      subst hkr'
      exact k _ ν2 os2 (by clob hz) (by reg_simp; rw [hz8, hy8, hz9, h8, hrk]; rfl) P2
  wp_step; wp_step; wp_step; wp_step
  pc_cases
  · exact mid r _ (by rw [hy8] at hpc; have := BitVec.not_lt.mp hpc; rw [BitVec.le_def] at this; simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt hrl] at this; omega) (by clob (fun _ _ => rfl)) (by reg_eq hy0) (by reg_eq hy2) (by reg_simp)
      (by reg_simp; exact hy8) (by reg_eq hy18) (by reg_eq hy20)
  · wp_step
    exact mid 32 _ (by rw [hy8] at hpc; rw [BitVec.lt_def] at hpc; simp only [BitVec.toNat_ofNat] at hpc; rw [Nat.mod_eq_of_lt hrl] at hpc; omega) (by clob (fun _ _ => rfl)) (by reg_eq hy0) (by reg_eq hy2) (by reg_simp)
      (by reg_simp; decide) (by reg_eq hy18) (by reg_eq hy20)

set_option maxHeartbeats 4000000 in
/-- The `field` pad loop at &field+0x178: the leading space padding. -/
theorem field_pad_b434 (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (c : Byte) (ν0 : Mem) (os0 : OS)
    (hD : RW ν0 dataLo dataLen) (hsp : SpOk 272 (x 2)) (hs : s.Ok (x 2)) (w : BitVec 64) :
    ∀ r y ν os acc, 0 < r → r < 2 ^ 64 → y 0 = 0 → y 9 = BitVec.ofNat 64 r → y 20 = fsp x → y 27 = 32#64 → y 18 = s.o →
      y 2 = fsp x → s.Room acc r → PadSt x s c ν0 os0 acc ν os → ν.load (fsp x + 40#64) 8 = some w →
      (∀ y' ν' os', Clobbers y y' (callerSaved ++ [1, 9, 21]) → y' 9 = 0 → ν'.load (fsp x + 40#64) 8 = some w →
        PadSt x s c ν0 os0 (acc ++ List.replicate r c) ν' os' → Wp n ⟨&field+0x19c#64, y', f, ν', os'⟩) →
      Wp n ⟨&field+0x178#64, y, f, ν, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hsp1 : SpOk 128 (fsp x) := by
    unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl]
    bv_omega
  have hs1 : s.Ok (fsp x) := hs.mono (by bv_omega)
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
  intro y ν os acc hr hrl hy0 hy8 hy20 hy21 hy18 hy2 hroom P hw k
  have hD' := hD.keep P.K
  have hD'' := hD'; unfold dataLo dataLen at hD''
  have hsk := Sink.away_stack (a := fsp x) (n := 32) hs (fun h0 => (P.so.1.2.2.1 h0).1) (by bv_omega) (by bv_omega)
  have mid : ∀ (kk : Nat) (z : Nat → BitVec 64), kk = min r 32 → Clobbers y z (callerSaved ++ [1, 9, 21]) →
      z 0 = 0 → z 2 = fsp x → z 9 = y 9 → z 21 = BitVec.ofNat 64 kk → z 10 = s.o → z 11 = fsp x →
      Wp n ⟨&field+0x18c#64, z, f, ν, os⟩ := by
    intro kk z hkk hz hz0 hz2 hz8 hz9 hz10 hz11
    wp_step; wp_step; wp_step
    refine out_spec' n _ f ν os (by reg_eq hz0) hD' P.text ?_ s ?_ acc P.so (by reg_eq hz10)
      (List.replicate kk c) ?_ ?_ ?_ ?_ ?_
    · reg_simp; rw [hz2]; exact hsp1
    · reg_simp; rw [hz2]; exact hs1
    · reg_simp; rw [List.length_replicate]; exact hz9
    · reg_simp; rw [hz11]
      have hR := hD'.sub (b := fsp x) (m := kk) (by unfold dataLo; bv_omega) (by unfold dataLo dataLen; bv_omega)
      refine ⟨by simpa using hR.1, by simpa using hR.2.1, fun i hi => ?_⟩
      simp only [List.length_replicate] at hi
      rw [P.chunk i (by omega)]; simp [List.getD_eq_getElem?_getD, hi]
    · reg_simp; rw [hz11, hz2, List.length_replicate]; exact hsk.mono_n (by omega)
    · exact hroom.mono (by simp only [List.length_replicate]; omega)
    intro z2 ν2 os2 hc hF2 hK2 ht2 hso2 hfs2 hfds2
    rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
    reg_simp
    simp only [BitVec.reduceAnd, BitVec.reduceNot]
    reg_simp at hF2
    rw [hz2] at hF2
    have hOl := P.so.1.1.1.lt
    have P2 : PadSt x s c ν0 os0 (acc ++ List.replicate kk c) ν2 os2 :=
      { F := P.F.trans (hF2.mono fun a h => outFoot_field hsp1 h)
        K := P.K.trans hK2
        text := ht2
        so := hso2
        chunk := fun j hj => hF2.load (P.chunk j hj) (fun i hi => by
          have : i = 0 := by omega
          subst this
          simpa using hsk.not_outFoot hsp1 (by bv_omega) hOl (fun h0 => (P.so.1.2.2.1 h0).1) j hj)
        fs := hfs2.trans P.fs
        fds := hfds2.trans P.fds }
    have hsk48 := Sink.away_stack (a := fsp x) (n := 48) hs (fun h0 => (P.so.1.2.2.1 h0).1) (by bv_omega)
      (by bv_omega)
    have hw2 : ν2.load (fsp x + 40#64) 8 = some w := hF2.load hw fun i hi => by
      have := hsk48.not_outFoot hsp1 (by bv_omega) hOl (fun h0 => (P.so.1.2.2.1 h0).1) (40 + i) (by omega)
      rwa [← ofNat_add_ofNat] at this
    have hkr : kk ≤ r := by omega
    have h8 : (BitVec.ofNat 64 r - BitVec.ofNat 64 kk : BitVec 64) = BitVec.ofNat 64 (r - kk) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hz20 : z 20 = fsp x := (hz 20 (by decide)).trans hy20
    have hz21 : z 27 = 32#64 := (hz 27 (by decide)).trans hy21
    have hz18 : z 18 = s.o := (hz 18 (by decide)).trans hy18
    wp_step
    pc_cases
    · rw [hz8, hy8, hz9, h8] at hpc
      have hrk : r - kk ≠ 0 := fun e => hpc (by rw [e]; rfl)
      refine ih (r - kk) (by omega) _ ν2 os2 _ (by omega) (by omega) (by reg_simp; exact hz0)
        (by reg_simp; rw [hz8, hy8, hz9, h8]) (by reg_simp; exact hz20) (by reg_simp; exact hz21)
        (by reg_simp; exact hz18) (by reg_simp; exact hz2)
        (hroom.mono (by simp only [List.length_append, List.length_replicate]; omega)) P2 hw2 ?_
      intro y' ν' os' hc' h8' hw' P'
      rw [List.append_assoc, replicate_split r kk c hkr] at P'
      exact k y' ν' os' (Clobbers.trans (by clob hz) hc') h8' hw' P'
    · rw [hz8, hy8, hz9, h8] at hpc
      have hrk : r - kk = 0 := by
        have := congrArg BitVec.toNat (Classical.not_not.mp hpc)
        simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; exact this
      have hkr' : kk = r := by omega
      subst hkr'
      exact k _ ν2 os2 (by clob hz) (by reg_simp; rw [hz8, hy8, hz9, h8, hrk]; rfl) hw2 P2
  wp_step; wp_step; wp_step; wp_step
  pc_cases
  · exact mid r _ (by rw [hy8] at hpc; have := BitVec.not_lt.mp hpc; rw [BitVec.le_def] at this; simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt hrl] at this; omega) (by clob (fun _ _ => rfl)) (by reg_eq hy0) (by reg_eq hy2) (by reg_simp)
      (by reg_simp; exact hy8) (by reg_eq hy18) (by reg_eq hy20)
  · wp_step
    exact mid 32 _ (by rw [hy8] at hpc; rw [BitVec.lt_def] at hpc; simp only [BitVec.toNat_ofNat] at hpc; rw [Nat.mod_eq_of_lt hrl] at hpc; omega) (by clob (fun _ _ => rfl)) (by reg_eq hy0) (by reg_eq hy2) (by reg_simp)
      (by reg_simp; decide) (by reg_eq hy18) (by reg_eq hy20)

set_option maxHeartbeats 4000000 in
/-- The `field` pad loop at &field+0x1dc: the trailing space padding (left-justified). -/
theorem field_pad_b498 (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (c : Byte) (ν0 : Mem) (os0 : OS)
    (hD : RW ν0 dataLo dataLen) (hsp : SpOk 272 (x 2)) (hs : s.Ok (x 2)) :
    ∀ r y ν os acc, 0 < r → r < 2 ^ 64 → y 0 = 0 → y 19 = BitVec.ofNat 64 r → y 20 = fsp x → y 9 = 32#64 → y 18 = s.o →
      y 2 = fsp x → s.Room acc r → PadSt x s c ν0 os0 acc ν os →
      (∀ y' ν' os', Clobbers y y' (callerSaved ++ [1, 19, 8]) → y' 19 = 0 →
        PadSt x s c ν0 os0 (acc ++ List.replicate r c) ν' os' → Wp n ⟨&field+0x200#64, y', f, ν', os'⟩) →
      Wp n ⟨&field+0x1dc#64, y, f, ν, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hsp1 : SpOk 128 (fsp x) := by
    unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl]
    bv_omega
  have hs1 : s.Ok (fsp x) := hs.mono (by bv_omega)
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
  intro y ν os acc hr hrl hy0 hy8 hy20 hy21 hy18 hy2 hroom P k
  have hD' := hD.keep P.K
  have hD'' := hD'; unfold dataLo dataLen at hD''
  have hsk := Sink.away_stack (a := fsp x) (n := 32) hs (fun h0 => (P.so.1.2.2.1 h0).1) (by bv_omega) (by bv_omega)
  have mid : ∀ (kk : Nat) (z : Nat → BitVec 64), kk = min r 32 → Clobbers y z (callerSaved ++ [1, 19, 8]) →
      z 0 = 0 → z 2 = fsp x → z 19 = y 19 → z 8 = BitVec.ofNat 64 kk → z 10 = s.o → z 11 = fsp x →
      Wp n ⟨&field+0x1f0#64, z, f, ν, os⟩ := by
    intro kk z hkk hz hz0 hz2 hz8 hz9 hz10 hz11
    wp_step; wp_step; wp_step
    refine out_spec' n _ f ν os (by reg_eq hz0) hD' P.text ?_ s ?_ acc P.so (by reg_eq hz10)
      (List.replicate kk c) ?_ ?_ ?_ ?_ ?_
    · reg_simp; rw [hz2]; exact hsp1
    · reg_simp; rw [hz2]; exact hs1
    · reg_simp; rw [List.length_replicate]; exact hz9
    · reg_simp; rw [hz11]
      have hR := hD'.sub (b := fsp x) (m := kk) (by unfold dataLo; bv_omega) (by unfold dataLo dataLen; bv_omega)
      refine ⟨by simpa using hR.1, by simpa using hR.2.1, fun i hi => ?_⟩
      simp only [List.length_replicate] at hi
      rw [P.chunk i (by omega)]; simp [List.getD_eq_getElem?_getD, hi]
    · reg_simp; rw [hz11, hz2, List.length_replicate]; exact hsk.mono_n (by omega)
    · exact hroom.mono (by simp only [List.length_replicate]; omega)
    intro z2 ν2 os2 hc hF2 hK2 ht2 hso2 hfs2 hfds2
    rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
    reg_simp
    simp only [BitVec.reduceAnd, BitVec.reduceNot]
    reg_simp at hF2
    rw [hz2] at hF2
    have hOl := P.so.1.1.1.lt
    have P2 : PadSt x s c ν0 os0 (acc ++ List.replicate kk c) ν2 os2 :=
      { F := P.F.trans (hF2.mono fun a h => outFoot_field hsp1 h)
        K := P.K.trans hK2
        text := ht2
        so := hso2
        chunk := fun j hj => hF2.load (P.chunk j hj) (fun i hi => by
          have : i = 0 := by omega
          subst this
          simpa using hsk.not_outFoot hsp1 (by bv_omega) hOl (fun h0 => (P.so.1.2.2.1 h0).1) j hj)
        fs := hfs2.trans P.fs
        fds := hfds2.trans P.fds }
    have hkr : kk ≤ r := by omega
    have h8 : (BitVec.ofNat 64 r - BitVec.ofNat 64 kk : BitVec 64) = BitVec.ofNat 64 (r - kk) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hz20 : z 20 = fsp x := (hz 20 (by decide)).trans hy20
    have hz21 : z 9 = 32#64 := (hz 9 (by decide)).trans hy21
    have hz18 : z 18 = s.o := (hz 18 (by decide)).trans hy18
    wp_step
    pc_cases
    · rw [hz8, hy8, hz9, h8] at hpc
      have hrk : r - kk ≠ 0 := fun e => hpc (by rw [e]; rfl)
      refine ih (r - kk) (by omega) _ ν2 os2 _ (by omega) (by omega) (by reg_simp; exact hz0)
        (by reg_simp; rw [hz8, hy8, hz9, h8]) (by reg_simp; exact hz20) (by reg_simp; exact hz21)
        (by reg_simp; exact hz18) (by reg_simp; exact hz2)
        (hroom.mono (by simp only [List.length_append, List.length_replicate]; omega)) P2 ?_
      intro y' ν' os' hc' h8' P'
      rw [List.append_assoc, replicate_split r kk c hkr] at P'
      exact k y' ν' os' (Clobbers.trans (by clob hz) hc') h8' P'
    · rw [hz8, hy8, hz9, h8] at hpc
      have hrk : r - kk = 0 := by
        have := congrArg BitVec.toNat (Classical.not_not.mp hpc)
        simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; exact this
      have hkr' : kk = r := by omega
      subst hkr'
      exact k _ ν2 os2 (by clob hz) (by reg_simp; rw [hz8, hy8, hz9, h8, hrk]; rfl) P2
  wp_step; wp_step; wp_step; wp_step
  pc_cases
  · exact mid r _ (by rw [hy8] at hpc; have := BitVec.not_lt.mp hpc; rw [BitVec.le_def] at this; simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt hrl] at this; omega) (by clob (fun _ _ => rfl)) (by reg_eq hy0) (by reg_eq hy2) (by reg_simp)
      (by reg_simp; exact hy8) (by reg_eq hy18) (by reg_eq hy20)
  · wp_step
    exact mid 32 _ (by rw [hy8] at hpc; rw [BitVec.lt_def] at hpc; simp only [BitVec.toNat_ofNat] at hpc; rw [Nat.mod_eq_of_lt hrl] at hpc; omega) (by clob (fun _ _ => rfl)) (by reg_eq hy0) (by reg_eq hy2) (by reg_simp)
      (by reg_simp; decide) (by reg_eq hy18) (by reg_eq hy20)

set_option maxHeartbeats 4000000 in
/-- The `field` pad loop at &field+0x240: the zero padding after the prefix. -/
theorem field_pad_b4fc (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (c : Byte) (ν0 : Mem) (os0 : OS)
    (hD : RW ν0 dataLo dataLen) (hsp : SpOk 272 (x 2)) (hs : s.Ok (x 2)) :
    ∀ r y ν os acc, 0 < r → r < 2 ^ 64 → y 0 = 0 → y 9 = BitVec.ofNat 64 r → y 20 = fsp x → y 25 = 32#64 → y 18 = s.o →
      y 2 = fsp x → s.Room acc r → PadSt x s c ν0 os0 acc ν os →
      (∀ y' ν' os', Clobbers y y' (callerSaved ++ [1, 9, 21]) → y' 9 = 0 →
        PadSt x s c ν0 os0 (acc ++ List.replicate r c) ν' os' → Wp n ⟨&field+0x264#64, y', f, ν', os'⟩) →
      Wp n ⟨&field+0x240#64, y, f, ν, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hsp1 : SpOk 128 (fsp x) := by
    unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl]
    bv_omega
  have hs1 : s.Ok (fsp x) := hs.mono (by bv_omega)
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
  intro y ν os acc hr hrl hy0 hy8 hy20 hy21 hy18 hy2 hroom P k
  have hD' := hD.keep P.K
  have hD'' := hD'; unfold dataLo dataLen at hD''
  have hsk := Sink.away_stack (a := fsp x) (n := 32) hs (fun h0 => (P.so.1.2.2.1 h0).1) (by bv_omega) (by bv_omega)
  have mid : ∀ (kk : Nat) (z : Nat → BitVec 64), kk = min r 32 → Clobbers y z (callerSaved ++ [1, 9, 21]) →
      z 0 = 0 → z 2 = fsp x → z 9 = y 9 → z 21 = BitVec.ofNat 64 kk → z 10 = s.o → z 11 = fsp x →
      Wp n ⟨&field+0x254#64, z, f, ν, os⟩ := by
    intro kk z hkk hz hz0 hz2 hz8 hz9 hz10 hz11
    wp_step; wp_step; wp_step
    refine out_spec' n _ f ν os (by reg_eq hz0) hD' P.text ?_ s ?_ acc P.so (by reg_eq hz10)
      (List.replicate kk c) ?_ ?_ ?_ ?_ ?_
    · reg_simp; rw [hz2]; exact hsp1
    · reg_simp; rw [hz2]; exact hs1
    · reg_simp; rw [List.length_replicate]; exact hz9
    · reg_simp; rw [hz11]
      have hR := hD'.sub (b := fsp x) (m := kk) (by unfold dataLo; bv_omega) (by unfold dataLo dataLen; bv_omega)
      refine ⟨by simpa using hR.1, by simpa using hR.2.1, fun i hi => ?_⟩
      simp only [List.length_replicate] at hi
      rw [P.chunk i (by omega)]; simp [List.getD_eq_getElem?_getD, hi]
    · reg_simp; rw [hz11, hz2, List.length_replicate]; exact hsk.mono_n (by omega)
    · exact hroom.mono (by simp only [List.length_replicate]; omega)
    intro z2 ν2 os2 hc hF2 hK2 ht2 hso2 hfs2 hfds2
    rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
    reg_simp
    simp only [BitVec.reduceAnd, BitVec.reduceNot]
    reg_simp at hF2
    rw [hz2] at hF2
    have hOl := P.so.1.1.1.lt
    have P2 : PadSt x s c ν0 os0 (acc ++ List.replicate kk c) ν2 os2 :=
      { F := P.F.trans (hF2.mono fun a h => outFoot_field hsp1 h)
        K := P.K.trans hK2
        text := ht2
        so := hso2
        chunk := fun j hj => hF2.load (P.chunk j hj) (fun i hi => by
          have : i = 0 := by omega
          subst this
          simpa using hsk.not_outFoot hsp1 (by bv_omega) hOl (fun h0 => (P.so.1.2.2.1 h0).1) j hj)
        fs := hfs2.trans P.fs
        fds := hfds2.trans P.fds }
    have hkr : kk ≤ r := by omega
    have h8 : (BitVec.ofNat 64 r - BitVec.ofNat 64 kk : BitVec 64) = BitVec.ofNat 64 (r - kk) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hz20 : z 20 = fsp x := (hz 20 (by decide)).trans hy20
    have hz21 : z 25 = 32#64 := (hz 25 (by decide)).trans hy21
    have hz18 : z 18 = s.o := (hz 18 (by decide)).trans hy18
    wp_step
    pc_cases
    · rw [hz8, hy8, hz9, h8] at hpc
      have hrk : r - kk ≠ 0 := fun e => hpc (by rw [e]; rfl)
      refine ih (r - kk) (by omega) _ ν2 os2 _ (by omega) (by omega) (by reg_simp; exact hz0)
        (by reg_simp; rw [hz8, hy8, hz9, h8]) (by reg_simp; exact hz20) (by reg_simp; exact hz21)
        (by reg_simp; exact hz18) (by reg_simp; exact hz2)
        (hroom.mono (by simp only [List.length_append, List.length_replicate]; omega)) P2 ?_
      intro y' ν' os' hc' h8' P'
      rw [List.append_assoc, replicate_split r kk c hkr] at P'
      exact k y' ν' os' (Clobbers.trans (by clob hz) hc') h8' P'
    · rw [hz8, hy8, hz9, h8] at hpc
      have hrk : r - kk = 0 := by
        have := congrArg BitVec.toNat (Classical.not_not.mp hpc)
        simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; exact this
      have hkr' : kk = r := by omega
      subst hkr'
      exact k _ ν2 os2 (by clob hz) (by reg_simp; rw [hz8, hy8, hz9, h8, hrk]; rfl) P2
  wp_step; wp_step; wp_step; wp_step
  pc_cases
  · exact mid r _ (by rw [hy8] at hpc; have := BitVec.not_lt.mp hpc; rw [BitVec.le_def] at this; simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt hrl] at this; omega) (by clob (fun _ _ => rfl)) (by reg_eq hy0) (by reg_eq hy2) (by reg_simp)
      (by reg_simp; exact hy8) (by reg_eq hy18) (by reg_eq hy20)
  · wp_step
    exact mid 32 _ (by rw [hy8] at hpc; rw [BitVec.lt_def] at hpc; simp only [BitVec.toNat_ofNat] at hpc; rw [Nat.mod_eq_of_lt hrl] at hpc; omega) (by clob (fun _ _ => rfl)) (by reg_eq hy0) (by reg_eq hy2) (by reg_simp)
      (by reg_simp; decide) (by reg_eq hy18) (by reg_eq hy20)



theorem load_byte_val {μ : Mem} : ∀ {m : Nat} {a : Addr} {v : BitVec (8 * m)}, μ.load a m = some v →
    ∀ i < m, ∃ c, μ (a + BitVec.ofNat 64 i) = some c ∧ c.val = v.extractLsb' (8 * i) 8
  | 0, _, _, _, i, hi => absurd hi (by omega)
  | m + 1, a, v, h, i, hi => by
    simp only [load] at h
    cases hc : μ a with
    | none => simp [hc] at h
    | some c =>
      cases hr : μ.load (a + 1) m with
      | none => simp [show μ.load (a + 1#64) m = none from hr] at h
      | some r =>
        simp only [hc, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
        rw [hr] at h; simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        cases i with
        | zero =>
          refine ⟨c, by simpa using hc, ?_⟩
          apply BitVec.eq_of_getLsbD_eq; intro j hj
          simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append, hj]
        | succ i =>
          obtain ⟨c', hc', hv'⟩ := load_byte_val hr i (by omega)
          refine ⟨c', ?_, ?_⟩
          · rw [show a + BitVec.ofNat 64 (i + 1) = a + 1 + BitVec.ofNat 64 i by
              rw [show (1 : Addr) = BitVec.ofNat 64 1 from rfl, ofNat_add_ofNat, Nat.add_comm]]
            exact hc'
          · rw [hv']; apply BitVec.eq_of_getLsbD_eq; intro j hj
            simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append, hj,
              show 8 * i + j < 8 * m by omega, show ¬ 8 * (i + 1) + j < 8 by omega,
              show 8 * (i + 1) + j - 8 = 8 * i + j by omega, show 8 * (i + 1) + j < 8 * (m + 1) by omega]
            rw [BitVec.getElem_append]; simp [show ¬ 8 * (i + 1) + j < 8 by omega,
              show 8 * (i + 1) + j - 8 = 8 * i + j by omega]

theorem bv_split_zero (l z : BitVec 32) : ((z ++ l).cast (by omega) : BitVec (8 * 8)) = 0 ↔ l = 0 ∧ z = 0 := by
  constructor
  · intro h; constructor <;> bv_decide
  · rintro ⟨rfl, rfl⟩; rfl

/-- An 8-byte load is zero iff both of its 4-byte halves are. -/
theorem load8_eq_zero {μ : Mem} {a : Addr} {v : BitVec (8 * 8)} {l z : BitVec (8 * 4)}
    (hv : μ.load a 8 = some v) (hl : μ.load a 4 = some l) (hz : μ.load (a + 4) 4 = some z) :
    v = 0 ↔ l = 0 ∧ z = 0 := by
  have : v = (z ++ l).cast (by omega) := by
    have h2 := load_of_bytes (μ := μ) (a := a) (n := 8) ((z ++ l).cast (by omega)) fun i hi => by
      by_cases h4 : i < 4
      · obtain ⟨c, hc, hcv⟩ := load_byte_val hl i h4
        refine ⟨c, hc, ?_⟩; rw [hcv]
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append, hj,
          show 8 * i + j < 32 by omega, show 8 * i + j < 64 by omega]
        rw [BitVec.getElem_append]; simp [show 8 * i + j < 32 by omega]
      · obtain ⟨c, hc, hcv⟩ := load_byte_val hz (i - 4) (by omega)
        refine ⟨c, ?_, ?_⟩
        · rw [show (4 : Addr) = BitVec.ofNat 64 4 from rfl, ofNat_add_ofNat] at hc
          rwa [show 4 + (i - 4) = i by omega] at hc
        · rw [hcv]; apply BitVec.eq_of_getLsbD_eq; intro j hj
          simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append, hj,
            show ¬ 8 * i + j < 32 by omega, show 8 * i + j < 64 by omega,
            show 8 * i + j - 32 = 8 * (i - 4) + j by omega, show 8 * (i - 4) + j < 32 by omega]
          rw [BitVec.getElem_append]; simp [show ¬ 8 * i + j < 32 by omega,
            show 8 * i + j - 32 = 8 * (i - 4) + j by omega]
    rw [hv] at h2; exact Option.some.inj h2
  subst this; exact bv_split_zero l z

/-! ### `field` -/

/-- `field`'s callee-saved registers and their stack slots (offsets from `field`'s `sp`). -/
def fieldSaves : List (Nat × Nat) :=
  [(136, 1), (128, 8), (120, 9), (112, 18), (104, 19), (96, 20), (88, 21), (80, 22), (72, 23), (64, 24),
    (56, 25), (48, 26)]

/-- What `field` may write: its stack (and that of `out`) and the sink. -/
def fieldBig (sp : Addr) (s : Sink) (a : Addr) : Prop := InR (sp - 272#64) 272 a ∨ s.foot a

/-- The continuation of `field` after emitting `out`. -/
def FieldK (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (s : Sink) (acc out : List Byte) : Prop :=
  ∀ x' μ' os', Clobbers x x' callerSaved → Frame μ μ' (fieldBig (x 2) s) → KeepPerm μ μ' →
    textSegment.loaded μ' → SinkOk μ' os' s (acc ++ out) → os'.fs = os.fs → os'.fds = os.fds →
    Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os'⟩

/-- The state of `field` after its prologue (which produced `ν0`): the sink holds `acc`. -/
structure FSt (x : Nat → BitVec 64) (s : Sink) (ν0 : Mem) (os0 : OS) (acc : List Byte)
    (ν : Mem) (os : OS) : Prop where
  F : Frame ν0 ν (fieldFoot (fsp x) s)
  K : KeepPerm ν0 ν
  text : textSegment.loaded ν
  so : SinkOk ν os s acc
  fs : os.fs = os0.fs
  fds : os.fds = os0.fds

theorem PadSt.toF {x : Nat → BitVec 64} {s : Sink} {c : Byte} {ν0 : Mem} {os0 : OS} {acc : List Byte}
    {ν : Mem} {os : OS} (P : PadSt x s c ν0 os0 acc ν os) : FSt x s ν0 os0 acc ν os :=
  ⟨P.F, P.K, P.text, P.so, P.fs, P.fds⟩

/-- The registers `field` may change before its epilogue. -/
abbrev fieldClob : List Nat := callerSaved ++ [1, 2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26]

/-- `field`'s saved-register slots are outside the footprint of its body. -/
theorem field_slot_nf {x : Nat → BitVec 64} {s : Sink} (hsp : SpOk 272 (x 2)) (hs : s.Ok (x 2))
    (hf : s.fp ≠ 0 → FilePtr s.fp) (hOl : s.o.toNat + 32 < 2 ^ 64) {off m : Nat} (h1 : 48 ≤ off)
    (h2 : off + m ≤ 144) : ∀ i < m, ¬ fieldFoot (fsp x) s (fsp x + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  intro i hi h
  unfold SpOk at hsp
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
  obtain ⟨-, ho, hfd, hb⟩ := hs
  unfold AboveSp at ho
  unfold fieldFoot Sink.foot InR at h
  rcases h with h | h | ⟨h0, h⟩ | ⟨h0, h⟩
  · bv_omega
  · bv_omega
  · have := hf h0; unfold FilePtr at this; bv_omega
  · have := (hb h0).1; unfold AboveSp at this; bv_omega

set_option maxHeartbeats 4000000 in
/-- `field`'s epilogue. -/
theorem field_epi (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (s : Sink) (acc out : List Byte)
    (k : FieldK n x f μ os s acc out) (ν0 : Mem) (hD : RW ν0 dataLo dataLen) (hsp : SpOk 272 (x 2))
    (hs : s.Ok (x 2)) (hF0 : Frame μ ν0 (fieldBig (x 2) s)) (hK0 : KeepPerm μ ν0)
    (hsv : ∀ p ∈ fieldSaves, ν0.load (fsp x + BitVec.ofNat 64 p.1) 8 = some (x p.2))
    (y : Nat → BitVec 64) (ν : Mem) (os' : OS) (hy : Clobbers x y fieldClob) (hy2 : y 2 = fsp x)
    (P : FSt x s ν0 os (acc ++ out) ν os') :
    Wp n ⟨&field+0xf8#64, y, f, ν, os'⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hD.keep P.K; unfold dataLo dataLen at hD'
  have hOl := P.so.1.1.1.lt
  have hsl : ∀ p ∈ fieldSaves, ν.load (fsp x + BitVec.ofNat 64 p.1) 8 = some (x p.2) := fun p hp =>
    P.F.load (hsv p hp) (field_slot_nf hsp hs (fun h0 => (P.so.1.2.2.1 h0).1) hOl
      (by simp only [fieldSaves, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by simp only [fieldSaves, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  have l1 : ν.load (x 2 + 18446744073709551472#64 + 136#64) 8 = some (x 1) := hsl (136, 1) (by decide)
  have l8 : ν.load (x 2 + 18446744073709551472#64 + 128#64) 8 = some (x 8) := hsl (128, 8) (by decide)
  have l9 : ν.load (x 2 + 18446744073709551472#64 + 120#64) 8 = some (x 9) := hsl (120, 9) (by decide)
  have l18 : ν.load (x 2 + 18446744073709551472#64 + 112#64) 8 = some (x 18) := hsl (112, 18) (by decide)
  have l19 : ν.load (x 2 + 18446744073709551472#64 + 104#64) 8 = some (x 19) := hsl (104, 19) (by decide)
  have l20 : ν.load (x 2 + 18446744073709551472#64 + 96#64) 8 = some (x 20) := hsl (96, 20) (by decide)
  have l21 : ν.load (x 2 + 18446744073709551472#64 + 88#64) 8 = some (x 21) := hsl (88, 21) (by decide)
  have l22 : ν.load (x 2 + 18446744073709551472#64 + 80#64) 8 = some (x 22) := hsl (80, 22) (by decide)
  have l23 : ν.load (x 2 + 18446744073709551472#64 + 72#64) 8 = some (x 23) := hsl (72, 23) (by decide)
  have l24 : ν.load (x 2 + 18446744073709551472#64 + 64#64) 8 = some (x 24) := hsl (64, 24) (by decide)
  have l25 : ν.load (x 2 + 18446744073709551472#64 + 56#64) 8 = some (x 25) := hsl (56, 25) (by decide)
  have l26 : ν.load (x 2 + 18446744073709551472#64 + 48#64) 8 = some (x 26) := hsl (48, 26) (by decide)
  wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'
  rw [hy2]; simp only [l1, l8, l9, l18, l19, l20, l21, l22, l23, l24, l25, l26, Option.getD_some]
  wp_step; wp_step
  refine k _ _ _ (clobbers_restore hy ?_ (by clobbers)) ?_ (hK0.trans P.K) P.text P.so P.fs P.fds
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reg_simp <;> try rfl
    rw [hy2]; bv_omega
  · exact hF0.trans (P.F.mono fun a h => by
      unfold fieldFoot at h; unfold fieldBig
      rcases h with h | h
      · left; unfold InR at *; bv_omega
      · exact .inr h)


theorem store_const {μ : Mem} {b : Addr} {w : BitVec 64} {c : Byte}
    (hw : ∀ i : Fin 8, w.extractLsb' (8 * i.val) 8 = c) (x : Addr) :
    (μ.store b 8 w) x = if inRange b 8 x then (μ x).map (fun cl => { cl with val := c }) else μ x := by
  unfold store; split <;> rename_i h
  · simp only [inRange, decide_eq_true_eq] at h
    have := hw ⟨_, h⟩; simp only at this; rw [this]
  · rfl

/-- Four stores of a word whose bytes are all `c` fill a 32-byte chunk with `c`. -/
theorem chunk_fill {ν : Mem} {a : Addr} {w : BitVec 64} {c : Byte}
    (hw : ∀ i : Fin 8, w.extractLsb' (8 * i.val) 8 = c) (hm : ν.mapped a 32) :
    ∀ j < 32, ((((ν.store a 8 w).store (a + 8#64) 8 w).store (a + 16#64) 8 w).store (a + 24#64) 8 w).load
      (a + BitVec.ofNat 64 j) 1 = some c := by
  intro j hj
  obtain ⟨cl, hcl, -⟩ := hm.2 j hj
  have hl := hm.1
  apply load_of_bytes; intro i hi
  have : i = 0 := by omega
  subst this
  simp only [BitVec.add_zero]
  simp only [store_const hw, inRange, decide_eq_true_eq]
  repeat' split
  all_goals first | (simp [hcl]; done) | (exfalso; bv_omega)

/-- The fixed facts of a `field` call after its prologue (memory `ν0`). -/
structure FCtx (x : Nat → BitVec 64) (s : Sink) (μ ν0 : Mem) (left zero : BitVec 32) (width : BitVec 64)
    (pre : List Byte) (zeros : Nat) (body : List Byte) : Prop where
  x0 : x 0 = 0
  D : RW ν0 dataLo dataLen
  sp : SpOk 272 (x 2)
  ok : s.Ok (x 2)
  F0 : Frame μ ν0 (fieldBig (x 2) s)
  K0 : KeepPerm μ ν0
  sv : ∀ p ∈ fieldSaves, ν0.load (fsp x + BitVec.ofNat 64 p.1) 8 = some (x p.2)
  o : x 10 = s.o
  spRW : RW ν0 (x 11) 24
  spAl : (x 11).toNat % 8 = 0
  spA : s.Away (x 11) 24 (x 2)
  left : ν0.load (x 11) 4 = some left
  zero : ν0.load (x 11 + 4#64) 4 = some zero
  width : ν0.load (x 11 + 8#64) 8 = some width
  preB : Bytes ν0 (x 12) pre
  preA : s.Away (x 12) pre.length (x 2)
  npre : x 13 = BitVec.ofNat 64 pre.length
  nz : x 14 = BitVec.ofNat 64 zeros
  bodyB : Bytes ν0 (x 15) body
  bodyA : s.Away (x 15) body.length (x 2)
  nbody : x 16 = BitVec.ofNat 64 body.length
  len : pre.length + zeros + body.length < 2 ^ 64

/-- The registers of `field`'s body. -/
structure FRegs (x y : Nat → BitVec 64) : Prop where
  hy : Clobbers x y fieldClob
  y0 : y 0 = 0
  y2 : y 2 = fsp x
  y18 : y 18 = x 10
  y22 : y 22 = x 11
  y24 : y 24 = x 15
  y23 : y 23 = x 16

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

/-- `Away` bytes are not in `field`'s footprint. -/
theorem Sink.Away.not_fieldFoot {s : Sink} {a : Addr} {n : Nat} {x : Nat → BitVec 64} (h : s.Away a n (x 2))
    (hsp : SpOk 272 (x 2)) (hl : a.toNat + n < 2 ^ 64) (hOl : s.o.toNat + 32 < 2 ^ 64)
    (hf : s.fp ≠ 0 → FilePtr s.fp) : ∀ i < n, ¬ fieldFoot (fsp x) s (a + BitVec.ofNat 64 i) := by
  intro i hi hF
  unfold SpOk at hsp
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold AboveSp at h1; unfold Disj at h2
  unfold fieldFoot Sink.foot InR at hF
  rcases hF with hF | hF | ⟨h0, hF⟩ | ⟨h0, hF⟩
  · bv_omega
  · bv_omega
  · have := h3 h0; have := hf h0; unfold Disj at *; unfold FilePtr at *; bv_omega
  · have := h4 h0; unfold Disj at *; bv_omega

namespace FCtx
variable {x : Nat → BitVec 64} {s : Sink} {μ ν0 : Mem} {left zero : BitVec 32} {width : BitVec 64}
  {pre : List Byte} {zeros : Nat} {body : List Byte}

theorem away_nf (C : FCtx x s μ ν0 left zero width pre zeros body) {os0 : OS} {acc : List Byte} {ν : Mem}
    {os : OS} (P : FSt x s ν0 os0 acc ν os) {a : Addr} {m : Nat} (h : s.Away a m (x 2))
    (hl : a.toNat + m < 2 ^ 64) : ∀ i < m, ¬ fieldFoot (fsp x) s (a + BitVec.ofNat 64 i) :=
  h.not_fieldFoot C.sp hl P.so.1.1.1.lt (fun h0 => (P.so.1.2.2.1 h0).1)

theorem specRW (C : FCtx x s μ ν0 left zero width pre zeros body) {os0 : OS} {acc : List Byte} {ν : Mem}
    {os : OS} (P : FSt x s ν0 os0 acc ν os) : RW ν (x 11) 24 := C.spRW.keep P.K

theorem leftAt (C : FCtx x s μ ν0 left zero width pre zeros body) {os0 : OS} {acc : List Byte} {ν : Mem}
    {os : OS} (P : FSt x s ν0 os0 acc ν os) : ν.load (x 11) 4 = some left := by
  have h := C.away_nf P C.spA C.spRW.1.lt
  exact P.F.load C.left fun i hi => by have := h i (by omega); exact this

theorem zeroAt (C : FCtx x s μ ν0 left zero width pre zeros body) {os0 : OS} {acc : List Byte} {ν : Mem}
    {os : OS} (P : FSt x s ν0 os0 acc ν os) : ν.load (x 11 + 4#64) 4 = some zero := by
  have h := C.away_nf P C.spA C.spRW.1.lt
  exact P.F.load C.zero fun i hi => by
    have := h (4 + i) (by omega); rwa [← ofNat_add_ofNat] at this

theorem widthAt (C : FCtx x s μ ν0 left zero width pre zeros body) {os0 : OS} {acc : List Byte} {ν : Mem}
    {os : OS} (P : FSt x s ν0 os0 acc ν os) : ν.load (x 11 + 8#64) 8 = some width := by
  have h := C.away_nf P C.spA C.spRW.1.lt
  exact P.F.load C.width fun i hi => by
    have := h (8 + i) (by omega); rwa [← ofNat_add_ofNat] at this

theorem preAt (C : FCtx x s μ ν0 left zero width pre zeros body) {os0 : OS} {acc : List Byte} {ν : Mem}
    {os : OS} (P : FSt x s ν0 os0 acc ν os) : Bytes ν (x 12) pre :=
  C.preB.frame P.F P.K (C.away_nf P C.preA C.preB.1.lt)

theorem bodyAt (C : FCtx x s μ ν0 left zero width pre zeros body) {os0 : OS} {acc : List Byte} {ν : Mem}
    {os : OS} (P : FSt x s ν0 os0 acc ν os) : Bytes ν (x 15) body :=
  C.bodyB.frame P.F P.K (C.away_nf P C.bodyA C.bodyB.1.lt)

/-- The state after an `out` call from `field`'s body. -/
theorem out_post (C : FCtx x s μ ν0 left zero width pre zeros body) {os0 : OS} {acc bs : List Byte}
    {ν ν2 : Mem} {os os2 : OS} (P : FSt x s ν0 os0 acc ν os) (hF2 : Frame ν ν2 (outFoot (fsp x) s))
    (hK2 : KeepPerm ν ν2) (ht2 : textSegment.loaded ν2) (hso2 : SinkOk ν2 os2 s (acc ++ bs))
    (hfs2 : os2.fs = os.fs) (hfds2 : os2.fds = os.fds) : FSt x s ν0 os0 (acc ++ bs) ν2 os2 := by
  have hsp1 : SpOk 128 (fsp x) := by
    have hsp' := C.sp; unfold SpOk at hsp' ⊢
    rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp' ⊢
    bv_omega
  exact ⟨P.F.trans (hF2.mono fun a h => outFoot_field hsp1 h), P.K.trans hK2, ht2, hso2,
    hfs2.trans P.fs, hfds2.trans P.fds⟩

/-- Stores into `field`'s chunk (and the `s11` slot) keep the state. -/
theorem stack (C : FCtx x s μ ν0 left zero width pre zeros body) {os0 : OS} {acc : List Byte} {ν ν' : Mem}
    {os : OS} (P : FSt x s ν0 os0 acc ν os) (hF : Frame ν ν' (InR (fsp x) 48)) (hK : KeepPerm ν ν') :
    FSt x s ν0 os0 acc ν' os := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hOl := P.so.1.1.1.lt
  obtain ⟨-, ho, hfd, hb⟩ := C.ok
  unfold AboveSp at ho
  have hkeep : ∀ a, InR (fsp x) 48 a → s.Keep a := fun a h => by
    unfold InR at h
    refine ⟨fun h' => by unfold InR at h'; bv_omega, fun h0 => ?_, fun h0 => ?_⟩
    · have hf := (P.so.1.2.2.1 h0).1; unfold FilePtr at hf
      exact ⟨fun h' => by unfold InR at h'; bv_omega, fun h' => by unfold InR at h'; bv_omega⟩
    · have := (hb h0).1; unfold AboveSp at this
      exact fun h' => by unfold InR at h'; bv_omega
  refine ⟨P.F.trans (hF.mono fun a h => .inl (by unfold InR at *; bv_omega)), P.K.trans hK,
    Frame.text P.text hF (fun a h => by unfold InR at h; bv_omega),
    ⟨P.so.1.frame hF hK hkeep rfl, hF.load P.so.2 fun i hi h => by unfold InR at h; bv_omega⟩, P.fs, P.fds⟩

theorem toPad {os0 : OS} {acc : List Byte} {ν : Mem} {os : OS} {c : Byte} (P : FSt x s ν0 os0 acc ν os)
    (hc : ∀ j < 32, ν.load (fsp x + BitVec.ofNat 64 j) 1 = some c) : PadSt x s c ν0 os0 acc ν os :=
  ⟨P.F, P.K, P.text, P.so, hc, P.fs, P.fds⟩

theorem sp1 (C : FCtx x s μ ν0 left zero width pre zeros body) : SpOk 128 (fsp x) := by
  have hsp' := C.sp; unfold SpOk at hsp' ⊢
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp' ⊢
  bv_omega

theorem ok1 (C : FCtx x s μ ν0 left zero width pre zeros body) : s.Ok (fsp x) := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  exact C.ok.mono (by bv_omega)

theorem away1 (C : FCtx x s μ ν0 left zero width pre zeros body) {a : Addr} {m : Nat}
    (h : s.Away a m (x 2)) : s.Away a m (fsp x) := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  exact h.mono (by bv_omega)

end FCtx

theorem signExtend_ne_zero (v : BitVec 32) : v.signExtend 64 = 0 ↔ v = 0 := by
  constructor <;> intro h <;> bv_decide

set_option maxHeartbeats 8000000 in
/-- `field` from `out(o, body, nbody)` on. -/
theorem field_tail (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (s : Sink) (acc : List Byte)
    (left zero : BitVec 32) (width : BitVec 64) (pre : List Byte) (zeros : Nat) (body : List Byte) (ν0 : Mem)
    (C : FCtx x s μ ν0 left zero width pre zeros body)
    (k : FieldK n x f μ os s acc (fieldOut left zero width pre zeros body))
    (hroom : s.Room acc (fieldOut left zero width pre zeros body).length)
    (y : Nat → BitVec 64) (ν : Mem) (os' : OS) (R : FRegs x y)
    (hy19 : y 19 = BitVec.ofNat 64 (fieldFill width pre zeros body))
    (P : FSt x s ν0 os (acc ++ (padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32 ++ pre ++
      padIf (left = 0 ∧ zero ≠ 0) (fieldFill width pre zeros body) 48 ++ List.replicate zeros 48)) ν os') :
    Wp n ⟨&field+0xe0#64, y, f, ν, os'⟩ := by
  have hD' := C.D.keep P.K
  wp_step; wp_step; wp_step; wp_step
  refine out_spec' n _ f ν os' (by reg_eq R.y0) hD' P.text ?_ s ?_ _ P.so (by reg_simp; rw [R.y18, C.o]) body
    ?_ ?_ ?_ ?_ ?_
  · reg_simp; rw [R.y2]; exact C.sp1
  · reg_simp; rw [R.y2]; exact C.ok1
  · reg_simp; rw [R.y23, C.nbody]
  · reg_simp; rw [R.y24]; exact C.bodyAt P
  · reg_simp; rw [R.y24, R.y2]; exact C.away1 C.bodyA
  · exact hroom.mono (by simp only [fieldOut, List.length_append]; omega)
  intro z2 ν2 os2 hc hF2 hK2 ht2 hso2 hfs2 hfds2
  rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
  reg_simp
  simp only [BitVec.reduceAnd, BitVec.reduceNot]
  reg_simp at hF2
  rw [R.y2] at hF2
  have P2 := C.out_post P hF2 hK2 ht2 hso2 hfs2 hfds2
  have hD2 := C.D.keep P2.K
  have hD2' := hD2; unfold dataLo dataLen at hD2'
  wp_step
  rotate_left
  · have hal := C.spAl
    have hA := RW.access (C.specRW P2) (b := x 11) (m := 4) (Nat.le_refl _) (by omega) ⟨by omega, by omega⟩
      (by bvo)
    rw [R.y22]; exact ⟨hA.1, ⟨_, C.leftAt P2⟩, hA.2.1⟩
  rw [R.y22, C.leftAt P2]; simp only [Option.getD_some]
  wp_step
  pc_cases
  · have hl0 : left ≠ 0 := fun h => hpc (by rw [R.y0, (signExtend_ne_zero left).2 h])
    wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
    have hy2 := R.y2
    have hsp' := C.sp; unfold SpOk at hsp'
    rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
    wps hD2'; wps hD2'; wps hD2'; wps hD2'
    mem_let ν3
    have hm : ν2.mapped (y 2) 32 := by
      have h := (hD2.sub (b := y 2) (m := 32) (by unfold dataLo; bv_omega) (by unfold dataLo dataLen; bv_omega)).2.1
      exact ⟨h.1, fun i hi => let ⟨c, hc, _⟩ := h.2 i hi; ⟨c, hc, rfl⟩⟩
    have hc3 : ∀ j < 32, ν3.load (fsp x + BitVec.ofNat 64 j) 1 = some 32 := by
      rw [← hy2]; exact chunk_fill (by decide) hm
    have hF3 : Frame ν2 ν3 (InR (fsp x) 48) := by simp only [ν3]; stack_frame
    have hK3 : KeepPerm ν2 ν3 := by simp only [ν3]; keep_perm
    have P3 := FCtx.toPad (C.stack P2 hF3 hK3) hc3
    have hfl : fieldFill width pre zeros body < 2 ^ 64 := by
      unfold fieldFill; have := width.isLt; omega
    have hlist : ∀ m, acc ++ (padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32 ++ pre ++
        padIf (left = 0 ∧ zero ≠ 0) (fieldFill width pre zeros body) 48 ++ List.replicate zeros 48) ++ body ++
        List.replicate m 32 = acc ++ fieldOut left zero width pre zeros body ↔
        m = fieldFill width pre zeros body := by
      intro m
      simp only [fieldOut, padIf, hl0, ne_eq, not_false_eq_true, if_true, false_and, if_false, List.append_nil,
        List.append_assoc, List.append_cancel_left_eq]
      exact ⟨fun h => by simpa using congrArg List.length h, fun h => h ▸ rfl⟩
    wp_step
    pc_cases
    · have hf0 : fieldFill width pre zeros body = 0 := by
        rw [hy19, R.y0] at hpc
        have := congrArg BitVec.toNat hpc
        simp only [BitVec.toNat_ofNat, show BitVec.toNat (0 : BitVec 64) = 0 from rfl] at this
        rwa [Nat.mod_eq_of_lt hfl] at this
      refine field_epi n x f μ os s acc _ k ν0 C.D C.sp C.ok C.F0 C.K0 C.sv _ ν3 os2 (by clob R.hy)
        (by reg_simp; exact R.y2) ?_
      rw [← (hlist 0).2 hf0.symm, List.replicate_zero, List.append_nil]; exact P3.toF
    · have hf0 : 0 < fieldFill width pre zeros body := by
        rw [hy19, R.y0] at hpc
        exact Nat.pos_of_ne_zero fun h => hpc (by rw [h]; rfl)
      wp_step; wp_step
      refine field_pad_b498 n x f s 32 ν0 os C.D C.sp C.ok _ _ ν3 os2 _ hf0 hfl (by reg_eq R.y0)
        (by reg_eq hy19) (by reg_eq hy2) (by reg_simp; rw [R.y0]; rfl) (by reg_simp; rw [R.y18, C.o]) (by reg_eq hy2)
        (hroom.mono (by simp only [fieldOut, padIf, hl0, ne_eq, not_false_eq_true, if_true, false_and, if_false,
          List.length_append, List.length_replicate, List.length_nil]; omega)) P3 ?_
      intro y' ν' os' hc' _ P'
      wp_step
      refine field_epi n x f μ os s acc _ k ν0 C.D C.sp C.ok C.F0 C.K0 C.sv _ ν' os'
        (Clobbers.trans (by clob R.hy) (hc'.mono fun j hj => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, callerSaved] at hj ⊢; omega))
        (by rw [hc' 2 (by decide)]; reg_eq hy2) ?_
      rw [← (hlist _).2 rfl]; exact P'.toF
  · have hl0 : left = 0 := (signExtend_ne_zero left).1 (by rw [R.y0] at hpc; exact Classical.not_not.mp hpc)
    refine field_epi n x f μ os s acc _ k ν0 C.D C.sp C.ok C.F0 C.K0 C.sv _ ν2 os2 (by clob R.hy)
      (by reg_simp; exact R.y2) ?_
    have : acc ++ (padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32 ++ pre ++
        padIf (left = 0 ∧ zero ≠ 0) (fieldFill width pre zeros body) 48 ++ List.replicate zeros 48) ++ body =
        acc ++ fieldOut left zero width pre zeros body := by
      simp only [fieldOut, padIf, hl0, ne_eq, not_true_eq_false, if_false, List.append_nil, List.append_assoc]
    rw [← this]; exact P2


set_option maxHeartbeats 8000000 in
/-- `field` from the zero padding (&field+0x84) on. -/
theorem field_zeros (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (s : Sink) (acc : List Byte)
    (left zero : BitVec 32) (width : BitVec 64) (pre : List Byte) (zeros : Nat) (body : List Byte) (ν0 : Mem)
    (C : FCtx x s μ ν0 left zero width pre zeros body)
    (k : FieldK n x f μ os s acc (fieldOut left zero width pre zeros body))
    (hroom : s.Room acc (fieldOut left zero width pre zeros body).length)
    (y : Nat → BitVec 64) (ν : Mem) (os' : OS) (R : FRegs x y)
    (hy19 : y 19 = BitVec.ofNat 64 (fieldFill width pre zeros body)) (hy8 : y 8 = BitVec.ofNat 64 zeros)
    (P : FSt x s ν0 os (acc ++ (padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32 ++ pre ++
      padIf (left = 0 ∧ zero ≠ 0) (fieldFill width pre zeros body) 48)) ν os') :
    Wp n ⟨&field+0x84#64, y, f, ν, os'⟩ := by
  have hD' := C.D.keep P.K
  have hD'' := hD'; unfold dataLo dataLen at hD''
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  have hy2 := R.y2
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  wps hD''; wps hD''; wps hD''; wps hD''
  mem_let ν3
  have hm : ν.mapped (y 2) 32 := by
    have h := (hD'.sub (b := y 2) (m := 32) (by unfold dataLo; bv_omega) (by unfold dataLo dataLen; bv_omega)).2.1
    exact ⟨h.1, fun i hi => let ⟨c, hc, _⟩ := h.2 i hi; ⟨c, hc, rfl⟩⟩
  have hc3 : ∀ j < 32, ν3.load (fsp x + BitVec.ofNat 64 j) 1 = some 48 := by
    rw [← hy2]; exact chunk_fill (by decide) hm
  have hF3 : Frame ν ν3 (InR (fsp x) 48) := by simp only [ν3]; stack_frame
  have hK3 : KeepPerm ν ν3 := by simp only [ν3]; keep_perm
  have P3 := C.stack P hF3 hK3
  have hzl : zeros < 2 ^ 64 := by have := C.len; omega
  wp_step
  pc_cases
  · have hz0 : zeros = 0 := by
      rw [hy8, R.y0] at hpc
      have := congrArg BitVec.toNat hpc
      simp only [BitVec.toNat_ofNat, show BitVec.toNat (0 : BitVec 64) = 0 from rfl] at this
      rwa [Nat.mod_eq_of_lt hzl] at this
    refine field_tail n x f μ os s acc left zero width pre zeros body ν0 C k hroom _ ν3 os'
      ⟨by clob R.hy, by reg_eq R.y0, by reg_eq R.y2, by reg_eq R.y18, by reg_eq R.y22, by reg_eq R.y24,
        by reg_eq R.y23⟩ (by reg_eq hy19) ?_
    rw [show List.replicate zeros (48 : Byte) = [] by rw [hz0]; rfl, List.append_nil]; exact P3
  · have hz0 : 0 < zeros := by
      rw [hy8, R.y0] at hpc
      exact Nat.pos_of_ne_zero fun h => hpc (by rw [h]; rfl)
    wp_step; wp_step
    refine field_pad_b378 n x f s 48 ν0 os C.D C.sp C.ok zeros _ ν3 os' _ hz0 hzl (by reg_eq R.y0)
      (by reg_eq hy8) (by reg_eq hy2) (by reg_simp; rw [R.y0]; rfl) (by reg_simp; rw [R.y18, C.o]) (by reg_eq hy2)
      (hroom.mono (by simp only [fieldOut, List.length_append, List.length_replicate]; omega))
      (FCtx.toPad P3 hc3) ?_
    intro y' ν' os2 hc' _ P'
    refine field_tail n x f μ os s acc left zero width pre zeros body ν0 C k hroom y' ν' os2
      ⟨(Clobbers.trans (by clob R.hy) (hc'.mono fun j hj => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, callerSaved] at hj ⊢; omega)),
        by rw [hc' 0 (by decide)]; reg_eq R.y0, by rw [hc' 2 (by decide)]; reg_eq R.y2,
        by rw [hc' 18 (by decide)]; reg_eq R.y18, by rw [hc' 22 (by decide)]; reg_eq R.y22,
        by rw [hc' 24 (by decide)]; reg_eq R.y24, by rw [hc' 23 (by decide)]; reg_eq R.y23⟩
      (by rw [hc' 19 (by decide)]; reg_eq hy19) ?_
    have := P'.toF; rwa [List.append_assoc] at this


theorem FSt.acc_eq {x : Nat → BitVec 64} {s : Sink} {ν0 : Mem} {os0 : OS} {a b : List Byte} {ν : Mem} {os : OS}
    (P : FSt x s ν0 os0 a ν os) (h : a = b) : FSt x s ν0 os0 b ν os := h ▸ P

set_option maxHeartbeats 8000000 in
/-- `field` from `out(o, pre, npre)` (&field+0x64) on. -/
theorem field_pre (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (s : Sink) (acc : List Byte)
    (left zero : BitVec 32) (width : BitVec 64) (pre : List Byte) (zeros : Nat) (body : List Byte) (ν0 : Mem)
    (C : FCtx x s μ ν0 left zero width pre zeros body)
    (k : FieldK n x f μ os s acc (fieldOut left zero width pre zeros body))
    (hroom : s.Room acc (fieldOut left zero width pre zeros body).length)
    (y : Nat → BitVec 64) (ν : Mem) (os' : OS) (R : FRegs x y) (hy25 : y 25 = x 13) (hy26 : y 26 = x 12)
    (hy19 : y 19 = BitVec.ofNat 64 (fieldFill width pre zeros body)) (hy8 : y 8 = BitVec.ofNat 64 zeros)
    (P : FSt x s ν0 os (acc ++ padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32) ν os') :
    Wp n ⟨&field+0x64#64, y, f, ν, os'⟩ := by
  have hD' := C.D.keep P.K
  wp_step; wp_step; wp_step; wp_step
  refine out_spec' n _ f ν os' (by reg_eq R.y0) hD' P.text ?_ s ?_ _ P.so (by reg_simp; rw [R.y18, C.o]) pre
    ?_ ?_ ?_ ?_ ?_
  · reg_simp; rw [R.y2]; exact C.sp1
  · reg_simp; rw [R.y2]; exact C.ok1
  · reg_simp; rw [hy25, C.npre]
  · reg_simp; rw [hy26]; exact C.preAt P
  · reg_simp; rw [hy26, R.y2]; exact C.away1 C.preA
  · exact hroom.mono (by simp only [fieldOut, List.length_append]; omega)
  intro z2 ν2 os2 hc hF2 hK2 ht2 hso2 hfs2 hfds2
  rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
  reg_simp
  simp only [BitVec.reduceAnd, BitVec.reduceNot]
  reg_simp at hF2
  rw [R.y2] at hF2
  have P2 := C.out_post P hF2 hK2 ht2 hso2 hfs2 hfds2
  have hD2 := C.D.keep P2.K
  have hD2' := hD2; unfold dataLo dataLen at hD2'
  have hal := C.spAl
  have hsl := C.spRW.1.lt
  wp_step
  rotate_left
  · have hA := RW.access (C.specRW P2) (b := x 11) (m := 4) (Nat.le_refl _) (by omega) ⟨by omega, by omega⟩
      (by bvo)
    rw [R.y22]; exact ⟨hA.1, ⟨_, C.leftAt P2⟩, hA.2.1⟩
  rw [R.y22, C.leftAt P2]; simp only [Option.getD_some]
  have hfl : fieldFill width pre zeros body < 2 ^ 64 := by
    unfold fieldFill; have := width.isLt; omega
  wp_step
  pc_cases
  · have hl0 : left ≠ 0 := fun h => hpc (by rw [R.y0, (signExtend_ne_zero left).2 h])
    refine field_zeros n x f μ os s acc left zero width pre zeros body ν0 C k hroom _ ν2 os2
      ⟨by clob R.hy, by reg_eq R.y0, by reg_eq R.y2, by reg_eq R.y18, by reg_eq R.y22, by reg_eq R.y24,
        by reg_eq R.y23⟩ (by reg_eq hy19) (by reg_eq hy8) (P2.acc_eq ?_)
    simp only [padIf, hl0, ne_eq, not_true_eq_false, not_false_eq_true, and_true, true_and, and_false, false_and, if_true, if_false, List.append_nil, List.nil_append, List.append_assoc, List.replicate_zero]
  · have hl0 : left = 0 := (signExtend_ne_zero left).1 (by rw [R.y0] at hpc; exact Classical.not_not.mp hpc)
    wp_step
    rotate_left
    · have hA := RW.access (C.specRW P2) (b := x 11 + 4#64) (m := 4) (by bv_omega) (by bv_omega)
        ⟨by omega, by omega⟩ (by bvo)
      rw [R.y22]; exact ⟨hA.1, ⟨_, C.zeroAt P2⟩, hA.2.1⟩
    rw [R.y22, C.zeroAt P2]; simp only [Option.getD_some]
    wp_step
    pc_cases
    · have hz0 : zero ≠ 0 := fun h => hpc (by rw [R.y0, (signExtend_ne_zero zero).2 h])
      wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
      have hy2 := R.y2
      have hsp' := C.sp; unfold SpOk at hsp'
      rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
      wps hD2'; wps hD2'; wps hD2'; wps hD2'
      mem_let ν3
      have hm : ν2.mapped (y 2) 32 := by
        have h := (hD2.sub (b := y 2) (m := 32) (by unfold dataLo; bv_omega)
          (by unfold dataLo dataLen; bv_omega)).2.1
        exact ⟨h.1, fun i hi => let ⟨c, hc, _⟩ := h.2 i hi; ⟨c, hc, rfl⟩⟩
      have hc3 : ∀ j < 32, ν3.load (fsp x + BitVec.ofNat 64 j) 1 = some 48 := by
        rw [← hy2]; exact chunk_fill (by decide) hm
      have hF3 : Frame ν2 ν3 (InR (fsp x) 48) := by simp only [ν3]; stack_frame
      have hK3 : KeepPerm ν2 ν3 := by simp only [ν3]; keep_perm
      have P3 := C.stack P2 hF3 hK3
      wp_step
      pc_cases
      · have hf0 : fieldFill width pre zeros body = 0 := by
          rw [hy19, R.y0] at hpc
          have := congrArg BitVec.toNat hpc
          simp only [BitVec.toNat_ofNat, show BitVec.toNat (0 : BitVec 64) = 0 from rfl] at this
          rwa [Nat.mod_eq_of_lt hfl] at this
        refine field_zeros n x f μ os s acc left zero width pre zeros body ν0 C k hroom _ ν3 os2
          ⟨by clob R.hy, by reg_eq R.y0, by reg_eq R.y2, by reg_eq R.y18, by reg_eq R.y22, by reg_eq R.y24,
            by reg_eq R.y23⟩ (by reg_eq hy19) (by reg_eq hy8) (P3.acc_eq ?_)
        simp only [padIf, hl0, hz0, hf0, ne_eq, not_true_eq_false, not_false_eq_true, and_true, true_and, and_false, false_and, if_true, if_false, List.append_nil, List.nil_append, List.append_assoc, List.replicate_zero]
      · have hf0 : 0 < fieldFill width pre zeros body := by
          rw [hy19, R.y0] at hpc
          exact Nat.pos_of_ne_zero fun h => hpc (by rw [h]; rfl)
        wp_step; wp_step; wp_step
        refine field_pad_b4fc n x f s 48 ν0 os C.D C.sp C.ok _ _ ν3 os2 _ hf0 hfl (by reg_eq R.y0)
          (by reg_eq hy19) (by reg_eq hy2) (by reg_simp; rw [R.y0]; rfl) (by reg_simp; rw [R.y18, C.o])
          (by reg_eq hy2)
          (hroom.mono (by simp only [fieldOut, padIf, hl0, hz0, ne_eq, not_true_eq_false, not_false_eq_true, and_true, true_and, and_false, false_and, if_true, if_false, List.length_append, List.length_replicate, List.length_nil]; omega)) (FCtx.toPad P3 hc3) ?_
        intro y' ν' os3 hc' _ P'
        wp_step
        refine field_zeros n x f μ os s acc left zero width pre zeros body ν0 C k hroom y' ν' os3
          ⟨(Clobbers.trans (by clob R.hy) (hc'.mono fun j hj => by
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, callerSaved] at hj ⊢; omega)),
            by rw [hc' 0 (by decide)]; reg_eq R.y0, by rw [hc' 2 (by decide)]; reg_eq R.y2,
            by rw [hc' 18 (by decide)]; reg_eq R.y18, by rw [hc' 22 (by decide)]; reg_eq R.y22,
            by rw [hc' 24 (by decide)]; reg_eq R.y24, by rw [hc' 23 (by decide)]; reg_eq R.y23⟩
          (by rw [hc' 19 (by decide)]; reg_eq hy19) (by rw [hc' 8 (by decide)]; reg_eq hy8) (P'.toF.acc_eq ?_)
        simp only [padIf, hl0, hz0, ne_eq, not_true_eq_false, not_false_eq_true, and_true, true_and, and_false, false_and, if_true, if_false, List.append_nil, List.nil_append, List.append_assoc, List.replicate_zero]
    · have hz0 : zero = 0 := (signExtend_ne_zero zero).1 (by rw [R.y0] at hpc; exact Classical.not_not.mp hpc)
      refine field_zeros n x f μ os s acc left zero width pre zeros body ν0 C k hroom _ ν2 os2
        ⟨by clob R.hy, by reg_eq R.y0, by reg_eq R.y2, by reg_eq R.y18, by reg_eq R.y22, by reg_eq R.y24,
          by reg_eq R.y23⟩ (by reg_eq hy19) (by reg_eq hy8) (P2.acc_eq ?_)
      simp only [padIf, hl0, hz0, ne_eq, not_true_eq_false, not_false_eq_true, and_true, true_and, and_false, false_and, if_true, if_false, List.append_nil, List.nil_append, List.append_assoc, List.replicate_zero]


theorem Sink.Away.not_big {s : Sink} {a : Addr} {n : Nat} {sp : Addr} (h : s.Away a n sp) (hsp : SpOk 272 sp)
    (hl : a.toNat + n < 2 ^ 64) : ∀ i < n, ¬ InR (sp - 272#64) 272 (a + BitVec.ofNat 64 i) := by
  intro i hi hF
  unfold SpOk at hsp
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
  have h1 := h.1; unfold AboveSp at h1; unfold InR at hF; bv_omega

set_option maxHeartbeats 16000000 in
/-- `field(o, spec, pre, npre, zeros, body, nbody)` emits `fieldOut`. -/
theorem field_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (s : Sink) (acc : List Byte)
    (left zero : BitVec 32) (width : BitVec 64) (pre : List Byte) (zeros : Nat) (body : List Byte)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ) (hsp : SpOk 272 (x 2))
    (hs : s.Ok (x 2)) (hso : SinkOk μ os s acc) (ho : x 10 = s.o)
    (spRW : RW μ (x 11) 24) (spAl : (x 11).toNat % 8 = 0) (spA : s.Away (x 11) 24 (x 2))
    (hleft : μ.load (x 11) 4 = some left) (hzero : μ.load (x 11 + 4#64) 4 = some zero)
    (hwidth : μ.load (x 11 + 8#64) 8 = some width)
    (preB : Bytes μ (x 12) pre) (preA : s.Away (x 12) pre.length (x 2))
    (npre : x 13 = BitVec.ofNat 64 pre.length) (nz : x 14 = BitVec.ofNat 64 zeros)
    (bodyB : Bytes μ (x 15) body) (bodyA : s.Away (x 15) body.length (x 2))
    (nbody : x 16 = BitVec.ofNat 64 body.length) (len : pre.length + zeros + body.length < 2 ^ 64)
    (hroom : s.Room acc (fieldOut left zero width pre zeros body).length)
    (k : FieldK n x f μ os s acc (fieldOut left zero width pre zeros body)) :
    Wp n ⟨&field#64, x, f, μ, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hD; unfold dataLo dataLen at hD'
  have hsl := spRW.1.lt
  have hsa := spA.1; unfold AboveSp at hsa
  wp_step; wps hD'
  mem_let ν1
  have hw1 : ν1.load (x 11 + 8#64) 8 = some width := by
    simp only [ν1]; rw [Mem.load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega)]; exact hwidth
  wp_step
  rotate_left
  · have hK1 : KeepPerm μ ν1 := by simp only [ν1]; keep_perm
    have hA := RW.access (spRW.keep hK1) (b := x 11 + 8#64) (m := 8) (by bv_omega)
      (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
    exact ⟨hA.1, ⟨_, hw1⟩, hA.2.1⟩
  rw [hw1]; simp only [Option.getD_some]
  wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'
  wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'
  mem_let ν0
  have hK0 : KeepPerm μ ν0 := by simp only [ν0]; keep_perm
  have hF0s : Frame μ ν0 (InR (x 2 - 144#64) 144) := by simp only [ν0]; stack_frame
  have l1 : ν0.load (x 2 + 18446744073709551472#64 + 136#64) 8 = some (x 1) := by simp only [ν0]; mem_simp hD'
  have l8 : ν0.load (x 2 + 18446744073709551472#64 + 128#64) 8 = some (x 8) := by simp only [ν0]; mem_simp hD'
  have l9 : ν0.load (x 2 + 18446744073709551472#64 + 120#64) 8 = some (x 9) := by simp only [ν0]; mem_simp hD'
  have l18 : ν0.load (x 2 + 18446744073709551472#64 + 112#64) 8 = some (x 18) := by simp only [ν0]; mem_simp hD'
  have l19 : ν0.load (x 2 + 18446744073709551472#64 + 104#64) 8 = some (x 19) := by simp only [ν0]; mem_simp hD'
  have l20 : ν0.load (x 2 + 18446744073709551472#64 + 96#64) 8 = some (x 20) := by simp only [ν0]; mem_simp hD'
  have l21 : ν0.load (x 2 + 18446744073709551472#64 + 88#64) 8 = some (x 21) := by simp only [ν0]; mem_simp hD'
  have l22 : ν0.load (x 2 + 18446744073709551472#64 + 80#64) 8 = some (x 22) := by simp only [ν0]; mem_simp hD'
  have l23 : ν0.load (x 2 + 18446744073709551472#64 + 72#64) 8 = some (x 23) := by simp only [ν0]; mem_simp hD'
  have l24 : ν0.load (x 2 + 18446744073709551472#64 + 64#64) 8 = some (x 24) := by simp only [ν0]; mem_simp hD'
  have l25 : ν0.load (x 2 + 18446744073709551472#64 + 56#64) 8 = some (x 25) := by simp only [ν0]; mem_simp hD'
  have l26 : ν0.load (x 2 + 18446744073709551472#64 + 48#64) 8 = some (x 26) := by simp only [ν0]; mem_simp hD'
  have hsv : ∀ p ∈ fieldSaves, ν0.load (fsp x + BitVec.ofNat 64 p.1) 8 = some (x p.2) := by
    intro p hp
    simp only [fieldSaves, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact l1
    · exact l8
    · exact l9
    · exact l18
    · exact l19
    · exact l20
    · exact l21
    · exact l22
    · exact l23
    · exact l24
    · exact l25
    · exact l26
  have nfS : ∀ {a : Addr} {m : Nat}, s.Away a m (x 2) → a.toNat + m < 2 ^ 64 →
      ∀ i < m, ¬ InR (x 2 - 144#64) 144 (a + BitVec.ofNat 64 i) := fun h hl i hi hF =>
    h.not_big hsp hl i hi (by unfold InR at *; bv_omega)
  have hOl := hso.1.1.1.lt
  obtain ⟨-, hoa, -, hb⟩ := id hs
  unfold AboveSp at hoa
  have hkeep : ∀ a, InR (x 2 - 144#64) 144 a → s.Keep a := fun a h => by
    unfold InR at h
    refine ⟨fun h' => by unfold InR at h'; bv_omega, fun h0 => ?_, fun h0 => ?_⟩
    · have hf := (hso.1.2.2.1 h0).1; unfold FilePtr at hf
      exact ⟨fun h' => by unfold InR at h'; bv_omega, fun h' => by unfold InR at h'; bv_omega⟩
    · have := (hb h0).1; unfold AboveSp at this
      exact fun h' => by unfold InR at h'; bv_omega
  have ht0 : textSegment.loaded ν0 := Frame.text htext hF0s fun a h => by unfold InR at h; bv_omega
  have hso0 : SinkOk ν0 os s acc :=
    ⟨hso.1.frame hF0s hK0 hkeep rfl, hF0s.load hso.2 fun i hi h => by unfold InR at h; bv_omega⟩
  have C : FCtx x s μ ν0 left zero width pre zeros body :=
    { x0 := hx0, D := hD.keep hK0, sp := hsp, ok := hs
      F0 := hF0s.mono fun a h => .inl (by unfold InR at *; bv_omega), K0 := hK0, sv := hsv, o := ho
      spRW := spRW.keep hK0, spAl := spAl, spA := spA
      left := hF0s.load hleft fun i hi => nfS spA hsl i (by omega)
      zero := hF0s.load hzero fun i hi => by
        have := nfS spA hsl (4 + i) (by omega); rwa [← ofNat_add_ofNat] at this
      width := hF0s.load hwidth fun i hi => by
        have := nfS spA hsl (8 + i) (by omega); rwa [← ofNat_add_ofNat] at this
      preB := preB.frame hF0s hK0 (nfS preA preB.1.lt), preA := preA, npre := npre, nz := nz
      bodyB := bodyB.frame hF0s hK0 (nfS bodyA bodyB.1.lt), bodyA := bodyA, nbody := nbody, len := len }
  have P0 : FSt x s ν0 os acc ν0 os := ⟨Frame.refl _ _, KeepPerm.refl _, ht0, hso0, rfl, rfl⟩
  change Wp n ⟨_, _, f, ν0, os⟩
  clear_value ν0
  have hD0' := hD.keep hK0; unfold dataLo dataLen at hD0'
  have ha4 : x 14 + x 16 + x 13 = BitVec.ofNat 64 (pre.length + zeros + body.length) := by
    rw [nz, nbody, npre]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hfl : fieldFill width pre zeros body < 2 ^ 64 := by
    unfold fieldFill; have := width.isLt; omega
  pc_cases
  · -- len < width
    have hlt : pre.length + zeros + body.length < width.toNat := by
      rw [ha4, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt len] at hpc; exact hpc
    have hf0 : 0 < fieldFill width pre zeros body := by unfold fieldFill; omega
    have hy19 : width - (x 14 + x 16 + x 13) = BitVec.ofNat 64 (fieldFill width pre zeros body) := by
      rw [ha4]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt len, Nat.mod_eq_of_lt hfl]
      unfold fieldFill; omega
    have hS0 := spRW.keep hK0
    have hA8 := RW.access hS0 (b := x 11) (m := 8) (Nat.le_refl _) (by omega) ⟨by omega, by omega⟩ (by bvo)
    obtain ⟨v, hv⟩ := load_isSome hA8.2.1
    have hv0 := load8_eq_zero hv C.left (by exact C.zero)
    wp_step
    rotate_left
    · exact ⟨hA8.1, ⟨_, hv⟩, hA8.2.1⟩
    rw [hv]; simp only [Option.getD_some]
    wp_step; wp_step
    pc_cases
    · have hlz : ¬ (left = 0 ∧ zero = 0) := fun h => hpc (hv0.2 h)
      refine field_pre n x f μ os s acc left zero width pre zeros body ν0 C k hroom _ ν0 os
        ⟨by clob (fun _ _ => rfl), by reg_eq hx0, by reg_simp <;> rfl, by reg_simp, by reg_simp, by reg_simp, by reg_simp⟩ (by reg_simp) (by reg_simp) (by reg_eq hy19) (by reg_eq nz)
        (P0.acc_eq ?_)
      unfold padIf; rw [if_neg hlz, List.append_nil]
    · have hlz : left = 0 ∧ zero = 0 := hv0.1 (Classical.not_not.mp hpc)
      wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
      wps hD0'
      mem_let ν2
      have hK2 : KeepPerm μ ν2 := hK0.trans (by simp only [ν2]; keep_perm)
      have hD2 := hD.keep hK2
      wps hD0'; wps hD0'; wps hD0'; wps hD0'
      mem_let ν3
      wp_step; wp_step; wp_step
      have hm : ν2.mapped (fsp x) 32 := by
        have h := (hD2.sub (b := fsp x) (m := 32) (by unfold dataLo; bv_omega)
          (by unfold dataLo dataLen; bv_omega)).2.1
        exact ⟨h.1, fun i hi => let ⟨c, hc, _⟩ := h.2 i hi; ⟨c, hc, rfl⟩⟩
      have hc3 : ∀ j < 32, ν3.load (fsp x + BitVec.ofNat 64 j) 1 = some 32 := chunk_fill (by decide) hm
      have hF3 : Frame ν0 ν3 (InR (fsp x) 48) := by simp only [ν3, ν2]; stack_frame
      have hK3 : KeepPerm ν0 ν3 := by simp only [ν3, ν2]; keep_perm
      have hw : ν3.load (x 2 + 18446744073709551472#64 + 40#64) 8 = some (x 27) := by
        simp only [ν3, ν2]; mem_simp hD0'
      have P3 := FCtx.toPad (C.stack P0 hF3 hK3) hc3
      refine field_pad_b434 n x f s 32 ν0 os C.D C.sp C.ok (x 27) (fieldFill width pre zeros body) _ ν3 os acc
        hf0 hfl (by reg_eq hx0) (by reg_eq hy19) (by reg_simp <;> rfl) (by reg_simp <;> rfl)
        (by reg_simp; exact ho) (by reg_simp <;> rfl)
        (hroom.mono (by simp only [fieldOut, padIf, if_pos hlz, List.length_append, List.length_replicate]; omega))
        P3 hw ?_
      intro y' ν' os' hc' h9 hw' P'
      have hy2' : y' 2 = fsp x := by rw [hc' 2 (by decide)]; reg_simp <;> rfl
      have hD3 := hD.keep (hK0.trans P'.K)
      have hD3' := hD3; unfold dataLo dataLen at hD3'
      wps hD3'
      simp only [hy2', hw', Option.getD_some]
      wp_step
      have hcy : Clobbers x y' (fieldClob ++ [27]) := Clobbers.trans (by clob (fun _ _ => rfl))
        (hc'.mono fun j hj => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, callerSaved] at hj ⊢; omega)
      refine field_pre n x f μ os s acc left zero width pre zeros body ν0 C k hroom _ ν' os'
        ⟨clobbers_restore hcy (fun j hj => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; subst hj; reg_simp)
            (by clob (fun _ _ => rfl)),
          by reg_simp; rw [hc' 0 (by decide)]; reg_eq hx0, by reg_simp; exact hy2',
          by reg_simp; rw [hc' 18 (by decide)]; reg_simp, by reg_simp; rw [hc' 22 (by decide)]; reg_simp,
          by reg_simp; rw [hc' 24 (by decide)]; reg_simp, by reg_simp; rw [hc' 23 (by decide)]; reg_simp⟩
        (by reg_simp; rw [hc' 25 (by decide)]; reg_simp) (by reg_simp; rw [hc' 26 (by decide)]; reg_simp)
        (by reg_simp; rw [hc' 19 (by decide)]; reg_eq hy19) (by reg_simp; rw [hc' 8 (by decide)]; reg_eq nz)
        (P'.toF.acc_eq ?_)
      unfold padIf; rw [if_pos hlz]
  · have hge : width.toNat ≤ pre.length + zeros + body.length := by
      rw [ha4, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt len] at hpc; omega
    have hf0 : fieldFill width pre zeros body = 0 := by unfold fieldFill; omega
    wp_step
    refine field_pre n x f μ os s acc left zero width pre zeros body ν0 C k hroom _ ν0 os
      ⟨by clob (fun _ _ => rfl), by reg_eq hx0, by reg_simp <;> rfl, by reg_simp, by reg_simp, by reg_simp, by reg_simp⟩ (by reg_simp) (by reg_simp) (by reg_simp; rw [hf0]; rfl)
      (by reg_eq nz) (P0.acc_eq ?_)
    rw [hf0]; unfold padIf; split <;> simp

/-! ## Integers: `fmt_int` -/

theorem rodata_cell {μ : Mem} (hs : textSegment.loaded μ) {a : Addr}
    (h1 : &_etext ≤ a.toNat) (h2 : a.toNat < &_etext + 18560) :
    ∃ b, μ a = some ⟨⟨true, false, true⟩, b⟩ := by
  have := rodata_byte hs (a.toNat - &_etext) (by omega)
  generalize postText.getD _ 0 = b at this
  have ha : &_etext#64 + BitVec.ofNat 64 (a.toNat - &_etext) = a := by
    bv_omega
  exact ⟨b, ha ▸ this⟩

theorem rodata_access {μ : Mem} (hs : textSegment.loaded μ) {a : Addr}
    (h1 : &_etext ≤ a.toNat) (h2 : a.toNat < &_etext + 18560) :
    DataAddr a 1 ∧ (∃ v, μ.load a 1 = some v) ∧ μ.readable a 1 := by
  obtain ⟨b, hb⟩ := rodata_cell hs h1 h2
  refine ⟨by unfold DataAddr; bvo, load_one_some hb, by omega, fun i hi => ?_⟩
  have : i = 0 := by omega
  subst this; exact ⟨_, by simpa using hb, rfl⟩

theorem rodata_not_w {μ : Mem} (hs : textSegment.loaded μ) {a b : Addr} {m : Nat}
    (h1 : &_etext ≤ a.toNat) (h2 : a.toNat < &_etext + 18560) (hw : μ.writable b m) :
    ¬ InR b m a := by
  intro hI
  obtain ⟨c, hc⟩ := rodata_cell hs h1 h2
  obtain ⟨c', hc', hp⟩ := hw.2 (a - b).toNat (by unfold InR at hI; bv_omega)
  rw [show b + BitVec.ofNat 64 (a - b).toNat = a by unfold InR at hI; bv_omega, hc] at hc'
  cases hc'; simp at hp

/-- Stores to writable memory leave the (read-only) text segment intact. -/
theorem loaded_store_w {ν : Mem} {b : Addr} {m : Nat} (w : BitVec (8 * m)) (ht : textSegment.loaded ν)
    (hw : ν.writable b m) : textSegment.loaded (ν.store b m w) :=
  Segment.loaded_frame ht (frame_store _ _ _ fun a ha => inRange_InR hw.1 ha) fun i hi hI => by
    have hv : textSegment.vaddr = &__ehdr_start#64 := rfl
    have hp : textSegment.perm.w = false := rfl
    rw [hv] at hI
    obtain ⟨c, hc, hcw⟩ := hw.2 (&__ehdr_start#64 + BitVec.ofNat 64 i - b).toNat (by unfold InR at hI; bv_omega)
    rw [show b + BitVec.ofNat 64 (&__ehdr_start#64 + BitVec.ofNat 64 i - b).toNat =
      textSegment.vaddr + BitVec.ofNat 64 i by rw [hv]; unfold InR at hI; bv_omega, ht i hi] at hc
    cases hc; rw [hp] at hcw; exact absurd hcw (by decide)

theorem padIf_length (p : Prop) [Decidable p] (k : Nat) (c : Byte) :
    (padIf p k c).length = if p then k else 0 := by
  unfold padIf; split <;> simp

theorem fieldOut_length (left zero : BitVec 32) (width : BitVec 64) (pre : List Byte) (zeros : Nat)
    (body : List Byte) : (fieldOut left zero width pre zeros body).length =
      max width.toNat (pre.length + zeros + body.length) := by
  simp only [fieldOut, List.length_append, padIf_length, List.length_replicate, fieldFill]
  by_cases hl : left = 0#32 <;> by_cases hz : zero = 0#32 <;> simp [hl, hz] <;> (try split) <;> omega


abbrev intRegs : List Nat := [2, 6, 12, 14, 15, 16, 17, 28, 29]

/-- The invariant of `fmt_int`'s digit loop at `&fmt_int+0x30`: `p = sp + 8 + i`, and
the digits produced so far are at `p + 1`. -/
structure IntLoop (x : Nat → BitVec 64) (sp T : Addr) (ν0 : Mem) (i : Nat) (y : Nat → BitVec 64) (ν : Mem)
    (body : List Byte) : Prop where
  c : Clobbers x y intRegs
  y2 : y 2 = sp
  y0 : y 0 = 0
  y12 : y 12 = sp + BitVec.ofNat 64 (8 + i)
  y15 : y 15 = sp + 8#64
  b1 : 0 < (y 14).toNat
  b2 : (y 14).toNat ≤ 16
  y29 : y 29 = T
  len : body.length = 23 - i
  body : ∀ j < body.length, ν.load (sp + BitVec.ofNat 64 (9 + i + j)) 1 = some (body.getD j 0)
  F : Frame ν0 ν (InR (sp + 8#64) 24)
  K : KeepPerm ν0 ν

/-- `fmt_int`'s exit to `&fmt_int+0x64` with the digits `bd` at `sp + 32 - |bd|`. -/
def IntExit (n : Nat) (x f : Nat → BitVec 64) (os : OS) (sp : Addr) (ν0 : Mem) : Prop :=
  ∀ z ν (bd : List Byte), Clobbers x z intRegs → z 2 = sp → z 0 = 0 →
    z 16 = BitVec.ofNat 64 bd.length → z 15 = sp + BitVec.ofNat 64 (32 - bd.length) → bd.length ≤ 24 →
    (∀ j < bd.length, ν.load (sp + BitVec.ofNat 64 (32 - bd.length + j)) 1 = some (bd.getD j 0)) →
    Frame ν0 ν (InR (sp + 8#64) 24) → KeepPerm ν0 ν → Wp n ⟨&fmt_int+0x64#64, z, f, ν, os⟩

set_option maxHeartbeats 4000000 in
theorem int_iter (n : Nat) (x f : Nat → BitVec 64) (os : OS) (sp T : Addr) (ν0 : Mem)
    (hD : RW ν0 dataLo dataLen) (hsp : &__libc_stack ≤ sp.toNat) (hsp2 : sp.toNat + 48 ≤ &__libc_stack_top)
    (htext : ∀ ν, Frame ν0 ν (InR (sp + 8#64) 24) → textSegment.loaded ν)
    (hT1 : &_etext ≤ T.toNat) (hT2 : T.toNat + 16 ≤ &_etext + 18560)
    (E : IntExit n x f os sp ν0) (i : Nat) (hi : i < 24) (y : Nat → BitVec 64) (ν : Mem) (body : List Byte)
    (L : IntLoop x sp T ν0 i y ν body)
    (next : ∀ i', i = i' + 1 → ∀ y ν body, IntLoop x sp T ν0 i' y ν body → Wp n ⟨&fmt_int+0x30#64, y, f, ν, os⟩) :
    Wp n ⟨&fmt_int+0x30#64, y, f, ν, os⟩ := by
  have hD' := hD.keep L.K; unfold dataLo dataLen at hD'
  have ht := htext ν L.F
  have hr : (y 16 % y 14).toNat < 16 := by
    have := BitVec.umod_lt (y 16) (y := y 14) (by have := L.b1; bv_omega); have := L.b2; bv_omega
  have hy12 := L.y12
  wp_step; wp_step; wp_step; wp_step; wp_step
  rotate_left
  · rw [L.y29]; exact rodata_access ht (by bv_omega) (by bv_omega)
  wp_step; wp_step
  rotate_left
  · rw [hy12]; exact RW.access hD' (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
  generalize (ν.load (y 29 + y 16 % y 14) 1).getD 0 = d
  rw [show BitVec.extractLsb' 0 8 (BitVec.setWidth 64 d) = (d : Byte) from byte_lsb d]
  have hR : RW ν (y 12) 1 := hD'.sub (by bv_omega) (by bv_omega)
  have hF' : Frame ν0 (ν.store (y 12) 1 d) (InR (sp + 8#64) 24) :=
    L.F.trans (frame_store _ _ _ fun a ha => by
      have := inRange_InR (by bv_omega) ha; unfold InR at *; bv_omega)
  have hK' : KeepPerm ν0 (ν.store (y 12) 1 d) := L.K.trans (keepPerm_store _ _ _ _)
  have hl := L.len
  have hbody' : ∀ j < (d :: body).length, (ν.store (y 12) 1 d).load (sp + BitVec.ofNat 64 (8 + i + j)) 1 =
      some ((d :: body).getD j 0) := by
    intro j hj
    cases j with
    | zero => exact load_store_eq _ (by rw [hy12]; bv_omega) hR.2.1
    | succ j =>
      have hj' : j < body.length := by simp at hj; omega
      rw [Mem.load_store_disjoint _ (by bv_omega) (by bv_omega) (by rw [hy12]; bv_omega)]
      rw [show 8 + i + (j + 1) = 9 + i + j by omega]; exact L.body j hj'
  have hy15 := L.y15
  wp_step
  pc_cases
  · wp_step
    pc_cases
    · -- `p` reached the start of the buffer: 24 digits
      have hi0 : i = 0 := by
        (try reg_simp at hpc); rw [hy15, hy12] at hpc; bv_omega
      subst hi0
      wp_step; wp_step
      refine E _ _ (d :: body) (by clob L.c) (by reg_simp; exact L.y2) (by reg_eq L.y0)
        (by reg_simp; rw [L.y0]; simp only [List.length_cons, hl]; rfl) (by reg_simp; rw [hy15]; simp only [List.length_cons, hl])
        (by simp only [List.length_cons, hl]; omega) ?_ hF' hK'
      simp only [List.length_cons, hl]; intro j hj
      have := hbody' j (by simp only [List.length_cons, hl]; omega); simpa using this
    · have hi0 : i ≠ 0 := by
        intro h0; subst h0; (try reg_simp at hpc); rw [hy15, hy12] at hpc; exact hpc rfl
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      wp_step
      refine next i' rfl _ _ (d :: body) ⟨by clob L.c, by reg_eq L.y2, by reg_eq L.y0, ?_, by reg_eq hy15,
        by reg_eq L.b1, by reg_eq L.b2, by reg_eq L.y29, by simp only [List.length_cons, hl]; omega, ?_, hF', hK'⟩
      · reg_simp; rw [hy12]; bv_omega
      · intro j hj; rw [show 9 + i' + j = 8 + (i' + 1) + j by omega]; exact hbody' j hj
  · wp_step; wp_step; wp_step; wp_step; wp_step
    refine E _ _ (d :: body) (by clob L.c) (by reg_simp; exact L.y2) (by reg_eq L.y0) ?_ ?_
      (by simp only [List.length_cons, hl]; omega) ?_ hF' hK'
    · reg_simp; rw [hy15, hy12]; simp only [List.length_cons, hl]; bv_omega
    · reg_simp; rw [hy15, hy12]; simp only [List.length_cons, hl]; bv_omega
    · simp only [List.length_cons, hl]; intro j hj
      rw [show 32 - (23 - i + 1) + j = 8 + i + j by omega]
      exact hbody' j (by simp only [List.length_cons, hl]; omega)


theorem int_loop (n : Nat) (x f : Nat → BitVec 64) (os : OS) (sp T : Addr) (ν0 : Mem)
    (hD : RW ν0 dataLo dataLen) (hsp : &__libc_stack ≤ sp.toNat) (hsp2 : sp.toNat + 48 ≤ &__libc_stack_top)
    (htext : ∀ ν, Frame ν0 ν (InR (sp + 8#64) 24) → textSegment.loaded ν)
    (hT1 : &_etext ≤ T.toNat) (hT2 : T.toNat + 16 ≤ &_etext + 18560)
    (E : IntExit n x f os sp ν0) :
    ∀ i, i < 24 → ∀ y ν body, IntLoop x sp T ν0 i y ν body → Wp n ⟨&fmt_int+0x30#64, y, f, ν, os⟩ := by
  intro i
  induction i with
  | zero =>
    intro hi y ν body L
    exact int_iter n x f os sp T ν0 hD hsp hsp2 htext hT1 hT2 E 0 hi y ν body L (fun _ h => absurd h (by omega))
  | succ i ih =>
    intro hi y ν body L
    refine int_iter n x f os sp T ν0 hD hsp hsp2 htext hT1 hT2 E _ hi y ν body L ?_
    intro i' h
    cases h; exact ih (by omega)

/-- Bytes `Away` from a sink are outside it. -/
theorem Sink.Away.keep {s : Sink} {b : Addr} {m : Nat} {sp : Addr} (h : s.Away b m sp)
    (hl : b.toNat + m < 2 ^ 64) (hOl : s.o.toNat + 32 < 2 ^ 64) (hf : s.fp ≠ 0 → FilePtr s.fp)
    {a : Addr} (ha : InR b m a) : ¬ InR s.o 32 a ∧ s.Keep a ∧ ¬ s.foot a := by
  obtain ⟨-, h2, h3, h4⟩ := h
  unfold Disj at h2; unfold InR at ha
  refine ⟨fun h => by unfold InR at h; bv_omega, ⟨fun h => by unfold InR at h; bv_omega, fun h0 => ?_, fun h0 => ?_⟩, ?_⟩
  · have := h3 h0; have := hf h0; unfold Disj at *; unfold FilePtr at *
    exact ⟨fun h => by unfold InR at h; bv_omega, fun h => by unfold InR at h; bv_omega⟩
  · have := h4 h0; unfold Disj at *; exact fun h => by unfold InR at h; bv_omega
  · unfold Sink.foot InR; intro h
    rcases h with h | ⟨h0, h⟩ | ⟨h0, h⟩
    · bv_omega
    · have := h3 h0; have := hf h0; unfold Disj at *; unfold FilePtr at *; bv_omega
    · have := h4 h0; unfold Disj at *; bv_omega

theorem SinkOk.frame' {μ ν : Mem} {os : OS} {s : Sink} {acc : List Byte} {S : Addr → Prop}
    (h : SinkOk μ os s acc) (hF : Frame μ ν S) (hK : KeepPerm μ ν)
    (hS : ∀ a, S a → ¬ InR s.o 32 a ∧ s.Keep a) : SinkOk ν os s acc :=
  ⟨h.1.frame hF hK (fun a ha => (hS a ha).2) rfl, hF.load h.2 fun i hi ha => by
    have hOl := h.1.1.1.lt
    exact (hS _ ha).1 (by unfold InR; bv_omega)⟩

theorem disj_one {a b : Addr} {n m : Nat} (hn : n ≤ 1) (h : ¬ InR b m a) : Disj a n b m := by
  unfold InR at h; unfold Disj; omega

theorem minus_byte : postText.getD 636 0 = 45 := by decide +kernel

theorem minus_bytes {μ : Mem} (hs : textSegment.loaded μ) (k : Nat) (hk : k ≤ 1) :
    Bytes μ &"-"#64 (List.replicate k 45) := by
  unfold Bytes; simp only [List.length_replicate]
  have ha : (&"-"#64).toNat = 1073799920 := rfl
  refine ⟨by unfold DataRange; omega, ⟨by omega, fun i hi => ?_⟩, fun i hi => ?_⟩
  · have : i = 0 := by omega
    subst this
    obtain ⟨b, hb⟩ := rodata_cell hs (a := &"-"#64) (by decide) (by decide)
    exact ⟨_, by simpa using hb, rfl⟩
  · have : i = 0 := by omega
    subst this
    have := rodata_byte hs 636 (by omega)
    rw [minus_byte, show &_etext#64 + BitVec.ofNat 64 636 = &"-"#64 + BitVec.ofNat 64 0 by decide] at this
    have h1 := load_one_some this
    obtain ⟨v, hv⟩ := h1
    rw [hv]; congr 1
    have := load_one this; rw [hv] at this; simp only [Option.getD_some] at this
    have hk1 : k = 1 := by omega
    subst hk1; simp only [List.getD_eq_getElem?_getD, List.replicate, List.getElem?_cons_zero, Option.getD_some]
    have h := congrArg BitVec.toNat this
    have hv := v.isLt
    simp only [BitVec.toNat_setWidth, Nat.reduceMul] at h hv ⊢
    apply BitVec.eq_of_toNat_eq; (try simp only [BitVec.toNat_ofNat] at h ⊢); omega


/-- What `fmt_int` may write: its frame and `field`'s, the sink, and `spec->zero`. -/
def intFoot (sp spec : Addr) (s : Sink) (a : Addr) : Prop :=
  InR (sp - 320#64) 320 a ∨ s.foot a ∨ InR (spec + 4#64) 4 a

/-- A bound on the length of `fmt_int`'s output. -/
def intMax (width : BitVec 64) (prec : BitVec 32) : Nat := max width.toNat (26 + prec.toInt.toNat)

/-- The continuation of `fmt_int`. -/
def IntK (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (s : Sink) (acc : List Byte)
    (width : BitVec 64) (prec : BitVec 32) : Prop :=
  ∀ x' μ' os' out, Clobbers x x' callerSaved → Frame μ μ' (intFoot (x 2) (x 11) s) → KeepPerm μ μ' →
    textSegment.loaded μ' → SinkOk μ' os' s (acc ++ out) → out.length ≤ intMax width prec →
    os'.fs = os.fs → os'.fds = os.fds → Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os'⟩

/-- `fmt_int`'s stack pointer `x 2 - 48`. -/
abbrev isp (x : Nat → BitVec 64) : Addr := x 2 + 18446744073709551568#64

set_option maxHeartbeats 16000000 in
/-- `fmt_int` at `&fmt_int+0x7c`: the call `field(o, sp, "-", neg, zeros, body, n)`. -/
theorem int_call (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (s : Sink) (acc : List Byte)
    (left zero zv : BitVec 32) (width : BitVec 64) (prec : BitVec 32)
    (hD : RW μ dataLo dataLen) (hsp : SpOk 320 (x 2))
    (hs : s.Ok (x 2)) (hso : SinkOk μ os s acc) (ho : x 10 = s.o)
    (spRW : RW μ (x 11) 24) (spAl : (x 11).toNat % 8 = 0) (spA : s.Away (x 11) 24 (x 2))
    (hleft : μ.load (x 11) 4 = some left) (hwidth : μ.load (x 11 + 8#64) 8 = some width)
    (hneg : x 13 = 0#64 ∨ x 13 = 1#64) (hroom : s.Room acc (intMax width prec))
    (k : IntK n x f μ os s acc width prec)
    (z : Nat → BitVec 64) (ν : Mem) (zeros : Nat) (bd : List Byte)
    (hz : Clobbers x z intRegs) (hz2 : z 2 = isp x) (hz0 : z 0 = 0) (hz14 : z 14 = BitVec.ofNat 64 zeros)
    (hz16 : z 16 = BitVec.ofNat 64 bd.length) (hz15 : z 15 = isp x + BitVec.ofNat 64 (32 - bd.length))
    (hbl : bd.length ≤ 24)
    (hbd : ∀ j < bd.length, ν.load (isp x + BitVec.ofNat 64 (32 - bd.length + j)) 1 = some (bd.getD j 0))
    (hbound : (x 13).toNat + zeros + bd.length ≤ 26 + prec.toInt.toNat)
    (hF : Frame μ ν (fun a => InR (isp x) 48 a ∨ InR (x 11 + 4#64) 4 a)) (hK : KeepPerm μ ν)
    (htext : textSegment.loaded ν) (hra : ν.load (isp x + 40#64) 8 = some (x 1))
    (hzv : ν.load (x 11 + 4#64) 4 = some zv) :
    Wp n ⟨&fmt_int+0x7c#64, z, f, ν, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hOl := hso.1.1.1.lt
  have hf : s.fp ≠ 0 → FilePtr s.fp := fun h0 => (hso.1.2.2.1 h0).1
  have hsl := spRW.1.lt
  have hsa := spA.1; unfold AboveSp at hsa
  have hstk : s.Away (isp x) 48 (isp x) := Sink.away_stack hs hf (by bv_omega) (by bv_omega)
  have hso' : SinkOk ν os s acc := hso.frame' hF hK fun a ha => by
    rcases ha with ha | ha
    · exact (hstk.keep (by bv_omega) hOl hf ha).imp_right And.left
    · exact (spA.keep (by bv_omega) hOl hf (a := a) (by unfold InR at *; bv_omega)).imp_right And.left
  have hD' := hD.keep hK; unfold dataLo dataLen at hD'
  have hnl : (x 13).toNat ≤ 1 := by rcases hneg with h | h <;> rw [h] <;> decide
  wp_step; wp_step; wp_step
  refine field_spec n _ f ν os s acc left zv width (List.replicate (x 13).toNat 45) zeros bd
    (by reg_eq hz0) (hD.keep hK) htext ?_ ?_ hso' ?_ (by reg_simp; rw [hz 11 (by decide)]; exact spRW.keep hK)
    (by reg_simp; rw [hz 11 (by decide)]; exact spAl) ?_ ?_ (by reg_simp; rw [hz 11 (by decide)]; exact hzv) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · reg_simp; rw [hz2]; unfold SpOk
    rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  · reg_simp; rw [hz2]; exact hs.mono (by bv_omega)
  · reg_simp; rw [hz 10 (by decide)]; exact ho
  · reg_simp; rw [hz 11 (by decide), hz2]; exact spA.mono (by bv_omega)
  · reg_simp; rw [hz 11 (by decide)]
    exact hF.load hleft fun i hi h => by rcases h with h | h <;> unfold InR at h <;> bv_omega
  · reg_simp; rw [hz 11 (by decide)]
    exact hF.load hwidth fun i hi h => by rcases h with h | h <;> unfold InR at h <;> bv_omega
  · reg_simp; exact minus_bytes htext _ hnl
  · simp only [List.length_replicate]; reg_simp; rw [hz2]
    have hw := hso'.1.1.2.2
    refine ⟨Or.inl (by rw [show (1073799920#64 : Addr).toNat = 1073799920 from rfl]; omega), disj_one hnl (rodata_not_w htext (by decide) (by decide) hw), fun h0 => ?_,
      fun h0 => disj_one hnl (rodata_not_w htext (by decide) (by decide) ((hso'.1.2.2.2 h0).2.2.1.2.2))⟩
    have := hf h0; unfold FilePtr at this; unfold Disj
    rw [show (1073799920#64 : Addr).toNat = 1073799920 from rfl]; omega
  · simp only [List.length_replicate]; reg_simp; rw [hz 13 (by decide)]
    rcases hneg with h | h <;> rw [h] <;> rfl
  · reg_eq hz14
  · reg_simp; rw [hz15]
    refine ⟨(hD'.sub (by bv_omega) (by bv_omega)).1, (hD'.sub (by bv_omega) (by bv_omega)).2.1, fun j hj => ?_⟩
    rw [show isp x + BitVec.ofNat 64 (32 - bd.length) + BitVec.ofNat 64 j =
      isp x + BitVec.ofNat 64 (32 - bd.length + j) by bv_omega]
    exact hbd j hj
  · reg_simp; rw [hz15, hz2]
    exact (Sink.away_stack hs hf (by bv_omega) (by bv_omega)).mono (by bv_omega)
  · reg_eq hz16
  · simp only [List.length_replicate]
    have := BitVec.toInt_lt (x := prec); omega
  · refine hroom.mono ?_
    rw [fieldOut_length]; simp only [List.length_replicate]; unfold intMax; omega
  · intro x' μ' os' hc hF' hK' ht' hso'' hfs hfds
    have hx2 : x' 2 = isp x := by rw [hc 2 (by decide)]; reg_simp; exact hz2
    have hra' : μ'.load (x' 2 + 40#64) 8 = some (x 1) := by
      rw [hx2]; refine hF'.load hra fun i hi h => ?_
      unfold fieldBig at h; reg_simp at h; rw [hz2] at h
      rcases h with h | h
      · unfold InR at h; bv_omega
      · exact (hstk.keep (by bv_omega) hOl hf (a := isp x + 40#64 + BitVec.ofNat 64 i)
          (by unfold InR; bv_omega)).2.2 h
    have hD2 := (hD.keep hK).keep hK'; unfold dataLo dataLen at hD2
    reg_simp; simp only [BitVec.reduceAnd, BitVec.reduceNot]
    wp_step
    rotate_left
    · exact ⟨(RW.access hD2 (b := x' 2 + 40#64) (m := 8) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩
        (by bvo)).1, ⟨_, hra'⟩, (RW.access hD2 (b := x' 2 + 40#64) (m := 8) (by bv_omega) (by bv_omega)
        ⟨by omega, by omega⟩ (by bvo)).2.1⟩
    rw [hra']; simp only [Option.getD_some]
    wp_step; wp_step
    refine k _ μ' os' _ ?_ ?_ (hK.trans hK') ht' hso'' ?_ hfs hfds
    · intro j hj
      by_cases h1 : j = 1
      · subst h1; reg_simp
      by_cases h2 : j = 2
      · subst h2; reg_simp; rw [hx2]; bv_omega
      simp only [updX, h1, h2, false_and, if_false]
      rw [hc j hj]; simp only [updX, h1, show j ≠ 12 by intro e; subst e; exact hj (by decide), false_and, if_false]
      exact hz j (by simp only [List.mem_cons, List.not_mem_nil, or_false, callerSaved] at hj ⊢; omega)
    · refine (hF.mono fun a h => ?_).trans (hF'.mono fun a h => ?_)
      · unfold intFoot; rcases h with h | h
        · left; unfold InR at *; bv_omega
        · right; right; exact h
      · unfold intFoot; unfold fieldBig at h; reg_simp at h; rw [hz2] at h; rcases h with h | h
        · left; unfold InR at *; bv_omega
        · right; left; exact h
    · rw [fieldOut_length]; simp only [List.length_replicate]; unfold intMax; omega

theorem sext_nonneg (p : BitVec 32) (h : ¬ (BitVec.signExtend 64 p).slt 0 = true) :
    (BitVec.signExtend 64 p).toNat = p.toNat ∧ p.toInt.toNat = p.toNat ∧ p.toNat < 2 ^ 31 := by
  have hm : p.msb = false := by
    revert h; bv_decide
  have h1 : p.toNat < 2 ^ 31 := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt] at hm; omega
  refine ⟨?_, ?_, h1⟩
  · rw [BitVec.toNat_signExtend]; simp [hm, BitVec.toNat_setWidth]; omega
  · rw [BitVec.toInt_eq_toNat_of_msb hm]; simp

set_option maxHeartbeats 16000000 in
/-- `fmt_int` at `&fmt_int+0x64`: computing `zeros` from the precision. -/
theorem int_tail (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (s : Sink) (acc : List Byte)
    (left zero : BitVec 32) (width : BitVec 64) (prec : BitVec 32)
    (hD : RW μ dataLo dataLen) (hsp : SpOk 320 (x 2))
    (hs : s.Ok (x 2)) (hso : SinkOk μ os s acc) (ho : x 10 = s.o)
    (spRW : RW μ (x 11) 24) (spAl : (x 11).toNat % 8 = 0) (spA : s.Away (x 11) 24 (x 2))
    (hleft : μ.load (x 11) 4 = some left) (hzero : μ.load (x 11 + 4#64) 4 = some zero)
    (hwidth : μ.load (x 11 + 8#64) 8 = some width) (hprec : μ.load (x 11 + 16#64) 4 = some prec)
    (hneg : x 13 = 0#64 ∨ x 13 = 1#64) (hroom : s.Room acc (intMax width prec))
    (k : IntK n x f μ os s acc width prec)
    (z : Nat → BitVec 64) (ν : Mem) (bd : List Byte)
    (hz : Clobbers x z intRegs) (hz2 : z 2 = isp x) (hz0 : z 0 = 0)
    (hz16 : z 16 = BitVec.ofNat 64 bd.length) (hz15 : z 15 = isp x + BitVec.ofNat 64 (32 - bd.length))
    (hbl : bd.length ≤ 24)
    (hbd : ∀ j < bd.length, ν.load (isp x + BitVec.ofNat 64 (32 - bd.length + j)) 1 = some (bd.getD j 0))
    (hF : Frame μ ν (InR (isp x) 48)) (hK : KeepPerm μ ν)
    (htext : textSegment.loaded ν) (hra : ν.load (isp x + 40#64) 8 = some (x 1)) :
    Wp n ⟨&fmt_int+0x64#64, z, f, ν, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hsl := spRW.1.lt
  have hsa := spA.1; unfold AboveSp at hsa
  have hD' := hD.keep hK; unfold dataLo dataLen at hD'
  have hz11 : z 11 = x 11 := hz 11 (by decide)
  have hnS : ∀ (m : Nat) (b : Addr), 0 < m → b.toNat + m ≤ (x 11).toNat + 24 → (x 11).toNat ≤ b.toNat →
      ∀ i < m, ¬ InR (isp x) 48 (b + BitVec.ofNat 64 i) := by
    intro m b _ h1 h2 i hi h; unfold InR at h; bv_omega
  have hp' : ν.load (z 11 + 16#64) 4 = some prec := by
    rw [hz11]; exact hF.load hprec (hnS 4 _ (by omega) (by bv_omega) (by bv_omega))
  have hz' : ν.load (x 11 + 4#64) 4 = some zero := hF.load hzero (hnS 4 _ (by omega) (by bv_omega) (by bv_omega))
  have hF1 : Frame μ ν (fun a => InR (isp x) 48 a ∨ InR (x 11 + 4#64) 4 a) := hF.mono fun a h => .inl h
  have hK' := spRW.keep hK
  wp_step
  rotate_left
  · have hA := RW.access hK' (b := z 11 + 16#64) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩
      (by rw [hz11]; bvo)
    exact ⟨hA.1, ⟨_, hp'⟩, hA.2.1⟩
  rw [hp']; simp only [Option.getD_some]
  wp_step; wp_step
  have hnl : (x 13).toNat ≤ 1 := by rcases hneg with h | h <;> rw [h] <;> decide
  pc_cases
  · have hpn : prec.toInt < 0 := by
      have := BitVec.toInt_signExtend_of_le (x := prec) (v := 64) (by omega)
      have h0 : BitVec.toInt (0 : BitVec 64) = 0 := by decide
      simp only [BitVec.slt, decide_eq_true_eq] at hpc; omega
    refine int_call n x f μ os s acc left zero zero width prec hD hsp hs hso ho spRW spAl spA hleft hwidth
      hneg hroom k _ ν (if bd.length = 0 then 1 else 0) bd (by clob hz) (by reg_eq hz2) (by reg_eq hz0) ?_
      (by reg_eq hz16) (by reg_eq hz15) hbl hbd ?_ hF1 hK htext hra hz'
    · reg_simp; rw [hz16]
      rcases Nat.eq_zero_or_pos bd.length with h0 | h0
      · rw [if_pos (by rw [h0]; decide), if_pos h0]; rfl
      · rw [if_neg (by bv_omega), if_neg (by omega)]; rfl
    · split <;> omega
  · obtain ⟨hp1, hp2, hp3⟩ := sext_nonneg prec hpc
    have KS : ∀ (zeros : Nat) (y : Nat → BitVec 64), Clobbers x y intRegs → y 2 = isp x → y 0 = 0 →
        y 14 = BitVec.ofNat 64 zeros → y 16 = BitVec.ofNat 64 bd.length →
        y 15 = isp x + BitVec.ofNat 64 (32 - bd.length) → (x 13).toNat + zeros + bd.length ≤ 26 + prec.toNat →
        Wp n ⟨&fmt_int+0x78#64, y, f, ν, os⟩ := by
      intro zeros y hy hy2 hy0 hy14 hy16 hy15 hb
      have hy11 : y 11 = x 11 := hy 11 (by decide)
      wp_step
      rotate_left
      · rw [hy11]; exact RW.access hK' (b := x 11 + 4#64) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩
          (by bvo)
      rw [hy11]
      refine int_call n x f μ os s acc left zero (BitVec.extractLsb' 0 32 (0 : BitVec 64)) width prec hD hsp hs hso ho spRW spAl spA hleft hwidth
        hneg hroom k y _ zeros bd hy hy2 hy0 hy14 hy16 hy15 hbl ?_ (by rw [hp2]; exact hb) ?_
        (hK.trans (keepPerm_store _ _ _ _)) ?_ ?_ ?_
      · intro j hj
        rw [Mem.load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega)]; exact hbd j hj
      · exact hF1.trans (frame_store _ _ _ fun a ha => .inr (inRange_InR (by bv_omega) ha))
      · exact loaded_store_w _ htext (hK'.sub (b := x 11 + 4#64) (m := 4) (by bv_omega) (by bv_omega)).2.2
      · rw [Mem.load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega)]; exact hra
      · exact load_store_eq _ rfl (hK'.sub (b := x 11 + 4#64) (m := 4) (by bv_omega) (by bv_omega)).2.1
    wp_step; wp_step
    pc_cases
    · wp_step; wp_step
      refine KS (prec.toNat - bd.length) _ (by clob hz) (by reg_eq hz2) (by reg_eq hz0) ?_ (by reg_eq hz16)
        (by reg_eq hz15) (by omega)
      reg_simp; rw [hz16] at hpc ⊢; bv_omega
    · exact KS 0 _ (by clob hz) (by reg_eq hz2) (by reg_eq hz0) (by reg_simp; rfl) (by reg_eq hz16)
        (by reg_eq hz15) (by omega)


set_option maxHeartbeats 16000000 in
/-- `fmt_int` at `&fmt_int+0x18`, with the digit table `T` in `t4`. -/
theorem int_b53c (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (s : Sink) (acc : List Byte)
    (left zero : BitVec 32) (width : BitVec 64) (prec : BitVec 32)
    (hD : RW μ dataLo dataLen) (hsp : SpOk 320 (x 2))
    (hs : s.Ok (x 2)) (hso : SinkOk μ os s acc) (ho : x 10 = s.o)
    (spRW : RW μ (x 11) 24) (spAl : (x 11).toNat % 8 = 0) (spA : s.Away (x 11) 24 (x 2))
    (hleft : μ.load (x 11) 4 = some left) (hzero : μ.load (x 11 + 4#64) 4 = some zero)
    (hwidth : μ.load (x 11 + 8#64) 8 = some width) (hprec : μ.load (x 11 + 16#64) 4 = some prec)
    (hneg : x 13 = 0#64 ∨ x 13 = 1#64) (hb1 : 0 < (x 14).toNat) (hb2 : (x 14).toNat ≤ 16)
    (hroom : s.Room acc (intMax width prec)) (k : IntK n x f μ os s acc width prec)
    (T : Addr) (hT1 : &_etext ≤ T.toNat) (hT2 : T.toNat + 16 ≤ &_etext + 18560)
    (y : Nat → BitVec 64) (ν1 : Mem) (hy : Clobbers x y intRegs) (hy2 : y 2 = isp x) (hy0 : y 0 = 0)
    (hy16 : y 16 = x 12) (hy14 : y 14 = x 14) (hy29 : y 29 = T)
    (hF : Frame μ ν1 (InR (isp x) 48)) (hK : KeepPerm μ ν1)
    (htext : textSegment.loaded ν1) (hra : ν1.load (isp x + 40#64) 8 = some (x 1)) :
    Wp n ⟨&fmt_int+0x18#64, y, f, ν1, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD1 := hD.keep hK
  have E : IntExit n x f os (isp x) ν1 := by
    intro z ν bd hz hz2 hz0 hz16 hz15 hbl hbd hF' hK'
    have hFt : Frame μ ν (InR (isp x) 48) := hF.trans (hF'.mono fun a h => by unfold InR at *; bv_omega)
    exact int_tail n x f μ os s acc left zero width prec hD hsp hs hso ho spRW spAl spA hleft hzero hwidth
      hprec hneg hroom k z ν bd hz hz2 hz0 hz16 hz15 hbl hbd hFt (hK.trans hK')
      (Frame.text htext hF' fun a h => by unfold InR at h; bv_omega)
      (hF'.load hra fun i hi h => by unfold InR at h; bv_omega)
  wp_step
  pc_cases
  · wp_step; wp_step
    exact E _ ν1 [] (by clob hy) (by reg_eq hy2) (by reg_eq hy0) (by reg_simp; rw [hpc]; rfl)
      (by reg_simp; rw [hy2]; rfl) (by simp) (by simp) (Frame.refl _ _) (KeepPerm.refl _)
  · wp_step; wp_step; wp_step
    refine int_loop n x f os (isp x) T ν1 hD1 (by bv_omega) (by bv_omega)
      (fun ν h => Frame.text htext h fun a h => by unfold InR at h; bv_omega) hT1 hT2 E 23 (by omega) _ ν1 []
      ⟨by clob hy, by reg_eq hy2, by reg_eq hy0, by reg_simp; rw [hy2]; try rfl, by reg_simp; rw [hy2]; try rfl,
        by reg_simp; rw [hy14]; exact hb1, by reg_simp; rw [hy14]; exact hb2,
        by reg_eq hy29, rfl, by simp, Frame.refl _ _, KeepPerm.refl _⟩

set_option maxHeartbeats 16000000 in
/-- `fmt_int(o, spec, v, neg, base, upper)`. -/
theorem fmt_int_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (s : Sink) (acc : List Byte)
    (left zero : BitVec 32) (width : BitVec 64) (prec : BitVec 32)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ) (hsp : SpOk 320 (x 2))
    (hs : s.Ok (x 2)) (hso : SinkOk μ os s acc) (ho : x 10 = s.o)
    (spRW : RW μ (x 11) 24) (spAl : (x 11).toNat % 8 = 0) (spA : s.Away (x 11) 24 (x 2))
    (hleft : μ.load (x 11) 4 = some left) (hzero : μ.load (x 11 + 4#64) 4 = some zero)
    (hwidth : μ.load (x 11 + 8#64) 8 = some width) (hprec : μ.load (x 11 + 16#64) 4 = some prec)
    (hneg : x 13 = 0#64 ∨ x 13 = 1#64) (hb1 : 0 < (x 14).toNat) (hb2 : (x 14).toNat ≤ 16)
    (hroom : s.Room acc (intMax width prec)) (k : IntK n x f μ os s acc width prec) :
    Wp n ⟨&fmt_int#64, x, f, μ, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hD; unfold dataLo dataLen at hD'
  wp_step; wps hD'
  mem_let ν1
  have hK1 : KeepPerm μ ν1 := by simp only [ν1]; keep_perm
  have hF1 : Frame μ ν1 (InR (isp x) 48) := by simp only [ν1]; stack_frame
  have hra : ν1.load (isp x + 40#64) 8 = some (x 1) := by simp only [ν1, isp]; mem_simp hD'
  have ht1 : textSegment.loaded ν1 := Frame.text htext hF1 fun a h => by unfold InR isp at h; bv_omega
  wp_step; wp_step
  pc_cases
  · wp_step; wp_step; wp_step
    exact int_b53c n x f μ os s acc left zero width prec hD hsp hs hso ho spRW spAl spA hleft hzero hwidth
      hprec hneg hb1 hb2 hroom k &"0123456789abcdef"#64 (by decide) (by decide) _ ν1 (by clob (fun _ _ => rfl)) (by reg_simp)
      (by reg_eq hx0) (by reg_simp) (by reg_simp) (by reg_simp) hF1 hK1 ht1 hra
  · wp_step; wp_step
    exact int_b53c n x f μ os s acc left zero width prec hD hsp hs hso ho spRW spAl spA hleft hzero hwidth
      hprec hneg hb1 hb2 hroom k &"0123456789ABCDEF"#64 (by decide) (by decide) _ ν1 (by clob (fun _ _ => rfl)) (by reg_simp)
      (by reg_eq hx0) (by reg_simp) (by reg_simp) (by reg_simp) hF1 hK1 ht1 hra

end JuicySteak.Image
