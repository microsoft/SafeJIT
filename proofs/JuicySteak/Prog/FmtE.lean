import JuicySteak.Prog.Fmt
import JuicySteak.Prog.Bignum
namespace JuicySteak.Image
open JuicySteak.Proc Mem

theorem store_load_self {μ : Mem} {a : Addr} {n : Nat} {w : BitVec (8 * n)} (h : μ.load a n = some w) :
    μ.store a n w = μ := by
  funext x
  unfold store
  split
  · rename_i hx
    simp only [inRange, decide_eq_true_eq] at hx
    obtain ⟨c, hc, hv⟩ := load_byte_val h _ hx
    have hxa : a + BitVec.ofNat 64 (x - a).toNat = x := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    rw [hxa] at hc; rw [hc]; simp only [Option.map_some, ← hv]
  · rfl

theorem sext32_lt {k : BitVec 32} (h : k.toNat < 2 ^ 31) :
    BitVec.signExtend 64 k = BitVec.ofNat 64 k.toNat := by
  have : k < 2147483648#32 := by rw [BitVec.lt_def]; simpa using h
  have e : BitVec.ofNat 64 k.toNat = k.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e]; bv_decide

theorem sext_dec (i : Nat) (hi : i < 2 ^ 31) (h0 : i ≠ 0) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 i) - 1#32) = BitVec.ofNat 64 (i - 1) := by
  have : (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 i) - 1#32).toNat = i - 1 := by
    simp [BitVec.toNat_sub]; omega
  rw [sext32_lt (by omega), this]

theorem sext_dec' (i : Nat) (hi : i + 1 < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (i + 1) + 18446744073709551615#64)) =
      BitVec.ofNat 64 i := by
  have : (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (i + 1) + 18446744073709551615#64)).toNat = i := by
    have : BitVec.ofNat 64 (i + 1) + 18446744073709551615#64 = BitVec.ofNat 64 i := by bv_omega
    rw [this]; simp; omega
  rw [sext32_lt (by omega), this]

theorem sext_dec0 :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 0) - 1#32) = 18446744073709551615#64 := by
  decide

theorem tie_len (a b : Nat) (h1 : b + 3 ≤ a) (h2 : a < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64
      (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a) - BitVec.extractLsb' 0 32 (BitVec.ofNat 64 b)) +
        18446744073709551613#64)) <<< 32#6 >>> 32#6 = BitVec.ofNat 64 (a - b - 3) := by
  have e1 : (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a) - BitVec.extractLsb' 0 32 (BitVec.ofNat 64 b)).toNat =
      a - b := by
    simp [BitVec.toNat_sub]; omega
  rw [sext32_lt (k := BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a) - BitVec.extractLsb' 0 32 (BitVec.ofNat 64 b))
    (by rw [e1]; omega), e1]
  have e2 : BitVec.ofNat 64 (a - b) + 18446744073709551613#64 = BitVec.ofNat 64 (a - b - 3) := by bv_omega
  have e3 : (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (a - b - 3))).toNat = a - b - 3 := by simp; omega
  rw [e2, sext32_lt (by rw [e3]; omega), e3]
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : a - b - 3 < 2 ^ 64)]; omega

theorem sext_add (p c : Nat) (h : p + c < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 p + BitVec.ofNat 64 c)) =
      BitVec.ofNat 64 (p + c) := by
  have : BitVec.ofNat 64 p + BitVec.ofNat 64 c = BitVec.ofNat 64 (p + c) := by bv_omega
  have h2 : (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (p + c))).toNat = p + c := by simp; omega
  rw [this, sext32_lt (by rw [h2]; omega), h2]

/-! ## `%e`: `fmt_e` -/

/-- `fmt_e`'s stack pointer `x 2 - 944`. -/
abbrev esp (x : Nat → BitVec 64) : Addr := x 2 + 18446744073709550672#64

/-- `fmt_e`'s statics: the big integer `x` (516 bytes) and `edig` (780 bytes, at `+520`). -/
def eStatic : Addr := &x#64

/-- What `fmt_e` may write: its frame and those below, the sink, `spec->zero`, and its statics. -/
def eFoot (sp spec : Addr) (s : Sink) (a : Addr) : Prop :=
  InR (sp - 1072#64) 1072 a ∨ s.foot a ∨ InR (spec + 4#64) 4 a ∨ InR eStatic 1300 a

/-- A bound on the length of `fmt_e`'s output. -/
def eMax (width : BitVec 64) (prec : BitVec 32) : Nat := max width.toNat (14 + prec.toInt.toNat)

/-- `fmt_e`'s output contains an `e`: lowercase and a finite argument. -/
def EWant (x f : Nat → BitVec 64) : Prop := x 12 = 0 ∧ f 10 >>> 52#6 &&& 2047#64 ≠ 2047#64

/-- The continuation of `fmt_e`. -/
def EK (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (s : Sink) (acc : List Byte)
    (width : BitVec 64) (prec : BitVec 32) : Prop :=
  ∀ x' μ' os' out, Clobbers x x' callerSaved → Frame μ μ' (eFoot (x 2) (x 11) s) → KeepPerm μ μ' →
    textSegment.loaded μ' → SinkOk μ' os' s (acc ++ out) → out.length ≤ eMax width prec →
    os'.fs = os.fs → os'.fds = os.fds → (EWant x f → (101#8 : Byte) ∈ acc ++ out) →
    Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os'⟩

/-- `fmt_e`'s saved-register slots (other than `s10`, `s11`). -/
def eSaves : List (Nat × Nat) :=
  [(936, 1), (928, 8), (920, 9), (912, 18), (904, 19), (896, 20), (888, 21), (880, 22), (872, 23),
    (864, 24), (856, 25)]

abbrev eClob : List Nat := callerSaved ++ [1, 2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25]

/-- The fixed facts of a `fmt_e` call (entry memory `μ`). -/
structure ECtx (x : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32) (width : BitVec 64)
    (acc0 : List Byte) (E : Nat) : Prop where
  x0 : x 0 = 0
  D : RW μ dataLo dataLen
  sp : SpOk 1072 (x 2)
  ok : s.Ok (x 2)
  o : x 10 = s.o
  spRW : RW μ (x 11) 24
  spAl : (x 11).toNat % 8 = 0
  spA : s.Away (x 11) 24 (x 2)
  spS : Disj (x 11) 24 eStatic 1300
  stA : s.Away eStatic 1300 (x 2)
  left : μ.load (x 11) 4 = some left
  width : μ.load (x 11 + 8#64) 8 = some width
  room : s.Room acc0 E

/-- The state of `fmt_e`'s output phase: the sink holds `acc`. -/
structure ESt (x : Nat → BitVec 64) (r : BitVec 64) (s : Sink) (μ : Mem) (os0 : OS) (zero : BitVec 32) (pv : BitVec 64)
    (TL : Prop) (acc : List Byte) (ν : Mem) (os : OS) : Prop where
  F : Frame μ ν (eFoot (x 2) (x 11) s)
  K : KeepPerm μ ν
  text : textSegment.loaded ν
  so : SinkOk ν os s acc
  sv : ∀ p ∈ eSaves, ν.load (esp x + BitVec.ofNat 64 p.1) 8 = some (x p.2)
  /-- The `s10` slot (only saved on some paths). -/
  s10 : ν.load (esp x + 848#64) 8 = some r
  prec : ν.load (esp x) 8 = some pv
  zero : ν.load (x 11 + 4#64) 4 = some zero
  fs : os.fs = os0.fs
  fds : os.fds = os0.fds
  /-- Once the exponent tail is stored (`TL`), it starts with `e`. -/
  tl : TL → ν.load (esp x + 32#64) 1 = some 101#8

/-- Reaching `fmt_e`'s epilogue with at most `E` bytes emitted. -/
def EEnd (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (os0 : OS) (zero : BitVec 32) (pv : BitVec 64)
    (acc0 : List Byte) (E : Nat) : Prop :=
  ∀ y ν os acc r10, Clobbers x y eClob → y 2 = esp x → ESt x r10 s μ os0 zero pv False acc ν os →
    acc0 <+: acc → acc.length ≤ acc0.length + E → (EWant x f → (101#8 : Byte) ∈ acc) → Wp n ⟨&fmt_e+0x280#64, y, f, ν, os⟩

variable {r10 : BitVec 64} {TL : Prop}

/-- Forget the tail fact. -/
theorem ESt.drop {x : Nat → BitVec 64} {r : BitVec 64} {s : Sink} {μ : Mem} {os0 : OS} {zero : BitVec 32}
    {pv : BitVec 64} {acc : List Byte} {ν : Mem} {os : OS} (P : ESt x r s μ os0 zero pv TL acc ν os) :
    ESt x r s μ os0 zero pv False acc ν os := { P with tl := False.elim }

/-- Replace the tail fact. -/
theorem ESt.retl {TL' : Prop} {x : Nat → BitVec 64} {r : BitVec 64} {s : Sink} {μ : Mem} {os0 : OS}
    {zero : BitVec 32} {pv : BitVec 64} {acc : List Byte} {ν : Mem} {os : OS}
    (P : ESt x r s μ os0 zero pv TL acc ν os) (h : TL' → ν.load (esp x + 32#64) 1 = some 101#8) :
    ESt x r s μ os0 zero pv TL' acc ν os := { P with tl := h }

theorem load_store_byte0 {μ : Mem} {a : Addr} {n : Nat} (w : BitVec (8 * n)) (hm : μ.mapped a n) (hn : 0 < n) :
    (μ.store a n w).load a 1 = some (w.extractLsb' 0 8) := by
  apply load_of_bytes; intro i hi
  obtain rfl : i = 0 := by omega
  obtain ⟨c, hc, -⟩ := hm.2 0 hn
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at hc
  refine ⟨⟨c.perm, w.extractLsb' 0 8⟩, ?_, ?_⟩
  · simp [Mem.store, inRange, hn, hc]
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [BitVec.getLsbD_extractLsb', hj]

theorem mem_of_getD {bs : List Byte} (h : 0 < bs.length) (h2 : bs.getD 0 0 = 101#8) : (101#8 : Byte) ∈ bs := by
  cases bs with
  | nil => simp at h
  | cons b t => simp at h2; simp [h2]

set_option maxHeartbeats 4000000 in
theorem e_epi (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (s : Sink) (acc0 : List Byte)
    (left : BitVec 32) (width : BitVec 64) (prec : BitVec 32) (zero : BitVec 32) (pv : BitVec 64)
    (C : ECtx x s μ left width acc0 (eMax width prec)) (k : EK n x f μ os s acc0 width prec) :
    EEnd n x f s μ os zero pv acc0 (eMax width prec) := by
  intro y ν os' acc r10 hy hy2 P hpre hlen he
  obtain ⟨out, rfl⟩ := hpre
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := C.D.keep P.K; unfold dataLo dataLen at hD'
  have l1 : ν.load (x 2 + 18446744073709550672#64 + 936#64) 8 = some (x 1) := P.sv (936, 1) (by decide)
  have l8 : ν.load (x 2 + 18446744073709550672#64 + 928#64) 8 = some (x 8) := P.sv (928, 8) (by decide)
  have l9 : ν.load (x 2 + 18446744073709550672#64 + 920#64) 8 = some (x 9) := P.sv (920, 9) (by decide)
  have l18 : ν.load (x 2 + 18446744073709550672#64 + 912#64) 8 = some (x 18) := P.sv (912, 18) (by decide)
  have l19 : ν.load (x 2 + 18446744073709550672#64 + 904#64) 8 = some (x 19) := P.sv (904, 19) (by decide)
  have l20 : ν.load (x 2 + 18446744073709550672#64 + 896#64) 8 = some (x 20) := P.sv (896, 20) (by decide)
  have l21 : ν.load (x 2 + 18446744073709550672#64 + 888#64) 8 = some (x 21) := P.sv (888, 21) (by decide)
  have l22 : ν.load (x 2 + 18446744073709550672#64 + 880#64) 8 = some (x 22) := P.sv (880, 22) (by decide)
  have l23 : ν.load (x 2 + 18446744073709550672#64 + 872#64) 8 = some (x 23) := P.sv (872, 23) (by decide)
  have l24 : ν.load (x 2 + 18446744073709550672#64 + 864#64) 8 = some (x 24) := P.sv (864, 24) (by decide)
  have l25 : ν.load (x 2 + 18446744073709550672#64 + 856#64) 8 = some (x 25) := P.sv (856, 25) (by decide)
  wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'
  rw [hy2]; simp only [l1, l8, l9, l18, l19, l20, l21, l22, l23, l24, l25, Option.getD_some]
  wp_step; wp_step
  refine k _ _ _ out (clobbers_restore hy ?_ (by clobbers)) P.F P.K P.text P.so (by rw [List.length_append] at hlen; omega) P.fs P.fds he
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reg_simp <;> first | (rw [hy2]; bv_omega) | rfl


/-- Writes that keep the output-phase state: in `eFoot`, but not the saved slots, `prec`
or `spec->zero`. -/
def ESafe (x : Nat → BitVec 64) (s : Sink) (a : Addr) : Prop :=
  eFoot (x 2) (x 11) s a ∧ ¬ InR (esp x + 848#64) 96 a ∧ ¬ InR (esp x) 8 a ∧ ¬ InR (x 11 + 4#64) 4 a


namespace ECtx
variable {x : Nat → BitVec 64} {s : Sink} {μ : Mem} {left : BitVec 32} {width : BitVec 64}
  {acc0 : List Byte} {E : Nat}

theorem sp1 (C : ECtx x s μ left width acc0 E) : SpOk 128 (esp x) := by
  have hsp' := C.sp; unfold SpOk at hsp' ⊢
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp' ⊢
  bv_omega

theorem ok1 (C : ECtx x s μ left width acc0 E) : s.Ok (esp x) := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  exact C.ok.mono (by bv_omega)


theorem mod (C : ECtx x s μ left width acc0 E) {os0 : OS} {zero : BitVec 32} {pv : BitVec 64} {acc acc' : List Byte} {ν ν' : Mem} {os os' : OS} {S : Addr → Prop}
    (P : ESt x r10 s μ os0 zero pv TL acc ν os) (hF : Frame ν ν' S) (hS : ∀ a, S a → ESafe x s a)
    (hT : TL → ∀ a, S a → ¬ InR (esp x + 32#64) 1 a)
    (hK : KeepPerm ν ν') (ht : textSegment.loaded ν') (hso : SinkOk ν' os' s acc')
    (hfs : os'.fs = os.fs) (hfds : os'.fds = os.fds) : ESt x r10 s μ os0 zero pv TL acc' ν' os' := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hsl := C.spRW.1.lt
  refine ⟨P.F.trans (hF.mono fun a h => (hS a h).1), P.K.trans hK, ht, hso, fun p hp => ?_, ?_, ?_, ?_,
    hfs.trans P.fs, hfds.trans P.fds, fun h => hF.load (P.tl h) fun i hi h' => hT h _ h' (by unfold InR; bv_omega)⟩
  · refine hF.load (P.sv p hp) fun i hi h => (hS _ h).2.1 ?_
    simp only [eSaves, List.mem_cons, List.not_mem_nil, or_false] at hp
    unfold InR
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> bv_omega
  · exact hF.load P.s10 fun i hi h => (hS _ h).2.1 (by unfold InR; bv_omega)
  · exact hF.load P.prec fun i hi h => (hS _ h).2.2.1 (by unfold InR; bv_omega)
  · exact hF.load P.zero fun i hi h => (hS _ h).2.2.2 (by unfold InR; bv_omega)


/-- `out` called with `fmt_e`'s stack pointer. -/
theorem safe_out (C : ECtx x s μ left width acc0 E) {ν : Mem} {os : OS} {acc : List Byte}
    (hso : SinkOk ν os s acc) : ∀ a, outFoot (esp x) s a → ESafe x s a := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hOl := hso.1.1.1.lt
  have hsl := C.spRW.1.lt
  obtain ⟨-, ho, hfd, hb⟩ := C.ok
  obtain ⟨sa1, sa2, sa3, sa4⟩ := C.spA
  unfold AboveSp at ho sa1; unfold Disj at sa2
  intro a h
  unfold outFoot Sink.foot at h
  rcases h with h | h | ⟨h0, h⟩ | ⟨h0, h⟩
  · refine ⟨.inl ?_, ?_, ?_, ?_⟩ <;> unfold InR at * <;> bv_omega
  · refine ⟨.inr (.inl (.inl h)), ?_, ?_, ?_⟩ <;> unfold InR at * <;> bv_omega
  · have hf := (hso.1.2.2.1 h0).1; unfold FilePtr at hf
    have := sa3 h0; unfold Disj at this
    refine ⟨.inr (.inl (.inr (.inl ⟨h0, h⟩))), ?_, ?_, ?_⟩ <;> unfold InR at * <;> bv_omega
  · have hB := ((hso.1.2.2.2 h0).2.2.1).1.lt
    have := (hb h0).1; unfold AboveSp at this
    have := sa4 h0; unfold Disj at this
    refine ⟨.inr (.inl (.inr (.inr ⟨h0, h⟩))), ?_, ?_, ?_⟩ <;> unfold InR at * <;> bv_omega

/-- `out` called with `fmt_e`'s stack pointer keeps the exponent tail. -/
theorem out_tl (C : ECtx x s μ left width acc0 E) {ν : Mem} {os : OS} {acc : List Byte}
    (hso : SinkOk ν os s acc) : ∀ a, outFoot (esp x) s a → ¬ InR (esp x + 32#64) 1 a := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hOl := hso.1.1.1.lt
  have hsl := C.spRW.1.lt
  obtain ⟨-, ho, hfd, hb⟩ := C.ok
  obtain ⟨sa1, sa2, sa3, sa4⟩ := C.spA
  unfold AboveSp at ho sa1; unfold Disj at sa2
  intro a h
  unfold outFoot Sink.foot at h
  rcases h with h | h | ⟨h0, h⟩ | ⟨h0, h⟩
  · unfold InR at *; bv_omega
  · unfold InR at *; bv_omega
  · have hf := (hso.1.2.2.1 h0).1; unfold FilePtr at hf
    have := sa3 h0; unfold Disj at this
    unfold InR at *; bv_omega
  · have hB := ((hso.1.2.2.2 h0).2.2.1).1.lt
    have := (hb h0).1; unfold AboveSp at this
    have := sa4 h0; unfold Disj at this
    unfold InR at *; bv_omega

/-- `__stdio_write` called with `fmt_e`'s stack pointer. -/
theorem write_out (C : ECtx x s μ left width acc0 E) (h0 : s.fp ≠ 0) :
    ∀ a, writeFoot (esp x) s.fp a → outFoot (esp x) s a := by
  intro a h
  unfold writeFoot at h; unfold outFoot Sink.foot
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  rcases h with h | h
  · left; unfold InR at *; bv_omega
  · exact .inr (.inr (.inl ⟨h0, h⟩))

theorem safe_write (C : ECtx x s μ left width acc0 E) {ν : Mem} {os : OS} {acc : List Byte}
    (hso : SinkOk ν os s acc) (h0 : s.fp ≠ 0) : ∀ a, writeFoot (esp x) s.fp a → ESafe x s a :=
  fun a h => C.safe_out hso a (C.write_out h0 a h)

/-- The store to `len`. -/
theorem safe_len (C : ECtx x s μ left width acc0 E) {ν : Mem} {os : OS} {acc : List Byte}
    (hso : SinkOk ν os s acc) : ∀ a, InR (s.o + 24#64) 8 a → ESafe x s a :=
  fun a h => C.safe_out hso a (.inr (.inl h))

/-- A store into the buffer. -/
theorem safe_buf (C : ECtx x s μ left width acc0 E) {ν : Mem} {os : OS} {acc : List Byte}
    (hso : SinkOk ν os s acc) (h0 : s.fp = 0) {j : Nat} (hj : j < s.lim) :
    ∀ a, InR (s.buf + BitVec.ofNat 64 j) 1 a → ESafe x s a := by
  intro a h
  have hB := ((hso.1.2.2.2 h0).2.2.1).1.lt
  exact C.safe_out hso a (.inr (.inr (.inr ⟨h0, by unfold InR at *; bv_omega⟩)))

theorem buf_tl (C : ECtx x s μ left width acc0 E) {ν : Mem} {os : OS} {acc : List Byte}
    (hso : SinkOk ν os s acc) (h0 : s.fp = 0) {j : Nat} (hj : j < s.lim) :
    ∀ a, InR (s.buf + BitVec.ofNat 64 j) 1 a → ¬ InR (esp x + 32#64) 1 a := by
  intro a h
  have hB := ((hso.1.2.2.2 h0).2.2.1).1.lt
  exact C.out_tl hso a (.inr (.inr (.inr ⟨h0, by unfold InR at *; bv_omega⟩)))

/-- A store into `fmt_e`'s locals `[sp + 16, sp + 848)`. -/
theorem safe_stack8 (C : ECtx x s μ left width acc0 E) : ∀ a, InR (esp x + 8#64) 840 a → ESafe x s a := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hsl := C.spRW.1.lt
  have sa1 := C.spA.1; unfold AboveSp at sa1
  intro a h
  refine ⟨.inl ?_, ?_, ?_, ?_⟩ <;> unfold InR at * <;> bv_omega

theorem safe_stack (C : ECtx x s μ left width acc0 E) : ∀ a, InR (esp x + 16#64) 832 a → ESafe x s a := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hsl := C.spRW.1.lt
  have sa1 := C.spA.1; unfold AboveSp at sa1
  intro a h
  refine ⟨.inl ?_, ?_, ?_, ?_⟩ <;> unfold InR at * <;> bv_omega

end ECtx

/-- `fmt_e`'s 32-byte chunk at `sp + 40` holds `c`. -/
def EChunk (x : Nat → BitVec 64) (ν : Mem) (c : Byte) : Prop :=
  ∀ j < 32, ν.load (esp x + 40#64 + BitVec.ofNat 64 j) 1 = some c

set_option maxHeartbeats 4000000 in
/-- The `fmt_e` pad loop at 0x4000bbf4. -/
theorem e_pad_lpad (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (c : Byte) :
    ∀ r y ν os acc, 0 < r → r < 2 ^ 64 → y 0 = 0 → y 9 = BitVec.ofNat 64 r → y 22 = esp x + 40#64 →
      y 18 = 32#64 → y 24 = s.o → y 2 = esp x → s.Room acc r → ESt x r10 s μ os0 zero pv TL acc ν os →
      EChunk x ν c →
      (∀ y' ν' os', Clobbers y y' (callerSaved ++ [1, 9, 8]) → y' 9 = 0 →
        ESt x r10 s μ os0 zero pv TL (acc ++ List.replicate r c) ν' os' → EChunk x ν' c →
        Wp n ⟨&fmt_e+0x63c#64, y', f, ν', os'⟩) →
      Wp n ⟨&fmt_e+0x618#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hsp1 := C.sp1
  have hs1 := C.ok1
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
  intro y ν os acc hr hrl hy0 hyR hy22 hyK hy24 hy2 hroom P hch k
  have hD' := C.D.keep P.K
  have hD'' := hD'; unfold dataLo dataLen at hD''
  have hsk := Sink.away_stack (X := x 2) (a := esp x + 40#64) (n := 32) C.ok (fun h0 => (P.so.1.2.2.1 h0).1)
    (by bv_omega) (by bv_omega)
  have hsk1 : s.Away (esp x + 40#64) 32 (esp x) := hsk.mono (by bv_omega)
  have mid : ∀ (kk : Nat) (z : Nat → BitVec 64), kk = min r 32 → Clobbers y z (callerSaved ++ [1, 9, 8]) →
      z 0 = 0 → z 2 = esp x → z 9 = y 9 → z 8 = BitVec.ofNat 64 kk → z 10 = s.o →
      z 11 = esp x + 40#64 → Wp n ⟨&fmt_e+0x62c#64, z, f, ν, os⟩ := by
    intro kk z hkk hz hz0 hz2 hzR hzC hz10 hz11
    wp_step; wp_step; wp_step
    refine out_spec' n _ f ν os (by reg_eq hz0) hD' P.text ?_ s ?_ acc P.so (by reg_eq hz10)
      (List.replicate kk c) ?_ ?_ ?_ ?_ ?_
    · reg_simp; rw [hz2]; exact hsp1
    · reg_simp; rw [hz2]; exact hs1
    · reg_simp; rw [List.length_replicate]; exact hzC
    · reg_simp; rw [hz11]
      have hR := hD'.sub (b := esp x + 40#64) (m := kk) (by unfold dataLo; bv_omega)
        (by unfold dataLo dataLen; bv_omega)
      refine ⟨by simpa using hR.1, by simpa using hR.2.1, fun i hi => ?_⟩
      simp only [List.length_replicate] at hi
      rw [hch i (by omega)]; simp [List.getD_eq_getElem?_getD, hi]
    · reg_simp; rw [hz11, hz2, List.length_replicate]; exact hsk1.mono_n (by omega)
    · exact hroom.mono (by simp only [List.length_replicate]; omega)
    intro z2 ν2 os2 hc hF2 hK2 ht2 hso2 hfs2 hfds2
    rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
    reg_simp
    simp only [BitVec.reduceAnd, BitVec.reduceNot]
    reg_simp at hF2
    rw [hz2] at hF2
    have hOl := P.so.1.1.1.lt
    have P2 := C.mod P hF2 (C.safe_out P.so) (fun _ => C.out_tl P.so) hK2 ht2 hso2 hfs2 hfds2
    have hch2 : EChunk x ν2 c := fun j hj => hF2.load (hch j hj) (fun i hi => by
      have : i = 0 := by omega
      subst this
      simpa using hsk1.not_outFoot hsp1 (by bv_omega) hOl (fun h0 => (P.so.1.2.2.1 h0).1) j hj)
    have hkr : kk ≤ r := by omega
    have h8 : (BitVec.ofNat 64 r - BitVec.ofNat 64 kk : BitVec 64) = BitVec.ofNat 64 (r - kk) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hz22 : z 22 = esp x + 40#64 := (hz 22 (by decide)).trans hy22
    have hzK : z 18 = 32#64 := (hz 18 (by decide)).trans hyK
    have hz24 : z 24 = s.o := (hz 24 (by decide)).trans hy24
    wp_step
    pc_cases
    · rw [hzR, hyR, hzC, h8] at hpc
      have hrk : r - kk ≠ 0 := fun e => hpc (by rw [e]; rfl)
      refine ih (r - kk) (by omega) _ ν2 os2 _ (by omega) (by omega) (by reg_simp; exact hz0)
        (by reg_simp; rw [hzR, hyR, hzC, h8]) (by reg_simp; exact hz22) (by reg_simp; exact hzK)
        (by reg_simp; exact hz24) (by reg_simp; exact hz2)
        (hroom.mono (by simp only [List.length_append, List.length_replicate]; omega)) P2 hch2 ?_
      intro y' ν' os' hc' h8' P' hch'
      rw [List.append_assoc, replicate_split r kk c hkr] at P'
      exact k y' ν' os' (Clobbers.trans (by clob hz) hc') h8' P' hch'
    · rw [hzR, hyR, hzC, h8] at hpc
      have hrk : r - kk = 0 := by
        have := congrArg BitVec.toNat (Classical.not_not.mp hpc)
        simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; exact this
      have hkr' : kk = r := by omega
      subst hkr'
      exact k _ ν2 os2 (by clob hz) (by reg_simp; rw [hzR, hyR, hzC, h8, hrk]; rfl) P2 hch2
  wp_step; wp_step; wp_step; wp_step
  pc_cases
  · exact mid r _ (by rw [hyR] at hpc; have := BitVec.not_lt.mp hpc; rw [BitVec.le_def] at this; simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt hrl] at this; omega) (by clob (fun _ _ => rfl)) (by reg_eq hy0) (by reg_eq hy2) (by reg_simp)
      (by reg_simp; exact hyR) (by reg_eq hy24) (by reg_eq hy22)
  · wp_step
    exact mid 32 _ (by rw [hyR] at hpc; rw [BitVec.lt_def] at hpc; simp only [BitVec.toNat_ofNat] at hpc; rw [Nat.mod_eq_of_lt hrl] at hpc; omega) (by clob (fun _ _ => rfl)) (by reg_eq hy0) (by reg_eq hy2) (by reg_simp)
      (by reg_simp; decide) (by reg_eq hy24) (by reg_eq hy22)


set_option maxHeartbeats 4000000 in
/-- The `fmt_e` pad loop at 0x4000bb80. -/
theorem e_pad_zpad (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (c : Byte) :
    ∀ r y ν os acc, 0 < r → r < 2 ^ 64 → y 0 = 0 → y 8 = BitVec.ofNat 64 r → y 22 = esp x + 40#64 →
      y 20 = 32#64 → y 24 = s.o → y 2 = esp x → s.Room acc r → ESt x r10 s μ os0 zero pv TL acc ν os →
      EChunk x ν c →
      (∀ y' ν' os', Clobbers y y' (callerSaved ++ [1, 8, 19]) → y' 8 = 0 →
        ESt x r10 s μ os0 zero pv TL (acc ++ List.replicate r c) ν' os' → EChunk x ν' c →
        Wp n ⟨&fmt_e+0x5c8#64, y', f, ν', os'⟩) →
      Wp n ⟨&fmt_e+0x5a4#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hsp1 := C.sp1
  have hs1 := C.ok1
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
  intro y ν os acc hr hrl hy0 hyR hy22 hyK hy24 hy2 hroom P hch k
  have hD' := C.D.keep P.K
  have hD'' := hD'; unfold dataLo dataLen at hD''
  have hsk := Sink.away_stack (X := x 2) (a := esp x + 40#64) (n := 32) C.ok (fun h0 => (P.so.1.2.2.1 h0).1)
    (by bv_omega) (by bv_omega)
  have hsk1 : s.Away (esp x + 40#64) 32 (esp x) := hsk.mono (by bv_omega)
  have mid : ∀ (kk : Nat) (z : Nat → BitVec 64), kk = min r 32 → Clobbers y z (callerSaved ++ [1, 8, 19]) →
      z 0 = 0 → z 2 = esp x → z 8 = y 8 → z 19 = BitVec.ofNat 64 kk → z 10 = s.o →
      z 11 = esp x + 40#64 → Wp n ⟨&fmt_e+0x5b8#64, z, f, ν, os⟩ := by
    intro kk z hkk hz hz0 hz2 hzR hzC hz10 hz11
    wp_step; wp_step; wp_step
    refine out_spec' n _ f ν os (by reg_eq hz0) hD' P.text ?_ s ?_ acc P.so (by reg_eq hz10)
      (List.replicate kk c) ?_ ?_ ?_ ?_ ?_
    · reg_simp; rw [hz2]; exact hsp1
    · reg_simp; rw [hz2]; exact hs1
    · reg_simp; rw [List.length_replicate]; exact hzC
    · reg_simp; rw [hz11]
      have hR := hD'.sub (b := esp x + 40#64) (m := kk) (by unfold dataLo; bv_omega)
        (by unfold dataLo dataLen; bv_omega)
      refine ⟨by simpa using hR.1, by simpa using hR.2.1, fun i hi => ?_⟩
      simp only [List.length_replicate] at hi
      rw [hch i (by omega)]; simp [List.getD_eq_getElem?_getD, hi]
    · reg_simp; rw [hz11, hz2, List.length_replicate]; exact hsk1.mono_n (by omega)
    · exact hroom.mono (by simp only [List.length_replicate]; omega)
    intro z2 ν2 os2 hc hF2 hK2 ht2 hso2 hfs2 hfds2
    rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
    reg_simp
    simp only [BitVec.reduceAnd, BitVec.reduceNot]
    reg_simp at hF2
    rw [hz2] at hF2
    have hOl := P.so.1.1.1.lt
    have P2 := C.mod P hF2 (C.safe_out P.so) (fun _ => C.out_tl P.so) hK2 ht2 hso2 hfs2 hfds2
    have hch2 : EChunk x ν2 c := fun j hj => hF2.load (hch j hj) (fun i hi => by
      have : i = 0 := by omega
      subst this
      simpa using hsk1.not_outFoot hsp1 (by bv_omega) hOl (fun h0 => (P.so.1.2.2.1 h0).1) j hj)
    have hkr : kk ≤ r := by omega
    have h8 : (BitVec.ofNat 64 r - BitVec.ofNat 64 kk : BitVec 64) = BitVec.ofNat 64 (r - kk) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hz22 : z 22 = esp x + 40#64 := (hz 22 (by decide)).trans hy22
    have hzK : z 20 = 32#64 := (hz 20 (by decide)).trans hyK
    have hz24 : z 24 = s.o := (hz 24 (by decide)).trans hy24
    wp_step
    pc_cases
    · rw [hzR, hyR, hzC, h8] at hpc
      have hrk : r - kk ≠ 0 := fun e => hpc (by rw [e]; rfl)
      refine ih (r - kk) (by omega) _ ν2 os2 _ (by omega) (by omega) (by reg_simp; exact hz0)
        (by reg_simp; rw [hzR, hyR, hzC, h8]) (by reg_simp; exact hz22) (by reg_simp; exact hzK)
        (by reg_simp; exact hz24) (by reg_simp; exact hz2)
        (hroom.mono (by simp only [List.length_append, List.length_replicate]; omega)) P2 hch2 ?_
      intro y' ν' os' hc' h8' P' hch'
      rw [List.append_assoc, replicate_split r kk c hkr] at P'
      exact k y' ν' os' (Clobbers.trans (by clob hz) hc') h8' P' hch'
    · rw [hzR, hyR, hzC, h8] at hpc
      have hrk : r - kk = 0 := by
        have := congrArg BitVec.toNat (Classical.not_not.mp hpc)
        simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; exact this
      have hkr' : kk = r := by omega
      subst hkr'
      exact k _ ν2 os2 (by clob hz) (by reg_simp; rw [hzR, hyR, hzC, h8, hrk]; rfl) P2 hch2
  wp_step; wp_step; wp_step; wp_step
  pc_cases
  · exact mid r _ (by rw [hyR] at hpc; have := BitVec.not_lt.mp hpc; rw [BitVec.le_def] at this; simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt hrl] at this; omega) (by clob (fun _ _ => rfl)) (by reg_eq hy0) (by reg_eq hy2) (by reg_simp)
      (by reg_simp; exact hyR) (by reg_eq hy24) (by reg_eq hy22)
  · wp_step
    exact mid 32 _ (by rw [hyR] at hpc; rw [BitVec.lt_def] at hpc; simp only [BitVec.toNat_ofNat] at hpc; rw [Nat.mod_eq_of_lt hrl] at hpc; omega) (by clob (fun _ _ => rfl)) (by reg_eq hy0) (by reg_eq hy2) (by reg_simp)
      (by reg_simp; decide) (by reg_eq hy24) (by reg_eq hy22)

set_option maxHeartbeats 4000000 in
/-- The `fmt_e` pad loop at 0x4000bc64. -/
theorem e_pad_sfill (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (c : Byte) :
    ∀ r y ν os acc, 0 < r → r < 2 ^ 64 → y 0 = 0 → y 19 = BitVec.ofNat 64 r → y 22 = esp x + 40#64 →
      y 26 = 32#64 → y 24 = s.o → y 2 = esp x → s.Room acc r → ESt x r10 s μ os0 zero pv TL acc ν os →
      EChunk x ν c →
      (∀ y' ν' os', Clobbers y y' (callerSaved ++ [1, 19, 25]) → y' 19 = 0 →
        ESt x r10 s μ os0 zero pv TL (acc ++ List.replicate r c) ν' os' → EChunk x ν' c →
        Wp n ⟨&fmt_e+0x6ac#64, y', f, ν', os'⟩) →
      Wp n ⟨&fmt_e+0x688#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hsp1 := C.sp1
  have hs1 := C.ok1
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
  intro y ν os acc hr hrl hy0 hyR hy22 hyK hy24 hy2 hroom P hch k
  have hD' := C.D.keep P.K
  have hD'' := hD'; unfold dataLo dataLen at hD''
  have hsk := Sink.away_stack (X := x 2) (a := esp x + 40#64) (n := 32) C.ok (fun h0 => (P.so.1.2.2.1 h0).1)
    (by bv_omega) (by bv_omega)
  have hsk1 : s.Away (esp x + 40#64) 32 (esp x) := hsk.mono (by bv_omega)
  have mid : ∀ (kk : Nat) (z : Nat → BitVec 64), kk = min r 32 → Clobbers y z (callerSaved ++ [1, 19, 25]) →
      z 0 = 0 → z 2 = esp x → z 19 = y 19 → z 25 = BitVec.ofNat 64 kk → z 10 = s.o →
      z 11 = esp x + 40#64 → Wp n ⟨&fmt_e+0x69c#64, z, f, ν, os⟩ := by
    intro kk z hkk hz hz0 hz2 hzR hzC hz10 hz11
    wp_step; wp_step; wp_step
    refine out_spec' n _ f ν os (by reg_eq hz0) hD' P.text ?_ s ?_ acc P.so (by reg_eq hz10)
      (List.replicate kk c) ?_ ?_ ?_ ?_ ?_
    · reg_simp; rw [hz2]; exact hsp1
    · reg_simp; rw [hz2]; exact hs1
    · reg_simp; rw [List.length_replicate]; exact hzC
    · reg_simp; rw [hz11]
      have hR := hD'.sub (b := esp x + 40#64) (m := kk) (by unfold dataLo; bv_omega)
        (by unfold dataLo dataLen; bv_omega)
      refine ⟨by simpa using hR.1, by simpa using hR.2.1, fun i hi => ?_⟩
      simp only [List.length_replicate] at hi
      rw [hch i (by omega)]; simp [List.getD_eq_getElem?_getD, hi]
    · reg_simp; rw [hz11, hz2, List.length_replicate]; exact hsk1.mono_n (by omega)
    · exact hroom.mono (by simp only [List.length_replicate]; omega)
    intro z2 ν2 os2 hc hF2 hK2 ht2 hso2 hfs2 hfds2
    rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
    reg_simp
    simp only [BitVec.reduceAnd, BitVec.reduceNot]
    reg_simp at hF2
    rw [hz2] at hF2
    have hOl := P.so.1.1.1.lt
    have P2 := C.mod P hF2 (C.safe_out P.so) (fun _ => C.out_tl P.so) hK2 ht2 hso2 hfs2 hfds2
    have hch2 : EChunk x ν2 c := fun j hj => hF2.load (hch j hj) (fun i hi => by
      have : i = 0 := by omega
      subst this
      simpa using hsk1.not_outFoot hsp1 (by bv_omega) hOl (fun h0 => (P.so.1.2.2.1 h0).1) j hj)
    have hkr : kk ≤ r := by omega
    have h8 : (BitVec.ofNat 64 r - BitVec.ofNat 64 kk : BitVec 64) = BitVec.ofNat 64 (r - kk) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hz22 : z 22 = esp x + 40#64 := (hz 22 (by decide)).trans hy22
    have hzK : z 26 = 32#64 := (hz 26 (by decide)).trans hyK
    have hz24 : z 24 = s.o := (hz 24 (by decide)).trans hy24
    wp_step
    pc_cases
    · rw [hzR, hyR, hzC, h8] at hpc
      have hrk : r - kk ≠ 0 := fun e => hpc (by rw [e]; rfl)
      refine ih (r - kk) (by omega) _ ν2 os2 _ (by omega) (by omega) (by reg_simp; exact hz0)
        (by reg_simp; rw [hzR, hyR, hzC, h8]) (by reg_simp; exact hz22) (by reg_simp; exact hzK)
        (by reg_simp; exact hz24) (by reg_simp; exact hz2)
        (hroom.mono (by simp only [List.length_append, List.length_replicate]; omega)) P2 hch2 ?_
      intro y' ν' os' hc' h8' P' hch'
      rw [List.append_assoc, replicate_split r kk c hkr] at P'
      exact k y' ν' os' (Clobbers.trans (by clob hz) hc') h8' P' hch'
    · rw [hzR, hyR, hzC, h8] at hpc
      have hrk : r - kk = 0 := by
        have := congrArg BitVec.toNat (Classical.not_not.mp hpc)
        simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; exact this
      have hkr' : kk = r := by omega
      subst hkr'
      exact k _ ν2 os2 (by clob hz) (by reg_simp; rw [hzR, hyR, hzC, h8, hrk]; rfl) P2 hch2
  wp_step; wp_step; wp_step; wp_step
  pc_cases
  · exact mid r _ (by rw [hyR] at hpc; have := BitVec.not_lt.mp hpc; rw [BitVec.le_def] at this; simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt hrl] at this; omega) (by clob (fun _ _ => rfl)) (by reg_eq hy0) (by reg_eq hy2) (by reg_simp)
      (by reg_simp; exact hyR) (by reg_eq hy24) (by reg_eq hy22)
  · wp_step
    exact mid 32 _ (by rw [hyR] at hpc; rw [BitVec.lt_def] at hpc; simp only [BitVec.toNat_ofNat] at hpc; rw [Nat.mod_eq_of_lt hrl] at hpc; omega) (by clob (fun _ _ => rfl)) (by reg_eq hy0) (by reg_eq hy2) (by reg_simp)
      (by reg_simp; decide) (by reg_eq hy24) (by reg_eq hy22)

set_option maxHeartbeats 4000000 in
/-- The `fmt_e` pad loop at 0x4000bd08. -/
theorem e_pad_zfill (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (c : Byte) :
    ∀ r y ν os acc, 0 < r → r < 2 ^ 64 → y 0 = 0 → y 19 = BitVec.ofNat 64 r → y 22 = esp x + 40#64 →
      y 25 = 32#64 → y 24 = s.o → y 2 = esp x → s.Room acc r → ESt x r10 s μ os0 zero pv TL acc ν os →
      EChunk x ν c →
      (∀ y' ν' os', Clobbers y y' (callerSaved ++ [1, 19, 23]) → y' 19 = 0 →
        ESt x r10 s μ os0 zero pv TL (acc ++ List.replicate r c) ν' os' → EChunk x ν' c →
        Wp n ⟨&fmt_e+0x750#64, y', f, ν', os'⟩) →
      Wp n ⟨&fmt_e+0x72c#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hsp1 := C.sp1
  have hs1 := C.ok1
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
  intro y ν os acc hr hrl hy0 hyR hy22 hyK hy24 hy2 hroom P hch k
  have hD' := C.D.keep P.K
  have hD'' := hD'; unfold dataLo dataLen at hD''
  have hsk := Sink.away_stack (X := x 2) (a := esp x + 40#64) (n := 32) C.ok (fun h0 => (P.so.1.2.2.1 h0).1)
    (by bv_omega) (by bv_omega)
  have hsk1 : s.Away (esp x + 40#64) 32 (esp x) := hsk.mono (by bv_omega)
  have mid : ∀ (kk : Nat) (z : Nat → BitVec 64), kk = min r 32 → Clobbers y z (callerSaved ++ [1, 19, 23]) →
      z 0 = 0 → z 2 = esp x → z 19 = y 19 → z 23 = BitVec.ofNat 64 kk → z 10 = s.o →
      z 11 = esp x + 40#64 → Wp n ⟨&fmt_e+0x740#64, z, f, ν, os⟩ := by
    intro kk z hkk hz hz0 hz2 hzR hzC hz10 hz11
    wp_step; wp_step; wp_step
    refine out_spec' n _ f ν os (by reg_eq hz0) hD' P.text ?_ s ?_ acc P.so (by reg_eq hz10)
      (List.replicate kk c) ?_ ?_ ?_ ?_ ?_
    · reg_simp; rw [hz2]; exact hsp1
    · reg_simp; rw [hz2]; exact hs1
    · reg_simp; rw [List.length_replicate]; exact hzC
    · reg_simp; rw [hz11]
      have hR := hD'.sub (b := esp x + 40#64) (m := kk) (by unfold dataLo; bv_omega)
        (by unfold dataLo dataLen; bv_omega)
      refine ⟨by simpa using hR.1, by simpa using hR.2.1, fun i hi => ?_⟩
      simp only [List.length_replicate] at hi
      rw [hch i (by omega)]; simp [List.getD_eq_getElem?_getD, hi]
    · reg_simp; rw [hz11, hz2, List.length_replicate]; exact hsk1.mono_n (by omega)
    · exact hroom.mono (by simp only [List.length_replicate]; omega)
    intro z2 ν2 os2 hc hF2 hK2 ht2 hso2 hfs2 hfds2
    rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
    reg_simp
    simp only [BitVec.reduceAnd, BitVec.reduceNot]
    reg_simp at hF2
    rw [hz2] at hF2
    have hOl := P.so.1.1.1.lt
    have P2 := C.mod P hF2 (C.safe_out P.so) (fun _ => C.out_tl P.so) hK2 ht2 hso2 hfs2 hfds2
    have hch2 : EChunk x ν2 c := fun j hj => hF2.load (hch j hj) (fun i hi => by
      have : i = 0 := by omega
      subst this
      simpa using hsk1.not_outFoot hsp1 (by bv_omega) hOl (fun h0 => (P.so.1.2.2.1 h0).1) j hj)
    have hkr : kk ≤ r := by omega
    have h8 : (BitVec.ofNat 64 r - BitVec.ofNat 64 kk : BitVec 64) = BitVec.ofNat 64 (r - kk) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hz22 : z 22 = esp x + 40#64 := (hz 22 (by decide)).trans hy22
    have hzK : z 25 = 32#64 := (hz 25 (by decide)).trans hyK
    have hz24 : z 24 = s.o := (hz 24 (by decide)).trans hy24
    wp_step
    pc_cases
    · rw [hzR, hyR, hzC, h8] at hpc
      have hrk : r - kk ≠ 0 := fun e => hpc (by rw [e]; rfl)
      refine ih (r - kk) (by omega) _ ν2 os2 _ (by omega) (by omega) (by reg_simp; exact hz0)
        (by reg_simp; rw [hzR, hyR, hzC, h8]) (by reg_simp; exact hz22) (by reg_simp; exact hzK)
        (by reg_simp; exact hz24) (by reg_simp; exact hz2)
        (hroom.mono (by simp only [List.length_append, List.length_replicate]; omega)) P2 hch2 ?_
      intro y' ν' os' hc' h8' P' hch'
      rw [List.append_assoc, replicate_split r kk c hkr] at P'
      exact k y' ν' os' (Clobbers.trans (by clob hz) hc') h8' P' hch'
    · rw [hzR, hyR, hzC, h8] at hpc
      have hrk : r - kk = 0 := by
        have := congrArg BitVec.toNat (Classical.not_not.mp hpc)
        simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; exact this
      have hkr' : kk = r := by omega
      subst hkr'
      exact k _ ν2 os2 (by clob hz) (by reg_simp; rw [hzR, hyR, hzC, h8, hrk]; rfl) P2 hch2
  wp_step; wp_step; wp_step; wp_step
  pc_cases
  · exact mid r _ (by rw [hyR] at hpc; have := BitVec.not_lt.mp hpc; rw [BitVec.le_def] at this; simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt hrl] at this; omega) (by clob (fun _ _ => rfl)) (by reg_eq hy0) (by reg_eq hy2) (by reg_simp)
      (by reg_simp; exact hyR) (by reg_eq hy24) (by reg_eq hy22)
  · wp_step
    exact mid 32 _ (by rw [hyR] at hpc; rw [BitVec.lt_def] at hpc; simp only [BitVec.toNat_ofNat] at hpc; rw [Nat.mod_eq_of_lt hrl] at hpc; omega) (by clob (fun _ _ => rfl)) (by reg_eq hy0) (by reg_eq hy2) (by reg_simp)
      (by reg_simp; decide) (by reg_eq hy24) (by reg_eq hy22)

theorem clob_sub_e {l : List Nat} (hl : ∀ j ∈ l, j ∈ [1, 2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25]) :
    ∀ j, j ∈ callerSaved ++ l → j ∈ eClob := by
  intro j hj
  rcases List.mem_append.mp hj with h | h
  · exact List.mem_append.mpr (.inl h)
  · exact List.mem_append.mpr (.inr (hl j h))

theorem exists_bytes {ν : Mem} {p : Addr} {m : Nat} (hd : DataRange p m) (hr : ν.readable p m) :
    ∃ bs : List Byte, bs.length = m ∧ Bytes ν p bs := by
  have h : ∀ i < m, ∃ v : Byte, ν.load (p + BitVec.ofNat 64 i) 1 = some v := fun i hi =>
    (readable_byte hd hr hi).2.1
  refine ⟨List.ofFn (n := m) fun i => Classical.choose (h i i.2), by simp, ?_, ?_, fun i hi => ?_⟩
  · simpa using hd
  · simpa using hr
  · simp only [List.length_ofFn] at hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi]
    simpa using Classical.choose_spec (h i hi)

theorem chunk_fill40 {ν : Mem} {b : Addr} {w : BitVec 64} {c : Byte}
    (hw : ∀ i : Fin 8, w.extractLsb' (8 * i.val) 8 = c) (hm : ν.mapped (b + 40#64) 32) :
    ∀ j < 32, ((((ν.store (b + 40#64) 8 w).store (b + 48#64) 8 w).store (b + 56#64) 8 w).store
      (b + 64#64) 8 w).load (b + 40#64 + BitVec.ofNat 64 j) 1 = some c := by
  rw [show b + 48#64 = b + 40#64 + 8#64 by bv_omega, show b + 56#64 = b + 40#64 + 16#64 by bv_omega,
    show b + 64#64 = b + 40#64 + 24#64 by bv_omega]
  exact chunk_fill hw hm

namespace ECtx
variable {x : Nat → BitVec 64} {s : Sink} {μ : Mem} {left : BitVec 32} {width : BitVec 64}
  {acc0 : List Byte} {E : Nat}

theorem spec_nf (C : ECtx x s μ left width acc0 E) {ν : Mem} {os : OS} {acc : List Byte}
    (hso : SinkOk ν os s acc) {i : Nat} (hi : i < 4 ∨ (8 ≤ i ∧ i < 24)) :
    ¬ eFoot (x 2) (x 11) s (x 11 + BitVec.ofNat 64 i) := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hOl := hso.1.1.1.lt
  have hsl := C.spRW.1.lt
  obtain ⟨sa1, sa2, sa3, sa4⟩ := C.spA
  have hS := C.spS
  unfold AboveSp at sa1; unfold Disj at sa2 hS; unfold eStatic at hS
  intro h
  unfold eFoot Sink.foot eStatic at h
  rcases h with h | (h | ⟨h0, h⟩ | ⟨h0, h⟩) | h | h
  · unfold InR at h; bv_omega
  · unfold InR at h; bv_omega
  · have := sa3 h0; unfold Disj at this; unfold InR at h
    have hf := (hso.1.2.2.1 h0).1; unfold FilePtr at hf; bv_omega
  · have := sa4 h0; unfold Disj at this
    have hB := ((hso.1.2.2.2 h0).2.2.1).1.lt
    unfold InR at h; bv_omega
  · unfold InR at h; bv_omega
  · unfold InR at h; bv_omega

theorem leftAt (C : ECtx x s μ left width acc0 E) {os0 : OS} {zero : BitVec 32} {pv : BitVec 64}
    {acc : List Byte} {ν : Mem} {os : OS} (P : ESt x r10 s μ os0 zero pv TL acc ν os) :
    ν.load (x 11) 4 = some left :=
  P.F.load C.left fun i hi => C.spec_nf P.so (.inl hi)

theorem widthAt (C : ECtx x s μ left width acc0 E) {os0 : OS} {zero : BitVec 32} {pv : BitVec 64}
    {acc : List Byte} {ν : Mem} {os : OS} (P : ESt x r10 s μ os0 zero pv TL acc ν os) :
    ν.load (x 11 + 8#64) 8 = some width :=
  P.F.load C.width fun i hi => by
    have := C.spec_nf P.so (i := 8 + i) (.inr ⟨by omega, by omega⟩)
    rwa [← ofNat_add_ofNat] at this

/-- Storing the 32-byte chunk at `sp + 40`. -/
theorem chunk (C : ECtx x s μ left width acc0 E) {os0 : OS} {zero : BitVec 32} {pv : BitVec 64}
    {acc : List Byte} {ν : Mem} {os : OS} (P : ESt x r10 s μ os0 zero pv TL acc ν os) {w : BitVec 64} {c : Byte}
    (hw : ∀ i : Fin 8, w.extractLsb' (8 * i.val) 8 = c) :
    ESt x r10 s μ os0 zero pv TL acc ((((ν.store (esp x + 40#64) 8 w).store (esp x + 48#64) 8 w).store
      (esp x + 56#64) 8 w).store (esp x + 64#64) 8 w) os ∧
    EChunk x ((((ν.store (esp x + 40#64) 8 w).store (esp x + 48#64) 8 w).store
      (esp x + 56#64) 8 w).store (esp x + 64#64) 8 w) c := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := C.D.keep P.K
  have hD'' := hD'; unfold dataLo dataLen at hD''
  have hm : ν.mapped (esp x + 40#64) 32 := by
    have h := (hD'.sub (b := esp x + 40#64) (m := 32) (by unfold dataLo; bv_omega)
      (by unfold dataLo dataLen; bv_omega)).2.1
    exact ⟨h.1, fun i hi => let ⟨c, hc, _⟩ := h.2 i hi; ⟨c, hc, rfl⟩⟩
  refine ⟨C.mod P (S := InR (esp x + 40#64) 32) (by stack_frame) (fun a h => C.safe_stack a (by unfold InR at *; bv_omega))
    (fun _ a h => by unfold InR at *; bv_omega) (by keep_perm) ?_ ?_ rfl rfl,
    chunk_fill40 hw hm⟩
  · exact Frame.text P.text (S := InR (esp x + 40#64) 32) (by stack_frame) fun a h => by unfold InR at h; bv_omega
  · have hOl := P.so.1.1.1.lt
    have hkeep : ∀ a, InR (esp x + 40#64) 32 a → s.Keep a := fun a h => by
      obtain ⟨-, ho, hfd, hb⟩ := C.ok
      unfold AboveSp at ho
      unfold InR at h
      refine ⟨fun h' => by unfold InR at h'; bv_omega, fun h0 => ?_, fun h0 => ?_⟩
      · have hf := (P.so.1.2.2.1 h0).1; unfold FilePtr at hf
        exact ⟨fun h' => by unfold InR at h'; bv_omega, fun h' => by unfold InR at h'; bv_omega⟩
      · have := (hb h0).1; unfold AboveSp at this
        exact fun h' => by unfold InR at h'; bv_omega
    have hF : Frame ν ((((ν.store (esp x + 40#64) 8 w).store (esp x + 48#64) 8 w).store
      (esp x + 56#64) 8 w).store (esp x + 64#64) 8 w) (InR (esp x + 40#64) 32) := by stack_frame
    exact ⟨P.so.1.frame hF (by keep_perm) hkeep rfl, hF.load P.so.2 fun i hi h => by
      have := hkeep _ h; obtain ⟨-, ho, -, -⟩ := C.ok; unfold AboveSp at ho; unfold InR at h; bv_omega⟩

/-- A store into `fmt_e`'s locals. -/
theorem stk (C : ECtx x s μ left width acc0 E) {os0 : OS} {zero : BitVec 32} {pv : BitVec 64}
    {acc : List Byte} {ν : Mem} {os : OS} (P : ESt x r10 s μ os0 zero pv TL acc ν os) {a : Addr} {m : Nat}
    (v : BitVec (8 * m)) (h1 : (esp x).toNat + 8 ≤ a.toNat) (h2 : a.toNat + m ≤ (esp x).toNat + 848)
    (h32 : TL → (esp x).toNat + 33 ≤ a.toNat ∨ a.toNat + m ≤ (esp x).toNat + 32 := by exact fun h => h.elim) :
    ESt x r10 s μ os0 zero pv TL acc (ν.store a m v) os := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := C.D.keep P.K
  have hF : Frame ν (ν.store a m v) (InR a m) :=
    frame_store _ _ _ fun b h => by simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega
  have hw : ν.writable a m := (hD'.sub (b := a) (m := m) (by unfold dataLo; bv_omega)
      (by unfold dataLo dataLen; bv_omega)).2.2
  have hOl := P.so.1.1.1.lt
  have hkeep : ∀ a, InR (esp x + 8#64) 840 a → s.Keep a := fun a h => by
    obtain ⟨-, ho, hfd, hb⟩ := C.ok
    unfold AboveSp at ho
    unfold InR at h
    refine ⟨fun h' => by unfold InR at h'; bv_omega, fun h0 => ?_, fun h0 => ?_⟩
    · have hf := (P.so.1.2.2.1 h0).1; unfold FilePtr at hf
      exact ⟨fun h' => by unfold InR at h'; bv_omega, fun h' => by unfold InR at h'; bv_omega⟩
    · have := (hb h0).1; unfold AboveSp at this
      exact fun h' => by unfold InR at h'; bv_omega
  have hkeep' : ∀ b, InR a m b → s.Keep b := fun b h => hkeep b (by unfold InR at *; bv_omega)
  refine C.mod P hF (fun b h => C.safe_stack8 b (by unfold InR at *; bv_omega)) (fun hT b h => by
      have := h32 hT; unfold InR at *; bv_omega) (keepPerm_store _ _ _ _)
    (Segment.loaded_store textSegment_perm_w P.text _ hw)
    ⟨P.so.1.frame hF (keepPerm_store _ _ _ _) hkeep' rfl, hF.load P.so.2 fun i hi h => by
      have := hkeep' _ h; obtain ⟨-, ho, -, -⟩ := C.ok; unfold AboveSp at ho; unfold InR at h; bv_omega⟩ rfl rfl

/-- Storing the exponent tail `v` at `32(sp)`. -/
theorem tail32 (C : ECtx x s μ left width acc0 E) {f : Nat → BitVec 64} {os0 : OS} {zero : BitVec 32}
    {pv : BitVec 64} {acc : List Byte} {ν : Mem} {os : OS} (P : ESt x r10 s μ os0 zero pv TL acc ν os)
    (v : BitVec (8 * 2)) (hv : EWant x f → v.extractLsb' 0 8 = 101#8) :
    ESt x r10 s μ os0 zero pv (EWant x f) acc (ν.store (esp x + 32#64) 2 v) os := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := C.D.keep P.K
  have hA := hD'.sub (b := esp x + 32#64) (m := 2) (by unfold dataLo; bv_omega)
    (by unfold dataLo dataLen; bv_omega)
  have hm : ν.mapped (esp x + 32#64) 2 :=
    ⟨hA.2.1.1, fun i hi => let ⟨c, hc, _⟩ := hA.2.1.2 i hi; ⟨c, hc, rfl⟩⟩
  exact (C.stk P.drop v (by bv_omega) (by bv_omega)).retl fun h => by
    rw [load_store_byte0 _ hm (by decide), hv h]

/-- A store into `fmt_e`'s statics. -/
theorem sta (C : ECtx x s μ left width acc0 E) {os0 : OS} {zero : BitVec 32} {pv : BitVec 64}
    {acc : List Byte} {ν : Mem} {os : OS} (P : ESt x r10 s μ os0 zero pv TL acc ν os) {a : Addr} {m : Nat}
    (v : BitVec (8 * m)) (h1 : eStatic.toNat ≤ a.toNat) (h2 : a.toNat + m ≤ eStatic.toNat + 1300) :
    ESt x r10 s μ os0 zero pv TL acc (ν.store a m v) os := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := C.D.keep P.K
  have he : eStatic.toNat = &x := rfl
  have hF : Frame ν (ν.store a m v) (InR a m) :=
    frame_store _ _ _ fun b h => by simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega
  have hw : ν.writable a m := (hD'.sub (b := a) (m := m) (by unfold dataLo; bv_omega)
      (by unfold dataLo dataLen; bv_omega)).2.2
  have hOl := P.so.1.1.1.lt
  have hS := C.spS; unfold Disj at hS
  obtain ⟨-, sa2, sa3, sa4⟩ := C.stA
  unfold Disj at sa2
  have hkeep : ∀ b, InR a m b → s.Keep b := fun b h => by
    unfold InR at h
    refine ⟨fun h' => by unfold InR at h'; bv_omega, fun h0 => ?_, fun h0 => ?_⟩
    · have := sa3 h0; unfold Disj at this
      exact ⟨fun h' => by unfold InR at h'; bv_omega, fun h' => by unfold InR at h'; bv_omega⟩
    · have := sa4 h0; unfold Disj at this
      have hB := ((P.so.1.2.2.2 h0).2.2.1).1.lt
      exact fun h' => by unfold InR at h'; bv_omega
  refine C.mod P hF (fun b h => ?_) (fun _ b h => by
      have hsl := C.spRW.1.lt; unfold InR at *; bv_omega) (keepPerm_store _ _ _ _)
    (Segment.loaded_store textSegment_perm_w P.text _ hw)
    ⟨P.so.1.frame hF (keepPerm_store _ _ _ _) hkeep rfl, hF.load P.so.2 fun i hi h => by
      unfold InR at h; bv_omega⟩ rfl rfl
  have hsl := C.spRW.1.lt
  unfold InR at h
  refine ⟨.inr (.inr (.inr ?_)), ?_, ?_, ?_⟩ <;> unfold InR <;> bv_omega

/-- Arbitrary changes confined to the statics (e.g. a `bn` call on `x`). -/
theorem staF (C : ECtx x s μ left width acc0 E) {os0 : OS} {zero : BitVec 32} {pv : BitVec 64}
    {acc : List Byte} {ν ν' : Mem} {os : OS} (P : ESt x r10 s μ os0 zero pv TL acc ν os) {a : Addr} {m : Nat}
    (hF : Frame ν ν' (InR a m)) (hK : KeepPerm ν ν') (ht : textSegment.loaded ν')
    (h1 : eStatic.toNat ≤ a.toNat) (h2 : a.toNat + m ≤ eStatic.toNat + 1300) :
    ESt x r10 s μ os0 zero pv TL acc ν' os := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have he : eStatic.toNat = &x := rfl
  have hOl := P.so.1.1.1.lt
  have hS := C.spS; unfold Disj at hS
  obtain ⟨-, sa2, sa3, sa4⟩ := C.stA
  unfold Disj at sa2
  have hkeep : ∀ b, InR a m b → s.Keep b := fun b h => by
    unfold InR at h
    refine ⟨fun h' => by unfold InR at h'; bv_omega, fun h0 => ?_, fun h0 => ?_⟩
    · have := sa3 h0; unfold Disj at this
      exact ⟨fun h' => by unfold InR at h'; bv_omega, fun h' => by unfold InR at h'; bv_omega⟩
    · have := sa4 h0; unfold Disj at this
      have hB := ((P.so.1.2.2.2 h0).2.2.1).1.lt
      exact fun h' => by unfold InR at h'; bv_omega
  refine C.mod P hF (fun b h => ?_) (fun _ b h => by
      have hsl := C.spRW.1.lt; unfold InR at *; bv_omega) hK ht
    ⟨P.so.1.frame hF hK hkeep rfl, hF.load P.so.2 fun i hi h => by
      unfold InR at h; bv_omega⟩ rfl rfl
  have hsl := C.spRW.1.lt
  unfold InR at h
  refine ⟨.inr (.inr (.inr ?_)), ?_, ?_, ?_⟩ <;> unfold InR <;> bv_omega

/-- `__bn_mulpow` on the statics, called with `fmt_e`'s stack pointer. -/
theorem staMp (C : ECtx x s μ left width acc0 E) {os0 : OS} {zero : BitVec 32} {pv : BitVec 64}
    {acc : List Byte} {ν ν' : Mem} {os : OS} (P : ESt x r10 s μ os0 zero pv TL acc ν os)
    (hF : Frame ν ν' (mpFoot (esp x) eStatic)) (hK : KeepPerm ν ν') (ht : textSegment.loaded ν') :
    ESt x r10 s μ os0 zero pv TL acc ν' os := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have he : eStatic.toNat = &x := rfl
  have hOl := P.so.1.1.1.lt
  have hsl := C.spRW.1.lt
  have hS := C.spS; unfold Disj at hS
  obtain ⟨-, ho, hfd, hb⟩ := C.ok
  obtain ⟨sa1, -, -, -⟩ := C.spA
  unfold AboveSp at ho sa1
  obtain ⟨-, sa2, sa3, sa4⟩ := C.stA
  unfold Disj at sa2
  have hA : ∀ a, mpFoot (esp x) eStatic a → ESafe x s a ∧ ¬ InR s.o 32 a ∧ s.Keep a := by
    intro a h
    unfold mpFoot at h
    rcases h with h | h
    · unfold InR at h
      have k1 : ∀ h0 : s.fp ≠ 0, ¬ InR s.fp 4 a ∧ ¬ InR (s.fp + 16#64) 8 a := fun h0 => by
        have := sa3 h0; unfold Disj at this
        exact ⟨fun h' => by unfold InR at h'; bv_omega, fun h' => by unfold InR at h'; bv_omega⟩
      have k2 : ∀ h0 : s.fp = 0, ¬ InR s.buf s.lim a := fun h0 => by
        have := sa4 h0; unfold Disj at this
        have hB := ((P.so.1.2.2.2 h0).2.2.1).1.lt
        exact fun h' => by unfold InR at h'; bv_omega
      refine ⟨⟨.inr (.inr (.inr ?_)), ?_, ?_, ?_⟩, ?_, ⟨?_, k1, k2⟩⟩ <;> unfold InR <;>
        generalize eStatic = e at * <;> bv_omega
    · unfold InR esp at h
      have k1 : ∀ h0 : s.fp ≠ 0, ¬ InR s.fp 4 a ∧ ¬ InR (s.fp + 16#64) 8 a := fun h0 => by
        have hf := (P.so.1.2.2.1 h0).1; unfold FilePtr at hf
        exact ⟨fun h' => by unfold InR at h'; bv_omega, fun h' => by unfold InR at h'; bv_omega⟩
      have k2 : ∀ h0 : s.fp = 0, ¬ InR s.buf s.lim a := fun h0 => by
        have hB := ((P.so.1.2.2.2 h0).2.2.1).1.lt
        have := (hb h0).1; unfold AboveSp at this
        exact fun h' => by unfold InR at h'; bv_omega
      refine ⟨⟨.inl ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, k1, k2⟩⟩ <;> unfold InR <;> (try unfold esp) <;> bv_omega
  have hT : ∀ a, mpFoot (esp x) eStatic a → ¬ InR (esp x + 32#64) 1 a := by
    intro a h; unfold mpFoot at h
    rcases h with h | h <;> unfold InR at * <;> (try unfold esp at *) <;> generalize eStatic = e at * <;> bv_omega
  exact C.mod P hF (fun a h => (hA a h).1) (fun _ => hT) hK ht (SinkOk.frame' P.so hF hK fun a h => (hA a h).2) rfl rfl

/-- Storing the precision into its slot `0(sp)`. -/
theorem st0 (C : ECtx x s μ left width acc0 E) {os0 : OS} {zero : BitVec 32} {pv : BitVec 64}
    {acc : List Byte} {ν : Mem} {os : OS} (P : ESt x r10 s μ os0 zero pv TL acc ν os) (w : BitVec 64) :
    ESt x r10 s μ os0 zero w TL acc (ν.store (esp x) 8 w) os := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := C.D.keep P.K
  have hsl := C.spRW.1.lt
  have sa1 := C.spA.1; unfold AboveSp at sa1
  have hF : Frame ν (ν.store (esp x) 8 w) (InR (esp x) 8) :=
    frame_store _ _ _ fun b h => by simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega
  have hA := hD'.sub (b := esp x) (m := 8) (by unfold dataLo; bv_omega)
    (by unfold dataLo dataLen; bv_omega)
  have hm : ν.mapped (esp x) 8 :=
    ⟨hA.2.1.1, fun i hi => let ⟨c, hc, _⟩ := hA.2.1.2 i hi; ⟨c, hc, rfl⟩⟩
  have hOl := P.so.1.1.1.lt
  have hkeep : ∀ a, InR (esp x) 8 a → s.Keep a := fun a h => by
    obtain ⟨-, ho, hfd, hb⟩ := C.ok
    unfold AboveSp at ho
    unfold InR at h
    refine ⟨fun h' => by unfold InR at h'; bv_omega, fun h0 => ?_, fun h0 => ?_⟩
    · have hf := (P.so.1.2.2.1 h0).1; unfold FilePtr at hf
      exact ⟨fun h' => by unfold InR at h'; bv_omega, fun h' => by unfold InR at h'; bv_omega⟩
    · have := (hb h0).1; unfold AboveSp at this
      exact fun h' => by unfold InR at h'; bv_omega
  refine ⟨P.F.trans (hF.mono fun a h => .inl (by unfold InR at *; bv_omega)),
    P.K.trans (keepPerm_store _ _ _ _), Segment.loaded_store textSegment_perm_w P.text _ hA.2.2,
    ⟨P.so.1.frame hF (keepPerm_store _ _ _ _) hkeep rfl, hF.load P.so.2 fun i hi h => by
      have := hkeep _ h; obtain ⟨-, ho, -, -⟩ := C.ok; unfold AboveSp at ho; unfold InR at h; bv_omega⟩,
    fun p hp => ?_, ?_, load_store_same _ hm, ?_, P.fs, P.fds,
    fun h => hF.load (P.tl h) fun i hi h => by unfold InR at h; bv_omega⟩
  · refine hF.load (P.sv p hp) fun i hi h => ?_
    simp only [eSaves, List.mem_cons, List.not_mem_nil, or_false] at hp
    unfold InR at h
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> bv_omega
  · exact hF.load P.s10 fun i hi h => by unfold InR at h; bv_omega
  · exact hF.load P.zero fun i hi h => by unfold InR at h; bv_omega

/-- Saving `s10` into its slot. -/
theorem st848 (C : ECtx x s μ left width acc0 E) {os0 : OS} {zero : BitVec 32} {pv : BitVec 64}
    {acc : List Byte} {ν : Mem} {os : OS} (P : ESt x r10 s μ os0 zero pv TL acc ν os) (w : BitVec 64) :
    ESt x w s μ os0 zero pv TL acc (ν.store (esp x + 848#64) 8 w) os := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := C.D.keep P.K
  have hsl := C.spRW.1.lt
  have sa1 := C.spA.1; unfold AboveSp at sa1
  have hF : Frame ν (ν.store (esp x + 848#64) 8 w) (InR (esp x + 848#64) 8) :=
    frame_store _ _ _ fun b h => by simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega
  have hA := hD'.sub (b := esp x + 848#64) (m := 8) (by unfold dataLo; bv_omega)
    (by unfold dataLo dataLen; bv_omega)
  have hm : ν.mapped (esp x + 848#64) 8 :=
    ⟨hA.2.1.1, fun i hi => let ⟨c, hc, _⟩ := hA.2.1.2 i hi; ⟨c, hc, rfl⟩⟩
  have hOl := P.so.1.1.1.lt
  have hkeep : ∀ a, InR (esp x + 848#64) 8 a → s.Keep a := fun a h => by
    obtain ⟨-, ho, hfd, hb⟩ := C.ok
    unfold AboveSp at ho
    unfold InR at h
    refine ⟨fun h' => by unfold InR at h'; bv_omega, fun h0 => ?_, fun h0 => ?_⟩
    · have hf := (P.so.1.2.2.1 h0).1; unfold FilePtr at hf
      exact ⟨fun h' => by unfold InR at h'; bv_omega, fun h' => by unfold InR at h'; bv_omega⟩
    · have := (hb h0).1; unfold AboveSp at this
      exact fun h' => by unfold InR at h'; bv_omega
  refine ⟨P.F.trans (hF.mono fun a h => .inl (by unfold InR at *; bv_omega)),
    P.K.trans (keepPerm_store _ _ _ _), Segment.loaded_store textSegment_perm_w P.text _ hA.2.2,
    ⟨P.so.1.frame hF (keepPerm_store _ _ _ _) hkeep rfl, hF.load P.so.2 fun i hi h => by
      have := hkeep _ h; obtain ⟨-, ho, -, -⟩ := C.ok; unfold AboveSp at ho; unfold InR at h; bv_omega⟩,
    fun p hp => ?_, load_store_same _ hm, ?_, ?_, P.fs, P.fds,
    fun h => hF.load (P.tl h) fun i hi h => by unfold InR at h; bv_omega⟩
  · refine hF.load (P.sv p hp) fun i hi h => ?_
    simp only [eSaves, List.mem_cons, List.not_mem_nil, or_false] at hp
    unfold InR at h
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> bv_omega
  · exact hF.load P.prec fun i hi h => by unfold InR at h; bv_omega
  · exact hF.load P.zero fun i hi h => by unfold InR at h; bv_omega

/-- `len += 1` after appending `b`. -/
theorem bump (C : ECtx x s μ left width acc0 E) {os0 : OS} {zero : BitVec 32} {pv : BitVec 64}
    {acc : List Byte} {ν : Mem} {os : OS} (P : ESt x r10 s μ os0 zero pv TL acc ν os) {b : Byte}
    (hd : SinkData ν os s (acc ++ [b])) :
    ESt x r10 s μ os0 zero pv TL (acc ++ [b]) (ν.store (s.o + 24#64) 8 (BitVec.ofNat 64 acc.length + 1#64)) os := by
  have hO := hd.1
  have hOl := hO.1.lt
  have hal := C.ok.1
  have hw : ν.writable (s.o + 24#64) 8 := can_in hO.2.2 (by bv_omega) (by bv_omega)
  refine C.mod P (S := InR (s.o + 24#64) 8)
    (frame_store _ _ _ fun a h => inRange_InR (by bv_omega) h) (fun a h => C.safe_len P.so a h)
    (fun _ a h => C.out_tl P.so a (.inr (.inl h)))
    (keepPerm_store _ _ _ _) (Segment.loaded_store textSegment_perm_w P.text _ hw) ⟨?_, ?_⟩ rfl rfl
  · exact hd.frame (frame_store (S := InR (s.o + 24#64) 8) _ _ _ fun a h => inRange_InR (by bv_omega) h)
      (keepPerm_store _ _ _ _) (fun a ha => Sink.keep_len C.ok hd ha) rfl
  · rw [List.length_append, List.length_singleton, BitVec.ofNat_add]
    exact load_store_eq _ rfl (can_in hO.2.1 (by bv_omega) (by bv_omega))

/-- Buffer mode, room: `buf[len] = b; len += 1`. -/
theorem put_buf (C : ECtx x s μ left width acc0 E) {os0 : OS} {zero : BitVec 32} {pv : BitVec 64}
    {acc : List Byte} {ν : Mem} {os : OS} (P : ESt x r10 s μ os0 zero pv TL acc ν os) (b : Byte)
    (h0 : s.fp = 0) (hc : acc.length + 1 < s.cap.toNat) (hr : s.Room acc 1) :
    (ν.store (s.buf + BitVec.ofNat 64 acc.length) 1 b).load (s.o + 24#64) 8 =
      some (BitVec.ofNat 64 acc.length) ∧
    ESt x r10 s μ os0 zero pv TL (acc ++ [b]) ((ν.store (s.buf + BitVec.ofNat 64 acc.length) 1 b).store
      (s.o + 24#64) 8 (BitVec.ofNat 64 acc.length + 1#64)) os := by
  have hl : acc.length < s.lim := by have := (hr h0).1; omega
  have hd2 := P.so.1.push b C.ok h0 hc hl
  have hO := P.so.1.1
  have hOl := hO.1.lt
  have hal := C.ok.1
  obtain ⟨-, -, hB, -, -⟩ := P.so.1.2.2.2 h0
  have hBl := hB.1.lt
  have hd := (C.ok.2.2.2 h0).2; unfold Disj at hd
  have hlen : (ν.store (s.buf + BitVec.ofNat 64 acc.length) 1 b).load (s.o + 24#64) 8 =
      some (BitVec.ofNat 64 acc.length) := by
    rw [Mem.load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega)]; exact P.so.2
  refine ⟨hlen, ?_⟩
  have hw1 : ν.writable (s.buf + BitVec.ofNat 64 acc.length) 1 := can_in hB.2.2 (by bv_omega) (by bv_omega)
  have hK1 := keepPerm_store ν (s.buf + BitVec.ofNat 64 acc.length) 1 b
  have hw2 : (ν.store (s.buf + BitVec.ofNat 64 acc.length) 1 b).writable (s.o + 24#64) 8 :=
    can_in (hO.keep hK1).2.2 (by bv_omega) (by bv_omega)
  have hF2 : Frame (ν.store (s.buf + BitVec.ofNat 64 acc.length) 1 b) ((ν.store (s.buf + BitVec.ofNat 64 acc.length) 1 b).store
      (s.o + 24#64) 8 (BitVec.ofNat 64 acc.length + 1#64)) (InR (s.o + 24#64) 8) :=
    frame_store _ _ _ fun a h => inRange_InR (by bv_omega) h
  refine C.mod P (S := fun a => InR (s.buf + BitVec.ofNat 64 acc.length) 1 a ∨ InR (s.o + 24#64) 8 a)
    ((frame_store _ _ _ fun a h => .inl (inRange_InR (by bv_omega) h)).trans (hF2.mono fun a h => .inr h))
    (fun a h => h.elim (C.safe_buf P.so h0 hl a) (C.safe_len P.so a))
    (fun _ a h => h.elim (C.buf_tl P.so h0 hl a) (fun h => C.out_tl P.so a (.inr (.inl h))))
    (hK1.trans (keepPerm_store _ _ _ _))
    (Segment.loaded_store textSegment_perm_w (Segment.loaded_store textSegment_perm_w P.text _ hw1) _ hw2)
    ⟨hd2.frame hF2 (keepPerm_store _ _ _ _) (fun a ha => Sink.keep_len C.ok hd2 ha) rfl, ?_⟩ rfl rfl
  rw [List.length_append, List.length_singleton, BitVec.ofNat_add]
  exact load_store_eq _ rfl (can_in (hO.keep hK1).2.1 (by bv_omega) (by bv_omega))

/-- Buffer mode, full: `len += 1`. -/
theorem put_skip (C : ECtx x s μ left width acc0 E) {os0 : OS} {zero : BitVec 32} {pv : BitVec 64}
    {acc : List Byte} {ν : Mem} {os : OS} (P : ESt x r10 s μ os0 zero pv TL acc ν os) (b : Byte)
    (h0 : s.fp = 0) (hc : s.cap.toNat ≤ acc.length + 1) :
    ESt x r10 s μ os0 zero pv TL (acc ++ [b]) (ν.store (s.o + 24#64) 8 (BitVec.ofNat 64 acc.length + 1#64)) os :=
  C.bump P (P.so.1.skip b h0 hc)

/-- File mode: after `__stdio_write(fp, p, 1)`, `len += 1`. -/
theorem put_file (C : ECtx x s μ left width acc0 E) {os0 : OS} {zero : BitVec 32} {pv : BitVec 64}
    {acc : List Byte} {ν : Mem} {os : OS} (P : ESt x r10 s μ os0 zero pv TL acc ν os) (b : Byte)
    (h0 : s.fp ≠ 0) {ν2 : Mem} {os2 : OS} (hF2 : Frame ν ν2 (writeFoot (esp x) s.fp)) (hK2 : KeepPerm ν ν2)
    (ht2 : textSegment.loaded ν2) (hpos2 : PosOk ν2 s.fp) (hfs2 : os2.fs = os.fs) (hfds2 : os2.fds = os.fds) :
    ν2.load (s.o + 24#64) 8 = some (BitVec.ofNat 64 acc.length) ∧
    ESt x r10 s μ os0 zero pv TL (acc ++ [b]) (ν2.store (s.o + 24#64) 8 (BitVec.ofNat 64 acc.length + 1#64)) os2 := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  obtain ⟨hfp, -, hout⟩ := P.so.1.2.2.1 h0
  have hfp' := hfp; unfold FilePtr at hfp'
  have hO := P.so.1.1
  have hOl := hO.1.lt
  have hdf := C.ok.2.2.1 h0; unfold Disj at hdf
  have hoa := C.ok.2.1; unfold AboveSp at hoa
  have nf : ∀ {a : Addr} {m : Nat}, (a.toNat + m ≤ (esp x).toNat - 96 ∨ (esp x).toNat ≤ a.toNat) →
      (a.toNat + m ≤ s.fp.toNat + 12 ∨ s.fp.toNat + 4120 ≤ a.toNat) → a.toNat + m < 2 ^ 64 →
      ∀ i < m, ¬ writeFoot (esp x) s.fp (a + BitVec.ofNat 64 i) := by
    intro a m h1 h2 h3 i hi h
    unfold writeFoot InR at h; rcases h with h | h <;> bv_omega
  have hlen2 : ν2.load (s.o + 24#64) 8 = some (BitVec.ofNat 64 acc.length) :=
    hF2.load P.so.2 (nf (by bv_omega) (by bv_omega) (by bv_omega))
  refine ⟨hlen2, ?_⟩
  have P2 : ESt x r10 s μ os0 zero pv TL acc ν2 os2 :=
    C.mod P hF2 (C.safe_write P.so h0) (fun _ a h => C.out_tl P.so a (C.write_out h0 a h)) hK2 ht2
      ⟨⟨hO.keep hK2, hF2.load P.so.1.2.1 (nf (by bv_omega) (by bv_omega) (by bv_omega)),
        fun _ => ⟨hfp, hpos2, hout.frame hF2 (nf (by bv_omega) (by bv_omega) (by bv_omega)) hfds2⟩,
        fun h => absurd h h0⟩, hlen2⟩ hfs2 hfds2
  exact C.bump P2 ⟨P2.so.1.1, P2.so.1.2.1, P2.so.1.2.2.1, fun h => absurd h h0⟩

/-- `prec` is still readable before the `len` store. -/
theorem prec_pre (C : ECtx x s μ left width acc0 E) {os0 : OS} {zero : BitVec 32} {pv : BitVec 64}
    {acc : List Byte} {ν : Mem} {os : OS} {w : BitVec 64}
    (P : ESt x r10 s μ os0 zero pv TL acc (ν.store (s.o + 24#64) 8 w) os) : ν.load (esp x) 8 = some pv := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hoa := C.ok.2.1; unfold AboveSp at hoa
  have hOl := P.so.1.1.1.lt
  have := P.prec
  rwa [Mem.load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega)] at this

end ECtx

set_option maxHeartbeats 4000000 in
/-- `pad(o, ' ', fill)` for `sp->left`, then the epilogue. -/
theorem e_lpad (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (fl : Nat) (hfl : fl < 2 ^ 64) (y : Nat → BitVec 64) (ν : Mem) (os : OS) (acc : List Byte)
    (hy : Clobbers x y eClob) (hy0 : y 0 = 0) (hy2 : y 2 = esp x) (hy24 : y 24 = s.o)
    (hy9 : y 9 = BitVec.ofNat 64 fl) (P : ESt x r10 s μ os0 zero pv (EWant x f) acc ν os) (hpre : acc0 <+: acc)
    (he : EWant x f → (101#8 : Byte) ∈ acc) (hb : acc.length + fl ≤ acc0.length + E) :
    Wp n ⟨&fmt_e+0x5e0#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := C.D.keep P.K
  have hD'' := hD'; unfold dataLo dataLen at hD''
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  wps hD''; wps hD''; wps hD''; wps hD''
  rw [hy2]
  obtain ⟨P3, hc3⟩ := C.chunk P (c := 32)
    (w := ((269488128#64 <<< 4#6 + 257#64) <<< 16#6 + 257#64) <<< 13#6 + 32#64) (by decide)
  wp_step; wp_step; wp_step
  pc_cases
  · have hf0 : fl = 0 := by
      rw [hy9] at hpc
      have := congrArg BitVec.toNat hpc
      simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt hfl] at this; exact this
    exact k _ _ _ _ _ (by clob hy) (by reg_simp; exact hy2) P3.drop hpre (by omega) he
  · have hf0 : 0 < fl := by
      rw [hy9] at hpc
      exact Nat.pos_of_ne_zero fun h => hpc (by rw [h]; rfl)
    refine e_pad_lpad n x f s μ left width acc0 E C os0 zero pv 32 fl _ _ os acc hf0 hfl (by reg_eq hy0)
      (by reg_eq hy9) (by reg_simp; rw [hy2]) (by reg_simp) (by reg_eq hy24) (by reg_eq hy2)
      (C.room.mono (by omega)) P3 hc3 ?_
    intro y' ν' os' hc' h9 P' hch'
    wp_step
    refine k _ _ _ _ _ (Clobbers.trans (by clob hy) (hc'.mono (clob_sub_e (by decide))))
      (by rw [hc' 2 (by decide)]; reg_simp; exact hy2) P'.drop (hpre.trans (List.prefix_append _ _)) ?_
      (fun h => List.mem_append_left _ (he h))
    simp only [List.length_append, List.length_replicate]; omega

set_option maxHeartbeats 4000000 in
/-- After `out(o, tail, nt)`: `if (sp->left) pad(o, ' ', fill)`. -/
theorem e_after (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (pc : Addr) (hpc : pc = &fmt_e+0x278#64 ∨ pc = &fmt_e+0x5d8#64)
    (fl : Nat) (hfl : fl < 2 ^ 64) (y : Nat → BitVec 64) (ν : Mem) (os : OS) (acc : List Byte)
    (hy : Clobbers x y eClob) (hy0 : y 0 = 0) (hy2 : y 2 = esp x) (hy21 : y 21 = x 11) (hy24 : y 24 = s.o)
    (hy9 : y 9 = BitVec.ofNat 64 fl) (P : ESt x r10 s μ os0 zero pv (EWant x f) acc ν os) (hpre : acc0 <+: acc)
    (he : EWant x f → (101#8 : Byte) ∈ acc) (hb : acc.length + (if left ≠ 0 then fl else 0) ≤ acc0.length + E) :
    Wp n ⟨pc, y, f, ν, os⟩ := by
  have hal := C.spAl
  have hA := RW.access (C.spRW.keep P.K) (b := x 11) (m := 4) (Nat.le_refl _) (by omega) ⟨by omega, by omega⟩
    (by bvo)
  rcases hpc with rfl | rfl
  · wp_step
    rotate_left
    · rw [hy21]; exact ⟨hA.1, ⟨_, C.leftAt P⟩, hA.2.1⟩
    rw [hy21, C.leftAt P]; simp only [Option.getD_some]
    wp_step
    pc_cases
    · have hl0 : left ≠ 0 := fun h => hpc (by first | exact (signExtend_ne_zero left).2 h | rw [hy0, (signExtend_ne_zero left).2 h])
      exact e_lpad n x f s μ left width acc0 E C os0 zero pv k fl hfl _ ν os acc (by clob hy) (by reg_eq hy0)
        (by reg_eq hy2) (by reg_eq hy24) (by reg_eq hy9) P hpre he (by rw [if_pos hl0] at hb; exact hb)
    · have hl0 : left = 0 := (signExtend_ne_zero left).1 (by
        have := Classical.not_not.mp hpc; first | exact this | (rw [this]; try rw [hy0]))
      exact k _ ν os acc _ (by clob hy) (by reg_eq hy2) P.drop hpre (by rw [if_neg (fun h => h hl0)] at hb; omega) he
  · wp_step
    rotate_left
    · rw [hy21]; exact ⟨hA.1, ⟨_, C.leftAt P⟩, hA.2.1⟩
    rw [hy21, C.leftAt P]; simp only [Option.getD_some]
    wp_step
    pc_cases
    · have hl0 : left = 0 := (signExtend_ne_zero left).1 (by first | exact hpc | (rw [hpc]; try rw [hy0]))
      exact k _ ν os acc _ (by clob hy) (by reg_eq hy2) P.drop hpre (by rw [if_neg (fun h => h hl0)] at hb; omega) he
    · have hl0 : left ≠ 0 := fun h => hpc (by first | exact (signExtend_ne_zero left).2 h | rw [hy0, (signExtend_ne_zero left).2 h])
      exact e_lpad n x f s μ left width acc0 E C os0 zero pv k fl hfl _ ν os acc (by clob hy) (by reg_eq hy0)
        (by reg_eq hy2) (by reg_eq hy24) (by reg_eq hy9) P hpre he (by rw [if_pos hl0] at hb; exact hb)

set_option maxHeartbeats 4000000 in
/-- `out(o, tail, nt)` and the rest. -/
theorem e_tail (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (pc : Addr) (hpc : pc = &fmt_e+0x268#64 ∨ pc = &fmt_e+0x5c8#64) (nt : Nat) (hnt : 1 ≤ nt ∧ nt ≤ 8)
    (fl : Nat) (hfl : fl < 2 ^ 64) (y : Nat → BitVec 64) (ν : Mem) (os : OS) (acc : List Byte)
    (hy : Clobbers x y eClob) (hy0 : y 0 = 0) (hy2 : y 2 = esp x) (hy21 : y 21 = x 11) (hy24 : y 24 = s.o)
    (hy9 : y 9 = BitVec.ofNat 64 fl) (hy18 : y 18 = BitVec.ofNat 64 nt) (P : ESt x r10 s μ os0 zero pv (EWant x f) acc ν os)
    (hpre : acc0 <+: acc) (hb : acc.length + nt + (if left ≠ 0 then fl else 0) ≤ acc0.length + E) :
    Wp n ⟨pc, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := C.D.keep P.K
  have hD'' := hD'; unfold dataLo dataLen at hD''
  have hR := hD'.sub (b := esp x + 32#64) (m := nt) (by unfold dataLo; bv_omega)
    (by unfold dataLo dataLen; bv_omega)
  obtain ⟨bs, hbl, hbs⟩ := exists_bytes hR.1 hR.2.1
  have hA : s.Away (esp x + 32#64) bs.length (esp x) :=
    (Sink.away_stack (X := x 2) C.ok (fun h0 => (P.so.1.2.2.1 h0).1) (by bv_omega) (by bv_omega)).mono
      (by bv_omega)
  have hroom : s.Room acc bs.length := C.room.mono (by split at hb <;> omega)
  have he : EWant x f → (101#8 : Byte) ∈ acc ++ bs := fun h => by
    have h0 := hbs.2.2 0 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, P.tl h] at h0
    exact List.mem_append_right _ (mem_of_getD (by omega) (Option.some.inj h0).symm)
  rcases hpc with rfl | rfl
  all_goals
    wp_step; wp_step; wp_step; wp_step
    refine out_spec' n _ f ν os (by reg_eq hy0) hD' P.text ?_ s ?_ acc P.so (by reg_simp; rw [hy24]) bs
      ?_ ?_ ?_ hroom ?_
    · reg_simp; rw [hy2]; exact C.sp1
    · reg_simp; rw [hy2]; exact C.ok1
    · reg_simp; rw [hy18, hbl]
    · reg_simp; rw [hy2]; exact hbs
    · reg_simp; rw [hy2]; exact hA
    intro z2 ν2 os2 hc hF2 hK2 ht2 hso2 hfs2 hfds2
    rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
    reg_simp
    simp only [BitVec.reduceAnd, BitVec.reduceNot]
    reg_simp at hF2
    rw [hy2] at hF2
    have P2 := C.mod P hF2 (C.safe_out P.so) (fun _ => C.out_tl P.so) hK2 ht2 hso2 hfs2 hfds2
    refine e_after n x f s μ left width acc0 E C os0 zero pv k _ (by decide) fl hfl _ ν2 os2 _ (by clob hy)
      (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24) (by reg_eq hy9) P2
      (hpre.trans (List.prefix_append _ _)) he ?_
    simp only [List.length_append, hbl]; omega

set_option maxHeartbeats 4000000 in
/-- `pad(o, '0', z)` (zero digits after the mantissa), then the tail. -/
theorem e_zpad (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (z : Nat) (hz : z < 2 ^ 64) (nt : Nat) (hnt : 1 ≤ nt ∧ nt ≤ 8)
    (fl : Nat) (hfl : fl < 2 ^ 64) (y : Nat → BitVec 64) (ν : Mem) (os : OS) (acc : List Byte)
    (hy : Clobbers x y eClob) (hy0 : y 0 = 0) (hy2 : y 2 = esp x) (hy21 : y 21 = x 11) (hy24 : y 24 = s.o)
    (hy8 : y 8 = BitVec.ofNat 64 z) (hy9 : y 9 = BitVec.ofNat 64 fl) (hy18 : y 18 = BitVec.ofNat 64 nt)
    (P : ESt x r10 s μ os0 zero pv (EWant x f) acc ν os) (hpre : acc0 <+: acc)
    (hb : acc.length + z + nt + (if left ≠ 0 then fl else 0) ≤ acc0.length + E) :
    Wp n ⟨&fmt_e+0x56c#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := C.D.keep P.K
  have hD'' := hD'; unfold dataLo dataLen at hD''
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  wps hD''; wps hD''; wps hD''; wps hD''
  rw [hy2]
  obtain ⟨P3, hc3⟩ := C.chunk P (c := 48)
    (w := ((808464384#64 <<< 4#6 + 771#64) <<< 16#6 + 771#64) <<< 12#6 + 48#64) (by decide)
  wp_step; wp_step; wp_step
  pc_cases
  · have hz0 : z = 0 := by
      rw [hy8] at hpc
      have := congrArg BitVec.toNat hpc
      simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt hz] at this; exact this
    exact e_tail n x f s μ left width acc0 E C os0 zero pv k _ (.inl rfl) nt hnt fl hfl _ _ _ acc
      (by clob hy) (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24) (by reg_eq hy9)
      (by reg_eq hy18) P3 hpre (by omega)
  · have hz0 : 0 < z := by
      rw [hy8] at hpc
      exact Nat.pos_of_ne_zero fun h => hpc (by rw [h]; rfl)
    refine e_pad_zpad n x f s μ left width acc0 E C os0 zero pv 48 z _ _ os acc hz0 hz (by reg_eq hy0)
      (by reg_eq hy8) (by reg_simp; rw [hy2]) (by reg_simp) (by reg_eq hy24) (by reg_eq hy2)
      (C.room.mono (by split at hb <;> omega)) P3 hc3 ?_
    intro y' ν' os' hc' h8 P' hch'
    have hc'' : Clobbers x y' eClob := Clobbers.trans (by clob hy) (hc'.mono (clob_sub_e (by decide)))
    refine e_tail n x f s μ left width acc0 E C os0 zero pv k _ (.inr rfl) nt hnt fl hfl _ _ _ _
      hc'' (by rw [hc' 0 (by decide)]; reg_eq hy0) (by rw [hc' 2 (by decide)]; reg_eq hy2)
      (by rw [hc' 21 (by decide)]; reg_eq hy21) (by rw [hc' 24 (by decide)]; reg_eq hy24)
      (by rw [hc' 9 (by decide)]; reg_eq hy9) (by rw [hc' 18 (by decide)]; reg_eq hy18) P'
      (hpre.trans (List.prefix_append _ _)) ?_
    simp only [List.length_append, List.length_replicate]; omega

set_option maxHeartbeats 4000000 in
/-- After the mantissa digits: `p -= m`, then the zero pad. -/
theorem e_dig_end (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (p m : Nat) (hp : p < 2 ^ 64) (hmp : m ≤ p) (nt : Nat) (hnt : 1 ≤ nt ∧ nt ≤ 8)
    (fl : Nat) (hfl : fl < 2 ^ 64) (y : Nat → BitVec 64) (ν : Mem) (os : OS) (acc : List Byte)
    (hy : Clobbers x y eClob) (hy0 : y 0 = 0) (hy2 : y 2 = esp x) (hy21 : y 21 = x 11) (hy24 : y 24 = s.o)
    (hy8 : y 8 = BitVec.ofNat 64 p) (hy20 : y 20 = BitVec.ofNat 64 m) (hy9 : y 9 = BitVec.ofNat 64 fl)
    (hy18 : y 18 = BitVec.ofNat 64 nt)
    (P : ESt x r10 s μ os0 zero pv (EWant x f) acc ν os) (hpre : acc0 <+: acc)
    (hb : acc.length + (p - m) + nt + (if left ≠ 0 then fl else 0) ≤ acc0.length + E) :
    Wp n ⟨&fmt_e+0x568#64, y, f, ν, os⟩ := by
  wp_step
  refine e_zpad n x f s μ left width acc0 E C os0 zero pv k (p - m) (by omega) nt hnt fl hfl _ ν os acc
    (by clob hy) (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24) ?_ (by reg_eq hy9)
    (by reg_eq hy18) P hpre hb
  reg_simp; rw [hy8, hy20]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

abbrev edig : Addr := &edig#64

set_option maxHeartbeats 8000000 in
/-- The mantissa digit loop at &fmt_e+0x518: one byte per digit `edig[1..m]`. -/
theorem e_dig_loop (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (p m : Nat) (hp : p < 2 ^ 64) (hmp : m ≤ p) (hm : m ≤ 779) (nt : Nat) (hnt : 1 ≤ nt ∧ nt ≤ 8)
    (fl : Nat) (hfl : fl < 2 ^ 64) :
    ∀ r i y ν os acc, i + r = m → 0 < r →
      Clobbers x y eClob → y 0 = 0 → y 2 = esp x → y 21 = x 11 → y 24 = s.o →
      y 8 = BitVec.ofNat 64 p → y 20 = BitVec.ofNat 64 m → y 9 = BitVec.ofNat 64 fl →
      y 18 = BitVec.ofNat 64 nt → y 19 = edig + BitVec.ofNat 64 i → y 22 = edig + BitVec.ofNat 64 m →
      ESt x r10 s μ os0 zero pv (EWant x f) acc ν os → acc0 <+: acc →
      acc.length + r + (p - m) + nt + (if left ≠ 0 then fl else 0) ≤ acc0.length + E →
      Wp n ⟨&fmt_e+0x518#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  intro r
  induction r with
  | zero => intro i y ν os acc _ h; omega
  | succ r ih =>
  intro i y ν os acc hir _ hy hy0 hy2 hy21 hy24 hy8 hy20 hy9 hy18 hy19 hy22 P hpre hb
  have hD' := C.D.keep P.K
  have hD'' := hD'; unfold dataLo dataLen at hD''
  have hO := P.so.1.1
  have hOl := hO.1.lt
  have hal := C.ok.1
  wp_step
  rotate_left
  · rw [hy19, show edig + BitVec.ofNat 64 i + 1#64 = edig + BitVec.ofNat 64 (i + 1) by bv_omega]
    have hR := hD'.sub (b := edig) (m := 780) (by unfold dataLo; decide) (by unfold dataLo dataLen; decide)
    exact readable_byte hR.1 hR.2.1 (by omega)
  obtain ⟨v, hv⟩ : ∃ v, ν.load (y 19 + 1#64) 1 = some v := by
    rw [hy19, show edig + BitVec.ofNat 64 i + 1#64 = edig + BitVec.ofNat 64 (i + 1) by bv_omega]
    have hR := hD'.sub (b := edig) (m := 780) (by unfold dataLo; decide) (by unfold dataLo dataLen; decide)
    exact (readable_byte hR.1 hR.2.1 (by omega)).2.1
  rw [hv]; simp only [Option.getD_some]
  wp_step
  rotate_left
  · rw [hy24]; have := sink_field hO hal 0 (by decide); simp only [BitVec.add_zero] at this
    exact ⟨this.1, ⟨_, P.so.1.2.1⟩, this.2.1⟩
  rw [hy24, P.so.1.2.1]; simp only [Option.getD_some]
  wp_step; wp_step
  wps hD''
  rw [hy2]
  have P1 := C.stk P (a := esp x + 40#64) (m := 1)
    (BitVec.extractLsb' 0 8 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.setWidth 64 v + 48#64))))
    (by bv_omega) (by bv_omega) (fun _ => .inl (by bv_omega))
  have fin : ∀ z ν' os' acc', Clobbers x z eClob → z 0 = 0 → z 2 = esp x → z 21 = x 11 → z 24 = s.o →
      z 8 = BitVec.ofNat 64 p → z 20 = BitVec.ofNat 64 m → z 9 = BitVec.ofNat 64 fl →
      z 18 = BitVec.ofNat 64 nt → z 19 = edig + BitVec.ofNat 64 (i + 1) → z 22 = edig + BitVec.ofNat 64 m →
      ESt x r10 s μ os0 zero pv (EWant x f) acc' ν' os' → acc0 <+: acc' → acc'.length = acc.length + 1 →
      (i + 1 < m → Wp n ⟨&fmt_e+0x518#64, z, f, ν', os'⟩) ∧ (i + 1 = m → Wp n ⟨&fmt_e+0x568#64, z, f, ν', os'⟩) := by
    intro z ν' os' acc' hz hz0 hz2 hz21 hz24 hz8 hz20 hz9 hz18 hz19 hz22 P' hpre' hl'
    refine ⟨fun hlt => ih (i + 1) z ν' os' acc' (by omega) (by omega) hz hz0 hz2 hz21 hz24 hz8 hz20 hz9 hz18
      hz19 hz22 P' hpre' (by omega), fun he => ?_⟩
    exact e_dig_end n x f s μ left width acc0 E C os0 zero pv k p m hp hmp nt hnt fl hfl z ν' os' acc' hz hz0
      hz2 hz21 hz24 hz8 hz20 hz9 hz18 P' hpre' (by omega)
  wp_step; wp_step
  pc_cases
  · have h0 : s.fp ≠ 0 := by (try reg_simp at hpc); exact hpc
    obtain ⟨hfp, hpos, hout⟩ := P1.so.1.2.2.1 h0
    have hD1 := C.D.keep P1.K
    have hR1 := hD1.sub (b := esp x + 40#64) (m := 1) (by unfold dataLo; bv_omega)
      (by unfold dataLo dataLen; bv_omega)
    wp_step
    refine stdio_write_spec n _ f _ os (by reg_eq hy0) hD1 P1.text ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · reg_simp; rw [hy2]; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
    · reg_simp; exact hfp
    · reg_simp; exact hpos
    · reg_simp; exact hout
    · reg_simp; rw [hy2]; exact hR1.1
    · reg_simp; rw [hy2]; exact hR1.2.1
    intro z2 ν2 os2 hc hF2 hK2 ht2 hpos2 hfs2 hfds2
    rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
    reg_simp
    simp only [BitVec.reduceAnd, BitVec.reduceNot]
    reg_simp at hF2 hpos2
    rw [hy2] at hF2
    obtain ⟨hlen2, P2⟩ := C.put_file P1 0 h0 hF2 hK2 ht2 hpos2 hfs2 hfds2
    have hO2 := P1.so.1.1.keep hK2
    wp_step
    rotate_left
    · rw [hy24]; exact ⟨(sink_field hO2 hal 24 (by decide)).1, ⟨_, hlen2⟩, (sink_field hO2 hal 24 (by decide)).2.1⟩
    rw [hy24, hlen2]; simp only [Option.getD_some]
    wp_step; wp_step
    rotate_left
    · rw [hy24]; exact sink_field hO2 hal 24 (by decide)
    rw [hy24]
    wp_step; wp_step
    pc_cases
    · refine (fin _ _ _ _ (by clob hy) (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24)
        (by reg_eq hy8) (by reg_eq hy20) (by reg_eq hy9) (by reg_eq hy18)
        (by reg_simp; rw [hy19]; bv_omega) (by reg_eq hy22) P2 (hpre.trans (List.prefix_append _ _))
        (by simp)).2 ?_
      rw [hy19, hy22] at hpc; bv_omega
    · refine (fin _ _ _ _ (by clob hy) (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24)
        (by reg_eq hy8) (by reg_eq hy20) (by reg_eq hy9) (by reg_eq hy18)
        (by reg_simp; rw [hy19]; bv_omega) (by reg_eq hy22) P2 (hpre.trans (List.prefix_append _ _))
        (by simp)).1 ?_
      rw [hy19, hy22] at hpc; bv_omega
  · have h0 : s.fp = 0 := by (try reg_simp at hpc); exact Classical.not_not.mp hpc
    obtain ⟨hbuf, hcap, hB, -, -⟩ := P1.so.1.2.2.2 h0
    have hO1 := P1.so.1.1
    have hroom : s.Room acc 1 := C.room.mono (by split at hb <;> omega)
    have hov := (hroom h0).2
    wp_step
    rotate_left
    · rw [hy24]; exact ⟨(sink_field hO1 hal 24 (by decide)).1, ⟨_, P1.so.2⟩, (sink_field hO1 hal 24 (by decide)).2.1⟩
    rw [hy24, P1.so.2]; simp only [Option.getD_some]
    wp_step
    rotate_left
    · rw [hy24]; exact ⟨(sink_field hO1 hal 16 (by decide)).1, ⟨_, hcap⟩, (sink_field hO1 hal 16 (by decide)).2.1⟩
    rw [hy24, hcap]; simp only [Option.getD_some]
    wp_step; wp_step
    have hl1 : (BitVec.ofNat 64 acc.length + 1#64).toNat = acc.length + 1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    pc_cases
    · have hc : s.cap.toNat ≤ acc.length + 1 := by
        rw [← hl1]; exact BitVec.le_def.mp (BitVec.not_lt.mp hpc)
      have P2 := C.put_skip P1 0 h0 hc
      wp_step
      rotate_left
      · rw [hy24]; exact sink_field hO1 hal 24 (by decide)
      rw [hy24]
      wp_step; wp_step
      pc_cases
      · refine (fin _ _ _ _ (by clob hy) (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24)
          (by reg_eq hy8) (by reg_eq hy20) (by reg_eq hy9) (by reg_eq hy18)
          (by reg_simp; rw [hy19]; bv_omega) (by reg_eq hy22) P2 (hpre.trans (List.prefix_append _ _))
          (by simp)).2 ?_
        rw [hy19, hy22] at hpc; bv_omega
      · refine (fin _ _ _ _ (by clob hy) (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24)
          (by reg_eq hy8) (by reg_eq hy20) (by reg_eq hy9) (by reg_eq hy18)
          (by reg_simp; rw [hy19]; bv_omega) (by reg_eq hy22) P2 (hpre.trans (List.prefix_append _ _))
          (by simp)).1 ?_
        rw [hy19, hy22] at hpc; bv_omega
    · have hc : acc.length + 1 < s.cap.toNat := by
        rw [← hl1]; exact BitVec.lt_def.mp (Classical.not_not.mp hpc)
      wp_step
      rotate_left
      · rw [hy24]; exact ⟨(sink_field hO1 hal 8 (by decide)).1, ⟨_, hbuf⟩, (sink_field hO1 hal 8 (by decide)).2.1⟩
      rw [hy24, hbuf]; simp only [Option.getD_some]
      have hD1 := C.D.keep P1.K
      have hR1 := hD1.sub (b := esp x + 40#64) (m := 1) (by unfold dataLo; bv_omega)
        (by unfold dataLo dataLen; bv_omega)
      obtain ⟨v', hv'⟩ := (readable_byte (i := 0) hR1.1 hR1.2.1 (by omega)).2.1
      simp only [BitVec.add_zero] at hv'
      wp_step
      rotate_left
      · rw [hy2]; have := readable_byte (i := 0) hR1.1 hR1.2.1 (by omega)
        simp only [BitVec.add_zero] at this; exact this
      rw [hy2, hv']; simp only [Option.getD_some]
      wp_step; wp_step
      obtain ⟨hlen2, P2⟩ := C.put_buf P1 v' h0 hc hroom
      have hl : acc.length < s.lim := by have := (hroom h0).1; omega
      have hBl := hB.1.lt
      wp_step
      rotate_left
      · have hb2 : (s.buf + BitVec.ofNat 64 acc.length).toNat = s.buf.toNat + acc.length := by bv_omega
        exact RW.access hB (by omega) (by rw [hb2]; omega) (by decide) (by simp)
      rw [byte_lsb]
      have hO2 := hO1.keep (keepPerm_store _ (s.buf + BitVec.ofNat 64 acc.length) 1 v')
      wp_step
      rotate_left
      · rw [hy24]; exact ⟨(sink_field hO2 hal 24 (by decide)).1, ⟨_, hlen2⟩, (sink_field hO2 hal 24 (by decide)).2.1⟩
      rw [hy24, hlen2]; simp only [Option.getD_some]
      wp_step; wp_step
      rotate_left
      · rw [hy24]; exact sink_field hO2 hal 24 (by decide)
      rw [hy24]
      wp_step
      pc_cases
      · refine (fin _ _ _ _ (by clob hy) (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24)
          (by reg_eq hy8) (by reg_eq hy20) (by reg_eq hy9) (by reg_eq hy18)
          (by reg_simp; rw [hy19]; bv_omega) (by reg_eq hy22) P2 (hpre.trans (List.prefix_append _ _))
          (by simp)).1 ?_
        rw [hy19, hy22] at hpc; bv_omega
      · refine (fin _ _ _ _ (by clob hy) (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24)
          (by reg_eq hy8) (by reg_eq hy20) (by reg_eq hy9) (by reg_eq hy18)
          (by reg_simp; rw [hy19]; bv_omega) (by reg_eq hy22) P2 (hpre.trans (List.prefix_append _ _))
          (by simp)).2 ?_
        rw [hy19, hy22] at hpc; bv_omega

set_option maxHeartbeats 4000000 in
/-- After the `.`: `have = min(nd - 1, prec)` digits, then the zero pad. -/
theorem e_mid (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (p nd : Nat) (hp : p < 2 ^ 64) (hp0 : 0 < p) (hnd : nd ≤ 780) (nt : Nat) (hnt : 1 ≤ nt ∧ nt ≤ 8)
    (fl : Nat) (hfl : fl < 2 ^ 64) (y : Nat → BitVec 64) (ν : Mem) (os : OS) (acc : List Byte)
    (hy : Clobbers x y eClob) (hy0 : y 0 = 0) (hy2 : y 2 = esp x) (hy21 : y 21 = x 11) (hy24 : y 24 = s.o)
    (hy8 : y 8 = BitVec.ofNat 64 p) (hy20 : y 20 = BitVec.ofNat 64 nd) (hy9 : y 9 = BitVec.ofNat 64 fl)
    (hy18 : y 18 = BitVec.ofNat 64 nt)
    (P : ESt x r10 s μ os0 zero pv (EWant x f) acc ν os) (hpre : acc0 <+: acc)
    (hb : acc.length + p + nt + (if left ≠ 0 then fl else 0) ≤ acc0.length + E) :
    Wp n ⟨&fmt_e+0x4dc#64, y, f, ν, os⟩ := by
  wp_step; wp_step
  pc_cases
  · rw [hy20, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, slt_small (by omega) (by omega)] at hpc
    have hnd1 : nd ≤ 1 := by simpa using hpc
    exact e_zpad n x f s μ left width acc0 E C os0 zero pv k p hp nt hnt fl hfl _ ν os acc (by clob hy)
      (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24) (by reg_eq hy8) (by reg_eq hy9)
      (by reg_eq hy18) P hpre hb
  · rw [hy20, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, slt_small (by omega) (by omega)] at hpc
    have hnd1 : 1 < nd := by simpa using hpc
    wp_step; wp_step
    have fin : ∀ z, Clobbers x z eClob → z 0 = 0 → z 2 = esp x → z 21 = x 11 → z 24 = s.o →
        z 8 = BitVec.ofNat 64 p → z 20 = BitVec.ofNat 64 (min (nd - 1) p) → z 9 = BitVec.ofNat 64 fl →
        z 18 = BitVec.ofNat 64 nt → Wp n ⟨&fmt_e+0x4f0#64, z, f, ν, os⟩ := by
      intro z hz hz0 hz2 hz21 hz24 hz8 hz20 hz9 hz18
      wp_step; wp_step; wp_step; wp_step
      exact e_dig_loop n x f s μ left width acc0 E C os0 zero pv k p (min (nd - 1) p) hp (by omega) (by omega)
        nt hnt fl hfl (min (nd - 1) p) 0 _ ν os acc (by omega) (by omega) (by clob hz) (by reg_eq hz0)
        (by reg_eq hz2) (by reg_eq hz21) (by reg_eq hz24) (by reg_eq hz8) (by reg_eq hz20) (by reg_eq hz9)
        (by reg_eq hz18) (by reg_simp; rfl) (by reg_simp; rw [hz20]; bv_omega) P hpre (by omega)
    pc_cases
    · refine fin _ (by clob hy) (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24)
        (by reg_eq hy8) ?_ (by reg_eq hy9) (by reg_eq hy18)
      reg_simp; rw [hy20] at hpc ⊢; rw [hy8] at hpc
      have : nd - 1 ≤ p := by bv_omega
      rw [Nat.min_eq_left this]; bv_omega
    · wp_step
      refine fin _ (by clob hy) (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24)
        (by reg_eq hy8) ?_ (by reg_eq hy9) (by reg_eq hy18)
      reg_simp; rw [hy20, hy8] at hpc; rw [hy8]
      have : p ≤ nd - 1 := by bv_omega
      rw [Nat.min_eq_right this]

set_option maxHeartbeats 8000000 in
/-- `out(o, ".", 1)` (inlined), then the digits. -/
theorem e_dot (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (p nd : Nat) (hp : p < 2 ^ 64) (hp0 : 0 < p) (hnd : nd ≤ 780) (nt : Nat) (hnt : 1 ≤ nt ∧ nt ≤ 8)
    (fl : Nat) (hfl : fl < 2 ^ 64) (y : Nat → BitVec 64) (ν : Mem) (os : OS) (acc : List Byte)
    (hy : Clobbers x y eClob) (hy0 : y 0 = 0) (hy2 : y 2 = esp x) (hy21 : y 21 = x 11) (hy24 : y 24 = s.o)
    (hy8 : y 8 = BitVec.ofNat 64 p) (hy20 : y 20 = BitVec.ofNat 64 nd) (hy9 : y 9 = BitVec.ofNat 64 fl)
    (hy18 : y 18 = BitVec.ofNat 64 nt) (hy14 : y 14 = BitVec.ofNat 64 acc.length)
    (hy15 : y 15 + 2#64 = BitVec.ofNat 64 (acc.length + 1))
    (P : ESt x r10 s μ os0 zero pv (EWant x f) acc ν os) (hpre : acc0 <+: acc)
    (hb : acc.length + 1 + p + nt + (if left ≠ 0 then fl else 0) ≤ acc0.length + E) :
    Wp n ⟨&fmt_e+0x4b8#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hO := P.so.1.1
  have hOl := hO.1.lt
  have hal := C.ok.1
  have fin : ∀ z ν' os' b, Clobbers x z eClob → z 0 = 0 → z 2 = esp x → z 21 = x 11 → z 24 = s.o →
      z 8 = BitVec.ofNat 64 p → z 20 = BitVec.ofNat 64 nd → z 9 = BitVec.ofNat 64 fl →
      z 18 = BitVec.ofNat 64 nt → ESt x r10 s μ os0 zero pv (EWant x f) (acc ++ [b]) ν' os' →
      Wp n ⟨&fmt_e+0x4dc#64, z, f, ν', os'⟩ := by
    intro z ν' os' b hz hz0 hz2 hz21 hz24 hz8 hz20 hz9 hz18 P'
    exact e_mid n x f s μ left width acc0 E C os0 zero pv k p nd hp hp0 hnd nt hnt fl hfl z ν' os' _ hz hz0 hz2
      hz21 hz24 hz8 hz20 hz9 hz18 P' (hpre.trans (List.prefix_append _ _))
      (by simp only [List.length_append, List.length_singleton]; omega)
  wp_step
  rotate_left
  · rw [hy24]; have := sink_field hO hal 0 (by decide); simp only [BitVec.add_zero] at this
    exact ⟨this.1, ⟨_, P.so.1.2.1⟩, this.2.1⟩
  rw [hy24, P.so.1.2.1]; simp only [Option.getD_some]
  wp_step
  pc_cases
  · have h0 : s.fp = 0 := by (try reg_simp at hpc); exact hpc
    obtain ⟨hbuf, hcap, hB, -, -⟩ := P.so.1.2.2.2 h0
    have hroom : s.Room acc 1 := C.room.mono (by split at hb <;> omega)
    have hov := (hroom h0).2
    wp_step
    rotate_left
    · rw [hy24]; exact ⟨(sink_field hO hal 16 (by decide)).1, ⟨_, hcap⟩, (sink_field hO hal 16 (by decide)).2.1⟩
    rw [hy24, hcap]; simp only [Option.getD_some]
    wp_step; wp_step
    rw [hy15]
    pc_cases
    · have hc : s.cap.toNat ≤ acc.length + 1 := by
        have := BitVec.le_def.mp (BitVec.not_lt.mp hpc)
        simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; exact this
      have P2 := C.put_skip P 46#8 h0 hc
      wp_step; wp_step
      rotate_left
      · rw [hy24]; exact sink_field hO hal 24 (by decide)
      rw [hy24, hy14]
      exact fin _ _ _ _ (by clob hy) (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24)
        (by reg_eq hy8) (by reg_eq hy20) (by reg_eq hy9) (by reg_eq hy18) P2
    · have hc : acc.length + 1 < s.cap.toNat := by
        have := BitVec.lt_def.mp (Classical.not_not.mp hpc)
        simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; exact this
      have hl : acc.length < s.lim := by have := (hroom h0).1; omega
      have hBl := hB.1.lt
      obtain ⟨hlen2, P2⟩ := C.put_buf P 46#8 h0 hc hroom
      wp_step
      rotate_left
      · rw [hy24]; exact ⟨(sink_field hO hal 8 (by decide)).1, ⟨_, hbuf⟩, (sink_field hO hal 8 (by decide)).2.1⟩
      rw [hy24, hbuf]; simp only [Option.getD_some]
      wp_step; wp_step; wp_step
      rotate_left
      · have hb2 : (s.buf + BitVec.ofNat 64 acc.length).toNat = s.buf.toNat + acc.length := by bv_omega
        rw [hy14]; exact RW.access hB (by omega) (by rw [hb2]; omega) (by decide) (by simp)
      rw [hy14]
      have hO2 := hO.keep (keepPerm_store _ (s.buf + BitVec.ofNat 64 acc.length) 1 46#8)
      wp_step
      rotate_left
      · rw [hy24]; exact ⟨(sink_field hO2 hal 24 (by decide)).1, ⟨_, hlen2⟩, (sink_field hO2 hal 24 (by decide)).2.1⟩
      rw [hy24, hlen2]; simp only [Option.getD_some]
      wp_step; wp_step; wp_step
      rotate_left
      · rw [hy24]; exact sink_field hO2 hal 24 (by decide)
      rw [hy24]
      exact fin _ _ _ _ (by clob hy) (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24)
        (by reg_eq hy8) (by reg_eq hy20) (by reg_eq hy9) (by reg_eq hy18) P2
  · have h0 : s.fp ≠ 0 := by (try reg_simp at hpc); exact hpc
    obtain ⟨hfp, hpos, hout⟩ := P.so.1.2.2.1 h0
    have hD := C.D.keep P.K
    have hdot := rodata_access P.text (a := &"."#64) (by decide) (by decide)
    wp_step; wp_step; wp_step; wp_step
    refine stdio_write_spec n _ f _ os (by reg_eq hy0) hD P.text ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · reg_simp; rw [hy2]; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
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
    obtain ⟨hlen2, P2⟩ := C.put_file P 46#8 h0 hF2 hK2 ht2 hpos2 hfs2 hfds2
    have hO2 := hO.keep hK2
    wp_step
    rotate_left
    · rw [hy24]; exact ⟨(sink_field hO2 hal 24 (by decide)).1, ⟨_, hlen2⟩, (sink_field hO2 hal 24 (by decide)).2.1⟩
    rw [hy24, hlen2]; simp only [Option.getD_some]
    wp_step; wp_step
    rotate_left
    · rw [hy24]; exact sink_field hO2 hal 24 (by decide)
    rw [hy24]
    exact fin _ _ _ _ (by clob hy) (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24)
      (by reg_eq hy8) (by reg_eq hy20) (by reg_eq hy9) (by reg_eq hy18) P2

set_option maxHeartbeats 4000000 in
/-- The first digit (at `sp+31`), then `.` and the rest if `prec ≠ 0`. -/
theorem e_first (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (p nd : Nat) (hp : p < 2 ^ 64) (hpv : pv = BitVec.ofNat 64 p) (hnd : nd ≤ 780) (nt : Nat) (hnt : 1 ≤ nt ∧ nt ≤ 8)
    (fl : Nat) (hfl : fl < 2 ^ 64) (y : Nat → BitVec 64) (ν : Mem) (os : OS) (acc : List Byte)
    (hy : Clobbers x y eClob) (hy0 : y 0 = 0) (hy2 : y 2 = esp x) (hy21 : y 21 = x 11) (hy24 : y 24 = s.o)
    (hy8 : y 8 = BitVec.ofNat 64 p) (hy20 : y 20 = BitVec.ofNat 64 nd) (hy9 : y 9 = BitVec.ofNat 64 fl)
    (hy18 : y 18 = BitVec.ofNat 64 nt)
    (P : ESt x r10 s μ os0 zero pv (EWant x f) acc ν os) (hpre : acc0 <+: acc)
    (hb : acc.length + 1 + (if p = 0 then 0 else p + 1) + nt + (if left ≠ 0 then fl else 0) ≤ acc0.length + E) :
    Wp n ⟨&fmt_e+0x240#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hO := P.so.1.1
  have hOl := hO.1.lt
  have hal := C.ok.1
  have fin : ∀ z ν' os' b, Clobbers x z eClob → z 0 = 0 → z 2 = esp x → z 21 = x 11 → z 24 = s.o →
      z 8 = BitVec.ofNat 64 p → z 20 = BitVec.ofNat 64 nd → z 9 = BitVec.ofNat 64 fl →
      z 18 = BitVec.ofNat 64 nt → z 14 = BitVec.ofNat 64 acc.length + 1#64 →
      z 15 = BitVec.ofNat 64 acc.length → ESt x r10 s μ os0 zero pv (EWant x f) (acc ++ [b]) ν' os' →
      (p ≠ 0 → Wp n ⟨&fmt_e+0x4b8#64, z, f, ν', os'⟩) ∧ (p = 0 → Wp n ⟨&fmt_e+0x268#64, z, f, ν', os'⟩) := by
    intro z ν' os' b hz hz0 hz2 hz21 hz24 hz8 hz20 hz9 hz18 hz14 hz15 P'
    have hpre' := hpre.trans (List.prefix_append acc [b])
    refine ⟨fun hp0 => ?_, fun hp0 => ?_⟩
    · rw [if_neg hp0] at hb
      exact e_dot n x f s μ left width acc0 E C os0 zero pv k p nd hp (by omega) hnd nt hnt fl hfl z ν' os' _
        hz hz0 hz2 hz21 hz24 hz8 hz20 hz9 hz18
        (by rw [hz14]; simp only [List.length_append, List.length_singleton, BitVec.ofNat_add])
        (by rw [hz15]; simp only [List.length_append, List.length_singleton]; bv_omega) P' hpre'
        (by simp only [List.length_append, List.length_singleton]; omega)
    · rw [if_pos hp0] at hb
      exact e_tail n x f s μ left width acc0 E C os0 zero pv k _ (.inl rfl) nt hnt fl hfl z ν' os' _
        hz hz0 hz2 hz21 hz24 hz9 hz18 P' hpre'
        (by simp only [List.length_append, List.length_singleton]; omega)
  have hpz : pv = 0 ↔ p = 0 := by
    rw [hpv]; constructor
    · intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt hp] at this; exact this
    · intro h; rw [h]; rfl
  have hpl : ∀ {ν' : Mem}, KeepPerm μ ν' → ν'.load (esp x) 8 = some pv →
      DataAddr (esp x) 8 ∧ (∃ v, ν'.load (esp x) 8 = some v) ∧ ν'.readable (esp x) 8 := by
    intro ν' hK hl
    have hA := RW.access (C.D.keep hK) (b := esp x) (m := 8) (by unfold dataLo; bv_omega)
      (by unfold dataLo dataLen; bv_omega) ⟨by omega, by omega⟩ (by bvo)
    exact ⟨hA.1, ⟨_, hl⟩, hA.2.1⟩
  wp_step
  rotate_left
  · rw [hy24]; have := sink_field hO hal 0 (by decide); simp only [BitVec.add_zero] at this
    exact ⟨this.1, ⟨_, P.so.1.2.1⟩, this.2.1⟩
  rw [hy24, P.so.1.2.1]; simp only [Option.getD_some]
  wp_step
  pc_cases
  · have h0 : s.fp = 0 := by (try reg_simp at hpc); exact hpc
    obtain ⟨hbuf, hcap, hB, -, -⟩ := P.so.1.2.2.2 h0
    have hroom : s.Room acc 1 := C.room.mono (by split at hb <;> split at hb <;> omega)
    have hov := (hroom h0).2
    wp_step
    rotate_left
    · rw [hy24]; exact ⟨(sink_field hO hal 24 (by decide)).1, ⟨_, P.so.2⟩, (sink_field hO hal 24 (by decide)).2.1⟩
    rw [hy24, P.so.2]; simp only [Option.getD_some]
    wp_step
    rotate_left
    · rw [hy24]; exact ⟨(sink_field hO hal 16 (by decide)).1, ⟨_, hcap⟩, (sink_field hO hal 16 (by decide)).2.1⟩
    rw [hy24, hcap]; simp only [Option.getD_some]
    wp_step; wp_step
    pc_cases
    · have hc : s.cap.toNat ≤ acc.length + 1 := by
        have := BitVec.le_def.mp (BitVec.not_lt.mp hpc)
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
      have P2 := C.put_skip P 0 h0 hc
      wp_step
      rotate_left
      · rw [hy2]; exact hpl P.K P.prec
      rw [hy2, P.prec]; simp only [Option.getD_some]
      wp_step
      rotate_left
      · rw [hy24]; exact sink_field hO hal 24 (by decide)
      rw [hy24]
      wp_step
      pc_cases
      · exact (fin _ _ _ _ (by clob hy) (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24)
          (by reg_eq hy8) (by reg_eq hy20) (by reg_eq hy9) (by reg_eq hy18) (by reg_simp) (by reg_simp) P2).1 (fun h => by rw [← hpz] at h; exact hpc h)
      · exact (fin _ _ _ _ (by clob hy) (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24)
          (by reg_eq hy8) (by reg_eq hy20) (by reg_eq hy9) (by reg_eq hy18) (by reg_simp) (by reg_simp) P2).2 (hpz.mp (Classical.not_not.mp hpc))
    · have hc : acc.length + 1 < s.cap.toNat := by
        have := BitVec.lt_def.mp (Classical.not_not.mp hpc)
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
      have hl : acc.length < s.lim := by have := (hroom h0).1; omega
      have hBl := hB.1.lt
      wp_step
      rotate_left
      · rw [hy24]; exact ⟨(sink_field hO hal 8 (by decide)).1, ⟨_, hbuf⟩, (sink_field hO hal 8 (by decide)).2.1⟩
      rw [hy24, hbuf]; simp only [Option.getD_some]
      have hD1 := C.D.keep P.K
      have hR1 := hD1.sub (b := esp x + 31#64) (m := 1) (by unfold dataLo; bv_omega)
        (by unfold dataLo dataLen; bv_omega)
      obtain ⟨v', hv'⟩ := (readable_byte (i := 0) hR1.1 hR1.2.1 (by omega)).2.1
      simp only [BitVec.add_zero] at hv'
      wp_step
      rotate_left
      · rw [hy2]; have := readable_byte (i := 0) hR1.1 hR1.2.1 (by omega)
        simp only [BitVec.add_zero] at this; exact this
      rw [hy2, hv']; simp only [Option.getD_some]
      wp_step
      obtain ⟨hlen2, P2⟩ := C.put_buf P v' h0 hc hroom
      wp_step
      rotate_left
      · have hb2 : (s.buf + BitVec.ofNat 64 acc.length).toNat = s.buf.toNat + acc.length := by bv_omega
        exact RW.access hB (by omega) (by rw [hb2]; omega) (by decide) (by simp)
      rw [byte_lsb]
      have hK1 := keepPerm_store ν (s.buf + BitVec.ofNat 64 acc.length) 1 v'
      have hO2 := hO.keep hK1
      wp_step
      rotate_left
      · rw [hy24]; exact ⟨(sink_field hO2 hal 24 (by decide)).1, ⟨_, hlen2⟩, (sink_field hO2 hal 24 (by decide)).2.1⟩
      rw [hy24, hlen2]; simp only [Option.getD_some]
      wp_step
      rotate_left
      · rw [hy2]; exact hpl (P.K.trans hK1) (C.prec_pre P2)
      rw [hy2, C.prec_pre P2]; simp only [Option.getD_some]
      wp_step; wp_step
      rotate_left
      · rw [hy24]; exact sink_field hO2 hal 24 (by decide)
      rw [hy24]
      wp_step
      pc_cases
      · exact (fin _ _ _ _ (by clob hy) (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24)
          (by reg_eq hy8) (by reg_eq hy20) (by reg_eq hy9) (by reg_eq hy18) (by reg_simp) (by reg_simp) P2).2 (hpz.mp hpc)
      · exact (fin _ _ _ _ (by clob hy) (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24)
          (by reg_eq hy8) (by reg_eq hy20) (by reg_eq hy9) (by reg_eq hy18) (by reg_simp) (by reg_simp) P2).1 (fun h => by rw [← hpz] at h; exact hpc h)
  · have h0 : s.fp ≠ 0 := by (try reg_simp at hpc); exact hpc
    obtain ⟨hfp, hpos, hout⟩ := P.so.1.2.2.1 h0
    have hD1 := C.D.keep P.K
    have hR1 := hD1.sub (b := esp x + 31#64) (m := 1) (by unfold dataLo; bv_omega)
      (by unfold dataLo dataLen; bv_omega)
    wp_step; wp_step; wp_step
    refine stdio_write_spec n _ f _ os (by reg_eq hy0) hD1 P.text ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · reg_simp; rw [hy2]; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
    · reg_simp; exact hfp
    · reg_simp; exact hpos
    · reg_simp; exact hout
    · reg_simp; rw [hy2]; exact hR1.1
    · reg_simp; rw [hy2]; exact hR1.2.1
    intro z2 ν2 os2 hc hF2 hK2 ht2 hpos2 hfs2 hfds2
    rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
    reg_simp
    simp only [BitVec.reduceAnd, BitVec.reduceNot]
    reg_simp at hF2 hpos2
    rw [hy2] at hF2
    obtain ⟨hlen2, P2⟩ := C.put_file P 0 h0 hF2 hK2 ht2 hpos2 hfs2 hfds2
    have hO2 := hO.keep hK2
    wp_step
    rotate_left
    · rw [hy24]; exact ⟨(sink_field hO2 hal 24 (by decide)).1, ⟨_, hlen2⟩, (sink_field hO2 hal 24 (by decide)).2.1⟩
    rw [hy24, hlen2]; simp only [Option.getD_some]
    wp_step; wp_step
    rotate_left
    · rw [hy2]; exact hpl (P.K.trans hK2) (C.prec_pre P2)
    rw [hy2, C.prec_pre P2]; simp only [Option.getD_some]
    wp_step
    rotate_left
    · rw [hy24]; exact sink_field hO2 hal 24 (by decide)
    rw [hy24]
    wp_step
    pc_cases
    · exact (fin _ _ _ _ (by clob hy) (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24)
        (by reg_eq hy8) (by reg_eq hy20) (by reg_eq hy9) (by reg_eq hy18) (by reg_simp) (by reg_simp) P2).1 (fun h => by rw [← hpz] at h; exact hpc h)
    · exact (fin _ _ _ _ (by clob hy) (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24)
        (by reg_eq hy8) (by reg_eq hy20) (by reg_eq hy9) (by reg_eq hy18) (by reg_simp) (by reg_simp) P2).2 (hpz.mp (Classical.not_not.mp hpc))

set_option maxHeartbeats 4000000 in
/-- `out(o, "-", neg)`, then `if (!sp->left && sp->zero) pad(o, '0', fill)`, then the rest. -/
theorem e_sign (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (p nd : Nat) (hp : p < 2 ^ 64) (hpv : pv = BitVec.ofNat 64 p) (hnd : nd ≤ 780) (nt : Nat) (hnt : 1 ≤ nt ∧ nt ≤ 8)
    (fl : Nat) (hfl : fl < 2 ^ 64) (neg : Nat) (hneg : neg ≤ 1)
    (y : Nat → BitVec 64) (ν : Mem) (os : OS) (acc : List Byte)
    (hy : Clobbers x y eClob) (hy0 : y 0 = 0) (hy2 : y 2 = esp x) (hy21 : y 21 = x 11) (hy24 : y 24 = s.o)
    (hy8 : y 8 = BitVec.ofNat 64 p) (hy20 : y 20 = BitVec.ofNat 64 nd) (hy9 : y 9 = BitVec.ofNat 64 fl)
    (hy18 : y 18 = BitVec.ofNat 64 nt) (hy23 : y 23 = BitVec.ofNat 64 neg)
    (P : ESt x r10 s μ os0 zero pv (EWant x f) acc ν os) (hpre : acc0 <+: acc)
    (hb : acc.length + neg + (if left = 0 ∧ zero ≠ 0 then fl else 0) + 1 + (if p = 0 then 0 else p + 1) + nt +
      (if left ≠ 0 then fl else 0) ≤ acc0.length + E) :
    Wp n ⟨&fmt_e+0x21c#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := C.D.keep P.K
  have hroom : s.Room acc (List.replicate neg (45 : Byte)).length :=
    C.room.mono (by simp only [List.length_replicate]; split at hb <;> split at hb <;> split at hb <;> omega)
  have hw := P.so.1.1.2.2
  wp_step; wp_step; wp_step; wp_step; wp_step
  refine out_spec' n _ f ν os (by reg_eq hy0) hD' P.text ?_ s ?_ acc P.so (by reg_simp; rw [hy24])
    (List.replicate neg 45) ?_ ?_ ?_ hroom ?_
  · reg_simp; rw [hy2]; exact C.sp1
  · reg_simp; rw [hy2]; exact C.ok1
  · simp only [List.length_replicate]; reg_simp; rw [hy23]
  · reg_simp; exact minus_bytes P.text _ hneg
  · simp only [List.length_replicate]; reg_simp; rw [hy2]
    refine ⟨Or.inl (by rw [show (1073799920#64 : Addr).toNat = 1073799920 from rfl]; omega),
      disj_one hneg (rodata_not_w P.text (by decide) (by decide) hw), fun h0 => ?_,
      fun h0 => disj_one hneg (rodata_not_w P.text (by decide) (by decide) ((P.so.1.2.2.2 h0).2.2.1.2.2))⟩
    have := (P.so.1.2.2.1 h0).1; unfold FilePtr at this; unfold Disj
    rw [show (1073799920#64 : Addr).toNat = 1073799920 from rfl]; omega
  intro z2 ν2 os2 hc hF2 hK2 ht2 hso2 hfs2 hfds2
  rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
  reg_simp
  simp only [BitVec.reduceAnd, BitVec.reduceNot]
  reg_simp at hF2
  rw [hy2] at hF2
  have P2 := C.mod P hF2 (C.safe_out P.so) (fun _ => C.out_tl P.so) hK2 ht2 hso2 hfs2 hfds2
  have hpre2 := hpre.trans (List.prefix_append acc (List.replicate neg 45))
  have hl2 : (acc ++ List.replicate neg (45 : Byte)).length = acc.length + neg := by simp
  have hal := C.spAl
  have hsl := C.spRW.1.lt
  have hA := RW.access (C.spRW.keep P2.K) (b := x 11) (m := 4) (Nat.le_refl _) (by omega) ⟨by omega, by omega⟩
    (by bvo)
  have hA4 := RW.access (C.spRW.keep P2.K) (b := x 11 + 4#64) (m := 4) (by bv_omega) (by bv_omega)
    ⟨by omega, by omega⟩ (by bvo)
  have first := fun (z : Nat → BitVec 64) ν' os' acc' (hz : Clobbers x z eClob) (hz0 : z 0 = 0)
      (hz2 : z 2 = esp x) (hz21 : z 21 = x 11) (hz24 : z 24 = s.o) (hz8 : z 8 = BitVec.ofNat 64 p)
      (hz20 : z 20 = BitVec.ofNat 64 nd) (hz9 : z 9 = BitVec.ofNat 64 fl) (hz18 : z 18 = BitVec.ofNat 64 nt)
      (P' : ESt x r10 s μ os0 zero pv (EWant x f) acc' ν' os') (hpre' : acc0 <+: acc')
      (hb' : acc'.length + 1 + (if p = 0 then 0 else p + 1) + nt + (if left ≠ 0 then fl else 0) ≤
        acc0.length + E) =>
    e_first n x f s μ left width acc0 E C os0 zero pv k p nd hp hpv hnd nt hnt fl hfl z ν' os' acc' hz hz0 hz2
      hz21 hz24 hz8 hz20 hz9 hz18 P' hpre' hb'
  wp_step
  rotate_left
  · rw [hy21]; exact ⟨hA.1, ⟨_, C.leftAt P2⟩, hA.2.1⟩
  rw [hy21, C.leftAt P2]; simp only [Option.getD_some]
  wp_step
  pc_cases
  · have hl0 : left ≠ 0 := fun h => hpc (by first | exact (signExtend_ne_zero left).2 h | rw [hy0, (signExtend_ne_zero left).2 h])
    refine first _ ν2 os2 _ (by clob hy) (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24)
      (by reg_eq hy8) (by reg_eq hy20) (by reg_eq hy9) (by reg_eq hy18) P2 hpre2 ?_
    rw [if_neg (show ¬ (left = 0 ∧ zero ≠ 0) from fun h => hl0 h.1)] at hb; rw [hl2]; omega
  · have hl0 : left = 0 := (signExtend_ne_zero left).1 (by
      have := Classical.not_not.mp hpc; first | exact this | (rw [this]; try rw [hy0]))
    rw [if_neg (show ¬ (left ≠ 0) from fun h => h hl0)] at hb
    wp_step
    rotate_left
    · rw [hy21]; exact ⟨hA4.1, ⟨_, P2.zero⟩, hA4.2.1⟩
    rw [hy21, P2.zero]; simp only [Option.getD_some]
    wp_step
    pc_cases
    · have hz0 : zero ≠ 0 := fun h => hpc (by first | exact (signExtend_ne_zero zero).2 h | rw [hy0, (signExtend_ne_zero zero).2 h])
      rw [if_pos (show left = 0 ∧ zero ≠ 0 from ⟨hl0, hz0⟩)] at hb
      have hD2 := C.D.keep P2.K
      have hD'' := hD2; unfold dataLo dataLen at hD''
      wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
      wps hD''; wps hD''; wps hD''; wps hD''
      rw [hy2]
      obtain ⟨P3, hc3⟩ := C.chunk P2 (c := 48)
        (w := ((808464384#64 <<< 4#6 + 771#64) <<< 16#6 + 771#64) <<< 12#6 + 48#64) (by decide)
      wp_step; wp_step; wp_step; wp_step
      pc_cases
      · have hf0 : fl = 0 := by
          rw [hy9] at hpc
          have := congrArg BitVec.toNat hpc
          simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt hfl] at this; exact this
        refine first _ _ _ _ (by clob hy) (by reg_eq hy0) (by reg_simp; exact hy2) (by reg_eq hy21)
          (by reg_eq hy24) (by reg_eq hy8) (by reg_eq hy20) (by reg_eq hy9) (by reg_eq hy18) P3 hpre2 ?_
        rw [if_neg (show ¬ (left ≠ 0) from fun h => h hl0)]; rw [hl2]; omega
      · have hf0 : 0 < fl := by
          rw [hy9] at hpc
          exact Nat.pos_of_ne_zero fun h => hpc (by rw [h]; rfl)
        refine e_pad_zfill n x f s μ left width acc0 E C os0 zero pv 48 fl _ _ os2 (acc ++ List.replicate neg 45) hf0 hfl (by reg_eq hy0)
          (by reg_eq hy9) (by reg_simp; rw [hy2]) (by reg_simp) (by reg_eq hy24) (by reg_eq hy2)
          (C.room.mono (by rw [hl2]; omega)) P3 hc3 ?_
        intro y' ν' os' hc' h19 P' hch'
        wp_step
        refine first _ _ _ _ (Clobbers.trans (by clob hy) (hc'.mono (clob_sub_e (by decide))))
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ P' (hpre2.trans (List.prefix_append _ _)) ?_
        · rw [hc' 0 (by decide)]; reg_eq hy0
        · rw [hc' 2 (by decide)]; reg_eq hy2
        · rw [hc' 21 (by decide)]; reg_eq hy21
        · rw [hc' 24 (by decide)]; reg_eq hy24
        · rw [hc' 8 (by decide)]; reg_eq hy8
        · rw [hc' 20 (by decide)]; reg_eq hy20
        · rw [hc' 9 (by decide)]; reg_eq hy9
        · rw [hc' 18 (by decide)]; reg_eq hy18
        rw [if_neg (show ¬ (left ≠ 0) from fun h => h hl0)]; simp only [List.length_append, List.length_replicate]; omega
    · have hz0 : zero = 0 := (signExtend_ne_zero zero).1 (by
        have := Classical.not_not.mp hpc; first | exact this | (rw [this]; try rw [hy0]))
      rw [if_neg (show ¬ (left = 0 ∧ zero ≠ 0) from fun h => h.2 hz0)] at hb
      refine first _ ν2 os2 _ (by clob hy) (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24)
        (by reg_eq hy8) (by reg_eq hy20) (by reg_eq hy9) (by reg_eq hy18) P2 hpre2 ?_
      rw [if_neg (show ¬ (left ≠ 0) from fun h => h hl0)]; rw [hl2]; omega

set_option maxHeartbeats 4000000 in
/-- `len = neg + 1 + (prec ? 1 + prec : 0) + nt`, `fill`, `if (!sp->left && !sp->zero) pad(o, ' ', fill)`. -/
theorem e_len (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (p nd : Nat) (hp : p < 2 ^ 32) (hpv : pv = BitVec.ofNat 64 p) (hnd : nd ≤ 780) (nt : Nat) (hnt : 1 ≤ nt ∧ nt ≤ 8)
    (neg : Nat) (hneg : neg ≤ 1)
    (y : Nat → BitVec 64) (ν : Mem) (os : OS) (acc : List Byte)
    (hy : Clobbers x y eClob) (hy0 : y 0 = 0) (hy2 : y 2 = esp x) (hy21 : y 21 = x 11) (hy24 : y 24 = s.o)
    (hy8 : y 8 = BitVec.ofNat 64 p) (hy20 : y 20 = BitVec.ofNat 64 nd)
    (hy18 : y 18 = BitVec.ofNat 64 nt) (hy23 : y 23 = BitVec.ofNat 64 neg)
    (P : ESt x r10 s μ os0 zero pv (EWant x f) acc ν os) (hpre : acc0 <+: acc)
    (hb : acc.length + max width.toNat (neg + 1 + (if p = 0 then 0 else p + 1) + nt) ≤ acc0.length + E) :
    Wp n ⟨&fmt_e+0x1f4#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hal := C.spAl
  have hsl := C.spRW.1.lt
  have hpz : pv = 0 ↔ p = 0 := by
    rw [hpv]; constructor
    · intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this; exact this
    · intro h; rw [h]; rfl
  have sign := fun (z : Nat → BitVec 64) ν' os' acc' fl (hfl : fl < 2 ^ 64) (hz : Clobbers x z eClob)
      (hz0 : z 0 = 0) (hz2 : z 2 = esp x) (hz21 : z 21 = x 11) (hz24 : z 24 = s.o) (hz8 : z 8 = BitVec.ofNat 64 p)
      (hz20 : z 20 = BitVec.ofNat 64 nd) (hz9 : z 9 = BitVec.ofNat 64 fl) (hz18 : z 18 = BitVec.ofNat 64 nt)
      (hz23 : z 23 = BitVec.ofNat 64 neg) (r' : BitVec 64)
      (P' : ESt x r' s μ os0 zero pv (EWant x f) acc' ν' os') (hpre' : acc0 <+: acc')
      (hb' : acc'.length + neg + (if left = 0 ∧ zero ≠ 0 then fl else 0) + 1 + (if p = 0 then 0 else p + 1) + nt +
        (if left ≠ 0 then fl else 0) ≤ acc0.length + E) =>
    e_sign n x f s μ left width acc0 E C os0 zero pv k p nd (by omega) hpv hnd nt hnt fl hfl neg hneg z ν' os' acc'
      hz hz0 hz2 hz21 hz24 hz8 hz20 hz9 hz18 hz23 P' hpre' hb'
  have rest : ∀ z, Clobbers x z eClob → z 0 = 0 → z 2 = esp x → z 21 = x 11 → z 24 = s.o →
      z 8 = BitVec.ofNat 64 p → z 20 = BitVec.ofNat 64 nd → z 18 = BitVec.ofNat 64 nt →
      z 23 = BitVec.ofNat 64 neg → z 14 = BitVec.ofNat 64 (if p = 0 then 0 else p + 1) →
      Wp n ⟨&fmt_e+0x204#64, z, f, ν, os⟩ := by
    intro z hz hz0 hz2 hz21 hz24 hz8 hz20 hz18 hz23 hz14
    have hA := RW.access (C.spRW.keep P.K) (b := x 11 + 8#64) (m := 8) (by bv_omega) (by bv_omega)
      ⟨by omega, by omega⟩ (by bvo)
    have hL : z 23 + 1#64 + z 18 + z 14 =
        BitVec.ofNat 64 (neg + 1 + (if p = 0 then 0 else p + 1) + nt) := by
      rw [hz23, hz18, hz14]; split <;> bv_omega
    wp_step; wp_step
    rotate_left
    · rw [hz21]; exact ⟨hA.1, ⟨_, C.widthAt P⟩, hA.2.1⟩
    rw [hz21, C.widthAt P]; simp only [Option.getD_some]
    wp_step; wp_step; wp_step
    have hlt : neg + 1 + (if p = 0 then 0 else p + 1) + nt < 2 ^ 64 := by split <;> omega
    pc_cases
    · have hlw : neg + 1 + (if p = 0 then 0 else p + 1) + nt < width.toNat := by
        (try reg_simp at hpc); rw [hL] at hpc
        have := BitVec.lt_def.mp hpc; simp only [BitVec.toNat_ofNat] at this
        rwa [Nat.mod_eq_of_lt hlt] at this
      have hA8 := RW.access (C.spRW.keep P.K) (b := x 11) (m := 8) (Nat.le_refl _) (by omega)
        ⟨by omega, by omega⟩ (by bvo)
      obtain ⟨v, hv⟩ := load_isSome hA8.2.1
      have hvz := load8_eq_zero hv (C.leftAt P) P.zero
      have hfl : width - BitVec.ofNat 64 (neg + 1 + (if p = 0 then 0 else p + 1) + nt) =
          BitVec.ofNat 64 (width.toNat - (neg + 1 + (if p = 0 then 0 else p + 1) + nt)) := by
        generalize (if p = 0 then 0 else p + 1) = q at *; bv_omega
      wp_step
      rotate_left
      · rw [hz21]; exact ⟨hA8.1, ⟨_, hv⟩, hA8.2.1⟩
      rw [hz21, hv]; simp only [Option.getD_some]
      wp_step; wp_step
      pc_cases
      · have hlz : ¬ (left = 0 ∧ zero = 0) := fun h => hpc (by first | exact hvz.2 h | rw [hz0, hvz.2 h])
        refine sign _ ν os acc (width.toNat - (neg + 1 + (if p = 0 then 0 else p + 1) + nt)) (by omega) (by clob hz) (by reg_eq hz0) (by reg_eq hz2) (by reg_eq hz21)
          (by reg_eq hz24) (by reg_eq hz8) (by reg_eq hz20) (by reg_simp; rw [hL]; exact hfl) (by reg_eq hz18)
          (by reg_eq hz23) _ P hpre ?_
        by_cases hl0 : left = 0
        · rw [if_pos (show left = 0 ∧ zero ≠ 0 from ⟨hl0, fun h => hlz ⟨hl0, h⟩⟩),
            if_neg (show ¬ (left ≠ 0) from fun h => h hl0)]
          omega
        · rw [if_neg (show ¬ (left = 0 ∧ zero ≠ 0) from fun h => hl0 h.1), if_pos hl0]
          omega
      · have hlz : left = 0 ∧ zero = 0 := hvz.1 (by
          have := Classical.not_not.mp hpc; first | exact this | (rw [this]; try rw [hz0]))
        have hD2 := C.D.keep P.K
        have hD'' := hD2; unfold dataLo dataLen at hD''
        wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
        wps hD''; wps hD''; wps hD''; wps hD''; wps hD''
        rw [hz2]
        rw [hz 26 (by decide)]
        obtain ⟨P3, hc3⟩ := C.chunk (C.st848 P (x 26)) (c := 32)
          (w := ((269488128#64 <<< 4#6 + 257#64) <<< 16#6 + 257#64) <<< 13#6 + 32#64) (by decide)
        wp_step; wp_step; wp_step
        refine e_pad_sfill n x f s μ left width acc0 E C os0 zero pv 32
          (width.toNat - (neg + 1 + (if p = 0 then 0 else p + 1) + nt)) _ _ os acc (by omega) (by omega)
          (by reg_eq hz0) (by reg_simp; rw [hL]; exact hfl) (by reg_simp; rw [hz2]) (by reg_simp; first | rfl | (rw [hz0]; rfl))
          (by reg_eq hz24) (by reg_eq hz2) (C.room.mono (by omega)) P3 hc3 ?_
        intro y' ν' os' hc' h19 P' hch'
        have H : Clobbers x y' (eClob ++ [26]) :=
          Clobbers.trans (by clob (hz.mono fun j h => List.mem_append_left _ h))
            (hc'.mono fun j h => List.mem_append_left _ (clob_sub_e (by decide) j h))
        have hy2' : y' 2 = esp x := by rw [hc' 2 (by decide)]; reg_eq hz2
        have hA := RW.access (C.D.keep P'.K) (b := esp x + 848#64) (m := 8) (by unfold dataLo; bv_omega)
          (by unfold dataLo dataLen; bv_omega) ⟨by omega, by omega⟩ (by bvo)
        have l26' : ν'.load (esp x + 848#64) 8 = some (x 26) := P'.s10
        wp_step
        rotate_left
        · rw [hy2']; exact ⟨hA.1, ⟨_, l26'⟩, hA.2.1⟩
        rw [hy2', l26']; simp only [Option.getD_some]
        wp_step
        refine sign _ ν' os' _ (width.toNat - (neg + 1 + (if p = 0 then 0 else p + 1) + nt)) (by omega)
          (clobbers_restore' (B := [26]) (by clob H) (by intro j hj; simp only [List.mem_singleton] at hj; subst hj; reg_simp))
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ P' (hpre.trans (List.prefix_append _ _)) ?_
        · reg_simp; rw [hc' 0 (by decide)]; reg_eq hz0
        · reg_simp; exact hy2'
        · reg_simp; rw [hc' 21 (by decide)]; reg_eq hz21
        · reg_simp; rw [hc' 24 (by decide)]; reg_eq hz24
        · reg_simp; rw [hc' 8 (by decide)]; reg_eq hz8
        · reg_simp; rw [hc' 20 (by decide)]; reg_eq hz20
        · reg_simp; rw [hc' 9 (by decide)]; reg_simp; rw [hL]; exact hfl
        · reg_simp; rw [hc' 18 (by decide)]; reg_eq hz18
        · reg_simp; rw [hc' 23 (by decide)]; reg_eq hz23
        rw [if_neg (show ¬ (left = 0 ∧ zero ≠ 0) from fun h => h.2 hlz.2),
          if_neg (show ¬ (left ≠ 0) from fun h => h hlz.1)]
        simp only [List.length_append, List.length_replicate]; omega
    · have hlw : width.toNat ≤ neg + 1 + (if p = 0 then 0 else p + 1) + nt := by
        have hpc' := hpc; (try reg_simp at hpc'); rw [hL] at hpc'
        have := BitVec.le_def.mp (BitVec.not_lt.mp hpc'); simp only [BitVec.toNat_ofNat] at this
        rwa [Nat.mod_eq_of_lt hlt] at this
      wp_step
      refine sign _ ν os acc 0 (by omega) (by clob hz) (by reg_eq hz0) (by reg_eq hz2) (by reg_eq hz21)
        (by reg_eq hz24) (by reg_eq hz8) (by reg_eq hz20) (by reg_simp; rfl) (by reg_eq hz18)
        (by reg_eq hz23) _ P hpre ?_
      have h1 : (if left = 0 ∧ zero ≠ 0 then 0 else 0) = 0 := by split <;> rfl
      have h2 : (if left ≠ 0 then 0 else 0) = 0 := by split <;> rfl
      rw [h1, h2]; omega
  have hpl : DataAddr (esp x) 8 ∧ (∃ v, ν.load (esp x) 8 = some v) ∧ ν.readable (esp x) 8 := by
    have hA := RW.access (C.D.keep P.K) (b := esp x) (m := 8) (by unfold dataLo; bv_omega)
      (by unfold dataLo dataLen; bv_omega) ⟨by omega, by omega⟩ (by bvo)
    exact ⟨hA.1, ⟨_, P.prec⟩, hA.2.1⟩
  wp_step
  rotate_left
  · rw [hy2]; exact hpl
  rw [hy2, P.prec]; simp only [Option.getD_some]
  wp_step; wp_step
  pc_cases
  · have h0 : p = 0 := hpz.mp (by first | exact hpc | exact Classical.not_not.mp hpc)
    exact rest _ (by clob hy) (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24) (by reg_eq hy8)
      (by reg_eq hy20) (by reg_eq hy18) (by reg_eq hy23) (by reg_simp; rw [if_pos h0]; rfl)
  · have h0 : p ≠ 0 := fun h => hpc (by first | exact hpz.mpr h | rw [hy0]; exact hpz.mpr h)
    wp_step
    exact rest _ (by clob hy) (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24) (by reg_eq hy8)
      (by reg_eq hy20) (by reg_eq hy18) (by reg_eq hy23) (by reg_simp; rw [if_neg h0, hy8]; bv_omega)

set_option maxHeartbeats 4000000 in
theorem wp_mem {n : Nat} {pc : BitVec 64} {X f : Nat → BitVec 64} {os : OS} {M : Mem} {Q : Mem → Prop}
    (h : Q M) (k : ∀ ν, Q ν → Wp n ⟨pc, X, f, ν, os⟩) : Wp n ⟨pc, X, f, M, os⟩ := k M h

/-- `fmt_e`'s exponent-digit stores at `b7b4`, then `e_len`. -/
theorem e_b7b4 (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (p nd : Nat) (hp : p < 2 ^ 32) (hpv : pv = BitVec.ofNat 64 p) (hnd : nd ≤ 780)
    (neg : Nat) (hneg : neg ≤ 1) (nt : Nat) (hnt : nt = 4 ∨ nt = 5)
    (y : Nat → BitVec 64) (ν : Mem) (os : OS)
    (hy : Clobbers x y eClob) (hy0 : y 0 = 0) (hy2 : y 2 = esp x) (hy21 : y 21 = x 11)
    (hy24 : y 24 = s.o) (hy8 : y 8 = BitVec.ofNat 64 p) (hy20 : y 20 = BitVec.ofNat 64 nd)
    (hy23 : y 23 = BitVec.ofNat 64 neg) (hy11 : y 11 = BitVec.ofNat 64 (nt - 1))
    (hy13 : y 13 = BitVec.ofNat 64 (nt - 2)) (hy18 : y 18 = BitVec.ofNat 64 nt)
    (P : ESt x r10 s μ os0 zero pv (EWant x f) acc0 ν os)
    (hb : max width.toNat (neg + 1 + (if p = 0 then 0 else p + 1) + nt) ≤ E) :
    Wp n ⟨&fmt_e+0x1d8#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := C.D.keep P.K
  have hD'' := hD'; unfold dataLo dataLen at hD''
  rcases hnt with rfl | rfl <;> simp only [show 4 - 1 = 3 from rfl, show 4 - 2 = 2 from rfl,
    show 5 - 1 = 4 from rfl] at hy11 hy13
  · wp_step; wp_step; wp_step
    wps hD''
    wp_step; wp_step
    wps hD''
    refine e_len n x f s μ left width acc0 E C os0 zero pv k p nd hp hpv hnd 4 (by omega) neg hneg _ _ os acc0
      (by clob hy) (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24) (by reg_eq hy8)
      (by reg_eq hy20) (by reg_eq hy18) (by reg_eq hy23)
      (C.stk (C.stk P _ (by bv_omega) (by bv_omega) (fun _ => .inl (by bv_omega))) _ (by bv_omega) (by bv_omega)
        (fun _ => .inl (by bv_omega)))
      (List.prefix_refl _) (by omega)
  · wp_step; wp_step; wp_step
    wps hD''
    wp_step; wp_step
    wps hD''
    refine e_len n x f s μ left width acc0 E C os0 zero pv k p nd hp hpv hnd 5 (by omega) neg hneg _ _ os acc0
      (by clob hy) (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24) (by reg_eq hy8)
      (by reg_eq hy20) (by reg_eq hy18) (by reg_eq hy23)
      (C.stk (C.stk P _ (by bv_omega) (by bv_omega) (fun _ => .inl (by bv_omega))) _ (by bv_omega) (by bv_omega)
        (fun _ => .inl (by bv_omega)))
      (List.prefix_refl _) (by omega)

/-- The exponent tail `e±dd[d]` at `sp+32`, the first digit at `sp+31`, restoring `s10`, `s11`. -/
theorem e_tailb (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (p nd : Nat) (hp : p < 2 ^ 32) (hpv : pv = BitVec.ofNat 64 p) (hnd : nd ≤ 780)
    (neg : Nat) (hneg : neg ≤ 1)
    (y : Nat → BitVec 64) (ν : Mem) (os : OS)
    (hy : Clobbers x y (eClob ++ [26, 27])) (hy0 : y 0 = 0) (hy2 : y 2 = esp x) (hy21 : y 21 = x 11)
    (hy24 : y 24 = s.o) (hy8 : y 8 = BitVec.ofNat 64 p) (hy20 : y 20 = BitVec.ofNat 64 nd)
    (hy23 : y 23 = BitVec.ofNat 64 neg) (hy25 : y 25 = x 12)
    (P : ESt x (x 26) s μ os0 zero pv False acc0 ν os) (h840 : ν.load (esp x + 840#64) 8 = some (x 27))
    (hb : max width.toNat (neg + 1 + (if p = 0 then 0 else p + 1) + 5) ≤ E) :
    Wp n ⟨&fmt_e+0x150#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := C.D.keep P.K
  have hD'' := hD'; unfold dataLo dataLen at hD''
  wp_step; wp_step; wp_step; wp_step; wp_step
  wps hD''
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  pc_cases
  rotate_left
  wp_step
  all_goals
    wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
    wps hD''
    wp_step; wp_step
    rw [hy2]
    refine wp_mem (Q := fun ν' => ESt x (x 26) s μ os0 zero pv (EWant x f) acc0 ν' os ∧
        ν'.load (esp x + 840#64) 8 = some (x 27))
      ⟨C.tail32 (C.stk P _ (by bv_omega) (by bv_omega)) _ (fun hE => by
        first | (have h12 := hE.1; rw [← hy25] at h12; simp_all; bv_decide)
              | (exfalso; have h12 := hE.1; rw [← hy25] at h12; simp_all)), by
        rw [load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega),
          load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega)]; exact h840⟩ ?_
    rintro ν2 ⟨P2, h840'⟩
    pc_cases
    · have hA := RW.access (C.D.keep P2.K) (b := esp x + 848#64) (m := 8) (by unfold dataLo; bv_omega)
        (by unfold dataLo dataLen; bv_omega) ⟨by omega, by omega⟩ (by bvo)
      have hB := RW.access (C.D.keep P2.K) (b := esp x + 840#64) (m := 8) (by unfold dataLo; bv_omega)
        (by unfold dataLo dataLen; bv_omega) ⟨by omega, by omega⟩ (by bvo)
      have l26 : ν2.load (esp x + 848#64) 8 = some (x 26) := P2.s10
      wp_step
      rotate_left
      · rw [hy2]; exact ⟨hA.1, ⟨_, l26⟩, hA.2.1⟩
      rw [hy2, l26]; simp only [Option.getD_some]
      wp_step
      rotate_left
      · rw [hy2]; exact ⟨hB.1, ⟨_, h840'⟩, hB.2.1⟩
      rw [hy2, h840']; simp only [Option.getD_some]
      wp_step; wp_step; wp_step; wp_step
      refine e_b7b4 n x f s μ left width acc0 E C os0 zero pv k p nd hp hpv hnd neg hneg 4 (by omega) _ _ os
        (clobbers_restore' (B := [26, 27]) (by clob hy) (by
          intro j hj; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
          rcases hj with rfl | rfl <;> reg_simp))
        (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24) (by reg_eq hy8)
        (by reg_eq hy20) (by reg_eq hy23) (by reg_simp <;> rfl) (by reg_simp <;> rfl) (by reg_simp <;> rfl)
        P2 (by omega)
    · wp_step; wp_step
      have hA := RW.access (C.D.keep P2.K) (b := esp x + 848#64) (m := 8) (by unfold dataLo; bv_omega)
        (by unfold dataLo dataLen; bv_omega) ⟨by omega, by omega⟩ (by bvo)
      have hB := RW.access (C.D.keep P2.K) (b := esp x + 840#64) (m := 8) (by unfold dataLo; bv_omega)
        (by unfold dataLo dataLen; bv_omega) ⟨by omega, by omega⟩ (by bvo)
      have l26 : ν2.load (esp x + 848#64) 8 = some (x 26) := P2.s10
      wp_step
      rotate_left
      · rw [hy2]; exact ⟨hA.1, ⟨_, l26⟩, hA.2.1⟩
      rw [hy2, l26]; simp only [Option.getD_some]
      wp_step
      rotate_left
      · rw [hy2]; exact ⟨hB.1, ⟨_, h840'⟩, hB.2.1⟩
      rw [hy2, h840']; simp only [Option.getD_some]
      wp_step; wp_step; wp_step; wp_step
      have hD2 := C.D.keep P2.K
      have hD'' := hD2; unfold dataLo dataLen at hD''
      wps hD''
      refine e_b7b4 n x f s μ left width acc0 E C os0 zero pv k p nd hp hpv hnd neg hneg 5 (by omega) _ _ os
        (clobbers_restore' (B := [26, 27]) (by clob hy) (by
          intro j hj; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
          rcases hj with rfl | rfl <;> reg_simp))
        (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24) (by reg_eq hy8)
        (by reg_eq hy20) (by reg_eq hy23) (by reg_simp <;> rfl) (by reg_simp <;> rfl) (by reg_simp <;> rfl)
        (C.stk P2 _ (by bv_omega) (by bv_omega) (fun _ => .inl (by bv_omega))) (by omega)

/-- The register/memory state shared by the code before the exponent tail (`b72c`). -/
structure TPre (x : Nat → BitVec 64) (s : Sink) (μ : Mem) (os0 : OS) (zero : BitVec 32) (pv : BitVec 64)
    (acc0 : List Byte) (p neg : Nat) (y : Nat → BitVec 64) (ν : Mem) (os : OS) : Prop where
  hy : Clobbers x y (eClob ++ [26, 27])
  y0 : y 0 = 0
  y2 : y 2 = esp x
  y21 : y 21 = x 11
  y24 : y 24 = s.o
  y8 : y 8 = BitVec.ofNat 64 p
  y23 : y 23 = BitVec.ofNat 64 neg
  P : ESt x (x 26) s μ os0 zero pv False acc0 ν os
  h840 : ν.load (esp x + 840#64) 8 = some (x 27)
  y25 : y 25 = x 12

macro "tpre " T:term "," P:term "," h:term : tactic =>
  `(tactic| exact ⟨by clob ($T).hy, by reg_eq ($T).y0, by reg_eq ($T).y2, by reg_eq ($T).y21,
    by reg_eq ($T).y24, by reg_eq ($T).y8, by reg_eq ($T).y23, $P, $h, by reg_eq ($T).y25⟩)

theorem e_go (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (p nd : Nat) (hp : p < 2 ^ 32) (hpv : pv = BitVec.ofNat 64 p) (hnd : nd ≤ 780)
    (neg : Nat) (hneg : neg ≤ 1) (y : Nat → BitVec 64) (ν : Mem) (os : OS)
    (T : TPre x s μ os0 zero pv acc0 p neg y ν os) (hy20 : y 20 = BitVec.ofNat 64 nd)
    (hb : max width.toNat (neg + 1 + (if p = 0 then 0 else p + 1) + 5) ≤ E) :
    Wp n ⟨&fmt_e+0x150#64, y, f, ν, os⟩ :=
  e_tailb n x f s μ left width acc0 E C os0 zero pv k p nd hp hpv hnd neg hneg y ν os T.hy T.y0 T.y2 T.y21
    T.y24 T.y8 hy20 T.y23 T.y25 T.P T.h840 hb

set_option maxHeartbeats 4000000 in
/-- `first = '0' + edig[0]`, then the tail. -/
theorem e_b968 (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (p nd : Nat) (hp : p < 2 ^ 32) (hpv : pv = BitVec.ofNat 64 p) (hnd : nd ≤ 780)
    (neg : Nat) (hneg : neg ≤ 1) (y : Nat → BitVec 64) (ν : Mem) (os : OS)
    (T : TPre x s μ os0 zero pv acc0 p neg y ν os) (hy20 : y 20 = BitVec.ofNat 64 nd)
    (hy9 : y 9 = eStatic)
    (hb : max width.toNat (neg + 1 + (if p = 0 then 0 else p + 1) + 5) ≤ E) :
    Wp n ⟨&fmt_e+0x38c#64, y, f, ν, os⟩ := by
  have hD' := C.D.keep T.P.K
  have hR := hD'.sub (b := edig) (m := 780) (by unfold dataLo; decide) (by unfold dataLo dataLen; decide)
  have hR0 := readable_byte hR.1 hR.2.1 (i := 0) (by omega)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at hR0
  have he : y 9 + 520#64 = edig := by rw [hy9]; rfl
  wp_step
  rotate_left
  · rw [he]; exact hR0
  obtain ⟨v, hv⟩ := hR0.2.1
  rw [he, hv]; simp only [Option.getD_some]
  wp_step; wp_step; wp_step
  exact e_go n x f s μ left width acc0 E C os0 zero pv k p nd hp hpv hnd neg hneg _ ν os (by tpre T, T.P, T.h840)
    (by reg_eq hy20) hb

theorem TPre.sta {x : Nat → BitVec 64} {s : Sink} {μ : Mem} {left : BitVec 32} {width : BitVec 64}
    {acc0 : List Byte} {E : Nat} (C : ECtx x s μ left width acc0 E) {os0 : OS} {zero : BitVec 32}
    {pv : BitVec 64} {p neg : Nat} {y : Nat → BitVec 64} {ν : Mem} {os : OS}
    (T : TPre x s μ os0 zero pv acc0 p neg y ν os) {a : Addr} {m : Nat}
    (v : BitVec (8 * m)) (h1 : eStatic.toNat ≤ a.toNat) (h2 : a.toNat + m ≤ eStatic.toNat + 1300) :
    TPre x s μ os0 zero pv acc0 p neg y (ν.store a m v) os := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have he : eStatic.toNat = &x := rfl
  refine { T with P := C.sta T.P v h1 h2, h840 := ?_ }
  rw [load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega)]; exact T.h840

set_option maxHeartbeats 4000000 in
/-- Rounding carried out of the top digit: `edig[0] = 1`, `e10++`, `first = '1'`. -/
theorem e_bd50 (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (p nd : Nat) (hp : p < 2 ^ 32) (hpv : pv = BitVec.ofNat 64 p) (hnd : nd ≤ 780)
    (neg : Nat) (hneg : neg ≤ 1) (y : Nat → BitVec 64) (ν : Mem) (os : OS)
    (T : TPre x s μ os0 zero pv acc0 p neg y ν os) (hy20 : y 20 = BitVec.ofNat 64 nd)
    (hy9 : y 9 = eStatic)
    (hb : max width.toNat (neg + 1 + (if p = 0 then 0 else p + 1) + 5) ≤ E) :
    Wp n ⟨&fmt_e+0x774#64, y, f, ν, os⟩ := by
  have hD' := C.D.keep T.P.K
  have hD'' := hD'; unfold dataLo dataLen at hD''
  have he : y 9 + 520#64 = edig := by rw [hy9]; rfl
  wp_step
  wps hD''
  rw [he]
  refine wp_mem (Q := fun ν' => TPre x s μ os0 zero pv acc0 p neg y ν' os)
    (T.sta C _ (by decide) (by decide)) ?_
  intro ν1 T1
  wp_step; wp_step; wp_step
  exact e_go n x f s μ left width acc0 E C os0 zero pv k p nd hp hpv hnd neg hneg _ ν1 os
    (by tpre T1, T1.P, T1.h840) (by reg_eq hy20) hb

set_option maxHeartbeats 8000000 in
/-- The round-up carry loop at `b950`: `while (i >= 0 && edig[i] == 9) edig[i--] = 0`. -/
theorem e_up (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (p nd : Nat) (hp : p < 2 ^ 32) (hpv : pv = BitVec.ofNat 64 p) (hnd : nd ≤ 780)
    (neg : Nat) (hneg : neg ≤ 1)
    (hb : max width.toNat (neg + 1 + (if p = 0 then 0 else p + 1) + 5) ≤ E) :
    ∀ i y ν os, i < 780 → TPre x s μ os0 zero pv acc0 p neg y ν os → y 20 = BitVec.ofNat 64 nd →
      y 9 = eStatic → y 14 = BitVec.ofNat 64 i → y 15 = edig + BitVec.ofNat 64 i → y 12 = 9#64 →
      y 10 = 18446744073709551615#64 → Wp n ⟨&fmt_e+0x374#64, y, f, ν, os⟩ := by
  intro i
  induction i with
  | zero =>
    intro y ν os hi T hy20 hy9 hy14 hy15 hy12 hy10
    have hD' := C.D.keep T.P.K
    have hD'' := hD'; unfold dataLo dataLen at hD''
    have hR := hD'.sub (b := edig) (m := 780) (by unfold dataLo; decide) (by unfold dataLo dataLen; decide)
    have hRi := readable_byte hR.1 hR.2.1 (i := 0) (by omega)
    wp_step
    rotate_left
    · rw [hy15]; exact hRi
    obtain ⟨v, hv⟩ := hRi.2.1
    rw [hy15, hv]; simp only [Option.getD_some]
    wp_step
    pc_cases
    · wps hD''
      rw [hy15]
      refine wp_mem (Q := fun ν' => TPre x s μ os0 zero pv acc0 p neg y ν' os)
        (T.sta C _ (by unfold eStatic; bv_omega) (by unfold eStatic; bv_omega)) ?_
      intro ν1 T1
      wp_step; wp_step; wp_step
      rw [if_pos trivial]
      exact e_bd50 n x f s μ left width acc0 E C os0 zero pv k p nd hp hpv hnd neg hneg _ ν1 os
        (by tpre T1, T1.P, T1.h840) (by reg_eq hy20) (by reg_eq hy9) hb
    · have ha : y 9 + 520#64 = edig + BitVec.ofNat 64 (0) := by rw [hy9]; unfold eStatic; bv_omega
      wp_step; wp_step
      rotate_left
      · rw [ha]; exact hRi
      rw [ha, hv]; simp only [Option.getD_some]
      wp_step
      wps hD''
      rw [ha]
      refine wp_mem (Q := fun ν' => TPre x s μ os0 zero pv acc0 p neg y ν' os)
        (T.sta C _ (by unfold eStatic; bv_omega) (by unfold eStatic; bv_omega)) ?_
      intro ν1 T1
      exact e_b968 n x f s μ left width acc0 E C os0 zero pv k p nd hp hpv hnd neg hneg _ ν1 os
        (by tpre T1, T1.P, T1.h840) (by reg_eq hy20) (by reg_eq hy9) hb
  | succ i ih =>
    intro y ν os hi T hy20 hy9 hy14 hy15 hy12 hy10
    have hD' := C.D.keep T.P.K
    have hD'' := hD'; unfold dataLo dataLen at hD''
    have hR := hD'.sub (b := edig) (m := 780) (by unfold dataLo; decide) (by unfold dataLo dataLen; decide)
    have hRi := readable_byte hR.1 hR.2.1 (i := i + 1) (by omega)
    wp_step
    rotate_left
    · rw [hy15]; exact hRi
    obtain ⟨v, hv⟩ := hRi.2.1
    rw [hy15, hv]; simp only [Option.getD_some]
    wp_step
    pc_cases
    · wps hD''
      rw [hy15]
      refine wp_mem (Q := fun ν' => TPre x s μ os0 zero pv acc0 p neg y ν' os)
        (T.sta C _ (by unfold eStatic; bv_omega) (by unfold eStatic; bv_omega)) ?_
      intro ν1 T1
      wp_step; wp_step; wp_step
      rw [hy14, sext_dec' i (by omega), if_neg (show ¬ BitVec.ofNat 64 i = 18446744073709551615#64 by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega)]
      exact ih _ ν1 os (by omega) (by tpre T1, T1.P, T1.h840) (by reg_eq hy20) (by reg_eq hy9) (by reg_simp)
        (by reg_simp; rw [hy15]; bv_omega) (by reg_eq hy12) (by reg_eq hy10)
    · have ha : y 9 + y 14 + 520#64 = edig + BitVec.ofNat 64 (i + 1) := by rw [hy9, hy14]; unfold eStatic; bv_omega
      wp_step; wp_step
      rotate_left
      · rw [ha]; exact hRi
      rw [ha, hv]; simp only [Option.getD_some]
      wp_step
      wps hD''
      rw [ha]
      refine wp_mem (Q := fun ν' => TPre x s μ os0 zero pv acc0 p neg y ν' os)
        (T.sta C _ (by unfold eStatic; bv_omega) (by unfold eStatic; bv_omega)) ?_
      intro ν1 T1
      exact e_b968 n x f s μ left width acc0 E C os0 zero pv k p nd hp hpv hnd neg hneg _ ν1 os
        (by tpre T1, T1.P, T1.h840) (by reg_eq hy20) (by reg_eq hy9) hb

/-- Load `prec` from `0(sp)`. -/
theorem ECtx.precAcc {x : Nat → BitVec 64} {s : Sink} {μ : Mem} {left : BitVec 32} {width : BitVec 64}
    {acc0 : List Byte} {E : Nat} {r10 : BitVec 64} (C : ECtx x s μ left width acc0 E) {os0 : OS} {zero : BitVec 32} {pv : BitVec 64}
    {acc : List Byte} {ν : Mem} {os : OS} (P : ESt x r10 s μ os0 zero pv TL acc ν os) :
    DataAddr (esp x) 8 ∧ (∃ v, ν.load (esp x) 8 = some v) ∧ ν.readable (esp x) 8 := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hal := C.spAl
  have hA := RW.access (C.D.keep P.K) (b := esp x) (m := 8) (by unfold dataLo; bv_omega)
    (by unfold dataLo dataLen; bv_omega) ⟨by omega, by omega⟩ (by bvo)
  exact ⟨hA.1, ⟨_, P.prec⟩, hA.2.1⟩

set_option maxHeartbeats 4000000 in
/-- Round up: `b92c` sets up the carry loop. -/
theorem e_b92c (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (p nd : Nat) (hp : p < 2 ^ 32) (hpv : pv = BitVec.ofNat 64 p) (hnd : nd ≤ 780)
    (neg : Nat) (hneg : neg ≤ 1) (y : Nat → BitVec 64) (ν : Mem) (os : OS)
    (T : TPre x s μ os0 zero pv acc0 p neg y ν os) (hy20 : y 20 = BitVec.ofNat 64 nd)
    (hy9 : y 9 = eStatic)
    (hb : max width.toNat (neg + 1 + (if p = 0 then 0 else p + 1) + 5) ≤ E) (hy16 : y 16 = edig) (hp1 : p < 780) :
    Wp n ⟨&fmt_e+0x350#64, y, f, ν, os⟩ := by
  wp_step
  rotate_left
  · rw [T.y2]; exact C.precAcc T.P
  rw [T.y2, T.P.prec]; simp only [Option.getD_some]
  wp_step; wp_step; wp_step; wp_step
  exact e_up n x f s μ left width acc0 E C os0 zero pv k p nd hp hpv hnd neg hneg hb p _ ν os hp1
    (by tpre T, T.P, T.h840) (by reg_eq hy20) (by reg_eq hy9) (by reg_simp; exact hpv)
    (by reg_simp; rw [hy16, hpv]) (by reg_simp; rw [T.y0]; rfl) (by reg_simp; rw [T.y0]; rfl)

set_option maxHeartbeats 8000000 in
/-- The sticky-digit scan at `ba30` (round half to even): `a4 |= edig[i] != 0` for `i` in `[q+2, K)`. -/
theorem e_tie (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (p nd : Nat) (hp : p < 2 ^ 32) (hpv : pv = BitVec.ofNat 64 p) (hnd : nd ≤ 780)
    (neg : Nat) (hneg : neg ≤ 1) (hp1 : p < 780) (K : Nat) (hK : K ≤ 780)
    (hb : max width.toNat (neg + 1 + (if p = 0 then 0 else p + 1) + 5) ≤ E) :
    ∀ m q y ν os, q + 3 + m = K → TPre x s μ os0 zero pv acc0 p neg y ν os →
      y 20 = BitVec.ofNat 64 nd → y 9 = eStatic → y 16 = edig → y 13 = edig + BitVec.ofNat 64 q →
      y 12 = edig + BitVec.ofNat 64 (K - 2) → Wp n ⟨&fmt_e+0x454#64, y, f, ν, os⟩ := by
  intro m
  induction m with
  | zero =>
    intro q y ν os hq T hy20 hy9 hy16 hy13 hy12
    have hD' := C.D.keep T.P.K
    have hR := hD'.sub (b := edig) (m := 780) (by unfold dataLo; decide) (by unfold dataLo dataLen; decide)
    have hRi := readable_byte hR.1 hR.2.1 (i := q + 2) (by omega)
    have ha : y 13 + 2#64 = edig + BitVec.ofNat 64 (q + 2) := by rw [hy13]; bv_omega
    wp_step
    rotate_left
    · rw [ha]; exact hRi
    obtain ⟨v, hv⟩ := hRi.2.1
    rw [ha, hv]; simp only [Option.getD_some]
    wp_step; wp_step; wp_step; wp_step; wp_step
    pc_cases
    ·
      exfalso; (try reg_simp at hpc); rw [hy12, hy13] at hpc; apply hpc; bv_omega
    · wp_step
      pc_cases hz
      · exact e_b92c n x f s μ left width acc0 E C os0 zero pv k p nd hp hpv hnd neg hneg _ ν os
          (by tpre T, T.P, T.h840) (by reg_eq hy20) (by reg_eq hy9) hb (by reg_eq hy16) hp1
      · wp_step
        exact e_b968 n x f s μ left width acc0 E C os0 zero pv k p nd hp hpv hnd neg hneg _ ν os
          (by tpre T, T.P, T.h840) (by reg_eq hy20) (by reg_eq hy9) hb
  | succ m ih =>
    intro q y ν os hq T hy20 hy9 hy16 hy13 hy12
    have hD' := C.D.keep T.P.K
    have hR := hD'.sub (b := edig) (m := 780) (by unfold dataLo; decide) (by unfold dataLo dataLen; decide)
    have hRi := readable_byte hR.1 hR.2.1 (i := q + 2) (by omega)
    have ha : y 13 + 2#64 = edig + BitVec.ofNat 64 (q + 2) := by rw [hy13]; bv_omega
    wp_step
    rotate_left
    · rw [ha]; exact hRi
    obtain ⟨v, hv⟩ := hRi.2.1
    rw [ha, hv]; simp only [Option.getD_some]
    wp_step; wp_step; wp_step; wp_step; wp_step
    pc_cases
    ·
      exact ih (q + 1) _ ν os (by omega) (by tpre T, T.P, T.h840) (by reg_eq hy20) (by reg_eq hy9)
        (by reg_eq hy16) (by reg_simp; rw [hy13]; bv_omega) (by reg_eq hy12)
    · wp_step
      exfalso; (try reg_simp at hpc); rw [hy12, hy13] at hpc; apply hpc; bv_omega

set_option maxHeartbeats 8000000 in
/-- Rounding at `b910` (when `prec + 1 < K` digits were produced): look at `edig[prec+1]`. -/
theorem e_b910 (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (p : Nat) (hpv : pv = BitVec.ofNat 64 p)
    (neg : Nat) (hneg : neg ≤ 1) (K : Nat) (hK : K ≤ 780) (hpK : p + 1 < K)
    (hb : max width.toNat (neg + 1 + (if p = 0 then 0 else p + 1) + 5) ≤ E)
    (y : Nat → BitVec 64) (ν : Mem) (os : OS) (T : TPre x s μ os0 zero pv acc0 p neg y ν os)
    (hy9 : y 9 = eStatic) (hy16 : y 16 = edig) (hy12 : y 12 = BitVec.ofNat 64 K)
    (hy13 : y 13 = BitVec.ofNat 64 K) :
    Wp n ⟨&fmt_e+0x334#64, y, f, ν, os⟩ := by
  have hp : p < 2 ^ 32 := by omega
  have hD' := C.D.keep T.P.K
  have hR := hD'.sub (b := edig) (m := 780) (by unfold dataLo; decide) (by unfold dataLo dataLen; decide)
  wp_step
  rotate_left
  · rw [T.y2]; exact C.precAcc T.P
  rw [T.y2, T.P.prec, hpv]; simp only [Option.getD_some]
  wp_step; wp_step
  have hR1 := readable_byte hR.1 hR.2.1 (i := p + 1) (by omega)
  have hs : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 p + 1#64)) = BitVec.ofNat 64 (p + 1) := by
    have : BitVec.ofNat 64 p + 1#64 = BitVec.ofNat 64 (p + 1) := by bv_omega
    have h2 : (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (p + 1))).toNat = p + 1 := by simp; omega
    rw [this, sext32_lt (by rw [h2]; omega), h2]
  rw [hs]
  have ha : y 9 + BitVec.ofNat 64 (p + 1) + 520#64 = edig + BitVec.ofNat 64 (p + 1) := by
    rw [hy9]; unfold eStatic; bv_omega
  wp_step
  rotate_left
  · rw [ha]; exact hR1
  obtain ⟨v, hv⟩ := hR1.2.1
  rw [ha, hv]; simp only [Option.getD_some]
  wp_step; wp_step
  pc_cases
  · have hR0 := readable_byte hR.1 hR.2.1 (i := p) (by omega)
    have ha0 : y 9 + BitVec.ofNat 64 p + 520#64 = edig + BitVec.ofNat 64 p := by
      rw [hy9]; unfold eStatic; bv_omega
    wp_step
    rotate_left
    · rw [T.y2]; exact C.precAcc T.P
    rw [T.y2, T.P.prec, hpv]; simp only [Option.getD_some]
    wp_step
    wp_step
    rotate_left
    · rw [ha0]; exact hR0
    obtain ⟨v0, hv0⟩ := hR0.2.1
    rw [ha0, hv0]; simp only [Option.getD_some]
    wp_step; wp_step; wp_step; wp_step
    rw [sext_add p 2 (by omega), hy12, slt_small (by omega) (by omega)]
    pc_cases
    · wp_step
      pc_cases
      · exact e_b92c n x f s μ left width acc0 E C os0 zero pv k p (p + 1) hp hpv (by omega) neg hneg _ ν os
          (by tpre T, T.P, T.h840) (by reg_simp) (by reg_eq hy9) hb (by reg_eq hy16) (by omega)
      · wp_step
        exact e_b968 n x f s μ left width acc0 E C os0 zero pv k p (p + 1) hp hpv (by omega) neg hneg _ ν os
          (by tpre T, T.P, T.h840) (by reg_simp) (by reg_eq hy9) hb
    · wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
      have hlt : p + 2 < K := by simpa using hpc
      rw [hy13, tie_len K p (by omega) (by omega)]
      exact e_tie n x f s μ left width acc0 E C os0 zero pv k p (p + 1) hp hpv (by omega) neg hneg (by omega)
        K hK hb (K - p - 3) p _ ν os (by omega) (by tpre T, T.P, T.h840) (by reg_simp) (by reg_eq hy9)
        (by reg_eq hy16) (by reg_simp; rw [hy16]) (by reg_simp; rw [hy16]; bv_omega)
  · wp_step
    pc_cases
    · exact e_b968 n x f s μ left width acc0 E C os0 zero pv k p (p + 1) hp hpv (by omega) neg hneg _ ν os
        (by tpre T, T.P, T.h840) (by reg_simp) (by reg_eq hy9) hb
    · exact e_b92c n x f s μ left width acc0 E C os0 zero pv k p (p + 1) hp hpv (by omega) neg hneg _ ν os
        (by tpre T, T.P, T.h840) (by reg_simp) (by reg_eq hy9) hb (by reg_eq hy16) (by omega)

/-- Load the exponent adjustment from `8(sp)`. -/
theorem ECtx.slot8Acc {x : Nat → BitVec 64} {s : Sink} {μ : Mem} {left : BitVec 32} {width : BitVec 64}
    {acc0 : List Byte} {E : Nat} {r10 : BitVec 64} (C : ECtx x s μ left width acc0 E) {os0 : OS}
    {zero : BitVec 32} {pv : BitVec 64}
    {acc : List Byte} {ν : Mem} {os : OS} (P : ESt x r10 s μ os0 zero pv TL acc ν os) :
    DataAddr (esp x + 8#64) 8 ∧ (∃ v, ν.load (esp x + 8#64) 8 = some v) ∧ ν.readable (esp x + 8#64) 8 := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hal := C.spAl
  have hA := RW.access (C.D.keep P.K) (b := esp x + 8#64) (m := 8) (by unfold dataLo; bv_omega)
    (by unfold dataLo dataLen; bv_omega) ⟨by omega, by omega⟩ (by bvo)
  exact ⟨hA.1, load_isSome hA.2.1, hA.2.1⟩

set_option maxHeartbeats 8000000 in
/-- After copying the `K` digits into `edig` (`b8fc`): round if `prec + 1 < K`. -/
theorem e_b8fc (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (p : Nat) (hp : p < 2 ^ 32) (hpv : pv = BitVec.ofNat 64 p)
    (neg : Nat) (hneg : neg ≤ 1) (K : Nat) (hK : K ≤ 780)
    (hb : max width.toNat (neg + 1 + (if p = 0 then 0 else p + 1) + 5) ≤ E)
    (y : Nat → BitVec 64) (ν : Mem) (os : OS) (T : TPre x s μ os0 zero pv acc0 p neg y ν os)
    (hy9 : y 9 = eStatic) (hy16 : y 16 = edig) (hy12 : y 12 = BitVec.ofNat 64 K)
    (hy13 : y 13 = BitVec.ofNat 64 K) :
    Wp n ⟨&fmt_e+0x320#64, y, f, ν, os⟩ := by
  wp_step
  rotate_left
  · rw [T.y2]; exact C.slot8Acc T.P
  wp_step; wp_step; wp_step
  rw [T.y8]
  wp_step
  pc_cases
  · have hD' := C.D.keep T.P.K
    have hR := hD'.sub (b := edig) (m := 780) (by unfold dataLo; decide) (by unfold dataLo dataLen; decide)
    have hR0 := readable_byte hR.1 hR.2.1 (i := 0) (by omega)
    simp only [BitVec.add_zero] at hR0
    have he : y 9 + 520#64 = edig := by rw [hy9]; rfl
    wp_step
    rotate_left
    · rw [he]; exact hR0
    wp_step; wp_step; wp_step; wp_step
    exact e_go n x f s μ left width acc0 E C os0 zero pv k p K hp hpv hK neg hneg _ ν os
      (by tpre T, T.P, T.h840) (by reg_eq hy12) hb
  · have hlt : p + 1 < K := by
      (try simp at hpc); rw [hy12] at hpc; bv_omega
    exact e_b910 n x f s μ left width acc0 E C os0 zero pv k p hpv neg hneg K hK hlt hb _ ν os
      (by tpre T, T.P, T.h840) (by reg_eq hy9) (by reg_eq hy16) (by reg_eq hy12) (by reg_eq hy13)

/-- `fmt_e`'s digit buffer `tmp` at `40(sp)`. -/
theorem ECtx.tmpAcc {x : Nat → BitVec 64} {s : Sink} {μ : Mem} {left : BitVec 32} {width : BitVec 64}
    {acc0 : List Byte} {E : Nat} {r10 : BitVec 64} (C : ECtx x s μ left width acc0 E) {os0 : OS}
    {zero : BitVec 32} {pv : BitVec 64}
    {acc : List Byte} {ν : Mem} {os : OS} (P : ESt x r10 s μ os0 zero pv TL acc ν os) (i : Nat) (hi : i < 800) :
    DataAddr (esp x + 40#64 + BitVec.ofNat 64 i) 1 ∧ (∃ v, ν.load (esp x + 40#64 + BitVec.ofNat 64 i) 1 = some v) ∧
      ν.readable (esp x + 40#64 + BitVec.ofNat 64 i) 1 := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hA := RW.access (C.D.keep P.K) (b := esp x + 40#64 + BitVec.ofNat 64 i) (m := 1) (by unfold dataLo; bv_omega)
    (by unfold dataLo dataLen; bv_omega) ⟨by omega, by omega⟩ (by simp)
  exact ⟨hA.1, load_isSome hA.2.1, hA.2.1⟩

set_option maxHeartbeats 8000000 in
/-- The reversing copy at `b8e8`: `edig[j] = tmp[K-1-j]`. -/
theorem e_copy (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (p : Nat) (hp : p < 2 ^ 32) (hpv : pv = BitVec.ofNat 64 p)
    (neg : Nat) (hneg : neg ≤ 1) (K : Nat) (hK : K ≤ 780)
    (hb : max width.toNat (neg + 1 + (if p = 0 then 0 else p + 1) + 5) ≤ E) :
    ∀ m j y ν os, j + 1 + m = K → TPre x s μ os0 zero pv acc0 p neg y ν os →
      y 9 = eStatic → y 16 = edig → y 12 = BitVec.ofNat 64 K → y 13 = BitVec.ofNat 64 K →
      y 11 = esp x + 40#64 → y 15 = esp x + 40#64 + BitVec.ofNat 64 (K - j) → y 14 = edig + BitVec.ofNat 64 j →
      Wp n ⟨&fmt_e+0x30c#64, y, f, ν, os⟩ := by
  intro m
  induction m with
  | zero =>
    intro j y ν os hj T hy9 hy16 hy12 hy13 hy11 hy15 hy14
    have hD' := C.D.keep T.P.K
    have hD'' := hD'; unfold dataLo dataLen at hD''
    have hA := C.tmpAcc T.P (K - j - 1) (by omega)
    have ha : y 15 + 18446744073709551615#64 = esp x + 40#64 + BitVec.ofNat 64 (K - j - 1) := by
      rw [hy15]; bv_omega
    wp_step
    rotate_left
    · rw [ha]; exact hA
    obtain ⟨v, hv⟩ := hA.2.1
    rw [ha, hv]; simp only [Option.getD_some]
    wp_step; wp_step
    wps hD''
    have hb' : y 14 + 1#64 + 18446744073709551615#64 = edig + BitVec.ofNat 64 j := by rw [hy14]; bv_omega
    rw [hb']
    refine wp_mem (Q := fun ν' => TPre x s μ os0 zero pv acc0 p neg y ν' os)
      (T.sta C _ (by unfold eStatic; bv_omega) (by unfold eStatic; bv_omega)) ?_
    intro ν1 T1
    wp_step
    pc_cases
    · exfalso; rw [hy11, hy15] at hpc; apply hpc
      have : K - j = 1 := by omega
      rw [this]; bv_omega
    · exact e_b8fc n x f s μ left width acc0 E C os0 zero pv k p hp hpv neg hneg K hK hb _ ν1 os
        (by tpre T1, T1.P, T1.h840) (by reg_eq hy9) (by reg_eq hy16) (by reg_eq hy12) (by reg_eq hy13)
  | succ m ih =>
    intro j y ν os hj T hy9 hy16 hy12 hy13 hy11 hy15 hy14
    have hD' := C.D.keep T.P.K
    have hD'' := hD'; unfold dataLo dataLen at hD''
    have hA := C.tmpAcc T.P (K - j - 1) (by omega)
    obtain ⟨r, hr1, hr2⟩ : ∃ r, K - j = r + 2 ∧ r < 780 := ⟨K - j - 2, by omega, by omega⟩
    have ha : y 15 + 18446744073709551615#64 = esp x + 40#64 + BitVec.ofNat 64 (K - j - 1) := by
      rw [hy15, hr1, show r + 2 - 1 = r + 1 by omega, BitVec.add_assoc,
        show BitVec.ofNat 64 (r + 2) + 18446744073709551615#64 = BitVec.ofNat 64 (r + 1) by clear ih; bv_omega]
    wp_step
    rotate_left
    · rw [ha]; exact hA
    obtain ⟨v, hv⟩ := hA.2.1
    rw [ha, hv]; simp only [Option.getD_some]
    wp_step; wp_step
    wps hD''
    have hb' : y 14 + 1#64 + 18446744073709551615#64 = edig + BitVec.ofNat 64 j := by rw [hy14]; clear ih; bv_omega
    rw [hb']
    refine wp_mem (Q := fun ν' => TPre x s μ os0 zero pv acc0 p neg y ν' os)
      (T.sta C _ (by unfold eStatic; clear ih; bv_omega) (by unfold eStatic; clear ih; bv_omega)) ?_
    intro ν1 T1
    wp_step
    pc_cases
    · exact ih (j + 1) _ ν1 os (by omega) (by tpre T1, T1.P, T1.h840) (by reg_eq hy9) (by reg_eq hy16)
        (by reg_eq hy12) (by reg_eq hy13) (by reg_eq hy11)
        (by reg_simp; rw [hy15, hr1, show K - (j + 1) = r + 1 by omega]; clear ih; bv_omega)
        (by reg_simp; rw [hy14]; clear ih; bv_omega)
    · exfalso; rw [hy11, hy15, hr1, BitVec.add_assoc] at hpc; apply hpc
      generalize esp x + 40#64 = a at *
      clear ih; bv_omega

set_option maxHeartbeats 4000000 in
/-- Copy the `K` nonzero-trimmed digits into `edig` (`b8d8`). -/
theorem e_b8d8 (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (p : Nat) (hp : p < 2 ^ 32) (hpv : pv = BitVec.ofNat 64 p)
    (neg : Nat) (hneg : neg ≤ 1)
    (hb : max width.toNat (neg + 1 + (if p = 0 then 0 else p + 1) + 5) ≤ E)
    (K : Nat) (hK : K ≤ 780) (hK0 : 0 < K)
    (y : Nat → BitVec 64) (ν : Mem) (os : OS) (T : TPre x s μ os0 zero pv acc0 p neg y ν os)
    (hy9 : y 9 = eStatic) (hy11 : y 11 = esp x + 40#64) (hy12 : y 12 = BitVec.ofNat 64 K)
    (hy13 : y 13 = BitVec.ofNat 64 K) :
    Wp n ⟨&fmt_e+0x2fc#64, y, f, ν, os⟩ := by
  wp_step; wp_step; wp_step; wp_step
  exact e_copy n x f s μ left width acc0 E C os0 zero pv k p hp hpv neg hneg K hK hb (K - 1) 0 _ ν os
    (by omega) (by tpre T, T.P, T.h840) (by reg_eq hy9) (by reg_simp; rw [hy9]; rfl) (by reg_eq hy12)
    (by reg_eq hy13) (by reg_eq hy11) (by reg_simp; rw [hy11, hy12, Nat.sub_zero]) (by reg_simp; rw [hy9]; rfl)

set_option maxHeartbeats 4000000 in
/-- All digits were zero (`b71c`). -/
theorem e_b71c (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (p : Nat) (hp : p < 2 ^ 32) (hpv : pv = BitVec.ofNat 64 p)
    (neg : Nat) (hneg : neg ≤ 1)
    (hb : max width.toNat (neg + 1 + (if p = 0 then 0 else p + 1) + 5) ≤ E)
    (y : Nat → BitVec 64) (ν : Mem) (os : OS) (T : TPre x s μ os0 zero pv acc0 p neg y ν os) :
    Wp n ⟨&fmt_e+0x140#64, y, f, ν, os⟩ := by
  wp_step
  rotate_left
  · rw [T.y2]; exact C.slot8Acc T.P
  wp_step; wp_step; wp_step
  exact e_go n x f s μ left width acc0 E C os0 zero pv k p 0 hp hpv (by omega) neg hneg _ ν os
    (by tpre T, T.P, T.h840) (by reg_simp; rw [T.y0]; rfl) hb

set_option maxHeartbeats 8000000 in
/-- Trim trailing zero digits (`b70c`): `while (j && !tmp[j-1]) j--`. -/
theorem e_trim (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (p : Nat) (hp : p < 2 ^ 32) (hpv : pv = BitVec.ofNat 64 p)
    (neg : Nat) (hneg : neg ≤ 1)
    (hb : max width.toNat (neg + 1 + (if p = 0 then 0 else p + 1) + 5) ≤ E) :
    ∀ c y ν os, c ≤ 780 → TPre x s μ os0 zero pv acc0 p neg y ν os → y 9 = eStatic →
      y 11 = esp x + 40#64 → y 13 = BitVec.ofNat 64 c → Wp n ⟨&fmt_e+0x130#64, y, f, ν, os⟩ := by
  intro c
  induction c with
  | zero =>
    intro y ν os hc T hy9 hy11 hy13
    wp_step; wp_step; wp_step; wp_step
    rw [T.y0, if_neg (by simp)]
    exact e_b71c n x f s μ left width acc0 E C os0 zero pv k p hp hpv neg hneg hb _ ν os
      (by tpre T, T.P, T.h840)
  | succ c ih =>
    intro y ν os hc T hy9 hy11 hy13
    wp_step; wp_step; wp_step; wp_step
    have hs : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (c + 1))) = BitVec.ofNat 64 (c + 1) := by
      have h2 : (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (c + 1))).toNat = c + 1 := by simp; omega
      rw [sext32_lt (by rw [h2]; omega), h2]
    rw [hy13, hs, T.y0, if_pos (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]
    have hA := C.tmpAcc T.P c (by omega)
    have ha : y 11 + (BitVec.ofNat 64 (c + 1) + 18446744073709551615#64) = esp x + 40#64 + BitVec.ofNat 64 c := by
      rw [hy11, BitVec.add_assoc, show BitVec.ofNat 64 (c + 1) + 18446744073709551615#64 = BitVec.ofNat 64 c by
        clear ih; bv_omega, ← BitVec.add_assoc]
    wp_step
    rotate_left
    · rw [ha]; exact hA
    obtain ⟨v, hv⟩ := hA.2.1
    rw [ha, hv]; simp only [Option.getD_some]
    wp_step
    pc_cases
    · exact e_b8d8 n x f s μ left width acc0 E C os0 zero pv k p hp hpv neg hneg hb (c + 1) hc (by omega) _ ν os
        (by tpre T, T.P, T.h840) (by reg_eq hy9) (by reg_eq hy11) (by reg_simp) (by reg_eq hy13)
    · wp_step
      exact ih _ ν os (by omega) (by tpre T, T.P, T.h840) (by reg_eq hy9) (by reg_eq hy11)
        (by reg_simp; clear ih; bv_omega)

theorem TPre.bn {x : Nat → BitVec 64} {s : Sink} {μ : Mem} {left : BitVec 32} {width : BitVec 64}
    {acc0 : List Byte} {E : Nat} (C : ECtx x s μ left width acc0 E) {os0 : OS} {zero : BitVec 32}
    {pv : BitVec 64} {p neg : Nat} {y y' : Nat → BitVec 64} {ν ν' : Mem} {os : OS}
    (T : TPre x s μ os0 zero pv acc0 p neg y ν os) (hc : Clobbers y y' callerSaved)
    (hF : Frame ν ν' (InR eStatic 516)) (hK : KeepPerm ν ν') (ht : textSegment.loaded ν') :
    TPre x s μ os0 zero pv acc0 p neg y' ν' os := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have he : eStatic.toNat = &x := rfl
  exact ⟨T.hy.trans (hc.mono fun j hj => List.mem_append_left _ (List.mem_append_left _ hj)),
    (hc 0 (by decide)).trans T.y0, (hc 2 (by decide)).trans T.y2, (hc 21 (by decide)).trans T.y21,
    (hc 24 (by decide)).trans T.y24, (hc 8 (by decide)).trans T.y8, (hc 23 (by decide)).trans T.y23,
    C.staF T.P hF hK ht (Nat.le_refl _) (by omega),
    hF.load T.h840 fun i hi h => by unfold InR at h; bv_omega, (hc 25 (by decide)).trans T.y25⟩

theorem TPre.mp {x : Nat → BitVec 64} {s : Sink} {μ : Mem} {left : BitVec 32} {width : BitVec 64}
    {acc0 : List Byte} {E : Nat} (C : ECtx x s μ left width acc0 E) {os0 : OS} {zero : BitVec 32}
    {pv : BitVec 64} {p neg : Nat} {y y' : Nat → BitVec 64} {ν ν' : Mem} {os : OS}
    (T : TPre x s μ os0 zero pv acc0 p neg y ν os) (hc : Clobbers y y' callerSaved)
    (hF : Frame ν ν' (mpFoot (esp x) eStatic)) (hK : KeepPerm ν ν') (ht : textSegment.loaded ν') :
    TPre x s μ os0 zero pv acc0 p neg y' ν' os := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have he : eStatic.toNat = &x := rfl
  exact ⟨T.hy.trans (hc.mono fun j hj => List.mem_append_left _ (List.mem_append_left _ hj)),
    (hc 0 (by decide)).trans T.y0, (hc 2 (by decide)).trans T.y2, (hc 21 (by decide)).trans T.y21,
    (hc 24 (by decide)).trans T.y24, (hc 8 (by decide)).trans T.y8, (hc 23 (by decide)).trans T.y23,
    C.staMp T.P hF hK ht,
    hF.load T.h840 fun i hi h => by
      unfold mpFoot InR at h; unfold esp at *; generalize eStatic = e at *; bv_omega,
    (hc 25 (by decide)).trans T.y25⟩

theorem TPre.stk {x : Nat → BitVec 64} {s : Sink} {μ : Mem} {left : BitVec 32} {width : BitVec 64}
    {acc0 : List Byte} {E : Nat} (C : ECtx x s μ left width acc0 E) {os0 : OS} {zero : BitVec 32}
    {pv : BitVec 64} {p neg : Nat} {y : Nat → BitVec 64} {ν : Mem} {os : OS}
    (T : TPre x s μ os0 zero pv acc0 p neg y ν os) {a : Addr} {m : Nat}
    (v : BitVec (8 * m)) (h1 : (esp x).toNat + 8 ≤ a.toNat) (h2 : a.toNat + m ≤ (esp x).toNat + 840) :
    TPre x s μ os0 zero pv acc0 p neg y (ν.store a m v) os := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  refine { T with P := C.stk T.P v h1 (by omega), h840 := ?_ }
  rw [load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega)]; exact T.h840

set_option maxHeartbeats 8000000 in
/-- The inner digit loop at `b6cc`: nine decimal digits of a `divsmall` remainder into `tmp[9r..9r+9)`. -/
theorem e_d9 (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (p neg : Nat) (os : OS) (r : Nat) (hr : r ≤ 85) :
    ∀ m j y ν, j + m = 8 → TPre x s μ os0 zero pv acc0 p neg y ν os → y 26 = 10#64 →
      y 27 = esp x + BitVec.ofNat 64 (49 + 9 * r) → y 15 = esp x + BitVec.ofNat 64 (40 + 9 * r + j) →
      (∃ kk : BitVec 32, ν.load (eStatic + 512#64) 4 = some kk ∧ kk.toNat ≤ 128) →
      (∀ y' ν', Clobbers y y' [10, 14, 15] → TPre x s μ os0 zero pv acc0 p neg y' ν' os →
        (∃ kk : BitVec 32, ν'.load (eStatic + 512#64) 4 = some kk ∧ kk.toNat ≤ 128) →
        Wp n ⟨&fmt_e+0x104#64, y', f, ν', os⟩) →
      Wp n ⟨&fmt_e+0xf0#64, y, f, ν, os⟩ := by
  intro m
  induction m with
  | zero =>
    intro j y ν hj T hy26 hy27 hy15 hn Q
    have hsp' := C.sp; unfold SpOk at hsp'
    rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
    have hD' := C.D.keep T.P.K
    have hD'' := hD'; unfold dataLo dataLen at hD''
    have htb : (BitVec.ofNat 64 (9 * r + j)).toNat = 9 * r + j := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hjb : 9 * r + j ≤ 773 := by omega
    have hE : &__libc_stack ≤ (esp x).toNat ∧ (esp x).toNat + 944 ≤ &__libc_stack_top := by
      clear hy15 hy27; unfold esp; bv_omega
    have ha : y 15 + 1#64 + 18446744073709551615#64 = esp x + 40#64 + BitVec.ofNat 64 (9 * r + j) := by
      rw [hy15, show 40 + 9 * r + j = 40 + (9 * r + j) by omega, BitVec.ofNat_add]; clear Q
      generalize BitVec.ofNat 64 (9 * r + j) = t; bv_omega
    have he : (eStatic + 512#64).toNat = &x+0x200 := by decide
    have hA : (esp x + 40#64 + BitVec.ofNat 64 (9 * r + j)).toNat = (esp x).toNat + 40 + (9 * r + j) := by
      rw [BitVec.toNat_add, BitVec.toNat_add, htb]; simp only [BitVec.toNat_ofNat]; omega
    have hn1 : ∀ v : BitVec 8, ∃ kk : BitVec 32, (ν.store (esp x + 40#64 + BitVec.ofNat 64 (9 * r + j)) 1
        v).load (eStatic + 512#64) 4 = some kk ∧ kk.toNat ≤ 128 := by
      intro v; rw [load_store_disjoint _ (by rw [he]; omega) (by rw [hA]; omega) (by rw [he, hA]; omega)]; exact hn
    wp_step; wp_step; wp_step
    all_goals try rw [ha]
    rotate_left
    · have h1 : (1073819648#64).toNat = 1073819648 := rfl
      exact RW.access hD'' (by rw [hA, h1]; omega) (by rw [hA, h1]; omega) (by decide) (by simp)
    refine wp_mem (Q := fun ν' => TPre x s μ os0 zero pv acc0 p neg y ν' os ∧
        ∃ kk : BitVec 32, ν'.load (eStatic + 512#64) 4 = some kk ∧ kk.toNat ≤ 128)
      ⟨T.stk C _ (by rw [hA]; omega) (by rw [hA]; omega), hn1 _⟩ ?_
    intro ν1 ⟨T1, hn1⟩
    wp_step; wp_step
    pc_cases
    · exfalso; (try reg_simp at hpc); rw [hy27, hy15] at hpc; apply hpc; clear Q hn1 ha
      obtain rfl : j = 8 := by omega
      rw [show 49 + 9 * r = (40 + 9 * r + 8) + 1 by omega, BitVec.add_assoc, ← BitVec.ofNat_add]
    · exact Q _ ν1 (by clob (fun _ _ => rfl))
        ⟨by clob T1.hy,
         by reg_eq T1.y0,
         by reg_eq T1.y2,
         by reg_eq T1.y21,
         by reg_eq T1.y24,
         by reg_eq T1.y8,
         by reg_eq T1.y23, T1.P, T1.h840, by reg_eq T1.y25⟩ hn1
  | succ m ih =>
    intro j y ν hj T hy26 hy27 hy15 hn Q
    have hsp' := C.sp; unfold SpOk at hsp'
    rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
    have hD' := C.D.keep T.P.K
    have hD'' := hD'; unfold dataLo dataLen at hD''
    have htb : (BitVec.ofNat 64 (9 * r + j)).toNat = 9 * r + j := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hjb : 9 * r + j ≤ 773 := by omega
    have hE : &__libc_stack ≤ (esp x).toNat ∧ (esp x).toNat + 944 ≤ &__libc_stack_top := by
      clear hy15 hy27; unfold esp; bv_omega
    have ha : y 15 + 1#64 + 18446744073709551615#64 = esp x + 40#64 + BitVec.ofNat 64 (9 * r + j) := by
      rw [hy15, show 40 + 9 * r + j = 40 + (9 * r + j) by omega, BitVec.ofNat_add]; clear ih Q
      generalize BitVec.ofNat 64 (9 * r + j) = t; bv_omega
    have he : (eStatic + 512#64).toNat = &x+0x200 := by decide
    have hA : (esp x + 40#64 + BitVec.ofNat 64 (9 * r + j)).toNat = (esp x).toNat + 40 + (9 * r + j) := by
      rw [BitVec.toNat_add, BitVec.toNat_add, htb]; simp only [BitVec.toNat_ofNat]; omega
    have hn1 : ∀ v : BitVec 8, ∃ kk : BitVec 32, (ν.store (esp x + 40#64 + BitVec.ofNat 64 (9 * r + j)) 1
        v).load (eStatic + 512#64) 4 = some kk ∧ kk.toNat ≤ 128 := by
      intro v; rw [load_store_disjoint _ (by rw [he]; omega) (by rw [hA]; omega) (by rw [he, hA]; omega)]; exact hn
    wp_step; wp_step; wp_step
    all_goals try rw [ha]
    rotate_left
    · have h1 : (1073819648#64).toNat = 1073819648 := rfl
      exact RW.access hD'' (by rw [hA, h1]; omega) (by rw [hA, h1]; omega) (by decide) (by simp)
    refine wp_mem (Q := fun ν' => TPre x s μ os0 zero pv acc0 p neg y ν' os ∧
        ∃ kk : BitVec 32, ν'.load (eStatic + 512#64) 4 = some kk ∧ kk.toNat ≤ 128)
      ⟨T.stk C _ (by rw [hA]; omega) (by rw [hA]; omega), hn1 _⟩ ?_
    intro ν1 ⟨T1, hn1⟩
    wp_step; wp_step
    pc_cases
    · exact ih (j + 1) _ ν1 (by omega) (by tpre T1, T1.P, T1.h840) (by reg_eq hy26) (by reg_eq hy27)
        (by reg_simp; rw [hy15, show 40 + 9 * r + (j + 1) = (40 + 9 * r + j) + 1 by omega, BitVec.add_assoc, ← BitVec.ofNat_add]) hn1
        (fun y' ν' hc T' hn' => Q y' ν' ((by clob (fun _ _ => rfl) : Clobbers y _ [10, 14, 15]).trans hc) T' hn')
    · exfalso; (try reg_simp at hpc); rw [hy27, hy15] at hpc; apply hpc; clear ih Q hn1 ha
      intro h; rw [BitVec.add_assoc] at h
      have h2 := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp h)
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h2; omega

theorem TPre.bnOk {x : Nat → BitVec 64} {s : Sink} {μ : Mem} {left : BitVec 32} {width : BitVec 64}
    {acc0 : List Byte} {E : Nat} (C : ECtx x s μ left width acc0 E) {os0 : OS} {zero : BitVec 32}
    {pv : BitVec 64} {p neg : Nat} {y : Nat → BitVec 64} {ν : Mem} {os : OS}
    (T : TPre x s μ os0 zero pv acc0 p neg y ν os)
    (hn : ∃ kk : BitVec 32, ν.load (eStatic + 512#64) 4 = some kk ∧ kk.toNat ≤ 128) : BnOk ν eStatic :=
  ⟨RW.sub (C.D.keep T.P.K) (by decide) (by decide), by decide, hn⟩

set_option maxHeartbeats 8000000 in
/-- One round of the outer digit loop at `b6b8`: a `divsmall` by `10^9` and nine digits. -/
theorem e_round (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (p neg : Nat) (os : OS)
    (Q : ∀ c y ν, c ≤ 774 → TPre x s μ os0 zero pv acc0 p neg y ν os → y 9 = eStatic →
      y 19 = BitVec.ofNat 64 c → Wp n ⟨&fmt_e+0x118#64, y, f, ν, os⟩) (r : Nat) (hr : r ≤ 85)
    (IH : r < 85 → ∀ y ν, TPre x s μ os0 zero pv acc0 p neg y ν os → y 9 = eStatic →
      y 18 = &joining+0x1cd0#64 → y 19 = BitVec.ofNat 64 (9 * (r + 1)) → y 20 = 0x3b9aca00#64 → y 22 = 774#64 →
      y 26 = 10#64 → y 27 = esp x + BitVec.ofNat 64 (49 + 9 * (r + 1)) →
      (∃ kk : BitVec 32, ν.load (eStatic + 512#64) 4 = some kk ∧ kk.toNat ≤ 128) →
      Wp n ⟨&fmt_e+0xdc#64, y, f, ν, os⟩) :
    ∀ y ν, TPre x s μ os0 zero pv acc0 p neg y ν os → y 9 = eStatic →
      y 18 = &joining+0x1cd0#64 → y 19 = BitVec.ofNat 64 (9 * r) → y 20 = 0x3b9aca00#64 → y 22 = 774#64 →
      y 26 = 10#64 → y 27 = esp x + BitVec.ofNat 64 (49 + 9 * r) →
      (∃ kk : BitVec 32, ν.load (eStatic + 512#64) 4 = some kk ∧ kk.toNat ≤ 128) →
      Wp n ⟨&fmt_e+0xdc#64, y, f, ν, os⟩ := by
  intro y ν T hy9 hy18 hy19 hy20 hy22 hy26 hy27 hn
  wp_step; wp_step; wp_step
  refine bn_divsmall_spec n _ f ν os (by reg_eq T.y0) T.P.text
    (by reg_simp; exact T.bnOk C hn) ?_
  intro y1 ν1 hc hF hK hB ht
  reg_simp at hF hB ⊢
  rw [show (1073939056#64 : BitVec 64) = eStatic from rfl] at hF hB
  have T1 := TPre.bn C (y := updX (updX (updX y 11 1000000000#64) 10 1073939056#64) 1 1073788612#64)
    (by tpre T, T.P, T.h840) hc hF hK ht
  simp only [BitVec.reduceAnd, BitVec.reduceNot]
  have hk1 : ∀ j, j ∈ [9, 18, 19, 20, 22, 26, 27] → y1 j = y j := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hc _ (by decide)] <;> rfl
  wp_step; wp_step
  refine e_d9 n x f s μ left width acc0 E C os0 zero pv p neg os r (by omega) 8 0 _ ν1 rfl
    (by tpre T1, T1.P, T1.h840) (by reg_simp; rw [hk1 26 (by simp)]; exact hy26)
    (by reg_simp; rw [hk1 27 (by simp)]; exact hy27)
    (by reg_simp; rw [hk1 27 (by simp), hy27, show 49 + 9 * r = (40 + 9 * r + 0) + 9 by omega,
      BitVec.ofNat_add]; generalize BitVec.ofNat 64 (40 + 9 * r + 0) = t; bv_omega) hB.2.2 ?_
  intro y2 ν2 hc2 T2 hn2
  have hk2 : ∀ j, j ∈ [9, 18, 19, 20, 22, 26, 27] → y2 j = y j := by
    intro j hj; rw [← hk1 j hj]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hc2 _ (by decide)] <;> reg_simp
  obtain ⟨kk, hkk, hkn⟩ := hn2
  have hD' := C.D.keep T2.P.K
  have hD'' := hD'; unfold dataLo dataLen at hD''
  wp_step
  rotate_left
  · rw [hk2 9 (by simp), hy9]
    have hacc := RW.access (b := eStatic + 512#64) (m := 4) hD'' (by decide) (by decide) (by decide) (by decide)
    exact ⟨hacc.1, ⟨_, hkk⟩, hacc.2.1⟩
  rw [hk2 9 (by simp), hy9, hkk]; simp only [Option.getD_some]
  have h19 : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y2 19 + 9#64)) = BitVec.ofNat 64 (9 * (r + 1)) := by
    rw [hk2 19 (by simp), hy19, show 9 * (r + 1) = 9 * r + 9 by omega]
    exact sext_add (9 * r) 9 (by omega)
  wp_step; wp_step
  pc_cases
  · exact Q (9 * (r + 1)) _ ν2 (by omega) (by tpre T2, T2.P, T2.h840)
      (by reg_simp; rw [hk2 9 (by simp), hy9]) (by reg_simp; exact h19)
  wp_step; wp_step
  pc_cases
  · have hr85 : r < 85 := by
      refine Nat.lt_of_le_of_ne hr fun h => hpc ?_
      rw [h19, hk2 22 (by simp), hy22, h]
    exact IH hr85 _ ν2 (by tpre T2, T2.P, T2.h840)
      (by reg_simp; rw [hk2 9 (by simp), hy9]) (by reg_simp; rw [hk2 18 (by simp), hy18])
      (by reg_simp; exact h19) (by reg_simp; rw [hk2 20 (by simp), hy20])
      (by reg_simp; rw [hk2 22 (by simp), hy22]) (by reg_simp; rw [hk2 26 (by simp), hy26])
      (by reg_simp; rw [hk2 27 (by simp), hy27, show 49 + 9 * (r + 1) = 49 + 9 * r + 9 by omega,
        BitVec.add_assoc, ← BitVec.ofNat_add]) ⟨kk, hkk, hkn⟩
  · exact Q (9 * (r + 1)) _ ν2 (by omega) (by tpre T2, T2.P, T2.h840)
      (by reg_simp; rw [hk2 9 (by simp), hy9]) (by reg_simp; exact h19)


set_option maxHeartbeats 8000000 in
/-- The outer digit loop at `b6b8`. -/
theorem e_dl (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (p neg : Nat) (os : OS)
    (Q : ∀ c y ν, c ≤ 774 → TPre x s μ os0 zero pv acc0 p neg y ν os → y 9 = eStatic →
      y 19 = BitVec.ofNat 64 c → Wp n ⟨&fmt_e+0x118#64, y, f, ν, os⟩) :
    ∀ m r y ν, r + m = 85 → TPre x s μ os0 zero pv acc0 p neg y ν os → y 9 = eStatic →
      y 18 = &joining+0x1cd0#64 → y 19 = BitVec.ofNat 64 (9 * r) → y 20 = 0x3b9aca00#64 → y 22 = 774#64 →
      y 26 = 10#64 → y 27 = esp x + BitVec.ofNat 64 (49 + 9 * r) →
      (∃ kk : BitVec 32, ν.load (eStatic + 512#64) 4 = some kk ∧ kk.toNat ≤ 128) →
      Wp n ⟨&fmt_e+0xdc#64, y, f, ν, os⟩ := by
  intro m
  induction m with
  | zero =>
    intro r; intro y ν hr
    exact e_round n x f s μ left width acc0 E C os0 zero pv p neg os Q r (by omega) (fun h => absurd h (by omega)) y ν
  | succ m ih =>
    intro r; intro y ν hr
    exact e_round n x f s μ left width acc0 E C os0 zero pv p neg os Q r (by omega)
      (fun _ y ν => ih (r + 1) y ν (by omega)) y ν

set_option maxHeartbeats 8000000 in
/-- The digit generation at `b694`: the outer loop, then `e_trim`. -/
theorem e_b694 (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (p : Nat) (hp : p < 2 ^ 32) (hpv : pv = BitVec.ofNat 64 p)
    (neg : Nat) (hneg : neg ≤ 1)
    (hb : max width.toNat (neg + 1 + (if p = 0 then 0 else p + 1) + 5) ≤ E)
    (y : Nat → BitVec 64) (ν : Mem) (os : OS) (T : TPre x s μ os0 zero pv acc0 p neg y ν os)
    (hy18 : y 18 = &joining+0x1cd0#64)
    (hn : ∃ kk : BitVec 32, ν.load (eStatic + 512#64) 4 = some kk ∧ kk.toNat ≤ 128) :
    Wp n ⟨&fmt_e+0xb8#64, y, f, ν, os⟩ := by
  have Q : ∀ c y ν, c ≤ 774 → TPre x s μ os0 zero pv acc0 p neg y ν os → y 9 = eStatic →
      y 19 = BitVec.ofNat 64 c → Wp n ⟨&fmt_e+0x118#64, y, f, ν, os⟩ := by
    intro c y ν hc T hy9 hy19
    wp_step; wp_step; wp_step
    exact e_trim n x f s μ left width acc0 E C os0 zero pv k p hp hpv neg hneg hb c _ ν os (by omega)
      (by tpre T, T.P, T.h840) (by reg_simp; exact hy9) (by reg_simp; rw [T.y2]) (by reg_simp; exact hy19)
  obtain ⟨kk, hkk, hkn⟩ := hn
  have hD' := C.D.keep T.P.K
  have hD'' := hD'; unfold dataLo dataLen at hD''
  wp_step; wp_step
  all_goals rw [show (1073939568#64 : BitVec 64) = eStatic + 512#64 from rfl]
  rotate_left
  · have hacc := RW.access (b := eStatic + 512#64) (m := 4) hD'' (by decide) (by decide) (by decide) (by decide)
    exact ⟨hacc.1, ⟨_, hkk⟩, hacc.2.1⟩
  rw [hkk]
  simp only [Option.getD_some]
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  pc_cases
  · exact Q 0 _ ν (by omega) (by tpre T, T.P, T.h840) (by reg_simp <;> rfl) (by reg_simp; rw [T.y0]; rfl)
  · exact e_dl n x f s μ left width acc0 E C os0 zero pv p neg os Q 85 0 _ ν rfl (by tpre T, T.P, T.h840)
      (by reg_simp <;> rfl) (by reg_simp; exact hy18) (by reg_simp; rw [T.y0]; rfl) (by reg_simp)
      (by reg_simp; rw [T.y0]; rfl) (by reg_simp; rw [T.y0]; rfl) (by reg_simp; rw [T.y2]) ⟨kk, hkk, hkn⟩

/-- `b9e4`: `__bn_mulpow(x, 5, a2)`, then the digit generation. -/
theorem e_b9e4 (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (p : Nat) (hp : p < 2 ^ 32) (hpv : pv = BitVec.ofNat 64 p)
    (neg : Nat) (hneg : neg ≤ 1)
    (hb : max width.toNat (neg + 1 + (if p = 0 then 0 else p + 1) + 5) ≤ E)
    (y : Nat → BitVec 64) (ν : Mem) (os : OS) (T : TPre x s μ os0 zero pv acc0 p neg y ν os)
    (hy18 : y 18 = &joining+0x1cd0#64) (hB : BnOk ν eStatic) :
    Wp n ⟨&fmt_e+0x408#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  wp_step; wp_step; wp_step
  refine bn_mulpow_spec n _ f ν os (by reg_eq T.y0) (C.D.keep T.P.K) T.P.text ?_ ?_ ?_ ?_
  · reg_simp; rw [T.y2]; unfold SpOk esp at *
    rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  · reg_simp; exact hB
  · reg_simp; rw [T.y2]; left
    rw [show (1073939056#64 : BitVec 64).toNat = &x from rfl]; unfold esp; bv_omega
  · intro y1 ν1 hc hF hK hB1 ht
    reg_simp at hF hB1 ⊢
    rw [T.y2, show (1073939056#64 : BitVec 64) = eStatic from rfl] at hF
    rw [show (1073939056#64 : BitVec 64) = eStatic from rfl] at hB1
    have T1 := TPre.mp C (y := updX (updX (updX y 11 (y 0 + 5#64)) 10 1073939056#64) 1 1073789424#64)
      (by tpre T, T.P, T.h840) hc hF hK ht
    simp only [BitVec.reduceAnd, BitVec.reduceNot]
    wp_step
    exact e_b694 n x f s μ left width acc0 E C os0 zero pv k p hp hpv neg hneg hb y1 ν1 os T1
      (by rw [hc 18 (by decide)]; reg_simp; exact hy18) hB1.2.2

theorem BnOk.store_stk {ν : Mem} (h : BnOk ν eStatic) {a : Addr} {m : Nat} (v : BitVec (8 * m))
    (h1 : eStatic.toNat + 516 ≤ a.toNat) (h2 : a.toNat + m ≤ 2 ^ 64) : BnOk (ν.store a m v) eStatic := by
  obtain ⟨hr, hal, kk, hk, hkn⟩ := h
  have he : eStatic.toNat = &x := rfl
  refine ⟨hr.keep (keepPerm_store _ _ _ _), hal, kk, ?_, hkn⟩
  rw [load_store_disjoint _ (by rw [BitVec.toNat_add, he]; decide) h2
    (.inl (by rw [BitVec.toNat_add, he]; simp only [BitVec.toNat_ofNat]; omega))]
  exact hk

set_option maxHeartbeats 8000000 in
/-- `b680`: scale `x` by `2^e` (`__bn_shl`) or `5^-e` (`__bn_mulpow`), then generate digits. -/
theorem e_b680 (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (p : Nat) (hp : p < 2 ^ 32) (hpv : pv = BitVec.ofNat 64 p)
    (neg : Nat) (hneg : neg ≤ 1)
    (hb : max width.toNat (neg + 1 + (if p = 0 then 0 else p + 1) + 5) ≤ E)
    (y : Nat → BitVec 64) (ν : Mem) (os : OS) (T : TPre x s μ os0 zero pv acc0 p neg y ν os)
    (hy18 : y 18 = &joining+0x1cd0#64) (hB : BnOk ν eStatic) :
    Wp n ⟨&fmt_e+0xa4#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := C.D.keep T.P.K
  have hD'' := hD'; unfold dataLo dataLen at hD''
  wp_step
  pc_cases
  · wp_step; wp_step; wp_step
    · rw [T.y2]
      have T1 := T.stk C (a := esp x + 8#64) (m := 8)
        (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 9))) (by unfold esp; bv_omega) (by unfold esp; bv_omega)
      wp_step; wp_step
      exact e_b9e4 n x f s μ left width acc0 E C os0 zero pv k p hp hpv neg hneg hb _ _ os
        (by tpre T1, T1.P, T1.h840) (by reg_simp; exact hy18)
        (hB.store_stk _ (by rw [show eStatic.toNat = &x from rfl]; unfold esp; bv_omega) (by unfold esp; bv_omega))
    · rw [T.y2]; exact RW.access hD'' (by unfold esp; bv_omega) (by unfold esp; bv_omega)
        ⟨by omega, by omega⟩ (by bvo)
  · wp_step; wp_step; wp_step
    refine bn_shl_spec n _ f ν os (by reg_eq T.y0) T.P.text (by reg_simp; exact hB) ?_
    intro y1 ν1 hc hF hK hB1 ht
    reg_simp at hF hB1 ⊢
    rw [show (1073939056#64 : BitVec 64) = eStatic from rfl] at hF hB1
    have T1 := TPre.bn C (y := updX (updX (updX y 11 (y 9)) 10 1073939056#64) 1 1073788560#64)
      (by tpre T, T.P, T.h840) hc hF hK ht
    simp only [BitVec.reduceAnd, BitVec.reduceNot]
    have hD1 := C.D.keep T1.P.K
    have hD1' := hD1; unfold dataLo dataLen at hD1'
    wp_step
    · rw [T1.y2]
      have T2 := T1.stk C (a := esp x + 8#64) (m := 8) (y1 0) (by unfold esp; bv_omega) (by unfold esp; bv_omega)
      exact e_b694 n x f s μ left width acc0 E C os0 zero pv k p hp hpv neg hneg hb _ _ os
        T2 (by rw [hc 18 (by decide)]; reg_simp; exact hy18)
        ((hB1.store_stk _ (by rw [show eStatic.toNat = &x from rfl]; unfold esp; bv_omega) (by unfold esp; bv_omega)).2.2)
    · rw [T1.y2]; exact RW.access hD1' (by unfold esp; bv_omega) (by unfold esp; bv_omega)
        ⟨by omega, by omega⟩ (by bvo)

set_option maxHeartbeats 8000000 in
/-- `b65c`: a normal number; `x = 2^52 + mantissa`, then scale and generate digits. -/
theorem e_b65c (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (p : Nat) (hp : p < 2 ^ 32) (hpv : pv = BitVec.ofNat 64 p)
    (neg : Nat) (hneg : neg ≤ 1)
    (hb : max width.toNat (neg + 1 + (if p = 0 then 0 else p + 1) + 5) ≤ E)
    (y : Nat → BitVec 64) (ν : Mem) (os : OS) (r : BitVec 64)
    (hy : Clobbers x y eClob) (hy0 : y 0 = 0) (hy2 : y 2 = esp x) (hy21 : y 21 = x 11)
    (hy24 : y 24 = s.o) (hy8 : y 8 = BitVec.ofNat 64 p) (hy23 : y 23 = BitVec.ofNat 64 neg) (hy25 : y 25 = x 12)
    (P : ESt x r s μ os0 zero pv False acc0 ν os) :
    Wp n ⟨&fmt_e+0x80#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := C.D.keep P.K
  have hD'' := hD'; unfold dataLo dataLen at hD''
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  rotate_left
  · rw [hy2]; exact RW.access hD'' (by unfold esp; bv_omega) (by unfold esp; bv_omega) ⟨by omega, by omega⟩ (by bvo)
  rw [hy2]
  have h26 : y 26 = x 26 := hy 26 (by decide)
  have h27 : y 27 = x 27 := hy 27 (by decide)
  have P1 := C.st848 P (y 26)
  rw [h26] at P1 ⊢
  have hD1 := C.D.keep P1.K
  have hD1' := hD1; unfold dataLo dataLen at hD1'
  wp_step
  rotate_left
  · rw [hy2]; exact RW.access hD1' (by unfold esp; bv_omega) (by unfold esp; bv_omega) ⟨by omega, by omega⟩ (by bvo)
  rw [hy2]
  have P2 := C.stk P1 (a := esp x + 840#64) (m := 8) (y 27) (by unfold esp; bv_omega) (by unfold esp; bv_omega)
  have hA := hD1.sub (b := esp x + 840#64) (m := 8) (by unfold dataLo esp; bv_omega)
    (by unfold dataLo dataLen esp; bv_omega)
  have hm : (ν.store (esp x + 848#64) 8 (x 26)).mapped (esp x + 840#64) 8 :=
    ⟨hA.2.1.1, fun i hi => let ⟨c, hc, _⟩ := hA.2.1.2 i hi; ⟨c, hc, rfl⟩⟩
  have T : TPre x s μ os0 zero pv acc0 p neg
      (updX (updX (updX (updX (updX (updX y 15 1#64) 15 (1#64 <<< 52#6)) 18 1073938432#64) 9
        (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 20 + 18446744073709550541#64))))
        11 (y 11 ||| 1#64 <<< 52#6)) 10 1073939056#64)
      ((ν.store (esp x + 848#64) 8 (x 26)).store (esp x + 840#64) 8 (y 27)) os :=
    ⟨by clob (hy.mono fun j hj => List.mem_append_left _ hj), by reg_eq hy0, by reg_eq hy2, by reg_eq hy21, by reg_eq hy24, by reg_eq hy8, by reg_eq hy23,
      P2, by rw [load_store_same _ hm, h27], by reg_eq hy25⟩
  wp_step
  refine bn_set_spec n _ f _ os (by reg_eq hy0) T.P.text (C.D.keep T.P.K) ?_ ?_
  · reg_simp
    exact ⟨RW.sub (C.D.keep T.P.K) (by decide) (by decide), by decide⟩
  intro y1 ν1 hc hF hK hB1 ht
  reg_simp at hF hB1 ⊢
  rw [show (1073939056#64 : BitVec 64) = eStatic from rfl] at hF hB1
  have T1 := TPre.bn C (y := updX _ 1 1073788544#64) (by tpre T, T.P, T.h840) hc hF hK ht
  simp only [BitVec.reduceAnd, BitVec.reduceNot]
  exact e_b680 n x f s μ left width acc0 E C os0 zero pv k p hp hpv neg hneg hb y1 ν1 os T1
    (by rw [hc 18 (by decide)]; reg_simp) hB1

set_option maxHeartbeats 8000000 in
/-- `b9c4`: a subnormal number; `x = mantissa`, then `x *= 5^1074` and generate digits. -/
theorem e_b9c4 (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (p : Nat) (hp : p < 2 ^ 32) (hpv : pv = BitVec.ofNat 64 p)
    (neg : Nat) (hneg : neg ≤ 1)
    (hb : max width.toNat (neg + 1 + (if p = 0 then 0 else p + 1) + 5) ≤ E)
    (y : Nat → BitVec 64) (ν : Mem) (os : OS) (r : BitVec 64)
    (hy : Clobbers x y eClob) (hy0 : y 0 = 0) (hy2 : y 2 = esp x) (hy21 : y 21 = x 11)
    (hy24 : y 24 = s.o) (hy8 : y 8 = BitVec.ofNat 64 p) (hy23 : y 23 = BitVec.ofNat 64 neg) (hy25 : y 25 = x 12)
    (P : ESt x r s μ os0 zero pv False acc0 ν os) :
    Wp n ⟨&fmt_e+0x3e8#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := C.D.keep P.K
  have hD'' := hD'; unfold dataLo dataLen at hD''
  wp_step; wp_step; wp_step
  rotate_left
  · rw [hy2]; exact RW.access hD'' (by unfold esp; bv_omega) (by unfold esp; bv_omega) ⟨by omega, by omega⟩ (by bvo)
  rw [hy2]
  have h26 : y 26 = x 26 := hy 26 (by decide)
  have h27 : y 27 = x 27 := hy 27 (by decide)
  have P1 := C.st848 P (y 26)
  rw [h26] at P1 ⊢
  have hD1 := C.D.keep P1.K
  have hD1' := hD1; unfold dataLo dataLen at hD1'
  wp_step
  rotate_left
  · rw [hy2]; exact RW.access hD1' (by unfold esp; bv_omega) (by unfold esp; bv_omega) ⟨by omega, by omega⟩ (by bvo)
  rw [hy2]
  have P2 := C.stk P1 (a := esp x + 840#64) (m := 8) (y 27) (by unfold esp; bv_omega) (by unfold esp; bv_omega)
  have hA := hD1.sub (b := esp x + 840#64) (m := 8) (by unfold dataLo esp; bv_omega)
    (by unfold dataLo dataLen esp; bv_omega)
  have hm : (ν.store (esp x + 848#64) 8 (x 26)).mapped (esp x + 840#64) 8 :=
    ⟨hA.2.1.1, fun i hi => let ⟨c, hc, _⟩ := hA.2.1.2 i hi; ⟨c, hc, rfl⟩⟩
  have T : TPre x s μ os0 zero pv acc0 p neg (updX (updX y 18 1073938432#64) 10 1073939056#64)
      ((ν.store (esp x + 848#64) 8 (x 26)).store (esp x + 840#64) 8 (y 27)) os :=
    ⟨by clob (hy.mono fun j hj => List.mem_append_left _ hj), by reg_eq hy0, by reg_eq hy2, by reg_eq hy21,
      by reg_eq hy24, by reg_eq hy8, by reg_eq hy23, P2, by rw [load_store_same _ hm, h27],
      by reg_eq hy25⟩
  wp_step
  refine bn_set_spec n _ f _ os (by reg_eq hy0) T.P.text (C.D.keep T.P.K) ?_ ?_
  · reg_simp
    exact ⟨RW.sub (C.D.keep T.P.K) (by decide) (by decide), by decide⟩
  intro y1 ν1 hc hF hK hB1 ht
  reg_simp at hF hB1 ⊢
  rw [show (1073939056#64 : BitVec 64) = eStatic from rfl] at hF hB1
  have T1 := TPre.bn C (y := updX _ 1 1073789400#64) (by tpre T, T.P, T.h840) hc hF hK ht
  simp only [BitVec.reduceAnd, BitVec.reduceNot]
  have hD2 := C.D.keep T1.P.K
  have hD2' := hD2; unfold dataLo dataLen at hD2'
  wp_step; wp_step
  · rw [T1.y2]
    have T2 := T1.stk C (a := esp x + 8#64) (m := 8) (y1 0 + 18446744073709550542#64) (by unfold esp; bv_omega) (by unfold esp; bv_omega)
    wp_step
    exact e_b9e4 n x f s μ left width acc0 E C os0 zero pv k p hp hpv neg hneg hb _ _ os
      (by tpre T2, T2.P, T2.h840) (by reg_simp; rw [hc 18 (by decide)]; reg_simp)
      (hB1.store_stk _ (by rw [show eStatic.toNat = &x from rfl]; unfold esp; bv_omega)
        (by unfold esp; bv_omega))
  · rw [T1.y2]; exact RW.access hD2' (by unfold esp; bv_omega) (by unfold esp; bv_omega)
      ⟨by omega, by omega⟩ (by bvo)

set_option maxHeartbeats 8000000 in
/-- `b890`: a zero exponent field: subnormal (`b9c4`) or the literal zero `0e+00`. -/
theorem e_b890 (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (pv : BitVec 64) (k : EEnd n x f s μ os0 zero pv acc0 E)
    (p : Nat) (hp : p < 2 ^ 32) (hpv : pv = BitVec.ofNat 64 p)
    (neg : Nat) (hneg : neg ≤ 1)
    (hb : max width.toNat (neg + 1 + (if p = 0 then 0 else p + 1) + 5) ≤ E)
    (y : Nat → BitVec 64) (ν : Mem) (os : OS) (r : BitVec 64)
    (hy : Clobbers x y eClob) (hy0 : y 0 = 0) (hy2 : y 2 = esp x) (hy21 : y 21 = x 11)
    (hy24 : y 24 = s.o) (hy8 : y 8 = BitVec.ofNat 64 p) (hy23 : y 23 = BitVec.ofNat 64 neg) (hy25 : y 25 = x 12)
    (hy20 : y 20 = 0#64) (P : ESt x r s μ os0 zero pv False acc0 ν os) :
    Wp n ⟨&fmt_e+0x2b4#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := C.D.keep P.K
  have hD'' := hD'; unfold dataLo dataLen at hD''
  wp_step
  pc_cases
  · exact e_b9c4 n x f s μ left width acc0 E C os0 zero pv k p hp hpv neg hneg hb y ν os r hy hy0 hy2 hy21
      hy24 hy8 hy23 hy25 P
  have tail : ∀ y' ν', Clobbers x y' eClob → y' 0 = 0 → y' 2 = esp x → y' 21 = x 11 → y' 24 = s.o →
      y' 8 = BitVec.ofNat 64 p → y' 23 = BitVec.ofNat 64 neg → y' 20 = 0#64 →
      ESt x r s μ os0 zero pv (EWant x f) acc0 ν' os → Wp n ⟨&fmt_e+0x2d0#64, y', f, ν', os⟩ := by
    intro y' ν' hy' hy0' hy2' hy21' hy24' hy8' hy23' hy20' P'
    wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
    exact e_b7b4 n x f s μ left width acc0 E C os0 zero pv k p 0 hp hpv (by omega) neg hneg 4 (.inl rfl) _ ν' os
      (by clob hy') (by reg_eq hy0') (by reg_eq hy2') (by reg_eq hy21') (by reg_eq hy24') (by reg_eq hy8')
      (by reg_eq hy20') (by reg_eq hy23') (by reg_simp) (by reg_simp) (by reg_simp) P' (by omega)
  wp_step; wp_step
  rotate_left
  · rw [hy2]; exact RW.access hD'' (by unfold esp; bv_omega) (by unfold esp; bv_omega) ⟨by omega, by omega⟩ (by bvo)
  rw [hy2]
  have P1 := C.stk P (a := esp x + 31#64) (m := 1) 48#8 (by unfold esp; bv_omega) (by unfold esp; bv_omega)
  have hD1 := C.D.keep P1.K
  have hD1' := hD1; unfold dataLo dataLen at hD1'
  wp_step; wp_step
  pc_cases
  all_goals wp_step; wp_step
  · rw [hy2]; wp_step
    exact tail _ _ (by clob hy) (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24)
      (by reg_eq hy8) (by reg_eq hy23) (by reg_eq hy20)
      (C.tail32 P1 _ fun hE => by
        first | rfl | (exfalso; have h12 := hE.1; rw [← hy25] at h12; simp_all))
  · rw [hy2]; exact RW.access hD1' (by unfold esp; bv_omega) (by unfold esp; bv_omega) ⟨by omega, by omega⟩ (by bvo)
  · rw [hy2]
    exact tail _ _ (by clob hy) (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24)
      (by reg_eq hy8) (by reg_eq hy23) (by reg_eq hy20)
      (C.tail32 P1 _ fun hE => by
        first | rfl | (exfalso; have h12 := hE.1; rw [← hy25] at h12; simp_all))
  · rw [hy2]; exact RW.access hD1' (by unfold esp; bv_omega) (by unfold esp; bv_omega) ⟨by omega, by omega⟩ (by bvo)

theorem prec_nonneg (prec : BitVec 32) (h : ¬ (BitVec.signExtend 64 prec).slt 0#64 = true) :
    BitVec.signExtend 64 prec = BitVec.ofNat 64 prec.toNat ∧ prec.toNat < 2 ^ 31 ∧
      prec.toInt.toNat = prec.toNat := by
  have hm : prec.msb = false := by revert h; bv_decide
  have hl : prec.toNat < 2 ^ 31 := by
    rw [BitVec.msb_eq_decide] at hm; simp at hm; omega
  refine ⟨?_, hl, ?_⟩
  · rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
    apply BitVec.eq_of_toNat_eq; simp
  · rw [BitVec.toInt_eq_toNat_cond]; rw [if_pos (by omega)]; simp

set_option maxHeartbeats 8000000 in
/-- `b654`: dispatch on the precision (`< 0`: use `6`) and the exponent field (`0`: `b890`). -/
theorem e_b654 (n : Nat) (x f : Nat → BitVec 64) (s : Sink) (μ : Mem) (left : BitVec 32)
    (width : BitVec 64) (acc0 : List Byte) (E : Nat) (C : ECtx x s μ left width acc0 E) (os0 : OS)
    (zero : BitVec 32) (k : ∀ pv, EEnd n x f s μ os0 zero pv acc0 E) (prec : BitVec 32)
    (neg : Nat) (hneg : neg ≤ 1) (hE : max width.toNat (14 + prec.toInt.toNat) ≤ E)
    (y : Nat → BitVec 64) (ν : Mem) (os : OS) (r : BitVec 64)
    (hy : Clobbers x y eClob) (hy0 : y 0 = 0) (hy2 : y 2 = esp x) (hy21 : y 21 = x 11)
    (hy24 : y 24 = s.o) (hy8 : y 8 = BitVec.signExtend 64 prec) (hy23 : y 23 = BitVec.ofNat 64 neg) (hy25 : y 25 = x 12)
    (P : ESt x r s μ os0 zero (BitVec.signExtend 64 prec) False acc0 ν os) :
    Wp n ⟨&fmt_e+0x78#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := C.D.keep P.K
  have hD'' := hD'; unfold dataLo dataLen at hD''
  wp_step
  pc_cases
  · have P1 : ∀ w, ESt x r s μ os0 zero w False acc0 (ν.store (y 2) 8 w) os := fun w => by
      rw [hy2]; exact C.st0 P w
    wp_step; wp_step
    rotate_left
    · rw [hy2]; exact RW.access hD'' (by unfold esp; bv_omega) (by unfold esp; bv_omega) ⟨by omega, by omega⟩ (by bvo)
    have hb : max width.toNat (neg + 1 + (if 6 = 0 then 0 else 6 + 1) + 5) ≤ E := by
      rw [if_neg (by omega)]; omega
    wp_step; wp_step
    pc_cases
    · exact e_b890 n x f s μ left width acc0 E C os0 zero _ (k _) 6 (by omega) rfl neg hneg hb
        _ _ os r (by clob hy) (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24)
        (by reg_simp) (by reg_eq hy23) (by reg_eq hy25) (by reg_eq hpc) (P1 _)
    · wp_step
      exact e_b65c n x f s μ left width acc0 E C os0 zero _ (k _) 6 (by omega) rfl neg hneg hb
        _ _ os r (by clob hy) (by reg_eq hy0) (by reg_eq hy2) (by reg_eq hy21) (by reg_eq hy24)
        (by reg_simp) (by reg_eq hy23) (by reg_eq hy25) (P1 _)
  · rw [hy8] at hpc
    obtain ⟨hpe, hpl, hpi⟩ := prec_nonneg prec hpc
    rw [hpe] at hy8 P
    have hb : max width.toNat (neg + 1 + (if prec.toNat = 0 then 0 else prec.toNat + 1) + 5) ≤ E := by
      split <;> omega
    wp_step
    pc_cases
    · exact e_b890 n x f s μ left width acc0 E C os0 zero _ (k _) prec.toNat (by omega) rfl neg hneg hb
        y ν os r hy hy0 hy2 hy21 hy24 hy8 hy23 hy25 hpc P
    · exact e_b65c n x f s μ left width acc0 E C os0 zero _ (k _) prec.toNat (by omega) rfl neg hneg hb
        y ν os r hy hy0 hy2 hy21 hy24 hy8 hy23 hy25 P

/-- Writes above the text segment or to (initially) writable memory keep the text segment. -/
theorem Frame.text_w {μ μ' : Mem} {S : Addr → Prop} {b : Addr} {m : Nat} (ht : textSegment.loaded μ)
    (hF : Frame μ μ' fun a => S a ∨ InR b m a) (hS : ∀ a, S a → &__rx_end ≤ a.toNat)
    (hw : μ.writable b m) : textSegment.loaded μ' :=
  Segment.loaded_frame ht hF fun i hi hI => by
    have hv : textSegment.vaddr = &__ehdr_start#64 := rfl
    have hm : textSegment.memsz = 0x128f4 := rfl
    have hp : textSegment.perm.w = false := rfl
    rw [hm] at hi
    rcases hI with hI | hI
    · have := hS _ hI; rw [hv] at this; bv_omega
    · rw [hv] at hI
      obtain ⟨c, hc, hcw⟩ := hw.2 (&__ehdr_start#64 + BitVec.ofNat 64 i - b).toNat (by unfold InR at hI; bv_omega)
      rw [show b + BitVec.ofNat 64 (&__ehdr_start#64 + BitVec.ofNat 64 i - b).toNat =
        textSegment.vaddr + BitVec.ofNat 64 i by rw [hv]; unfold InR at hI; bv_omega, ht i (by rw [hm]; exact hi)] at hc
      cases hc; rw [hp] at hcw; exact absurd hcw (by decide)

theorem rodata_bytes {μ : Mem} (hs : textSegment.loaded μ) (a : Addr) (m : Nat)
    (h1 : &_etext ≤ a.toNat) (h2 : a.toNat + m ≤ &_etext + 18560) :
    ∃ bs : List Byte, bs.length = m ∧ Bytes μ a bs := by
  refine ⟨List.ofFn (n := m) fun i => (μ.load (a + BitVec.ofNat 64 i.1) 1).getD 0, by simp, ?_, ?_, ?_⟩
  · simp only [List.length_ofFn]; unfold DataRange; omega
  · simp only [List.length_ofFn]
    refine ⟨by omega, fun i hi => ?_⟩
    obtain ⟨b, hb⟩ := rodata_cell hs (a := a + BitVec.ofNat 64 i) (by bv_omega) (by bv_omega)
    exact ⟨_, hb, rfl⟩
  · intro i hi
    simp only [List.length_ofFn] at hi
    obtain ⟨b, hb⟩ := rodata_cell hs (a := a + BitVec.ofNat 64 i) (by bv_omega) (by bv_omega)
    obtain ⟨v, hv⟩ := load_one_some hb
    rw [hv]; simp [List.getD_eq_getElem?_getD, hi, hv]

theorem rodata_disj {μ : Mem} (hs : textSegment.loaded μ) {a b : Addr} {n m : Nat}
    (h1 : &_etext ≤ a.toNat) (h2 : a.toNat + n ≤ &_etext + 18560) (hw : μ.writable b m) :
    Disj a n b m := by
  unfold Disj
  by_cases hm : m = 0
  · exact .inr (.inl hm)
  by_cases hn : n = 0
  · exact .inl hn
  refine .inr (.inr ?_)
  by_cases hb : a.toNat ≤ b.toNat
  · by_cases hb2 : b.toNat < a.toNat + n
    · exfalso
      obtain ⟨c, hc⟩ := rodata_cell hs (a := b) (by omega) (by omega)
      obtain ⟨c', hc', hp⟩ := hw.2 0 (by omega)
      rw [show b + BitVec.ofNat 64 0 = b by bv_omega, hc] at hc'
      cases hc'; simp at hp
    · omega
  · have := rodata_not_w hs (a := a) (by omega) (by omega) hw
    unfold InR at this; have := hw.1; bv_omega

set_option maxHeartbeats 4000000 in
/-- The NaN/inf tail of `fmt_e`: restore and tail-call `field` with a 3-byte body. -/
theorem e_b988 (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (s : Sink) (acc : List Byte)
    (left : BitVec 32) (width : BitVec 64) (prec : BitVec 32) (zero : BitVec 32)
    (C : ECtx x s μ left width acc (eMax width prec)) (k : EK n x f μ os s acc width prec)
    (y : Nat → BitVec 64) (ν : Mem) (neg : Nat) (hneg : neg ≤ 1) (a5 : Addr)
    (hy : Clobbers x y (callerSaved ++ [1, 2, 20, 21, 23, 24, 25])) (hy0 : y 0 = 0) (hy2 : y 2 = esp x)
    (hy21 : y 21 = x 11) (hy24 : y 24 = s.o) (hy23 : y 23 = BitVec.ofNat 64 neg) (hy15 : y 15 = a5)
    (ha : &"nan" ≤ a5.toNat ∧ a5.toNat ≤ &"NAN")
    (hF : Frame μ ν (eFoot (x 2) (x 11) s)) (hK : KeepPerm μ ν) (ht : textSegment.loaded ν)
    (hso : SinkOk ν os s acc) (hz : ν.load (x 11 + 4#64) 4 = some zero)
    (l1 : ν.load (esp x + 936#64) 8 = some (x 1)) (l20 : ν.load (esp x + 896#64) 8 = some (x 20))
    (l21 : ν.load (esp x + 888#64) 8 = some (x 21)) (l23 : ν.load (esp x + 872#64) 8 = some (x 23))
    (l24 : ν.load (esp x + 864#64) 8 = some (x 24)) (l25 : ν.load (esp x + 856#64) 8 = some (x 25))
    (hnw : ¬ EWant x f) :
    Wp n ⟨&fmt_e+0x3ac#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := C.D.keep hK; unfold dataLo dataLen at hD'
  wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'
  wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'
  rw [hy2]; simp only [l1, l20, l21, l23, l24, l25, Option.getD_some]
  have hsl := C.spRW.1.lt
  have sa1 := C.spA.1; unfold AboveSp at sa1
  have hOl := hso.1.1.1.lt
  have hf : s.fp ≠ 0 → FilePtr s.fp := fun h0 => (hso.1.2.2.1 h0).1
  obtain ⟨bs, hbl, hbB⟩ := rodata_bytes ht a5 3 (by omega) (by omega)
  have he : esp x + 944#64 = x 2 := by unfold esp; bv_omega
  rw [he]
  refine field_spec n _ f ν os s acc left zero width (List.replicate neg 45) 0 bs
    (by reg_eq hy0) (C.D.keep hK) ht ?_ ?_ hso ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · reg_simp; unfold SpOk
    rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  · reg_simp; exact C.ok
  · reg_simp; exact hy24
  · reg_simp; rw [hy21]; exact C.spRW.keep hK
  · reg_simp; rw [hy21]; exact C.spAl
  · reg_simp; rw [hy21]; exact C.spA
  · reg_simp; rw [hy21]; exact hF.load C.left fun i hi => C.spec_nf hso (.inl hi)
  · reg_simp; rw [hy21]; exact hz
  · reg_simp; rw [hy21]; exact hF.load C.width fun i hi => by
      have := C.spec_nf hso (i := 8 + i) (.inr ⟨by omega, by omega⟩)
      rwa [← ofNat_add_ofNat] at this
  · reg_simp; exact minus_bytes ht _ hneg
  · simp only [List.length_replicate]; reg_simp
    have hw := hso.1.1.2.2
    refine ⟨Or.inl (by rw [show (1073799920#64 : Addr).toNat = 1073799920 from rfl]; omega),
      disj_one hneg (rodata_not_w ht (by decide) (by decide) hw), fun h0 => ?_,
      fun h0 => disj_one hneg (rodata_not_w ht (by decide) (by decide) ((hso.1.2.2.2 h0).2.2.1.2.2))⟩
    have := hf h0; unfold FilePtr at this; unfold Disj
    rw [show (1073799920#64 : Addr).toNat = 1073799920 from rfl]; omega
  · simp only [List.length_replicate]; reg_simp; rw [hy23]
  · reg_simp; rfl
  · reg_simp; rw [hy15]; exact hbB
  · reg_simp; rw [hy15, hbl]
    refine ⟨Or.inl (by omega), rodata_disj ht (by omega) (by omega) hso.1.1.2.2, fun h0 => ?_,
      fun h0 => rodata_disj ht (by omega) (by omega) ((hso.1.2.2.2 h0).2.2.1.2.2)⟩
    have := hf h0; unfold FilePtr at this; unfold Disj; omega
  · reg_simp; rw [hbl]
  · simp only [List.length_replicate]; omega
  · refine C.room.mono ?_
    rw [fieldOut_length]; simp only [List.length_replicate]; unfold eMax; omega
  · intro x' μ' os'' hc hF' hK' ht' hso'' hfs hfds
    reg_simp
    refine k x' μ' os'' _ ?_ (hF.trans (hF'.mono fun a h => ?_)) (hK.trans hK') ht' hso'' ?_ hfs hfds
      (fun h => absurd h hnw)
    · intro j hj
      rw [hc j hj]
      by_cases hB : j ∈ [1, 2, 20, 21, 23, 24, 25]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reg_simp
      · have h1 : j ∉ callerSaved ++ [1, 2, 20, 21, 23, 24, 25] := by simp_all
        rw [← hy j h1]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hB
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
        simp [updX, hB, hj]
    · unfold fieldBig at h; reg_simp at h
      rcases h with h | h
      · left; unfold InR at *; bv_omega
      · exact .inr (.inl h)
    · rw [fieldOut_length]; simp only [List.length_replicate]; unfold eMax; omega

set_option maxHeartbeats 16000000 in
/-- `fmt_e(o, spec, v, upper)`: `%e`. -/
theorem fmt_e_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (s : Sink) (acc : List Byte)
    (left zero : BitVec 32) (width : BitVec 64) (prec : BitVec 32)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ) (hsp : SpOk 1072 (x 2))
    (hs : s.Ok (x 2)) (hso : SinkOk μ os s acc) (ho : x 10 = s.o)
    (spRW : RW μ (x 11) 24) (spAl : (x 11).toNat % 8 = 0) (spA : s.Away (x 11) 24 (x 2))
    (spS : Disj (x 11) 24 eStatic 1300) (stA : s.Away eStatic 1300 (x 2))
    (hleft : μ.load (x 11) 4 = some left) (hzero : μ.load (x 11 + 4#64) 4 = some zero)
    (hwidth : μ.load (x 11 + 8#64) 8 = some width) (hprec : μ.load (x 11 + 16#64) 4 = some prec)
    (hroom : s.Room acc (eMax width prec)) (k : EK n x f μ os s acc width prec) :
    Wp n ⟨&fmt_e#64, x, f, μ, os⟩ := by
  have C : ECtx x s μ left width acc (eMax width prec) :=
    ⟨hx0, hD, hsp, hs, ho, spRW, spAl, spA, spS, stA, hleft, hwidth, hroom⟩
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hD; unfold dataLo dataLen at hD'
  have hsl := spRW.1.lt
  have sa1 := spA.1; unfold AboveSp at sa1
  wps hD', spRW; wps hD', spRW; wps hD', spRW; wps hD', spRW; wps hD', spRW; wps hD', spRW
  wps hD', spRW; wps hD', spRW; wps hD', spRW; wps hD', spRW; wps hD', spRW; wps hD', spRW
  wps hD', spRW; wps hD', spRW; wps hD', spRW; wps hD', spRW; wps hD', spRW; wps hD', spRW
  wps hD', spRW; wps hD', spRW; wps hD', spRW; wps hD', spRW; wps hD', spRW
  mem_simp hD', spRW
  simp only [hzero, Option.getD_some]
  pc_cases
  · have hnw : ¬ EWant x f := fun h => by
      exact h.2 hpc
    mem_let ν0
    have hF0 : Frame μ ν0 (fun a => InR (x 2 - 1072#64) 1072 a ∨ InR (x 11 + 4#64) 4 a) := by
      simp only [ν0]
      repeat (first | exact Frame.refl _ _ | refine Frame.trans ?_ (frame_store _ _ _ ?_))
      all_goals (intro a h; simp only [inRange, decide_eq_true_eq] at h; unfold InR
                 first | (left; bv_omega) | (right; bv_omega))
    have hK0 : KeepPerm μ ν0 := by simp only [ν0]; keep_perm
    have hw4 := (RW.access spRW (b := x 11 + 4#64) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩
      (by bvo)).2.2
    have ht0 : textSegment.loaded ν0 := Frame.text_w htext hF0 (fun a h => by unfold InR at h; bv_omega) hw4
    have hOl := hso.1.1.1.lt
    have hf : s.fp ≠ 0 → FilePtr s.fp := fun h0 => (hso.1.2.2.1 h0).1
    have hstk : s.Away (x 2 - 1072#64) 1072 (x 2 - 1072#64) := Sink.away_stack hs hf (by bv_omega) (by bv_omega)
    have hso0 : SinkOk ν0 os s acc := hso.frame' hF0 hK0 fun a ha => by
      rcases ha with ha | ha
      · exact (hstk.keep (by bv_omega) hOl hf ha).imp_right And.left
      · exact (spA.keep (by bv_omega) hOl hf (a := a) (by unfold InR at *; bv_omega)).imp_right And.left
    have hF0' : Frame μ ν0 (eFoot (x 2) (x 11) s) := hF0.mono fun a h => h.elim .inl fun h => .inr (.inr (.inl h))
    have l1 : ν0.load (esp x + 936#64) 8 = some (x 1) := by simp only [ν0]; mem_simp hD', spRW
    have l20 : ν0.load (esp x + 896#64) 8 = some (x 20) := by simp only [ν0]; mem_simp hD', spRW
    have l21 : ν0.load (esp x + 888#64) 8 = some (x 21) := by simp only [ν0]; mem_simp hD', spRW
    have l23 : ν0.load (esp x + 872#64) 8 = some (x 23) := by simp only [ν0]; mem_simp hD', spRW
    have l24 : ν0.load (esp x + 864#64) 8 = some (x 24) := by simp only [ν0]; mem_simp hD', spRW
    have l25 : ν0.load (esp x + 856#64) 8 = some (x 25) := by simp only [ν0]; mem_simp hD', spRW
    have hz0 : ν0.load (x 11 + 4#64) 4 = some (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 zero &&&
        if 0 < (f 10 >>> 52#6 &&& 2047#64) + 18446744073709549569#64 then 1 else 0)) := by
      simp only [ν0]; mem_simp hD', spRW
    have hneg : (f 10 >>> 63#6).toNat ≤ 1 := by simp [Nat.shiftRight_eq_div_pow]; have := (f 10).isLt; omega
    have hn23 : f 10 >>> 63#6 = BitVec.ofNat 64 (f 10 >>> 63#6).toNat := by
      apply BitVec.eq_of_toNat_eq; simp
      rw [Nat.mod_eq_of_lt] <;> simp [Nat.shiftRight_eq_div_pow] <;> have := (f 10).isLt <;> omega
    wp_step
    pc_cases
    · wp_step
      pc_cases
      · wp_step; wp_step; wp_step
        exact e_b988 n x f μ os s acc left width prec _ C k _ ν0 _ hneg &"nan"#64 (by clob (fun _ _ => rfl))
          (by reg_eq hx0) (by reg_simp) (by reg_simp) (by reg_simp; exact ho) (by reg_simp; exact hn23)
          (by reg_simp) (by decide) hF0' hK0 ht0 hso0 hz0 l1 l20 l21 l23 l24 l25 hnw
      · wp_step; wp_step; wp_step
        exact e_b988 n x f μ os s acc left width prec _ C k _ ν0 _ hneg &"NAN"#64 (by clob (fun _ _ => rfl))
          (by reg_eq hx0) (by reg_simp) (by reg_simp) (by reg_simp; exact ho) (by reg_simp; exact hn23)
          (by reg_simp) (by decide) hF0' hK0 ht0 hso0 hz0 l1 l20 l21 l23 l24 l25 hnw
    · wp_step
      pc_cases
      · wp_step; wp_step; wp_step
        exact e_b988 n x f μ os s acc left width prec _ C k _ ν0 _ hneg &"inf"#64 (by clob (fun _ _ => rfl))
          (by reg_eq hx0) (by reg_simp) (by reg_simp) (by reg_simp; exact ho) (by reg_simp; exact hn23)
          (by reg_simp) (by decide) hF0' hK0 ht0 hso0 hz0 l1 l20 l21 l23 l24 l25 hnw
      · wp_step; wp_step
        exact e_b988 n x f μ os s acc left width prec _ C k _ ν0 _ hneg &"INF"#64 (by clob (fun _ _ => rfl))
          (by reg_eq hx0) (by reg_simp) (by reg_simp) (by reg_simp; exact ho) (by reg_simp; exact hn23)
          (by reg_simp) (by decide) hF0' hK0 ht0 hso0 hz0 l1 l20 l21 l23 l24 l25 hnw
  wps hD', spRW; wps hD', spRW; wps hD', spRW; wps hD', spRW; wps hD', spRW; wps hD', spRW; wps hD', spRW
  mem_simp hD', spRW
  simp only [hprec, Option.getD_some]
  mem_let ν1
  have hF1 : Frame μ ν1 (fun a => InR (x 2 - 1072#64) 1072 a ∨ InR (x 11 + 4#64) 4 a) := by
    simp only [ν1]
    repeat (first | exact Frame.refl _ _ | refine Frame.trans ?_ (frame_store _ _ _ ?_))
    all_goals (intro a h; simp only [inRange, decide_eq_true_eq] at h; unfold InR
               first | (left; bv_omega) | (right; bv_omega))
  have hK1 : KeepPerm μ ν1 := by simp only [ν1]; keep_perm
  have hw4 := (RW.access spRW (b := x 11 + 4#64) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩
    (by bvo)).2.2
  have ht1 : textSegment.loaded ν1 := Frame.text_w htext hF1 (fun a h => by unfold InR at h; bv_omega) hw4
  have hOl := hso.1.1.1.lt
  have hf : s.fp ≠ 0 → FilePtr s.fp := fun h0 => (hso.1.2.2.1 h0).1
  have hstk : s.Away (x 2 - 1072#64) 1072 (x 2 - 1072#64) := Sink.away_stack hs hf (by bv_omega) (by bv_omega)
  have hso1 : SinkOk ν1 os s acc := hso.frame' hF1 hK1 fun a ha => by
    rcases ha with ha | ha
    · exact (hstk.keep (by bv_omega) hOl hf ha).imp_right And.left
    · exact (spA.keep (by bv_omega) hOl hf (a := a) (by unfold InR at *; bv_omega)).imp_right And.left
  obtain ⟨r, hr⟩ : ∃ r, ν1.load (esp x + 848#64) 8 = some r := by
    have hA := RW.access hD' (b := esp x + 848#64) (m := 8) (by unfold esp; bv_omega) (by unfold esp; bv_omega)
      ⟨by omega, by omega⟩ (by unfold esp; bvo)
    obtain ⟨v, hv⟩ := load_isSome hA.2.1
    exact ⟨v, by simp only [ν1]; mem_simp hD', spRW; exact hv⟩
  have P : ESt x r s μ os (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 zero &&&
      if 0 < (f 10 >>> 52#6 &&& 2047#64) + 18446744073709549569#64 then 1 else 0))
      (BitVec.signExtend 64 prec) False acc ν1 os := by
    refine ⟨hF1.mono fun a h => h.elim .inl fun h => .inr (.inr (.inl h)), hK1, ht1, hso1, fun p hp => ?_, hr,
      ?_, ?_, rfl, rfl, False.elim⟩
    · simp only [eSaves, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [ν1] <;> mem_simp hD', spRW
    · simp only [ν1]; mem_simp hD', spRW
    · simp only [ν1]; mem_simp hD', spRW
  exact e_b654 n x f s μ left width acc (eMax width prec) C os _ (fun pv => e_epi n x f μ os s acc left width prec _ pv C k)
    prec (f 10 >>> 63#6).toNat (by simp [Nat.shiftRight_eq_div_pow]; have := (f 10).isLt; omega) (by unfold eMax; omega) _ ν1 os r (by clob (fun _ _ => rfl))
    (by reg_eq hx0) (by reg_simp) (by reg_simp) (by reg_simp; exact ho) (by reg_simp)
    (by reg_simp; apply BitVec.eq_of_toNat_eq; simp
        rw [Nat.mod_eq_of_lt] <;> simp [Nat.shiftRight_eq_div_pow] <;> have := (f 10).isLt <;> omega)
    (by reg_simp) P

end JuicySteak.Image
