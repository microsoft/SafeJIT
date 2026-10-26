import JuicySteak.Prog.FmtE
namespace JuicySteak.Image
open JuicySteak.Proc Mem

/-! # `__fmt`: the format-string interpreter

`__fmt(o, fmt, ap)` walks the format string and dispatches to `out`, `fmt_int`, `field`
and `fmt_e`. Its specification is phrased in terms of an abstract parser (`parseDir`) that
mirrors the C code of `fmt.c` on the bytes of the format string, and a predicate `FmtV`
saying which variadic argument slots each directive reads, which strings `%s` reads, and how
many bytes are emitted at most. -/

/-- `fmt`'s flag loop: `-` sets `left`, `0` sets `zero`. -/
def pflags : List Byte → Bool → Bool → Bool × Bool × List Byte
  | [], l, z => (l, z, [])
  | c :: t, l, z => if c = 45 then pflags t true z else if c = 48 then pflags t l true else (l, z, c :: t)

/-- `parse_num`: decimal digits, saturating once the value reaches `INT_MAX / 10 - 10`. -/
def pnum : List Byte → Nat → Nat × List Byte
  | [], v => (v, [])
  | c :: t, v => if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then
      pnum t (if v < 214748354 then v * 10 + (c.toNat - 48) else v) else (v, c :: t)

/-- The length modifier: 1 `hh`, 2 `h`, 3 `l`, 4 `ll`, 5 `z`. -/
def plen : List Byte → Nat × List Byte
  | c :: d :: r =>
    if c = 104 then (if d = 104 then (1, r) else (2, d :: r))
    else if c = 108 then (if d = 108 then (4, r) else (3, d :: r))
    else if c = 122 then (5, d :: r) else (0, c :: d :: r)
  | [c] => if c = 104 then (2, []) else if c = 108 then (3, []) else if c = 122 then (5, []) else (0, [c])
  | [] => (0, [])

/-- The precision: `none` (no `.`), `some none` (`.*`) or `some (some v)`. -/
def pprec : List Byte → Option (Option Nat) × List Byte
  | c :: t => if c = 46 then
      (match t with
       | d :: r => if d = 42 then (some none, r) else (some (some (pnum (d :: r) 0).1), (pnum (d :: r) 0).2)
       | [] => (some (some 0), []))
    else (none, c :: t)
  | [] => (none, [])

/-- A parsed directive (the bytes after `%`). -/
structure Dir where
  left : Bool
  zero : Bool
  /-- `*` width (else `wlit`). -/
  wstar : Bool
  wlit : Nat
  prec : Option (Option Nat)
  len : Nat
  /-- The conversion character, `0` at the end of the string. -/
  conv : Byte
  rest : List Byte

def parseDir (t : List Byte) : Dir :=
  let f := pflags t false false
  let w : Bool × Nat × List Byte := match f.2.2 with
    | c :: r => if c = 42 then (true, 0, r) else (false, pnum (c :: r) 0)
    | [] => (false, 0, [])
  let p := pprec w.2.2
  let l := plen p.2
  match l.2 with
  | c :: r => ⟨f.1, f.2.1, w.1, w.2.1, p.1, l.1, c, r⟩
  | [] => ⟨f.1, f.2.1, w.1, w.2.1, p.1, l.1, 0, []⟩

namespace Dir

/-- Conversions that read an integer argument. -/
def isInt (d : Dir) : Bool := d.conv = 100 || d.conv = 105 || d.conv = 117 || d.conv = 120 || d.conv = 88

/-- Conversions that read an argument. -/
def hasArg (d : Dir) : Bool := d.isInt || d.conv = 99 || d.conv = 115 || d.conv = 101 || d.conv = 69

/-- The number of argument slots read: `*` width, `*` precision, the value. -/
def nargs (d : Dir) : Nat :=
  (if d.wstar then 1 else 0) + (if d.prec = some none then 1 else 0) + (if d.hasArg then 1 else 0)

/-- The low word of argument slot `i`. -/
def arg32 (μ : Mem) (ap : Addr) (i : Nat) : BitVec 32 := (μ.load (ap + BitVec.ofNat 64 (8 * i)) 4).getD 0

/-- The width stored into the spec. -/
def width (d : Dir) (μ : Mem) (ap : Addr) : BitVec 64 :=
  if d.wstar then
    let w := arg32 μ ap 0
    BitVec.signExtend 64 (if w.slt 0 then (if w = 0x80000000#32 then 0x7fffffff#32 else -w) else w)
  else BitVec.ofNat 64 d.wlit

/-- The precision stored into the spec (`-1` if none). -/
def precV (d : Dir) (μ : Mem) (ap : Addr) : BitVec 32 :=
  match d.prec with
  | none => 0xffffffff#32
  | some none => let p := arg32 μ ap (if d.wstar then 1 else 0); if p.slt 0 then 0xffffffff#32 else p
  | some (some v) => BitVec.ofNat 32 v

/-- The slot of the value argument. -/
def valSlot (d : Dir) : Nat := (if d.wstar then 1 else 0) + (if d.prec = some none then 1 else 0)

end Dir

/-- Memory that `__fmt` reads but no callee writes: away from the sink, the stack below `sp`
and `fmt_e`'s statics. -/
def Sink.Rd (s : Sink) (μ : Mem) (a : Addr) (n : Nat) (sp : Addr) : Prop :=
  DataRange a n ∧ μ.readable a n ∧ s.Away a n sp ∧ Disj a n eStatic 1300

/-- `%s` reads `n` bytes of the string at `v` with precision `p` (`v ≠ 0`). -/
def StrOk (s : Sink) (μ : Mem) (sp v : Addr) (p : BitVec 32) (n : Nat) : Prop :=
  (¬ p.slt 0 → n ≤ p.toNat) ∧ s.Rd μ v n sp ∧
  (∀ i < n, μ.load (v + BitVec.ofNat 64 i) 1 ≠ some 0) ∧
  ((p.slt 0 ∨ n < p.toNat) → s.Rd μ v (n + 1) sp ∧ μ.load (v + BitVec.ofNat 64 n) 1 = some 0)

/-- A directive reading the slots at `ap` is safe and emits at most `b` bytes. -/
def DirOk (s : Sink) (μ : Mem) (sp : Addr) (t : List Byte) (ap : Addr) (b : Nat) : Prop :=
  let d := parseDir t
  let w := d.width μ ap
  let p := d.precV μ ap
  s.Rd μ ap (8 * d.nargs) sp ∧
  (d.isInt → intMax w p ≤ b) ∧
  (d.conv = 99 → max w.toNat 1 ≤ b) ∧
  (d.conv = 115 → let v := (μ.load (ap + BitVec.ofNat 64 (8 * d.valSlot)) 8).getD 0
    ∃ n, (v ≠ 0 → StrOk s μ sp v p n) ∧ (v = 0 → n ≤ 6) ∧ max w.toNat n ≤ b) ∧
  ((d.conv = 101 ∨ d.conv = 69) → eMax w p ≤ b) ∧
  (d.conv = 37 → 1 ≤ b) ∧
  (¬ d.hasArg → d.conv ≠ 37 → 1 + t.length - d.rest.length ≤ b)

/-- The format suffix `fs` with arguments at `ap` is safe and emits at most `m` bytes. -/
inductive FmtV (s : Sink) (μ : Mem) (sp : Addr) : List Byte → Addr → Nat → Prop
  | nil (ap : Addr) : FmtV s μ sp [] ap 0
  | lit (c : Byte) (t : List Byte) (ap : Addr) (m : Nat) : c ≠ 37 → FmtV s μ sp t ap m →
      FmtV s μ sp (c :: t) ap (m + 1)
  | dir (t : List Byte) (ap : Addr) (b m : Nat) : DirOk s μ sp t ap b →
      FmtV s μ sp (parseDir t).rest (ap + BitVec.ofNat 64 (8 * (parseDir t).nargs)) m →
      FmtV s μ sp (37 :: t) ap (b + m)

/-- What `__fmt` may write: its frame and those of its callees, the sink, `fmt_e`'s statics. -/
def fmtFoot (sp : Addr) (s : Sink) (a : Addr) : Prop :=
  InR (sp - 1200#64) 1200 a ∨ s.foot a ∨ InR eStatic 1300 a

/-- The continuation of `__fmt`. -/
def FmtK (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (s : Sink) (acc : List Byte) (m : Nat) :
    Prop :=
  ∀ x' μ' os' out, Clobbers x x' callerSaved → Frame μ μ' (fmtFoot (x 2) s) → KeepPerm μ μ' →
    textSegment.loaded μ' → SinkOk μ' os' s (acc ++ out) → out.length ≤ m →
    os'.fs = os.fs → os'.fds = os.fds → Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os'⟩

/-- `__fmt`'s stack pointer. -/
abbrev psp (x : Nat → BitVec 64) : Addr := x 2 + 18446744073709551488#64

/-- `__fmt`'s saved-register slots. -/
def fSaves : List (Nat × Nat) :=
  [(120, 1), (112, 8), (104, 9), (96, 18), (88, 19), (80, 20), (72, 21), (64, 22), (56, 23), (48, 24),
    (40, 25)]

abbrev fClob : List Nat := callerSaved ++ [1, 2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25]

/-- The fixed facts of a `__fmt` call (entry memory `μ`, format `fs`). -/
structure PCtx (x : Nat → BitVec 64) (s : Sink) (μ : Mem) (fs : List Byte) : Prop where
  x0 : x 0 = 0
  D : RW μ dataLo dataLen
  sp : SpOk 1200 (x 2)
  ok : s.Ok (x 2)
  o : x 10 = s.o
  stA : s.Away eStatic 1300 (x 2)
  fmtB : Bytes μ (x 11) (fs ++ [0])
  fmtR : s.Rd μ (x 11) (fs.length + 1) (x 2)
  nz : ∀ c ∈ fs, c ≠ 0

/-- The loop state of `__fmt` at `0x4000be2c`: `i` bytes of the format consumed, `out` emitted. -/
structure PLoop (x : Nat → BitVec 64) (s : Sink) (μ : Mem) (os0 : OS) (fs acc : List Byte) (m : Nat)
    (y : Nat → BitVec 64) (ν : Mem) (os : OS) (i : Nat) (out : List Byte) : Prop where
  cl : Clobbers x y fClob
  y0 : y 0 = 0
  y2 : y 2 = psp x
  y9 : y 9 = s.o
  y19 : y 19 = 1#64
  y20 : y 20 = 0xffffffffffffffff#64
  y21 : y 21 = 37#64
  y22 : y 22 = 48#64
  y23 : y 23 = x 11 + BitVec.ofNat 64 i
  y24 : y 24 = 0xcccccc1#64
  hi : i ≤ fs.length
  F : Frame μ ν (fmtFoot (x 2) s)
  K : KeepPerm μ ν
  text : textSegment.loaded ν
  sv : ∀ p ∈ fSaves, ν.load (psp x + BitVec.ofNat 64 p.1) 8 = some (x p.2)
  so : SinkOk ν os s (acc ++ out)
  V : ∃ mr, FmtV s μ (x 2) (fs.drop i) (y 18) mr ∧ out.length + mr ≤ m
  room : s.Room acc m
  fs : os.fs = os0.fs
  fds : os.fds = os0.fds

theorem Sink.Rd.nf {s : Sink} {μ : Mem} {a sp : Addr} {n : Nat} (h : s.Rd μ a n sp) (hsp : SpOk 1200 sp)
    (hOl : s.o.toNat + 32 < 2 ^ 64) (hf : s.fp ≠ 0 → FilePtr s.fp)
    (hB : s.fp = 0 → s.buf.toNat + s.lim < 2 ^ 64) :
    ∀ i < n, ¬ fmtFoot sp s (a + BitVec.ofNat 64 i) := by
  intro i hi hF
  unfold SpOk at hsp
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp
  obtain ⟨hr, -, ⟨h1, h2, h3, h4⟩, h5⟩ := h
  have hl := hr.lt
  unfold AboveSp at h1; unfold Disj at h2 h5; unfold eStatic at h5
  unfold fmtFoot Sink.foot eStatic InR at hF
  rcases hF with hF | (hF | ⟨h0, hF⟩ | ⟨h0, hF⟩) | hF
  · bv_omega
  · bv_omega
  · have := h3 h0; have := hf h0; unfold Disj at *; unfold FilePtr at *; bv_omega
  · have := h4 h0; have := hB h0; unfold Disj at *; bv_omega
  · bv_omega

theorem Sink.Rd.load {s : Sink} {μ ν : Mem} {a sp : Addr} {n : Nat} (h : s.Rd μ a n sp) (hsp : SpOk 1200 sp)
    (hOl : s.o.toNat + 32 < 2 ^ 64) (hf : s.fp ≠ 0 → FilePtr s.fp)
    (hB : s.fp = 0 → s.buf.toNat + s.lim < 2 ^ 64) (hF : Frame μ ν (fmtFoot sp s))
    {j m : Nat} (hj : j + m ≤ n) {v : BitVec (8 * m)} (hv : μ.load (a + BitVec.ofNat 64 j) m = some v) :
    ν.load (a + BitVec.ofNat 64 j) m = some v :=
  hF.load hv fun i hi => by
    have := h.nf hsp hOl hf hB (j + i) (by omega)
    have hl := h.1.lt
    rwa [show a + BitVec.ofNat 64 (j + i) = a + BitVec.ofNat 64 j + BitVec.ofNat 64 i by bv_omega] at this

theorem Sink.Rd.access {s : Sink} {μ ν : Mem} {a sp : Addr} {n : Nat} (h : s.Rd μ a n sp) (hK : KeepPerm μ ν)
    {b : Addr} {m : Nat} (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat + m ≤ a.toNat + n) (hm : 0 < m ∧ m < 2 ^ 64)
    (hal : b % BitVec.ofNat 64 m = 0) : DataAddr b m ∧ ν.readable b m := by
  refine ⟨⟨hal, ?_⟩, hK.can (can_in h.2.1 h1 h2)⟩
  rcases h.1 with h | h
  · refine .inl ⟨?_, ?_⟩ <;> simp only [BitVec.lt_def, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
  · refine .inr ⟨?_, ?_⟩ <;> simp only [BitVec.lt_def, BitVec.le_def, BitVec.toNat_ofNat] <;> omega

theorem PCtx.byte {x : Nat → BitVec 64} {s : Sink} {μ : Mem} {fs : List Byte} (C : PCtx x s μ fs)
    {ν : Mem} {os : OS} {acc : List Byte} (hso : SinkData ν os s acc) (hF : Frame μ ν (fmtFoot (x 2) s))
    (hK : KeepPerm μ ν) {j : Nat} (hj : j ≤ fs.length) :
    ν.load (x 11 + BitVec.ofNat 64 j) 1 = some ((fs ++ [0]).getD j 0) ∧
      DataAddr (x 11 + BitVec.ofNat 64 j) 1 ∧ ν.readable (x 11 + BitVec.ofNat 64 j) 1 := by
  have hl := C.fmtR.1.lt
  have hOl := hso.1.1.lt
  refine ⟨C.fmtR.load C.sp hOl (fun h0 => (hso.2.2.1 h0).1) (fun h0 => (hso.2.2.2 h0).2.2.1.1.lt) hF
      (j := j) (m := 1) (by omega) (C.fmtB.2.2 j (by simp; omega)), ?_⟩
  exact C.fmtR.access hK (by simp [BitVec.toNat_add]; omega) (by simp [BitVec.toNat_add]; omega)
    ⟨by omega, by omega⟩ (by simp)

set_option maxHeartbeats 4000000 in
/-- The end of the format: `__fmt`'s epilogue. -/
theorem p_exit (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (s : Sink) (acc : List Byte)
    (fs : List Byte) (m : Nat) (k : FmtK n x f μ os s acc m) (C : PCtx x s μ fs)
    (y : Nat → BitVec 64) (ν : Mem) (os' : OS) (out : List Byte)
    (L : PLoop x s μ os fs acc m y ν os' fs.length out) :
    Wp n ⟨0x4000be2c#64, y, f, ν, os'⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp'
  have hD' := C.D.keep L.K; unfold dataLo dataLen at hD'
  obtain ⟨hb, hA, hR⟩ := C.byte L.so.1 L.F L.K (j := fs.length) (Nat.le_refl _)
  have h0 : (fs ++ [(0 : Byte)]).getD fs.length 0 = 0 := by simp
  rw [h0] at hb
  wp_step; wp_step
  rotate_left
  · rw [L.y23]; exact ⟨hA, ⟨_, hb⟩, hR⟩
  rw [L.y23, hb]; simp only [Option.getD_some]
  rw [L.y0, if_neg (by decide)]
  have hsl := L.sv
  have hy2 := L.y2
  have l1 : ν.load (x 2 + 18446744073709551488#64 + 120#64) 8 = some (x 1) := hsl (120, 1) (by decide)
  have l8 : ν.load (x 2 + 18446744073709551488#64 + 112#64) 8 = some (x 8) := hsl (112, 8) (by decide)
  have l9 : ν.load (x 2 + 18446744073709551488#64 + 104#64) 8 = some (x 9) := hsl (104, 9) (by decide)
  have l18 : ν.load (x 2 + 18446744073709551488#64 + 96#64) 8 = some (x 18) := hsl (96, 18) (by decide)
  have l19 : ν.load (x 2 + 18446744073709551488#64 + 88#64) 8 = some (x 19) := hsl (88, 19) (by decide)
  have l20 : ν.load (x 2 + 18446744073709551488#64 + 80#64) 8 = some (x 20) := hsl (80, 20) (by decide)
  have l21 : ν.load (x 2 + 18446744073709551488#64 + 72#64) 8 = some (x 21) := hsl (72, 21) (by decide)
  have l22 : ν.load (x 2 + 18446744073709551488#64 + 64#64) 8 = some (x 22) := hsl (64, 22) (by decide)
  have l23 : ν.load (x 2 + 18446744073709551488#64 + 56#64) 8 = some (x 23) := hsl (56, 23) (by decide)
  have l24 : ν.load (x 2 + 18446744073709551488#64 + 48#64) 8 = some (x 24) := hsl (48, 24) (by decide)
  have l25 : ν.load (x 2 + 18446744073709551488#64 + 40#64) 8 = some (x 25) := hsl (40, 25) (by decide)
  wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'
  rw [hy2]; simp only [l1, l8, l9, l18, l19, l20, l21, l22, l23, l24, l25, Option.getD_some]
  wp_step; wp_step
  obtain ⟨mr, -, hm⟩ := L.V
  refine k _ _ _ out (clobbers_restore (A := callerSaved) (B := [1, 2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25]) (L.cl.trans (by simp only [fClob, callerSaved, List.cons_append, List.nil_append]; clobbers)) ?_ (fun _ _ => rfl)) L.F L.K L.text L.so
    (by omega) L.fs L.fds
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reg_simp <;> try rfl
  rw [hy2]; bv_omega

theorem getD_append_zero (fs : List Byte) (j : Nat) : (fs ++ [0]).getD j 0 = fs.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD]
  rcases Nat.lt_trichotomy j fs.length with h | rfl | h
  · rw [List.getElem?_append_left h]
  · simp
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem drop_getD {fs : List Byte} {j : Nat} (h : j < fs.length) :
    fs.drop j = fs.getD j 0 :: fs.drop (j + 1) := by
  rw [List.drop_eq_getElem_cons h]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem FmtV.lit_inv {s : Sink} {μ : Mem} {sp : Addr} {c : Byte} {t : List Byte} {ap : Addr} {m : Nat}
    (h : FmtV s μ sp (c :: t) ap m) (hc : c ≠ 37) : ∃ m', m = m' + 1 ∧ FmtV s μ sp t ap m' := by
  cases h with
  | lit _ _ _ m' _ h => exact ⟨m', rfl, h⟩
  | dir => exact absurd rfl hc

set_option maxHeartbeats 4000000 in
/-- The literal scan `be08`–`be18`: `s0` runs to the next `%` or NUL. -/
theorem p_scan (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (s : Sink) (fs : List Byte) (C : PCtx x s μ fs)
    (ν : Mem) (os : OS) (accX : List Byte) (hso : SinkData ν os s accX) (hF : Frame μ ν (fmtFoot (x 2) s))
    (hK : KeepPerm μ ν) (i : Nat) (ap : Addr) (mr : Nat) (y0 : Nat → BitVec 64)
    (hQ : ∀ j (y : Nat → BitVec 64), i ≤ j → j ≤ fs.length → (j < fs.length → fs.getD j 0 = 37) →
      Clobbers y0 y [8, 12, 15] → y 8 = x 11 + BitVec.ofNat 64 j → y 12 = BitVec.ofNat 64 (j - i) →
      (∃ mr', FmtV s μ (x 2) (fs.drop j) ap mr' ∧ (j - i) + mr' ≤ mr) → Wp n ⟨0x4000be1c#64, y, f, ν, os⟩) :
    ∀ d j (y : Nat → BitVec 64), fs.length - j = d → i ≤ j → j < fs.length → Clobbers y0 y [8, 12, 15] →
      y 0 = 0 → y 21 = 37#64 → y 8 = x 11 + BitVec.ofNat 64 j → y 12 = BitVec.ofNat 64 (j - i) →
      y 15 = (fs.getD j 0).setWidth 64 →
      (∃ mr', FmtV s μ (x 2) (fs.drop j) ap mr' ∧ (j - i) + mr' ≤ mr) →
      Wp n ⟨0x4000be08#64, y, f, ν, os⟩
  | 0, j, y, hd, _, hj, _, _, _, _, _, _, _ => absurd hd (by omega)
  | d + 1, j, y, hd, hij, hj, hy, hy0, hy21, hy8, hy12, hy15, hV => by
    by_cases h37 : fs.getD j 0 = 37
    · wp_step
      split
      rotate_left
      · rename_i h; exact absurd (by bv_decide) h
      exact hQ j y hij (by omega) (fun _ => h37) hy hy8 hy12 hV
    · wp_step
      split
      · rename_i h; exact absurd (by bv_decide) h37
      obtain ⟨hb, hA, hR⟩ := C.byte hso hF hK (j := j + 1) (by omega)
      rw [getD_append_zero] at hb
      wp_step
      rotate_left
      · rw [hy8, add_ofNat_add_one]; exact ⟨hA, ⟨_, hb⟩, hR⟩
      rw [hy8, add_ofNat_add_one, hb]; simp only [Option.getD_some]
      obtain ⟨mr', hV, hm⟩ := hV
      rw [drop_getD hj] at hV
      obtain ⟨mr'', rfl, hV2⟩ := hV.lit_inv h37
      wp_step; wp_step; wp_step
      by_cases hz : j + 1 < fs.length
      · have hnz : fs.getD (j + 1) 0 ≠ 0 := C.nz _ (by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz, Option.getD_some]
          exact List.getElem_mem hz)
        rw [if_pos (by intro h; exact hnz (by bv_decide))]
        refine p_scan n x f μ s fs C ν os accX hso hF hK i ap mr y0 hQ d (j + 1) _ (by omega) (by omega) hz
          (Clobbers.trans hy (by clobbers)) (by simpa using hy0) (by simpa using hy21) (by simp [hy8, add_ofNat_add_one])
          (by simp [hy12, ofNat_add_one]; congr 1; omega) (by simp) ⟨mr'', hV2, by omega⟩
      · have hl : fs.getD (j + 1) 0 = 0 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : fs.length ≤ j + 1),
            Option.getD_none]
        rw [hl, if_neg (by decide)]
        refine hQ (j + 1) _ (by omega) (by omega) (fun h => absurd h hz) (Clobbers.trans hy (by clobbers))
          (by simp [hy8, add_ofNat_add_one]) (by simp [hy12, ofNat_add_one]; congr 1; omega) ⟨mr'', hV2, by omega⟩

/-- `__fmt`'s own saved-register area `[psp + 40, sp)` is outside the sink and `fmt_e`'s statics. -/
theorem p_hi_nf {x : Nat → BitVec 64} {s : Sink} (hsp : SpOk 1200 (x 2)) (hs : s.Ok (x 2))
    (hf : s.fp ≠ 0 → FilePtr s.fp) (hOl : s.o.toNat + 32 < 2 ^ 64) {a : Addr}
    (h1 : (psp x).toNat + 40 ≤ a.toNat) (h2 : a.toNat < (x 2).toNat) :
    ¬ s.foot a ∧ ¬ InR eStatic 1300 a := by
  unfold SpOk at hsp
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp
  have hp : (psp x).toNat = (x 2).toNat - 128 := by unfold psp; bv_omega
  obtain ⟨-, ho, -, hb⟩ := hs
  unfold AboveSp at ho
  refine ⟨fun h => ?_, fun h => by unfold InR eStatic at h; bv_omega⟩
  unfold Sink.foot InR at h
  rcases h with h | ⟨h0, h⟩ | ⟨h0, h⟩
  · bv_omega
  · have := hf h0; unfold FilePtr at this; bv_omega
  · have := (hb h0).1; unfold AboveSp at this; bv_omega

/-- The saved registers survive a callee whose footprint misses `[psp + 40, sp)`. -/
theorem p_sv_keep {x : Nat → BitVec 64} {ν ν' : Mem} {S : Addr → Prop} (hsp : SpOk 1200 (x 2))
    (hsv : ∀ p ∈ fSaves, ν.load (psp x + BitVec.ofNat 64 p.1) 8 = some (x p.2)) (hF : Frame ν ν' S)
    (hS : ∀ a, S a → (psp x).toNat + 40 ≤ a.toNat → a.toNat < (x 2).toNat → False) :
    ∀ p ∈ fSaves, ν'.load (psp x + BitVec.ofNat 64 p.1) 8 = some (x p.2) := by
  intro p hp
  have hb : 40 ≤ p.1 ∧ p.1 + 8 ≤ 128 := by
    simp only [fSaves, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unfold SpOk at hsp
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp
  refine hF.load (hsv p hp) fun i hi h => hS _ h ?_ ?_ <;> unfold psp <;> bv_omega

theorem Bytes.sub {μ : Mem} {p : Addr} {bs : List Byte} (h : Bytes μ p bs) (i k : Nat) (hik : i + k ≤ bs.length) :
    Bytes μ (p + BitVec.ofNat 64 i) ((bs.drop i).take k) := by
  obtain ⟨hr, hR, hl⟩ := h
  have hlt := hr.lt
  have hlen : ((bs.drop i).take k).length = k := by simp; omega
  unfold Bytes; rw [hlen]
  refine ⟨?_, can_in hR (by simp [BitVec.toNat_add]; omega) (by simp [BitVec.toNat_add]; omega), fun j hj => ?_⟩
  · unfold DataRange at *; simp [BitVec.toNat_add]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have := hl (i + j) (by omega)
    rw [← ofNat_add_ofNat] at this
    rw [this]; congr 1
    simp [List.getD_eq_getElem?_getD, List.getElem?_take, hj]

theorem Sink.Away.sub {s : Sink} {a : Addr} {n : Nat} {sp sp' : Addr} (h : s.Away a n sp) (hl : a.toNat + n < 2 ^ 64)
    (hs : sp'.toNat ≤ sp.toNat) (i k : Nat) (hik : i + k ≤ n) : s.Away (a + BitVec.ofNat 64 i) k sp' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have ha : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by simp [BitVec.toNat_add]; omega
  unfold AboveSp at h1; unfold Disj at h2
  refine ⟨by unfold AboveSp; omega, by unfold Disj; omega, fun h0 => ?_, fun h0 => ?_⟩
  · have := h3 h0; unfold Disj at *; omega
  · have := h4 h0; unfold Disj at *; omega

end JuicySteak.Image
