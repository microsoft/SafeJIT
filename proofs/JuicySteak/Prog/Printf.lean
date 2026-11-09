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
  ap.toNat % 8 = 0 ∧ s.Rd μ ap (8 * d.nargs) sp ∧
  (d.isInt → intMax w p ≤ b) ∧
  (d.conv = 99 → max w.toNat 1 ≤ b) ∧
  (d.conv = 115 → let v := (μ.load (ap + BitVec.ofNat 64 (8 * d.valSlot)) 8).getD 0
    ∃ n, (v ≠ 0 → StrOk s μ sp v p n) ∧ (v = 0 → 6 ≤ n) ∧ max w.toNat n ≤ b) ∧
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

/-- The format suffix `fs` with arguments at `ap` reaches a lowercase `%e` of a finite double. -/
inductive EOb (μ : Mem) : List Byte → Addr → Prop
  | lit (c : Byte) (t : List Byte) (ap : Addr) : c ≠ 37 → EOb μ t ap → EOb μ (c :: t) ap
  | dir (t : List Byte) (ap : Addr) :
      EOb μ (parseDir t).rest (ap + BitVec.ofNat 64 (8 * (parseDir t).nargs)) → EOb μ (37 :: t) ap
  | here (t : List Byte) (ap : Addr) : (parseDir t).conv = 101 →
      (μ.load (ap + BitVec.ofNat 64 (8 * (parseDir t).valSlot)) 8).getD 0 >>> 52#6 &&& 2047#64 ≠ 2047#64 →
      EOb μ (37 :: t) ap

theorem EOb.not_nil {μ : Mem} {ap : Addr} : ¬ EOb μ [] ap := fun h => by cases h

theorem EOb.lit_inv {μ : Mem} {c : Byte} {t : List Byte} {ap : Addr} (h : EOb μ (c :: t) ap) (hc : c ≠ 37) :
    EOb μ t ap := by
  cases h with
  | lit _ _ _ _ h => exact h
  | dir => exact absurd rfl hc
  | here => exact absurd rfl hc

theorem EOb.dir_inv {μ : Mem} {t : List Byte} {ap : Addr} (h : EOb μ (37 :: t) ap) :
    EOb μ (parseDir t).rest (ap + BitVec.ofNat 64 (8 * (parseDir t).nargs)) ∨
      ((parseDir t).conv = 101 ∧
        (μ.load (ap + BitVec.ofNat 64 (8 * (parseDir t).valSlot)) 8).getD 0 >>> 52#6 &&& 2047#64 ≠ 2047#64) := by
  cases h with
  | lit _ _ _ h => exact absurd rfl h
  | dir _ _ h => exact .inl h
  | here _ _ h1 h2 => exact .inr ⟨h1, h2⟩

/-- What `__fmt` may write: its frame and those of its callees, the sink, `fmt_e`'s statics. -/
def fmtFoot (sp : Addr) (s : Sink) (a : Addr) : Prop :=
  InR (sp - 1200#64) 1200 a ∨ s.foot a ∨ InR eStatic 1300 a

/-- FP registers that agree except `fa0` (`%e` loads its argument there). -/
def FAg (f f' : Nat → BitVec 64) : Prop := ∀ r, r ≠ 10 → f' r = f r

theorem FAg.trans {f f' f'' : Nat → BitVec 64} (h : FAg f f') (h' : FAg f' f'') : FAg f f'' :=
  fun r hr => (h' r hr).trans (h r hr)

theorem FAg.upd (f : Nat → BitVec 64) (v : BitVec 64) : FAg f (updF f 10 v) := fun r hr => by
  simp [updF, hr]

/-- The continuation of `__fmt`. -/
def FmtK (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (s : Sink) (acc : List Byte) (m : Nat) :
    Prop :=
  ∀ x' f' μ' os' out, FAg f f' → Clobbers x x' callerSaved → Frame μ μ' (fmtFoot (x 2) s) → KeepPerm μ μ' →
    textSegment.loaded μ' → SinkOk μ' os' s (acc ++ out) → out.length ≤ m →
    os'.fs = os.fs → os'.fds = os.fds → Wp n ⟨x 1 &&& ~~~1#64, x', f', μ', os'⟩

theorem FmtK.mono {n : Nat} {x f : Nat → BitVec 64} {μ : Mem} {os : OS} {s : Sink} {acc : List Byte} {m : Nat}
    (k : FmtK n x f μ os s acc m) {f₁ : Nat → BitVec 64} (h : FAg f f₁) : FmtK n x f₁ μ os s acc m :=
  fun x' f' μ' os' out h' => k x' f' μ' os' out (h.trans h')

/-- The continuation of `__fmt` that also learns `E → 'e' ∈ acc ++ out`. -/
def FmtKE (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (s : Sink) (acc : List Byte) (m : Nat)
    (E : Prop) : Prop :=
  ∀ x' f' μ' os' out, FAg f f' → Clobbers x x' callerSaved → Frame μ μ' (fmtFoot (x 2) s) → KeepPerm μ μ' →
    textSegment.loaded μ' → SinkOk μ' os' s (acc ++ out) → out.length ≤ m →
    os'.fs = os.fs → os'.fds = os.fds → (E → (101#8 : Byte) ∈ acc ++ out) →
    Wp n ⟨x 1 &&& ~~~1#64, x', f', μ', os'⟩

theorem FmtKE.mono {n : Nat} {x f : Nat → BitVec 64} {μ : Mem} {os : OS} {s : Sink} {acc : List Byte} {m : Nat}
    {E : Prop} (k : FmtKE n x f μ os s acc m E) {f₁ : Nat → BitVec 64} (h : FAg f f₁) : FmtKE n x f₁ μ os s acc m E :=
  fun x' f' μ' os' out h' => k x' f' μ' os' out (h.trans h')

theorem FmtK.e {n : Nat} {x f : Nat → BitVec 64} {μ : Mem} {os : OS} {s : Sink} {acc : List Byte} {m : Nat}
    (k : FmtK n x f μ os s acc m) (E : Prop) : FmtKE n x f μ os s acc m E :=
  fun x' f' μ' os' out a b c d e g h i j _ => k x' f' μ' os' out a b c d e g h i j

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

/-- The loop state of `__fmt` at `&__fmt+0x94`: `i` bytes of the format consumed, `out` emitted. -/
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
  eo : (101#8 : Byte) ∈ acc ++ out ∨ EOb μ (fs.drop i) (y 18) ∨ ¬ EOb μ fs (x 12)
  fs : os.fs = os0.fs
  fds : os.fds = os0.fds

theorem Sink.Rd.nf {s : Sink} {μ : Mem} {a sp : Addr} {n : Nat} (h : s.Rd μ a n sp) (hsp : SpOk 1200 sp)
    (hOl : s.o.toNat + 32 < 2 ^ 64) (hf : s.fp ≠ 0 → FilePtr s.fp)
    (hB : s.fp = 0 → s.buf.toNat + s.lim < 2 ^ 64) :
    ∀ i < n, ¬ fmtFoot sp s (a + BitVec.ofNat 64 i) := by
  intro i hi hF
  unfold SpOk at hsp
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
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
    (fs : List Byte) (m : Nat) (k : FmtKE n x f μ os s acc m (EOb μ fs (x 12))) (C : PCtx x s μ fs)
    (y : Nat → BitVec 64) (ν : Mem) (os' : OS) (out : List Byte)
    (L : PLoop x s μ os fs acc m y ν os' fs.length out) :
    Wp n ⟨&__fmt+0x94#64, y, f, ν, os'⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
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
  refine k _ f _ _ out (fun _ _ => rfl) (clobbers_restore (A := callerSaved) (B := [1, 2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25]) (L.cl.trans (by simp only [fClob, callerSaved, List.cons_append, List.nil_append]; clobbers)) ?_ (fun _ _ => rfl)) L.F L.K L.text L.so
    (by omega) L.fs L.fds fun hE => by
      rcases L.eo with h | h | h
      · exact h
      · rw [List.drop_length] at h; exact absurd h EOb.not_nil
      · exact absurd hE h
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

theorem EOb.skip {μ : Mem} {fs : List Byte} {ap : Addr} {i j : Nat} (hij : i ≤ j) (hj : j ≤ fs.length)
    (hl : ∀ q, i ≤ q → q < j → fs.getD q 0 ≠ 37) (h : EOb μ (fs.drop i) ap) : EOb μ (fs.drop j) ap := by
  induction hd : j - i generalizing i with
  | zero => obtain rfl : i = j := by omega
            exact h
  | succ d ih =>
    rw [drop_getD (by omega)] at h
    exact ih (by omega) (fun q h1 h2 => hl q (by omega) h2) (h.lit_inv (hl i (Nat.le_refl _) (by omega)))
      (by omega)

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
      (∃ mr', FmtV s μ (x 2) (fs.drop j) ap mr' ∧ (j - i) + mr' ≤ mr) →
      (∀ q, i ≤ q → q < j → fs.getD q 0 ≠ 37) → Wp n ⟨&__fmt+0x84#64, y, f, ν, os⟩) :
    ∀ d j (y : Nat → BitVec 64), fs.length - j = d → i ≤ j → j < fs.length → Clobbers y0 y [8, 12, 15] →
      y 0 = 0 → y 21 = 37#64 → y 8 = x 11 + BitVec.ofNat 64 j → y 12 = BitVec.ofNat 64 (j - i) →
      y 15 = (fs.getD j 0).setWidth 64 →
      (∃ mr', FmtV s μ (x 2) (fs.drop j) ap mr' ∧ (j - i) + mr' ≤ mr) →
      (∀ q, i ≤ q → q < j → fs.getD q 0 ≠ 37) →
      Wp n ⟨&__fmt+0x70#64, y, f, ν, os⟩
  | 0, j, y, hd, _, hj, _, _, _, _, _, _, _, _ => absurd hd (by omega)
  | d + 1, j, y, hd, hij, hj, hy, hy0, hy21, hy8, hy12, hy15, hV, hlit => by
    by_cases h37 : fs.getD j 0 = 37
    · wp_step
      split
      rotate_left
      · rename_i h; exact absurd (by bv_decide) h
      exact hQ j y hij (by omega) (fun _ => h37) hy hy8 hy12 hV hlit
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
          fun q h1 h2 => if h : q < j then hlit q h1 h else by obtain rfl : q = j := by omega
                                                               exact h37
      · have hl : fs.getD (j + 1) 0 = 0 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : fs.length ≤ j + 1),
            Option.getD_none]
        rw [hl, if_neg (by decide)]
        refine hQ (j + 1) _ (by omega) (by omega) (fun h => absurd h hz) (Clobbers.trans hy (by clobbers))
          (by simp [hy8, add_ofNat_add_one]) (by simp [hy12, ofNat_add_one]; congr 1; omega) ⟨mr'', hV2, by omega⟩
          fun q h1 h2 => if h : q < j then hlit q h1 h else by obtain rfl : q = j := by omega
                                                               exact h37

/-- `__fmt`'s own saved-register area `[psp + 40, sp)` is outside the sink and `fmt_e`'s statics. -/
theorem p_hi_nf {x : Nat → BitVec 64} {s : Sink} (hsp : SpOk 1200 (x 2)) (hs : s.Ok (x 2))
    (hf : s.fp ≠ 0 → FilePtr s.fp) (hOl : s.o.toNat + 32 < 2 ^ 64) {a : Addr}
    (h1 : (psp x).toNat + 40 ≤ a.toNat) (h2 : a.toNat < (x 2).toNat) :
    ¬ s.foot a ∧ ¬ InR eStatic 1300 a := by
  unfold SpOk at hsp
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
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
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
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
    simp [List.getD_eq_getElem?_getD, hj]

theorem Sink.Away.sub {s : Sink} {a : Addr} {n : Nat} {sp sp' : Addr} (h : s.Away a n sp) (hl : a.toNat + n < 2 ^ 64)
    (hs : sp'.toNat ≤ sp.toNat) (i k : Nat) (hik : i + k ≤ n) : s.Away (a + BitVec.ofNat 64 i) k sp' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have ha : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by simp [BitVec.toNat_add]; omega
  unfold AboveSp at h1; unfold Disj at h2
  refine ⟨by unfold AboveSp; omega, by unfold Disj; omega, fun h0 => ?_, fun h0 => ?_⟩
  · have := h3 h0; unfold Disj at *; omega
  · have := h4 h0; unfold Disj at *; omega

set_option maxHeartbeats 8000000 in
/-- A literal chunk: `bdf4` (not `%`) through the call of `out`, back to the loop head. -/
theorem p_lit (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (s : Sink) (acc fs : List Byte) (m : Nat)
    (C : PCtx x s μ fs) (i : Nat) (y : Nat → BitVec 64) (ν : Mem) (os' : OS) (out : List Byte)
    (L : PLoop x s μ os fs acc m y ν os' i out) (hi : i < fs.length)
    (h15 : y 15 = (fs.getD i 0).setWidth 64) (hc : fs.getD i 0 ≠ 37)
    (hN : ∀ j (y' : Nat → BitVec 64) ν' os'' out', i < j → PLoop x s μ os fs acc m y' ν' os'' j out' →
      Wp n ⟨&__fmt+0x94#64, y', f, ν', os''⟩) :
    Wp n ⟨&__fmt+0x5c#64, y, f, ν, os'⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hy0 := L.y0; have hy2 := L.y2; have hy9 := L.y9; have hy21 := L.y21; have hy23 := L.y23
  have hOl := L.so.1.1.1.lt
  have hf : s.fp ≠ 0 → FilePtr s.fp := fun h0 => (L.so.1.2.2.1 h0).1
  have hB0 : s.fp = 0 → s.buf.toNat + s.lim < 2 ^ 64 := fun h0 => (L.so.1.2.2.2 h0).2.2.1.1.lt
  have hfl := C.fmtR.1.lt
  have hBy : Bytes ν (x 11) (fs ++ [0]) := C.fmtB.frame L.F L.K fun j hj =>
    C.fmtR.nf C.sp hOl hf hB0 j (by simpa using hj)
  wp_step
  split
  · rename_i h; exact absurd (by bv_decide) hc
  obtain ⟨hb, hA, hR⟩ := C.byte L.so.1 L.F L.K (j := i) (by omega)
  rw [getD_append_zero] at hb
  wp_step
  rotate_left
  · rw [hy23]; exact ⟨hA, ⟨_, hb⟩, hR⟩
  rw [hy23, hb]; simp only [Option.getD_some]
  wp_step; wp_step; wp_step
  have hnz : fs.getD i 0 ≠ 0 := C.nz _ (by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi)
  split
  · rename_i h; exact absurd (by bv_decide) hnz
  obtain ⟨mr, hV, hm⟩ := L.V
  refine p_scan n x f μ s fs C ν os' (acc ++ out) L.so.1 L.F L.K i (y 18) mr _ ?_ _ i _ rfl (Nat.le_refl _) hi
    (fun _ _ => rfl) (by simpa using hy0) (by simpa using hy21) (by simp [hy23]) (by simp) (by simp)
    ⟨mr, hV, by omega⟩ (fun q h1 h2 => absurd h2 (by omega))
  intro j z hij hj hj37 hz hz8 hz12 hVj hlit
  have hij' : i < j := by
    rcases Nat.eq_or_lt_of_le hij with rfl | h
    · exact absurd (hj37 hi) hc
    · exact h
  have hz23 : z 23 = x 11 + BitVec.ofNat 64 i := by rw [hz 23 (by decide)]; simp [hy23]
  have hz9 : z 9 = s.o := by rw [hz 9 (by decide)]; simp [hy9]
  have hz0 : z 0 = 0 := by rw [hz 0 (by decide)]; simp [hy0]
  have hz2 : z 2 = psp x := by rw [hz 2 (by decide)]; simp [hy2]
  have hD' := C.D.keep L.K
  have hlen : ((fs.drop i).take (j - i)).length = j - i := by simp; omega
  wp_step; wp_step; wp_step
  refine out_spec' n _ f ν os' (by simpa using hz0) hD' L.text ?_ s (C.ok.mono ?_) (acc ++ out) L.so
    (by simpa using hz9) ((fs.drop i).take (j - i)) (by simp [hz12, hlen]) ?_ ?_ ?_ ?_
  · reg_simp; rw [hz2]; unfold SpOk psp
    rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  · reg_simp; rw [hz2]; unfold psp; bv_omega
  · reg_simp; rw [hz23]
    have := hBy.sub i (j - i) (by simp; omega)
    rwa [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)] at this
  · reg_simp; rw [hz23, hlen]
    exact C.fmtR.2.2.1.sub hfl (by rw [hz2]; unfold psp; bv_omega) i (j - i) (by omega)
  · obtain ⟨mr', -, hm'⟩ := hVj
    exact L.room.mono (by simp only [List.length_append, hlen]; omega)
  intro x' ν' os'' hx' hF' hK' ht' hso' hfs hfds
  have hpres : ∀ r, r ∉ callerSaved → r ≠ 1 → r ≠ 8 → x' r = y r := by
    intro r h h1 h8
    have hr : r ∉ [8, 12, 15] := by
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢; omega
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    rw [hx' r (by simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false, not_or]; omega)]
    simp only [updX, h1, h.2.2.2.1, h.2.2.2.2.1, false_and, if_false]
    rw [hz r hr]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [updX, hr.1, hr.2.1, hr.2.2, false_and, if_false]
  have hx8 : x' 8 = x 11 + BitVec.ofNat 64 j := by
    rw [hx' 8 (by decide)]; reg_simp; exact hz8
  pc_simp
  wp_step
  obtain ⟨mr', hVj, hm'⟩ := hVj
  refine hN j _ ν' os'' (out ++ (fs.drop i).take (j - i)) hij' ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hj,
    L.F.trans (hF'.mono fun a h => ?_), L.K.trans hK', ht',
    p_sv_keep C.sp L.sv hF' fun a h h1 h2 => ?_, by rw [← List.append_assoc]; exact hso',
    ⟨mr', ?_, by simp only [List.length_append, hlen]; omega⟩, L.room, ?_, hfs.trans L.fs, hfds.trans L.fds⟩
  · intro r hr
    have h1 : r ∉ callerSaved := fun h => hr (List.mem_append_left _ h)
    have h23 : r ≠ 23 := fun e => hr (by subst e; decide)
    simp only [updX, h23, false_and, if_false]
    rw [hpres r h1 (fun e => hr (by subst e; decide)) (fun e => hr (by subst e; decide))]; exact L.cl r hr
  · reg_simp; rw [hpres 0 (by decide) (by decide) (by decide)]; exact hy0
  · reg_simp; rw [hpres 2 (by decide) (by decide) (by decide)]; exact hy2
  · reg_simp; rw [hpres 9 (by decide) (by decide) (by decide)]; exact hy9
  · reg_simp; rw [hpres 19 (by decide) (by decide) (by decide)]; exact L.y19
  · reg_simp; rw [hpres 20 (by decide) (by decide) (by decide)]; exact L.y20
  · reg_simp; rw [hpres 21 (by decide) (by decide) (by decide)]; exact hy21
  · reg_simp; rw [hpres 22 (by decide) (by decide) (by decide)]; exact L.y22
  · reg_simp; exact hx8
  · reg_simp; rw [hpres 24 (by decide) (by decide) (by decide)]; exact L.y24
  · unfold outFoot at h; unfold fmtFoot
    reg_simp at h; rw [hz2] at h
    rcases h with h | h
    · left; unfold InR psp at *; bv_omega
    · exact .inr (.inl h)
  · unfold outFoot at h
    reg_simp at h; rw [hz2] at h
    rcases h with h | h
    · unfold InR psp at *; bv_omega
    · exact (p_hi_nf C.sp C.ok hf hOl h1 h2).1 h
  · reg_simp; rw [hpres 18 (by decide) (by decide) (by decide)]; exact hVj
  · reg_simp; rw [hpres 18 (by decide) (by decide) (by decide)]
    rcases L.eo with h | h | h
    · exact .inl (by rw [← List.append_assoc]; exact List.mem_append_left _ h)
    · exact .inr (.inl (EOb.skip hij hj hlit h))
    · exact .inr (.inr h)

theorem PLoop.upd {x : Nat → BitVec 64} {s : Sink} {μ : Mem} {os0 : OS} {fs acc : List Byte} {m : Nat}
    {y : Nat → BitVec 64} {ν : Mem} {os : OS} {i : Nat} {out : List Byte}
    (L : PLoop x s μ os0 fs acc m y ν os i out) {r : Nat} {v : BitVec 64}
    (hr : r ∈ fClob) (hr' : r ∉ [0, 2, 9, 18, 19, 20, 21, 22, 23, 24]) :
    PLoop x s μ os0 fs acc m (updX y r v) ν os i out := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
  obtain ⟨h0, h2, h9, h18, h19, h20, h21, h22, h23, h24⟩ := hr'
  have e : ∀ j, j ≠ r → updX y r v j = y j := fun j hj => by simp [updX, hj]
  exact { L with
    cl := L.cl.trans (Clobbers.upd (fun _ _ => rfl) hr)
    y0 := (e 0 (Ne.symm h0)).trans L.y0, y2 := (e 2 (Ne.symm h2)).trans L.y2
    y9 := (e 9 (Ne.symm h9)).trans L.y9, y19 := (e 19 (Ne.symm h19)).trans L.y19
    y20 := (e 20 (Ne.symm h20)).trans L.y20, y21 := (e 21 (Ne.symm h21)).trans L.y21
    y22 := (e 22 (Ne.symm h22)).trans L.y22, y23 := (e 23 (Ne.symm h23)).trans L.y23
    y24 := (e 24 (Ne.symm h24)).trans L.y24
    V := by rw [e 18 (Ne.symm h18)]; exact L.V
    eo := by rw [e 18 (Ne.symm h18)]; exact L.eo }

/-- The step for a directive: from `bdf4` with `%` at `i`, back to the loop head further on. -/
def PDirStep (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (s : Sink) (acc fs : List Byte) (m : Nat) :
    Prop :=
  ∀ f₁, FAg f f₁ → ∀ i (y : Nat → BitVec 64) ν os' out, PLoop x s μ os fs acc m y ν os' i out → i < fs.length →
    fs.getD i 0 = 37 → y 15 = 37#64 →
    (∀ j (y' : Nat → BitVec 64) ν' os'' out' f₂, FAg f f₂ → i < j → PLoop x s μ os fs acc m y' ν' os'' j out' →
      Wp n ⟨&__fmt+0x94#64, y', f₂, ν', os''⟩) →
    Wp n ⟨&__fmt+0x5c#64, y, f₁, ν, os'⟩

/-- The main loop of `__fmt`, given the directive step. -/
theorem p_loop (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (s : Sink) (acc fs : List Byte) (m : Nat)
    (k : FmtKE n x f μ os s acc m (EOb μ fs (x 12))) (C : PCtx x s μ fs) (hD : PDirStep n x f μ os s acc fs m) :
    ∀ d i (y : Nat → BitVec 64) ν os' out f₁, FAg f f₁ → fs.length - i = d →
      PLoop x s μ os fs acc m y ν os' i out → Wp n ⟨&__fmt+0x94#64, y, f₁, ν, os'⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
  intro i y ν os' out f₁ hf hd L
  rcases Nat.eq_or_lt_of_le L.hi with h | hi
  · subst h; exact p_exit n x f₁ μ os s acc fs m (k.mono hf) C y ν os' out L
  have hy23 := L.y23; have hy21 := L.y21; have hy0 := L.y0
  obtain ⟨hb, hA, hR⟩ := C.byte L.so.1 L.F L.K (j := i) (by omega)
  rw [getD_append_zero] at hb
  have hnz : fs.getD i 0 ≠ 0 := C.nz _ (by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi)
  have hN' : ∀ j (y' : Nat → BitVec 64) ν' os'' out' f₂, FAg f f₂ → i < j →
      PLoop x s μ os fs acc m y' ν' os'' j out' → Wp n ⟨&__fmt+0x94#64, y', f₂, ν', os''⟩ :=
    fun j y' ν' os'' out' f₂ hf2 hj L' => ih (fs.length - j) (by omega) j y' ν' os'' out' f₂ hf2 rfl L'
  have hN := fun j y' ν' os'' out' => hN' j y' ν' os'' out' f₁ hf
  wp_step; wp_step
  rotate_left
  · rw [hy23]; exact ⟨hA, ⟨_, hb⟩, hR⟩
  rw [hy23, hb]; simp only [Option.getD_some]
  split
  rotate_left
  · rename_i h; exact absurd (by bv_decide) hnz
  have L' := L.upd (r := 15) (v := (fs.getD i 0).setWidth 64) (by decide) (by decide)
  by_cases h37 : fs.getD i 0 = 37
  · exact hD f₁ hf i _ ν os' out L' hi h37 (by reg_simp; rw [h37]; rfl) hN'
  · exact p_lit n x f₁ μ os s acc fs m C i _ ν os' out L' hi (by reg_simp) h37 hN

/-! ### Directive parsing -/

/-- Byte `j` of the format (`0` at the end) can be loaded. -/
def ByteAt (ν : Mem) (a : Addr) (fs : List Byte) (j : Nat) : Prop :=
  ν.load (a + BitVec.ofNat 64 j) 1 = some (fs.getD j 0) ∧ DataAddr (a + BitVec.ofNat 64 j) 1 ∧
    ν.readable (a + BitVec.ofNat 64 j) 1

theorem PLoop.bytes {x : Nat → BitVec 64} {s : Sink} {μ : Mem} {os0 : OS} {fs acc : List Byte} {m : Nat}
    {y : Nat → BitVec 64} {ν : Mem} {os : OS} {i : Nat} {out : List Byte} (C : PCtx x s μ fs)
    (L : PLoop x s μ os0 fs acc m y ν os i out) : ∀ j ≤ fs.length, ByteAt ν (x 11) fs j := fun j hj => by
  obtain ⟨hb, hA, hR⟩ := C.byte L.so.1 L.F L.K hj
  rw [getD_append_zero] at hb
  exact ⟨hb, hA, hR⟩

theorem getD_end {fs : List Byte} {q : Nat} (h : fs.length ≤ q) : fs.getD q 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem pflags_step {fs : List Byte} {q : Nat} (hq : q ≤ fs.length) (l z : Bool) :
    pflags (fs.drop q) l z = if fs.getD q 0 = 45 then pflags (fs.drop (q + 1)) true z
      else if fs.getD q 0 = 48 then pflags (fs.drop (q + 1)) l true else (l, z, fs.drop q) := by
  rcases Nat.eq_or_lt_of_le hq with rfl | hq
  · rw [getD_end (Nat.le_refl _)]; simp [pflags]
  · rw [drop_getD hq]; rfl

theorem pnum_step {fs : List Byte} {q : Nat} (hq : q ≤ fs.length) (v : Nat) :
    pnum (fs.drop q) v = if 48 ≤ (fs.getD q 0).toNat ∧ (fs.getD q 0).toNat ≤ 57 then
      pnum (fs.drop (q + 1)) (if v < 214748354 then v * 10 + ((fs.getD q 0).toNat - 48) else v)
      else (v, fs.drop q) := by
  rcases Nat.eq_or_lt_of_le hq with rfl | hq
  · rw [getD_end (Nat.le_refl _)]; simp [pnum]
  · rw [drop_getD hq]; rfl

abbrev bflag (b : Bool) : BitVec 64 := if b then 1#64 else 0#64

set_option maxHeartbeats 4000000 in
/-- The flag loop `be98`–`bea8`. -/
theorem p_flags (n : Nat) (x f : Nat → BitVec 64) (fs : List Byte) (ν : Mem) (os : OS)
    (hB : ∀ j ≤ fs.length, ByteAt ν (x 11) fs j) (T : Bool × Bool × List Byte) (y0 : Nat → BitVec 64)
    (hQ : ∀ q l z (y : Nat → BitVec 64), q ≤ fs.length → Clobbers y0 y [11, 12, 13, 15] →
      y 13 = (fs.getD q 0).setWidth 64 → y 15 = x 11 + BitVec.ofNat 64 q → y 11 = bflag l → y 12 = bflag z →
      T = (l, z, fs.drop q) → Wp n ⟨&__fmt+0x114#64, y, f, ν, os⟩) :
    ∀ d q l z (y : Nat → BitVec 64), fs.length - q = d → q ≤ fs.length → Clobbers y0 y [11, 12, 13, 15] →
      y 0 = 0 → y 14 = 45#64 → y 22 = 48#64 → y 15 = x 11 + BitVec.ofNat 64 q → y 11 = bflag l →
      y 12 = bflag z → pflags (fs.drop q) l z = T → Wp n ⟨&__fmt+0x100#64, y, f, ν, os⟩
  | d, q, l, z, y, hd, hq, hy, hy0, hy14, hy22, hy15, hy11, hy12, hT => by
    obtain ⟨hb, hA, hR⟩ := hB q hq
    wp_step
    rotate_left
    · rw [hy15]; exact ⟨hA, ⟨_, hb⟩, hR⟩
    rw [hy15, hb]; simp only [Option.getD_some]
    rw [pflags_step hq] at hT
    wp_step
    split
    · -- not '-'
      rename_i h45
      have h45' : fs.getD q 0 ≠ 45 := fun e => h45 (by bv_decide)
      rw [if_neg h45'] at hT
      wp_step
      split
      · rename_i h48
        have h48' : fs.getD q 0 ≠ 48 := fun e => h48 (by bv_decide)
        rw [if_neg h48'] at hT
        exact hQ q l z _ hq (hy.trans (by clobbers)) (by simp) (by simpa using hy15) (by simpa using hy11)
          (by simpa using hy12) hT.symm
      · rename_i h48
        have h48' : fs.getD q 0 = 48 := by
          bv_decide
        rw [if_pos h48'] at hT
        have hq' : q < fs.length := by
          rcases Nat.lt_or_ge q fs.length with h | h
          · exact h
          · rw [getD_end h] at h48'; exact absurd h48' (by decide)
        wp_step; wp_step
        exact p_flags n x f fs ν os hB T y0 hQ (fs.length - (q + 1)) (q + 1) l true _ rfl (by omega)
          (hy.trans (by clobbers)) (by simpa using hy0) (by simpa using hy14) (by simpa using hy22)
          (by simp [hy15, add_ofNat_add_one]) (by simpa using hy11) (by simp) hT
    · rename_i h45
      have h45' : fs.getD q 0 = 45 := by
        bv_decide
      rw [if_pos h45'] at hT
      have hq' : q < fs.length := by
        rcases Nat.lt_or_ge q fs.length with h | h
        · exact h
        · rw [getD_end h] at h45'; exact absurd h45' (by decide)
      wp_step; wp_step; wp_step
      exact p_flags n x f fs ν os hB T y0 hQ (fs.length - (q + 1)) (q + 1) true z _ rfl (by omega)
        (hy.trans (by clobbers)) (by simpa using hy0) (by simpa using hy14) (by simpa using hy22)
        (by simp [hy15, add_ofNat_add_one]) (by simp) (by simpa using hy12) hT
  termination_by d _ => d
  decreasing_by all_goals omega

abbrev IsDig (b : Byte) : Prop := 48 ≤ b.toNat ∧ b.toNat ≤ 57

theorem num_acc_nat (v : Nat) (b : BitVec 8) (hv : v ≤ 214748353) (hd : 48 ≤ b.toNat ∧ b.toNat ≤ 57) :
    BitVec.ofNat 64 (v*10 + (b.toNat-48)) = BitVec.ofNat 64 v * 10#64 + (b.setWidth 64 - 48#64) := by
  bv_omega

theorem num_acc_bv (w : BitVec 64) (b : BitVec 8) (hv : w ≤ 214748353#64) (hd : 48#8 ≤ b ∧ b ≤ 57#8) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (b.setWidth 64 - 48#64) + BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64
        (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 w <<< 2#5)) +
          BitVec.extractLsb' 0 32 w)) <<< 1#5))) = w * 10#64 + (b.setWidth 64 - 48#64) := by
  bv_decide

theorem num_slt (v : Nat) (hv : v ≤ 2147483539) :
    (214748353#64).slt (BitVec.ofNat 64 v) = true ↔ 214748354 ≤ v := by
  have : BitVec.ofNat 64 v ≤ 2147483539#64 := by bv_omega
  have e : (214748353#64).slt (BitVec.ofNat 64 v) = true ↔ 214748353#64 < BitVec.ofNat 64 v := by
    constructor <;> intro h <;> bv_decide
  rw [e]; bv_omega

theorem isDig_bv (b : Byte) : IsDig b ↔ (48#8 ≤ b ∧ b ≤ 57#8) := by
  simp only [IsDig, BitVec.le_def]; rfl

theorem dig_cond (b : Byte) :
    (¬ 9#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.setWidth 64 b + 18446744073709551568#64)) &&&
      255#64) ↔ IsDig b := by
  rw [isDig_bv]; constructor <;> intro h <;> bv_decide

theorem dig_sub (b : Byte) (h : IsDig b) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.setWidth 64 b + 18446744073709551568#64)) =
      BitVec.setWidth 64 b - 48#64 := by
  rw [isDig_bv] at h; bv_decide

theorem num_acc (v : Nat) (b : Byte) (hv : v ≤ 214748353) (hd : IsDig b) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (b.setWidth 64 - 48#64) + BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64
        (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 v) <<< 2#5)) +
          BitVec.extractLsb' 0 32 (BitVec.ofNat 64 v))) <<< 1#5))) =
      BitVec.ofNat 64 (v*10 + (b.toNat-48)) := by
  rw [num_acc_nat v b hv hd]
  exact num_acc_bv _ b (by bv_omega) (by constructor <;> bv_omega)

set_option maxHeartbeats 4000000 in
/-- The width digit loop `bedc`–`bf00`. -/
theorem p_wnum (n : Nat) (x f : Nat → BitVec 64) (fs : List Byte) (ν : Mem) (os : OS)
    (hB : ∀ j ≤ fs.length, ByteAt ν (x 11) fs j) (T : Nat × List Byte) (y0 : Nat → BitVec 64)
    (hQ : ∀ q v (y : Nat → BitVec 64), q ≤ fs.length → Clobbers y0 y [11, 12, 13, 14, 15] →
      y 13 = (fs.getD q 0).setWidth 64 → y 15 = x 11 + BitVec.ofNat 64 q → y 12 = BitVec.ofNat 64 v →
      v ≤ 2147483539 → T = (v, fs.drop q) → Wp n ⟨&__fmt+0x16c#64, y, f, ν, os⟩) :
    ∀ d q v (y : Nat → BitVec 64), fs.length - q = d → q < fs.length → IsDig (fs.getD q 0) →
      Clobbers y0 y [11, 12, 13, 14, 15] → y 0 = 0 → y 10 = 9#64 → y 24 = 0xcccccc1#64 →
      y 15 = x 11 + BitVec.ofNat 64 q → y 14 = (fs.getD q 0).setWidth 64 - 48#64 → y 12 = BitVec.ofNat 64 v →
      v ≤ 2147483539 → pnum (fs.drop q) v = T → Wp n ⟨&__fmt+0x144#64, y, f, ν, os⟩
  | d, q, v, y, hd, hq, hdig, hy, hy0, hy10, hy24, hy15, hy14, hy12, hv, hT => by
    rw [pnum_step (Nat.le_of_lt hq), if_pos hdig] at hT
    have tail : ∀ v' (y' : Nat → BitVec 64), Clobbers y0 y' [11, 12, 13, 14, 15] → y' 0 = 0 →
        y' 10 = 9#64 → y' 24 = 0xcccccc1#64 → y' 15 = x 11 + BitVec.ofNat 64 q →
        y' 12 = BitVec.ofNat 64 v' → v' ≤ 2147483539 → pnum (fs.drop (q + 1)) v' = T →
        Wp n ⟨&__fmt+0x158#64, y', f, ν, os⟩ := by
      intro v' y' hy' hy0' hy10' hy24' hy15' hy12' hv' hT'
      obtain ⟨hb, hA, hR⟩ := hB (q + 1) (by omega)
      wp_step
      rotate_left
      · rw [hy15', add_ofNat_add_one]; exact ⟨hA, ⟨_, hb⟩, hR⟩
      rw [hy15', add_ofNat_add_one, hb]; simp only [Option.getD_some]
      wp_step; wp_step; wp_step; wp_step
      rw [pnum_step (by omega)] at hT'
      split
      · rename_i hc
        have hd' : IsDig (fs.getD (q + 1) 0) := (dig_cond _).1 hc
        rw [if_pos hd'] at hT'
        exact p_wnum n x f fs ν os hB T y0 hQ (fs.length - (q + 1)) (q + 1) v' _ rfl
          (by rcases Nat.lt_or_ge (q + 1) fs.length with h | h
              · exact h
              · rw [getD_end h] at hd'; exact absurd hd' (by decide))
          hd' (hy'.trans (by clobbers)) (by simpa using hy0') (by simpa using hy10') (by simpa using hy24')
          (by simp [hy15', add_ofNat_add_one])
          (by simp only [updX]; simp; exact dig_sub _ hd')
          (by simpa using hy12') hv' (by rw [pnum_step (by omega), if_pos hd']; exact hT')
      · rename_i hc
        have hd' : ¬ IsDig (fs.getD (q + 1) 0) := by
          intro h; exact hc ((dig_cond _).2 h)
        rw [if_neg hd'] at hT'
        exact hQ (q + 1) v' _ (by omega) (hy'.trans (by clobbers)) (by simp)
          (by simp [hy15', add_ofNat_add_one]) (by simpa using hy12') hv' hT'.symm
    wp_step
    split
    · rename_i h
      rw [hy12, num_slt v hv] at h
      rw [if_neg (by omega)] at hT
      exact tail v y hy hy0 hy10 hy24 hy15 hy12 hv hT
    · rename_i h
      rw [hy12, num_slt v hv] at h
      rw [if_pos (by omega)] at hT
      wp_step; wp_step; wp_step; wp_step
      refine tail _ _ (hy.trans (by clobbers)) (by simpa using hy0) (by simpa using hy10)
        (by simpa using hy24) (by simpa using hy15) ?_ (by omega) hT
      simp only [updX]; simp only [show (12:Nat) ≠ 13 from by decide, if_false]
      rw [hy12, hy14]; exact num_acc v _ (by omega) hdig
  termination_by d _ => d
  decreasing_by all_goals omega


set_option maxHeartbeats 4000000 in
/-- The precision digit loop `bfb4`–`bfd8`. -/
theorem p_pnum (n : Nat) (x f : Nat → BitVec 64) (fs : List Byte) (ν : Mem) (os : OS)
    (hB : ∀ j ≤ fs.length, ByteAt ν (x 11) fs j) (T : Nat × List Byte) (y0 : Nat → BitVec 64)
    (hQ : ∀ q v (y : Nat → BitVec 64), q ≤ fs.length → Clobbers y0 y [11, 12, 13, 14, 25] →
      y 13 = (fs.getD q 0).setWidth 64 → y 25 = x 11 + BitVec.ofNat 64 q → y 12 = BitVec.ofNat 64 v →
      v ≤ 2147483539 → T = (v, fs.drop q) → Wp n ⟨&__fmt+0x244#64, y, f, ν, os⟩) :
    ∀ d q v (y : Nat → BitVec 64), fs.length - q = d → q < fs.length → IsDig (fs.getD q 0) →
      Clobbers y0 y [11, 12, 13, 14, 25] → y 0 = 0 → y 17 = 9#64 → y 16 = 0xcccccc1#64 →
      y 25 = x 11 + BitVec.ofNat 64 q → y 14 = (fs.getD q 0).setWidth 64 - 48#64 → y 12 = BitVec.ofNat 64 v →
      v ≤ 2147483539 → pnum (fs.drop q) v = T → Wp n ⟨&__fmt+0x21c#64, y, f, ν, os⟩
  | d, q, v, y, hd, hq, hdig, hy, hy0, hy17, hy16, hy25, hy14, hy12, hv, hT => by
    rw [pnum_step (Nat.le_of_lt hq), if_pos hdig] at hT
    have tail : ∀ v' (y' : Nat → BitVec 64), Clobbers y0 y' [11, 12, 13, 14, 25] → y' 0 = 0 →
        y' 17 = 9#64 → y' 16 = 0xcccccc1#64 → y' 25 = x 11 + BitVec.ofNat 64 q →
        y' 12 = BitVec.ofNat 64 v' → v' ≤ 2147483539 → pnum (fs.drop (q + 1)) v' = T →
        Wp n ⟨&__fmt+0x230#64, y', f, ν, os⟩ := by
      intro v' y' hy' hy0' hy17' hy16' hy25' hy12' hv' hT'
      obtain ⟨hb, hA, hR⟩ := hB (q + 1) (by omega)
      wp_step
      rotate_left
      · rw [hy25', add_ofNat_add_one]; exact ⟨hA, ⟨_, hb⟩, hR⟩
      rw [hy25', add_ofNat_add_one, hb]; simp only [Option.getD_some]
      wp_step; wp_step; wp_step; wp_step
      rw [pnum_step (by omega)] at hT'
      split
      · rename_i hc
        have hd' : IsDig (fs.getD (q + 1) 0) := (dig_cond _).1 hc
        rw [if_pos hd'] at hT'
        exact p_pnum n x f fs ν os hB T y0 hQ (fs.length - (q + 1)) (q + 1) v' _ rfl
          (by rcases Nat.lt_or_ge (q + 1) fs.length with h | h
              · exact h
              · rw [getD_end h] at hd'; exact absurd hd' (by decide))
          hd' (hy'.trans (by clobbers)) (by simpa using hy0') (by simpa using hy17') (by simpa using hy16')
          (by simp [hy25', add_ofNat_add_one])
          (by simp only [updX]; simp; exact dig_sub _ hd')
          (by simpa using hy12') hv' (by rw [pnum_step (by omega), if_pos hd']; exact hT')
      · rename_i hc
        have hd' : ¬ IsDig (fs.getD (q + 1) 0) := by
          intro h; exact hc ((dig_cond _).2 h)
        rw [if_neg hd'] at hT'
        exact hQ (q + 1) v' _ (by omega) (hy'.trans (by clobbers)) (by simp)
          (by simp [hy25', add_ofNat_add_one]) (by simpa using hy12') hv' hT'.symm
    wp_step
    split
    · rename_i h
      rw [hy12, num_slt v hv] at h
      rw [if_neg (by omega)] at hT
      exact tail v y hy hy0 hy17 hy16 hy25 hy12 hv hT
    · rename_i h
      rw [hy12, num_slt v hv] at h
      rw [if_pos (by omega)] at hT
      wp_step; wp_step; wp_step; wp_step
      refine tail _ _ (hy.trans (by clobbers)) (by simpa using hy0) (by simpa using hy17)
        (by simpa using hy16) (by simpa using hy25) ?_ (by omega) hT
      simp only [updX]; simp only [show (12:Nat) ≠ 13 from by decide, if_false]
      rw [hy12, hy14]; exact num_acc v _ (by omega) hdig
  termination_by d _ => d
  decreasing_by all_goals omega

end JuicySteak.Image
