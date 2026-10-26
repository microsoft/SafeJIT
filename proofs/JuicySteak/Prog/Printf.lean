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

end JuicySteak.Image
