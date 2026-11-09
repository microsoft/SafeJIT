import JuicySteak.Sep.FmtE

/-! # Separation-logic `__fmt`: the format-string interpreter

`__fmt(o, fmt, ap)` walks the format string and dispatches to `out`, `fmt_int`, `field`
and `fmt_e`. Its specification is phrased in terms of an abstract parser (`parseDir`) that
mirrors the C code of `fmt.c` on the bytes of the format string, the argument words `args`
(stored at `ap`), and the list `ss` of the strings that the `%s` directives read, in order.
`FmtS fs args ss m` says the format `fs` emits at most `m` bytes. -/

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

set_option linter.unusedSectionVars false

/-! ## The directive parser -/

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

/-- The width: `*` or a number. -/
def pw (t : List Byte) : Bool × Nat × List Byte :=
  match (pflags t false false).2.2 with
  | c :: r => if c = 42 then (true, 0, r) else (false, pnum (c :: r) 0)
  | [] => (false, 0, [])

/-- A parsed directive (the bytes after `%`). -/
structure Dir where
  /-- `*` width (else `wlit`). -/
  wstar : Bool
  wlit : Nat
  prec : Option (Option Nat)
  len : Nat
  /-- The conversion character, `0` at the end of the string. -/
  conv : Byte
  rest : List Byte

def parseDir (t : List Byte) : Dir :=
  let w := pw t
  let p := pprec w.2.2
  let l := plen p.2
  match l.2 with
  | c :: r => ⟨w.1, w.2.1, p.1, l.1, c, r⟩
  | [] => ⟨w.1, w.2.1, p.1, l.1, 0, []⟩

namespace Dir

/-- Conversions that read an integer argument. -/
def isInt (d : Dir) : Bool := d.conv = 100 || d.conv = 105 || d.conv = 117 || d.conv = 120 || d.conv = 88

/-- Conversions that read an argument. -/
def hasArg (d : Dir) : Bool := d.isInt || d.conv = 99 || d.conv = 115 || d.conv = 101 || d.conv = 69

/-- The number of argument slots read: `*` width, `*` precision, the value. -/
def nargs (d : Dir) : Nat :=
  (if d.wstar then 1 else 0) + (if d.prec = some none then 1 else 0) + (if d.hasArg then 1 else 0)

/-- The slot of the value argument. -/
def valSlot (d : Dir) : Nat := (if d.wstar then 1 else 0) + (if d.prec = some none then 1 else 0)

/-- The low word of argument `i`. -/
def argW (args : List (BitVec 64)) (i : Nat) : BitVec 32 := (args.getD i 0).extractLsb' 0 32

/-- The width stored into the spec. -/
def widthA (d : Dir) (args : List (BitVec 64)) : BitVec 64 :=
  if d.wstar then
    let w := argW args 0
    BitVec.signExtend 64 (if w.slt 0 then (if w = 0x80000000#32 then 0x7fffffff#32 else -w) else w)
  else BitVec.ofNat 64 d.wlit

/-- The precision stored into the spec (`-1` if none). -/
def precVA (d : Dir) (args : List (BitVec 64)) : BitVec 32 :=
  match d.prec with
  | none => 0xffffffff#32
  | some none => let p := argW args (if d.wstar then 1 else 0); if p.slt 0 then 0xffffffff#32 else p
  | some (some v) => BitVec.ofNat 32 v

end Dir

/-! ## Format specifications -/

/-- A string read by a `%s` directive: `bs` (NUL-free) and a NUL at `a`. -/
structure StrR where
  a : Addr
  dq : DFrac
  p : Perm
  bs : List Byte

/-- The `%s` strings. -/
def strsAt : List StrR → IP
  | [] => iprop(emp)
  | s :: t => iprop(bytesQ s.a s.dq s.p (s.bs ++ [0]) ∗ strsAt t)

/-- The argument words `args` at `ap`. -/
def argsAt (ap : Addr) (dq : DFrac) (p : Perm) : List (BitVec 64) → IP
  | [] => iprop(emp)
  | v :: t => iprop(ptsN ap dq p 8 v ∗ argsAt (ap + 8) dq p t)

/-- The directive `%t` with arguments `args` reads the strings `ss` and emits at most `b` bytes. -/
def DirS (t : List Byte) (args : List (BitVec 64)) (ss : List StrR) (b : Nat) : Prop :=
  let d := parseDir t
  let w := d.widthA args
  let p := d.precVA args
  d.nargs ≤ args.length ∧
  (d.isInt → intMax w p ≤ b) ∧
  (d.conv = 99 → max w.toNat 1 ≤ b) ∧
  (d.conv = 115 → (args.getD d.valSlot 0 = 0 → ss = [] ∧ max w.toNat 6 ≤ b) ∧
    (args.getD d.valSlot 0 ≠ 0 → ∃ s, ss = [s] ∧ s.a = args.getD d.valSlot 0 ∧ s.p.r = true ∧ 0 ∉ s.bs ∧
      max w.toNat s.bs.length ≤ b)) ∧
  (d.conv ≠ 115 → ss = []) ∧
  ((d.conv = 101 ∨ d.conv = 69) → eMax w p ≤ b) ∧
  (d.conv = 37 → 1 ≤ b) ∧
  (¬ d.hasArg → d.conv ≠ 37 → 1 + t.length - d.rest.length ≤ b)

/-- The format `fs` with arguments `args`, reading the strings `ss`, emits at most `m` bytes. -/
inductive FmtS : List Byte → List (BitVec 64) → List StrR → Nat → Prop
  | nil (args : List (BitVec 64)) : FmtS [] args [] 0
  | lit (c : Byte) (t : List Byte) (args : List (BitVec 64)) (ss : List StrR) (m : Nat) : c ≠ 37 →
      FmtS t args ss m → FmtS (c :: t) args ss (m + 1)
  | dir (t : List Byte) (args : List (BitVec 64)) (s1 ss : List StrR) (b m : Nat) : DirS t args s1 b →
      FmtS (parseDir t).rest (args.drop (parseDir t).nargs) ss m → FmtS (37 :: t) args (s1 ++ ss) (b + m)

/-- The format `fs` with arguments `args` reaches a lowercase `%e` of a finite double. -/
inductive EObA : List Byte → List (BitVec 64) → Prop
  | lit (c : Byte) (t : List Byte) (args : List (BitVec 64)) : c ≠ 37 → EObA t args → EObA (c :: t) args
  | dir (t : List Byte) (args : List (BitVec 64)) :
      EObA (parseDir t).rest (args.drop (parseDir t).nargs) → EObA (37 :: t) args
  | here (t : List Byte) (args : List (BitVec 64)) : (parseDir t).conv = 101 →
      args.getD (parseDir t).valSlot 0 >>> 52#6 &&& 2047#64 ≠ 2047#64 → EObA (37 :: t) args

/-- FP registers that agree except `fa0` (`%e` loads its argument there). -/
def FAg (f f' : Nat → BitVec 64) : Prop := ∀ r, r ≠ 10 → f' r = f r

/-! ## Read-only data -/

/-- A jump table: the words `g 0`, …, `g (n - 1)`. -/
def tblB (g : Nat → BitVec 32) : Nat → List Byte
  | 0 => []
  | n + 1 => tblB g n ++ bytesOf 4 (g n)

/-- Jump-table targets, indexed by the conversion byte `c` (`c - 69 < 52`). -/
def tgt0 (c : Byte) : BitVec 32 :=
  if c = 69 ∨ c = 101 then &__fmt+0x4f4#32 else if c = 99 then &__fmt+0x5f8#32
  else if c = 115 then &__fmt+0x58c#32 else if c = 88 ∨ c = 117 ∨ c = 120 then &__fmt+0x3ac#32
  else if c = 105 then &__fmt+0x650#32 else &__fmt+0x2c8#32

def tgtH (c : Byte) : BitVec 32 :=
  if c = 69 ∨ c = 101 then &__fmt+0x4f4#32 else if c = 99 then &__fmt+0x5f8#32
  else if c = 115 then &__fmt+0x58c#32 else if c = 88 ∨ c = 117 ∨ c = 120 then &__fmt+0x4d4#32
  else if c = 105 then &__fmt+0x528#32 else &__fmt+0x2c8#32

def tgtL (c : Byte) : BitVec 32 :=
  if c = 69 ∨ c = 101 then &__fmt+0x4f4#32 else if c = 99 then &__fmt+0x5f8#32
  else if c = 115 then &__fmt+0x58c#32 else if c = 88 ∨ c = 117 ∨ c = 120 then &__fmt+0x518#32
  else if c = 105 then &__fmt+0x3ec#32 else &__fmt+0x2c8#32

/-- The `.rodata` that `__fmt` and its callees read. -/
abbrev fmtRo (pm : Perm) : IP :=
  iprop(bytesQ &fr+0x100#64 .discard pm (tblB (fun k => tgt0 (BitVec.ofNat 8 (k + 69))) 52) ∗
    bytesQ &rodata+0x23d8#64 .discard pm (tblB (fun k => tgtH (BitVec.ofNat 8 (k + 69))) 52) ∗
    bytesQ &rodata+0x24a8#64 .discard pm (tblB (fun k => tgtL (BitVec.ofNat 8 (k + 69))) 52) ∗
    bytesQ &"%"#64 .discard pm [37] ∗ bytesQ &"    %4x:  %08x  "+0x10#64 .discard pm [0] ∗
    bytesQ &"(null)"#64 .discard pm [40, 110, 117, 108, 108, 41, 0] ∗
    (∃ du dl : List Byte, ⌜du.length = 16 ∧ dl.length = 16⌝ ∗
      bytesQ &"0123456789ABCDEF"#64 .discard pm du ∗ bytesQ &"0123456789abcdef"#64 .discard pm dl) ∗
    bytesQ &"-"#64 .discard pm [45] ∗ bytesQ &"."#64 .discard pm [46] ∗ eStrs pm)

/-! ## `__fmt`'s frame -/

/-- `__fmt`'s saved registers at `sp + 40` … `sp + 120` (`sp = x 2 - 128`). -/
abbrev fFrame (x : Nat → BitVec 64) : IP :=
  iprop(ptsN (x 2 - 128 + 40) (.own 1) rwPerm 8 (x 25) ∗ ptsN (x 2 - 128 + 48) (.own 1) rwPerm 8 (x 24) ∗
    ptsN (x 2 - 128 + 56) (.own 1) rwPerm 8 (x 23) ∗ ptsN (x 2 - 128 + 64) (.own 1) rwPerm 8 (x 22) ∗
    ptsN (x 2 - 128 + 72) (.own 1) rwPerm 8 (x 21) ∗ ptsN (x 2 - 128 + 80) (.own 1) rwPerm 8 (x 20) ∗
    ptsN (x 2 - 128 + 88) (.own 1) rwPerm 8 (x 19) ∗ ptsN (x 2 - 128 + 96) (.own 1) rwPerm 8 (x 18) ∗
    ptsN (x 2 - 128 + 104) (.own 1) rwPerm 8 (x 9) ∗ ptsN (x 2 - 128 + 112) (.own 1) rwPerm 8 (x 8) ∗
    ptsN (x 2 - 128 + 120) (.own 1) rwPerm 8 (x 1))

/-- The registers `__fmt`'s body may change (before restoring them). -/
abbrev fClob : List Nat := 1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: 22 :: 23 :: 24 :: 25 :: callerSaved

/-- The loop registers at `be2c`: `i` format bytes and `k` arguments consumed. -/
def FRegs (x y : Nat → BitVec 64) (i k : Nat) : Prop :=
  Clobbers x y fClob ∧ y 2 = x 2 - 128 ∧ y 9 = x 10 ∧ y 18 = x 12 + BitVec.ofNat 64 (8 * k) ∧
    y 19 = 1#64 ∧ y 20 = 0xffffffffffffffff#64 ∧ y 21 = 37#64 ∧ y 22 = 48#64 ∧
    y 23 = x 11 + BitVec.ofNat 64 i ∧ y 24 = 0xcccccc1#64

section fmtk
variable (x f : Nat → BitVec 64) (os : OS) (acc : List Byte) (r m : Nat) (dqf : DFrac) (pf : Perm)
  (fs : List Byte) (dqa : DFrac) (pa : Perm) (args : List (BitVec 64)) (ss : List StrR) (Φ : Byte → IP)

/-- The continuation of `__fmt`. -/
abbrev fmtK : IP :=
  iprop(∀ os' x' f' out, ⌜Clobbers x x' callerSaved ∧ FAg f f' ∧ SameFds os os' ∧ out.length ≤ m ∧
      (EObA fs args → (101#8 : Byte) ∈ out)⌝ -∗
    slots (x 2 - 1200) 150 -∗ osIs os' -∗ sinkAt os' (x 10) (acc ++ out) (r - out.length) -∗
    bytesQ (x 11) dqf pf (fs ++ [0]) -∗ argsAt (x 12) dqa pa args -∗ strsAt ss -∗ bnAt eBn -∗
    anyBytes eDig 780 -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

/-- What the loop of `__fmt` passes around unchanged. -/
abbrev fKeep : IP :=
  iprop(fFrame x ∗ slots (x 2 - 1200) 134 ∗ bytesQ (x 11) dqf pf (fs ++ [0]) ∗ argsAt (x 12) dqa pa args ∗
    strsAt ss ∗ bnAt eBn ∗ anyBytes eDig 780 ∗ fmtK x f os acc r m dqf pf fs dqa pa args ss Φ)

/-- The loop state of `__fmt` at `&__fmt+0x94`: `i` format bytes, `k` arguments and `js` strings
consumed, `out` emitted, FP registers `g`. -/
abbrev fLoop (i k js : Nat) (out : List Byte) (y g : Nat → BitVec 64) (os' : OS) : IP :=
  iprop(⌜FRegs x y i k ∧ FAg f g ∧ SameFds os os' ∧ i ≤ fs.length ∧ k ≤ args.length ∧ js ≤ ss.length ∧
      (∃ mr, FmtS (fs.drop i) (args.drop k) (ss.drop js) mr ∧ out.length + mr ≤ m) ∧
      ((101#8 : Byte) ∈ out ∨ EObA (fs.drop i) (args.drop k) ∨ ¬ EObA fs args)⌝ ∗
    slots (x 2 - 128) 5 ∗ osIs os' ∗ sinkAt os' (x 10) (acc ++ out) (r - out.length) ∗
    fKeep x f os acc r m dqf pf fs dqa pa args ss Φ)

end fmtk

theorem fFrame_close (x : Nat → BitVec 64) : fFrame x ⊢ slots (x 2 - 88) 11 := by
  iintro ⟨H25, H24, H23, H22, H21, H20, H19, H18, H9, H8, Hra⟩
  simp only [slots]
  isplitl [H25]; · iexists _; rw [show x 2 - 88 = x 2 - 128 + 40 by bv_omega]; iexact H25
  isplitl [H24]; · iexists _; rw [show x 2 - 88 + 8 = x 2 - 128 + 48 by bv_omega]; iexact H24
  isplitl [H23]; · iexists _; rw [show x 2 - 88 + 8 + 8 = x 2 - 128 + 56 by bv_omega]; iexact H23
  isplitl [H22]; · iexists _; rw [show x 2 - 88 + 8 + 8 + 8 = x 2 - 128 + 64 by bv_omega]; iexact H22
  isplitl [H21]; · iexists _; rw [show x 2 - 88 + 8 + 8 + 8 + 8 = x 2 - 128 + 72 by bv_omega]; iexact H21
  isplitl [H20]; · iexists _; rw [show x 2 - 88 + 8 + 8 + 8 + 8 + 8 = x 2 - 128 + 80 by bv_omega]; iexact H20
  isplitl [H19]; · iexists _; rw [show x 2 - 88 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 128 + 88 by bv_omega]; iexact H19
  isplitl [H18]; · iexists _; rw [show x 2 - 88 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 128 + 96 by bv_omega]; iexact H18
  isplitl [H9]; · iexists _; rw [show x 2 - 88 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 128 + 104 by bv_omega]; iexact H9
  isplitl [H8]; · iexists _; rw [show x 2 - 88 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 128 + 112 by bv_omega]; iexact H8
  isplitl [Hra]; · iexists _; rw [show x 2 - 88 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 128 + 120 by bv_omega]; iexact Hra
  iempintro

theorem f_slots (x : Nat → BitVec 64) :
    slots (x 2 - 1200) 134 ∗ slots (x 2 - 128) 5 ∗ slots (x 2 - 88) 11 ⊢ slots (x 2 - 1200) 150 := by
  iintro ⟨HL, H5, H11⟩
  iapply (slots_split (a := x 2 - 1200) (b := x 2 - 128) 134 16 (by bv_omega)).2
  isplitl [HL]; · iexact HL
  iapply (slots_split (a := x 2 - 128) (b := x 2 - 88) 5 11 (by bv_omega)).2
  isplitl [H5]; · iexact H5
  iexact H11

theorem FmtS.nil_inv {args : List (BitVec 64)} {ss : List StrR} {m : Nat} (h : FmtS [] args ss m) :
    ss = [] ∧ m = 0 := by
  cases h; exact ⟨rfl, rfl⟩

theorem EObA.not_nil {args : List (BitVec 64)} : ¬ EObA [] args := fun h => by cases h

omit G in
/-- Skipping `n` literal bytes of a format. -/
theorem FmtS.skip {args : List (BitVec 64)} {ss : List StrR} :
    ∀ (n : Nat) (t : List Byte) (mr : Nat), n ≤ t.length → (∀ j, j < n → t.getD j 0 ≠ 37) →
      FmtS t args ss mr → n ≤ mr ∧ FmtS (t.drop n) args ss (mr - n)
  | 0, t, mr, _, _, h => ⟨Nat.zero_le _, by simpa using h⟩
  | n + 1, [], _, hn, _, _ => absurd hn (by simp)
  | n + 1, c :: t, mr, hn, hc, h => by
    have h37 : c ≠ 37 := by simpa using hc 0 (by omega)
    cases h with
    | lit _ _ _ _ m' _ h' =>
      have := FmtS.skip n t m' (by simp at hn; omega) (fun j hj => by simpa using hc (j + 1) (by omega)) h'
      exact ⟨by omega, by simpa [show m' + 1 - (n + 1) = m' - n by omega] using this.2⟩
    | dir => exact absurd rfl h37

omit G in
theorem EObA.skip {args : List (BitVec 64)} :
    ∀ (n : Nat) (t : List Byte), (∀ j, j < n → t.getD j 0 ≠ 37) → EObA t args → EObA (t.drop n) args
  | 0, t, _, h => by simpa using h
  | n + 1, [], _, h => by cases h
  | n + 1, c :: t, hc, h => by
    have h37 : c ≠ 37 := by simpa using hc 0 (by omega)
    cases h with
    | lit _ _ _ _ h' => simpa using EObA.skip n t (fun j hj => by simpa using hc (j + 1) (by omega)) h'
    | dir => exact absurd rfl h37
    | here => exact absurd rfl h37

section floop
variable {x f : Nat → BitVec 64} {os : OS} {acc : List Byte} {r m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {dqa : DFrac} {pa : Perm} {args : List (BitVec 64)} {ss : List StrR} {Φ : Byte → IP}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `be2c` at the end of the format: restore and return. -/
theorem f_exit (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hpf : pf.r = true) :
    ⊢ textCode -∗ ∀ k js out y g os', fLoop x f os acc r m dqf pf fs dqa pa args ss Φ fs.length k js out y g os' -∗
      WP (AExpr.run ⟨&__fmt+0x94#64, y, g⟩) {{ Φ }} := by
  iintro #Hc %k %js %out %y %g %os' ⟨%⟨⟨hy, h2, h9, h18, h19, h20, h21, h22, h23, h24⟩, hg, hs, hi, hk, hj,
    ⟨mr, hV, hm⟩, heo⟩, HS5, Hos, Hk, ⟨H25, H24, H23, H22, H21, H20, H19, H18, H9, H8, Hra⟩, HL, HB, HA, HSs,
    Hbn, Hd, K⟩
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  ihave ⟨Hb, Hw⟩ := bytesQ_read (fs ++ [0]) fs.length (x 11) (by simp) $$ HB
  sl_step Hc with Hb
  ihave HB := Hw $$ Hb
  rw [cstr_getD_len]
  sl_step Hc
  rw [if_neg (by decide)]
  sl_step Hc with Hra
  sl_step Hc with H8
  sl_step Hc with H9
  sl_step Hc with H18
  sl_step Hc with H19
  sl_step Hc with H20
  sl_step Hc with H21
  sl_step Hc with H22
  sl_step Hc with H23
  sl_step Hc with H24
  sl_step Hc with H25
  sl_step Hc; sl_step Hc
  rw [List.drop_length] at hV heo
  obtain ⟨-, rfl⟩ := hV.nil_inv
  iapply K $$ %os' %_ %g %out [] [HL HS5 H25 H24 H23 H22 H21 H20 H19 H18 H9 H8 Hra] Hos Hk HB HA HSs Hbn Hd
  · ipureintro
    refine ⟨?_, hg, hs, by omega, fun hE => ?_⟩
    · intro j hj
      by_cases hj' : j ∈ fClob
      · simp only [fClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj hj'
        rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
        all_goals first
          | (exfalso; omega)
          | (simp (disch := decide) only [updX_same, updX_ne]; done)
          | (simp (disch := decide) only [updX_same, updX_ne]; rw [h2]; bv_omega)
      · simp only [fClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj'
        simp (disch := omega) only [updX_ne]
        exact hy j (by simp only [fClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or]; omega)
    · rcases heo with h | h | h
      · exact h
      · exact absurd h EObA.not_nil
      · exact absurd hE h
  · iapply f_slots
    isplitl [HL]; · iexact HL
    isplitl [HS5]; · iexact HS5
    iapply fFrame_close
    unfold fFrame
    isplitl [H25]; · iexact H25
    isplitl [H24]; · iexact H24
    isplitl [H23]; · iexact H23
    isplitl [H22]; · iexact H22
    isplitl [H21]; · iexact H21
    isplitl [H20]; · iexact H20
    isplitl [H19]; · iexact H19
    isplitl [H18]; · iexact H18
    isplitl [H9]; · iexact H9
    isplitl [H8]; · iexact H8
    iexact Hra

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The literal scan `be08`: `n` literal bytes after `i` seen. -/
theorem f_scan {g : Nat → BitVec 64} (z : Nat → BitVec 64) (i : Nat) (hz0 : z 0 = 0) (hz21 : z 21 = 37#64)
    (hz23 : z 23 = x 11 + BitVec.ofNat 64 i) (h0 : 0 ∉ fs) (hpf : pf.r = true) :
    ⊢ textCode -∗
      (∀ n y, ⌜(∀ j, j ≠ 8 → j ≠ 12 → j ≠ 15 → y j = z j) ∧ y 8 = z 23 + BitVec.ofNat 64 n ∧
          y 12 = BitVec.ofNat 64 n ∧ i + n ≤ fs.length ∧ (∀ j, j < n → (fs ++ [0]).getD (i + j) 0 ≠ 37) ∧
          (i + n = fs.length ∨ (fs ++ [0]).getD (i + n) 0 = 37)⌝ -∗
        bytesQ (x 11) dqf pf (fs ++ [0]) -∗ WP (AExpr.run ⟨&__fmt+0x84#64, y, g⟩) {{ Φ }}) -∗
      ∀ n y, ⌜(∀ j, j ≠ 8 → j ≠ 12 → j ≠ 15 → y j = z j) ∧ y 8 = z 23 + BitVec.ofNat 64 n ∧
          y 12 = BitVec.ofNat 64 n ∧ y 15 = BitVec.setWidth 64 ((fs ++ [0]).getD (i + n) 0) ∧
          i + n < fs.length ∧ (∀ j, j < n → (fs ++ [0]).getD (i + j) 0 ≠ 37)⌝ -∗
        bytesQ (x 11) dqf pf (fs ++ [0]) -∗ WP (AExpr.run ⟨&__fmt+0x70#64, y, g⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro K %n %y %⟨hy, h8, h12, h15, hin, hc⟩ HB
  have hy0 : y 0 = 0 := (hy 0 (by decide) (by decide) (by decide)).trans hz0
  have hy21 : y 21 = 37#64 := (hy 21 (by decide) (by decide) (by decide)).trans hz21
  sl_step Hc
  sl_cases heq
  · have h37 : (fs ++ [0]).getD (i + n) 0 = 37 := by
      rw [h15, hy21] at heq; exact setWidth_byte_inj' (by simpa using heq)
    iapply K $$ %n %y [] HB
    ipureintro; exact ⟨hy, h8, h12, by omega, hc, Or.inr h37⟩
  · have h37 : (fs ++ [0]).getD (i + n) 0 ≠ 37 := by
      intro h; apply heq; rw [h15, hy21, h]; rfl
    have hadr : y 8 + 1#64 = x 11 + BitVec.ofNat 64 (i + n + 1) := by rw [h8, hz23]; bv_omega
    ihave ⟨Hb, Hw⟩ := bytesQ_read (fs ++ [0]) (i + n + 1) (x 11) (by simp; omega) $$ HB
    sl_step Hc with Hb
    ihave HB := Hw $$ Hb
    sl_step Hc; sl_step Hc; sl_step Hc
    have hc' : ∀ j, j < n + 1 → (fs ++ [0]).getD (i + j) 0 ≠ 37 := fun j hj => by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact hc j h
      · exact h37
    sl_cases hz
    · have hl : i + n + 1 < fs.length := by
        rcases Nat.lt_or_eq_of_le (show i + n + 1 ≤ fs.length by omega) with h | h
        · exact h
        · exact absurd ((setWidth_byte_eq_zero _).2 (h ▸ cstr_getD_len fs)) hz
      iapply IH $$ K %(n + 1) %_ [] HB
      ipureintro
      refine ⟨fun j h1 h2 h3 => ?_, ?_, ?_, ?_, by omega, hc'⟩
      · simp (disch := omega) only [updX_ne]; exact hy j h1 h2 h3
      · try simp (disch := decide) only [updX_same]
        rw [h8]; bv_omega
      · try simp (disch := decide) only [updX_same, updX_ne]
        rw [h12]; bv_omega
      · simp (disch := decide) only [updX_same, updX_ne]; rw [Nat.add_assoc]
    · have hl := cstr_getD_zero (i := i + n + 1) h0 (by omega) ((setWidth_byte_eq_zero _).1 (Classical.not_not.1 hz))
      iapply K $$ %(n + 1) %_ [] HB
      ipureintro
      refine ⟨fun j h1 h2 h3 => ?_, ?_, ?_, by omega, hc', Or.inl (by omega)⟩
      · simp (disch := omega) only [updX_ne]; exact hy j h1 h2 h3
      · try simp (disch := decide) only [updX_same]
        rw [h8]; bv_omega
      · try simp (disch := decide) only [updX_same, updX_ne]
        rw [h12]; bv_omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- A literal chunk (`bdf4`, the byte is not `%`): scan, `out`, back to the loop. -/
theorem f_lit (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hpf : pf.r = true) (h0 : 0 ∉ fs)
    (hmr : m ≤ r) (hr64 : r < 2 ^ 64) :
    ⊢ textCode -∗ (∀ i k js out y g os', fLoop x f os acc r m dqf pf fs dqa pa args ss Φ i k js out y g os' -∗
        WP (AExpr.run ⟨&__fmt+0x94#64, y, g⟩) {{ Φ }}) -∗
      ∀ i k js out y g os', ⌜y 15 = BitVec.setWidth 64 ((fs ++ [0]).getD i 0) ∧ i < fs.length ∧
          (fs ++ [0]).getD i 0 ≠ 37⌝ -∗
        fLoop x f os acc r m dqf pf fs dqa pa args ss Φ i k js out y g os' -∗
        WP (AExpr.run ⟨&__fmt+0x5c#64, y, g⟩) {{ Φ }} := by
  iintro #Hc IH %i %k %js %out %y %g %os' %⟨h15, hi, h37⟩ ⟨%⟨⟨hy, h2, h9, h18, h19, h20, h21, h22, h23, h24⟩,
    hg, hs, hi', hk, hj, ⟨mr, hV, hm⟩, heo⟩, HS5, Hos, Hk, HF, HL, HB, HA, HSs, Hbn, Hd, K⟩
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hb0 := cstr_getD_lt h0 hi
  sl_step Hc
  rw [if_neg (by rw [h15, h21]; intro h; exact h37 (setWidth_byte_inj' (by simpa using h)))]
  ihave ⟨Hb, Hw⟩ := bytesQ_read (fs ++ [0]) i (x 11) (by simp; omega) $$ HB
  sl_step Hc with Hb
  ihave HB := Hw $$ Hb
  sl_step Hc; sl_step Hc; sl_step Hc
  rw [if_neg (by rw [setWidth_byte_eq_zero]; exact hb0)]
  sl_regs z hz
  have hz0 : z 0 = 0 := by subst hz; simp (disch := decide) only [updX_ne]; exact hy0
  have hz21 : z 21 = 37#64 := by subst hz; simp (disch := decide) only [updX_ne]; exact h21
  have hz23 : z 23 = x 11 + BitVec.ofNat 64 i := by subst hz; simp (disch := decide) only [updX_ne]; exact h23
  iapply f_scan z i hz0 hz21 hz23 h0 hpf $$ Hc [HS5 Hos Hk HF HL HA HSs Hbn Hd K IH] %0 %z [] HB
  rotate_left
  · ipureintro
    subst hz
    refine ⟨fun j h1 h2 h3 => rfl, ?_, ?_, ?_, by omega, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · simp (disch := decide) only [updX_same, updX_ne]; bv_omega
    · simp (disch := decide) only [updX_same]; rfl
    · simp (disch := decide) only [updX_same, updX_ne]; rfl
  iintro %n %w %⟨hw, hw8, hw12, hin, hc, hend⟩ HB
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs v hv
  have hzy : ∀ j, j ≠ 8 → j ≠ 12 → j ≠ 15 → z j = y j := fun j a b c => by
    subst hz; simp (disch := omega) only [updX_ne]
  have hwy : ∀ j, j ≠ 8 → j ≠ 12 → j ≠ 15 → w j = y j := fun j a b c => (hw j a b c).trans (hzy j a b c)
  have hw0 : w 0 = 0 := (hwy 0 (by decide) (by decide) (by decide)).trans hy0
  have hw2 : w 2 = x 2 - 128 := (hwy 2 (by decide) (by decide) (by decide)).trans h2
  have hw9 : w 9 = x 10 := (hwy 9 (by decide) (by decide) (by decide)).trans h9
  have hw23 : w 23 = x 11 + BitVec.ofNat 64 i := (hwy 23 (by decide) (by decide) (by decide)).trans h23
  have hgd : ∀ j, i + j < fs.length → (fs ++ [0]).getD (i + j) 0 = (fs.drop i).getD j 0 := fun j hj => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj, List.getElem?_drop]
  have hsk := FmtS.skip n (fs.drop i) mr (by simp; omega)
    (fun j hj => by rw [← hgd j (by omega)]; exact hc j hj) hV
  have hcl : (((fs ++ [0]).drop i).take n).length = n := by
    simp only [List.length_take, List.length_drop, List.length_append, List.length_singleton]; omega
  have hn := hsk.1
  have P := out_spec (x := v) (f := g) (os := os') (acc := acc ++ out) (dq := dqf) (p := pf)
    (bs := ((fs ++ [0]).drop i).take n) (r := r - out.length) (Φ := Φ)
    (by subst hv; sl_simp; try exact hw0) (by subst hv; sl_simp; rw [hw2]; bv_omega)
    (by subst hv; sl_simp; rw [hw12, hcl]; simp; omega) hpf (by rw [hcl]; omega)
  subst hv
  simp (disch := decide) only [outK, updX_same, updX_ne, BitVec.reduceAnd] at P
  rw [hw2, hw9, hw23] at P
  ihave ⟨HL1, HO⟩ := (slots_split (a := x 2 - 1200) (b := x 2 - 128 - 128) 118 16 (by bv_omega)).1 $$ HL
  ihave ⟨HB1, HB2⟩ := (bytesQ_split (fs ++ [0]) i (x 11)).1 $$ HB
  have hle : i ≤ (fs ++ [0]).length := by simp; omega
  simp only [Nat.min_eq_left hle]
  rw [hw23, hw9]
  ihave ⟨HC, HB3⟩ := (bytesQ_split ((fs ++ [0]).drop i) n (x 11 + BitVec.ofNat 64 i)).1 $$ HB2
  iapply P $$ Hc HO Hos Hk HC
  iintro %os'' %x' %⟨hcl', hs'⟩ HO Hos Hk HC
  clear P
  have hx'y : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 8 → j ≠ 12 → j ≠ 15 → x' j = y j := fun j hj h1 h8 h12 h15 => by
    have : j ≠ 10 ∧ j ≠ 11 := by simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj; omega
    rw [hcl' j hj]; simp (disch := omega) only [updX_ne]; exact hwy j h8 h12 h15
  have hx'8 : x' 8 = x 11 + BitVec.ofNat 64 (i + n) := by
    rw [hcl' 8 (by decide)]; simp (disch := decide) only [updX_ne]; rw [hw8, hz23]; bv_omega
  have hcs : ∀ j, j ∉ fClob → j ∉ callerSaved ∧ j ≠ 1 ∧ j ≠ 8 ∧ j ≠ 12 ∧ j ≠ 15 ∧ j ≠ 23 := fun j hj => by
    simp only [fClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega
  sl_step Hc
  ihave HB : bytesQ (x 11) dqf pf (fs ++ [0]) $$ [HB1 HC HB3]
  · iapply (bytesQ_split (fs ++ [0]) i (x 11)).2
    isplitl [HB1]; · iexact HB1
    simp only [Nat.min_eq_left hle]
    iapply (bytesQ_split ((fs ++ [0]).drop i) n (x 11 + BitVec.ofNat 64 i)).2
    isplitl [HC]; · iexact HC
    iexact HB3
  ihave HL : slots (x 2 - 1200) 134 $$ [HL1 HO]
  · iapply (slots_split (a := x 2 - 1200) (b := x 2 - 128 - 128) 118 16 (by bv_omega)).2
    isplitl [HL1]; · iexact HL1
    iexact HO
  rw [List.append_assoc, Nat.sub_sub, ← List.length_append]
  iapply IH $$ %(i + n) %k %js %(out ++ ((fs ++ [0]).drop i).take n) %_ %g %os''
  isplitr
  · ipureintro
    have hdd : ∀ l : List Byte, (l.drop i).drop n = l.drop (i + n) := fun l => by simp [List.drop_drop]
    refine ⟨⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hg, hs.trans hs', by omega, hk, hj,
      ⟨mr - n, by rw [← hdd]; exact hsk.2, by simp only [List.length_append, hcl]; omega⟩, ?_⟩
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hcs j hj
      simp (disch := omega) only [updX_ne]; rw [hx'y j a1 a2 a3 a4 a5]; exact hy j hj
    all_goals try (simp (disch := decide) only [updX_ne]; rw [hx'y _ (by decide) (by decide) (by decide) (by decide) (by decide)]; assumption)
    · simp (disch := decide) only [updX_same]; exact hx'8
    · rcases heo with h | h | h
      · exact Or.inl (List.mem_append_left _ h)
      · refine Or.inr (Or.inl ?_)
        rw [← hdd]
        exact EObA.skip n _ (fun j hj => by rw [← hgd j (by omega)]; exact hc j hj) h
      · exact Or.inr (Or.inr h)
  isplitl [HS5]; · iexact HS5
  isplitl [Hos]; · iexact Hos
  isplitl [Hk]; · iexact Hk
  isplitl [HF]; · iexact HF
  isplitl [HL]; · iexact HL
  isplitl [HB]; · iexact HB
  isplitl [HA]; · iexact HA
  isplitl [HSs]; · iexact HSs
  isplitl [Hbn]; · iexact Hbn
  isplitl [Hd]; · iexact Hd
  iexact K

end floop


omit G in
theorem pflags_suffix : ∀ (t : List Byte) (l z : Bool), (pflags t l z).2.2 <:+ t
  | [], _, _ => List.suffix_refl _
  | c :: t, l, z => by
    unfold pflags
    split
    · exact (pflags_suffix t _ _).trans (List.suffix_cons _ _)
    · split
      · exact (pflags_suffix t _ _).trans (List.suffix_cons _ _)
      · exact List.suffix_refl _

omit G in
theorem pnum_suffix : ∀ (t : List Byte) (v : Nat), (pnum t v).2 <:+ t
  | [], _ => List.suffix_refl _
  | c :: t, v => by
    unfold pnum
    split
    · exact (pnum_suffix t _).trans (List.suffix_cons _ _)
    · exact List.suffix_refl _

omit G in
theorem pw_suffix (t : List Byte) : (pw t).2.2 <:+ t := by
  unfold pw
  have h := pflags_suffix t false false
  split
  · next c r he =>
    rw [he] at h
    split
    · exact (List.suffix_cons _ _).trans h
    · exact (pnum_suffix _ _).trans h
  · exact List.nil_suffix

omit G in
theorem pprec_suffix (t : List Byte) : (pprec t).2 <:+ t := by
  unfold pprec
  split
  · split
    · split
      · split
        · exact (List.suffix_cons _ _).trans (List.suffix_cons _ _)
        · exact (pnum_suffix _ _).trans (List.suffix_cons _ _)
      · exact List.suffix_cons _ _
    · exact List.suffix_refl _
  · exact List.suffix_refl _

omit G in
theorem plen_suffix (t : List Byte) : (plen t).2 <:+ t := by
  unfold plen
  split
  · split
    · split
      · exact (List.suffix_cons _ _).trans (List.suffix_cons _ _)
      · exact List.suffix_cons _ _
    · split
      · split
        · exact (List.suffix_cons _ _).trans (List.suffix_cons _ _)
        · exact List.suffix_cons _ _
      · split
        · exact List.suffix_cons _ _
        · exact List.suffix_refl _
  · split
    · exact List.nil_suffix
    · split
      · exact List.nil_suffix
      · split
        · exact List.nil_suffix
        · exact List.suffix_refl _
  · exact List.suffix_refl _

omit G in
theorem parseDir_suffix (t : List Byte) : (parseDir t).rest <:+ t := by
  have h := (plen_suffix _).trans ((pprec_suffix _).trans (pw_suffix t))
  unfold parseDir
  simp only
  split
  · next c r he => rw [he] at h; exact (List.suffix_cons _ _).trans h
  · exact List.nil_suffix

omit G in
theorem drop_of_suffix {l s : List Byte} (h : s <:+ l) : l.drop (l.length - s.length) = s :=
  (List.suffix_iff_eq_drop.1 h).symm

omit G in
/-- After a directive `%t` at `i` that emitted `o`: the loop's pure invariant. -/
theorem fdir_next {fs : List Byte} {args : List (BitVec 64)} {ss : List StrR} {m i k js : Nat}
    {out t o : List Byte} {s1 ss' : List StrR} {b m' : Nat}
    (ht : fs.drop i = 37 :: t) (hk : k ≤ args.length) (hj : js ≤ ss.length) (hss : ss.drop js = s1 ++ ss')
    (hD : DirS t (args.drop k) s1 b)
    (hF : FmtS (parseDir t).rest ((args.drop k).drop (parseDir t).nargs) ss' m')
    (hm : out.length + b + m' ≤ m)
    (heo : (101#8 : Byte) ∈ out ∨ EObA (37 :: t) (args.drop k) ∨ ¬ EObA fs args)
    (ho : o.length ≤ b)
    (he : (parseDir t).conv = 101 →
      (args.drop k).getD (parseDir t).valSlot 0 >>> 52#6 &&& 2047#64 ≠ 2047#64 → (101#8 : Byte) ∈ o) :
    fs.length - (parseDir t).rest.length ≤ fs.length ∧ k + (parseDir t).nargs ≤ args.length ∧
      js + s1.length ≤ ss.length ∧
      (∃ mr, FmtS (fs.drop (fs.length - (parseDir t).rest.length)) (args.drop (k + (parseDir t).nargs))
        (ss.drop (js + s1.length)) mr ∧ (out ++ o).length + mr ≤ m) ∧
      ((101#8 : Byte) ∈ out ++ o ∨ EObA (fs.drop (fs.length - (parseDir t).rest.length))
        (args.drop (k + (parseDir t).nargs)) ∨ ¬ EObA fs args) := by
  have hsuf : (parseDir t).rest <:+ fs :=
    (parseDir_suffix t).trans ((List.suffix_cons 37 t).trans (ht ▸ List.drop_suffix i fs))
  have hdr := drop_of_suffix hsuf
  have hn : (parseDir t).nargs ≤ (args.drop k).length := hD.1
  have hsl := congrArg List.length hss
  simp only [List.length_drop, List.length_append] at hn hsl
  have hss' : ss.drop (js + s1.length) = ss' := by
    rw [← List.drop_drop, hss]; simp
  refine ⟨Nat.sub_le _ _, by omega, by omega, ⟨m', ?_, ?_⟩, ?_⟩
  · rw [hdr, hss', ← List.drop_drop]; exact hF
  · simp only [List.length_append]; omega
  · rw [hdr, ← List.drop_drop]
    rcases heo with h | h | h
    · exact Or.inl (List.mem_append_left _ h)
    · cases h with
      | lit _ _ _ h37 => exact absurd rfl h37
      | dir _ _ h => exact Or.inr (Or.inl h)
      | here _ _ hc hf => exact Or.inl (List.mem_append_right _ (he hc hf))
    · exact Or.inr (Or.inr h)

/-! ## The directive dispatch state -/

/-- `__fmt`'s 5 scratch slots at `sp`, holding the spec struct at `sp + 8`. -/
abbrev fSpec (sp : Addr) (left zero : BitVec 32) (w : BitVec 64) (p : BitVec 32) : IP :=
  iprop(word8 sp ∗ specAt (sp + 8) left zero w ∗ ptsN (sp + 8 + 16) (.own 1) rwPerm 4 p ∗ word4 (sp + 8 + 20) ∗
    word8 (sp + 32))

theorem fSpec_close (sp : Addr) (l z : BitVec 32) (w : BitVec 64) (p : BitVec 32) :
    fSpec sp l z w p ⊢ slots sp 5 := by
  iintro ⟨H0, ⟨Hl, Hz, Hw⟩, Hp, ⟨%q, Hq⟩, H32⟩
  ihave H8 := ptsN_4_4 l z $$ [Hl Hz]
  · isplitl [Hl]; · iexact Hl
    iexact Hz
  ihave H24 := ptsN_4_4 p q $$ [Hp Hq]
  · isplitl [Hp]; · iexact Hp
    rw [show sp + 8 + 16 + 4 = sp + 8 + 20 by bv_omega]; iexact Hq
  simp only [slots]
  isplitl [H0]; · iexact H0
  isplitl [H8]; · iexists _; iexact H8
  isplitl [Hw]; · iexists _; iexact Hw
  isplitl [H24]; · iexists _; rw [show sp + 8 + 8 + 8 = sp + 8 + 16 by bv_omega]; iexact H24
  isplitl [H32]; · rw [show sp + 8 + 8 + 8 + 8 = sp + 32 by bv_omega]; iexact H32
  iempintro

/-- The registers at a directive handler: `%t` at format offset `i`, `k` arguments consumed
before it; `s9` points past the directive and `s0` at its value argument. -/
def FDRegs (x y : Nat → BitVec 64) (fs t : List Byte) (i k : Nat) : Prop :=
  Clobbers x y fClob ∧ y 2 = x 2 - 128 ∧ y 9 = x 10 ∧ y 18 = x 12 + BitVec.ofNat 64 (8 * k) ∧
    y 19 = 1#64 ∧ y 20 = 0xffffffffffffffff#64 ∧ y 21 = 37#64 ∧ y 22 = 48#64 ∧
    y 23 = x 11 + BitVec.ofNat 64 i ∧ y 24 = 0xcccccc1#64 ∧
    y 25 = x 11 + BitVec.ofNat 64 (fs.length - (parseDir t).rest.length) ∧
    y 8 = x 12 + BitVec.ofNat 64 (8 * (k + (parseDir t).valSlot))

/-- The format facts at the directive `%t` at offset `i`. -/
def FDirP (fs : List Byte) (args : List (BitVec 64)) (ss : List StrR) (m i k js : Nat) (out t : List Byte) :
    Prop :=
  fs.drop i = 37 :: t ∧ k ≤ args.length ∧ js ≤ ss.length ∧
  (∃ s1 ss' b m', ss.drop js = s1 ++ ss' ∧ DirS t (args.drop k) s1 b ∧
    FmtS (parseDir t).rest ((args.drop k).drop (parseDir t).nargs) ss' m' ∧ out.length + b + m' ≤ m) ∧
  ((101#8 : Byte) ∈ out ∨ EObA (37 :: t) (args.drop k) ∨ ¬ EObA fs args)

section fdisp
variable (x f : Nat → BitVec 64) (os : OS) (acc : List Byte) (r m : Nat) (dqf : DFrac) (pf : Perm)
  (fs : List Byte) (dqa : DFrac) (pa : Perm) (args : List (BitVec 64)) (ss : List StrR) (Φ : Byte → IP)

/-- The state at a directive handler. -/
abbrev fDisp (i k js : Nat) (out t : List Byte) (y g : Nat → BitVec 64) (os' : OS) : IP :=
  iprop(⌜FDRegs x y fs t i k ∧ FAg f g ∧ SameFds os os' ∧ FDirP fs args ss m i k js out t⌝ ∗
    (∃ left zero, fSpec (x 2 - 128) left zero ((parseDir t).widthA (args.drop k))
      ((parseDir t).precVA (args.drop k))) ∗
    osIs os' ∗ sinkAt os' (x 10) (acc ++ out) (r - out.length) ∗ fKeep x f os acc r m dqf pf fs dqa pa args ss Φ)

/-- The loop, as the handlers' continuation. -/
abbrev fIH : IP :=
  iprop(∀ i k js out y g os', fLoop x f os acc r m dqf pf fs dqa pa args ss Φ i k js out y g os' -∗
    WP (AExpr.run ⟨&__fmt+0x94#64, y, g⟩) {{ Φ }})

end fdisp

omit G in
theorem Dir.nargs_eq (d : Dir) : d.nargs = d.valSlot + (if d.hasArg then 1 else 0) := by
  unfold Dir.nargs Dir.valSlot; omega

section handlers
variable {x f : Nat → BitVec 64} {os : OS} {acc : List Byte} {r m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {dqa : DFrac} {pa : Perm} {args : List (BitVec 64)} {ss : List StrR} {Φ : Byte → IP}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `c060`: an unknown directive is copied verbatim. -/
theorem f_c060 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hpf : pf.r = true) (hmr : m ≤ r)
    (hfs : fs.length < 2 ^ 64) :
    ⊢ textCode -∗ fIH x f os acc r m dqf pf fs dqa pa args ss Φ -∗
      ∀ i k js out t y g os', ⌜(parseDir t).hasArg = false ∧ (parseDir t).conv ≠ 37⌝ -∗
        fDisp x f os acc r m dqf pf fs dqa pa args ss Φ i k js out t y g os' -∗
        WP (AExpr.run ⟨&__fmt+0x2c8#64, y, g⟩) {{ Φ }} := by
  iintro #Hc IH %i %k %js %out %t %y %g %os' %⟨hna, hn37⟩ ⟨%⟨⟨hy, h2, h9, h18, h19, h20, h21, h22, h23, h24,
    h25, h8⟩, hg, hs, ht, hk, hj, ⟨s1, ss', b, m', hss, hD, hF, hm⟩, heo⟩, ⟨%l, %z, HSp⟩, Hos, Hk, HF, HL, HB,
    HA, HSs, Hbn, Hd, K⟩
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hti : fs.length = i + 1 + t.length := by
    have := congrArg List.length ht; simp only [List.length_drop, List.length_cons] at this; omega
  have hrl := (parseDir_suffix t).length_le
  have hb : 1 + t.length - (parseDir t).rest.length ≤ b := hD.2.2.2.2.2.2.2 (by simp [hna]) hn37
  have hn : fs.length - (parseDir t).rest.length - i = 1 + t.length - (parseDir t).rest.length := by omega
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs v hv
  obtain ⟨n, hnd⟩ : ∃ n, n = 1 + t.length - (parseDir t).rest.length := ⟨_, rfl⟩
  have hcl : (((fs ++ [0]).drop i).take n).length = n := by
    simp only [List.length_take, List.length_drop, List.length_append, List.length_singleton]; omega
  have P := out_spec (x := v) (f := g) (os := os') (acc := acc ++ out) (dq := dqf) (p := pf)
    (bs := ((fs ++ [0]).drop i).take n) (r := r - out.length) (Φ := Φ)
    (by subst hv; sl_simp; try exact hy0) (by subst hv; sl_simp; rw [h2]; bv_omega)
    (by subst hv; sl_simp; rw [h25, h23, hcl]; bv_omega) hpf (by rw [hcl]; omega)
  subst hv
  simp (disch := decide) only [outK, updX_same, updX_ne, BitVec.reduceAnd] at P
  rw [h2, h9, h23] at P
  ihave ⟨HL1, HO⟩ := (slots_split (a := x 2 - 1200) (b := x 2 - 128 - 128) 118 16 (by bv_omega)).1 $$ HL
  ihave ⟨HB1, HB2⟩ := (bytesQ_split (fs ++ [0]) i (x 11)).1 $$ HB
  have hle : i ≤ (fs ++ [0]).length := by simp; omega
  simp only [Nat.min_eq_left hle]
  rw [h23, h9]
  ihave ⟨HC, HB3⟩ := (bytesQ_split ((fs ++ [0]).drop i) n (x 11 + BitVec.ofNat 64 i)).1 $$ HB2
  iapply P $$ Hc HO Hos Hk HC
  iintro %os'' %x' %⟨hcl', hs'⟩ HO Hos Hk HC
  clear P
  have hx'y : ∀ j, j ∉ callerSaved → j ≠ 1 → x' j = y j := fun j hj h1 => by
    have : j ≠ 10 ∧ j ≠ 11 ∧ j ≠ 12 := by
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj; omega
    rw [hcl' j hj]; simp (disch := omega) only [updX_ne]
  have hcs : ∀ j, j ∉ fClob → j ∉ callerSaved ∧ j ≠ 1 ∧ j ≠ 18 ∧ j ≠ 23 := fun j hj => by
    simp only [fClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega
  sl_step Hc; sl_step Hc; sl_step Hc
  ihave HB : bytesQ (x 11) dqf pf (fs ++ [0]) $$ [HB1 HC HB3]
  · iapply (bytesQ_split (fs ++ [0]) i (x 11)).2
    isplitl [HB1]; · iexact HB1
    simp only [Nat.min_eq_left hle]
    iapply (bytesQ_split ((fs ++ [0]).drop i) n (x 11 + BitVec.ofNat 64 i)).2
    isplitl [HC]; · iexact HC
    iexact HB3
  ihave HL : slots (x 2 - 1200) 134 $$ [HL1 HO]
  · iapply (slots_split (a := x 2 - 1200) (b := x 2 - 128 - 128) 118 16 (by bv_omega)).2
    isplitl [HL1]; · iexact HL1
    iexact HO
  rw [List.append_assoc, Nat.sub_sub, ← List.length_append]
  have hN := fdir_next (o := ((fs ++ [0]).drop i).take n) ht hk hj hss hD hF hm heo (by omega)
    (fun hc => absurd (show (parseDir t).hasArg = true by simp [Dir.hasArg, hc]) (by simp [hna]))
  have hva : (parseDir t).nargs = (parseDir t).valSlot := by rw [Dir.nargs_eq, hna]; rfl
  iapply IH $$ %(fs.length - (parseDir t).rest.length) %(k + (parseDir t).nargs) %(js + s1.length)
    %(out ++ ((fs ++ [0]).drop i).take n) %_ %g %os''
  isplitr
  · ipureintro
    obtain ⟨n1, n2, n3, n4, n5⟩ := hN
    refine ⟨⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hg, hs.trans hs', n1, n2, n3, n4, n5⟩
    · obtain ⟨a1, a2, a3, a4⟩ := hcs j hj
      simp (disch := omega) only [updX_ne]; rw [hx'y j a1 a2]; exact hy j hj
    all_goals try (simp (disch := decide) only [updX_ne]; rw [hx'y _ (by decide) (by decide)]; assumption)
    · simp (disch := decide) only [updX_same, updX_ne]; rw [hx'y _ (by decide) (by decide), h8, hva]
    · simp (disch := decide) only [updX_same]; rw [hx'y _ (by decide) (by decide), h25]
  isplitl [HSp]; · iapply fSpec_close; iexact HSp
  isplitl [Hos]; · iexact Hos
  isplitl [Hk]; · iexact Hk
  isplitl [HF]; · iexact HF
  isplitl [HL]; · iexact HL
  isplitl [HB]; · iexact HB
  isplitl [HA]; · iexact HA
  isplitl [HSs]; · iexact HSs
  isplitl [Hbn]; · iexact Hbn
  isplitl [Hd]; · iexact Hd
  iexact K

omit G in
theorem Dir.hasArg_37 {d : Dir} (h : d.conv = 37) : d.hasArg = false := by
  simp [Dir.hasArg, Dir.isInt, h]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `c260`: the end of `%%`: store the new length and go back to the loop. -/
theorem f_c260 :
    ⊢ textCode -∗ fIH x f os acc r m dqf pf fs dqa pa args ss Φ -∗
      ∀ i k js out t y y' g os' (v : BitVec 64), ⌜FDRegs x y' fs t i k ∧
        (∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 23 → y j = y' j) ∧ y 23 = y' 25 ∧
        y 14 = BitVec.ofNat 64 (acc ++ (out ++ [37#8])).length ∧ (parseDir t).conv = 37 ∧
        FAg f g ∧ SameFds os os' ∧ FDirP fs args ss m i k js out t ∧
        ((x 10).toNat % 8 = 0 ∧ (x 10).toNat + 32 < 2 ^ 64)⌝ -∗
      (∃ left zero, fSpec (x 2 - 128) left zero ((parseDir t).widthA (args.drop k))
        ((parseDir t).precVA (args.drop k))) -∗
      osIs os' -∗ ptsN (x 10 + 8 + 8 + 8) (.own 1) rwPerm 8 v -∗
      (ptsN (x 10 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 (acc ++ (out ++ [37#8])).length) -∗
        sinkAt os' (x 10) (acc ++ (out ++ [37#8])) (r - (out ++ [37#8]).length)) -∗
      fKeep x f os acc r m dqf pf fs dqa pa args ss Φ -∗
      WP (AExpr.run ⟨&__fmt+0x4c8#64, y, g⟩) {{ Φ }} := by
  iintro #Hc IH %i %k %js %out %t %y %y' %g %os' %v %⟨⟨hy, h2, h9, h18, h19, h20, h21, h22, h23, h24,
    h25, h8⟩, hyy, hy23, h14, hc37, hg, hs, ⟨ht, hk, hj, ⟨s1, ss', b, m', hss, hD, hF, hm⟩, heo⟩, ho⟩ ⟨%l, %z, HSp⟩
    Hos Hlen Hcl ⟨HF, HL, HB, HA, HSs, Hbn, Hd, K⟩
  have e9 : y 9 = x 10 := (hyy 9 (by decide) (by decide) (by decide)).trans h9
  ihave Hlen : ptsN (y 9 + 8 + 8 + 8) (.own 1) rwPerm 8 v $$ [Hlen]
  · rw [e9]; iexact Hlen
  sl_step Hc with Hlen
  ihave Hlen : ptsN (x 10 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 14) $$ [Hlen]
  · rw [← e9]; iexact Hlen
  rw [h14]
  ihave Hk := Hcl $$ Hlen
  sl_step Hc; sl_step Hc
  have hb := hD.2.2.2.2.2.2.1 hc37
  have hN := fdir_next (o := [37#8]) ht hk hj hss hD hF hm heo (by simp; omega)
    (fun hc => absurd (hc.symm.trans hc37) (by decide))
  have hva : (parseDir t).nargs = (parseDir t).valSlot := by rw [Dir.nargs_eq, Dir.hasArg_37 hc37]; rfl
  iapply IH $$ %(fs.length - (parseDir t).rest.length) %(k + (parseDir t).nargs) %(js + s1.length)
    %(out ++ [37#8]) %_ %g %os'
  isplitr
  · ipureintro
    obtain ⟨n1, n2, n3, n4, n5⟩ := hN
    have hz : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 23 → j ≠ 18 →
        updX y 18 (y 8) j = y' j := fun j a b c d => by simp (disch := omega) only [updX_ne]; exact hyy j a b c
    refine ⟨⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hg, hs, n1, n2, n3, n4, n5⟩
    · have : j ∉ callerSaved ∧ j ≠ 1 ∧ j ≠ 23 ∧ j ≠ 18 := by
        simp only [fClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega
      rw [hz j this.1 this.2.1 this.2.2.1 this.2.2.2]; exact hy j hj
    all_goals try (rw [hz _ (by decide) (by decide) (by decide) (by decide)]; assumption)
    · simp (disch := decide) only [updX_same]; rw [hyy _ (by decide) (by decide) (by decide), h8, hva]
    · simp (disch := decide) only [updX_ne]; rw [hy23, h25]
  isplitl [HSp]; · iapply fSpec_close; iexact HSp
  isplitl [Hos]; · iexact Hos
  isplitl [Hk]; · iexact Hk
  isplitl [HF]; · iexact HF
  isplitl [HL]; · iexact HL
  isplitl [HB]; · iexact HB
  isplitl [HA]; · iexact HA
  isplitl [HSs]; · iexact HSs
  isplitl [Hbn]; · iexact Hbn
  isplitl [Hd]; · iexact Hd
  iexact K

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `c23c`: `%%` emits `%` (inlined `out(f, "%", 1)`). -/
theorem f_c23c (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (pm : Perm) (hpm : pm.r = true) (hmr : m ≤ r) :
    ⊢ textCode -∗ □ bytesQ &"%"#64 .discard pm [37] -∗ fIH x f os acc r m dqf pf fs dqa pa args ss Φ -∗
      ∀ i k js out t y g os', ⌜(parseDir t).conv = 37⌝ -∗
        fDisp x f os acc r m dqf pf fs dqa pa args ss Φ i k js out t y g os' -∗
        WP (AExpr.run ⟨&__fmt+0x4a4#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HM IH %i %k %js %out %t %y %g %os' %hc37 ⟨%⟨hR, hg, hs, hP⟩, HSp, Hos, Hk, HKp⟩
  obtain ⟨hy, h2, h9, h18, h19, h20, h21, h22, h23, h24, h25, h8⟩ := hR
  obtain ⟨ht, hk, hj, ⟨s1, ss', b, m', hss, hD, hF, hm⟩, heo⟩ := hP
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hb := hD.2.2.2.2.2.2.1 hc37
  have hr1 : 1 ≤ r - out.length := by omega
  have hlen' : (acc ++ (out ++ [37#8])).length = (acc ++ out).length + 1 := by simp; omega
  have hr' : r - (out ++ [37#8]).length = r - out.length - 1 := by simp; omega
  ihave ⟨%ho, %fp, Hfp, Hlen, HT'⟩ := sinkAt_open _ _ _ _ $$ Hk
  ihave Hfp : ptsN (y 9) sinkQ rwPerm 8 fp $$ [Hfp]
  · rw [h9]; iexact Hfp
  sl_step Hc with Hfp
  sl_step Hc
  sl_step Hc
  sl_cases hf
  · have hf0 : fp = 0 := by sl_simp at hf; exact hf
    subst hf0
    icases HT' with (⟨%-, HBf⟩ | ⟨%hne, -⟩)
    all_goals first | (exfalso; exact hne rfl) | skip
    icases HBf with ⟨%buf, %cap, %ws, Hbuf, Hcap, %⟨hlr, hws, hpre⟩, Hws⟩
    ihave Hcap : ptsN (y 9 + 8 + 8) sinkQ rwPerm 8 cap $$ [Hcap]
    · rw [h9]; iexact Hcap
    ihave Hbuf : ptsN (y 9 + 8) sinkQ rwPerm 8 buf $$ [Hbuf]
    · rw [h9]; iexact Hbuf
    ihave Hlen : ptsN (y 9 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 (acc ++ out).length) $$ [Hlen]
    · rw [h9]; iexact Hlen
    sl_step Hc with Hlen
    sl_step Hc with Hcap
    sl_step Hc
    ihave Hfp : ptsN (x 10) sinkQ rwPerm 8 0 $$ [Hfp]
    · rw [← h9]; iexact Hfp
    have hL64 : (acc ++ out).length + 1 < 2 ^ 64 := by simp at hlr ⊢; omega
    sl_step Hc
    sl_cases hc
    · have hc' : ¬ (acc ++ out).length + 1 < cap.toNat := by
        sl_simp at hc; intro h; apply hc
        simp only [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]; omega
      obtain ⟨hlr', hws', hpre'⟩ := sinkBuf_put_skip (37#8) hr1 hlr hws hpre hc'
      ihave Hcap : ptsN (x 10 + 8 + 8) sinkQ rwPerm 8 cap $$ [Hcap]
      · rw [← h9]; iexact Hcap
      ihave Hbuf : ptsN (x 10 + 8) sinkQ rwPerm 8 buf $$ [Hbuf]
      · rw [← h9]; iexact Hbuf
      ihave Hlen : ptsN (x 10 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 (acc ++ out).length) $$ [Hlen]
      · rw [← h9]; iexact Hlen
      ihave Hcl : (ptsN (x 10 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 (acc ++ (out ++ [37#8])).length) -∗
          sinkAt os' (x 10) (acc ++ (out ++ [37#8])) (r - (out ++ [37#8]).length)) $$ [Hfp Hbuf Hcap Hws]
      · iintro Hl
        rw [hr', ← List.append_assoc]
        iapply sinkAt_buf (os := os') ho hlr' hws' hpre'
        isplitl [Hfp]; · iexact Hfp
        isplitl [Hl]; · iexact Hl
        isplitl [Hbuf]; · iexact Hbuf
        isplitl [Hcap]; · iexact Hcap
        iexact Hws
      iapply f_c260 $$ Hc IH %i %k %js %out %t %_ %y %g %os' %_ %_ [HSp] Hos Hlen Hcl HKp
      · refine ⟨⟨hy, h2, h9, h18, h19, h20, h21, h22, h23, h24, h25, h8⟩, fun j a b c => ?_, ?_, ?_, hc37, hg, hs,
          ⟨ht, hk, hj, ⟨s1, ss', b, m', hss, hD, hF, hm⟩, heo⟩, ho⟩
        · have : j ≠ 10 ∧ j ≠ 13 ∧ j ≠ 14 ∧ j ≠ 15 := by
            simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at a; omega
          simp (disch := omega) only [updX_ne]
        · sl_simp
        · sl_simp; rw [hlen']; bv_omega
      · iexact HSp
    · have hc' : (acc ++ out).length + 1 < cap.toNat := by
        sl_simp at hc; have h := Classical.not_not.mp hc
        simp only [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat] at h
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
      obtain ⟨hk', hlr', hws', hpre'⟩ := sinkBuf_put_st (37#8) hr1 hlr hws hpre hc'
      sl_step Hc with Hbuf
      sl_step Hc
      ihave ⟨Hw0, HWw⟩ := bytesQ_write ws (acc ++ out).length buf hk' $$ Hws
      sl_step Hc with Hw0
      ihave Hws := HWw $$ Hw0
      sl_step Hc with Hlen
      sl_step Hc
      sl_step Hc
      ihave Hcap : ptsN (x 10 + 8 + 8) sinkQ rwPerm 8 cap $$ [Hcap]
      · rw [← h9]; iexact Hcap
      ihave Hbuf : ptsN (x 10 + 8) sinkQ rwPerm 8 buf $$ [Hbuf]
      · rw [← h9]; iexact Hbuf
      ihave Hlen : ptsN (x 10 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 (acc ++ out).length) $$ [Hlen]
      · rw [← h9]; iexact Hlen
      have e37 : BitVec.extractLsb' 0 8 (y 21) = 37#8 := by rw [h21]; rfl
      ihave Hcl : (ptsN (x 10 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 (acc ++ (out ++ [37#8])).length) -∗
          sinkAt os' (x 10) (acc ++ (out ++ [37#8])) (r - (out ++ [37#8]).length)) $$ [Hfp Hbuf Hcap Hws]
      · iintro Hl
        rw [hr', ← List.append_assoc]
        iapply sinkAt_buf (os := os') ho hlr' hws' hpre'
        isplitl [Hfp]; · iexact Hfp
        isplitl [Hl]; · iexact Hl
        isplitl [Hbuf]; · iexact Hbuf
        isplitl [Hcap]; · iexact Hcap
        rw [e37]; iexact Hws
      iapply f_c260 $$ Hc IH %i %k %js %out %t %_ %y %g %os' %_ %_ [HSp] Hos Hlen Hcl HKp
      · refine ⟨⟨hy, h2, h9, h18, h19, h20, h21, h22, h23, h24, h25, h8⟩, fun j a b c => ?_, ?_, ?_, hc37, hg, hs,
          ⟨ht, hk, hj, ⟨s1, ss', b, m', hss, hD, hF, hm⟩, heo⟩, ho⟩
        · have : j ≠ 10 ∧ j ≠ 13 ∧ j ≠ 14 ∧ j ≠ 15 := by
            simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at a; omega
          simp (disch := omega) only [updX_ne]
        · sl_simp
        · sl_simp; rw [hlen']; bv_omega
      · iexact HSp
  · icases HT' with (⟨%hne, -⟩ | ⟨%hne, Hw1, Hw2, %fd, %u, %af, %pos, %hout, HFl⟩)
    · exfalso; apply hf; sl_simp; exact hne
    icases HKp with ⟨HF, HL, HB, HA, HSs, Hbn, Hd, K⟩
    iterate 4 sl_step Hc
    sl_regs z hz
    have P := stdio_write_spec (x := z) (f := g) (os := os') (fd := fd) (u := u) (af := af)
      (dq := .discard) (p := pm) (bs := [37#8]) (Φ := Φ)
      (by subst hz; sl_simp <;> exact hy0) (by subst hz; sl_simp; rw [h2]; bv_omega)
      (by subst hz; sl_simp; rfl) hpm hout (pos := pos)
    subst hz
    simp (disch := decide) only [swK, updX_same, updX_ne, BitVec.reduceAnd] at P
    ihave ⟨HL1, HL⟩ := (slots_split (a := x 2 - 1200) (b := x 2 - 128 - 96) 122 12 (by bv_omega)).1 $$ HL
    ihave HL : slots (y 2 - 96) 12 $$ [HL]
    · rw [h2]; iexact HL
    iapply P $$ Hc HL Hos HFl HM
    iintro %os'' %x' %pos' %⟨hcl, hs'⟩ HL Hos HFl -
    clear P
    have hx'y : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 23 → x' j = y j := fun j a b c => by
      have : j ≠ 10 ∧ j ≠ 11 ∧ j ≠ 12 := by
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at a; omega
      rw [hcl j a]; simp (disch := omega) only [updX_ne]
    have e9 : x' 9 = x 10 := (hx'y 9 (by decide) (by decide) (by decide)).trans h9
    ihave Hlen : ptsN (x' 9 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 (acc ++ out).length) $$ [Hlen]
    · rw [e9]; iexact Hlen
    sl_step Hc with Hlen
    sl_step Hc
    ihave HL : slots (x 2 - 128 - 96) 12 $$ [HL]
    · rw [h2]; iexact HL
    ihave HL := (slots_split (a := x 2 - 1200) (b := x 2 - 128 - 96) 122 12 (by bv_omega)).2 $$ [HL1 HL]
    · isplitl [HL1]; · iexact HL1
      iexact HL
    ihave Hfp : ptsN (x 10) sinkQ rwPerm 8 fp $$ [Hfp]
    · rw [← h9]; iexact Hfp
    ihave Hlen : ptsN (x 10 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 (acc ++ out).length) $$ [Hlen]
    · rw [← e9]; iexact Hlen
    ihave Hcl : (ptsN (x 10 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 (acc ++ (out ++ [37#8])).length) -∗
        sinkAt os'' (x 10) (acc ++ (out ++ [37#8])) (r - (out ++ [37#8]).length)) $$ [Hfp Hw1 Hw2 HFl]
    · iintro Hl
      iapply sinkAt_file (os := os'') ho hf (hout.of_same hs')
      isplitl [Hfp]; · iexact Hfp
      isplitl [Hl]; · iexact Hl
      isplitl [Hw1]; · iexact Hw1
      isplitl [Hw2]; · iexact Hw2
      iexact HFl
    iapply f_c260 $$ Hc IH %i %k %js %out %t %_ %y %g %os'' %_ %_ [HSp] Hos Hlen Hcl [HF HL HB HA HSs Hbn Hd K]
    · refine ⟨⟨hy, h2, h9, h18, h19, h20, h21, h22, h23, h24, h25, h8⟩, fun j a b c => ?_, ?_, ?_, hc37, hg,
        hs.trans hs', ⟨ht, hk, hj, ⟨s1, ss', b, m', hss, hD, hF, hm⟩, heo⟩, ho⟩
      · have : j ≠ 14 ∧ j ≠ 15 := by
          simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at a; omega
        simp (disch := omega) only [updX_ne]; exact hx'y j a b c
      · simp (disch := decide) only [updX_ne]; rw [hcl 23 (by decide)]; sl_simp
      · sl_simp; rw [hlen']; bv_omega
    · iexact HSp
    · isplitl [HF]; · iexact HF
      isplitl [HL]; · iexact HL
      isplitl [HB]; · iexact HB
      isplitl [HA]; · iexact HA
      isplitl [HSs]; · iexact HSs
      isplitl [Hbn]; · iexact Hbn
      isplitl [Hd]; · iexact Hd
      iexact K

end handlers



theorem argsAt_get {dq : DFrac} {p : Perm} : ∀ (args : List (BitVec 64)) (j : Nat) (ap : Addr), j < args.length →
    argsAt ap dq p args ⊢ ptsN (ap + BitVec.ofNat 64 (8 * j)) dq p 8 (args.getD j 0) ∗
      (ptsN (ap + BitVec.ofNat 64 (8 * j)) dq p 8 (args.getD j 0) -∗ argsAt ap dq p args)
  | [], _, _, h => absurd h (by simp)
  | v :: t, 0, ap, _ => by
    simp only [argsAt, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero, List.getD_cons_zero]
    iintro ⟨H, T⟩; isplitl [H]; · iexact H
    iintro H; isplitl [H]; · iexact H
    iexact T
  | v :: t, j + 1, ap, h => by
    have e : ap + 8 + BitVec.ofNat 64 (8 * j) = ap + BitVec.ofNat 64 (8 * (j + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    simp only [argsAt, List.getD_cons_succ]
    rw [← e]
    iintro ⟨H, T⟩
    ihave ⟨Hv, HW⟩ := argsAt_get t j (ap + 8) (by simp at h; omega) $$ T
    isplitl [Hv]; · iexact Hv
    iintro Hv; isplitl [H]; · iexact H
    iapply HW $$ Hv

section handlers2
variable {x f : Nat → BitVec 64} {os : OS} {acc : List Byte} {r m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {dqa : DFrac} {pa : Perm} {args : List (BitVec 64)} {ss : List StrR} {Φ : Byte → IP}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `c390`: `%c` writes the low byte of its argument through `field`. -/
theorem f_c390 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hap : (x 12).toNat % 8 = 0) (hpa : pa.r = true)
    (hmr : m ≤ r) :
    ⊢ textCode -∗ fIH x f os acc r m dqf pf fs dqa pa args ss Φ -∗
      ∀ i k js out t y g os', ⌜(parseDir t).conv = 99⌝ -∗
        fDisp x f os acc r m dqf pf fs dqa pa args ss Φ i k js out t y g os' -∗
        WP (AExpr.run ⟨&__fmt+0x5f8#64, y, g⟩) {{ Φ }} := by
  iintro #Hc IH %i %k %js %out %t %y %g %os' %hc99 ⟨%⟨hR, hg, hs, hP⟩, ⟨%l, %z, HSp⟩, Hos, Hk, HKp⟩
  obtain ⟨hy, h2, h9, h18, h19, h20, h21, h22, h23, h24, h25, h8⟩ := hR
  obtain ⟨ht, hk, hj, ⟨s1, ss', b, m', hss, hD, hF, hm⟩, heo⟩ := hP
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hb := hD.2.2.1 hc99
  have hha : (parseDir t).hasArg = true := by simp [Dir.hasArg, hc99]
  have hna : (parseDir t).nargs = (parseDir t).valSlot + 1 := by rw [Dir.nargs_eq, hha]; rfl
  have hka : k + (parseDir t).valSlot < args.length := by have := hD.1; simp at this; omega
  icases HKp with ⟨HF, HL, HB, HA, HSs, Hbn, Hd, K⟩
  ihave ⟨Hv, HAw⟩ := argsAt_get args (k + (parseDir t).valSlot) (x 12) hka $$ HA
  rw [← h8]
  have hal8 : (y 8).toNat % 4 = 0 := by rw [h8]; bv_omega
  ihave ⟨Hlo, Hhi⟩ := (ptsN_8_split _).1 $$ Hv
  sl_step Hc with Hlo
  iterate 10 sl_step Hc
  icases HSp with ⟨H0, ⟨Hl, Hz, Hw⟩, Hp, H20, H32⟩
  ihave ⟨⟨%bs7, %hl7, H7⟩, ⟨%b0, Hb0⟩⟩ := (word8_last _).1 $$ H0
  ihave ⟨Hw0, HWb⟩ := bytesQ_write [b0] 0 (x 2 - 128 + 7) (by simp) $$ Hb0
  sl_step Hc with Hw0
  ihave Hb0 := HWb $$ Hw0
  sl_step Hc with Hz
  generalize BitVec.extractLsb' 0 8 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
    (args.getD (k + (parseDir t).valSlot) 0))) = cb
  rw [show [b0].set 0 cb = [cb] from rfl]
  generalize hW : (parseDir t).widthA (List.drop k args) = W
  have hfl : (fieldOut l 0 W [] 0 [cb]).length ≤ b := by
    rw [fieldOut_len']; simp only [fieldFill, List.length_nil, List.length_singleton]; rw [← hW]; omega
  have hsa : (x 2 - 128 + 8).toNat % 8 = 0 := by bv_omega
  sl_step Hc
  sl_regs v hv
  have P := field_spec (x := v) (f := g) (os := os') (acc := acc ++ out) (r := r - out.length) (left := l)
    (zero := 0) (width := W) (dqp := .own 1) (pp := rwPerm) (pre := []) (zeros := 0) (dqb := .own 1)
    (pb := rwPerm) (body := [cb]) (Φ := Φ)
    (by subst hv; sl_simp) (by subst hv; sl_simp; rw [h2]; bv_omega)
    (by subst hv; sl_simp; rw [h2]; exact hsa) rfl rfl (by subst hv; sl_simp; rfl) (by subst hv; sl_simp; rfl)
    (by subst hv; sl_simp; rfl) (by simp) (by omega)
  subst hv
  simp (disch := decide) only [fieldK, updX_same, updX_ne, BitVec.reduceAnd] at P
  rw [h2, h9] at P
  rw [h2, h9]
  ihave ⟨HL1, HL⟩ := (slots_split (a := x 2 - 1200) (b := x 2 - 128 - 272) 100 34 (by bv_omega)).1 $$ HL
  ihave HS : specAt (x 2 - 128 + 8) l 0 W $$ [Hl Hz Hw]
  · isplitl [Hl]; · iexact Hl
    isplitl [Hz]; · iexact Hz
    iexact Hw
  iapply P $$ Hc HL Hos Hk HS [] Hb0
  · simp only [bytesQ_nil]; iempintro
  iintro %os'' %x' %⟨hcl, hs'⟩ HL Hos Hk ⟨Hl, Hz, Hw⟩ - Hb0
  clear P
  sl_step Hc
  ihave HA := HAw $$ [Hlo Hhi]
  · iapply (ptsN_8_split _).2; isplitl [Hlo]; · iexact Hlo
    iexact Hhi
  ihave H0 : word8 (x 2 - 128) $$ [H7 Hb0]
  · iapply (word8_last _).2
    isplitl [H7]; · iexists bs7; isplitr; · ipureintro; exact hl7
                    iexact H7
    iexists cb; iexact Hb0
  ihave HSp : slots (x 2 - 128) 5 $$ [H0 Hl Hz Hw Hp H20 H32]
  · iapply fSpec_close (sp := x 2 - 128) (l := l) (z := 0) (w := W)
    isplitl [H0]; · iexact H0
    isplitl [Hl Hz Hw]
    · isplitl [Hl]; · iexact Hl
      isplitl [Hz]; · iexact Hz
      iexact Hw
    isplitl [Hp]; · iexact Hp
    isplitl [H20]; · iexact H20
    iexact H32
  ihave HL : slots (x 2 - 1200) 134 $$ [HL1 HL]
  · iapply (slots_split (a := x 2 - 1200) (b := x 2 - 128 - 272) 100 34 (by bv_omega)).2
    isplitl [HL1]; · iexact HL1
    iexact HL
  have hN := fdir_next (o := fieldOut l 0 W [] 0 [cb]) ht hk hj hss hD hF hm heo hfl
    (fun hc => absurd (hc.symm.trans hc99) (by decide))
  rw [List.append_assoc, Nat.sub_sub, ← List.length_append]
  iapply IH $$ %(fs.length - (parseDir t).rest.length) %(k + (parseDir t).nargs) %(js + s1.length)
    %(out ++ fieldOut l 0 W [] 0 [cb]) %_ %g %os''
  isplitr
  · ipureintro
    obtain ⟨n1, n2, n3, n4, n5⟩ := hN
    have hxy : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 23 → j ≠ 18 → x' j = y j := fun j a b c d => by
      have : j ≠ 17 ∧ j ≠ 12 ∧ j ≠ 16 ∧ j ≠ 15 ∧ j ≠ 14 ∧ j ≠ 13 ∧ j ≠ 11 ∧ j ≠ 10 := by
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at a; omega
      rw [hcl j a]; simp (disch := omega) only [updX_ne]
    refine ⟨⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hg, hs.trans hs', n1, n2, n3, n4, n5⟩
    · have : j ∉ callerSaved ∧ j ≠ 1 ∧ j ≠ 23 ∧ j ≠ 18 := by
        simp only [fClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega
      rw [hxy j this.1 this.2.1 this.2.2.1 this.2.2.2]; exact hy j hj
    all_goals try (rw [hxy _ (by decide) (by decide) (by decide) (by decide)]; assumption)
    · rw [hcl 18 (by decide)]; simp (disch := decide) only [updX_same, updX_ne]; rw [h8, hna]; bv_omega
    · rw [hcl 23 (by decide)]; simp (disch := decide) only [updX_same, updX_ne]; rw [h25]
  isplitl [HSp]; · iexact HSp
  isplitl [Hos]; · iexact Hos
  isplitl [Hk]; · iexact Hk
  isplitl [HF]; · iexact HF
  isplitl [HL]; · iexact HL
  isplitl [HB]; · iexact HB
  isplitl [HA]; · iexact HA
  isplitl [HSs]; · iexact HSs
  isplitl [Hbn]; · iexact Hbn
  isplitl [Hd]; · iexact Hd
  iexact K

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `c28c`: `%e`/`%E` through `fmt_e`. -/
theorem f_c28c (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hap : (x 12).toNat % 8 = 0) (hpa : pa.r = true)
    (hmr : m ≤ r) (hr64 : r < 2 ^ 64) (pm : Perm) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ fIH x f os acc r m dqf pf fs dqa pa args ss Φ -∗
      ∀ i k js out t y g os', ⌜((parseDir t).conv = 101 ∨ (parseDir t).conv = 69) ∧
        y 13 = (parseDir t).conv.setWidth 64⌝ -∗
        fDisp x f os acc r m dqf pf fs dqa pa args ss Φ i k js out t y g os' -∗
        WP (AExpr.run ⟨&__fmt+0x4f4#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR IH %i %k %js %out %t %y %g %os' %⟨hce, h13⟩ ⟨%⟨hR, hg, hs, hP⟩, ⟨%l, %z, HSp⟩, Hos, Hk, HKp⟩
  icases HR with ⟨-, -, -, -, -, -, -, HN, HM, HE⟩
  obtain ⟨hy, h2, h9, h18, h19, h20, h21, h22, h23, h24, h25, h8⟩ := hR
  obtain ⟨ht, hk, hj, ⟨s1, ss', b, m', hss, hD, hF, hm⟩, heo⟩ := hP
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hb := hD.2.2.2.2.2.1 hce
  have hha : (parseDir t).hasArg = true := by rcases hce with h | h <;> simp [Dir.hasArg, h]
  have hna : (parseDir t).nargs = (parseDir t).valSlot + 1 := by rw [Dir.nargs_eq, hha]; rfl
  have hka : k + (parseDir t).valSlot < args.length := by have := hD.1; simp at this; omega
  icases HKp with ⟨HF, HL, HB, HA, HSs, Hbn, Hd, K⟩
  ihave ⟨Hv, HAw⟩ := argsAt_get args (k + (parseDir t).valSlot) (x 12) hka $$ HA
  rw [← h8]
  have hal8 : (y 8).toNat % 8 = 0 := by rw [h8]; bv_omega
  sl_step Hc with Hv
  iterate 7 sl_step Hc
  generalize (parseDir t).widthA (List.drop k args) = W at hb ⊢
  generalize (parseDir t).precVA (List.drop k args) = Pr at hb ⊢
  have hgd : args.getD (k + (parseDir t).valSlot) 0 = (args.drop k).getD (parseDir t).valSlot 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have hsa : (x 2 - 128 + 8).toNat % 8 = 0 := by bv_omega
  sl_regs v hv
  have P := fmt_e_spec (x := v) (f := updF g 10 (args.getD (k + (parseDir t).valSlot) 0)) (os := os')
    (acc := acc ++ out) (r := r - out.length) (left := l) (zero := z) (width := W) (prec := Pr) (Φ := Φ)
    (by subst hv; sl_simp) (by subst hv; sl_simp; rw [h2]; bv_omega) (by subst hv; sl_simp; rw [h2]; exact hsa)
    pm hpm (by omega) (by omega)
  subst hv
  simp (disch := decide) only [eK, updX_same, updX_ne, BitVec.reduceAnd] at P
  rw [h2, h9] at P
  rw [h2, h9]
  icases HSp with ⟨H0, HS, Hp, H20, H32⟩
  ihave HL : slots (x 2 - 128 - 1072) 134 $$ [HL]
  · iapply slots_mv (by bv_omega) $$ HL
  iapply P $$ Hc HM HN HE HL Hos Hk HS [Hp] Hbn Hd
  · iapply ptsN_mv (by bv_omega) $$ Hp
  iintro %os'' %x' %o %z' %⟨hcl, hs', hol, hwant⟩ HL Hos Hk HS Hp Hbn Hd
  clear P
  sl_step Hc
  ihave HA := HAw $$ Hv
  icases HS with ⟨Hl, Hz, Hw⟩
  ihave HSp : slots (x 2 - 128) 5 $$ [H0 Hl Hz Hw Hp H20 H32]
  · iapply fSpec_close (sp := x 2 - 128) (l := l) (z := z') (w := W)
    isplitl [H0]; · iexact H0
    isplitl [Hl Hz Hw]
    · isplitl [Hl]; · iexact Hl
      isplitl [Hz]; · iexact Hz
      iexact Hw
    isplitl [Hp]; · iapply ptsN_mv (by bv_omega) $$ Hp
    isplitl [H20]; · iexact H20
    iexact H32
  ihave HL : slots (x 2 - 1200) 134 $$ [HL]
  · iapply slots_mv (by bv_omega) $$ HL
  have hN := fdir_next (o := o) ht hk hj hss hD hF hm heo (by omega)
    (fun hc hfin => hwant ⟨by simp (disch := decide) only [updX_ne, updX_same]; rw [h13, hc]; decide,
      by rw [updF_same, hgd]; exact hfin⟩)
  rw [List.append_assoc, Nat.sub_sub, ← List.length_append]
  iapply IH $$ %(fs.length - (parseDir t).rest.length) %(k + (parseDir t).nargs) %(js + s1.length)
    %(out ++ o) %_ %_ %os''
  isplitr
  · ipureintro
    obtain ⟨n1, n2, n3, n4, n5⟩ := hN
    have hxy : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 23 → j ≠ 18 → x' j = y j := fun j a b c d => by
      have : j ≠ 13 ∧ j ≠ 12 ∧ j ≠ 11 ∧ j ≠ 10 := by
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at a; omega
      rw [hcl j a]; simp (disch := omega) only [updX_ne]
    refine ⟨⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun j hj => ?_, hs.trans hs', n1, n2, n3, n4, n5⟩
    · have : j ∉ callerSaved ∧ j ≠ 1 ∧ j ≠ 23 ∧ j ≠ 18 := by
        simp only [fClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega
      rw [hxy j this.1 this.2.1 this.2.2.1 this.2.2.2]; exact hy j hj
    all_goals try (rw [hxy _ (by decide) (by decide) (by decide) (by decide)]; assumption)
    · rw [hcl 18 (by decide)]; simp (disch := decide) only [updX_same, updX_ne]; rw [h8, hna]; bv_omega
    · rw [hcl 23 (by decide)]; simp (disch := decide) only [updX_same, updX_ne]; rw [h25]
    · rw [updF_ne _ _ _ _ hj]; exact hg j hj
  isplitl [HSp]; · iexact HSp
  isplitl [Hos]; · iexact Hos
  isplitl [Hk]; · iexact Hk
  isplitl [HF]; · iexact HF
  isplitl [HL]; · iexact HL
  isplitl [HB]; · iexact HB
  isplitl [HA]; · iexact HA
  isplitl [HSs]; · iexact HSs
  isplitl [Hbn]; · iexact Hbn
  isplitl [Hd]; · iexact Hd
  iexact K

end handlers2


section fpost
variable (x f : Nat → BitVec 64) (os : OS) (acc : List Byte) (r m : Nat) (dqf : DFrac) (pf : Perm)
  (fs : List Byte) (dqa : DFrac) (pa : Perm) (args : List (BitVec 64)) (ss : List StrR) (Φ : Byte → IP)

/-- A handler's state once `s2`, `s7` point past the directive. -/
abbrev fPost (i k js : Nat) (out t : List Byte) (y g : Nat → BitVec 64) (os' : OS) : IP :=
  iprop(⌜FRegs x y (fs.length - (parseDir t).rest.length) (k + (parseDir t).nargs) ∧ FAg f g ∧ SameFds os os' ∧
      FDirP fs args ss m i k js out t⌝ ∗
    (∃ left zero, fSpec (x 2 - 128) left zero ((parseDir t).widthA (args.drop k))
      ((parseDir t).precVA (args.drop k))) ∗
    osIs os' ∗ sinkAt os' (x 10) (acc ++ out) (r - out.length) ∗ fKeep x f os acc r m dqf pf fs dqa pa args ss Φ)

end fpost

section handlers3
variable {x f : Nat → BitVec 64} {os : OS} {acc : List Byte} {r m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {dqa : DFrac} {pa : Perm} {args : List (BitVec 64)} {ss : List StrR} {Φ : Byte → IP}

/-- Back to the loop after the directive `%t` emitted `o`. -/
theorem fLoop_next {i k js : Nat} {out t o : List Byte} {y g : Nat → BitVec 64} {os' : OS} {s1 ss' : List StrR}
    {b m' : Nat} (hR : FRegs x y (fs.length - (parseDir t).rest.length) (k + (parseDir t).nargs))
    (hg : FAg f g) (hs : SameFds os os')
    (ht : fs.drop i = 37 :: t) (hk : k ≤ args.length) (hj : js ≤ ss.length) (hss : ss.drop js = s1 ++ ss')
    (hD : DirS t (args.drop k) s1 b)
    (hF : FmtS (parseDir t).rest ((args.drop k).drop (parseDir t).nargs) ss' m')
    (hm : out.length + b + m' ≤ m)
    (heo : (101#8 : Byte) ∈ out ∨ EObA (37 :: t) (args.drop k) ∨ ¬ EObA fs args)
    (ho : o.length ≤ b)
    (he : (parseDir t).conv = 101 →
      (args.drop k).getD (parseDir t).valSlot 0 >>> 52#6 &&& 2047#64 ≠ 2047#64 → (101#8 : Byte) ∈ o) :
    slots (x 2 - 128) 5 ∗ osIs os' ∗ sinkAt os' (x 10) (acc ++ out ++ o) (r - out.length - o.length) ∗
      fKeep x f os acc r m dqf pf fs dqa pa args ss Φ ⊢
    fLoop x f os acc r m dqf pf fs dqa pa args ss Φ (fs.length - (parseDir t).rest.length)
      (k + (parseDir t).nargs) (js + s1.length) (out ++ o) y g os' := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := fdir_next ht hk hj hss hD hF hm heo ho he
  rw [List.append_assoc, Nat.sub_sub, ← List.length_append]
  iintro ⟨HS, Hos, Hk, HK⟩
  isplitr; · ipureintro; exact ⟨hR, hg, hs, n1, n2, n3, n4, n5⟩
  isplitl [HS]; · iexact HS
  isplitl [Hos]; · iexact Hos
  isplitl [Hk]; · iexact Hk
  iexact HK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `c128`: signed `fmt_int(o, spec, |v|, v < 0, 10, 0)`. -/
theorem f_c128 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hmr : m ≤ r) (pm : Perm) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ fIH x f os acc r m dqf pf fs dqa pa args ss Φ -∗
      ∀ i k js out t y g os', ⌜(parseDir t).isInt⌝ -∗
        fPost x f os acc r m dqf pf fs dqa pa args ss Φ i k js out t y g os' -∗
        WP (AExpr.run ⟨&__fmt+0x390#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR IH %i %k %js %out %t %y %g %os' %hint ⟨%⟨hR, hg, hs, hP⟩, ⟨%l, %z, HSp⟩, Hos, Hk, HKp⟩
  icases HR with ⟨-, -, -, -, -, -, ⟨%du, %dl, %⟨hdu, hdl⟩, HU, HLw⟩, HN, -, -⟩
  obtain ⟨hy, h2, h9, h18, h19, h20, h21, h22, h23, h24⟩ := hR
  obtain ⟨ht, hk, hj, ⟨s1, ss', b, m', hss, hD, hF, hm⟩, heo⟩ := hP
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hb := hD.2.1 hint
  icases HKp with ⟨HF, HL, HB, HA, HSs, Hbn, Hd, K⟩
  iterate 6 sl_step Hc
  generalize (parseDir t).widthA (List.drop k args) = W at hb ⊢
  generalize (parseDir t).precVA (List.drop k args) = Pr at hb ⊢
  have hsa : (x 2 - 128 + 8).toNat % 8 = 0 := by bv_omega
  sl_regs v hv
  have P := fmt_int_spec (x := v) (f := g) (os := os') (acc := acc ++ out) (r := r - out.length) (left := l)
    (zero := z) (width := W) (prec := Pr) (Φ := Φ)
    (by subst hv; sl_simp) (by subst hv; sl_simp; rw [h2]; bv_omega) (by subst hv; sl_simp; rw [h2]; exact hsa)
    pm pm hpm hpm du dl hdu hdl (by subst hv; sl_simp; generalize y 13 = w; bv_decide)
    (by subst hv; sl_simp; decide) (by subst hv; sl_simp; decide) (by omega)
  subst hv
  simp (disch := decide) only [intK, updX_same, updX_ne, BitVec.reduceAnd] at P
  rw [h2, h9] at P
  rw [h2, h9]
  icases HSp with ⟨H0, HS, Hp, H20, H32⟩
  ihave ⟨HL1, HL⟩ := (slots_split (a := x 2 - 1200) (b := x 2 - 128 - 320) 94 40 (by bv_omega)).1 $$ HL
  iapply P $$ Hc HU HLw HN HL Hos Hk HS [Hp]
  · iapply ptsN_mv (by bv_omega) $$ Hp
  iintro %os'' %x' %o %z' %⟨hcl, hs', hol⟩ HL Hos Hk ⟨Hl, Hz, Hw⟩ Hp
  clear P
  sl_step Hc
  ihave HSp : slots (x 2 - 128) 5 $$ [H0 Hl Hz Hw Hp H20 H32]
  · iapply fSpec_close (sp := x 2 - 128) (l := l) (z := z') (w := W)
    isplitl [H0]; · iexact H0
    isplitl [Hl Hz Hw]
    · isplitl [Hl]; · iexact Hl
      isplitl [Hz]; · iexact Hz
      iexact Hw
    isplitl [Hp]; · iapply ptsN_mv (by bv_omega) $$ Hp
    isplitl [H20]; · iexact H20
    iexact H32
  ihave HL : slots (x 2 - 1200) 134 $$ [HL1 HL]
  · iapply (slots_split (a := x 2 - 1200) (b := x 2 - 128 - 320) 94 40 (by bv_omega)).2
    isplitl [HL1]; · iexact HL1
    iexact HL
  have hxy : ∀ j, j ∉ callerSaved → j ≠ 1 → x' j = y j := fun j a b => by
    have : j ≠ 15 ∧ j ≠ 14 ∧ j ≠ 13 ∧ j ≠ 11 ∧ j ≠ 10 := by
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at a; omega
    rw [hcl j a]; simp (disch := omega) only [updX_ne]
  have hR' : FRegs x x' (fs.length - (parseDir t).rest.length) (k + (parseDir t).nargs) := by
    refine ⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : j ∉ callerSaved ∧ j ≠ 1 := by
        simp only [fClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega
      rw [hxy j this.1 this.2]; exact hy j hj
    all_goals (rw [hxy _ (by decide) (by decide)]; assumption)
  iapply IH
  iapply (fLoop_next (o := o) hR' hg (hs.trans hs') ht hk hj hss hD hF hm heo (by omega)
    (fun hc => absurd hint (by simp [Dir.isInt, hc])))
  isplitl [HSp]; · iexact HSp
  isplitl [Hos]; · iexact Hos
  isplitl [Hk]; · iexact Hk
  isplitl [HF]; · iexact HF
  isplitl [HL]; · iexact HL
  isplitl [HB]; · iexact HB
  isplitl [HA]; · iexact HA
  isplitl [HSs]; · iexact HSs
  isplitl [Hbn]; · iexact Hbn
  isplitl [Hd]; · iexact Hd
  iexact K

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `c168`: unsigned `fmt_int(o, spec, v, 0, base, upper)`. -/
theorem f_c168 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hmr : m ≤ r) (pm : Perm) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ fIH x f os acc r m dqf pf fs dqa pa args ss Φ -∗
      ∀ i k js out t y g os', ⌜(parseDir t).isInt ∧ (y 14 = 10#64 ∨ y 14 = 16#64)⌝ -∗
        fPost x f os acc r m dqf pf fs dqa pa args ss Φ i k js out t y g os' -∗
        WP (AExpr.run ⟨&__fmt+0x3d0#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR IH %i %k %js %out %t %y %g %os' %⟨hint, hbase⟩ ⟨%⟨hR, hg, hs, hP⟩, ⟨%l, %z, HSp⟩, Hos, Hk, HKp⟩
  icases HR with ⟨-, -, -, -, -, -, ⟨%du, %dl, %⟨hdu, hdl⟩, HU, HLw⟩, HN, -, -⟩
  obtain ⟨hy, h2, h9, h18, h19, h20, h21, h22, h23, h24⟩ := hR
  obtain ⟨ht, hk, hj, ⟨s1, ss', b, m', hss, hD, hF, hm⟩, heo⟩ := hP
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hb := hD.2.1 hint
  icases HKp with ⟨HF, HL, HB, HA, HSs, Hbn, Hd, K⟩
  iterate 6 sl_step Hc
  generalize (parseDir t).widthA (List.drop k args) = W at hb ⊢
  generalize (parseDir t).precVA (List.drop k args) = Pr at hb ⊢
  have hsa : (x 2 - 128 + 8).toNat % 8 = 0 := by bv_omega
  sl_regs v hv
  have P := fmt_int_spec (x := v) (f := g) (os := os') (acc := acc ++ out) (r := r - out.length) (left := l)
    (zero := z) (width := W) (prec := Pr) (Φ := Φ)
    (by subst hv; sl_simp) (by subst hv; sl_simp; rw [h2]; bv_omega) (by subst hv; sl_simp; rw [h2]; exact hsa)
    pm pm hpm hpm du dl hdu hdl (by subst hv; sl_simp; simp)
    (by subst hv; sl_simp; rcases hbase with h | h <;> rw [h] <;> decide)
    (by subst hv; sl_simp; rcases hbase with h | h <;> rw [h] <;> decide) (by omega)
  subst hv
  simp (disch := decide) only [intK, updX_same, updX_ne, BitVec.reduceAnd] at P
  rw [h2, h9] at P
  rw [h2, h9]
  icases HSp with ⟨H0, HS, Hp, H20, H32⟩
  ihave ⟨HL1, HL⟩ := (slots_split (a := x 2 - 1200) (b := x 2 - 128 - 320) 94 40 (by bv_omega)).1 $$ HL
  iapply P $$ Hc HU HLw HN HL Hos Hk HS [Hp]
  · iapply ptsN_mv (by bv_omega) $$ Hp
  iintro %os'' %x' %o %z' %⟨hcl, hs', hol⟩ HL Hos Hk ⟨Hl, Hz, Hw⟩ Hp
  clear P
  sl_step Hc
  ihave HSp : slots (x 2 - 128) 5 $$ [H0 Hl Hz Hw Hp H20 H32]
  · iapply fSpec_close (sp := x 2 - 128) (l := l) (z := z') (w := W)
    isplitl [H0]; · iexact H0
    isplitl [Hl Hz Hw]
    · isplitl [Hl]; · iexact Hl
      isplitl [Hz]; · iexact Hz
      iexact Hw
    isplitl [Hp]; · iapply ptsN_mv (by bv_omega) $$ Hp
    isplitl [H20]; · iexact H20
    iexact H32
  ihave HL : slots (x 2 - 1200) 134 $$ [HL1 HL]
  · iapply (slots_split (a := x 2 - 1200) (b := x 2 - 128 - 320) 94 40 (by bv_omega)).2
    isplitl [HL1]; · iexact HL1
    iexact HL
  have hxy : ∀ j, j ∉ callerSaved → j ≠ 1 → x' j = y j := fun j a b => by
    have : j ≠ 15 ∧ j ≠ 13 ∧ j ≠ 11 ∧ j ≠ 10 := by
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at a; omega
    rw [hcl j a]; simp (disch := omega) only [updX_ne]
  have hR' : FRegs x x' (fs.length - (parseDir t).rest.length) (k + (parseDir t).nargs) := by
    refine ⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : j ∉ callerSaved ∧ j ≠ 1 := by
        simp only [fClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega
      rw [hxy j this.1 this.2]; exact hy j hj
    all_goals (rw [hxy _ (by decide) (by decide)]; assumption)
  iapply IH
  iapply (fLoop_next (o := o) hR' hg (hs.trans hs') ht hk hj hss hD hF hm heo (by omega)
    (fun hc => absurd hint (by simp [Dir.isInt, hc])))
  isplitl [HSp]; · iexact HSp
  isplitl [Hos]; · iexact Hos
  isplitl [Hk]; · iexact Hk
  isplitl [HF]; · iexact HF
  isplitl [HL]; · iexact HL
  isplitl [HB]; · iexact HB
  isplitl [HA]; · iexact HA
  isplitl [HSs]; · iexact HSs
  isplitl [Hbn]; · iexact Hbn
  isplitl [Hd]; · iexact Hd
  iexact K

/-- `c120`: a signed value in `a3`. -/
theorem f_c120 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hmr : m ≤ r) (pm : Perm) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ fIH x f os acc r m dqf pf fs dqa pa args ss Φ -∗
      ∀ i k js out t y g os', ⌜(parseDir t).isInt⌝ -∗
        fPost x f os acc r m dqf pf fs dqa pa args ss Φ i k js out t y g os' -∗
        WP (AExpr.run ⟨&__fmt+0x388#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR IH %i %k %js %out %t %y %g %os' %hint ⟨%⟨hR, hg, hs, hP⟩, HSp, Hos, Hk, HKp⟩
  sl_step Hc
  sl_cases hn
  all_goals
    first
      | iapply (f_c128 hx0 hsp hmr pm hpm) $$ Hc HR IH %i %k %js %out %t %_ %g %os' %hint
      | (sl_step Hc; iapply (f_c128 hx0 hsp hmr pm hpm) $$ Hc HR IH %i %k %js %out %t %_ %g %os' %hint)
    isplitr
    · ipureintro
      obtain ⟨hy, h2, h9, h18, h19, h20, h21, h22, h23, h24⟩ := hR
      refine ⟨⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hg, hs, hP⟩
      · have : j ≠ 12 := by
          simp only [fClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj; omega
        first | (simp (disch := omega) only [updX_ne]; exact hy j hj) | exact hy j hj
      all_goals first | (simp (disch := decide) only [updX_ne]; assumption) | assumption
    isplitl [HSp]; · iexact HSp
    isplitl [Hos]; · iexact Hos
    isplitl [Hk]; · iexact Hk
    iexact HKp

/-- `c158`: an unsigned value in `a2`, the conversion in `a3`. -/
theorem f_c158 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hmr : m ≤ r) (pm : Perm) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ fIH x f os acc r m dqf pf fs dqa pa args ss Φ -∗
      ∀ i k js out t y g os', ⌜(parseDir t).isInt⌝ -∗
        fPost x f os acc r m dqf pf fs dqa pa args ss Φ i k js out t y g os' -∗
        WP (AExpr.run ⟨&__fmt+0x3c0#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR IH %i %k %js %out %t %y %g %os' %hint ⟨%⟨hR, hg, hs, hP⟩, HSp, Hos, Hk, HKp⟩
  sl_step Hc; sl_step Hc; sl_step Hc
  have hy0 : y 0 = 0 := by rw [hR.1 0 (by decide), hx0]
  sl_cases hu
  all_goals
    first
      | iapply (f_c168 hx0 hsp hmr pm hpm) $$ Hc HR IH %i %k %js %out %t %_ %g %os' %⟨hint, by sl_simp; simp⟩
      | (sl_step Hc; iapply (f_c168 hx0 hsp hmr pm hpm) $$ Hc HR IH %i %k %js %out %t %_ %g %os'
          %⟨hint, by sl_simp; simp⟩)
    isplitr
    · ipureintro
      obtain ⟨hy, h2, h9, h18, h19, h20, h21, h22, h23, h24⟩ := hR
      refine ⟨⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hg, hs, hP⟩
      · have : j ≠ 14 ∧ j ≠ 15 := by
          simp only [fClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj; omega
        simp (disch := omega) only [updX_ne]; exact hy j hj
      all_goals (simp (disch := decide) only [updX_ne]; assumption)
    isplitl [HSp]; · iexact HSp
    isplitl [Hos]; · iexact Hos
    isplitl [Hk]; · iexact Hk
    iexact HKp

end handlers3


open Lean Meta Elab Tactic in
/-- Run straight-line code and branches up to one of `tgts`, reading an 8-byte value slot `hv`
(split into `hv` and `hhi` for a 4-byte load). -/
partial def slRunCore (hc hv hhi : Ident) (tgts : List Nat) : TacticM Unit := do
  let gs ← getGoals
  let mut out : Array MVarId := #[]
  for g in gs do
    if ← g.isAssigned then continue
    unless (← instantiateMVars (← g.getType)).consumeMData.isAppOfArity ``Iris.ProofMode.Entails' 4 do
      out := out.push g; continue
    setGoals [g]
    let pcE ← slGoalPcExpr g
    if pcE.isAppOfArity ``ite 5 then
      evalTactic (← `(tactic| sl_cases))
    else
      let pc ← slGoalPc g
      if tgts.contains pc then
        out := out.push g; continue
      let some k := pcIndex? pc | throwError "sl_run: {pc} is not in .text"
      match textAt k with
      | .insn i =>
        if i.accessKind == 1 then
          match i with
          | .lw .. | .lwu .. =>
            evalTactic (← `(tactic| ihave ⟨$hv:ident, $hhi:ident⟩ := (ptsN_8_split _).1 $$ $hv:ident))
          | _ => pure ()
          evalTactic (← `(tactic| sl_step $hc:ident with $hv:ident))
        else evalTactic (← `(tactic| sl_step $hc:ident))
      | _ => throwError "sl_run: ecall at {pc}"
    slRunCore hc hv hhi tgts
    out := out ++ (← getGoals)
  setGoals out.toList

open Lean Elab Tactic in
elab "sl_run " hc:ident hv:ident hhi:ident " to " tgts:term:max,+ : tactic => do
  let ns ← tgts.getElems.toList.mapM fun t => do
    let some n := (← liftMacroM <| expandMacros t).isNatLit?
      | throwErrorAt t "expected an address literal"
    pure n
  slRunCore hc hv hhi ns

section loaders
variable {x f : Nat → BitVec 64} {os : OS} {acc : List Byte} {r m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {dqa : DFrac} {pa : Perm} {args : List (BitVec 64)} {ss : List StrR} {Φ : Byte → IP}

/-- Registers after an argument loader: scratch, `s2 = s0 + 8`, `s7 = s9`. -/
def LdRegs (y z : Nat → BitVec 64) : Prop :=
  (∀ j, j ∉ callerSaved → j ≠ 18 → j ≠ 23 → z j = y j) ∧ z 18 = y 8 + 8#64 ∧ z 23 = y 25

/-- A loader's view of the handler state: the value slot, and the way to `fPost`. -/
theorem fDisp_ld (hx0 : x 0 = 0) (hap : (x 12).toNat % 8 = 0) {i k js : Nat} {out t : List Byte}
    {y g : Nat → BitVec 64} {os' : OS} (hha : (parseDir t).hasArg = true) :
    fDisp x f os acc r m dqf pf fs dqa pa args ss Φ i k js out t y g os' ⊢
      ⌜(y 8).toNat % 8 = 0 ∧ y 0 = 0⌝ ∗
      ptsN (y 8) dqa pa 8 (args.getD (k + (parseDir t).valSlot) 0) ∗
      (ptsN (y 8) dqa pa 8 (args.getD (k + (parseDir t).valSlot) 0) -∗ ∀ z, ⌜LdRegs y z⌝ -∗
        fPost x f os acc r m dqf pf fs dqa pa args ss Φ i k js out t z g os') := by
  iintro ⟨%⟨hR, hg, hs, hP⟩, HSp, Hos, Hk, HKp⟩
  obtain ⟨hy, h2, h9, h18, h19, h20, h21, h22, h23, h24, h25, h8⟩ := hR
  have hna : (parseDir t).nargs = (parseDir t).valSlot + 1 := by rw [Dir.nargs_eq, hha]; rfl
  have hka : k + (parseDir t).valSlot < args.length := by
    obtain ⟨-, -, -, ⟨s1, ss', b, m', -, hD, -⟩, -⟩ := hP
    have := hD.1; simp at this; omega
  icases HKp with ⟨HF, HL, HB, HA, HSs, Hbn, Hd, K⟩
  ihave ⟨Hv, HAw⟩ := argsAt_get args (k + (parseDir t).valSlot) (x 12) hka $$ HA
  rw [← h8]
  isplitr
  · ipureintro; exact ⟨by rw [h8]; bv_omega, (hy 0 (by decide)).trans hx0⟩
  isplitl [Hv]; · iexact Hv
  iintro Hv %z %⟨hz, hz18, hz23⟩
  ihave HA := HAw $$ Hv
  isplitr
  · ipureintro
    refine ⟨⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hg, hs, hP⟩
    · have : j ∉ callerSaved ∧ j ≠ 18 ∧ j ≠ 23 := by
        simp only [fClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega
      rw [hz j this.1 this.2.1 this.2.2]; exact hy j hj
    · rw [hz 2 (by decide) (by decide) (by decide), h2]
    · rw [hz 9 (by decide) (by decide) (by decide), h9]
    · rw [hz18, h8, hna, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    · rw [hz 19 (by decide) (by decide) (by decide), h19]
    · rw [hz 20 (by decide) (by decide) (by decide), h20]
    · rw [hz 21 (by decide) (by decide) (by decide), h21]
    · rw [hz 22 (by decide) (by decide) (by decide), h22]
    · rw [hz23, h25]
    · rw [hz 24 (by decide) (by decide) (by decide), h24]
  isplitl [HSp]; · iexact HSp
  isplitl [Hos]; · iexact Hos
  isplitl [Hk]; · iexact Hk
  isplitl [HF]; · iexact HF
  isplitl [HL]; · iexact HL
  isplitl [HB]; · iexact HB
  isplitl [HA]; · iexact HA
  isplitl [HSs]; · iexact HSs
  isplitl [Hbn]; · iexact Hbn
  isplitl [Hd]; · iexact Hd
  iexact K

theorem Dir.isInt_hasArg {d : Dir} (h : d.isInt = true) : d.hasArg = true := by simp [Dir.hasArg, h]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `c108`: %hd: `lw`, sign-extend a half. -/
theorem f_c108 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hap : (x 12).toNat % 8 = 0)
    (hpa : pa.r = true) (hmr : m ≤ r) (pm : Perm) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ fIH x f os acc r m dqf pf fs dqa pa args ss Φ -∗
      ∀ i k js out t y g os', ⌜(parseDir t).isInt⌝ -∗
        fDisp x f os acc r m dqf pf fs dqa pa args ss Φ i k js out t y g os' -∗
        WP (AExpr.run ⟨&__fmt+0x370#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR IH %i %k %js %out %t %y %g %os' %hint HD
  ihave ⟨%⟨hal, hy0⟩, Hv, HW⟩ := fDisp_ld hx0 hap (Dir.isInt_hasArg hint) $$ HD
  have hal4 : (y 8).toNat % 4 = 0 := by omega
  sl_run Hc Hv Hhi to &__fmt+0x388, &__fmt+0x3c0
  all_goals
    first
      | ihave HP := HW $$ Hv
      | (ihave HP := HW $$ [Hv Hhi]
         · iapply (ptsN_8_split _).2; isplitl [Hv]; · iexact Hv
           iexact Hhi)
    first
      | iapply (f_c120 hx0 hsp hmr pm hpm) $$ Hc HR IH %i %k %js %out %t %_ %g %os' %hint
      | iapply (f_c158 hx0 hsp hmr pm hpm) $$ Hc HR IH %i %k %js %out %t %_ %g %os' %hint
    iapply HP
    ipureintro
    refine ⟨fun j h1 h2 h3 => ?_, ?_, ?_⟩
    · simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h1
      simp (disch := omega) only [updX_ne]
    all_goals simp (disch := decide) only [updX_ne, updX_same]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `c30c`: %d: `lw`. -/
theorem f_c30c (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hap : (x 12).toNat % 8 = 0)
    (hpa : pa.r = true) (hmr : m ≤ r) (pm : Perm) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ fIH x f os acc r m dqf pf fs dqa pa args ss Φ -∗
      ∀ i k js out t y g os', ⌜(parseDir t).isInt⌝ -∗
        fDisp x f os acc r m dqf pf fs dqa pa args ss Φ i k js out t y g os' -∗
        WP (AExpr.run ⟨&__fmt+0x574#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR IH %i %k %js %out %t %y %g %os' %hint HD
  ihave ⟨%⟨hal, hy0⟩, Hv, HW⟩ := fDisp_ld hx0 hap (Dir.isInt_hasArg hint) $$ HD
  have hal4 : (y 8).toNat % 4 = 0 := by omega
  sl_run Hc Hv Hhi to &__fmt+0x388, &__fmt+0x3c0
  all_goals
    first
      | ihave HP := HW $$ Hv
      | (ihave HP := HW $$ [Hv Hhi]
         · iapply (ptsN_8_split _).2; isplitl [Hv]; · iexact Hv
           iexact Hhi)
    first
      | iapply (f_c120 hx0 hsp hmr pm hpm) $$ Hc HR IH %i %k %js %out %t %_ %g %os' %hint
      | iapply (f_c158 hx0 hsp hmr pm hpm) $$ Hc HR IH %i %k %js %out %t %_ %g %os' %hint
    iapply HP
    ipureintro
    refine ⟨fun j h1 h2 h3 => ?_, ?_, ?_⟩
    · simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h1
      simp (disch := omega) only [updX_ne]
    all_goals simp (disch := decide) only [updX_ne, updX_same]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `c184`: %ld: `ld`. -/
theorem f_c184 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hap : (x 12).toNat % 8 = 0)
    (hpa : pa.r = true) (hmr : m ≤ r) (pm : Perm) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ fIH x f os acc r m dqf pf fs dqa pa args ss Φ -∗
      ∀ i k js out t y g os', ⌜(parseDir t).isInt⌝ -∗
        fDisp x f os acc r m dqf pf fs dqa pa args ss Φ i k js out t y g os' -∗
        WP (AExpr.run ⟨&__fmt+0x3ec#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR IH %i %k %js %out %t %y %g %os' %hint HD
  ihave ⟨%⟨hal, hy0⟩, Hv, HW⟩ := fDisp_ld hx0 hap (Dir.isInt_hasArg hint) $$ HD
  have hal4 : (y 8).toNat % 4 = 0 := by omega
  sl_run Hc Hv Hhi to &__fmt+0x388, &__fmt+0x3c0
  all_goals
    first
      | ihave HP := HW $$ Hv
      | (ihave HP := HW $$ [Hv Hhi]
         · iapply (ptsN_8_split _).2; isplitl [Hv]; · iexact Hv
           iexact Hhi)
    first
      | iapply (f_c120 hx0 hsp hmr pm hpm) $$ Hc HR IH %i %k %js %out %t %_ %g %os' %hint
      | iapply (f_c158 hx0 hsp hmr pm hpm) $$ Hc HR IH %i %k %js %out %t %_ %g %os' %hint
    iapply HP
    ipureintro
    refine ⟨fun j h1 h2 h3 => ?_, ?_, ?_⟩
    · simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h1
      simp (disch := omega) only [updX_ne]
    all_goals simp (disch := decide) only [updX_ne, updX_same]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `c1d4`: %zd: `ld`. -/
theorem f_c1d4 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hap : (x 12).toNat % 8 = 0)
    (hpa : pa.r = true) (hmr : m ≤ r) (pm : Perm) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ fIH x f os acc r m dqf pf fs dqa pa args ss Φ -∗
      ∀ i k js out t y g os', ⌜(parseDir t).isInt⌝ -∗
        fDisp x f os acc r m dqf pf fs dqa pa args ss Φ i k js out t y g os' -∗
        WP (AExpr.run ⟨&__fmt+0x43c#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR IH %i %k %js %out %t %y %g %os' %hint HD
  ihave ⟨%⟨hal, hy0⟩, Hv, HW⟩ := fDisp_ld hx0 hap (Dir.isInt_hasArg hint) $$ HD
  have hal4 : (y 8).toNat % 4 = 0 := by omega
  sl_run Hc Hv Hhi to &__fmt+0x388, &__fmt+0x3c0
  all_goals
    first
      | ihave HP := HW $$ Hv
      | (ihave HP := HW $$ [Hv Hhi]
         · iapply (ptsN_8_split _).2; isplitl [Hv]; · iexact Hv
           iexact Hhi)
    first
      | iapply (f_c120 hx0 hsp hmr pm hpm) $$ Hc HR IH %i %k %js %out %t %_ %g %os' %hint
      | iapply (f_c158 hx0 hsp hmr pm hpm) $$ Hc HR IH %i %k %js %out %t %_ %g %os' %hint
    iapply HP
    ipureintro
    refine ⟨fun j h1 h2 h3 => ?_, ?_, ?_⟩
    · simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h1
      simp (disch := omega) only [updX_ne]
    all_goals simp (disch := decide) only [updX_ne, updX_same]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `c228`: %lld: `ld`. -/
theorem f_c228 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hap : (x 12).toNat % 8 = 0)
    (hpa : pa.r = true) (hmr : m ≤ r) (pm : Perm) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ fIH x f os acc r m dqf pf fs dqa pa args ss Φ -∗
      ∀ i k js out t y g os', ⌜(parseDir t).isInt⌝ -∗
        fDisp x f os acc r m dqf pf fs dqa pa args ss Φ i k js out t y g os' -∗
        WP (AExpr.run ⟨&__fmt+0x490#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR IH %i %k %js %out %t %y %g %os' %hint HD
  ihave ⟨%⟨hal, hy0⟩, Hv, HW⟩ := fDisp_ld hx0 hap (Dir.isInt_hasArg hint) $$ HD
  have hal4 : (y 8).toNat % 4 = 0 := by omega
  sl_run Hc Hv Hhi to &__fmt+0x388, &__fmt+0x3c0
  all_goals
    first
      | ihave HP := HW $$ Hv
      | (ihave HP := HW $$ [Hv Hhi]
         · iapply (ptsN_8_split _).2; isplitl [Hv]; · iexact Hv
           iexact Hhi)
    first
      | iapply (f_c120 hx0 hsp hmr pm hpm) $$ Hc HR IH %i %k %js %out %t %_ %g %os' %hint
      | iapply (f_c158 hx0 hsp hmr pm hpm) $$ Hc HR IH %i %k %js %out %t %_ %g %os' %hint
    iapply HP
    ipureintro
    refine ⟨fun j h1 h2 h3 => ?_, ?_, ?_⟩
    · simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h1
      simp (disch := omega) only [updX_ne]
    all_goals simp (disch := decide) only [updX_ne, updX_same]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `c1b0`: %hhd: `lw`, sign-extend a byte. -/
theorem f_c1b0 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hap : (x 12).toNat % 8 = 0)
    (hpa : pa.r = true) (hmr : m ≤ r) (pm : Perm) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ fIH x f os acc r m dqf pf fs dqa pa args ss Φ -∗
      ∀ i k js out t y g os', ⌜(parseDir t).isInt⌝ -∗
        fDisp x f os acc r m dqf pf fs dqa pa args ss Φ i k js out t y g os' -∗
        WP (AExpr.run ⟨&__fmt+0x418#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR IH %i %k %js %out %t %y %g %os' %hint HD
  ihave ⟨%⟨hal, hy0⟩, Hv, HW⟩ := fDisp_ld hx0 hap (Dir.isInt_hasArg hint) $$ HD
  have hal4 : (y 8).toNat % 4 = 0 := by omega
  sl_run Hc Hv Hhi to &__fmt+0x388, &__fmt+0x3c0
  all_goals
    first
      | ihave HP := HW $$ Hv
      | (ihave HP := HW $$ [Hv Hhi]
         · iapply (ptsN_8_split _).2; isplitl [Hv]; · iexact Hv
           iexact Hhi)
    first
      | iapply (f_c120 hx0 hsp hmr pm hpm) $$ Hc HR IH %i %k %js %out %t %_ %g %os' %hint
      | iapply (f_c158 hx0 hsp hmr pm hpm) $$ Hc HR IH %i %k %js %out %t %_ %g %os' %hint
    iapply HP
    ipureintro
    refine ⟨fun j h1 h2 h3 => ?_, ?_, ?_⟩
    · simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h1
      simp (disch := omega) only [updX_ne]
    all_goals simp (disch := decide) only [updX_ne, updX_same]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `c144`: %u/%x/%X: `ld` or `lwu`. -/
theorem f_c144 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hap : (x 12).toNat % 8 = 0)
    (hpa : pa.r = true) (hmr : m ≤ r) (pm : Perm) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ fIH x f os acc r m dqf pf fs dqa pa args ss Φ -∗
      ∀ i k js out t y g os', ⌜(parseDir t).isInt⌝ -∗
        fDisp x f os acc r m dqf pf fs dqa pa args ss Φ i k js out t y g os' -∗
        WP (AExpr.run ⟨&__fmt+0x3ac#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR IH %i %k %js %out %t %y %g %os' %hint HD
  ihave ⟨%⟨hal, hy0⟩, Hv, HW⟩ := fDisp_ld hx0 hap (Dir.isInt_hasArg hint) $$ HD
  have hal4 : (y 8).toNat % 4 = 0 := by omega
  sl_run Hc Hv Hhi to &__fmt+0x388, &__fmt+0x3c0
  all_goals
    first
      | ihave HP := HW $$ Hv
      | (ihave HP := HW $$ [Hv Hhi]
         · iapply (ptsN_8_split _).2; isplitl [Hv]; · iexact Hv
           iexact Hhi)
    first
      | iapply (f_c120 hx0 hsp hmr pm hpm) $$ Hc HR IH %i %k %js %out %t %_ %g %os' %hint
      | iapply (f_c158 hx0 hsp hmr pm hpm) $$ Hc HR IH %i %k %js %out %t %_ %g %os' %hint
    iapply HP
    ipureintro
    refine ⟨fun j h1 h2 h3 => ?_, ?_, ?_⟩
    · simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h1
      simp (disch := omega) only [updX_ne]
    all_goals simp (disch := decide) only [updX_ne, updX_same]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `c3e8`: %i: by length. -/
theorem f_c3e8 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hap : (x 12).toNat % 8 = 0)
    (hpa : pa.r = true) (hmr : m ≤ r) (pm : Perm) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ fIH x f os acc r m dqf pf fs dqa pa args ss Φ -∗
      ∀ i k js out t y g os', ⌜(parseDir t).isInt⌝ -∗
        fDisp x f os acc r m dqf pf fs dqa pa args ss Φ i k js out t y g os' -∗
        WP (AExpr.run ⟨&__fmt+0x650#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR IH %i %k %js %out %t %y %g %os' %hint HD
  ihave ⟨%⟨hal, hy0⟩, Hv, HW⟩ := fDisp_ld hx0 hap (Dir.isInt_hasArg hint) $$ HD
  have hal4 : (y 8).toNat % 4 = 0 := by omega
  sl_run Hc Hv Hhi to &__fmt+0x388, &__fmt+0x3c0
  all_goals
    first
      | ihave HP := HW $$ Hv
      | (ihave HP := HW $$ [Hv Hhi]
         · iapply (ptsN_8_split _).2; isplitl [Hv]; · iexact Hv
           iexact Hhi)
    first
      | iapply (f_c120 hx0 hsp hmr pm hpm) $$ Hc HR IH %i %k %js %out %t %_ %g %os' %hint
      | iapply (f_c158 hx0 hsp hmr pm hpm) $$ Hc HR IH %i %k %js %out %t %_ %g %os' %hint
    iapply HP
    ipureintro
    refine ⟨fun j h1 h2 h3 => ?_, ?_, ?_⟩
    · simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h1
      simp (disch := omega) only [updX_ne]
    all_goals simp (disch := decide) only [updX_ne, updX_same]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `c26c`: %hu/%hhu: `lw`, zero-extend. -/
theorem f_c26c (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hap : (x 12).toNat % 8 = 0)
    (hpa : pa.r = true) (hmr : m ≤ r) (pm : Perm) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ fIH x f os acc r m dqf pf fs dqa pa args ss Φ -∗
      ∀ i k js out t y g os', ⌜(parseDir t).isInt⌝ -∗
        fDisp x f os acc r m dqf pf fs dqa pa args ss Φ i k js out t y g os' -∗
        WP (AExpr.run ⟨&__fmt+0x4d4#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR IH %i %k %js %out %t %y %g %os' %hint HD
  ihave ⟨%⟨hal, hy0⟩, Hv, HW⟩ := fDisp_ld hx0 hap (Dir.isInt_hasArg hint) $$ HD
  have hal4 : (y 8).toNat % 4 = 0 := by omega
  sl_run Hc Hv Hhi to &__fmt+0x388, &__fmt+0x3c0
  all_goals
    first
      | ihave HP := HW $$ Hv
      | (ihave HP := HW $$ [Hv Hhi]
         · iapply (ptsN_8_split _).2; isplitl [Hv]; · iexact Hv
           iexact Hhi)
    first
      | iapply (f_c120 hx0 hsp hmr pm hpm) $$ Hc HR IH %i %k %js %out %t %_ %g %os' %hint
      | iapply (f_c158 hx0 hsp hmr pm hpm) $$ Hc HR IH %i %k %js %out %t %_ %g %os' %hint
    iapply HP
    ipureintro
    refine ⟨fun j h1 h2 h3 => ?_, ?_, ?_⟩
    · simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h1
      simp (disch := omega) only [updX_ne]
    all_goals simp (disch := decide) only [updX_ne, updX_same]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `c2c0`: %hi/%hhi: `lw`, sign-extend. -/
theorem f_c2c0 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hap : (x 12).toNat % 8 = 0)
    (hpa : pa.r = true) (hmr : m ≤ r) (pm : Perm) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ fIH x f os acc r m dqf pf fs dqa pa args ss Φ -∗
      ∀ i k js out t y g os', ⌜(parseDir t).isInt⌝ -∗
        fDisp x f os acc r m dqf pf fs dqa pa args ss Φ i k js out t y g os' -∗
        WP (AExpr.run ⟨&__fmt+0x528#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR IH %i %k %js %out %t %y %g %os' %hint HD
  ihave ⟨%⟨hal, hy0⟩, Hv, HW⟩ := fDisp_ld hx0 hap (Dir.isInt_hasArg hint) $$ HD
  have hal4 : (y 8).toNat % 4 = 0 := by omega
  sl_run Hc Hv Hhi to &__fmt+0x388, &__fmt+0x3c0
  all_goals
    first
      | ihave HP := HW $$ Hv
      | (ihave HP := HW $$ [Hv Hhi]
         · iapply (ptsN_8_split _).2; isplitl [Hv]; · iexact Hv
           iexact Hhi)
    first
      | iapply (f_c120 hx0 hsp hmr pm hpm) $$ Hc HR IH %i %k %js %out %t %_ %g %os' %hint
      | iapply (f_c158 hx0 hsp hmr pm hpm) $$ Hc HR IH %i %k %js %out %t %_ %g %os' %hint
    iapply HP
    ipureintro
    refine ⟨fun j h1 h2 h3 => ?_, ?_, ?_⟩
    · simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h1
      simp (disch := omega) only [updX_ne]
    all_goals simp (disch := decide) only [updX_ne, updX_same]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `c2b0`: %lu: `ld`. -/
theorem f_c2b0 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hap : (x 12).toNat % 8 = 0)
    (hpa : pa.r = true) (hmr : m ≤ r) (pm : Perm) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ fIH x f os acc r m dqf pf fs dqa pa args ss Φ -∗
      ∀ i k js out t y g os', ⌜(parseDir t).isInt⌝ -∗
        fDisp x f os acc r m dqf pf fs dqa pa args ss Φ i k js out t y g os' -∗
        WP (AExpr.run ⟨&__fmt+0x518#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR IH %i %k %js %out %t %y %g %os' %hint HD
  ihave ⟨%⟨hal, hy0⟩, Hv, HW⟩ := fDisp_ld hx0 hap (Dir.isInt_hasArg hint) $$ HD
  have hal4 : (y 8).toNat % 4 = 0 := by omega
  sl_run Hc Hv Hhi to &__fmt+0x388, &__fmt+0x3c0
  all_goals
    first
      | ihave HP := HW $$ Hv
      | (ihave HP := HW $$ [Hv Hhi]
         · iapply (ptsN_8_split _).2; isplitl [Hv]; · iexact Hv
           iexact Hhi)
    first
      | iapply (f_c120 hx0 hsp hmr pm hpm) $$ Hc HR IH %i %k %js %out %t %_ %g %os' %hint
      | iapply (f_c158 hx0 hsp hmr pm hpm) $$ Hc HR IH %i %k %js %out %t %_ %g %os' %hint
    iapply HP
    ipureintro
    refine ⟨fun j h1 h2 h3 => ?_, ?_, ?_⟩
    · simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h1
      simp (disch := omega) only [updX_ne]
    all_goals simp (disch := decide) only [updX_ne, updX_same]

end loaders


section strs
variable {g : Nat → BitVec 64} {a : Addr} {dq : DFrac} {p : Perm} {bs : List Byte} {Φ : Byte → IP}

/-- The `%s` length loop without a precision (`c344`). -/
theorem s_loopU (hr : p.r = true) (h0 : 0 ∉ bs) (y : Nat → BitVec 64) :
    ⊢ textCode -∗
      (∀ n y', ⌜(∀ j, j ≠ 13 → j ≠ 16 → y' j = y j) ∧ y' 16 = BitVec.ofNat 64 n ∧ n ≤ bs.length⌝ -∗
        bytesQ a dq p (bs ++ [0]) -∗ WP (AExpr.run ⟨&__fmt+0x5d8#64, y', g⟩) {{ Φ }}) -∗
      ∀ i y', ⌜(∀ j, j ≠ 13 → j ≠ 16 → y' j = y j) ∧ y' 16 = BitVec.ofNat 64 i ∧ i ≤ bs.length ∧
          y 0 = 0 ∧ y 15 = a ∧ (y 14).slt 0⌝ -∗
        bytesQ a dq p (bs ++ [0]) -∗ WP (AExpr.run ⟨&__fmt+0x5ac#64, y', g⟩) {{ Φ }} := by
  iintro #Hc K
  iloeb as IH
  iintro %i %y' %⟨hy, h16, hi, hy0, h15, hneg⟩ HB
  have hy0' : y' 0 = 0 := (hy 0 (by decide) (by decide)).trans hy0
  sl_step Hc
  rw [hy 15 (by decide) (by decide), h15, h16]
  ihave ⟨Hb, Hw⟩ := bytesQ_read (bs ++ [0]) i a (by simp; omega) $$ HB
  sl_step Hc with Hb
  ihave HB := Hw $$ Hb
  sl_step Hc
  sl_cases hz
  · have hl := cstr_getD_zero h0 hi ((setWidth_byte_eq_zero _).1 hz)
    iapply K $$ %i %_ %_ HB
    refine ⟨fun j ha hb => ?_, ?_, hi⟩
    · simp (disch := omega) only [updX_ne]; exact hy j ha hb
    · simp (disch := decide) only [updX_ne]; exact h16
  · have hl : i < bs.length := by
      rcases Nat.lt_or_eq_of_le hi with h | h
      · exact h
      · exact absurd ((setWidth_byte_eq_zero _).2 (h ▸ cstr_getD_len bs)) hz
    sl_step Hc; sl_step Hc
    sl_cases hl
    · iapply IH $$ K %(i + 1) %_ [] HB
      ipureintro
      refine ⟨fun j ha hb => ?_, ?_, by omega, trivial, trivial, hneg⟩
      · simp (disch := omega) only [updX_ne]; exact hy j ha hb
      · simp (disch := decide) only [updX_same]; rw [h16]; bv_omega
    · rw [hy 14 (by decide) (by decide)] at hl; exact absurd hneg hl

/-- The `%s` length loop with a precision (`c35c`). -/
theorem s_loopB (hr : p.r = true) (h0 : 0 ∉ bs) (y : Nat → BitVec 64) :
    ⊢ textCode -∗
      (∀ n y', ⌜(∀ j, j ≠ 13 → j ≠ 16 → y' j = y j) ∧ y' 16 = BitVec.ofNat 64 n ∧ n ≤ bs.length⌝ -∗
        bytesQ a dq p (bs ++ [0]) -∗ WP (AExpr.run ⟨&__fmt+0x5d8#64, y', g⟩) {{ Φ }}) -∗
      ∀ i y', ⌜(∀ j, j ≠ 13 → j ≠ 16 → y' j = y j) ∧ y' 16 = BitVec.ofNat 64 i ∧ i ≤ bs.length ∧
          y 0 = 0 ∧ y 15 = a⌝ -∗
        bytesQ a dq p (bs ++ [0]) -∗ WP (AExpr.run ⟨&__fmt+0x5c4#64, y', g⟩) {{ Φ }} := by
  iintro #Hc K
  iloeb as IH
  iintro %i %y' %⟨hy, h16, hi, hy0, h15⟩ HB
  have hy0' : y' 0 = 0 := (hy 0 (by decide) (by decide)).trans hy0
  sl_step Hc
  rw [hy 15 (by decide) (by decide), h15, h16]
  ihave ⟨Hb, Hw⟩ := bytesQ_read (bs ++ [0]) i a (by simp; omega) $$ HB
  sl_step Hc with Hb
  ihave HB := Hw $$ Hb
  sl_step Hc
  sl_cases hz
  · have hl := cstr_getD_zero h0 hi ((setWidth_byte_eq_zero _).1 hz)
    iapply K $$ %i %_ %_ HB
    refine ⟨fun j ha hb => ?_, ?_, hi⟩
    · simp (disch := omega) only [updX_ne]; exact hy j ha hb
    · simp (disch := decide) only [updX_ne]; exact h16
  · have hl : i < bs.length := by
      rcases Nat.lt_or_eq_of_le hi with h | h
      · exact h
      · exact absurd ((setWidth_byte_eq_zero _).2 (h ▸ cstr_getD_len bs)) hz
    sl_step Hc; sl_step Hc
    sl_cases hc
    · iapply IH $$ K %(i + 1) %_ [] HB
      ipureintro
      refine ⟨fun j ha hb => ?_, ?_, by omega, trivial, trivial⟩
      · simp (disch := omega) only [updX_ne]; exact hy j ha hb
      · simp (disch := decide) only [updX_same]; rw [h16]; bv_omega
    · iapply K $$ %(i + 1) %_ %_ HB
      refine ⟨fun j ha hb => ?_, ?_, by omega⟩
      · simp (disch := omega) only [updX_ne]; exact hy j ha hb
      · simp (disch := decide) only [updX_same]; rw [h16]; bv_omega

/-- `strnlen` of `%s` at `c340`: `a5` the string, `a6 = 0`, `a4` the precision. -/
theorem s_len (hr : p.r = true) (h0 : 0 ∉ bs) (y : Nat → BitVec 64) (hy0 : y 0 = 0) (h15 : y 15 = a)
    (h16 : y 16 = 0#64) :
    ⊢ textCode -∗ bytesQ a dq p (bs ++ [0]) -∗
      (∀ n y', ⌜(∀ j, j ≠ 13 → j ≠ 16 → y' j = y j) ∧ y' 16 = BitVec.ofNat 64 n ∧ n ≤ bs.length⌝ -∗
        bytesQ a dq p (bs ++ [0]) -∗ WP (AExpr.run ⟨&__fmt+0x5d8#64, y', g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&__fmt+0x5a8#64, y, g⟩) {{ Φ }} := by
  iintro #Hc HB K
  sl_step Hc
  sl_cases hn
  · sl_step Hc
    sl_cases hc
    · iapply K $$ %0 %y %_ HB
      exact ⟨fun _ _ _ => rfl, h16, by omega⟩
    · iapply (s_loopB hr h0 y) $$ Hc K %0 %y %_ HB
      exact ⟨fun _ _ _ => rfl, h16, by omega, hy0, h15⟩
  · iapply (s_loopU hr h0 y) $$ Hc K %0 %y %_ HB
    exact ⟨fun _ _ _ => rfl, h16, by omega, hy0, h15, by simpa using hn⟩

end strs

section stail
variable {x f : Nat → BitVec 64} {os : OS} {acc : List Byte} {r m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {dqa : DFrac} {pa : Perm} {args : List (BitVec 64)} {ss : List StrR} {Φ : Byte → IP}
  {a : Addr} {dq : DFrac} {p : Perm} {bs : List Byte}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- The `%s` tail from `c340`: measure the string `bs` at `a5`, then `field`. -/
theorem s_tail (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hmr : m ≤ r) (hr64 : r < 2 ^ 64)
    (hr : p.r = true) (h0 : 0 ∉ bs) {i k js : Nat} {out t : List Byte} {y g : Nat → BitVec 64} {os' : OS}
    {s1 ss' : List StrR} {b m' : Nat}
    (hR : FRegs x y (fs.length - (parseDir t).rest.length) (k + (parseDir t).nargs))
    (hg : FAg f g) (hs : SameFds os os')
    (ht : fs.drop i = 37 :: t) (hk : k ≤ args.length) (hj : js ≤ ss.length) (hss : ss.drop js = s1 ++ ss')
    (hD : DirS t (args.drop k) s1 b)
    (hF : FmtS (parseDir t).rest ((args.drop k).drop (parseDir t).nargs) ss' m')
    (hm : out.length + b + m' ≤ m)
    (heo : (101#8 : Byte) ∈ out ∨ EObA (37 :: t) (args.drop k) ∨ ¬ EObA fs args)
    (hc : (parseDir t).conv = 115) (hbs : max ((parseDir t).widthA (args.drop k)).toNat bs.length ≤ b)
    (h15 : y 15 = a) (h16 : y 16 = 0#64) :
    ⊢ textCode -∗ fIH x f os acc r m dqf pf fs dqa pa args ss Φ -∗
      (∃ left zero, fSpec (x 2 - 128) left zero ((parseDir t).widthA (args.drop k))
        ((parseDir t).precVA (args.drop k))) -∗
      osIs os' -∗ sinkAt os' (x 10) (acc ++ out) (r - out.length) -∗
      fFrame x -∗ slots (x 2 - 1200) 134 -∗ bytesQ (x 11) dqf pf (fs ++ [0]) -∗ argsAt (x 12) dqa pa args -∗
      bnAt eBn -∗ anyBytes eDig 780 -∗ fmtK x f os acc r m dqf pf fs dqa pa args ss Φ -∗
      bytesQ a dq p (bs ++ [0]) -∗ (bytesQ a dq p (bs ++ [0]) -∗ strsAt ss) -∗
      WP (AExpr.run ⟨&__fmt+0x5a8#64, y, g⟩) {{ Φ }} := by
  iintro #Hc IH ⟨%l, %z, HSp⟩ Hos Hk HF HL HB HA Hbn Hd K Hs HSw
  obtain ⟨hy, h2, h9, h18, h19, h20, h21, h22, h23, h24⟩ := hR
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  iapply (s_len hr h0 y hy0 h15 h16) $$ Hc Hs
  iintro %n %y' %⟨hy', h16', hn⟩ Hs
  have hy0' : y' 0 = 0 := (hy' 0 (by decide) (by decide)).trans hy0
  generalize hW : (parseDir t).widthA (List.drop k args) = W at hbs
  generalize (parseDir t).precVA (List.drop k args) = Pr
  icases HSp with ⟨H0, ⟨Hl, Hz, Hw⟩, Hp, H20, H32⟩
  have hy2 : y' 2 = x 2 - 128 := (hy' 2 (by decide) (by decide)).trans h2
  iterate 5 sl_step Hc
  rw [hy2]
  sl_step Hc with Hz
  have hfl : (fieldOut l 0 W [] 0 (bs.take n)).length ≤ b := by
    rw [fieldOut_len']; simp only [fieldFill, List.length_nil, List.length_take]; omega
  have hsa : (x 2 - 128 + 8).toNat % 8 = 0 := by bv_omega
  ihave ⟨Hb1, Hb2⟩ := (bytesQ_split (bs ++ [0]) n a).1 $$ Hs
  rw [List.take_append_of_le_length hn]
  sl_step Hc
  sl_regs v hv
  have P := field_spec (x := v) (f := g) (os := os') (acc := acc ++ out) (r := r - out.length) (left := l)
    (zero := 0) (width := W) (dqp := dq) (pp := p) (pre := []) (zeros := 0) (dqb := dq)
    (pb := p) (body := bs.take n) (Φ := Φ)
    (by subst hv; sl_simp) (by subst hv; sl_simp; bv_omega)
    (by subst hv; sl_simp; exact hsa) hr hr
    (by subst hv; sl_simp; rfl) (by subst hv; sl_simp; rfl)
    (by subst hv; sl_simp; rw [h16']; simp only [List.length_take]; congr; omega)
    (by simp only [List.length_nil, List.length_take]; omega) (by omega)
  subst hv
  simp (disch := decide) only [fieldK, updX_same, updX_ne, BitVec.reduceAnd] at P
  rw [hy' 9 (by decide) (by decide), h9]
  try rw [hy2] at P
  try rw [hy' 15 (by decide) (by decide), h15] at P
  try rw [hy' 9 (by decide) (by decide), h9] at P
  ihave ⟨HL1, HL⟩ := (slots_split (a := x 2 - 1200) (b := x 2 - 128 - 272) 100 34 (by bv_omega)).1 $$ HL
  ihave HS : specAt (x 2 - 128 + 8) l 0 W $$ [Hl Hz Hw]
  · isplitl [Hl]; · iexact Hl
    isplitl [Hz]; · iexact Hz
    iexact Hw
  iapply P $$ Hc HL Hos Hk HS [] Hb1
  · simp only [bytesQ_nil]; iempintro
  iintro %os'' %x' %⟨hcl, hs'⟩ HL Hos Hk ⟨Hl, Hz, Hw⟩ - Hb1
  clear P
  sl_step Hc
  ihave Hs := (bytesQ_split (bs ++ [0]) n a).2 $$ [Hb1 Hb2]
  · rw [List.take_append_of_le_length hn]; isplitl [Hb1]; · iexact Hb1
    iexact Hb2
  ihave HSs := HSw $$ Hs
  ihave HSp : slots (x 2 - 128) 5 $$ [H0 Hl Hz Hw Hp H20 H32]
  · iapply fSpec_close (sp := x 2 - 128) (l := l) (z := 0) (w := W)
    isplitl [H0]; · iexact H0
    isplitl [Hl Hz Hw]
    · isplitl [Hl]; · iexact Hl
      isplitl [Hz]; · iexact Hz
      iexact Hw
    isplitl [Hp]; · iexact Hp
    isplitl [H20]; · iexact H20
    iexact H32
  ihave HL : slots (x 2 - 1200) 134 $$ [HL1 HL]
  · iapply (slots_split (a := x 2 - 1200) (b := x 2 - 128 - 272) 100 34 (by bv_omega)).2
    isplitl [HL1]; · iexact HL1
    iexact HL
  have hxy : ∀ j, j ∉ callerSaved → j ≠ 1 → x' j = y j := fun j a b => by
    have : j ≠ 16 ∧ j ≠ 14 ∧ j ≠ 13 ∧ j ≠ 12 ∧ j ≠ 11 ∧ j ≠ 10 := by
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at a; omega
    rw [hcl j a]; simp (disch := omega) only [updX_ne]; exact hy' j this.2.2.1 this.1
  have hR' : FRegs x x' (fs.length - (parseDir t).rest.length) (k + (parseDir t).nargs) := by
    refine ⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : j ∉ callerSaved ∧ j ≠ 1 := by
        simp only [fClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega
      rw [hxy j this.1 this.2]; exact hy j hj
    all_goals (rw [hxy _ (by decide) (by decide)]; assumption)
  iapply IH
  iapply (fLoop_next (o := fieldOut l 0 W [] 0 (bs.take n)) hR' hg (hs.trans hs') ht hk hj hss hD hF hm heo hfl
    (fun hc' => absurd (hc.symm.trans hc') (by decide)))
  isplitl [HSp]; · iexact HSp
  isplitl [Hos]; · iexact Hos
  isplitl [Hk]; · iexact Hk
  isplitl [HF]; · iexact HF
  isplitl [HL]; · iexact HL
  isplitl [HB]; · iexact HB
  isplitl [HA]; · iexact HA
  isplitl [HSs]; · iexact HSs
  isplitl [Hbn]; · iexact Hbn
  isplitl [Hd]; · iexact Hd
  iexact K

theorem bytesQ_nul (a : BitVec 64) (dq : DFrac) (p : Perm) (bs l : List Byte) (h : l = bs ++ [0]) :
    bytesQ a dq p l ⊢ bytesQ a dq p (bs ++ [0]) := by subst h; exact .rfl

theorem strsAt_get : ∀ (ss : List StrR) (js : Nat) (s : StrR) (ss' : List StrR), ss.drop js = s :: ss' →
    strsAt ss ⊢ bytesQ s.a s.dq s.p (s.bs ++ [0]) ∗ (bytesQ s.a s.dq s.p (s.bs ++ [0]) -∗ strsAt ss)
  | [], _, _, _, h => by simp at h
  | s0 :: t, 0, s, ss', h => by
    simp only [List.drop_zero, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [strsAt]
    iintro ⟨H, T⟩; isplitl [H]; · iexact H
    iintro H; isplitl [H]; · iexact H
    iexact T
  | s0 :: t, j + 1, s, ss', h => by
    simp only [List.drop_succ_cons] at h
    simp only [strsAt]
    iintro ⟨H, T⟩
    ihave ⟨Hs, HW⟩ := strsAt_get t j s ss' h $$ T
    isplitl [Hs]; · iexact Hs
    iintro Hs; isplitl [H]; · iexact H
    iapply HW $$ Hs

omit G in
theorem FDRegs.post {x y z : Nat → BitVec 64} {fs t : List Byte} {i k : Nat} (hR : FDRegs x y fs t i k)
    (hha : (parseDir t).hasArg = true) (hz : LdRegs y z) :
    FRegs x z (fs.length - (parseDir t).rest.length) (k + (parseDir t).nargs) := by
  obtain ⟨hy, h2, h9, h18, h19, h20, h21, h22, h23, h24, h25, h8⟩ := hR
  obtain ⟨hz, hz18, hz23⟩ := hz
  have hna : (parseDir t).nargs = (parseDir t).valSlot + 1 := by rw [Dir.nargs_eq, hha]; rfl
  refine ⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : j ∉ callerSaved ∧ j ≠ 18 ∧ j ≠ 23 := by
      simp only [fClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega
    rw [hz j this.1 this.2.1 this.2.2]; exact hy j hj
  · rw [hz 2 (by decide) (by decide) (by decide), h2]
  · rw [hz 9 (by decide) (by decide) (by decide), h9]
  · rw [hz18, h8, hna, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  · rw [hz 19 (by decide) (by decide) (by decide), h19]
  · rw [hz 20 (by decide) (by decide) (by decide), h20]
  · rw [hz 21 (by decide) (by decide) (by decide), h21]
  · rw [hz 22 (by decide) (by decide) (by decide), h22]
  · rw [hz23, h25]
  · rw [hz 24 (by decide) (by decide) (by decide), h24]

omit G in
theorem getD_drop' (l : List (BitVec 64)) (k j : Nat) : (l.drop k).getD j 0 = l.getD (k + j) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `c324`: `%s`. -/
theorem f_c324 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hap : (x 12).toNat % 8 = 0) (hpa : pa.r = true)
    (hmr : m ≤ r) (hr64 : r < 2 ^ 64) (pm : Perm) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ fIH x f os acc r m dqf pf fs dqa pa args ss Φ -∗
      ∀ i k js out t y g os', ⌜(parseDir t).conv = 115⌝ -∗
        fDisp x f os acc r m dqf pf fs dqa pa args ss Φ i k js out t y g os' -∗
        WP (AExpr.run ⟨&__fmt+0x58c#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR IH %i %k %js %out %t %y %g %os' %hc ⟨%⟨hR, hg, hs, hP⟩, ⟨%l, %z, H0, HS, Hp, H20, H32⟩, Hos, Hk, HKp⟩
  icases HR with ⟨-, -, -, -, HE, HN, -, -, -, -⟩
  have hR0 := hR
  obtain ⟨hy, h2, h9, h18, h19, h20, h21, h22, h23, h24, h25, h8⟩ := hR
  obtain ⟨ht, hk, hj, ⟨s1, ss', b, m', hss, hD, hF, hm⟩, heo⟩ := hP
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hha : (parseDir t).hasArg = true := by simp [Dir.hasArg, hc]
  have hka : k + (parseDir t).valSlot < args.length := by
    have := hD.1; rw [Dir.nargs_eq, hha] at this; simp at this; omega
  have hDs := hD.2.2.2.1 hc
  rw [getD_drop'] at hDs
  icases HKp with ⟨HF, HL, HB, HA, HSs, Hbn, Hd, K⟩
  ihave ⟨Hv, HAw⟩ := argsAt_get args (k + (parseDir t).valSlot) (x 12) hka $$ HA
  rw [← h8]
  have hal8 : (y 8).toNat % 8 = 0 := by rw [h8]; bv_omega
  sl_step Hc with Hv
  sl_step Hc with Hp
  iterate 4 sl_step Hc
  ihave HA := HAw $$ Hv
  sl_cases hv0
  · obtain ⟨hs1, hb6⟩ := hDs.1 hv0
    subst hs1
    sl_step Hc; sl_step Hc; sl_step Hc
    sl_cases hp5
    · sl_step Hc
      ihave HE := (bytesQ_nul &"    %4x:  %08x  "+0x10#64 .discard pm [] [0] rfl) $$ HE
      sl_regs v hv
      have hR' : FRegs x v (fs.length - (parseDir t).rest.length) (k + (parseDir t).nargs) :=
        FDRegs.post hR0 hha ⟨fun j h1 h2 h3 => by
          subst hv; simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h1
          simp (disch := omega) only [updX_ne], by subst hv; sl_simp, by subst hv; sl_simp⟩
      iapply (s_tail (a := &"    %4x:  %08x  "+0x10#64) (bs := []) hx0 hsp hmr hr64 hpm (by simp) hR' hg hs ht hk hj
        hss hD hF hm heo hc (by simp; omega) (by subst hv; sl_simp <;> first | rfl | exact hsa.symm | simp [hsa]) (by subst hv; sl_simp; try rfl)) $$ Hc IH
        [H0 HS Hp H20 H32] Hos Hk HF HL HB HA Hbn Hd K HE [HSs]
      · iexists l, z; isplitl [H0]; · iexact H0
        isplitl [HS]; · iexact HS
        isplitl [Hp]; · iexact Hp
        isplitl [H20]; · iexact H20
        iexact H32
      iintro -; iexact HSs
    · iterate 4 sl_step Hc
      ihave HN := (bytesQ_nul &"(null)"#64 .discard pm [40, 110, 117, 108, 108, 41] [40, 110, 117, 108, 108, 41, 0] rfl) $$ HN
      sl_regs v hv
      have hR' : FRegs x v (fs.length - (parseDir t).rest.length) (k + (parseDir t).nargs) :=
        FDRegs.post hR0 hha ⟨fun j h1 h2 h3 => by
          subst hv; simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h1
          simp (disch := omega) only [updX_ne], by subst hv; sl_simp, by subst hv; sl_simp⟩
      iapply (s_tail (a := &"(null)"#64) (bs := [40, 110, 117, 108, 108, 41]) hx0 hsp hmr hr64 hpm (by decide) hR' hg hs ht hk hj
        hss hD hF hm heo hc (by simp; omega) (by subst hv; sl_simp <;> first | rfl | exact hsa.symm | simp [hsa]) (by subst hv; sl_simp; try rfl)) $$ Hc IH
        [H0 HS Hp H20 H32] Hos Hk HF HL HB HA Hbn Hd K HN [HSs]
      · iexists l, z; isplitl [H0]; · iexact H0
        isplitl [HS]; · iexact HS
        isplitl [Hp]; · iexact Hp
        isplitl [H20]; · iexact H20
        iexact H32
      iintro -; iexact HSs
  · obtain ⟨s, hs1, hsa, hsr, hs0, hsb⟩ := hDs.2 hv0
    subst hs1
    ihave ⟨Hs, HSw⟩ := strsAt_get ss js s ss' hss $$ HSs
    sl_step Hc
    sl_regs v hv
    have hR' : FRegs x v (fs.length - (parseDir t).rest.length) (k + (parseDir t).nargs) :=
      FDRegs.post hR0 hha ⟨fun j h1 h2 h3 => by
        subst hv; simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h1
        simp (disch := omega) only [updX_ne], by subst hv; sl_simp, by subst hv; sl_simp⟩
    iapply (s_tail (a := s.a) (bs := s.bs) hx0 hsp hmr hr64 hsr hs0 hR' hg hs ht hk hj
      hss hD hF hm heo hc hsb (by subst hv; sl_simp <;> first | rfl | exact hsa.symm | simp [hsa]) (by subst hv; sl_simp; try rfl)) $$ Hc IH
      [H0 HS Hp H20 H32] Hos Hk HF HL HB HA Hbn Hd K Hs HSw
    · iexists l, z; isplitl [H0]; · iexact H0
      isplitl [HS]; · iexact HS
      isplitl [Hp]; · iexact Hp
      isplitl [H20]; · iexact H20
      iexact H32
    

end stail


/-! ## The conversion dispatch -/

omit G in
theorem tblB_len (g : Nat → BitVec 32) : ∀ n, (tblB g n).length = 4 * n
  | 0 => rfl
  | n + 1 => by simp [tblB, tblB_len g n]; omega

omit G in
theorem tblB_drop (g : Nat → BitVec 32) : ∀ n j, j < n → ∃ R, (tblB g n).drop (4 * j) = bytesOf 4 (g j) ++ R
  | 0, _, h => absurd h (by omega)
  | n + 1, j, h => by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | rfl
    · obtain ⟨R, hR⟩ := tblB_drop g n j h
      refine ⟨R ++ bytesOf 4 (g n), ?_⟩
      simp only [tblB]
      rw [List.drop_append_of_le_length (by rw [tblB_len]; omega), hR, List.append_assoc]
    · exact ⟨[], by simp only [tblB, List.append_nil]; exact List.drop_left' (tblB_len g j)⟩

/-- A jump-table word. -/
theorem tbl_rd {dq : DFrac} {p : Perm} (g : Nat → BitVec 32) (n j : Nat) (h : j < n) (B a : Addr)
    (ha : a = B + BitVec.ofNat 64 (4 * j)) : bytesQ B dq p (tblB g n) ⊢ ptsN a dq p 4 (g j) ∗ True := by
  obtain ⟨R, hR⟩ := tblB_drop g n j h
  iintro H
  ihave ⟨-, H2⟩ := (bytesQ_split (tblB g n) (4 * j) B).1 $$ H
  rw [hR, Nat.min_eq_left (by rw [tblB_len]; omega)]
  ihave ⟨H3, -⟩ := (bytesQ_append (bytesOf 4 (g j)) R _).1 $$ H2
  rw [ptsN_eq_bytes, ha]
  isplitl [H3]; · iexact H3
  itrivial


/-- The integer handlers' entries. -/
abbrev intPcs : List (BitVec 64) := [&__fmt+0x370#64, &__fmt+0x574#64, &__fmt+0x3ec#64, &__fmt+0x43c#64,
  &__fmt+0x490#64, &__fmt+0x418#64, &__fmt+0x3ac#64, &__fmt+0x650#64, &__fmt+0x4d4#64, &__fmt+0x528#64, &__fmt+0x518#64]

/-- The handler `pc` fits the conversion `c`. -/
def HPc (pc : BitVec 64) (c : Byte) : Prop :=
  (pc = &__fmt+0x2c8#64 ∧ c ≠ 100 ∧ c ≠ 105 ∧ c ≠ 117 ∧ c ≠ 120 ∧ c ≠ 88 ∧ c ≠ 99 ∧ c ≠ 115 ∧ c ≠ 101 ∧
      c ≠ 69 ∧ c ≠ 37) ∨
  (pc = &__fmt+0x4a4#64 ∧ c = 37) ∨ (pc = &__fmt+0x5f8#64 ∧ c = 99) ∨ (pc = &__fmt+0x58c#64 ∧ c = 115) ∨
  (pc = &__fmt+0x4f4#64 ∧ (c = 101 ∨ c = 69)) ∨
  (pc ∈ intPcs ∧ (c = 100 ∨ c = 105 ∨ c = 117 ∨ c = 120 ∨ c = 88))

instance (pc : BitVec 64) (c : Byte) : Decidable (HPc pc c) := by unfold HPc; infer_instance

/-- The state at a handler entry. -/
def HEnt (x : Nat → BitVec 64) (fs t : List Byte) (i k : Nat) (pc : BitVec 64) (y : Nat → BitVec 64) : Prop :=
  FDRegs x y fs t i k ∧ HPc pc (parseDir t).conv ∧ y 13 = (parseDir t).conv.setWidth 64 ∧ y 0 = 0

omit G in
theorem FDRegs.upd {x y y' : Nat → BitVec 64} {fs t : List Byte} {i k : Nat} (h : FDRegs x y fs t i k)
    (h' : ∀ j, j ∉ callerSaved → y' j = y j) : FDRegs x y' fs t i k := by
  obtain ⟨hy, h2, h9, h18, h19, h20, h21, h22, h23, h24, h25, h8⟩ := h
  refine ⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h' j (by simp only [fClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega)]
    exact hy j hj
  all_goals first
    | (rw [h' 2 (by decide)]; assumption) | (rw [h' 9 (by decide)]; assumption)
    | (rw [h' 18 (by decide)]; assumption) | (rw [h' 19 (by decide)]; assumption)
    | (rw [h' 20 (by decide)]; assumption) | (rw [h' 21 (by decide)]; assumption)
    | (rw [h' 22 (by decide)]; assumption) | (rw [h' 23 (by decide)]; assumption)
    | (rw [h' 24 (by decide)]; assumption) | (rw [h' 25 (by decide)]; assumption)
    | (rw [h' 8 (by decide)]; assumption)

theorem kE_gt {v : BitVec 64} {c : Byte} (hv : v = c.setWidth 64)
    (h : 51#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (v + 18446744073709551547#64)) &&& 255#64) :
    c ≠ 100 ∧ c ≠ 105 ∧ c ≠ 117 ∧ c ≠ 120 ∧ c ≠ 88 ∧ c ≠ 99 ∧ c ≠ 115 ∧ c ≠ 101 ∧ c ≠ 69 := by
  subst hv; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

theorem kE_le {v : BitVec 64} {c : Byte} (hv : v = c.setWidth 64)
    (h : ¬ 51#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (v + 18446744073709551547#64)) &&& 255#64) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (v + 18446744073709551547#64)) &&& 255#64 =
      BitVec.ofNat 64 ((c.toNat + 187) % 256) ∧ (c.toNat + 187) % 256 < 52 ∧
      c = BitVec.ofNat 8 ((c.toNat + 187) % 256 + 69) := by
  subst hv
  have e : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (c.setWidth 64 + 18446744073709551547#64)) &&& 255#64 =
      (c + 187#8).setWidth 64 := by bv_decide
  have e2 : (c + 187#8).setWidth 64 = BitVec.ofNat 64 ((c.toNat + 187) % 256) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [e, e2] at h ⊢
  have hc := c.isLt
  rw [BitVec.lt_def] at h; simp at h
  refine ⟨rfl, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]; omega

omit G in
theorem tbl_addr (n : Nat) (hn : n < 52) (B : BitVec 64) (hB : B.toNat < 2 ^ 32) :
    BitVec.ofNat 64 n <<< 2#6 + B = B + BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq
  have : (2#6).toNat = 2 := rfl
  simp only [BitVec.shiftLeft_eq', BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, this]
  omega

/-- The jump tables lead to the matching handlers. -/
theorem tgt0_ok : ∀ n < 52, BitVec.ofNat 8 (n + 69) ≠ 100 → BitVec.ofNat 8 (n + 69) ≠ 37 →
    HPc (BitVec.signExtend 64 (tgt0 (BitVec.ofNat 8 (n + 69))) &&& 18446744073709551614#64) (BitVec.ofNat 8 (n + 69)) := by
  decide +kernel

theorem tgtH_ok : ∀ n < 52, BitVec.ofNat 8 (n + 69) ≠ 100 → BitVec.ofNat 8 (n + 69) ≠ 37 →
    HPc (BitVec.signExtend 64 (tgtH (BitVec.ofNat 8 (n + 69))) &&& 18446744073709551614#64) (BitVec.ofNat 8 (n + 69)) := by
  decide +kernel

theorem tgtL_ok : ∀ n < 52, BitVec.ofNat 8 (n + 69) ≠ 100 → BitVec.ofNat 8 (n + 69) ≠ 37 →
    HPc (BitVec.signExtend 64 (tgtL (BitVec.ofNat 8 (n + 69))) &&& 18446744073709551614#64) (BitVec.ofNat 8 (n + 69)) := by
  decide +kernel

section disp
variable {x f : Nat → BitVec 64} {os : OS} {acc : List Byte} {r m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {dqa : DFrac} {pa : Perm} {args : List (BitVec 64)} {ss : List StrR} {Φ : Byte → IP}

/-- The dispatch's continuation: the handlers. -/
abbrev dK (fs t : List Byte) (i k : Nat) (g : Nat → BitVec 64) : IP :=
  iprop(∀ pc y', ⌜HEnt x fs t i k pc y'⌝ -∗ bytesQ (x 11) dqf pf (fs ++ [0]) -∗
    WP (AExpr.run ⟨pc, y', g⟩) {{ Φ }})

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem d_bf54 {t : List Byte} {i k : Nat} {g : Nat → BitVec 64} (pm : Perm) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ ∀ y, ⌜FDRegs x y fs t i k ∧ y 13 = (parseDir t).conv.setWidth 64 ∧
      (parseDir t).conv ≠ 100 ∧ y 0 = 0⌝ -∗
      dK (x := x) (dqf := dqf) (pf := pf) (Φ := Φ) fs t i k g -∗ bytesQ (x 11) dqf pf (fs ++ [0]) -∗
      WP (AExpr.run ⟨&__fmt+0x1bc#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR %y %⟨hR, h13, hd, hy0⟩ K HB
  icases HR with ⟨HT0, -⟩
  sl_step Hc; sl_step Hc
  sl_cases h37
  · iapply K $$ %_ %_ [] HB
    ipureintro
    have hc : (parseDir t).conv = 37 := setWidth_byte_inj' (by rw [← h13, h37]; rfl)
    refine ⟨hR.upd (fun j hj => by
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
      simp (disch := omega) only [updX_ne]), Or.inr (Or.inl ⟨rfl, hc⟩), ?_, ?_⟩ <;>
      simp (disch := decide) only [updX_ne] <;> assumption
  have hn37 : (parseDir t).conv ≠ 37 := fun e => h37 (by rw [h13, e]; rfl)
  iterate 4 sl_step Hc
  sl_cases hgt
  · iapply K $$ %_ %_ [] HB
    ipureintro
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := kE_gt h13 hgt
    refine ⟨hR.upd (fun j hj => by
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
      simp (disch := omega) only [updX_ne]), Or.inl ⟨rfl, a1, a2, a3, a4, a5, a6, a7, a8, a9, hn37⟩, ?_, ?_⟩ <;>
      simp (disch := decide) only [updX_ne] <;> assumption
  iterate 4 sl_step Hc
  obtain ⟨hj1, hj, hcj⟩ := kE_le h13 hgt
  sl_regs v hv
  have hva : v 14 = &fr+0x100#64 + BitVec.ofNat 64 (4 * ((BitVec.toNat (parseDir t).conv + 187) % 256)) := by
    subst hv; sl_simp; rw [hj1]; exact tbl_addr _ hj _ (by decide)
  have hal : (v 14).toNat % 4 = 0 := by rw [hva]; bv_omega
  ihave ⟨Ht, -⟩ := tbl_rd _ 52 _ hj _ (v 14) hva $$ HT0
  sl_step Hc with Ht
  sl_step Hc
  generalize (BitVec.toNat (parseDir t).conv + 187) % 256 = n at hj hcj ⊢
  iapply K $$ %_ %_ [] HB
  ipureintro
  subst hv
  refine ⟨hR.upd (fun j hj => by
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
    simp (disch := omega) only [updX_ne]), ?_, ?_, ?_⟩
  · have hP := tgt0_ok n hj (by rw [← hcj]; exact hd) (by rw [← hcj]; exact hn37)
    rw [hcj]; exact hP
  · rw [updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide)]; exact h13
  · rw [updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide)]; exact hy0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem d_c020 {t : List Byte} {i k : Nat} {g : Nat → BitVec 64} (pm : Perm) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ ∀ y, ⌜FDRegs x y fs t i k ∧ y 13 = (parseDir t).conv.setWidth 64 ∧
      (parseDir t).conv ≠ 100 ∧ y 0 = 0⌝ -∗
      dK (x := x) (dqf := dqf) (pf := pf) (Φ := Φ) fs t i k g -∗ bytesQ (x 11) dqf pf (fs ++ [0]) -∗
      WP (AExpr.run ⟨&__fmt+0x288#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR %y %⟨hR, h13, hd, hy0⟩ K HB
  icases HR with ⟨-, HT0, -⟩
  sl_step Hc; sl_step Hc
  sl_cases h37
  · iapply K $$ %_ %_ [] HB
    ipureintro
    have hc : (parseDir t).conv = 37 := setWidth_byte_inj' (by rw [← h13, h37]; rfl)
    refine ⟨hR.upd (fun j hj => by
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
      simp (disch := omega) only [updX_ne]), Or.inr (Or.inl ⟨rfl, hc⟩), ?_, ?_⟩ <;>
      simp (disch := decide) only [updX_ne] <;> assumption
  have hn37 : (parseDir t).conv ≠ 37 := fun e => h37 (by rw [h13, e]; rfl)
  iterate 4 sl_step Hc
  sl_cases hgt
  · iapply K $$ %_ %_ [] HB
    ipureintro
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := kE_gt h13 hgt
    refine ⟨hR.upd (fun j hj => by
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
      simp (disch := omega) only [updX_ne]), Or.inl ⟨rfl, a1, a2, a3, a4, a5, a6, a7, a8, a9, hn37⟩, ?_, ?_⟩ <;>
      simp (disch := decide) only [updX_ne] <;> assumption
  iterate 4 sl_step Hc
  obtain ⟨hj1, hj, hcj⟩ := kE_le h13 hgt
  sl_regs v hv
  have hva : v 14 = &rodata+0x23d8#64 + BitVec.ofNat 64 (4 * ((BitVec.toNat (parseDir t).conv + 187) % 256)) := by
    subst hv; sl_simp; rw [hj1]; exact tbl_addr _ hj _ (by decide)
  have hal : (v 14).toNat % 4 = 0 := by rw [hva]; bv_omega
  ihave ⟨Ht, -⟩ := tbl_rd _ 52 _ hj _ (v 14) hva $$ HT0
  sl_step Hc with Ht
  sl_step Hc
  generalize (BitVec.toNat (parseDir t).conv + 187) % 256 = n at hj hcj ⊢
  iapply K $$ %_ %_ [] HB
  ipureintro
  subst hv
  refine ⟨hR.upd (fun j hj => by
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
    simp (disch := omega) only [updX_ne]), ?_, ?_, ?_⟩
  · have hP := tgtH_ok n hj (by rw [← hcj]; exact hd) (by rw [← hcj]; exact hn37)
    rw [hcj]; exact hP
  · rw [updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide)]; exact h13
  · rw [updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide)]; exact hy0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem d_c0c4 {t : List Byte} {i k : Nat} {g : Nat → BitVec 64} (pm : Perm) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ ∀ y, ⌜FDRegs x y fs t i k ∧ y 13 = (parseDir t).conv.setWidth 64 ∧
      (parseDir t).conv ≠ 100 ∧ y 0 = 0⌝ -∗
      dK (x := x) (dqf := dqf) (pf := pf) (Φ := Φ) fs t i k g -∗ bytesQ (x 11) dqf pf (fs ++ [0]) -∗
      WP (AExpr.run ⟨&__fmt+0x32c#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR %y %⟨hR, h13, hd, hy0⟩ K HB
  icases HR with ⟨-, -, HT0, -⟩
  sl_step Hc; sl_step Hc
  sl_cases h37
  · iapply K $$ %_ %_ [] HB
    ipureintro
    have hc : (parseDir t).conv = 37 := setWidth_byte_inj' (by rw [← h13, h37]; rfl)
    refine ⟨hR.upd (fun j hj => by
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
      simp (disch := omega) only [updX_ne]), Or.inr (Or.inl ⟨rfl, hc⟩), ?_, ?_⟩ <;>
      simp (disch := decide) only [updX_ne] <;> assumption
  have hn37 : (parseDir t).conv ≠ 37 := fun e => h37 (by rw [h13, e]; rfl)
  iterate 4 sl_step Hc
  sl_cases hgt
  · iapply K $$ %_ %_ [] HB
    ipureintro
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := kE_gt h13 hgt
    refine ⟨hR.upd (fun j hj => by
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
      simp (disch := omega) only [updX_ne]), Or.inl ⟨rfl, a1, a2, a3, a4, a5, a6, a7, a8, a9, hn37⟩, ?_, ?_⟩ <;>
      simp (disch := decide) only [updX_ne] <;> assumption
  iterate 4 sl_step Hc
  obtain ⟨hj1, hj, hcj⟩ := kE_le h13 hgt
  sl_regs v hv
  have hva : v 14 = &rodata+0x24a8#64 + BitVec.ofNat 64 (4 * ((BitVec.toNat (parseDir t).conv + 187) % 256)) := by
    subst hv; sl_simp; rw [hj1]; exact tbl_addr _ hj _ (by decide)
  have hal : (v 14).toNat % 4 = 0 := by rw [hva]; bv_omega
  ihave ⟨Ht, -⟩ := tbl_rd _ 52 _ hj _ (v 14) hva $$ HT0
  sl_step Hc with Ht
  sl_step Hc
  generalize (BitVec.toNat (parseDir t).conv + 187) % 256 = n at hj hcj ⊢
  iapply K $$ %_ %_ [] HB
  ipureintro
  subst hv
  refine ⟨hR.upd (fun j hj => by
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
    simp (disch := omega) only [updX_ne]), ?_, ?_, ?_⟩
  · have hP := tgtL_ok n hj (by rw [← hcj]; exact hd) (by rw [← hcj]; exact hn37)
    rw [hcj]; exact hP
  · rw [updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide)]; exact h13
  · rw [updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide)]; exact hy0

end disp


omit G in
theorem drop_cons0 {fs : List Byte} {j : Nat} (h : j < fs.length) :
    fs.drop j = (fs ++ [0]).getD j 0 :: fs.drop (j + 1) := by
  rw [List.drop_eq_getElem_cons h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h, List.getElem?_eq_getElem h]

omit G in
theorem fz_lt {fs : List Byte} {j : Nat} (hj : j ≤ fs.length) (hz : (fs ++ [0]).getD j 0 ≠ 0) :
    j < fs.length := by
  rcases Nat.lt_or_eq_of_le hj with h | h
  · exact h
  · exact absurd (h ▸ cstr_getD_len fs) hz

omit G in
theorem pd_cons {fs t r : List Byte} {q : Nat} {c : Byte} (hr : fs.drop q = (pprec (pw t).2.2).2)
    (hl : (plen (fs.drop q)).2 = c :: r) : (parseDir t).conv = c ∧ (parseDir t).rest = r := by
  simp only [parseDir]; rw [← hr, hl]; exact ⟨rfl, rfl⟩

omit G in
theorem pd_nil {fs t : List Byte} {q : Nat} (hr : fs.drop q = (pprec (pw t).2.2).2)
    (hl : (plen (fs.drop q)).2 = []) : (parseDir t).conv = 0 ∧ (parseDir t).rest = [] := by
  simp only [parseDir]; rw [← hr, hl]; exact ⟨rfl, rfl⟩

omit G in
theorem pd_at {fs t : List Byte} {q j : Nat} (hr : fs.drop q = (pprec (pw t).2.2).2)
    (hl : (plen (fs.drop q)).2 = fs.drop j) (hj : j < fs.length) :
    (parseDir t).conv = (fs ++ [0]).getD j 0 ∧ (parseDir t).rest = fs.drop (j + 1) :=
  pd_cons hr (hl.trans (drop_cons0 hj))

omit G in
theorem len_drop_sub {fs : List Byte} {j : Nat} (h : j ≤ fs.length) :
    fs.length - (fs.drop j).length = j := by simp; omega

omit G in
theorem FDRegs.set25 {x y y' : Nat → BitVec 64} {fs t : List Byte} {i k : Nat} {V : BitVec 64}
    (h : FDRegs x (updX y 25 V) fs t i k) (h25 : y' 25 = V)
    (h' : ∀ j, j ∉ callerSaved → j ≠ 25 → y' j = y j) : FDRegs x y' fs t i k :=
  h.upd fun j hj => by
    by_cases e : j = 25
    · subst e; rw [h25, updX_same _ _ _ (by decide)]
    · rw [h' j hj e, updX_ne _ _ _ _ e]

omit G in
theorem c060_ok (c : Byte) (h : c = 0) : HPc &__fmt+0x2c8#64 c := by
  subst h; left; decide

omit G in
theorem HEnt.mk {x y y' : Nat → BitVec 64} {fs t : List Byte} {i k : Nat} {V pc : BitVec 64}
    (hR : FDRegs x (updX y 25 V) fs t i k) (hy0 : y 0 = 0) (h25 : y' 25 = V)
    (h' : ∀ j, j ∉ callerSaved → j ≠ 25 → y' j = y j) (hpc : HPc pc (parseDir t).conv)
    (h13 : y' 13 = (parseDir t).conv.setWidth 64) : HEnt x fs t i k pc y' :=
  ⟨hR.set25 h25 h', hpc, h13, (h' 0 (by decide) (by decide)).trans hy0⟩

omit G in
theorem HTbl.mk {x y y' : Nat → BitVec 64} {fs t : List Byte} {i k : Nat} {V : BitVec 64}
    (hR : FDRegs x (updX y 25 V) fs t i k) (hy0 : y 0 = 0) (h25 : y' 25 = V)
    (h' : ∀ j, j ∉ callerSaved → j ≠ 25 → y' j = y j) (h13 : y' 13 = (parseDir t).conv.setWidth 64)
    (hd : (parseDir t).conv ≠ 100) :
    FDRegs x y' fs t i k ∧ y' 13 = (parseDir t).conv.setWidth 64 ∧ (parseDir t).conv ≠ 100 ∧ y' 0 = 0 :=
  ⟨hR.set25 h25 h', h13, hd, (h' 0 (by decide) (by decide)).trans hy0⟩

omit G in
theorem int_ok (pc : BitVec 64) (h : pc ∈ intPcs) : HPc pc 100 :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, Or.inl rfl⟩))))

omit G in
theorem byte_of {b : Byte} {v : BitVec 64} (h : b.setWidth 64 = v) (c : Byte) (hc : v = c.setWidth 64) : b = c :=
  setWidth_byte_inj' (h.trans hc)

omit G in
theorem plen_other {c : Byte} (r : List Byte) (h1 : c ≠ 104) (h2 : c ≠ 108) (h3 : c ≠ 122) :
    (plen (c :: r)).2 = c :: r := by
  cases r <;> (simp only [plen]; rw [if_neg h1, if_neg h2, if_neg h3])

omit G in
theorem plen_h1 {c : Byte} (r : List Byte) (h : c ≠ 104) : (plen (104 :: c :: r)).2 = c :: r := by
  simp only [plen, if_true]; rw [if_neg h]

omit G in
theorem plen_l1 {c : Byte} (r : List Byte) (h : c ≠ 108) : (plen (108 :: c :: r)).2 = c :: r := by
  simp only [plen]; rw [if_neg (by decide)]; simp only [if_true]; rw [if_neg h]

omit G in
theorem plen_z1 (c : Byte) (r : List Byte) : (plen (122 :: c :: r)).2 = c :: r := by
  simp only [plen]; rw [if_neg (by decide), if_neg (by decide)]; simp only [if_true]

syntax "dregs" : tactic
macro_rules | `(tactic| dregs) => `(tactic| (intro j hj _; simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj; simp (disch := omega) only [updX_ne]))

syntax "dregs0" : tactic
macro_rules | `(tactic| dregs0) => `(tactic| (intro j hj; simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj; simp (disch := omega) only [updX_ne]))

/-- The dispatch state at the length modifier `q`: `FDRegs` up to `s9 = x11 + q`. -/
def DPre (x : Nat → BitVec 64) (fs t : List Byte) (i k q : Nat) (y : Nat → BitVec 64) : Prop :=
  FDRegs x (updX y 25 (x 11 + BitVec.ofNat 64 (fs.length - (parseDir t).rest.length))) fs t i k ∧
  y 25 = x 11 + BitVec.ofNat 64 q ∧ y 0 = 0 ∧ fs.drop q = (pprec (pw t).2.2).2 ∧ q ≤ fs.length ∧ 0 ∉ fs

omit G in
theorem DPre.upd {x y y' : Nat → BitVec 64} {fs t : List Byte} {i k q : Nat} (h : DPre x fs t i k q y)
    (h' : ∀ j, j ∉ callerSaved → y' j = y j) : DPre x fs t i k q y' := by
  obtain ⟨hR, h25, h0, hr, hq, hz⟩ := h
  refine ⟨hR.upd fun j hj => ?_, (h' 25 (by decide)).trans h25, (h' 0 (by decide)).trans h0, hr, hq, hz⟩
  by_cases e : j = 25
  · subst e; simp only [updX_same _ _ _ (show (25:Nat) ≠ 0 by decide)]
  · rw [updX_ne _ _ _ _ e, updX_ne _ _ _ _ e, h' j hj]

section disp
variable {x f : Nat → BitVec 64} {os : OS} {acc : List Byte} {r m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {dqa : DFrac} {pa : Perm} {args : List (BitVec 64)} {ss : List StrR} {Φ : Byte → IP}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `hh`: the conversion is at `q + 2`. -/
theorem d_c198 {t : List Byte} {i k q : Nat} {g : Nat → BitVec 64} (pm : Perm) (hpm : pm.r = true)
    (hpf : pf.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ ∀ y, ⌜DPre x fs t i k q y ∧ (fs ++ [0]).getD q 0 = 104 ∧
      (fs ++ [0]).getD (q + 1) 0 = 104⌝ -∗
      dK (x := x) (dqf := dqf) (pf := pf) (Φ := Φ) fs t i k g -∗ bytesQ (x 11) dqf pf (fs ++ [0]) -∗
      WP (AExpr.run ⟨&__fmt+0x400#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR %y %⟨⟨hR, h25, hy0, hr, hq, h0⟩, hb0, hb1⟩ K HB
  have hq0 := fz_lt hq (by rw [hb0]; decide)
  have hq1 := fz_lt (show q + 1 ≤ fs.length by omega) (by rw [hb1]; decide)
  have hadr : y 25 + 2#64 = x 11 + BitVec.ofNat 64 (q + 2) := by rw [h25]; bv_omega
  ihave ⟨Hb, Hw⟩ := bytesQ_read (fs ++ [0]) (q + 2) (x 11) (by simp; omega) $$ HB
  sl_step Hc with Hb
  ihave HB := Hw $$ Hb
  sl_step Hc
  sl_cases hz
  · have hz' : (fs ++ [0]).getD (q + 2) 0 = 0 := setWidth_byte_inj' (by rw [hz]; rfl)
    have hl2 := cstr_getD_zero h0 (by omega) hz'
    have hpl : (plen (fs.drop q)).2 = [] := by
      rw [drop_cons0 hq0, drop_cons0 hq1, hb0, hb1, show fs.drop (q + 1 + 1) = [] by simp; omega]; rfl
    obtain ⟨hcv, hrs⟩ := pd_nil hr hpl
    sl_step Hc; sl_step Hc
    iapply K $$ %_ %_ [] HB
    ipureintro
    refine ⟨hR.set25 ?_ (fun j hj hj25 => by
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
      simp (disch := omega) only [updX_ne]), c060_ok _ hcv, ?_, ?_⟩
    · simp (disch := decide) only [updX_ne, updX_same]; rw [hrs, List.length_nil, Nat.sub_zero, ← hl2, h25]; bv_omega
    · simp (disch := decide) only [updX_ne, updX_same]; rw [hcv]; rfl
    · simp (disch := decide) only [updX_ne]; exact hy0
  · have hq2 := fz_lt (show q + 2 ≤ fs.length by omega) (fun e => hz (by rw [e]; rfl))
    have hpl : (plen (fs.drop q)).2 = fs.drop (q + 2) := by
      rw [drop_cons0 hq0, drop_cons0 hq1, hb0, hb1]; rfl
    obtain ⟨hcv, hrs⟩ := pd_at hr hpl hq2
    iterate 4 sl_step Hc
    sl_cases hd
    · iapply (d_c020 (x := x) (dqf := dqf) (pf := pf) (Φ := Φ) (t := t) (i := i) (k := k) pm hpm) $$ Hc HR %_ [] K HB
      ipureintro
      refine ⟨hR.set25 ?_ (fun j hj hj25 => by
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
        simp (disch := omega) only [updX_ne]), ?_, ?_, ?_⟩
      · simp (disch := decide) only [updX_ne, updX_same]; rw [hrs, len_drop_sub (by omega), h25]; bv_omega
      · simp (disch := decide) only [updX_ne, updX_same]; rw [hcv]
      · rw [hcv]; intro e; apply hd; rw [e]; rfl
      · simp (disch := decide) only [updX_ne]; exact hy0
    · iapply K $$ %_ %_ [] HB
      ipureintro
      have hc : (parseDir t).conv = 100 := by rw [hcv]; exact setWidth_byte_inj' (Classical.not_not.1 hd)
      refine ⟨hR.set25 ?_ (fun j hj hj25 => by
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
        simp (disch := omega) only [updX_ne]), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, Or.inl hc⟩)))), ?_, ?_⟩
      · simp (disch := decide) only [updX_ne, updX_same]; rw [hrs, len_drop_sub (by omega), h25]; bv_omega
      · simp (disch := decide) only [updX_ne, updX_same]; rw [hcv]
      · simp (disch := decide) only [updX_ne]; exact hy0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `ll`: the conversion is at `q + 2`. -/
theorem d_c1e8 {t : List Byte} {i k q : Nat} {g : Nat → BitVec 64} (pm : Perm) (hpm : pm.r = true)
    (hpf : pf.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ ∀ y, ⌜DPre x fs t i k q y ∧ (fs ++ [0]).getD q 0 = 108 ∧
      (fs ++ [0]).getD (q + 1) 0 = 108⌝ -∗
      dK (x := x) (dqf := dqf) (pf := pf) (Φ := Φ) fs t i k g -∗ bytesQ (x 11) dqf pf (fs ++ [0]) -∗
      WP (AExpr.run ⟨&__fmt+0x450#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR %y %⟨⟨hR, h25, hy0, hr, hq, h0⟩, hb0, hb1⟩ K HB
  have hq0 := fz_lt hq (by rw [hb0]; decide)
  have hq1 := fz_lt (show q + 1 ≤ fs.length by omega) (by rw [hb1]; decide)
  have hadr : y 25 + 2#64 = x 11 + BitVec.ofNat 64 (q + 2) := by rw [h25]; bv_omega
  ihave ⟨Hb, Hw⟩ := bytesQ_read (fs ++ [0]) (q + 2) (x 11) (by simp; omega) $$ HB
  sl_step Hc with Hb
  ihave HB := Hw $$ Hb
  sl_step Hc
  sl_cases hz
  · have hq2 := fz_lt (show q + 2 ≤ fs.length by omega) (fun e => hz (by rw [e]; rfl))
    have hpl : (plen (fs.drop q)).2 = fs.drop (q + 2) := by
      rw [drop_cons0 hq0, drop_cons0 hq1, hb0, hb1]; rfl
    obtain ⟨hcv, hrs⟩ := pd_at hr hpl hq2
    iterate 4 sl_step Hc
    sl_cases hd
    · iapply (d_bf54 (x := x) (dqf := dqf) (pf := pf) (Φ := Φ) (t := t) (i := i) (k := k) pm hpm) $$
        Hc HR %_ [] K HB
      ipureintro
      refine HTbl.mk hR hy0 ?_ (by dregs) ?_ (by rw [hcv]; intro e; apply hd; rw [e]; rfl)
      · simp (disch := decide) only [updX_ne, updX_same]; rw [hrs, len_drop_sub (by omega), h25]; bv_omega
      · simp (disch := decide) only [updX_ne, updX_same]; rw [hcv]
    · iapply K $$ %_ %_ [] HB
      ipureintro
      have hc : (parseDir t).conv = 100 := by
        rw [hcv]; exact setWidth_byte_inj' (by rw [Classical.not_not.1 hd]; rfl)
      refine HEnt.mk hR hy0 ?_ (by dregs) (by rw [hc]; exact int_ok _ (by decide)) ?_
      · simp (disch := decide) only [updX_ne, updX_same]; rw [hrs, len_drop_sub (by omega), h25]; bv_omega
      · simp (disch := decide) only [updX_ne, updX_same]; rw [hcv]
  · have hz' : (fs ++ [0]).getD (q + 2) 0 = 0 := setWidth_byte_inj' (by rw [Classical.not_not.1 hz]; rfl)
    have hlen := cstr_getD_zero h0 (by omega) hz'
    have hpl : (plen (fs.drop q)).2 = [] := by
      rw [drop_cons0 hq0, drop_cons0 hq1, hb0, hb1, show fs.drop (q + 1 + 1) = [] by simp; omega]; rfl
    obtain ⟨hcv, hrs⟩ := pd_nil hr hpl
    sl_step Hc; sl_step Hc
    iapply K $$ %_ %_ [] HB
    ipureintro
    refine HEnt.mk hR hy0 ?_ (by dregs) (c060_ok _ hcv) ?_
    · simp (disch := decide) only [updX_ne, updX_same]
      rw [hrs, List.length_nil, Nat.sub_zero, ← hlen, h25]; bv_omega
    · simp (disch := decide) only [updX_ne, updX_same]; rw [hcv]; first | rfl | exact Classical.not_not.1 hz

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `l`/`ll`. -/
theorem d_c050 {t : List Byte} {i k q : Nat} {g : Nat → BitVec 64} (pm : Perm) (hpm : pm.r = true)
    (hpf : pf.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ ∀ y, ⌜DPre x fs t i k q y ∧ (fs ++ [0]).getD q 0 = 108 ∧
      y 12 = 108#64⌝ -∗
      dK (x := x) (dqf := dqf) (pf := pf) (Φ := Φ) fs t i k g -∗ bytesQ (x 11) dqf pf (fs ++ [0]) -∗
      WP (AExpr.run ⟨&__fmt+0x2b8#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR %y %⟨hD, hb0, h12⟩ K HB
  obtain ⟨hR, h25, hy0, hr, hq, h0⟩ := id hD
  have hq0 := fz_lt hq (by rw [hb0]; decide)
  have hadr : y 25 + 1#64 = x 11 + BitVec.ofNat 64 (q + 1) := by rw [h25]; bv_omega
  ihave ⟨Hb, Hw⟩ := bytesQ_read (fs ++ [0]) (q + 1) (x 11) (by simp; omega) $$ HB
  sl_step Hc with Hb
  ihave HB := Hw $$ Hb
  sl_step Hc
  sl_cases hh
  · have hb1 : (fs ++ [0]).getD (q + 1) 0 = 108 := setWidth_byte_inj' (by rw [hh, h12]; rfl)
    iapply (d_c1e8 (x := x) (dqf := dqf) (pf := pf) (Φ := Φ) (t := t) (i := i) (k := k) pm hpm hpf) $$
      Hc HR %_ [] K HB
    ipureintro
    exact ⟨hD.upd (by dregs0), hb0, hb1⟩
  have hne : (fs ++ [0]).getD (q + 1) 0 ≠ 108 := fun e => hh (by rw [e, h12]; rfl)
  sl_step Hc
  sl_cases hz
  · have hq1 := fz_lt (show q + 1 ≤ fs.length by omega) (fun e => hz (by rw [e]; rfl))
    have hpl : (plen (fs.drop q)).2 = fs.drop (q + 1) := by
      rw [drop_cons0 hq0, drop_cons0 hq1, hb0]; first | exact plen_h1 _ hne | exact plen_l1 _ hne
    obtain ⟨hcv, hrs⟩ := pd_at hr hpl hq1
    iterate 3 sl_step Hc
    sl_cases hd
    · iapply K $$ %_ %_ [] HB
      ipureintro
      have hc : (parseDir t).conv = 100 := by
        rw [hcv]; exact setWidth_byte_inj' (by rw [hd]; rfl)
      refine HEnt.mk hR hy0 ?_ (by dregs) (by rw [hc]; exact int_ok _ (by decide)) ?_
      · simp (disch := decide) only [updX_ne, updX_same]; rw [hrs, len_drop_sub (by omega), h25]; bv_omega
      · simp (disch := decide) only [updX_ne, updX_same]; rw [hcv]
    · iapply (d_c0c4 (x := x) (dqf := dqf) (pf := pf) (Φ := Φ) (t := t) (i := i) (k := k) pm hpm) $$
        Hc HR %_ [] K HB
      ipureintro
      refine HTbl.mk hR hy0 ?_ (by dregs) ?_ (by rw [hcv]; intro e; apply hd; rw [e]; rfl)
      · simp (disch := decide) only [updX_ne, updX_same]; rw [hrs, len_drop_sub (by omega), h25]; bv_omega
      · simp (disch := decide) only [updX_ne, updX_same]; rw [hcv]
  · have hz' : (fs ++ [0]).getD (q + 1) 0 = 0 := setWidth_byte_inj' (by rw [Classical.not_not.1 hz]; rfl)
    have hlen := cstr_getD_zero h0 (by omega) hz'
    have hpl : (plen (fs.drop q)).2 = [] := by
      rw [drop_cons0 hq0, hb0, show fs.drop (q + 1) = [] by simp; omega]; rfl
    obtain ⟨hcv, hrs⟩ := pd_nil hr hpl
    sl_step Hc
    iapply K $$ %_ %_ [] HB
    ipureintro
    refine HEnt.mk hR hy0 ?_ (by dregs) (c060_ok _ hcv) ?_
    · simp (disch := decide) only [updX_ne, updX_same]
      rw [hrs, List.length_nil, Nat.sub_zero, ← hlen, h25]; bv_omega
    · simp (disch := decide) only [updX_ne, updX_same]; rw [hcv]; first | rfl | exact Classical.not_not.1 hz

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `h`/`hh`. -/
theorem d_c004 {t : List Byte} {i k q : Nat} {g : Nat → BitVec 64} (pm : Perm) (hpm : pm.r = true)
    (hpf : pf.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ ∀ y, ⌜DPre x fs t i k q y ∧ (fs ++ [0]).getD q 0 = 104 ∧
      y 12 = 104#64⌝ -∗
      dK (x := x) (dqf := dqf) (pf := pf) (Φ := Φ) fs t i k g -∗ bytesQ (x 11) dqf pf (fs ++ [0]) -∗
      WP (AExpr.run ⟨&__fmt+0x26c#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR %y %⟨hD, hb0, h12⟩ K HB
  obtain ⟨hR, h25, hy0, hr, hq, h0⟩ := id hD
  have hq0 := fz_lt hq (by rw [hb0]; decide)
  have hadr : y 25 + 1#64 = x 11 + BitVec.ofNat 64 (q + 1) := by rw [h25]; bv_omega
  ihave ⟨Hb, Hw⟩ := bytesQ_read (fs ++ [0]) (q + 1) (x 11) (by simp; omega) $$ HB
  sl_step Hc with Hb
  ihave HB := Hw $$ Hb
  sl_step Hc
  sl_cases hh
  · have hb1 : (fs ++ [0]).getD (q + 1) 0 = 104 := setWidth_byte_inj' (by rw [hh, h12]; rfl)
    iapply (d_c198 (x := x) (dqf := dqf) (pf := pf) (Φ := Φ) (t := t) (i := i) (k := k) pm hpm hpf) $$
      Hc HR %_ [] K HB
    ipureintro
    exact ⟨hD.upd (by dregs0), hb0, hb1⟩
  have hne : (fs ++ [0]).getD (q + 1) 0 ≠ 104 := fun e => hh (by rw [e, h12]; rfl)
  sl_step Hc
  sl_cases hz
  · have hz' : (fs ++ [0]).getD (q + 1) 0 = 0 := setWidth_byte_inj' (by rw [hz]; rfl)
    have hlen := cstr_getD_zero h0 (by omega) hz'
    have hpl : (plen (fs.drop q)).2 = [] := by
      rw [drop_cons0 hq0, hb0, show fs.drop (q + 1) = [] by simp; omega]; rfl
    obtain ⟨hcv, hrs⟩ := pd_nil hr hpl
    sl_step Hc
    iapply K $$ %_ %_ [] HB
    ipureintro
    refine HEnt.mk hR hy0 ?_ (by dregs) (c060_ok _ hcv) ?_
    · simp (disch := decide) only [updX_ne, updX_same]
      rw [hrs, List.length_nil, Nat.sub_zero, ← hlen, h25]; bv_omega
    · simp (disch := decide) only [updX_ne, updX_same]; rw [hcv]; first | rfl | exact hz
  · have hq1 := fz_lt (show q + 1 ≤ fs.length by omega) (fun e => hz (by rw [e]; rfl))
    have hpl : (plen (fs.drop q)).2 = fs.drop (q + 1) := by
      rw [drop_cons0 hq0, drop_cons0 hq1, hb0]; first | exact plen_h1 _ hne | exact plen_l1 _ hne
    obtain ⟨hcv, hrs⟩ := pd_at hr hpl hq1
    iterate 4 sl_step Hc
    sl_cases hd
    · iapply K $$ %_ %_ [] HB
      ipureintro
      have hc : (parseDir t).conv = 100 := by
        rw [hcv]; exact setWidth_byte_inj' (by rw [hd]; rfl)
      refine HEnt.mk hR hy0 ?_ (by dregs) (by rw [hc]; exact int_ok _ (by decide)) ?_
      · simp (disch := decide) only [updX_ne, updX_same]; rw [hrs, len_drop_sub (by omega), h25]; bv_omega
      · simp (disch := decide) only [updX_ne, updX_same]; rw [hcv]
    · iapply (d_c020 (x := x) (dqf := dqf) (pf := pf) (Φ := Φ) (t := t) (i := i) (k := k) pm hpm) $$
        Hc HR %_ [] K HB
      ipureintro
      refine HTbl.mk hR hy0 ?_ (by dregs) ?_ (by rw [hcv]; intro e; apply hd; rw [e]; rfl)
      · simp (disch := decide) only [updX_ne, updX_same]; rw [hrs, len_drop_sub (by omega), h25]; bv_omega
      · simp (disch := decide) only [updX_ne, updX_same]; rw [hcv]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `z`. -/
theorem d_c1bc {t : List Byte} {i k q : Nat} {g : Nat → BitVec 64} (pm : Perm) (hpm : pm.r = true)
    (hpf : pf.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ ∀ y, ⌜DPre x fs t i k q y ∧ (fs ++ [0]).getD q 0 = 122⌝ -∗
      dK (x := x) (dqf := dqf) (pf := pf) (Φ := Φ) fs t i k g -∗ bytesQ (x 11) dqf pf (fs ++ [0]) -∗
      WP (AExpr.run ⟨&__fmt+0x424#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR %y %⟨⟨hR, h25, hy0, hr, hq, h0⟩, hb0⟩ K HB
  have hq0 := fz_lt hq (by rw [hb0]; decide)
  have hadr : y 25 + 1#64 = x 11 + BitVec.ofNat 64 (q + 1) := by rw [h25]; bv_omega
  ihave ⟨Hb, Hw⟩ := bytesQ_read (fs ++ [0]) (q + 1) (x 11) (by simp; omega) $$ HB
  sl_step Hc with Hb
  ihave HB := Hw $$ Hb
  sl_step Hc
  sl_cases hz
  · have hz' : (fs ++ [0]).getD (q + 1) 0 = 0 := setWidth_byte_inj' (by rw [hz]; rfl)
    have hlen := cstr_getD_zero h0 (by omega) hz'
    have hpl : (plen (fs.drop q)).2 = [] := by
      rw [drop_cons0 hq0, hb0, show fs.drop (q + 1) = [] by simp; omega]; rfl
    obtain ⟨hcv, hrs⟩ := pd_nil hr hpl
    sl_step Hc
    iapply K $$ %_ %_ [] HB
    ipureintro
    refine HEnt.mk hR hy0 ?_ (by dregs) (c060_ok _ hcv) ?_
    · simp (disch := decide) only [updX_ne, updX_same]
      rw [hrs, List.length_nil, Nat.sub_zero, ← hlen, h25]; bv_omega
    · simp (disch := decide) only [updX_ne, updX_same]; rw [hcv]; first | rfl | exact hz
  · have hq1 := fz_lt (show q + 1 ≤ fs.length by omega) (fun e => hz (by rw [e]; rfl))
    have hpl : (plen (fs.drop q)).2 = fs.drop (q + 1) := by
      rw [drop_cons0 hq0, drop_cons0 hq1, hb0]; exact plen_z1 _ _
    obtain ⟨hcv, hrs⟩ := pd_at hr hpl hq1
    iterate 4 sl_step Hc
    sl_cases hd
    · iapply (d_bf54 (x := x) (dqf := dqf) (pf := pf) (Φ := Φ) (t := t) (i := i) (k := k) pm hpm) $$
        Hc HR %_ [] K HB
      ipureintro
      refine HTbl.mk hR hy0 ?_ (by dregs) ?_ (by rw [hcv]; intro e; apply hd; rw [e]; rfl)
      · simp (disch := decide) only [updX_ne, updX_same]; rw [hrs, len_drop_sub (by omega), h25]; bv_omega
      · simp (disch := decide) only [updX_ne, updX_same]; rw [hcv]
    · iapply K $$ %_ %_ [] HB
      ipureintro
      have hc : (parseDir t).conv = 100 := by
        rw [hcv]; exact setWidth_byte_inj' (by rw [Classical.not_not.1 hd]; rfl)
      refine HEnt.mk hR hy0 ?_ (by dregs) (by rw [hc]; exact int_ok _ (by decide)) ?_
      · simp (disch := decide) only [updX_ne, updX_same]; rw [hrs, len_drop_sub (by omega), h25]; bv_omega
      · simp (disch := decide) only [updX_ne, updX_same]; rw [hcv]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- The dispatch: length modifier at `q`, then the conversion. -/
theorem d_bf24 {t : List Byte} {i k q : Nat} {g : Nat → BitVec 64} (pm : Perm) (hpm : pm.r = true)
    (hpf : pf.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ ∀ y, ⌜DPre x fs t i k q y ∧
      y 13 = ((fs ++ [0]).getD q 0).setWidth 64⌝ -∗
      dK (x := x) (dqf := dqf) (pf := pf) (Φ := Φ) fs t i k g -∗ bytesQ (x 11) dqf pf (fs ++ [0]) -∗
      WP (AExpr.run ⟨&__fmt+0x18c#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR %y %⟨hD, h13⟩ K HB
  obtain ⟨hR, h25, hy0, hr, hq, h0⟩ := id hD
  iterate 3 sl_step Hc
  sl_cases hh
  · have hb0 : (fs ++ [0]).getD q 0 = 104 := setWidth_byte_inj' (by rw [← h13, hh]; rfl)
    iapply (d_c004 (x := x) (dqf := dqf) (pf := pf) (Φ := Φ) (t := t) (i := i) (k := k) pm hpm hpf) $$
      Hc HR %_ [] K HB
    ipureintro
    refine ⟨hD.upd (by dregs0), hb0, ?_⟩
    simp (disch := decide) only [updX_ne, updX_same]; first | exact hh | rfl
  have hn1 : (fs ++ [0]).getD q 0 ≠ 104 := fun e => hh (by rw [h13, e]; rfl)
  iterate 2 sl_step Hc
  sl_cases hl
  · have hb0 : (fs ++ [0]).getD q 0 = 108 := setWidth_byte_inj' (by rw [← h13, hl]; rfl)
    iapply (d_c050 (x := x) (dqf := dqf) (pf := pf) (Φ := Φ) (t := t) (i := i) (k := k) pm hpm hpf) $$
      Hc HR %_ [] K HB
    ipureintro
    refine ⟨hD.upd (by dregs0), hb0, ?_⟩
    simp (disch := decide) only [updX_ne, updX_same]; first | exact hl | rfl
  have hn2 : (fs ++ [0]).getD q 0 ≠ 108 := fun e => hl (by rw [h13, e]; rfl)
  iterate 2 sl_step Hc
  sl_cases hzz
  · have hb0 : (fs ++ [0]).getD q 0 = 122 := setWidth_byte_inj' (by rw [← h13, hzz]; rfl)
    iapply (d_c1bc (x := x) (dqf := dqf) (pf := pf) (Φ := Φ) (t := t) (i := i) (k := k) pm hpm hpf) $$
      Hc HR %_ [] K HB
    ipureintro
    exact ⟨hD.upd (by dregs0), hb0⟩
  have hn3 : (fs ++ [0]).getD q 0 ≠ 122 := fun e => hzz (by rw [h13, e]; rfl)
  sl_step Hc
  sl_cases hz
  · have hz' : (fs ++ [0]).getD q 0 = 0 := setWidth_byte_inj' (by rw [← h13, hz]; rfl)
    have hlen := cstr_getD_zero h0 hq hz'
    have hpl : (plen (fs.drop q)).2 = [] := by rw [show fs.drop q = [] by simp; omega]; rfl
    obtain ⟨hcv, hrs⟩ := pd_nil hr hpl
    iapply K $$ %_ %_ [] HB
    ipureintro
    refine HEnt.mk hR hy0 ?_ (by dregs) (c060_ok _ hcv) ?_
    · simp (disch := decide) only [updX_ne, updX_same]
      rw [hrs, List.length_nil, Nat.sub_zero, ← hlen, h25]
    · simp (disch := decide) only [updX_ne, updX_same]; rw [hcv]; first | rfl | exact hz | (rw [h13, hz']; rfl)
  · have hq0 := fz_lt hq (fun e => hz (by rw [h13, e]; rfl))
    have hpl : (plen (fs.drop q)).2 = fs.drop q := by
      rw [drop_cons0 hq0]; exact plen_other _ hn1 hn2 hn3
    obtain ⟨hcv, hrs⟩ := pd_at hr hpl hq0
    iterate 4 sl_step Hc
    sl_cases hd
    · iapply K $$ %_ %_ [] HB
      ipureintro
      have hc : (parseDir t).conv = 100 := by
        rw [hcv]; exact setWidth_byte_inj' (by rw [← h13]; first | exact hd | (rw [hd]; rfl))
      refine HEnt.mk hR hy0 ?_ (by dregs) (by rw [hc]; exact int_ok _ (by decide)) ?_
      · simp (disch := decide) only [updX_ne, updX_same]; rw [hrs, len_drop_sub (by omega), h25]; bv_omega
      · simp (disch := decide) only [updX_ne, updX_same]; rw [hcv, h13]
    · iapply (d_bf54 (x := x) (dqf := dqf) (pf := pf) (Φ := Φ) (t := t) (i := i) (k := k) pm hpm) $$
        Hc HR %_ [] K HB
      ipureintro
      refine HTbl.mk hR hy0 ?_ (by dregs) ?_ (by rw [hcv]; intro e; apply hd; rw [h13, e]; rfl)
      · simp (disch := decide) only [updX_ne, updX_same]; rw [hrs, len_drop_sub (by omega), h25]; bv_omega
      · simp (disch := decide) only [updX_ne, updX_same]; rw [hcv, h13]

end disp


omit G in
theorem FRegs.upd' {x y y' : Nat → BitVec 64} {i k : Nat} (h : FRegs x y i k)
    (h' : ∀ j, j ∉ callerSaved → j ≠ 8 → j ≠ 25 → y' j = y j) : FRegs x y' i k := by
  obtain ⟨hy, h2, h9, h18, h19, h20, h21, h22, h23, h24⟩ := h
  refine ⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h' j (by simp only [fClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega)
      (by simp only [fClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj; omega)
      (by simp only [fClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj; omega)]
    exact hy j hj
  all_goals first
    | (rw [h' 2 (by decide) (by decide) (by decide)]; assumption)
    | (rw [h' 9 (by decide) (by decide) (by decide)]; assumption)
    | (rw [h' 18 (by decide) (by decide) (by decide)]; assumption)
    | (rw [h' 19 (by decide) (by decide) (by decide)]; assumption)
    | (rw [h' 20 (by decide) (by decide) (by decide)]; assumption)
    | (rw [h' 21 (by decide) (by decide) (by decide)]; assumption)
    | (rw [h' 22 (by decide) (by decide) (by decide)]; assumption)
    | (rw [h' 23 (by decide) (by decide) (by decide)]; assumption)
    | (rw [h' 24 (by decide) (by decide) (by decide)]; assumption)

omit G in
theorem DPre.of {x y : Nat → BitVec 64} {fs t : List Byte} {i k q : Nat} (h : FRegs x y i k)
    (h8 : y 8 = x 12 + BitVec.ofNat 64 (8 * (k + (parseDir t).valSlot))) (h25 : y 25 = x 11 + BitVec.ofNat 64 q)
    (hy0 : y 0 = 0) (hr : fs.drop q = (pprec (pw t).2.2).2) (hq : q ≤ fs.length) (hz : 0 ∉ fs) :
    DPre x fs t i k q y := by
  obtain ⟨hy, h2, h9, h18, h19, h20, h21, h22, h23, h24⟩ := h
  refine ⟨⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h25, hy0, hr, hq, hz⟩
  · by_cases e : j = 25
    · subst e; exact absurd (by decide) hj
    · rw [updX_ne _ _ _ _ e]; exact hy j hj
  all_goals simp (disch := decide) only [updX_ne, updX_same]
  all_goals assumption

syntax "fregs" : tactic
macro_rules | `(tactic| fregs) => `(tactic| (intro j hj _ _; simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj; simp (disch := omega) only [updX_ne]))

section parse
variable {x : Nat → BitVec 64} {dqf : DFrac} {pf : Perm} {dqa : DFrac} {pa : Perm}
  {args : List (BitVec 64)} {Φ : Byte → IP}

/-- The parser's continuation: the dispatch at `bf24` with the spec filled in. -/
abbrev parK (fs t : List Byte) (i k : Nat) (g : Nat → BitVec 64) (W : BitVec 64) (P : BitVec 32) : IP :=
  iprop(∀ q y, ⌜DPre x fs t i k q y ∧ y 13 = ((fs ++ [0]).getD q 0).setWidth 64⌝ -∗
    (∃ l z, fSpec (x 2 - 128) l z W P) -∗ bytesQ (x 11) dqf pf (fs ++ [0]) -∗ argsAt (x 12) dqa pa args -∗
    WP (AExpr.run ⟨&__fmt+0x18c#64, y, g⟩) {{ Φ }})

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `bf1c`: `left` clears `zero`. -/
theorem p_bf1c {fs t : List Byte} {i k : Nat} {g : Nat → BitVec 64} {W : BitVec 64} {P : BitVec 32}
    (hsp : (x 2).toNat % 16 = 0) :
    ⊢ textCode -∗ ∀ q y l z, ⌜DPre x fs t i k q y ∧ y 13 = ((fs ++ [0]).getD q 0).setWidth 64⌝ -∗
      fSpec (x 2 - 128) l z W P -∗
      parK (x := x) (dqf := dqf) (pf := pf) (dqa := dqa) (pa := pa) (args := args) (Φ := Φ) fs t i k g W P -∗
      bytesQ (x 11) dqf pf (fs ++ [0]) -∗ argsAt (x 12) dqa pa args -∗
      WP (AExpr.run ⟨&__fmt+0x184#64, y, g⟩) {{ Φ }} := by
  iintro #Hc %q %y %l %z %⟨hD, h13⟩ HS K HB HA
  have h2 : y 2 = x 2 - 128 := by
    have := hD.1.2.1; rwa [updX_ne _ _ _ _ (by decide)] at this
  sl_step Hc
  sl_cases ha
  · iapply K $$ %q %y %⟨hD, h13⟩ [HS] HB HA
    iexists l, z; iexact HS
  · icases HS with ⟨H0, ⟨Hl, Hz, Hw⟩, Hp, H20, H32⟩
    have : (x 2 - 128 + 8 + 4).toNat % 4 = 0 := by bv_omega
    sl_step Hc with Hz
    iapply K $$ %q %_ %⟨hD.upd (fun j hj => rfl), h13⟩ [H0 Hl Hz Hw Hp H20 H32] HB HA
    iexists l, _
    isplitl [H0]; · iexact H0
    isplitl [Hl Hz Hw]
    · isplitl [Hl]; · iexact Hl
      isplitl [Hz]; · iexact Hz
      iexact Hw
    isplitl [Hp]; · iexact Hp
    isplitl [H20]; · iexact H20
    iexact H32

end parse


abbrev IsDig (b : Byte) : Prop := 48 ≤ b.toNat ∧ b.toNat ≤ 57

omit G in
theorem pnum_step {fs : List Byte} {q : Nat} (hq : q ≤ fs.length) (v : Nat) :
    pnum (fs.drop q) v = if IsDig ((fs ++ [0]).getD q 0) then
      pnum (fs.drop (q + 1)) (if v < 214748354 then v * 10 + (((fs ++ [0]).getD q 0).toNat - 48) else v)
      else (v, fs.drop q) := by
  rcases Nat.lt_or_eq_of_le hq with h | h
  · rw [drop_cons0 h]; rfl
  · subst h; rw [cstr_getD_len]; simp [pnum]

omit G in
theorem num_acc_nat (v : Nat) (b : BitVec 8) (hv : v ≤ 214748353) (hd : 48 ≤ b.toNat ∧ b.toNat ≤ 57) :
    BitVec.ofNat 64 (v*10 + (b.toNat-48)) = BitVec.ofNat 64 v * 10#64 + (b.setWidth 64 - 48#64) := by
  bv_omega

omit G in
theorem num_slt (v : Nat) (hv : v ≤ 2147483539) :
    (214748353#64).slt (BitVec.ofNat 64 v) = true ↔ 214748354 ≤ v := by
  have : BitVec.ofNat 64 v ≤ 2147483539#64 := by bv_omega
  have e : (214748353#64).slt (BitVec.ofNat 64 v) = true ↔ 214748353#64 < BitVec.ofNat 64 v := by
    constructor <;> intro h <;> bv_decide
  rw [e]; bv_omega

omit G in
theorem isDig_bv (b : Byte) : IsDig b ↔ (48#8 ≤ b ∧ b ≤ 57#8) := by
  simp only [IsDig, BitVec.le_def]; rfl

omit G in
theorem dig_cond (b : Byte) :
    (¬ 9#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.setWidth 64 b + 18446744073709551568#64)) &&&
      255#64) ↔ IsDig b := by
  rw [isDig_bv]; constructor <;> intro h <;> bv_decide

omit G in
theorem dig_sub (b : Byte) (h : IsDig b) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.setWidth 64 b + 18446744073709551568#64)) =
      BitVec.setWidth 64 b - 48#64 := by
  rw [isDig_bv] at h; bv_decide

omit G in
theorem num_acc_bv (w : BitVec 64) (b : BitVec 8) (hv : w ≤ 214748353#64) (hd : 48#8 ≤ b ∧ b ≤ 57#8) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (b.setWidth 64 - 48#64) + BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64
        (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 w <<< 2#5)) +
          BitVec.extractLsb' 0 32 w)) <<< 1#5))) = w * 10#64 + (b.setWidth 64 - 48#64) := by
  bv_decide

omit G in
theorem num_acc (v : Nat) (b : Byte) (hv : v ≤ 214748353) (hd : IsDig b) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (b.setWidth 64 - 48#64) + BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64
        (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 v) <<< 2#5)) +
          BitVec.extractLsb' 0 32 (BitVec.ofNat 64 v))) <<< 1#5))) =
      BitVec.ofNat 64 (v*10 + (b.toNat-48)) := by
  rw [num_acc_nat v b hv hd]
  exact num_acc_bv _ b (by bv_omega) (by constructor <;> bv_omega)

section parse2
variable {x : Nat → BitVec 64} {dqf : DFrac} {pf : Perm} {Φ : Byte → IP}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- The precision digit loop `bfb4`–`bfd8`. -/
theorem p_pnum {fs : List Byte} {g y0 : Nat → BitVec 64} (T : Nat × List Byte) (hpf : pf.r = true) :
    ∀ d q v (y : Nat → BitVec 64), fs.length - q = d → q < fs.length → IsDig ((fs ++ [0]).getD q 0) →
      Clobbers y0 y [11, 12, 13, 14, 25] → y 0 = 0 → y 17 = 9#64 → y 16 = 0xcccccc1#64 →
      y 25 = x 11 + BitVec.ofNat 64 q → y 14 = ((fs ++ [0]).getD q 0).setWidth 64 - 48#64 →
      y 12 = BitVec.ofNat 64 v → v ≤ 2147483539 → pnum (fs.drop q) v = T →
      ⊢ textCode -∗ bytesQ (x 11) dqf pf (fs ++ [0]) -∗
        (∀ q v y, ⌜q ≤ fs.length ∧ Clobbers y0 y [11, 12, 13, 14, 25] ∧
          y 13 = ((fs ++ [0]).getD q 0).setWidth 64 ∧ y 25 = x 11 + BitVec.ofNat 64 q ∧
          y 12 = BitVec.ofNat 64 v ∧ v ≤ 2147483539 ∧ T = (v, fs.drop q)⌝ -∗
          bytesQ (x 11) dqf pf (fs ++ [0]) -∗ WP (AExpr.run ⟨&__fmt+0x244#64, y, g⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&__fmt+0x21c#64, y, g⟩) {{ Φ }}
  | d, q, v, y, hd, hq, hdig, hy, hy0, hy17, hy16, hy25, hy14, hy12, hv, hT => by
    rw [pnum_step (Nat.le_of_lt hq), if_pos hdig] at hT
    have tail : ∀ v' (y' : Nat → BitVec 64), Clobbers y0 y' [11, 12, 13, 14, 25] → y' 0 = 0 →
        y' 17 = 9#64 → y' 16 = 0xcccccc1#64 → y' 25 = x 11 + BitVec.ofNat 64 q →
        y' 12 = BitVec.ofNat 64 v' → v' ≤ 2147483539 → pnum (fs.drop (q + 1)) v' = T →
        ⊢ textCode -∗ bytesQ (x 11) dqf pf (fs ++ [0]) -∗
          (∀ q v y, ⌜q ≤ fs.length ∧ Clobbers y0 y [11, 12, 13, 14, 25] ∧
            y 13 = ((fs ++ [0]).getD q 0).setWidth 64 ∧ y 25 = x 11 + BitVec.ofNat 64 q ∧
            y 12 = BitVec.ofNat 64 v ∧ v ≤ 2147483539 ∧ T = (v, fs.drop q)⌝ -∗
            bytesQ (x 11) dqf pf (fs ++ [0]) -∗ WP (AExpr.run ⟨&__fmt+0x244#64, y, g⟩) {{ Φ }}) -∗
          WP (AExpr.run ⟨&__fmt+0x230#64, y', g⟩) {{ Φ }} := by
      intro v' y' hy' hy0' hy17' hy16' hy25' hy12' hv' hT'
      iintro #Hc HB K
      have hadr : y' 25 + 1#64 = x 11 + BitVec.ofNat 64 (q + 1) := by rw [hy25']; bv_omega
      ihave ⟨Hb, Hw⟩ := bytesQ_read (fs ++ [0]) (q + 1) (x 11) (by simp; omega) $$ HB
      sl_step Hc with Hb
      ihave HB := Hw $$ Hb
      iterate 4 sl_step Hc
      rw [pnum_step (by omega)] at hT'
      sl_cases hc <;> rw [hy17'] at hc
      · have hd' : IsDig ((fs ++ [0]).getD (q + 1) 0) := (dig_cond _).1 hc
        rw [if_pos hd'] at hT'
        have hq1 : q + 1 < fs.length := fz_lt (by omega) (fun e => by rw [e] at hd'; exact absurd hd' (by decide))
        iapply (p_pnum T hpf (fs.length - (q + 1)) (q + 1) v' _ rfl hq1 hd' (hy'.trans (by clobbers))
          (by sl_simp; try exact hy0') (by sl_simp; try exact hy17') (by sl_simp; try exact hy16')
          (by sl_simp; rw [hy25']; bv_omega) (by sl_simp; exact dig_sub _ hd') (by sl_simp; try exact hy12') hv'
          (by rw [pnum_step (by omega), if_pos hd']; exact hT')) $$ Hc HB K
      · have hd' : ¬ IsDig ((fs ++ [0]).getD (q + 1) 0) := fun h => hc ((dig_cond _).2 h)
        rw [if_neg hd'] at hT'
        iapply K $$ %(q + 1) %v' %_ [] HB
        ipureintro
        refine ⟨by omega, hy'.trans (by clobbers), ?_, ?_, ?_, hv', hT'.symm⟩ <;> sl_simp
        · rw [hy25']; bv_omega
        · exact hy12'
    iintro #Hc HB K
    sl_step Hc
    sl_cases hlt
    · rw [hy12, hy16] at hlt
      rw [if_neg (by have := (num_slt v hv).1 hlt; omega)] at hT
      iapply (tail v y hy hy0 hy17 hy16 hy25 hy12 hv hT) $$ Hc HB K
    · rw [hy12, hy16, num_slt v hv] at hlt
      rw [if_pos (by omega)] at hT
      iterate 4 sl_step Hc
      iapply (tail _ _ (hy.trans (by clobbers)) (by sl_simp; try exact hy0) (by sl_simp; try exact hy17)
        (by sl_simp; try exact hy16) (by sl_simp; try exact hy25) ?_ (by omega) hT) $$ Hc HB K
      sl_simp; rw [hy12, hy14]; exact num_acc v _ (by omega) hdig
  termination_by d _ => d

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- The width digit loop `bedc`–`bf00`. -/
theorem p_wnum {fs : List Byte} {g y0 : Nat → BitVec 64} (T : Nat × List Byte) (hpf : pf.r = true) :
    ∀ d q v (y : Nat → BitVec 64), fs.length - q = d → q < fs.length → IsDig ((fs ++ [0]).getD q 0) →
      Clobbers y0 y [11, 12, 13, 14, 15] → y 0 = 0 → y 10 = 9#64 → y 24 = 0xcccccc1#64 →
      y 15 = x 11 + BitVec.ofNat 64 q → y 14 = ((fs ++ [0]).getD q 0).setWidth 64 - 48#64 →
      y 12 = BitVec.ofNat 64 v → v ≤ 2147483539 → pnum (fs.drop q) v = T →
      ⊢ textCode -∗ bytesQ (x 11) dqf pf (fs ++ [0]) -∗
        (∀ q v y, ⌜q ≤ fs.length ∧ Clobbers y0 y [11, 12, 13, 14, 15] ∧
          y 13 = ((fs ++ [0]).getD q 0).setWidth 64 ∧ y 15 = x 11 + BitVec.ofNat 64 q ∧
          y 12 = BitVec.ofNat 64 v ∧ v ≤ 2147483539 ∧ T = (v, fs.drop q)⌝ -∗
          bytesQ (x 11) dqf pf (fs ++ [0]) -∗ WP (AExpr.run ⟨&__fmt+0x16c#64, y, g⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&__fmt+0x144#64, y, g⟩) {{ Φ }}
  | d, q, v, y, hd, hq, hdig, hy, hy0, hy17, hy16, hy25, hy14, hy12, hv, hT => by
    rw [pnum_step (Nat.le_of_lt hq), if_pos hdig] at hT
    have tail : ∀ v' (y' : Nat → BitVec 64), Clobbers y0 y' [11, 12, 13, 14, 15] → y' 0 = 0 →
        y' 10 = 9#64 → y' 24 = 0xcccccc1#64 → y' 15 = x 11 + BitVec.ofNat 64 q →
        y' 12 = BitVec.ofNat 64 v' → v' ≤ 2147483539 → pnum (fs.drop (q + 1)) v' = T →
        ⊢ textCode -∗ bytesQ (x 11) dqf pf (fs ++ [0]) -∗
          (∀ q v y, ⌜q ≤ fs.length ∧ Clobbers y0 y [11, 12, 13, 14, 15] ∧
            y 13 = ((fs ++ [0]).getD q 0).setWidth 64 ∧ y 15 = x 11 + BitVec.ofNat 64 q ∧
            y 12 = BitVec.ofNat 64 v ∧ v ≤ 2147483539 ∧ T = (v, fs.drop q)⌝ -∗
            bytesQ (x 11) dqf pf (fs ++ [0]) -∗ WP (AExpr.run ⟨&__fmt+0x16c#64, y, g⟩) {{ Φ }}) -∗
          WP (AExpr.run ⟨&__fmt+0x158#64, y', g⟩) {{ Φ }} := by
      intro v' y' hy' hy0' hy17' hy16' hy25' hy12' hv' hT'
      iintro #Hc HB K
      have hadr : y' 15 + 1#64 = x 11 + BitVec.ofNat 64 (q + 1) := by rw [hy25']; bv_omega
      ihave ⟨Hb, Hw⟩ := bytesQ_read (fs ++ [0]) (q + 1) (x 11) (by simp; omega) $$ HB
      sl_step Hc with Hb
      ihave HB := Hw $$ Hb
      iterate 4 sl_step Hc
      rw [pnum_step (by omega)] at hT'
      sl_cases hc <;> rw [hy17'] at hc
      · have hd' : IsDig ((fs ++ [0]).getD (q + 1) 0) := (dig_cond _).1 hc
        rw [if_pos hd'] at hT'
        have hq1 : q + 1 < fs.length := fz_lt (by omega) (fun e => by rw [e] at hd'; exact absurd hd' (by decide))
        iapply (p_wnum T hpf (fs.length - (q + 1)) (q + 1) v' _ rfl hq1 hd' (hy'.trans (by clobbers))
          (by sl_simp; try exact hy0') (by sl_simp; try exact hy17') (by sl_simp; try exact hy16')
          (by sl_simp; rw [hy25']; bv_omega) (by sl_simp; exact dig_sub _ hd') (by sl_simp; try exact hy12') hv'
          (by rw [pnum_step (by omega), if_pos hd']; exact hT')) $$ Hc HB K
      · have hd' : ¬ IsDig ((fs ++ [0]).getD (q + 1) 0) := fun h => hc ((dig_cond _).2 h)
        rw [if_neg hd'] at hT'
        iapply K $$ %(q + 1) %v' %_ [] HB
        ipureintro
        refine ⟨by omega, hy'.trans (by clobbers), ?_, ?_, ?_, hv', hT'.symm⟩ <;> sl_simp
        · rw [hy25']; bv_omega
        · exact hy12'
    iintro #Hc HB K
    sl_step Hc
    sl_cases hlt
    · rw [hy12, hy16] at hlt
      rw [if_neg (by have := (num_slt v hv).1 hlt; omega)] at hT
      iapply (tail v y hy hy0 hy17 hy16 hy25 hy12 hv hT) $$ Hc HB K
    · rw [hy12, hy16, num_slt v hv] at hlt
      rw [if_pos (by omega)] at hT
      iterate 4 sl_step Hc
      iapply (tail _ _ (hy.trans (by clobbers)) (by sl_simp; try exact hy0) (by sl_simp; try exact hy17)
        (by sl_simp; try exact hy16) (by sl_simp; try exact hy25) ?_ (by omega) hT) $$ Hc HB K
      sl_simp; rw [hy12, hy14]; exact num_acc v _ (by omega) hdig
  termination_by d _ => d

end parse2


omit G in
theorem pd_wstar (t : List Byte) : (parseDir t).wstar = (pw t).1 := by
  simp only [parseDir]; split <;> rfl

omit G in
theorem pd_prec (t : List Byte) : (parseDir t).prec = (pprec (pw t).2.2).1 := by
  simp only [parseDir]; split <;> rfl

omit G in
theorem pprec_none {fs : List Byte} {q : Nat} (hq : q ≤ fs.length) (h : (fs ++ [0]).getD q 0 ≠ 46) :
    pprec (fs.drop q) = (none, fs.drop q) := by
  rcases Nat.lt_or_eq_of_le hq with hl | hl
  · rw [drop_cons0 hl]; simp only [pprec]; rw [if_neg h]
  · subst hl; simp [pprec]

omit G in
theorem pprec_star {fs : List Byte} {q : Nat} (hq : q + 1 < fs.length) (h : (fs ++ [0]).getD q 0 = 46)
    (h1 : (fs ++ [0]).getD (q + 1) 0 = 42) : pprec (fs.drop q) = (some none, fs.drop (q + 2)) := by
  rw [drop_cons0 (by omega), drop_cons0 hq, h, h1]; rfl

omit G in
theorem pprec_num {fs : List Byte} {q : Nat} (hq : q < fs.length) (h : (fs ++ [0]).getD q 0 = 46)
    (h1 : (fs ++ [0]).getD (q + 1) 0 ≠ 42) :
    pprec (fs.drop q) = (some (some (pnum (fs.drop (q + 1)) 0).1), (pnum (fs.drop (q + 1)) 0).2) := by
  rw [drop_cons0 hq, h]
  rcases Nat.lt_or_eq_of_le (show q + 1 ≤ fs.length by omega) with hl | hl
  · rw [drop_cons0 hl]; simp only [pprec, if_true]; rw [if_neg h1]
  · rw [show fs.drop (q + 1) = [] by simp; omega]; rfl

section parse3
variable {x : Nat → BitVec 64} {dqf : DFrac} {pf : Perm} {dqa : DFrac} {pa : Perm}
  {args : List (BitVec 64)} {Φ : Byte → IP}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `bfdc`: store a numeric precision. -/
theorem p_bfdc {fs t : List Byte} {i k : Nat} {g : Nat → BitVec 64} {W : BitVec 64} {P : BitVec 32}
    (hsp : (x 2).toNat % 16 = 0) :
    ⊢ textCode -∗ ∀ q y (v : Nat) l z, ⌜DPre x fs t i k q y ∧ y 13 = ((fs ++ [0]).getD q 0).setWidth 64 ∧
      y 12 = BitVec.ofNat 64 v ∧ v ≤ 2147483539⌝ -∗
      fSpec (x 2 - 128) l z W P -∗
      parK (x := x) (dqf := dqf) (pf := pf) (dqa := dqa) (pa := pa) (args := args) (Φ := Φ) fs t i k g W
        (BitVec.ofNat 32 v) -∗
      bytesQ (x 11) dqf pf (fs ++ [0]) -∗ argsAt (x 12) dqa pa args -∗
      WP (AExpr.run ⟨&__fmt+0x244#64, y, g⟩) {{ Φ }} := by
  iintro #Hc %q %y %v %l %z %⟨hD, h13, h12, hv⟩ HS K HB HA
  have h2 : y 2 = x 2 - 128 := by
    have := hD.1.2.1; rwa [updX_ne _ _ _ _ (by decide)] at this
  have hals : (x 2 - 128 + 8 + 16).toNat % 4 = 0 := by bv_omega
  icases HS with ⟨H0, HSA, Hp, H20, H32⟩
  sl_step Hc with Hp
  sl_step Hc
  rw [h12, show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 v) = BitVec.ofNat 32 v by
    apply BitVec.eq_of_toNat_eq; simp]
  iapply (p_bf1c (x := x) (fs := fs) (t := t) (i := i) (k := k) (dqf := dqf) (pf := pf) (dqa := dqa)
    (pa := pa) (args := args) (Φ := Φ) hsp) $$ Hc %q %y %l %z [] [H0 HSA Hp H20 H32] K HB HA
  · ipureintro; exact ⟨hD, h13⟩
  · isplitl [H0]; · iexact H0
    isplitl [HSA]; · iexact HSA
    isplitl [Hp]; · iexact Hp
    isplitl [H20]; · iexact H20
    iexact H32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `bf14`: the precision. -/
theorem p_bf14 {fs t : List Byte} {i k : Nat} {g : Nat → BitVec 64} {W : BitVec 64}
    (hsp : (x 2).toNat % 16 = 0) (hap : (x 12).toNat % 8 = 0) (hpf : pf.r = true) (hpa : pa.r = true) :
    ⊢ textCode -∗ ∀ q y l z, ⌜FRegs x y i k ∧ y 0 = 0 ∧ y 13 = ((fs ++ [0]).getD q 0).setWidth 64 ∧
      y 25 = x 11 + BitVec.ofNat 64 q ∧ y 8 = x 12 + BitVec.ofNat 64 (8 * (k + if (pw t).1 then 1 else 0)) ∧
      fs.drop q = (pw t).2.2 ∧ q ≤ fs.length ∧ 0 ∉ fs ∧ k + (parseDir t).valSlot ≤ args.length⌝ -∗
      fSpec (x 2 - 128) l z W 0xffffffff#32 -∗
      parK (x := x) (dqf := dqf) (pf := pf) (dqa := dqa) (pa := pa) (args := args) (Φ := Φ) fs t i k g W
        ((parseDir t).precVA (args.drop k)) -∗
      bytesQ (x 11) dqf pf (fs ++ [0]) -∗ argsAt (x 12) dqa pa args -∗
      WP (AExpr.run ⟨&__fmt+0x17c#64, y, g⟩) {{ Φ }} := by
  iintro #Hc %q %y %l %z %⟨hR, hy0, h13, h25, h8, hw, hq, h0, hna⟩ HS K HB HA
  have h2 : y 2 = x 2 - 128 := hR.2.1
  have hvs : (parseDir t).valSlot = (if (pw t).1 then 1 else 0) +
      (if (pprec (pw t).2.2).1 = some none then 1 else 0) := by
    simp only [Dir.valSlot, pd_wstar, pd_prec]
  sl_step Hc; sl_step Hc
  sl_cases hdot
  · have hb : (fs ++ [0]).getD q 0 = 46 := setWidth_byte_inj' (by rw [← h13, hdot]; rfl)
    have hq0 := fz_lt hq (by rw [hb]; decide)
    have hadr : y 25 + 1#64 = x 11 + BitVec.ofNat 64 (q + 1) := by rw [h25]; bv_omega
    ihave ⟨Hb, Hw⟩ := bytesQ_read (fs ++ [0]) (q + 1) (x 11) (by simp; omega) $$ HB
    sl_step Hc with Hb
    ihave HB := Hw $$ Hb
    sl_step Hc; sl_step Hc
    sl_cases hst
    · have hb1 : (fs ++ [0]).getD (q + 1) 0 = 42 := setWidth_byte_inj' (by rw [hst]; rfl)
      have hq1 := fz_lt (show q + 1 ≤ fs.length by omega) (by rw [hb1]; decide)
      have hp := pprec_star hq1 hb hb1
      rw [← hw, hp] at hvs
      have hka : k + (if (pw t).1 then 1 else 0) < args.length := by simp at hvs; omega
      ihave ⟨Hv, HAw⟩ := argsAt_get args (k + (if (pw t).1 then 1 else 0)) (x 12) hka $$ HA
      rw [← h8]
      have hal : (y 8).toNat % 4 = 0 := by rw [h8]; bv_omega
      ihave ⟨Hlo, Hhi⟩ := (ptsN_8_split _).1 $$ Hv
      sl_step Hc with Hlo
      ihave HA := HAw $$ [Hlo Hhi]
      · iapply (ptsN_8_split _).2; isplitl [Hlo]; · iexact Hlo
        iexact Hhi
      iterate 3 sl_step Hc
      have hPV : (parseDir t).precVA (args.drop k) =
          let p := (args.getD (k + if (pw t).1 then 1 else 0) 0).extractLsb' 0 32
          if p.slt 0 then 0xffffffff#32 else p := by
        simp only [Dir.precVA, pd_prec, Dir.argW]; rw [← hw, hp]; dsimp only; rw [getD_drop', pd_wstar]
      have hadr2 : y 25 + 2#64 = x 11 + BitVec.ofNat 64 (q + 2) := by rw [h25]; bv_omega
      have hals : (x 2 - 128 + 8 + 16).toNat % 4 = 0 := by bv_omega
      have h8' : y 8 + 8#64 = x 12 + BitVec.ofNat 64 (8 * (k + (parseDir t).valSlot)) := by
        rw [h8, hvs, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      icases HS with ⟨H0, HSA, Hp, H20, H32⟩
      sl_cases hneg
      · have hn : ((args.getD (k + if (pw t).1 then 1 else 0) 0).extractLsb' 0 32).slt 0 = true := by
          revert hneg; generalize args.getD (k + if (pw t).1 then 1 else 0) 0 = A; intro h; bv_decide
        simp only [hn, if_true] at hPV
        rw [hPV]
        sl_step Hc
        ihave ⟨Hb, Hw⟩ := bytesQ_read (fs ++ [0]) (q + 2) (x 11) (by simp; omega) $$ HB
        sl_step Hc with Hb
        ihave HB := Hw $$ Hb
        sl_step Hc with Hp
        iterate 2 sl_step Hc
        iapply (p_bf1c (x := x) (fs := fs) (t := t) (i := i) (k := k) (dqf := dqf) (pf := pf) (dqa := dqa)
          (pa := pa) (args := args) (Φ := Φ) hsp) $$ Hc %(q + 2) %_ %l %z [] [H0 HSA Hp H20 H32] K HB HA
        · ipureintro
          refine ⟨DPre.of (hR.upd' (by fregs)) ?_ ?_ ?_ (by rw [← hw, hp]) (by omega) h0, ?_⟩ <;>
            simp (disch := decide) only [updX_ne, updX_same]
          · exact h8'
          · rw [h25]; bv_omega
          · exact hy0
        · isplitl [H0]; · iexact H0
          isplitl [HSA]; · iexact HSA
          isplitl [Hp]; · iexact Hp
          isplitl [H20]; · iexact H20
          iexact H32
      · have hn : ((args.getD (k + if (pw t).1 then 1 else 0) 0).extractLsb' 0 32).slt 0 = false := by
          revert hneg; generalize args.getD (k + if (pw t).1 then 1 else 0) 0 = A; intro h; bv_decide
        simp only [hn, Bool.false_eq_true, if_false] at hPV
        rw [hPV]
        ihave ⟨Hb, Hw⟩ := bytesQ_read (fs ++ [0]) (q + 2) (x 11) (by simp; omega) $$ HB
        sl_step Hc with Hb
        ihave HB := Hw $$ Hb
        sl_step Hc with Hp
        iterate 2 sl_step Hc
        rw [show ∀ A : BitVec 64, BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 A)) =
          BitVec.extractLsb' 0 32 A from fun A => by bv_decide]
        iapply (p_bf1c (x := x) (fs := fs) (t := t) (i := i) (k := k) (dqf := dqf) (pf := pf) (dqa := dqa)
          (pa := pa) (args := args) (Φ := Φ) hsp) $$ Hc %(q + 2) %_ %l %z [] [H0 HSA Hp H20 H32] K HB HA
        · ipureintro
          refine ⟨DPre.of (hR.upd' (by fregs)) ?_ ?_ ?_ (by rw [← hw, hp]) (by omega) h0, ?_⟩ <;>
            simp (disch := decide) only [updX_ne, updX_same]
          · exact h8'
          · rw [h25]; bv_omega
          · exact hy0
        · isplitl [H0]; · iexact H0
          isplitl [HSA]; · iexact HSA
          isplitl [Hp]; · iexact Hp
          isplitl [H20]; · iexact H20
          iexact H32
    · have hb1 : (fs ++ [0]).getD (q + 1) 0 ≠ 42 := fun e => hst (by rw [e]; rfl)
      have hp := pprec_num hq0 hb hb1
      rw [← hw, hp] at hvs
      simp only [Option.some.injEq, reduceCtorEq, if_false, Nat.add_zero] at hvs
      have hPV : (parseDir t).precVA (args.drop k) = BitVec.ofNat 32 (pnum (fs.drop (q + 1)) 0).1 := by
        simp only [Dir.precVA, pd_prec]; rw [← hw, hp]
      rw [hPV]
      have hD : ∀ q' (y' : Nat → BitVec 64), q' ≤ fs.length → (∀ j, j ∉ callerSaved → j ≠ 25 → y' j = y j) →
          y' 25 = x 11 + BitVec.ofNat 64 q' → (pnum (fs.drop (q + 1)) 0).2 = fs.drop q' →
          DPre x fs t i k q' y' := fun q' y' hq' hy' h25' hT' =>
        DPre.of (hR.upd' fun j hj _ h25 => hy' j hj h25)
          (by rw [hy' 8 (by decide) (by decide), h8, hvs]) h25' ((hy' 0 (by decide) (by decide)).trans hy0)
          (by rw [← hw, hp, hT']) hq' h0
      iterate 9 sl_step Hc
      sl_cases hnd
      · have hd' : ¬ IsDig ((fs ++ [0]).getD (q + 1) 0) := fun h => (dig_cond _).2 h hnd
        have hT := pnum_step (fs := fs) (q := q + 1) (by omega) 0
        rw [if_neg hd'] at hT
        rw [hT]
        iapply (p_bfdc (x := x) (fs := fs) (t := t) (i := i) (k := k) (dqf := dqf) (pf := pf) (dqa := dqa)
          (pa := pa) (args := args) (Φ := Φ) hsp) $$ Hc %(q + 1) %_ %0 %l %z [] HS K HB HA
        ipureintro
        refine ⟨hD (q + 1) _ (by omega) (by dregs) ?_ (by rw [hT]), ?_, ?_, by omega⟩ <;>
          simp (disch := decide) only [updX_ne, updX_same]
        · rw [h25]; bv_omega
        · rfl
      · have hd : IsDig ((fs ++ [0]).getD (q + 1) 0) := (dig_cond _).1 hnd
        have hq1 : q + 1 < fs.length := fz_lt (by omega) (fun e => by rw [e] at hd; exact absurd hd (by decide))
        sl_regs y1 hy1
        iapply (p_pnum (x := x) (dqf := dqf) (pf := pf) (Φ := Φ) (fs := fs) (g := g) (y0 := y1)
          (pnum (fs.drop (q + 1)) 0) hpf (fs.length - (q + 1)) (q + 1) 0 y1 rfl hq1 hd (fun _ _ => rfl)
          (by rw [← hy1]; sl_simp; try exact hy0) (by rw [← hy1]; sl_simp) (by rw [← hy1]; sl_simp)
          (by rw [← hy1]; sl_simp; rw [h25]; bv_omega) (by rw [← hy1]; sl_simp; exact dig_sub _ hd)
          (by rw [← hy1]; sl_simp; rfl) (by omega) rfl) $$ Hc HB [HS K HA]
        iintro %q' %v %y' %⟨hq', hcl, h13', h25', h12', hv', hT⟩ HB
        rw [hT]
        iapply (p_bfdc (x := x) (fs := fs) (t := t) (i := i) (k := k) (dqf := dqf) (pf := pf) (dqa := dqa)
          (pa := pa) (args := args) (Φ := Φ) hsp) $$ Hc %q' %y' %v %l %z [] HS K HB HA
        ipureintro
        refine ⟨hD q' y' hq' (fun j hj h25 => ?_) h25' (by rw [hT]), h13', h12', hv'⟩
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
        rw [hcl j (by simp only [List.mem_cons, List.not_mem_nil, _root_.or_false]; omega), ← hy1]
        simp (disch := omega) only [updX_ne]
  · have hn : (fs ++ [0]).getD q 0 ≠ 46 := fun e => hdot (by rw [h13, e]; rfl)
    have hp := pprec_none hq hn
    rw [← hw] at hvs
    have hP : (parseDir t).precVA (args.drop k) = 0xffffffff#32 := by
      simp only [Dir.precVA, pd_prec]; rw [← hw, hp]
    rw [hP]
    iapply (p_bf1c (x := x) (fs := fs) (t := t) (i := i) (k := k) (dqf := dqf) (pf := pf) (dqa := dqa) (pa := pa)
      (args := args) (Φ := Φ) hsp) $$ Hc %q %_ %l %z [] HS K HB HA
    ipureintro
    refine ⟨DPre.of (hR.upd' (by fregs)) ?_ ?_ ?_ (by rw [← hw, hp]) hq h0, ?_⟩ <;>
      simp (disch := decide) only [updX_ne, updX_same]
    · rw [h8, hvs, hp]; simp
    · exact h25
    · exact hy0
    · exact h13

end parse3


omit G in
theorem pw_star {fs t : List Byte} {q : Nat} (hf : (pflags t false false).2.2 = fs.drop q) (hq : q < fs.length)
    (h : (fs ++ [0]).getD q 0 = 42) : pw t = (true, 0, fs.drop (q + 1)) := by
  simp only [pw]; rw [hf, drop_cons0 hq, h]; rfl

omit G in
theorem pw_num {fs t : List Byte} {q : Nat} (hf : (pflags t false false).2.2 = fs.drop q) (hq : q ≤ fs.length)
    (h : (fs ++ [0]).getD q 0 ≠ 42) : pw t = (false, pnum (fs.drop q) 0) := by
  simp only [pw]; rw [hf]
  rcases Nat.lt_or_eq_of_le hq with hl | hl
  · rw [drop_cons0 hl]; simp only; rw [if_neg h]
  · subst hl; simp [pnum]

section parse4
variable {x : Nat → BitVec 64} {dqf : DFrac} {pf : Perm} {dqa : DFrac} {pa : Perm}
  {args : List (BitVec 64)} {Φ : Byte → IP}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `bf04`: store a numeric width. -/
theorem p_bf04 {fs t : List Byte} {i k : Nat} {g : Nat → BitVec 64}
    (hsp : (x 2).toNat % 16 = 0) (hap : (x 12).toNat % 8 = 0) (hpf : pf.r = true) (hpa : pa.r = true) :
    ⊢ textCode -∗ ∀ q y (v : Nat) l z W0, ⌜FRegs x y i k ∧ y 0 = 0 ∧ y 13 = ((fs ++ [0]).getD q 0).setWidth 64 ∧
      y 15 = x 11 + BitVec.ofNat 64 q ∧ y 12 = BitVec.ofNat 64 v ∧ fs.drop q = (pw t).2.2 ∧ (pw t).1 = false ∧
      q ≤ fs.length ∧ 0 ∉ fs ∧ k + (parseDir t).valSlot ≤ args.length⌝ -∗
      fSpec (x 2 - 128) l z W0 0xffffffff#32 -∗
      parK (x := x) (dqf := dqf) (pf := pf) (dqa := dqa) (pa := pa) (args := args) (Φ := Φ) fs t i k g
        (BitVec.ofNat 64 v) ((parseDir t).precVA (args.drop k)) -∗
      bytesQ (x 11) dqf pf (fs ++ [0]) -∗ argsAt (x 12) dqa pa args -∗
      WP (AExpr.run ⟨&__fmt+0x16c#64, y, g⟩) {{ Φ }} := by
  iintro #Hc %q %y %v %l %z %W0 %⟨hR, hy0, h13, h15, h12, hw, hws, hq, h0, hna⟩ HS K HB HA
  have h2 : y 2 = x 2 - 128 := hR.2.1
  have h18 : y 18 = x 12 + BitVec.ofNat 64 (8 * k) := hR.2.2.2.1
  have hal1 : (x 2 - 128 + 8).toNat % 4 = 0 := by bv_omega
  have hal2 : (x 2 - 128 + 8 + 8).toNat % 8 = 0 := by bv_omega
  icases HS with ⟨H0, ⟨Hl, Hz, Hw⟩, Hp, H20, H32⟩
  sl_step Hc with Hl
  sl_step Hc
  sl_step Hc with Hw
  sl_step Hc
  iapply (p_bf14 (x := x) (fs := fs) (t := t) (i := i) (k := k) (dqf := dqf) (pf := pf) (dqa := dqa)
    (pa := pa) (args := args) (Φ := Φ) hsp hap hpf hpa) $$ Hc %q %_ %l %z [] [H0 Hl Hz Hw Hp H20 H32] K HB HA
  · ipureintro
    refine ⟨hR.upd' (by fregs), ?_, ?_, ?_, ?_, hw, hq, h0, hna⟩ <;>
      simp (disch := decide) only [updX_ne, updX_same]
    · exact hy0
    · exact h13
    · exact h15
    · rw [h18, hws]; simp
  · rw [h12]
    isplitl [H0]; · iexact H0
    isplitl [Hl Hz Hw]
    · isplitl [Hl]; · iexact Hl
      isplitl [Hz]; · iexact Hz
      iexact Hw
    isplitl [Hp]; · iexact Hp
    isplitl [H20]; · iexact H20
    iexact H32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `bff4`: store a `*` width. -/
theorem p_bff4 {fs t : List Byte} {i k : Nat} {g : Nat → BitVec 64}
    (hsp : (x 2).toNat % 16 = 0) (hap : (x 12).toNat % 8 = 0) (hpf : pf.r = true) (hpa : pa.r = true) :
    ⊢ textCode -∗ ∀ q y l z W0, ⌜FRegs x y i k ∧ y 0 = 0 ∧ (fs ++ [0]).getD q 0 = 42 ∧
      y 15 = x 11 + BitVec.ofNat 64 q ∧ y 8 = x 12 + BitVec.ofNat 64 (8 * (k + 1)) ∧
      fs.drop (q + 1) = (pw t).2.2 ∧ (pw t).1 = true ∧
      q < fs.length ∧ 0 ∉ fs ∧ k + (parseDir t).valSlot ≤ args.length⌝ -∗
      fSpec (x 2 - 128) l z W0 0xffffffff#32 -∗
      parK (x := x) (dqf := dqf) (pf := pf) (dqa := dqa) (pa := pa) (args := args) (Φ := Φ) fs t i k g
        (y 14) ((parseDir t).precVA (args.drop k)) -∗
      bytesQ (x 11) dqf pf (fs ++ [0]) -∗ argsAt (x 12) dqa pa args -∗
      WP (AExpr.run ⟨&__fmt+0x25c#64, y, g⟩) {{ Φ }} := by
  iintro #Hc %q %y %l %z %W0 %⟨hR, hy0, hb, h15, h8, hw, hws, hq, h0, hna⟩ HS K HB HA
  have h2 : y 2 = x 2 - 128 := hR.2.1
  have hal2 : (x 2 - 128 + 8 + 8).toNat % 8 = 0 := by bv_omega
  have hadr : y 15 + 1#64 = x 11 + BitVec.ofNat 64 (q + 1) := by rw [h15]; bv_omega
  ihave ⟨Hb, Hw⟩ := bytesQ_read (fs ++ [0]) (q + 1) (x 11) (by simp; omega) $$ HB
  sl_step Hc with Hb
  ihave HB := Hw $$ Hb
  icases HS with ⟨H0, ⟨Hl, Hz, Hw⟩, Hp, H20, H32⟩
  sl_step Hc with Hw
  sl_step Hc
  sl_step Hc
  iapply (p_bf14 (x := x) (fs := fs) (t := t) (i := i) (k := k) (dqf := dqf) (pf := pf) (dqa := dqa)
    (pa := pa) (args := args) (Φ := Φ) hsp hap hpf hpa) $$ Hc %(q + 1) %_ %l %z [] [H0 Hl Hz Hw Hp H20 H32] K HB HA
  · ipureintro
    refine ⟨hR.upd' (by fregs), ?_, ?_, ?_, ?_, hw, by omega, h0, hna⟩ <;>
      simp (disch := decide) only [updX_ne, updX_same]
    all_goals first | exact hy0 | rfl | (rw [h15]; bv_omega) | (rw [h8, hws]; rfl)
  · isplitl [H0]; · iexact H0
    isplitl [Hl Hz Hw]
    · isplitl [Hl]; · iexact Hl
      isplitl [Hz]; · iexact Hz
      iexact Hw
    isplitl [Hp]; · iexact Hp
    isplitl [H20]; · iexact H20
    iexact H32

end parse4


omit G in
theorem pd_wlit (t : List Byte) : (parseDir t).wlit = (pw t).2.1 := by
  simp only [parseDir]; split <;> rfl

section parse5
variable {x : Nat → BitVec 64} {dqf : DFrac} {pf : Perm} {dqa : DFrac} {pa : Perm}
  {args : List (BitVec 64)} {Φ : Byte → IP}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `bebc`: the width. -/
theorem p_bebc {fs t : List Byte} {i k : Nat} {g : Nat → BitVec 64}
    (hsp : (x 2).toNat % 16 = 0) (hap : (x 12).toNat % 8 = 0) (hpf : pf.r = true) (hpa : pa.r = true) :
    ⊢ textCode -∗ ∀ q y l z W0, ⌜FRegs x y i k ∧ y 0 = 0 ∧ y 13 = ((fs ++ [0]).getD q 0).setWidth 64 ∧
      y 15 = x 11 + BitVec.ofNat 64 q ∧ (pflags t false false).2.2 = fs.drop q ∧
      q ≤ fs.length ∧ 0 ∉ fs ∧ k + (parseDir t).valSlot ≤ args.length⌝ -∗
      fSpec (x 2 - 128) l z W0 0xffffffff#32 -∗
      parK (x := x) (dqf := dqf) (pf := pf) (dqa := dqa) (pa := pa) (args := args) (Φ := Φ) fs t i k g
        ((parseDir t).widthA (args.drop k)) ((parseDir t).precVA (args.drop k)) -∗
      bytesQ (x 11) dqf pf (fs ++ [0]) -∗ argsAt (x 12) dqa pa args -∗
      WP (AExpr.run ⟨&__fmt+0x124#64, y, g⟩) {{ Φ }} := by
  iintro #Hc %q %y %l %z %W0 %⟨hR, hy0, h13, h15, hf, hq, h0, hna⟩ HS K HB HA
  have h2 : y 2 = x 2 - 128 := hR.2.1
  have h18 : y 18 = x 12 + BitVec.ofNat 64 (8 * k) := hR.2.2.2.1
  have h24 : y 24 = 0xcccccc1#64 := hR.2.2.2.2.2.2.2.2.2
  sl_step Hc; sl_step Hc
  sl_cases hst
  · have hb : (fs ++ [0]).getD q 0 = 42 := setWidth_byte_inj' (by rw [← h13, hst]; rfl)
    have hq0 := fz_lt hq (by rw [hb]; decide)
    have hpw := pw_star hf hq0 hb
    have hws : (pw t).1 = true := by rw [hpw]
    have hw : fs.drop (q + 1) = (pw t).2.2 := by rw [hpw]
    have hka : k < args.length := by
      have : (parseDir t).valSlot ≥ 1 := by simp only [Dir.valSlot, pd_wstar, hws, if_true]; split <;> omega
      omega
    have hW : (parseDir t).widthA (args.drop k) =
        let w := (args.getD k 0).extractLsb' 0 32
        BitVec.signExtend 64 (if w.slt 0 then (if w = 0x80000000#32 then 0x7fffffff#32 else -w) else w) := by
      simp only [Dir.widthA, pd_wstar, hws, Dir.argW, if_true]; rw [getD_drop', Nat.add_zero]
    rw [hW]
    ihave ⟨Hv, HAw⟩ := argsAt_get args k (x 12) hka $$ HA
    rw [← h18]
    have hal : (y 18).toNat % 4 = 0 := by rw [h18]; bv_omega
    ihave ⟨Hlo, Hhi⟩ := (ptsN_8_split _).1 $$ Hv
    sl_step Hc with Hlo
    ihave HA := HAw $$ [Hlo Hhi]
    · iapply (ptsN_8_split _).2; isplitl [Hlo]; · iexact Hlo
      iexact Hhi
    iterate 2 sl_step Hc
    have hal1 : (x 2 - 128 + 8).toNat % 4 = 0 := by bv_omega
    have hpre : ∀ (y' : Nat → BitVec 64), (∀ j, j ∉ callerSaved → j ≠ 8 → j ≠ 25 → y' j = y j) →
        y' 15 = y 15 → y' 8 = y 18 + 8#64 →
        FRegs x y' i k ∧ y' 0 = 0 ∧ (fs ++ [0]).getD q 0 = 42 ∧ y' 15 = x 11 + BitVec.ofNat 64 q ∧
        y' 8 = x 12 + BitVec.ofNat 64 (8 * (k + 1)) ∧ fs.drop (q + 1) = (pw t).2.2 ∧ (pw t).1 = true ∧
        q < fs.length ∧ 0 ∉ fs ∧ k + (parseDir t).valSlot ≤ args.length := fun y' hy' h15' h8' =>
      ⟨hR.upd' hy', (hy' 0 (by decide) (by decide) (by decide)).trans hy0, hb, h15'.trans h15,
        by rw [h8', h18, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega,
        hw, hws, hq0, h0, hna⟩
    icases HS with ⟨H0, ⟨Hl, Hz, Hw⟩, Hp, H20, H32⟩
    sl_cases hneg
    · sl_step Hc
      sl_step Hc with Hl
      iterate 2 sl_step Hc
      sl_cases hmin
      · iterate 3 sl_step Hc
        sl_regs y1 hy1
        rw [show (let w := (args.getD k 0).extractLsb' 0 32
            BitVec.signExtend 64 (if w.slt 0 then (if w = 0x80000000#32 then 0x7fffffff#32 else -w) else w)) =
            y1 14 by
          rw [← hy1]; sl_simp; revert hmin; generalize args.getD k 0 = A; intro h; bv_decide]
        iapply (p_bff4 (x := x) (fs := fs) (t := t) (i := i) (k := k) (dqf := dqf) (pf := pf) (dqa := dqa)
          (pa := pa) (args := args) (Φ := Φ) hsp hap hpf hpa) $$ Hc %q %y1 %_ %z %_ [] [H0 Hl Hz Hw Hp H20 H32] K HB HA
        · ipureintro; exact hpre y1 (by rw [← hy1]; fregs) (by rw [← hy1]; sl_simp) (by rw [← hy1]; sl_simp)
        · isplitl [H0]; · iexact H0
          isplitl [Hl Hz Hw]
          · isplitl [Hl]; · iexact Hl
            isplitl [Hz]; · iexact Hz
            iexact Hw
          isplitl [Hp]; · iexact Hp
          isplitl [H20]; · iexact H20
          iexact H32
      · iterate 3 sl_step Hc
        sl_regs y1 hy1
        rw [show (let w := (args.getD k 0).extractLsb' 0 32
            BitVec.signExtend 64 (if w.slt 0 then (if w = 0x80000000#32 then 0x7fffffff#32 else -w) else w)) =
            y1 14 by
          rw [← hy1]; sl_simp; revert hmin hneg; generalize args.getD k 0 = A; intro h1 h2; bv_decide]
        iapply (p_bff4 (x := x) (fs := fs) (t := t) (i := i) (k := k) (dqf := dqf) (pf := pf) (dqa := dqa)
          (pa := pa) (args := args) (Φ := Φ) hsp hap hpf hpa) $$ Hc %q %y1 %_ %z %_ [] [H0 Hl Hz Hw Hp H20 H32] K HB HA
        · ipureintro; exact hpre y1 (by rw [← hy1]; fregs) (by rw [← hy1]; sl_simp) (by rw [← hy1]; sl_simp)
        · isplitl [H0]; · iexact H0
          isplitl [Hl Hz Hw]
          · isplitl [Hl]; · iexact Hl
            isplitl [Hz]; · iexact Hz
            iexact Hw
          isplitl [Hp]; · iexact Hp
          isplitl [H20]; · iexact H20
          iexact H32
    · sl_step Hc with Hl
      sl_regs y1 hy1
      rw [show (let w := (args.getD k 0).extractLsb' 0 32
          BitVec.signExtend 64 (if w.slt 0 then (if w = 0x80000000#32 then 0x7fffffff#32 else -w) else w)) =
          y1 14 by
        rw [← hy1]; sl_simp; revert hneg; generalize args.getD k 0 = A; intro h; bv_decide]
      iapply (p_bff4 (x := x) (fs := fs) (t := t) (i := i) (k := k) (dqf := dqf) (pf := pf) (dqa := dqa)
        (pa := pa) (args := args) (Φ := Φ) hsp hap hpf hpa) $$ Hc %q %y1 %l %z %_ [] [H0 Hl Hz Hw Hp H20 H32] K HB HA
      · ipureintro; exact hpre y1 (by rw [← hy1]; fregs) (by rw [← hy1]; sl_simp) (by rw [← hy1]; sl_simp)
      · isplitl [H0]; · iexact H0
        isplitl [Hl Hz Hw]
        · isplitl [Hl]; · iexact Hl
          isplitl [Hz]; · iexact Hz
          iexact Hw
        isplitl [Hp]; · iexact Hp
        isplitl [H20]; · iexact H20
        iexact H32
  · have hb : (fs ++ [0]).getD q 0 ≠ 42 := fun e => hst (by rw [h13, e]; rfl)
    have hpw := pw_num hf hq hb
    have hW : (parseDir t).widthA (args.drop k) = BitVec.ofNat 64 (pnum (fs.drop q) 0).1 := by
      simp only [Dir.widthA, pd_wstar, pd_wlit, hpw]; rfl
    have hws : (pw t).1 = false := by rw [hpw]
    have hw : ∀ q', (pnum (fs.drop q) 0).2 = fs.drop q' → fs.drop q' = (pw t).2.2 := fun q' h => by
      rw [hpw, ← h]
    rw [hW]
    iterate 6 sl_step Hc
    sl_cases hnd
    · have hd' : ¬ IsDig ((fs ++ [0]).getD q 0) := fun h => (dig_cond _).2 h (by rw [h13] at hnd; exact hnd)
      have hT := pnum_step (fs := fs) (q := q) hq 0
      rw [if_neg hd'] at hT
      rw [hT]
      iapply (p_bf04 (x := x) (fs := fs) (t := t) (i := i) (k := k) (dqf := dqf) (pf := pf) (dqa := dqa)
        (pa := pa) (args := args) (Φ := Φ) hsp hap hpf hpa) $$ Hc %q %_ %0 %l %z %W0 [] HS K HB HA
      ipureintro
      refine ⟨hR.upd' (by fregs), ?_, ?_, ?_, ?_, hw q (by rw [hT]), hws, hq, h0, hna⟩ <;>
        simp (disch := decide) only [updX_ne, updX_same]
      all_goals first | exact hy0 | exact h13 | exact h15 | rfl
    · have hd : IsDig ((fs ++ [0]).getD q 0) := (dig_cond _).1 (by rw [h13] at hnd; exact hnd)
      have hq0 : q < fs.length := fz_lt hq (fun e => by rw [e] at hd; exact absurd hd (by decide))
      sl_regs y1 hy1
      iapply (p_wnum (x := x) (dqf := dqf) (pf := pf) (Φ := Φ) (fs := fs) (g := g) (y0 := y1)
        (pnum (fs.drop q) 0) hpf (fs.length - q) q 0 y1 rfl hq0 hd (fun _ _ => rfl)
        (by rw [← hy1]; sl_simp; try exact hy0) (by rw [← hy1]; sl_simp) (by rw [← hy1]; sl_simp; exact h24)
        (by rw [← hy1]; sl_simp; exact h15) (by rw [← hy1]; sl_simp; rw [h13]; exact dig_sub _ hd)
        (by rw [← hy1]; sl_simp; rfl) (by omega) rfl) $$ Hc HB [HS K HA]
      iintro %q' %v %y' %⟨hq', hcl, h13', h15', h12', hv', hT⟩ HB
      rw [hT]
      iapply (p_bf04 (x := x) (fs := fs) (t := t) (i := i) (k := k) (dqf := dqf) (pf := pf) (dqa := dqa)
        (pa := pa) (args := args) (Φ := Φ) hsp hap hpf hpa) $$ Hc %q' %y' %v %l %z %W0 [] HS K HB HA
      ipureintro
      refine ⟨hR.upd' (fun j hj _ _ => ?_), ?_, h13', h15', h12', hw q' (by rw [hT]), hws, hq', h0, hna⟩
      · simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
        rw [hcl j (by simp only [List.mem_cons, List.not_mem_nil, _root_.or_false]; omega), ← hy1]
        simp (disch := omega) only [updX_ne]
      · rw [hcl 0 (by decide), ← hy1]; sl_simp; try exact hy0

end parse5


omit G in
theorem pflags_rest : ∀ (s : List Byte) (l z : Bool), (pflags s l z).2.2 = (pflags s false false).2.2
  | [], _, _ => rfl
  | c :: t, l, z => by
    simp only [pflags]
    split
    · rw [pflags_rest t true z, pflags_rest t true false]
    · split
      · rw [pflags_rest t l true, pflags_rest t false true]
      · rfl

omit G in
theorem pflags_step {fs : List Byte} {q : Nat} (hq : q ≤ fs.length) :
    (pflags (fs.drop q) false false).2.2 = if (fs ++ [0]).getD q 0 = 45 ∨ (fs ++ [0]).getD q 0 = 48 then
      (pflags (fs.drop (q + 1)) false false).2.2 else fs.drop q := by
  rcases Nat.lt_or_eq_of_le hq with h | h
  · rw [drop_cons0 h]
    by_cases h45 : (fs ++ [0]).getD q 0 = 45
    · simp only [pflags, h45, if_true, true_or]; rw [pflags_rest]
    · by_cases h48 : (fs ++ [0]).getD q 0 = 48
      · simp only [pflags, h48, if_true, or_true]; rw [if_neg (by decide), pflags_rest]
      · simp only [pflags]; rw [if_neg h45, if_neg h48, if_neg (fun h => h.elim h45 h48)]
  · subst h; rw [cstr_getD_len]; simp [pflags]

section parse6
variable {x : Nat → BitVec 64} {dqf : DFrac} {pf : Perm} {Φ : Byte → IP}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- The flag loop `be98`–`bea8`. -/
theorem p_flags {fs : List Byte} {i k : Nat} {g : Nat → BitVec 64} (R : List Byte) (hpf : pf.r = true)
    (h0 : 0 ∉ fs) :
    ∀ d q (y : Nat → BitVec 64), fs.length - q = d → q ≤ fs.length → FRegs x y i k → y 0 = 0 →
      y 14 = 45#64 → y 15 = x 11 + BitVec.ofNat 64 q → (pflags (fs.drop q) false false).2.2 = R →
      ⊢ textCode -∗ bytesQ (x 11) dqf pf (fs ++ [0]) -∗
        (∀ q y, ⌜FRegs x y i k ∧ y 0 = 0 ∧ y 13 = ((fs ++ [0]).getD q 0).setWidth 64 ∧
          y 15 = x 11 + BitVec.ofNat 64 q ∧ R = fs.drop q ∧ q ≤ fs.length⌝ -∗
          bytesQ (x 11) dqf pf (fs ++ [0]) -∗ WP (AExpr.run ⟨&__fmt+0x114#64, y, g⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&__fmt+0x100#64, y, g⟩) {{ Φ }}
  | d, q, y, hd, hq, hR, hy0, h14, h15, hT => by
    iintro #Hc HB K
    have h22 : y 22 = 48#64 := hR.2.2.2.2.2.2.2.1
    have hadr : y 15 + 0#64 = x 11 + BitVec.ofNat 64 q := by rw [h15]; bv_omega
    ihave ⟨Hb, Hw⟩ := bytesQ_read (fs ++ [0]) q (x 11) (by simp; omega) $$ HB
    sl_step Hc with Hb
    ihave HB := Hw $$ Hb
    rw [pflags_step hq] at hT
    sl_step Hc
    sl_cases h45
    · have h45' : (fs ++ [0]).getD q 0 ≠ 45 := fun e => h45 (by rw [e, h14]; rfl)
      sl_step Hc
      sl_cases h48
      · have h48' : (fs ++ [0]).getD q 0 ≠ 48 := fun e => h48 (by rw [e, h22]; rfl)
        rw [if_neg (fun h => h.elim h45' h48')] at hT
        iapply K $$ %q %_ [] HB
        ipureintro
        refine ⟨hR.upd' (by fregs), ?_, ?_, ?_, hT.symm, hq⟩ <;> simp (disch := decide) only [updX_ne, updX_same]
        all_goals first | exact hy0 | rfl | exact h15
      · have h48' : (fs ++ [0]).getD q 0 = 48 := setWidth_byte_inj' (by rw [Classical.not_not.1 h48, h22]; rfl)
        rw [if_pos (Or.inr h48')] at hT
        have hq0 := fz_lt hq (by rw [h48']; decide)
        iterate 2 sl_step Hc
        iapply (p_flags R hpf h0 (fs.length - (q + 1)) (q + 1) _ rfl (by omega) (hR.upd' (by fregs))
          (by sl_simp; try exact hy0) (by sl_simp; exact h14) (by sl_simp; rw [h15]; bv_omega) hT) $$ Hc HB K
    · have h45' : (fs ++ [0]).getD q 0 = 45 := setWidth_byte_inj' (by rw [Classical.not_not.1 h45, h14]; rfl)
      rw [if_pos (Or.inl h45')] at hT
      have hq0 := fz_lt hq (by rw [h45']; decide)
      iterate 3 sl_step Hc
      iapply (p_flags R hpf h0 (fs.length - (q + 1)) (q + 1) _ rfl (by omega) (hR.upd' (by fregs))
        (by sl_simp; try exact hy0) (by sl_simp; exact h14) (by sl_simp; rw [h15]; bv_omega) hT) $$ Hc HB K
  termination_by d _ => d

end parse6


theorem slots5_open (sp : Addr) :
    slots sp 5 ⊢ word8 sp ∗ word8 (sp + 8) ∗ word8 (sp + 8 + 8) ∗ word8 (sp + 8 + 16) ∗ word8 (sp + 32) := by
  simp only [slots]
  iintro ⟨H0, H1, H2, H3, H4, -⟩
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexact H1
  isplitl [H2]; · iexact H2
  isplitl [H3]; · rw [show sp + 8 + 16 = sp + 8 + 8 + 8 by bv_omega]; iexact H3
  rw [show sp + 32 = sp + 8 + 8 + 8 + 8 by bv_omega]; iexact H4

theorem fSpec_init (sp : Addr) (a b : BitVec 64) (p : BitVec 32) :
    word8 sp ∗ ptsN (sp + 8) (.own 1) rwPerm 8 a ∗ ptsN (sp + 8 + 8) (.own 1) rwPerm 8 b ∗
      ptsN (sp + 8 + 16) (.own 1) rwPerm 4 p ∗ word4 (sp + 8 + 16 + 4) ∗ word8 (sp + 32) ⊢
    fSpec sp (a.extractLsb' 0 32) (a.extractLsb' 32 32) b p := by
  iintro ⟨H0, H8, H16, Hp, Hq, H32⟩
  ihave ⟨Hl, Hz⟩ := (ptsN_8_split a).1 $$ H8
  isplitl [H0]; · iexact H0
  isplitl [Hl Hz H16]
  · isplitl [Hl]; · iexact Hl
    isplitl [Hz]; · iexact Hz
    iexact H16
  isplitl [Hp]; · iexact Hp
  isplitl [Hq]; · rw [show sp + 8 + 20 = sp + 8 + 16 + 4 by bv_omega]; iexact Hq
  iexact H32

section parse7
variable {x : Nat → BitVec 64} {dqf : DFrac} {pf : Perm} {dqa : DFrac} {pa : Perm}
  {args : List (BitVec 64)} {Φ : Byte → IP}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `beb4`: store the `left` flag. -/
theorem p_beb4 {fs t : List Byte} {i k : Nat} {g : Nat → BitVec 64}
    (hsp : (x 2).toNat % 16 = 0) (hap : (x 12).toNat % 8 = 0) (hpf : pf.r = true) (hpa : pa.r = true) :
    ⊢ textCode -∗ ∀ q y l z W0, ⌜FRegs x y i k ∧ y 0 = 0 ∧ y 13 = ((fs ++ [0]).getD q 0).setWidth 64 ∧
      y 15 = x 11 + BitVec.ofNat 64 q ∧ (pflags t false false).2.2 = fs.drop q ∧
      q ≤ fs.length ∧ 0 ∉ fs ∧ k + (parseDir t).valSlot ≤ args.length⌝ -∗
      fSpec (x 2 - 128) l z W0 0xffffffff#32 -∗
      parK (x := x) (dqf := dqf) (pf := pf) (dqa := dqa) (pa := pa) (args := args) (Φ := Φ) fs t i k g
        ((parseDir t).widthA (args.drop k)) ((parseDir t).precVA (args.drop k)) -∗
      bytesQ (x 11) dqf pf (fs ++ [0]) -∗ argsAt (x 12) dqa pa args -∗
      WP (AExpr.run ⟨&__fmt+0x11c#64, y, g⟩) {{ Φ }} := by
  iintro #Hc %q %y %l %z %W0 %hP HS K HB HA
  have h2 : y 2 = x 2 - 128 := hP.1.2.1
  sl_step Hc
  sl_cases ha
  · iapply (p_bebc (x:=x) (fs:=fs) (t:=t) (i:=i) (k:=k) (dqf:=dqf) (pf:=pf) (dqa:=dqa) (pa:=pa) (args:=args) (Φ:=Φ)
      hsp hap hpf hpa) $$ Hc %q %y %l %z %W0 %hP HS K HB HA
  · icases HS with ⟨H0, ⟨Hl, Hz, Hw⟩, Hp, H20, H32⟩
    have : (x 2 - 128 + 8).toNat % 4 = 0 := by bv_omega
    sl_step Hc with Hl
    iapply (p_bebc (x:=x) (fs:=fs) (t:=t) (i:=i) (k:=k) (dqf:=dqf) (pf:=pf) (dqa:=dqa) (pa:=pa) (args:=args) (Φ:=Φ)
      hsp hap hpf hpa) $$ Hc %q %y %_ %z %W0 %hP [H0 Hl Hz Hw Hp H20 H32] K HB HA
    isplitl [H0]; · iexact H0
    isplitl [Hl Hz Hw]
    · isplitl [Hl]; · iexact Hl
      isplitl [Hz]; · iexact Hz
      iexact Hw
    isplitl [Hp]; · iexact Hp
    isplitl [H20]; · iexact H20
    iexact H32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `beac`: store the `zero` flag. -/
theorem p_beac {fs t : List Byte} {i k : Nat} {g : Nat → BitVec 64}
    (hsp : (x 2).toNat % 16 = 0) (hap : (x 12).toNat % 8 = 0) (hpf : pf.r = true) (hpa : pa.r = true) :
    ⊢ textCode -∗ ∀ q y l z W0, ⌜FRegs x y i k ∧ y 0 = 0 ∧ y 13 = ((fs ++ [0]).getD q 0).setWidth 64 ∧
      y 15 = x 11 + BitVec.ofNat 64 q ∧ (pflags t false false).2.2 = fs.drop q ∧
      q ≤ fs.length ∧ 0 ∉ fs ∧ k + (parseDir t).valSlot ≤ args.length⌝ -∗
      fSpec (x 2 - 128) l z W0 0xffffffff#32 -∗
      parK (x := x) (dqf := dqf) (pf := pf) (dqa := dqa) (pa := pa) (args := args) (Φ := Φ) fs t i k g
        ((parseDir t).widthA (args.drop k)) ((parseDir t).precVA (args.drop k)) -∗
      bytesQ (x 11) dqf pf (fs ++ [0]) -∗ argsAt (x 12) dqa pa args -∗
      WP (AExpr.run ⟨&__fmt+0x114#64, y, g⟩) {{ Φ }} := by
  iintro #Hc %q %y %l %z %W0 %hP HS K HB HA
  have h2 : y 2 = x 2 - 128 := hP.1.2.1
  sl_step Hc
  sl_cases ha
  · iapply (p_beb4 (x:=x) (fs:=fs) (t:=t) (i:=i) (k:=k) (dqf:=dqf) (pf:=pf) (dqa:=dqa) (pa:=pa) (args:=args) (Φ:=Φ)
      hsp hap hpf hpa) $$ Hc %q %y %l %z %W0 %hP HS K HB HA
  · icases HS with ⟨H0, ⟨Hl, Hz, Hw⟩, Hp, H20, H32⟩
    have : (x 2 - 128 + 8 + 4).toNat % 4 = 0 := by bv_omega
    sl_step Hc with Hz
    iapply (p_beb4 (x:=x) (fs:=fs) (t:=t) (i:=i) (k:=k) (dqf:=dqf) (pf:=pf) (dqa:=dqa) (pa:=pa) (args:=args) (Φ:=Φ)
      hsp hap hpf hpa) $$ Hc %q %y %l %_ %W0 %hP [H0 Hl Hz Hw Hp H20 H32] K HB HA
    isplitl [H0]; · iexact H0
    isplitl [Hl Hz Hw]
    · isplitl [Hl]; · iexact Hl
      isplitl [Hz]; · iexact Hz
      iexact Hw
    isplitl [Hp]; · iexact Hp
    isplitl [H20]; · iexact H20
    iexact H32

end parse7


section parse8
variable {x : Nat → BitVec 64} {dqf : DFrac} {pf : Perm} {dqa : DFrac} {pa : Perm}
  {args : List (BitVec 64)} {Φ : Byte → IP}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `be68`: parse a directive. -/
theorem p_be68 {fs t : List Byte} {i k : Nat} {g : Nat → BitVec 64}
    (hsp : (x 2).toNat % 16 = 0) (hap : (x 12).toNat % 8 = 0) (hpf : pf.r = true) (hpa : pa.r = true) :
    ⊢ textCode -∗ ∀ y, ⌜FRegs x y i k ∧ y 0 = 0 ∧ i < fs.length ∧ t = fs.drop (i + 1) ∧ 0 ∉ fs ∧
      k + (parseDir t).valSlot ≤ args.length⌝ -∗
      slots (x 2 - 128) 5 -∗
      parK (x := x) (dqf := dqf) (pf := pf) (dqa := dqa) (pa := pa) (args := args) (Φ := Φ) fs t i k g
        ((parseDir t).widthA (args.drop k)) ((parseDir t).precVA (args.drop k)) -∗
      bytesQ (x 11) dqf pf (fs ++ [0]) -∗ argsAt (x 12) dqa pa args -∗
      WP (AExpr.run ⟨&__fmt+0xd0#64, y, g⟩) {{ Φ }} := by
  iintro #Hc %y %⟨hR, hy0, hi, ht, h0, hna⟩ HS K HB HA
  have h2 : y 2 = x 2 - 128 := hR.2.1
  have h20 : y 20 = 0xffffffffffffffff#64 := hR.2.2.2.2.2.1
  have h23 : y 23 = x 11 + BitVec.ofNat 64 i := hR.2.2.2.2.2.2.2.2.1
  have hadr : y 23 + 1#64 = x 11 + BitVec.ofNat 64 (i + 1) := by rw [h23]; bv_omega
  ihave ⟨Hb, Hw⟩ := bytesQ_read (fs ++ [0]) (i + 1) (x 11) (by simp; omega) $$ HB
  sl_step Hc with Hb
  ihave HB := Hw $$ Hb
  ihave ⟨H0, ⟨%a, H8⟩, ⟨%b, H16⟩, ⟨%c, H24⟩, H32⟩ := slots5_open _ $$ HS
  have : (x 2 - 128 + 8).toNat % 8 = 0 := by bv_omega
  have : (x 2 - 128 + 8 + 8).toNat % 8 = 0 := by bv_omega
  have : (x 2 - 128 + 8 + 16).toNat % 4 = 0 := by bv_omega
  sl_step Hc with H8
  sl_step Hc with H16
  ihave ⟨Hlo, Hhi⟩ := (ptsN_8_split _).1 $$ H24
  sl_step Hc with Hlo
  ihave HS := fSpec_init _ _ _ _ $$ [H0 H8 H16 Hlo Hhi H32]
  · isplitl [H0]; · iexact H0
    isplitl [H8]; · iexact H8
    isplitl [H16]; · iexact H16
    isplitl [Hlo]; · iexact Hlo
    isplitl [Hhi]; · iexists _; iexact Hhi
    iexact H32
  rw [h20, show BitVec.extractLsb' 0 32 0xffffffffffffffff#64 = 0xffffffff#32 by decide]
  iterate 4 sl_step Hc
  sl_regs y1 hy1
  have hR1 : FRegs x y1 i k := hR.upd' (by rw [← hy1]; fregs)
  have h1_0 : y1 0 = 0 := by rw [← hy1]; sl_simp; try exact hy0
  have h1_13 : y1 13 = ((fs ++ [0]).getD (i + 1) 0).setWidth 64 := by rw [← hy1]; sl_simp
  have h1_14 : y1 14 = 45#64 := by rw [← hy1]; sl_simp
  have h1_15 : y1 15 = x 11 + BitVec.ofNat 64 (i + 1) := by rw [← hy1]; sl_simp; exact hadr
  have h1_22 : y1 22 = 48#64 := hR1.2.2.2.2.2.2.2.1
  have hq1 : i + 1 ≤ fs.length := by omega
  have hst := pflags_step hq1
  rw [← ht] at hst
  sl_step Hc
  sl_cases h45
  · have h45' : (fs ++ [0]).getD (i + 1) 0 = 45 :=
      setWidth_byte_inj' (by rw [← h1_13, h45, h1_14]; rfl)
    rw [if_pos (Or.inl h45')] at hst
    have hq0 := fz_lt hq1 (by rw [h45']; decide)
    iterate 3 sl_step Hc
    iapply (p_flags (x:=x) (dqf:=dqf) (pf:=pf) (Φ:=Φ) (fs:=fs) (i:=i) (k:=k) (g:=g) _ hpf h0
      (fs.length - (i + 1 + 1)) (i + 1 + 1) _ rfl (by omega) (hR1.upd' (by fregs))
      (by sl_simp; try exact h1_0) (by sl_simp; exact h1_14) (by sl_simp; rw [h1_15]; bv_omega) hst.symm) $$ Hc HB
    iintro %q %y2 %⟨hR2, h2_0, h2_13, h2_15, hf2, hq2⟩ HB
    iapply (p_beac (x:=x) (fs:=fs) (t:=t) (i:=i) (k:=k) (dqf:=dqf) (pf:=pf) (dqa:=dqa) (pa:=pa) (args:=args) (Φ:=Φ)
      hsp hap hpf hpa) $$ Hc %q %y2 %_ %_ %_ %⟨hR2, h2_0, h2_13, h2_15, hf2, hq2, h0, hna⟩ HS K HB HA
  · have h45' : (fs ++ [0]).getD (i + 1) 0 ≠ 45 := fun e => h45 (by rw [h1_13, e, h1_14]; rfl)
    sl_step Hc
    sl_cases h48
    · have h48' : (fs ++ [0]).getD (i + 1) 0 ≠ 48 := fun e => h48 (by rw [h1_13, e, h1_22]; rfl)
      rw [if_neg (fun h => h.elim h45' h48')] at hst
      iapply (p_beac (x:=x) (fs:=fs) (t:=t) (i:=i) (k:=k) (dqf:=dqf) (pf:=pf) (dqa:=dqa) (pa:=pa) (args:=args) (Φ:=Φ)
        hsp hap hpf hpa) $$ Hc %(i + 1) %y1 %_ %_ %_ %⟨hR1, h1_0, h1_13, h1_15, hst.trans ht, hq1, h0, hna⟩ HS K HB HA
    · have h48' : (fs ++ [0]).getD (i + 1) 0 = 48 :=
        setWidth_byte_inj' (by rw [← h1_13, Classical.not_not.1 h48, h1_22]; rfl)
      rw [if_pos (Or.inr h48')] at hst
      have hq0 := fz_lt hq1 (by rw [h48']; decide)
      iterate 2 sl_step Hc
      iapply (p_flags (x:=x) (dqf:=dqf) (pf:=pf) (Φ:=Φ) (fs:=fs) (i:=i) (k:=k) (g:=g) _ hpf h0
        (fs.length - (i + 1 + 1)) (i + 1 + 1) _ rfl (by omega) (hR1.upd' (by fregs))
        (by sl_simp; try exact h1_0) (by sl_simp; exact h1_14) (by sl_simp; rw [h1_15]; bv_omega) hst.symm) $$ Hc HB
      iintro %q %y2 %⟨hR2, h2_0, h2_13, h2_15, hf2, hq2⟩ HB
      iapply (p_beac (x:=x) (fs:=fs) (t:=t) (i:=i) (k:=k) (dqf:=dqf) (pf:=pf) (dqa:=dqa) (pa:=pa) (args:=args) (Φ:=Φ)
        hsp hap hpf hpa) $$ Hc %q %y2 %_ %_ %_ %⟨hR2, h2_0, h2_13, h2_15, hf2, hq2, h0, hna⟩ HS K HB HA

end parse8


omit G in
theorem FmtS.dir_inv {t : List Byte} {a : List (BitVec 64)} {s : List StrR} {mr : Nat}
    (h : FmtS (37 :: t) a s mr) : ∃ s1 ss' b m', s = s1 ++ ss' ∧ DirS t a s1 b ∧
      FmtS (parseDir t).rest (a.drop (parseDir t).nargs) ss' m' ∧ mr = b + m' := by
  cases h with
  | lit _ _ _ _ _ h => exact absurd rfl h
  | dir _ _ s1 ss' b m' hD hF => exact ⟨s1, ss', b, m', rfl, hD, hF, rfl⟩

theorem f_slots_open (x : Nat → BitVec 64) :
    slots (x 2 - 1200) 150 ⊢ slots (x 2 - 1200) 134 ∗ slots (x 2 - 128) 5 ∗ slots (x 2 - 88) 11 := by
  iintro H
  ihave ⟨HL, H⟩ := (slots_split (a := x 2 - 1200) (b := x 2 - 128) 134 16 (by bv_omega)).1 $$ H
  ihave ⟨H5, H11⟩ := (slots_split (a := x 2 - 128) (b := x 2 - 88) 5 11 (by bv_omega)).1 $$ H
  isplitl [HL]; · iexact HL
  isplitl [H5]; · iexact H5
  iexact H11

theorem fFrame_open (x : Nat → BitVec 64) :
    slots (x 2 - 88) 11 ⊢ word8 (x 2 - 128 + 40) ∗ word8 (x 2 - 128 + 48) ∗ word8 (x 2 - 128 + 56) ∗ word8 (x 2 - 128 + 64) ∗ word8 (x 2 - 128 + 72) ∗ word8 (x 2 - 128 + 80) ∗ word8 (x 2 - 128 + 88) ∗ word8 (x 2 - 128 + 96) ∗ word8 (x 2 - 128 + 104) ∗ word8 (x 2 - 128 + 112) ∗ word8 (x 2 - 128 + 120) := by
  simp only [slots]
  iintro ⟨H40, H48, H56, H64, H72, H80, H88, H96, H104, H112, H120, -⟩
  isplitl [H40]; · rw [show x 2 - 128 + 40 = x 2 - 88 by bv_omega]; iexact H40
  isplitl [H48]; · rw [show x 2 - 128 + 48 = x 2 - 88 + 8 by bv_omega]; iexact H48
  isplitl [H56]; · rw [show x 2 - 128 + 56 = x 2 - 88 + 8 + 8 by bv_omega]; iexact H56
  isplitl [H64]; · rw [show x 2 - 128 + 64 = x 2 - 88 + 8 + 8 + 8 by bv_omega]; iexact H64
  isplitl [H72]; · rw [show x 2 - 128 + 72 = x 2 - 88 + 8 + 8 + 8 + 8 by bv_omega]; iexact H72
  isplitl [H80]; · rw [show x 2 - 128 + 80 = x 2 - 88 + 8 + 8 + 8 + 8 + 8 by bv_omega]; iexact H80
  isplitl [H88]; · rw [show x 2 - 128 + 88 = x 2 - 88 + 8 + 8 + 8 + 8 + 8 + 8 by bv_omega]; iexact H88
  isplitl [H96]; · rw [show x 2 - 128 + 96 = x 2 - 88 + 8 + 8 + 8 + 8 + 8 + 8 + 8 by bv_omega]; iexact H96
  isplitl [H104]; · rw [show x 2 - 128 + 104 = x 2 - 88 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 by bv_omega]; iexact H104
  isplitl [H112]; · rw [show x 2 - 128 + 112 = x 2 - 88 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 by bv_omega]; iexact H112
  rw [show x 2 - 128 + 120 = x 2 - 88 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 by bv_omega]; iexact H120

section fdir
variable {x f : Nat → BitVec 64} {os : OS} {acc : List Byte} {r m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {dqa : DFrac} {pa : Perm} {args : List (BitVec 64)} {ss : List StrR} {Φ : Byte → IP}

theorem fDisp_mk {i k js : Nat} {out t : List Byte} {y g : Nat → BitVec 64} {os' : OS}
    (h : FDRegs x y fs t i k ∧ FAg f g ∧ SameFds os os' ∧ FDirP fs args ss m i k js out t) :
    (∃ l z, fSpec (x 2 - 128) l z ((parseDir t).widthA (args.drop k)) ((parseDir t).precVA (args.drop k))) ∗
      osIs os' ∗ sinkAt os' (x 10) (acc ++ out) (r - out.length) ∗
      fKeep x f os acc r m dqf pf fs dqa pa args ss Φ ⊢
    fDisp x f os acc r m dqf pf fs dqa pa args ss Φ i k js out t y g os' := by
  iintro H
  isplitl []
  · ipureintro; exact h
  iexact H

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `be68`: a directive. -/
theorem f_dir (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hap : (x 12).toNat % 8 = 0) (hpf : pf.r = true)
    (hpa : pa.r = true) (h0 : 0 ∉ fs) (hmr : m ≤ r) (hr64 : r < 2 ^ 64) (hfs : fs.length < 2 ^ 64)
    (pm : Perm) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ fIH x f os acc r m dqf pf fs dqa pa args ss Φ -∗
      ∀ i k js out y g os', ⌜i < fs.length ∧ (fs ++ [0]).getD i 0 = 37⌝ -∗
        fLoop x f os acc r m dqf pf fs dqa pa args ss Φ i k js out y g os' -∗
        WP (AExpr.run ⟨&__fmt+0xd0#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR IH %i %k %js %out %y %g %os' %⟨hi, hb⟩ ⟨%⟨hR, hg, hs, hi', hk, hj, ⟨mr, hV, hm⟩, heo⟩, HS5, Hos,
    Hk, HF, HL, HB, HA, HSs, Hbn, Hd, K⟩
  have hy0 : y 0 = 0 := (hR.1 0 (by decide)).trans hx0
  have hdi : fs.drop i = 37 :: fs.drop (i + 1) := by rw [drop_cons0 hi, hb]
  rw [hdi] at hV heo
  obtain ⟨s1, ss', b, m', hss, hD, hF, rfl⟩ := hV.dir_inv
  have hna : k + (parseDir (fs.drop (i + 1))).valSlot ≤ args.length := by
    have := hD.1; rw [Dir.nargs_eq, List.length_drop] at this; omega
  iapply (p_be68 (x:=x) (fs:=fs) (t:=fs.drop (i + 1)) (i:=i) (k:=k) (g:=g) (dqf:=dqf) (pf:=pf) (dqa:=dqa)
    (pa:=pa) (args:=args) (Φ:=Φ) hsp hap hpf hpa) $$ Hc %y %⟨hR, hy0, hi, rfl, h0, hna⟩ HS5
    [Hos Hk HF HL HSs Hbn Hd K IH] HB HA
  iintro %q %y1 %hD1 HS HB HA
  iapply (d_bf24 (x:=x) (fs:=fs) (t:=fs.drop (i + 1)) (i:=i) (k:=k) (q:=q) (g:=g) (dqf:=dqf) (pf:=pf) (Φ:=Φ)
    pm hpm hpf) $$ Hc HR %y1 %hD1 [HS HA Hos Hk HF HL HSs Hbn Hd K IH] HB
  iintro %pc %y2 %⟨hR2, hpc, h13, hy20⟩ HB
  have hP : FDirP fs args ss m i k js out (fs.drop (i + 1)) :=
    ⟨hdi, hk, hj, ⟨s1, ss', b, m', hss, hD, hF, by omega⟩, heo⟩
  ihave HD := fDisp_mk (x:=x) (f:=f) (os:=os) (acc:=acc) (r:=r) (m:=m) (dqf:=dqf) (pf:=pf) (fs:=fs) (dqa:=dqa)
    (pa:=pa) (args:=args) (ss:=ss) (Φ:=Φ) ⟨hR2, hg, hs, hP⟩ $$ [HS Hos Hk HF HL HB HA HSs Hbn Hd K]
  · isplitl [HS]; · iexact HS
    isplitl [Hos]; · iexact Hos
    isplitl [Hk]; · iexact Hk
    isplitl [HF]; · iexact HF
    isplitl [HL]; · iexact HL
    isplitl [HB]; · iexact HB
    isplitl [HA]; · iexact HA
    isplitl [HSs]; · iexact HSs
    isplitl [Hbn]; · iexact Hbn
    isplitl [Hd]; · iexact Hd
    iexact K
  rcases hpc with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨hpc, hc⟩
  · have hna : (parseDir (fs.drop (i + 1))).hasArg = false := by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := hc
      simp only [Dir.hasArg, Dir.isInt]; simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    iapply (f_c060 (x:=x) (f:=f) (os:=os) (acc:=acc) (r:=r) (m:=m) (dqf:=dqf) (pf:=pf) (fs:=fs) (dqa:=dqa) (pa:=pa) (args:=args) (ss:=ss) (Φ:=Φ) hx0 hsp hpf hmr hfs) $$ Hc IH %i %k %js %out %_ %y2 %g %os' %⟨hna, hc.2.2.2.2.2.2.2.2.2⟩ HD
  · icases HR with ⟨-, -, -, HM, -⟩
    iapply (f_c23c (x:=x) (f:=f) (os:=os) (acc:=acc) (r:=r) (m:=m) (dqf:=dqf) (pf:=pf) (fs:=fs) (dqa:=dqa) (pa:=pa) (args:=args) (ss:=ss) (Φ:=Φ) hx0 hsp pm hpm hmr) $$ Hc HM IH %i %k %js %out %_ %y2 %g %os' %hc HD
  · iapply (f_c390 (x:=x) (f:=f) (os:=os) (acc:=acc) (r:=r) (m:=m) (dqf:=dqf) (pf:=pf) (fs:=fs) (dqa:=dqa) (pa:=pa) (args:=args) (ss:=ss) (Φ:=Φ) hx0 hsp hap hpa hmr) $$ Hc IH %i %k %js %out %_ %y2 %g %os' %hc HD
  · iapply (f_c324 (x:=x) (f:=f) (os:=os) (acc:=acc) (r:=r) (m:=m) (dqf:=dqf) (pf:=pf) (fs:=fs) (dqa:=dqa) (pa:=pa) (args:=args) (ss:=ss) (Φ:=Φ) hx0 hsp hap hpa hmr hr64 pm hpm) $$ Hc HR IH %i %k %js %out %_ %y2 %g %os' %hc HD
  · iapply (f_c28c (x:=x) (f:=f) (os:=os) (acc:=acc) (r:=r) (m:=m) (dqf:=dqf) (pf:=pf) (fs:=fs) (dqa:=dqa) (pa:=pa) (args:=args) (ss:=ss) (Φ:=Φ) hx0 hsp hap hpa hmr hr64 pm hpm) $$ Hc HR IH %i %k %js %out %_ %y2 %g %os' %⟨hc, h13⟩ HD
  · have hint : (parseDir (fs.drop (i + 1))).isInt := by
      simp only [Dir.isInt]; rcases hc with h | h | h | h | h <;> simp [h]
    simp only [intPcs, List.mem_cons, List.not_mem_nil, _root_.or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · iapply (f_c108 (x:=x) (f:=f) (os:=os) (acc:=acc) (r:=r) (m:=m) (dqf:=dqf) (pf:=pf) (fs:=fs) (dqa:=dqa) (pa:=pa) (args:=args) (ss:=ss) (Φ:=Φ) hx0 hsp hap hpa hmr pm hpm) $$ Hc HR IH %i %k %js %out %_ %y2 %g %os' %hint HD
    · iapply (f_c30c (x:=x) (f:=f) (os:=os) (acc:=acc) (r:=r) (m:=m) (dqf:=dqf) (pf:=pf) (fs:=fs) (dqa:=dqa) (pa:=pa) (args:=args) (ss:=ss) (Φ:=Φ) hx0 hsp hap hpa hmr pm hpm) $$ Hc HR IH %i %k %js %out %_ %y2 %g %os' %hint HD
    · iapply (f_c184 (x:=x) (f:=f) (os:=os) (acc:=acc) (r:=r) (m:=m) (dqf:=dqf) (pf:=pf) (fs:=fs) (dqa:=dqa) (pa:=pa) (args:=args) (ss:=ss) (Φ:=Φ) hx0 hsp hap hpa hmr pm hpm) $$ Hc HR IH %i %k %js %out %_ %y2 %g %os' %hint HD
    · iapply (f_c1d4 (x:=x) (f:=f) (os:=os) (acc:=acc) (r:=r) (m:=m) (dqf:=dqf) (pf:=pf) (fs:=fs) (dqa:=dqa) (pa:=pa) (args:=args) (ss:=ss) (Φ:=Φ) hx0 hsp hap hpa hmr pm hpm) $$ Hc HR IH %i %k %js %out %_ %y2 %g %os' %hint HD
    · iapply (f_c228 (x:=x) (f:=f) (os:=os) (acc:=acc) (r:=r) (m:=m) (dqf:=dqf) (pf:=pf) (fs:=fs) (dqa:=dqa) (pa:=pa) (args:=args) (ss:=ss) (Φ:=Φ) hx0 hsp hap hpa hmr pm hpm) $$ Hc HR IH %i %k %js %out %_ %y2 %g %os' %hint HD
    · iapply (f_c1b0 (x:=x) (f:=f) (os:=os) (acc:=acc) (r:=r) (m:=m) (dqf:=dqf) (pf:=pf) (fs:=fs) (dqa:=dqa) (pa:=pa) (args:=args) (ss:=ss) (Φ:=Φ) hx0 hsp hap hpa hmr pm hpm) $$ Hc HR IH %i %k %js %out %_ %y2 %g %os' %hint HD
    · iapply (f_c144 (x:=x) (f:=f) (os:=os) (acc:=acc) (r:=r) (m:=m) (dqf:=dqf) (pf:=pf) (fs:=fs) (dqa:=dqa) (pa:=pa) (args:=args) (ss:=ss) (Φ:=Φ) hx0 hsp hap hpa hmr pm hpm) $$ Hc HR IH %i %k %js %out %_ %y2 %g %os' %hint HD
    · iapply (f_c3e8 (x:=x) (f:=f) (os:=os) (acc:=acc) (r:=r) (m:=m) (dqf:=dqf) (pf:=pf) (fs:=fs) (dqa:=dqa) (pa:=pa) (args:=args) (ss:=ss) (Φ:=Φ) hx0 hsp hap hpa hmr pm hpm) $$ Hc HR IH %i %k %js %out %_ %y2 %g %os' %hint HD
    · iapply (f_c26c (x:=x) (f:=f) (os:=os) (acc:=acc) (r:=r) (m:=m) (dqf:=dqf) (pf:=pf) (fs:=fs) (dqa:=dqa) (pa:=pa) (args:=args) (ss:=ss) (Φ:=Φ) hx0 hsp hap hpa hmr pm hpm) $$ Hc HR IH %i %k %js %out %_ %y2 %g %os' %hint HD
    · iapply (f_c2c0 (x:=x) (f:=f) (os:=os) (acc:=acc) (r:=r) (m:=m) (dqf:=dqf) (pf:=pf) (fs:=fs) (dqa:=dqa) (pa:=pa) (args:=args) (ss:=ss) (Φ:=Φ) hx0 hsp hap hpa hmr pm hpm) $$ Hc HR IH %i %k %js %out %_ %y2 %g %os' %hint HD
    · iapply (f_c2b0 (x:=x) (f:=f) (os:=os) (acc:=acc) (r:=r) (m:=m) (dqf:=dqf) (pf:=pf) (fs:=fs) (dqa:=dqa) (pa:=pa) (args:=args) (ss:=ss) (Φ:=Φ) hx0 hsp hap hpa hmr pm hpm) $$ Hc HR IH %i %k %js %out %_ %y2 %g %os' %hint HD

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- The loop of `__fmt` at `be2c`. -/
theorem f_loop (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hap : (x 12).toNat % 8 = 0) (hpf : pf.r = true)
    (hpa : pa.r = true) (h0 : 0 ∉ fs) (hmr : m ≤ r) (hr64 : r < 2 ^ 64) (hfs : fs.length < 2 ^ 64)
    (pm : Perm) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ ∀ i k js out y g os',
      fLoop x f os acc r m dqf pf fs dqa pa args ss Φ i k js out y g os' -∗
      WP (AExpr.run ⟨&__fmt+0x94#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR
  iloeb as IH
  iintro %i %k %js %out %y %g %os' HL
  by_cases hil : i < fs.length
  rotate_left
  · icases HL with ⟨%hP, HL⟩
    have hl : i = fs.length := by have := hP.2.2.2.1; omega
    subst hl
    iapply (f_exit (x:=x) (f:=f) (os:=os) (acc:=acc) (r:=r) (m:=m) (dqf:=dqf) (pf:=pf) (fs:=fs) (dqa:=dqa) (pa:=pa) (args:=args) (ss:=ss) (Φ:=Φ) hx0 hsp hpf) $$ Hc %k %js %out %y %g %os' [HL]
    isplitl []; · ipureintro; exact hP
    iexact HL
  icases HL with ⟨%hP, HS5, Hos, Hk, HF, HLs, HB, HKr⟩
  obtain ⟨hR, hg, hs, hi, hk, hj, hV, heo⟩ := hP
  have h23 : y 23 = x 11 + BitVec.ofNat 64 i := hR.2.2.2.2.2.2.2.2.1
  have h21 : y 21 = 37#64 := hR.2.2.2.2.2.2.1
  have hadr : y 23 + 0#64 = x 11 + BitVec.ofNat 64 i := by rw [h23]; bv_omega
  ihave ⟨Hb, Hw⟩ := bytesQ_read (fs ++ [0]) i (x 11) (by simp; omega) $$ HB
  sl_step Hc with Hb
  ihave HB := Hw $$ Hb
  sl_regs y1 hy1
  have hR1 : FRegs x y1 i k := hR.upd' (by rw [← hy1]; fregs)
  have h15 : y1 15 = ((fs ++ [0]).getD i 0).setWidth 64 := by rw [← hy1]; sl_simp
  ihave HL : fLoop (x:=x) (f:=f) (os:=os) (acc:=acc) (r:=r) (m:=m) (dqf:=dqf) (pf:=pf) (fs:=fs) (dqa:=dqa) (pa:=pa) (args:=args) (ss:=ss) (Φ:=Φ) i k js out y1 g os' $$ [HS5 Hos Hk HF HLs HB HKr]
  · isplitl []; · ipureintro; exact ⟨hR1, hg, hs, hi, hk, hj, hV, heo⟩
    isplitl [HS5]; · iexact HS5
    isplitl [Hos]; · iexact Hos
    isplitl [Hk]; · iexact Hk
    isplitl [HF]; · iexact HF
    isplitl [HLs]; · iexact HLs
    isplitl [HB]; · iexact HB
    iexact HKr
  sl_step Hc
  have h1_0 : y1 0 = 0 := (hR1.1 0 (by decide)).trans hx0
  sl_cases hz
  · by_cases h37 : (fs ++ [0]).getD i 0 = 37
    · sl_step Hc
      sl_cases h37'
      · iapply (f_dir (x:=x) (f:=f) (os:=os) (acc:=acc) (r:=r) (m:=m) (dqf:=dqf) (pf:=pf) (fs:=fs) (dqa:=dqa) (pa:=pa) (args:=args) (ss:=ss) (Φ:=Φ) hx0 hsp hap hpf hpa h0 hmr hr64 hfs pm hpm) $$ Hc HR IH %i %k %js %out %y1 %g %os'
          %⟨hil, h37⟩ HL
      · exfalso; exact h37' (by rw [h15, h37, hR1.2.2.2.2.2.2.1]; rfl)
    · iapply (f_lit (x:=x) (f:=f) (os:=os) (acc:=acc) (r:=r) (m:=m) (dqf:=dqf) (pf:=pf) (fs:=fs) (dqa:=dqa) (pa:=pa) (args:=args) (ss:=ss) (Φ:=Φ) hx0 hsp hpf h0 hmr hr64) $$ Hc IH %i %k %js %out %y1 %g %os' %⟨h15, hil, h37⟩ HL
  · exfalso; apply cstr_getD_lt h0 hil
    exact (setWidth_byte_eq_zero _).1 (by rw [← h15, ← h1_0]; exact Classical.not_not.1 hz)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `__fmt(o, fmt, ap)` at `bd98`. -/
theorem fmt_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hap : (x 12).toNat % 8 = 0) (hpf : pf.r = true)
    (hpa : pa.r = true) (h0 : 0 ∉ fs) (hmr : m ≤ r) (hr64 : r < 2 ^ 64) (hfs : fs.length < 2 ^ 64)
    (pm : Perm) (hpm : pm.r = true) (hV : ∃ mr, FmtS fs args ss mr ∧ mr ≤ m) :
    ⊢ textCode -∗ □ fmtRo pm -∗ slots (x 2 - 1200) 150 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗
      bytesQ (x 11) dqf pf (fs ++ [0]) -∗ argsAt (x 12) dqa pa args -∗ strsAt ss -∗ bnAt eBn -∗
      anyBytes eDig 780 -∗ fmtK x f os acc r m dqf pf fs dqa pa args ss Φ -∗
      WP (AExpr.run ⟨&__fmt#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #HR HS Hos Hk HB HA HSs Hbn Hd K
  have hadr : x 11 + 0#64 = x 11 + BitVec.ofNat 64 0 := by bv_omega
  ihave ⟨Hb, Hw⟩ := bytesQ_read (fs ++ [0]) 0 (x 11) (by simp) $$ HB
  sl_step Hc with Hb
  ihave HB := Hw $$ Hb
  sl_step Hc
  sl_cases hz
  · have hl : 0 = fs.length := cstr_getD_zero h0 (Nat.zero_le _) ((setWidth_byte_eq_zero _).1 hz)
    have hfs0 : fs = [] := List.eq_nil_of_length_eq_zero hl.symm
    sl_step Hc
    iapply K $$ %os %_ %f %([] : List Byte) [] HS Hos [Hk] HB HA HSs Hbn Hd
    · ipureintro
      refine ⟨by simp only [callerSaved]; clobbers, fun _ _ => rfl, SameFds.refl _, by simp, fun h => ?_⟩
      rw [hfs0] at h; exact absurd h EObA.not_nil
    · simp only [List.append_nil, List.length_nil, Nat.sub_zero]; iexact Hk
  · ihave ⟨HL, H5, H11⟩ := f_slots_open x $$ HS
    ihave ⟨⟨%w40, H40⟩, ⟨%w48, H48⟩, ⟨%w56, H56⟩, ⟨%w64, H64⟩, ⟨%w72, H72⟩, ⟨%w80, H80⟩, ⟨%w88, H88⟩, ⟨%w96, H96⟩, ⟨%w104, H104⟩, ⟨%w112, H112⟩, ⟨%w120, H120⟩⟩ := fFrame_open x $$ H11
    have : (x 2 - 128 + 40).toNat % 8 = 0 := by bv_omega
    have : (x 2 - 128 + 48).toNat % 8 = 0 := by bv_omega
    have : (x 2 - 128 + 56).toNat % 8 = 0 := by bv_omega
    have : (x 2 - 128 + 64).toNat % 8 = 0 := by bv_omega
    have : (x 2 - 128 + 72).toNat % 8 = 0 := by bv_omega
    have : (x 2 - 128 + 80).toNat % 8 = 0 := by bv_omega
    have : (x 2 - 128 + 88).toNat % 8 = 0 := by bv_omega
    have : (x 2 - 128 + 96).toNat % 8 = 0 := by bv_omega
    have : (x 2 - 128 + 104).toNat % 8 = 0 := by bv_omega
    have : (x 2 - 128 + 112).toNat % 8 = 0 := by bv_omega
    have : (x 2 - 128 + 120).toNat % 8 = 0 := by bv_omega
    sl_step Hc
    sl_step Hc with H48
    sl_step Hc
    sl_step Hc with H104
    sl_step Hc with H96
    sl_step Hc with H88
    sl_step Hc with H80
    sl_step Hc with H72
    sl_step Hc with H64
    sl_step Hc with H56
    sl_step Hc with H120
    sl_step Hc with H112
    sl_step Hc with H40
    iterate 8 sl_step Hc
    sl_regs y1 hy1
    have hR1 : FRegs x y1 0 0 := by
      refine ⟨by rw [← hy1]; simp only [fClob, callerSaved]; clobbers, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (rw [← hy1]; sl_simp; try bv_omega)
    have h15 : y1 15 = ((fs ++ [0]).getD 0 0).setWidth 64 := by rw [← hy1]; sl_simp
    have h1_0 : y1 0 = 0 := (hR1.1 0 (by decide)).trans hx0
    obtain ⟨mr, hFS, hmr'⟩ := hV
    ihave HL : fLoop (x:=x) (f:=f) (os:=os) (acc:=acc) (r:=r) (m:=m) (dqf:=dqf) (pf:=pf) (fs:=fs) (dqa:=dqa) (pa:=pa) (args:=args) (ss:=ss) (Φ:=Φ) 0 0 0 [] y1 f os $$ [H5 Hos Hk HL HB HA HSs Hbn Hd K H40 H48 H56 H64 H72 H80 H88 H96 H104 H112 H120]
    · isplitl []
      · ipureintro
        refine ⟨hR1, fun _ _ => rfl, SameFds.refl _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
          ⟨mr, by simpa using hFS, by simpa using hmr'⟩, ?_⟩
        simp only [List.drop_zero]; exact Or.inr (Classical.em _)
      isplitl [H5]; · iexact H5
      isplitl [Hos]; · iexact Hos
      isplitl [Hk]; · simp only [List.append_nil, List.length_nil, Nat.sub_zero]; iexact Hk
      isplitl [H40 H48 H56 H64 H72 H80 H88 H96 H104 H112 H120]
      isplitl [H40]; · iexact H40
      isplitl [H48]; · iexact H48
      isplitl [H56]; · iexact H56
      isplitl [H64]; · iexact H64
      isplitl [H72]; · iexact H72
      isplitl [H80]; · iexact H80
      isplitl [H88]; · iexact H88
      isplitl [H96]; · iexact H96
      isplitl [H104]; · iexact H104
      isplitl [H112]; · iexact H112
      iexact H120
      isplitl [HL]; · iexact HL
      isplitl [HB]; · iexact HB
      isplitl [HA]; · iexact HA
      isplitl [HSs]; · iexact HSs
      isplitl [Hbn]; · iexact Hbn
      isplitl [Hd]; · iexact Hd
      iexact K
    ihave IH := (f_loop (x:=x) (f:=f) (os:=os) (acc:=acc) (r:=r) (m:=m) (dqf:=dqf) (pf:=pf) (fs:=fs) (dqa:=dqa) (pa:=pa) (args:=args) (ss:=ss) (Φ:=Φ) hx0 hsp hap hpf hpa h0 hmr hr64 hfs pm hpm) $$ Hc HR
    have hil : 0 < fs.length := fz_lt (Nat.zero_le _) (fun e => hz (by rw [e]; rfl))
    by_cases h37 : (fs ++ [0]).getD 0 0 = 37
    · sl_step Hc
      sl_cases h37'
      · iapply (f_dir (x:=x) (f:=f) (os:=os) (acc:=acc) (r:=r) (m:=m) (dqf:=dqf) (pf:=pf) (fs:=fs) (dqa:=dqa) (pa:=pa) (args:=args) (ss:=ss) (Φ:=Φ) hx0 hsp hap hpf hpa h0 hmr hr64 hfs pm hpm) $$ Hc HR IH %0 %0 %0 %([] : List Byte) %y1 %f %os
          %⟨hil, h37⟩ HL
      · exfalso; exact h37' (by rw [h15, h37, hR1.2.2.2.2.2.2.1]; rfl)
    · iapply (f_lit (x:=x) (f:=f) (os:=os) (acc:=acc) (r:=r) (m:=m) (dqf:=dqf) (pf:=pf) (fs:=fs) (dqa:=dqa) (pa:=pa) (args:=args) (ss:=ss) (Φ:=Φ) hx0 hsp hpf h0 hmr hr64) $$ Hc IH %0 %0 %0 %([] : List Byte) %y1 %f %os %⟨h15, hil, h37⟩ HL

end fdir


end JuicySteak.Sep
