import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.FmtE
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.Printf`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
omit LY J in
/-- `fmt`'s flag loop: `-` sets `left`, `0` sets `zero`. -/
def pflags : List Byte → Bool → Bool → Bool × Bool × List Byte
  | [], l, z => (l, z, [])
  | c :: t, l, z => if c = 45 then pflags t true z else if c = 48 then pflags t l true else (l, z, c :: t)
omit LY J in
/-- `parse_num`: decimal digits, saturating once the value reaches `INT_MAX / 10 - 10`. -/
def pnum : List Byte → Nat → Nat × List Byte
  | [], v => (v, [])
  | c :: t, v => if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then
      pnum t (if v < 214748354 then v * 10 + (c.toNat - 48) else v) else (v, c :: t)
omit LY J in
/-- The length modifier: 1 `hh`, 2 `h`, 3 `l`, 4 `ll`, 5 `z`. -/
def plen : List Byte → Nat × List Byte
  | c :: d :: r =>
    if c = 104 then (if d = 104 then (1, r) else (2, d :: r))
    else if c = 108 then (if d = 108 then (4, r) else (3, d :: r))
    else if c = 122 then (5, d :: r) else (0, c :: d :: r)
  | [c] => if c = 104 then (2, []) else if c = 108 then (3, []) else if c = 122 then (5, []) else (0, [c])
  | [] => (0, [])
omit LY J in
/-- The precision: `none` (no `.`), `some none` (`.*`) or `some (some v)`. -/
def pprec : List Byte → Option (Option Nat) × List Byte
  | c :: t => if c = 46 then
      (match t with
       | d :: r => if d = 42 then (some none, r) else (some (some (pnum (d :: r) 0).1), (pnum (d :: r) 0).2)
       | [] => (some (some 0), []))
    else (none, c :: t)
  | [] => (none, [])
omit LY J in
/-- The width: `*` or a number. -/
def pw (t : List Byte) : Bool × Nat × List Byte :=
  match (pflags t false false).2.2 with
  | c :: r => if c = 42 then (true, 0, r) else (false, pnum (c :: r) 0)
  | [] => (false, 0, [])
omit LY J in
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
omit LY J in
def parseDir (t : List Byte) : Dir :=
  let w := pw t
  let p := pprec w.2.2
  let l := plen p.2
  match l.2 with
  | c :: r => ⟨w.1, w.2.1, p.1, l.1, c, r⟩
  | [] => ⟨w.1, w.2.1, p.1, l.1, 0, []⟩
namespace Dir
omit LY J in
/-- Conversions that read an integer argument. -/
def isInt (d : Dir) : Bool := d.conv = 100 || d.conv = 105 || d.conv = 117 || d.conv = 120 || d.conv = 88
end Dir

namespace Dir
omit LY J in
/-- Conversions that read an argument. -/
def hasArg (d : Dir) : Bool := d.isInt || d.conv = 99 || d.conv = 115 || d.conv = 101 || d.conv = 69
end Dir

namespace Dir
omit LY J in
/-- The number of argument slots read: `*` width, `*` precision, the value. -/
def nargs (d : Dir) : Nat :=
  (if d.wstar then 1 else 0) + (if d.prec = some none then 1 else 0) + (if d.hasArg then 1 else 0)
end Dir

namespace Dir
omit LY J in
/-- The slot of the value argument. -/
def valSlot (d : Dir) : Nat := (if d.wstar then 1 else 0) + (if d.prec = some none then 1 else 0)
end Dir

namespace Dir
omit LY J in
/-- The low word of argument `i`. -/
def argW (args : List (BitVec 64)) (i : Nat) : BitVec 32 := (args.getD i 0).extractLsb' 0 32
end Dir

namespace Dir
omit LY J in
/-- The width stored into the spec. -/
def widthA (d : Dir) (args : List (BitVec 64)) : BitVec 64 :=
  if d.wstar then
    let w := argW args 0
    BitVec.signExtend 64 (if w.slt 0 then (if w = 0x80000000#32 then 0x7fffffff#32 else -w) else w)
  else BitVec.ofNat 64 d.wlit
end Dir

namespace Dir
omit LY J in
/-- The precision stored into the spec (`-1` if none). -/
def precVA (d : Dir) (args : List (BitVec 64)) : BitVec 32 :=
  match d.prec with
  | none => 0xffffffff#32
  | some none => let p := argW args (if d.wstar then 1 else 0); if p.slt 0 then 0xffffffff#32 else p
  | some (some v) => BitVec.ofNat 32 v
end Dir

omit LY J in
/-- A string read by a `%s` directive: `bs` (NUL-free) and a NUL at `a`. -/
structure StrR where
  a : Addr
  dq : DFrac
  p : Perm
  bs : List Byte
omit LY J in
/-- The `%s` strings. -/
def strsAt : List StrR → IP
  | [] => iprop(emp)
  | s :: t => iprop(bytesQ s.a s.dq s.p (s.bs ++ [0]) ∗ strsAt t)
omit LY J in
/-- The argument words `args` at `ap`. -/
def argsAt (ap : Addr) (dq : DFrac) (p : Perm) : List (BitVec 64) → IP
  | [] => iprop(emp)
  | v :: t => iprop(ptsN ap dq p 8 v ∗ argsAt (ap + 8) dq p t)
omit LY J in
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
omit LY J in
/-- The format `fs` with arguments `args`, reading the strings `ss`, emits at most `m` bytes. -/
inductive FmtS : List Byte → List (BitVec 64) → List StrR → Nat → Prop
  | nil (args : List (BitVec 64)) : FmtS [] args [] 0
  | lit (c : Byte) (t : List Byte) (args : List (BitVec 64)) (ss : List StrR) (m : Nat) : c ≠ 37 →
      FmtS t args ss m → FmtS (c :: t) args ss (m + 1)
  | dir (t : List Byte) (args : List (BitVec 64)) (s1 ss : List StrR) (b m : Nat) : DirS t args s1 b →
      FmtS (parseDir t).rest (args.drop (parseDir t).nargs) ss m → FmtS (37 :: t) args (s1 ++ ss) (b + m)
omit LY J in
/-- The format `fs` with arguments `args` reaches a lowercase `%e` of a finite double. -/
inductive EObA : List Byte → List (BitVec 64) → Prop
  | lit (c : Byte) (t : List Byte) (args : List (BitVec 64)) : c ≠ 37 → EObA t args → EObA (c :: t) args
  | dir (t : List Byte) (args : List (BitVec 64)) :
      EObA (parseDir t).rest (args.drop (parseDir t).nargs) → EObA (37 :: t) args
  | here (t : List Byte) (args : List (BitVec 64)) : (parseDir t).conv = 101 →
      args.getD (parseDir t).valSlot 0 >>> 52#6 &&& 2047#64 ≠ 2047#64 → EObA (37 :: t) args
omit LY J in
/-- FP registers that agree except `fa0` (`%e` loads its argument there). -/
def FAg (f f' : Nat → BitVec 64) : Prop := ∀ r, r ≠ 10 → f' r = f r
omit LY J in
/-- A jump table: the words `g 0`, …, `g (n - 1)`. -/
def tblB (g : Nat → BitVec 32) : Nat → List Byte
  | 0 => []
  | n + 1 => tblB g n ++ bytesOf 4 (g n)
omit LY J in
omit G in
theorem tblB_len (g : Nat → BitVec 32) : ∀ n, (tblB g n).length = 4 * n
  | 0 => rfl
  | n + 1 => by simp [tblB, tblB_len g n]; omega
omit LY J in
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
omit LY J in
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

end SafeJIT.Sep
