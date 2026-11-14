import SafeJIT.Holds
import SafeJIT.Sep.Intf.FmtE

/-! The interface of `SafeJIT.Sep.Printf`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! # Separation-logic `__fmt`: the format-string interpreter

`__fmt(o, fmt, ap)` walks the format string and dispatches to `out`, `fmt_int`, `field`
and `fmt_e`. Its specification is phrased in terms of an abstract parser (`parseDir`) that
mirrors the C code of `fmt.c` on the bytes of the format string, the argument words `args`
(stored at `ap`), and the list `ss` of the strings that the `%s` directives read, in order.
`FmtS fs args ss m` says the format `fs` emits at most `m` bytes. -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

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
    bytesQ &rodata+0x2528#64 .discard pm (tblB (fun k => tgtH (BitVec.ofNat 8 (k + 69))) 52) ∗
    bytesQ &rodata+0x25f8#64 .discard pm (tblB (fun k => tgtL (BitVec.ofNat 8 (k + 69))) 52) ∗
    bytesQ &"%"#64 .discard pm [37] ∗ bytesQ &"    %4x:  %08x  "+0x10#64 .discard pm [0] ∗
    bytesQ &"(null)"#64 .discard pm [40, 110, 117, 108, 108, 41, 0] ∗
    (∃ du dl : List Byte, ⌜du.length = 16 ∧ dl.length = 16⌝ ∗
      bytesQ &"0123456789ABCDEF"#64 .discard pm du ∗ bytesQ &"0123456789abcdef"#64 .discard pm dl) ∗
    bytesQ &"-"#64 .discard pm [45] ∗ bytesQ &"."#64 .discard pm [46] ∗ eStrs pm)
/-! ## `__fmt`'s frame -/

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
end fmtk

section floop
variable {x f : Nat → BitVec 64} {os : OS} {acc : List Byte} {r m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {dqa : DFrac} {pa : Perm} {args : List (BitVec 64)} {ss : List StrR} {Φ : Byte → IP}

end floop

/-! ## The directive dispatch state -/

/-- The registers at a directive handler: `%t` at format offset `i`, `k` arguments consumed
before it; `s9` points past the directive and `s0` at its value argument. -/
def FDRegs (x y : Nat → BitVec 64) (fs t : List Byte) (i k : Nat) : Prop :=
  Clobbers x y fClob ∧ y 2 = x 2 - 128 ∧ y 9 = x 10 ∧ y 18 = x 12 + BitVec.ofNat 64 (8 * k) ∧
    y 19 = 1#64 ∧ y 20 = 0xffffffffffffffff#64 ∧ y 21 = 37#64 ∧ y 22 = 48#64 ∧
    y 23 = x 11 + BitVec.ofNat 64 i ∧ y 24 = 0xcccccc1#64 ∧
    y 25 = x 11 + BitVec.ofNat 64 (fs.length - (parseDir t).rest.length) ∧
    y 8 = x 12 + BitVec.ofNat 64 (8 * (k + (parseDir t).valSlot))
section fdisp
variable (x f : Nat → BitVec 64) (os : OS) (acc : List Byte) (r m : Nat) (dqf : DFrac) (pf : Perm)
  (fs : List Byte) (dqa : DFrac) (pa : Perm) (args : List (BitVec 64)) (ss : List StrR) (Φ : Byte → IP)

end fdisp

section handlers
variable {x f : Nat → BitVec 64} {os : OS} {acc : List Byte} {r m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {dqa : DFrac} {pa : Perm} {args : List (BitVec 64)} {ss : List StrR} {Φ : Byte → IP}

end handlers

section handlers2
variable {x f : Nat → BitVec 64} {os : OS} {acc : List Byte} {r m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {dqa : DFrac} {pa : Perm} {args : List (BitVec 64)} {ss : List StrR} {Φ : Byte → IP}

end handlers2

section fpost
variable (x f : Nat → BitVec 64) (os : OS) (acc : List Byte) (r m : Nat) (dqf : DFrac) (pf : Perm)
  (fs : List Byte) (dqa : DFrac) (pa : Perm) (args : List (BitVec 64)) (ss : List StrR) (Φ : Byte → IP)

end fpost

section handlers3
variable {x f : Nat → BitVec 64} {os : OS} {acc : List Byte} {r m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {dqa : DFrac} {pa : Perm} {args : List (BitVec 64)} {ss : List StrR} {Φ : Byte → IP}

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

end loaders

section strs
variable {g : Nat → BitVec 64} {a : Addr} {dq : DFrac} {p : Perm} {bs : List Byte} {Φ : Byte → IP}

end strs

section stail
variable {x f : Nat → BitVec 64} {os : OS} {acc : List Byte} {r m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {dqa : DFrac} {pa : Perm} {args : List (BitVec 64)} {ss : List StrR} {Φ : Byte → IP}
  {a : Addr} {dq : DFrac} {p : Perm} {bs : List Byte}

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
section disp
variable {x f : Nat → BitVec 64} {os : OS} {acc : List Byte} {r m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {dqa : DFrac} {pa : Perm} {args : List (BitVec 64)} {ss : List StrR} {Φ : Byte → IP}

end disp

syntax "dregs" : tactic
macro_rules | `(tactic| dregs) => `(tactic| (intro j hj _; simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj; simp (disch := omega) only [updX_ne]))
syntax "dregs0" : tactic
macro_rules | `(tactic| dregs0) => `(tactic| (intro j hj; simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj; simp (disch := omega) only [updX_ne]))
/-- The dispatch state at the length modifier `q`: `FDRegs` up to `s9 = x11 + q`. -/
def DPre (x : Nat → BitVec 64) (fs t : List Byte) (i k q : Nat) (y : Nat → BitVec 64) : Prop :=
  FDRegs x (updX y 25 (x 11 + BitVec.ofNat 64 (fs.length - (parseDir t).rest.length))) fs t i k ∧
  y 25 = x 11 + BitVec.ofNat 64 q ∧ y 0 = 0 ∧ fs.drop q = (pprec (pw t).2.2).2 ∧ q ≤ fs.length ∧ 0 ∉ fs
section disp
variable {x f : Nat → BitVec 64} {os : OS} {acc : List Byte} {r m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {dqa : DFrac} {pa : Perm} {args : List (BitVec 64)} {ss : List StrR} {Φ : Byte → IP}

end disp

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

end parse

section parse2
variable {x : Nat → BitVec 64} {dqf : DFrac} {pf : Perm} {Φ : Byte → IP}

end parse2

section parse3
variable {x : Nat → BitVec 64} {dqf : DFrac} {pf : Perm} {dqa : DFrac} {pa : Perm}
  {args : List (BitVec 64)} {Φ : Byte → IP}

end parse3

section parse4
variable {x : Nat → BitVec 64} {dqf : DFrac} {pf : Perm} {dqa : DFrac} {pa : Perm}
  {args : List (BitVec 64)} {Φ : Byte → IP}

end parse4

section parse5
variable {x : Nat → BitVec 64} {dqf : DFrac} {pf : Perm} {dqa : DFrac} {pa : Perm}
  {args : List (BitVec 64)} {Φ : Byte → IP}

end parse5

section parse6
variable {x : Nat → BitVec 64} {dqf : DFrac} {pf : Perm} {Φ : Byte → IP}

end parse6

section parse7
variable {x : Nat → BitVec 64} {dqf : DFrac} {pf : Perm} {dqa : DFrac} {pa : Perm}
  {args : List (BitVec 64)} {Φ : Byte → IP}

end parse7

section parse8
variable {x : Nat → BitVec 64} {dqf : DFrac} {pf : Perm} {dqa : DFrac} {pa : Perm}
  {args : List (BitVec 64)} {Φ : Byte → IP}

end parse8

section fdir
variable {x f : Nat → BitVec 64} {os : OS} {acc : List Byte} {r m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {dqa : DFrac} {pa : Perm} {args : List (BitVec 64)} {ss : List StrR} {Φ : Byte → IP}

/-- `__fmt(o, fmt, ap)` at `bd98`. -/
spec_theorem fmt_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hap : (x 12).toNat % 8 = 0) (hpf : pf.r = true)
    (hpa : pa.r = true) (h0 : 0 ∉ fs) (hmr : m ≤ r) (hr64 : r < 2 ^ 64) (hfs : fs.length < 2 ^ 64)
    (pm : Perm) (hpm : pm.r = true) (hV : ∃ mr, FmtS fs args ss mr ∧ mr ≤ m) :
    ⊢ textCode -∗ □ fmtRo pm -∗ slots (x 2 - 1200) 150 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗
      bytesQ (x 11) dqf pf (fs ++ [0]) -∗ argsAt (x 12) dqa pa args -∗ strsAt ss -∗ bnAt eBn -∗
      anyBytes eDig 780 -∗ fmtK x f os acc r m dqf pf fs dqa pa args ss Φ -∗
      WP (AExpr.run ⟨&__fmt#64, x, f⟩) {{ Φ }}

end fdir

end SafeJIT.Sep
