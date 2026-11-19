import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompState
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.CompLocals`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
omit LY J in
/-- A declared local: its name (a NUL-terminated string at `p`, kept forever), slot and scope
depth. -/
structure Loc where
  p : Addr
  name : List Byte
  slot : Nat
  dep : BitVec 32
omit LY J in
/-- The address of `fs->locals[i]` in the `FnState` at `s`. -/
abbrev lcE (s : Addr) (i : Nat) : Addr := s + BitVec.ofNat 64 (24 * i + 80)
omit LY J in
/-- A `Local` entry at `a`. -/
def entAt (a : Addr) (l : Loc) : IP :=
  iprop(ptsN a (.own 1) rwPerm 8 l.p ∗ ptsN (a + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 l.name.length) ∗
    ptsN (a + 12#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 l.slot) ∗ ptsN (a + 16#64) (.own 1) rwPerm 4 l.dep ∗
    ∃ w : BitVec 32, ptsN (a + 20#64) (.own 1) rwPerm 4 w)
omit LY J in
/-- The entries `ls` from index `i` on. -/
def locArr (s : Addr) : Nat → List Loc → IP
  | _, [] => emp
  | i, l :: ls => iprop(entAt (lcE s i) l ∗ locArr s (i + 1) ls)
omit LY J in
/-- The well-formedness of the locals: `nslots = nl`. -/
def LocOk (ls : List Loc) (nl : Nat) : Prop :=
  ls.length ≤ 1024 ∧ nl ≤ 65535 ∧ ∀ l ∈ ls, l.slot < nl ∧ l.name.length < 2 ^ 31
omit LY J in
/-- The locals table of the `FnState` at `s`: `locals`, `nnames`, `nslots` (`nl`) and
`scope_depth`. -/
def lcAt (s : Addr) (ls : List Loc) (nl : Nat) : IP :=
  iprop(⌜LocOk ls nl⌝ ∗ locArr s 0 ls ∗ slots (lcE s ls.length) (3 * (1024 - ls.length)) ∗
    ptsN (s + 24656#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ls.length) ∗
    ptsN (s + 24660#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nl) ∗
    (∃ sd : BitVec 32, ptsN (s + 24664#64) (.own 1) rwPerm 4 sd) ∗
    □ ([∗list] l ∈ ls, cstrQ l.p .discard rwPerm l.name))
omit LY J in
omit HG in
theorem locArr_snoc (s : Addr) (l : Loc) : ∀ (ls : List Loc) (i : Nat),
    locArr s i (ls ++ [l]) ⊣⊢ locArr s i ls ∗ entAt (lcE s (i + ls.length)) l
  | [], i => by
    simp only [List.nil_append, locArr, List.length_nil, Nat.add_zero]
    constructor
    · iintro ⟨H, -⟩; iframe H
    · iintro ⟨-, H⟩; iframe H
  | k :: ls, i => by
    simp only [List.cons_append, locArr, List.length_cons]
    have ih := locArr_snoc s l ls (i + 1)
    rw [show i + 1 + ls.length = i + (ls.length + 1) by omega] at ih
    constructor
    · iintro ⟨H1, H2⟩
      ihave ⟨H2, H3⟩ := ih.1 $$ H2
      iframe
    · iintro ⟨⟨H1, H2⟩, H3⟩
      ihave H := ih.2 $$ [H2 H3]
      · iframe
      iframe
omit LY J in
omit G HG in
theorem lcE_succ (s : Addr) (i : Nat) (h : i < 2 ^ 50) : lcE s (i + 1) = lcE s i + BitVec.ofNat 64 (8 * 3) := by
  simp only [lcE, BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
omit LY J in
omit G HG in
theorem cs_lo32 {a : Nat} : BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a) = BitVec.ofNat 32 a := by
  apply BitVec.eq_of_toNat_eq; simp

end SafeJIT.Sep
