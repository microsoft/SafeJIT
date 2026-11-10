/-
Stack frames read off the code.

`frameSaves fn` scans the straight-line code at a function's entry (up to the first
branch, jump or `ecall`) for the `addi sp, sp, -N` that allocates the frame and the
`sd r, o(sp)` that spill the return address and callee-saved registers after it.
`savedAt S x sv` owns those spill slots (offsets from the new `sp = S`) holding the
entry registers `x`.  Specs written with `savedAt S x (frameSaves &fn)` follow the
code: after a recompilation the layout is re-read rather than re-typed, and the
tactics `sl_saved`/`sl_unsave` (in `Sep.Tactic`) build and split it by address.
-/
import JuicySteak.Sep.Slots
import JuicySteak.Sep.Access
import JuicySteak.Prog.Tactic

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The registers a callee must preserve and may spill: `ra`, `s0`–`s11`. -/
def spillable : List Nat := [1, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- Scan `n` words from index `k`: the frame size, once allocated, and the spills. -/
def scanFrame : Nat → Nat → Option Nat → List (Nat × Nat) → Option Nat × List (Nat × Nat)
  | 0, _, sz, sv => (sz, sv.reverse)
  | n + 1, k, sz, sv =>
    match textAt k with
    | .ecall => (sz, sv.reverse)
    | .insn i =>
      if i.isCtrl then (sz, sv.reverse) else
      match i, sz with
      | .addi rd rs1 imm, none =>
        if rd.toNat = 2 ∧ rs1.toNat = 2 ∧ imm.toInt < 0 then
          scanFrame n (k + 1) (some imm.toInt.natAbs) sv
        else scanFrame n (k + 1) sz sv
      | .sd rs1 rs2 a b, some _ =>
        if rs1.toNat = 2 ∧ rs2.toNat ∈ spillable ∧ 0 ≤ (a ++ b).toInt then
          scanFrame n (k + 1) sz ((rs2.toNat, (a ++ b).toInt.toNat) :: sv)
        else scanFrame n (k + 1) sz sv
      | _, _ => scanFrame n (k + 1) sz sv

/-- The prologue of the function at `fn` (scanning at most 64 words). -/
def frameOf (fn : Nat) : Option Nat × List (Nat × Nat) :=
  match pcIndex? fn with
  | some k => scanFrame 64 k none []
  | none => (none, [])

/-- The size of the frame the function at `fn` allocates (0 if none). -/
def frameSize (fn : Nat) : Nat := (frameOf fn).1.getD 0

/-- The spills of the function at `fn`: `(register, offset from the new sp)`. -/
def frameSaves (fn : Nat) : List (Nat × Nat) := (frameOf fn).2

/-- Scan the words `[k, k + n)` for spills `sd r, o(sp)` of the registers in `spillable`,
keeping the first spill of each. -/
def scanSpills : Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, sv => sv.reverse
  | n + 1, k, sv =>
    match textAt k with
    | .insn (.sd rs1 rs2 a b) =>
      if rs1.toNat = 2 ∧ rs2.toNat ∈ spillable ∧ 0 ≤ (a ++ b).toInt ∧ rs2.toNat ∉ sv.map (·.1) then
        scanSpills n (k + 1) ((rs2.toNat, (a ++ b).toInt.toNat) :: sv)
      else scanSpills n (k + 1) sv
    | _ => scanSpills n (k + 1) sv

/-- The first spill of each callee-saved register in the code `[lo, hi)` (addresses), for
shrink-wrapped functions whose spills are spread over several blocks. -/
def spillsIn (lo hi : Nat) : List (Nat × Nat) :=
  match pcIndex? lo with
  | some k => scanSpills ((hi - lo) / 4) k []
  | none => []

variable [G : JuicyGS]

/-- The spill slots `sv` of a frame at `S`, holding the registers `x`. -/
def savedAt (S : Addr) (x : Nat → BitVec 64) : List (Nat × Nat) → IP
  | [] => emp
  | (r, o) :: sv => iprop(ptsN (S + BitVec.ofNat 64 o) (.own 1) rwPerm 8 (x r) ∗ savedAt S x sv)

theorem savedAt_nil {S : Addr} {x : Nat → BitVec 64} : ⊢ savedAt S x [] := .rfl

theorem savedAt_cons {S : Addr} {x : Nat → BitVec 64} {r o : Nat} {sv : List (Nat × Nat)} :
    savedAt S x ((r, o) :: sv) ⊣⊢ ptsN (S + BitVec.ofNat 64 o) (.own 1) rwPerm 8 (x r) ∗ savedAt S x sv :=
  .rfl

theorem savedAt_intro {S a : Addr} {x : Nat → BitVec 64} {r o : Nat} {sv : List (Nat × Nat)}
    {w : BitVec (8 * 8)} (ha : a = S + BitVec.ofNat 64 o) (hw : w = x r) :
    ⊢ ptsN a (.own 1) rwPerm 8 w -∗ savedAt S x sv -∗ savedAt S x ((r, o) :: sv) := by
  subst ha hw; iintro H Hs; iapply savedAt_cons.2; iframe H; iexact Hs

theorem savedAt_congr {S : Addr} {x : Nat → BitVec 64} {sv sv' : List (Nat × Nat)} (h : sv = sv') :
    savedAt S x sv ⊢ savedAt S x sv' := h ▸ .rfl

theorem savedAt_append {S : Addr} {x : Nat → BitVec 64} :
    ∀ {l₁ l₂ : List (Nat × Nat)}, savedAt S x (l₁ ++ l₂) ⊣⊢ savedAt S x l₁ ∗ savedAt S x l₂
  | [], l₂ => by
    show savedAt S x l₂ ⊣⊢ iprop(emp ∗ savedAt S x l₂)
    constructor
    · iintro H; isplitr; · iempintro
      iexact H
    · iintro ⟨-, H⟩; iexact H
  | (r, o) :: l₁, l₂ => by
    have ih := @savedAt_append S x l₁ l₂
    show iprop(_ ∗ savedAt S x (l₁ ++ l₂)) ⊣⊢ iprop((_ ∗ savedAt S x l₁) ∗ savedAt S x l₂)
    constructor
    · iintro ⟨H, T⟩; ihave ⟨T1, T2⟩ := ih.1 $$ T; iframe
    · iintro ⟨⟨H, T1⟩, T2⟩; iframe H; iapply ih.2; iframe

/-- The spill slots `sv` of a frame at `S` before the spills (any contents). -/
def wordsAt (S : Addr) : List (Nat × Nat) → IP
  | [] => emp
  | (_, o) :: sv => iprop((∃ w : BitVec (8 * 8), ptsN (S + BitVec.ofNat 64 o) (.own 1) rwPerm 8 w) ∗ wordsAt S sv)

theorem wordsAt_nil {S : Addr} : ⊢ wordsAt S [] := .rfl

theorem wordsAt_cons {S : Addr} {r o : Nat} {sv : List (Nat × Nat)} :
    wordsAt S ((r, o) :: sv) ⊣⊢
      (∃ w : BitVec (8 * 8), ptsN (S + BitVec.ofNat 64 o) (.own 1) rwPerm 8 w) ∗ wordsAt S sv :=
  .rfl

theorem wordsAt_intro {S a : Addr} {r o : Nat} {sv : List (Nat × Nat)} {w : BitVec (8 * 8)}
    (ha : a = S + BitVec.ofNat 64 o) :
    ⊢ ptsN a (.own 1) rwPerm 8 w -∗ wordsAt S sv -∗ wordsAt S ((r, o) :: sv) := by
  subst ha; iintro H Hs; iapply wordsAt_cons.2; isplitl [H]; · iexists _; iexact H
  iexact Hs

theorem wordsAt_congr {S : Addr} {sv sv' : List (Nat × Nat)} (h : sv = sv') :
    wordsAt S sv ⊢ wordsAt S sv' := h ▸ .rfl

end JuicySteak.Sep
