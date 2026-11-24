import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.BinopS
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.String
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.Main`, shared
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
/-- `argv[0]` as `usage` prints it: `NULL`, or a short C string. -/
def argv0 (a : Addr) (pa : Perm) (s : List Byte) : IP :=
  iprop(⌜a = 0 ∧ s = []⌝ ∨ (⌜a ≠ 0 ∧ s.length < 2 ^ 47⌝ ∗ cstrQ a .discard pa s))
omit LY J in
def sTr : List Byte := sb "--trace-jit"
omit LY J in
def sDj : List Byte := sb "--dump-jit"
omit LY J in
def sDb : List Byte := sb "--dump-bytecode"
omit LY J in
theorem cstr_drop {a : Addr} {p : Perm} {s : List Byte} (k : Nat) (hk : k ≤ s.length) :
    cstrQ a .discard p s ⊢ bytesQ (a + BitVec.ofNat 64 k) .discard p (s.drop k ++ [0]) := by
  unfold cstrQ; iintro ⟨-, H⟩
  ihave ⟨-, H⟩ := (bytesQ_split (s ++ [0]) k a).1 $$ H
  rw [List.drop_append_of_le_length hk, Nat.min_eq_left (by simp; omega)]; iexact H
omit LY J in
/-- The debugging options, which `main_spec` excludes. -/
def Dbg (s : List Byte) : Prop := s = sTr ∨ s = sDj ∨ s = sDb
omit LY J in
/-- The `argv` array at `a`: pointers to the given strings, then `NULL`. -/
def argvAt : Addr → List (Addr × List Byte) → IP
  | a, [] => ptsN a .discard rwPerm 8 0#64
  | a, e :: t => iprop(ptsN a .discard rwPerm 8 e.1 ∗ ⌜e.1 ≠ 0 ∧ e.2.length < 2 ^ 47⌝ ∗
      cstrQ e.1 .discard rwPerm e.2 ∗ argvAt (a + 8) t)
omit LY J in
instance {a l} : Persistent (argvAt (G := G) a l) := by
  induction l generalizing a with
  | nil => simp only [argvAt]; infer_instance
  | cons e t ih => simp only [argvAt]; infer_instance
omit LY J in
/-- `argv[0]` (for `usage`). -/
def argvHd (a : Addr) : IP := iprop(∃ (p : Addr) (s : List Byte), ptsN a .discard rwPerm 8 p ∗ argv0 p rwPerm s)
omit LY J in
theorem argvHd_open {a : Addr} :
    argvHd a ⊢ ∃ (p : Addr) (s : List Byte), ptsN a .discard rwPerm 8 p ∗ argv0 p rwPerm s := by
  unfold argvHd; exact .rfl
omit LY J in
/-- The script argument found so far (`s8`): none, or a C string. -/
def fileArg (a : Addr) : IP :=
  iprop(⌜a = 0⌝ ∨ ∃ s : List Byte, ⌜a ≠ 0 ∧ s.length < 2 ^ 47⌝ ∗ cstrQ a .discard rwPerm s)
section
variable {sp av : Addr} {f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm}
  (hsp : sp.toNat % 16 = 0) (hsl : 1344 ≤ sp.toNat) (hav : av.toNat % 8 = 0)
omit LY J in
theorem argvAt_cons {a : Addr} {e : Addr × List Byte} {t : List (Addr × List Byte)} :
    argvAt a (e :: t) ⊢ ptsN a .discard rwPerm 8 e.1 ∗ ⌜e.1 ≠ 0 ∧ e.2.length < 2 ^ 47⌝ ∗
      cstrQ e.1 .discard rwPerm e.2 ∗ argvAt (a + 8) t := .rfl
end


end SafeJIT.Sep
