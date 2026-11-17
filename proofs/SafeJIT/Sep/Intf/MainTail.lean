import SafeJIT.Holds
import SafeJIT.Sep.Intf.Main
import SafeJIT.Sep.Interp

/-! The interface of `SafeJIT.Sep.MainTail`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-! ## Error exits -/

section err
variable {y f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {a : Addr} {fn : List Byte}
  (hx0 : y 0 = 0) (hgp : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hsl : 1376 ≤ (y 2).toNat)
  (hpm : pm.r = true) (h24 : y 24 = a) (ha : a ≠ 0) (hfn : fn.length < 2 ^ 47)

end err

/-! ## The bytecode compiler -/

/-- `cur_filename` and `cur_line`, used only by the compiler. -/
def cpVars : IP := iprop(word8 &cur_filename#64 ∗ ∃ w : BitVec 32, ptsN &cur_line#64 (.own 1) rwPerm 4 w)
/-- The native stack `compile_program` may use (a bound its proof establishes). -/
def cpW : Nat := 2000000
/-- The specification of `compile_program(src, fname)` (`40004208`) (proven as `cp_spec`): given the
NUL-terminated source `bs` (which it may keep), it returns a value it is safe to call (or exits
on a syntax error). -/
def CP : IP := iprop(□ ∀ (x f : Nat → BitVec 64) (Φ : Byte → IP) (pm : Perm) (ob bs fname : List Byte),
  ⌜x 0 = 0 ∧ x 3 = gpAddr ∧ (x 2).toNat % 16 = 0 ∧ 8 * cpW ≤ (x 2).toNat ∧ ob.length = 16 ∧
    bs.length ≤ 2 ^ 30 ∧ fname.length < 2 ^ 47 ∧ x 11 ≠ 0 ∧ 0 < (x 10).toNat ∧
    (x 10).toNat + bs.length < 2 ^ 64⌝ -∗
  □ rtCtx pm -∗ □ Φ 1 -∗ □ bytesQ optA .discard rwPerm ob -∗ □ cstrQ (x 11) .discard rwPerm fname -∗
  bytesAt (x 10) rwPerm (bs ++ [0]) -∗ cpVars -∗ slots (x 2 - BitVec.ofNat 64 (8 * cpW)) cpW -∗
  rtWorld -∗ globalsInv -∗ joinSt 0 -∗
  (∀ x' f', ⌜Clobbers x x' callerSaved ∧ FKeep f f'⌝ -∗ □ valOk (objTag ||| x' 10) -∗
    slots (x 2 - BitVec.ofNat 64 (8 * cpW)) cpW -∗ rtWorld -∗ globalsInv -∗ joinSt 0 -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }}) -∗
  WP (AExpr.run ⟨&compile_program#64, x, f⟩) {{ Φ }})
/-! ## The tail of `main` -/

/-- The native stack `main` needs below its frame after the option loop. -/
def mtW : Nat := 172 + viW + cpW + vcW 0 0
/-- The return of `main`'s tail into the epilogue (`40000328`). -/
abbrev mtK (sp : Addr) (Φ : Byte → IP) : IP :=
  iprop(∀ (HG' : HeapGS) x' f', ⌜x' 0 = 0 ∧ x' 2 = sp ∧ x' 3 = gpAddr⌝ -∗
    slots (sp - BitVec.ofNat 64 (8 * mtW)) mtW -∗ rtWorld (HG := HG') -∗ WP (AExpr.run ⟨&main+0x1ac#64, x', f'⟩) {{ Φ }})
/-- `opt`'s padding, all zero. -/
def optRest : IP := iprop(bytesAt &opt+0x1#64 rwPerm [0, 0, 0] ∗ bytesAt &opt+0xf#64 rwPerm [0])
/-- The bytes of `opt`. -/
def optOb (b : BitVec (8 * 1)) (thr md : BitVec (8 * 4)) (tj dj db : BitVec (8 * 1)) : List Byte :=
  bytesOf 1 b ++ ([0, 0, 0] ++ (bytesOf 4 thr ++ (bytesOf 4 md ++
    (bytesOf 1 tj ++ (bytesOf 1 dj ++ (bytesOf 1 db ++ [0]))))))
section tail
variable {sp : Addr} {Φ : Byte → IP} (hsp : sp.toNat % 16 = 0) (hsl : 8 * mtW ≤ sp.toNat)

include hsl in
omit HG in
theorem mt_top (k : Nat) (hk : k ≤ mtW) : slots (sp - BitVec.ofNat 64 (8 * mtW)) mtW ⊣⊢
    slots (sp - BitVec.ofNat 64 (8 * mtW)) (mtW - k) ∗ slots (sp - BitVec.ofNat 64 (8 * k)) k :=
  slots_split_top k hk (by bv_omega)
include hsp hsl in
/-- After the option loop (`40000264`): `usage` without a script, else open it. -/
spec_theorem mt_entry {y f : Nat → BitVec 64} {pm : Perm} {av : Addr} {fd0 af0 : BitVec 32} {pos0 : Nat}
    (hav : av.toNat % 8 = 0) (hst : MLSt sp av y) :
    ⊢ □ VC -∗ □ CP -∗ □ rtCtx pm -∗ □ (∀ b, Φ b) -∗ □ perrRo pm -∗ □ argvHd av -∗ □ fileArg (y 24) -∗
      optSt -∗ optRest -∗ vmVars -∗ fileAt fopenSlot fd0 0 af0 pos0 -∗ rtWorld -∗ globalsInv -∗ cpVars -∗
      joinSt 0 -∗ cdIs 0 -∗ slots (sp - BitVec.ofNat 64 (8 * mtW)) mtW -∗ mtK sp Φ -∗
      WP (AExpr.run ⟨&main+0xe8#64, y, f⟩) {{ Φ }}

end tail

end SafeJIT.Sep
