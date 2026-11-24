import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.CompStmtG
import SafeJIT.RV.Sep.Intf.MainTail

/-! The interface of `SafeJIT.Sep.CompProg`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! # `compile_program`: the top-level compiler entry -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-! ## The source: its NUL-free prefix -/

/-! ## The frame -/

section cp
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fn : List Byte} {bs : List Byte}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * cpW ≤ (x 2).toNat)
include hx0 hgp hsp hsl

end cp

/-- `compile_program(src, fname)` (`40004208`). -/
spec_theorem cp_spec : ⊢ CP (G := G) (HG := HG)

end SafeJIT.Sep
