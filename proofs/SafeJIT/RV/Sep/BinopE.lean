/-
`rt_binop`'s equality handlers.
-/
import SafeJIT.RV.Sep.Intf.BinopE
import SafeJIT.RV.Sep.Intf.BinopF
import SafeJIT.RV.Sep.Intf.Eq

set_option linter.unusedSectionVars false

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [Holds SafeJIT.Sep.bo_ret.Stmt]
variable [Holds SafeJIT.Sep.loose_eq_spec.Stmt]
variable [Holds SafeJIT.Sep.strict_eq_spec.Stmt]
variable [HG : HeapGS]

section bo
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * boW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option maxHeartbeats 16000000 in

spec_holds bo_eq := by
  iintro #HC #HΦ #Ha #Hb ⟨⟨HU, H1, HS, H7, H8, H9⟩, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  have hc2 := hy.2
  have hcA := hy.1
  have hgK := hg
  generalize hQ : (fun r => isBoolV r ∧ ∀ o, CmpO pc o → Bc.CmpRes o (x 11) (x 12) r) = Q
  rcases hpc with rfl | rfl | rfl | rfl
  · bo_leq; iterate 3 sl_step Hc
    bo_bfin
  · bo_leq; iterate 5 sl_step Hc
    bo_bfin
  · bo_seq; iterate 4 sl_step Hc
    bo_bfin
  · bo_seq; iterate 5 sl_step Hc
    bo_bfin

end bo

end SafeJIT.Sep
