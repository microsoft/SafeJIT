/-
`rt_binop`'s `+` dispatch: string concatenation or numeric addition.
-/
import SafeJIT.RV.Sep.Intf.BinopD
import SafeJIT.RV.Sep.Intf.BinopS
import SafeJIT.RV.Sep.Intf.BinopC

set_option linter.unusedSectionVars false

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [Holds SafeJIT.Sep.bo_arith.Stmt]
variable [Holds SafeJIT.Sep.bo_cat.Stmt]
variable [HG : HeapGS]

section bo
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * boW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option maxHeartbeats 8000000 in

spec_holds bo_add := by
  iintro #HC #HΦ #Ha #Hb Hm
  ihave #Hc := rtCtx_text $$ HC
  have hy2 := hy.2
  have hyA := hy.1
  have hy0 : y 0 = 0 := (hyA 0 (by decide)).trans hx0
  have hm : ∀ v : BitVec 64, v &&& 18446744073709551615#64 >>> 16#6 = v &&& ptrMask := fun v => by
    unfold ptrMask; bv_decide
  have hm2 : ∀ v : BitVec 64, v <<< 16#6 >>> 16#6 = v &&& ptrMask := fun v => by
    unfold ptrMask; bv_decide
  iterate 4 sl_step Hc
  sl_cases hb1
  · try rw [h11] at hb1
    ihave #Ha' := valOk_open _ $$ Ha
    icases Ha' with (%hn | %hs | ⟨%k, %ht, #Ho⟩)
    · exfalso; unfold IsNum at hn; rcases hn with h | h <;> bv_decide
    · exfalso; obtain ⟨h1, -⟩ := hs; bv_decide
    ihave %hp := objAt_pure $$ Ho
    ihave ⟨%dq, Ht, HretA⟩ := boM_ty $$ Hm Ho
    iterate 3 sl_step Hc
    rw [hm, h11]; sl_step Hc with Ht
    ihave Hm := HretA $$ Ht
    sl_step Hc
    sl_cases hb2
    · bo_acat
    sl_step Hc
    sl_step Hc
    sl_cases hb3
    · try rw [h12] at hb3
      try rw [h11] at hb3
      bo_openb
      sl_step Hc
      rw [hm, h9]; sl_step Hc with Ht'
      ihave Hm := HretB $$ Ht'
      sl_step Hc
      sl_step Hc
      sl_cases hb4
      · bo_acat
      sl_step Hc
      sl_cases hb5
      · bo_acat
      sl_step Hc
      sl_step Hc
      sl_cases hb6
      · sl_step Hc
        sl_step Hc
        sl_cases hb7
        · bo_aar
        sl_step Hc
        bo_acat
      sl_step Hc
      bo_acat
    sl_step Hc
    sl_step Hc
    sl_cases hb5
    · bo_acat
    sl_step Hc
    sl_step Hc
    sl_cases hb6
    · bo_aar
    bo_acat
  sl_step Hc
  sl_step Hc
  sl_cases hb3
  · try rw [h12] at hb3
    bo_openb
    sl_step Hc
    sl_step Hc
    rw [hm2, h12]; sl_step Hc with Ht'
    ihave Hm := HretB $$ Ht'
    sl_step Hc
    sl_step Hc
    sl_cases hb4
    · bo_acat
    sl_step Hc
    sl_step Hc
    sl_cases hb5
    · bo_aar
    sl_step Hc
    bo_acat
  bo_aar

end bo

end SafeJIT.Sep
