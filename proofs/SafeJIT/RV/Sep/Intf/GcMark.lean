import SafeJIT.Holds
import SafeJIT.RV.Sep.GcInv
import SafeJIT.RV.Sep.Intf.SetElem

/-! The interface of `SafeJIT.Sep.GcMark`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

/-- The continuation of `gc_mark`. -/
abbrev gmK (M : MemF Kind) (L S : List Addr) (C : Option Addr) (x f : Nat → BitVec 64) (Φ : Byte → IP) : IP :=
  iprop(∀ x' S' T', ⌜Clobbers x x' callerSaved ∧ (∀ p ∈ S, p ∈ S') ∧ MarkedV M S' (x 10)⌝ -∗
    slots (x 2 - 192) 24 -∗ allocW -∗ markSt M L S' T' C -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
set_option hygiene false in
/-- `Clobbers x w callerSaved` for the `updX` chain `hw` over `x`. -/
local macro "wclob" : tactic => `(tactic| (
  rw [← hw]; intro j hj
  simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
  simp [updX, hj]))
set_option hygiene false in
/-- `Clobbers x w callerSaved` for `gc_mark`'s epilogue. -/
local macro "eclob" : tactic => `(tactic| (
  rw [← hw]; intro j hj
  simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
  simp only [updX]
  by_cases a1 : j = 1 <;> by_cases a2 : j = 2 <;> by_cases a8 : j = 8 <;> by_cases a9 : j = 9 <;>
    by_cases a18 : j = 18 <;> simp [*] <;> bv_omega))
spec_theorem gc_mark_spec {M : MemF Kind} {L FS S T : List Addr} {C : Option Addr}
    {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} (hok : GcOk M L FS)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 10) -∗ slots (x 2 - 192) 24 -∗ allocW -∗
      markSt M L S T C -∗ gmK M L S C x f Φ -∗ WP (AExpr.run ⟨&gc_mark#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
