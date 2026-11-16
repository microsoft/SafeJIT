import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.BinopS
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.CompErr`, shared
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
omit G HG in
theorem FmtS.dS {t r : List Byte} {a : BitVec 64} {args : List (BitVec 64)} {s : StrR} {ss : List StrR}
    {m : Nat} (h : parseDir t = ⟨false, 0, none, 0, 115, r⟩) (ha : a ≠ 0) (hsa : s.a = a)
    (hp : s.p.r = true) (h0 : 0 ∉ s.bs) (hr : FmtS r args ss m) :
    FmtS (37 :: t) (a :: args) (s :: ss) (s.bs.length + m) := by
  refine (show s :: ss = [s] ++ ss from rfl) ▸ FmtS.dir _ _ _ _ _ _ ?_ ?_
  · simp [DirS, h, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot]
    refine ⟨fun h => absurd h ha, fun _ => ?_⟩; simp_all
  simpa [h, Dir.hasArg, Dir.isInt, Dir.nargs] using hr
omit LY J in
omit G HG in
theorem FmtS.dPS {t r : List Byte} {n a : BitVec 64} {args : List (BitVec 64)} {s : StrR}
    {ss : List StrR} {m : Nat} (h : parseDir t = ⟨false, 0, some none, 0, 115, r⟩) (ha : a ≠ 0)
    (hsa : s.a = a) (hp : s.p.r = true) (h0 : 0 ∉ s.bs) (hr : FmtS r args ss m) :
    FmtS (37 :: t) (n :: a :: args) (s :: ss) (s.bs.length + m) := by
  refine (show s :: ss = [s] ++ ss from rfl) ▸ FmtS.dir _ _ _ _ _ _ ?_ ?_
  · simp [DirS, h, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot]
    refine ⟨fun h => absurd h ha, fun _ => ?_⟩; simp_all
  simpa [h, Dir.hasArg, Dir.isInt, Dir.nargs] using hr
omit LY J in
omit G HG in
theorem FmtS.dC {t r : List Byte} {v : BitVec 64} {args : List (BitVec 64)} {ss : List StrR}
    {m : Nat} (h : parseDir t = ⟨false, 0, none, 0, 99, r⟩) (hr : FmtS r args ss m) :
    FmtS (37 :: t) (v :: args) ss (1 + m) := by
  refine (show ss = [] ++ ss from rfl) ▸ FmtS.dir _ _ _ _ _ _ ?_ ?_
  · simp [DirS, h, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot]
  simpa [h, Dir.hasArg, Dir.isInt, Dir.nargs] using hr

end SafeJIT.Sep
