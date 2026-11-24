import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.InterpJmp
import SafeJIT.RV.Sep.Intf.InterpArr
import SafeJIT.RV.Sep.Intf.InterpElem
import SafeJIT.RV.Sep.Intf.InterpProp

/-! The interface of `SafeJIT.Sep.InterpLoop`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

section run
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}

theorem rsRes_intro {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (h : ls.length = fi.fc.nlocals ∧ fi.fc.depthAt pc = st.length ∧ st.length ≤ fi.fc.maxStack ∧
      ls.length + st.length + n = m) :
    vstk a (ls ++ st) ∗ slots (a + BitVec.ofNat 64 (8 * (ls.length + st.length))) n ∗
      rsFr x f nj d m Φ p fi a pc ls st ⊢ rsRes x f nj d m Φ p fi a pc ls st n := by
  unfold rsRes; iintro H; isplitr; · ipureintro; exact h
  iexact H
/-- The interpreter loop, by Löb induction over its back edges. -/
spec_theorem run_loop (hfx : Fix fi a E m) (hxf : XF x nj d) (hx0 : x 0 = 0) (hx3 : x 3 = gpAddr)
    (hxa : x 11 = a) : rcx pm Φ E ob p fi ⊢ runLoop x f nj d m Φ p fi a

end run

end SafeJIT.Sep
