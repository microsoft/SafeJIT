import SafeJIT.Holds
import SafeJIT.Sep.Intf.InterpUn

/-! The interface of `SafeJIT.Sep.InterpArr`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

theorem vstk_bytes : ∀ (vs : List (BitVec 64)) (a : Addr),
    vstk a vs ⊢ bytesQ a (.own 1) rwPerm (wordsBytes vs)
  | [], _ => by simp only [vstk, wordsBytes, List.flatMap_nil, bytesQ]; exact .rfl
  | v :: vs, a => by
    simp only [vstk]
    iintro ⟨H, -, Hs⟩
    ihave Hs := vstk_bytes vs (a + 8) $$ Hs
    rw [show wordsBytes (v :: vs) = bytesOf 8 v ++ wordsBytes vs by simp [wordsBytes]]
    iapply (bytesQ_append _ _ a).2
    rw [bytesOf_length, ← ptsN_eq_bytes]
    iframe H; iexact Hs
section run
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}

/-- `NEW_ARRAY k` (`40004cf4`). -/
spec_theorem op_newarr {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hds : DS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (hop : fi.fc.byte pc = 38) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x6a0#64, y, g⟩) {{ Φ }}

end run
end SafeJIT.Sep
