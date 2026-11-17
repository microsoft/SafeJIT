import SafeJIT.Holds
import SafeJIT.Sep.Intf.InterpBin

/-! The interface of `SafeJIT.Sep.InterpCall`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

/-- The native stack handed back by `vm_call`. -/
theorem vcStack_close (x : Nat → BitVec 64) {nj d : Nat} (hx : 8 * vcW nj d ≤ (x 2).toNat) :
    slots (x 2 - 160) 20 ∗ slots (x 2 - BitVec.ofNat 64 (8 * vcW nj d)) (vcW nj d - vcF) ⊢
      slots (x 2 - BitVec.ofNat 64 (8 * vcW nj d)) (vcW nj d) := by
  have hF : vcF = 20 := rfl
  have : 20 ≤ vcW nj d := by unfold vcW vcF; omega
  iintro ⟨H1, H2⟩
  iapply slots_mvk rfl (show vcW nj d - vcF + 20 = vcW nj d by omega) $$ [H1 H2]
  iapply (slots_split (b := x 2 - 160) (vcW nj d - vcF) 20 (by rw [hF]; bv_omega)).2
  iframe
omit G HG in
theorem call_sp {s : BitVec 64} {k : Nat} (h1 : s.toNat % 16 = 0) (h2 : 8 * k + 160 ≤ s.toNat) :
    (s - 160).toNat % 16 = 0 ∧ 8 * k ≤ (s - 160).toNat := by bv_omega
section run
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}

/-- `vm_call`'s epilogue at `40004d2c`: return `a0` to the caller, handing back the VM stack. -/
spec_theorem vc_ret {y g : Nat → BitVec 64} {vs : List (BitVec 64)} (hxf : XF x nj d) (h0 : y 0 = 0) (h3 : y 3 = gpAddr)
    (h4 : Clobbers x y loopRegs) (h2 : y 2 = x 2 - 160) (hx0 : x 0 = 0) (hx3 : x 3 = gpAddr)
    (hg : FKeep f g) :
    ⊢ textCode -∗ □ valOk (y 10) -∗ □ callSpec p vs (y 10) -∗ slots (x 11) m -∗
      rsFrV x f nj d m Φ p a vs -∗
      WP (AExpr.run ⟨&vm_call_body+0x6d8#64, y, g⟩) {{ Φ }}

/-- `RETURN` (`40004d28`): return the top of the operand stack from `vm_call`. -/
spec_theorem op_return {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hds : DS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (hop : fi.fc.byte pc = Op.RETURN) (hx0 : x 0 = 0) (hx3 : x 3 = gpAddr)
    (hxa : x 11 = a) :
    ⊢ rcx pm Φ E ob p fi -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x6d4#64, y, g⟩) {{ Φ }}

/-- `CALL argc` (`40004ba8`): a nested `vm_call` on the callee and its `argc` arguments. -/
spec_theorem op_call {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hds : DS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (hop : fi.fc.byte pc = 36) (hxa : x 11 = a) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x554#64, y, g⟩) {{ Φ }}

end run
end SafeJIT.Sep
