import SafeJIT.Holds
import SafeJIT.Sep.Intf.InterpCall
import SafeJIT.Sep.Intf.InterpUn
import SafeJIT.Sep.Model.InterpJmp

/-! The interface of `SafeJIT.Sep.InterpJmp`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

omit HG in
/-- A byte of `opt`. -/
theorem vmRo_b {E : Addr} {ob : List Byte} (k : Nat) (hk : k < 16) :
    vmRo E ob ⊢ (optA + BitVec.ofNat 64 k) ↦ₘ{.discard} ⟨rwPerm, ob.getD k 0⟩ := by
  unfold vmRo; iintro ⟨%h, -, Hb, -⟩
  ihave ⟨Hb, -⟩ := bytesQ_read _ k _ (by omega) $$ Hb
  iexact Hb
omit HG in
/-- `opt.trace_jit` is off. -/
theorem vmRo_tj {E : Addr} {ob : List Byte} :
    vmRo E ob ⊢ (optA + 12#64) ↦ₘ{.discard} ⟨rwPerm, 0⟩ := by
  unfold vmRo; iintro ⟨%h, -, Hb, -⟩
  ihave ⟨Hb, -⟩ := bytesQ_read _ 12 _ (by omega) $$ Hb
  iapply (show ∀ b : Byte, b = 0 → ((optA + 12#64) ↦ₘ{.discard} ⟨rwPerm, b⟩ ⊢
    (optA + 12#64) ↦ₘ{.discard} ⟨rwPerm, 0⟩) from fun b hb => hb ▸ .rfl) _ h.2.1 $$ Hb
omit HG in
/-- `opt.dump_jit` is off. -/
theorem vmRo_dj {E : Addr} {ob : List Byte} :
    vmRo E ob ⊢ (optA + 13#64) ↦ₘ{.discard} ⟨rwPerm, 0⟩ := by
  unfold vmRo; iintro ⟨%h, -, Hb, -⟩
  ihave ⟨Hb, -⟩ := bytesQ_read _ 13 _ (by omega) $$ Hb
  iapply (show ∀ b : Byte, b = 0 → ((optA + 13#64) ↦ₘ{.discard} ⟨rwPerm, b⟩ ⊢
    (optA + 13#64) ↦ₘ{.discard} ⟨rwPerm, 0⟩) from fun b hb => hb ▸ .rfl) _ h.2.2.2.2 $$ Hb
omit HG in
/-- A 4-byte field of `opt`. -/
theorem vmRo_w4 {E : Addr} {ob : List Byte} (k : Nat) (hk : k + 4 ≤ 16) :
    vmRo E ob ⊢ ∃ w, ptsN (optA + BitVec.ofNat 64 k) .discard rwPerm 4 w := by
  unfold vmRo; iintro ⟨%h, -, Hb, -⟩
  ihave ⟨Hb, -⟩ := bytesQ_mid _ k 4 _ (by omega) $$ Hb
  obtain ⟨w, hw⟩ := bytesOf_surj (n := 4) (bs := (ob.drop k).take 4) (by simp; omega)
  iexists w; rw [ptsN_eq_bytes, hw]; iexact Hb
/-- The loop's frame resources besides `rtWorld` and the `struct Frame` at `sp + 16`. -/
def rsFrX (x f : Nat → BitVec 64) (nj d m : Nat) (Φ : Byte → IP) : IP := iprop(
  slots (x 2 - 160) 2 ∗ slots (x 2 - 112) 1 ∗ vcSaved (x 2 - 160) x ∗
  slots (x 2 - BitVec.ofNat 64 (8 * vcW nj d)) (vcW nj d - vcF) ∗ globalsInv ∗ joinSt nj ∗
  cdIs (d + 1) ∗ vcKR x f nj d m Φ)
theorem rsFr_x {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {p a : Addr} :
    rsFr x f nj d m Φ p a ⊣⊢ rtWorld ∗ rsFrX x f nj d m Φ ∗ ptsN (x 2 - 144) (.own 1) rwPerm 8 p ∗
      ptsN (x 2 - 136) (.own 1) rwPerm 8 a ∗ word8 (x 2 - 128) ∗ word8 (x 2 - 120) := by
  unfold rsFr rsFrX
  constructor
  · iintro ⟨H1, H2, H3, H4, H5, H6, H7, ⟨HW, HG, HJ, HD⟩, HK⟩
    ihave ⟨H5, H5'⟩ := slots_succ.1 $$ H5
    ihave H5' := slots_mv (b := x 2 - 112) (by bv_omega) $$ H5'
    iframe
  · iintro ⟨HW, ⟨H1, H5', H6, H7, HG, HJ, HD, HK⟩, H2, H3, H4, H5⟩
    iframe H1 H2 H3 H4 H6 H7 HK
    isplitl [H5 H5']
    · iapply slots_succ.2; iframe H5; iapply slots_mv (by bv_omega) $$ H5'
    isplitl [HW]; · iexact HW
    isplitl [HG]; · iexact HG
    iframe
/-- `fn->jit`, cut out of the world. -/
theorem rtWorld_jit {p : Addr} {fi : FnInfo} :
    ⊢ objAt p (.fn fi) -∗ rtWorld -∗ ∃ j, ptsN (p + 104#64) (.own 1) rwPerm 8 j ∗ jitOk p fi j ∗
      (∀ j', ptsN (p + 104#64) (.own 1) rwPerm 8 j' -∗ jitOk p fi j' -∗ rtWorld) := by
  iintro #Ho HW
  ihave ⟨Hb, Hcl⟩ := rtWorld_fn $$ Ho HW
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j, %nj, %hfb, Hfb, Hc, Hl, Hd, Hj, Hjo, Hn, #Hcs⟩
  iexists j; iframe Hj Hjo
  iintro %j' Hj Hjo
  iapply Hcl
  iexists fb, calls, loops, deopts, j', nj
  iframe; isplitr; · ipureintro; exact hfb
  iexact Hcs
section deopt
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {E : Addr} {ob : List Byte} {p : Addr}
  {fi : FnInfo} {fr : Addr}

/-- `handle_deopt(f)` (`40004484`): count the deoptimization of `f->fn`, drop its JIT code
and reset its tiering counters, or disable the JIT for it once `opt.max_deopts` is reached. -/
spec_theorem handle_deopt_spec (hx0 : x 0 = 0) (h10 : x 10 = fr) (hsp : (x 2).toNat % 16 = 0)
    (hsp2 : 32 ≤ (x 2).toNat) (hfr : fr.toNat % 8 = 0) :
    ⊢ textCode -∗ □ vmRo E ob -∗ □ objAt p (.fn fi) -∗ ptsN fr (.own 1) rwPerm 8 p -∗
      slots (x 2 - 32) 4 -∗ rtWorld -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ ptsN fr (.own 1) rwPerm 8 p -∗ slots (x 2 - 32) 4 -∗
        rtWorld -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&handle_deopt#64, x, f⟩) {{ Φ }}

end deopt

section run
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}

omit G HG in
theorem osr_stk (hd : d < 20000) : vcW nj d - vcF = jeW + vcW nj (d + 1) := by
  unfold vcW vcL vcF jeW; omega
omit G HG in
theorem jc_addr (X : BitVec 64) {W : Nat} (hW : 20 + jcW ≤ W) (hX : 8 * W ≤ X.toNat) :
    X - 160 - BitVec.ofNat 64 (8 * jcW) =
      X - BitVec.ofNat 64 (8 * W) + BitVec.ofNat 64 (8 * (W - vcF - jcW)) := by
  have : vcF = 20 := rfl
  unfold jcW at *; rw [this]; bv_omega
/-- `JMP` (`40004bd4`): jump to the target; at a loop back-edge, tier up into JIT code when
`opt.jit` is set. -/
spec_theorem op_jmp {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hds : DS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (hop : fi.fc.byte pc = Op.JMP) (hx0 : x 0 = 0) (hx3 : x 3 = gpAddr)
    (hxa : x 11 = a) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x580#64, y, g⟩) {{ Φ }}
