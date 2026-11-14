import SafeJIT.Holds
import SafeJIT.Sep.Intf.CompPPIUn
import SafeJIT.Sep.CompIncOk

/-! The interface of `SafeJIT.Sep.CompPPIPost`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

open Em

theorem LvOk.nl {r : BitVec 64} {e e' : Em} {kd : BitVec 32} {i : Nat} (h : LvOk r e kd i)
    (hn : e'.nlocals = e.nlocals) : LvOk r e' kd i := by
  obtain ⟨a, b, c, d, l, g⟩ := h
  exact ⟨a, b, c, d, fun k => hn ▸ l k, g⟩
/-- `load_lv` on top of `k` further slots. -/
theorem lvLoad_okK {e0 e : Em} {opn : List (Nat × Nat)} {kd : BitVec 32} {i k : Nat}
    (h : ExprOk e0 e opn (k + lvW kd)) (hlv : LvC e kd i)
    (hm : (lvLoad e kd i).maxSp ≤ 30000) (hL : (lvLoad e kd i).len ≤ 65535) :
    ExprOk e0 (lvLoad e kd i) opn (k + 1) := by
  obtain ⟨hi, hk, hl, hg⟩ := hlv
  obtain ⟨u1, u2, -, -⟩ := eff_u16 i
  have hu := u16l_u16b i (by omega)
  rcases hk with q | q | q | q | q <;> subst q
  · simpa [lvLoad, lvW] using h
  · simp only [lvLoad, if_true] at hm hL ⊢
    have := ins_ok h (by decide) (by decide) rfl u1 (Nat.zero_le _) hm hL (by nop)
      (fun _ => by rw [hu]; exact hl rfl) (by nop)
    simpa [lvW] using this
  · simp only [lvLoad, show ((2#32 : BitVec 32) = 1#32) = False by decide, if_false, if_true] at hm hL ⊢
    have := ins_ok h (by decide) (by decide) rfl u2 (Nat.zero_le _) hm hL (by nop) (by nop)
      (fun _ => by rw [hu]; exact hg rfl)
    simpa [lvW] using this
  · simp only [lvLoad, show ((3#32 : BitVec 32) = 1#32) = False by decide,
      show ((3#32 : BitVec 32) = 2#32) = False by decide, if_false, if_true] at hm hL ⊢
    have := ins_ok h (by decide) (by decide) rfl (by decide) (by simp [lvW]) hm hL (by nop) (by nop)
      (by nop)
    simpa [lvW] using this
  · have h' : ExprOk e0 e opn (k + 1) := by simpa [lvW] using h
    exact lvLoad4_ok h' (by omega) hm hL
/-- `DUP2` (`emit_op_effect(c, 3, 2, 4)`). -/
theorem dup2_ok {e0 e : Em} {opn : List (Nat × Nat)} {k : Nat} (h : ExprOk e0 e opn k) (hk : 2 ≤ k)
    (hm : (e.emitOpEffect 3 2 4).maxSp ≤ 30000) (hL : (e.emitOpEffect 3 2 4).len ≤ 65535) :
    ExprOk e0 (e.emitOpEffect 3 2 4) opn (k + 2) := by
  have := ins_ok (args := []) h (op := 3) (by decide) (by decide) (by decide) (by decide) hk hm hL
    (by nop) (by nop) (by nop)
  rw [show k - 2 + 4 = k + 2 by omega] at this; exact this
/-- A binary operator on top of `k ≥ 2` slots. -/
theorem binK_ok {e0 e : Em} {opn : List (Nat × Nat)} {k op : Nat} (h : ExprOk e0 e opn k) (hk : 2 ≤ k)
    (ho : 8 ≤ op) (ho' : op ≤ 26)
    (hm : (e.emitOpEffect op 2 1).maxSp ≤ 30000) (hL : (e.emitOpEffect op 2 1).len ≤ 65535) :
    ExprOk e0 (e.emitOpEffect op 2 1) opn (k - 1) := by
  obtain ⟨f1, f2, f3, f4, -, -, f7, f8, f9, f10, f11⟩ := bin_eff ⟨op, by omega⟩ ho
  have := ins_ok (args := []) h f2 f3 f4.symm f1 hk hm hL
    (fun h => absurd h f7) (fun h => h.elim (absurd · f8) (absurd · f9))
    (fun h => h.elim (absurd · f10) (absurd · f11))
  rw [show k - 2 + 1 = k - 1 by omega] at this; exact this
variable [G : EngineGS] [HG : HeapGS]

/-- `parse_prec_inner`'s frame at `400021a8`: `s2`-`s4`, `s7`, `s8` saved, `s9`-`s11` not yet. -/
abbrev piF1 (x : Nat → BitVec 64) : IP :=
  iprop(tokW (x 2 - 192) ∗ (∃ a, sv (x 2 - 144) a) ∗ (∃ a, sv (x 2 - 136) a) ∗ (∃ a, sv (x 2 - 128) a) ∗
    (∃ a, sv (x 2 - 120) a) ∗ (∃ a, sv (x 2 - 112) a) ∗ (∃ a, sv (x 2 - 104) a) ∗
    (∃ a, sv (x 2 - 96) a) ∗ (∃ a, sv (x 2 - 88) a) ∗ sv (x 2 - 80) (x 24) ∗ sv (x 2 - 72) (x 23) ∗
    sv (x 2 - 64) (x 22) ∗ sv (x 2 - 56) (x 21) ∗ sv (x 2 - 48) (x 20) ∗ sv (x 2 - 40) (x 19) ∗
    sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1))
/-- The callee-saved registers not yet saved at `400021a8`. -/
def KeepS1 (x v : Nat → BitVec 64) : Prop := v 25 = x 25 ∧ v 26 = x 26 ∧ v 27 = x 27
/-- `piF1` with the lvalue `r` spilled at `56(sp)`. -/
abbrev piF2 (x : Nat → BitVec 64) (r : BitVec 64) : IP :=
  iprop(tokW (x 2 - 192) ∗ (∃ a, sv (x 2 - 144) a) ∗ sv (x 2 - 136) r ∗ (∃ a, sv (x 2 - 128) a) ∗
    (∃ a, sv (x 2 - 120) a) ∗ (∃ a, sv (x 2 - 112) a) ∗ (∃ a, sv (x 2 - 104) a) ∗
    (∃ a, sv (x 2 - 96) a) ∗ (∃ a, sv (x 2 - 88) a) ∗ sv (x 2 - 80) (x 24) ∗ sv (x 2 - 72) (x 23) ∗
    sv (x 2 - 64) (x 22) ∗ sv (x 2 - 56) (x 21) ∗ sv (x 2 - 48) (x 20) ∗ sv (x 2 - 40) (x 19) ∗
    sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1))
/-- `piF1` with the lvalue `r` spilled at `48(sp)`. -/
abbrev piF3 (x : Nat → BitVec 64) (r : BitVec 64) : IP :=
  iprop(tokW (x 2 - 192) ∗ sv (x 2 - 144) r ∗ (∃ a, sv (x 2 - 136) a) ∗ (∃ a, sv (x 2 - 128) a) ∗
    (∃ a, sv (x 2 - 120) a) ∗ (∃ a, sv (x 2 - 112) a) ∗ (∃ a, sv (x 2 - 104) a) ∗
    (∃ a, sv (x 2 - 96) a) ∗ (∃ a, sv (x 2 - 88) a) ∗ sv (x 2 - 80) (x 24) ∗ sv (x 2 - 72) (x 23) ∗
    sv (x 2 - 64) (x 22) ∗ sv (x 2 - 56) (x 21) ∗ sv (x 2 - 48) (x 20) ∗ sv (x 2 - 40) (x 19) ∗
    sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1))
section pi
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * ppW n ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0) (hals : s.toNat % 8 = 0)
  (hbs : bs.length ≤ 2 ^ 30) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hn : n ≤ 1000)
include hx0 hgp hsp hsl hal hals hbs hsrc hn

set_option hygiene false in
/-- Fall through to `400021a8` after clobbering only `a3`-`a5`. -/
local macro "go21a8" : tactic => `(tactic| (
  sl_regs w hw
  have wA : Clobbers v w [13, 14, 15] := by
    rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [13, 14, 15])
  iapply H21 w g (pir_cl R wA (by decide)) hF
    ⟨by rw [wA 25 (by decide)]; exact hK.1, by rw [wA 26 (by decide)]; exact hK.2.1,
     by rw [wA 27 (by decide)]; exact hK.2.2⟩ (by rw [wA 9 (by decide)]; exact h9)
    $$ HC HΦ Hb HPI Hlo HF1 HW HG HV HN K [HL K0 K1 K2 K3 K4 K5 KD H2 HX]
  iapply pSt_eq.2; iframe HX
  iapply cTk_eq.2; iexists o, ln, t1, t2; iframe HL H2
  iapply tokAt_eq.2; iframe
  ipureintro; exact ht1))
/-- `40002184`: save `s2`-`s4`, `s7`, `s8`; a punctuator may be a prefix `++` / `--`. -/
spec_theorem pi_2184 {v g : Nat → BitVec 64}
    (H21 : ∀ v g, PIR x v → FKeep f g → KeepS1 x v → v 9 = 0 →
      ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ piF1 x -∗
        rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
        pSt (x 10) src bs s e ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x94#64, v, g⟩) {{ Φ }})
    (R : PIR x v) (hF : FKeep f g) (hK : KeepS x v) (h9 : v 9 = 0) (hI : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ piF0 x -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x70#64, v, g⟩) {{ Φ }}

set_option hygiene false in
/-- Fall through to `400021c4` after clobbering only `a2`-`a4`. -/
local macro "go21c4" : tactic => `(tactic| (
  sl_regs w hw
  have wA : Clobbers v w [12, 13, 14] := by
    rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [12, 13, 14])
  iapply H21 w g e2 kd i r (pir_cl R wA (by decide)) hF
    ⟨by rw [wA 25 (by decide)]; exact hK.1, by rw [wA 26 (by decide)]; exact hK.2.1,
     by rw [wA 27 (by decide)]; exact hK.2.2⟩ ok2 hlv
    $$ HC HΦ Hb HPI Hlo HPN HF2 HW HG HV HN K [HL K0 K1 K2 K3 K4 K5 KD H2 HX]
  iapply pSt_eq.2; iframe HX
  iapply cTk_eq.2; iexists o, ln, t1, t2; iframe HL H2
  iapply tokAt_eq.2; iframe
  ipureintro; exact ht1))
/-- `400021a8`: parse a primary with `primary_postfix`, spill the lvalue; a postfix `++` / `--` may
follow. -/
spec_theorem pi_21a8 {v g : Nat → BitVec 64}
    (H21 : ∀ v g e2 kd i r, PIR x v → FKeep f g → KeepS1 x v → ExprOk e e2 opn (lvW kd) →
      LvOk r e2 kd i →
      ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ □ lvPN kd i -∗ piF2 x r -∗
        rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
        pSt (x 10) src bs s e2 ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0xb0#64, v, g⟩) {{ Φ }})
    (R : PIR x v) (hF : FKeep f g) (hK : KeepS1 x v) (h9 : v 9 = 0) (hI : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ piF1 x -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x94#64, v, g⟩) {{ Φ }}

/-- `4000280c`: restore the registers and tail-call `store_lv` on the lvalue spilled at `48(sp)`. -/
spec_theorem pi_280c {v g : Nat → BitVec 64} {e3 : Em} {kd : BitVec 32} {i : Nat} {r : BitVec 64}
    (R : PIR x v) (hF : FKeep f g) (hK : KeepS1 x v) (hok : ExprOk e e3 opn (lvW kd + 1))
    (hlv : LvOk r e3 kd i) (k0 : kd ≠ 0#32) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ piLo x n -∗ □ lvPN kd i -∗ piF3 x r -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
      nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e3 ls -∗
      WP (AExpr.run ⟨&parse_prec_inner+0x700#64, v, g⟩) {{ Φ }}

end pi

end SafeJIT.Sep
