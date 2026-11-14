import SafeJIT.Holds
import SafeJIT.Sep.Intf.CompStmtB

/-! The interface of `SafeJIT.Sep.CompStmtC`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! # `statement_inner`: recursive calls and the `if` statement -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
open Em

/-! ## Pure facts -/

omit G HG in
theorem filter_key {a d : Nat} {opn : List (Nat × Nat)} (h : (((a, d) :: opn).map Prod.fst).Nodup) :
    ((a, d) :: opn).filter (·.1 ≠ a) = opn := by
  simp only [List.map_cons, List.nodup_cons] at h
  rw [List.filter_cons_of_neg (by simp)]
  apply List.filter_eq_self.2
  intro p hp
  simp only [ne_eq, decide_eq_true_eq]
  intro hpa
  exact h.1 (hpa ▸ List.mem_map_of_mem (f := Prod.fst) hp)
omit G HG in
/-- Patching the newest open jump. -/
theorem Em.patch_inv' {e : Em} {a d : Nat} {opn : List (Nat × Nat)} (hI : e.Inv ((a, d) :: opn))
    (hd : d = e.sp) : (e.patch a).Inv opn ∧ e.Ext (e.patch a) := by
  subst hd
  have := e.patch_inv hI (List.mem_cons_self ..)
  rwa [filter_key hI.2.2.2.2.2.2.2.2.2.2.2.1] at this
omit G HG in
@[simp] theorem Em.patch_sp (e : Em) (a : Nat) : (e.patch a).sp = e.sp := rfl
omit G HG in
@[simp] theorem Em.patch_nc (e : Em) (a : Nat) : (e.patch a).nconsts = e.nconsts := rfl
omit G HG in
@[simp] theorem Em.patch_nl (e : Em) (a : Nat) : (e.patch a).nlocals = e.nlocals := rfl
omit G HG in
@[simp] theorem Em.patch_ni (e : Em) (a : Nat) : (e.patch a).nics = e.nics := rfl
omit G HG in
theorem ChCt.ext {e e' : Em} {L L' : List Lp} (h : ChCt e L) (hX : e.Ext e') (hs : e'.sp = e.sp)
    (hL : L'.map Lp.hd = L.map Lp.hd) : ChCt e' L' := by
  intro l' hl' t ht
  have hm : l'.hd ∈ L.map Lp.hd := hL ▸ List.mem_map_of_mem hl'
  obtain ⟨l, hl, he⟩ := List.mem_map.1 hm
  have hct : l.ct = l'.ct := congrArg Prod.snd he
  rw [hs]; exact hX.2.1 _ _ (h l hl t (hct ▸ ht))
/-! ## Calls -/

section calls
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {B : List (Nat × Nat)} {L : List Lp}
  {n : Nat} {tb : BitVec 8} (hE : pEnv x src bs s (stW n tb)) (hn : n ≤ 1000)
  {y g : Nat → BitVec 64} (hy2 : y 2 = x 2 - 416) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr)
include hE hn hy2 hy0 hy3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A nested `statement_inner(c)` at nesting `n + 1`. -/
theorem st_sti {e1 : Em} {B1 : List (Nat × Nat)} {L1 : List Lp} {ls : List Loc} (hn1 : n < 1000)
    (hy10 : y 10 = x 10) (hI : e1.Inv (B1 ++ chOpn L1 e1.sp)) (hC : ChCt e1 L1) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ stLo x n tb -∗ rtWorld -∗
      globalsInv -∗ cpVarsF fa -∗ pSt (x 10) src bs s e1 ls -∗ nestAt (x 10) (n + 1) -∗ tlAt s tb -∗
      lpAt s L1 -∗ cxX (x 10) -∗
      (∀ w g' e2 ls' L2, ⌜Clobbers y w callerSaved ∧ FKeep g g' ∧ StE e1 e2 B1 L1 L2⌝ -∗
        stLo x n tb -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ pSt (x 10) src bs s e2 ls' -∗
        nestAt (x 10) (n + 1) -∗ tlAt s tb -∗ lpAt s L2 -∗ cxX (x 10) -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&statement_inner#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := stW_ge n tb
  have hS := stW_succ n tb hn1
  have hle := stW_le n tb
  have hEy : pEnv y src bs s (stW (n + 1) tb) :=
    ⟨hy0, hy3, by rw [hy2]; bv_omega, by rw [hy2]; bv_omega, by rw [hy10]; exact hal, hals, hbs,
      hsrc1, hsrc2⟩
  unfold STI
  iintro #HS #HC #HΦ #Hb Hlo HW HG HV HP HN HTl HLp HX K
  ihave ⟨Hlo, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) (stW (n + 1) tb) (by omega) hsl).1 $$ Hlo
  iapply HS $$ %y %g %Φ %pm %fa %fn %src %bs %s %e1 %B1 %L1 %ls %(n + 1) %tb
    %⟨hEy, by omega, hI, hC⟩ HC HΦ Hb [Hs] HW HG HV [HP] [HN] HTl HLp [HX] [K Hlo]
  · rw [hy2]; iexact Hs
  · rw [hy10]; iexact HP
  · rw [hy10]; iexact HN
  · rw [hy10]; iexact HX
  iintro %w %g' %e2 %ls' %L2 %hok Hs HW HG HV HP HN HTl HLp HX
  rw [hy10, hy2]
  iapply K $$ %w %g' %e2 %ls' %L2 %hok [Hlo Hs] HW HG HV HP HN HTl HLp HX
  iapply (st_carve (x := x) (n := n) (tb := tb) (stW (n + 1) tb) (by omega) hsl).2; iframe
end calls

/-! ## The `if` statement -/

section sif
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {B : List (Nat × Nat)} {L : List Lp}
  {n : Nat} {tb : BitVec 8} (hE : pEnv x src bs s (stW n tb)) (hn : n ≤ 1000)
include hE hn

/-- `400037b8`: `if (cond) stmt [else stmt]`. -/
spec_theorem st_37b8 {v g : Nat → BitVec 64} {ls : List Loc} (R : SR3 x v)
    (hF : FKeep f g) (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB3 x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0x298#64, v, g⟩) {{ Φ }}

end sif

end SafeJIT.Sep
