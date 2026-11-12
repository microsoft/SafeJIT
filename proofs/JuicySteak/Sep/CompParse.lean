/-
The expression parser: the shared state of `primary_postfix` (`40001718`) and
`parse_prec_inner` (`40002114`), and the specification of `parse_prec_inner`.
-/
import JuicySteak.Sep.CompInc
import JuicySteak.Sep.CompConst
import JuicySteak.Sep.CompLocals
import JuicySteak.Sep.Globals
import JuicySteak.Sep.CompTok

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]
open Em

/-- The expression parser's state at the compiler `c`: the tokens, `c->fs = s`, and the
`FnState` at `s` with the emitter `e`, its constants, and the locals `ls` (`e.nlocals` slots). -/
def pSt (c src : Addr) (bs : List Byte) (s : Addr) (e : Em) (ls : List Loc) : IP :=
  iprop(cTk c src bs ∗ ptsN (c + 128#64) (.own 1) rwPerm 8 s ∗ emAt s e ∗
    (∃ cs, ⌜e.nconsts = cs.length⌝ ∗ csAt s cs e.nics) ∗ lcAt s ls e.nlocals)

/-- `c->nesting = n`. -/
abbrev nestAt (c : Addr) (n : Nat) : IP := ptsN (c + 136#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n)

/-- The native stack (in words) `parse_prec_inner` needs at nesting `n`: a `parse_prec_inner`
frame (`24` words), a `primary_postfix` frame (`20` words), and the `object_literal` and
`parse_prec` frames (`10` words) per level up to `1000`, and room for the leaves. -/
def ppW (n : Nat) : Nat := 54 * (1001 - n) + 260

/-- The facts every parser function assumes about its environment. -/
def pEnv (x : Nat → BitVec 64) (src : Addr) (bs : List Byte) (s : Addr) (w : Nat) : Prop :=
  x 0 = 0 ∧ x 3 = gpAddr ∧ (x 2).toNat % 16 = 0 ∧ 8 * w ≤ (x 2).toNat ∧ (x 10).toNat % 8 = 0 ∧
    s.toNat % 8 = 0 ∧ bs.length ≤ 2 ^ 30 ∧ 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64

/-- What an expression leaves: `e'` extends `e`, keeps the invariant with the open jumps `opn`,
and has `k` more values on the stack; `emit_pop`'s first peephole is safe unless `k = 0`. -/
def ExprOk (e e' : Em) (opn : List (Nat × Nat)) (k : Nat) : Prop :=
  e.Ext e' ∧ e'.Inv opn ∧ e'.sp = e.sp + k ∧ e'.nlocals = e.nlocals ∧ e.PS e'

/-- The continuation of `parse_prec_inner`. -/
abbrev ppiK (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) : IP :=
  iprop(∀ x' f' e', ⌜Clobbers x x' callerSaved ∧ FKeep f f' ∧ ExprOk e e' opn 1⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * ppW n)) (ppW n) -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
    pSt (x 10) src bs s e' ls -∗ nestAt (x 10) n -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

/-- The specification of `parse_prec_inner(c, prec)` (`40002114`) at nesting `n ≤ 1000`: it
parses an expression and emits code for it. -/
def PPI : IP := iprop(□ ∀ (x f : Nat → BitVec 64) (Φ : Byte → IP) (pm : Perm) (fa : Addr)
    (fn : List Byte) (src : Addr) (bs : List Byte) (s : Addr) (e : Em) (opn : List (Nat × Nat))
    (ls : List Loc) (n prec : Nat),
  ⌜pEnv x src bs s (ppW n) ∧ x 11 = BitVec.ofNat 64 prec ∧ prec ≤ 13 ∧ n ≤ 1000 ∧ e.Inv opn⌝ -∗
  □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
  slots (x 2 - BitVec.ofNat 64 (8 * ppW n)) (ppW n) -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
  pSt (x 10) src bs s e ls -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
  WP (AExpr.run ⟨&parse_prec_inner#64, x, f⟩) {{ Φ }})

instance : Persistent (PPI (G := G) (HG := HG)) := by unfold PPI; infer_instance

/-- The stack effect of loading an lvalue of kind `kd`. -/
def lvW (kd : BitVec 32) : Nat := if kd = 0#32 then 1 else if kd = 3#32 then 2 else if kd = 4#32 then 1 else 0

/-- The lvalue `primary_postfix` returns in `a0`: kind `kd` and index `i`, valid for `e`. -/
def LvOk (r : BitVec 64) (e : Em) (kd : BitVec 32) (i : Nat) : Prop :=
  r.extractLsb' 0 32 = kd ∧ r.extractLsb' 32 32 = BitVec.ofNat 32 i ∧ i < 2 ^ 16 ∧
    (kd = 0#32 ∨ kd = 1#32 ∨ kd = 2#32 ∨ kd = 3#32 ∨ kd = 4#32) ∧ (kd = 1#32 → i < e.nlocals) ∧
    (kd = 2#32 → i < 4096)

/-- The continuation of `primary_postfix`. -/
abbrev ppK (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) : IP :=
  iprop(∀ x' f' e' kd i, ⌜Clobbers x x' callerSaved ∧ FKeep f f' ∧ ExprOk e e' opn (lvW kd) ∧
      LvOk (x' 10) e' kd i⌝ -∗ □ lvPN kd i -∗
    slots (x 2 - BitVec.ofNat 64 (8 * (ppW n - 24))) (ppW n - 24) -∗ rtWorld -∗ globalsInv -∗
    cpVarsF fa -∗ pSt (x 10) src bs s e' ls -∗ nestAt (x 10) n -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

omit G HG in
theorem ppW_succ {n : Nat} (h : n ≤ 1000) : ppW (n + 1) + 54 = ppW n := by unfold ppW; omega

omit G HG in
theorem ppW_ge (n : Nat) : 260 ≤ ppW n := by unfold ppW; omega

def unA : List Byte := cMsg "unexpected '"
/-- The format at `4000e230`: `"unexpected '%.*s'"`. -/
def unF : List Byte := unA ++ 37 :: 46 :: 42 :: 115 :: [39]

omit G HG in
theorem unF_img : (postText.drop 580).take (unF.length + 1) = unF ++ [0] := by
  decide +kernel

omit G HG in
theorem unF_fmt (n b : BitVec 64) (args : List (BitVec 64)) (t : List Byte) (hb : b ≠ 0) (h0' : 0 ∉ t)
    (ht : t.length < 2 ^ 32) :
    ∃ mr, FmtS unF (n :: b :: args) [StrR.mk b .discard rwPerm t] mr ∧ mr < 2 ^ 64 := by
  have h := FmtS.lits unA (by decide) <|
    FmtS.dPS (t := 46 :: 42 :: 115 :: [39]) (n := n) (args := args) (s := StrR.mk b .discard rwPerm t)
      (r := [39]) rfl hb rfl rfl h0' <| FmtS.lit _ _ _ _ _ (by decide) (FmtS.nil _)
  refine ⟨_, h, ?_⟩
  simp [unA, cMsg]; omega

/-! ## `primary_postfix`'s body -/

/-- The registers `primary_postfix` changes: `ra`, `sp`, `s0`-`s8` and the caller-saved ones. -/
abbrev ppL : List Nat := 1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: 22 :: 23 :: 24 :: callerSaved

/-- `primary_postfix`'s body registers: `sp` is lowered by its frame and `s0 = c`. -/
def PPR (x v : Nat → BitVec 64) : Prop := Clobbers x v ppL ∧ v 2 = x 2 - 160 ∧ v 8 = x 10

/-- The callee-saved FP registers but `fs0` are kept. -/
def FB (f g : Nat → BitVec 64) : Prop := ∀ r, (r = 9 ∨ (18 ≤ r ∧ r ≤ 27)) → g r = f r

omit G HG in
theorem ppr_upd {x v : Nat → BitVec 64} {j : Nat} {w : BitVec 64} (h : PPR x v) (hj : j ∈ ppL)
    (h2 : j ≠ 2) (h8 : j ≠ 8) : PPR x (updX v j w) := by
  obtain ⟨hc, e2, e8⟩ := h
  refine ⟨clob_upd hc hj, ?_, ?_⟩ <;> simp only [updX] <;>
    (rw [if_neg (by omega)]; assumption)

omit G HG in
theorem ppr_clob {x v v' : Nat → BitVec 64} (h : PPR x v) (hc : Clobbers v v' callerSaved) : PPR x v' := by
  obtain ⟨h1, e2, e8⟩ := h
  refine ⟨h1.trans (hc.mono fun j hj => by simp only [List.mem_cons] at hj ⊢; simp [hj]), ?_, ?_⟩
  · rw [hc 2 (by decide)]; exact e2
  · rw [hc 8 (by decide)]; exact e8

omit G HG in
theorem PPR.r0 {x v : Nat → BitVec 64} (h : PPR x v) (hx0 : x 0 = 0) : v 0 = 0 :=
  (h.1 0 (by decide)).trans hx0

omit G HG in
theorem PPR.r3 {x v : Nat → BitVec 64} (h : PPR x v) (hgp : x 3 = gpAddr) : v 3 = gpAddr :=
  (h.1 3 (by decide)).trans hgp

macro "pp_tac" : tactic => `(tactic| (repeat (refine ppr_upd ?_ (by decide) (by decide) (by decide)))
  <;> first
    | assumption
    | exact ppr_clob (by assumption) (by assumption))

omit G HG in
theorem FB.keep {f g g' : Nat → BitVec 64} (h : FB f g) (h' : FKeep g g') : FB f g' :=
  fun r hr => (h' r (by omega)).trans (h r hr)

omit G HG in
theorem FB.upd {f g : Nat → BitVec 64} (h : FB f g) {j : Nat} (hj : j = 8 ∨ j = 10) (w : BitVec 64) :
    FB f (updF g j w) := fun r hr => by simp only [updF]; rw [if_neg (by omega)]; exact h r hr

omit G HG in
theorem FB.fin {f g : Nat → BitVec 64} (h : FB f g) : FKeep f (updF g 8 (f 8)) := fun r hr => by
  simp only [updF]; by_cases e : r = 8
  · subst e; simp
  · rw [if_neg e]; exact h r (by omega)

/-- `primary_postfix`'s frame at `x 2 - 160`: the `lex` buffer, the `lv` spill, two free words,
`fs0` and the saved registers. -/
abbrev ppFr (x f : Nat → BitVec 64) : IP :=
  iprop(tokW (x 2 - 160) ∗ (∃ a, sv (x 2 - 112) a) ∗ slots (x 2 - 104) 2 ∗ sv (x 2 - 88) (f 8) ∗
    sv (x 2 - 80) (x 24) ∗ sv (x 2 - 72) (x 23) ∗ sv (x 2 - 64) (x 22) ∗ sv (x 2 - 56) (x 21) ∗
    sv (x 2 - 48) (x 20) ∗ sv (x 2 - 40) (x 19) ∗ sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗
    sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1))

omit HG in
theorem pp_unframe (s : Addr) : slots (s - 160) 20 ⊢
    tokW (s - 160) ∗ (∃ a, sv (s - 112) a) ∗ slots (s - 104) 2 ∗ (∃ a, sv (s - 88) a) ∗
      (∃ a, sv (s - 80) a) ∗ (∃ a, sv (s - 72) a) ∗ (∃ a, sv (s - 64) a) ∗ (∃ a, sv (s - 56) a) ∗
      (∃ a, sv (s - 48) a) ∗ (∃ a, sv (s - 40) a) ∗ (∃ a, sv (s - 32) a) ∗ (∃ a, sv (s - 24) a) ∗
      (∃ a, sv (s - 16) a) ∗ (∃ a, sv (s - 8) a) := by
  iintro H
  ihave ⟨H6, H⟩ := (slots_split (a := s - 160) (b := s - 112) 6 14 (by bv_omega)).1 $$ H
  ihave H6 := (slots_tokW _).1 $$ H6
  iframe H6
  ihave ⟨H1, H⟩ := (slots_split (a := s - 112) (b := s - 104) 1 13 (by bv_omega)).1 $$ H
  ihave ⟨H2, H⟩ := (slots_split (a := s - 104) (b := s - 88) 2 11 (by bv_omega)).1 $$ H
  ihave ⟨H3, H⟩ := (slots_split (a := s - 88) (b := s - 80) 1 10 (by bv_omega)).1 $$ H
  ihave ⟨H4, H⟩ := (slots_split (a := s - 80) (b := s - 72) 1 9 (by bv_omega)).1 $$ H
  iframe H2
  simp only [slots]
  rw [show s - 72 + 8 = s - 64 by bv_omega, show s - 64 + 8 = s - 56 by bv_omega,
    show s - 56 + 8 = s - 48 by bv_omega, show s - 48 + 8 = s - 40 by bv_omega,
    show s - 40 + 8 = s - 32 by bv_omega, show s - 32 + 8 = s - 24 by bv_omega,
    show s - 24 + 8 = s - 16 by bv_omega, show s - 16 + 8 = s - 8 by bv_omega]
  ihave ⟨H1, -⟩ := H1
  ihave ⟨H3, -⟩ := H3
  ihave ⟨H4, -⟩ := H4
  ihave ⟨A0, A1, A2, A3, A4, A5, A6, A7, A8, -⟩ := H
  iframe

omit HG in
theorem pp_frame (s : Addr) (a l b c d e g h i j k : BitVec 64) :
    tokW (s - 160) ∗ (∃ a, sv (s - 112) a) ∗ slots (s - 104) 2 ∗ sv (s - 88) a ∗
      sv (s - 80) l ∗ sv (s - 72) b ∗ sv (s - 64) c ∗ sv (s - 56) d ∗ sv (s - 48) e ∗
      sv (s - 40) g ∗ sv (s - 32) h ∗ sv (s - 24) i ∗ sv (s - 16) j ∗ sv (s - 8) k ⊢
    slots (s - 160) 20 := by
  iintro ⟨H6, ⟨%a1, H1⟩, H2, H3, H4, A0, A1, A2, A3, A4, A5, A6, A7, A8⟩
  iapply (slots_split (a := s - 160) (b := s - 112) 6 14 (by bv_omega)).2
  isplitl [H6]; · iapply (slots_tokW _).2; iexact H6
  iapply (slots_split (a := s - 112) (b := s - 104) 1 13 (by bv_omega)).2
  isplitl [H1]; · simp only [slots]; isplitl [H1]; · iexists _; iexact H1
                  iempintro
  iapply (slots_split (a := s - 104) (b := s - 88) 2 11 (by bv_omega)).2
  iframe H2
  iapply (slots_split (a := s - 88) (b := s - 80) 1 10 (by bv_omega)).2
  isplitl [H3]; · simp only [slots]; isplitl [H3]; · iexists _; iexact H3
                  iempintro
  iapply (slots_split (a := s - 80) (b := s - 72) 1 9 (by bv_omega)).2
  isplitl [H4]; · simp only [slots]; isplitl [H4]; · iexists _; iexact H4
                  iempintro
  simp only [slots]
  rw [show s - 72 + 8 = s - 64 by bv_omega, show s - 64 + 8 = s - 56 by bv_omega,
    show s - 56 + 8 = s - 48 by bv_omega, show s - 48 + 8 = s - 40 by bv_omega,
    show s - 40 + 8 = s - 32 by bv_omega, show s - 32 + 8 = s - 24 by bv_omega,
    show s - 24 + 8 = s - 16 by bv_omega, show s - 16 + 8 = s - 8 by bv_omega]
  isplitl [A0]; · iexists _; iexact A0
  isplitl [A1]; · iexists _; iexact A1
  isplitl [A2]; · iexists _; iexact A2
  isplitl [A3]; · iexists _; iexact A3
  isplitl [A4]; · iexists _; iexact A4
  isplitl [A5]; · iexists _; iexact A5
  isplitl [A6]; · iexists _; iexact A6
  isplitl [A7]; · iexists _; iexact A7
  isplitl [A8]; · iexists _; iexact A8
  iempintro

/-- The stack below `primary_postfix`'s frame. -/
abbrev ppLo (x : Nat → BitVec 64) (n : Nat) : IP :=
  slots (x 2 - BitVec.ofNat 64 (8 * (ppW n - 24))) (ppW n - 44)

omit G HG in
theorem ppW_le (n : Nat) : ppW n ≤ 54 * 1001 + 260 := by unfold ppW; omega

omit HG in
/-- Carve `k` words for a callee off the top of the stack below the frame. -/
theorem pp_carve {x : Nat → BitVec 64} {n : Nat} (k : Nat) (hk : k ≤ 216)
    (_hs : 8 * (ppW n - 24) ≤ (x 2).toNat) :
    ppLo x n ⊣⊢ slots (x 2 - BitVec.ofNat 64 (8 * (ppW n - 24))) (ppW n - 44 - k) ∗
      slots (x 2 - 160 - BitVec.ofNat 64 (8 * k)) k := by
  have h1 := ppW_ge n
  have h2 := ppW_le n
  exact slots_split_top k (by omega) (by bv_omega)

omit HG in
theorem pp_lo_frame {x : Nat → BitVec 64} {n : Nat} (_hs : 8 * (ppW n - 24) ≤ (x 2).toNat) :
    ⊢ ppLo x n -∗ slots (x 2 - 160) 20 -∗
      slots (x 2 - BitVec.ofNat 64 (8 * (ppW n - 24))) (ppW n - 24) := by
  have h1 := ppW_ge n
  have h2 := ppW_le n
  exact slots_join _ _ _ (by bv_omega) (by omega)

/-- The resources `primary_postfix` holds in its body (besides the parser state). -/
abbrev ppBd (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) : IP :=
  iprop(ppLo x n ∗ ppFr x f ∗ rtWorld ∗ globalsInv ∗ cpVarsF fa ∗ nestAt (x 10) n ∗
    ppK x f Φ fa src bs s e opn ls n)

section pp
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * (ppW n - 24) ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0) (hals : s.toNat % 8 = 0)
  (hbs : bs.length ≤ 2 ^ 30) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hn : n ≤ 1000)
include hx0 hgp hsp hsl hal hals hbs hsrc hn

set_option maxHeartbeats 16000000 in
/-- `400017c8`: return the lvalue in `s2`. -/
theorem pp_ret {v g : Nat → BitVec 64} {e' : Em} {kd : BitVec 32} {i : Nat} (R : PPR x v) (hF : FB f g)
    (hok : ExprOk e e' opn (lvW kd)) (hlv : LvOk (v 18) e' kd i) :
    ⊢ textCode -∗ □ lvPN kd i -∗ ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e' ls -∗
      WP (AExpr.run ⟨&primary_postfix+0xc0#64, v, g⟩) {{ Φ }} := by
  obtain ⟨hR, h2, h8⟩ := R
  iintro #Hc #HPN ⟨Hlo, ⟨H6, H1, H2, S88, S80, S72, S64, S56, S48, S40, S32, S24, S16, S8⟩, HW, HG, HV, HN, K⟩ HP
  sl_step Hc with S8
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S16
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S24
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S40
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S48
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S56
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S64
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S72
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S80
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S88
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc with S32
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hC : Clobbers x w callerSaved := by
    have hA : Clobbers x w ppL := by rw [← hw]; eclobu hR
    refine clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix
      (clob_fix (clob_fix hA ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;> rw [← hw] <;> sl_simp
    rw [h2]; bv_omega
  iapply K $$ %w %(updF g 8 (f 8)) %e' %kd %i %⟨hC, hF.fin, hok, by rw [← hw]; sl_simp; exact hlv⟩ HPN
    [Hlo H6 H1 H2 S88 S80 S72 S64 S56 S48 S40 S32 S24 S16 S8] HW HG HV HP HN
  have h1 := ppW_ge n
  iapply pp_lo_frame hsl $$ Hlo
  iapply pp_frame $$ [H6 H1 H2 S88 S80 S72 S64 S56 S48 S40 S32 S24 S16 S8]
  iframe

set_option maxHeartbeats 4000000 in
/-- `syntax_error(s)` from the body, with the literal `s` at offset `j` of the read-only data. -/
theorem pp_se_lit {v g : Nat → BitVec 64} (j : Nat) (sm : List Byte) (h2 : v 2 = x 2 - 160)
    (hv0 : v 0 = 0) (hv3 : v 3 = gpAddr) (h10 : v 10 = &_etext#64 + BitVec.ofNat 64 j)
    (h : (postText.drop j).take (sm.length + 1) = sm ++ [0]) (hj : j ≤ postTextLen) (h0 : 0 ∉ sm)
    (h37 : 37 ∉ sm) (hs : sm.length < 2 ^ 64) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ ppLo x n -∗ rtWorld -∗
      WP (AExpr.run ⟨&syntax_error#64, v, g⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  iintro #HC #HΦ HV Hlo HW
  ihave ⟨-, Hs⟩ := (pp_carve 180 (by omega) hsl).1 $$ Hlo
  iapply syntax_error_lit (x := v) (pm := pm) (fa := fa) (fn := fn) j sm hv0 hv3
    (by rw [h2]; bv_omega) (by rw [h2]; bv_omega) h10 h hj h0 h37 hs $$ HC HV [Hs] HW HΦ
  rw [h2, show x 2 - 160 - BitVec.ofNat 64 (8 * 180) = x 2 - 160 - 1440 by rfl]; iexact Hs

set_option maxHeartbeats 4000000 in
/-- `syntax_error("unexpected '%.*s'", len, start)` from the body. -/
theorem pp_se_un {v g : Nat → BitVec 64} {off : Nat} (h2 : v 2 = x 2 - 160)
    (hv0 : v 0 = 0) (hv3 : v 3 = gpAddr) (h10 : v 10 = &_etext#64 + BitVec.ofNat 64 580)
    (h12 : v 12 = src + BitVec.ofNat 64 off) (hoff : off ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ cpVarsF fa -∗ ppLo x n -∗
      rtWorld -∗ WP (AExpr.run ⟨&syntax_error#64, v, g⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  iintro #HC #HΦ #Hb HV Hlo HW
  ihave #HR := cCtx_rt $$ HC
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  ihave #HM := roImg_str (pm := pm) 580 _ unF_img (by unfold postTextLen; omega) $$ HI
  ihave #Hd := cstr_dropQ off hoff $$ Hb
  ihave ⟨%h0d, #Hdb⟩ := (show cstrQ (src + BitVec.ofNat 64 off) .discard rwPerm (bs.drop off) ⊢
    iprop(⌜0 ∉ bs.drop off⌝ ∗ bytesQ (src + BitVec.ofNat 64 off) .discard rwPerm
      (bs.drop off ++ [0])) from .rfl) $$ Hd
  ihave ⟨-, Hs⟩ := (pp_carve 180 (by omega) hsl).1 $$ Hlo
  iapply syntax_error_spec (x := v) (pm := pm) (pf := pm) (dqf := .discard) (fs := unF)
    (ss := [StrR.mk (v 12) .discard rwPerm (bs.drop off)]) hv0 hv3
    (by rw [h2]; bv_omega) (by rw [h2]; bv_omega) hpm (by decide +kernel) (by decide)
    (unF_fmt _ _ _ _ (by rw [h12]; exact src_off_ne hsrc (by omega)) h0d (by simp; omega))
    $$ HC HV [Hs] HW [HM] [] HΦ
  · rw [h2, show x 2 - 160 - BitVec.ofNat 64 (8 * 180) = x 2 - 160 - 1440 by rfl]; iexact Hs
  · rw [h10]; iexact HM
  · simp only [strsAt]; rw [h12]
    isplitl []; · iexact Hdb
    iempintro

set_option maxHeartbeats 4000000 in
/-- `syntax_error("expected '%s' but got '%.*s'", sm, len, start)` from the body, with the
literal `sm` at offset `j`. -/
theorem pp_se_ex {v g : Nat → BitVec 64} {off : Nat} (j : Nat) (sm : List Byte) (h2 : v 2 = x 2 - 160)
    (hv0 : v 0 = 0) (hv3 : v 3 = gpAddr) (h10 : v 10 = &_etext#64 + BitVec.ofNat 64 388)
    (h11 : v 11 = &_etext#64 + BitVec.ofNat 64 j)
    (h : (postText.drop j).take (sm.length + 1) = sm ++ [0]) (hj : j ≤ postTextLen) (h0 : 0 ∉ sm)
    (hsm : sm.length < 2 ^ 32)
    (h13 : v 13 = src + BitVec.ofNat 64 off) (hoff : off ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ cpVarsF fa -∗ ppLo x n -∗
      rtWorld -∗ WP (AExpr.run ⟨&syntax_error#64, v, g⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  iintro #HC #HΦ #Hb HV Hlo HW
  ihave #HR := cCtx_rt $$ HC
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  ihave #HM := roImg_str (pm := pm) 388 _ exF_img (by unfold postTextLen; omega) $$ HI
  ihave #HA := roImg_str (pm := pm) j _ h hj $$ HI
  ihave #Hd := cstr_dropQ off hoff $$ Hb
  ihave ⟨%h0d, #Hdb⟩ := (show cstrQ (src + BitVec.ofNat 64 off) .discard rwPerm (bs.drop off) ⊢
    iprop(⌜0 ∉ bs.drop off⌝ ∗ bytesQ (src + BitVec.ofNat 64 off) .discard rwPerm
      (bs.drop off ++ [0])) from .rfl) $$ Hd
  ihave ⟨-, Hs⟩ := (pp_carve 180 (by omega) hsl).1 $$ Hlo
  iapply syntax_error_spec (x := v) (pm := pm) (pf := pm) (dqf := .discard) (fs := exF)
    (ss := [StrR.mk (v 11) .discard pm sm, StrR.mk (v 13) .discard rwPerm (bs.drop off)]) hv0 hv3
    (by rw [h2]; bv_omega) (by rw [h2]; bv_omega) hpm (by decide +kernel) (by decide)
    (exF_fmt _ _ _ _ pm hpm sm _ (by rw [h11]; unfold postTextLen at hj; bv_omega) (by rw [h13]; exact src_off_ne hsrc (by omega))
      h0 h0d hsm (by simp; omega)) $$ HC HV [Hs] HW [HM] [] HΦ
  · rw [h2, show x 2 - 160 - BitVec.ofNat 64 (8 * 180) = x 2 - 160 - 1440 by rfl]; iexact Hs
  · rw [h10]; iexact HM
  · simp only [strsAt]; rw [h11, h13]
    isplitl []; · iexact HA
    isplitl []; · iexact Hdb
    iempintro

end pp

end JuicySteak.Sep
