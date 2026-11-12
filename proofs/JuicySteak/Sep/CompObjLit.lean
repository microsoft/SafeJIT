/-
`parse_prec(c, prec)` (`40002e84`) and `object_literal(c)` (`40002ed4`): `{k: v, ...}` after its `{`.
-/
import JuicySteak.Sep.CompPPLoop
import JuicySteak.Sep.CompTokIs

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]
open Em

omit G HG in
theorem nest_slt {n : Nat} (h : n < 1000) : (1000#64).slt (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
    (BitVec.signExtend 64 (BitVec.ofNat 32 n) + 1#64))) = false := by
  have k : ∀ b : BitVec 32, b < 1000#32 → (1000#64).slt (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 b + 1#64))) = false := by
    intro b; bv_decide
  exact k _ (by rw [BitVec.lt_def]; simp; omega)

/-- The continuation of `parse_prec` with `wd` words of stack. -/
abbrev ppwK (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n wd : Nat) : IP :=
  iprop(∀ x' f' e', ⌜Clobbers x x' callerSaved ∧ FKeep f f' ∧ ExprOk e e' opn 1⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * wd)) wd -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
    pSt (x 10) src bs s e' ls -∗ nestAt (x 10) n -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `parse_prec(c, prec)` (`40002b9c`) at nesting `n ≤ 1000`: it parses an expression at
nesting `n + 1` and emits code for it, or fails with "nesting too deep"; it needs `wd` words of
stack, `ppW (n + 1)` for `parse_prec_inner` and its own frame. -/
theorem pp_wrap_gen {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)}
    {ls : List Loc} {n prec wd : Nat} (hwd : ppW (n + 1) + 2 ≤ wd)
    (hE : pEnv x src bs s wd) (h11 : x 11 = BitVec.ofNat 64 prec) (hp : prec ≤ 13) (hn : n ≤ 1000)
    (hI : e.Inv opn) :
    ⊢ □ PPI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      slots (x 2 - BitVec.ofNat 64 (8 * wd)) wd -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
      pSt (x 10) src bs s e ls -∗ nestAt (x 10) n -∗ ppwK x f Φ fa src bs s e opn ls n wd -∗
      WP (AExpr.run ⟨&parse_prec#64, x, f⟩) {{ Φ }} := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := ppW_ge (n + 1)
  unfold PPI
  iintro #HPI #HC #HΦ #Hb HS HW HG HV HP HN K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨Hlo, HF⟩ := (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * wd)) (b := x 2 - 16)
    (k := wd) 2 (by omega) (by bv_omega)).1 $$ HS
  ihave ⟨⟨%a0, S0⟩, ⟨%a1, S1⟩⟩ := (slots_two _).1 $$ HF
  sl_step Hc with HN
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_cases hb
  · -- nesting too deep
    have hn' : n = 1000 := by
      apply Classical.byContradiction; intro hc
      rw [nest_slt (by omega)] at hb; exact absurd hb (by decide)
    subst hn'
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs w hw
    have w2 : w 2 = x 2 - 16 := by rw [← hw]; sl_simp; bv_omega
    ihave ⟨-, Hs⟩ := (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * wd))
      (b := x 2 - 16 - 1440) (k := wd - 2) 180 (by omega) (by bv_omega)).1 $$ Hlo
    iapply syntax_error_lit (x := w) (pm := pm) (fa := fa) (fn := fn) 500 _
      (by rw [← hw]; sl_simp; try exact hx0) (by rw [← hw]; sl_simp; exact hgp)
      (by rw [w2]; bv_omega) (by rw [w2]; bv_omega)
      (by rw [← hw]; sl_simp; try rfl) nest_img (by unfold postTextLen; omega) (by decide) (by decide) (by decide) $$ HC HV [Hs] HW HΦ
    rw [w2]; iexact Hs
  · have hn1 : n < 1000 := by
      apply Classical.byContradiction; intro hc
      have : n = 1000 := by omega
      subst this; exact hb (by decide)
    sl_step Hc
    sl_regs y hy
    have yA : Clobbers x y (1 :: 2 :: 8 :: callerSaved) := by
      rw [← hy]; eclobu (fun _ _ => rfl : Clobbers x x (1 :: 2 :: 8 :: callerSaved))
    have y2 : y 2 = x 2 - 16 := by rw [← hy]; sl_simp; bv_omega
    have y10 : y 10 = x 10 := by rw [← hy]; sl_simp
    have hW := ppW_succ (n := n) (by omega)
    have hE : pEnv y src bs s (ppW (n + 1)) :=
      ⟨by rw [yA 0 (by decide)]; exact hx0, by rw [yA 3 (by decide)]; exact hgp,
        by rw [y2]; bv_omega, by rw [y2]; bv_omega, by rw [y10]; exact hal, hals, hbs, hsrc1, hsrc2⟩
    ihave ⟨Hlo, Hs⟩ := (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * wd))
      (b := y 2 - BitVec.ofNat 64 (8 * ppW (n + 1))) (k := wd - 2) (ppW (n + 1)) (by omega)
      (by rw [y2]; bv_omega)).1 $$ Hlo
    iapply HPI $$ %y %f %Φ %pm %fa %fn %src %bs %s %e %opn %ls %(n + 1) %prec
      %⟨hE, by rw [← hy]; sl_simp; exact h11, hp, by omega, hI⟩ HC HΦ Hb [Hs] HW HG HV [HP] [HN] [K S0 S1 Hlo]
    · iexact Hs
    · rw [y10]; iexact HP
    · rw [y10]; simp only [nestAt]; rw [← nest_inc hn1]; iexact HN
    simp only [ppiK]
    rw [show y 1 &&& 18446744073709551614#64 = &parse_prec+0x28#64 by rw [← hy]; sl_simp, y2, y10]
    iintro %x' %f' %e' %⟨hx', hf', hok⟩ Hs HW HG HV HP HN
    have xA : Clobbers x x' (1 :: 2 :: 8 :: callerSaved) := cl_ext yA hx' (by decide)
    have x8 : x' 8 = x 10 := by rw [hx' 8 (by decide)]; rw [← hy]; sl_simp
    have x2 : x' 2 = x 2 - 16 := by rw [hx' 2 (by decide)]; exact y2
    sl_step Hc with HN
    all_goals try (rw [x8]; bv_omega)
    sl_step Hc
    all_goals try (rw [x2]; bv_omega)
    sl_step Hc
    sl_step Hc
    all_goals try (rw [x8]; bv_omega)
    sl_step Hc
    all_goals try (rw [x2]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_regs z hz
    have zA : Clobbers x z callerSaved := by
      intro j hj
      rw [← hz]
      rcases (by omega : j = 1 ∨ j = 2 ∨ j = 8 ∨ (j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 8)) with h | h | h | ⟨h1, h2, h8⟩
      · subst h; sl_simp
      · subst h; sl_simp; rw [x2]; bv_omega
      · subst h; sl_simp
      · have h15 : j ≠ 15 := fun h => hj (by subst h; decide)
        simp only [updX, h1, h2, h8, h15, false_and, if_false]
        exact xA j (by simp [List.mem_cons, h1, h2, h8, hj])
    ihave HN : nestAt (x 10) n $$ [HN]
    · simp only [nestAt]; rw [← nest_dec hn1]; iexact HN
    ihave Hlo := (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * wd))
      (b := x 2 - 16 - BitVec.ofNat 64 (8 * ppW (n + 1))) (k := wd - 2) (ppW (n + 1)) (by omega)
      (by bv_omega)).2 $$ [Hlo Hs]
    · isplitl [Hlo]; iexact Hlo; iexact Hs
    ihave HF := (slots_two (x 2 - 16)).2 $$ [S0 S1]
    · isplitl [S0]; iexists _; iexact S0; iexists _; iexact S1
    ihave HS := (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * wd)) (b := x 2 - 16)
      (k := wd) 2 (by omega) (by bv_omega)).2 $$ [Hlo HF]
    · isplitl [Hlo]; iexact Hlo; iexact HF
    iapply K $$ %z %f' %e' %⟨zA, hf', hok⟩ HS HW HG HV HP HN


/-! ## `object_literal` -/

/-- `object_literal`'s clobbered registers before it restores the callee-saved ones. -/
abbrev olL : List Nat := 1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: 22 :: callerSaved

/-- The registers in `object_literal`'s loop: `s0 = c`, `s6 = &c->cur`, `s4 = TK_STR` and
`s2`, `s3`, `s5` the high part of the read-only strings. -/
def OLR (x v : Nat → BitVec 64) : Prop :=
  Clobbers x v olL ∧ v 2 = x 2 - 64 ∧ v 8 = x 10 ∧ v 22 = x 10 + 32#64 ∧ v 18 = 0x4000f000#64 ∧
    v 19 = 0x4000f000#64 ∧ v 20 = 2#64 ∧ v 21 = 0x4000f000#64

omit G HG in
theorem OLR.r0 {x v : Nat → BitVec 64} (h : OLR x v) (hx0 : x 0 = 0) : v 0 = 0 :=
  (h.1 0 (by decide)).trans hx0

omit G HG in
theorem OLR.r3 {x v : Nat → BitVec 64} (h : OLR x v) (hgp : x 3 = gpAddr) : v 3 = gpAddr :=
  (h.1 3 (by decide)).trans hgp

omit G HG in
theorem olr_cl {x v w : Nat → BitVec 64} {L : List Nat} (h : OLR x v) (hc : Clobbers v w L)
    (hL : ∀ j ∈ L, j ∈ olL ∧ j ≠ 2 ∧ j ≠ 8 ∧ j ≠ 18 ∧ j ≠ 19 ∧ j ≠ 20 ∧ j ≠ 21 ∧ j ≠ 22) :
    OLR x w := by
  obtain ⟨h1, e2, e8, e22, e18, e19, e20, e21⟩ := h
  refine ⟨fun k hk => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc k (fun hk' => hk (hL k hk').1)]; exact h1 k hk
  · rw [hc 2 (fun h' => (hL 2 h').2.1 rfl)]; exact e2
  · rw [hc 8 (fun h' => (hL 8 h').2.2.1 rfl)]; exact e8
  · rw [hc 22 (fun h' => (hL 22 h').2.2.2.2.2.2.2 rfl)]; exact e22
  · rw [hc 18 (fun h' => (hL 18 h').2.2.2.1 rfl)]; exact e18
  · rw [hc 19 (fun h' => (hL 19 h').2.2.2.2.1 rfl)]; exact e19
  · rw [hc 20 (fun h' => (hL 20 h').2.2.2.2.2.1 rfl)]; exact e20
  · rw [hc 21 (fun h' => (hL 21 h').2.2.2.2.2.2.1 rfl)]; exact e21

/-- The stack below `object_literal`'s frame: `parse_prec`'s and the other callees'. -/
abbrev olLo (x : Nat → BitVec 64) (n : Nat) : IP :=
  slots (x 2 - BitVec.ofNat 64 (8 * (ppW (n + 1) + 10))) (ppW (n + 1) + 2)

/-- `object_literal`'s frame: the saved `s6, s5, s4, s3, s2, s1, s0, ra`. -/
abbrev olFr (x : Nat → BitVec 64) : IP :=
  iprop(sv (x 2 - 64) (x 22) ∗ sv (x 2 - 56) (x 21) ∗ sv (x 2 - 48) (x 20) ∗ sv (x 2 - 40) (x 19) ∗
    sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1))

/-- What `object_literal` keeps for its return. -/
abbrev olBd (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) : IP :=
  iprop(olLo x n ∗ olFr x ∗ rtWorld ∗ globalsInv ∗ cpVarsF fa ∗ nestAt (x 10) n ∗
    ppwK x f Φ fa src bs s e opn ls n (ppW (n + 1) + 10))

/-- The loop head `40002f18` (the Löb hypothesis). -/
abbrev olLH (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) : IP :=
  iprop(∀ v g e', ⌜OLR x v ∧ FKeep f g ∧ ExprOk e e' opn 1⌝ -∗ olBd x f Φ fa src bs s e opn ls n -∗
    pSt (x 10) src bs s e' ls -∗ WP (AExpr.run ⟨&object_literal+0x44#64, v, g⟩) {{ Φ }})

omit HG in
theorem ol_unframe (s : Addr) : slots (s - 64) 8 ⊢
    (∃ a, sv (s - 64) a) ∗ (∃ a, sv (s - 56) a) ∗ (∃ a, sv (s - 48) a) ∗ (∃ a, sv (s - 40) a) ∗
      (∃ a, sv (s - 32) a) ∗ (∃ a, sv (s - 24) a) ∗ (∃ a, sv (s - 16) a) ∗ (∃ a, sv (s - 8) a) := by
  simp only [slots]
  rw [show s - 64 + 8 = s - 56 by bv_omega, show s - 56 + 8 = s - 48 by bv_omega,
    show s - 48 + 8 = s - 40 by bv_omega, show s - 40 + 8 = s - 32 by bv_omega,
    show s - 32 + 8 = s - 24 by bv_omega, show s - 24 + 8 = s - 16 by bv_omega,
    show s - 16 + 8 = s - 8 by bv_omega]
  iintro ⟨H0, H1, H2, H3, H4, H5, H6, H7, -⟩
  iframe

omit HG in
theorem ol_frame (x : Nat → BitVec 64) : olFr x ⊢ slots (x 2 - 64) 8 := by
  simp only [slots]
  rw [show x 2 - 64 + 8 = x 2 - 56 by bv_omega, show x 2 - 56 + 8 = x 2 - 48 by bv_omega,
    show x 2 - 48 + 8 = x 2 - 40 by bv_omega, show x 2 - 40 + 8 = x 2 - 32 by bv_omega,
    show x 2 - 32 + 8 = x 2 - 24 by bv_omega, show x 2 - 24 + 8 = x 2 - 16 by bv_omega,
    show x 2 - 16 + 8 = x 2 - 8 by bv_omega]
  iintro ⟨H0, H1, H2, H3, H4, H5, H6, H7⟩
  isplitl [H0]; · iexists _; iexact H0
  isplitl [H1]; · iexists _; iexact H1
  isplitl [H2]; · iexists _; iexact H2
  isplitl [H3]; · iexists _; iexact H3
  isplitl [H4]; · iexists _; iexact H4
  isplitl [H5]; · iexists _; iexact H5
  isplitl [H6]; · iexists _; iexact H6
  isplitl [H7]; · iexists _; iexact H7
  iempintro

omit HG in
theorem ol_whole {x : Nat → BitVec 64} {n : Nat} :
    slots (x 2 - BitVec.ofNat 64 (8 * (ppW (n + 1) + 10))) (ppW (n + 1) + 10) ⊣⊢
      olLo x n ∗ slots (x 2 - 64) 8 := by
  have h1 := ppW_ge (n + 1)
  have h2 := ppW_le (n + 1)
  have h := slots_split (a := x 2 - BitVec.ofNat 64 (8 * (ppW (n + 1) + 10))) (b := x 2 - 64)
    (ppW (n + 1) + 2) 8 (by bv_omega)
  rwa [show ppW (n + 1) + 2 + 8 = ppW (n + 1) + 10 by omega] at h

omit HG in
/-- Carve `k` words for a callee off the top of the stack below the frame. -/
theorem ol_carve {x : Nat → BitVec 64} {n : Nat} (k : Nat) (hk : k ≤ 260) :
    olLo x n ⊣⊢ slots (x 2 - BitVec.ofNat 64 (8 * (ppW (n + 1) + 10))) (ppW (n + 1) + 2 - k) ∗
      slots (x 2 - 64 - BitVec.ofNat 64 (8 * k)) k := by
  have h1 := ppW_ge (n + 1)
  have h2 := ppW_le (n + 1)
  exact slots_split_top k (by omega) (by bv_omega)

omit G HG in
theorem ol_colon_img : (postText.drop 732).take ((cMsg ":").length + 1) = cMsg ":" ++ [0] := by
  decide +kernel

omit G HG in
theorem ol_rbrace_img : (postText.drop 780).take ((cMsg "}").length + 1) = cMsg "}" ++ [0] := by
  decide +kernel

omit G HG in
theorem ol_nul_img : (postText.drop 740).take
    ((cMsg "property name contains a NUL character").length + 1) =
    cMsg "property name contains a NUL character" ++ [0] := by
  decide +kernel

omit G HG in
theorem ol_lo32 (a : BitVec 32) : BitVec.extractLsb' 0 32 (BitVec.setWidth 64 a) = a := by
  bv_decide

omit G HG in
theorem ol_kind2 {k : BitVec 32}
    (h : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (k.setWidth 64)) = 2#64) : k = 2#32 := by
  bv_decide

section ol
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * (ppW (n + 1) + 10) ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0) (hals : s.toNat % 8 = 0)
  (hbs : bs.length ≤ 2 ^ 30) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hn : n ≤ 1000)
include hx0 hgp hsp hsl hal hals hbs hsrc hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_op(c, op)` from `object_literal`. -/
theorem ol_eop {y g : Nat → BitVec 64} {e1 : Em} {op : Nat}
    (hy2 : y 2 = x 2 - 64) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy10 : y 10 = x 10)
    (h11 : y 11 = BitVec.ofNat 64 op) (hop : op < 256) (hpo : cPops op ≤ e1.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ olLo x n -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e1 -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧ e1.sp - cPops op + cPushes op ≤ 30000⌝ -∗ olLo x n -∗
        rtWorld -∗ cpVarsF fa -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗
        emAt s (e1.emitOpEffect op (cPops op) (cPushes op)) -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&emit_op#64, y, g⟩) {{ Φ }} := by
  have h1 := ppW_ge (n + 1)
  iintro #HC #HΦ HV Hlo HW Hfs HE K
  ihave ⟨Hlo, Hs⟩ := (ol_carve 190 (by omega)).1 $$ Hlo
  iapply emit_op_spec (x := y) (f := g) hy0 hy3 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    (by rw [hy10]; exact hal) hals h11 hop hpo $$ HC HΦ HV [Hs] HW [Hfs] HE [K Hlo]
  · rw [hy2]; iexact Hs
  · rw [hy10]; iexact Hfs
  iintro %hb %y' %hc Hs HW HV Hfs HE
  iapply K $$ %y' %⟨hc, hb⟩ [Hlo Hs] HW HV [Hfs] HE
  · iapply (ol_carve 190 (by omega)).2; iframe Hlo; rw [← hy2]; iexact Hs
  · rw [← hy10]; iexact Hfs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_prop(c, op, nm)` from `object_literal`. -/
theorem ol_eprop {y g : Nat → BitVec 64} {e1 : Em} {nm op : Nat}
    (hy2 : y 2 = x 2 - 64) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy10 : y 10 = x 10)
    (h11 : y 11 = BitVec.ofNat 64 op) (h12 : y 12 = BitVec.ofNat 64 nm) (hop : op < 256)
    (hpo : cPops op ≤ e1.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ propName nm -∗ cpVarsF fa -∗ olLo x n -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e1 -∗ icTab s e1.nics -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧ e1.sp - cPops op + cPushes op ≤ 30000⌝ -∗ olLo x n -∗
        rtWorld -∗ cpVarsF fa -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ icTab s (e1.nics + 1) -∗
        emAt s ({ e1 with nics := e1.nics + 1 }.emitIns op (cPops op) (cPushes op) (Em.u16b e1.nics)) -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&emit_prop#64, y, g⟩) {{ Φ }} := by
  have h1 := ppW_ge (n + 1)
  iintro #HC #HΦ #Hnm HV Hlo HW Hfs HE Hic K
  ihave ⟨Hlo, Hs⟩ := (ol_carve 198 (by omega)).1 $$ Hlo
  iapply emit_prop_spec (x := y) (f := g) (op := op) (nm := nm) hy0 hy3 (by rw [hy2]; bv_omega)
    (by rw [hy2]; bv_omega) (by rw [hy10]; exact hal) hals h11 h12 hop hpo
    $$ HC HΦ Hnm HV [Hs] HW [Hfs] HE Hic [K Hlo]
  · rw [hy2]; iexact Hs
  · rw [hy10]; iexact Hfs
  iintro %y' %hc %hb Hs HW HV Hfs Hic HE
  iapply K $$ %y' %⟨hc, hb⟩ [Hlo Hs] HW HV [Hfs] Hic HE
  · iapply (ol_carve 198 (by omega)).2; iframe Hlo; rw [← hy2]; iexact Hs
  · rw [← hy10]; iexact Hfs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `accept(c, s)` with `s` in the read-only image, from `object_literal`. -/
theorem ol_acc {y g : Nat → BitVec 64} (j : Nat) (str : List Byte)
    (himg : (postText.drop j).take (str.length + 1) = str ++ [0]) (hj : j ≤ postTextLen) (h0 : 0 ∉ str)
    (hy2 : y 2 = x 2 - 64) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy10 : y 10 = x 10)
    (h11 : y 11 = &_etext#64 + BitVec.ofNat 64 j) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ olLo x n -∗ rtWorld -∗ cpVarsF fa -∗
      cTk (x 10) src bs -∗
      (∀ w g', ⌜Clobbers y w callerSaved ∧ FKeep g g'⌝ -∗ olLo x n -∗ rtWorld -∗ cpVarsF fa -∗
        cTk (x 10) src bs -∗ WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&accept#64, y, g⟩) {{ Φ }} := by
  have h1 := ppW_ge (n + 1)
  iintro #HC #HΦ #Hb Hlo HW HV HT K
  ihave #HR := cCtx_rt $$ HC
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  ihave #HM := roImg_str (pm := pm) j _ himg hj $$ HI
  ihave #HQ : cstrQ (y 11) .discard pm str $$ []
  · rw [h11]; unfold cstrQ; isplitl; · ipureintro; exact h0
    iexact HM
  ihave ⟨Hlo, Hs⟩ := (ol_carve 202 (by omega)).1 $$ Hlo
  iapply accept_spec (x := y) (f := g) (p := pm) (s := str) hy0 hy3 (by rw [hy2]; bv_omega)
    (by rw [hy2]; bv_omega) (by rw [hy10]; exact hal) hbs hpm $$ HC HΦ Hb HQ [K Hlo] [Hs] HW HV [HT]
  · iintro %w %g' %hc Hs HW HV HT
    iapply K $$ %w %g' %hc [Hlo Hs] HW HV [HT]
    · iapply (ol_carve 202 (by omega)).2; iframe Hlo
      rw [show x 2 - 64 - BitVec.ofNat 64 (8 * 202) = x 2 - 64 - 1616 by rfl, ← hy2]; iexact Hs
    · rw [← hy10]; iexact HT
  · rw [hy2, show x 2 - 64 - BitVec.ofNat 64 (8 * 202) = x 2 - 64 - 1616 by rfl]; iexact Hs
  · rw [hy10]; iexact HT

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `expect(c, s)` with `s` in the read-only image, from `object_literal`. -/
theorem ol_exp {y g : Nat → BitVec 64} (j : Nat) (str : List Byte)
    (himg : (postText.drop j).take (str.length + 1) = str ++ [0]) (hj : j ≤ postTextLen) (h0 : 0 ∉ str)
    (hy2 : y 2 = x 2 - 64) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy10 : y 10 = x 10)
    (h11 : y 11 = &_etext#64 + BitVec.ofNat 64 j) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ olLo x n -∗ rtWorld -∗ cpVarsF fa -∗
      cTk (x 10) src bs -∗
      (∀ w g', ⌜Clobbers y w callerSaved ∧ FKeep g g'⌝ -∗ olLo x n -∗ rtWorld -∗ cpVarsF fa -∗
        cTk (x 10) src bs -∗ WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&expect#64, y, g⟩) {{ Φ }} := by
  have h1 := ppW_ge (n + 1)
  iintro #HC #HΦ #Hb Hlo HW HV HT K
  ihave #HR := cCtx_rt $$ HC
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  ihave #HM := roImg_str (pm := pm) j _ himg hj $$ HI
  ihave #HQ : cstrQ (y 11) .discard pm str $$ []
  · rw [h11]; unfold cstrQ; isplitl; · ipureintro; exact h0
    iexact HM
  ihave ⟨Hlo, Hs⟩ := (ol_carve 202 (by omega)).1 $$ Hlo
  iapply expect_spec (x := y) (f := g) (p := pm) (s := str) hy0 hy3 (by rw [hy2]; bv_omega)
    (by rw [hy2]; bv_omega) (by rw [hy10]; exact hal) hbs hpm (by rw [h11]; unfold postTextLen at hj; bv_omega)
    (by have := congrArg List.length himg; simp [postText_length, postTextLen] at this; omega) hsrc
    $$ HC HΦ Hb HQ [K Hlo] [Hs] HW HV [HT]
  · iintro %w %g' %hc Hs HW HV HT
    iapply K $$ %w %g' %hc [Hlo Hs] HW HV [HT]
    · iapply (ol_carve 202 (by omega)).2; iframe Hlo
      rw [show x 2 - 64 - BitVec.ofNat 64 (8 * 202) = x 2 - 64 - 1616 by rfl, ← hy2]; iexact Hs
    · rw [← hy10]; iexact HT
  · rw [hy2, show x 2 - 64 - BitVec.ofNat 64 (8 * 202) = x 2 - 64 - 1616 by rfl]; iexact Hs
  · rw [hy10]; iexact HT

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `tok_is(&c->cur, s)` with `s` in the read-only image, from `object_literal`. -/
theorem ol_ti {y g : Nat → BitVec 64} {t : Tok} (hy2 : y 2 = x 2 - 64) (hy0 : y 0 = 0)
    (hy10 : y 10 = x 10 + 32#64) (j : Nat) (str : List Byte)
    (himg : (postText.drop j).take (str.length + 1) = str ++ [0]) (hj : j ≤ postTextLen) (h0 : 0 ∉ str)
    (h11 : y 11 = &_etext#64 + BitVec.ofNat 64 j) :
    ⊢ □ cCtx pm fa fn -∗ □ cstrQ src .discard rwPerm bs -∗ olLo x n -∗
      tokAt (x 10 + 32#64) src bs t -∗
      (∀ w, ⌜Clobbers y w callerSaved⌝ -∗ olLo x n -∗ tokAt (x 10 + 32#64) src bs t -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&tok_is#64, y, g⟩) {{ Φ }} := by
  have h1 := ppW_ge (n + 1)
  iintro #HC #Hb Hlo HT K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  ihave #HM := roImg_str (pm := pm) j _ himg hj $$ HI
  ihave #HQ : cstrQ (y 11) .discard pm str $$ []
  · rw [h11]; unfold cstrQ; isplitl; · ipureintro; exact h0
    iexact HM
  ihave ⟨Hlo, Hs⟩ := (ol_carve 4 (by omega)).1 $$ Hlo
  iapply tok_is_spec y g hpm hy0 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    (by rw [hy10]; bv_omega) Φ $$ Hc Hb HQ [HT] [Hs]
  · rw [hy10]; iexact HT
  · rw [hy2, show x 2 - 64 - BitVec.ofNat 64 (8 * 4) = x 2 - 64 - 32 by rfl]; iexact Hs
  iintro %w %hc HT Hs
  rw [show (~~~1#64 : BitVec 64) = 18446744073709551614#64 by rfl]
  iapply K $$ %w %hc [Hlo Hs] [HT]
  · iapply (ol_carve 4 (by omega)).2; iframe Hlo
    rw [show x 2 - 64 - BitVec.ofNat 64 (8 * 4) = x 2 - 64 - 32 by rfl, ← hy2]; iexact Hs
  · rw [← hy10]; iexact HT

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `prop_name(c)` from `object_literal`. -/
theorem ol_pn {y g : Nat → BitVec 64}
    (hy2 : y 2 = x 2 - 64) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy10 : y 10 = x 10) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ olLo x n -∗ rtWorld -∗ propsInv -∗
      cpVarsF fa -∗ cTk (x 10) src bs -∗
      (∀ w g' (i : Nat), ⌜Clobbers y w callerSaved ∧ FKeep g g' ∧ w 10 = BitVec.ofNat 64 i⌝ -∗
        □ propName i -∗ olLo x n -∗ rtWorld -∗ propsInv -∗ cpVarsF fa -∗ cTk (x 10) src bs -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&prop_name#64, y, g⟩) {{ Φ }} := by
  have h1 := ppW_ge (n + 1)
  iintro #HC #HΦ #Hb Hlo HW HPo HV HT K
  ihave ⟨Hlo, Hs⟩ := (ol_carve 202 (by omega)).1 $$ Hlo
  iapply prop_name_spec (x := y) (f := g) hy0 hy3 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    (by rw [hy10]; exact hal) hbs hsrc $$ HC HΦ Hb [K Hlo] [Hs] HW HPo HV [HT]
  · simp only [pnK]
    iintro %w %g' %i %hc #HPn Hs HW HPo HV HT
    iapply K $$ %w %g' %i %hc HPn [Hlo Hs] HW HPo HV [HT]
    · iapply (ol_carve 202 (by omega)).2; iframe Hlo
      rw [show x 2 - 64 - BitVec.ofNat 64 (8 * 202) = x 2 - 64 - 1616 by rfl, ← hy2]; iexact Hs
    · rw [← hy10]; iexact HT
  · rw [hy2, show x 2 - 64 - BitVec.ofNat 64 (8 * 202) = x 2 - 64 - 1616 by rfl]; iexact Hs
  · rw [hy10]; iexact HT

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `advance(c)` from `object_literal`. -/
theorem ol_adv {y g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} {t2 : Tok}
    (hy2 : y 2 = x 2 - 64) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy10 : y 10 = x 10) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ olLo x n -∗ rtWorld -∗ cpVarsF fa -∗
      lxAt (x 10) src bs o ln -∗ tokW (x 10 + 32#64) -∗ tokAt (x 10 + 80#64) src bs t2 -∗
      (∀ w g', ⌜Clobbers y w callerSaved ∧ FKeep g g'⌝ -∗ olLo x n -∗ rtWorld -∗ cpVarsF fa -∗
        cTk (x 10) src bs -∗ WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&advance#64, y, g⟩) {{ Φ }} := by
  have h1 := ppW_ge (n + 1)
  iintro #HC #HΦ #Hb Hlo HW HV HL H1 H2 K
  ihave ⟨Hlo, Hs⟩ := (ol_carve 200 (by omega)).1 $$ Hlo
  iapply advance_spec (x := y) (f := g) hy0 hy3 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    (by rw [hy10]; exact hal) hbs $$ HC HΦ Hb [Hs] HW HV [HL] [H1] [H2] [K Hlo]
  · rw [hy2, show x 2 - 64 - BitVec.ofNat 64 (8 * 200) = x 2 - 64 - 1600 by rfl]; iexact Hs
  · rw [hy10]; iexact HL
  · rw [hy10]; iexact H1
  · rw [hy10]; iexact H2
  iintro %w %g' %hc Hs HW HV HT
  iapply K $$ %w %g' %hc [Hlo Hs] HW HV [HT]
  · iapply (ol_carve 200 (by omega)).2; iframe Hlo
    rw [show x 2 - 64 - BitVec.ofNat 64 (8 * 200) = x 2 - 64 - 1600 by rfl, ← hy2]; iexact Hs
  · rw [← hy10]; iexact HT

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40002fe8`: the closing `}`, restoring the frame and tail-calling `expect`. -/
theorem ol_end {v g : Nat → BitVec 64} {e' : Em} (R : OLR x v) (hg : FKeep f g)
    (hok : ExprOk e e' opn 1) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      olBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e' ls -∗
      WP (AExpr.run ⟨&object_literal+0x114#64, v, g⟩) {{ Φ }} := by
  have h1 := ppW_ge (n + 1)
  have h2 := ppW_le (n + 1)
  obtain ⟨RA, R2, R8, R22, R18, R19, R20, R21⟩ := R
  iintro #HC #HΦ #Hb ⟨Hlo, ⟨F22, F21, F20, F19, F18, F9, F8, F1⟩, HW, HG, HV, HN, K⟩ HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  ihave ⟨HT, HX⟩ := pSt_eq.1 $$ HP
  sl_step Hc
  sl_step Hc with F8
  all_goals try (rw [R2]; bv_omega)
  sl_step Hc with F1
  all_goals try (rw [R2]; bv_omega)
  sl_step Hc with F9
  all_goals try (rw [R2]; bv_omega)
  sl_step Hc with F18
  all_goals try (rw [R2]; bv_omega)
  sl_step Hc with F19
  all_goals try (rw [R2]; bv_omega)
  sl_step Hc with F20
  all_goals try (rw [R2]; bv_omega)
  sl_step Hc with F21
  all_goals try (rw [R2]; bv_omega)
  sl_step Hc with F22
  all_goals try (rw [R2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hC : Clobbers x w callerSaved := by
    have hA : Clobbers x w olL := by rw [← hw]; eclobu RA
    refine clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix
      (clob_fix hA ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;> rw [← hw] <;> sl_simp
    all_goals rw [R2]; bv_omega
  have w2 : w 2 = x 2 := by rw [hC 2 (by decide)]
  have w1 : w 1 = x 1 := by rw [hC 1 (by decide)]
  have w10 : w 10 = x 10 := by rw [← hw]; sl_simp; try exact R8
  have w11 : w 11 = &_etext#64 + BitVec.ofNat 64 780 := by rw [← hw]; sl_simp; try rfl
  ihave #HM := roImg_str (pm := pm) 780 _ ol_rbrace_img (by unfold postTextLen; omega) $$ HI
  ihave #HQ : cstrQ (w 11) .discard pm (cMsg "}") $$ []
  · rw [w11]; unfold cstrQ; isplitl; · ipureintro; decide
    iexact HM
  ihave Hfr := ol_frame x $$ [F22 F21 F20 F19 F18 F9 F8 F1]
  · simp only [olFr, sv]; iframe
  ihave HS := ol_whole.2 $$ [Hlo Hfr]
  · iframe
  ihave ⟨Hlo, Hs⟩ := (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * (ppW (n + 1) + 10)))
    (b := x 2 - 1616) 202 (by omega) (by bv_omega)).1 $$ HS
  iapply expect_spec (x := w) (f := g) (p := pm) (s := cMsg "}") (by rw [hC 0 (by decide)]; exact hx0)
    (by rw [hC 3 (by decide)]; exact hgp) (by rw [w2]; exact hsp) (by rw [w2]; omega)
    (by rw [w10]; exact hal) hbs hpm (by rw [w11]; decide) (by decide) hsrc
    $$ HC HΦ Hb HQ [K Hlo HG HN HX] [Hs] HW HV [HT]
  · iintro %x' %f' %⟨hx', hf'⟩ Hs HW HV HT
    rw [w1, w2, w10]
    iapply K $$ %x' %f' %e' %⟨cl_ext hC hx' (by decide), hg.trans hf', hok⟩ [Hlo Hs] HW HG HV [HT HX] HN
    · iapply (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * (ppW (n + 1) + 10)))
        (b := x 2 - 1616) 202 (by omega) (by bv_omega)).2; iframe
    · iapply pSt_eq.2; iframe
  · rw [w2]; iexact Hs
  · rw [w10]; iexact HT

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40002f98`: `: value` of a property with name `i` (in `s1`), then `,` or the end. -/
theorem ol_val {v g : Nat → BitVec 64} {e' : Em} {i : Nat} (R : OLR x v) (hg : FKeep f g)
    (hok : ExprOk e e' opn 1) (h9 : v 9 = BitVec.ofNat 64 i) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      □ olLH x f Φ fa src bs s e opn ls n -∗ □ propName i -∗
      olBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e' ls -∗
      WP (AExpr.run ⟨&object_literal+0xc4#64, v, g⟩) {{ Φ }} := by
  have h1 := ppW_ge (n + 1)
  have h2 := ppW_le (n + 1)
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  iintro #HC #HΦ #Hb #HPI #IH #Hnm ⟨Hlo, HFr, HW, HG, HV, HN, K⟩ HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, HX⟩ := pSt_eq.1 $$ HP
  -- `expect(c, ":")`
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y (1 :: callerSaved) := by
    rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: callerSaved))
  have Ry := olr_cl R yA (by decide)
  iapply ol_exp hx0 hgp hsp hsl hal hals hbs hsrc hn (y := y) (g := g) 732 _ ol_colon_img
    (by unfold postTextLen; omega) (by decide) Ry.2.1 (Ry.r0 hx0) (Ry.r3 hgp)
    (by rw [← hy]; sl_simp; try exact R.2.2.1) (by rw [← hy]; sl_simp; rw [R.2.2.2.2.2.1]; rfl)
    $$ HC HΦ Hb Hlo HW HV HT
  iintro %w %g1 %⟨hw, hg1⟩ Hlo HW HV HT
  rw [show y 1 &&& 18446744073709551614#64 = &object_literal+0xd0#64 by rw [← hy]; sl_simp]
  have wA : Clobbers v w (1 :: callerSaved) := cl_ext yA hw (by decide)
  -- `emit_op(c, OP_DUP)`
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have zA : Clobbers v z (1 :: callerSaved) := by rw [← hz]; eclobu wA
  have Rz := olr_cl R zA (by decide)
  ihave ⟨Hfs, HE, Hcs, Hlc⟩ := HX
  iapply ol_eop hx0 hgp hsp hsl hal hals hbs hsrc hn (y := z) (g := g1) (e1 := e') (op := 2) Rz.2.1
    (Rz.r0 hx0) (Rz.r3 hgp) (by rw [← hz]; sl_simp; rw [wA 8 (by decide)]; exact R.2.2.1)
    (by rw [← hz]; sl_simp; rw [wA 0 (by decide), hv0]; rfl) (by decide)
    (by rw [show cPops 2 = 1 by decide, hok.2.2.1]; omega) $$ HC HΦ HV Hlo HW Hfs HE
  iintro %z' %⟨hz', -⟩ Hlo HW HV Hfs HE
  rw [show z 1 &&& 18446744073709551614#64 = &object_literal+0xdc#64 by rw [← hz]; sl_simp]
  have z'A : Clobbers v z' (1 :: callerSaved) := cl_ext zA hz' (by decide)
  ihave ⟨%hb2, HE⟩ := emAt_ok $$ HE
  have ok2 : ExprOk e (e'.emitOpEffect 2 (cPops 2) (cPushes 2)) opn 2 := by
    rw [ee_ins] at hb2 ⊢
    rw [show cPops 2 = 1 by decide, show cPushes 2 = 2 by decide] at hb2 ⊢
    exact ins_ok (op := 2) (po := 1) (pu := 2) (args := []) hok (by decide) (by decide) rfl
      (by decide) (by omega) hb2.2 hb2.1 (by nop) (by nop) (by nop)
  -- `parse_prec(c, 1)`
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have uA : Clobbers v u (1 :: callerSaved) := by rw [← hu]; eclobu z'A
  have Ru := olr_cl R uA (by decide)
  have u10 : u 10 = x 10 := by rw [← hu]; sl_simp; rw [z'A 8 (by decide)]; exact R.2.2.1
  have hE : pEnv u src bs s (ppW (n + 1) + 2) :=
    ⟨Ru.r0 hx0, Ru.r3 hgp, by rw [Ru.2.1]; bv_omega, by rw [Ru.2.1]; bv_omega, by rw [u10]; exact hal,
      hals, hbs, hsrc.1, hsrc.2⟩
  iapply pp_wrap_gen (x := u) (f := g1) (wd := ppW (n + 1) + 2) (prec := 1) (n := n) (by omega) hE
    (by rw [← hu]; sl_simp; rw [z'A 0 (by decide), hv0]; rfl) (by omega) hn ok2.2.1 $$ HPI HC HΦ Hb [Hlo] HW HG HV
    [HT Hfs HE Hcs Hlc] [HN] [-]
  · iapply slots_mv (a := x 2 - BitVec.ofNat 64 (8 * (ppW (n + 1) + 10))) (by rw [Ru.2.1]; bv_omega)
    iexact Hlo
  · rw [u10]; iapply pSt_eq.2; iframe HT; simp only [psRest]; iframe Hfs
    rw [ee_ins, emitIns_nc, emitIns_ni, emitIns_nl]; iframe
  · rw [u10]; iexact HN
  simp only [ppwK]
  rw [show u 1 &&& 18446744073709551614#64 = &object_literal+0xe8#64 by rw [← hu]; sl_simp, u10]
  iintro %x' %f' %e3 %⟨hx', hf', ok3⟩ Hs HW HG HV HP HN
  ihave Hlo : olLo x n $$ [Hs]
  · iapply slots_mv (a := u 2 - BitVec.ofNat 64 (8 * (ppW (n + 1) + 2)))
      (b := x 2 - BitVec.ofNat 64 (8 * (ppW (n + 1) + 10))) (by rw [Ru.2.1]; bv_omega)
    iexact Hs
  have xA : Clobbers v x' (1 :: callerSaved) := cl_ext uA hx' (by decide)
  have ok4 := ok2.trans ok3
  -- `emit_prop(c, OP_SET_PROP, nm)`
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs q hq
  have qA : Clobbers v q (1 :: callerSaved) := by rw [← hq]; eclobu xA
  have Rq := olr_cl R qA (by decide)
  ihave ⟨HT, Hfs, HE, ⟨%cs, %hcs, Hcs⟩, Hlc⟩ := pSt_eq.1 $$ HP
  unfold csAt
  icases Hcs with ⟨H0, Hic⟩
  iapply ol_eprop hx0 hgp hsp hsl hal hals hbs hsrc hn (y := q) (g := f') (e1 := e3) (nm := i) (op := 44)
    Rq.2.1 (Rq.r0 hx0) (Rq.r3 hgp) (by rw [← hq]; sl_simp; rw [xA 8 (by decide)]; exact R.2.2.1)
    (by rw [← hq]; sl_simp; (try rw [xA 0 (by decide), hv0]); try rfl) (by rw [← hq]; sl_simp; rw [xA 9 (by decide)]; exact h9) (by decide)
    (by rw [show cPops 44 = 2 by decide, ok4.2.2.1]; omega) $$ HC HΦ Hnm HV Hlo HW Hfs HE Hic
  iintro %q' %⟨hq', -⟩ Hlo HW HV Hfs Hic HE
  rw [show q 1 &&& 18446744073709551614#64 = &object_literal+0xf8#64 by rw [← hq]; sl_simp]
  have q'A : Clobbers v q' (1 :: callerSaved) := cl_ext qA hq' (by decide)
  ihave ⟨%hb4, HE⟩ := emAt_ok $$ HE
  have ok5 : ExprOk e ({ e3 with nics := e3.nics + 1 }.emitIns 44 (cPops 44) (cPushes 44)
      (Em.u16b e3.nics)) opn 2 := by
    rw [show cPops 44 = 2 by decide, show cPushes 44 = 1 by decide] at hb4 ⊢
    exact ins_ok (op := 44) ok4.bump (by decide) (by decide) rfl (eff_prop e3.nics).2.2 (by omega)
      hb4.2 hb4.1 (by nop) (by nop) (by nop) (hp := fun _ => Nat.lt_succ_of_le (u16l_le _))
  -- `emit_op(c, OP_POP)`
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs r hr
  have rA : Clobbers v r (1 :: callerSaved) := by rw [← hr]; eclobu q'A
  have Rr := olr_cl R rA (by decide)
  iapply ol_eop hx0 hgp hsp hsl hal hals hbs hsrc hn (y := r) (g := f') (op := 1) Rr.2.1
    (Rr.r0 hx0) (Rr.r3 hgp) (by rw [← hr]; sl_simp; rw [q'A 8 (by decide)]; exact R.2.2.1)
    (by rw [← hr]; sl_simp; rw [q'A 0 (by decide), hv0]; rfl) (by decide)
    (by rw [show cPops 1 = 1 by decide, ok5.2.2.1]; omega) $$ HC HΦ HV Hlo HW Hfs HE
  iintro %r' %⟨hr', -⟩ Hlo HW HV Hfs HE
  rw [show r 1 &&& 18446744073709551614#64 = &object_literal+0x104#64 by rw [← hr]; sl_simp]
  have r'A : Clobbers v r' (1 :: callerSaved) := cl_ext rA hr' (by decide)
  ihave ⟨%hb6, HE⟩ := emAt_ok $$ HE
  have ok6 : ExprOk e (({ e3 with nics := e3.nics + 1 }.emitIns 44 (cPops 44) (cPushes 44)
      (Em.u16b e3.nics)).emitOpEffect 1 (cPops 1) (cPushes 1)) opn 1 := by
    rw [ee_ins] at hb6 ⊢
    rw [show cPops 1 = 1 by decide, show cPushes 1 = 0 by decide] at hb6 ⊢
    exact ins_ok (op := 1) (po := 1) (pu := 0) (args := []) ok5 (by decide) (by decide) rfl
      (by decide) (by omega) hb6.2 hb6.1 (by nop) (by nop) (by nop)
  -- `accept(c, ",")`
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs t ht
  have tA : Clobbers v t (1 :: callerSaved) := by rw [← ht]; eclobu r'A
  have Rt := olr_cl R tA (by decide)
  iapply ol_acc hx0 hgp hsp hsl hal hals hbs hsrc hn (y := t) (g := f') 540 _ comma_img
    (by unfold postTextLen; omega) (by decide) Rt.2.1 (Rt.r0 hx0) (Rt.r3 hgp)
    (by rw [← ht]; sl_simp; rw [r'A 8 (by decide)]; exact R.2.2.1)
    (by rw [← ht]; sl_simp; rw [r'A 18 (by decide), R.2.2.2.2.1]; rfl)
    $$ HC HΦ Hb Hlo HW HV HT
  iintro %t' %g2 %⟨ht', hg2⟩ Hlo HW HV HT
  rw [show t 1 &&& 18446744073709551614#64 = &object_literal+0x110#64 by rw [← ht]; sl_simp]
  have t'A : Clobbers v t' (1 :: callerSaved) := cl_ext tA ht' (by decide)
  have hgg := hg.trans (hg1.trans (hf'.trans hg2))
  sl_step Hc
  sl_cases ha
  · iapply IH $$ %t' %g2 %_ %⟨olr_cl R t'A (by decide), hgg, ok6⟩ [Hlo HFr HW HG HV HN K]
      [HT Hfs HE H0 Hic Hlc]
    · simp only [olBd]; iframe
    · iapply pSt_eq.2; iframe HT; simp only [psRest]; iframe Hfs
      rw [ee_ins, emitIns_nc, emitIns_ni, emitIns_nl, emitIns_nc, emitIns_ni, emitIns_nl]; iframe HE
      iframe Hlc; iexists cs; isplitr; · ipureintro; exact hcs
      unfold csAt; iframe
  · sl_regs t2 ht2
    have t2A : Clobbers v t2 (1 :: callerSaved) := by rw [← ht2]; eclobu t'A
    iapply ol_end hx0 hgp hsp hsl hal hals hbs hsrc hn (ls := ls) (olr_cl R t2A (by decide)) hgg ok6
      $$ HC HΦ Hb [Hlo HFr HW HG HV HN K] [HT Hfs HE H0 Hic Hlc]
    · simp only [olBd]; iframe
    · iapply pSt_eq.2; iframe HT; simp only [psRest]; iframe Hfs
      rw [ee_ins, emitIns_nc, emitIns_ni, emitIns_nl, emitIns_nc, emitIns_ni, emitIns_nl]; iframe HE
      iframe Hlc; iexists cs; isplitr; · ipureintro; exact hcs
      unfold csAt; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40002f30`: a string-literal property name `"k": v`. -/
theorem ol_str {v g : Nat → BitVec 64} {e' : Em} {o : Nat} {ln : BitVec 32} {t1 t2 : Tok}
    (R : OLR x v) (hg : FKeep f g) (hok : ExprOk e e' opn 1) (hk : t1.kind = 2#32) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      □ olLH x f Φ fa src bs s e opn ls n -∗ olBd x f Φ fa src bs s e opn ls n -∗
      lxAt (x 10) src bs o ln -∗ tokAt (x 10 + 32#64) src bs t1 -∗ tokAt (x 10 + 80#64) src bs t2 -∗
      psRest (x 10) s e' ls -∗ WP (AExpr.run ⟨&object_literal+0x5c#64, v, g⟩) {{ Φ }} := by
  have h1 := ppW_ge (n + 1)
  have h2 := ppW_le (n + 1)
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  iintro #HC #HΦ #Hb #HPI #IH ⟨Hlo, HFr, HW, HG, HV, HN, K⟩ HL H1 H2 HX
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HRo := rtCtx_rt $$ HR
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  icases KD with (%hne | #HSb)
  · exact absurd hk hne
  have hl30 : t1.sb.length ≤ 2 ^ 30 := by omega
  -- `xmalloc(len + 1)`
  ihave ⟨Hlo, H18⟩ := (ol_carve 18 (by omega)).1 $$ Hlo
  ihave ⟨%os, Hos, HSt, He, HA, HW⟩ := rtWorld_open.1 $$ HW
  ihave ⟨K5a, K5b⟩ := cs_split8 _ _ $$ K5
  sl_step Hc with K5a
  all_goals try (rw [R.2.2.1]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have z2 : z 2 = x 2 - 64 := by rw [← hz]; sl_simp; exact R.2.1
  have zA : Clobbers v z (1 :: callerSaved) := by
    rw [← hz]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: callerSaved))
  have hxs : xmSize (z 10) = t1.sb.length + 1 := by
    have : z 10 = BitVec.ofNat 64 (t1.sb.length + 1) := by
      rw [← hz]; sl_simp; rw [ol_lo32, ei_sx (by omega), ← BitVec.ofNat_add, ei_sx1 (by omega)]
    rw [this]; unfold xmSize; rw [if_neg (by bv_omega)]; simp; omega
  iapply xmalloc_spec (x := z) (f := g) (os := os) (Φ := Φ) (pm := pm)
    (by rw [← hz]; sl_simp; try exact hv0) (by rw [← hz]; sl_simp; exact hv3) (by rw [z2]; bv_omega)
    hpm $$ Hc HRo HΦ [H18] Hos HSt He HA
  · iapply slots_mv (by rw [z2]; bv_omega) $$ H18
  iintro %x1 %hc1 Hm HA H18 Hos HSt He
  rw [show z 1 &&& 18446744073709551614#64 = &object_literal+0x68#64 by rw [← hz]; sl_simp; try rfl, hxs]
  have eA : Clobbers v x1 (1 :: callerSaved) := cl_ext zA hc1 (by decide)
  have e8 : x1 8 = x 10 := by rw [hc1 8 (by decide)]; rw [← hz]; sl_simp; exact R.2.2.1
  ihave Hlo := (ol_carve 18 (by omega)).2 $$ [Hlo H18]
  · iframe Hlo; iapply slots_mv (by rw [z2]; bv_omega) $$ H18
  ihave HW := rtWorld_open.2 $$ [Hos HSt He HA HW]
  · iexists os; iframe
  unfold mblock
  ihave ⟨%hmb, -, -, HB⟩ := Hm
  ihave HB := (show bytesAt (x1 10) rwPerm (List.replicate (t1.sb.length + 1) 0) ⊢
    bytesAt (x1 10) rwPerm (List.replicate t1.sb.length 0 ++ [0]) by
      rw [List.replicate_succ']) $$ HB
  ihave ⟨HB, HZ⟩ := (bytesQ_append _ _ _).1 $$ HB
  -- `memcpy(s1, cur.str, len)`
  sl_step Hc with K5a
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with K4
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  ihave #HS0 := (show bytesQ t1.str .discard rwPerm (t1.sb ++ [0]) ⊢
    bytesQ t1.str .discard rwPerm t1.sb by
      refine (bytesQ_append _ _ _).1.trans ?_; iintro ⟨H, -⟩; iexact H) $$ HSb
  iapply memcpy_spec w g .discard rwPerm rwPerm rfl rfl rfl t1.sb
    (List.replicate t1.sb.length 0) (by simp) (by omega)
    (by rw [← hw]; sl_simp; rw [ol_lo32, ei_sx (by omega)])
    (by rw [← hw]; sl_simp; rw [hc1 0 (by decide)]; rw [← hz]; sl_simp; try exact hv0) Φ $$ Hc [] [HB] [-]
  · rw [show w 11 = t1.str by rw [← hw]; sl_simp]; iexact HS0
  · rw [show w 10 = x1 10 by rw [← hw]; sl_simp]; iexact HB
  iintro - HB %x5 %hc5
  rw [show w 1 &&& ~~~1#64 = &object_literal+0x78#64 by rw [← hw]; sl_simp; try rfl]
  rw [show w 10 = x1 10 by rw [← hw]; sl_simp]
  have wA : Clobbers v w (1 :: 9 :: callerSaved) := by rw [← hw]; eclobu (eA.mono (by decide))
  have fA : Clobbers v x5 (1 :: 9 :: callerSaved) := cl_ext wA hc5 (by decide)
  have f8 : x5 8 = x 10 := by rw [hc5 8 (by decide)]; rw [← hw]; sl_simp; exact e8
  have f9 : x5 9 = x1 10 := by rw [hc5 9 (by decide)]; rw [← hw]; sl_simp
  rw [List.length_replicate]
  ihave HZ := (show bytesAt (x1 10 + BitVec.ofNat 64 t1.sb.length) rwPerm [0] ⊢
    ptsN (x1 10 + BitVec.ofNat 64 t1.sb.length) (.own 1) rwPerm 1 0#8 by rw [ptsN_eq_bytes]; rfl) $$ HZ
  -- `s1[len] = 0; strlen(s1)`
  sl_step Hc with K5a
  all_goals try (rw [f8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with HZ
  all_goals try (rw [f9, ol_lo32, ei_sx (by omega)])
  all_goals try (rw [f9]; bv_omega)
  sl_step Hc
  have f0 : x5 0 = 0 := (fA 0 (by decide)).trans hv0
  ihave HZ := (show ptsN (x1 10 + BitVec.ofNat 64 t1.sb.length) (.own 1) rwPerm 1
      (BitVec.extractLsb' 0 8 (x5 0)) ⊢
    bytesAt (x1 10 + BitVec.ofNat 64 t1.sb.length) rwPerm [0] by rw [f0, ptsN_eq_bytes]; rfl) $$ HZ
  ihave HB := (bytesQ_append t1.sb [0] (x1 10)).2 $$ [HB HZ]
  · iframe
  imod bytesQ_persist _ _ _ $$ HB with #HB
  obtain ⟨p, q, hp0, hpl, hpq⟩ := cstr_prefix t1.sb
  ihave #HP := (show bytesQ (x1 10) .discard rwPerm (t1.sb ++ [0]) ⊢ cstrQ (x1 10) .discard rwPerm p by
    rw [hpq]; refine (bytesQ_append _ _ _).1.trans ?_; unfold cstrQ; iintro ⟨H, -⟩
    isplitr; · ipureintro; exact hp0
    iexact H) $$ HB
  sl_regs u hu
  have uA : Clobbers v u (1 :: 9 :: callerSaved) := by rw [← hu]; eclobu fA
  iapply strlen_spec u g .discard rwPerm rfl p (by rw [← hu]; sl_simp; try exact (fA 0 (by decide)).trans hv0)
    Φ $$ Hc [] [-]
  · rw [show u 10 = x1 10 by rw [← hu]; sl_simp; try exact f9]; iexact HP
  iintro - %x7 %⟨hc7, -⟩
  rw [show u 1 &&& ~~~1#64 = &object_literal+0x8c#64 by rw [← hu]; sl_simp; try rfl]
  have gA : Clobbers v x7 (1 :: 9 :: callerSaved) := cl_ext uA hc7 (by decide)
  have g8 : x7 8 = x 10 := by rw [hc7 8 (by decide)]; rw [← hu]; sl_simp; exact f8
  have g9 : x7 9 = x1 10 := by rw [hc7 9 (by decide)]; rw [← hu]; sl_simp; exact f9
  sl_step Hc with K5a
  all_goals try (rw [g8]; bv_omega)
  sl_step Hc
  sl_cases hq
  · -- the name has no NUL: `prop_index(s1)`
    sl_step Hc
    sl_step Hc
    sl_regs r hr
    have rA : Clobbers v r (1 :: 9 :: callerSaved) := by rw [← hr]; eclobu gA
    have Rr := olr_cl R rA (by decide)
    have r1 : r 1 = &object_literal+0xa8#64 := by rw [← hr]; sl_simp
    ihave ⟨HPo, HGk⟩ := globalsInv_props $$ HG
    ihave ⟨Hlo, H178⟩ := (ol_carve 178 (by omega)).1 $$ Hlo
    iapply prop_index_spec (x := r) (f := g) (Φ := Φ) (pm := pm) (Rr.r0 hx0) (Rr.r3 hgp)
      (by rw [Rr.2.1]; bv_omega) (by rw [Rr.2.1]; unfold giW; bv_omega) $$ HR HΦ [] [H178] HPo HW
    · rw [show r 10 = x1 10 by rw [← hr]; sl_simp; exact g9]; unfold gName
      iexists rwPerm, p; isplitr; · ipureintro; rfl
      iexact HP
    · rw [show giW = 178 from rfl, Rr.2.1]; iexact H178
    simp only [pixK]
    rw [show giW = 178 from rfl, r1, Rr.2.1]
    iintro %x6 %i %⟨hc6, h6i⟩ #HPn H178 HPo HW
    rw [show (&object_literal+0xa8#64 &&& 18446744073709551614#64 : BitVec 64) = &object_literal+0xa8#64
      by decide]
    ihave Hlo := (ol_carve 178 (by omega)).2 $$ [Hlo H178]
    · iframe
    ihave HG := HGk $$ HPo
    have sA : Clobbers v x6 (1 :: 9 :: callerSaved) := cl_ext rA hc6 (by decide)
    have Rs := olr_cl R sA (by decide)
    -- `advance(c)`
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y hy
    have yA : Clobbers v y (1 :: 9 :: callerSaved) := by rw [← hy]; eclobu sA
    have Ry := olr_cl R yA (by decide)
    have y9 : y 9 = BitVec.ofNat 64 i := by rw [← hy]; sl_simp; exact h6i
    ihave K5 := ptsN_join8 _ _ $$ [K5a K5b]
    · rw [ol_lo32]; iframe
    iapply ol_adv hx0 hgp hsp hsl hal hals hbs hsrc hn (y := y) (g := g) (t2 := t2) Ry.2.1 (Ry.r0 hx0)
      (Ry.r3 hgp) (by rw [← hy]; sl_simp; exact Rs.2.2.1) $$ HC HΦ Hb Hlo HW HV HL
      [K0 K1 K2 K3 K4 K5] H2
    · iexists _, _, _, _, _, _; iframe
    iintro %w' %g' %⟨hcw, hgw⟩ Hlo HW HV HT
    rw [show y 1 &&& 18446744073709551614#64 = &object_literal+0xb4#64 by rw [← hy]; sl_simp]
    sl_step Hc
    have tA : Clobbers v w' (1 :: 9 :: callerSaved) := cl_ext yA hcw (by decide)
    iapply ol_val hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w') (g := g') (i := i)
      (olr_cl R tA (by decide)) (hg.trans hgw) hok (by rw [hcw 9 (by decide)]; exact y9)
      $$ HC HΦ Hb HPI IH HPn [Hlo HFr HW HG HV HN K] [HT HX]
    · simp only [olBd]; iframe
    · iapply pSt_eq.2; iframe
  · -- a NUL inside the name
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y hy
    have yA : Clobbers v y (1 :: 9 :: callerSaved) := by rw [← hy]; eclobu gA
    have Ry := olr_cl R yA (by decide)
    ihave ⟨Hlo, H180⟩ := (ol_carve 180 (by omega)).1 $$ Hlo
    iapply syntax_error_lit (x := y) (f := g) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) 740 _
      (Ry.r0 hx0) (Ry.r3 hgp) (by rw [Ry.2.1]; bv_omega) (by rw [Ry.2.1]; bv_omega)
      (by rw [← hy]; sl_simp; try first | rfl | decide) ol_nul_img (by unfold postTextLen; omega)
      (by decide) (by decide) (by decide) $$ HC HV [H180] HW HΦ
    · rw [Ry.2.1, show x 2 - 64 - BitVec.ofNat 64 (8 * 180) = x 2 - 64 - 1440 by rfl]; iexact H180

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40002f18`: the loop head (Löb induction over the properties). -/
theorem ol_loop :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      olLH x f Φ fa src bs s e opn ls n := by
  iintro #HC #HΦ #Hb #HPI
  iloeb as IH
  iintro %v %g %e' %⟨R, hg, hok⟩ HB HP
  have hv0 := R.r0 hx0
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, HX⟩ := pSt_eq.1 $$ HP
  ihave ⟨%o, %ln, %t1, %t2, HL, H1, H2⟩ := cTk_eq.1 $$ HT
  ihave ⟨Hlo, HFr, HW, HG, HV, HN, K⟩ := HB
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y (1 :: callerSaved) := by
    rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: callerSaved))
  have Ry := olr_cl R yA (by decide)
  iapply ol_ti hx0 hgp hsp hsl hal hals hbs hsrc hn (y := y) (g := g) (t := t1) Ry.2.1 (Ry.r0 hx0)
    (by rw [← hy]; sl_simp; try exact R.2.2.2.1) 780 _ ol_rbrace_img (by unfold postTextLen; omega)
    (by decide) (by rw [← hy]; sl_simp; rw [R.2.2.2.2.2.2.2]; rfl) $$ HC Hb Hlo H1
  iintro %w %hw Hlo H1
  rw [show y 1 &&& 18446744073709551614#64 = &object_literal+0x50#64 by rw [← hy]; sl_simp]
  have wA : Clobbers v w (1 :: callerSaved) := cl_ext yA hw (by decide)
  have Rw := olr_cl R wA (by decide)
  sl_step Hc
  sl_cases hb
  · iapply ol_end hx0 hgp hsp hsl hal hals hbs hsrc hn (ls := ls) Rw hg hok
      $$ HC HΦ Hb [Hlo HFr HW HG HV HN K] [HL H1 H2 HX]
    · simp only [olBd]; iframe
    · iapply pSt_eq.2; isplitr [HX]
      · iapply cTk_eq.2; iexists _, _, _, _; iframe
      iexact HX
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  ihave ⟨K0a, K0b⟩ := cs_split8 _ _ $$ K0
  sl_step Hc with K0a
  all_goals try (rw [Rw.2.2.1]; try bv_omega)
  ihave K0 := ptsN_join8 _ _ $$ [K0a K0b]
  · iframe
  sl_step Hc
  sl_cases hk
  · -- not a string: `prop_name(c)`
    sl_step Hc
    sl_step Hc
    sl_regs u hu
    have uA : Clobbers v u (1 :: callerSaved) := by rw [← hu]; eclobu wA
    have Ru := olr_cl R uA (by decide)
    ihave ⟨HPo, HGk⟩ := globalsInv_props $$ HG
    iapply ol_pn hx0 hgp hsp hsl hal hals hbs hsrc hn (y := u) (g := g) Ru.2.1 (Ru.r0 hx0) (Ru.r3 hgp)
      (by rw [← hu]; sl_simp; try exact Rw.2.2.1) $$ HC HΦ Hb Hlo HW HPo HV [HL K0 K1 K2 K3 K4 K5 KD H2]
    · iapply cTk_eq.2; iexists _, _, _, _; iframe HL H2
      iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
      iframe
    iintro %q %g1 %i %⟨hq, hg1, hqi⟩ #HPn Hlo HW HPo HV HT
    rw [show u 1 &&& 18446744073709551614#64 = &object_literal+0xc0#64 by rw [← hu]; sl_simp]
    have qA : Clobbers v q (1 :: callerSaved) := cl_ext uA hq (by decide)
    sl_step Hc
    sl_regs r hr
    have rA : Clobbers v r (1 :: 9 :: callerSaved) := by rw [← hr]; eclobu (qA.mono (by decide))
    ihave HG := HGk $$ HPo
    iapply ol_val hx0 hgp hsp hsl hal hals hbs hsrc hn (v := r) (g := g1) (i := i) (olr_cl R rA (by decide))
      (hg.trans hg1) hok (by rw [← hr]; sl_simp; exact hqi) $$ HC HΦ Hb HPI IH HPn
      [Hlo HFr HW HG HV HN K] [HT HX]
    · simp only [olBd]; iframe
    · iapply pSt_eq.2; iframe
  · -- a string
    sl_regs u hu
    have hk2 : t1.kind = 2#32 := by
      rw [Rw.2.2.2.2.2.2.1] at hk; exact ol_kind2 (Classical.not_not.1 hk)
    iapply ol_str hx0 hgp hsp hsl hal hals hbs hsrc hn (v := u)
      (olr_cl R (by rw [← hu]; eclobu wA : Clobbers v u (1 :: callerSaved)) (by decide)) hg hok hk2
      $$ HC HΦ Hb HPI IH [Hlo HFr HW HG HV HN K] HL [K0 K1 K2 K3 K4 K5 KD] H2 HX
    · simp only [olBd]; iframe
    iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
    iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `object_literal(c)` (`40002ed4`) at nesting `n ≤ 1000`, after the `{`: it parses the
properties `k: v, ...` and the closing `}`, emitting `NEW_OBJECT` and `DUP; v; SET_PROP k; POP`
for each property; it needs `ppW (n + 1) + 10` words of stack. -/
theorem object_literal_spec (hinv : e.Inv opn) :
    ⊢ □ PPI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      slots (x 2 - BitVec.ofNat 64 (8 * (ppW (n + 1) + 10))) (ppW (n + 1) + 10) -∗ rtWorld -∗
      globalsInv -∗ cpVarsF fa -∗ pSt (x 10) src bs s e ls -∗ nestAt (x 10) n -∗
      ppwK x f Φ fa src bs s e opn ls n (ppW (n + 1) + 10) -∗
      WP (AExpr.run ⟨&object_literal#64, x, f⟩) {{ Φ }} := by
  have h1 := ppW_ge (n + 1)
  have h2 := ppW_le (n + 1)
  iintro #HPI #HC #HΦ #Hb HS HW HG HV HP HN K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨Hlo, HF⟩ := ol_whole.1 $$ HS
  ihave ⟨⟨%a0, S0⟩, ⟨%a1, S1⟩, ⟨%a2, S2⟩, ⟨%a3, S3⟩, ⟨%a4, S4⟩, ⟨%a5, S5⟩, ⟨%a6, S6⟩, ⟨%a7, S7⟩⟩ :=
    ol_unframe (x 2) $$ HF
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  sl_step Hc
  sl_step Hc with S6
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc with S4
  all_goals try bv_omega
  sl_step Hc with S3
  all_goals try bv_omega
  sl_step Hc with S2
  all_goals try bv_omega
  sl_step Hc with S1
  all_goals try bv_omega
  sl_step Hc with S0
  all_goals try bv_omega
  sl_step Hc with S7
  all_goals try bv_omega
  sl_step Hc with S5
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers x y olL := by rw [← hy]; eclobu (fun _ _ => rfl : Clobbers x x olL)
  have y2 : y 2 = x 2 - 64 := by rw [← hy]; sl_simp; try bv_omega
  have y10 : y 10 = x 10 := by rw [← hy]; sl_simp
  iapply ol_eop hx0 hgp hsp hsl hal hals hbs hsrc hn (y := y) (g := f) (e1 := e) (op := 42) y2
    (by rw [yA 0 (by decide)]; exact hx0) (by rw [yA 3 (by decide)]; exact hgp) y10
    (by rw [← hy]; sl_simp; try (rw [hx0]; rfl)) (by decide)
    (by rw [show cPops 42 = 0 by decide]; omega) $$ HC HΦ HV Hlo HW Hfs HE
  iintro %y' %⟨hy', -⟩ Hlo HW HV Hfs HE
  rw [show y 1 &&& 18446744073709551614#64 = &object_literal+0x34#64 by rw [← hy]; sl_simp]
  ihave ⟨%hb1, HE⟩ := emAt_ok $$ HE
  have ok1 : ExprOk e (e.emitOpEffect 42 (cPops 42) (cPushes 42)) opn 1 := by
    rw [ee_ins] at hb1 ⊢
    rw [show cPops 42 = 0 by decide, show cPushes 42 = 1 by decide] at hb1 ⊢
    exact ins_ok (op := 42) (po := 0) (pu := 1) (args := []) (k := 0)
      ⟨Em.Ext.refl e, hinv, rfl, rfl, Em.PS.refl _⟩ (by decide) (by decide) rfl
      (by decide) (by omega) hb1.2 hb1.1 (by nop) (by nop) (by nop)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  have vA : Clobbers x v olL := by rw [← hv]; eclobu (cl_ext yA hy' (by decide))
  have R : OLR x v := ⟨vA, by rw [← hv]; sl_simp; rw [hy' 2 (by decide), y2],
    by rw [← hv]; sl_simp; rw [hy' 8 (by decide)]; rw [← hy]; sl_simp,
    by rw [← hv]; sl_simp; rw [hy' 22 (by decide)]; rw [← hy]; sl_simp,
    by rw [← hv]; sl_simp; try rfl, by rw [← hv]; sl_simp; try rfl,
    by rw [← hv]; sl_simp; try (rw [hy' 0 (by decide), yA 0 (by decide), hx0]; rfl),
    by rw [← hv]; sl_simp; try rfl⟩
  iapply ol_loop hx0 hgp hsp hsl hal hals hbs hsrc hn $$ HC HΦ Hb HPI %v %f %_
    %⟨R, fun _ _ => rfl, ok1⟩ [Hlo S0 S1 S2 S3 S4 S5 S6 S7 HW HG HV HN K] [HT Hfs HE Hcs Hlc]
  · simp only [olBd, olFr, sv]; iframe
  · iapply pSt_eq.2; iframe HT; simp only [psRest]; iframe Hfs
    rw [ee_ins, emitIns_nc, emitIns_ni, emitIns_nl]; iframe

end ol

end JuicySteak.Sep
