/-
The lexer: `lex` (`4000055c`).
-/
import JuicySteak.Sep.CompState
import JuicySteak.Sep.Main

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]

/-- A token: its `kind`, its text `src[off, off + len)`, `line`, `num`, and for string literals the
decoded bytes `sb` (NUL-terminated, kept forever) at `str`. -/
structure Tok where
  kind : BitVec 32
  off : Nat
  len : Nat
  line : BitVec 32
  num : BitVec 64
  str : Addr
  sb : List Byte

/-- The `Token` (six words) at `a`, over the source `bs` at `src`. -/
def tokAt (a src : Addr) (bs : List Byte) (t : Tok) : IP :=
  iprop(⌜t.off + t.len ≤ bs.length ∧ t.sb.length ≤ bs.length⌝ ∗
    ptsN a (.own 1) rwPerm 8 (t.kind.setWidth 64) ∗
    ptsN (a + 8#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 t.off) ∗
    ptsN (a + 16#64) (.own 1) rwPerm 8
      ((BitVec.ofNat 32 t.len).setWidth 64 ||| t.line.setWidth 64 <<< 32#6) ∗
    ptsN (a + 24#64) (.own 1) rwPerm 8 t.num ∗
    ptsN (a + 32#64) (.own 1) rwPerm 8 t.str ∗
    ptsN (a + 40#64) (.own 1) rwPerm 8 ((BitVec.ofNat 32 t.sb.length).setWidth 64) ∗
    (⌜t.kind ≠ 2#32⌝ ∨ □ bytesQ t.str .discard rwPerm (t.sb ++ [0])))

/-- The lexer at `l`: its position `p = src + o` and `line`. -/
def lxAt (l src : Addr) (bs : List Byte) (o : Nat) (ln : BitVec 32) : IP :=
  iprop(⌜o ≤ bs.length⌝ ∗ ptsN (l + 8#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 o) ∗
    ptsN (l + 24#64) (.own 1) rwPerm 4 ln)

theorem tokAt_eq {a src : Addr} {bs : List Byte} {t : Tok} : tokAt a src bs t ⊣⊢
    ⌜t.off + t.len ≤ bs.length ∧ t.sb.length ≤ bs.length⌝ ∗
    ptsN a (.own 1) rwPerm 8 (t.kind.setWidth 64) ∗
    ptsN (a + 8#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 t.off) ∗
    ptsN (a + 16#64) (.own 1) rwPerm 8
      ((BitVec.ofNat 32 t.len).setWidth 64 ||| t.line.setWidth 64 <<< 32#6) ∗
    ptsN (a + 24#64) (.own 1) rwPerm 8 t.num ∗
    ptsN (a + 32#64) (.own 1) rwPerm 8 t.str ∗
    ptsN (a + 40#64) (.own 1) rwPerm 8 ((BitVec.ofNat 32 t.sb.length).setWidth 64) ∗
    (⌜t.kind ≠ 2#32⌝ ∨ □ bytesQ t.str .discard rwPerm (t.sb ++ [0])) := .rfl

theorem lxAt_eq {l src : Addr} {bs : List Byte} {o : Nat} {ln : BitVec 32} : lxAt l src bs o ln ⊣⊢
    ⌜o ≤ bs.length⌝ ∗ ptsN (l + 8#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 o) ∗
      ptsN (l + 24#64) (.own 1) rwPerm 4 ln := .rfl

/-- The continuation of `lex(t, l)` (`a0 = t`, `a1 = l`). -/
abbrev lexK (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) : IP :=
  iprop(∀ x' f' o ln tk, ⌜Clobbers x x' callerSaved ∧ FKeep f f' ∧ x' 10 = x 10⌝ -∗
    slots (x 2 - 1536) 192 -∗ rtWorld -∗ cpVarsF fa -∗ lxAt (x 11) src bs o ln -∗
    tokAt (x 10) src bs tk -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

/-- `lex`'s frame: the callees' stack, six scratch words and the saved registers. -/
abbrev lxFr (x : Nat → BitVec 64) : IP :=
  iprop(slots (x 2 - 1536) 180 ∗ slots (x 2 - 96) 6 ∗ sv (x 2 - 48) (x 20) ∗ sv (x 2 - 40) (x 19) ∗
    sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1))

/-- A zeroed token. -/
abbrev tokZ (a : Addr) : IP :=
  iprop(ptsN a (.own 1) rwPerm 8 0#64 ∗ ptsN (a + 8#64) (.own 1) rwPerm 8 0#64 ∗
    ptsN (a + 16#64) (.own 1) rwPerm 8 0#64 ∗ ptsN (a + 24#64) (.own 1) rwPerm 8 0#64 ∗
    ptsN (a + 32#64) (.own 1) rwPerm 8 0#64 ∗ ptsN (a + 40#64) (.own 1) rwPerm 8 0#64)

/-- What `lex`'s inner blocks pass through: the continuation, the frame, the zeroed token,
`cur_filename`/`cur_line` and the runtime world. -/
abbrev lxP (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) : IP :=
  iprop(lexK x f Φ fa src bs ∗ lxFr x ∗ tokZ (x 10) ∗ cpVarsF fa ∗ rtWorld)

/-- The registers `lex` may change before its epilogue. -/
def lxClob : List Nat := 1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: callerSaved

/-- The register file inside `lex`: `sp` lowered, `s0 = l`, `s1 = t`. -/
def LxR (x y : Nat → BitVec 64) : Prop :=
  Clobbers x y lxClob ∧ y 2 = x 2 - 96 ∧ y 8 = x 11 ∧ y 9 = x 10

omit G HG in
theorem LxR.upd {x y : Nat → BitVec 64} (h : LxR x y) {r : Nat} (hr : r ∈ lxClob) (r2 : r ≠ 2)
    (r8 : r ≠ 8) (r9 : r ≠ 9) (v : BitVec 64) : LxR x (updX y r v) := by
  obtain ⟨hc, h2, h8, h9⟩ := h
  refine ⟨fun j hj => ?_, ?_, ?_, ?_⟩
  · have : j ≠ r := fun e => hj (e ▸ hr)
    simp only [updX, this, _root_.false_and, if_false]; exact hc j hj
  all_goals simp only [updX]; split <;> first | omega | assumption

omit G HG in
theorem LxR.call {x y z x' : Nat → BitVec 64} (hy : LxR x y) (hz : Clobbers y z lxClob)
    (hc : Clobbers z x' callerSaved) (h2 : z 2 = y 2) (h8 : z 8 = y 8) (h9 : z 9 = y 9) : LxR x x' := by
  obtain ⟨hy, y2, y8, y9⟩ := hy
  refine ⟨hy.trans (hz.trans (hc.mono fun j h => ?_)), ?_, ?_, ?_⟩
  · simp only [lxClob, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  · rw [hc 2 (by decide), h2, y2]
  · rw [hc 8 (by decide), h8, y8]
  · rw [hc 9 (by decide), h9, y9]

/-- Prove `LxR x (updX (updX y ..) ..)` from `LxR x y` for writes to clobberable registers. -/
macro "lxr" h:term : tactic => `(tactic| repeat' (first | exact $h |
  refine LxR.upd ?_ (by decide) (by decide) (by decide) (by decide) _))

omit G HG in
theorem lb_lt {bs : List Byte} {j : Nat} (hj : j ≤ bs.length) (h : (bs ++ [0]).getD j 0 ≠ 0) :
    j < bs.length := by
  rcases Nat.lt_or_eq_of_le hj with h' | h'
  · exact h'
  · subst h'; exact absurd (cstr_getD_len bs) h

omit G HG in
theorem lx_j0 (k : BitVec 32) : ((0#32 ++ k).cast (by decide) : BitVec (8 * 8)) = k.setWidth 64 := by
  have : ∀ k : BitVec 32, ((0#32 ++ k).cast (by decide) : BitVec 64) = k.setWidth 64 := by
    intro k; bv_decide
  exact this k

omit G HG in
theorem lx_w2 (src : Addr) {o o' : Nat} (ln : BitVec 32) (hoo : o ≤ o') (h : o' < 2 ^ 32) :
    (src + BitVec.ofNat 64 o' - (src + BitVec.ofNat 64 o)) <<< 32#6 >>> 32#6 |||
      ln.signExtend 64 <<< 32#6 =
    (BitVec.ofNat 32 (o' - o)).setWidth 64 ||| ln.setWidth 64 <<< 32#6 := by
  rw [show src + BitVec.ofNat 64 o' - (src + BitVec.ofNat 64 o) = (BitVec.ofNat 32 (o' - o)).setWidth 64 by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega]
  generalize BitVec.ofNat 32 (o' - o) = a
  bv_decide

omit G HG in
theorem FAgS.keep {f g : Nat → BitVec 64} (h : FAgS f g) : FKeep f g := fun r hr =>
  h r (by omega) (by omega) (by omega)

omit HG in
/-- Reassemble `lex`'s 192 stack slots. -/
theorem lx_frame (s : Addr) (a b c d e g : BitVec 64) :
    slots (s - 1536) 180 ∗ slots (s - 96) 6 ∗ sv (s - 48) a ∗ sv (s - 40) b ∗ sv (s - 32) c ∗
      sv (s - 24) d ∗ sv (s - 16) e ∗ sv (s - 8) g ⊢ slots (s - 1536) 192 := by
  iintro ⟨Hs, H6, H0, H1, H2, H3, H4, H5⟩
  iapply (slots_split (a := s - 1536) (b := s - 96) 180 12 (by bv_omega)).2
  isplitl [Hs]
  · iexact Hs
  iapply (slots_split (a := s - 96) (b := s - 48) 6 6 (by bv_omega)).2
  isplitl [H6]
  · iexact H6
  simp only [slots]
  rw [show s - 48 + 8 = s - 40 by bv_omega, show s - 40 + 8 = s - 32 by bv_omega,
    show s - 32 + 8 = s - 24 by bv_omega, show s - 24 + 8 = s - 16 by bv_omega,
    show s - 16 + 8 = s - 8 by bv_omega]
  isplitl [H0]; · iexists _; iexact H0
  isplitl [H1]; · iexists _; iexact H1
  isplitl [H2]; · iexists _; iexact H2
  isplitl [H3]; · iexists _; iexact H3
  isplitl [H4]; · iexists _; iexact H4
  isplitl [H5]; · iexists _; iexact H5
  iempintro

section lex
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte}

set_option maxHeartbeats 4000000 in
/-- `400005dc`: restore the saved registers and return. -/
theorem lex_ret {y g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} {tk : Tok}
    (hy : LxR x y) (hg : FAgS f g) (hsp : (x 2).toNat % 16 = 0) :
    ⊢ textCode -∗ lexK x f Φ fa src bs -∗ lxFr x -∗ tokAt (x 10) src bs tk -∗
      lxAt (x 11) src bs o ln -∗ cpVarsF fa -∗ rtWorld -∗
      WP (AExpr.run ⟨0x400005dc#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hc, h2, h8, h9⟩ := hy
  iintro #Hc K ⟨Hs, H6, S20, S19, S18, S9, S8, S1⟩ HT HL HV HW
  sl_step Hc with S1
  all_goals try (first | bv_omega | (rw [h2]; bv_omega))
  sl_step Hc with S8
  all_goals try (first | bv_omega | (rw [h2]; bv_omega))
  sl_step Hc with S18
  all_goals try (first | bv_omega | (rw [h2]; bv_omega))
  sl_step Hc with S19
  all_goals try (first | bv_omega | (rw [h2]; bv_omega))
  sl_step Hc with S20
  all_goals try (first | bv_omega | (rw [h2]; bv_omega))
  sl_step Hc
  sl_step Hc with S9
  all_goals try (first | bv_omega | (rw [h2]; bv_omega))
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hcw : Clobbers x w callerSaved := by
    intro k hk
    rw [← hw]
    by_cases a1 : k = 1
    · subst a1; sl_simp
    by_cases a2 : k = 2
    · subst a2; sl_simp; rw [h2]; bv_omega
    by_cases a8 : k = 8
    · subst a8; sl_simp
    by_cases a9 : k = 9
    · subst a9; sl_simp
    by_cases a18 : k = 18
    · subst a18; sl_simp
    by_cases a19 : k = 19
    · subst a19; sl_simp
    by_cases a20 : k = 20
    · subst a20; sl_simp
    have b10 : k ≠ 10 := by rintro rfl; exact hk (by decide)
    simp only [updX, a1, a2, a8, a9, a18, a19, a20, b10, _root_.false_and, if_false]
    exact hc k (by simp only [lxClob, List.mem_cons, a1, a2, a8, a9, a18, a19, a20, false_or]; exact hk)
  have hw10 : w 10 = x 10 := by rw [← hw]; sl_simp; exact h9
  iapply K $$ %w %g %o %ln %tk %⟨hcw, hg.keep, hw10⟩ [Hs H6 S20 S19 S18 S9 S8 S1] HW HV HL HT
  iapply lx_frame (x 2)
  iframe

set_option maxHeartbeats 4000000 in
/-- `400007e8`: store the token (kind `a1`, text `[s2, a4)`, `fa0`, `a2`, `a3`) and return. -/
theorem lex_fin {y g : Nat → BitVec 64} {o o' : Nat} {ln : BitVec 32} {sb : List Byte}
    (hy : LxR x y) (hg : FAgS f g) (hsp : (x 2).toNat % 16 = 0) (hal : (x 10).toNat % 8 = 0)
    (h14 : y 14 = src + BitVec.ofNat 64 o') (h18 : y 18 = src + BitVec.ofNat 64 o)
    (h19 : y 19 = ln.signExtend 64) (hoo : o ≤ o') (hbs : bs.length < 2 ^ 32)
    (hsb : sb.length ≤ bs.length) (h13 : BitVec.extractLsb' 0 32 (y 13) = BitVec.ofNat 32 sb.length) :
    ⊢ textCode -∗ lexK x f Φ fa src bs -∗ lxFr x -∗ tokZ (x 10) -∗
      lxAt (x 11) src bs o' ln -∗ cpVarsF fa -∗ rtWorld -∗
      (⌜BitVec.extractLsb' 0 32 (y 11) ≠ 2#32⌝ ∨ □ bytesQ (y 12) .discard rwPerm (sb ++ [0])) -∗
      WP (AExpr.run ⟨0x400007e8#64, y, g⟩) {{ Φ }} := by
  have ⟨hc, h2, h8, h9⟩ := hy
  iintro #Hc K HF ⟨T0, T1, T2, T3, T4, T5⟩ HL HV HW HS
  ihave ⟨%hlo, HL⟩ := lxAt_eq.1 $$ HL
  ihave ⟨T0, T0'⟩ := cs_split8 _ _ $$ T0
  ihave ⟨T5, T5'⟩ := cs_split8 _ _ $$ T5
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with T0
  all_goals try (first | bv_omega | (rw [h9]; bv_omega))
  sl_step Hc with T1
  all_goals try (first | bv_omega | (rw [h9]; bv_omega))
  sl_step Hc with T2
  all_goals try (first | bv_omega | (rw [h9]; bv_omega))
  sl_step Hc with T3
  all_goals try (first | bv_omega | (rw [h9]; bv_omega))
  sl_step Hc with T4
  all_goals try (first | bv_omega | (rw [h9]; bv_omega))
  sl_step Hc with T5
  all_goals try (first | bv_omega | (rw [h9]; bv_omega))
  sl_step Hc
  sl_regs w hw
  have hw' : LxR x w := by
    rw [← hw]
    exact ((hy.upd (r := 15) (by decide) (by decide) (by decide) (by decide) _).upd (r := 19) (by decide)
      (by decide) (by decide) (by decide) _).upd (by decide) (by decide) (by decide) (by decide) _
  iapply lex_ret (y := w) (g := g) (o := o') (ln := ln)
    (tk := ⟨BitVec.extractLsb' 0 32 (y 11), o, o' - o, ln, g 10, y 12, sb⟩) hw' hg hsp $$ Hc K HF [T0 T0' T1 T2 T3 T4 T5 T5' HS] [HL] HV HW
  rotate_left
  · iapply lxAt_eq.2; isplitr
    · ipureintro; exact hlo
    iexact HL
  ihave T0 := (spec_join _ _ _).1 $$ [T0 T0']
  · iframe
  ihave T5 := (spec_join _ _ _).1 $$ [T5 T5']
  · iframe
  rw [lx_j0, h13, lx_j0] at *
  rw [h14, h18, h19, lx_w2 src ln hoo (by omega)]
  iapply tokAt_eq.2
  isplitr
  · ipureintro; simp only; omega
  iframe

section lexb
variable {pm : Perm} {fn : List Byte}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1536 ≤ (x 2).toNat)
  (hal : (x 10).toNat % 8 = 0) (hal11 : (x 11).toNat % 8 = 0) (hbs : bs.length ≤ 2 ^ 30)
include hx0 hgp hsp hsl hal hal11 hbs

set_option maxHeartbeats 8000000 in
/-- `40000850`: a decimal number, `strtod(p, &end)`. -/
theorem lex_num {y g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32}
    (hy : LxR x y) (hg : FAgS f g) (h18 : y 18 = src + BitVec.ofNat 64 o)
    (h19 : y 19 = ln.signExtend 64) (ho : o ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ cstrQ src .discard rwPerm bs -∗ lexK x f Φ fa src bs -∗ lxFr x -∗
      tokZ (x 10) -∗ lxAt (x 11) src bs o ln -∗ cpVarsF fa -∗ rtWorld -∗
      WP (AExpr.run ⟨0x40000850#64, y, g⟩) {{ Φ }} := by
  have ⟨hc, h2, h8, h9⟩ := hy
  have hy0 : y 0 = 0 := (hc 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hc 3 (by decide)).trans hgp
  iintro #HC #Hb K ⟨Hs, H6, S20, S19, S18, S9, S8, S1⟩ HT HL HV HW
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HSd := rtCtx_sdRo $$ HR
  ihave #Hd := cstr_drop o ho $$ Hb
  ihave ⟨Hs, Hs14⟩ := (slots_split (a := x 2 - 1536) (b := x 2 - 208) 166 14 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w1, H1⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hdd, ⟨%ds, %hds, Hdig⟩, Hnum, Hden⟩ := (show rtWorld ⊢
    iprop(∃ os, osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗ heapInv ∗ bnAt eBn ∗ anyBytes eDig 780 ∗
      (∃ ds : List Byte, ⌜ds.length = 801⌝ ∗ bytesAt sdDig rwPerm ds) ∗ bnAt sdNum ∗ bnAt sdDen)
    from .rfl) $$ HW
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hz0 : z 0 = 0 := by subst hz; sl_simp; try exact hy0
  have hz3 : z 3 = gpAddr := by subst hz; sl_simp; exact hy3
  have hz2 : z 2 = x 2 - 96 := by subst hz; sl_simp; exact h2
  have hz10 : z 10 = src + BitVec.ofNat 64 o := by subst hz; sl_simp; try exact h18
  have hz11 : z 11 = x 2 - 88 := by subst hz; sl_simp; rw [h2]; bv_omega
  have hzy : Clobbers y z lxClob := by subst hz; eclobu (fun _ _ => rfl)
  iapply strtod_spec (x := z) (f := g) (Φ := Φ) (dq := .discard) (ps := rwPerm) (str := bs.drop o) hz0 hz3
    (by rw [hz2]; bv_omega) (pm := pm) (ds := ds) rfl hpm hds $$ Hc HSd [Hs14]
    [H1 He Hdig Hnum Hden] [-]
  · iapply slots_mv (by rw [hz2]; bv_omega) $$ Hs14
  · unfold sdOutW; rw [hz10, hz11]
    isplitl []; · iexact Hd
    isplitl [H1]
    · iright; isplitr; · ipureintro; bv_omega
      iexists _; iapply ptsN_mv (by bv_omega) $$ H1
    iframe
  iintro %x' %f' %⟨hcz, hf⟩ Hs14 ⟨%ds', %hds', -, HE, He, Hdig, Hnum, Hden⟩
  have hx' : LxR x x' := hy.call hzy hcz (by subst hz; sl_simp) (by subst hz; sl_simp) (by subst hz; sl_simp)
  rw [show z 1 &&& 18446744073709551614#64 = 0x4000085c#64 by subst hz; sl_simp; try rfl]
  rw [hz11, hz10]
  icases HE with (%hn | ⟨-, %k, %hk, HE⟩)
  · exfalso; bv_omega
  have x2 : x' 2 = x 2 - 96 := hx'.2.1
  have x8 : x' 8 = x 11 := hx'.2.2.1
  have x0 : x' 0 = 0 := (hx'.1 0 (by decide)).trans hx0
  ihave ⟨%ho', HLp, HLn⟩ := lxAt_eq.1 $$ HL
  sl_step Hc with HE
  all_goals try (rw [x2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with HLp
  all_goals try (rw [x8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  have hv' : LxR x v := by
    rw [← hv]
    exact ((((hx'.upd (r := 14) (by decide) (by decide) (by decide) (by decide) _).upd (r := 13) (by decide)
      (by decide) (by decide) (by decide) _).upd (r := 12) (by decide) (by decide) (by decide) (by decide)
      _).upd (r := 11) (by decide) (by decide) (by decide) (by decide) _)
  have hk' : o + k ≤ bs.length := by simp at hk; omega
  have v18 : v 18 = y 18 := by rw [← hv]; sl_simp; rw [hcz 18 (by decide)]; subst hz; sl_simp
  have v19 : v 19 = y 19 := by rw [← hv]; sl_simp; rw [hcz 19 (by decide)]; subst hz; sl_simp
  have hsum : src + BitVec.ofNat 64 o + BitVec.ofNat 64 k = src + BitVec.ofNat 64 (o + k) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  iapply lex_fin (y := v) (g := f') (o := o) (o' := o + k) (sb := []) hv'
    (fun r a b c => (hf r a b c).trans (hg r a b c)) hsp hal
    (by rw [← hv]; sl_simp; exact hsum) (by rw [v18, h18]) (by rw [v19, h19]) (by omega) (by omega)
    (by simp) (by rw [← hv]; sl_simp; rfl) $$ Hc K [Hs Hs14 H0 HE H6 S20 S19 S18 S9 S8 S1] HT [HLp HLn] HV
    [Hos HS He HA HH Hbn Hdd Hdig Hnum Hden] []
  · isplitl [Hs Hs14]
    · iapply (slots_split (a := x 2 - 1536) (b := x 2 - 208) 166 14 (by bv_omega)).2
      iframe Hs; iapply slots_mv (by rw [hz2]; bv_omega) $$ Hs14
    isplitl [H0 HE H6]
    · iapply slots_succ.2; isplitl [H0]; · iexists _; iexact H0
      iapply slots_succ.2; isplitl [HE]; · iexists _; iapply ptsN_mv (by bv_omega) $$ HE
      iexact H6
    iframe
  · iapply lxAt_eq.2; isplitr; · ipureintro; exact hk'
    isplitl [HLp]; · rw [← hsum]; iexact HLp
    iexact HLn
  · unfold rtWorld; iexists os; iframe; unfold sdWorld anyBytes; iframe; ipureintro; exact hds'
  · ileft; ipureintro; rw [← hv]; sl_simp; decide

set_option maxHeartbeats 8000000 in
/-- `400008fc`: a hex number `0x...`, `strtoull(p + 2, &end, 16)`. -/
theorem lex_hex {y g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32}
    (hy : LxR x y) (hg : FAgS f g) (h18 : y 18 = src + BitVec.ofNat 64 o)
    (h19 : y 19 = ln.signExtend 64) (ho : o + 2 ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ cstrQ src .discard rwPerm bs -∗ lexK x f Φ fa src bs -∗ lxFr x -∗
      tokZ (x 10) -∗ lxAt (x 11) src bs o ln -∗ cpVarsF fa -∗ rtWorld -∗
      WP (AExpr.run ⟨0x400008fc#64, y, g⟩) {{ Φ }} := by
  have ⟨hc, h2, h8, h9⟩ := hy
  have hy0 : y 0 = 0 := (hc 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hc 3 (by decide)).trans hgp
  iintro #HC #Hb K ⟨Hs, H6, S20, S19, S18, S9, S8, S1⟩ HT HL HV HW
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave #Hd := cstr_drop (o + 2) ho $$ Hb
  ihave ⟨Hs, Hs4⟩ := (slots_split (a := x 2 - 1536) (b := x 2 - 128) 176 4 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w1, H1⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨%os, Hos, HS, He, HW⟩ := (show rtWorld ⊢
    iprop(∃ os, osIs os ∗ stdStreams os ∗ errno ∗ (allocInv ∗ heapInv ∗ bnAt eBn ∗ anyBytes eDig 780 ∗
      sdWorld)) from .rfl) $$ HW
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hz0 : z 0 = 0 := by subst hz; sl_simp; try exact hy0
  have hz3 : z 3 = gpAddr := by subst hz; sl_simp; exact hy3
  have hz2 : z 2 = x 2 - 96 := by subst hz; sl_simp; exact h2
  have hz10 : z 10 = src + BitVec.ofNat 64 (o + 2) := by
    subst hz; sl_simp; rw [h18, BitVec.add_assoc, BitVec.ofNat_add]
  have hz11 : z 11 = x 2 - 88 := by subst hz; sl_simp; rw [h2]; bv_omega
  have hzy : Clobbers y z lxClob := by subst hz; eclobu (fun _ _ => rfl)
  iapply strtoull_spec z g .discard rwPerm (bs.drop (o + 2)) Φ hz0 hz3 (by rw [hz2]; bv_omega) rfl $$ Hc
    [Hs4] He [H1] [] [-]
  · iapply slots_mv (by rw [hz2]; bv_omega) $$ Hs4
  · rw [hz11]; iright; isplitr; · ipureintro; bv_omega
    iexists _; iapply ptsN_mv (by bv_omega) $$ H1
  · rw [hz10]; iexact Hd
  iintro %x' %hcz Hs4 He HE -
  have hx' : LxR x x' := hy.call hzy hcz (by subst hz; sl_simp) (by subst hz; sl_simp) (by subst hz; sl_simp)
  rw [show z 1 &&& ~~~1#64 = 0x4000090c#64 by subst hz; sl_simp; try rfl]
  have x0' : x' 0 = 0 := (hx'.1 0 (by decide)).trans hx0
  sl_step Hc
  sl_step Hc
  rw [hz11, hz10]
  icases HE with (%hn | ⟨-, %k, %hk, HE⟩)
  · exfalso; bv_omega
  have x2 : x' 2 = x 2 - 96 := hx'.2.1
  have x8 : x' 8 = x 11 := hx'.2.2.1
  have x0 : x' 0 = 0 := (hx'.1 0 (by decide)).trans hx0
  ihave ⟨%ho', HLp, HLn⟩ := lxAt_eq.1 $$ HL
  sl_step Hc with HE
  all_goals try (rw [x2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with HLp
  all_goals try (rw [x8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  have hv' : LxR x v := by
    rw [← hv]
    exact ((((hx'.upd (r := 14) (by decide) (by decide) (by decide) (by decide) _).upd (r := 13) (by decide)
      (by decide) (by decide) (by decide) _).upd (r := 12) (by decide) (by decide) (by decide) (by decide)
      _).upd (r := 11) (by decide) (by decide) (by decide) (by decide) _)
  have hk' : o + 2 + k ≤ bs.length := by simp at hk; omega
  have v18 : v 18 = y 18 := by rw [← hv]; sl_simp; rw [hcz 18 (by decide)]; subst hz; sl_simp
  have v19 : v 19 = y 19 := by rw [← hv]; sl_simp; rw [hcz 19 (by decide)]; subst hz; sl_simp
  have hsum : src + BitVec.ofNat 64 (o + 2) + BitVec.ofNat 64 k = src + BitVec.ofNat 64 (o + 2 + k) := by
    simp only [BitVec.add_assoc, BitVec.ofNat_add]
  iapply lex_fin (y := v) (o := o) (o' := o + 2 + k) (sb := []) hv' (hg.upd 10 (Or.inl rfl) _) hsp hal
    (by rw [← hv]; sl_simp; exact hsum) (by rw [v18, h18]) (by rw [v19, h19]) (by omega) (by omega)
    (by simp) (by rw [← hv]; sl_simp; rfl) $$ Hc K [Hs Hs4 H0 HE H6 S20 S19 S18 S9 S8 S1] HT [HLp HLn] HV
    [Hos HS He HW] []
  · isplitl [Hs Hs4]
    · iapply (slots_split (a := x 2 - 1536) (b := x 2 - 128) 176 4 (by bv_omega)).2
      iframe Hs; iapply slots_mv (by rw [hz2]; bv_omega) $$ Hs4
    isplitl [H0 HE H6]
    · iapply slots_succ.2; isplitl [H0]; · iexists _; iexact H0
      iapply slots_succ.2; isplitl [HE]; · iexists _; iapply ptsN_mv (by bv_omega) $$ HE
      iexact H6
    iframe
  · iapply lxAt_eq.2; isplitr; · ipureintro; exact hk'
    isplitl [HLp]; · rw [← hsum]; iexact HLp
    iexact HLn
  · unfold rtWorld; iexists os; iframe
  · ileft; ipureintro; rw [← hv]; sl_simp; decide

set_option maxHeartbeats 4000000 in
/-- `400007d8`: the end of an identifier `[o, j)`. -/
theorem lex_idx {y g : Nat → BitVec 64} {o j : Nat} {ln : BitVec 32}
    (hy : LxR x y) (hg : FAgS f g) (h14 : y 14 = src + BitVec.ofNat 64 j)
    (h18 : y 18 = src + BitVec.ofNat 64 o) (h19 : y 19 = ln.signExtend 64) (hoj : o ≤ j) :
    ⊢ textCode -∗ lexK x f Φ fa src bs -∗ lxFr x -∗ tokZ (x 10) -∗ lxAt (x 11) src bs j ln -∗
      cpVarsF fa -∗ rtWorld -∗ WP (AExpr.run ⟨0x400007d8#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #Hc K HF HT HL HV HW
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  have hv' : LxR x v := by
    rw [← hv]
    exact (((hy.upd (r := 13) (by decide) (by decide) (by decide) (by decide) _).upd (r := 12) (by decide)
      (by decide) (by decide) (by decide) _).upd (r := 11) (by decide) (by decide) (by decide) (by decide) _)
  iapply lex_fin (y := v) (o := o) (o' := j) (sb := []) hv' (hg.upd 10 (Or.inl rfl) _) hsp hal
    (by rw [← hv]; sl_simp; exact h14) (by rw [← hv]; sl_simp; exact h18)
    (by rw [← hv]; sl_simp; exact h19) hoj (by omega) (by simp) (by rw [← hv]; sl_simp; rfl)
    $$ Hc K HF HT HL HV HW []
  ileft; ipureintro; rw [← hv]; sl_simp; decide

set_option maxHeartbeats 8000000 in
/-- `400007b4`: classify the byte at `src + j`; identifier bytes continue at `400007c8`. -/
theorem lex_idc {y g : Nat → BitVec 64} {o j : Nat} {ln : BitVec 32}
    (hy : LxR x y) (hg : FAgS f g) (h14 : y 14 = src + BitVec.ofNat 64 j)
    (h15 : y 15 = ((bs ++ [0]).getD j 0).setWidth 64) (h10 : y 10 = 36#64) (h16 : y 16 = 9#64)
    (h18 : y 18 = src + BitVec.ofNat 64 o) (h19 : y 19 = ln.signExtend 64) (hoj : o ≤ j)
    (hj : j ≤ bs.length) :
    ⊢ textCode -∗ lxP x f Φ fa src bs -∗ lxAt (x 11) src bs j ln -∗
      (∀ y', ⌜LxR x y' ∧ y' 14 = y 14 ∧ y' 10 = 36#64 ∧ y' 16 = 9#64 ∧ y' 18 = y 18 ∧ y' 19 = y 19 ∧
        j < bs.length⌝ -∗ lxP x f Φ fa src bs -∗ lxAt (x 11) src bs j ln -∗
        WP (AExpr.run ⟨0x400007c8#64, y', g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x400007b4#64, y, g⟩) {{ Φ }} := by
  iintro #Hc HP HL C
  have hnz : ∀ b : Byte, (bs ++ [0]).getD j 0 = b → b ≠ 0 → j < bs.length := fun b hb h =>
    lb_lt hj (hb ▸ h)
  sl_step Hc
  sl_cases hle
  · sl_step Hc
    sl_cases h36
    · iapply C $$ %y %⟨hy, rfl, h10, h16, rfl, rfl, hnz _ rfl (by
        intro h; rw [h15, h10, h] at h36; exact absurd h36 (by decide))⟩ HP HL
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_cases hd
    · iapply C $$ %_ %⟨hy.upd (by decide) (by decide) (by decide) (by decide) _, by sl_simp, by sl_simp; exact h10,
        by sl_simp; exact h16, by sl_simp, by sl_simp, hnz _ rfl (by
        intro h; rw [h15, h16, h] at hd; exact absurd hd (by decide))⟩ HP HL
    sl_step Hc
    icases HP with ⟨K, HF, HT, HV, HW⟩
    iapply lex_idx hx0 hgp hsp hsl hal hal11 hbs (hy.upd (by decide) (by decide) (by decide) (by decide) _)
      hg (by sl_simp; exact h14) (by sl_simp; exact h18) (by sl_simp; exact h19) hoj $$ Hc K HF HT HL HV HW
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hb
  · icases HP with ⟨K, HF, HT, HV, HW⟩
    iapply lex_idx hx0 hgp hsp hsl hal hal11 hbs (hy.upd (by decide) (by decide) (by decide) (by decide) _)
      hg (by sl_simp; exact h14) (by sl_simp; exact h18) (by sl_simp; exact h19) hoj $$ Hc K HF HT HL HV HW
  iapply C $$ %_ %⟨hy.upd (by decide) (by decide) (by decide) (by decide) _, by sl_simp, by sl_simp; exact h10,
    by sl_simp; exact h16, by sl_simp, by sl_simp, hnz _ rfl (by
    intro h; rw [h15, h] at hle; exact absurd hle (by bv_omega))⟩ HP HL

set_option maxHeartbeats 8000000 in
/-- `400007c8`: the identifier loop, past an identifier byte at `src + j`. -/
theorem lex_idl {o : Nat} {ln : BitVec 32} :
    ⊢ □ cstrQ src .discard rwPerm bs -∗ textCode -∗
      ∀ j y g, ⌜LxR x y ∧ FAgS f g ∧ y 14 = src + BitVec.ofNat 64 j ∧ y 10 = 36#64 ∧ y 16 = 9#64 ∧
        y 18 = src + BitVec.ofNat 64 o ∧ y 19 = ln.signExtend 64 ∧ o ≤ j ∧ j < bs.length⌝ -∗
      lxP x f Φ fa src bs -∗ lxAt (x 11) src bs j ln -∗ WP (AExpr.run ⟨0x400007c8#64, y, g⟩) {{ Φ }} := by
  iintro #Hb #Hc
  ihave ⟨%h0, #HB⟩ := (show cstrQ src .discard rwPerm bs ⊢
    iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
  iloeb as IH
  iintro %j %y %g %⟨hy, hg, h14, h10, h16, h18, h19, hoj, hj⟩ HP HL
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have h8 : y 8 = x 11 := hy.2.2.1
  ihave ⟨%hlo, HLp, HLn⟩ := lxAt_eq.1 $$ HL
  ihave ⟨#Hj, -⟩ := bytesQ_read (bs ++ [0]) (j + 1) src (by simp; omega) $$ HB
  sl_step Hc
  sl_step Hc with HLp
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with Hj
  all_goals try (rw [h14]; bv_omega)
  have hpj : src + BitVec.ofNat 64 j + 1#64 = src + BitVec.ofNat 64 (j + 1) := by
    simp only [BitVec.add_assoc, BitVec.ofNat_add]
  ihave HL := (lxAt_eq (l := x 11) (src := src) (bs := bs) (o := j + 1) (ln := ln)).2 $$ [HLp HLn]
  · isplitr; · ipureintro; omega
    rw [h14, hpj]; iframe
  sl_step Hc
  sl_regs w hw
  have hw' : LxR x w := by
    rw [← hw]
    exact (hy.upd (by decide) (by decide) (by decide) (by decide) _).upd (by decide) (by decide) (by decide)
        (by decide) _
  have w14 : w 14 = src + BitVec.ofNat 64 (j + 1) := by rw [← hw]; sl_simp; rw [h14, hpj]
  have w18 : w 18 = src + BitVec.ofNat 64 o := by rw [← hw]; sl_simp; exact h18
  have w19 : w 19 = ln.signExtend 64 := by rw [← hw]; sl_simp; exact h19
  sl_cases hc
  · iapply lex_idc hx0 hgp hsp hsl hal hal11 hbs (o := o) (j := j + 1) hw' hg w14
      (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp; exact h10)
      (by rw [← hw]; sl_simp; exact h16) w18 w19 (by omega) (by omega)
      $$ Hc HP HL
    iintro %y' %⟨hy', e14, e10, e16, e18, e19, hj'⟩ HP HL
    iapply IH $$ %(j + 1) %y' %g %⟨hy', hg, by rw [e14, w14], e10, e16,
      by rw [e18, w18], by rw [e19, w19], by omega, hj'⟩ HP HL
  icases HP with ⟨K, HF, HT, HV, HW⟩
  iapply lex_idx hx0 hgp hsp hsl hal hal11 hbs (o := o) (j := j + 1) hw' hg w14 w18 w19
    (by omega) $$ Hc K HF HT HL HV HW

set_option maxHeartbeats 8000000 in
/-- `40000790`: an identifier starting at `src + o`. -/
theorem lex_ident {y g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32}
    (hy : LxR x y) (hg : FAgS f g) (h15 : y 15 = ((bs ++ [0]).getD o 0).setWidth 64)
    (h18 : y 18 = src + BitVec.ofNat 64 o) (h19 : y 19 = ln.signExtend 64) (ho : o ≤ bs.length) :
    ⊢ □ cstrQ src .discard rwPerm bs -∗ textCode -∗ lxP x f Φ fa src bs -∗ lxAt (x 11) src bs o ln -∗
      WP (AExpr.run ⟨0x40000790#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #Hb #Hc HP HL
  iterate 9 sl_step Hc
  sl_regs w hw
  have hw' : LxR x w := by rw [← hw]; lxr hy
  have w18 : w 18 = src + BitVec.ofNat 64 o := by rw [← hw]; sl_simp; exact h18
  have w19 : w 19 = ln.signExtend 64 := by rw [← hw]; sl_simp; exact h19
  iapply lex_idc hx0 hgp hsp hsl hal hal11 hbs (o := o) (j := o) hw' hg
    (by rw [← hw]; sl_simp; exact h18) (by rw [← hw]; sl_simp; exact h15) (by rw [← hw]; sl_simp)
    (by rw [← hw]; sl_simp) w18 w19 (by omega) ho $$ Hc HP HL
  iintro %y' %⟨hy', e14, e10, e16, e18, e19, hj'⟩ HP HL
  iapply lex_idl hx0 hgp hsp hsl hal hal11 hbs (o := o) $$ Hb Hc %o %y' %g
    %⟨hy', hg, by rw [e14, ← hw]; sl_simp; exact h18, e10, e16, by rw [e18, w18], by rw [e19, w19],
      Nat.le_refl _, hj'⟩ HP HL

end lexb

end lex

end JuicySteak.Sep
