/-
`lex`'s string literal path (`400006ec`): scan the rest of the line, `xmalloc` a buffer, decode the
escapes into it and keep it forever.
-/
import JuicySteak.Sep.CompLexP

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]

/-- The source byte at `j` (`0` past the end). -/
abbrev lb (bs : List Byte) (j : Nat) : Byte := (bs ++ [0]).getD j 0

/-- `src[o + 1, o + 1 + m)` is the rest of the line after the quote at `o`. -/
def SRun (bs : List Byte) (o m : Nat) : Prop :=
  (∀ j < m, lb bs (o + 1 + j) ≠ 0 ∧ lb bs (o + 1 + j) ≠ 10) ∧ (lb bs (o + 1 + m) = 0 ∨ lb bs (o + 1 + m) = 10)

omit G HG in
theorem lb_past {bs : List Byte} {j : Nat} (h : bs.length ≤ j) : lb bs j = 0 := by
  rcases Nat.lt_or_ge j (bs.length + 1) with h' | h'
  · rw [show j = bs.length by omega]; exact cstr_getD_len bs
  · simp only [lb, List.getD_eq_getElem?_getD]; rw [List.getElem?_eq_none (by simp; omega)]; rfl

omit G HG in
theorem SRun.le {bs : List Byte} {o m : Nat} (h : SRun bs o m) (ho : o < bs.length) :
    o + 1 + m ≤ bs.length := by
  rcases Nat.lt_or_ge bs.length (o + 1 + m) with h' | h'
  · exfalso; have := (h.1 (bs.length - (o + 1)) (by omega)).1
    rw [show o + 1 + (bs.length - (o + 1)) = bs.length by omega, lb_past (Nat.le_refl _)] at this
    exact this rfl
  · exact h'

omit G HG in
theorem SRun.lt {bs : List Byte} {o m c : Nat} (h : SRun bs o m) (hc : c ≤ m)
    (h0 : lb bs (o + 1 + c) ≠ 0) (h10 : lb bs (o + 1 + c) ≠ 10) : c < m := by
  rcases Nat.lt_or_eq_of_le hc with h' | h'
  · exact h'
  · subst h'; rcases h.2 with e | e <;> contradiction

omit G HG in
theorem byte_sw {b c : Byte} : b.setWidth 64 = c.setWidth 64 ↔ b = c := by
  constructor <;> intro h <;> bv_decide

omit G HG in
theorem take_set_eq {l : List Byte} {n : Nat} (h : n < l.length) (b : Byte) :
    (l.set n b).take (n + 1) = l.take n ++ [b] := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_set, List.getElem_append]
    by_cases e : i = n
    · subst e; simp; intro h'; omega
    · have : i < n := by simp at h1; omega
      simp [Ne.symm e]; intro h'; omega

/-- The copy loop's constants: `a6 = '\\'`, `a0 = '\n'`, `a7 = 'r'`, `t4 = 't'`, `t3 = '0'`, `t1 = 'n'`. -/
def SK (y : Nat → BitVec 64) : Prop :=
  y 16 = 92#64 ∧ y 10 = 10#64 ∧ y 17 = 114#64 ∧ y 29 = 116#64 ∧ y 28 = 48#64 ∧ y 6 = 110#64

omit G HG in
theorem SK.upd {y : Nat → BitVec 64} (h : SK y) {r : Nat} (h1 : r ≠ 16) (h2 : r ≠ 10) (h3 : r ≠ 17)
    (h4 : r ≠ 29) (h5 : r ≠ 28) (h6 : r ≠ 6) (v : BitVec 64) : SK (updX y r v) := by
  obtain ⟨a, b, c, d, e, g⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [updX] <;> split <;> first | omega | assumption

macro "skr" h:term : tactic => `(tactic| repeat' (first | exact $h |
  refine SK.upd ?_ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _))

omit G HG in
theorem sw_n1 (a : BitVec 64) (n : Nat) (h : n ≤ 2 ^ 30) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64
      (BitVec.extractLsb' 0 32 (a + BitVec.ofNat 64 n) - BitVec.extractLsb' 0 32 a) + 1#64)) =
      BitVec.ofNat 64 (n + 1) := by
  have : BitVec.ofNat 64 n ≤ &__ehdr_start#64 := by bv_omega
  rw [show BitVec.ofNat 64 (n + 1) = BitVec.ofNat 64 n + 1#64 by
    apply BitVec.eq_of_toNat_eq; simp]
  generalize BitVec.ofNat 64 n = v at this ⊢
  bv_decide

/-- The copy loop's registers at `4000075c`, `c` bytes past the quote and `n` bytes decoded. -/
def SL (x : Nat → BitVec 64) (src : Addr) (bs : List Byte) (o : Nat) (ln : BitVec 32) (buf : Addr)
    (y : Nat → BitVec 64) (c n : Nat) : Prop :=
  LxR x y ∧ SK y ∧ y 12 = buf ∧ y 14 = src + BitVec.ofNat 64 (o + 1 + c) ∧
    y 13 = (lb bs (o + 1 + c)).setWidth 64 ∧ y 15 = buf + BitVec.ofNat 64 n ∧
    y 18 = src + BitVec.ofNat 64 o ∧ y 19 = ln.signExtend 64 ∧ y 20 = (lb bs o).setWidth 64

/-- Back to the copy loop's head. -/
abbrev slK (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (o m : Nat)
    (ln : BitVec 32) (buf : Addr) (g : Nat → BitVec 64) (c n : Nat) : IP :=
  iprop(∀ y' ds', ⌜SL x src bs o ln buf y' c n ∧ n ≤ c ∧ c ≤ m ∧ ds'.length = m + 1⌝ -∗
    lxP x f Φ fa src bs -∗ lxAt (x 11) src bs (o + 1 + c) ln -∗ bytesAt buf rwPerm ds' -∗
    WP (AExpr.run ⟨&lex+0x200#64, y', g⟩) {{ Φ }})

section lexs
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1536 ≤ (x 2).toNat)
  (hal : (x 10).toNat % 8 = 0) (hal11 : (x 11).toNat % 8 = 0) (hbs : bs.length ≤ 2 ^ 30)

include hx0 hgp hsp hsl in
set_option maxHeartbeats 8000000 in
/-- `400009a4`: `syntax_error("unterminated string")`. -/
theorem lex_serr {y g : Nat → BitVec 64} (hy : LxR x y) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ lxFr x -∗ cpVarsF fa -∗ rtWorld -∗
      WP (AExpr.run ⟨&lex+0x448#64, y, g⟩) {{ Φ }} := by
  have h2 := hy.2.1
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy.1 3 (by decide)).trans hgp
  iintro #HC #HΦ ⟨Hs, H6, -⟩ HV HW
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨-, ⟨%a, A⟩, ⟨%b, B⟩, ⟨%c, C⟩⟩ := lx_s6 (x 2) $$ H6
  sl_step Hc
  sl_step Hc
  sl_step Hc with C
  all_goals try (first | bv_omega | (rw [h2]; bv_omega))
  sl_step Hc with B
  all_goals try (first | bv_omega | (rw [h2]; bv_omega))
  sl_step Hc with A
  all_goals try (first | bv_omega | (rw [h2]; bv_omega))
  sl_step Hc
  sl_regs v hv
  iapply syntax_error_lit (x := v) (pm := pm) (fa := fa) (fn := fn) 36 (cMsg "unterminated string")
    (by rw [← hv]; sl_simp; try exact hy0) (by rw [← hv]; sl_simp; exact hy3)
    (by rw [← hv]; sl_simp; rw [h2]; bv_omega) (by rw [← hv]; sl_simp; rw [h2]; bv_omega)
    (by rw [← hv]; sl_simp; try rfl)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) $$ HC HV [Hs] HW HΦ
  rw [← hv]; sl_simp; rw [h2, show x 2 - 96 - 1440 = x 2 - 1536 by bv_omega]; iexact Hs

include hx0 hsp hal hal11 hbs in
set_option maxHeartbeats 8000000 in
/-- `40000984`: past the closing quote at `j`; terminate the `N` decoded bytes and keep them. -/
theorem lex_send {y g : Nat → BitVec 64} {o j N : Nat} {ln : BitVec 32} {buf : Addr}
    {ds : List Byte} (hy : LxR x y) (hg : FAgS f g) (h12 : y 12 = buf) (h13 : y 13 = BitVec.ofNat 64 N)
    (h14 : y 14 = src + BitVec.ofNat 64 j) (h18 : y 18 = src + BitVec.ofNat 64 o)
    (h19 : y 19 = ln.signExtend 64) (hoj : o ≤ j) (hj : j < bs.length) (hN : N < ds.length)
    (hNb : N ≤ bs.length) :
    ⊢ textCode -∗ lxP x f Φ fa src bs -∗ lxAt (x 11) src bs j ln -∗ bytesAt buf rwPerm ds -∗
      WP (AExpr.run ⟨&lex+0x428#64, y, g⟩) {{ Φ }} := by
  have h8 := hy.2.2.1
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #Hc ⟨K, HF, HT, HV, HW⟩ HL HB
  ihave ⟨%hlo, HLp, HLn⟩ := lxAt_eq.1 $$ HL
  ihave ⟨Hb, KB⟩ := bytesQ_write ds N buf hN $$ HB
  sl_step Hc
  sl_step Hc with HLp
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  sl_step Hc with Hb
  all_goals try (rw [h12, h13])
  sl_step Hc with HLp
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  ihave HB := KB $$ %_ Hb
  ihave ⟨HB, -⟩ := (bytesQ_split (ds.set N _) (N + 1) buf).1 $$ HB
  rw [take_set_eq hN] at *
  imod bytesQ_persist _ _ _ $$ HB with #HB
  have hsum : src + BitVec.ofNat 64 j + 1#64 = src + BitVec.ofNat 64 (j + 1) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  iapply lex_fin (y := w) (o := o) (o' := j + 1) (sb := ds.take N) (by rw [← hw]; lxr hy)
    (hg.upd 10 (Or.inl rfl) _) hsp hal
    (by rw [← hw]; sl_simp; rw [h14, hsum]) (by rw [← hw]; sl_simp; exact h18)
    (by rw [← hw]; sl_simp; exact h19) (by omega) (by omega) (by simp; omega)
    (by rw [← hw]; sl_simp; rw [h13, List.length_take, Nat.min_eq_left (by omega)]
        apply BitVec.eq_of_toNat_eq; simp) $$ Hc K HF HT [HLp HLn] HV HW []
  · iapply lxAt_eq.2; isplitr; · ipureintro; omega
    isplitl [HLp]; · rw [h14, hsum]; iexact HLp
    iexact HLn
  · iright; rw [← hw]; sl_simp; rw [h12]; iexact HB

include hx0 hsp hal hal11 hbs in
set_option maxHeartbeats 8000000 in
/-- `40000774`: store a decoded byte at `buf + n`; stop at the closing quote. -/
theorem lex_stp {y g : Nat → BitVec 64} {o c m n : Nat} {ln : BitVec 32} {buf : Addr}
    {ds : List Byte} (hy : LxR x y) (hg : FAgS f g) (hk : SK y) (h12 : y 12 = buf)
    (h15 : y 15 = buf + BitVec.ofNat 64 n) (h18 : y 18 = src + BitVec.ofNat 64 o)
    (h19 : y 19 = ln.signExtend 64) (h20 : y 20 = (lb bs o).setWidth 64) (hnc : n < c) (hcm : c ≤ m)
    (hds : ds.length = m + 1) (hr : SRun bs o m) (ho : o < bs.length) (hq : lb bs o ≠ 0) :
    ⊢ □ cstrQ src .discard rwPerm bs -∗ textCode -∗ lxP x f Φ fa src bs -∗
      lxAt (x 11) src bs (o + 1 + c) ln -∗ bytesAt buf rwPerm ds -∗
      slK x f Φ fa src bs o m ln buf g c (n + 1) -∗
      WP (AExpr.run ⟨&lex+0x218#64, y, g⟩) {{ Φ }} := by
  have h8 := hy.2.2.1
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hm := hr.le ho
  iintro #Hb #Hc HP HL HB C
  ihave ⟨%h0, #HS⟩ := (show cstrQ src .discard rwPerm bs ⊢
    iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
  ihave ⟨#Hj, -⟩ := bytesQ_read (bs ++ [0]) (o + 1 + c) src (by simp; omega) $$ HS
  ihave ⟨%hlo, HLp, HLn⟩ := lxAt_eq.1 $$ HL
  ihave ⟨Hw, KB⟩ := bytesQ_write ds n buf (by omega) $$ HB
  sl_step Hc with Hw
  all_goals try (rw [h15])
  sl_step Hc with HLp
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  sl_step Hc with Hj
  sl_step Hc
  ihave HB := KB $$ %_ Hw
  ihave HL := (lxAt_eq (l := x 11) (src := src) (bs := bs) (o := o + 1 + c) (ln := ln)).2 $$ [HLp HLn]
  · isplitr; · ipureintro; exact hlo
    iframe
  sl_cases he
  · sl_step Hc
    sl_step Hc
    sl_regs w hw
    have hj : o + 1 + c < bs.length := lb_lt hlo (by
      rw [h20] at he; have := byte_sw.1 he; intro e; exact hq (this ▸ e))
    have h13w : w 13 = BitVec.ofNat 64 (n + 1) := by
      rw [← hw]; sl_simp; rw [h15, h12]; exact sw_n1 _ _ (by omega)
    iapply lex_send hx0 hsp hal hal11 hbs (y := w) (o := o) (j := o + 1 + c) (N := n + 1) (ln := ln)
      (by rw [← hw]; lxr hy) hg (by rw [← hw]; sl_simp; exact h12)
      h13w (by rw [← hw]; sl_simp)
      (by rw [← hw]; sl_simp; exact h18) (by rw [← hw]; sl_simp; exact h19) (by omega) hj
      (by simp; omega) (by omega) $$ Hc HP HL HB
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  iapply C $$ %w %_ %⟨⟨by rw [← hw]; lxr hy, by rw [← hw]; skr hk, by rw [← hw]; sl_simp; exact h12,
    by rw [← hw]; sl_simp, by rw [← hw]; sl_simp, by rw [← hw]; sl_simp; rw [h15]; bv_omega,
    by rw [← hw]; sl_simp; exact h18, by rw [← hw]; sl_simp; exact h19,
    by rw [← hw]; sl_simp; exact h20⟩, by omega, hcm, by simp; omega⟩ HP HL HB

set_option hygiene false in
/-- The end of each escape branch: store the decoded byte. -/
local macro "sesc_fin" : tactic => `(tactic| (
  sl_regs w hw
  iapply lex_stp hx0 hsp hal hal11 hbs (y := w) (o := o) (c := c + 2) (m := m) (n := n) (ln := ln)
    (by rw [← hw]; lxr hy) hg (by rw [← hw]; skr hk) (by rw [← hw]; sl_simp; exact h12)
    (by rw [← hw]; sl_simp; exact h15) (by rw [← hw]; sl_simp; exact h18)
    (by rw [← hw]; sl_simp; exact h19) (by rw [← hw]; sl_simp; exact h20) (by omega) (by omega)
    hds hr ho hq $$ Hb Hc HP HL HB C))

include hx0 hgp hsp hsl hal hal11 hbs in
set_option maxHeartbeats 8000000 in
/-- `40000914`: a backslash at `o + 1 + c`; decode the escape after it. -/
theorem lex_sesc {y g : Nat → BitVec 64} {o c m n : Nat} {ln : BitVec 32} {buf : Addr}
    {ds : List Byte} (hy : LxR x y) (hg : FAgS f g) (hk : SK y) (h12 : y 12 = buf)
    (h14 : y 14 = src + BitVec.ofNat 64 (o + 1 + c))
    (h15 : y 15 = buf + BitVec.ofNat 64 n) (h18 : y 18 = src + BitVec.ofNat 64 o)
    (h19 : y 19 = ln.signExtend 64) (h20 : y 20 = (lb bs o).setWidth 64) (hnc : n ≤ c) (hcm : c < m)
    (hds : ds.length = m + 1) (hr : SRun bs o m) (ho : o < bs.length) (hq : lb bs o ≠ 0) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ lxP x f Φ fa src bs -∗
      lxAt (x 11) src bs (o + 1 + c + 1) ln -∗ bytesAt buf rwPerm ds -∗
      slK x f Φ fa src bs o m ln buf g (c + 2) (n + 1) -∗
      WP (AExpr.run ⟨&lex+0x3b8#64, y, g⟩) {{ Φ }} := by
  have h8 := hy.2.2.1
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hm := hr.le ho
  have ⟨k16, k10, k17, k29, k28, k6⟩ := hk
  iintro #HC #HΦ #Hb HP HL HB C
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%h0, #HS⟩ := (show cstrQ src .discard rwPerm bs ⊢
    iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
  ihave ⟨#Hj, -⟩ := bytesQ_read (bs ++ [0]) (o + 1 + c + 1) src (by simp; omega) $$ HS
  ihave ⟨%hlo, HLp, HLn⟩ := lxAt_eq.1 $$ HL
  sl_step Hc with Hj
  all_goals try (rw [h14]; bv_omega)
  sl_step Hc
  sl_cases e0
  · sl_regs v hv
    ihave ⟨-, HF, -, HV, HW⟩ := HP
    iapply lex_serr hx0 hgp hsp hsl (y := v) (by rw [← hv]; lxr hy) $$ HC HΦ HF HV HW
  sl_step Hc
  sl_cases e1
  · sl_regs v hv
    ihave ⟨-, HF, -, HV, HW⟩ := HP
    iapply lex_serr hx0 hgp hsp hsl (y := v) (by rw [← hv]; lxr hy) $$ HC HΦ HF HV HW
  sl_step Hc
  sl_step Hc with HLp
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with Hj
  all_goals try (rw [h14]; bv_omega)
  have hb0 : lb bs (o + 1 + (c + 1)) ≠ 0 := fun e => e0 (by
    rw [show o + 1 + c + 1 = o + 1 + (c + 1) by omega]; exact (congrArg (BitVec.setWidth 64) e).trans (by decide))
  have hb10 : lb bs (o + 1 + (c + 1)) ≠ 10 := fun e => e1 (by
    rw [show o + 1 + c + 1 = o + 1 + (c + 1) by omega, k10]
    exact (congrArg (BitVec.setWidth 64) e).trans (by decide))
  have hc2 := hr.lt (c := c + 1) (by omega) hb0 hb10
  ihave HL := (lxAt_eq (l := x 11) (src := src) (bs := bs) (o := o + 1 + (c + 2)) (ln := ln)).2 $$ [HLp HLn]
  · isplitr; · ipureintro; omega
    isplitl [HLp]
    · rw [show src + BitVec.ofNat 64 (o + 1 + (c + 2)) = y 14 + 2#64 by rw [h14]; bv_omega]
      iexact HLp
    iexact HLn
  sl_step Hc
  sl_cases e2
  · sl_step Hc
    sl_step Hc
    sesc_fin
  sl_step Hc
  sl_cases e3
  · sl_step Hc
    sl_cases e4
    · sesc_fin
    sl_step Hc
    sl_step Hc
    sesc_fin
  sl_step Hc
  sl_cases e5
  · sl_step Hc
    sl_step Hc
    sesc_fin
  sl_step Hc
  sl_cases e6
  · sesc_fin
  sl_step Hc
  sl_step Hc
  sesc_fin

include hx0 hgp hsp hsl hal hal11 hbs in
set_option maxHeartbeats 8000000 in
/-- `4000075c`: the copy loop. -/
theorem lex_scl {g : Nat → BitVec 64} {o m : Nat} {ln : BitVec 32} {buf : Addr} (hg : FAgS f g)
    (hr : SRun bs o m) (ho : o < bs.length) (hq : lb bs o ≠ 0) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      ∀ y c n ds, ⌜SL x src bs o ln buf y c n ∧ n ≤ c ∧ c ≤ m ∧ ds.length = m + 1⌝ -∗
      lxP x f Φ fa src bs -∗ lxAt (x 11) src bs (o + 1 + c) ln -∗ bytesAt buf rwPerm ds -∗
      WP (AExpr.run ⟨&lex+0x200#64, y, g⟩) {{ Φ }} := by
  have hm := hr.le ho
  iintro #HC #HΦ #Hb
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%h0, #HS⟩ := (show cstrQ src .discard rwPerm bs ⊢
    iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
  iloeb as IH
  iintro %y %c %n %ds %⟨⟨hy, hk, h12, h14, h13, h15, h18, h19, h20⟩, hnc, hcm, hds⟩ HP HL HB
  have h8 := hy.2.2.1
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have k10 := hk.2.1
  ihave ⟨#Hj, -⟩ := bytesQ_read (bs ++ [0]) (o + 1 + c) src (by simp; omega) $$ HS
  ihave ⟨%hlo, HLp, HLn⟩ := lxAt_eq.1 $$ HL
  sl_step Hc
  sl_cases e0
  · sl_regs v hv
    ihave ⟨-, HF, -, HV, HW⟩ := HP
    iapply lex_serr hx0 hgp hsp hsl (y := v) (by rw [← hv]; lxr hy) $$ HC HΦ HF HV HW
  sl_step Hc
  sl_cases e1
  · sl_regs v hv
    ihave ⟨-, HF, -, HV, HW⟩ := HP
    iapply lex_serr hx0 hgp hsp hsl (y := v) (by rw [← hv]; lxr hy) $$ HC HΦ HF HV HW
  have hb0 : lb bs (o + 1 + c) ≠ 0 := fun e => e0 (by
    rw [h13]; exact (congrArg (BitVec.setWidth 64) e).trans (by decide))
  have hb10 : lb bs (o + 1 + c) ≠ 10 := fun e => e1 (by
    rw [h13, k10]; exact (congrArg (BitVec.setWidth 64) e).trans (by decide))
  have hc1 := hr.lt hcm hb0 hb10
  sl_step Hc
  sl_step Hc with HLp
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with Hj
  all_goals try (rw [h14]; bv_omega)
  ihave HL := (lxAt_eq (l := x 11) (src := src) (bs := bs) (o := o + 1 + c + 1) (ln := ln)).2 $$ [HLp HLn]
  · isplitr; · ipureintro; omega
    isplitl [HLp]
    · rw [show src + BitVec.ofNat 64 (o + 1 + c + 1) = y 14 + 1#64 by rw [h14]; bv_omega]
      iexact HLp
    iexact HLn
  sl_step Hc
  sl_cases e2
  · sl_regs w hw
    iapply lex_sesc hx0 hgp hsp hsl hal hal11 hbs (y := w) (o := o) (c := c) (m := m) (n := n) (ln := ln)
      (by rw [← hw]; lxr hy) hg (by rw [← hw]; skr hk) (by rw [← hw]; sl_simp; exact h12)
      (by rw [← hw]; sl_simp; exact h14) (by rw [← hw]; sl_simp; exact h15)
      (by rw [← hw]; sl_simp; exact h18) (by rw [← hw]; sl_simp; exact h19)
      (by rw [← hw]; sl_simp; exact h20) hnc hc1 hds hr ho hq $$ HC HΦ Hb HP HL HB
    iintro %y' %ds' %h
    iapply IH $$ %y' %_ %_ %ds' %h
  sl_regs w hw
  rw [show o + 1 + c + 1 = o + 1 + (c + 1) by omega]
  iapply lex_stp hx0 hsp hal hal11 hbs (y := w) (o := o) (c := c + 1) (m := m) (n := n) (ln := ln)
    (by rw [← hw]; lxr hy) hg (by rw [← hw]; skr hk) (by rw [← hw]; sl_simp; exact h12)
    (by rw [← hw]; sl_simp; exact h15) (by rw [← hw]; sl_simp; exact h18)
    (by rw [← hw]; sl_simp; exact h19) (by rw [← hw]; sl_simp; exact h20) (by omega) (by omega)
    hds hr ho hq $$ Hb Hc HP HL HB
  iintro %y' %ds' %h
  iapply IH $$ %y' %_ %_ %ds' %h

include hx0 hgp hsp hsl hal hal11 hbs in
set_option maxHeartbeats 8000000 in
/-- `40000728`: `xmalloc(m + 1)` for the decoded bytes, then decode (or stop at an empty string). -/
theorem lex_sxm {y g : Nat → BitVec 64} {o m : Nat} {ln : BitVec 32} (hy : LxR x y) (hg : FAgS f g)
    (h10 : y 10 = BitVec.ofNat 64 m) (h18 : y 18 = src + BitVec.ofNat 64 o)
    (h19 : y 19 = ln.signExtend 64) (h20 : y 20 = (lb bs o).setWidth 64)
    (hr : SRun bs o m) (ho : o < bs.length) (hq : lb bs o ≠ 0) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ lxP x f Φ fa src bs -∗
      lxAt (x 11) src bs (o + 1) ln -∗ WP (AExpr.run ⟨&lex+0x1cc#64, y, g⟩) {{ Φ }} := by
  have h2 := hy.2.1
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy.1 3 (by decide)).trans hgp
  have hm := hr.le ho
  iintro #HC #HΦ #Hb ⟨K, ⟨Hs, HF⟩, HT, HV, HW⟩ HL
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HRo := rtCtx_rt $$ HR
  ihave ⟨%h0, #HS⟩ := (show cstrQ src .discard rwPerm bs ⊢
    iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
  ihave ⟨#Hj, -⟩ := bytesQ_read (bs ++ [0]) (o + 1) src (by simp; omega) $$ HS
  ihave ⟨Hs, H18⟩ := (slots_split (a := x 2 - 1536) (b := x 2 - 240) 162 18 (by bv_omega)).1 $$ Hs
  ihave ⟨%os, Hos, HSt, He, HA, HW⟩ := rtWorld_open.1 $$ HW
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hz2 : z 2 = x 2 - 96 := by subst hz; sl_simp; exact h2
  have hzy : Clobbers y z lxClob := by subst hz; eclobu (fun _ _ => rfl)
  have hxs : xmSize (z 10) = m + 1 := by
    have : z 10 = BitVec.ofNat 64 m + 1 := by subst hz; sl_simp; rw [h10]; rfl
    rw [this]; unfold xmSize; rw [if_neg (by bv_omega)]; bv_omega
  iapply xmalloc_spec (x := z) (f := g) (os := os) (Φ := Φ) (pm := pm)
    (by subst hz; sl_simp; try exact hy0) (by subst hz; sl_simp; exact hy3) (by rw [hz2]; bv_omega)
    hpm $$ Hc HRo HΦ [H18] Hos HSt He HA
  · iapply slots_mv (by rw [hz2]; bv_omega) $$ H18
  iintro %x' %hc Hm HA H18 Hos HSt He
  have hx' : LxR x x' := hy.call hzy hc (by subst hz; sl_simp) (by subst hz; sl_simp) (by subst hz; sl_simp)
  have x0' : x' 0 = 0 := (hx'.1 0 (by decide)).trans hx0
  have h8 := hx'.2.2.1
  have e18 : x' 18 = src + BitVec.ofNat 64 o := by rw [hc 18 (by decide)]; subst hz; sl_simp; exact h18
  have e19 : x' 19 = ln.signExtend 64 := by rw [hc 19 (by decide)]; subst hz; sl_simp; exact h19
  have e20 : x' 20 = (lb bs o).setWidth 64 := by rw [hc 20 (by decide)]; subst hz; sl_simp; exact h20
  rw [show z 1 &&& 18446744073709551614#64 = &lex+0x1d4#64 by subst hz; sl_simp; try rfl, hxs]
  ihave Hs := (slots_split (a := x 2 - 1536) (b := x 2 - 240) 162 18 (by bv_omega)).2 $$ [Hs H18]
  · iframe Hs; iapply slots_mv (by rw [hz2]; bv_omega) $$ H18
  ihave HW := rtWorld_open.2 $$ [Hos HSt He HA HW]
  · iexists os; iframe
  ihave HP : lxP x f Φ fa src bs $$ [K Hs HF HT HV HW]
  · isplitl [K]; · iexact K
    isplitl [Hs HF]; · isplitl [Hs]; · iexact Hs
                       iexact HF
    iframe
  unfold mblock
  ihave ⟨%hmb, -, -, HB⟩ := Hm
  ihave ⟨%hlo, HLp, HLn⟩ := lxAt_eq.1 $$ HL
  sl_step Hc with HLp
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  sl_step Hc with Hj
  ihave HL := (lxAt_eq (l := x 11) (src := src) (bs := bs) (o := o + 1) (ln := ln)).2 $$ [HLp HLn]
  · isplitr; · ipureintro; exact hlo
    iframe
  sl_step Hc
  sl_cases e
  · sl_step Hc
    sl_step Hc
    sl_regs w hw
    have hj : o + 1 < bs.length := lb_lt hlo (by
      rw [e20] at e; have := byte_sw.1 e; intro e'; exact hq (this ▸ e'))
    iapply lex_send hx0 hsp hal hal11 hbs (y := w) (o := o) (j := o + 1) (N := 0) (ln := ln)
      (by rw [← hw]; lxr hx') hg (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp; rfl)
      (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp; exact e18) (by rw [← hw]; sl_simp; exact e19)
      (by omega) hj (by simp) (by omega) $$ Hc HP HL HB
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs w hw
  iapply lex_scl hx0 hgp hsp hsl hal hal11 hbs (pm := pm) (fn := fn) (o := o) (m := m) (ln := ln)
    (buf := x' 10) hg hr ho hq $$ HC HΦ Hb %w %0 %0 %_ %⟨⟨by rw [← hw]; lxr hx',
      by rw [← hw]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (sl_simp; try rfl),
      by rw [← hw]; sl_simp, by rw [← hw]; sl_simp, by rw [← hw]; sl_simp,
      by rw [← hw]; sl_simp; try bv_omega, by rw [← hw]; sl_simp; exact e18,
      by rw [← hw]; sl_simp; exact e19, by rw [← hw]; sl_simp; exact e20⟩,
      Nat.le_refl _, Nat.zero_le _, by simp⟩ HP HL HB

include hx0 hgp hsp hsl hal hal11 hbs in
set_option maxHeartbeats 8000000 in
/-- `40000718`: find the end of the line, `m` bytes after the quote. -/
theorem lex_smx {g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} (hg : FAgS f g)
    (ho : o < bs.length) (hq : lb bs o ≠ 0) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      ∀ y k, ⌜LxR x y ∧ y 10 = BitVec.ofNat 64 k ∧ y 15 = (lb bs (o + 1 + k)).setWidth 64 ∧
        lb bs (o + 1 + k) ≠ 0 ∧ y 13 = 10#64 ∧ o + 1 + k ≤ bs.length ∧
        (∀ j < k, lb bs (o + 1 + j) ≠ 0 ∧ lb bs (o + 1 + j) ≠ 10) ∧
        y 18 = src + BitVec.ofNat 64 o ∧ y 19 = ln.signExtend 64 ∧ y 20 = (lb bs o).setWidth 64⌝ -∗
      lxP x f Φ fa src bs -∗ lxAt (x 11) src bs (o + 1) ln -∗
      WP (AExpr.run ⟨&lex+0x1bc#64, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%h0, #HS⟩ := (show cstrQ src .discard rwPerm bs ⊢
    iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
  iloeb as IH
  iintro %y %k %⟨hy, h10, h15, hk0, h13, hkl, hrun, h18, h19, h20⟩ HP HL
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hkl' : o + 1 + k < bs.length := lb_lt hkl hk0
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases e
  · have hb10 : lb bs (o + 1 + k) ≠ 10 := fun h => e (by rw [h15, h13, h]; rfl)
    ihave #Hj := bytesQ_read (bs ++ [0]) (o + 1 + (k + 1)) src (by simp; omega) $$ HS
    ihave ⟨#Hj, -⟩ := Hj
    sl_step Hc
    sl_step Hc with Hj
    all_goals try (rw [h18]; bv_omega)
    sl_step Hc
    sl_cases e'
    · sl_regs v hv
      iapply lex_sxm hx0 hgp hsp hsl hal hal11 hbs (y := v) (o := o) (m := k + 1) (ln := ln)
        (by rw [← hv]; lxr hy) hg (by rw [← hv]; sl_simp; rw [h10]; bv_omega)
        (by rw [← hv]; sl_simp; exact h18) (by rw [← hv]; sl_simp; exact h19)
        (by rw [← hv]; sl_simp; exact h20)
        ⟨fun j hj => by
          rcases Nat.lt_or_ge j k with h | h
          · exact hrun j h
          · rw [show j = k by omega]; exact ⟨hk0, hb10⟩,
         Or.inl (byte_sw.1 (by first | (rw [e', hy0]; rfl) | (rw [e']; rfl) | exact e'))⟩ ho hq $$ HC HΦ Hb HP HL
    sl_regs v hv
    iapply IH $$ %v %(k + 1) %⟨by rw [← hv]; lxr hy, by rw [← hv]; sl_simp; rw [h10]; bv_omega,
      by rw [← hv]; sl_simp, fun h => e' (by (try rw [hy0]); exact (congrArg (BitVec.setWidth 64) h).trans (by decide)),
      by rw [← hv]; sl_simp; exact h13,
      by omega, fun j hj => by
          rcases Nat.lt_or_ge j k with h | h
          · exact hrun j h
          · rw [show j = k by omega]; exact ⟨hk0, hb10⟩,
      by rw [← hv]; sl_simp; exact h18, by rw [← hv]; sl_simp; exact h19,
      by rw [← hv]; sl_simp; exact h20⟩ HP HL
  sl_step Hc
  sl_regs v hv
  iapply lex_sxm hx0 hgp hsp hsl hal hal11 hbs (y := v) (o := o) (m := k) (ln := ln)
    (by rw [← hv]; lxr hy) hg (by rw [← hv]; sl_simp; exact h10)
    (by rw [← hv]; sl_simp; exact h18) (by rw [← hv]; sl_simp; exact h19)
    (by rw [← hv]; sl_simp; exact h20)
    ⟨hrun, Or.inr (byte_sw.1 (by rw [← h15, Classical.not_not.1 e, h13]; rfl))⟩ ho hq $$ HC HΦ Hb HP HL

include hx0 hgp hsp hsl hal hal11 hbs in
set_option maxHeartbeats 8000000 in
/-- `400006ec`: a string literal opening with the quote at `src + o`. -/
theorem lex_str {y g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} (hy : LxR x y) (hg : FAgS f g)
    (h18 : y 18 = src + BitVec.ofNat 64 o) (h19 : y 19 = ln.signExtend 64)
    (ho : o < bs.length) (hq : lb bs o ≠ 0) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ lxP x f Φ fa src bs -∗
      lxAt (x 11) src bs o ln -∗ WP (AExpr.run ⟨&lex+0x190#64, y, g⟩) {{ Φ }} := by
  have h8 := hy.2.2.1
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #HC #HΦ #Hb HP HL
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%h0, #HS⟩ := (show cstrQ src .discard rwPerm bs ⊢
    iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
  ihave ⟨#Hj, -⟩ := bytesQ_read (bs ++ [0]) (o + 1) src (by simp; omega) $$ HS
  ihave ⟨#Hq, -⟩ := bytesQ_read (bs ++ [0]) o src (by simp; omega) $$ HS
  ihave ⟨%hlo, HLp, HLn⟩ := lxAt_eq.1 $$ HL
  sl_step Hc
  sl_step Hc with HLp
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with Hj
  all_goals try (rw [h18]; bv_omega)
  sl_step Hc with Hq
  all_goals try (rw [h18]; bv_omega)
  ihave HL := (lxAt_eq (l := x 11) (src := src) (bs := bs) (o := o + 1) (ln := ln)).2 $$ [HLp HLn]
  · isplitr; · ipureintro; omega
    isplitl [HLp]
    · rw [show src + BitVec.ofNat 64 (o + 1) = y 18 + 1#64 by rw [h18]; bv_omega]
      iexact HLp
    iexact HLn
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases e
  · sl_regs v hv
    iapply lex_smx hx0 hgp hsp hsl hal hal11 hbs (o := o) (ln := ln) hg ho hq $$ HC HΦ Hb %v %0
      %⟨by rw [← hv]; lxr hy, by rw [← hv]; sl_simp; try rfl, by rw [← hv]; sl_simp,
        fun h => e (by (try rw [hy0]); exact (congrArg (BitVec.setWidth 64) h).trans (by decide)),
        by rw [← hv]; sl_simp; try rfl, by omega, fun j hj => absurd hj (by omega),
        by rw [← hv]; sl_simp; exact h18, by rw [← hv]; sl_simp; exact h19,
        by rw [← hv]; sl_simp; try rfl⟩ HP HL
  sl_step Hc
  sl_regs v hv
  iapply lex_sxm hx0 hgp hsp hsl hal hal11 hbs (y := v) (o := o) (m := 0) (ln := ln)
    (by rw [← hv]; lxr hy) hg (by rw [← hv]; sl_simp; try rfl)
    (by rw [← hv]; sl_simp; exact h18) (by rw [← hv]; sl_simp; exact h19)
    (by rw [← hv]; sl_simp; try rfl)
    ⟨fun j hj => absurd hj (by omega), Or.inl (byte_sw.1 (Classical.not_not.1 e))⟩ ho hq $$ HC HΦ Hb HP HL

end lexs

end JuicySteak.Sep
