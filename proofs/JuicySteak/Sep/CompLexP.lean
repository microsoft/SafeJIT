/-
`lex`'s punctuator path (`40000884`): try the table `puncts` in order with `strncmp`.
-/
import JuicySteak.Sep.CompLex
import JuicySteak.Sep.LexTbl

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]

/-- The registers the punctuator loop may change: also `s5`–`s7`. -/
def lxClobP : List Nat := 21 :: 22 :: 23 :: lxClob

def LxQ (x y : Nat → BitVec 64) : Prop :=
  Clobbers x y lxClobP ∧ y 2 = x 2 - 96 ∧ y 8 = x 11 ∧ y 9 = x 10

omit G HG in
theorem LxR.toQ {x y : Nat → BitVec 64} (h : LxR x y) : LxQ x y :=
  ⟨h.1.mono fun j hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)),
    h.2⟩

omit G HG in
theorem LxQ.upd {x y : Nat → BitVec 64} (h : LxQ x y) {r : Nat} (hr : r ∈ lxClobP) (r2 : r ≠ 2)
    (r8 : r ≠ 8) (r9 : r ≠ 9) (v : BitVec 64) : LxQ x (updX y r v) := by
  obtain ⟨hc, h2, h8, h9⟩ := h
  refine ⟨fun j hj => ?_, ?_, ?_, ?_⟩
  · have : j ≠ r := fun e => hj (e ▸ hr)
    simp only [updX, this, _root_.false_and, if_false]; exact hc j hj
  all_goals simp only [updX]; split <;> first | omega | assumption

omit G HG in
theorem LxQ.call {x y x' : Nat → BitVec 64} {l : List Nat} (hy : LxQ x y) (hc : Clobbers y x' l)
    (hl : ∀ j ∈ l, j ∈ callerSaved) : LxQ x x' := by
  obtain ⟨hy, y2, y8, y9⟩ := hy
  refine ⟨hy.trans (hc.mono fun j h => ?_), ?_, ?_, ?_⟩
  · have := hl j h
    simp only [lxClobP, lxClob, callerSaved, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    omega
  all_goals first
    | (rw [hc 2 (fun h => by have := hl 2 h; simp [callerSaved] at this), y2])
    | (rw [hc 8 (fun h => by have := hl 8 h; simp [callerSaved] at this), y8])
    | (rw [hc 9 (fun h => by have := hl 9 h; simp [callerSaved] at this), y9])

omit G HG in
theorem LxQ.toR {x y : Nat → BitVec 64} (h : LxQ x y) (h21 : y 21 = x 21) (h22 : y 22 = x 22)
    (h23 : y 23 = x 23) : LxR x y := by
  refine ⟨fun j hj => ?_, h.2⟩
  by_cases a : j = 21; · subst a; exact h21
  by_cases b : j = 22; · subst b; exact h22
  by_cases c : j = 23; · subst c; exact h23
  exact h.1 j (by simp only [lxClobP, List.mem_cons, a, b, c, false_or]; exact hj)

macro "lxq" h:term : tactic => `(tactic| repeat' (first | exact $h |
  refine LxQ.upd ?_ (by decide) (by decide) (by decide) (by decide) _))

/-- `lex`'s frame with `s5`–`s7` saved. -/
abbrev lxFrP (x : Nat → BitVec 64) : IP :=
  iprop(slots (x 2 - 1536) 180 ∗ slots (x 2 - 96) 3 ∗ sv (x 2 - 72) (x 23) ∗ sv (x 2 - 64) (x 22) ∗
    sv (x 2 - 56) (x 21) ∗ sv (x 2 - 48) (x 20) ∗ sv (x 2 - 40) (x 19) ∗
    sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1))

omit HG in
theorem lx_s6 (s : Addr) : slots (s - 96) 6 ⊢
    slots (s - 96) 3 ∗ (∃ w, sv (s - 72) w) ∗ (∃ w, sv (s - 64) w) ∗ ∃ w, sv (s - 56) w := by
  iintro H
  ihave ⟨H3, H⟩ := (slots_split (a := s - 96) (b := s - 72) 3 3 (by bv_omega)).1 $$ H
  ihave ⟨A, H⟩ := slots_succ.1 $$ H
  ihave ⟨B, H⟩ := slots_succ.1 $$ H
  ihave ⟨C, -⟩ := slots_succ.1 $$ H
  rw [show s - 72 + 8 = s - 64 by bv_omega, show s - 64 + 8 = s - 56 by bv_omega]
  iframe

omit HG in
theorem lx_s6' (s : Addr) (a b c : BitVec 64) :
    slots (s - 96) 3 ∗ sv (s - 72) a ∗ sv (s - 64) b ∗ sv (s - 56) c ⊢ slots (s - 96) 6 := by
  iintro ⟨H3, A, B, C⟩
  iapply (slots_split (a := s - 96) (b := s - 72) 3 3 (by bv_omega)).2
  iframe H3
  simp only [slots]
  rw [show s - 72 + 8 = s - 64 by bv_omega, show s - 64 + 8 = s - 56 by bv_omega]
  isplitl [A]; · iexists _; iexact A
  isplitl [B]; · iexists _; iexact B
  isplitl [C]; · iexists _; iexact C
  iempintro

omit HG in
theorem cstr_dropQ {a : Addr} {p : Perm} {s : List Byte} (k : Nat) (hk : k ≤ s.length) :
    cstrQ a .discard p s ⊢ cstrQ (a + BitVec.ofNat 64 k) .discard p (s.drop k) := by
  unfold cstrQ; iintro ⟨%h0, H⟩; isplitr
  · ipureintro; exact fun h => h0 (List.mem_of_mem_drop h)
  ihave ⟨-, H⟩ := (bytesQ_split (s ++ [0]) k a).1 $$ H
  rw [List.drop_append_of_le_length hk, Nat.min_eq_left (by simp; omega)]; iexact H

section lexp
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1536 ≤ (x 2).toNat)
  (hal : (x 10).toNat % 8 = 0) (hal11 : (x 11).toNat % 8 = 0) (hbs : bs.length ≤ 2 ^ 30)

include hx0 hsp hal hal11 hbs in
set_option maxHeartbeats 8000000 in
/-- `400008d8`: the punctuator `src[o, o + n)` matched. -/
theorem lex_pcm {y g : Nat → BitVec 64} {o n : Nat} {ln : BitVec 32}
    (hy : LxQ x y) (hg : FAgS f g) (h18 : y 18 = src + BitVec.ofNat 64 o)
    (h19 : y 19 = ln.signExtend 64) (h22 : y 22 = BitVec.ofNat 64 n) (h13 : y 13 = 0)
    (hn : o + n ≤ bs.length) :
    ⊢ textCode -∗ lexK x f Φ fa src bs -∗ lxFrP x -∗ tokZ (x 10) -∗ cpVarsF fa -∗ rtWorld -∗
      lxAt (x 11) src bs o ln -∗ WP (AExpr.run ⟨&lex+0x37c#64, y, g⟩) {{ Φ }} := by
  have h2 := hy.2.1
  have h8 := hy.2.2.1
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #Hc K ⟨Hs, H3, S23, S22, S21, S20, S19, S18, S9, S8, S1⟩ HT HV HW HL
  ihave ⟨%hlo, HLp, HLn⟩ := lxAt_eq.1 $$ HL
  sl_step Hc
  sl_step Hc
  sl_step Hc with S21
  all_goals try (first | bv_omega | (rw [h2]; bv_omega))
  sl_step Hc with S22
  all_goals try (first | bv_omega | (rw [h2]; bv_omega))
  sl_step Hc with S23
  all_goals try (first | bv_omega | (rw [h2]; bv_omega))
  sl_step Hc
  all_goals try (first | bv_omega | (rw [h8]; bv_omega))
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hw' : LxR x w := by
    refine LxQ.toR ?_ (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp)
    rw [← hw]; lxq hy
  have hsum : src + BitVec.ofNat 64 o + BitVec.ofNat 64 n = src + BitVec.ofNat 64 (o + n) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  iapply lex_fin (y := w) (o := o) (o' := o + n) (sb := []) hw' (hg.upd 10 (Or.inl rfl) _) hsp hal
    (by rw [← hw]; sl_simp; rw [h18, h22, hsum]) (by rw [← hw]; sl_simp; exact h18)
    (by rw [← hw]; sl_simp; exact h19) (by omega) (by omega) (by simp)
    (by rw [← hw]; sl_simp; rw [h13]; rfl) $$ Hc K [Hs H3 S23 S22 S21 S20 S19 S18 S9 S8 S1] HT
    [HLp HLn] HV HW []
  · isplitl [Hs]; · iexact Hs
    isplitl [H3 S23 S22 S21]; · iapply lx_s6' (x 2); iframe
    iframe
  · iapply lxAt_eq.2; isplitr; · ipureintro; exact hn
    isplitl [HLp]; · rw [← hsum, ← h18, ← h22]; iexact HLp
    iexact HLn
  · ileft; ipureintro; rw [← hw]; sl_simp; (try rw [hy0]); decide

include hx0 hgp hsp hsl in
set_option maxHeartbeats 8000000 in
/-- `4000096c`: no punctuator matches, `syntax_error("unexpected character '%c'", s4)`. -/
theorem lex_pce {y g : Nat → BitVec 64} (hy : LxQ x y) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ lxFrP x -∗ cpVarsF fa -∗ rtWorld -∗
      WP (AExpr.run ⟨&lex+0x410#64, y, g⟩) {{ Φ }} := by
  have h2 := hy.2.1
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy.1 3 (by decide)).trans hgp
  iintro #HC #HΦ ⟨Hs, -⟩ HV HW
  ihave #HR := cCtx_rt $$ HC
  ihave #HI := rtCtx_ro $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave #Hc := rtCtx_code $$ HR
  ihave #HM := roImg_str (pm := pm) 56 _ uc_img (by unfold postTextLen; omega) $$ HI
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  iapply syntax_error_spec (x := v) (pm := pm) (pf := pm) (dqf := .discard) (fs := ucA ++ 37 :: [99, 39])
    (ss := []) (by rw [← hv]; sl_simp; try exact hy0) (by rw [← hv]; sl_simp; exact hy3)
    (by rw [← hv]; sl_simp; rw [h2]; bv_omega) (by rw [← hv]; sl_simp; rw [h2]; bv_omega) hpm
    (by decide +kernel) (by decide) (uc_fmt _ (by simp)) $$ HC HV [Hs] HW [HM] [] HΦ
  · rw [← hv]; sl_simp; rw [h2, show x 2 - 96 - 1440 = x 2 - 1536 by bv_omega]; iexact Hs
  · rw [show v 10 = &_etext#64 + BitVec.ofNat 64 56 by rw [← hv]; sl_simp; try rfl]
    rw [show (&_etext#64 + BitVec.ofNat 64 56 : BitVec 64) = &rodata+0x38#64 by decide] at *
    iexact HM
  · simp only [strsAt]; iempintro

include hx0 hgp hsp hsl hal hal11 hbs in
set_option maxHeartbeats 16000000 in
/-- `400008c0`: compare `src + o` against table entry `i`. -/
theorem lex_pcl {o : Nat} {ln : BitVec 32} (ho : o ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      ∀ i y g, ⌜LxQ x y ∧ FAgS f g ∧ y 18 = src + BitVec.ofNat 64 o ∧ y 19 = ln.signExtend 64 ∧
        y 21 = &puncts#64 + BitVec.ofNat 64 (8 * (i + 1)) ∧
        y 22 = BitVec.ofNat 64 (pcS i).length ∧ y 23 = pcW i ∧ i < 48⌝ -∗
      lexK x f Φ fa src bs -∗ lxFrP x -∗ tokZ (x 10) -∗ cpVarsF fa -∗ rtWorld -∗
      lxAt (x 11) src bs o ln -∗ WP (AExpr.run ⟨&lex+0x364#64, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb
  ihave #HR := cCtx_rt $$ HC
  ihave #HI := rtCtx_ro $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave #Hc := rtCtx_code $$ HR
  ihave #Hd := cstr_dropQ o ho $$ Hb
  iloeb as IH
  iintro %i %y %g %⟨hy, hg, h18, h19, h21, h22, h23, hi⟩ K HF HT HV HW HL
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hli := (pc_strs i hi).2.2.2.2.2
  ihave #HP := pc_cstr (pm := pm) i hi $$ HI
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hzy : LxQ x z := by rw [← hz]; lxq hy
  have hz0 : z 0 = 0 := by rw [← hz]; sl_simp; try exact hy0
  iapply strncmp_spec z g .discard .discard rwPerm pm rfl hpm (bs.drop o) (pcS i) hz0 Φ $$ Hc [] [] [-]
  · rw [← hz]; sl_simp; rw [h18]; iexact Hd
  · rw [← hz]; sl_simp; rw [h23]; iexact HP
  iintro - - %x' %⟨hcz, hres⟩
  have hx' : LxQ x x' := hzy.call hcz (by decide)
  have hn12 : (z 12).toNat = (pcS i).length := by
    rw [← hz]; sl_simp; rw [h22]; simp; omega
  have zk : ∀ r, r ∉ cmpRegs → x' r = y r → True := fun _ _ _ => trivial
  have x18 : x' 18 = src + BitVec.ofNat 64 o := by rw [hcz 18 (by decide), ← hz]; sl_simp; exact h18
  have x19 : x' 19 = ln.signExtend 64 := by rw [hcz 19 (by decide), ← hz]; sl_simp; exact h19
  have x21 : x' 21 = &puncts#64 + BitVec.ofNat 64 (8 * (i + 1)) := by
    rw [hcz 21 (by decide), ← hz]; sl_simp; exact h21
  have x22 : x' 22 = BitVec.ofNat 64 (pcS i).length := by rw [hcz 22 (by decide), ← hz]; sl_simp; exact h22
  have x0' : x' 0 = 0 := (hx'.1 0 (by decide)).trans hx0
  rw [show z 1 &&& ~~~1#64 = &lex+0x374#64 by rw [← hz]; sl_simp; try rfl]
  sl_step Hc
  sl_step Hc
  sl_cases hnz
  · ihave Ht := pc_rd (pm := pm) (i + 1) (by omega) $$ HI
    sl_step Hc with Ht
    all_goals try (rw [x21]; simp only [BitVec.ofNat_add, BitVec.add_assoc]; done)
    sl_step Hc
    sl_step Hc
    sl_cases hw0
    all_goals try simp only [x0'] at hw0
    · sl_regs v hv
      iapply lex_pce hx0 hgp hsp hsl (y := v) (by rw [← hv]; lxq hx') $$ HC HΦ HF HV HW
    have hi' : i + 1 < 48 := by
      rcases Nat.lt_or_ge (i + 1) 48 with h | h
      · exact h
      · exfalso; rw [show i + 1 = 48 by omega, pc_end] at hw0; exact hw0 rfl
    ihave #HP' := pc_cstr (pm := pm) (i + 1) hi' $$ HI
    sl_step Hc
    sl_step Hc
    sl_regs u hu
    have hux : LxQ x u := by rw [← hu]; lxq hx'
    have hu0 : u 0 = 0 := by rw [← hu]; sl_simp; try exact x0'
    iapply strlen_spec u g .discard pm hpm (pcS (i + 1)) hu0 Φ $$ Hc [] [-]
    · rw [show u 10 = pcW (i + 1) by rw [← hu]; try sl_simp]; iexact HP'
    iintro - %x3 %⟨hc3, h310⟩
    rw [show u 1 &&& ~~~1#64 = &lex+0x360#64 by rw [← hu]; sl_simp; try rfl]
    sl_step Hc
    sl_regs w hw
    have hli' := (pc_strs (i + 1) hi').2.2.2.2.2
    iapply IH $$ %(i + 1) %w %g %⟨by rw [← hw]; lxq (hux.call hc3 (by decide)), hg,
      by rw [← hw]; sl_simp; rw [hc3 18 (by decide), ← hu]; sl_simp; exact x18,
      by rw [← hw]; sl_simp; rw [hc3 19 (by decide), ← hu]; sl_simp; exact x19,
      by rw [← hw]; sl_simp; rw [hc3 21 (by decide), ← hu]; sl_simp; rw [x21]
         simp only [BitVec.add_assoc]; bv_omega,
      by rw [← hw]; sl_simp; rw [h310],
      by rw [← hw]; sl_simp; rw [hc3 23 (by decide), ← hu]; sl_simp, hi'⟩ K HF HT HV HW HL
  sl_regs w hw
  try simp only [x0'] at hnz
  have hm := hres (by simpa using hnz)
  rw [hn12, List.length_drop, Nat.min_self] at hm
  have hon : o + (pcS i).length ≤ bs.length := by
    generalize (pcS i).length = n at hm hli; omega
  iapply lex_pcm hx0 hsp hal hal11 hbs (y := w) (o := o) (n := (pcS i).length)
    (by rw [← hw]; lxq hx') hg (by rw [← hw]; sl_simp; exact x18) (by rw [← hw]; sl_simp; exact x19)
    (by rw [← hw]; sl_simp; exact x22) (by rw [← hw]; sl_simp; simpa using hnz)
    hon $$ Hc K HF HT HV HW HL

include hx0 hgp hsp hsl hal hal11 hbs in
set_option maxHeartbeats 8000000 in
/-- `40000884`: a punctuator at `src + o`. -/
theorem lex_punct {y g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32}
    (hy : LxR x y) (hg : FAgS f g) (h18 : y 18 = src + BitVec.ofNat 64 o)
    (h19 : y 19 = ln.signExtend 64) (ho : o ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ lxP x f Φ fa src bs -∗
      lxAt (x 11) src bs o ln -∗ WP (AExpr.run ⟨&lex+0x328#64, y, g⟩) {{ Φ }} := by
  have h2 := hy.2.1
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #HC #HΦ #Hb ⟨K, ⟨Hs, H6, S20, S19, S18, S9, S8, S1⟩, HT, HV, HW⟩ HL
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨H3, ⟨%a, A⟩, ⟨%b, B⟩, ⟨%c, C⟩⟩ := lx_s6 (x 2) $$ H6
  sl_step Hc with C
  all_goals try (first | bv_omega | (rw [h2]; bv_omega))
  sl_step Hc
  sl_step Hc
  sl_step Hc with B
  all_goals try (first | bv_omega | (rw [h2]; bv_omega))
  sl_step Hc with A
  all_goals try (first | bv_omega | (rw [h2]; bv_omega))
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  iapply lex_pcl hx0 hgp hsp hsl hal hal11 hbs (o := o) (ln := ln) ho $$ HC HΦ Hb %0 %w %g
    %⟨by rw [← hw]; lxq hy.toQ, hg, by rw [← hw]; sl_simp; exact h18, by rw [← hw]; sl_simp; exact h19,
      by rw [← hw]; sl_simp; try rfl, by rw [← hw]; sl_simp; rw [pc_len0]; try rfl,
      by rw [← hw]; sl_simp; try rfl, by decide⟩ K
    [Hs H3 A B C S20 S19 S18 S9 S8 S1] HT HV HW HL
  unfold lxFrP
  rw [← hy.1 21 (by decide), ← hy.1 22 (by decide), ← hy.1 23 (by decide)]
  iframe

end lexp

end JuicySteak.Sep
