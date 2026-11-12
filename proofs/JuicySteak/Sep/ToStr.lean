import JuicySteak.Sep.Value
import JuicySteak.Sep.Snprintf

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

/-! ## `to_string`'s state -/

abbrev njA : Addr := &njoining#64
abbrev joinA : Addr := &joining#64

/-- `njoining = nj` and the `joining` stack. -/
def joinSt (nj : Nat) : IP :=
  iprop(⌜nj ≤ 1000⌝ ∗ ptsN njA (.own 1) rwPerm 4 (BitVec.ofNat 32 nj) ∗ slots joinA 1000)

/-- The stack words `to_string` needs at join depth `nj`. -/
def tsW (nj : Nat) : Nat := 202 + 32 * (1000 - nj)

omit G HG in
theorem tsW_ge (nj : Nat) : 202 ≤ tsW nj := by unfold tsW; omega

/-- The continuation of `to_string`. -/
abbrev tsK (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) : IP :=
  iprop(∀ x' f' cs, ⌜Clobbers x x' callerSaved ∧ FAgS f f'⌝ -∗ objAt (x' 10) (.str cs) -∗
    slots (x 2 - BitVec.ofNat 64 (8 * tsW nj)) (tsW nj) -∗ rtWorld -∗ joinSt nj -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

/-- `to_string`'s frame: 28 scratch words and the saved `s2`, `s1`, `s0`, `ra`. -/
abbrev tsF (x : Nat → BitVec 64) : IP :=
  iprop(slots (x 2 - 256) 28 ∗ sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗
    sv (x 2 - 8) (x 1))

/-- The state inside `to_string`. -/
abbrev tsM (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) : IP :=
  iprop(tsF x ∗ slots (x 2 - BitVec.ofNat 64 (8 * tsW nj)) (tsW nj - 32) ∗ rtWorld ∗ joinSt nj ∗
    tsK x f nj Φ)

/-- Registers inside `to_string`. -/
def TS (x y : Nat → BitVec 64) : Prop :=
  Clobbers x y (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) ∧ y 2 = x 2 - 256

omit HG in
/-- Take one word out of `slots`, with a wand to put it back. -/
theorem slot_at {a b : Addr} (i k : Nat) (hi : i < k) (hb : b = a + BitVec.ofNat 64 (8 * i)) :
    slots a k ⊢ word8 b ∗ (word8 b -∗ slots a k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = i + (j + 1) := ⟨k - i - 1, by omega⟩
  iintro H
  ihave ⟨H1, H2⟩ := (slots_split (a := a) (b := b) i (j + 1) hb).1 $$ H
  ihave ⟨Hw, H2⟩ := slots_succ.1 $$ H2
  iframe Hw
  iintro Hw
  iapply (slots_split (a := a) (b := b) i (j + 1) hb).2
  iframe H1
  iapply slots_succ.2
  iframe

set_option maxHeartbeats 4000000 in
/-- `40008c04`: `to_string`'s out-of-memory exit. -/
theorem ts_c04 {y g : Nat → BitVec 64} {os : OS} {pm : Perm} {Φ : Byte → IP}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hsl : 128 ≤ (y 2).toNat) :
    ⊢ textCode -∗ □ rtRo pm -∗ slots (y 2 - 128) 16 -∗ word8 (y 2 + 136) -∗ osIs os -∗ stdStreams os -∗
      Φ 1 -∗ WP (AExpr.run ⟨&to_string+0x710#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR Hs ⟨%w, Hw⟩ Hos ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hout⟩ HΦ
  sl_step Hc with Hpe
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hw
  sl_step Hc
  iapply fwrite_spec (bs := oomMsg) (fd := fe) (by sl_simp; try exact hy0) (by sl_simp; try exact hsp) hout.2.1 (by sl_simp; rfl) hpm $$ Hc [Hs] Hos [HFe] []
  · sl_simp; iexact Hs
  · sl_simp; iexact HFe
  · icases HR with ⟨#HR, -⟩; sl_simp; iexact HR
  iintro %os' %x' %pos' %⟨hc, hs⟩ Hs Hos HFe -
  sl_simp
  sl_step Hc
  sl_step Hc
  have h2 : x' 2 = y 2 := by rw [hc 2 (by decide)]; sl_simp
  ihave ⟨-, Hs⟩ := (slots_split (a := y 2 - 128) (b := y 2 - 80) 6 10 (by bv_omega)).1 $$ Hs
  iapply libc_exit_spec (by sl_simp; rw [hc 0 (by decide)]; sl_simp; try exact hy0)
    (by sl_simp; rw [h2]; exact hsp) (by sl_simp; rw [hc 3 (by decide)]; sl_simp; exact hy3) $$ Hc [Hs] Hos [Hpo Hpe HFo HFe] [HΦ]
  · sl_simp; rw [h2]; iexact Hs
  · iexists po, pe, fo, uo, ao, fe, ue, ae, qo, pos'
    iframe Hpo Hpe HFo HFe
    ipureintro; exact ⟨hout.1.of_same hs, hout.2.1.of_same hs, hout.2.2⟩
  · have h0 : x' 0 = 0 := by rw [hc 0 (by decide)]; sl_simp; try exact hy0
    sl_simp; (try rw [h0]); iexact HΦ

set_option hygiene false in
/-- Store into word `i` of the frame slots `HF`. -/
macro "ts_st" i:num : tactic => `(tactic| (
  ihave ⟨⟨%w, Hw⟩, HF⟩ := slot_at (a := y 2) (b := y 2 + BitVec.ofNat 64 (8 * $i)) $i 28 (by omega) rfl $$ HF
  sl_step Hc with Hw
  ihave HF := HF $$ [Hw]
  · iexists _; iexact Hw))

set_option maxHeartbeats 4000000 in
/-- `40008be0`, `40008c28`: spill the callee-saved registers and exit out of memory. -/
theorem ts_oom {y g : Nat → BitVec 64} {os : OS} {pm : Perm} {Φ : Byte → IP} (pc : Addr)
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hsl : 128 ≤ (y 2).toNat) (hpc : pc = &to_string+0x6ec#64 ∨ pc = &to_string+0x744#64) :
    ⊢ textCode -∗ □ rtRo pm -∗ slots (y 2 - 128) 16 -∗ slots (y 2) 28 -∗ osIs os -∗ stdStreams os -∗
      Φ 1 -∗ WP (AExpr.run ⟨pc, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR Hs HF Hos HS HΦ
  rcases hpc with rfl | rfl
  · ts_st 27; ts_st 26; ts_st 25; ts_st 24; ts_st 23; ts_st 22; ts_st 21; ts_st 20; ts_st 19
    ihave ⟨Hw, -⟩ := slot_at (a := y 2) (b := y 2 + 136) 17 28 (by omega) rfl $$ HF
    iapply ts_c04 hy0 hy3 hsp hpm hsl $$ Hc HR Hs Hw Hos HS HΦ
  · ts_st 27; ts_st 26; ts_st 25; ts_st 24; ts_st 23; ts_st 22; ts_st 21; ts_st 19
    sl_step Hc
    ihave ⟨Hw, -⟩ := slot_at (a := y 2) (b := y 2 + 136) 17 28 (by omega) rfl $$ HF
    iapply ts_c04 hy0 hy3 hsp hpm hsl $$ Hc HR Hs Hw Hos HS HΦ

omit G HG in
theorem nul_split : ∀ (ws : List Byte), (∃ i, i < ws.length ∧ ws.getD i 0 = 0) →
    ∃ s r, 0 ∉ s ∧ ws = s ++ 0 :: r
  | [], ⟨i, hi, _⟩ => absurd hi (by simp)
  | b :: ws, ⟨i, hi, h⟩ => by
    by_cases hb : b = 0
    · exact ⟨[], ws, by simp, by simp [hb]⟩
    · cases i with
      | zero => simp at h; exact absurd h hb
      | succ i =>
        obtain ⟨s, r, h0, rfl⟩ := nul_split ws ⟨i, by simpa using hi, by simpa using h⟩
        exact ⟨b :: s, r, by simp only [List.mem_cons, not_or]; exact ⟨fun e => hb e.symm, h0⟩, rfl⟩

omit HG in
theorem stdStreams_same {os os' : OS} (h : SameFds os os') : stdStreams os ⊢ stdStreams os' := by
  iintro ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %⟨ho, he, hnz⟩⟩
  iexists po, pe, fo, uo, ao, fe, ue, ae, qo, qe
  iframe; ipureintro; exact ⟨ho.of_same h, he.of_same h, hnz⟩

omit G HG in
theorem fmt_d (a : List (BitVec 64)) (h : 1 ≤ a.length) : ∃ mr, FmtS [37, 100] a [] mr ∧ mr ≤ 64 := by
  have hd := FmtS.dir [100] a [] [] 26 0 ?_ (FmtS.nil _)
  · exact ⟨_, hd, by decide⟩
  · simp [DirS, parseDir, pw, pflags, pnum, pprec, plen, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA,
      Dir.nargs, intMax, h]

/-- `"function "`. -/
def fnPre : List Byte := [102, 117, 110, 99, 116, 105, 111, 110, 32]

/-- The rest of `"function %s() { [bytecode] }"` after `%s(`. -/
def fnQ : List Byte := [41, 32, 123, 32, 91, 98, 121, 116, 101, 99, 111, 100, 101, 93, 32, 125]
/-- The rest of `"function %s() { [native code] }"` after `%s(`. -/
def natQ : List Byte := [41, 32, 123, 32, 91, 110, 97, 116, 105, 118, 101, 32, 99, 111, 100, 101, 93, 32, 125]

omit G HG in
theorem named_fmt (q : List Byte) (hp : 37 ∉ q) (a : BitVec 64) (args : List (BitVec 64))
    (s : List Byte) {dq : DFrac} {pm : Perm} (ha : a ≠ 0) (hpm : pm.r = true) (h0 : 0 ∉ s) :
    FmtS (fnPre ++ 37 :: 115 :: 40 :: q) (a :: args) [⟨a, dq, pm, s⟩]
      (fnPre.length + (s.length + ((40 :: q).length + 0))) := by
  have hp' : parseDir ((115 : Byte) :: (40 : Byte) :: q) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := 40 :: q } := by rfl
  refine FmtS.lits _ (by decide) ?_
  refine (show [(⟨a, dq, pm, s⟩ : StrR)] = [⟨a, dq, pm, s⟩] ++ [] from rfl) ▸ FmtS.dir _ _ _ _ _ _ ?_ ?_
  · unfold DirS; rw [hp']
    simp [Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot, hpm]
    exact ⟨ha, fun _ => h0⟩
  · rw [hp']
    simp only [Dir.hasArg, Dir.isInt, Dir.nargs]
    have := FmtS.lits (40 :: q) (by simp; exact hp) (FmtS.nil args)
    rw [List.append_nil] at this
    exact this

section ts
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * tsW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

omit HG hx0 hgp hsp hsl in
theorem ts_close (x : Nat → BitVec 64) (W : Nat) (hW : 32 ≤ W) (hsl : 8 * W ≤ (x 2).toNat) :
    slots (x 2 - BitVec.ofNat 64 (8 * W)) (W - 32) ∗ slots (x 2 - 256) 28 ∗ sv (x 2 - 32) (x 18) ∗
      sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1) ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * W)) W := by
  iintro ⟨Hl, Hs, H0, H1, H2, H3⟩
  obtain ⟨V, rfl⟩ : ∃ V, W = V + 32 := ⟨W - 32, by omega⟩
  rw [show V + 32 - 32 = V by omega]
  iapply (slots_split (a := x 2 - BitVec.ofNat 64 (8 * (V + 32))) (b := x 2 - 256) V 32 (by bv_omega)).2
  iframe Hl
  iapply (slots_split (a := x 2 - 256) (b := x 2 - 32) 28 4 (by bv_omega)).2
  iframe Hs
  iapply slots_succ.2; isplitl [H0]; · iexists _; iexact H0
  iapply slots_succ.2; isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
  iapply slots_succ.2; isplitl [H2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H2
  iapply slots_succ.2; isplitl [H3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H3
  simp only [slots]; iempintro

set_option maxHeartbeats 4000000 in
/-- `400086dc`: return `s0`. -/
theorem ts_ret {y g : Nat → BitVec 64} {cs : List Byte} (hy : TS x y) (hg : FAgS f g) :
    ⊢ textCode -∗ objAt (y 8) (.str cs) -∗ tsM x f nj Φ -∗
      WP (AExpr.run ⟨&to_string+0x1ec#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hy, hy2⟩ := hy
  iintro #Hc #Ho ⟨⟨Hs, H0, H1, H2, H3⟩, Hl, HW, HJ, K⟩
  sl_step Hc with H3
  sl_step Hc
  sl_step Hc with H2
  sl_step Hc with H1
  sl_step Hc with H0
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  iapply K $$ %z %g %cs [] [] [Hl Hs H0 H1 H2 H3] HW HJ
  · ipureintro; exact ⟨by rw [← hz]; restore_clob hy, hg⟩
  · rw [← hz]; sl_simp; iexact Ho
  · iapply ts_close x (tsW nj) (by have := tsW_ge nj; omega) hsl
    iframe

omit HG hx0 hgp hsp hsl in
/-- The frame with the 64-byte buffer at `sp + 64` holding `buf`. -/
theorem tsB_close (x : Nat → BitVec 64) {buf : List Byte} (hl : buf.length = 64) :
    slots (x 2 - 256) 8 ∗ bytesAt (x 2 - 192) rwPerm buf ∗ slots (x 2 - 128) 12 ⊢ slots (x 2 - 256) 28 := by
  iintro ⟨H0, Hb, H2⟩
  ihave Hb := bytes_slots 8 _ buf (by omega) $$ Hb
  iapply (slots_split (a := x 2 - 256) (b := x 2 - 192) 8 20 (by bv_omega)).2
  iframe H0
  iapply (slots_split (a := x 2 - 192) (b := x 2 - 128) 8 12 (by bv_omega)).2
  iframe

omit HG hx0 hgp hsp hsl in
theorem tsB_open (x : Nat → BitVec 64) :
    slots (x 2 - 256) 28 ⊢ slots (x 2 - 256) 8 ∗ anyBytes (x 2 - 192) 64 ∗ slots (x 2 - 128) 12 := by
  iintro H
  ihave ⟨H0, H⟩ := (slots_split (a := x 2 - 256) (b := x 2 - 192) 8 20 (by bv_omega)).1 $$ H
  ihave ⟨H1, H2⟩ := (slots_split (a := x 2 - 192) (b := x 2 - 128) 8 12 (by bv_omega)).1 $$ H
  ihave H1 := slots_any 8 _ $$ H1
  iframe

/-- The state with the buffer at `sp + 64` holding `buf`. -/
abbrev tsMB (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) (buf : List Byte) : IP :=
  iprop((slots (x 2 - 256) 8 ∗ bytesAt (x 2 - 192) rwPerm buf ∗ slots (x 2 - 128) 12) ∗
    (sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1)) ∗
    slots (x 2 - BitVec.ofNat 64 (8 * tsW nj)) (tsW nj - 32) ∗ rtWorld ∗ joinSt nj ∗ tsK x f nj Φ)

set_option maxHeartbeats 8000000 in
/-- `400086a0`: `return str_new(buf, strlen(buf))`, inlined. -/
theorem ts_tail {y g : Nat → BitVec 64} {s r : List Byte} (hy : TS x y) (hg : FAgS f g)
    (h9 : y 9 = x 2 - 192) (hs : 0 ∉ s) (hl : s.length + 1 + r.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsMB x f nj Φ (s ++ 0 :: r) -∗
      WP (AExpr.run ⟨&to_string+0x1a8#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hy, hy2⟩ := hy
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy 3 (by decide)).trans hgp
  have hW := tsW_ge nj
  iintro #HC #HΦ ⟨⟨HF0, Hb, HF2⟩, HSv, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave ⟨Hb, Hr⟩ := (show bytesAt (x 2 - 192) rwPerm (s ++ 0 :: r) ⊢ bytesAt (x 2 - 192) rwPerm (s ++ [0]) ∗
      bytesAt (x 2 - 192 + BitVec.ofNat 64 (s ++ [0]).length) rwPerm r from by
    rw [show s ++ 0 :: r = (s ++ [0]) ++ r by simp only [List.append_assoc, List.cons_append, List.nil_append]]
    exact (bytesQ_append _ _ _).1) $$ Hb
  sl_step Hc
  sl_step Hc
  sl_regs y1 ey1
  iapply strlen_spec y1 g (.own 1) rwPerm rfl s (by subst ey1; sl_simp; try exact hy0) Φ $$ Hc [Hb]
  · unfold cstrQ; isplitr; · ipureintro; exact hs
    subst ey1; sl_simp; rw [h9]; iexact Hb
  unfold cstrQ
  iintro ⟨-, Hb⟩ %x1 %⟨hc1, h10⟩
  subst ey1
  sl_simp
  have hx1 : ∀ j, j ≠ 10 → j ≠ 14 → j ≠ 15 → j ≠ 1 → x1 j = y j := fun j a b c d => by
    rw [hc1 j (by simp [a, b, c])]; simp [updX, a, d]
  have hL : s.length < 64 := by omega
  have hx12 : x1 2 = x 2 - 256 := (hx1 2 (by decide) (by decide) (by decide) (by decide)).trans hy2
  ihave ⟨Hl, H16⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * tsW nj)) (b := x 2 - 384)
    (tsW nj - 48) 16 (by bv_omega)).1 $$ [Hl]
  · rw [show tsW nj - 48 + 16 = tsW nj - 32 by omega]; iexact Hl
  ihave ⟨H10, H6⟩ := (slots_split (a := x 2 - 384) (b := x 2 - 304) 10 6 (by bv_omega)).1 $$ H16
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := (show rtWorld ⊢ iprop(∃ os, osIs os ∗ stdStreams os ∗
    errno ∗ allocInv ∗ heapInv ∗ bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld) from .rfl) $$ HW
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iapply malloc_spec _ g os (by sl_simp; rw [hx1 0 (by decide) (by decide) (by decide) (by decide)]; exact hy0)
    (by sl_simp; rw [hx1 3 (by decide) (by decide) (by decide) (by decide)]; exact hy3)
    (by sl_simp; rw [hx1 2 (by decide) (by decide) (by decide) (by decide), hy2]; bv_omega) $$ Hc Hos He HA [H6]
  · sl_simp; iapply slots_mv (by bv_omega) $$ H6
  iintro %z %hc2 Hm HA H6 Hos He
  sl_simp
  try simp only [BitVec.reduceNot, BitVec.reduceAnd]
  have hz : ∀ j, j ∉ callerSaved → j ≠ 18 → j ≠ 1 → z j = y j := fun j a b c => by
    rw [hc2 j a]; simp only [updX, b, c]
    by_cases d : j = 10
    · subst d; exact absurd (by decide) a
    simp only [d]
    exact hx1 j d (fun h => a (by subst h; decide)) (fun h => a (by subst h; decide)) c
  have hz0 : z 0 = 0 := (hz 0 (by decide) (by decide) (by decide)).trans hy0
  have hz3 : z 3 = gpAddr := (hz 3 (by decide) (by decide) (by decide)).trans hy3
  have hz2 : z 2 = x 2 - 256 := (hz 2 (by decide) (by decide) (by decide)).trans hy2
  have hz9 : z 9 = x 2 - 192 := (hz 9 (by decide) (by decide) (by decide)).trans h9
  have hz18 : z 18 = BitVec.ofNat 64 s.length := by rw [hc2 18 (by decide)]; sl_simp; exact h10
  sl_step Hc
  sl_step Hc
  sl_cases hz0'
  · ihave HF := tsB_close x (buf := s ++ 0 :: r) (by simp; omega) $$ [HF0 Hb Hr HF2]
    · isplitl [HF0]; · iexact HF0
      isplitr [HF2]
      · iapply (show bytesAt (x 2 - 192) rwPerm ((s ++ [0]) ++ r) ⊢ bytesAt (x 2 - 192) rwPerm (s ++ 0 :: r) by
          simp only [List.append_assoc, List.cons_append, List.nil_append]; exact .rfl)
        iapply (bytesQ_append _ _ _).2; iframe Hr; rw [h9]; iexact Hb
      iexact HF2
    ihave HR := rtCtx_rt $$ HC
    ihave H16 := (slots_split (a := x 2 - 384) (b := x 2 - 304) 10 6 (by bv_omega)).2 $$ [H10 H6]
    · iframe H10; iapply slots_mv (by bv_omega) $$ H6
    iapply ts_oom (pm := pm) _ (by sl_simp; try exact hz0) (by sl_simp; try exact hz3) (by sl_simp; rw [hz2]; bv_omega)
      hpm (by sl_simp; rw [hz2]; bv_omega) (.inl rfl) $$ Hc HR [H16] [HF] Hos HS HΦ
    · sl_simp; rw [hz2]; iapply slots_mv (by bv_omega) $$ H16
    · sl_simp; rw [hz2]; iexact HF
  icases Hm with (%hm | Hm)
  · exact absurd hm hz0'
  rw [h10, show (BitVec.ofNat 64 s.length + 9#64).toNat = s.length + 9 by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp; omega]
  unfold mblock
  icases Hm with ⟨%hmb, Hsz, Hpad, Hm⟩
  ihave ⟨Ht, Hln, Hm, Hn⟩ := str_blk $$ Hm
  sl_step Hc
  sl_step Hc
  sl_step Hc
  ihave Hn := ptsN_mv (b := z 10 + z 18 + 8#64) (by rw [hz18]; bv_omega) $$ Hn
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  ihave ⟨Hb, H0⟩ := (bytesQ_append s [0] _).1 $$ Hb
  sl_regs w hw
  have M := memcpy_spec w g (.own 1) rwPerm rwPerm rfl rfl rfl s (List.replicate s.length 0)
    (by simp) (by omega) (by subst hw; sl_simp; rw [hz18]) (by subst hw; sl_simp; try exact hz0) Φ
  subst hw
  simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot] at M
  iapply M $$ Hc [Hb] Hm
  · rw [hz9, ← h9]; iexact Hb
  iintro Hb Hm %w' %hcw
  rw [clobbers_eq hcw (by decide)]
  simp only [List.foldl]
  sl_simp
  have hzL : Clobbers x z (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := fun j hj => by
    simp only [List.mem_cons, not_or] at hj
    rw [hz j hj.2.2.2.2.2 hj.2.2.2.2.1 hj.1]; exact hy j (by simp only [List.mem_cons, not_or]; exact hj)
  sl_regs v hv
  have hvT : TS x v := ⟨by subst hv; eclobu hzL, by subst hv; sl_simp; exact hz2⟩
  have hv8 : v 8 = z 10 := by subst hv; sl_simp
  have hv0 : v 0 = 0 := by subst hv; sl_simp; try exact hz0
  have hv3 : v 3 = gpAddr := by subst hv; sl_simp; exact hz3
  ihave Hn := (show ptsN (z 10 + z 18 + 8#64) (.own 1) rwPerm 1 0#8 ⊢
      bytesQ (z 10 + 8#64 + BitVec.ofNat 64 s.length) (.own 1) rwPerm [0] from by
    rw [ptsN_eq_bytes, hz18, show z 10 + BitVec.ofNat 64 s.length + 8#64 = z 10 + 8#64 + BitVec.ofNat 64 s.length by
      bv_omega]; exact .rfl) $$ Hn
  ihave Hm := (bytesQ_append s [0] _).2 $$ [Hm Hn]
  · iframe
  iapply wp_ptsN_user (n := 3) $$ Ht
  iintro %hu Ht
  have hp : (z 10).toNat % 16 = 0 ∧ 16 ≤ (z 10).toNat ∧ (z 10).toNat < 2 ^ 38 := by
    refine ⟨hmb.1, hmb.2.1, ?_⟩
    simpa [UserAddr, Sys.userTop] using hu.1
  ihave Ht := (show ptsN (z 10) (.own 1) rwPerm (3+1) 0#32 ⊢
    ptsN (z 10) (.own 1) rwPerm 4 (Kind.str s).code from .rfl) $$ Ht
  sl_step Hc
  sl_step Hc
  sl_regs u hu'
  have GA := gc_add_spec (LS := []) (x := u) (f := g) (Φ := Φ) (k := .str s) trivial
    (by subst hu'; sl_simp; try exact hv0) (by subst hu'; sl_simp; try exact hv3)
    (by subst hu'; sl_simp; rw [hv8]; exact hp)
  subst hu'
  try simp (disch := decide) only [updX_same, updX_ne] at GA
  iapply GA $$ Hc HH [Ht] [Hln Hm] [] [Hsz Hpad]
  · sl_simp; rw [hv8]; iexact Ht
  · simp only [objRest]
    sl_simp; rw [hv8]
    isplitr
    · ipureintro; simp only [maxStrLen]; omega
    isplitl [Hln]
    · rw [hz18, show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 s.length) = BitVec.ofNat 32 s.length by
        apply BitVec.eq_of_toNat_eq; simp; try omega]
      iexact Hln
    · iexact Hm
  · simp only [objBody]; iempintro
  · simp only [newBlk, Kind.bsz]; sl_simp; rw [hv8]; iframe
  iintro %y' %hcy HH #Ho
  rw [clobbers_eq hcy (by decide)]
  simp only [callerSaved, List.foldl]
  sl_simp
  sl_regs v' hv'
  have hvT' : TS x v' := ⟨by subst hv'; obtain ⟨h1, -⟩ := hvT; eclobu h1, by subst hv'; sl_simp; exact hvT.2⟩
  have hv8' : v' 8 = v 8 := by subst hv'; sl_simp
  ihave Ho := (show objAt (v 8) (.str s) ⊢ objAt (v' 8) (.str s) from hv8' ▸ .rfl) $$ Ho
  iapply ts_ret hx0 hgp hsp hsl hvT' hg $$ Hc Ho
  ihave HF := tsB_close x (buf := s ++ 0 :: r) (by simp; omega) $$ [HF0 Hb H0 Hr HF2]
  · isplitl [HF0]; · iexact HF0
    isplitr [HF2]
    · iapply (show bytesAt (x 2 - 192) rwPerm ((s ++ [0]) ++ r) ⊢ bytesAt (x 2 - 192) rwPerm (s ++ 0 :: r) by
        simp only [List.append_assoc, List.cons_append, List.nil_append]; exact .rfl)
      iapply (bytesQ_append _ _ _).2; iframe Hr
      iapply (bytesQ_append _ _ _).2; rw [hz9, ← h9]; iframe
    iexact HF2
  ihave H16 := (slots_split (a := x 2 - 384) (b := x 2 - 304) 10 6 (by bv_omega)).2 $$ [H10 H6]
  · iframe H10; iapply slots_mv (by bv_omega) $$ H6
  ihave Hl := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * tsW nj)) (b := x 2 - 384)
    (tsW nj - 48) 16 (by bv_omega)).2 $$ [Hl H16]
  · iframe
  rw [show tsW nj - 48 + 16 = tsW nj - 32 by omega]
  simp only [tsM, tsF]
  isplitl [HF HSv]; · iframe
  iframe
  unfold rtWorld; iexists os; iframe

omit HG hx0 hgp hsp hsl in
/-- Read/write access to the `n`-byte word at offset `i` of a byte range. -/
theorem buf_acc {a : Addr} (bs : List Byte) (i n : Nat) (h : i + n ≤ bs.length) :
    bytesAt a rwPerm bs ⊢ ptsN (a + BitVec.ofNat 64 i) (.own 1) rwPerm n
        (wordOf ((bs.drop i).take n) |>.cast (by simp; omega)) ∗
      (∀ w, ptsN (a + BitVec.ofNat 64 i) (.own 1) rwPerm n w -∗
        bytesAt a rwPerm (bs.take i ++ bytesOf n w ++ bs.drop (i + n))) := by
  iintro H
  ihave ⟨H1, Hw, H2⟩ := (bytes_word bs i n a h).1 $$ H
  iframe Hw
  iintro %w Hw
  iapply (bytesQ_set_word bs i n a w h).1
  iframe

omit hx0 hgp hsp hsl in
theorem tsM_open : tsM x f nj Φ ⊢ ∃ bs, ⌜bs.length = 64⌝ ∗ tsMB x f nj Φ bs := by
  iintro ⟨⟨Hs, HSv⟩, Hl, HW, HJ, K⟩
  ihave ⟨H0, Hb, H2⟩ := tsB_open x $$ Hs
  unfold anyBytes
  icases Hb with ⟨%bs, %hl, Hb⟩
  iexists bs; isplitr; · ipureintro; exact hl
  isplitl [H0 Hb H2]; · iframe
  iframe

omit HG hx0 hgp hsp hsl in
theorem bytesAt_congr {a : Addr} {L L' : List Byte} (h : L = L') : bytesAt a rwPerm L ⊢ bytesAt a rwPerm L' :=
  h ▸ .rfl

set_option maxHeartbeats 4000000 in
/-- `400086f8`: `"true"`. -/
theorem ts_true {y g : Nat → BitVec 64} (hy : TS x y) (hg : FAgS f g) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsM x f nj Φ -∗ WP (AExpr.run ⟨&to_string+0x208#64, y, g⟩) {{ Φ }} := by
  have hy2 := hy.2
  iintro #HC #HΦ H
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%bs, %hl, ⟨HF0, Hb, HF2⟩, HSv, Hl, HW, HJ, K⟩ := tsM_open $$ H
  sl_step Hc
  sl_step Hc
  sl_step Hc
  ihave ⟨Hw, Hk⟩ := buf_acc bs 0 4 (by omega) $$ Hb
  sl_step Hc
  ihave Hb := Hk $$ Hw
  ihave ⟨Hw, Hk⟩ := buf_acc _ 4 1 (by simp; omega) $$ Hb
  sl_step Hc
  ihave Hb := Hk $$ Hw
  sl_step Hc
  sl_regs z hz
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hzT : TS x z := ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy2⟩
  iapply ts_tail (s := [116, 114, 117, 101]) (r := bs.drop 5) hx0 hgp hsp hsl hzT hg (by subst hz; sl_simp; rw [hy2]; bv_omega) (by decide)
    (by simp; omega) $$ HC HΦ
  isplitl [HF0 Hb HF2]
  · iframe HF0 HF2
    iapply bytesAt_congr _ $$ Hb
    rw [hy0]; simp [bytesOf, List.drop_append, hl]
  iframe

set_option maxHeartbeats 4000000 in
/-- `4000879c`: `"false"`. -/
theorem ts_false {y g : Nat → BitVec 64} (hy : TS x y) (hg : FAgS f g) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsM x f nj Φ -∗ WP (AExpr.run ⟨&to_string+0x308#64, y, g⟩) {{ Φ }} := by
  have hy2 := hy.2
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #HC #HΦ H
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%bs, %hl, ⟨HF0, Hb, HF2⟩, HSv, Hl, HW, HJ, K⟩ := tsM_open $$ H
  sl_step Hc
  sl_step Hc
  ihave ⟨Hw, Hk⟩ := buf_acc bs 0 4 (by simp; omega) $$ Hb
  sl_step Hc
  ihave Hb := Hk $$ Hw
  sl_step Hc
  sl_step Hc
  ihave ⟨Hw, Hk⟩ := buf_acc _ 4 2 (by simp; omega) $$ Hb
  sl_step Hc
  ihave Hb := Hk $$ Hw
  sl_step Hc
  sl_regs z hz
  have hzT : TS x z := ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy2⟩
  iapply ts_tail (s := [102, 97, 108, 115, 101]) (r := bs.drop 6) hx0 hgp hsp hsl hzT hg
    (by subst hz; sl_simp; rw [hy2]; bv_omega) (by decide) (by simp; omega) $$ HC HΦ
  isplitl [HF0 Hb HF2]
  · iframe HF0 HF2
    iapply bytesAt_congr _ $$ Hb
    try rw [hy0]
    simp [bytesOf, List.drop_append, hl]
  iframe

set_option maxHeartbeats 4000000 in
/-- `4000884c`: `"null"`. -/
theorem ts_null {y g : Nat → BitVec 64} (hy : TS x y) (hg : FAgS f g) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsM x f nj Φ -∗ WP (AExpr.run ⟨&to_string+0x3b8#64, y, g⟩) {{ Φ }} := by
  have hy2 := hy.2
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #HC #HΦ H
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%bs, %hl, ⟨HF0, Hb, HF2⟩, HSv, Hl, HW, HJ, K⟩ := tsM_open $$ H
  sl_step Hc
  sl_step Hc
  sl_step Hc
  ihave ⟨Hw, Hk⟩ := buf_acc bs 0 4 (by simp; omega) $$ Hb
  sl_step Hc
  ihave Hb := Hk $$ Hw
  ihave ⟨Hw, Hk⟩ := buf_acc _ 4 1 (by simp; omega) $$ Hb
  sl_step Hc
  ihave Hb := Hk $$ Hw
  sl_step Hc
  sl_regs z hz
  have hzT : TS x z := ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy2⟩
  iapply ts_tail (s := [110, 117, 108, 108]) (r := bs.drop 5) hx0 hgp hsp hsl hzT hg
    (by subst hz; sl_simp; rw [hy2]; bv_omega) (by decide) (by simp; omega) $$ HC HΦ
  isplitl [HF0 Hb HF2]
  · iframe HF0 HF2
    iapply bytesAt_congr _ $$ Hb
    try rw [hy0]
    simp [bytesOf, List.drop_append, hl]
  iframe

set_option maxHeartbeats 4000000 in
/-- `40008904`: `"0"`. -/
theorem ts_zero {y g : Nat → BitVec 64} (hy : TS x y) (hg : FAgS f g) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsM x f nj Φ -∗ WP (AExpr.run ⟨&to_string+0x444#64, y, g⟩) {{ Φ }} := by
  have hy2 := hy.2
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #HC #HΦ H
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%bs, %hl, ⟨HF0, Hb, HF2⟩, HSv, Hl, HW, HJ, K⟩ := tsM_open $$ H
  sl_step Hc
  ihave ⟨Hw, Hk⟩ := buf_acc bs 0 2 (by simp; omega) $$ Hb
  sl_step Hc
  ihave Hb := Hk $$ Hw
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hzT : TS x z := ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy2⟩
  iapply ts_tail (s := [48]) (r := bs.drop 2) hx0 hgp hsp hsl hzT hg
    (by subst hz; sl_simp; rw [hy2]; bv_omega) (by decide) (by simp; omega) $$ HC HΦ
  isplitl [HF0 Hb HF2]
  · iframe HF0 HF2
    iapply bytesAt_congr _ $$ Hb
    try rw [hy0]
    simp [bytesOf, List.drop_append, hl]
  iframe

set_option maxHeartbeats 4000000 in
/-- `400088c4`: `"undefined"`, copied from the read-only data. -/
theorem ts_undef {y g : Nat → BitVec 64} (hy : TS x y) (hg : FAgS f g) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsM x f nj Φ -∗ WP (AExpr.run ⟨&to_string+0x404#64, y, g⟩) {{ Φ }} := by
  have hy2 := hy.2
  iintro #HC #HΦ H
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HU := (rtCtx_ro.trans (roImg_str 0x1dc [117, 110, 100, 101, 102, 105, 110, 101, 100]
    (by decide +kernel) (by decide))) $$ HC
  ihave ⟨-, #Hu8, -⟩ := (bytes_word _ 0 8 _ (by simp)).1 $$ HU
  ihave ⟨-, #Hu2, -⟩ := (bytes_word _ 8 2 _ (by simp)).1 $$ HU
  ihave ⟨%bs, %hl, ⟨HF0, Hb, HF2⟩, HSv, Hl, HW, HJ, K⟩ := tsM_open $$ H
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hu8
  sl_step Hc with Hu2
  sl_step Hc
  ihave ⟨Hw, Hk⟩ := buf_acc bs 0 8 (by simp; omega) $$ Hb
  sl_step Hc
  ihave Hb := Hk $$ Hw
  ihave ⟨Hw, Hk⟩ := buf_acc _ 8 2 (by simp; omega) $$ Hb
  sl_step Hc
  ihave Hb := Hk $$ Hw
  sl_step Hc
  sl_regs z hz
  have hzT : TS x z := ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy2⟩
  iapply ts_tail (s := [117, 110, 100, 101, 102, 105, 110, 101, 100]) (r := bs.drop 10) hx0 hgp hsp hsl hzT hg
    (by subst hz; sl_simp; rw [hy2]; bv_omega) (by decide) (by simp; omega) $$ HC HΦ
  isplitl [HF0 Hb HF2]
  · iframe HF0 HF2
    iapply bytesAt_congr _ $$ Hb
    simp [bytesOf, List.drop_append, hl]
    decide
  iframe

set_option maxHeartbeats 8000000 in
/-- `40008684`: `snprintf(buf, 64, "%d", (int)v)`. -/
theorem ts_int {y g : Nat → BitVec 64} (hy : TS x y) (hg : FAgS f g) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsM x f nj Φ -∗ WP (AExpr.run ⟨&to_string+0x18c#64, y, g⟩) {{ Φ }} := by
  have hy2 := hy.2
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hW := tsW_ge nj
  iintro #HC #HΦ H
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HFm := rtCtx_fmt $$ HC
  ihave #Hd := (rtCtx_ro.trans ((roImg_str 0x100c [37, 100] (by decide +kernel) (by decide)).trans
    (show _ ⊢ bytesQ &"slli    %s, %s, %d"+0x10#64 .discard pm ([37, 100] ++ [0]) from .rfl))) $$ HC
  ihave ⟨%bs, %hl, ⟨HF0, Hb, HF2⟩, HSv, Hl, HW, HJ, K⟩ := tsM_open $$ H
  rw [show tsW nj - 32 = tsW nj - 32 - 166 + 166 by omega]
  ihave ⟨Hl, Hs⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * tsW nj)) (b := x 2 - 1584)
    (tsW nj - 32 - 166) 166 (by bv_omega)).1 $$ Hl
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hdg, Hsd⟩ := (show rtWorld ⊢ iprop(∃ os, osIs os ∗ stdStreams os ∗
    errno ∗ allocInv ∗ heapInv ∗ bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld) from .rfl) $$ HW
  iterate 7 sl_step Hc
  sl_regs w hw
  have hw2 : w 2 = x 2 - 256 := by subst hw; sl_simp; exact hy2
  have hw10 : w 10 = x 2 - 192 := by subst hw; sl_simp; rw [hy2]; bv_omega
  have hw12 : w 12 = &"slli    %s, %s, %d"+0x10#64 := by subst hw; sl_simp
  have hw11 : w 11 = 64#64 := by subst hw; sl_simp
  have hwT : TS x w := ⟨by subst hw; eclobu hy.1, hw2⟩
  iapply snprintf_spec (x := w) (f := g) (os := os) (m := 64) (dqf := .discard) (pf := pm) (fs := [37, 100])
    (ss := []) (by subst hw; sl_simp; try exact hy0) (by rw [hw2]; bv_omega) hpm (by decide) (by decide) pm hpm
    (by simp only [snArgs]; exact fmt_d _ (by simp)) (by rw [hw11]; decide) (by rw [hw11]; decide)
    (by rw [hw2]; bv_omega) (ws0 := bs) (by rw [hw11]; simpa using hl) $$ Hc HFm [Hs] Hos [Hb] [] [] Hbn Hdg
  · rw [hw2]; iapply slots_mv (by bv_omega) $$ Hs
  · rw [hw10]; iexact Hb
  · rw [hw12]; iexact Hd
  · simp only [strsAt]; iempintro
  iintro %os' %x' %f' %out %ws %⟨hcl, hfa, hsf, -, -, hso, -⟩ Hs Hos Hb - - Hbn Hdg
  obtain ⟨hwl, -, hw0⟩ := hso
  rw [hw11] at hwl hw0
  obtain ⟨s, r, hs0, rfl⟩ := nul_split ws ⟨_, by simp at hwl ⊢; omega, hw0⟩
  have hxT : TS x x' := ⟨Clobbers.trans hwT.1 (Clobbers.mono hcl (by simp [callerSaved])),
    by rw [hcl 2 (by decide), hw2]⟩
  have hx1 : x' 9 = x 2 - 192 := by rw [hcl 9 (by decide)]; subst hw; sl_simp; rw [hy2]; bv_omega
  have hpc : w 1 &&& 18446744073709551614#64 = &to_string+0x1a8#64 := by subst hw; sl_simp
  rw [hpc]
  iapply ts_tail (s := s) (r := r) hx0 hgp hsp hsl hxT (fun r a b c => (hfa r a).trans (hg r a b c)) hx1 hs0
    (by simp at hwl; omega) $$ HC HΦ
  isplitl [HF0 Hb HF2]
  · iframe HF0 HF2; rw [hw10] at *; iexact Hb
  isplitl [HSv]; · iexact HSv
  isplitl [Hl Hs]
  · ihave Hs := slots_mv (b := x 2 - 1584) (by rw [hw2]; bv_omega) $$ Hs
    ihave Hl := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * tsW nj)) (b := x 2 - 1584)
      (tsW nj - 32 - 166) 166 (by bv_omega)).2 $$ [Hl Hs]
    · iframe
    rw [show tsW nj - 32 - 166 + 166 = tsW nj - 32 by omega]; iexact Hl
  isplitl [Hos HS He HA HH Hbn Hdg Hsd]
  · unfold rtWorld; iexists os'; iframe; iapply stdStreams_same hsf $$ HS
  iframe

set_option maxHeartbeats 8000000 in
/-- `4000891c`: `strcpy(buf, a1)` of a short read-only string. -/
theorem ts_cpy {y g : Nat → BitVec 64} {cs : List Byte} (hy : TS x y) (hg : FAgS f g)
    (h0 : 0 ∉ cs) (hl : cs.length < 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ bytesQ (y 11) .discard pm (cs ++ [0]) -∗ tsM x f nj Φ -∗
      WP (AExpr.run ⟨&to_string+0x45c#64, y, g⟩) {{ Φ }} := by
  have hy2 := hy.2
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #HC #HΦ #Hs H
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave ⟨%bs, %hl, ⟨HF0, Hb, HF2⟩, HSv, Hl, HW, HJ, K⟩ := tsM_open $$ H
  ihave ⟨Hd, Hr⟩ := (bytesQ_split bs (cs.length + 1) _).1 $$ Hb
  iterate 3 sl_step Hc
  sl_regs w hw
  have hwT : TS x w := ⟨by subst hw; eclobu hy.1, by subst hw; sl_simp; exact hy2⟩
  have hw10 : w 10 = x 2 - 192 := by subst hw; sl_simp; rw [hy2]; bv_omega
  have hw11 : w 11 = y 11 := by subst hw; sl_simp
  iapply strcpy_spec w g .discard pm rwPerm hpm rfl rfl cs (bs.take (cs.length + 1)) (by simp; omega)
    (by subst hw; sl_simp; try exact hy0) Φ $$ Hc [] [Hd]
  · rw [hw11]; unfold cstrQ; isplitr; · ipureintro; exact h0
    iexact Hs
  · rw [hw10]; iexact Hd
  iintro - Hd %x' %hcl
  have hpc : w 1 &&& ~~~1#64 = &to_string+0x468#64 := by subst hw; sl_simp
  rw [hpc]
  sl_step Hc
  have hxT : TS x x' := ⟨Clobbers.trans hwT.1 (Clobbers.mono hcl (by simp [callerSaved])),
    by rw [hcl 2 (by decide), hwT.2]⟩
  iapply ts_tail (s := cs) (r := bs.drop (cs.length + 1)) hx0 hgp hsp hsl hxT hg
    (by rw [hcl 9 (by decide)]; subst hw; sl_simp; rw [hy2]; bv_omega) h0 (by simp; omega) $$ HC HΦ
  isplitl [HF0 Hd Hr HF2]
  · iframe HF0 HF2
    iapply bytesAt_congr (L := (cs ++ [0]) ++ bs.drop (cs.length + 1)) (by simp)
    iapply (bytesQ_append _ _ _).2
    rw [hw10]; iframe Hd
    rw [show (cs ++ [(0 : Byte)]).length = min (cs.length + 1) bs.length by simp; omega]; iexact Hr
  iframe

set_option maxHeartbeats 4000000 in
/-- `40008914`: `"NaN"`. -/
theorem ts_nan {y g : Nat → BitVec 64} (hy : TS x y) (hg : FAgS f g) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsM x f nj Φ -∗ WP (AExpr.run ⟨&to_string+0x454#64, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ H
  ihave #Hc := rtCtx_text $$ HC
  ihave #Hs := (rtCtx_ro.trans ((roImg_str 0xbec [78, 97, 78] (by decide +kernel) (by decide)).trans
    (show _ ⊢ bytesQ &"NaN"#64 .discard pm ([78, 97, 78] ++ [0]) from .rfl))) $$ HC
  iterate 2 sl_step Hc
  sl_regs z hz
  iapply ts_cpy (cs := [78, 97, 78]) hx0 hgp hsp hsl ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy.2⟩ hg
    (by decide) (by decide) $$ HC HΦ [] H
  subst hz; sl_simp; iexact Hs

set_option maxHeartbeats 4000000 in
/-- `400088b8`: `"Infinity"`. -/
theorem ts_inf {y g : Nat → BitVec 64} (hy : TS x y) (hg : FAgS f g) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsM x f nj Φ -∗ WP (AExpr.run ⟨&to_string+0x3f8#64, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ H
  ihave #Hc := rtCtx_text $$ HC
  ihave #Hs := (rtCtx_ro.trans ((roImg_str 0xc04 [73, 110, 102, 105, 110, 105, 116, 121] (by decide +kernel) (by decide)).trans
    (show _ ⊢ bytesQ &"Infinity"#64 .discard pm ([73, 110, 102, 105, 110, 105, 116, 121] ++ [0]) from .rfl))) $$ HC
  iterate 3 sl_step Hc
  sl_regs z hz
  iapply ts_cpy (cs := [73, 110, 102, 105, 110, 105, 116, 121]) hx0 hgp hsp hsl ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy.2⟩ hg
    (by decide) (by decide) $$ HC HΦ [] H
  subst hz; sl_simp; iexact Hs

set_option maxHeartbeats 4000000 in
/-- `40008bc4`: `"-Infinity"`. -/
theorem ts_ninf {y g : Nat → BitVec 64} (hy : TS x y) (hg : FAgS f g) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsM x f nj Φ -∗ WP (AExpr.run ⟨&to_string+0x6c0#64, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ H
  ihave #Hc := rtCtx_text $$ HC
  ihave #Hs := (rtCtx_ro.trans ((roImg_str 0xbf4 [45, 73, 110, 102, 105, 110, 105, 116, 121] (by decide +kernel) (by decide)).trans
    (show _ ⊢ bytesQ &"-Infinity"#64 .discard pm ([45, 73, 110, 102, 105, 110, 105, 116, 121] ++ [0]) from .rfl))) $$ HC
  iterate 3 sl_step Hc
  sl_regs z hz
  iapply ts_cpy (cs := [45, 73, 110, 102, 105, 110, 105, 116, 121]) hx0 hgp hsp hsl ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy.2⟩ hg
    (by decide) (by decide) $$ HC HΦ [] H
  subst hz; sl_simp; iexact Hs

set_option maxHeartbeats 8000000 in
/-- `400088e4` / `40008870`: `snprintf(buf, 64, "function %s() { … }", name)`. -/
theorem ts_named {y g : Nat → BitVec 64} {pc fa nm : Addr} {q s : List Byte} {pn : Perm}
    (hy : TS x y) (hg : FAgS f g)
    (hk : (pc = &to_string+0x424#64 ∧ fa = &"function %s() { [bytecode] }"#64 ∧ q = fnQ) ∨
      (pc = &to_string+0x94#64 ∧ fa = &"function %s() { [native code] }"#64 ∧ q = natQ))
    (hpn : pn.r = true) (hnm : nm ≠ 0) (hsn : s.length < 2 ^ 32) (h0s : 0 ∉ s)
    (hp8 : (y 8).toNat % 16 = 0) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ptsN (y 8 + 8#64) .discard rwPerm 8 nm -∗
      □ bytesQ nm .discard pn (s ++ [0]) -∗ tsM x f nj Φ -∗ WP (AExpr.run ⟨pc, y, g⟩) {{ Φ }} := by
  have hy2 := hy.2
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hW := tsW_ge nj
  iintro #HC #HΦ #Hnp #Hs H
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HFm := rtCtx_fmt $$ HC
  ihave #Hf : bytesQ fa .discard pm (fnPre ++ 37 :: 115 :: 40 :: q ++ [0]) $$ [HC]
  · rcases hk with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · iapply (rtCtx_ro.trans ((roImg_str 0xc54 (fnPre ++ 37 :: 115 :: 40 :: fnQ) (by decide +kernel)
        (by decide)).trans (show _ ⊢ bytesQ &"function %s() { [bytecode] }"#64 .discard pm _ from .rfl))) $$ HC
    · iapply (rtCtx_ro.trans ((roImg_str 0xc24 (fnPre ++ 37 :: 115 :: 40 :: natQ) (by decide +kernel)
        (by decide)).trans (show _ ⊢ bytesQ &"function %s() { [native code] }"#64 .discard pm _ from .rfl))) $$ HC
  have hq0 : 0 ∉ fnPre ++ 37 :: 115 :: 40 :: q ∧ 37 ∉ q ∧ q.length < 64 := by
    rcases hk with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> decide
  obtain ⟨hq0, hq37, hq64⟩ := hq0
  ihave ⟨%bs, %hl, ⟨HF0, Hb, HF2⟩, HSv, Hl, HW, HJ, K⟩ := tsM_open $$ H
  rw [show tsW nj - 32 = tsW nj - 32 - 166 + 166 by omega]
  ihave ⟨Hl, HS6⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * tsW nj)) (b := x 2 - 1584)
    (tsW nj - 32 - 166) 166 (by bv_omega)).1 $$ Hl
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hdg, Hsd⟩ := (show rtWorld ⊢ iprop(∃ os, osIs os ∗ stdStreams os ∗
    errno ∗ allocInv ∗ heapInv ∗ bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld) from .rfl) $$ HW
  rcases hk with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
  sl_step Hc with Hnp; iterate 6 sl_step Hc
  rotate_left
  (iterate 2 sl_step Hc); sl_step Hc with Hnp; iterate 4 sl_step Hc
  rotate_left
  all_goals
    sl_regs w hw
    have hw2 : w 2 = x 2 - 256 := by subst hw; sl_simp; exact hy2
    have hw10 : w 10 = x 2 - 192 := by subst hw; sl_simp; rw [hy2]; bv_omega
    have hw11 : w 11 = 64#64 := by subst hw; sl_simp
    have hw13 : w 13 = nm := by subst hw; sl_simp
    have hwT : TS x w := ⟨by subst hw; eclobu hy.1, hw2⟩
    iapply snprintf_spec (x := w) (f := g) (os := os) (dqf := .discard) (pf := pm)
      (m := fnPre.length + (s.length + ((40 :: q).length + 0))) (ss := [⟨nm, .discard, pn, s⟩]) (by subst hw; sl_simp; try exact hy0) (by rw [hw2]; bv_omega) hpm
      hq0 (by simp [fnPre]; omega) pm hpm
      (by simp only [snArgs]; rw [hw13]; exact ⟨_, named_fmt _ hq37 nm _ s hnm hpn h0s, Nat.le_refl _⟩)
      (by rw [hw11]; decide) (by rw [hw11]; simp [fnPre]; omega)
      (by rw [hw2]; bv_omega) (ws0 := bs) (by rw [hw11]; simpa using hl) $$ Hc HFm [HS6] Hos [Hb] [] [] Hbn Hdg
    · rw [hw2]; iapply slots_mv (by bv_omega) $$ HS6
    · rw [hw10]; iexact Hb
    · subst hw; sl_simp; iexact Hf
    · simp only [strsAt]; iframe Hs
    iintro %os' %x' %f' %out %ws %⟨hcl, hfa, hsf, -, -, hso, -⟩ HS6 Hos Hb - - Hbn Hdg
    obtain ⟨hwl, -, hw0⟩ := hso
    rw [hw11] at hwl hw0
    obtain ⟨cs, r, hs0, rfl⟩ := nul_split ws ⟨_, by simp at hwl ⊢; omega, hw0⟩
    have hxT : TS x x' := ⟨Clobbers.trans hwT.1 (Clobbers.mono hcl (by simp [callerSaved])),
      by rw [hcl 2 (by decide), hw2]⟩
    have hpc : w 1 &&& 18446744073709551614#64 = w 1 := by subst hw; sl_simp
    rw [hpc]
    subst hw; sl_simp
    sl_step Hc
    iapply ts_tail (s := cs) (r := r) hx0 hgp hsp hsl hxT (fun r a b c => (hfa r a).trans (hg r a b c))
      (by rw [hcl 9 (by decide)]; sl_simp; rw [hy2]; bv_omega) hs0 (by simp at hwl; omega) $$ HC HΦ
    isplitl [HF0 Hb HF2]
    · iframe HF0 HF2; iapply bytesQ_mv (by rw [hy2]; bv_omega) $$ Hb
    isplitl [HSv]; · iexact HSv
    isplitl [Hl HS6]
    · ihave HS6 := slots_mv (b := x 2 - 1584) (by rw [hy2]; bv_omega) $$ HS6
      ihave Hl := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * tsW nj)) (b := x 2 - 1584)
        (tsW nj - 32 - 166) 166 (by bv_omega)).2 $$ [Hl HS6]
      · iframe
      rw [show tsW nj - 32 - 166 + 166 = tsW nj - 32 by omega]; iexact Hl
    isplitl [Hos HS He HA HH Hbn Hdg Hsd]
    · unfold rtWorld; iexists os'; iframe; iapply stdStreams_same hsf $$ HS
    iframe

end ts
end JuicySteak.Sep
