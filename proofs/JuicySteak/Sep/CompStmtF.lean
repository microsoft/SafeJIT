import JuicySteak.Sep.CompStmtE
import JuicySteak.Sep.CompStmtD

/-! # `statement_inner`: the `for` statement -/

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]
open Em

/-! ## The frame with `s2`–`s11` saved -/

/-- The registers once `s2`–`s11` are saved. -/
def SR10 (x v : Nat → BitVec 64) : Prop :=
  Clobbers x v (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: 22 :: 23 :: 24 :: 25 :: 26 :: 27 :: callerSaved) ∧
    v 2 = x 2 - 416 ∧ v 8 = x 10

omit G HG in
theorem SR10.cs {x v w : Nat → BitVec 64} (h : SR10 x v) (hc : Clobbers v w callerSaved) : SR10 x w :=
  ⟨h.1.trans (hc.mono cmono), (hc 2 (by decide)).trans h.2.1, (hc 8 (by decide)).trans h.2.2⟩

omit G HG in
theorem SR10.cl {x v w : Nat → BitVec 64} {L : List Nat} (h : SR10 x v) (hc : Clobbers v w L)
    (hL : ∀ j ∈ L, j ∈ (1 :: 9 :: 18 :: 19 :: 20 :: 21 :: 22 :: 23 :: 24 :: 25 :: 26 :: 27 :: callerSaved))
    : SR10 x w :=
  ⟨h.1.trans (hc.mono fun j hj => by
      have := hL j hj
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at this ⊢; omega),
    (hc 2 (fun h' => by have := hL 2 h'; simp [callerSaved] at this)).trans h.2.1,
    (hc 8 (fun h' => by have := hL 8 h'; simp [callerSaved] at this)).trans h.2.2⟩

omit G HG in
theorem SR3.to10 {x v : Nat → BitVec 64} (h : SR3 x v) : SR10 x v :=
  ⟨h.1.mono cmono, h.2.1, h.2.2⟩

/-- The saved registers `s11`…`s2`, `s1`, `s0`, `ra`. -/
abbrev fSv (x : Nat → BitVec 64) : IP :=
  iprop(sv (x 2 - 104) (x 27) ∗ sv (x 2 - 96) (x 26) ∗ sv (x 2 - 88) (x 25) ∗ sv (x 2 - 80) (x 24) ∗
    sv (x 2 - 72) (x 23) ∗ sv (x 2 - 64) (x 22) ∗ sv (x 2 - 56) (x 21) ∗ sv (x 2 - 48) (x 20) ∗
    sv (x 2 - 40) (x 19) ∗ sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗
    sv (x 2 - 8) (x 1))

/-- `stB` with `s2`–`s11` saved, without the 39 data slots. -/
abbrev fT (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (B : List (Nat × Nat)) (L : List Lp) (n : Nat) (tb : BitVec 8) : IP :=
  iprop(stLo x n tb ∗ fSv x ∗ rtWorld ∗ globalsInv ∗
    cpVarsF fa ∗ nestAt (x 10) n ∗ tlAt s tb ∗ cxX (x 10) ∗ stK x f Φ fa src bs s e B L n tb)

/-- `stB` with `s2`–`s11` saved. -/
abbrev fB (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (B : List (Nat × Nat)) (L : List Lp) (n : Nat) (tb : BitVec 8) : IP :=
  iprop(slots (x 2 - 416) 39 ∗ fT x f Φ fa src bs s e B L n tb)

omit HG in
theorem f39_join {x : Nat → BitVec 64} (hsl : 416 ≤ (x 2).toNat) :
    slots (x 2 - 416) 39 ∗ (∃ a, sv (x 2 - 104) a) ∗ (∃ a, sv (x 2 - 96) a) ∗ (∃ a, sv (x 2 - 88) a) ∗
      (∃ a, sv (x 2 - 80) a) ∗ (∃ a, sv (x 2 - 72) a) ∗ (∃ a, sv (x 2 - 64) a) ∗
      (∃ a, sv (x 2 - 56) a) ⊢ slots (x 2 - 416) 46 := by
  iintro ⟨H, A, B, C, D, E, F, G⟩
  iapply (slots_split (a := x 2 - 416) (b := x 2 - 104) 39 7 (by bv_omega)).2
  iframe H
  simp only [slots]
  rw [show x 2 - 104 + 8 = x 2 - 96 by bv_omega, show x 2 - 96 + 8 = x 2 - 88 by bv_omega,
    show x 2 - 88 + 8 = x 2 - 80 by bv_omega, show x 2 - 80 + 8 = x 2 - 72 by bv_omega,
    show x 2 - 72 + 8 = x 2 - 64 by bv_omega, show x 2 - 64 + 8 = x 2 - 56 by bv_omega]
  iframe

omit HG in
theorem f39_split {x : Nat → BitVec 64} (hsl : 416 ≤ (x 2).toNat) :
    slots (x 2 - 416) 46 ⊢ slots (x 2 - 416) 39 ∗ (∃ a, sv (x 2 - 104) a) ∗ (∃ a, sv (x 2 - 96) a) ∗
      (∃ a, sv (x 2 - 88) a) ∗ (∃ a, sv (x 2 - 80) a) ∗ (∃ a, sv (x 2 - 72) a) ∗
      (∃ a, sv (x 2 - 64) a) ∗ (∃ a, sv (x 2 - 56) a) := by
  iintro H
  ihave ⟨H, H7⟩ := (slots_split (a := x 2 - 416) (b := x 2 - 104) 39 7 (by bv_omega)).1 $$ H
  iframe H
  simp only [slots]
  rw [show x 2 - 104 + 8 = x 2 - 96 by bv_omega, show x 2 - 96 + 8 = x 2 - 88 by bv_omega,
    show x 2 - 88 + 8 = x 2 - 80 by bv_omega, show x 2 - 80 + 8 = x 2 - 72 by bv_omega,
    show x 2 - 72 + 8 = x 2 - 64 by bv_omega, show x 2 - 64 + 8 = x 2 - 56 by bv_omega]
  ihave ⟨A, B, C, D, E, F, G, -⟩ := H7
  iframe

omit HG in
/-- The `for` frame's 39 data slots: a spare word, the saved line, the lexer's scratch token, the
saved tokens, the `Loop`, the tokens after the update clause, and a spare word. -/
theorem f39_tail {x : Nat → BitVec 64} (hsl : 416 ≤ (x 2).toNat) :
    slots (x 2 - 416) 20 ∗ slots (x 2 - 256) 6 ∗ slots (x 2 - 208) 13 ⊢ slots (x 2 - 416) 39 := by
  iintro ⟨A, B, C⟩
  iapply (slots_split (a := x 2 - 416) (b := x 2 - 256) 20 19 (by bv_omega)).2
  iframe A
  iapply (slots_split (a := x 2 - 256) (b := x 2 - 208) 6 13 (by bv_omega)).2
  iframe

omit HG in
theorem f39_head {x : Nat → BitVec 64} (hsl : 416 ≤ (x 2).toNat) :
    slots (x 2 - 416) 39 ⊢ slots (x 2 - 416) 20 ∗ slots (x 2 - 256) 6 ∗ slots (x 2 - 208) 13 := by
  iintro H
  ihave ⟨A, H⟩ := (slots_split (a := x 2 - 416) (b := x 2 - 256) 20 19 (by bv_omega)).1 $$ H
  iframe A
  iapply (slots_split (a := x 2 - 256) (b := x 2 - 208) 6 13 (by bv_omega)).1 $$ H

/-- `s2` in the `for` statement: the exit jump of the condition, or `-1`. -/
def cjBv : Option Nat → BitVec 64
  | none => 0xffffffffffffffff#64
  | some p => BitVec.ofNat 64 p

theorem tokAt_tokW {a src : Addr} {bs : List Byte} {t : Tok} : tokAt a src bs t ⊢ tokW a := by
  iintro H
  ihave ⟨%ht, A0, A1, A2, A3, A4, A5, -⟩ := tokAt_eq.1 $$ H
  iexists _, _, _, _, _, _; iframe

theorem cTk_own {c src : Addr} {bs : List Byte} : cTk c src bs ⊢
    (∃ a : BitVec 64, ptsN (c + 8#64) (.own 1) rwPerm 8 a) ∗
    (∃ a : BitVec 32, ptsN (c + 24#64) (.own 1) rwPerm 4 a) ∗ tokW (c + 32#64) ∗ tokW (c + 80#64) := by
  iintro H
  ihave ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩ := cTk_eq.1 $$ H
  ihave ⟨%h, L8, L24⟩ := lxAt_eq.1 $$ HL
  isplitl [L8]; · iexists _; iexact L8
  isplitl [L24]; · iexists _; iexact L24
  isplitl [T1]; · iapply tokAt_tokW $$ T1
  iapply tokAt_tokW $$ T2

omit HG in
theorem f13_join {x : Nat → BitVec 64} (hsl : 416 ≤ (x 2).toNat) :
    tokW (x 2 - 208) ∗ tokW (x 2 - 160) ∗ slots (x 2 - 112) 1 ⊢ slots (x 2 - 208) 13 := by
  iintro ⟨A, B, C⟩
  iapply (slots_split (a := x 2 - 208) (b := x 2 - 160) 6 7 (by bv_omega)).2
  isplitl [A]; · iapply (slots_tokW _).2 $$ A
  iapply (slots_split (a := x 2 - 160) (b := x 2 - 112) 6 1 (by bv_omega)).2
  isplitl [B]; · iapply (slots_tokW _).2 $$ B
  iexact C

omit HG in
theorem f13_split {x : Nat → BitVec 64} (hsl : 416 ≤ (x 2).toNat) :
    slots (x 2 - 208) 13 ⊢ tokW (x 2 - 208) ∗ tokW (x 2 - 160) ∗ slots (x 2 - 112) 1 := by
  iintro H
  ihave ⟨A, H⟩ := (slots_split (a := x 2 - 208) (b := x 2 - 160) 6 7 (by bv_omega)).1 $$ H
  ihave ⟨B, C⟩ := (slots_split (a := x 2 - 160) (b := x 2 - 112) 6 1 (by bv_omega)).1 $$ H
  isplitl [A]; · iapply (slots_tokW _).1 $$ A
  isplitl [B]; · iapply (slots_tokW _).1 $$ B
  iexact C

omit HG in
theorem f20_join {x : Nat → BitVec 64} (hsl : 416 ≤ (x 2).toNat) :
    slots (x 2 - 416) 1 ∗ (∃ a : BitVec 64, ptsN (x 2 - 408) (.own 1) rwPerm 8 a) ∗ tokW (x 2 - 400) ∗
      tokW (x 2 - 352) ∗ tokW (x 2 - 304) ⊢ slots (x 2 - 416) 20 := by
  iintro ⟨A, ⟨%a, B⟩, C, D, E⟩
  iapply (slots_split (a := x 2 - 416) (b := x 2 - 408) 1 19 (by bv_omega)).2
  iframe A
  iapply (slots_split (a := x 2 - 408) (b := x 2 - 400) 1 18 (by bv_omega)).2
  isplitl [B]
  · simp only [slots]; isplitl [B]
    · iexists a; iexact B
    iempintro
  iapply (slots_split (a := x 2 - 400) (b := x 2 - 352) 6 12 (by bv_omega)).2
  isplitl [C]; · iapply (slots_tokW _).2 $$ C
  iapply (slots_split (a := x 2 - 352) (b := x 2 - 304) 6 6 (by bv_omega)).2
  isplitl [D]; · iapply (slots_tokW _).2 $$ D
  iapply (slots_tokW _).2 $$ E

omit HG in
theorem f20_split {x : Nat → BitVec 64} (hsl : 416 ≤ (x 2).toNat) :
    slots (x 2 - 416) 20 ⊢ slots (x 2 - 416) 1 ∗ (∃ a : BitVec 64, ptsN (x 2 - 408) (.own 1) rwPerm 8 a) ∗
      tokW (x 2 - 400) ∗ tokW (x 2 - 352) ∗ tokW (x 2 - 304) := by
  iintro H
  ihave ⟨A, H⟩ := (slots_split (a := x 2 - 416) (b := x 2 - 408) 1 19 (by bv_omega)).1 $$ H
  ihave ⟨B, H⟩ := (slots_split (a := x 2 - 408) (b := x 2 - 400) 1 18 (by bv_omega)).1 $$ H
  ihave ⟨C, H⟩ := (slots_split (a := x 2 - 400) (b := x 2 - 352) 6 12 (by bv_omega)).1 $$ H
  ihave ⟨D, E⟩ := (slots_split (a := x 2 - 352) (b := x 2 - 304) 6 6 (by bv_omega)).1 $$ H
  iframe A
  isplitl [B]; · simp only [slots]; ihave ⟨B, -⟩ := B; iexact B
  isplitl [C]; · iapply (slots_tokW _).1 $$ C
  isplitl [D]; · iapply (slots_tokW _).1 $$ D
  iapply (slots_tokW _).1 $$ E

omit G HG in
theorem sext_lo32F (a : BitVec 32) : (a.signExtend 64).extractLsb' 0 32 = a := by bv_decide

omit G HG in
theorem lcE_preM (s : Addr) (n : Nat) (h : n ≤ 1024) :
    s + (BitVec.ofNat 64 (n + 1) * 24#64 + 72#64) = lcE s n + 16#64 := by
  simp only [lcE, BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_mul]; omega

omit HG in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `40003f64`: `end_scope`'s loop in the `for` statement. -/
theorem es_loopF {s : Addr} {nl : Nat} {Φ : Byte → IP} (hal : s.toNat % 8 = 0) :
    ∀ (k : Nat) (ls : List Loc) (v g : Nat → BitVec 64),
    ls.length = k + 1 → v 11 = BitVec.ofNat 64 (k + 1) → v 15 = lcE s k + 16#64 →
    v 13 = s + 24576#64 → v 0 = 0 →
    ⊢ □ textCode -∗ lcAt s ls nl -∗
      (∀ w ls', ⌜Clobbers v w callerSaved⌝ -∗ lcAt s ls' nl -∗
        WP (AExpr.run ⟨&statement_inner+0xa54#64, w, g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&statement_inner+0xa44#64, v, g⟩) {{ Φ }}
  | k, ls, v, g, hl, h15, h14, h10, h0 => by
    obtain ⟨ls0, l, rfl⟩ : ∃ ls0 l, ls = ls0 ++ [l] := by
      have h : ls ≠ [] := by rintro rfl; simp at hl
      exact ⟨ls.dropLast, ls.getLast h, (List.dropLast_concat_getLast h).symm⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hl
    have hl0 : ls0.length = k := by omega
    iintro #Hc Hl K
    ihave ⟨%hok, HA, HF, Hnn, Hns, Hsd, #Hnm⟩ := lcAt_eq.1 $$ Hl
    obtain ⟨hlen, hnl, hls⟩ := hok
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    ihave ⟨HA, HE⟩ := (locArr_snoc s l ls0 0).1 $$ HA
    rw [Nat.zero_add, hl0]
    unfold entAt
    ihave ⟨E0, E1, E2, E3, E4⟩ := HE
    sl_step Hc
    all_goals try (rw [h14]; done)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    rw [h15, cs_decw (by omega)]
    sl_cases hb
    · sl_step Hc
      all_goals try (rw [h10]; bv_omega)
      all_goals try bv_omega
      sl_step Hc
      sl_step Hc
      sl_regs u hu
      have hcu : Clobbers v u callerSaved := by rw [← hu]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)
      have hLo : LocOk ls0 nl := ⟨by omega, hnl, fun l' hl' => hls l' (by simp [hl'])⟩
      ihave HS := entAt_slots _ l $$ [E0 E1 E2 E3 E4]
      · unfold entAt; iframe
      ihave HF := (slots_split (a := lcE s k) (b := lcE s (k + 1)) 3 (3 * (1024 - (k + 1)))
        (lcE_succ s _ (by omega))).2 $$ [HS HF]
      · iframe HS
        rw [List.length_append, List.length_singleton, hl0]; iexact HF
      ihave #Hnm' : [∗list] l' ∈ ls0, cstrQ l'.p .discard rwPerm l'.name $$ [Hnm]
      · ihave ⟨H, -⟩ := BigSepL.bigSepL_snoc.1 $$ Hnm; iexact H
      ihave Hl : lcAt s ls0 nl $$ [HA HF Hnn Hns Hsd]
      · iapply lcAt_eq.2
        isplitr; · ipureintro; exact hLo
        iframe HA
        rw [hl0]
        isplitl [HF]
        · iapply slots_mvk rfl (by omega) $$ HF
        isplitl [Hnn]
        · iapply ptsN_cong (by first | rfl | (rw [h10]; bv_omega)) ?_ $$ Hnn
          rw [cs_lo32]
        iframe
        imodintro; iexact Hnm'
      rcases k with _ | k
      · sl_cases hz
        · iapply K $$ %u %ls0 %hcu Hl
        · exact absurd rfl hz
      sl_cases hz
      · exact absurd hz (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)
      iapply es_loopF hal k ls0 u g hl0 (by rw [← hu]; sl_simp) (by rw [← hu]; sl_simp; rw [h14, lcE_succ s _ (by omega)]; try bv_omega)
        (by rw [← hu]; sl_simp; exact h10) (by rw [← hu]; sl_simp; try exact h0) $$ Hc Hl
      iintro %w %ls' %hc Hl
      iapply K $$ %w %ls' %(hcu.trans hc) Hl
    sl_regs u hu
    have hcu : Clobbers v u callerSaved := by rw [← hu]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)
    iapply K $$ %u %(ls0 ++ [l]) %hcu
    iapply lcAt_eq.2
    isplitr; · ipureintro; exact ⟨by simp; omega, hnl, hls⟩
    isplitl [HA E0 E1 E2 E3 E4]
    · iapply (locArr_snoc s l ls0 0).2; iframe HA; rw [Nat.zero_add, hl0]; unfold entAt; iframe
    simp only [List.length_append, List.length_cons, List.length_nil]
    iframe
    imodintro; iexact Hnm

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40003ec0`: patch the `for` loop's `break` jumps `pbs[i..]` to the next instruction. -/
theorem st_3ec0 {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte} {c s q pb : Addr} {cap : Nat}
    {pbs : List Nat} {R : List (Nat × Nat)}
    (hc : c.toNat % 8 = 0) (hs : s.toNat % 8 = 0) (hq : q.toNat % 8 = 0) (hcap : pbs.length ≤ cap)
    (hcap' : cap < 2 ^ 30) :
    ∀ (k i : Nat) (v g : Nat → BitVec 64) (e : Em), i + k = pbs.length → i < pbs.length →
    v 0 = 0 → v 8 = c → v 2 = q → v 13 = BitVec.ofNat 64 i → v 15 = s → v 16 = 24576#64 →
    v 10 = 1#64 → e.Inv ((pbs.drop i).map (·, e.sp) ++ R) →
    ⊢ □ cCtx pm fa fn -∗ ptsN (c + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      ptsN (q + 176#64) (.own 1) rwPerm 8 pb -∗
      ptsN (q + 184#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 pbs.length) -∗
      gbuf pb (4 * cap) (intsBytes (pl32 pbs)) -∗
      (∀ v' e', ⌜Clobbers v v' callerSaved ∧ e.Ext e' ∧ e'.sp = e.sp ∧ e'.Inv R ∧
          e'.nconsts = e.nconsts ∧ e'.nlocals = e.nlocals ∧ e'.nics = e.nics⌝ -∗
        ptsN (c + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e' -∗ ptsN (q + 176#64) (.own 1) rwPerm 8 pb -∗
        ptsN (q + 184#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 pbs.length) -∗
        gbuf pb (4 * cap) (intsBytes (pl32 pbs)) -∗
        WP (AExpr.run ⟨&statement_inner+0x9f4#64, v', g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&statement_inner+0x9a0#64, v, g⟩) {{ Φ }} := by
  intro k
  induction k with
  | zero => intro i v g e h1 h2; omega
  | succ k ih =>
  intro i v g e hik hi v0 v8 v2 v13 v15 v16 v10 hI
  have hpl : (pl32 pbs).length = pbs.length := by simp [pl32]
  have hgi : (pl32 pbs)[i]'(by rw [hpl]; exact hi) = BitVec.ofNat 32 pbs[i] := by simp [pl32]
  have hd : pbs.drop i = pbs[i] :: pbs.drop (i + 1) := List.drop_eq_getElem_cons hi
  rw [hd, List.map_cons, List.cons_append] at hI
  have hkey := hI.key_lt (List.mem_cons_self ..)
  have hlen := hI.2.2.1
  iintro #HC Hfs HE Hpb Hn HB K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%⟨hpi, hp16⟩, Hw, KW⟩ := gbuf_getI (p := pb) i (by rw [hpl]; exact hi) (by rw [hpl]; omega) $$ HB
  rw [hgi]
  unfold emAt bufAt
  icases HE with ⟨%hb, ⟨%pc, %pd, %pt, %cp, %hinv, Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt⟩, H1, H2, H3, H4, H5, H6⟩
  unfold Em.len at hkey hlen
  ihave ⟨%w, %hw, Hb, KB⟩ := gbuf_setB pbs[i] (by omega) hinv.1 $$ Bc
  sl_step Hc
  all_goals try (rw [v2]; bv_omega)
  sl_step Hc
  sl_step Hc
  all_goals try (rw [v15]; bv_omega)
  sl_step Hc
  sl_step Hc with Hw
  all_goals try (rw [v13, sh2 (by omega)]; done)
  all_goals try bv_omega
  have hb16 : pbs[i] < 2 ^ 16 := by omega
  rw [cs_sext_ofNat (by omega : pbs[i] < 2 ^ 31)]
  sl_step Hc
  all_goals try (rw [v15]; bv_omega)
  sl_step Hc
  sl_step Hc with H6
  all_goals try (rw [v15]; bv_omega)
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  ihave Bc := KB $$ Hb
  ihave ⟨%w2, %hw2, Hb, KB⟩ := gbuf_setB (pbs[i] + 1) (by simp; omega) (by simp; omega) $$ Bc
  sl_step Hc
  all_goals try (rw [v8]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hb
  all_goals try bv_omega
  ihave Bc := KB $$ Hb
  sl_step Hc
  all_goals try (rw [v8]; done)
  sl_step Hc
  all_goals try (rw [v2]; done)
  sl_step Hc
  all_goals try bv_omega
  ihave HB := KW $$ Hw
  have hl16 : e.code.length < 2 ^ 16 := by omega
  rw [cs_b0 hl16, cs_b1 hl16, cs_ext32, v13] at *
  ihave HE : emAt s (e.patch pbs[i]) $$ [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt H1 H2 H3 H4 H5 H6]
  · unfold emAt bufAt
    dsimp only [Em.patch, Em.len]
    obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := hb
    isplitr; · ipureintro; exact ⟨b1, b2, b3, b4, b5, b6, by omega⟩
    isplitl [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt]
    · iexists pc, pd, pt, cp
      isplitr; · ipureintro; simp only [List.length_set]; exact hinv
      simp only [List.length_set]
      iframe
    iframe
    iapply ptsN_cong rfl (by rw [v10]; rfl) $$ H3
  obtain ⟨hI', hX⟩ := Em.patch_inv' hI rfl
  sl_step Hc
  rw [addw1' (by omega), cs_sext_ofNat (a := pbs.length) (by omega), cs_slt (by omega) (by omega)]
  sl_cases hlt
  · sl_regs z hz
    have zc : Clobbers v z callerSaved := by
      rw [← hz]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)
    iapply ih (i + 1) z g (e.patch pbs[i]) (by omega) (by simpa using hlt)
      (by rw [zc 0 (by decide)]; exact v0) (by rw [zc 8 (by decide)]; exact v8)
      (by rw [zc 2 (by decide)]; exact v2) (by rw [← hz]; sl_simp; try rw [ofNat_add1])
      (by rw [← hz]; sl_simp; try exact v15) (by rw [← hz]; sl_simp; try exact v16)
      (by rw [← hz]; sl_simp; try exact v10) (by simpa using hI') $$ HC Hfs HE Hpb Hn HB
    iintro %v' %e' %⟨hc', hx', hsp', hI'', hnc, hnl, hni⟩ Hfs HE Hpb Hn HB
    iapply K $$ %v' %e' %⟨zc.trans hc', hX.trans hx', by simpa using hsp', hI'', by simpa using hnc,
      by simpa using hnl, by simpa using hni⟩ Hfs [HE] Hpb Hn HB
    unfold emAt bufAt; iexact HE
  · sl_regs z hz
    have zc : Clobbers v z callerSaved := by
      rw [← hz]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)
    have hie : i + 1 = pbs.length := by simp at hlt; omega
    have hdr : pbs.drop (i + 1) = [] := List.drop_of_length_le (by omega)
    rw [hdr] at hI'
    iapply K $$ %z %(e.patch pbs[i]) %⟨zc, hX, rfl, by simpa using hI', rfl, rfl, rfl⟩ Hfs [HE] Hpb Hn HB
    unfold emAt bufAt; iexact HE

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40003cc0`: patch the `for` loop's `continue` jumps `pbs[i..]` to the next instruction. -/
theorem st_3cc0 {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte} {c s q pb : Addr} {cap : Nat}
    {pbs : List Nat} {R : List (Nat × Nat)}
    (hc : c.toNat % 8 = 0) (hs : s.toNat % 8 = 0) (hq : q.toNat % 8 = 0) (hcap : pbs.length ≤ cap)
    (hcap' : cap < 2 ^ 30) :
    ∀ (k i : Nat) (v g : Nat → BitVec 64) (e : Em), i + k = pbs.length → i < pbs.length →
    v 0 = 0 → v 8 = c → v 2 = q → v 13 = BitVec.ofNat 64 i → v 15 = s → v 16 = 24576#64 →
    v 10 = 1#64 → e.Inv ((pbs.drop i).map (·, e.sp) ++ R) →
    ⊢ □ cCtx pm fa fn -∗ ptsN (c + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      ptsN (q + 192#64) (.own 1) rwPerm 8 pb -∗
      ptsN (q + 200#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 pbs.length) -∗
      gbuf pb (4 * cap) (intsBytes (pl32 pbs)) -∗
      (∀ v' e', ⌜Clobbers v v' callerSaved ∧ e.Ext e' ∧ e'.sp = e.sp ∧ e'.Inv R ∧
          e'.nconsts = e.nconsts ∧ e'.nlocals = e.nlocals ∧ e'.nics = e.nics ∧ v' 14 = s⌝ -∗
        ptsN (c + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e' -∗ ptsN (q + 192#64) (.own 1) rwPerm 8 pb -∗
        ptsN (q + 200#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 pbs.length) -∗
        gbuf pb (4 * cap) (intsBytes (pl32 pbs)) -∗
        WP (AExpr.run ⟨&statement_inner+0x7f8#64, v', g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&statement_inner+0x7a0#64, v, g⟩) {{ Φ }} := by
  intro k
  induction k with
  | zero => intro i v g e h1 h2; omega
  | succ k ih =>
  intro i v g e hik hi v0 v8 v2 v13 v15 v16 v10 hI
  have hpl : (pl32 pbs).length = pbs.length := by simp [pl32]
  have hgi : (pl32 pbs)[i]'(by rw [hpl]; exact hi) = BitVec.ofNat 32 pbs[i] := by simp [pl32]
  have hd : pbs.drop i = pbs[i] :: pbs.drop (i + 1) := List.drop_eq_getElem_cons hi
  rw [hd, List.map_cons, List.cons_append] at hI
  have hkey := hI.key_lt (List.mem_cons_self ..)
  have hlen := hI.2.2.1
  iintro #HC Hfs HE Hpb Hn HB K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%⟨hpi, hp16⟩, Hw, KW⟩ := gbuf_getI (p := pb) i (by rw [hpl]; exact hi) (by rw [hpl]; omega) $$ HB
  rw [hgi]
  unfold emAt bufAt
  icases HE with ⟨%hb, ⟨%pc, %pd, %pt, %cp, %hinv, Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt⟩, H1, H2, H3, H4, H5, H6⟩
  unfold Em.len at hkey hlen
  ihave ⟨%w, %hw, Hb, KB⟩ := gbuf_setB pbs[i] (by omega) hinv.1 $$ Bc
  sl_step Hc
  all_goals try (rw [v2]; bv_omega)
  sl_step Hc
  sl_step Hc
  all_goals try (rw [v15]; bv_omega)
  sl_step Hc
  sl_step Hc with Hw
  all_goals try (rw [v13, sh2 (by omega)]; done)
  all_goals try bv_omega
  have hb16 : pbs[i] < 2 ^ 16 := by omega
  rw [cs_sext_ofNat (by omega : pbs[i] < 2 ^ 31)]
  sl_step Hc
  all_goals try (rw [v15]; bv_omega)
  sl_step Hc
  sl_step Hc with H6
  all_goals try (rw [v15]; bv_omega)
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  ihave Bc := KB $$ Hb
  ihave ⟨%w2, %hw2, Hb, KB⟩ := gbuf_setB (pbs[i] + 1) (by simp; omega) (by simp; omega) $$ Bc
  sl_step Hc
  all_goals try (rw [v8]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hb
  all_goals try bv_omega
  ihave Bc := KB $$ Hb
  sl_step Hc
  all_goals try (rw [v8]; done)
  sl_step Hc
  all_goals try (rw [v2]; done)
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  ihave HB := KW $$ Hw
  have hl16 : e.code.length < 2 ^ 16 := by omega
  rw [cs_b0 hl16, cs_b1 hl16, cs_ext32, v13] at *
  ihave HE : emAt s (e.patch pbs[i]) $$ [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt H1 H2 H3 H4 H5 H6]
  · unfold emAt bufAt
    dsimp only [Em.patch, Em.len]
    obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := hb
    isplitr; · ipureintro; exact ⟨b1, b2, b3, b4, b5, b6, by omega⟩
    isplitl [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt]
    · iexists pc, pd, pt, cp
      isplitr; · ipureintro; simp only [List.length_set]; exact hinv
      simp only [List.length_set]
      iframe
    iframe
    iapply ptsN_cong rfl (by rw [v10]; rfl) $$ H3
  obtain ⟨hI', hX⟩ := Em.patch_inv' hI rfl
  sl_step Hc
  rw [addw1' (by omega), cs_sext_ofNat (a := pbs.length) (by omega), cs_slt (by omega) (by omega)]
  sl_cases hlt
  · sl_regs z hz
    have zc : Clobbers v z callerSaved := by
      rw [← hz]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)
    iapply ih (i + 1) z g (e.patch pbs[i]) (by omega) (by simpa using hlt)
      (by rw [zc 0 (by decide)]; exact v0) (by rw [zc 8 (by decide)]; exact v8)
      (by rw [zc 2 (by decide)]; exact v2) (by rw [← hz]; sl_simp; try rw [ofNat_add1])
      (by rw [← hz]; sl_simp; try exact v15) (by rw [← hz]; sl_simp; try exact v16)
      (by rw [← hz]; sl_simp; try exact v10) (by simpa using hI') $$ HC Hfs HE Hpb Hn HB
    iintro %v' %e' %⟨hc', hx', hsp', hI'', hnc, hnl, hni, h14⟩ Hfs HE Hpb Hn HB
    iapply K $$ %v' %e' %⟨zc.trans hc', hX.trans hx', by simpa using hsp', hI'', by simpa using hnc,
      by simpa using hnl, by simpa using hni, h14⟩ Hfs [HE] Hpb Hn HB
    unfold emAt bufAt; iexact HE
  · sl_regs z hz
    have zc : Clobbers v z callerSaved := by
      rw [← hz]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)
    have hie : i + 1 = pbs.length := by simp at hlt; omega
    have hdr : pbs.drop (i + 1) = [] := List.drop_of_length_le (by omega)
    rw [hdr] at hI'
    iapply K $$ %z %(e.patch pbs[i]) %⟨zc, hX, rfl, by simpa using hI', rfl, rfl, rfl, by rw [← hz]; sl_simp⟩ Hfs [HE] Hpb Hn HB
    unfold emAt bufAt; iexact HE

omit G HG in
theorem unt_img : (postText.drop 1020).take ((cMsg "unterminated for").length + 1) =
    cMsg "unterminated for" ++ [0] := by
  decide +kernel

section fr
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {B : List (Nat × Nat)} {L : List Lp}
  {n : Nat} {tb : BitVec 8} (hE : pEnv x src bs s (stW n tb)) (hn : n ≤ 1000)
include hE hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `40003f74`: restore `s2`–`s11` and return. -/
theorem st_3f74 {v g : Nat → BitVec 64} {e' : Em} {ls' : List Loc} {L' : List Lp}
    (R : SR10 x v) (hF : FKeep f g) (hok : StE e e' B L L') :
    ⊢ □ textCode -∗ fB x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e' ls' -∗ lpAt s L' -∗
      WP (AExpr.run ⟨&statement_inner+0xa54#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  obtain ⟨hR, h2, h8⟩ := R
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #Hc ⟨H39, Hlo, ⟨S27, S26, S25, S24, S23, S22, S21, S20, S19, S18, S9, S8, S1⟩, HW, HG, HV, HN,
    HTl, HX, K⟩ HP HLp
  sl_step Hc with S18
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S19
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S20
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S21
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S22
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S23
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S24
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S25
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S26
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S27
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_regs w hw
  have R' : SR x w := by
    refine ⟨?_, by rw [← hw]; sl_simp; exact h2, by rw [← hw]; sl_simp; exact h8⟩
    have hA : Clobbers x w (27 :: 26 :: 25 :: 24 :: 23 :: 22 :: 21 :: 20 :: 19 :: 18 :: 1 :: 2 :: 8 :: 9 ::
        callerSaved) := by
      have hR' : Clobbers x v (27 :: 26 :: 25 :: 24 :: 23 :: 22 :: 21 :: 20 :: 19 :: 18 :: 1 :: 2 :: 8 :: 9 ::
          callerSaved) := hR.mono cmono
      rw [← hw]; eclobu hR'
    refine clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix
      (clob_fix hA ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;> rw [← hw] <;> sl_simp
  ihave H46 := f39_join (x := x) (by omega) $$ [H39 S27 S26 S25 S24 S23 S22 S21]
  · iframe H39; iframe
  ihave H49 := st3_join (x := x) (by omega) $$ [H46 S20 S19 S18]
  · iframe H46; iframe
  iapply st_ret hE hn (v := w) R' hF hok $$ Hc [Hlo H49 S9 S8 S1 HW HG HV HN HTl HX K] HP HLp
  unfold stB; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `40003f24`: `end_scope`. -/
theorem st_3f24 {v g : Nat → BitVec 64} {e' : Em} {ls' : List Loc} {L' : List Lp}
    (R : SR10 x v) (hF : FKeep f g) (hok : StE e e' B L L') :
    ⊢ □ textCode -∗ fB x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e' ls' -∗ lpAt s L' -∗
      WP (AExpr.run ⟨&statement_inner+0xa04#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have R0 := R
  obtain ⟨hR, h2, h8⟩ := R0
  have hv0 : v 0 = 0 := by rw [hR 0 (by decide)]; exact hx0
  iintro #Hc HB HP HLp
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%hlk, HA, HF', Hnn, Hns, ⟨%sd, Hsd⟩, #Hnm⟩ := lcAt_eq.1 $$ Hlc
  have hlen := hlk.1
  sl_step Hc
  all_goals try (rw [h8]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  rw [cs_sext_ofNat (by omega)]
  ihave Hlc := lcAt_eq.2 $$ [HA HF' Hnn Hns Hsd]
  · isplitr; · ipureintro; exact hlk
    iframe HA HF' Hnn Hns
    isplitl [Hsd]; · iexists _; iexact Hsd
    iexact Hnm
  sl_step Hc
  sl_cases hb
  · sl_regs w hw
    have Rw : SR10 x w := R.cl (L := callerSaved) (by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved))
      (fun j hj => by simp only [List.mem_cons] at hj ⊢; simp [hj])
    iapply st_3f74 hE hn (ls' := ls') Rw hF hok $$ Hc HB [HT Hfs HE Hcs Hlc] HLp
    iapply pSt_eq.2; simp only [psRest]; iframe
  have hne : ls'.length ≠ 0 := by
    intro h; rw [h] at hb; exact hb (by decide)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have Rw : SR10 x w := R.cl (L := callerSaved) (by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved))
    (fun j hj => by simp only [List.mem_cons] at hj ⊢; simp [hj])
  obtain ⟨k, hk⟩ : ∃ k, ls'.length = k + 1 := ⟨ls'.length - 1, by omega⟩
  iapply es_loopF (Φ := Φ) hals k ls' w g hk (by rw [← hw]; sl_simp; rw [hk])
    (by rw [← hw]; sl_simp; rw [hk, lcE_preM s k (by omega)])
    (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp; try exact hv0) $$ Hc Hlc
  iintro %w' %ls'' %hc Hlc
  iapply st_3f74 hE hn (ls' := ls'') (Rw.cs hc) hF hok $$ Hc HB [HT Hfs HE Hcs Hlc] HLp
  iapply pSt_eq.2; simp only [psRest]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `40003f14`: free the loop's patch lists, `end_scope` and return. -/
theorem st_3f14 {v g : Nat → BitVec 64} {e' : Em} {ls : List Loc} {l : Lp} {L' : List Lp}
    (R : SR10 x v) (hF : FKeep f g) (hok : StE e e' B L L') :
    ⊢ □ textCode -∗ fT x f Φ fa src bs s e B L n tb -∗ slots (x 2 - 416) 20 -∗ lpS (x 2 - 256) l -∗
      slots (x 2 - 208) 13 -∗ pSt (x 10) src bs s e' ls -∗ lpAt s L' -∗
      WP (AExpr.run ⟨&statement_inner+0x9f4#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have R0 := R
  obtain ⟨hR, h2, h8⟩ := R0
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #Hc HT H20 Hl H13 HP HLp
  unfold lpS
  icases Hl with ⟨Hnx, Hct, Hw, Hbr, Hco⟩
  unfold plAt
  icases Hbr with ⟨%pb, %cap, %hc, D1, D2, D3, D4⟩
  icases Hco with ⟨%pc, %cap', %hc', E1, E2, E3, E4⟩
  ihave D4 := gbuf_old $$ D4
  ihave E4 := gbuf_old $$ E4
  icases HT with ⟨Hlo, Hsv, HW, HT⟩
  have hv0 : v 0 = 0 := (hR 0 (by decide)).trans hx0
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  iapply free_rt (by sl_simp; try exact hv0) $$ Hc HW [D4]
  · sl_simp; iexact D4
  iintro %w1 %hw1 HW
  sl_simp
  have hw0 : w1 0 = 0 := by rw [hw1 0 (by decide)]; sl_simp; try exact hv0
  have hw2 : w1 2 = v 2 := by rw [hw1 2 (by decide)]; sl_simp
  sl_step Hc
  all_goals try (rw [hw2, h2]; bv_omega)
  sl_step Hc
  iapply free_rt (by sl_simp; try exact hw0) $$ Hc HW [E4]
  · sl_simp; iexact E4
  iintro %z %hz2 HW
  sl_simp
  have hz' : Clobbers v z (1 :: callerSaved) := by
    intro j hj
    simp only [List.mem_cons, not_or] at hj
    have h10 : j ≠ 10 := by rintro rfl; exact hj.2 (by decide)
    rw [hz2 j hj.2]; simp only [updX, hj.1, h10, if_false]
    rw [hw1 j hj.2]; simp [updX, hj.1, h10]
  have R' : SR10 x z := R.cl (L := 1 :: callerSaved) hz'
    (fun j hj => by simp only [List.mem_cons] at hj ⊢; rcases hj with h | h <;> simp [h])
  ihave H6 := lpRaw_slots (x 2 - 256) l pb pc _ _ _ _ $$ [Hnx Hct Hw D1 D2 D3 E1 E2 E3]
  · isplitl [Hnx]; · iexact Hnx
    iframe Hct; isplitl [Hw]; · iexact Hw
    iframe D1 D2 D3 E1 E2 E3
  ihave H39 := f39_tail (x := x) (by omega) $$ [H20 H6 H13]
  · iframe
  iapply st_3f24 hE hn (fa := fa) R' hF hok $$ Hc [H39 Hlo Hsv HW HT] HP HLp
  isplitl [H39]; · iexact H39
  unfold fT; iframe Hlo Hsv HW; iexact HT

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `40003ea8`: patch the `break`s of the loop at `x 2 - 256`, free its lists, and return. -/
theorem st_3ea8 {v g : Nat → BitVec 64} {e6 : Em} {ls : List Loc} {l : Lp} {L' : List Lp}
    (R : SR10 x v) (hF : FKeep f g) (hX : e.Ext e6) (hsp6 : e6.sp = e.sp)
    (hI : e6.Inv (l.br.map (·, e.sp) ++ (B ++ chOpn L' e.sp))) (hL : L'.map Lp.hd = L.map Lp.hd) :
    ⊢ □ cCtx pm fa fn -∗ fT x f Φ fa src bs s e B L n tb -∗ slots (x 2 - 416) 20 -∗ lpS (x 2 - 256) l -∗
      slots (x 2 - 208) 13 -∗ pSt (x 10) src bs s e6 ls -∗ lpAt s L' -∗
      WP (AExpr.run ⟨&statement_inner+0x988#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have R0 := R
  obtain ⟨hR, h2, h8⟩ := R0
  have hv0 : v 0 = 0 := by rw [hR 0 (by decide)]; exact hx0
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC HT H20 Hl H13 HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  unfold lpS
  icases Hl with ⟨Hnx, Hct, Hw, Hbr, Hco⟩
  unfold plAt
  icases Hbr with ⟨%pb, %cap, %⟨hc1, hc2⟩, D1, D2, D3, D4⟩
  have hpl : (pl32 l.br).length = l.br.length := by simp [pl32]
  rw [hpl] at hc1 ⊢
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  rw [cs_sext_ofNat (a := l.br.length) (by omega)]
  have hb : (!BitVec.slt (0 : BitVec 64) (BitVec.ofNat 64 l.br.length)) = decide (l.br.length = 0) := by
    rw [show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl, cs_slt (by omega) (by omega)]
    by_cases h : l.br.length = 0 <;> simp [h] <;> omega
  rw [hb]
  sl_cases hz0
  · simp only [decide_eq_true_eq, List.length_eq_zero_iff] at hz0
    rw [hz0, List.map_nil, List.nil_append] at hI
    sl_regs w hw
    have R' : SR10 x w := R.cs (by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved))
    iapply st_3f14 hE hn (fa := fa) R' hF ⟨hX, hsp6, hI, hL⟩ $$ Hc HT H20
      [Hnx Hct Hw Hco D1 D2 D3 D4] H13 HP HLp
    unfold lpS plAt; iframe Hnx Hct Hw Hco
    iexists pb, cap; isplitr; · ipureintro; rw [hpl]; exact ⟨hc1, hc2⟩
    rw [hpl]; iframe
  · simp only [decide_eq_true_eq] at hz0
    unfold pSt
    icases HP with ⟨HTk, Hfs, HE, Hcs, Hlc⟩
    sl_step Hc
    all_goals try (rw [h8]; done)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs w hw
    have hwc : Clobbers v w callerSaved := by
      rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)
    iapply st_3ec0 (c := x 10) (q := x 2 - 416) (pbs := l.br) (R := B ++ chOpn L' e.sp) hal hals
      (by bv_omega) hc1 hc2 l.br.length 0 w g e6 (by omega) (by omega)
      (by rw [hwc 0 (by decide)]; exact hv0) (by rw [hwc 8 (by decide)]; exact h8)
      (by rw [hwc 2 (by decide)]; exact h2) (by rw [← hw]; sl_simp; rfl)
      (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp)
      (by rw [List.drop_zero, hsp6]; exact hI) $$ HC Hfs HE [D1] [D2] D4
    · iapply ptsN_cong (by bv_omega) rfl $$ D1
    · iapply ptsN_cong (by bv_omega) rfl $$ D2
    iintro %v' %e7 %⟨hc', hx7, hsp7, hI7, hnc, hnl, hni⟩ Hfs HE D1 D2 D4
    have R' : SR10 x v' := R.cs (hwc.trans hc')
    iapply st_3f14 hE hn (fa := fa) R' hF ⟨hX.trans hx7, hsp7.trans hsp6, hI7, hL⟩
      $$ Hc HT H20 [Hnx Hct Hw Hco D1 D2 D3 D4] H13 [HTk Hfs HE Hcs Hlc] HLp
    · unfold lpS plAt; iframe Hnx Hct Hw Hco
      iexists pb, cap; isplitr; · ipureintro; rw [hpl]; exact ⟨hc1, hc2⟩
      rw [hpl]; iframe D4
      isplitl [D1]; · iapply ptsN_cong (by bv_omega) rfl $$ D1
      isplitl [D2]; · iapply ptsN_cong (by bv_omega) rfl $$ D2
      iexact D3
    · unfold pSt; iframe HTk Hfs HE
      rw [hnc, hnl, hni]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `tok_is(c->cur, s)` with `s` in the read-only image. -/
theorem st_ti {y g : Nat → BitVec 64} {t : Tok} (hy2 : y 2 = x 2 - 416) (hy0 : y 0 = 0)
    (hy10 : y 10 = x 10 + 32#64) (j : Nat) (str : List Byte)
    (himg : (postText.drop j).take (str.length + 1) = str ++ [0]) (hj : j ≤ postTextLen) (h0 : 0 ∉ str)
    (h11 : y 11 = &_etext#64 + BitVec.ofNat 64 j) :
    ⊢ □ cCtx pm fa fn -∗ □ cstrQ src .discard rwPerm bs -∗ stLo x n tb -∗
      tokAt (x 10 + 32#64) src bs t -∗
      (∀ w, ⌜Clobbers y w callerSaved⌝ -∗ stLo x n tb -∗ tokAt (x 10 + 32#64) src bs t -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&tok_is#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #Hb Hlo HT K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  ihave #HM := roImg_str (pm := pm) j _ himg hj $$ HI
  ihave #HQ : cstrQ (y 11) .discard pm str $$ []
  · rw [h11]; unfold cstrQ; isplitl; · ipureintro; exact h0
    iexact HM
  ihave ⟨Hlo, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) 4 (by omega) hsl).1 $$ Hlo
  iapply tok_is_spec y g hpm hy0 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    (by rw [hy10]; bv_omega) Φ $$ Hc Hb HQ [HT] [Hs]
  · rw [hy10]; iexact HT
  · rw [hy2, show x 2 - 416 - BitVec.ofNat 64 (8 * 4) = x 2 - 416 - 32 by rfl]; iexact Hs
  iintro %w %hc HT Hs
  rw [show (~~~1#64 : BitVec 64) = 18446744073709551614#64 by rfl]
  iapply K $$ %w %hc [Hlo Hs] [HT]
  · iapply (st_carve (x := x) (n := n) (tb := tb) 4 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 416 - BitVec.ofNat 64 (8 * 4) = x 2 - 416 - 32 by rfl, ← hy2]; iexact Hs
  · rw [← hy10]; iexact HT

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40003e1c`: restore the lexer state after the body, jump back to the condition, patch the
condition's exit jump. -/
theorem st_3e1c {v g : Nat → BitVec 64} {e5 : Em} {ls : List Loc} {l : Lp} {L' : List Lp}
    {cj : Option Nat} {tg oa : Nat} {lna : BitVec 32} {t1a t2a : Tok}
    (R : SR10 x v) (hF : FKeep f g) (hX : e.Ext e5) (hs5 : e5.sp = e.sp)
    (hI : e5.Inv (cj.toList.map (·, e.sp) ++ (l.br.map (·, e.sp) ++ (B ++ chOpn L' e.sp))))
    (hJ : e5.JT0 tg e.sp) (hL : L'.map Lp.hd = L.map Lp.hd)
    (h20 : v 20 = BitVec.ofNat 64 tg) (h18 : v 18 = cjBv cj) (h26 : v 26 = src + BitVec.ofNat 64 oa)
    (hoa : oa ≤ bs.length) (h21 : v 21 = lna.signExtend 64) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ fT x f Φ fa src bs s e B L n tb -∗ slots (x 2 - 416) 20 -∗
      lpS (x 2 - 256) l -∗ tokAt (x 2 - 208) src bs t1a -∗ tokAt (x 2 - 160) src bs t2a -∗
      slots (x 2 - 112) 1 -∗ cTk (x 10) src bs -∗ psRest (x 10) s e5 ls -∗ lpAt s L' -∗
      WP (AExpr.run ⟨&statement_inner+0x8fc#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have R0 := R
  obtain ⟨hR, h2, h8⟩ := R0
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ ⟨Hlo, Sv, HW, HG, HV, HN, HTl, HX, K⟩ H20 Hl HA HB H1 HT HPr HLp
  unfold cxX
  icases HX with ⟨⟨%x0, X0⟩, ⟨%x16, X16⟩⟩
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨⟨%c8, C8⟩, ⟨%c24, C24⟩, ⟨%c0, %c1, %c2, %c3, %c4, %c5, C0, C1, C2, C3, C4, C5⟩,
    ⟨%d0, %d1, %d2, %d3, %d4, %d5, D0, D1, D2, D3, D4, D5⟩⟩ := cTk_own $$ HT
  ihave ⟨%ha, A0, A1, A2, A3, A4, A5, #AD⟩ := tokAt_eq.1 $$ HA
  ihave ⟨%hb, B0, B1, B2, B3, B4, B5, #BD⟩ := tokAt_eq.1 $$ HB
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  sl_regs u hu
  rw [h26, h21, sext_lo32F]
  have Ru : SR10 x u := R.cl (L := 1 :: callerSaved) (by rw [← hu]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: callerSaved)))
    (fun j hj => by simp only [List.mem_cons] at hj ⊢; rcases hj with h | h <;> simp [h])
  ihave HT : cTk (x 10) src bs $$ [C8 C24 C0 C1 C2 C3 C4 C5 D0 D1 D2 D3 D4 D5]
  · iapply cTk_eq.2
    iexists oa, lna, t1a, t2a
    isplitl [C8 C24]
    · iapply lxAt_eq.2; isplitr; · ipureintro; exact hoa
      iframe
    isplitl [C0 C1 C2 C3 C4 C5]
    · iapply tokAt_eq.2; isplitr; · ipureintro; exact ha
      iframe; iexact AD
    · iapply tokAt_eq.2; isplitr; · ipureintro; exact hb
      iframe; iexact BD
  ihave H13 := f13_join (x := x) (by omega) $$ [A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5 H1]
  · isplitl [A0 A1 A2 A3 A4 A5]; · iexists _, _, _, _, _, _; iframe
    isplitl [B0 B1 B2 B3 B4 B5]; · iexists _, _, _, _, _, _; iframe
    iexact H1
  icases HPr with ⟨Hfs, HE, Hcs, Hlc⟩
  iapply st_ejb hE hn (y := u) Ru.2.1 (Ru.1 0 (by decide) ▸ hx0) (Ru.1 3 (by decide) ▸ hgp)
    (by rw [← hu]; sl_simp; exact h8) (e1 := e5) (tg := tg)
    (by rw [← hu]; sl_simp; exact h20) (by have := hJ.2; have := hI.2.2.2.2.2.2.1; omega)
    $$ HC HΦ Hlo HW HV Hfs HE
  iintro %w2 %⟨hc2, -⟩ Hlo HW HV Hfs HE
  rw [show u 1 &&& 18446744073709551614#64 = &statement_inner+0x978#64 by rw [← hu]; sl_simp]
  have Rw2 := Ru.cs hc2
  have w18 : w2 18 = cjBv cj := by rw [hc2 18 (by decide), ← hu]; sl_simp; exact h18
  ihave ⟨%hok', HE⟩ := emAt_ok $$ HE
  have hj := jb_eq e5 tg
  have hlen : e5.len + 3 ≤ 65535 := by rw [hj.1] at hok'; omega
  obtain ⟨I5, X5⟩ := e5.jumpBack_inv hI (by rw [hs5]; exact hJ) hlen
  have hs6 : (e5.jumpBack tg).sp = e.sp := by rw [hj.2.1, hs5]
  ihave HX : cxX (x 10) $$ [X0 X16]
  · unfold cxX; isplitl [X0]; · iexists _; iexact X0
    iexists _; iexact X16
  sl_step Hc
  have w0 : w2 0 = 0 := by rw [Rw2.1 0 (by decide)]; exact hx0
  rw [w18, w0]
  rcases cj with _ | p
  · rw [show (cjBv none).slt 0 = true by decide, if_pos rfl]
    iapply st_3ea8 hE hn (v := w2) Rw2 hF (e6 := e5.jumpBack tg) (hX.trans X5) hs6
      (by simpa only [Option.toList, List.map_nil, List.nil_append] using I5) hL
      $$ HC [Hlo Sv HW HG HV HN HTl HX K] H20 Hl H13 [HT Hfs HE Hcs Hlc] HLp
    · unfold fT; iframe
    · iapply pSt_eq.2; simp only [psRest, hj.2.2.1, hj.2.2.2, jb_ni]; iframe
  simp only [Option.toList, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at I5
  have hk := I5.key_lt (List.mem_cons_self ..)
  rw [show (cjBv (some p)).slt 0 = false by
    simp only [cjBv]; rw [show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl, cs_slt (by omega) (by omega)]
    simp, if_neg (by decide)]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u2 hu2
  have Ru2 : SR10 x u2 := Rw2.cl (L := 1 :: callerSaved)
    (by rw [← hu2]; eclobu (fun _ _ => rfl : Clobbers w2 w2 (1 :: callerSaved)))
    (fun j hj => by simp only [List.mem_cons] at hj ⊢; rcases hj with h | h <;> simp [h])
  have u10 : u2 10 = x 10 := by rw [← hu2]; sl_simp; exact Rw2.2.2
  iapply patch_jump_spec (x := u2) (a := p) (Ru2.1 0 (by decide) ▸ hx0)
    (by rw [u10]; exact hal) hals
    (by rw [← hu2]; sl_simp; rw [w18]; rfl) hk $$ HC [Hfs] HE
  · rw [u10]; iexact Hfs
  iintro %u3 %hc3 Hfs HE
  rw [show u2 1 &&& 18446744073709551614#64 = &statement_inner+0x988#64 by rw [← hu2]; sl_simp]
  have Ru3 := Ru2.cs hc3
  obtain ⟨I6, X6⟩ := Em.patch_inv' I5 hs6.symm
  rw [u10]
  iapply st_3ea8 hE hn (v := u3) Ru3 hF (e6 := (e5.jumpBack tg).patch p) (hX.trans (X5.trans X6))
    (by rw [Em.patch_sp, hs6]) I6 hL
    $$ HC [Hlo Sv HW HG HV HN HTl HX K] H20 Hl H13 [HT Hfs HE Hcs Hlc] HLp
  · unfold fT; iframe
  · iapply pSt_eq.2; simp only [psRest, Em.patch_nc, Em.patch_nl, Em.patch_ni, hj.2.2.1, hj.2.2.2, jb_ni]; iframe


set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40003d18`: label the update clause, swap the lexer back to the saved state (after
`cond;`), keeping the post-body state on the stack, and compile the update expression. -/
theorem st_3d18 {v g : Nat → BitVec 64} {e4 : Em} {ls : List Loc} {l : Lp} {L' : List Lp}
    {cj : Option Nat} {tg os : Nat} {lns : BitVec 32} {t1s t2s : Tok}
    (R : SR10 x v) (hF : FKeep f g) (hX : e.Ext e4) (hs4 : e4.sp = e.sp)
    (hI : e4.Inv (cj.toList.map (·, e.sp) ++ (l.br.map (·, e.sp) ++ (B ++ chOpn L' e.sp))))
    (hJ : e4.JT0 tg e.sp) (hL : L'.map Lp.hd = L.map Lp.hd)
    (h14 : v 14 = s) (h19 : v 19 = x 10 + 32#64) (h9 : v 9 = (0x4000f000#64 : Addr))
    (h20 : v 20 = BitVec.ofNat 64 tg) (h18 : v 18 = cjBv cj) (h24 : v 24 = src + BitVec.ofNat 64 os)
    (hos : os ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ fT x f Φ fa src bs s e B L n tb -∗
      slots (x 2 - 416) 1 -∗ ptsN (x 2 - 408) (.own 1) rwPerm 8 (lns.signExtend 64) -∗
      tokW (x 2 - 400) -∗ tokAt (x 2 - 352) src bs t1s -∗ tokAt (x 2 - 304) src bs t2s -∗
      lpS (x 2 - 256) l -∗ slots (x 2 - 208) 13 -∗ pSt (x 10) src bs s e4 ls -∗ lpAt s L' -∗
      WP (AExpr.run ⟨&statement_inner+0x7f8#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have R0 := R
  obtain ⟨hR, h2, h8⟩ := R0
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ #Hb ⟨Hlo, Sv, HW, HG, HV, HN, HTl, HX, K⟩ H1 P8 TW HA HB Hl H13 HP HLp
  unfold cxX
  icases HX with ⟨⟨%x0, X0⟩, ⟨%x16, X16⟩⟩
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%hl, Hlen, ⟨%b, Hbar⟩, KE⟩ := emAt_label $$ HE
  ihave ⟨%o, %ln, %t1, %t2, HLx, HTA, HTB⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ho, L8, L24⟩ := lxAt_eq.1 $$ HLx
  ihave ⟨%hta, C0, C1, C2, C3, C4, C5, #CD⟩ := tokAt_eq.1 $$ HTA
  ihave ⟨%htb, D0, D1, D2, D3, D4, D5, #DD⟩ := tokAt_eq.1 $$ HTB
  ihave ⟨%ha, A0, A1, A2, A3, A4, A5, #AD⟩ := tokAt_eq.1 $$ HA
  ihave ⟨%hb, B0, B1, B2, B3, B4, B5, #BD⟩ := tokAt_eq.1 $$ HB
  ihave ⟨⟨%v0, %v1, %v2, %v3, %v4, %v5, V0, V1, V2, V3, V4, V5⟩,
    ⟨%w0, %w1, %w2, %w3, %w4, %w5, W0, W1, W2, W3, W4, W5⟩, H1b⟩ := f13_split (x := x) (by omega) $$ H13
  sl_step Hc
  all_goals try (rw [h14]; done)
  rw [cs_sext_ofNat (a := e4.len) (by omega)]
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try (rw [h14]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  sl_regs u hu
  rw [h24, sext_lo32F, ext32_ofNat]
  ihave HE := KE $$ Hlen Hbar
  have Ru : SR10 x u := R.cl (L := 1 :: 27 :: 26 :: 24 :: 21 :: callerSaved)
    (by rw [← hu]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: 27 :: 26 :: 24 :: 21 :: callerSaved)))
    (fun j hj => by simp only [List.mem_cons] at hj ⊢; rcases hj with h | h | h | h | h | h <;> simp [h])
  have u26 : u 26 = src + BitVec.ofNat 64 o := by rw [← hu]; sl_simp
  have u21 : u 21 = ln.signExtend 64 := by rw [← hu]; sl_simp
  have u20 : u 20 = BitVec.ofNat 64 tg := by rw [← hu]; sl_simp; exact h20
  have u18 : u 18 = cjBv cj := by rw [← hu]; sl_simp; exact h18
  ihave HT1 : tokAt (x 10 + 32#64) src bs t1s $$ [C0 C1 C2 C3 C4 C5]
  · iapply tokAt_eq.2; isplitr; · ipureintro; exact ha
    iframe; iexact AD
  iapply st_ti hE hn (y := u) Ru.2.1 (Ru.1 0 (by decide) ▸ hx0) (by rw [← hu]; sl_simp; exact h19)
    524 (cMsg ")") rparen_img (by unfold postTextLen; omega) (by decide) (by rw [← hu]; sl_simp; rw [h9]; rfl)
    $$ HC Hb Hlo HT1
  iintro %w %hc Hlo HT1
  rw [show u 1 &&& 18446744073709551614#64 = &statement_inner+0x8f8#64 by rw [← hu]; sl_simp]
  have Rw := Ru.cs hc
  have w20 : w 20 = BitVec.ofNat 64 tg := by rw [hc 20 (by decide)]; exact u20
  have w18 : w 18 = cjBv cj := by rw [hc 18 (by decide)]; exact u18
  have w26 : w 26 = src + BitVec.ofNat 64 o := by rw [hc 26 (by decide)]; exact u26
  have w21 : w 21 = ln.signExtend 64 := by rw [hc 21 (by decide)]; exact u21
  ihave HT : cTk (x 10) src bs $$ [L8 L24 HT1 D0 D1 D2 D3 D4 D5]
  · iapply cTk_eq.2; iexists os, lns, t1s, t2s
    isplitl [L8 L24]
    · iapply lxAt_eq.2; isplitr; · ipureintro; exact hos
      iframe
    isplitl [HT1]; · iexact HT1
    iapply tokAt_eq.2; isplitr; · ipureintro; exact hb
    iframe; iexact BD
  ihave HV1 : tokAt (x 2 - 208) src bs t1 $$ [V0 V1 V2 V3 V4 V5]
  · iapply tokAt_eq.2; isplitr; · ipureintro; exact hta
    iframe; iexact CD
  ihave HW1 : tokAt (x 2 - 160) src bs t2 $$ [W0 W1 W2 W3 W4 W5]
  · iapply tokAt_eq.2; isplitr; · ipureintro; exact htb
    iframe; iexact DD
  ihave H20 := f20_join (x := x) (by omega) $$ [H1 P8 TW A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5]
  · iframe H1 TW
    isplitl [P8]; · iexists _; iexact P8
    isplitl [A0 A1 A2 A3 A4 A5]; · iexists _, _, _, _, _, _; iframe
    iexists _, _, _, _, _, _; iframe
  ihave HX : cxX (x 10) $$ [X0 X16]
  · unfold cxX; isplitl [X0]; · iexists _; iexact X0
    iexists _; iexact X16
  have hLb := e4.label_inv hI
  have hJ' : e4.label.JT0 tg e.sp := hLb.2.1.2.1 _ _ hJ
  sl_step Hc
  have w0 : w 0 = 0 := by rw [Rw.1 0 (by decide)]; exact hx0
  by_cases hz : w 10 = w 0
  rotate_left
  · rw [if_neg hz]
    iapply st_3e1c hE hn (v := w) Rw hF (e5 := e4.label) (hX.trans hLb.2.1) (by rw [Em.label_sp, hs4])
      hLb.1 hJ' hL w20 w18 w26 ho w21
      $$ HC HΦ [Hlo Sv HW HG HV HN HTl HX K] H20 Hl HV1 HW1 H1b HT [Hfs HE Hcs Hlc] HLp
    · unfold fT; iframe
    · simp only [psRest, Em.label_nc, Em.label_nl, Em.label_ni]; iframe
  rw [if_pos hz]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : SR10 x y := Rw.cl (L := 1 :: callerSaved)
    (by rw [← hy]; eclobu (fun _ _ => rfl : Clobbers w w (1 :: callerSaved)))
    (fun j hj => by simp only [List.mem_cons] at hj ⊢; rcases hj with h | h <;> simp [h])
  iapply st_pp hE hn (y := y) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0) (Ry.1 3 (by decide) ▸ hgp)
    (by rw [← hy]; sl_simp; exact Rw.2.2) (e1 := e4.label) hLb.1
    (by rw [← hy]; sl_simp <;> first | rfl | decide)
    $$ HC HΦ Hb Hlo HW HG HV [HT Hfs HE Hcs Hlc] HN
  · iapply pSt_eq.2; simp only [psRest, Em.label_nc, Em.label_nl, Em.label_ni]; iframe
  iintro %w2 %g2 %e2 %⟨hc2, hg2, hok⟩ Hlo HW HG HV HP HN
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0xafc#64 by rw [← hy]; sl_simp]
  have Rw2 := Ry.cs hc2
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  sl_step Hc
  sl_step Hc
  sl_regs y2 hy2
  have Ry2 : SR10 x y2 := Rw2.cl (L := 1 :: callerSaved)
    (by rw [← hy2]; eclobu (fun _ _ => rfl : Clobbers w2 w2 (1 :: callerSaved)))
    (fun j hj => by simp only [List.mem_cons] at hj ⊢; rcases hj with h | h <;> simp [h])
  iapply st_pop hE hn (y := y2) Ry2.2.1 (Ry2.1 0 (by decide) ▸ hx0) (Ry2.1 3 (by decide) ▸ hgp)
    (by rw [← hy2]; sl_simp; exact Rw2.2.2) hok.2.1 (by rw [hok.2.2.1]; omega)
    $$ HC HΦ Hlo HW HV Hfs HE
  iintro %w3 %hc3 Hlo HW HV Hfs HE
  rw [show y2 1 &&& 18446744073709551614#64 = &statement_inner+0xb04#64 by rw [← hy2]; sl_simp]
  have Rw3 := Ry2.cs hc3
  ihave ⟨%hok', HE⟩ := emAt_ok $$ HE
  sl_step Hc
  obtain ⟨X2, I2, hs2, -, P2⟩ := hok
  obtain ⟨I3, X3, hs3⟩ := Em.emitPop_inv' I2 (P2.of_sp (by omega)) (by omega) hok'.1
  have rr : ∀ j, j = 20 ∨ j = 18 ∨ j = 26 ∨ j = 21 → w3 j = w j := by
    intro j hj
    rcases hj with rfl | rfl | rfl | rfl <;>
    · rw [hc3 _ (by decide), ← hy2]; sl_simp; rw [hc2 _ (by decide), ← hy]; sl_simp
  iapply st_3e1c hE hn (v := w3) Rw3 (hF.trans hg2) (e5 := e2.emitPop)
    (hX.trans (hLb.2.1.trans (X2.trans X3))) (by rw [hs3, hs2, Em.label_sp, hs4]; omega)
    I3 ((X2.trans X3).2.1 _ _ hJ') hL
    ((rr 20 (by decide)).trans w20) ((rr 18 (by decide)).trans w18) ((rr 26 (by decide)).trans w26) ho
    ((rr 21 (by decide)).trans w21)
    $$ HC HΦ [Hlo Sv HW HG HV HN HTl HX K] H20 Hl HV1 HW1 H1b HT [Hfs HE Hcs Hlc] HLp
  · unfold fT; iframe
  · simp only [psRest, emitPop_nc, emitPop_nl, emitPop_ni]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40003ca8`: after the body, patch the `continue` jumps to the update clause. -/
theorem st_3ca8 {v g : Nat → BitVec 64} {e4 : Em} {ls : List Loc} {l : Lp} {L' : List Lp}
    {cj : Option Nat} {tg os : Nat} {lns : BitVec 32} {t1s t2s : Tok}
    (R : SR10 x v) (hF : FKeep f g) (hX : e.Ext e4) (hs4 : e4.sp = e.sp)
    (hI : e4.Inv (l.co.map (·, e.sp) ++
      (cj.toList.map (·, e.sp) ++ (l.br.map (·, e.sp) ++ (B ++ chOpn L' e.sp)))))
    (hJ : e4.JT0 tg e.sp) (hL : L'.map Lp.hd = L.map Lp.hd)
    (h19 : v 19 = x 10 + 32#64) (h9 : v 9 = (0x4000f000#64 : Addr))
    (h20 : v 20 = BitVec.ofNat 64 tg) (h18 : v 18 = cjBv cj) (h24 : v 24 = src + BitVec.ofNat 64 os)
    (hos : os ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ fT x f Φ fa src bs s e B L n tb -∗
      slots (x 2 - 416) 1 -∗ ptsN (x 2 - 408) (.own 1) rwPerm 8 (lns.signExtend 64) -∗
      tokW (x 2 - 400) -∗ tokAt (x 2 - 352) src bs t1s -∗ tokAt (x 2 - 304) src bs t2s -∗
      lpS (x 2 - 256) l -∗ slots (x 2 - 208) 13 -∗ pSt (x 10) src bs s e4 ls -∗ lpAt s L' -∗
      WP (AExpr.run ⟨&statement_inner+0x788#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have R0 := R
  obtain ⟨hR, h2, h8⟩ := R0
  have hv0 : v 0 = 0 := by rw [hR 0 (by decide)]; exact hx0
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ #Hb HT H1 P8 TW HA HB Hl H13 HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  unfold lpS
  icases Hl with ⟨Hnx, Hct, Hw, Hbr, Hco⟩
  unfold plAt
  icases Hco with ⟨%pb, %cap, %⟨hc1, hc2⟩, D1, D2, D3, D4⟩
  have hpl : (pl32 l.co).length = l.co.length := by simp [pl32]
  rw [hpl] at hc1 ⊢
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  rw [cs_sext_ofNat (a := l.co.length) (by omega)]
  have hb : (!BitVec.slt (0 : BitVec 64) (BitVec.ofNat 64 l.co.length)) = decide (l.co.length = 0) := by
    rw [show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl, cs_slt (by omega) (by omega)]
    by_cases h : l.co.length = 0 <;> simp [h] <;> omega
  rw [hb]
  unfold pSt
  icases HP with ⟨HTk, Hfs, HE, Hcs, Hlc⟩
  sl_cases hz0
  · simp only [decide_eq_true_eq, List.length_eq_zero_iff] at hz0
    rw [hz0, List.map_nil, List.nil_append] at hI
    sl_step Hc
    all_goals try (rw [h8]; done)
    sl_step Hc
    sl_regs w hw
    have hwc : Clobbers v w callerSaved := by
      rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)
    iapply st_3d18 hE hn (v := w) (ls := ls) (R.cs hwc) hF hX hs4 hI hJ hL (by rw [← hw]; sl_simp)
      (by rw [hwc 19 (by decide)]; exact h19) (by rw [hwc 9 (by decide)]; exact h9)
      (by rw [hwc 20 (by decide)]; exact h20) (by rw [hwc 18 (by decide)]; exact h18)
      (by rw [hwc 24 (by decide)]; exact h24) hos
      $$ HC HΦ Hb HT H1 P8 TW HA HB [Hnx Hct Hw Hbr D1 D2 D3 D4] H13 [HTk Hfs HE Hcs Hlc] HLp
    · unfold lpS plAt; iframe Hnx Hct Hw Hbr
      iexists pb, cap; isplitr; · ipureintro; rw [hpl]; exact ⟨hc1, hc2⟩
      rw [hpl]; iframe
    · iapply pSt_eq.2; simp only [psRest]; iframe
  · simp only [decide_eq_true_eq] at hz0
    sl_step Hc
    all_goals try (rw [h8]; done)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs w hw
    have hwc : Clobbers v w callerSaved := by
      rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)
    iapply st_3cc0 (c := x 10) (q := x 2 - 416) (pbs := l.co)
      (R := cj.toList.map (·, e.sp) ++ (l.br.map (·, e.sp) ++ (B ++ chOpn L' e.sp))) hal hals
      (by bv_omega) hc1 hc2 l.co.length 0 w g e4 (by omega) (by omega)
      (by rw [hwc 0 (by decide)]; exact hv0) (by rw [hwc 8 (by decide)]; exact h8)
      (by rw [hwc 2 (by decide)]; exact h2) (by rw [← hw]; sl_simp; rfl)
      (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp)
      (by rw [List.drop_zero, hs4]; exact hI) $$ HC Hfs HE [D1] [D2] D4
    · iapply ptsN_cong (by bv_omega) rfl $$ D1
    · iapply ptsN_cong (by bv_omega) rfl $$ D2
    iintro %v' %e7 %⟨hc', hx7, hsp7, hI7, hnc, hnl, hni, h14⟩ Hfs HE D1 D2 D4
    have hvc := hwc.trans hc'
    iapply st_3d18 hE hn (v := v') (R.cs hvc) hF (hX.trans hx7) (hsp7.trans hs4) hI7
      (hx7.2.1 _ _ hJ) hL h14
      (by rw [hvc 19 (by decide)]; exact h19) (by rw [hvc 9 (by decide)]; exact h9)
      (by rw [hvc 20 (by decide)]; exact h20) (by rw [hvc 18 (by decide)]; exact h18)
      (by rw [hvc 24 (by decide)]; exact h24) hos
      $$ HC HΦ Hb HT H1 P8 TW HA HB [Hnx Hct Hw Hbr D1 D2 D3 D4] H13 [HTk Hfs HE Hcs Hlc] HLp
    · unfold lpS plAt; iframe Hnx Hct Hw Hbr
      iexists pb, cap; isplitr; · ipureintro; rw [hpl]; exact ⟨hc1, hc2⟩
      rw [hpl]; iframe D4
      isplitl [D1]; · iapply ptsN_cong (by bv_omega) rfl $$ D1
      isplitl [D2]; · iapply ptsN_cong (by bv_omega) rfl $$ D2
      iexact D3
    · iapply pSt_eq.2; simp only [psRest]; rw [hnc, hnl, hni]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40003bcc`: the skip loop's `advance(c)` (with the token buffer at `sp + 16`). -/
theorem st_3bcc {v g : Nat → BitVec 64} {e3 : Em} {ls : List Loc} (R : SR10 x v) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ stLo x n tb -∗
      tokW (x 2 - 400) -∗ rtWorld -∗ cpVarsF fa -∗ pSt (x 10) src bs s e3 ls -∗
      (∀ w g', ⌜Clobbers v w (1 :: callerSaved) ∧ FKeep g g'⌝ -∗ stLo x n tb -∗ tokW (x 2 - 400) -∗
        rtWorld -∗ cpVarsF fa -∗ pSt (x 10) src bs s e3 ls -∗
        WP (AExpr.run ⟨&statement_inner+0x68c#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&statement_inner+0x6ac#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have R0 := R
  obtain ⟨hR, h2, h8⟩ := R0
  have hv0 : v 0 = 0 := by rw [hR 0 (by decide)]; exact hx0
  have hv3 : v 3 = gpAddr := by rw [hR 3 (by decide)]; exact hgp
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ #Hb Hlo H6 HW HV HP K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, HPr⟩ := pSt_eq.1 $$ HP
  ihave ⟨%o, %ln, %t1, %t2, HL, HTA, HTB⟩ := cTk_eq.1 $$ HT
  ihave ⟨%hta, C0, C1, C2, C3, C4, C5, -⟩ := tokAt_eq.1 $$ HTA
  ihave ⟨%htb, D0, D1, D2, D3, D4, D5, #DD⟩ := tokAt_eq.1 $$ HTB
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have u0 : u 0 = 0 := by rw [← hu]; sl_simp; try exact hv0
  have u3 : u 3 = gpAddr := by rw [← hu]; sl_simp; exact hv3
  have u2 : u 2 = x 2 - 416 := by rw [← hu]; sl_simp; exact h2
  have u10 : u 10 = x 2 - 400 := by rw [← hu]; sl_simp; rw [h2]; bv_omega
  have u11 : u 11 = x 10 := by rw [← hu]; sl_simp; exact h8
  have u8 : u 8 = x 10 := by rw [← hu]; sl_simp; exact h8
  have u1 : u 1 = &statement_inner+0x6e8#64 := by rw [← hu]; sl_simp
  have uA : Clobbers v u (1 :: callerSaved) := by
    rw [← hu]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: callerSaved))
  ihave ⟨Hlo, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) 192 (by omega) hsl).1 $$ Hlo
  iapply lex_spec (x := u) (f := g) u0 u3 (by rw [u2]; bv_omega) (by rw [u2]; bv_omega)
    (by rw [u10]; bv_omega) (by rw [u11]; exact hal) hbs (o := o) (ln := ln) $$ HC HΦ Hb
    [K Hlo HPr C0 C1 C2 C3 C4 C5 D0 D1 D2 D3 D4 D5] [Hs] [H6] HV HW [HL]
  rotate_left
  · rw [u2, show x 2 - 416 - 1536 = x 2 - 416 - BitVec.ofNat 64 (8 * 192) by rfl]; iexact Hs
  · rw [u10]; iexact H6
  · rw [u11]; iexact HL
  simp only [lexK]
  rw [u1, u10, u11, u2]
  iintro %x' %f' %o' %ln' %tk %⟨hc', hf', h10'⟩ Hs HW HV HL HT
  have e2 : x' 2 = x 2 - 416 := by rw [hc' 2 (by decide), u2]
  have e8 : x' 8 = x 10 := by rw [hc' 8 (by decide), u8]
  have e3 : x' 3 = gpAddr := by rw [hc' 3 (by decide), u3]
  have eA : Clobbers v x' (1 :: callerSaved) :=
    uA.trans (hc'.mono fun j hj => by simp only [List.mem_cons] at hj ⊢; simp [hj])
  rw [show (&statement_inner+0x6e8#64 &&& 18446744073709551614#64 : BitVec 64) = &statement_inner+0x6e8#64 by decide]
  ihave ⟨%htk, T0, T1, T2, T3, T4, T5, #TD⟩ := tokAt_eq.1 $$ HT
  ihave ⟨Hfa, %wl, Hl⟩ := (show cpVarsF fa ⊢ iprop(ptsN &cur_filename#64 (.own 1) rwPerm 8 fa ∗
    ∃ w : BitVec 32, ptsN &cur_line#64 (.own 1) rwPerm 4 w) from .rfl) $$ HV
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  ihave ⟨C2a, C2b⟩ := cs_split8 _ _ $$ C2
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  ihave C2 := ptsN_join8 _ _ $$ [C2a C2b]
  · iframe
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with Hl
  all_goals try (rw [e3]; rfl)
  sl_step Hc
  sl_regs w hw
  have hA : Clobbers v w (1 :: callerSaved) := by rw [← hw]; eclobu eA
  iapply K $$ %w %f' %⟨hA, hf'⟩ [Hlo Hs] [T0 T1 T2 T3 T4 T5] HW [Hfa Hl]
    [HL C0 C1 C2 C3 C4 C5 D0 D1 D2 D3 D4 D5 HPr]
  · iapply (st_carve (x := x) (n := n) (tb := tb) 192 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 416 - BitVec.ofNat 64 (8 * 192) = x 2 - 416 - 1536 by rfl]; iexact Hs
  · iexists _, _, _, _, _, _; iframe
  · unfold cpVarsF; iframe Hfa; iexists _; iexact Hl
  iapply pSt_eq.2; iframe HPr
  iapply cTk_eq.2; iexists o', ln', t2, tk
  iframe HL
  isplitl [C0 C1 C2 C3 C4 C5]
  · iapply tokAt_eq.2; isplitr; · ipureintro; exact htb
    iframe; iexact DD
  iapply tokAt_eq.2; isplitr; · ipureintro; exact htk
  iframe; iexact TD

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40003c74`: `)`, then the body as a loop with no continue target yet. -/
theorem st_3c74 {v g : Nat → BitVec 64} {e3 : Em} {ls : List Loc}
    {cj : Option Nat} {tg os : Nat} {lns : BitVec 32} {t1s t2s : Tok}
    (R : SR10 x v) (hF : FKeep f g) (hX : e.Ext e3) (hs3 : e3.sp = e.sp)
    (hI : e3.Inv (cj.toList.map (·, e.sp) ++ (B ++ chOpn L e.sp)))
    (hJ : e3.JT0 tg e.sp) (hC : ChCt e L)
    (hQ : v 18 = cjBv cj ∧ v 19 = x 10 + 32#64 ∧ v 20 = BitVec.ofNat 64 tg ∧
      v 24 = src + BitVec.ofNat 64 os) (hos : os ≤ bs.length) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      fT x f Φ fa src bs s e B L n tb -∗
      slots (x 2 - 416) 1 -∗ ptsN (x 2 - 408) (.own 1) rwPerm 8 (lns.signExtend 64) -∗
      tokW (x 2 - 400) -∗ tokAt (x 2 - 352) src bs t1s -∗ tokAt (x 2 - 304) src bs t2s -∗
      slots (x 2 - 256) 6 -∗ slots (x 2 - 208) 13 -∗ pSt (x 10) src bs s e3 ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0x754#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have R0 := R
  obtain ⟨hR, h2, h8⟩ := R0
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  have keep : ∀ {a b : Nat → BitVec 64} {L : List Nat}, Clobbers a b L →
      (∀ j ∈ L, j ∈ 1 :: 9 :: callerSaved) →
      (a 18 = cjBv cj ∧ a 19 = x 10 + 32#64 ∧ a 20 = BitVec.ofNat 64 tg ∧
        a 24 = src + BitVec.ofNat 64 os) →
      (b 18 = cjBv cj ∧ b 19 = x 10 + 32#64 ∧ b 20 = BitVec.ofNat 64 tg ∧
        b 24 = src + BitVec.ofNat 64 os) := by
    intro a b L h hL ⟨q1, q2, q3, q4⟩
    have k : ∀ j, j ∉ (1 :: 9 :: callerSaved) → b j = a j := fun j hj => h j (fun hm => hj (hL j hm))
    exact ⟨(k 18 (by decide)).trans q1, (k 19 (by decide)).trans q2, (k 20 (by decide)).trans q3,
      (k 24 (by decide)).trans q4⟩
  have sub0 : ∀ j ∈ callerSaved, j ∈ 1 :: 9 :: callerSaved :=
    fun j hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)
  have sub1 : ∀ j ∈ 1 :: callerSaved, j ∈ 1 :: 9 :: callerSaved := by
    intro j hj; simp only [List.mem_cons] at hj ⊢; rcases hj with h | h <;> simp [h]
  iintro #HS #HC #HΦ #Hb HT H1 P8 TW HA HB H6 H13 HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  unfold fT
  icases HT with ⟨Hlo, Sv, HW, HG, HV, HN, HTl, HX, K⟩
  ihave ⟨HTk, HPr⟩ := pSt_eq.1 $$ HP
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have cy : Clobbers v y (1 :: 9 :: callerSaved) := by
    rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: 9 :: callerSaved))
  have Ry : SR10 x y := R.cl cy (fun j hj => by simp only [List.mem_cons] at hj ⊢; rcases hj with h | h | h <;> simp [h])
  have y9 : y 9 = (0x4000f000#64 : Addr) := by rw [← hy]; sl_simp
  iapply st_exp hE hn (y := y) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0) (Ry.1 3 (by decide) ▸ hgp)
    (by rw [← hy]; sl_simp; exact h8) 524 (cMsg ")") rparen_img (by unfold postTextLen; omega) (by decide)
    (by decide) (by rw [← hy]; sl_simp <;> first | rfl | decide) $$ HC HΦ Hb Hlo HW HV HTk
  iintro %w %g1 %⟨hc, hg⟩ Hlo HW HV HTk
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0x764#64 by rw [← hy]; sl_simp]
  have Rw := Ry.cs hc
  have w9 : w 9 = (0x4000f000#64 : Addr) := (hc 9 (by decide)).trans y9
  have Qw := keep hc sub0 (keep cy (fun _ h => h) hQ)
  have hw0 : w 0 = 0 := Rw.1 0 (by decide) ▸ hx0
  ihave H6 := slots_any 6 _ $$ H6
  ihave ⟨%bs0, %hl0, Hz⟩ := anyBytes_open _ _ $$ H6
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y2 hy2
  have cy2 : Clobbers w y2 (1 :: callerSaved) := by
    rw [← hy2]; eclobu (fun _ _ => rfl : Clobbers w w (1 :: callerSaved))
  have Ry2 : SR10 x y2 := Rw.cl cy2 (fun j hj => by simp only [List.mem_cons] at hj ⊢; rcases hj with h | h <;> simp [h])
  have y2_10 : y2 10 = x 2 - 256 := by rw [← hy2]; sl_simp; rw [Rw.2.1]; bv_omega
  iapply memset_spec y2 g1 rwPerm rfl rfl bs0 (by rw [hl0, ← hy2]; sl_simp)
    (by rw [← hy2]; sl_simp; try exact hw0) Φ $$ Hc [Hz]
  · rw [y2_10]; iexact Hz
  iintro Hz %y' %hcl
  rw [show y2 1 &&& ~~~1#64 = &statement_inner+0x774#64 by rw [← hy2]; sl_simp,
    show (y2 11).extractLsb' 0 8 = 0 by rw [← hy2]; sl_simp; first | rfl | (rw [hw0]; rfl), hl0, y2_10]
  ihave ⟨Q0, Q8, Q12, QB, QC⟩ := lp_zero _ $$ Hz
  have ccl : Clobbers y2 y' callerSaved :=
    hcl.mono fun j hj => by simp at hj; rcases hj with rfl | rfl | rfl <;> decide
  have Ry' : SR10 x y' := Ry2.cs ccl
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Q8
  all_goals try (rw [Ry'.2.1]; bv_omega)
  sl_step Hc
  sl_regs y3 hy3
  have cy3 : Clobbers y' y3 (1 :: callerSaved) := by
    rw [← hy3]; eclobu (fun _ _ => rfl : Clobbers y' y' (1 :: callerSaved))
  have Ry3 : SR10 x y3 := Ry'.cl cy3 (fun j hj => by simp only [List.mem_cons] at hj ⊢; rcases hj with h | h <;> simp [h])
  have Qy3 := keep cy3 sub1 (keep ccl sub0 (keep cy2 sub1 Qw))
  have y3_9 : y3 9 = (0x4000f000#64 : Addr) :=
    (cy3 9 (by decide)).trans ((ccl 9 (by decide)).trans ((cy2 9 (by decide)).trans w9))
  have hC3 : ChCt e3 (⟨x 2 - 256, none, [], []⟩ :: L) := by
    intro l hl t ht
    rcases List.mem_cons.1 hl with rfl | hl
    · cases ht
    · exact hC.ext hX hs3 rfl l hl t ht
  have hy'0 : y' 0 = 0 := Ry'.1 0 (by decide) ▸ hx0
  rw [show BitVec.extractLsb' 0 32 (y' 0 + 18446744073709551615#64) = 0xffffffff#32 by rw [hy'0]; rfl]
  iapply st_lb hE hn (y := y3) Ry3.2.1 (Ry3.1 0 (by decide) ▸ hx0) (Ry3.1 3 (by decide) ▸ hgp)
    (lp := x 2 - 256) (by bv_omega) (by bv_omega) (B1 := cj.toList.map (·, e.sp) ++ B) (L1 := L)
    (e1 := e3) (ct := none)
    (by rw [← hy3]; sl_simp; exact Ry'.2.2) (by rw [← hy3]; sl_simp; rw [Ry'.2.1]; bv_omega)
    (by rw [hs3, List.append_assoc]; exact hI) hC3
    $$ HS HC HΦ Hb Hlo HW HG HV [HTk HPr] HN HTl HLp HX [Q0 Q8 Q12 QB QC]
  · iapply pSt_eq.2; iframe
  · unfold lpS
    simp only [ctBv, pl32, List.map_nil]
    iframe Q8 QB QC
    isplitl [Q0]; · iexists _; iexact Q0
    iexists _; iexact Q12
  iintro %w4 %g4 %e4 %ls4 %l' %L2 %⟨hc4, hg4, ⟨X4, hs4, I4, hL4⟩, -⟩ Hlo HW HG HV HP HN HTl HLp HX Hl
  rw [show y3 1 &&& 18446744073709551614#64 = &statement_inner+0x788#64 by rw [← hy3]; sl_simp]
  obtain ⟨-, hL2⟩ := lp_hd_ct hL4
  rw [hs3] at hs4 I4
  have hperm : ((cj.toList.map (·, e.sp) ++ B) ++ chOpn (l' :: L2) e.sp).Perm
      (l'.co.map (·, e.sp) ++ (cj.toList.map (·, e.sp) ++ (l'.br.map (·, e.sp) ++ (B ++ chOpn L2 e.sp)))) := by
    rw [chOpn_cons, List.map_append]
    exact List.perm_iff_count.2 fun a => by simp only [List.count_append]; omega
  have Qw4 := keep hc4 sub0 Qy3
  iapply st_3ca8 hE hn (v := w4) (ls := ls4) (Ry3.cs hc4) (hF.trans (hg.trans hg4)) (hX.trans X4) hs4
    (I4.perm hperm) (X4.2.1 _ _ hJ) hL2 Qw4.2.1 ((hc4 9 (by decide)).trans y3_9) Qw4.2.2.1 Qw4.1
    Qw4.2.2.2 hos $$ HC HΦ Hb [Hlo Sv HW HG HV HN HTl HX K] H1 P8 TW HA HB Hl H13 HP HLp
  unfold fT; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `40004004`: `syntax_error("unterminated for")`. -/
theorem st_4004 {y g : Nat → BitVec 64} (hy2 : y 2 = x 2 - 416) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ stLo x n tb -∗ rtWorld -∗
      WP (AExpr.run ⟨&statement_inner+0xae4#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ HV Hlo HW
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨-, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) 180 (by omega) hsl).1 $$ Hlo
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  iapply syntax_error_lit (x := w) (pm := pm) (fa := fa) (fn := fn) 1020 _
    (by rw [← hw]; sl_simp; try exact hy0) (by rw [← hw]; sl_simp; exact hy3)
    (by rw [← hw]; sl_simp; rw [hy2]; bv_omega) (by rw [← hw]; sl_simp; rw [hy2]; bv_omega)
    (by rw [← hw]; sl_simp; try rfl) unt_img (by unfold postTextLen; omega) (by decide) (by decide) (by decide)
    $$ HC HV [Hs] HW HΦ
  rw [← hw]; sl_simp; rw [hy2]; iexact Hs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40003bcc` entered from a branch with registers `v` (relative to the loop head's `v0`). -/
theorem st_3bcc' {v0 v g : Nat → BitVec 64} {e3 : Em} {ls : List Loc} (R : SR10 x v0)
    (hc : Clobbers v0 v (27 :: 1 :: callerSaved)) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ stLo x n tb -∗
      tokW (x 2 - 400) -∗ rtWorld -∗ cpVarsF fa -∗ pSt (x 10) src bs s e3 ls -∗
      (∀ w g', ⌜Clobbers v0 w (27 :: 1 :: callerSaved) ∧ FKeep g g'⌝ -∗ stLo x n tb -∗
        tokW (x 2 - 400) -∗ rtWorld -∗ cpVarsF fa -∗ pSt (x 10) src bs s e3 ls -∗
        WP (AExpr.run ⟨&statement_inner+0x68c#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&statement_inner+0x6ac#64, v, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb Hlo TW HW HV HP K
  have Rv : SR10 x v := R.cl hc (by decide)
  iapply st_3bcc hE hn (v := v) Rv $$ HC HΦ Hb Hlo TW HW HV HP
  iintro %w %g' %⟨hc', hg⟩ Hlo TW HW HV HP
  iapply K $$ %w %g' %⟨hc.trans (hc'.mono (by decide)), hg⟩ Hlo TW HW HV HP

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40003bbc`: the skip loop's depth tracking (and the `unterminated for` error). -/
theorem st_3bbc {v0 v g : Nat → BitVec 64} {e3 : Em} {ls : List Loc} (R : SR10 x v0)
    (hc : Clobbers v0 v (27 :: 1 :: callerSaved))
    (h22 : v 22 = 1#64) (h21 : v 21 = 41#64) (h26 : v 26 = 40#64) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ stLo x n tb -∗
      tokW (x 2 - 400) -∗ rtWorld -∗ cpVarsF fa -∗ pSt (x 10) src bs s e3 ls -∗
      (∀ w g', ⌜Clobbers v0 w (27 :: 1 :: callerSaved) ∧ FKeep g g'⌝ -∗ stLo x n tb -∗
        tokW (x 2 - 400) -∗ rtWorld -∗ cpVarsF fa -∗ pSt (x 10) src bs s e3 ls -∗
        WP (AExpr.run ⟨&statement_inner+0x68c#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&statement_inner+0x69c#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have Rv : SR10 x v := R.cl hc (by decide)
  obtain ⟨hR, h2, h8⟩ := Rv
  have hv0 : v 0 = 0 := by rw [hR 0 (by decide)]; exact hx0
  have hv3 : v 3 = gpAddr := by rw [hR 3 (by decide)]; exact hgp
  iintro #HC #HΦ #Hb Hlo TW HW HV HP K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%k, %l, %off, %hoff, Kk, Kp, Kl, W⟩ := pSt_tk $$ HP
  sl_step Hc
  all_goals try (rw [h8]; try bv_omega)
  sl_step Hc
  sl_cases hk
  · sl_regs z hz
    iapply st_4004 hE hn (y := z) (by rw [← hz]; sl_simp; exact h2) (by rw [← hz]; sl_simp; try exact hv0)
      (by rw [← hz]; sl_simp; exact hv3) $$ HC HΦ HV Hlo HW
  sl_step Hc
  sl_step Hc
  sl_cases hb
  · sl_step Hc
    all_goals try (rw [h8]; try bv_omega)
    sl_step Hc
    sl_cases hl
    · sl_regs z hz
      ihave HP := W $$ Kk Kp Kl
      iapply st_3bcc' hE hn (v := z) R (by rw [← hz]; eclobu hc) $$ HC HΦ Hb Hlo TW HW HV HP K
    sl_step Hc
    all_goals try (rw [h8]; try bv_omega)
    all_goals try bv_omega
    ihave ⟨%h0b, HS⟩ := (show cstrQ src .discard rwPerm bs ⊢
      iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
    ihave ⟨#Hj, -⟩ := bytesQ_read (bs ++ [0]) off src (by simp; omega) $$ HS
    sl_step Hc with Hj
    all_goals try bv_omega
    sl_step Hc
    sl_cases h40
    · sl_step Hc
      sl_cases h41
      · sl_regs z hz
        ihave HP := W $$ Kk Kp Kl
        iapply st_3bcc' hE hn (v := z) R (by rw [← hz]; eclobu hc) $$ HC HΦ Hb Hlo TW HW HV HP K
      sl_step Hc
      sl_step Hc
      sl_regs z hz
      ihave HP := W $$ Kk Kp Kl
      iapply st_3bcc' hE hn (v := z) R (by rw [← hz]; eclobu hc) $$ HC HΦ Hb Hlo TW HW HV HP K
    sl_step Hc
    sl_step Hc
    sl_regs z hz
    ihave HP := W $$ Kk Kp Kl
    iapply st_3bcc' hE hn (v := z) R (by rw [← hz]; eclobu hc) $$ HC HΦ Hb Hlo TW HW HV HP K
  sl_regs z hz
  ihave HP := W $$ Kk Kp Kl
  iapply st_3bcc' hE hn (v := z) R (by rw [← hz]; eclobu hc) $$ HC HΦ Hb Hlo TW HW HV HP K

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40003bac`: the skip loop over the update clause (the Löb hypothesis), exiting at the `)`
at depth 0 into the body. -/
theorem st_3bac {e3 : Em} {ls : List Loc} {cj : Option Nat} {tg os : Nat} {lns : BitVec 32}
    {t1s t2s : Tok} (hX : e.Ext e3) (hs3 : e3.sp = e.sp)
    (hI : e3.Inv (cj.toList.map (·, e.sp) ++ (B ++ chOpn L e.sp)))
    (hJ : e3.JT0 tg e.sp) (hC : ChCt e L) (hos : os ≤ bs.length) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      ∀ (v g : Nat → BitVec 64), ⌜SR10 x v ∧ v 22 = 1#64 ∧ v 21 = 41#64 ∧ v 26 = 40#64 ∧
        (v 18 = cjBv cj ∧ v 19 = x 10 + 32#64 ∧ v 20 = BitVec.ofNat 64 tg ∧
          v 24 = src + BitVec.ofNat 64 os) ∧ FKeep f g⌝ -∗
      fT x f Φ fa src bs s e B L n tb -∗
      slots (x 2 - 416) 1 -∗ ptsN (x 2 - 408) (.own 1) rwPerm 8 (lns.signExtend 64) -∗
      tokW (x 2 - 400) -∗ tokAt (x 2 - 352) src bs t1s -∗ tokAt (x 2 - 304) src bs t2s -∗
      slots (x 2 - 256) 6 -∗ slots (x 2 - 208) 13 -∗ pSt (x 10) src bs s e3 ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0x68c#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  iintro #HS #HC #HΦ #Hb
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  iloeb as IH
  iintro %v %g %⟨R, h22, h21, h26, hQ, hF⟩ HT H1 P8 TW HA HB H6 H13 HP HLp
  have R0 := R
  obtain ⟨hR, h2, h8⟩ := R0
  unfold fT
  icases HT with ⟨Hlo, Sv, HW, HG, HV, HN, HTl, HX, K⟩
  have hIH : ∀ w g', Clobbers v w (27 :: 1 :: callerSaved) → FKeep g g' →
      SR10 x w ∧ w 22 = 1#64 ∧ w 21 = 41#64 ∧ w 26 = 40#64 ∧
        (w 18 = cjBv cj ∧ w 19 = x 10 + 32#64 ∧ w 20 = BitVec.ofNat 64 tg ∧
          w 24 = src + BitVec.ofNat 64 os) ∧ FKeep f g' := by
    intro w g' hc hg
    have k : ∀ j, j ∉ (27 :: 1 :: callerSaved) → w j = v j := hc
    exact ⟨R.cl hc (by decide), (k 22 (by decide)).trans h22,
      (k 21 (by decide)).trans h21, (k 26 (by decide)).trans h26,
      ⟨(k 18 (by decide)).trans hQ.1, (k 19 (by decide)).trans hQ.2.1,
        (k 20 (by decide)).trans hQ.2.2.1, (k 24 (by decide)).trans hQ.2.2.2⟩, hF.trans hg⟩
  sl_step Hc
  sl_cases h27
  · iapply st_3bbc hE hn (v0 := v) (v := v) R (fun _ _ => rfl) h22 h21 h26 $$ HC HΦ Hb Hlo TW HW HV HP [Sv HG HN HTl HX K H1 P8 HA HB H6 H13 HLp]
    iintro %w %g' %⟨hc, hg⟩ Hlo TW HW HV HP
    iapply IH $$ %w %g' %(hIH w g' hc hg) [Hlo Sv HW HG HV HN HTl HX K] H1 P8 TW HA HB H6 H13 HP HLp
    iframe
  ihave ⟨%k, %l, %off, %hoff, Kk, Kp, Kl, W⟩ := pSt_tk $$ HP
  sl_step Hc
  all_goals try (rw [h8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_cases hb
  · sl_step Hc
    all_goals try (rw [h8]; try bv_omega)
    sl_step Hc
    sl_cases hl
    · sl_regs z hz
      ihave HP := W $$ Kk Kp Kl
      iapply st_3bbc hE hn (v0 := v) (v := z) R (by rw [← hz]; eclobu (fun _ _ => rfl : Clobbers v v (27 :: 1 :: callerSaved)))
        (by rw [← hz]; sl_simp; exact h22) (by rw [← hz]; sl_simp; exact h21)
        (by rw [← hz]; sl_simp; exact h26) $$ HC HΦ Hb Hlo TW HW HV HP [Sv HG HN HTl HX K H1 P8 HA HB H6 H13 HLp]
      iintro %w %g' %⟨hc, hg⟩ Hlo TW HW HV HP
      iapply IH $$ %w %g' %(hIH w g' hc hg) [Hlo Sv HW HG HV HN HTl HX K] H1 P8 TW HA HB H6 H13 HP HLp
      iframe
    sl_step Hc
    all_goals try (rw [h8]; try bv_omega)
    all_goals try bv_omega
    ihave ⟨%h0b, HSb⟩ := (show cstrQ src .discard rwPerm bs ⊢
      iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
    ihave ⟨#Hj, -⟩ := bytesQ_read (bs ++ [0]) off src (by simp; omega) $$ HSb
    sl_step Hc with Hj
    all_goals try bv_omega
    sl_step Hc
    sl_cases h41
    · sl_regs z hz
      ihave HP := W $$ Kk Kp Kl
      iapply st_3bbc hE hn (v0 := v) (v := z) R (by rw [← hz]; eclobu (fun _ _ => rfl : Clobbers v v (27 :: 1 :: callerSaved)))
        (by rw [← hz]; sl_simp; exact h22) (by rw [← hz]; sl_simp; exact h21)
        (by rw [← hz]; sl_simp; exact h26) $$ HC HΦ Hb Hlo TW HW HV HP [Sv HG HN HTl HX K H1 P8 HA HB H6 H13 HLp]
      iintro %w %g' %⟨hc, hg⟩ Hlo TW HW HV HP
      iapply IH $$ %w %g' %(hIH w g' hc hg) [Hlo Sv HW HG HV HN HTl HX K] H1 P8 TW HA HB H6 H13 HP HLp
      iframe
    sl_regs z hz
    ihave HP := W $$ Kk Kp Kl
    have cz : Clobbers v z callerSaved := by
      rw [← hz]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)
    iapply st_3c74 hE hn (v := z) (R.cs cz) hF hX hs3 hI hJ hC
      ⟨(cz 18 (by decide)).trans hQ.1, (cz 19 (by decide)).trans hQ.2.1,
        (cz 20 (by decide)).trans hQ.2.2.1, (cz 24 (by decide)).trans hQ.2.2.2⟩ hos
      $$ HS HC HΦ Hb [Hlo Sv HW HG HV HN HTl HX K] H1 P8 TW HA HB H6 H13 HP HLp
    unfold fT; iframe
  sl_regs z hz
  ihave HP := W $$ Kk Kp Kl
  iapply st_3bbc hE hn (v0 := v) (v := z) R (by rw [← hz]; eclobu (fun _ _ => rfl : Clobbers v v (27 :: 1 :: callerSaved)))
    (by rw [← hz]; sl_simp; exact h22) (by rw [← hz]; sl_simp; exact h21)
    (by rw [← hz]; sl_simp; exact h26) $$ HC HΦ Hb Hlo TW HW HV HP [Sv HG HN HTl HX K H1 P8 HA HB H6 H13 HLp]
  iintro %w %g' %⟨hc, hg⟩ Hlo TW HW HV HP
  iapply IH $$ %w %g' %(hIH w g' hc hg) [Hlo Sv HW HG HV HN HTl HX K] H1 P8 TW HA HB H6 H13 HP HLp
  iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40003b1c`: `;` after the condition, then snapshot the lexer and enter the skip loop. -/
theorem st_3b1c {v g : Nat → BitVec 64} {e3 : Em} {ls : List Loc} {cj : Option Nat} {tg : Nat}
    (R : SR10 x v) (hF : FKeep f g) (hX : e.Ext e3) (hs3 : e3.sp = e.sp)
    (hI : e3.Inv (cj.toList.map (·, e.sp) ++ (B ++ chOpn L e.sp)))
    (hJ : e3.JT0 tg e.sp) (hC : ChCt e L)
    (h9 : v 9 = (0x4000f000#64 : Addr)) (h18 : v 18 = cjBv cj) (h19 : v 19 = x 10 + 32#64)
    (h20 : v 20 = BitVec.ofNat 64 tg) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      fB x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e3 ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0x5fc#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have R0 := R
  obtain ⟨hR, h2, h8⟩ := R0
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HS #HC #HΦ #Hb ⟨H39, Hlo, Sv, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HTk, HPr⟩ := pSt_eq.1 $$ HP
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have cy : Clobbers v y (1 :: callerSaved) := by
    rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: callerSaved))
  have Ry : SR10 x y := R.cl cy (by decide)
  iapply st_exp hE hn (y := y) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0) (Ry.1 3 (by decide) ▸ hgp)
    (by rw [← hy]; sl_simp; exact h8) 956 (cMsg ";") semi_img (by unfold postTextLen; omega) (by decide)
    (by decide) (by rw [← hy]; sl_simp; rw [h9]; rfl) $$ HC HΦ Hb Hlo HW HV HTk
  iintro %w %g1 %⟨hc, hg⟩ Hlo HW HV HTk
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0x608#64 by rw [← hy]; sl_simp]
  have Rw := Ry.cs hc
  have cw : Clobbers v w (1 :: callerSaved) := cy.trans (hc.mono (by decide))
  ihave ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩ := cTk_eq.1 $$ HTk
  ihave ⟨%ho, L8, L24⟩ := lxAt_eq.1 $$ HL
  ihave ⟨%ht1, A0, A1, A2, A3, A4, A5, #AD⟩ := tokAt_eq.1 $$ T1
  ihave ⟨%ht2, B0, B1, B2, B3, B4, B5, #BD⟩ := tokAt_eq.1 $$ T2
  unfold cxX
  icases HX with ⟨⟨%c0, X0⟩, ⟨%c16, X16⟩⟩
  ihave ⟨H20, H6, H13⟩ := f39_head (x := x) (by omega) $$ H39
  ihave ⟨S0, ⟨%p8, P8⟩, TW, ⟨%d0, %d1, %d2, %d3, %d4, %d5, D0, D1, D2, D3, D4, D5⟩,
    ⟨%f0, %f1, %f2, %f3, %f4, %f5, E0, E1, E2, E3, E4, E5⟩⟩ := f20_split (x := x) (by omega) $$ H20
  rw [show x 10 + 80#64 = x 10 + 32#64 + 48#64 by bv_omega]
  sl_step Hc with A0
  all_goals try (rw [Rw.2.2]; try bv_omega)
  sl_step Hc with A1
  all_goals try (rw [Rw.2.2]; try bv_omega)
  sl_step Hc with A2
  all_goals try (rw [Rw.2.2]; try bv_omega)
  sl_step Hc with A3
  all_goals try (rw [Rw.2.2]; try bv_omega)
  sl_step Hc with A4
  all_goals try (rw [Rw.2.2]; try bv_omega)
  sl_step Hc with A5
  all_goals try (rw [Rw.2.2]; try bv_omega)
  sl_step Hc with B0
  all_goals try (rw [Rw.2.2]; try bv_omega)
  sl_step Hc with B1
  all_goals try (rw [Rw.2.2]; try bv_omega)
  sl_step Hc with B2
  all_goals try (rw [Rw.2.2]; try bv_omega)
  sl_step Hc with B3
  all_goals try (rw [Rw.2.2]; try bv_omega)
  sl_step Hc with B4
  all_goals try (rw [Rw.2.2]; try bv_omega)
  sl_step Hc with B5
  all_goals try (rw [Rw.2.2]; try bv_omega)
  sl_step Hc with L24
  all_goals try (rw [Rw.2.2]; try bv_omega)
  sl_step Hc with X0
  all_goals try (rw [Rw.2.2]; try bv_omega)
  sl_step Hc with L8
  all_goals try (rw [Rw.2.2]; try bv_omega)
  sl_step Hc with X16
  all_goals try (rw [Rw.2.2]; try bv_omega)
  sl_step Hc with P8
  all_goals try (rw [Rw.2.1]; try bv_omega)
  sl_step Hc with D0
  all_goals try (rw [Rw.2.1]; try bv_omega)
  sl_step Hc with D1
  all_goals try (rw [Rw.2.1]; try bv_omega)
  sl_step Hc with D2
  all_goals try (rw [Rw.2.1]; try bv_omega)
  sl_step Hc with D3
  all_goals try (rw [Rw.2.1]; try bv_omega)
  sl_step Hc with D4
  all_goals try (rw [Rw.2.1]; try bv_omega)
  sl_step Hc with D5
  all_goals try (rw [Rw.2.1]; try bv_omega)
  sl_step Hc with E0
  all_goals try (rw [Rw.2.1]; try bv_omega)
  sl_step Hc with E1
  all_goals try (rw [Rw.2.1]; try bv_omega)
  sl_step Hc with E2
  all_goals try (rw [Rw.2.1]; try bv_omega)
  sl_step Hc with E3
  all_goals try (rw [Rw.2.1]; try bv_omega)
  sl_step Hc with E4
  all_goals try (rw [Rw.2.1]; try bv_omega)
  sl_step Hc with E5
  all_goals try (rw [Rw.2.1]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have Rz : SR10 x z := Rw.cl (L := 21 :: 22 :: 23 :: 24 :: 25 :: 26 :: 27 :: callerSaved)
    (by rw [← hz]; eclobu (fun _ _ => rfl : Clobbers w w (21 :: 22 :: 23 :: 24 :: 25 :: 26 :: 27 :: callerSaved)))
    (by decide)
  have hw0 : w 0 = 0#64 := by rw [Rw.1 0 (by decide)]; exact hx0
  have pz : SR10 x z ∧ z 22 = 1#64 ∧ z 21 = 41#64 ∧ z 26 = 40#64 ∧
      (z 18 = cjBv cj ∧ z 19 = x 10 + 32#64 ∧ z 20 = BitVec.ofNat 64 tg ∧
        z 24 = src + BitVec.ofNat 64 o) ∧ FKeep f g1 :=
    ⟨Rz, by rw [← hz]; sl_simp, by rw [← hz]; sl_simp,
      by rw [← hz]; sl_simp,
      ⟨by rw [← hz]; sl_simp; rw [cw 18 (by decide)]; exact h18,
        by rw [← hz]; sl_simp; rw [cw 19 (by decide)]; exact h19,
        by rw [← hz]; sl_simp; rw [cw 20 (by decide)]; exact h20,
        by rw [← hz]; sl_simp⟩, hF.trans hg⟩
  rw [show x 10 + 32#64 + 48#64 = x 10 + 80#64 by bv_omega]
  iapply st_3bac hE hn (os := o) (lns := ln) (t1s := t1) (t2s := t2) hX hs3 hI hJ hC ho $$ HS HC HΦ Hb
    %z %g1 %pz [Hlo Sv HW HG HV HN HTl X0 X16 K] S0 P8 TW [D0 D1 D2 D3 D4 D5] [E0 E1 E2 E3 E4 E5]
    H6 H13 [L8 L24 A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5 HPr] HLp
  · unfold fT cxX; iframe Hlo Sv HW HG HV HN HTl K; isplitl [X0]
    · iexists _; iexact X0
    · iexists _; iexact X16
  · iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
    iframe; iexact AD
  · iapply tokAt_eq.2; isplitr; · ipureintro; exact ht2
    iframe; iexact BD
  · iapply pSt_eq.2; isplitr [HPr]
    · iapply cTk_eq.2; iexists o, ln, t1, t2
      isplitl [L8 L24]
      · iapply lxAt_eq.2; isplitr; · ipureintro; exact ho
        iframe
      isplitl [A0 A1 A2 A3 A4 A5]
      · iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
        iframe; iexact AD
      · iapply tokAt_eq.2; isplitr; · ipureintro; exact ht2
        iframe; iexact BD
    · iexact HPr

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40003ae8`: `;` after the init clause, label the loop head, compile the condition. -/
theorem st_3ae8 {v g : Nat → BitVec 64} {e2 : Em} {ls : List Loc}
    (R : SR10 x v) (hF : FKeep f g) (hX : e.Ext e2) (hs2 : e2.sp = e.sp)
    (hI : e2.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L)
    (h9 : v 9 = (0x4000f000#64 : Addr)) (h19 : v 19 = x 10 + 32#64) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      fB x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e2 ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0x5c8#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have R0 := R
  obtain ⟨hR, h2, h8⟩ := R0
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HS #HC #HΦ #Hb HB HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  icases HB with ⟨H39, Hlo, Sv, HW, HG, HV, HN, HTl, HX, K⟩
  ihave ⟨HTk, HPr⟩ := pSt_eq.1 $$ HP
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have cy : Clobbers v y (1 :: callerSaved) := by
    rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: callerSaved))
  have Ry : SR10 x y := R.cl cy (by decide)
  iapply st_exp hE hn (y := y) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0) (Ry.1 3 (by decide) ▸ hgp)
    (by rw [← hy]; sl_simp; exact h8) 956 (cMsg ";") semi_img (by unfold postTextLen; omega) (by decide)
    (by decide) (by rw [← hy]; sl_simp; rw [h9]; rfl) $$ HC HΦ Hb Hlo HW HV HTk
  iintro %w %g1 %⟨hc, hg⟩ Hlo HW HV HTk
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0x5d4#64 by rw [← hy]; sl_simp]
  have Rw := Ry.cs hc
  have cw : Clobbers v w (1 :: callerSaved) := cy.trans (hc.mono (by decide))
  icases HPr with ⟨Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%hl, Hlen, ⟨%b, Hbar⟩, KE⟩ := emAt_label $$ HE
  sl_step Hc with Hfs
  all_goals try (rw [Rw.2.2]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [cs_sext_ofNat (a := e2.len) (by omega)]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  rw [ext32_ofNat]
  ihave HE := KE $$ Hlen Hbar
  sl_regs u hu
  have Ru : SR10 x u := Rw.cl (L := 1 :: 20 :: callerSaved)
    (by rw [← hu]; eclobu (fun _ _ => rfl : Clobbers w w (1 :: 20 :: callerSaved))) (by decide)
  have u20 : u 20 = BitVec.ofNat 64 e2.len := by rw [← hu]; sl_simp
  have u9 : u 9 = (0x4000f000#64 : Addr) := by rw [← hu]; sl_simp; rw [cw 9 (by decide)]; exact h9
  have u19 : u 19 = x 10 + 32#64 := by rw [← hu]; sl_simp; rw [cw 19 (by decide)]; exact h19
  ihave ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩ := cTk_eq.1 $$ HTk
  iapply st_ti hE hn (y := u) Ru.2.1 (Ru.1 0 (by decide) ▸ hx0)
    (by rw [← hu]; sl_simp; rw [cw 19 (by decide)]; exact h19)
    956 (cMsg ";") semi_img (by unfold postTextLen; omega) (by decide)
    (by rw [← hu]; sl_simp; rw [cw 9 (by decide), h9]; rfl) $$ HC Hb Hlo T1
  iintro %w2 %hc2 Hlo T1
  rw [show u 1 &&& 18446744073709551614#64 = &statement_inner+0x5f4#64 by rw [← hu]; sl_simp]
  have Rw2 := Ru.cs hc2
  ihave HTk : cTk (x 10) src bs $$ [HL T1 T2]
  · iapply cTk_eq.2; iexists o, ln, t1, t2; iframe
  have hLb := e2.label_inv hI
  sl_step Hc
  sl_regs y2 hy2
  have Ry2 : SR10 x y2 := Rw2.cl (L := 18 :: callerSaved)
    (by rw [← hy2]; eclobu (fun _ _ => rfl : Clobbers w2 w2 (18 :: callerSaved))) (by decide)
  have y9 : y2 9 = (0x4000f000#64 : Addr) := by rw [← hy2]; sl_simp; rw [hc2 9 (by decide)]; exact u9
  have y19 : y2 19 = x 10 + 32#64 := by rw [← hy2]; sl_simp; rw [hc2 19 (by decide)]; exact u19
  have y20 : y2 20 = BitVec.ofNat 64 e2.len := by
    rw [← hy2]; sl_simp; rw [hc2 20 (by decide)]; exact u20
  have y0 : y2 0 = 0#64 := by rw [Ry2.1 0 (by decide)]; exact hx0
  sl_step Hc
  by_cases hz : y2 10 = 0#64
  rotate_left
  · rw [if_neg hz]
    iapply st_3b1c hE hn (v := y2) (cj := none) (tg := e2.len) (e3 := e2.label) Ry2 (hF.trans hg)
      (hX.trans hLb.2.1) (by rw [Em.label_sp, hs2]) (by simpa using hLb.1)
      (by rw [← hs2]; exact hLb.2.2) hC y9
      (by rw [← hy2]; sl_simp; rw [Rw2.1 0 (by decide), hx0]; rfl) y19 y20
      $$ HS HC HΦ Hb [H39 Hlo Sv HW HG HV HN HTl HX K] [HTk Hfs HE Hcs Hlc] HLp
    · unfold fB fT; iframe
    · iapply pSt_eq.2; simp only [psRest, Em.label_nc, Em.label_nl, Em.label_ni]; iframe
  rw [if_pos hz]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have Ry3 : SR10 x y3 := Ry2.cl (L := 1 :: callerSaved)
    (by rw [← hy3]; eclobu (fun _ _ => rfl : Clobbers y2 y2 (1 :: callerSaved))) (by decide)
  iapply st_pp hE hn (y := y3) Ry3.2.1 (Ry3.1 0 (by decide) ▸ hx0) (Ry3.1 3 (by decide) ▸ hgp)
    (by rw [← hy3]; sl_simp; exact Ry2.2.2) (e1 := e2.label) hLb.1
    (by rw [← hy3]; sl_simp)
    $$ HC HΦ Hb Hlo HW HG HV [HTk Hfs HE Hcs Hlc] HN
  · iapply pSt_eq.2; simp only [psRest, Em.label_nc, Em.label_nl, Em.label_ni]; iframe
  iintro %w3 %g2 %e4 %⟨hc3, hg2, hok⟩ Hlo HW HG HV HP HN
  rw [show y3 1 &&& 18446744073709551614#64 = &statement_inner+0xb80#64 by rw [← hy3]; sl_simp]
  have Rw3 := Ry3.cs hc3
  ihave ⟨HTk, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  obtain ⟨X4, I4, hs4, -, -⟩ := hok
  simp only [Em.label_sp] at hs4
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y4 hy4
  have Ry4 : SR10 x y4 := Rw3.cl (L := 1 :: callerSaved)
    (by rw [← hy4]; eclobu (fun _ _ => rfl : Clobbers w3 w3 (1 :: callerSaved))) (by decide)
  have hcp : cPops 34 = 1 ∧ cPushes 34 = 0 := by decide
  iapply st_ej hE hn (y := y4) (e1 := e4) (op := 34) Ry4.2.1 (Ry4.1 0 (by decide) ▸ hx0)
    (Ry4.1 3 (by decide) ▸ hgp) (by rw [← hy4]; sl_simp; exact Rw3.2.2)
    (by rw [← hy4]; sl_simp; simp [Rw3.1 0 (by decide), hx0]) (by decide)
    (by rw [hcp.1]; omega) $$ HC HΦ Hlo HW HV Hfs HE
  iintro %w4 %⟨hc4, h10', -⟩ Hlo HW HV Hfs HE
  rw [show y4 1 &&& 18446744073709551614#64 = &statement_inner+0xb8c#64 by rw [← hy4]; sl_simp]
  have Rw4 := Ry4.cs hc4
  rw [hcp.1, hcp.2]
  ihave ⟨%hok', HE⟩ := emAt_ok $$ HE
  have hlen : e4.len + 3 ≤ 65535 := by rw [eI_len] at hok'; simp [Em.u16b] at hok'; omega
  obtain ⟨I5, X5⟩ := e4.emitJump_inv I4 (op := 34) (pops := 1) (by decide) (effOf_jif _).1
    (by omega) hlen
  have hs5 : (e4.emitIns 34 1 0 (u16b 65535)).sp = e.sp := by rw [emitIns_sp]; omega
  rw [show e4.sp - 1 = e.sp by omega] at I5
  sl_step Hc
  sl_step Hc
  sl_regs z hz'
  have Rz : SR10 x z := Rw4.cl (L := 18 :: callerSaved)
    (by rw [← hz']; eclobu (fun _ _ => rfl : Clobbers w4 w4 (18 :: callerSaved))) (by decide)
  have rr : ∀ j, j = 9 ∨ j = 19 ∨ j = 20 → z j = y2 j := by
    intro j hj
    rcases hj with rfl | rfl | rfl <;>
    · rw [← hz']; sl_simp; rw [hc4 _ (by decide), ← hy4]; sl_simp; rw [hc3 _ (by decide), ← hy3]
      sl_simp
  iapply st_3b1c hE hn (v := z) (cj := some (e4.len + 1)) (tg := e2.len)
    (e3 := e4.emitIns 34 1 0 (u16b 65535)) Rz (hF.trans (hg.trans hg2))
    (hX.trans (hLb.2.1.trans (X4.trans X5))) hs5 I5
    (by rw [← hs2]; exact (X4.trans X5).2.1 _ _ hLb.2.2) hC ((rr 9 (by decide)).trans y9)
    (by rw [← hz']; sl_simp; exact h10') ((rr 19 (by decide)).trans y19)
    ((rr 20 (by decide)).trans y20)
    $$ HS HC HΦ Hb [H39 Hlo Sv HW HG HV HN HTl HX K] [HTk Hfs HE Hcs Hlc] HLp
  · unfold fB fT; iframe
  · iapply pSt_eq.2; simp only [psRest, emitIns_nc, emitIns_nl, emitIns_ni]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `400040d4`: an expression (or nothing) as the init clause. -/
theorem st_40d4 {v g : Nat → BitVec 64} {e2 : Em} {ls : List Loc}
    (R : SR10 x v) (hF : FKeep f g) (hX : e.Ext e2) (hs2 : e2.sp = e.sp)
    (hI : e2.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L) (h9 : v 9 = (0x4000f000#64 : Addr)) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      fB x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e2 ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0xbb4#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have R0 := R
  obtain ⟨hR, h2, h8⟩ := R0
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HS #HC #HΦ #Hb HB HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  icases HB with ⟨H39, Hlo, Sv, HW, HG, HV, HN, HTl, HX, K⟩
  ihave ⟨HTk, HPr⟩ := pSt_eq.1 $$ HP
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have Ru : SR10 x u := R.cl (L := 1 :: 19 :: callerSaved)
    (by rw [← hu]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: 19 :: callerSaved))) (by decide)
  have u19 : u 19 = x 10 + 32#64 := by rw [← hu]; sl_simp; rw [h8]
  ihave ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩ := cTk_eq.1 $$ HTk
  iapply st_ti hE hn (y := u) Ru.2.1 (Ru.1 0 (by decide) ▸ hx0)
    (by rw [← hu]; sl_simp; rw [h8])
    956 (cMsg ";") semi_img (by unfold postTextLen; omega) (by decide)
    (by rw [← hu]; sl_simp; rw [h9]; rfl) $$ HC Hb Hlo T1
  iintro %w %hc Hlo T1
  rw [show u 1 &&& 18446744073709551614#64 = &statement_inner+0xbc4#64 by rw [← hu]; sl_simp]
  have Rw := Ru.cs hc
  have w9 : w 9 = (0x4000f000#64 : Addr) := by rw [hc 9 (by decide), ← hu]; sl_simp; exact h9
  have w19 : w 19 = x 10 + 32#64 := by rw [hc 19 (by decide)]; exact u19
  ihave HTk : cTk (x 10) src bs $$ [HL T1 T2]
  · iapply cTk_eq.2; iexists o, ln, t1, t2; iframe
  have w0 : w 0 = 0#64 := by rw [Rw.1 0 (by decide)]; exact hx0
  sl_step Hc
  by_cases hz : w 10 = 0#64
  rotate_left
  · rw [if_pos hz]
    iapply st_3ae8 hE hn (v := w) Rw hF hX hs2 hI hC w9 w19
      $$ HS HC HΦ Hb [H39 Hlo Sv HW HG HV HN HTl HX K] [HTk HPr] HLp
    · unfold fB fT; iframe
    · iapply pSt_eq.2; iframe
  rw [if_neg (fun h => h hz)]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : SR10 x y := Rw.cl (L := 1 :: callerSaved)
    (by rw [← hy]; eclobu (fun _ _ => rfl : Clobbers w w (1 :: callerSaved))) (by decide)
  iapply st_pp hE hn (y := y) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0) (Ry.1 3 (by decide) ▸ hgp)
    (by rw [← hy]; sl_simp; exact Rw.2.2) (e1 := e2) hI
    (by rw [← hy]; sl_simp)
    $$ HC HΦ Hb Hlo HW HG HV [HTk HPr] HN
  · iapply pSt_eq.2; iframe
  iintro %w2 %g2 %e3 %⟨hc2, hg2, hok⟩ Hlo HW HG HV HP HN
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0xbd4#64 by rw [← hy]; sl_simp]
  have Rw2 := Ry.cs hc2
  ihave ⟨HTk, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  sl_step Hc
  sl_step Hc
  sl_regs y2 hy2
  have Ry2 : SR10 x y2 := Rw2.cl (L := 1 :: callerSaved)
    (by rw [← hy2]; eclobu (fun _ _ => rfl : Clobbers w2 w2 (1 :: callerSaved))) (by decide)
  iapply st_pop hE hn (y := y2) Ry2.2.1 (Ry2.1 0 (by decide) ▸ hx0) (Ry2.1 3 (by decide) ▸ hgp)
    (by rw [← hy2]; sl_simp; exact Rw2.2.2) hok.2.1 (by rw [hok.2.2.1]; omega)
    $$ HC HΦ Hlo HW HV Hfs HE
  iintro %w3 %hc3 Hlo HW HV Hfs HE
  rw [show y2 1 &&& 18446744073709551614#64 = &statement_inner+0xbdc#64 by rw [← hy2]; sl_simp]
  have Rw3 := Ry2.cs hc3
  ihave ⟨%hok', HE⟩ := emAt_ok $$ HE
  obtain ⟨X3, I3, hs3, -, P3⟩ := hok
  obtain ⟨I4, X4, hs4⟩ := Em.emitPop_inv' I3 (P3.of_sp (by omega)) (by omega) hok'.1
  have rr : ∀ j, j = 9 ∨ j = 19 → w3 j = w j := by
    intro j hj
    rcases hj with rfl | rfl <;>
    · rw [hc3 _ (by decide), ← hy2]; sl_simp; rw [hc2 _ (by decide), ← hy]; sl_simp
  sl_step Hc
  iapply st_3ae8 hE hn (v := w3) Rw3 (hF.trans hg2) (e2 := e3.emitPop)
    (hX.trans (X3.trans X4)) (by rw [hs4, hs3]; omega) I4 hC ((rr 9 (by decide)).trans w9)
    ((rr 19 (by decide)).trans w19)
    $$ HS HC HΦ Hb [H39 Hlo Sv HW HG HV HN HTl HX K] [HTk Hfs HE Hcs Hlc] HLp
  · unfold fB fT; iframe
  · iapply pSt_eq.2; simp only [psRest, emitPop_nc, emitPop_nl, emitPop_ni]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40004124`: `let`/`const` declarations as the init clause. -/
theorem st_4124 {v g : Nat → BitVec 64} {e2 : Em} {ls : List Loc}
    (R : SR10 x v) (hF : FKeep f g) (hX : e.Ext e2) (hs2 : e2.sp = e.sp)
    (hI : e2.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L) (h9 : v 9 = (0x4000f000#64 : Addr)) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      fB x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e2 ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0xc04#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have R0 := R
  obtain ⟨hR, h2, h8⟩ := R0
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HS #HC #HΦ #Hb HB HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  icases HB with ⟨H39, Hlo, Sv, HW, HG, HV, HN, HTl, HX, K⟩
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : SR10 x y := R.cl (L := 1 :: callerSaved)
    (by rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: callerSaved))) (by decide)
  iapply st_vd hE hn (y := y) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0) (Ry.1 3 (by decide) ▸ hgp)
    (by rw [← hy]; sl_simp; exact h8) (e1 := e2) hI $$ HC HΦ Hb Hlo HW HG HV HP HN HTl
  iintro %w %g1 %e3 %ls' %⟨hc, hg, X3, I3, hs3⟩ Hlo HW HG HV HP HN HTl
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0xc10#64 by rw [← hy]; sl_simp]
  have Rw := Ry.cs hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have Rz : SR10 x z := Rw.cl (L := 19 :: callerSaved)
    (by rw [← hz]; eclobu (fun _ _ => rfl : Clobbers w w (19 :: callerSaved))) (by decide)
  iapply st_3ae8 hE hn (v := z) Rz (hF.trans hg) (hX.trans X3) (by rw [hs3, hs2]) I3 hC
    (by rw [← hz]; sl_simp; rw [hc 9 (by decide), ← hy]; sl_simp; exact h9)
    (by rw [← hz]; sl_simp; rw [Rw.2.2])
    $$ HS HC HΦ Hb [H39 Hlo Sv HW HG HV HN HTl HX K] HP HLp
  unfold fB fT; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `400040b4`: `let`, `const`, or an expression as the init clause. -/
theorem st_40b4 {v g : Nat → BitVec 64} {ls : List Loc}
    (R : SR10 x v) (hF : FKeep f g) (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L)
    (h9 : v 9 = (0x4000f000#64 : Addr)) (h19 : v 19 = (0x4000f000#64 : Addr)) (h20 : v 20 = (0x4000f000#64 : Addr)) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      fB x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0xb94#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have R0 := R
  obtain ⟨hR, h2, h8⟩ := R0
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HS #HC #HΦ #Hb HB HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  icases HB with ⟨H39, Hlo, Sv, HW, HG, HV, HN, HTl, HX, K⟩
  ihave ⟨HTk, HPr⟩ := pSt_eq.1 $$ HP
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : SR10 x y := R.cl (L := 1 :: callerSaved)
    (by rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: callerSaved))) (by decide)
  iapply st_acc hE hn (y := y) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0) (Ry.1 3 (by decide) ▸ hgp)
    (by rw [← hy]; sl_simp; exact h8) 964 (cMsg "let") let_img (by unfold postTextLen; omega) (by decide)
    (by rw [← hy]; sl_simp; rw [h19]; rfl) $$ HC HΦ Hb Hlo HW HV HTk
  iintro %w %g1 %⟨hc, hg⟩ Hlo HW HV HTk
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0xba0#64 by rw [← hy]; sl_simp]
  have Rw := Ry.cs hc
  have cw : Clobbers v w (1 :: callerSaved) := (show Clobbers v y (1 :: callerSaved) by
    rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: callerSaved))).trans (hc.mono (by decide))
  have w0 : w 0 = 0#64 := by rw [Rw.1 0 (by decide)]; exact hx0
  sl_step Hc
  by_cases hz : w 10 = 0#64
  · rw [if_neg (fun h => h hz)]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y2 hy2
    have Ry2 : SR10 x y2 := Rw.cl (L := 1 :: callerSaved)
      (by rw [← hy2]; eclobu (fun _ _ => rfl : Clobbers w w (1 :: callerSaved))) (by decide)
    iapply st_acc hE hn (y := y2) Ry2.2.1 (Ry2.1 0 (by decide) ▸ hx0) (Ry2.1 3 (by decide) ▸ hgp)
      (by rw [← hy2]; sl_simp; exact Rw.2.2) 972 (cMsg "const") const_img (by unfold postTextLen; omega) (by decide)
      (by rw [← hy2]; sl_simp; rw [cw 20 (by decide), h20]; rfl) $$ HC HΦ Hb Hlo HW HV HTk
    iintro %w2 %g2 %⟨hc2, hg2⟩ Hlo HW HV HTk
    rw [show y2 1 &&& 18446744073709551614#64 = &statement_inner+0xbb0#64 by rw [← hy2]; sl_simp]
    have Rw2 := Ry2.cs hc2
    have w9 : w2 9 = (0x4000f000#64 : Addr) := by
      rw [hc2 9 (by decide), ← hy2]; sl_simp; rw [cw 9 (by decide)]; exact h9
    have w20 : w2 0 = 0#64 := by rw [Rw2.1 0 (by decide)]; exact hx0
    sl_step Hc
    by_cases hz2 : w2 10 = 0#64
    · rw [if_neg (fun h => h hz2)]
      iapply st_40d4 hE hn (v := w2) Rw2 (hF.trans (hg.trans hg2)) (Em.Ext.refl e) rfl hI hC w9
        $$ HS HC HΦ Hb [H39 Hlo Sv HW HG HV HN HTl HX K] [HTk HPr] HLp
      · unfold fB fT; iframe
      · iapply pSt_eq.2; iframe
    · rw [if_pos hz2]
      iapply st_4124 hE hn (v := w2) Rw2 (hF.trans (hg.trans hg2)) (Em.Ext.refl e) rfl hI hC w9
        $$ HS HC HΦ Hb [H39 Hlo Sv HW HG HV HN HTl HX K] [HTk HPr] HLp
      · unfold fB fT; iframe
      · iapply pSt_eq.2; iframe
  · rw [if_pos hz]
    iapply st_4124 hE hn (v := w) Rw (hF.trans hg) (Em.Ext.refl e) rfl hI hC
      (by rw [cw 9 (by decide)]; exact h9)
      $$ HS HC HΦ Hb [H39 Hlo Sv HW HG HV HN HTl HX K] [HTk HPr] HLp
    · unfold fB fT; iframe
    · iapply pSt_eq.2; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40003a84`: the `for` statement after `for`: open a scope, save `s5`–`s11`, `(`, and the
init clause. -/
theorem st_3a84 {v g : Nat → BitVec 64} {ls : List Loc} (R : SR3 x v) (hF : FKeep f g)
    (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L)
    (h9 : v 9 = (0x4000f000#64 : Addr)) (h18 : v 18 = (0x4000f000#64 : Addr)) (h19 : v 19 = (0x4000f000#64 : Addr))
    (h20 : v 20 = (0x4000f000#64 : Addr)) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB3 x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0x564#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have R0 := R
  obtain ⟨hR, h2, h8⟩ := R0
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  have R10 : SR10 x v := ⟨hR.mono (by decide), h2, h8⟩
  iintro #HS #HC #HΦ #Hb ⟨Hlo, H46, S20, S19, S18, S9, S8, S1, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨H39, ⟨%a27, Q27⟩, ⟨%a26, Q26⟩, ⟨%a25, Q25⟩, ⟨%a24, Q24⟩, ⟨%a23, Q23⟩, ⟨%a22, Q22⟩,
    ⟨%a21, Q21⟩⟩ := f39_split (x := x) (by omega) $$ H46
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%hlk, HA, HF', Hnn, Hns, ⟨%sd, Hsd⟩, #Hnm⟩ := lcAt_eq.1 $$ Hlc
  sl_step Hc
  all_goals try (rw [h8]; done)
  sl_step Hc
  sl_step Hc with Q21
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc with Q22
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with Q23
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with Q24
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with Q25
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with Q26
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with Q27
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  rw [hR 21 (by decide), hR 22 (by decide), hR 23 (by decide), hR 24 (by decide),
    hR 25 (by decide), hR 26 (by decide), hR 27 (by decide)]
  ihave Hlc := lcAt_eq.2 $$ [HA HF' Hnn Hns Hsd]
  · isplitr; · ipureintro; exact hlk
    iframe HA HF' Hnn Hns
    isplitl [Hsd]; · iexists _; iexact Hsd
    iexact Hnm
  sl_regs y hy
  have cy : Clobbers v y (1 :: callerSaved) := by
    rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: callerSaved))
  have Ry : SR10 x y := R10.cl cy (by decide)
  iapply st_exp hE hn (y := y) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0) (Ry.1 3 (by decide) ▸ hgp)
    (by rw [← hy]; sl_simp; exact h8) 492 (cMsg "(") lparen_img (by unfold postTextLen; omega) (by decide)
    (by decide) (by rw [← hy]; sl_simp <;> first | rfl | decide) $$ HC HΦ Hb Hlo HW HV HT
  iintro %w %g1 %⟨hc, hg⟩ Hlo HW HV HT
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0x5a8#64 by rw [← hy]; sl_simp]
  have Rw := Ry.cs hc
  have cw : Clobbers v w (1 :: callerSaved) := cy.trans (hc.mono (by decide))
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y2 hy2
  have Ry2 : SR10 x y2 := Rw.cl (L := 1 :: callerSaved)
    (by rw [← hy2]; eclobu (fun _ _ => rfl : Clobbers w w (1 :: callerSaved))) (by decide)
  iapply st_acc hE hn (y := y2) Ry2.2.1 (Ry2.1 0 (by decide) ▸ hx0) (Ry2.1 3 (by decide) ▸ hgp)
    (by rw [← hy2]; sl_simp; exact Rw.2.2) 268 (cMsg "var") var_img (by unfold postTextLen; omega) (by decide)
    (by rw [← hy2]; sl_simp; rw [cw 18 (by decide), h18]; rfl) $$ HC HΦ Hb Hlo HW HV HT
  iintro %w2 %g2 %⟨hc2, hg2⟩ Hlo HW HV HT
  rw [show y2 1 &&& 18446744073709551614#64 = &statement_inner+0x5b4#64 by rw [← hy2]; sl_simp]
  have Rw2 := Ry2.cs hc2
  have rr : ∀ j, j = 9 ∨ j = 19 ∨ j = 20 → w2 j = v j := by
    intro j hj
    rcases hj with rfl | rfl | rfl <;>
    · rw [hc2 _ (by decide), ← hy2]; sl_simp; rw [cw _ (by decide)]
  have w0 : w2 0 = 0#64 := by rw [Rw2.1 0 (by decide)]; exact hx0
  sl_step Hc
  by_cases hz : w2 10 = 0#64
  · rw [if_pos hz]
    iapply st_40b4 hE hn (v := w2) Rw2 (hF.trans (hg.trans hg2)) hI hC
      ((rr 9 (by decide)).trans h9) ((rr 19 (by decide)).trans h19) ((rr 20 (by decide)).trans h20)
      $$ HS HC HΦ Hb [H39 Hlo S20 S19 S18 S9 S8 S1 Q21 Q22 Q23 Q24 Q25 Q26 Q27 HW HG HV HN HTl HX K]
      [HT Hfs HE Hcs Hlc] HLp
    · unfold fB fT fSv; iframe
    · iapply pSt_eq.2; simp only [psRest]; iframe
  rw [if_neg hz]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have Ry3 : SR10 x y3 := Rw2.cl (L := 1 :: callerSaved)
    (by rw [← hy3]; eclobu (fun _ _ => rfl : Clobbers w2 w2 (1 :: callerSaved))) (by decide)
  iapply st_vd hE hn (y := y3) Ry3.2.1 (Ry3.1 0 (by decide) ▸ hx0) (Ry3.1 3 (by decide) ▸ hgp)
    (by rw [← hy3]; sl_simp; exact Rw2.2.2) (e1 := e) hI
    $$ HC HΦ Hb Hlo HW HG HV [HT Hfs HE Hcs Hlc] HN HTl
  · iapply pSt_eq.2; simp only [psRest]; iframe
  iintro %w3 %g3 %e3 %ls' %⟨hc3, hg3, X3, I3, hs3⟩ Hlo HW HG HV HP HN HTl
  rw [show y3 1 &&& 18446744073709551614#64 = &statement_inner+0x5c4#64 by rw [← hy3]; sl_simp]
  have Rw3 := Ry3.cs hc3
  sl_step Hc
  sl_regs z hz'
  have Rz : SR10 x z := Rw3.cl (L := 19 :: callerSaved)
    (by rw [← hz']; eclobu (fun _ _ => rfl : Clobbers w3 w3 (19 :: callerSaved))) (by decide)
  iapply st_3ae8 hE hn (v := z) Rz (hF.trans (hg.trans (hg2.trans hg3))) X3 hs3 I3 hC
    (by rw [← hz']; sl_simp; rw [hc3 9 (by decide), ← hy3]; sl_simp; exact (rr 9 (by decide)).trans h9)
    (by rw [← hz']; sl_simp; rw [Rw3.2.2])
    $$ HS HC HΦ Hb [H39 Hlo S20 S19 S18 S9 S8 S1 Q21 Q22 Q23 Q24 Q25 Q26 Q27 HW HG HV HN HTl HX K]
    HP HLp
  unfold fB fT fSv; iframe

end fr

end JuicySteak.Sep
