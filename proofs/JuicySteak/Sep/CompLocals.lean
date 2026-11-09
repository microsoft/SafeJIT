/-
The locals table of a `FnState`: `declare_local`, `resolve_local` (inlined), `end_scope`.
-/
import JuicySteak.Sep.CompState

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]

/-- A declared local: its name (a NUL-terminated string at `p`, kept forever), slot and scope
depth. -/
structure Loc where
  p : Addr
  name : List Byte
  slot : Nat
  dep : BitVec 32

/-- The address of `fs->locals[i]` in the `FnState` at `s`. -/
abbrev lcE (s : Addr) (i : Nat) : Addr := s + BitVec.ofNat 64 (24 * i + 80)

/-- A `Local` entry at `a`. -/
def entAt (a : Addr) (l : Loc) : IP :=
  iprop(ptsN a (.own 1) rwPerm 8 l.p ∗ ptsN (a + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 l.name.length) ∗
    ptsN (a + 12#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 l.slot) ∗ ptsN (a + 16#64) (.own 1) rwPerm 4 l.dep ∗
    ∃ w : BitVec 32, ptsN (a + 20#64) (.own 1) rwPerm 4 w)

/-- The entries `ls` from index `i` on. -/
def locArr (s : Addr) : Nat → List Loc → IP
  | _, [] => emp
  | i, l :: ls => iprop(entAt (lcE s i) l ∗ locArr s (i + 1) ls)

/-- The well-formedness of the locals: `nslots = nl`. -/
def LocOk (ls : List Loc) (nl : Nat) : Prop :=
  ls.length ≤ 1024 ∧ nl ≤ 65535 ∧ ∀ l ∈ ls, l.slot < nl ∧ l.name.length < 2 ^ 31

/-- The locals table of the `FnState` at `s`: `locals`, `nnames`, `nslots` (`nl`) and
`scope_depth`. -/
def lcAt (s : Addr) (ls : List Loc) (nl : Nat) : IP :=
  iprop(⌜LocOk ls nl⌝ ∗ locArr s 0 ls ∗ slots (lcE s ls.length) (3 * (1024 - ls.length)) ∗
    ptsN (s + 24656#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ls.length) ∗
    ptsN (s + 24660#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nl) ∗
    (∃ sd : BitVec 32, ptsN (s + 24664#64) (.own 1) rwPerm 4 sd) ∗
    □ ([∗list] l ∈ ls, cstrQ l.p .discard rwPerm l.name))

omit HG in
theorem locArr_snoc (s : Addr) (l : Loc) : ∀ (ls : List Loc) (i : Nat),
    locArr s i (ls ++ [l]) ⊣⊢ locArr s i ls ∗ entAt (lcE s (i + ls.length)) l
  | [], i => by
    simp only [List.nil_append, locArr, List.length_nil, Nat.add_zero]
    constructor
    · iintro ⟨H, -⟩; iframe H
    · iintro ⟨-, H⟩; iframe H
  | k :: ls, i => by
    simp only [List.cons_append, locArr, List.length_cons]
    have ih := locArr_snoc s l ls (i + 1)
    rw [show i + 1 + ls.length = i + (ls.length + 1) by omega] at ih
    constructor
    · iintro ⟨H1, H2⟩
      ihave ⟨H2, H3⟩ := ih.1 $$ H2
      iframe
    · iintro ⟨⟨H1, H2⟩, H3⟩
      ihave H := ih.2 $$ [H2 H3]
      · iframe
      iframe

omit G HG in
theorem cs_incw {n : Nat} (h : n + 1 < 2 ^ 31) :
    BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.ofNat 32 n) + 1#64))) = BitVec.ofNat 32 (n + 1) := by
  have e1 : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
    apply BitVec.eq_of_toNat_eq; simp
  have e2 : ∀ m, m < 2 ^ 32 → BitVec.extractLsb' 0 32 (BitVec.ofNat 64 m) = BitVec.ofNat 32 m := by
    intro m hm; apply BitVec.eq_of_toNat_eq; simp; try omega
  rw [cs_sext_ofNat (by omega), e1, e2 _ (by omega), cs_sext_ofNat h, e2 _ (by omega)]

omit G HG in
theorem cs_incw' {n : Nat} (h : n + 1 < 2 ^ 31) :
    BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.ofNat 64 n + 1#64))) = BitVec.ofNat 32 (n + 1) := by
  have := cs_incw h; rwa [cs_sext_ofNat (by omega)] at this

omit G HG in
theorem lcE_succ (s : Addr) (i : Nat) (h : i < 2 ^ 50) : lcE s (i + 1) = lcE s i + BitVec.ofNat 64 (8 * 3) := by
  simp only [lcE, BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

omit G HG in
theorem cs_pack_lo (v w : BitVec 64) :
    BitVec.extractLsb' 0 32 (v <<< 32#6 >>> 32#6 ||| w <<< 32#6) = BitVec.extractLsb' 0 32 v := by bv_decide

omit G HG in
theorem cs_pack_hi (v w : BitVec 64) :
    BitVec.extractLsb' 32 32 (v <<< 32#6 >>> 32#6 ||| w <<< 32#6) = BitVec.extractLsb' 0 32 w := by bv_decide

omit G HG in
theorem cs_lo32 {a : Nat} : BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a) = BitVec.ofNat 32 a := by
  apply BitVec.eq_of_toNat_eq; simp

omit G HG in
theorem lcE_eq (s : Addr) (n : Nat) (h : n ≤ 1024) :
    s + (BitVec.ofNat 64 n <<< 1#6 + BitVec.ofNat 64 n) <<< 3#6 + 80#64 = lcE s n := by
  simp only [lcE, BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `declare_local(c, name)` (`40000a4c`, on `fs` and `name`): a new local in the next slot; a
syntax error if there are too many. -/
theorem declare_local_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {ls : List Loc} {nl : Nat} {name : List Byte}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1488 ≤ (x 2).toNat)
    (hal : s.toNat % 8 = 0) (h10 : x 10 = s) (hn : name.length < 2 ^ 31) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ (x 11) .discard rwPerm name -∗ cpVarsF fa -∗
      slots (x 2 - 1488) 186 -∗ rtWorld -∗ lcAt s ls nl -∗
      (∀ x' d, ⌜Clobbers x x' callerSaved ∧ x' 10 = BitVec.ofNat 64 nl⌝ -∗ slots (x 2 - 1488) 186 -∗
        rtWorld -∗ cpVarsF fa -∗ lcAt s (ls ++ [⟨x 11, name, nl, d⟩]) (nl + 1) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&declare_local#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hn HV Hs HW Hl K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  unfold lcAt
  icases Hl with ⟨%hok, HA, HF, Hnn, Hns, ⟨%sd, Hsd⟩, #Hnm⟩
  obtain ⟨hlen, hnl, hls⟩ := hok
  ihave ⟨Hs, H6⟩ := (slots_split (a := x 2 - 1488) (b := x 2 - 48) 180 6 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w1, S1⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w2, S2⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w3, S3⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w4, S4⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w5, S5⟩, -⟩ := slots_succ.1 $$ H6
  sl_step Hc
  sl_step Hc with S3
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hnn
  sl_step Hc with S5
  sl_step Hc with S4
  sl_step Hc with S2
  sl_step Hc with S1
  sl_step Hc with S0
  sl_step Hc
  sl_step Hc
  by_cases hf1 : ls.length = 1024
  · rw [if_pos (by rw [hf1]; rfl)]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y hy
    iapply syntax_error_lit (x := y) (pm := pm) (fa := fa) (fn := fn) 92 (cMsg "too many locals")
      (by rw [← hy]; sl_simp; try exact hx0) (by rw [← hy]; sl_simp; exact hgp)
      (by rw [← hy]; sl_simp; bv_omega) (by rw [← hy]; sl_simp; bv_omega) (by rw [← hy]; sl_simp)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) $$ HC HV [Hs] HW HΦ
    rw [← hy]; sl_simp; rw [show x 2 + 18446744073709551568#64 - 1440 = x 2 - 1488 by bv_omega]; iexact Hs
  rw [if_neg (by rw [cs_sext_ofNat (by omega)]; intro h; have := congrArg BitVec.toNat h; simp at this; omega)]
  sl_step Hc with Hns
  sl_step Hc
  sl_step Hc
  sl_step Hc
  by_cases hf2 : nl = 65535
  · rw [if_pos (by rw [hf2]; rfl)]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y hy
    iapply syntax_error_lit (x := y) (pm := pm) (fa := fa) (fn := fn) 92 (cMsg "too many locals")
      (by rw [← hy]; sl_simp; try exact hx0) (by rw [← hy]; sl_simp; exact hgp)
      (by rw [← hy]; sl_simp; bv_omega) (by rw [← hy]; sl_simp; bv_omega) (by rw [← hy]; sl_simp)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) $$ HC HV [Hs] HW HΦ
    rw [← hy]; sl_simp; rw [show x 2 + 18446744073709551568#64 - 1440 = x 2 - 1488 by bv_omega]; iexact Hs
  rw [if_neg (by rw [cs_sext_ofNat (by omega)]; intro h; have := congrArg BitVec.toNat h; simp at this; omega)]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hnn
  ihave Hnn := ptsN_cong rfl (cs_incw (n := ls.length) (by omega)) $$ Hnn
  ihave ⟨HE, HF⟩ := (slots_split (a := lcE s ls.length) (b := lcE s (ls.length + 1)) 3 (3 * (1024 - (ls.length + 1)))
    (lcE_succ s _ (by omega))).1 $$ [HF]
  · iapply slots_mvk (k' := 3 + 3 * (1024 - (ls.length + 1))) rfl (by omega) $$ HF
  ihave ⟨⟨%e0, E0⟩, HE⟩ := slots_succ.1 $$ HE
  ihave ⟨⟨%e1, E1⟩, HE⟩ := slots_succ.1 $$ HE
  ihave ⟨⟨%e2, E2⟩, -⟩ := slots_succ.1 $$ HE
  sl_step Hc with E0
  all_goals try (rw [h10, cs_sext_ofNat (by omega)]; exact lcE_eq s _ hlen)
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  iapply strlen_spec u f .discard rwPerm rfl name (by rw [← hu]; sl_simp; try exact hx0) $$ Hc [Hn]
  · rw [show u 10 = x 11 by rw [← hu]; sl_simp]; iexact Hn
  iintro - %x1 %⟨hc1, hl1⟩
  rw [show u 1 &&& ~~~1#64 = &declare_local+0x68#64 by rw [← hu]; sl_simp]
  have g9 : x1 9 = s + 24576#64 := by rw [hc1 9 (by decide), ← hu]; sl_simp; rw [h10]
  have g2 : x1 2 = x 2 - 48 := by rw [hc1 2 (by decide), ← hu]; sl_simp; bv_omega
  have g19 : x1 19 = BitVec.ofNat 64 nl := by rw [hc1 19 (by decide), ← hu]; sl_simp; rw [cs_sext_ofNat (by omega)]
  have g20 : x1 20 = lcE s ls.length - 80#64 := by
    rw [hc1 20 (by decide), ← hu]; sl_simp; rw [cs_sext_ofNat (by omega), h10]; simp only [lcE]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_shiftLeft]; omega
  ihave ⟨E2, E3⟩ := cs_split8 _ _ $$ E2
  sl_step Hc with Hsd
  all_goals try (rw [g9]; bv_omega)
  sl_step Hc
  all_goals try (first | (rw [g9]; bv_omega) | (rw [g20]; bv_omega) | (rw [g2]; bv_omega))
  sl_step Hc with S5
  all_goals try (first | (rw [g9]; bv_omega) | (rw [g20]; bv_omega) | (rw [g2]; bv_omega))
  sl_step Hc with E2
  all_goals try (first | (rw [g9]; bv_omega) | (rw [g20]; bv_omega) | (rw [g2]; bv_omega))
  sl_step Hc with S4
  all_goals try (first | (rw [g9]; bv_omega) | (rw [g20]; bv_omega) | (rw [g2]; bv_omega))
  sl_step Hc
  all_goals try (first | (rw [g9]; bv_omega) | (rw [g20]; bv_omega) | (rw [g2]; bv_omega))
  sl_step Hc
  all_goals try (first | (rw [g9]; bv_omega) | (rw [g20]; bv_omega) | (rw [g2]; bv_omega))
  sl_step Hc
  all_goals try (first | (rw [g9]; bv_omega) | (rw [g20]; bv_omega) | (rw [g2]; bv_omega))
  sl_step Hc with Hns
  all_goals try (first | (rw [g9]; bv_omega) | (rw [g20]; bv_omega) | (rw [g2]; bv_omega))
  sl_step Hc
  all_goals try (first | (rw [g9]; bv_omega) | (rw [g20]; bv_omega) | (rw [g2]; bv_omega))
  sl_step Hc with E1
  all_goals try (first | (rw [g9]; bv_omega) | (rw [g20]; bv_omega) | (rw [g2]; bv_omega))
  sl_step Hc with S3
  all_goals try (first | (rw [g9]; bv_omega) | (rw [g20]; bv_omega) | (rw [g2]; bv_omega))
  sl_step Hc with S2
  all_goals try (first | (rw [g9]; bv_omega) | (rw [g20]; bv_omega) | (rw [g2]; bv_omega))
  sl_step Hc with S0
  all_goals try (first | (rw [g9]; bv_omega) | (rw [g20]; bv_omega) | (rw [g2]; bv_omega))
  sl_step Hc
  all_goals try (first | (rw [g9]; bv_omega) | (rw [g20]; bv_omega) | (rw [g2]; bv_omega))
  sl_step Hc with S1
  all_goals try (first | (rw [g9]; bv_omega) | (rw [g20]; bv_omega) | (rw [g2]; bv_omega))
  sl_step Hc
  all_goals try (first | (rw [g9]; bv_omega) | (rw [g20]; bv_omega) | (rw [g2]; bv_omega))
  sl_step Hc
  all_goals try (first | (rw [g9]; bv_omega) | (rw [g20]; bv_omega) | (rw [g2]; bv_omega))
  sl_regs w hw
  have hcw : Clobbers x w callerSaved := by
    intro k hk
    rw [← hw]
    by_cases a1 : k = 1
    · subst a1; sl_simp
    by_cases a2 : k = 2
    · subst a2; sl_simp; rw [g2]; bv_omega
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
    have : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 ∧ k ≠ 14 ∧ k ≠ 15 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact hk (by decide))
    obtain ⟨b10, b11, b12, b13, b14, b15⟩ := this
    simp only [updX, a1, a2, a8, a9, a18, a19, a20, b10, b11, b12, b13, b14, b15, _root_.false_and, if_false]
    rw [hc1 k (by simp [b10, b14, b15]), ← hu]
    simp only [updX, a1, a2, a8, a9, a18, a19, a20, b10, b11, b12, b13, b14, b15, _root_.false_and, if_false]
  have hw10 : w 10 = BitVec.ofNat 64 nl := by rw [← hw]; sl_simp; exact g19
  ihave ⟨E1, E1'⟩ := cs_split8 _ _ $$ E1
  iapply K $$ %w %(BitVec.extractLsb' 0 32 (BitVec.signExtend 64 sd)) %⟨hcw, hw10⟩ [Hs S0 S1 S2 S3 S4 S5] HW HV
  · ihave Hs := (slots_split (a := x 2 - 1488) (b := x 2 - 48) 180 6 (by bv_omega)).2 $$ [Hs S0 S1 S2 S3 S4 S5]
    · iframe Hs
      iapply slots_succ.2; isplitl [S0]; · iexists _; iexact S0
      iapply slots_succ.2; isplitl [S1]; · iexists _; iexact S1
      iapply slots_succ.2; isplitl [S2]; · iexists _; iexact S2
      iapply slots_succ.2; isplitl [S3]; · iexists _; iexact S3
      iapply slots_succ.2; isplitl [S4]; · iexists _; iexact S4
      iapply slots_succ.2; isplitl [S5]; · iexists _; iexact S5
      iempintro
    iexact Hs
  isplitr
  · ipureintro
    refine ⟨by simp; omega, by omega, fun l hl => ?_⟩
    rcases List.mem_append.1 hl with hl | hl
    · have := hls l hl; omega
    · simp at hl; subst hl; exact ⟨by simp, hn⟩
  isplitl [HA E0 E1 E1' E2 E3]
  · iapply (locArr_snoc s _ ls 0).2
    iframe HA
    rw [Nat.zero_add]
    unfold entAt
    iframe E0
    isplitl [E1]
    · iapply ptsN_cong rfl ?_ $$ E1
      rw [cs_pack_lo, hl1, cs_lo32]
    isplitl [E1']
    · iapply ptsN_cong (by bv_omega) ?_ $$ E1'
      rw [cs_pack_hi, g19, cs_lo32]
    isplitl [E2]
    · iapply ptsN_mv (by bv_omega) $$ E2
    iexists _
    iapply ptsN_mv (by bv_omega) $$ E3
  simp only [List.length_append, List.length_cons, List.length_nil]
  iframe HF Hnn
  isplitl [Hns]
  · iapply ptsN_cong rfl ?_ $$ Hns
    rw [g19]; exact cs_incw' (by omega)
  isplitl [Hsd]
  · iexists sd; iexact Hsd
  imodintro
  iapply BigSepL.bigSepL_snoc.2
  isplit
  · iexact Hnm
  · iexact Hn

end JuicySteak.Sep
