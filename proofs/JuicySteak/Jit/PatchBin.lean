import JuicySteak.Jit.LdxBin
import JuicySteak.Jit.Final

/-! Binary spec of `patch_to`: rewrite the offset of an emitted branch or jump in place. -/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem poff_bv (a t : Nat) (ha : a < 2 ^ 28) (ht : t < 2 ^ 28) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64
      (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 t) - BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a))) <<< 2#5) =
      BitVec.ofInt 64 (poff a t) := by
  rw [poff, show ((t : Int) - a) * 4 = ((4 * t : Nat) : Int) - ((4 * a : Nat) : Int) by push_cast; omega,
    ofInt_sub64, BitVec.ofInt_natCast, BitVec.ofInt_natCast, ← shl2, ← shl2]
  have : BitVec.ofNat 64 t < 0x10000000#64 := by apply BitVec.lt_def.2; simp; omega
  have : BitVec.ofNat 64 a < 0x10000000#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 t = T at *
  generalize BitVec.ofNat 64 a = A at *
  bv_decide

theorem op_iff (w : W) : BitVec.signExtend 64 w &&& 127#64 = 99#64 ↔ w &&& 0x7f = 0x63 := by
  constructor <;> intro h <;> bv_decide

theorem b_rng (p : Int) (hp : -2 ^ 31 ≤ p ∧ p < 2 ^ 31) :
    BitVec.signExtend 64 (4096#32 + BitVec.extractLsb' 0 32 (BitVec.ofInt 64 p)) < 8192#64 ↔
      (-4096 ≤ p ∧ p < 4096) := by
  have ht : (BitVec.ofInt 64 p).toInt = p := by rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  have h32 := (li_32_iff (BitVec.ofInt 64 p)).2 (by rw [ht]; omega)
  generalize BitVec.ofInt 64 p = V at *
  subst ht
  have e : BitVec.signExtend 64 (4096#32 + BitVec.extractLsb' 0 32 V) < 8192#64 ↔ V + 4096#64 < 8192#64 := by
    constructor <;> intro h <;> bv_decide
  rw [e, BitVec.toInt_eq_toNat_cond]; constructor
  · intro h; have := BitVec.lt_def.1 h; split <;> bv_omega
  · intro h; apply BitVec.lt_def.2; split at h <;> bv_omega

theorem j_rng (p : Int) (hp : -2 ^ 31 ≤ p ∧ p < 2 ^ 31) :
    BitVec.signExtend 64 (1048576#32 + BitVec.extractLsb' 0 32 (BitVec.ofInt 64 p)) < 2097152#64 ↔
      (-(2 ^ 20) ≤ p ∧ p < 2 ^ 20) := by
  have ht : (BitVec.ofInt 64 p).toInt = p := by rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  have h32 := (li_32_iff (BitVec.ofInt 64 p)).2 (by rw [ht]; omega)
  generalize BitVec.ofInt 64 p = V at *
  subst ht
  have e : BitVec.signExtend 64 (1048576#32 + BitVec.extractLsb' 0 32 V) < 2097152#64 ↔
      V + 1048576#64 < 2097152#64 := by
    constructor <;> intro h <;> bv_decide
  rw [e, BitVec.toInt_eq_toNat_cond]; constructor
  · intro h; have := BitVec.lt_def.1 h; split <;> bv_omega
  · intro h; apply BitVec.lt_def.2; split at h <;> bv_omega

theorem b_word (I : W) (p : Int) (hp : -2 ^ 31 ≤ p ∧ p < 2 ^ 31) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 I &&& 33550463#64 |||
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64
          ((BitVec.extractLsb' 0 32 (BitVec.ofInt 64 p)).sshiftRight 12)) <<< 31#5) |||
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64
          ((BitVec.extractLsb' 0 32 (BitVec.ofInt 64 p)).sshiftRight 5)) <<< 25#5) &&& 2113929216#64 |||
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofInt 64 p) <<< 7#5) &&& 3840#64 |||
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64
          ((BitVec.extractLsb' 0 32 (BitVec.ofInt 64 p)).sshiftRight 11)) <<< 7#5) &&& 255#64))) =
      retB I p := by
  simp only [retB, encB]
  rw [ofInt_sext 13 p (by omega) (by omega)]
  generalize BitVec.ofInt 64 p = V
  unfold W at *; bv_decide

theorem j_word (I : W) (p : Int) (hp : -2 ^ 31 ≤ p ∧ p < 2 ^ 31) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 I <<< 52#6 >>> 52#6 ||| BitVec.ofInt 64 p &&& 1044480#64 |||
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64
          ((BitVec.extractLsb' 0 32 (BitVec.ofInt 64 p)).sshiftRight 20)) <<< 31#5) |||
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofInt 64 p) <<< 20#5) &&& 2145386496#64 |||
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64
          ((BitVec.extractLsb' 0 32 (BitVec.ofInt 64 p)).sshiftRight 11)) <<< 20#5) &&& 1048576#64))) =
      retJ I p := by
  simp only [retJ, encJ]
  rw [ofInt_sext 21 p (by omega) (by omega)]
  generalize BitVec.ofInt 64 p = V
  unfold W at *; bv_decide

variable [G : JuicyGS]

/-- `j->failed` of the `struct J` at `j`. -/
def jFailed (j : Addr) (fb : Bool) : IP :=
  ptsN (j + 344#64) (.own 1) rwPerm 1 (if fb then (1 : BitVec (8 * 1)) else 0)

theorem code_upd (ws : List W) (rest : List Byte) (b : Addr) (i : Nat) (hi : i < ws.length) :
    bytesAt b rwPerm (codeBytes ws ++ rest) ⊢
      ptsN (b + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 ws[i] ∗
      (∀ w : W, ptsN (b + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 w -∗
        bytesAt b rwPerm (codeBytes (ws.set i w) ++ rest)) := by
  have e : ∀ w, codeBytes (ws.set i w) ++ rest =
      codeBytes (ws.take i) ++ (bytesOf 4 w ++ (codeBytes (ws.drop (i + 1)) ++ rest)) := by
    intro w; rw [List.set_eq_take_append_cons_drop, if_pos hi]; simp [codeBytes, List.append_assoc]
  have e0 : codeBytes ws ++ rest =
      codeBytes (ws.take i) ++ (bytesOf 4 ws[i] ++ (codeBytes (ws.drop (i + 1)) ++ rest)) := by
    have := e ws[i]; rw [List.set_getElem_self] at this; exact this
  have hl : (codeBytes (ws.take i)).length = 4 * i := by rw [codeBytes_length]; simp; omega
  rw [e0]
  iintro H
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ b).1 $$ H
  ihave ⟨H2, H3⟩ := (bytesQ_append _ _ _).1 $$ H2
  rw [hl, ← ptsN_eq_bytes]
  iframe H2
  iintro %w Hw
  rw [e w]
  iapply (bytesQ_append _ _ b).2
  iframe H1
  iapply (bytesQ_append _ _ _).2
  rw [hl, ← ptsN_eq_bytes]
  iframe Hw
  simp only [bytesOf_length]; iexact H3

/-- Open the code buffer at the word `i`, for an in-place update. -/
theorem jBuf_open (j : Addr) (ws : List W) (i : Nat) (hi : i < ws.length) :
    jBuf j ws ⊢ ∃ b : Addr, ⌜b.toNat % 16 = 0 ∧ b.toNat + 4 * ws.length < 2 ^ 64 ∧ ws.length < 2 ^ 28⌝ ∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b ∗ ptsN (b + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 ws[i] ∗
      (∀ w : W, ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ ptsN (b + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 w -∗
        jBuf j (ws.set i w)) := by
  unfold jBuf
  iintro ⟨%b, %cap, %rest, %hinv, Hbp, Hlen, Hcap, Hold⟩
  unfold oldBlk
  icases Hold with (%hz | Hm)
  · exfalso; obtain ⟨-, h⟩ := hz; have := congrArg List.length h
    simp only [List.length_append, codeBytes_length, List.length_nil] at this; omega
  unfold mblock
  icases Hm with ⟨%hm, Hm1, Hm2, Hb⟩
  ihave ⟨Hw, Hk⟩ := code_upd ws rest b i hi $$ Hb
  iexists b
  isplitr
  · ipureintro; refine ⟨hm.1, ?_, hinv.2.2.1⟩; have := hm.2.2.1
    simp only [List.length_append, codeBytes_length] at this; omega
  iframe Hbp; iframe Hw
  iintro %w Hbp Hw
  have hlen : (codeBytes (ws.set i w) ++ rest).length = (codeBytes ws ++ rest).length := by
    simp [codeBytes_length]
  iexists b; iexists cap; iexists rest
  rw [List.length_set, hlen]
  isplitr; · ipureintro; exact hinv
  iframe Hbp; iframe Hlen; iframe Hcap; iright
  isplitr; · ipureintro; exact ⟨hm.1, hm.2.1, hm.2.2.1, rfl⟩
  iframe Hm1; iframe Hm2
  iapply Hk $$ Hw

set_option maxHeartbeats 8000000 in
theorem patch_bin {x f : Nat → BitVec 64} {Φ : Byte → IP} {ws : List W} {fb : Bool} {at_ t : Nat}
    (hx0 : x 0 = 0) (hat : at_ < ws.length) (ht : t < 2 ^ 28) (hj : (x 10).toNat % 8 = 0)
    (h11 : x 11 = BitVec.ofNat 64 at_) (h12 : x 12 = BitVec.ofNat 64 t) :
    ⊢ textCode -∗ jBuf (x 10) ws -∗ jFailed (x 10) fb -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗
        jBuf (x 10) (ws.set at_ (patchW (ws.getD at_ 0) (poff at_ t))) -∗
        jFailed (x 10) (fb || !patchOk (ws.getD at_ 0) (poff at_ t)) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x4000541c#64, x, f⟩) {{ Φ }} := by
  iintro #Hc HJ HF K
  have hg : ws.getD at_ 0 = ws[at_] := by simp [List.getD, hat]
  rw [hg]
  ihave ⟨%b, %hb, Hbp, Hw, Hk⟩ := jBuf_open (x 10) ws at_ hat $$ HJ
  unfold jFailed
  sl_step Hc with Hbp
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hw
  all_goals try (rw [h11, shl2])
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  have hoff := poff_bv at_ t (by omega) ht
  have hpb : -2 ^ 31 ≤ poff at_ t ∧ poff at_ t < 2 ^ 31 := by simp only [poff]; omega
  rw [h11, h12, hoff] at *
  sl_cases hop
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_cases hr
    · have hr' := (b_rng _ hpb).1 hr
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_regs y hy
      sl_step Hc with Hw
      all_goals try (subst hy; simp [updX]; done)
      all_goals try bv_omega
      sl_step Hc
      have hw : (y 15).setWidth 32 = patchW ws[at_] (poff at_ t) := by
        subst hy; sl_simp; rw [patchW, if_pos ((op_iff _).1 hop)]; exact b_word _ _ hpb
      have hok : patchOk ws[at_] (poff at_ t) = true := by
        rw [patchOk, if_pos ((op_iff _).1 hop)]; simpa using hr'
      have hcl : Clobbers x y callerSaved := by
        intro k hk; subst hy; simp [updX, show k ≠ 10 from fun h => hk (by subst h; decide), show k ≠ 11 from fun h => hk (by subst h; decide),
          show k ≠ 12 from fun h => hk (by subst h; decide), show k ≠ 13 from fun h => hk (by subst h; decide),
          show k ≠ 14 from fun h => hk (by subst h; decide), show k ≠ 15 from fun h => hk (by subst h; decide),
          show k ≠ 16 from fun h => hk (by subst h; decide)]
      have y1 : y 1 = x 1 := hcl 1 (by decide)
      rw [y1]
      iapply K $$ %y %hcl [Hbp Hw Hk] [HF]
      · have hw' : BitVec.extractLsb' 0 32 (y 15) = patchW ws[at_] (poff at_ t) := by
          rw [← hw]; generalize y 15 = Y; bv_decide
        rw [← hw']; iapply Hk $$ Hbp Hw
      · rw [hok]; simp; iexact HF
    · have hr' : ¬_ := fun h => hr ((b_rng _ hpb).2 h)
      sl_step Hc
      sl_step Hc with HF
      all_goals try bv_omega
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_regs y hy
      sl_step Hc with Hw
      all_goals try (subst hy; simp [updX]; done)
      all_goals try bv_omega
      sl_step Hc
      have hw : (y 15).setWidth 32 = patchW ws[at_] (poff at_ t) := by
        subst hy; sl_simp; rw [patchW, if_pos ((op_iff _).1 hop)]; exact b_word _ _ hpb
      have hok : patchOk ws[at_] (poff at_ t) = false := by
        rw [patchOk, if_pos ((op_iff _).1 hop)]; simpa using hr'
      have hcl : Clobbers x y callerSaved := by
        intro k hk; subst hy; simp [updX, show k ≠ 10 from fun h => hk (by subst h; decide), show k ≠ 11 from fun h => hk (by subst h; decide),
          show k ≠ 12 from fun h => hk (by subst h; decide), show k ≠ 13 from fun h => hk (by subst h; decide),
          show k ≠ 14 from fun h => hk (by subst h; decide), show k ≠ 15 from fun h => hk (by subst h; decide),
          show k ≠ 16 from fun h => hk (by subst h; decide)]
      have y1 : y 1 = x 1 := hcl 1 (by decide)
      rw [y1]
      iapply K $$ %y %hcl [Hbp Hw Hk] [HF]
      · have hw' : BitVec.extractLsb' 0 32 (y 15) = patchW ws[at_] (poff at_ t) := by
          rw [← hw]; generalize y 15 = Y; bv_decide
        rw [← hw']; iapply Hk $$ Hbp Hw
      · rw [hok]; simp; iexact HF
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_cases hr
    · have hr' : ¬_ := fun h => hr ((j_rng _ hpb).2 h)
      sl_step Hc
      sl_step Hc with HF
      all_goals try bv_omega
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_regs y hy
      sl_step Hc with Hw
      all_goals try (subst hy; simp [updX]; done)
      all_goals try bv_omega
      sl_step Hc
      have hw : (y 15).setWidth 32 = patchW ws[at_] (poff at_ t) := by
        subst hy; sl_simp; rw [patchW, if_neg (fun h => hop ((op_iff _).2 h))]; exact j_word _ _ hpb
      have hok : patchOk ws[at_] (poff at_ t) = false := by
        rw [patchOk, if_neg (fun h => hop ((op_iff _).2 h))]; simpa using hr'
      have hcl : Clobbers x y callerSaved := by
        intro k hk; subst hy; simp [updX, show k ≠ 10 from fun h => hk (by subst h; decide), show k ≠ 11 from fun h => hk (by subst h; decide),
          show k ≠ 12 from fun h => hk (by subst h; decide), show k ≠ 13 from fun h => hk (by subst h; decide),
          show k ≠ 14 from fun h => hk (by subst h; decide), show k ≠ 15 from fun h => hk (by subst h; decide),
          show k ≠ 16 from fun h => hk (by subst h; decide)]
      have y1 : y 1 = x 1 := hcl 1 (by decide)
      rw [y1]
      iapply K $$ %y %hcl [Hbp Hw Hk] [HF]
      · have hw' : BitVec.extractLsb' 0 32 (y 15) = patchW ws[at_] (poff at_ t) := by
          rw [← hw]; generalize y 15 = Y; bv_decide
        rw [← hw']; iapply Hk $$ Hbp Hw
      · rw [hok]; simp; iexact HF
    · have hr' := (j_rng _ hpb).1 (Classical.not_not.1 hr)
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_regs y hy
      sl_step Hc with Hw
      all_goals try (subst hy; simp [updX]; done)
      all_goals try bv_omega
      sl_step Hc
      have hw : (y 15).setWidth 32 = patchW ws[at_] (poff at_ t) := by
        subst hy; sl_simp; rw [patchW, if_neg (fun h => hop ((op_iff _).2 h))]; exact j_word _ _ hpb
      have hok : patchOk ws[at_] (poff at_ t) = true := by
        rw [patchOk, if_neg (fun h => hop ((op_iff _).2 h))]; simpa using hr'
      have hcl : Clobbers x y callerSaved := by
        intro k hk; subst hy; simp [updX, show k ≠ 10 from fun h => hk (by subst h; decide), show k ≠ 11 from fun h => hk (by subst h; decide),
          show k ≠ 12 from fun h => hk (by subst h; decide), show k ≠ 13 from fun h => hk (by subst h; decide),
          show k ≠ 14 from fun h => hk (by subst h; decide), show k ≠ 15 from fun h => hk (by subst h; decide),
          show k ≠ 16 from fun h => hk (by subst h; decide)]
      have y1 : y 1 = x 1 := hcl 1 (by decide)
      rw [y1]
      iapply K $$ %y %hcl [Hbp Hw Hk] [HF]
      · have hw' : BitVec.extractLsb' 0 32 (y 15) = patchW ws[at_] (poff at_ t) := by
          rw [← hw]; generalize y 15 = Y; bv_decide
        rw [← hw']; iapply Hk $$ Hbp Hw
      · rw [hok]; simp; iexact HF

end JuicySteak.Jit
