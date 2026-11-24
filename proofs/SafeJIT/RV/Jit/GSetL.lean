import SafeJIT.RV.Jit.GOps

/-! # `gen_set_local`: the `convLocal` loop, the `ssrc` clearing loop and the whole generator. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- Clear the entries equal to `u` in `[k, n)`. -/
def clrS (l : List Int) (u : Int) (k n : Nat) : List Int :=
  l.mapIdx fun i a => if k ≤ i ∧ i < n ∧ a = u then -1 else a

theorem clrS_step (l : List Int) (u : Int) (k n : Nat) (hk : k < n) (hn : n ≤ l.length) :
    clrS (l.set k (if l.getD k (-1) = u then -1 else l.getD k (-1))) u (k + 1) n = clrS l u k n := by
  apply List.ext_getElem (by simp [clrS])
  intro i h1 h2
  simp only [clrS, List.getElem_mapIdx, List.getElem_set]
  have hk' : k < l.length := by omega
  by_cases e : k = i
  · subst e; simp [List.getD_eq_getElem?_getD, hk']
    by_cases c : l[k] = u <;> simp [c] <;> omega
  · simp [e]
    by_cases c : k + 1 ≤ i <;> by_cases c' : k ≤ i <;> simp [c, c'] <;> omega

theorem clrS_done (l : List Int) (u : Int) (n : Nat) : clrS l u n n = l := by
  apply List.ext_getElem (by simp [clrS])
  intro i h1 h2; simp [clrS]; omega

theorem clrS_eq (l : List Int) (u : Int) (n : Nat) :
    clrS l u 0 n = (List.range l.length).map fun k => if k < n ∧ l.getD k (-1) = u then -1 else l.getD k (-1) := by
  apply List.ext_getElem (by simp [clrS])
  intro i h1 h2
  simp [clrS, List.getD_eq_getElem?_getD]
  simp [clrS] at h1
  simp [h1]

theorem sext_i32 (v : Int) (h1 : -2 ^ 31 ≤ v) (h2 : v < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 v) = BitVec.ofInt 64 v := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega)]
  simp [BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]

theorem ofInt64_inj' (v u : Int) (h1 : -2 ^ 31 ≤ v) (h2 : v < 2 ^ 31) (h3 : -2 ^ 31 ≤ u) (h4 : u < 2 ^ 31) :
    BitVec.ofInt 64 v = BitVec.ofInt 64 u ↔ v = u := by
  constructor
  · intro e; have := congrArg BitVec.toInt e
    simp [BitVec.toInt_ofInt] at this
    rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)] at this
    exact this
  · intro e; rw [e]

theorem sext_eq_nat (v : Int) (u : Nat) (h1 : -1 ≤ v) (h2 : v < 2 ^ 28) (hu : u < 2 ^ 28) :
    (BitVec.signExtend 64 (BitVec.ofInt 32 v) = BitVec.ofNat 64 u) ↔ v = u := by
  rw [sext_i32 _ (by omega) (by omega), ← BitVec.ofInt_natCast,
    ofInt64_inj' _ _ (by omega) (by omega) (by omega) (by omega)]

theorem pq4_inj (pq : BitVec 64) (a b : Nat) (ha : a < 2 ^ 62) (hb : b < 2 ^ 62) :
    (pq + BitVec.ofNat 64 (4 * a) = pq + BitVec.ofNat 64 (4 * b)) ↔ a = b := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simp [BitVec.toNat_add] at this; omega
  · intro e; rw [e]

theorem pq4_succ (pq : BitVec 64) (a : Nat) :
    pq + BitVec.ofNat 64 (4 * a) + 4#64 = pq + BitVec.ofNat 64 (4 * (a + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem clrS_bounds (l : List Int) (k : Nat) (u : Nat) (hu : u < 2 ^ 28)
    (hl : ∀ v ∈ l, -1 ≤ v ∧ v < 2 ^ 28) :
    ∀ v ∈ l.set k (if l.getD k (-1) = u then -1 else l.getD k (-1)), -1 ≤ v ∧ v < 2 ^ 28 := by
  intro v hv
  rcases List.mem_or_eq_of_mem_set hv with h | h
  · exact hl _ h
  · subst h
    by_cases c : l.getD k (-1) = u
    · rw [if_pos c]; constructor <;> omega
    · simp only [c, if_false]
      by_cases hk : k < l.length
      · exact hl _ (by simp [List.getD_eq_getElem?_getD, hk])
      · simp [List.getD_eq_getElem?_getD, hk]

theorem tyInv_clrS {st : List Nat} {ss : List Int} {lt : List Nat} (h : tyInv st ss lt) (u : Int) (n k t : Nat)
    (ht : t < 256) : tyInv st (clrS ss u 0 n) (lt.set k t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨by simp [clrS, h1], h2, by simp [h3], by simp [h4], h5, ?_, ?_⟩
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | hx
    · exact h6 x hx
    · omega
  · intro x hx
    simp only [clrS, List.mem_mapIdx] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have := h7 _ (List.getElem_mem hi)
    simp only [List.length_set]
    split <;> omega

theorem slt_n' (n : Nat) (hN : n < 2 ^ 28) : (!BitVec.slt 0 (BitVec.ofNat 64 n)) = true ↔ n = 0 := by
  rcases n with _ | n
  · decide
  · simp only [BitVec.slt, Bool.not_eq_true', decide_eq_false_iff_not]
    simp [BitVec.toInt_eq_toNat_cond]; omega

theorem addiw_m2' {n : Nat} (h : n + 2 < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (n + 2) + 18446744073709551614#64)) =
      BitVec.ofNat 64 n := by
  have e : BitVec.ofNat 64 (n + 2) + 18446744073709551614#64 = BitVec.ofNat 64 n := by
    rw [show ∀ v : BitVec 64, v + 18446744073709551614#64 = v - 2#64 from fun v => by bv_decide,
      BitVec.ofNat_add, BitVec.add_sub_cancel]
  have e2 : BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e, e2, sext_ofNat (by omega)]

theorem setl_a2' (pq : BitVec 64) (n : Nat) (h1 : 0 < n) (hN : n < 2 ^ 28) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (n + 1) + 18446744073709551614#64)) <<< 32#6
      >>> 30#6 + (pq + 4#64) = pq + BitVec.ofNat 64 (4 * n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 + 1 = m + 2 by omega, addiw_m2' (by omega)]
  have e4 : BitVec.ofNat 64 m <<< 32#6 >>> 30#6 = BitVec.ofNat 64 (4 * m) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]; omega
  rw [e4]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega


variable [G : EngineGS] [GDeps]

/-- Read/write element `k` of an `int32` `mblock`. -/
theorem mb32_rw' (p : Addr) (l : List Int) (k : Nat) (hk : k < l.length) :
    mblock p (4 * l.length) (codeBytes (l.map (BitVec.ofInt 32))) ⊢
      ⌜p.toNat % 4 = 0⌝ ∗ ptsN (p + BitVec.ofNat 64 (4 * k)) (.own 1) rwPerm 4 (BitVec.ofInt 32 (l.getD k (-1))) ∗
      ∀ v : Int, ptsN (p + BitVec.ofNat 64 (4 * k)) (.own 1) rwPerm 4 (BitVec.ofInt 32 v) -∗
        mblock p (4 * l.length) (codeBytes ((l.set k v).map (BitVec.ofInt 32))) := by
  unfold mblock
  iintro ⟨%hm, M1, M2, Hq⟩
  ihave ⟨Hw4, Hqk⟩ := code_upd (l.map (BitVec.ofInt 32)) [] p k (by simpa using hk) $$ [Hq]
  · rw [List.append_nil]; iexact Hq
  isplitr; · ipureintro; omega
  have e : (l.map (BitVec.ofInt 32))[k]'(by simpa using hk) = BitVec.ofInt 32 (l.getD k (-1)) := by
    simp [List.getD_eq_getElem?_getD, hk]
  rw [e]; iframe Hw4
  iintro %v Hw4
  isplitr; · ipureintro; simp only [List.length_set, codeBytes_length, List.length_map] at hm ⊢; omega
  try simp only [List.length_set]
  iframe M1 M2
  ihave Hq := Hqk $$ %(BitVec.ofInt 32 v) Hw4
  rw [← List.map_set, List.append_nil]; iexact Hq

/-- The type arrays as `gen_set_local` uses them: read `stype[k]`, clear `ssrc`, write `ltype[l]`. -/
theorem ty_setl (j : Addr) {st : List Nat} {ss : List Int} {lt : List Nat} (k l : Nat) (hk : k < st.length)
    (hl : l < lt.length) :
    jTypes j st ss lt ⊢ ∃ ps pq pl : Addr, ∃ b0 : Byte, ⌜(∀ v ∈ ss, -1 ≤ v ∧ v < 2 ^ 28) ∧ l < 2 ^ 28 ∧ ss.length = st.length⌝ ∗
      ptsN (j + 320#64) (.own 1) rwPerm 8 ps ∗ ptsN (j + 328#64) (.own 1) rwPerm 8 pq ∗
      ptsN (j + 336#64) (.own 1) rwPerm 8 pl ∗
      mblock pq (4 * ss.length) (codeBytes (ss.map (BitVec.ofInt 32))) ∗
      (ps + BitVec.ofNat 64 k) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 (st.getD k 0)⟩ ∗
      (pl + BitVec.ofNat 64 l) ↦ₘ{.own 1} ⟨rwPerm, b0⟩ ∗
      (∀ n : Nat, mblock pq (4 * ss.length) (codeBytes ((clrS ss l 0 n).map (BitVec.ofInt 32))) -∗
        (ps + BitVec.ofNat 64 k) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 (st.getD k 0)⟩ -∗
        (pl + BitVec.ofNat 64 l) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 (st.getD k 0)⟩ -∗
        ptsN (j + 320#64) (.own 1) rwPerm 8 ps -∗ ptsN (j + 328#64) (.own 1) rwPerm 8 pq -∗
        ptsN (j + 336#64) (.own 1) rwPerm 8 pl -∗
        jTypes j st (clrS ss l 0 n) (lt.set l (st.getD k 0))) := by
  unfold jTypes
  iintro ⟨%ps, %pq, %pl, %hinv, Hps, Hpq, Hpl, Ms, Mq, Ml⟩
  have ht : st.getD k 0 < 256 := hinv.2.2.2.2.1 _ (by simp [List.getD_eq_getElem?_getD, hk])
  have hinv' := tyInv_clrS hinv (l : Int) 0 l (st.getD k 0) ht
  unfold mblock
  icases Ms with ⟨%hm, M1, M2, Hb⟩
  icases Ml with ⟨%hml, L1, L2, Hlb⟩
  ihave ⟨Ha, Wa⟩ := bytesQ_read _ k ps (by simp; omega) $$ Hb
  ihave ⟨Hl', Wl⟩ := bytesQ_write _ l pl (by simp; omega) $$ Hlb
  rw [getD_map8]
  iexists ps; iexists pq; iexists pl; iexists _
  isplitr
  · ipureintro
    refine ⟨fun v hv => ?_, by have := hinv.2.2.2.1; omega, hinv.1⟩
    have := hinv.2.2.2.2.2.2 v hv; have := hinv.2.2.2.1; omega
  iframe Hps Hpq Hpl Mq Ha Hl'
  iintro %n Mq Ha Hl' Hps Hpq Hpl
  have hinv'' := tyInv_clrS hinv (l : Int) n l (st.getD k 0) ht
  ihave Hb := Wa $$ Ha
  ihave Hlb := Wl $$ %(BitVec.ofNat 8 (st.getD k 0)) Hl'
  have hlen : (clrS ss (l : Int) 0 n).length = ss.length := by simp [clrS]
  iexists ps; iexists pq; iexists pl
  iframe Hps Hpq Hpl
  isplitr; · ipureintro; exact hinv''
  isplitl [M1 M2 Hb]
  · isplitr; · ipureintro; exact hm
    iframe M1 M2; iexact Hb
  isplitl [Mq]
  · rw [hlen]; iexact Mq
  isplitr; · ipureintro; simpa using hml
  simp only [List.length_set]; iframe L1 L2
  rw [map8_set]; iexact Hlb

set_option maxHeartbeats 8000000 in
/-- The `ssrc` clearing loop of `gen_set_local` (`+0x13c`), from index `k` to `n`. -/
theorem setl_loop' {f : Nat → BitVec 64} {Φ : Byte → IP} {pq : Addr} {u n : Nat} (hu : u < 2 ^ 28) :
    ∀ (m : Nat) (x : Nat → BitVec 64) (l : List Int) (k : Nat), k + m = n → 0 < m → n ≤ l.length →
    (∀ v ∈ l, -1 ≤ v ∧ v < 2 ^ 28) → x 0 = 0 → x 12 = 18446744073709551615#64 →
    x 20 = BitVec.ofNat 64 u → x 14 = pq + BitVec.ofNat 64 (4 * k) → x 15 = pq + BitVec.ofNat 64 (4 * (k + 1)) →
    x 11 = pq + BitVec.ofNat 64 (4 * n) → n < 2 ^ 28 →
    ⊢ textCode -∗ mblock pq (4 * l.length) (codeBytes (l.map (BitVec.ofInt 32))) -∗
      (∀ y, ⌜Clobbers x y [13, 14, 15]⌝ -∗
        mblock pq (4 * l.length) (codeBytes ((clrS l u k n).map (BitVec.ofInt 32))) -∗
        WP (AExpr.run ⟨&gen_set_local+0x150#64, y, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_set_local+0x13c#64, x, f⟩) {{ Φ }}
  | 0, _, _, _, _, hm, _, _, _, _, _, _, _, _, _ => absurd hm (by omega)
  | m + 1, x, l, k, hk, _, hn, hl, hx0, h12, h20, h14, h15, h11, hN => by
    iintro #Hc Mq K
    have hkl : k < l.length := by omega
    have hv := hl _ (show l.getD k (-1) ∈ l by simp [List.getD_eq_getElem?_getD, hkl])
    ihave ⟨%hq4, Hq, Hqc⟩ := mb32_rw' pq l k hkl $$ Mq
    sl_step Hc
    all_goals try exact h14
    sl_step Hc
    simp only [h20, sext_eq_nat _ _ hv.1 hv.2 hu]
    by_cases c : l.getD k (-1) = ↑u
    case' pos =>
      simp only [c, not_true, if_false]
      sl_step Hc
      all_goals try exact h14
      rw [h12, show BitVec.extractLsb' 0 32 (18446744073709551615#64) = BitVec.ofInt 32 (-1) by decide]
      ihave Mq := Hqc $$ %(-1 : Int) Hq
      have e : (-1 : Int) = (if l.getD k (-1) = ↑u then -1 else l.getD k (-1)) := (if_pos c).symm
      rw [e]; clear e
      generalize BitVec.signExtend 64 (BitVec.ofInt 32 (↑u : Int)) = v13
    case' neg =>
      simp only [c, not_false_eq_true, if_true]
      ihave Mq := Hqc $$ %(l.getD k (-1)) Hq
      rw [show l.set k (l.getD k (-1)) = l.set k (if l.getD k (-1) = ↑u then -1 else l.getD k (-1)) by
        rw [if_neg c]]
      generalize BitVec.signExtend 64 (BitVec.ofInt 32 (l.getD k (-1))) = v13
    all_goals
      sl_step Hc
      sl_step Hc
      simp only [h11, h15, @eq_comm _ (pq + BitVec.ofNat 64 (4 * n)), pq4_inj _ _ _ (show k + 1 < 2 ^ 62 by omega) (show n < 2 ^ 62 by omega)]
      by_cases hm : m = 0
      · rw [if_neg (show ¬¬k + 1 = n by omega)]
        have hc : clrS l u k n = l.set k (if l.getD k (-1) = ↑u then -1 else l.getD k (-1)) := by
          rw [← clrS_step l _ k n (by omega) hn, show k + 1 = n by omega, clrS_done]
        rw [hc]
        iapply K
        · ipureintro; intro j hj; simp only [List.mem_cons, List.not_mem_nil] at hj
          simp [updX, show j ≠ 13 by omega, show j ≠ 14 by omega, show j ≠ 15 by omega]
        · iexact Mq
      · rw [if_pos (show ¬k + 1 = n by omega)]
        sl_step Hc
        have hL : (l.set k (if l.getD k (-1) = ↑u then -1 else l.getD k (-1))).length = l.length := by simp
        have IH := setl_loop' (f := f) (Φ := Φ) (pq := pq) hu m
          (updX (updX (updX x 13 v13) 14 (pq + BitVec.ofNat 64 (4 * (k + 1)))) 15 (x 15 + 4#64))
          (l.set k (if l.getD k (-1) = ↑u then -1 else l.getD k (-1))) (k + 1)
          (by omega) (by omega) (by rw [hL]; omega) (clrS_bounds l k u hu hl)
          (by simp [updX, hx0]) (by simp [updX, h12]) (by simp [updX, h20]) (by simp [updX])
          (by simp [updX, h15, pq4_succ]) (by simp [updX, h11]) hN
        rw [hL] at IH
        iapply IH $$ Hc Mq
        iintro %y %hy M
        rw [clrS_step l _ k n (by omega) hn]
        iapply K
        · ipureintro; intro j hj; rw [hy j hj]; simp only [List.mem_cons, List.not_mem_nil] at hj
          simp [updX, show j ≠ 13 by omega, show j ≠ 14 by omega, show j ≠ 15 by omega]
        · iexact M

theorem mod8_bv' {k : Nat} (hk : k < 2 ^ 20) :
    BitVec.signExtend 64
          (BitVec.extractLsb' 0 32
              (BitVec.signExtend 64
                  (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 k) +
                    BitVec.extractLsb' 0 32
                      (BitVec.signExtend 64
                        (BitVec.extractLsb' 0 32
                            (BitVec.signExtend 64
                              ((BitVec.extractLsb' 0 32 (BitVec.ofNat 64 k)).sshiftRight 31)) >>>
                          29#5))) &&&
                7#64) -
            BitVec.extractLsb' 0 32
              (BitVec.signExtend 64
                (BitVec.extractLsb' 0 32
                    (BitVec.signExtend 64 ((BitVec.extractLsb' 0 32 (BitVec.ofNat 64 k)).sshiftRight 31)) >>>
                  29#5))) <<<
        2#6 = BitVec.ofNat 64 (4 * (k % 8)) := by
  rw [BitVec.add_comm (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 k))]; exact mod8_bv hk


/-- Update only the kind of pool slot `k`, keeping its argument. -/
theorem jVirt_setk (j : Addr) {v : Bool} {pb spb : Nat} {pk spk : List Nat} {pa spa : List (BitVec 64)}
    (k kind : Nat) (hk : k < pk.length) (hkd : kind < 256)
    (hloc : kind = P_LOCAL → (pa.getD k 0).toNat < 2 ^ 16) :
    jVirt j v pb pk pa spb spk spa ⊢ ∃ ppk : Addr, ∃ b0 : Byte,
      ⌜pb < 2 ^ 31⌝ ∗
      ptsN (j + 352#64) (.own 1) rwPerm 8 ppk ∗ (ppk + BitVec.ofNat 64 k) ↦ₘ{.own 1} ⟨rwPerm, b0⟩ ∗
      ptsN (j + 348#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 pb) ∗
      (∀ pb' : Nat, ⌜pb' < 2 ^ 31⌝ -∗ ptsN (j + 352#64) (.own 1) rwPerm 8 ppk -∗
        (ppk + BitVec.ofNat 64 k) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 kind⟩ -∗
        ptsN (j + 348#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 pb') -∗
        jVirt j v pb' (pk.set k kind) pa spb spk spa) := by
  unfold jVirt mblock
  iintro ⟨%ppk, %ppa, %hv, Hvb, Hpb, Hpk, Hpa, ⟨%hm1, K1, K2, Kb⟩, ⟨%hm2, A1, A2, Ab⟩, Hsp⟩
  have hka : k < pa.length := by rw [hv.1]; exact hk
  have hg : pa[k] = pa.getD k 0 := by simp [List.getD_eq_getElem?_getD, hka]
  ihave ⟨Hk, Kw⟩ := bytes8_upd pk k ppk hk $$ Kb
  iexists ppk; iexists _
  isplitr; · ipureintro; exact hv.2.2.2.2.1
  iframe Hpk Hk Hpb
  iintro %pb' %hpb Hpk Hk Hpb
  ihave Kb := Kw $$ %kind Hk
  iexists ppk; iexists ppa
  have hv' := vInv_set (k := k) (a := pa[k]) hv hkd (by rw [hg]; exact hloc) hpb
  rw [List.set_getElem_self] at hv'
  isplitr; · ipureintro; exact hv'
  iframe Hvb Hpb Hpk Hpa Hsp
  isplitl [K1 K2 Kb]
  · simp only [List.length_set]; iframe K1 K2 Kb; ipureintro; simpa using hm1
  · iframe A1 A2 Ab; ipureintro; exact hm2

theorem lLocW_len {rd l : Nat} (hl : l < 2 ^ 16) : (lLocW rd (l : Int)).length ≤ 4 := by
  unfold lLocW; split
  · simp
  · exact ldxCode_len (by unfold localOff; omega) (by unfold localOff; omega)

theorem convW_len {l : Nat} (hl : l < 2 ^ 16) {pa : List (BitVec 64)} :
    ∀ (c : Nat) (pk : List Nat) (k : Nat), (convW l pa pk k c).length ≤ 4 * c
  | 0, _, _ => by simp [convW]
  | c + 1, pk, k => by
    simp only [convW, List.length_append]
    have h1 := convW_len hl (pa := pa) c (if IsLoc l pk pa k then pk.set k P_REG else pk) (k + 1)
    have h2 : (if IsLoc l pk pa k then lLocW (preg k) (l : Int) else []).length ≤ 4 := by
      split
      · exact lLocW_len hl
      · simp
    omega

theorem convK_len {l : Nat} {pa : List (BitVec 64)} :
    ∀ (c : Nat) (pk : List Nat) (k : Nat), (convK l pa pk k c).length = pk.length
  | 0, _, _ => rfl
  | c + 1, pk, k => by
    simp only [convK]; rw [convK_len c]; split <;> simp

theorem set_getD_self' {α : Type} (l : List α) (k : Nat) (d : α) : l.set k (l.getD k d) = l := by
  by_cases h : k < l.length
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show l.length ≤ k by omega), List.set_eq_of_length_le (show l.length ≤ k by omega)]

set_option maxHeartbeats 4000000 in
/-- The `lw a5, 348(s1)` at the head of `gen_set_local`'s `convLocal` loop. -/
theorem conv_lw {e : GEnv} {Φ : Byte → IP} {n : Nat} {f : Nat → BitVec 64} {sp : Addr} {t : JS}
    (x : Nat → BitVec 64) (x9 : x 9 = e.j) :
    ⊢ gP e Φ -∗ gW e n sp t -∗
      (∀ x', ⌜Clobbers x x' [15] ∧ x' 15 = BitVec.ofNat 64 t.pb⌝ -∗ gW e n sp t -∗
        WP (AExpr.run ⟨&gen_set_local+0x6c#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_set_local+0x68#64, x, f⟩) {{ Φ }} := by
  iintro #HP HW K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  ihave ⟨%hpb, HPb, HVp⟩ := jVirt_pb e.j $$ HV
  rinit x
  have hpmr := e.hpm
  sl_step Hc with HPb
  all_goals try (have := e.hj; (try rfacts); bv_omega)
  sl_regs z hz
  rcarry hz
  rw [sext_ofNat hpb] at r15
  ihave HV := HVp $$ %t.pb %hpb HPb
  iapply K $$ %z %⟨by rret, r15⟩
  iapply gW_close; unfold gR jCore
  iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB; ipureintro; exact hTL

/-- The registers the `convLocal` loop of `gen_set_local` changes. -/
def convL : List Nat := [1, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 28, 29, 30, 31]

theorem conv_skip {l : Nat} {pa : List (BitVec 64)} {pk : List Nat} {k m : Nat} {B : List W} (t : JS)
    (h : ¬ IsLoc l pk pa k) :
    ({ t with buf := B ++ convW l pa pk (k + 1) m, pkind := convK l pa pk (k + 1) m } : JS) =
      { t with buf := B ++ convW l pa pk k (m + 1), pkind := convK l pa pk k (m + 1) } := by
  simp only [convW, convK, if_neg h, List.nil_append]

theorem conv_hit {l : Nat} {pa : List (BitVec 64)} {pk : List Nat} {k m : Nat} {B : List W} (t : JS)
    (h : IsLoc l pk pa k) :
    ({ t with
        buf := B ++ lLocW (preg k) (l : Int) ++ convW l pa (pk.set k P_REG) (k + 1) m
        pkind := convK l pa (pk.set k P_REG) (k + 1) m } : JS) =
      { t with buf := B ++ convW l pa pk k (m + 1), pkind := convK l pa pk k (m + 1) } := by
  simp only [convW, convK, if_pos h, List.append_assoc]

set_option hygiene false in
/-- Continue the `convLocal` loop at `+0x68` with state `st`. -/
macro "conv_cont " st:term:max eq:term:max : tactic => `(tactic| (
  have hlt' : i + 1 < c := by simp at hlt; omega
  sl_regs w2 hw2
  rcarry hw2
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  iapply conv_lw (e := e) (Φ := Φ) (n := n) (f := f) (sp := sp) (t := $st) _ (by assumption) $$ [] HW
  · unfold gP; iframe Hc HR HΦ Hfi
  iintro %x' %⟨hx', hx15⟩ HW
  have IH := ih m' (by omega) (i + 1) x' $st (by omega) (by simpa using hd) (by simpa using hk)
    (by rw [hx' _ (by decide)]; assumption) (by rw [hx' _ (by decide)]; assumption)
    (by rw [hx' _ (by decide)]; assumption) (by rw [hx' _ (by decide)]; assumption)
    (by rw [hx' _ (by decide)]; assumption) hx15
    (by rw [hx' _ (by decide)]; assumption) (by rw [hx' _ (by decide)]; assumption)
    (by rw [hx' _ (by decide)]; assumption)
    (by first | omega | (simp only [List.length_append]; have := lLocW_len (rd := preg (t.pb + i)) hl16; omega))
  iapply IH $$ [] HW
  · unfold gP; iframe Hc HR HΦ Hfi
  iintro %x'' %hx'' HW
  iapply K $$ %x'' %(((show Clobbers x w2 convL by rret).trans (Clobbers.mono hx' (by decide))).trans hx'')
  iapply gW_congr rfl $eq $$ HW))

set_option hygiene false in
/-- Leave the `convLocal` loop at `+0xe0` with state `st`. -/
macro "conv_exit " eq:term:max : tactic => `(tactic| (
  have hlt' : i + 1 = c := by simp at hlt; omega
  obtain rfl : m = 0 := by omega
  sl_regs w2 hw2
  rcarry hw2
  iapply K $$ %w2 %(by rret)
  iapply gW_congr rfl $eq $$ HW))

set_option hygiene false in
/-- The `convLocal` loop at `+0x60`: slot `t.pb + i` is not a copy of `l`. -/
macro "conv_skip_tail" : tactic => `(tactic| (
  ihave HV := HVc $$ HVb HPb HPk HKb HPa HAw
  ihave HW : gW e n sp t $$ [Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB]
  · iapply gW_close; unfold gR jCore
    iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB; ipureintro; exact hTL
  sl_step Hc
  sl_regs w1 hw1
  rcarry hw1
  rw [addiw_succ (by omega)] at x8
  sl_step Hc
  rw [x8, x21, slt_ofNat64 (by omega) (by omega)]
  sl_cases hlt
  · conv_exit (by simp only [convW, convK, if_neg hnl, List.append_nil]; try rfl)
  · conv_cont t (conv_skip (m := m' + 1) (B := t.buf) t hnl)))

set_option maxHeartbeats 16000000 in
/-- The `convLocal` loop of `gen_set_local` (`+0x6c`), at iteration `i` of `c`. -/
theorem conv_loop {e : GEnv} {Φ : Byte → IP} {n : Nat} {f : Nat → BitVec 64} {sp : Addr} {l c : Nat}
    (hn : 40 ≤ n) (hn' : n < 2 ^ 60) (hsp : sp.toNat % 16 = 0) (hl16 : l < 2 ^ 16) (hc8 : c ≤ 8) :
    ∀ (m i : Nat) (x : Nat → BitVec 64) (t : JS), i + m + 1 = c → t.pb + c ≤ t.stype.length →
      t.pb + c < 2 ^ 20 →
      x 0 = 0 → x 3 = gpAddr → x 2 = sp → x 9 = e.j → x 8 = BitVec.ofNat 64 i →
      x 15 = BitVec.ofNat 64 t.pb → x 20 = BitVec.ofNat 64 l → x 21 = BitVec.ofNat 64 c → x 23 = 2#64 →
      t.buf.length + 4 * (m + 1) + 8 < 2 ^ 28 →
      ⊢ gP e Φ -∗ gW e n sp t -∗
        (∀ x', ⌜Clobbers x x' convL⌝ -∗
          gW e n sp { t with
              buf := t.buf ++ convW l t.parg t.pkind (t.pb + i) (m + 1)
              pkind := convK l t.parg t.pkind (t.pb + i) (m + 1) } -∗
          WP (AExpr.run ⟨&gen_set_local+0xe0#64, x', f⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&gen_set_local+0x6c#64, x, f⟩) {{ Φ }} := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro i x t hm hd hk x0 x3 x2 x9 x8 x15 x20 x21 x23 hl
  iintro #HP HW K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  ihave #HI := gRo_img $$ Hfi
  ihave HPT := roImg_bytes (pm := e.pm) 10600 _ gPoolTbl_img (by decide) $$ HI
  ihave ⟨#Hpt, -⟩ := tbl_rd _ 8 ((t.pb + i) % 8) (by omega) (&_etext#64 + BitVec.ofNat 64 10600)
      (&_etext#64 + BitVec.ofNat 64 10600 + BitVec.ofNat 64 (4 * ((t.pb + i) % 8))) rfl $$ HPT
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  have hkp : t.pb + i < t.pkind.length := by
    have := hTL.1; have := hTL.2.2.2.1; omega
  ihave ⟨%ppk, %ppa, %⟨hal, hvi⟩, HVb, HPb, HPk, HKb, HPa, HAw, HVc⟩ := jVirt_rd e.j (t.pb + i) hkp $$ HV
  have hpb : t.pb < 2 ^ 31 := hvi.2.2.2.2.1
  have hkd : t.pkind.getD (t.pb + i) 0 < 256 :=
    hvi.2.2.2.2.2.2.1 _ (by simp [List.getD_eq_getElem?_getD, hkp])
  rinit x
  have hpmr := e.hpm
  sl_step Hc with HPk
  all_goals try (have := e.hj; (try rfacts); bv_omega)
  sl_steps Hc
  sl_regs z hz
  rcarry hz
  try simp only [addw_ofNat (show i + t.pb < 2 ^ 31 by omega)] at r18 r14
  try rw [show i + t.pb = t.pb + i by omega] at r18 r14
  sl_step Hc with HKb
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc
  sl_cases hb1
  all_goals rw [zext8_ofNat hkd, x23] at hb1
  · have hnl : ¬ IsLoc l t.pkind t.parg (t.pb + i) := fun h => hb1 (by rw [h.1]; rfl)
    conv_skip_tail
  have hk2 : t.pkind.getD (t.pb + i) 0 = P_LOCAL := by
    have := congrArg BitVec.toNat (Decidable.of_not_not hb1); simp only [BitVec.toNat_ofNat] at this; unfold P_LOCAL; omega
  sl_step Hc with HPa
  all_goals try (have := e.hj; (try rfacts); bv_omega)
  sl_steps Hc
  sl_step Hc with HAw
  all_goals try (rfacts; rw [shl3']; done)
  all_goals try (rfacts; rw [shl3']; bv_omega)
  sl_step Hc
  sl_cases hb2
  · have hnl : ¬ IsLoc l t.pkind t.parg (t.pb + i) := fun h => hb2 (by rw [x20]; exact h.2)
    conv_skip_tail
  have hIs : IsLoc l t.pkind t.parg (t.pb + i) := ⟨hk2, by rw [← x20]; exact Decidable.of_not_not hb2⟩
  sl_steps Hc
  all_goals try bv_omega
  sl_regs z1 hz1
  rcarry hz1
  rw [mod8_bv' (by omega)] at x15
  sl_step Hc with Hpt
  all_goals try (rw [x15]; bv_omega)
  all_goals try exact e.hpm
  sl_steps Hc
  sl_step Hc
  sl_regs z2 hz2
  rcarry hz2
  rw [gPoolTbl_preg, sext_ofNat (show preg (t.pb + i) < 2 ^ 31 by have := preg_lt (t.pb + i); omega)] at r11
  have hw := w_loadLocal (e := e) (Φ := Φ) (n := n) (y := z2) (f := f) (s := t) (rd := preg (t.pb + i)) (l := l)
    hn hn' ⟨x0, x3, by rw [x2]; exact hsp, by assumption⟩ r11 (by assumption) (preg_lt _) hl16 (by omega)
  unfold GSpec gP at hw
  rw [x2] at hw
  ihave HV := HVc $$ HVb HPb HPk HKb HPa HAw
  iapply hw $$ [] [Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB]
  · iframe Hc HR HΦ Hfi
  · iapply gW_close; unfold gR jCore
    iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB; ipureintro; exact hTL
  iintro %y1 %⟨hcl, -⟩ HW
  rcarry hcl
  rw [exec_loadLocal (preg_lt _) (by unfold SmallL; omega)]
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL1⟩
  ihave ⟨%ppk1, %b0, %hpb1, Hppk, Hk, Hpb, HVcl⟩ :=
    jVirt_setk e.j (t.pb + i) P_REG hkp (by decide) (by intro h; exact absurd h (by decide)) $$ HV
  sl_step Hc with Hppk
  all_goals try (have := e.hj; (try rfacts); bv_omega)
  sl_steps Hc
  sl_step Hc with Hk
  all_goals try (rfacts; done)
  all_goals try (rfacts; bv_omega)
  sl_regs z3 hz3
  rcarry hz3
  rw [addiw_succ (by omega)] at x8
  ihave HV := HVcl $$ %t.pb %hpb Hppk [Hk] Hpb
  · rw [show BitVec.ofNat 8 P_REG = 1#8 from rfl]; iexact Hk
  ihave HW : gW e n sp { t with buf := t.buf ++ lLocW (preg (t.pb + i)) (l : Int), pkind := t.pkind.set (t.pb + i) P_REG } $$
    [Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB]
  · iapply gW_close; unfold gR jCore
    iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB; ipureintro
    unfold TL at hTL1 ⊢; simp only [List.length_set]; exact hTL1
  sl_step Hc
  rw [x8, x21, slt_ofNat64 (by omega) (by omega)]
  sl_cases hlt
  · conv_cont ({ t with buf := t.buf ++ lLocW (preg (t.pb + i)) (l : Int), pkind := t.pkind.set (t.pb + i) P_REG } : JS)
      (conv_hit (m := m' + 1) (B := t.buf) t hIs)
  · conv_exit (by simp only [convW, convK, if_pos hIs, List.append_nil])

/-- `gen_set_local(j, l, d)`. -/
def genSetLocal (l : Nat) (d : Int) : JM Unit := do
  convLocal l (← get).pb (min (d - 1 - (← get).pb).toNat NPOOL)
  if l < NLREG then loadStack (locReg l) (d - 1)
  else
    loadStack T0 (d - 1)
    SDX T0 S1 (localOff l)
  modify fun s => { s with
    ssrc := (List.range s.ssrc.length).map fun (k : Nat) =>
      if (k : Int) < d - 1 ∧ s.ssrc.getD k (-1) = (l : Int) then -1 else s.ssrc.getD k (-1)
    ltype := s.ltype.set l (s.stype.getD (d - 1).toNat 0) }

/-- The state after `convLocal l s.pb c`. -/
def convSt (l c : Nat) (s : JS) : JS :=
  { s with
    buf := s.buf ++ convW l s.parg s.pkind s.pb c
    pkind := convK l s.parg s.pkind s.pb c }

/-- The code `gen_set_local(j, l, k + 1)` emits after `convLocal`. -/
def setlCode (i : JIn) (l k : Nat) (s : JS) : List W :=
  if l < NLREG then lsW i.fc.nlocals s (locReg l) k
  else lsW i.fc.nlocals s T0 k ++ sdxCode T0 S1 ((l : Int) * 8)

/-- The state after `gen_set_local(j, l, k + 1)` from the end of `convLocal`. -/
def setlT (i : JIn) (l k : Nat) (s : JS) : JS :=
  { s with
    buf := s.buf ++ setlCode i l k s
    ssrc := clrS s.ssrc l 0 k
    ltype := s.ltype.set l (s.stype.getD k 0) }

theorem exec_setLocal {i : JIn} {s : JS} {l d : Nat} (hd1 : 1 ≤ d) (hd : i.fc.nlocals + d < 2 ^ 20)
    (hl : l < 2 ^ 20) :
    exec (genSetLocal l (d : Int)) i s = ((), setlT i l (d - 1) (convSt l (min (d - 1 - s.pb) NPOOL) s)) := by
  have hk : SmallS i ((d - 1 : Nat) : Int) := by unfold SmallS; omega
  have e1 : (d : Int) - 1 = ((d - 1 : Nat) : Int) := by omega
  have e2 : (((d - 1 : Nat) : Int) - (s.pb : Int)).toNat = d - 1 - s.pb := by omega
  by_cases hL : l < NLREG
  · simp only [genSetLocal, hL, if_true, exec_bind, exec_get, e1, e2, exec_convLocal (show l < 2 ^ 40 by omega),
      exec_loadStack (locReg_lt l) i hk, exec_modify]
    simp only [setlT, setlCode, convSt, hL, if_true, clrS_eq, Prod.mk.injEq, _root_.true_and, Int.toNat_natCast]
    congr 2
    funext k
    simp only [Int.ofNat_lt]
  · simp only [genSetLocal, hL, if_false, localOff, exec_bind, exec_get, e1, e2,
      exec_convLocal (show l < 2 ^ 40 by omega), exec_loadStack (show T0 < 32 by decide) i hk, exec_modify]
    rw [exec_SDX (by decide) (by decide) _ (by omega) (by omega)]
    simp only [setlT, setlCode, convSt, hL, if_false, clrS_eq, Prod.mk.injEq, _root_.true_and, List.append_assoc,
      Int.toNat_natCast]
    congr 2
    funext k
    simp only [Int.ofNat_lt]

theorem slots10_close {a : Addr} {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 : BitVec 64} :
    ptsN a (.own 1) rwPerm 8 w0 ∗ ptsN (a + 8) (.own 1) rwPerm 8 w1 ∗ ptsN (a + 8 + 8) (.own 1) rwPerm 8 w2 ∗
      ptsN (a + 8 + 8 + 8) (.own 1) rwPerm 8 w3 ∗ ptsN (a + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w4 ∗
      ptsN (a + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w5 ∗
      ptsN (a + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w6 ∗
      ptsN (a + 8 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w7 ∗
      ptsN (a + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w8 ∗
      ptsN (a + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w9 ⊢ slots a 10 := by
  iintro ⟨F0, F1, F2, F3, F4, F5, F6, F7, F8, F9⟩
  iapply slots_succ.2; isplitl [F0]; · iexists _; iexact F0
  iapply slots_succ.2; isplitl [F1]; · iexists _; iexact F1
  iapply slots_succ.2; isplitl [F2]; · iexists _; iexact F2
  iapply slots_succ.2; isplitl [F3]; · iexists _; iexact F3
  iapply slots_succ.2; isplitl [F4]; · iexists _; iexact F4
  iapply slots_succ.2; isplitl [F5]; · iexists _; iexact F5
  iapply slots_succ.2; isplitl [F6]; · iexists _; iexact F6
  iapply slots_succ.2; isplitl [F7]; · iexists _; iexact F7
  iapply slots_succ.2; isplitl [F8]; · iexists _; iexact F8
  iapply slots_succ.2; isplitl [F9]; · iexists _; iexact F9
  simp only [slots]; iempintro

/-- The registers `gen_set_local` has changed when it reaches `+0xec`. -/
def stT : List Nat := [1, 2, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 28, 29, 30, 31]

set_option maxHeartbeats 32000000 in
/-- `gen_set_local` from `+0xec` (after `convLocal`): the store and the type bookkeeping. -/
theorem setl_tail {e : GEnv} {Φ : Byte → IP} {n : Nat} {f y x : Nat → BitVec 64} {s : JS} {l d : Nat}
    {w0 w1 w6 w8 : BitVec 64}
    (hn : 62 ≤ n) (hn' : n < 2 ^ 60) (hsp : (y 2).toNat % 16 = 0) (hT : Clobbers y x stT)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (x2 : x 2 = y 2 + 18446744073709551536#64) (x9 : x 9 = e.j)
    (x19 : x 19 = BitVec.ofNat 64 (d - 1)) (x20 : x 20 = BitVec.ofNat 64 l) (x22 : x 22 = BitVec.ofNat 64 d)
    (hd1 : 1 ≤ d) (hll : l < s.ltype.length) (hl16 : l < 65536) (hds : d ≤ s.stype.length)
    (hd : e.i.fc.nlocals + d < 2 ^ 20) (hl : s.buf.length + 32 < 2 ^ 28) :
    ⊢ gP e Φ -∗ gW e (n - 10) (y 2 + 18446744073709551536#64) s -∗
      ptsN (y 2 - 80#64) (.own 1) rwPerm 8 w0 -∗ ptsN (y 2 - 80#64 + 8) (.own 1) rwPerm 8 w1 -∗
      ptsN (y 2 - 80#64 + 8 + 8) (.own 1) rwPerm 8 (y 22) -∗
      ptsN (y 2 - 80#64 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 21) -∗
      ptsN (y 2 - 80#64 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 20) -∗
      ptsN (y 2 - 80#64 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 19) -∗
      ptsN (y 2 - 80#64 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w6 -∗
      ptsN (y 2 - 80#64 + 8 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 9) -∗
      ptsN (y 2 - 80#64 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w8 -∗
      ptsN (y 2 - 80#64 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 1) -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gW e n (y 2) (setlT e.i l (d - 1) s) -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_set_local+0xec#64, x, f⟩) {{ Φ }} := by
  iintro #HP HW F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  unfold stT at hT
  have hclT := hT
  clear hT
  have hpmr := e.hpm
  have hk : SmallS e.i ((d - 1 : Nat) : Int) := by unfold SmallS; omega
  sl_step Hc
  sl_step Hc
  rw [x20, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, slt_ofNat (by omega) (by omega)]
  sl_cases hb
  all_goals simp only [decide_eq_true_eq] at hb
  focus
    -- a slot local
    have hL : ¬l < NLREG := by unfold NLREG; omega
    ihave ⟨%hlx, HW⟩ := gW_lsW (rd := T0) (k := d - 1) (by decide) (by omega) $$ HW
    sl_steps Hc
    sl_step Hc
    sl_regs z hz
    rcarry hz
    have hp := w_ldstack (e := e) (Φ := Φ) (n := n - 10) (y := z) (f := f) (s := s) (rd := T0) (k := d - 1)
      (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by rfacts⟩ (by rfacts; try rfl)
      (by rfacts) (by decide) (by omega) (by omega) (by omega)
    unfold GSpec gP at hp
    iapply hp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts) rfl $$ HW
    iintro %y1 %⟨hcl, -⟩ HW
    rcarry hcl
    ihave HW := gW_congr (s' := { s with buf := s.buf ++ lsW e.i.fc.nlocals s T0 ((d - 1 : Nat) : Int) })
      rfl (by rw [exec_loadStack (by decide) _ hk]) $$ HW
    sl_steps Hc
    sl_step Hc
    sl_regs z2 hz2
    rcarry hz2
    rw [ls_e2 (by omega), show BitVec.ofNat 64 (8 * l) = BitVec.ofInt 64 ((l : Int) * 8) by
      rw [show ((l : Int) * 8) = ((8 * l : Nat) : Int) by push_cast; omega, BitVec.ofInt_natCast]] at r13
    have hsd := w_sdx (e := e) (Φ := Φ) (n := n - 10) (y := z2) (f := f)
      (s := { s with buf := s.buf ++ lsW e.i.fc.nlocals s T0 ((d - 1 : Nat) : Int) })
      (rd := T0) (base := S1) (off := (l : Int) * 8) (by omega) (by omega)
      ⟨by assumption, by assumption, by rfacts; bv_omega, by rfacts⟩ (by rfacts; try rfl) (by rfacts; try rfl)
      r13 (by decide) (by decide) (by omega) (by omega) (by simp only [List.length_append]; omega)
    unfold GSpec gP at hsd
    iapply hsd $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts) rfl $$ HW
    iintro %y2 %⟨hcl, -⟩ HW
    rcarry hcl
    ihave HW := gW_congr (s' := { s with buf := s.buf ++ setlCode e.i l (d - 1) s })
      rfl (by rw [exec_SDX (by decide) (by decide) _ (by omega) (by omega)]; simp [setlCode, hL]) $$ HW
    sl_step Hc
  rotate_left
  focus
    -- a register local
    have hL : l < NLREG := by unfold NLREG; omega
    ihave HI := gRo_img $$ Hfi
    ihave HT := roImg_bytes (pm := e.pm) 10576 _ gLrTbl_img (by decide) $$ HI
    ihave ⟨#Ht, -⟩ := tbl_rd _ 5 l (by omega) (&_etext#64 + BitVec.ofNat 64 10576)
      (&loc_regs#64 + BitVec.ofNat 64 (4 * l)) (by bv_omega) $$ HT
    sl_steps Hc
    sl_step Hc with Ht
    all_goals try (rw [x20, shl2]; done)
    sl_steps Hc
    sl_step Hc
    sl_regs z hz
    rcarry hz
    rw [lr_sext l (by omega)] at r11
    have hp := w_ldstack (e := e) (Φ := Φ) (n := n - 10) (y := z) (f := f) (s := s) (rd := locReg l) (k := d - 1)
      (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by rfacts⟩ r11
      (by rfacts) (locReg_lt l) (by omega) (by omega) (by omega)
    unfold GSpec gP at hp
    iapply hp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts) rfl $$ HW
    iintro %y1 %⟨hcl, -⟩ HW
    rcarry hcl
    ihave HW := gW_congr (s' := { s with buf := s.buf ++ setlCode e.i l (d - 1) s })
      rfl (by rw [exec_loadStack (locReg_lt l) _ hk]; simp [setlCode, hL]) $$ HW
  all_goals
    ihave ⟨Hs, HG⟩ := gW_open $$ HW
    unfold gR jCore
    icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
    ihave ⟨%ps, %pq, %pl, %b0, %⟨hss, hlb, hsl⟩, Hps, Hpq, Hpl, Mq, Ha, Hb, Hcl⟩ :=
      ty_setl (e.j) (d - 1) l (by dsimp only; omega) hll $$ HT
    sl_step Hc
    rw [x19]
    by_cases hd0 : d - 1 = 0
    case' pos =>
      rw [if_pos ((slt_n' _ (by omega)).2 hd0)]
      ihave Mq : mblock pq (4 * s.ssrc.length) (codeBytes ((clrS s.ssrc l 0 (d - 1)).map (BitVec.ofInt 32))) $$ [Mq]
      · rw [hd0, clrS_done]; iexact Mq
    case' neg =>
      rw [if_neg (fun h => hd0 ((slt_n' _ (by omega)).1 h))]
      sl_step Hc with Hpq
      all_goals try (have := e.hj; first | bv_omega | (rfacts; bv_omega))
      sl_steps Hc
      sl_step Hc
      sl_regs z3 hz3
      rcarry hz3
      iapply setl_loop' (f := f) (Φ := Φ) (pq := pq) (u := l) (n := d - 1) hlb (d - 1) z3 s.ssrc 0
        (by omega) (by omega) (by dsimp only at hsl; omega) hss (by assumption) (by rfacts)
        (by assumption) (by rfacts; try simp) (by rfacts; try rfl)
        (by rfacts; have ha := setl_a2' pq (d - 1) (by omega) (by omega); rwa [show d - 1 + 1 = d by omega] at ha)
        (by omega) $$ Hc Mq
      iintro %z4 %hz4 Mq
      rcarry hz4
    all_goals
      sl_step Hc with Hps
      all_goals try (have := e.hj; first | bv_omega | (rfacts; bv_omega))
      sl_step Hc with Hpl
      all_goals try (have := e.hj; first | bv_omega | (rfacts; bv_omega))
      sl_steps Hc
      sl_step Hc with Ha
      all_goals try (rfacts; bv_omega)
      sl_steps Hc
      sl_step Hc with Hb
      all_goals try (rfacts; bv_omega)
      sl_steps Hc
      all_goals try bv_omega
      sl_regs z5 hz5
      rcarry hz5
      sl_step Hc
      rw [r1]
      iapply K $$ %z5 %(by rret)
      ihave HT := Hcl $$ %(d - 1) Mq Ha Hb Hps Hpq Hpl
      iapply (gW_push 10 (by omega) hn').2
      rw [show BitVec.ofNat 64 (8 * 10) = 80#64 from rfl]
      isplitl [F0 F1 F2 F3 F4 F5 F6 F7 F8 F9]
      · iapply slots10_close (a := y 2 - 80#64); iframe F0 F1 F2 F3 F4 F5 F6 F7 F8 F9
      iapply gW_close
      unfold gR jCore setlT
      dsimp only
      iframe Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB
      isplitl [Hs]
      · iapply slots_mv (by bv_omega) $$ Hs
      have : (clrS s.ssrc (l : Int) 0 (d - 1)).length = s.ssrc.length := by simp [clrS]
      ipureintro; tl_close

end SafeJIT.Jit
