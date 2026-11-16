import SafeJIT.Jit.GOps

/-! The `ssrc` clearing loop of `gen_set_local`. -/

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
/-- The `ssrc` clearing loop of `gen_set_local` (`+0x74`), from index `k` to `n`. -/
theorem setl_loop' {f : Nat → BitVec 64} {Φ : Byte → IP} {pq : Addr} {u n : Nat} (hu : u < 2 ^ 28) :
    ∀ (m : Nat) (x : Nat → BitVec 64) (l : List Int) (k : Nat), k + m = n → 0 < m → n ≤ l.length →
    (∀ v ∈ l, -1 ≤ v ∧ v < 2 ^ 28) → x 0 = 0 → x 12 = 18446744073709551615#64 →
    x 8 = BitVec.ofNat 64 u → x 14 = pq + BitVec.ofNat 64 (4 * k) → x 15 = pq + BitVec.ofNat 64 (4 * (k + 1)) →
    x 11 = pq + BitVec.ofNat 64 (4 * n) → n < 2 ^ 28 →
    ⊢ textCode -∗ mblock pq (4 * l.length) (codeBytes (l.map (BitVec.ofInt 32))) -∗
      (∀ y, ⌜Clobbers x y [13, 14, 15]⌝ -∗
        mblock pq (4 * l.length) (codeBytes ((clrS l u k n).map (BitVec.ofInt 32))) -∗
        WP (AExpr.run ⟨&gen_set_local+0x88#64, y, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_set_local+0x74#64, x, f⟩) {{ Φ }}
  | 0, _, _, _, _, hm, _, _, _, _, _, _, _, _, _ => absurd hm (by omega)
  | m + 1, x, l, k, hk, _, hn, hl, hx0, h12, h8, h14, h15, h11, hN => by
    iintro #Hc Mq K
    have hkl : k < l.length := by omega
    have hv := hl _ (show l.getD k (-1) ∈ l by simp [List.getD_eq_getElem?_getD, hkl])
    ihave ⟨%hq4, Hq, Hqc⟩ := mb32_rw' pq l k hkl $$ Mq
    sl_step Hc
    all_goals try exact h14
    sl_step Hc
    simp only [h8, sext_eq_nat _ _ hv.1 hv.2 hu]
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
      simp only [h11, h15, pq4_inj _ _ _ (show k + 1 < 2 ^ 62 by omega) (show n < 2 ^ 62 by omega)]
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
          (by simp [updX, hx0]) (by simp [updX, h12]) (by simp [updX, h8]) (by simp [updX])
          (by simp [updX, h15, pq4_succ]) (by simp [updX, h11]) hN
        rw [hL] at IH
        iapply IH $$ Hc Mq
        iintro %y %hy M
        rw [clrS_step l _ k n (by omega) hn]
        iapply K
        · ipureintro; intro j hj; rw [hy j hj]; simp only [List.mem_cons, List.not_mem_nil] at hj
          simp [updX, show j ≠ 13 by omega, show j ≠ 14 by omega, show j ≠ 15 by omega]
        · iexact M

/-- `gen_set_local(j, l, d)`. -/
def genSetLocal (l : Nat) (d : Int) : JM Unit := do
  if l < NLREG then loadStack (locReg l) (d - 1)
  else
    loadStack T0 (d - 1)
    SDX T0 S1 (localOff l)
  modify fun s => { s with
    ssrc := (List.range s.ssrc.length).map fun (k : Nat) =>
      if (k : Int) < d - 1 ∧ s.ssrc.getD k (-1) = (l : Int) then -1 else s.ssrc.getD k (-1)
    ltype := s.ltype.set l (s.stype.getD (d - 1).toNat 0) }

/-- The code `gen_set_local(j, l, k + 1)` emits. -/
def setlCode (i : JIn) (l k : Nat) : List W :=
  if l < NLREG then ldxCode (locReg l) S1 (((i.fc.nlocals : Int) + k) * 8)
  else ldxCode T0 S1 (((i.fc.nlocals : Int) + k) * 8) ++ sdxCode T0 S1 ((l : Int) * 8)

/-- The state after `gen_set_local(j, l, k + 1)`. -/
def setlSt (i : JIn) (l k : Nat) (s : JS) : JS :=
  { s with
    buf := s.buf ++ setlCode i l k
    ssrc := clrS s.ssrc l 0 k
    ltype := s.ltype.set l (s.stype.getD k 0) }

theorem exec_setLocal {i : JIn} {s : JS} {l d : Nat} (hd1 : 1 ≤ d) (hd : i.fc.nlocals + d < 2 ^ 20)
    (hl : l < 2 ^ 20) : exec (genSetLocal l (d : Int)) i s = ((), setlSt i l (d - 1) s) := by
  by_cases hL : l < NLREG
  · simp only [genSetLocal, hL, if_true, exec_bind, loadStack_exec, exec_modify]
    rw [exec_LDX (locReg_lt l) (by decide) _ (by omega) (by omega)]
    simp only [setlSt, setlCode, hL, if_true, clrS_eq, Prod.mk.injEq, true_and]
    rw [show (d : Int) - 1 = ((d - 1 : Nat) : Int) by omega, Int.toNat_natCast]
    congr 2
    funext k
    simp only [Int.ofNat_lt]
  · simp only [genSetLocal, hL, if_false, localOff, exec_bind, loadStack_exec, exec_modify]
    rw [exec_LDX (by decide) (by decide) _ (by omega) (by omega)]
    dsimp only
    rw [exec_SDX (by decide) (by decide) _ (by omega) (by omega)]
    simp only [setlSt, setlCode, hL, if_false, clrS_eq, Prod.mk.injEq, true_and, List.append_assoc]
    rw [show (d : Int) - 1 = ((d - 1 : Nat) : Int) by omega, Int.toNat_natCast]
    congr 2
    funext k
    simp only [Int.ofNat_lt]

set_option maxHeartbeats 16000000 in
theorem w_setLocal {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {l d : Nat}
    (hn : 46 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 l)
    (h12 : y 12 = BitVec.ofNat 64 d) (hd1 : 1 ≤ d) (hll : l < s.ltype.length) (hl16 : l < 65536)
    (hds : d ≤ s.stype.length) (hd : e.i.fc.nlocals + d < 2 ^ 20) (hl : s.buf.length + 11 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_set_local#64 y f s (genSetLocal l (d : Int)) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ HW K
  rw [exec_setLocal hd1 hd (by omega)]
  have hlx := ldx_len' T0 S1 (((e.i.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) * 8) (by omega) (by omega)
  have hsx := sdx_len' T0 S1 ((l : Int) * 8) (by omega) (by omega)
  have hpmr := e.hpm
  ihave ⟨Hf, HW⟩ := (gW_push 6 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, F4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, F5⟩, -⟩ := slots_succ.1 $$ Hf
  rinit y
  have hsp0 := hc.sp
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_cases hb
  all_goals rw [h11, hc.r0, show (0 : BitVec 64) + 4#64 = BitVec.ofNat 64 4 from rfl,
    slt_ofNat (by omega) (show l < 2 ^ 31 by omega)] at hb
  all_goals simp only [decide_eq_true_eq] at hb
  focus
    -- a slot local
    have hL : ¬l < NLREG := by unfold NLREG; omega
    sl_steps Hc
    sl_step Hc
    sl_regs z hz
    rcarry hz
    replace h12 : z 12 = BitVec.ofNat 64 (d - 1) := by
      rw [h12, show d = d - 1 + 1 by omega]; exact sext_pred (by omega)
    replace r19 : z 19 = BitVec.ofNat 64 (d - 1) := by
      rw [r19, show d = d - 1 + 1 by omega]; exact sext_pred (by omega)
    have hp := w_ldstack (e := e) (Φ := Φ) (n := n - 6) (y := z) (f := f) (s := s) (rd := T0) (k := d - 1)
      (by omega) (by omega) hc (by assumption) h12 (by decide) (by omega) (by omega)
    unfold GSpec gP at hp
    iapply hp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rw [r2]; bv_omega) rfl $$ HW
    iintro %y1 %⟨hcl, -⟩ HW
    rcarry hcl
    ihave HW := gW_congr (s' := { s with buf := s.buf ++ ldxCode T0 S1 (((e.i.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) * 8) })
      rfl (by rw [loadStack_exec, exec_LDX (by decide) (by decide) _ (by omega) (by omega)]) $$ HW
    sl_steps Hc
    sl_step Hc
    sl_regs z2 hz2
    rcarry hz2
    rw [ls_e2 (by omega), show BitVec.ofNat 64 (8 * l) = BitVec.ofInt 64 ((l : Int) * 8) by
      rw [show ((l : Int) * 8) = ((8 * l : Nat) : Int) by push_cast; omega, BitVec.ofInt_natCast]] at r13
    have hc2 : GC e z2 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    have hsd := w_sdx (e := e) (Φ := Φ) (n := n - 6) (y := z2) (f := f)
      (s := { s with buf := s.buf ++ ldxCode T0 S1 (((e.i.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) * 8) })
      (rd := T0) (base := S1) (off := (l : Int) * 8) (by omega) (by omega) hc2 (by assumption) (by assumption)
      r13 (by decide) (by decide) (by omega) (by omega) (by simp only [List.length_append]; omega)
    unfold GSpec gP at hsd
    iapply hsd $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
    iintro %y2 %⟨hcl, -⟩ HW
    rcarry hcl
    ihave HW := gW_congr (s' := { s with buf := s.buf ++ setlCode e.i l (d - 1) })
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
    all_goals try (rw [h11, shl2]; done)
    sl_steps Hc
    sl_step Hc
    sl_regs z hz
    rcarry hz
    replace h12 : z 12 = BitVec.ofNat 64 (d - 1) := by
      rw [h12, show d = d - 1 + 1 by omega]; exact sext_pred (by omega)
    replace r19 : z 19 = BitVec.ofNat 64 (d - 1) := by
      rw [r19, show d = d - 1 + 1 by omega]; exact sext_pred (by omega)
    rw [lr_sext l (by omega)] at h11
    have hp := w_ldstack (e := e) (Φ := Φ) (n := n - 6) (y := z) (f := f) (s := s) (rd := locReg l) (k := d - 1)
      (by omega) (by omega) hc (by assumption) h12 (locReg_lt l) (by omega) (by omega)
    unfold GSpec gP at hp
    iapply hp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rw [r2]; bv_omega) rfl $$ HW
    iintro %y1 %⟨hcl, -⟩ HW
    rcarry hcl
    ihave HW := gW_congr (s' := { s with buf := s.buf ++ setlCode e.i l (d - 1) })
      rfl (by rw [loadStack_exec, exec_LDX (locReg_lt l) (by decide) _ (by omega) (by omega)]; simp [setlCode, hL]) $$ HW
  all_goals
    ihave ⟨Hs, HG⟩ := gW_open $$ HW
    unfold gR jCore
    icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
    dsimp only at *
    ihave ⟨%ps, %pq, %pl, %b0, %⟨hss, hlb, hsl⟩, Hps, Hpq, Hpl, Mq, Ha, Hb, Hcl⟩ :=
      ty_setl (e.j) (d - 1) l (by omega) hll $$ HT
    sl_step Hc
    rw [r19]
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
        (by omega) (by omega) (by omega) hss (by assumption) (by rfacts)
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
      iapply K $$ %z5 %⟨by rret, trivial⟩
      ihave HT := Hcl $$ %(d - 1) Mq Ha Hb Hps Hpq Hpl
      iapply (gW_push 6 (by omega) hn').2
      rw [show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl]
      isplitl [F0 F1 F2 F3 F4 F5]
      · iapply slots6_close (a := y 2 - 48#64); iframe F0 F1 F2 F3 F4 F5
      iapply gW_close
      unfold gR jCore setlSt
      dsimp only
      iframe Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB
      isplitl [Hs]
      · iapply slots_mv (by bv_omega) $$ Hs
      ipureintro; tl_close

end SafeJIT.Jit
