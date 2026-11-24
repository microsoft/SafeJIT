import SafeJIT.RV.Jit.Intf.DeoptBin

/-! The type-tracking arrays `stype`/`ssrc`/`ltype` of `struct J`, and the parts of `struct J` the emitters touch. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- What the JIT maintains about its type arrays. -/
def tyInv (st : List Nat) (ss : List Int) (lt : List Nat) : Prop :=
  ss.length = st.length ∧ st.length < 2 ^ 28 ∧ 1 ≤ lt.length ∧ lt.length < 2 ^ 28 ∧
  (∀ t ∈ st, t < 256) ∧ (∀ t ∈ lt, t < 256) ∧ (∀ s ∈ ss, -1 ≤ s ∧ s < lt.length)

/-- The model's `refine k t` on the type arrays. -/
def refineTy (st : List Nat) (ss : List Int) (lt : List Nat) (k t : Nat) : List Nat × List Nat :=
  (st.set k t, if 0 ≤ ss.getD k (-1) then lt.set (ss.getD k (-1)).toNat t else lt)

theorem tyInv_refine {st : List Nat} {ss : List Int} {lt : List Nat} {k t : Nat} (h : tyInv st ss lt)
    (ht : t < 256) : tyInv (refineTy st ss lt k t).1 ss (refineTy st ss lt k t).2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hset : ∀ (l : List Nat) (i : Nat), (∀ x ∈ l, x < 256) → ∀ x ∈ l.set i t, x < 256 := by
    intro l i hl x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | hx
    · exact hl x hx
    · omega
  unfold refineTy
  refine ⟨by simp [h1], by simp [h2], ?_, ?_, hset _ _ h5, ?_, ?_⟩
  · split <;> simp [h3]
  · split <;> simp [h4]
  · split
    · exact hset _ _ h6
    · exact h6
  · intro s hs; have := h7 s hs; split <;> simp <;> omega

theorem getD_map8 (l : List Nat) (k : Nat) :
    (l.map (BitVec.ofNat 8)).getD k 0 = BitVec.ofNat 8 (l.getD k 0) := by
  simp [List.getD_eq_getElem?_getD]

variable [G : EngineGS]

/-- `stype`/`ssrc`/`ltype` of the `struct J` at `j`. -/
def jTypes (j : Addr) (st : List Nat) (ss : List Int) (lt : List Nat) : IP :=
  iprop(∃ ps pq pl : Addr, ⌜tyInv st ss lt⌝ ∗
    ptsN (j + 320#64) (.own 1) rwPerm 8 ps ∗ ptsN (j + 328#64) (.own 1) rwPerm 8 pq ∗
    ptsN (j + 336#64) (.own 1) rwPerm 8 pl ∗ mblock ps st.length (st.map (BitVec.ofNat 8)) ∗
    mblock pq (4 * ss.length) (codeBytes (ss.map (BitVec.ofInt 32))) ∗
    mblock pl lt.length (lt.map (BitVec.ofNat 8)))

/-- Read `stype[k]`. -/
theorem ty_read (j : Addr) {st : List Nat} {ss : List Int} {lt : List Nat} (k : Nat) (hk : k < st.length) :
    jTypes j st ss lt ⊢ ∃ ps : Addr, ⌜st.getD k 0 < 256⌝ ∗ ptsN (j + 320#64) (.own 1) rwPerm 8 ps ∗
      (ps + BitVec.ofNat 64 k) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 (st.getD k 0)⟩ ∗
      (ptsN (j + 320#64) (.own 1) rwPerm 8 ps -∗
        (ps + BitVec.ofNat 64 k) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 (st.getD k 0)⟩ -∗ jTypes j st ss lt) := by
  unfold jTypes
  iintro ⟨%ps, %pq, %pl, %hinv, Hps, Hpq, Hpl, Ms, Mq, Ml⟩
  unfold mblock
  icases Ms with ⟨%hm, M1, M2, Hb⟩
  ihave ⟨Hk, Hw⟩ := bytesQ_read _ k ps (by simp; omega) $$ Hb
  rw [getD_map8]
  iexists ps
  isplitr
  · ipureintro; exact hinv.2.2.2.2.1 _ (by simp [List.getD_eq_getElem?_getD, hk])
  iframe Hps; iframe Hk
  iintro Hps Hk
  iexists ps; iexists pq; iexists pl
  iframe Hps Hpq Hpl Mq Ml
  isplitr; · ipureintro; exact hinv
  isplitr; · ipureintro; exact hm
  iframe M1 M2
  rw [← getD_map8]
  iapply Hw $$ Hk


omit G in
theorem getD_mapI (l : List Int) (k : Nat) (hk : k < l.length) :
    (l.map (BitVec.ofInt 32))[k]'(by simpa using hk) = BitVec.ofInt 32 (l.getD k (-1)) := by
  simp [List.getD_eq_getElem?_getD, hk]

omit G in
theorem map8_set (l : List Nat) (k t : Nat) :
    (l.map (BitVec.ofNat 8)).set k (BitVec.ofNat 8 t) = (l.set k t).map (BitVec.ofNat 8) := by
  simp [List.map_set]

/-- Refine `stype[k]` to `t` when `ssrc[k]` is negative. -/
theorem ty_refine_neg (j : Addr) {st : List Nat} {ss : List Int} {lt : List Nat} (k t : Nat) (hk : k < st.length)
    (ht : t < 256) (hs : ss.getD k (-1) < 0) :
    jTypes j st ss lt ⊢ ∃ ps pq : Addr, ∃ b0 : Byte, ⌜pq.toNat % 4 = 0⌝ ∗ ptsN (j + 320#64) (.own 1) rwPerm 8 ps ∗
      (ps + BitVec.ofNat 64 k) ↦ₘ{.own 1} ⟨rwPerm, b0⟩ ∗ ptsN (j + 328#64) (.own 1) rwPerm 8 pq ∗
      ptsN (pq + BitVec.ofNat 64 (4 * k)) (.own 1) rwPerm 4 (BitVec.ofInt 32 (ss.getD k (-1))) ∗
      (ptsN (j + 320#64) (.own 1) rwPerm 8 ps -∗ (ps + BitVec.ofNat 64 k) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 t⟩ -∗
        ptsN (j + 328#64) (.own 1) rwPerm 8 pq -∗
        ptsN (pq + BitVec.ofNat 64 (4 * k)) (.own 1) rwPerm 4 (BitVec.ofInt 32 (ss.getD k (-1))) -∗
        jTypes j (refineTy st ss lt k t).1 ss (refineTy st ss lt k t).2) := by
  have hr : refineTy st ss lt k t = (st.set k t, lt) := by unfold refineTy; rw [if_neg (by omega)]
  rw [hr]
  unfold jTypes
  iintro ⟨%ps, %pq, %pl, %hinv, Hps, Hpq, Hpl, Ms, Mq, Ml⟩
  have hinv' := tyInv_refine (k := k) hinv ht
  rw [hr] at hinv'
  have hkq : k < ss.length := by rw [hinv.1]; exact hk
  unfold mblock
  icases Ms with ⟨%hm, M1, M2, Hb⟩
  icases Mq with ⟨%hmq, Q1, Q2, Hq⟩
  ihave ⟨Hk, Hw⟩ := bytesQ_write _ k ps (by simp; omega) $$ Hb
  ihave ⟨Hw4, Hqk⟩ := code_upd (ss.map (BitVec.ofInt 32)) [] pq k (by simpa using hkq) $$ [Hq]
  · rw [List.append_nil]; iexact Hq
  rw [getD_mapI ss k hkq]
  iexists ps; iexists pq; iexists _
  isplitr; · ipureintro; have := hmq.1; omega
  iframe Hps Hk Hpq Hw4
  iintro Hps Hk Hpq Hw4
  iexists ps; iexists pq; iexists pl
  iframe Hps Hpq Hpl Ml
  isplitr; · ipureintro; exact hinv'
  isplitl [M1 M2 Hk Hw]
  · isplitr; · ipureintro; simpa using hm
    simp only [List.length_set]; iframe M1 M2
    rw [← map8_set]; iapply Hw $$ Hk
  isplitr; · ipureintro; exact hmq
  iframe Q1 Q2
  ihave Hq := Hqk $$ %(BitVec.ofInt 32 (ss.getD k (-1))) Hw4
  rw [← getD_mapI ss k hkq, List.set_getElem_self, List.append_nil]
  iexact Hq

omit G in
theorem tyInv_store {st : List Nat} {ss : List Int} {lt : List Nat} {k t : Nat} (h : tyInv st ss lt)
    (ht : t < 256) : tyInv (st.set k t) (ss.set k (-1)) lt := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨by simp [h1], by simp [h2], h3, h4, ?_, h6, ?_⟩
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | hx
    · exact h5 x hx
    · omega
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | hx
    · exact h7 x hx
    · subst hx; omega

/-- `store_stack`: `stype[k] = t`, `ssrc[k] = -1`. -/
theorem ty_store (j : Addr) {st : List Nat} {ss : List Int} {lt : List Nat} (k t : Nat) (hk : k < st.length)
    (ht : t < 256) :
    jTypes j st ss lt ⊢ ∃ ps pq : Addr, ∃ b0 : Byte, ∃ w0 : W, ⌜pq.toNat % 4 = 0⌝ ∗
      ptsN (j + 320#64) (.own 1) rwPerm 8 ps ∗
      (ps + BitVec.ofNat 64 k) ↦ₘ{.own 1} ⟨rwPerm, b0⟩ ∗ ptsN (j + 328#64) (.own 1) rwPerm 8 pq ∗
      ptsN (pq + BitVec.ofNat 64 (4 * k)) (.own 1) rwPerm 4 w0 ∗
      (ptsN (j + 320#64) (.own 1) rwPerm 8 ps -∗ (ps + BitVec.ofNat 64 k) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 t⟩ -∗
        ptsN (j + 328#64) (.own 1) rwPerm 8 pq -∗
        ptsN (pq + BitVec.ofNat 64 (4 * k)) (.own 1) rwPerm 4 (BitVec.ofInt 32 (-1)) -∗
        jTypes j (st.set k t) (ss.set k (-1)) lt) := by
  unfold jTypes
  iintro ⟨%ps, %pq, %pl, %hinv, Hps, Hpq, Hpl, Ms, Mq, Ml⟩
  have hinv' := tyInv_store (k := k) hinv ht
  have hkq : k < ss.length := by rw [hinv.1]; exact hk
  unfold mblock
  icases Ms with ⟨%hm, M1, M2, Hb⟩
  icases Mq with ⟨%hmq, Q1, Q2, Hq⟩
  ihave ⟨Hk, Hw⟩ := bytesQ_write _ k ps (by simp; omega) $$ Hb
  ihave ⟨Hw4, Hqk⟩ := code_upd (ss.map (BitVec.ofInt 32)) [] pq k (by simpa using hkq) $$ [Hq]
  · rw [List.append_nil]; iexact Hq
  iexists ps; iexists pq; iexists _; iexists _
  isplitr; · ipureintro; have := hmq.1; omega
  iframe Hps Hk Hpq Hw4
  iintro Hps Hk Hpq Hw4
  iexists ps; iexists pq; iexists pl
  iframe Hps Hpq Hpl Ml
  isplitr; · ipureintro; exact hinv'
  isplitl [M1 M2 Hk Hw]
  · isplitr; · ipureintro; simpa using hm
    simp only [List.length_set]; iframe M1 M2
    rw [← map8_set]; iapply Hw $$ Hk
  isplitr; · ipureintro; simpa [codeBytes_length] using hmq
  simp only [List.length_set]; iframe Q1 Q2
  ihave Hq := Hqk $$ %(BitVec.ofInt 32 (-1)) Hw4
  rw [List.append_nil, ← List.map_set]
  iexact Hq

/-- Refine `stype[k]` and `ltype[ssrc[k]]` to `t` when `ssrc[k]` is nonnegative. -/
theorem ty_refine_pos (j : Addr) {st : List Nat} {ss : List Int} {lt : List Nat} (k t : Nat) (hk : k < st.length)
    (ht : t < 256) (hs : 0 ≤ ss.getD k (-1)) :
    jTypes j st ss lt ⊢ ∃ ps pq pl : Addr, ∃ b0 b1 : Byte, ⌜ss.getD k (-1) < 2 ^ 28 ∧ pq.toNat % 4 = 0⌝ ∗
      ptsN (j + 320#64) (.own 1) rwPerm 8 ps ∗
      (ps + BitVec.ofNat 64 k) ↦ₘ{.own 1} ⟨rwPerm, b0⟩ ∗ ptsN (j + 328#64) (.own 1) rwPerm 8 pq ∗
      ptsN (pq + BitVec.ofNat 64 (4 * k)) (.own 1) rwPerm 4 (BitVec.ofInt 32 (ss.getD k (-1))) ∗
      ptsN (j + 336#64) (.own 1) rwPerm 8 pl ∗
      (pl + BitVec.ofNat 64 (ss.getD k (-1)).toNat) ↦ₘ{.own 1} ⟨rwPerm, b1⟩ ∗
      (ptsN (j + 320#64) (.own 1) rwPerm 8 ps -∗ (ps + BitVec.ofNat 64 k) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 t⟩ -∗
        ptsN (j + 328#64) (.own 1) rwPerm 8 pq -∗
        ptsN (pq + BitVec.ofNat 64 (4 * k)) (.own 1) rwPerm 4 (BitVec.ofInt 32 (ss.getD k (-1))) -∗
        ptsN (j + 336#64) (.own 1) rwPerm 8 pl -∗
        (pl + BitVec.ofNat 64 (ss.getD k (-1)).toNat) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 t⟩ -∗
        jTypes j (refineTy st ss lt k t).1 ss (refineTy st ss lt k t).2) := by
  have hr : refineTy st ss lt k t = (st.set k t, lt.set (ss.getD k (-1)).toNat t) := by
    unfold refineTy; rw [if_pos hs]
  rw [hr]
  unfold jTypes
  iintro ⟨%ps, %pq, %pl, %hinv, Hps, Hpq, Hpl, Ms, Mq, Ml⟩
  have hinv' := tyInv_refine (k := k) hinv ht
  rw [hr] at hinv'
  have hkq : k < ss.length := by rw [hinv.1]; exact hk
  have hsl : ss.getD k (-1) < lt.length := by
    have := hinv.2.2.2.2.2.2 (ss.getD k (-1)) (by simp [List.getD_eq_getElem?_getD, hkq])
    exact this.2
  have hl28 := hinv.2.2.2.1
  unfold mblock
  icases Ms with ⟨%hm, M1, M2, Hb⟩
  icases Mq with ⟨%hmq, Q1, Q2, Hq⟩
  icases Ml with ⟨%hml, L1, L2, Hl⟩
  ihave ⟨Hk, Hw⟩ := bytesQ_write _ k ps (by simp; omega) $$ Hb
  ihave ⟨Hlk, Hlw⟩ := bytesQ_write _ (ss.getD k (-1)).toNat pl (by rw [List.length_map]; omega) $$ Hl
  ihave ⟨Hw4, Hqk⟩ := code_upd (ss.map (BitVec.ofInt 32)) [] pq k (by simpa using hkq) $$ [Hq]
  · rw [List.append_nil]; iexact Hq
  rw [getD_mapI ss k hkq]
  iexists ps; iexists pq; iexists pl; iexists _; iexists _
  isplitr; · ipureintro; have := hmq.1; omega
  iframe Hps Hk Hpq Hw4 Hpl Hlk
  iintro Hps Hk Hpq Hw4 Hpl Hlk
  iexists ps; iexists pq; iexists pl
  iframe Hps Hpq Hpl
  isplitr; · ipureintro; exact hinv'
  isplitl [M1 M2 Hk Hw]
  · isplitr; · ipureintro; simpa using hm
    simp only [List.length_set]; iframe M1 M2
    rw [← map8_set]; iapply Hw $$ Hk
  isplitl [Q1 Q2 Hw4 Hqk]
  · isplitr; · ipureintro; exact hmq
    iframe Q1 Q2
    ihave Hq := Hqk $$ %(BitVec.ofInt 32 (ss.getD k (-1))) Hw4
    rw [← getD_mapI ss k hkq, List.set_getElem_self, List.append_nil]
    iexact Hq
  isplitr; · ipureintro; simpa using hml
  simp only [List.length_set]; iframe L1 L2
  rw [← map8_set]; iapply Hlw $$ Hlk


theorem ty_inv (j : Addr) {st : List Nat} {ss : List Int} {lt : List Nat} :
    jTypes j st ss lt ⊢ ⌜tyInv st ss lt⌝ ∗ jTypes j st ss lt := by
  unfold jTypes
  iintro ⟨%ps, %pq, %pl, %hinv, H⟩
  isplitr; · ipureintro; exact hinv
  iexists ps; iexists pq; iexists pl; isplitr; · ipureintro; exact hinv
  iexact H

omit G in
theorem sext_ofInt_pos {q : Int} (h0 : 0 ≤ q) (h1 : q < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 q) = BitVec.ofNat 64 q.toNat := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  rw [show BitVec.ofInt 32 (n : Int) = BitVec.ofNat 32 n from BitVec.ofInt_natCast ..]
  simp only [Int.toNat_natCast]; exact sext_ofNat (by omega)

omit G in
theorem sext_ofInt_neg {q : Int} (h0 : -2 ^ 31 ≤ q) (h1 : q < 0) :
    (BitVec.signExtend 64 (BitVec.ofInt 32 q)).slt 0 = true := by
  rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt]
  simp; rw [Int.bmod_eq_of_le] <;> omega

omit G in
theorem slt_ofNat_small {n : Nat} (h : n < 2 ^ 63) : (BitVec.ofNat 64 n).slt 0 = false := by
  rw [Bool.eq_false_iff]; intro h'
  rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_of_msb] at h'
  · simp at h'; omega
  · rw [BitVec.msb_eq_decide]; simp; rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem slots4_close {a : Addr} {w0 w1 w2 w3 : BitVec 64} :
    ptsN (a - 32) (.own 1) rwPerm 8 w0 ∗ ptsN (a - 24) (.own 1) rwPerm 8 w1 ∗ ptsN (a - 16) (.own 1) rwPerm 8 w2 ∗
      ptsN (a - 8) (.own 1) rwPerm 8 w3 ⊢ slots (a - 32) 4 := by
  iintro ⟨S0, S1, S2, S3⟩
  iapply slots_succ.2; isplitl [S0]; · iexists _; iexact S0
  iapply slots_succ.2; isplitl [S1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S1
  iapply slots_succ.2; isplitl [S2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S2
  iapply slots_succ.2; isplitl [S3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S3
  simp only [slots]; iempintro

omit G in
theorem ex_sext_add (v : BitVec 32) (c : BitVec 64) :
    BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 v + c))) =
      v + c.setWidth 32 := by bv_decide

omit G in
theorem ex_ofNat_add1 (n : Nat) :
    BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n + 1#64))) =
      BitVec.ofNat 32 (n + 1) := by
  rw [show BitVec.ofNat 32 (n + 1) = (BitVec.ofNat 64 n + 1#64).setWidth 32 by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  generalize BitVec.ofNat 64 n = L; bv_decide

omit G in
theorem ofNat_add_m1 (n : Nat) :
    BitVec.ofNat 32 (n + 1) + (18446744073709551615#64).setWidth 32 = BitVec.ofNat 32 n := by
  have e : ∀ v : BitVec 32, v + (18446744073709551615#64).setWidth 32 = v - 1#32 := by intro v; bv_decide
  rw [e, BitVec.ofNat_add, BitVec.add_sub_cancel]

omit G in
theorem ofNat_add_one (n : Nat) : BitVec.ofNat 32 n + (1#64).setWidth 32 = BitVec.ofNat 32 (n + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

/-! ## Model side -/

def deoptRes (f3 a b : Nat) (s : JS) : JS :=
  if s.guards.length = 64 then { s with failed := true }
  else { s with buf := s.buf ++ [encB 0 b a f3], guards := s.guards ++ [s.buf.length],
                nguardsTotal := s.nguardsTotal + 1 }

def refineRes (k t : Nat) (s : JS) : JS :=
  { s with stype := (refineTy s.stype s.ssrc s.ltype k t).1, ltype := (refineTy s.stype s.ssrc s.ltype k t).2 }

omit G in
theorem exec_deoptIf' (f3 a b : Nat) (i : JIn) (s : JS) : (exec (deoptIf f3 a b) i s).2 = deoptRes f3 a b s := by
  unfold deoptRes
  by_cases h : s.guards.length = 64
  · simp [h, deoptIf, exec_bind, exec_get, fail]
  · rw [if_neg h, exec_deoptIf _ _ _ _ _ h]

omit G in
theorem exec_refine' (k t : Nat) (i : JIn) (s : JS) : (exec (refine (k : Int) t) i s).2 = refineRes k t s := by
  rw [exec_refine]; rfl

omit G in
theorem exec_guardBool' (k : Nat) (i : JIn) (s : JS) (h : s.stype.getD k 0 ≠ AT_BOOL) :
    (exec (guardBool A0 k) i s).2 = refineRes k AT_BOOL
      (deoptRes BEQ T0 ZERO { s with buf := s.buf ++ [encR 0 S3 A0 4 T0 0x33] ++ [encI 2 T0 3 T0 0x13] }) := by
  rw [guardBool_eq (by simpa using h)]
  simp only [exec_bind, XOR, SLTIU, exec_put, exec_refine', exec_deoptIf']

/-! ## The virtual operand stack in `struct J` -/

/-- What the JIT maintains about its pending state. -/
def vInv (pb : Nat) (pkind : List Nat) (parg : List (BitVec 64)) (spb : Nat) (spk : List Nat)
    (spa : List (BitVec 64)) : Prop :=
  parg.length = pkind.length ∧ pkind.length < 2 ^ 28 ∧
  spk.length = 8 ∧ spa.length = 8 ∧ pb < 2 ^ 31 ∧ spb < 2 ^ 31 ∧
  (∀ t ∈ pkind, t < 256) ∧ (∀ t ∈ spk, t < 256) ∧
  (∀ k, pkind.getD k 0 = P_LOCAL → (parg.getD k 0).toNat < 2 ^ 16) ∧
  (∀ k, spk.getD k 0 = P_LOCAL → (spa.getD k 0).toNat < 2 ^ 16)

/-- `virt`, `pb`, `pkind`, `parg`, `spb`, `spk`, `spa` of the `struct J` at `j`. -/
def jVirt (j : Addr) (virt : Bool) (pb : Nat) (pkind : List Nat) (parg : List (BitVec 64)) (spb : Nat)
    (spk : List Nat) (spa : List (BitVec 64)) : IP :=
  iprop(∃ pk pa : Addr, ⌜vInv pb pkind parg spb spk spa⌝ ∗
    ptsN (j + 345#64) (.own 1) rwPerm 1 (if virt then 1 else 0) ∗
    ptsN (j + 348#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 pb) ∗
    ptsN (j + 352#64) (.own 1) rwPerm 8 pk ∗ ptsN (j + 360#64) (.own 1) rwPerm 8 pa ∗
    mblock pk pkind.length (pkind.map (BitVec.ofNat 8)) ∗
    mblock pa (8 * parg.length) (wordsBytes parg) ∗
    ptsN (j + 368#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 spb) ∗
    bytesAt (j + 372#64) rwPerm (spk.map (BitVec.ofNat 8)) ∗
    bytesAt (j + 384#64) rwPerm (wordsBytes spa))

theorem jVirt_inv {j : Addr} {v : Bool} {pb spb : Nat} {pk spk : List Nat} {pa spa : List (BitVec 64)} :
    jVirt j v pb pk pa spb spk spa ⊢ ⌜vInv pb pk pa spb spk spa⌝ ∗ jVirt j v pb pk pa spb spk spa := by
  unfold jVirt
  iintro ⟨%pk, %pa, %hv, H⟩
  isplitr; · ipureintro; exact hv
  iexists pk; iexists pa; isplitr; · ipureintro; exact hv
  iexact H

omit G in
theorem wordsBytes_split' (vs : List (BitVec 64)) (i : Nat) (h : i < vs.length) :
    wordsBytes vs = wordsBytes (vs.take i) ++ bytesOf 8 (vs[i]) ++ wordsBytes (vs.drop (i + 1)) := by
  have e := List.take_append_drop i vs
  rw [List.drop_eq_getElem_cons h] at e
  conv => lhs; rw [← e]
  simp only [wordsBytes, List.flatMap_append, List.flatMap_cons, List.append_assoc]

omit G in
theorem wordsBytes_len (vs : List (BitVec 64)) : (wordsBytes vs).length = 8 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [wordsBytes, List.flatMap_cons, List.length_append, bytesOf_length] at *; simp [ih]; omega

/-- Element `i` of a word array, for update. -/
theorem words_upd {dq : DFrac} {p : Perm} (vs : List (BitVec 64)) (i : Nat) (d : Addr) (h : i < vs.length) :
    bytesQ d dq p (wordsBytes vs) ⊢ ptsN (d + BitVec.ofNat 64 (8 * i)) dq p 8 vs[i] ∗
      (∀ w, ptsN (d + BitVec.ofNat 64 (8 * i)) dq p 8 w -∗ bytesQ d dq p (wordsBytes (vs.set i w))) := by
  have hl : (wordsBytes (vs.take i)).length = 8 * i := by rw [wordsBytes_len]; simp; omega
  have hs : ∀ w, wordsBytes (vs.set i w) = wordsBytes (vs.take i) ++ bytesOf 8 w ++ wordsBytes (vs.drop (i + 1)) := by
    intro w
    rw [wordsBytes_split' (vs.set i w) i (by simpa using h)]
    simp [List.take_set_of_le, List.drop_set_of_lt]
  rw [wordsBytes_split' vs i h, List.append_assoc]
  iintro H
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ d).1 $$ H
  ihave ⟨H2, H3⟩ := (bytesQ_append _ _ _).1 $$ H2
  rw [hl, ← ptsN_eq_bytes]
  iframe H2
  iintro %w H2
  rw [hs w, List.append_assoc]
  iapply (bytesQ_append _ _ d).2
  iframe H1
  rw [hl]
  iapply (bytesQ_append _ _ _).2
  rw [ptsN_eq_bytes]
  iframe
  rw [show (bytesOf 8 w).length = 8 by simp [bytesOf_length],
    show (bytesOf 8 vs[i]).length = 8 by simp [bytesOf_length]]; iexact H3

/-- Element `i` of a byte array of naturals, for update. -/
theorem bytes8_upd {dq : DFrac} {p : Perm} (l : List Nat) (i : Nat) (d : Addr) (h : i < l.length) :
    bytesQ d dq p (l.map (BitVec.ofNat 8)) ⊢ (d + BitVec.ofNat 64 i) ↦ₘ{dq} ⟨p, BitVec.ofNat 8 (l.getD i 0)⟩ ∗
      (∀ b : Nat, (d + BitVec.ofNat 64 i) ↦ₘ{dq} ⟨p, BitVec.ofNat 8 b⟩ -∗ bytesQ d dq p ((l.set i b).map (BitVec.ofNat 8))) := by
  iintro H
  ihave ⟨Hk, Hw⟩ := bytesQ_write _ i d (by simp; omega) $$ H
  rw [getD_map8]
  iframe Hk
  iintro %b Hk
  rw [← map8_set]
  iapply Hw $$ Hk

omit G in
theorem vInv_set {pb pb' spb : Nat} {pk spk : List Nat} {pa spa : List (BitVec 64)} {k kind : Nat} {a : BitVec 64}
    (h : vInv pb pk pa spb spk spa) (hkd : kind < 256) (hloc : kind = P_LOCAL → a.toNat < 2 ^ 16)
    (hpb : pb' < 2 ^ 31) : vInv pb' (pk.set k kind) (pa.set k a) spb spk spa := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
  refine ⟨by simp [a1], by simp [a2], a3, a4, hpb, a6, ?_, a8, ?_, a10⟩
  · intro t ht
    rcases List.mem_or_eq_of_mem_set ht with h | h
    · exact a7 t h
    · omega
  · intro k' hk'
    by_cases e : k' = k
    · subst e
      by_cases hl : k' < pk.length
      · simp [List.getD_eq_getElem?_getD, hl] at hk'
        have hl' : k' < pa.length := by omega
        simp [List.getD_eq_getElem?_getD, hl']; exact hloc hk'
      · have hl' : ¬ k' < pa.length := by omega
        simp [List.getD_eq_getElem?_getD, hl] at hk'
        simp [List.getD_eq_getElem?_getD, hl'] at hk' ⊢
    · have e1 : (pk.set k kind).getD k' 0 = pk.getD k' 0 := by
        simp [List.getD_eq_getElem?_getD, Ne.symm e]
      have e2 : (pa.set k a).getD k' 0 = pa.getD k' 0 := by
        simp [List.getD_eq_getElem?_getD, Ne.symm e]
      rw [e1] at hk'; rw [e2]; exact a9 k' hk'

/-- The `virt` byte. -/
theorem jVirt_virt {j : Addr} {v : Bool} {pb spb : Nat} {pk spk : List Nat} {pa spa : List (BitVec 64)} :
    jVirt j v pb pk pa spb spk spa ⊢ ptsN (j + 345#64) (.own 1) rwPerm 1 (if v then 1 else 0) ∗
      (ptsN (j + 345#64) (.own 1) rwPerm 1 (if v then 1 else 0) -∗ jVirt j v pb pk pa spb spk spa) := by
  unfold jVirt
  iintro ⟨%ppk, %ppa, %hv, H1, H⟩
  iframe H1
  iintro H1
  iexists ppk; iexists ppa
  iframe H1 H; ipureintro; exact hv

/-- `set_pending(j, k, kind, a)`: the fields it touches. -/
theorem jVirt_setp (j : Addr) {v : Bool} {pb spb : Nat} {pk spk : List Nat} {pa spa : List (BitVec 64)}
    (k kind : Nat) (a : BitVec 64) (hk : k < pk.length) (hkd : kind < 256)
    (hloc : kind = P_LOCAL → a.toNat < 2 ^ 16) :
    jVirt j v pb pk pa spb spk spa ⊢ ∃ ppk ppa : Addr, ∃ b0 : Byte, ∃ w0 : BitVec 64,
      ⌜ppa.toNat % 8 = 0 ∧ pb < 2 ^ 31⌝ ∗
      ptsN (j + 352#64) (.own 1) rwPerm 8 ppk ∗ (ppk + BitVec.ofNat 64 k) ↦ₘ{.own 1} ⟨rwPerm, b0⟩ ∗
      ptsN (j + 360#64) (.own 1) rwPerm 8 ppa ∗ ptsN (ppa + BitVec.ofNat 64 (8 * k)) (.own 1) rwPerm 8 w0 ∗
      ptsN (j + 348#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 pb) ∗
      (∀ pb' : Nat, ⌜pb' < 2 ^ 31⌝ -∗ ptsN (j + 352#64) (.own 1) rwPerm 8 ppk -∗
        (ppk + BitVec.ofNat 64 k) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 kind⟩ -∗
        ptsN (j + 360#64) (.own 1) rwPerm 8 ppa -∗ ptsN (ppa + BitVec.ofNat 64 (8 * k)) (.own 1) rwPerm 8 a -∗
        ptsN (j + 348#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 pb') -∗
        jVirt j v pb' (pk.set k kind) (pa.set k a) spb spk spa) := by
  unfold jVirt mblock
  iintro ⟨%ppk, %ppa, %hv, Hvb, Hpb, Hpk, Hpa, ⟨%hm1, K1, K2, Kb⟩, ⟨%hm2, A1, A2, Ab⟩, Hsp⟩
  have hka : k < pa.length := by rw [hv.1]; exact hk
  ihave ⟨Hk, Kw⟩ := bytes8_upd pk k ppk hk $$ Kb
  ihave ⟨Ha, Aw⟩ := words_upd pa k ppa hka $$ Ab
  iexists ppk; iexists ppa; iexists _; iexists _
  isplitr; · ipureintro; exact ⟨by omega, hv.2.2.2.2.1⟩
  iframe Hpk Hk Hpa Ha Hpb
  iintro %pb' %hpb Hpk Hk Hpa Ha Hpb
  ihave Kb := Kw $$ %kind Hk
  ihave Ab := Aw $$ %a Ha
  iexists ppk; iexists ppa
  isplitr; · ipureintro; exact vInv_set hv hkd hloc hpb
  iframe Hvb Hpb Hpk Hpa Hsp
  isplitl [K1 K2 Kb]
  · simp only [List.length_set]; iframe K1 K2 Kb; ipureintro; simpa using hm1
  · simp only [List.length_set]; iframe A1 A2 Ab; ipureintro; simpa [wordsBytes_len] using hm2

/-- The parts of `struct J` that the emitters touch. -/
def jCore (j : Addr) (s : JS) : IP :=
  iprop(jBuf j s.buf ∗ jFailed j s.failed ∗ jGuards j s.guards s.nguardsTotal ∗ jTypes j s.stype s.ssrc s.ltype ∗
    jVirt j s.virt s.pb s.pkind s.parg s.spb s.spk s.spa)

/-- The return continuation of an emitter that leaves the state `s`, with `n` stack slots. -/
abbrev jKs (x f : Nat → BitVec 64) (os : OS) (n : Nat) (s : JS) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - BitVec.ofNat 64 (8 * n)) n -∗ osIs os -∗
    stdStreams os -∗ errno -∗ allocInv -∗ jCore (x 10) s -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

/-- The return continuation of an emitter that implements `m`. -/
abbrev jK (x f : Nat → BitVec 64) (os : OS) (n : Nat) (m : JM Unit) (i : JIn) (s : JS) (Φ : Byte → IP) : IP :=
  jKs x f os n (exec m i s).2 Φ

end SafeJIT.Jit
