import SafeJIT.RV.Jit.GOps

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [GDeps]

omit G in
theorem tyInv_getLocal {st : List Nat} {ss : List Int} {lt : List Nat} {l d : Nat} (h : tyInv st ss lt)
    (hl : l < lt.length) : tyInv (st.set d (lt.getD l 0)) (ss.set d (l : Int)) lt := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨by simp [h1], by simp [h2], h3, h4, ?_, h6, ?_⟩
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | hx
    · exact h5 x hx
    · subst hx; exact h6 _ (by simp [List.getD_eq_getElem?_getD, hl])
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | hx
    · exact h7 x hx
    · subst hx; omega

/-- `stype[d] = ltype[l]; ssrc[d] = l`, in the order the code accesses them. -/
theorem ty_getLocal (j : Addr) {st : List Nat} {ss : List Int} {lt : List Nat} (l d : Nat)
    (hl : l < lt.length) (hd : d < st.length) :
    jTypes j st ss lt ⊢ ∃ ps pq pl : Addr, ⌜pq.toNat % 4 = 0⌝ ∗
      ptsN (j + 320#64) (.own 1) rwPerm 8 ps ∗ ptsN (j + 328#64) (.own 1) rwPerm 8 pq ∗
      ptsN (j + 336#64) (.own 1) rwPerm 8 pl ∗
      (pl + BitVec.ofNat 64 l) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 (lt.getD l 0)⟩ ∗
      ((pl + BitVec.ofNat 64 l) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 (lt.getD l 0)⟩ -∗
        ∃ b0 : Byte, (ps + BitVec.ofNat 64 d) ↦ₘ{.own 1} ⟨rwPerm, b0⟩ ∗
        ((ps + BitVec.ofNat 64 d) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 (lt.getD l 0)⟩ -∗
          ∃ w0 : W, ptsN (pq + BitVec.ofNat 64 (4 * d)) (.own 1) rwPerm 4 w0 ∗
          (ptsN (pq + BitVec.ofNat 64 (4 * d)) (.own 1) rwPerm 4 (BitVec.ofInt 32 (l : Int)) -∗
            ptsN (j + 320#64) (.own 1) rwPerm 8 ps -∗ ptsN (j + 328#64) (.own 1) rwPerm 8 pq -∗
            ptsN (j + 336#64) (.own 1) rwPerm 8 pl -∗
            jTypes j (st.set d (lt.getD l 0)) (ss.set d (l : Int)) lt))) := by
  unfold jTypes
  iintro ⟨%ps, %pq, %pl, %hinv, Hps, Hpq, Hpl, Ms, Mq, Ml⟩
  have hinv' := tyInv_getLocal (d := d) hinv hl
  have hkd : d < ss.length := by rw [hinv.1]; exact hd
  unfold mblock
  icases Ms with ⟨%hm, M1, M2, Hb⟩
  icases Mq with ⟨%hmq, Q1, Q2, Hq⟩
  icases Ml with ⟨%hml, L1, L2, Hlb⟩
  iexists ps; iexists pq; iexists pl
  isplitr; · ipureintro; have := hmq.1; omega
  iframe Hps Hpq Hpl
  ihave ⟨Ha, Wa⟩ := bytesQ_read _ l pl (by simp; omega) $$ Hlb
  rw [getD_map8]
  iframe Ha
  iintro Ha
  ihave Hlb := Wa $$ Ha
  ihave ⟨Hb', Wb⟩ := bytesQ_write _ d ps (by simp; omega) $$ Hb
  iexists _; iframe Hb'
  iintro Hb'
  ihave Hb := Wb $$ %(BitVec.ofNat 8 (lt.getD l 0)) Hb'
  ihave ⟨Hwb, Hqb⟩ := code_upd (ss.map (BitVec.ofInt 32)) [] pq d (by simpa using hkd) $$ [Hq]
  · rw [List.append_nil]; iexact Hq
  iexists _; iframe Hwb
  iintro Hwb Hps Hpq Hpl
  ihave Hq := Hqb $$ %(BitVec.ofInt 32 (l : Int)) Hwb
  iexists ps; iexists pq; iexists pl
  iframe Hps Hpq Hpl
  isplitr; · ipureintro; exact hinv'
  isplitl [M1 M2 Hb]
  · isplitr; · ipureintro; simpa using hm
    simp only [List.length_set]; iframe M1 M2
    rw [map8_set]; iexact Hb
  isplitl [Q1 Q2 Hq]
  · isplitr; · ipureintro; simpa [codeBytes_length] using hmq
    simp only [List.length_set]; iframe Q1 Q2
    rw [List.append_nil, ← List.map_set]
    iexact Hq
  isplitr; · ipureintro; exact hml
  iframe L1 L2 Hlb

/-- `gen_get_local(j, l, d)`. -/
def genGetLocal (l : Nat) (d : Int) : JM Unit := do
  setPending d P_LOCAL (BitVec.ofNat 64 l)
  modify fun s => { s with stype := s.stype.set d.toNat (s.ltype.getD l 0),
                           ssrc := s.ssrc.set d.toNat l }

set_option maxHeartbeats 16000000 in
theorem w_getLocal {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {l d : Nat}
    (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 l)
    (h12 : y 12 = BitVec.ofNat 64 d) (hll : l < s.ltype.length) (hl16 : l < 65536)
    (hds : d < s.stype.length) (hd : e.i.fc.nlocals + d < 2 ^ 20) :
    ⊢ GSpec e Φ n &gen_get_local#64 y f s (genGetLocal l (d : Int)) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ HW K
  have hpmr := e.hpm
  have hj := e.hj
  unfold genGetLocal setPending
  simp only [exec_bind, exec_modify, Int.toNat_natCast, Int.ofNat_lt]
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  have hTL0 : TL e.i s := hTL
  have hkp : d < s.pkind.length := by have := hTL0.1; have := hTL0.2.2.2.1; omega
  ihave ⟨%ppk, %ppa, %b0, %w0', %⟨hppa, hpb⟩, Hppk, Hk, Hppa, Hw0, Hpb, HVcl⟩ :=
    jVirt_setp e.j d P_LOCAL (BitVec.ofNat 64 l) hkp (by decide) (fun _ => by simp; omega) $$ HV
  have q12 : y 12 = BitVec.ofNat 64 d := h12
  have q11 : y 11 = BitVec.ofNat 64 l := h11
  have q10 : y 10 = e.j ∧ True := ⟨hc.r10, trivial⟩
  rw [← hc.r10] at hj ⊢
  rinit y
  sl_step Hc with Hppk
  all_goals try (have := e.hj; (try rfacts); bv_omega)
  sl_steps Hc
  sl_step Hc with Hk
  all_goals try (rfacts; done)
  try rw [show BitVec.extractLsb' 0 8 (y 0 + 2#64) = 2#8 by rw [hc.r0]; rfl]
  sl_step Hc with Hppa
  all_goals try (have := e.hj; (try rfacts); bv_omega)
  sl_step Hc with Hpb
  all_goals try (have := e.hj; (try rfacts); bv_omega)
  sl_steps Hc
  sl_step Hc with Hw0
  all_goals try (rfacts; rw [shl3']; done)
  all_goals try (rfacts; rw [shl3']; bv_omega)
  sl_step Hc
  sl_regs z2 hz2
  rcarry hz2
  have e1 : y 1 = z2 1 := (hclT 1 (by decide)).symm
  rw [q12, slt_sext_ofNat (by omega) hpb]
  unfold P_LOCAL
  sl_cases hb2
  · have hge : ¬ d < s.pb := by simp at hb2; omega
    rw [q11]
    ihave HV := HVcl $$ %s.pb %hpb Hppk Hk Hppa Hw0 Hpb
    ihave ⟨%ps, %pq, %pl, %hpq, Hps, Hpq, Hpl, Ha, Hcl⟩ := ty_getLocal (y 10) l d hll hds $$ HT
    sl_step Hc with Hpl
    all_goals try (have := e.hj; (try rfacts); bv_omega)
    sl_step Hc with Hps
    all_goals try (have := e.hj; (try rfacts); bv_omega)
    sl_steps Hc
    sl_step Hc with Ha
    all_goals try (rfacts; bv_omega)
    ihave ⟨%b0, Hb, Hcl⟩ := Hcl $$ Ha
    sl_steps Hc
    sl_step Hc with Hb
    all_goals try (rfacts; bv_omega)
    ihave ⟨%w4, Hw, Hcl⟩ := Hcl $$ Hb
    sl_step Hc with Hpq
    all_goals try (have := e.hj; (try rfacts); bv_omega)
    sl_steps Hc
    sl_step Hc with Hw
    all_goals try (rfacts; rw [shl2]; done)
    all_goals try (rfacts; rw [shl2]; bv_omega)
    all_goals try (rfacts; bv_omega)
    rw [h11, ex32, show BitVec.ofNat 32 l = BitVec.ofInt 32 (l : Int) by rw [BitVec.ofInt_natCast]]
    ihave HT := Hcl $$ Hw Hps Hpq Hpl
    sl_step Hc
    sl_regs z3 hz3
    rcarry hz3
    rw [← e1]
    iapply K $$ %z3 %⟨by rret, trivial⟩
    rw [q10.1]
    iapply gW_close
    unfold gR jCore
    simp only [if_neg hge, P_LOCAL]
    iframe Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB Hs
    ipureintro; unfold TL at hTL0 ⊢; simp only [List.length_set]; exact hTL0
  · have hlt : d < s.pb := by simp at hb2; omega
    sl_step Hc with Hpb
    all_goals try (have := e.hj; (try rfacts); bv_omega)
    rw [h12, ex32]
    rw [q11]
    ihave HV := HVcl $$ %d %(by omega) Hppk Hk Hppa Hw0 Hpb
    ihave ⟨%ps, %pq, %pl, %hpq, Hps, Hpq, Hpl, Ha, Hcl⟩ := ty_getLocal (y 10) l d hll hds $$ HT
    sl_step Hc with Hpl
    all_goals try (have := e.hj; (try rfacts); bv_omega)
    sl_step Hc with Hps
    all_goals try (have := e.hj; (try rfacts); bv_omega)
    sl_steps Hc
    sl_step Hc with Ha
    all_goals try (rfacts; bv_omega)
    ihave ⟨%b0, Hb, Hcl⟩ := Hcl $$ Ha
    sl_steps Hc
    sl_step Hc with Hb
    all_goals try (rfacts; bv_omega)
    ihave ⟨%w4, Hw, Hcl⟩ := Hcl $$ Hb
    sl_step Hc with Hpq
    all_goals try (have := e.hj; (try rfacts); bv_omega)
    sl_steps Hc
    sl_step Hc with Hw
    all_goals try (rfacts; rw [shl2]; done)
    all_goals try (rfacts; rw [shl2]; bv_omega)
    all_goals try (rfacts; bv_omega)
    rw [h11, ex32, show BitVec.ofNat 32 l = BitVec.ofInt 32 (l : Int) by rw [BitVec.ofInt_natCast]]
    ihave HT := Hcl $$ Hw Hps Hpq Hpl
    sl_step Hc
    sl_regs z3 hz3
    rcarry hz3
    rw [← e1]
    iapply K $$ %z3 %⟨by rret, trivial⟩
    rw [q10.1]
    iapply gW_close
    unfold gR jCore
    simp only [if_pos hlt, P_LOCAL]
    iframe Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB Hs
    ipureintro; unfold TL at hTL0 ⊢; simp only [List.length_set]; exact hTL0

end SafeJIT.Jit
