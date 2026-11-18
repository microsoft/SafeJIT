/-
`gen_binop`: the type update of `store_stack` (`j->stype[k] = T; j->ssrc[k] = -1`).
-/
import SafeJITX86.Jit.XhGenBinopK

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] {E : CoPset} {Φ : Byte → IP}

theorem xgbo_i32_len : ∀ ws : List (BitVec 32), (xjI32 ws).length = 4 * ws.length
  | [] => by simp [xjI32]
  | v :: ws => by rw [xga_i32_cons, List.length_append, xgbo_i32_len ws]; simp; omega

theorem xgbo_mb {p : Addr} {n : Nat} {bs : List Byte}
    (h : p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat + n < 2 ^ 64) (hl : bs.length = n) :
    ptsN (p - 16) (.own 1) rwPerm 8 (BitVec.ofNat _ n) ∗ mpad p n ∗ bytesAt p rwPerm bs ⊢
      mblock p n bs := by
  unfold mblock
  iintro ⟨H1, H2, H3⟩
  iframe
  ipureintro; exact ⟨h.1, h.2.1, h.2.2, hl⟩

theorem xgbo_tset {j ps pq pl : Addr} {st : List Nat} {ss : List Int} {lt : List Nat} {k T : Nat}
    (hinv : xjTyInv st ss lt) (hT : T < 256)
    (hms : ps.toNat % 16 = 0 ∧ 16 ≤ ps.toNat ∧ ps.toNat + st.length < 2 ^ 64)
    (hmq : pq.toNat % 16 = 0 ∧ 16 ≤ pq.toNat ∧ pq.toNat + 4 * ss.length < 2 ^ 64) :
    ptsN (j + 320#64) (.own 1) rwPerm 8 ps ∗ ptsN (j + 328#64) (.own 1) rwPerm 8 pq ∗
      ptsN (j + 336#64) (.own 1) rwPerm 8 pl ∗
      ptsN (ps - 16) (.own 1) rwPerm 8 (BitVec.ofNat _ st.length) ∗ mpad ps st.length ∗
      bytesAt ps rwPerm ((st.map (BitVec.ofNat 8)).set k (BitVec.ofNat 8 T)) ∗
      ptsN (pq - 16) (.own 1) rwPerm 8 (BitVec.ofNat _ (4 * ss.length)) ∗ mpad pq (4 * ss.length) ∗
      bytesAt pq rwPerm (xjI32 ((ss.map (BitVec.ofInt 32)).set k 4294967295#32)) ∗
      mblock pl lt.length (lt.map (BitVec.ofNat 8)) ⊢
    xjTypes j (st.set k T) (ss.set k (-1)) lt := by
  obtain ⟨hTsl, hTst, hTl1, hTlt, hT1, hT2, hT3⟩ := hinv
  have hT1' : ∀ t ∈ st.set k T, t < 256 := by
    intro t ht
    rcases List.mem_or_eq_of_mem_set ht with h | h
    · exact hT1 t h
    · omega
  have hT3' : ∀ v ∈ ss.set k (-1), -1 ≤ v ∧ v < lt.length := by
    intro v hv
    rcases List.mem_or_eq_of_mem_set hv with h | h
    · exact hT3 v h
    · omega
  have hst' : (st.set k T).map (BitVec.ofNat 8) = (st.map (BitVec.ofNat 8)).set k (BitVec.ofNat 8 T) := by
    rw [List.map_set]
  have hsr' : (ss.set k (-1)).map (BitVec.ofInt 32) = (ss.map (BitVec.ofInt 32)).set k 4294967295#32 := by
    rw [List.map_set]; rfl
  unfold xjTypes
  rw [hst', hsr', List.length_set, List.length_set]
  iintro ⟨Pps, Ppq, Ppl, Ms1, Ms2, Ms, Mq1, Mq2, Mq, Ml⟩
  iexists ps, pq, pl
  isplitr
  · ipureintro
    exact ⟨by simp [hTsl], by simp [hTst], hTl1, hTlt, hT1', hT2, hT3'⟩
  iframe Pps; iframe Ppq; iframe Ppl; iframe Ml
  isplitl [Ms1 Ms2 Ms]
  · iapply (xgbo_mb hms (by simp)); iframe
  · iapply (xgbo_mb hmq (by rw [xgbo_i32_len]; simp)); iframe

theorem xgbo_topen {j pmp : Addr} {s : Jit.JS} {k T : Nat} (hk : k < s.stype.length) (hT : T < 256) :
    xjSt j pmp s ⊢ ∃ (ps pq : Addr) (b : BitVec (8 * 1)) (w : BitVec 32), ⌜k < 2 ^ 28⌝ ∗
      ptsN (j + 320#64) (.own 1) rwPerm 8 ps ∗ ptsN (j + 328#64) (.own 1) rwPerm 8 pq ∗
      bytesAt (ps + BitVec.ofNat 64 k) rwPerm (bytesOf 1 b) ∗
      bytesAt (pq + BitVec.ofNat 64 (4 * k)) rwPerm (bytesOf 4 w) ∗
      (ptsN (j + 320#64) (.own 1) rwPerm 8 ps -∗ ptsN (j + 328#64) (.own 1) rwPerm 8 pq -∗
        bytesAt (ps + BitVec.ofNat 64 k) rwPerm (bytesOf 1 (BitVec.ofNat 8 T)) -∗
        bytesAt (pq + BitVec.ofNat 64 (4 * k)) rwPerm (bytesOf 4 (4294967295#32 : BitVec 32)) -∗
        xjSt j pmp { s with stype := s.stype.set k T, ssrc := s.ssrc.set k (-1) }) := by
  iintro HS
  ihave ⟨HT, Hback⟩ := xga_xjT $$ HS
  unfold xjTypes
  icases HT with ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩
  unfold mblock
  icases Ms with ⟨%hms, Ms1, Ms2, Ms⟩
  icases Mq with ⟨%hmq, Mq1, Mq2, Mq⟩
  have ht := xgbo_tset (j := j) (ps := ps) (pq := pq) (pl := pl) (st := s.stype) (ss := s.ssrc)
    (lt := s.ltype) (k := k) (T := T) hinv hT ⟨hms.1, hms.2.1, hms.2.2.1⟩ ⟨hmq.1, hmq.2.1, hmq.2.2.1⟩
  unfold xjTypes mblock at ht
  obtain ⟨hTsl, hTst, hTl1, hTlt, hT1, hT2, hT3⟩ := hinv
  ihave ⟨Bk, Kb⟩ := xga_byte_at _ k ps (by simp; omega) $$ Ms
  ihave ⟨Wk, Kw⟩ := xga_word_at _ k pq (by simp; omega) $$ Mq
  iexists ps, pq, _, _
  isplitr; · ipureintro; omega
  iframe Pps; iframe Ppq; iframe Bk; iframe Wk
  iintro Pps Ppq Bk Wk
  ihave Ms := Kb $$ %(BitVec.ofNat 8 T) Bk
  ihave Mq := Kw $$ %(4294967295#32) Wk
  iapply Hback
  iapply ht
  iframe

/-- The five type-update sites: `(start, type, rsp adjustment, end)`; the first stores `bpl`. -/
def xgboTy (f : Regs) (a : BitVec 64) (T dl : Nat) (e : BitVec 64) : Prop :=
  (a = 0x40a4f3#64 ∧ dl = 0 ∧ e = 0x40a50d#64 ∧ (f .GPR)[5]!.setWidth 8 = BitVec.ofNat 8 T) ∨
  (a = 0x40a5e0#64 ∧ T = 2 ∧ dl = 32 ∧ e = 0x40a5ff#64) ∨
  (a = 0x40a7ca#64 ∧ T = 1 ∧ dl = 0 ∧ e = 0x40a7e5#64) ∨
  (a = 0x40aebb#64 ∧ T = 3 ∧ dl = 0 ∧ e = 0x40aed6#64) ∨
  (a = 0x40b102#64 ∧ T = 3 ∧ dl = 32 ∧ e = 0x40b121#64)

set_option linter.unusedVariables false in
set_option maxHeartbeats 8000000 in
theorem xgbo_ty {f : Regs} {j pmp : Addr} {a e : BitVec 64} {T dl k : Nat} {s : Jit.JS}
    (hcfg : Cfg f) (hrip : f .RIP = a) (ha : xgboTy f a T dl e) (h3 : (f .GPR)[3]! = j)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 k) (hk : k < s.stype.length) (hT : T < 256) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ xjSt j pmp s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = e ∧ (f' .GPR)[4]! = (f .GPR)[4]! + BitVec.ofNat 64 dl ∧
          ∀ i, i ≠ 0 → i ≠ 4 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        xjSt j pmp { s with stype := s.stype.set k T, ssrc := s.ssrc.set k (-1) } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc HS K
  ihave ⟨%ps, %pq, %b0, %w0, %hk28, Pps, Ppq, Bk, Wk, Hback⟩ := xgbo_topen (pmp := pmp) (T := T) hk hT $$ HS
  have hsh : BitVec.ofNat 64 k <<< 2#2 = BitVec.ofNat 64 (4 * k) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  rw [ptsN_eq_bytes 8 (j + 320#64) ps, ptsN_eq_bytes 8 (j + 328#64) pq]
  rcases ha with ⟨rfl, rfl, rfl, h5⟩ | ⟨rfl, hTv, rfl, rfl⟩ | ⟨rfl, hTv, rfl, rfl⟩ | ⟨rfl, hTv, rfl, rfl⟩ |
    ⟨rfl, hTv, rfl, rfl⟩
  all_goals (try rw [hG] at h5)
  · xstep Hc with Pps (v := ps)
    all_goals try (rw [h3])
    all_goals try mside
    xstep Hc with Bk writes (bytesOf 1 (BitVec.ofNat 8 T))
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h12])
    all_goals try (rw [h5])
    all_goals try mside
    all_goals try pside
    xstep Hc with Ppq (v := pq)
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h3])
    all_goals try mside
    obtain ⟨wm, hwm⟩ : ∃ v : BitVec 32, v = 4294967295#32 := ⟨_, rfl⟩
    xstep Hc with Wk writes (bytesOf 4 wm)
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h12, hsh])
    all_goals try (rw [bytesOf_length]; exact writes_store _)
    all_goals try (subst hwm; exact hdat.store (by simp) (by decide) _)
    all_goals try pside
    subst hwm
    have q4 : (f .GPR)[4]! = G0[4]! + BitVec.ofNat 64 0 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; simp
    have hq : ∀ i, i ≠ 0 → i ≠ 4 → (f .GPR)[i]! = G0[i]! := by
      intro i h0 h4; rw [hgpr]
      simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4)]
    iapply K $$ %f %⟨hcfg, hrip, q4, hq⟩
    iapply Hback $$ Pps Ppq Bk Wk
  · xstep Hc with Pps (v := ps)
    all_goals try (rw [h3])
    all_goals try mside
    xstep Hc
    xstep Hc with Bk writes (bytesOf 1 (BitVec.ofNat 8 T))
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h12])
    all_goals try (rw [hTv])
    all_goals try mside
    all_goals try pside
    xstep Hc with Ppq (v := pq)
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h3])
    all_goals try mside
    obtain ⟨wm, hwm⟩ : ∃ v : BitVec 32, v = 4294967295#32 := ⟨_, rfl⟩
    xstep Hc with Wk writes (bytesOf 4 wm)
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h12, hsh])
    all_goals try (rw [bytesOf_length]; exact writes_store _)
    all_goals try (subst hwm; exact hdat.store (by simp) (by decide) _)
    all_goals try pside
    subst hwm
    have q4 : (f .GPR)[4]! = G0[4]! + BitVec.ofNat 64 32 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have hq : ∀ i, i ≠ 0 → i ≠ 4 → (f .GPR)[i]! = G0[i]! := by
      intro i h0 h4; rw [hgpr]
      simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4)]
    iapply K $$ %f %⟨hcfg, hrip, q4, hq⟩
    iapply Hback $$ Pps Ppq Bk Wk
  · xstep Hc with Pps (v := ps)
    all_goals try (rw [h3])
    all_goals try mside
    xstep Hc with Bk writes (bytesOf 1 (BitVec.ofNat 8 T))
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h12])
    all_goals try (rw [hTv])
    all_goals try mside
    all_goals try pside
    xstep Hc with Ppq (v := pq)
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h3])
    all_goals try mside
    obtain ⟨wm, hwm⟩ : ∃ v : BitVec 32, v = 4294967295#32 := ⟨_, rfl⟩
    xstep Hc with Wk writes (bytesOf 4 wm)
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h12, hsh])
    all_goals try (rw [bytesOf_length]; exact writes_store _)
    all_goals try (subst hwm; exact hdat.store (by simp) (by decide) _)
    all_goals try pside
    subst hwm
    have q4 : (f .GPR)[4]! = G0[4]! + BitVec.ofNat 64 0 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; simp
    have hq : ∀ i, i ≠ 0 → i ≠ 4 → (f .GPR)[i]! = G0[i]! := by
      intro i h0 h4; rw [hgpr]
      simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4)]
    iapply K $$ %f %⟨hcfg, hrip, q4, hq⟩
    iapply Hback $$ Pps Ppq Bk Wk
  · xstep Hc with Pps (v := ps)
    all_goals try (rw [h3])
    all_goals try mside
    xstep Hc with Bk writes (bytesOf 1 (BitVec.ofNat 8 T))
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h12])
    all_goals try (rw [hTv])
    all_goals try mside
    all_goals try pside
    xstep Hc with Ppq (v := pq)
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h3])
    all_goals try mside
    obtain ⟨wm, hwm⟩ : ∃ v : BitVec 32, v = 4294967295#32 := ⟨_, rfl⟩
    xstep Hc with Wk writes (bytesOf 4 wm)
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h12, hsh])
    all_goals try (rw [bytesOf_length]; exact writes_store _)
    all_goals try (subst hwm; exact hdat.store (by simp) (by decide) _)
    all_goals try pside
    subst hwm
    have q4 : (f .GPR)[4]! = G0[4]! + BitVec.ofNat 64 0 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; simp
    have hq : ∀ i, i ≠ 0 → i ≠ 4 → (f .GPR)[i]! = G0[i]! := by
      intro i h0 h4; rw [hgpr]
      simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4)]
    iapply K $$ %f %⟨hcfg, hrip, q4, hq⟩
    iapply Hback $$ Pps Ppq Bk Wk
  · xstep Hc with Pps (v := ps)
    all_goals try (rw [h3])
    all_goals try mside
    xstep Hc
    xstep Hc with Bk writes (bytesOf 1 (BitVec.ofNat 8 T))
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h12])
    all_goals try (rw [hTv])
    all_goals try mside
    all_goals try pside
    xstep Hc with Ppq (v := pq)
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h3])
    all_goals try mside
    obtain ⟨wm, hwm⟩ : ∃ v : BitVec 32, v = 4294967295#32 := ⟨_, rfl⟩
    xstep Hc with Wk writes (bytesOf 4 wm)
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h12, hsh])
    all_goals try (rw [bytesOf_length]; exact writes_store _)
    all_goals try (subst hwm; exact hdat.store (by simp) (by decide) _)
    all_goals try pside
    subst hwm
    have q4 : (f .GPR)[4]! = G0[4]! + BitVec.ofNat 64 32 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have hq : ∀ i, i ≠ 0 → i ≠ 4 → (f .GPR)[i]! = G0[i]! := by
      intro i h0 h4; rw [hgpr]
      simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4)]
    iapply K $$ %f %⟨hcfg, hrip, q4, hq⟩
    iapply Hback $$ Pps Ppq Bk Wk

end SafeJIT.X86.Sep
