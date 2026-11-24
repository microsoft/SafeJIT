import SafeJIT.X86.Sep.SetElemTail
import SafeJIT.X86.Sep.Intf.Realloc

set_option linter.unusedSectionVars false
/-! `rt_set_elem`'s growth path: the capacity-doubling loop at `0x407d58`, `realloc` and the
out-of-memory exit, then the fill. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem se_w32 (a : Nat) : BitVec.setWidth 32 (BitVec.ofNat 64 a) = BitVec.ofNat 32 a := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mod_mod_of_dvd]

theorem se_dbl2 (c : Nat) (h : 2 * c < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 c + BitVec.ofNat 32 c) = BitVec.ofNat 64 (2 * c) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

theorem se_vset2 {G : Vector (BitVec 64) 16} {i : Nat} {x y : BitVec 64} (hi : i < 16) :
    (G.set! i x).set! i y = G.set! i y := by
  ext j hj; by_cases e : i = j
  · subst e; simp [hi]
  · simp [e]

variable [G : EngineGS]

set_option maxHeartbeats 4000000 in
/-- The capacity-doubling loop of `rt_set_elem` (`0x407d58`). -/
theorem se_dbl {E : CoPset} {Φ : Byte → IP} {Gq : Vector (BitVec 64) 16} (i : Nat) (hi : i ≤ 99999999)
    (h12 : Gq[12]! = BitVec.ofNat 64 i) :
    ∀ (n c : Nat) (f : Regs), i + 1 - c ≤ n → 0 < c → c ≤ i → Cfg f → f .RIP = 0x407d58#64 →
      f .GPR = Gq.set! 13 (BitVec.ofNat 64 c) →
      ⊢ codeAt 0x407c50#64 seElCode -∗
        (∀ f' c', ⌜i < c' ∧ c' ≤ 2 * i ∧ Cfg f' ∧ f' .RIP = 0x407d60#64 ∧
          f' .GPR = Gq.set! 13 (BitVec.ofNat 64 c')⌝ -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}
  | 0, c, f, hn, _, hci, _, _, _ => absurd hn (by omega)
  | n + 1, c, f, hn, hc, hci, hcfg, hrip, hgpr => by
    iintro #Hc K
    have q13 : gpr32 f 13 = BitVec.ofNat 32 c := by
      rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact se_w32 c
    have g12 : (Gq.set! 13 (BitVec.ofNat 64 c))[12]! = BitVec.ofNat 64 i := by
      simp (disch := decide) only [vector_set!_getElem!_ne]; exact h12
    generalize hG : Gq.set! 13 (BitVec.ofNat 64 c) = Gc at hgpr g12
    xstep Hc
    simp only [q13, se_dbl2 c (by omega)] at hgpr
    have hg2 : f .GPR = Gq.set! 13 (BitVec.ofNat 64 (2 * c)) := by
      rw [hgpr, ← hG, se_vset2 (by decide)]
    have q13' : gpr32 f 13 = BitVec.ofNat 32 (2 * c) := by
      rw [gpr32, hg2]; simp (disch := decide) only [vector_set!_getElem!_self]; exact se_w32 _
    have q12' : gpr32 f 12 = BitVec.ofNat 32 i := by
      rw [gpr32, hg2]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h12]; exact se_w32 _
    clear hgpr
    generalize hF1 : f .GPR = F1 at hg2
    have hgpr := hF1
    xstep Hc
    xstep Hc
    simp only [q13', q12'] at hrip
    by_cases hb : 2 * c ≤ i
    · rw [if_pos ((se_cf i (2 * c) (by omega) (by omega)).2 hb)] at hrip
      iapply (se_dbl i hi h12 n (2 * c) f (by omega) (by omega) hb hcfg hrip (hgpr.trans hg2)) $$ Hc K
    · rw [if_neg (fun h => hb ((se_cf i (2 * c) (by omega) (by omega)).1 h))] at hrip
      iapply K $$ %f %(2 * c) %⟨by omega, by omega, hcfg, hrip, hgpr.trans hg2⟩

/-- `rt_set_elem`'s frame around the `realloc` call: the rest of `to_number`'s words, `realloc`'s
16 words (also `xrealloc.part.0`'s) and the return-address slot with its padding. -/
theorem se_fsplit {sp : Addr} {nj : Nat} (hsl : 8 * seWx nj ≤ sp.toNat) :
    slots (sp - BitVec.ofNat 64 (8 * seWx nj)) (tnWx nj + 2) ⊣⊢
      slots (sp - BitVec.ofNat 64 (8 * seWx nj)) (tnWx nj - 16) ∗
        (slots (sp - 176) 8 ∗ (slots (sp - 112) 8 ∗ slots (sp - 48) 2)) := by
  have ht : 16 ≤ tnWx nj := by unfold tnWx tsWx; omega
  rw [show tnWx nj + 2 = (tnWx nj - 16) + (8 + (8 + 2)) by omega]
  refine (slots_split _ _ ?_).trans (sep_congr .rfl ((slots_split _ _ ?_).trans
    (sep_congr .rfl (slots_split _ _ ?_))))
  · unfold seWx at hsl ⊢; generalize tnWx nj = t at *; bv_omega
  · bv_omega
  · bv_omega

theorem se_nz (c : Nat) (h0 : 0 < c) (h : c < 2 ^ 32) :
    BitVec.ofBool (BitVec.ofNat 32 c == 0) = 0#1 := by
  have : BitVec.ofNat 32 c ≠ 0 := by
    intro e; have := congrArg BitVec.toNat e; simp at this; omega
  have e : (BitVec.ofNat 32 c == 0) = false := by simpa using this
  rw [e]; rfl

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds realloc_spec.Stmt] [SafeJIT.Holds oom_part.Stmt]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x407d4a`: grow the data block past the index `i` (doubling `cap`) with `realloc`, then fill. -/
theorem se_grow {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {p d : Addr} {vs : List (BitVec 64)}
    {rest : List Byte} {cap i : Nat} {os : OS}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hsl : 8 * seWx nj ≤ sp.toNat) (hrip : f .RIP = 0x407d4a#64)
    (hli : vs.length ≤ i) (hci : cap ≤ i) (hc0 : 0 < cap) (hi : i ≤ 99999999)
    (hr : (wordsBytes vs ++ rest).length = 8 * cap)
    (hdm : d.toNat % 16 = 0 ∧ 16 ≤ d.toNat ∧ d.toNat + 8 * cap < 2 ^ 64)
    (h3 : (f .GPR)[3]! = p) (h4 : (f .GPR)[4]! = sp - 40) (h5 : (f .GPR)[5]! = Gr[2]!)
    (h7 : (f .GPR)[7]! = d) (h12 : (f .GPR)[12]! = BitVec.ofNat 64 i)
    (h13 : (f .GPR)[13]! = BitVec.ofNat 64 cap) (h14 : (f .GPR)[14]! = Gr[14]!)
    (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk Gr[2]! -∗ codeAt 0x407c50#64 seElCode -∗
      ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 vs.length) -∗
      ptsN (p + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ anyBytes (p + 12#64) 4 -∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ ptsN (d - 16) (.own 1) rwPerm 8 (BitVec.ofNat 64 (8 * cap)) -∗
      mpad d (8 * cap) -∗ bytesAt d rwPerm (wordsBytes vs ++ rest) -∗ ([∗list] v ∈ vs, valOk v) -∗
      (arrBody p -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ rtWorld) -∗
      osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ seFr sp Gr -∗
      slots (sp - BitVec.ofNat 64 (8 * seWx nj)) (tnWx nj + 2) -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ seElK E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hv #Hc Hal Hacap Hpad Hd Hdh Hdp Hdat Hvs Hcl Hos HS He HA Fr Hs HJ Hra K
  ihave #Ht := rtCtx_text $$ HC
  ihave #HR := rtCtx_rt $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave ⟨A0, A1, A2, B⟩ := (se_fsplit hsl).1 $$ Hs
  have q13 : gpr32 f 13 = BitVec.ofNat 32 cap := by rw [gpr32, h13]; exact se_w32 cap
  generalize hF : f .GPR = F0 at *
  xstep Hc
  xstep Hc
  rw [q13, se_nz cap hc0 (by omega), if_neg (by decide)] at hrip
  xstep Hc
  have hg0 : f .GPR = F0.set! 13 (BitVec.ofNat 64 cap) := by rw [hgpr, se_vset h13 (by decide)]
  iapply (se_dbl (E := E) (Φ := Φ) i hi h12 (i + 1) cap f (by omega) hc0 hci hcfg hrip hg0) $$ Hc
  iintro %f1 %c' %⟨hic', hc'2, hcfg1, hrip1, hg1⟩
  clear hgpr hg0 hrip hcfg
  clear hzf hsf hpf hcf hof hzmm
  have hc'28 : c' < 2 ^ 28 := by omega
  generalize hF1 : f1 .GPR = F1 at *
  have r13 : F1[13]! = BitVec.ofNat 64 c' := by
    rw [hg1]; simp (disch := decide) only [vector_set!_getElem!_self]
  have q13' : gpr32 f1 13 = BitVec.ofNat 32 c' := by rw [gpr32, hF1, r13]; exact se_w32 c'
  xstep Hc
  xstep Hc
  have hsh : BitVec.setWidth 64 (BitVec.ofNat 32 c') <<< (3#8 &&& 63#8) = BitVec.ofNat 64 (8 * c') := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [q13', hsh] at hgpr
  clear hpost4
  ihave ⟨⟨%w0, H0⟩, B1⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 48) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x407d6c#64 := ⟨_, rfl⟩
  have hs48 : (f1 .GPR)[4]! - 8 = sp - 48 := by
    rw [hgpr, hg1]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  have e1 := hgpr
  generalize hG1 : f1 .GPR = G1 at *
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs48])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f1 .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs48]
  have h6c : (f1 .GPR)[6]!.toNat = 8 * c' := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    simp; omega
  have h7c : (f1 .GPR)[7]! = d := by
    rw [hgpr, e1, hg1]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  have M := realloc_spec (E := E) (Φ := Φ) (os := os) (bs := wordsBytes vs ++ rest) (ra := ra1)
    (dq' := .own 1) (pm' := rwPerm) rfl hcfg hrip
  rw [h4c, h6c, h7c, show sp - 48 - 64 = sp - 112 by bv_omega, hr] at M
  iapply M $$ Ht HA Hos He A2 H0 [Hdh Hdp Hdat]
  · iright; iapply mblock_eq.2; iframe; ipureintro; exact ⟨hdm.1, hdm.2.1, hdm.2.2, hr⟩
  iintro %f2 %v %⟨hcfg2, hrip2, h02, h42, hk2⟩ HRR HA A2 Hos He H0
  subst hra1
  have gk : ∀ j ∈ [3, 5, 12, 13, 14, 15], (f2 .GPR)[j]! = F1[j]! := by
    intro j hj; rw [hk2 j hj, hgpr, e1]
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have g3 : (f2 .GPR)[3]! = p := by rw [gk 3 (by simp), hg1]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  have g5 : (f2 .GPR)[5]! = Gr[2]! := by rw [gk 5 (by simp), hg1]; simp (disch := decide) only [vector_set!_getElem!_ne, h5]
  have g12 : (f2 .GPR)[12]! = BitVec.ofNat 64 i := by
    rw [gk 12 (by simp), hg1]; simp (disch := decide) only [vector_set!_getElem!_ne, h12]
  have g13 : (f2 .GPR)[13]! = BitVec.ofNat 64 c' := by rw [gk 13 (by simp), r13]
  have g14 : (f2 .GPR)[14]! = Gr[14]! := by rw [gk 14 (by simp), hg1]; simp (disch := decide) only [vector_set!_getElem!_ne, h14]
  have g15 : (f2 .GPR)[15]! = Gr[15]! := by rw [gk 15 (by simp), hg1]; simp (disch := decide) only [vector_set!_getElem!_ne, h15]
  have g4 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; bv_omega
  clear gk hk2 M h4c h6c h7c hgpr e1 hs48 hrip hcfg
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  xstep Hc
  rw [← bytesOf_qword (4226412#64 : BitVec 64)]
  ihave H0 := ptsN_of_bytes $$ H0
  ihave H0 := slots_of_ptsN $$ H0
  by_cases hv : v = 0
  · subst hv
    rw [if_pos (by rw [h02]; decide)] at hrip
    ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ H0
    rw [ptsN_eq_bytes 8 (sp - 48) w1]
    have hs48 : (f2 .GPR)[4]! - 8 = sp - 48 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g4]; bv_omega
    obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x407e1a#64 := ⟨_, rfl⟩
    have e2 := hgpr
    generalize hG3 : f2 .GPR = G3 at *
    xstep Hc with H0 writes (bytesOf 8 ra2)
    all_goals try (rw [hs48])
    all_goals try (subst hra2; mside)
    have h4c : (f2 .GPR)[4]! = sp - 48 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs48]
    ihave Hs := slots_cat 8 8 (by bv_omega) $$ A1 A2
    have X := oom_part (E := E) (Φ := Φ) (os := os) (pm := pm) hcfg hrip hpm
    rw [h4c, show sp - 48 - 128 = sp - 176 by bv_omega] at X
    iapply X $$ Ht HR Hs Hos HS HΦ
  rw [if_neg (by rw [h02, show (v == 0) = false by simpa using hv]; decide)] at hrip
  icases HRR with (⟨(%h | %h), -⟩ | Hn)
  · exact absurd h hv
  · exfalso; rw [hr] at h; omega
  rw [hr]
  ihave ⟨%hm, Hdh, Hdp, Hdat⟩ := mblock_eq.1 $$ Hn
  rw [ptsN_eq_bytes 8 (p + 16#64), ptsN_eq_bytes 4 (p + 4#64), ptsN_eq_bytes 4 (p + 8#64)]
  have e2 := hgpr
  xstep Hc with Hd writes (bytesOf 8 v)
  all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne,
    vector_set!_getElem!_self, g3, e2, h02]))
  all_goals pl_noniris (try mside)
  have e3 := hgpr
  xstep Hc with Hal (v := BitVec.ofNat 32 vs.length)
  all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne,
    vector_set!_getElem!_self, g3, e2, e3]))
  all_goals pl_noniris pside
  have e4 := hgpr
  xstep Hc with Hacap writes (bytesOf 4 (BitVec.ofNat 32 c'))
  all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne,
    vector_set!_getElem!_self, g3, g13, e2, e3, e4, gpr32, se_w32]))
  all_goals pl_noniris (try mside4)
  ihave Hd := ptsN_of_bytes $$ Hd
  ihave Hal := ptsN_of_bytes $$ Hal
  ihave Hacap := ptsN_of_bytes $$ Hacap
  ihave B := slots_cat 1 1 (by bv_omega) $$ H0 B1
  rw [show sp - 48 - 64 = sp - 112 by bv_omega]
  ihave Hs := (se_fsplit hsl).2 $$ [A0 A1 A2 B]
  · iframe
  rw [List.append_assoc]
  have hlen : vs.length < 2 ^ 32 := by omega
  iapply (se_fill (cap := c') (i := i) hpr' hcfg hsl hrip hli hic' hc'28 ?_ ⟨hm.1, hm.2.1, hm.2.2.1⟩
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) $$ Hc Hal Hacap Hpad Hd Hdh Hdp Hdat Hvs Hv [Hcl Hos HS He HA] Fr Hs HJ Hra K
  all_goals first
    | (iintro Hb; iapply Hcl $$ Hb Hos HS He HA)
    | (simp only [List.length_append, wordsBytes_length, List.length_replicate] at hr ⊢; omega)
    | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
        g3, g4, g5, g12, g14, g15, h02]; try (apply BitVec.eq_of_toNat_eq; simp; omega))

end heap

end SafeJIT.X86.Sep
