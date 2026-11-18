import SafeJITX86.Jit.Xh14LdBase

/-! `load_double` (`0x409f90`): the inlined `deopt_if(j, CC_AE)` from `0x40a0bf` to `0x40a0f4`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable {os : OS} {pm : Perm} {E : CoPset} {Φ : Byte → IP}

theorem xld_i32_cons (v : BitVec 32) (ws : List (BitVec 32)) : xjI32 (v :: ws) = bytesOf 4 v ++ xjI32 ws := by
  simp [xjI32]

/-- One word of an `int` array. -/
theorem xld_word_at {pr : Perm} : ∀ (ws : List (BitVec 32)) (i : Nat) (p : Addr), i < ws.length →
    bytesAt p pr (xjI32 ws) ⊢ bytesAt (p + BitVec.ofNat 64 (4 * i)) pr (bytesOf 4 ws[i]!) ∗
      (∀ w : BitVec 32, bytesAt (p + BitVec.ofNat 64 (4 * i)) pr (bytesOf 4 w) -∗ bytesAt p pr (xjI32 (ws.set i w)))
  | [], _, _, h => absurd h (by simp)
  | v :: ws, 0, p, _ => by
    simp only [xld_i32_cons, List.set_cons_zero, Nat.mul_zero, BitVec.add_zero,
      List.getElem!_cons_zero]
    iintro H
    ihave ⟨H1, H2⟩ := (bytesQ_append _ _ _).1 $$ H
    iframe H1
    iintro %w Hw
    iapply (bytesQ_append (bytesOf 4 w) _ p).2
    simp only [bytesOf_length]
    iframe Hw; iexact H2
  | v :: ws, i + 1, p, h => by
    simp only [xld_i32_cons, List.set_cons_succ, List.getElem!_cons_succ]
    iintro H
    ihave ⟨H1, H2⟩ := (bytesQ_append _ _ _).1 $$ H
    have e : p + BitVec.ofNat 64 (bytesOf 4 v).length + BitVec.ofNat 64 (4 * i) = p + BitVec.ofNat 64 (4 * (i + 1)) := by
      simp only [bytesOf_length]; rw [add_ofNat_add]; congr 2; omega
    ihave ⟨Hw, K⟩ := xld_word_at ws i _ (by simp at h; omega) $$ H2
    rw [e]
    iframe Hw
    iintro %w Hw
    ihave H2 := K $$ %w Hw
    iapply (bytesQ_append (bytesOf 4 v) _ p).2
    iframe H1
    iexact H2

theorem xld_xjGF {j pmp : Addr} {s : Jit.JS} :
    xjSt j pmp s ⊢ xjBuf j s.buf ∗ xjGuards j s.guards s.nguardsTotal ∗ xjFailed j s.failed ∗
      (∀ bs gs t b, xjBuf j bs -∗ xjGuards j gs t -∗ xjFailed j b -∗
        xjSt j pmp { s with buf := bs, guards := gs, nguardsTotal := t, failed := b }) := by
  unfold xjSt
  iintro ⟨%h, H1, H2, H3, H4, H5, HT, H6⟩
  iframe H1; iframe H5; iframe H6
  iintro %bs %gs %t %b H1 H5 H6
  iframe
  ipureintro; exact h

theorem xld_take_set {α} (vs : List α) (n : Nat) (w : α) (h : n < vs.length) :
    (vs.set n w).take (n + 1) = vs.take n ++ [w] := by
  induction vs generalizing n with
  | nil => simp at h
  | cons v vs ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.set_cons_succ, List.take_succ_cons, List.length_cons] at h ⊢
      rw [ih n (by omega)]; simp

variable [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 16000000 in
theorem xld_g3 {f : Regs} {s j pmp : Addr} {st : Jit.JS}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40a0bf#64) (h4 : (f .GPR)[4]! = s) (h3 : (f .GPR)[3]! = j)
    (hal : s.toNat % 16 = 0) (hsl : 304 ≤ s.toNat) (hl : st.buf.length + 64 < 2 ^ 29) :
    ⊢ codeAt 0x409f90#64 xldCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 296) 37 -∗ xjOs os -∗ xjSt j pmp st -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40a0f4#64 ∧ ∀ i ∈ [3, 4, 5, 13, 15], (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        slots (s - 296) 37 -∗ xjOs os -∗ xjSt j pmp (xldDe st) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG0 : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs Hos HS K
  ihave ⟨HB, HGd, HF, Hback⟩ := xld_xjGF $$ HS
  unfold xjGuards
  icases HGd with ⟨%vs, %⟨hg1, hg2, hg3⟩, Gv, Gn, Gt⟩
  rw [ptsN_eq_bytes 4 (j + 312#64) (BitVec.ofNat 32 st.guards.length)]
  xstep Hc with Gn (v := BitVec.ofNat 32 st.guards.length)
  all_goals try (rw [h3])
  all_goals try mside
  all_goals try pside
  have hsx := cs_sext_ofNat (a := st.guards.length) (by omega)
  rw [hsx] at hgpr
  have hx12 : gpr32 f 12 = BitVec.ofNat 32 st.guards.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [hx12] at hzf
  xstep Hc
  by_cases hn : st.guards.length = 64
  · rw [hn, if_pos (by decide)] at hrip
    unfold xjFailed
    rw [ptsN_eq_bytes 1 (j + 344#64)]
    xstep Hc with HF writes (bytesOf 1 (1 : BitVec (8 * 1)))
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3])
    all_goals try mside
    all_goals try pside
    xstep Hc
    ihave HF := ptsN_of_bytes $$ HF
    have hD : xldDe st = { st with failed := true } := by unfold xldDe; rw [if_pos hn]
    rw [hD]
    iapply K $$ %f %⟨hcfg, hrip, ?_⟩ Hs Hos
    · intro i hi
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;>
        (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne])
    ihave Gn := ptsN_of_bytes $$ Gn
    iapply Hback $$ %st.buf %st.guards %st.nguardsTotal %true HB [Gv Gn Gt]
    · iexists vs
      iframe
      ipureintro; exact ⟨hg1, hg2, hg3⟩
    · rw [if_pos rfl]; iexact HF
  · have hn' : st.guards.length < 64 := by omega
    have hz : (BitVec.ofNat 32 st.guards.length - 64#32 == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h
      have := congrArg BitVec.toNat h; simp at this; omega
    rw [hz] at hrip
    simp only [BitVec.ofBool_false] at hrip
    rw [if_neg (by decide)] at hrip
    xstep Hc
    xstep Hc
    xstep Hc
    have hx0 : gpr32 f 0 = BitVec.ofNat 32 (st.guards.length + 1) := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
      apply BitVec.eq_of_toNat_eq; simp; try omega
    xstep Hc with Gn writes (bytesOf 4 (BitVec.ofNat 32 (st.guards.length + 1)))
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h3])
    all_goals try (rw [hx0])
    all_goals try pside
    ihave ⟨Hs, %qa, Sa⟩ := x14_top 36 (b := s - 8) (by bv_omega) $$ Hs
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40a0e8#64 := ⟨_, rfl⟩
    xstep Hc with Sa writes (bytesOf 8 ra1)
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
    all_goals try (subst hra1; xq)
    have M := x14_bf (E := E) (Φ := Φ) (V := f .GPR) (os := os) (pm := pm) (a := s - 296) (n := 36)
      (s := s) (ra := ra1) (j := j) (bs := st.buf) (cc := some 3) hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
      (fun _ _ => rfl) (by bv_omega) (by omega) (by omega) hal (by omega)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3])
      (by xrg) (by intro c hc; cases hc; decide) (by omega)
    iapply M $$ HR HΦ Hs Sa Hos HB
    iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, h02⟩ Hs Hos HB
    subst hra1
    have hkk : ∀ i ∈ [3, 4, 5, 13, 15], (f2 .GPR)[i]! = G0[i]! := by
      intro i hi
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · rw [hk2 3 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
      · rw [h42, h4]
      · rw [hk2 5 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
      · rw [hk2 13 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
      · rw [hk2 15 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    have q12 : (f2 .GPR)[12]! = BitVec.ofNat 64 st.guards.length := by
      rw [hk2 12 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    clear M hgpr hcfg hrip hk2
    generalize hG2 : f2 .GPR = G2 at *
    have q3 : G2[3]! = j := by rw [hkk 3 (by simp), h3]
    have hbl : (st.buf ++ Jit.branchFwdB (some 3)).length - 4 = st.buf.length + 2 := by
      simp [Jit.branchFwdB, Jit.le32]
    rw [hbl] at h02
    ihave ⟨Wn, Kw⟩ := xld_word_at _ st.guards.length (j + 56#64) (by omega) $$ Gv
    have hadr : G2[3]! + G2[12]! <<< 2#2 + 56#64 = j + 56#64 + BitVec.ofNat 64 (4 * st.guards.length) := by
      rw [q3, q12]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
    have hx0 : gpr32 f2 0 = BitVec.ofNat 32 (st.buf.length + 2) := by
      simp only [gpr32, hG2]; exact h02
    xstep Hc with Wn writes (bytesOf 4 (BitVec.ofNat 32 (st.buf.length + 2)))
    all_goals try (rw [hadr])
    all_goals try (rw [hx0])
    all_goals try pside
    have r3 : (f .GPR)[3]! = j := by rw [hgpr]; exact q3
    rw [ptsN_eq_bytes 4 (j + 316#64) (BitVec.ofNat 32 st.nguardsTotal)]
    xstep Hc with Gt writes (bytesOf 4 (BitVec.ofNat 32 st.nguardsTotal + 1#32)) (v := BitVec.ofNat 32 st.nguardsTotal)
    all_goals try (rw [r3])
    all_goals try (rw [q3])
    all_goals try pside
    all_goals try (exact hdat.load4 hfit)
    rw [show BitVec.ofNat 32 st.nguardsTotal + 1#32 = BitVec.ofNat 32 (st.nguardsTotal + 1) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
    ihave Gt := ptsN_of_bytes $$ Gt
    ihave Gn := ptsN_of_bytes $$ Gn
    ihave Gv := Kw $$ %(BitVec.ofNat 32 (st.buf.length + 2)) Wn
    have hD : xldDe st = { st with
        buf := st.buf ++ Jit.branchFwdB (some 3)
        guards := st.guards ++ [st.buf.length + 2]
        nguardsTotal := st.nguardsTotal + 1 } := by unfold xldDe; rw [if_neg hn]
    rw [hD]
    iapply K $$ %f %⟨hcfg, hrip, ?_⟩ Hs Hos
    · intro i hi; rw [hgpr]; exact hkk i hi
    iapply Hback $$ %(st.buf ++ Jit.branchFwdB (some 3)) %(st.guards ++ [st.buf.length + 2]) %(st.nguardsTotal + 1) %st.failed HB [Gv Gn Gt]
    · iexists vs.set st.guards.length (BitVec.ofNat 32 (st.buf.length + 2))
      simp only [List.length_append, List.length_singleton]
      iframe
      ipureintro
      refine ⟨by omega, by simp [hg2], ?_⟩
      rw [xld_take_set _ _ _ (by omega), hg3]; simp
    · iexact HF
