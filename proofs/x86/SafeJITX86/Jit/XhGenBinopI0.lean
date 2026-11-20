/-
`gen_binop`, integer path: the ten inlined `deopt_if(j, cc)` sites.
-/
import SafeJITX86.Jit.XhGenBinopN
import SafeJITX86.Jit.XhGuardArrayD

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xgbi15_jdf (c : Nat) (i : Jit.JIn) (s : Jit.JS) (h : s.guards.length = 64) :
    (Jit.jexec (Jit.deoptIf (some c)) i s).2 = { s with failed := true } := by
  simp [Jit.deoptIf, Jit.jexec_bind, h, Jit.fail]

theorem xgbi15_jmod (g : Jit.JS → Jit.JS) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (modify g : Jit.JM PUnit) i s = ((), g s) := rfl

theorem xgbi15_jmap {α β} (g : α → β) (m : Jit.JM α) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (g <$> m) i s = (g (Jit.jexec m i s).1, (Jit.jexec m i s).2) := rfl

theorem xgbi15_jds (c : Nat) (i : Jit.JIn) (s : Jit.JS) (h : s.guards.length ≠ 64) :
    (Jit.jexec (Jit.deoptIf (some c)) i s).2 = { s with
      buf := s.buf ++ Jit.branchFwdB (some c)
      guards := s.guards ++ [s.buf.length + 2]
      nguardsTotal := s.nguardsTotal + 1 } := by
  simp [Jit.deoptIf, Jit.jexec_bind, h, xgbi15_jmod, Jit.branchFwd, Jit.put8, Jit.len, Jit.le32, xgbi15_jmap,
    Jit.branchFwdB]

theorem xgbi15_jd_len (c : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.deoptIf (some c)) i s).2.buf.length ≤ s.buf.length + 6 := by
  by_cases h : s.guards.length = 64
  · rw [xgbi15_jdf c i s h]; simp
  · rw [xgbi15_jds c i s h]; simp [Jit.branchFwdB, Jit.le32]

/-- The inlined `deopt_if` sites popping their two stacked arguments:
`(movslq, cmp, register, cc, call branch_fwd, continuation)`. -/
def xgbiDP : List (BitVec 64 × BitVec 64 × Nat × Nat × BitVec 64 × BitVec 64) :=
  [(0x40dd94, 0x40dd9e, 5, 4, 0x40ddb8, 0x40ddc8),
   (0x40de94, 0x40de9d, 13, 8, 0x40deb9, 0x40deca),
   (0x40df39, 0x40df44, 5, 4, 0x40df5e, 0x40df6e),
   (0x40e1ef, 0x40e1f8, 5, 0, 0x40e20f, 0x40dc91),
   (0x40e2ff, 0x40e30a, 13, 8, 0x40e326, 0x40e337)]

/-- The inlined `deopt_if` sites dropping four stacked arguments (`add rsp, 0x20`). -/
def xgbiDA : List (BitVec 64 × BitVec 64 × Nat × Nat × BitVec 64 × BitVec 64) :=
  [(0x40dfbc, 0x40dfc7, 13, 8, 0x40dfe3, 0x40dff4),
   (0x40e0b0, 0x40e0bb, 5, 5, 0x40e0d5, 0x40e0e5),
   (0x40e124, 0x40e12f, 5, 5, 0x40e149, 0x40dc91),
   (0x40e197, 0x40e1a2, 5, 8, 0x40e1bc, 0x40dc91),
   (0x40e260, 0x40e26b, 5, 0, 0x40e282, 0x40e292)]

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

theorem xgbi15_gn {j pmp : Addr} {s : Jit.JS} :
    xjSt j pmp s ⊢ ⌜s.guards.length ≤ 64⌝ ∗ ptsN (j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.guards.length) ∗
      (ptsN (j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.guards.length) -∗ xjSt j pmp s) := by
  unfold xjSt xjGuards
  iintro ⟨%h, H1, H2, H3, H4, ⟨%vs, %hg, Gv, Gn, Gt⟩, HT, H6⟩
  isplitr
  · ipureintro; exact hg.1
  iframe Gn
  iintro Gn
  isplitr
  · ipureintro; exact h
  iframe H1 H2 H3 H4 HT H6
  iexists vs
  iframe
  ipureintro; exact hg

theorem xgbi15_take_set {α} (vs : List α) (n : Nat) (w : α) (h : n < vs.length) :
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

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
/-- From the `cmp reg, 64` of an inlined `deopt_if` (`reg` holding `nguards`) to its continuation. -/
theorem xgbi15_dc {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {i : Jit.JIn} {s : Jit.JS}
    {a0 a ca e : BitVec 64} {r c : Nat}
    (ha : (a0, a, r, c, ca, e) ∈ xgbiDP ++ xgbiDA) (hR : xgboR sp j 0 f) (hrip : f .RIP = a)
    (hr : (f .GPR)[r]! = BitVec.ofNat 64 s.guards.length)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 64 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = e ∧ ∀ k ∈ calleeSaved, (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        xgboF sp j p pmp dq os [] (Jit.jexec (Jit.deoptIf (some c)) i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.sub_zero] at h4
  generalize hG : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc #HR #HΦ ⟨Hp, Pj, Hos, HS⟩ K
  ihave ⟨HB, HGd, HF, Hback⟩ := xga_xjGF $$ HS
  unfold xjGuards
  icases HGd with ⟨%vs, %⟨hg1, hg2, hg3⟩, Gv, Gn, Gt⟩
  simp only [xgbiDP, xgbiDA, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff,
    _root_.or_false, Prod.mk.injEq] at ha
  have hx : gpr32 f r = BitVec.ofNat 32 s.guards.length := by
    simp only [gpr32]; rw [hG, hr]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have hrk : r ∈ calleeSaved ∧ c < 16 := by
    rcases ha with h | h | h | h | h | h | h | h | h | h <;> (obtain ⟨-, -, rfl, rfl, -, -⟩ := h; decide)
  rcases ha with ⟨-, rfl, rfl, hc, hca, rfl⟩ | ⟨-, rfl, rfl, hc, hca, rfl⟩ | ⟨-, rfl, rfl, hc, hca, rfl⟩ |
    ⟨-, rfl, rfl, hc, hca, rfl⟩ | ⟨-, rfl, rfl, hc, hca, rfl⟩ | ⟨-, rfl, rfl, hc, hca, rfl⟩ |
    ⟨-, rfl, rfl, hc, hca, rfl⟩ | ⟨-, rfl, rfl, hc, hca, rfl⟩ | ⟨-, rfl, rfl, hc, hca, rfl⟩ |
    ⟨-, rfl, rfl, hc, hca, rfl⟩
  all_goals (
  xstep Hc
  rw [hx] at hzf
  xstep Hc
  by_cases hn : s.guards.length = 64
  · rw [hn, if_pos (by decide)] at hrip
    unfold xjFailed
    rw [ptsN_eq_bytes 1 (j + 344#64)]
    xstep Hc with HF writes (bytesOf 1 (1 : BitVec (8 * 1)))
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3])
    all_goals try mside
    all_goals try pside
    xstep Hc
    ihave HF := ptsN_of_bytes $$ HF
    rw [xgbi15_jdf _ i s hn]
    iapply K $$ %f %⟨⟨hcfg, by simp only [hgpr, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.sub_zero, h4],
      by simp only [hgpr, h3]⟩, hrip, fun k _ => by simp only [hgpr]⟩
    iframe Hp Pj Hos
    iapply Hback $$ %s.buf %s.guards %s.nguardsTotal %true HB [Gv Gn Gt]
    · iexists vs
      iframe
      ipureintro; exact ⟨hg1, hg2, hg3⟩
    · rw [if_pos rfl]; iexact HF
  · have hz : (BitVec.ofNat 32 s.guards.length - 64#32 == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h
      have := congrArg BitVec.toNat h; simp at this; omega
    rw [hz] at hrip
    simp only [BitVec.ofBool_false] at hrip
    rw [if_neg (by decide)] at hrip
    xstep Hc
    xstep Hc
    xstep Hc
    have hx0 : gpr32 f 0 = BitVec.ofNat 32 (s.guards.length + 1) := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hr]
      apply BitVec.eq_of_toNat_eq; simp; try omega
    rw [ptsN_eq_bytes 4 (j + 312#64) (BitVec.ofNat 32 s.guards.length)]
    xstep Hc with Gn writes (bytesOf 4 (BitVec.ofNat 32 (s.guards.length + 1)))
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h3])
    all_goals try (rw [hx0])
    all_goals try pside
    have e1 := hgpr
    generalize hG1 : f .GPR = G1 at *
    have hg1 : ∀ k, k ≠ 0 → k ≠ 6 → k ≠ 7 → G1[k]! = G0[k]! := by
      intro k h0 h6 h7; rw [e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have g4 : G1[4]! = sp - 56 := by rw [hg1 4 (by decide) (by decide) (by decide), h4]; rfl
    have g3 : G1[3]! = j := by rw [hg1 3 (by decide) (by decide) (by decide), h3]
    iapply xgbo_cl (l := []) (a := ca) (t := 0x40ba50#64) 24 (by subst hca; simp [xgboCS])
      ⟨hcfg, by rw [hG1, g4]; simp, by rw [hG1, g3]⟩ (hrip.trans hca.symm) (by simp) $$ Hc Hp
    iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs Hra Kp
    simp only [List.length_nil, Nat.zero_add, Nat.mul_one, BitVec.ofNat_eq_ofNat] at h42
    have M := branch_fwd_spec (E := E) (Φ := Φ) (ra := ca + 5#64) (dq' := .own 1) (pm' := rwPerm) (os := os) (pm := pm)
      (j := j) (bs := s.buf) (cc := some c) hcfg2 hrip2 rfl (by rw [h42]; bv_omega) (by rw [h42]; bv_omega)
      (by rw [hk2 7 (by decide), hG1, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3])
      (by rw [hk2 6 (by decide), hG1, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; subst hc; rfl)
      (by intro c' hc'; cases hc'; exact hrk.2) (by omega)
    rw [show BitVec.ofNat 64 (8 * 24) = 192#64 by rfl]
    iapply M $$ HR HΦ Hs Hos HB Hra
    iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨%hax, Hs, Hos, HB⟩ Hra
    ihave Hra := xeb_slot $$ Hra
    ihave Hp := Kp $$ Hs Hra
    clear M
    subst hca
    simp only [BitVec.reduceAdd] at hrip3
    have hk : ∀ k ∈ calleeSaved, (f3 .GPR)[k]! = G0[k]! := by
      intro k hk
      have : k ≠ 4 ∧ k ≠ 0 ∧ k ≠ 6 ∧ k ≠ 7 := by simp [calleeSaved] at hk; omega
      rw [hk3 k hk, hk2 k this.1, hG1, hg1 k this.2.1 this.2.2.1 this.2.2.2]
    generalize hG3 : f3 .GPR = G3 at *
    have q3 : G3[3]! = j := by rw [hk 3 (by decide), h3]
    have qr := (hk _ hrk.1).trans hr
    have q4 : G3[4]! = sp - 56 := by rw [h43, h42]; bv_omega
    have hbl : (s.buf ++ Jit.branchFwdB (some c)).length - 4 = s.buf.length + 2 := by
      simp [Jit.branchFwdB, Jit.le32]
    rw [hbl] at hax
    ihave ⟨Wn, Kw⟩ := xga_word_at _ s.guards.length (j + 56#64) (by omega) $$ Gv
    have hadr : ∀ x, x = BitVec.ofNat 64 s.guards.length →
        G3[3]! + x <<< 2#2 + 56#64 = j + 56#64 + BitVec.ofNat 64 (4 * s.guards.length) := by
      intro x hx; rw [q3, hx]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
    have hx0 : gpr32 f3 0 = BitVec.ofNat 32 (s.buf.length + 2) := by
      simp only [gpr32, hG3]; exact hax
    xstep Hc with Wn writes (bytesOf 4 (BitVec.ofNat 32 (s.buf.length + 2)))
    all_goals try (rw [hadr _ qr])
    all_goals try (rw [hx0])
    all_goals try pside
    have r3 : (f3 .GPR)[3]! = j := by rw [hG3]; exact q3
    rw [ptsN_eq_bytes 4 (j + 316#64) (BitVec.ofNat 32 s.nguardsTotal)]
    xstep Hc with Gt writes (bytesOf 4 (BitVec.ofNat 32 s.nguardsTotal + 1#32)) (v := BitVec.ofNat 32 s.nguardsTotal)
    all_goals try (rw [r3])
    all_goals try (rw [q3])
    all_goals try pside
    all_goals try (exact hdat.load4 hfit)
    rw [show BitVec.ofNat 32 s.nguardsTotal + 1#32 = BitVec.ofNat 32 (s.nguardsTotal + 1) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
    ihave Gt := ptsN_of_bytes $$ Gt
    ihave Gn := ptsN_of_bytes $$ Gn
    ihave Gv := Kw $$ %(BitVec.ofNat 32 (s.buf.length + 2)) Wn
    ihave HS := Hback $$ %(s.buf ++ Jit.branchFwdB (some c)) %(s.guards ++ [s.buf.length + 2])
      %(s.nguardsTotal + 1) %s.failed HB [Gv Gn Gt] HF
    · iexists vs.set s.guards.length (BitVec.ofNat 32 (s.buf.length + 2))
      simp only [List.length_append, List.length_singleton]
      iframe
      ipureintro
      refine ⟨by omega, by simp [hg2], ?_⟩
      rw [xgbi15_take_set _ _ _ (by omega), hg3]; simp
    rw [xgbi15_jds c i s hn]
    first
    | (have _ : f Register.RIP = 4252191#64 ∨ f Register.RIP = 4251993#64 ∨
         f Register.RIP = 4252108#64 := by rw [hrip]; decide
       xstep Hc
       have hGf : f .GPR = G3 := hgpr
       iapply K $$ %f %⟨⟨hcfg, by rw [hGf, q4]; try simp, by rw [hGf, q3]⟩, hrip,
        fun k hk' => by rw [hGf, hk k hk']⟩
       iframe)
    | (iapply K $$ %f %⟨⟨hcfg, by rw [hgpr, q4]; try simp, by rw [hgpr, q3]⟩, hrip,
        fun k hk' => by rw [hgpr, hk k hk']⟩
       iframe; done))

end SafeJIT.X86.Sep
