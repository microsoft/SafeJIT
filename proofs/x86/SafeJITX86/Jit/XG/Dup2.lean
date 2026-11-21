import SafeJITX86.Jit.XG.Dup2D
import SafeJITX86.Jit.XG.Dup

/-! `gen_dup2` (`src/x86_64/jit.c`): the per-iteration `stype`/`ssrc` copy, the iteration from the
loop head, the epilogue, and the spec. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- One iteration's load and store (slot `S + 2` from slot `S`). -/
def xd2St (i : Jit.JIn) (s : Jit.JS) (S : Nat) : Jit.JS :=
  { (Jit.jexec (Jit.loadStack 11 (S : Int)) i s).2 with
    buf := (Jit.jexec (Jit.loadStack 11 (S : Int)) i s).2.buf ++
      Jit.emitB 0 1 0x89 11 true 3 (((i.fc.nlocals : Int) + ((S + 2 : Nat) : Int)) * 8) }

/-- One iteration's `stype`/`ssrc` copy. -/
def xd2Post (s : Jit.JS) (S : Nat) : Jit.JS :=
  { s with stype := s.stype.set (S + 2) (s.stype.getD S 0),
           ssrc := s.ssrc.set (S + 2) (s.ssrc.getD S (-1)) }

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem xd2_model (S : Nat) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.genDup2 ((S + 2 : Nat) : Int)) i s =
      ((), xd2Post (xd2St i (xd2Post (xd2St i s S) S) (S + 1)) (S + 1)) := by
  have h0 : Jit.jexec (Jit.genDup2 ((S + 2 : Nat) : Int)) i s =
      ((), let s2 := (Jit.jexec (Jit.emit 0 1 0x89 11 true 3 (((i.fc.nlocals : Int) + ((S + 2 : Nat) : Int)) * 8)) i
          (Jit.jexec (Jit.loadStack 11 (((S + 2 : Nat) : Int) - 2)) i s).2).2
        let s3 := { s2 with
          stype := s2.stype.set ((S + 2 : Nat) : Int).toNat (s2.stype.getD (((S + 2 : Nat) : Int) - 2).toNat 0),
          ssrc := s2.ssrc.set ((S + 2 : Nat) : Int).toNat (s2.ssrc.getD (((S + 2 : Nat) : Int) - 2).toNat (-1)) }
        let s4 := (Jit.jexec (Jit.emit 0 1 0x89 11 true 3 (((i.fc.nlocals : Int) + (((S + 2 : Nat) : Int) + 1)) * 8)) i
          (Jit.jexec (Jit.loadStack 11 (((S + 2 : Nat) : Int) - 1)) i s3).2).2
        { s4 with
          stype := s4.stype.set (((S + 2 : Nat) : Int) + 1).toNat (s4.stype.getD (((S + 2 : Nat) : Int) - 1).toNat 0),
          ssrc := s4.ssrc.set (((S + 2 : Nat) : Int) + 1).toNat (s4.ssrc.getD (((S + 2 : Nat) : Int) - 1).toNat (-1)) }) := rfl
  rw [h0, show (((S + 2 : Nat) : Int) - 2) = ((S : Nat) : Int) by omega,
    show (((S + 2 : Nat) : Int) - 1) = ((S + 1 : Nat) : Int) by omega,
    show (((S + 2 : Nat) : Int) + 1) = ((S + 1 + 2 : Nat) : Int) by omega,
    Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast]
  simp only [Jit.jexec_emit, xd2Post, xd2St]

/-- The registers at the loop head and after an iteration: `rsp = sp - 72`, `rbx = j`,
`rbp = S + 2`, `r12 = S`, `r13 = T` (the end). -/
def xd2H (e : XGEnv) (sp : Addr) (T : BitVec 64) (S : Nat) (G : Vector (BitVec 64) 16) : Prop :=
  G[4]! = sp - 72 ∧ G[3]! = e.j ∧ G[5]! = BitVec.ofNat 64 (S + 2) ∧ G[12]! = BitVec.ofNat 64 S ∧ G[13]! = T

theorem xd2_a1 (ps : BitVec 64) (S : Nat) :
    ps + BitVec.ofNat 64 (S + 2) + 18446744073709551614#64 = ps + BitVec.ofNat 64 S := by
  rw [show BitVec.ofNat 64 (S + 2) = BitVec.ofNat 64 S + 2#64 by
    apply BitVec.eq_of_toNat_eq; simp]
  bv_omega

theorem xd2_a4 (pq : BitVec 64) (S : Nat) :
    pq + BitVec.ofNat 64 (S + 2) <<< 2#2 + 18446744073709551608#64 = pq + BitVec.ofNat 64 (4 * S) := by
  have : BitVec.ofNat 64 (S + 2) <<< 2#2 = BitVec.ofNat 64 (4 * S) + 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]
    omega
  rw [this]; bv_omega

variable [G : EngineGS]

set_option maxHeartbeats 16000000 in
/-- From `0x40d3c7`: `stype[S+2] = stype[S]`, `ssrc[S+2] = ssrc[S]`, `r12++`, `rbp++`, and loop
while `rbp ≠ r13`. -/
theorem xd2_tl {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s2 : Jit.JS}
    {sp : Addr} {S : Nat} {T : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d3c7#64) (hH : xd2H e sp T S (f .GPR))
    (hD : S + 2 < e.fi.fc.maxStack) :
    ⊢ codeAt 0x40d330#64 xd2Code -∗ xgW e (n - 7) (sp - 56) s2 -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = (if T = BitVec.ofNat 64 (S + 3) then 0x40d3f5#64 else 0x40d34c#64) ∧
          xd2H e sp T (S + 1) (f' .GPR)⌝ -∗ xgW e (n - 7) (sp - 56) (xd2Post s2 S) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HW K
  have hms := e.hms
  generalize hG : f .GPR = G0 at *
  obtain ⟨h4, h3, h5, h12, h13⟩ := hH
  ihave ⟨%htl, HT, HW⟩ := xgW_types $$ HW
  unfold xjTypes
  ihave ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩ := HT
  have hDs : S + 2 < s2.stype.length := by rw [htl.1, e.hfc]; omega
  have hDq : S + 2 < s2.ssrc.length := by rw [htl.2.1, e.hfc]; omega
  -- mov 0x140(%rbx),%rax
  rw [ptsN_eq_bytes 8 (e.j + 320#64) ps]
  xstep Hc with Pps (v := ps)
  all_goals try (rw [h3])
  all_goals try pside
  -- add $0x1,%r12d
  have e12 : gpr32 f 12 = BitVec.ofNat 32 S := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h12]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [e12] at hgpr
  -- movzbl -2(%rax,%rbp),%edx
  ihave ⟨Pk, Ms⟩ := xg_mset8 (k := S) (by simp; omega) $$ Ms
  have hv : (s2.stype.map (BitVec.ofNat 8))[S]'(by simp; omega) = BitVec.ofNat 8 s2.stype[S] := by
    simp only [List.getElem_map]
  rw [hv, ptsN_eq_bytes 1 (ps + BitVec.ofNat 64 S) _]
  xstep Hc with Pk (v := (BitVec.ofNat 8 s2.stype[S] : BitVec (8 * 1)))
  all_goals try (first | rw [h5, xd2_a1] | (xreg; rw [h5, xd2_a1]))
  all_goals try pside
  ihave Pk := ptsN_of_bytes $$ Pk
  ihave Ms := Ms $$ Pk
  have hMs : mblock ps s2.stype.length ((s2.stype.map (BitVec.ofNat 8)).set S (BitVec.ofNat 8 s2.stype[S])) =
      mblock ps s2.stype.length (s2.stype.map (BitVec.ofNat 8)) := by
    rw [← hv, List.set_getElem_self]
  ihave Ms := xg_cv hMs $$ Ms
  have a4 : (f .GPR)[4]! = sp - 72 := by xreg; exact h4
  have a5 : (f .GPR)[5]! = BitVec.ofNat 64 (S + 2) := by xreg; exact h5
  have a3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have a13 : (f .GPR)[13]! = T := by xreg; exact h13
  have a12 : (f .GPR)[12]! = BitVec.ofNat 64 (S + 1) := by
    xreg; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have a0 : (f .GPR)[0]! = ps := by xreg
  have a2 : (f .GPR)[2]! = BitVec.setWidth 64 (BitVec.ofNat 8 s2.stype[S]) := by xreg
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  -- mov %dl,(%rax,%rbp)
  have hgd : s2.stype.getD S 0 = s2.stype[S] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show S < s2.stype.length by omega)]
  have hd8 : BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 8 s2.stype[S])) = BitVec.ofNat 8 (s2.stype.getD S 0) := by
    rw [hgd]; apply BitVec.eq_of_toNat_eq; simp
  ihave ⟨Pk, Ms⟩ := xg_mset8 (k := S + 2) (by simp; omega) $$ Ms
  rw [ptsN_eq_bytes 1 (ps + BitVec.ofNat 64 (S + 2)) _]
  xstep Hc with Pk writes (bytesOf 1 ((BitVec.ofNat 8 (s2.stype.getD S 0) : BitVec 8) : BitVec (8 * 1)))
  all_goals try (rw [a0, a5])
  all_goals try (rw [a2, hd8])
  all_goals try pside
  ihave Pk := ptsN_of_bytes $$ Pk
  ihave Ms := Ms $$ Pk
  have b4 : (f .GPR)[4]! = sp - 72 := by first | exact a4 | (rw [hgpr]; exact a4)
  have b5 : (f .GPR)[5]! = BitVec.ofNat 64 (S + 2) := by first | exact a5 | (rw [hgpr]; exact a5)
  have b3 : (f .GPR)[3]! = e.j := by first | exact a3 | (rw [hgpr]; exact a3)
  have b12 : (f .GPR)[12]! = BitVec.ofNat 64 (S + 1) := by first | exact a12 | (rw [hgpr]; exact a12)
  have b13 : (f .GPR)[13]! = T := by first | exact a13 | (rw [hgpr]; exact a13)
  try clear hgpr
  generalize hG2 : f .GPR = G2 at *
  -- mov 0x148(%rbx),%rax
  rw [ptsN_eq_bytes 8 (e.j + 328#64) pq]
  xstep Hc with Ppq (v := pq)
  all_goals try (rw [b3])
  all_goals try pside
  -- mov -8(%rax,%rbp,4),%edx
  ihave ⟨Pq, Mq⟩ := xg_mset32 (k := S) (by simp; omega) $$ Mq
  rw [ptsN_eq_bytes 4 (pq + BitVec.ofNat 64 (4 * S)) _]
  xstep Hc with Pq (v := (s2.ssrc.map (BitVec.ofInt 32))[S]'(by simp; omega))
  all_goals try (rw [b5, xd2_a4 pq S])
  all_goals try pside
  ihave Pq := ptsN_of_bytes $$ Pq
  ihave Mq := Mq $$ Pq
  have hvq : (s2.ssrc.map (BitVec.ofInt 32))[S]'(by simp; omega) = BitVec.ofInt 32 s2.ssrc[S] := by
    simp only [List.getElem_map]
  have hMq : mblock pq (4 * s2.ssrc.length) (xjI32 ((s2.ssrc.map (BitVec.ofInt 32)).set S
      ((s2.ssrc.map (BitVec.ofInt 32))[S]'(by simp; omega)))) =
      mblock pq (4 * s2.ssrc.length) (xjI32 (s2.ssrc.map (BitVec.ofInt 32))) := by
    rw [List.set_getElem_self]
  ihave Mq := xg_cv hMq $$ Mq
  have c4 : (f .GPR)[4]! = sp - 72 := by xreg; exact b4
  have c5 : (f .GPR)[5]! = BitVec.ofNat 64 (S + 2) := by xreg; exact b5
  have c3 : (f .GPR)[3]! = e.j := by xreg; exact b3
  have c12 : (f .GPR)[12]! = BitVec.ofNat 64 (S + 1) := by xreg; exact b12
  have c13 : (f .GPR)[13]! = T := by xreg; exact b13
  have c0 : (f .GPR)[0]! = pq := by xreg
  have c2 : (f .GPR)[2]! = BitVec.setWidth 64 (BitVec.ofInt 32 s2.ssrc[S]) := by
    xreg; simp only [List.getElem_map]
  clear hgpr
  generalize hG3 : f .GPR = G3 at *
  -- mov %edx,(%rax,%rbp,4)
  have hgq : s2.ssrc.getD S (-1) = s2.ssrc[S] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show S < s2.ssrc.length by omega)]
  have e2 : gpr32 f 2 = BitVec.ofInt 32 (s2.ssrc.getD S (-1)) := by
    simp only [gpr32, hG3, c2, hgq]; apply BitVec.eq_of_toNat_eq; simp
  ihave ⟨Pq, Mq⟩ := xg_mset32 (k := S + 2) (by simp; omega) $$ Mq
  rw [ptsN_eq_bytes 4 (pq + BitVec.ofNat 64 (4 * (S + 2))) _]
  xstep Hc with Pq writes (bytesOf 4 (BitVec.ofInt 32 (s2.ssrc.getD S (-1))))
  all_goals try (rw [c0, c5, xdp_a5])
  all_goals try (rw [e2])
  all_goals try pside
  ihave Pq := ptsN_of_bytes $$ Pq
  ihave Mq := Mq $$ Pq
  have d4 : (f .GPR)[4]! = sp - 72 := by first | exact c4 | (rw [hgpr]; exact c4)
  have d5 : (f .GPR)[5]! = BitVec.ofNat 64 (S + 2) := by first | exact c5 | (rw [hgpr]; exact c5)
  have d3 : (f .GPR)[3]! = e.j := by first | exact c3 | (rw [hgpr]; exact c3)
  have d12 : (f .GPR)[12]! = BitVec.ofNat 64 (S + 1) := by first | exact c12 | (rw [hgpr]; exact c12)
  have d13 : (f .GPR)[13]! = T := by first | exact c13 | (rw [hgpr]; exact c13)
  try clear hgpr
  generalize hG4 : f .GPR = G4 at *
  -- add $1,%rbp
  xstep Hc
  rw [d5] at hgpr
  have hH' : xd2H e sp T (S + 1) (f .GPR) := by
    refine ⟨by xreg; exact d4, by xreg; exact d3, ?_, by xreg; exact d12, by xreg; exact d13⟩
    xreg; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  clear hgpr
  generalize hG5 : f .GPR = G5 at *
  -- cmp %rbp,%r13; jne
  xstep Hc
  rw [hH'.2.2.1, hH'.2.2.2.2] at hzf
  xstep Hc
  -- close the types
  ihave Pps := ptsN_of_bytes $$ Pps
  ihave Ppq := ptsN_of_bytes $$ Ppq
  have hMs : mblock ps s2.stype.length ((s2.stype.map (BitVec.ofNat 8)).set (S + 2) (BitVec.ofNat 8 (s2.stype.getD S 0))) =
      mblock ps (s2.stype.set (S + 2) (s2.stype.getD S 0)).length
        ((s2.stype.set (S + 2) (s2.stype.getD S 0)).map (BitVec.ofNat 8)) := by simp [List.map_set]
  ihave Ms := xg_cv hMs $$ Ms
  have hMq : mblock pq (4 * s2.ssrc.length) (xjI32 ((s2.ssrc.map (BitVec.ofInt 32)).set (S + 2)
      (BitVec.ofInt 32 (s2.ssrc.getD S (-1))))) =
      mblock pq (4 * (s2.ssrc.set (S + 2) (s2.ssrc.getD S (-1))).length)
        (xjI32 ((s2.ssrc.set (S + 2) (s2.ssrc.getD S (-1))).map (BitVec.ofInt 32))) := by simp [List.map_set]
  ihave Mq := xg_cv hMq $$ Mq
  have hinv' : xjTyInv (s2.stype.set (S + 2) (s2.stype.getD S 0)) (s2.ssrc.set (S + 2) (s2.ssrc.getD S (-1)))
      s2.ltype := by
    obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hinv
    refine ⟨by simpa using t1, by simpa using t2, t3, t4, ?_, t6, ?_⟩
    · intro x hx
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact t5 x hx
      · rw [hgd]; exact t5 _ (List.getElem_mem _)
    · intro x hx
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact t7 x hx
      · rw [hgq]; exact t7 _ (List.getElem_mem _)
  ihave HW := HW $$ %(s2.stype.set (S + 2) (s2.stype.getD S 0)) %(s2.ssrc.set (S + 2) (s2.ssrc.getD S (-1)))
    %s2.ltype %(by simp) [Pps Ppq Ppl Ms Mq Ml]
  · iexists ps, pq, pl
    isplitr
    · ipureintro; exact hinv'
    iframe
  have hrip' : f .RIP = (if T = BitVec.ofNat 64 (S + 3) then 0x40d3f5#64 else 0x40d34c#64) := by
    rw [hrip]
    by_cases hT : T = BitVec.ofNat 64 (S + 3)
    · rw [if_pos hT, if_neg (by subst hT; simp)]
    · rw [if_neg hT, if_pos (by
        have : T - BitVec.ofNat 64 (S + 3) ≠ 0 := by
          intro h; apply hT; bv_omega
        have h' : (T - BitVec.ofNat 64 (S + 3) == 0) = false := beq_eq_false_iff_ne.mpr this
        rw [h']; decide)]
  unfold xd2Post
  iapply K $$ %f %⟨hcfg, hrip', by rw [hgpr]; exact hH'⟩ HW

set_option maxHeartbeats 16000000 in
/-- The epilogue from `0x40d3f5` (`rsp = sp - 72`): `add $0x18,%rsp`, six pops and `ret`. -/
theorem xd2_epi {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm}
    (hn : 46 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40d3f5#64) (h4 : (f .GPR)[4]! = sp - 72)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (hpm : pm.r = true) :
    ⊢ codeAt 0x40d330#64 xd2Code -∗ xgW e (n - 7) (sp - 56) s -∗
      (∃ w : BitVec (8 * 8), ptsN (sp - 56) (.own 1) rwPerm 8 w) -∗
      ptsN (sp - 48) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 40) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 32) (.own 1) rwPerm 8 Gr[12]! -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[13]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[14]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[15]! -∗
      bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp s)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HW P0 P1 P2 P3 P4 P5 P6 Hr Hk
  generalize hG : f .GPR = G0 at *
  -- add $0x18,%rsp
  xstep Hc
  have a4 : (f .GPR)[4]! = sp - 48 := by xreg; rw [h4]; bv_omega
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  -- pop %rbx
  rw [ptsN_eq_bytes 8 (sp - 48) Gr[3]!]
  xstep Hc with P1 (v := Gr[3]!)
  all_goals try (rw [a4])
  all_goals try mside
  have a4' : (f .GPR)[4]! = sp - 40 := by xreg; rw [a4]; bv_omega
  have ak : ∀ i ∈ [3], (f .GPR)[i]! = Gr[i]! := by
    intro i hi; simp at hi; subst hi; xreg
  clear hgpr a4
  generalize hG2 : f .GPR = G2 at *
  -- pop %rbp
  rw [ptsN_eq_bytes 8 (sp - 40) Gr[5]!]
  xstep Hc with P2 (v := Gr[5]!)
  all_goals try (rw [a4'])
  all_goals try mside
  have a4 : (f .GPR)[4]! = sp - 32 := by xreg; rw [a4']; bv_omega
  have ak : ∀ i ∈ [3, 5], (f .GPR)[i]! = Gr[i]! := by
    intro i hi; simp at hi; rcases hi with rfl | rfl
    · xreg; exact ak 3 (by decide)
    · xreg
  clear hgpr a4'
  generalize hG3 : f .GPR = G3 at *
  -- pop %r12
  rw [ptsN_eq_bytes 8 (sp - 32) Gr[12]!]
  xstep Hc with P3 (v := Gr[12]!)
  all_goals try (rw [a4])
  all_goals try mside
  have a4' : (f .GPR)[4]! = sp - 24 := by xreg; rw [a4]; bv_omega
  have ak : ∀ i ∈ [3, 5, 12], (f .GPR)[i]! = Gr[i]! := by
    intro i hi; simp at hi; rcases hi with rfl | rfl | rfl
    · xreg; exact ak 3 (by decide)
    · xreg; exact ak 5 (by decide)
    · xreg
  clear hgpr a4
  generalize hG4 : f .GPR = G4 at *
  -- pop %r13
  rw [ptsN_eq_bytes 8 (sp - 24) Gr[13]!]
  xstep Hc with P4 (v := Gr[13]!)
  all_goals try (rw [a4'])
  all_goals try mside
  have a4 : (f .GPR)[4]! = sp - 16 := by xreg; rw [a4']; bv_omega
  have ak : ∀ i ∈ [3, 5, 12, 13], (f .GPR)[i]! = Gr[i]! := by
    intro i hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl
    · xreg; exact ak 3 (by decide)
    · xreg; exact ak 5 (by decide)
    · xreg; exact ak 12 (by decide)
    · xreg
  clear hgpr a4'
  generalize hG5 : f .GPR = G5 at *
  -- pop %r14
  rw [ptsN_eq_bytes 8 (sp - 16) Gr[14]!]
  xstep Hc with P5 (v := Gr[14]!)
  all_goals try (rw [a4])
  all_goals try mside
  have a4' : (f .GPR)[4]! = sp - 8 := by xreg; rw [a4]; bv_omega
  have ak : ∀ i ∈ [3, 5, 12, 13, 14], (f .GPR)[i]! = Gr[i]! := by
    intro i hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl | rfl
    · xreg; exact ak 3 (by decide)
    · xreg; exact ak 5 (by decide)
    · xreg; exact ak 12 (by decide)
    · xreg; exact ak 13 (by decide)
    · xreg
  clear hgpr a4
  generalize hG6 : f .GPR = G6 at *
  -- pop %r15
  rw [ptsN_eq_bytes 8 (sp - 8) Gr[15]!]
  xstep Hc with P6 (v := Gr[15]!)
  all_goals try (rw [a4'])
  all_goals try mside
  have a4 : (f .GPR)[4]! = sp := by xreg; rw [a4']; bv_omega
  have ak : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi; simp [calleeSaved] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · xreg; exact ak 3 (by decide)
    · xreg; exact ak 5 (by decide)
    · xreg; exact ak 12 (by decide)
    · xreg; exact ak 13 (by decide)
    · xreg; exact ak 14 (by decide)
    · xreg
  clear hgpr a4'
  generalize hG7 : f .GPR = G7 at *
  xstep Hc with Hr (v := ra)
  all_goals try (rw [a4])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a4]
    · intro i hi
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), ak i hi]
  iapply Hk $$ %f %hret [HW P0 P1 P2 P3 P4 P5 P6] Hr
  isplitr
  · ipureintro; trivial
  iapply (xgW_pop (e := e) 7 (by omega) (by omega))
  rw [show sp - BitVec.ofNat 64 (8 * 7) = sp - 56 from rfl]
  isplitl [P0 P1 P2 P3 P4 P5 P6]
  · ihave P1 := ptsN_of_bytes $$ P1
    ihave P2 := ptsN_of_bytes $$ P2
    ihave P3 := ptsN_of_bytes $$ P3
    ihave P4 := ptsN_of_bytes $$ P4
    ihave P5 := ptsN_of_bytes $$ P5
    ihave P6 := ptsN_of_bytes $$ P6
    iapply slots_succ.2
    isplitl [P0]
    · iexact P0
    rw [show sp - 56 + 8 = sp - 48 by bv_omega]
    iapply slots_succ.2
    isplitl [P1]
    · iexists _; iexact P1
    rw [show sp - 48 + 8 = sp - 40 by bv_omega]
    iapply slots_succ.2
    isplitl [P2]
    · iexists _; iexact P2
    rw [show sp - 40 + 8 = sp - 32 by bv_omega]
    iapply slots_succ.2
    isplitl [P3]
    · iexists _; iexact P3
    rw [show sp - 32 + 8 = sp - 24 by bv_omega]
    iapply slots_succ.2
    isplitl [P4]
    · iexists _; iexact P4
    rw [show sp - 24 + 8 = sp - 16 by bv_omega]
    iapply slots_succ.2
    isplitl [P5]
    · iexists _; iexact P5
    rw [show sp - 16 + 8 = sp - 8 by bv_omega]
    iapply slots_succ.2
    isplitl [P6]
    · iexists _; iexact P6
    iapply slots_zero
  iexact HW

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] [SafeJIT.Holds load_stack_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- An iteration from the loop head `0x40d34c` (`r12 = S`, `rbp = S + 2`): `load_stack(j, 11, S)`
and the store `mov %r11,(nl+S+2)*8(%rbx)`, up to `0x40d3c7`. -/
theorem xd2_it {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {sp : Addr} {S : Nat} {T : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d34c#64) (hH : xd2H e sp T S (f .GPR)) (hal : sp.toNat % 16 = 8)
    (hn : 46 ≤ n) (hD : S + 2 < e.fi.fc.maxStack) (hl : s.buf.length + 128 < 2 ^ 29) :
    ⊢ codeAt 0x40d330#64 xd2Code -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40d3c7#64 ∧ xd2H e sp T S (f' .GPR)⌝ -∗
        xgW e (n - 7) (sp - 56) (xd2St e.i s S) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  have hms := e.hms
  have hnl := e.hnl
  generalize ho : (e.fi.fc.nlocals + (S + 2)) * 8 = o
  have ho1 : 1 ≤ o := by omega
  have ho2 : o < 2 ^ 31 := by omega
  unfold xd2St
  rw [show e.i.fc.nlocals = e.fi.fc.nlocals by rw [e.hfc],
    show ((e.fi.fc.nlocals : Int) + ((S + 2 : Nat) : Int)) * 8 = ((o : Nat) : Int) by omega,
    xdp_bytes o ho1 ho2]
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  ihave ⟨Hs2, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show sp - 56 - BitVec.ofNat 64 (8 * 2) = sp - 72 by bv_omega, show n - 7 - 2 = n - 10 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  generalize hG : f .GPR = G0 at *
  obtain ⟨h4, h3, h5, h12, h13⟩ := hH
  -- mov %r12d,%edx
  have e12 : gpr32 f 12 = BitVec.ofNat 32 S := by
    unfold gpr32; rw [hG, h12]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [e12] at hgpr
  -- mov $0xb,%esi; mov %rbx,%rdi
  xstep Hc
  xstep Hc
  have hf3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have hf5 : (f .GPR)[5]! = BitVec.ofNat 64 (S + 2) := by xreg; exact h5
  have hf12 : (f .GPR)[12]! = BitVec.ofNat 64 S := by xreg; exact h12
  have hf13 : (f .GPR)[13]! = T := by xreg; exact h13
  have hf7 : (f .GPR)[7]! = e.j := by xreg; exact h3
  have hf2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 (S : Int) := by
    xreg; apply BitVec.eq_of_toNat_eq; simp
  have hf4 : (f .GPR)[4]! = sp - 72 := by xreg; exact h4
  have hf6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 11 := by xreg; rfl
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  rw [ptsN_eq_bytes 8 (sp - 72 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d35c#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [hf4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 72 - 8 := by xreg; rw [hf4]
  have hcl : XGC e f &load_stack#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact hf7⟩
  ihave HS := load_stack_spec (e := e) (Φ := Φ) (E := E) (n := n - 10) (f := f) (s := s) (rd := 11) (k := (S : Int))
    hcl (by omega) (by xreg; exact hf6) (by xreg; exact hf2) (by decide) (by omega) (by omega) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact hf3
  have g5 : (f2 .GPR)[5]! = BitVec.ofNat 64 (S + 2) := by rw [hk2 5 (by decide)]; xreg; exact hf5
  have g12 : (f2 .GPR)[12]! = BitVec.ofNat 64 S := by rw [hk2 12 (by decide)]; xreg; exact hf12
  have g13 : (f2 .GPR)[13]! = T := by rw [hk2 13 (by decide)]; xreg; exact hf13
  replace h42 : (f2 .GPR)[4]! = sp - 72 := by rw [h42]; bv_omega
  subst hra1
  clear hgpr hcfg hrip hcl hk2 hf2 hf4 hf6 hf7 hG1
  have hl1 := xg_loadStack_len 11 (S : Int) e.i s
  generalize hs1 : (Jit.jexec (Jit.loadStack 11 (S : Int)) e.i s).2 = s1 at *
  rw [show n - 10 + 1 = n - 7 - 2 by omega]
  ihave HW := xgW_pop (e := e) (n := n - 7) (sp := sp - 56) (s := s1) 2 (by omega) (by omega) $$ [Hs2 HW]
  · rw [show sp - 56 - BitVec.ofNat 64 (8 * 2) = sp - 72 by bv_omega]; iframe
  have hV2 : xd2V e (f2 .GPR) sp (S + 2) (f2 .GPR)[14]! (f2 .GPR)[15]! (f2 .GPR) :=
    ⟨h42, g3, g5, rfl, rfl, rfl, rfl⟩
  iapply (xd2_sA hcfg2 hrip2 hV2 g12 (by omega) (by omega) (by omega)) $$ Hc HP HW
  iintro %f3 %⟨hc3, hr3, hV3⟩ HW
  rw [ho] at hV3
  iapply (xd2_sB hc3 hr3 hV3 (by omega) (by simp [xdpP]; omega)) $$ Hc HP HW
  iintro %f4 %⟨hc4, hr4, hV4⟩ HW
  have L := xd2_sC (e := e) (Φ := Φ) (E := E) (s := xdpP (xdpP s1 0x4c#8) 0x89#8)
    (n := n) (o := o) (k := e.fi.fc.nlocals + (S + 2)) hc4 hr4 hV4 (by omega)
    (by omega) (by omega) ho2 (by simp [xdpP]; omega)
  have hH6 : ∀ G : Vector (BitVec 64) 16, ∀ m, xd2V e (f2 .GPR) sp (S + 2) (BitVec.ofNat 64 o) m G →
      xd2H e sp T S G := by
    intro G m hv; obtain ⟨v4, v3, v5, -, -, v12, v13⟩ := hv
    exact ⟨v4, v3, v5, v12.trans g12, v13.trans g13⟩
  by_cases hlt : o < 128
  · rw [if_pos hlt, if_pos hlt] at L
    iapply L $$ Hc HP HW
    iintro %f5 %m5 %⟨hc5, hr5, hV5⟩ HW
    iapply (xd2_sD hc5 hr5 hV5 (by omega) (by simp [xdpP]; omega)) $$ Hc HP HW
    iintro %f6 %m6 %⟨hc6, hr6, hV6⟩ HW
    rw [if_pos hlt, if_pos hlt]
    have hS : xdpP (xdpP (xdpP (xdpP s1 0x4c#8) 0x89#8) 0x5b#8) (BitVec.ofNat 8 o) =
        { s1 with buf := s1.buf ++ ([0x4c#8, 0x89#8, 0x5b#8] ++ [BitVec.ofNat 8 o]) } := by
      simp [xdpP]
    rw [← hS]
    iapply K $$ %f6 %⟨hc6, hr6, hH6 _ _ hV6⟩ HW
  · rw [if_neg hlt, if_neg hlt] at L
    iapply L $$ Hc HP HW
    iintro %f5 %m5 %⟨hc5, hr5, hV5⟩ HW
    iapply (xd2_E hc5 hr5 hV5 (by omega) (by simp [xdpP]; omega)) $$ Hc HP HW
    iintro %f6 %m6 %⟨hc6, hr6, hV6⟩ HW
    rw [if_neg hlt, if_neg hlt]
    have hS : { xdpP (xdpP (xdpP s1 0x4c#8) 0x89#8) 0x9b#8 with
        buf := (xdpP (xdpP (xdpP s1 0x4c#8) 0x89#8) 0x9b#8).buf ++ Jit.le32 (BitVec.ofNat 32 o) } =
        { s1 with buf := s1.buf ++ ([0x4c#8, 0x89#8, 0x9b#8] ++ Jit.le32 (BitVec.ofNat 32 o)) } := by
      simp [xdpP]
    rw [← hS]
    iapply K $$ %f6 %⟨hc6, hr6, hH6 _ _ hV6⟩ HW

theorem xd2St_len (i : Jit.JIn) (s : Jit.JS) (S : Nat) :
    (xd2Post (xd2St i s S) S).buf.length ≤ s.buf.length + 20 := by
  have h1 := xg_loadStack_len 11 (S : Int) i s
  have h2 := xg_emitB_len 0 1 0x89 11 true 3 (((i.fc.nlocals : Int) + ((S + 2 : Nat) : Int)) * 8)
  have h3 : (xd2Post (xd2St i s S) S).buf = (Jit.jexec (Jit.loadStack 11 (S : Int)) i s).2.buf ++
      Jit.emitB 0 1 0x89 11 true 3 (((i.fc.nlocals : Int) + ((S + 2 : Nat) : Int)) * 8) := rfl
  rw [h3, List.length_append]
  omega

theorem xd2_lea (x : BitVec 64) {S : Nat} (h : x.setWidth 32 = BitVec.ofInt 32 ((S + 2 : Nat) : Int))
    (hS : S + 2 < 2 ^ 31) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (x + 18446744073709551614#64)) = BitVec.ofNat 64 S := by
  rw [BitVec.ofInt_natCast] at h
  have h' := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h'
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  generalize x.toNat = a at *
  have e1 : (18446744073709551614 : Nat) % 2 ^ 64 = 2^32 * (2^32 - 1) + (2^32 - 2) := by decide
  rw [e1]
  omega

set_option maxHeartbeats 16000000 in
spec_holds gen_dup2_spec := by
  obtain ⟨S, rfl⟩ : ∃ S : Nat, d = ((S + 2 : Nat) : Int) := ⟨(d - 2).toNat, by omega⟩
  have hD : S + 3 < e.fi.fc.maxStack := by omega
  unfold XGSpec XGSpecR
  rw [xd2_model]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40d330#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hms := e.hms
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal ⊢
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xd2Code_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  ihave ⟨Hf, HW⟩ := xgW_push 7 (by omega) $$ HW
  ihave ⟨P0, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, P4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, P5⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w6, P6⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - BitVec.ofNat 64 (8 * 7) = sp - 56 by rfl, show sp - 56 + 8 = sp - 48 by bv_omega,
    show sp - 48 + 8 = sp - 40 by bv_omega, show sp - 40 + 8 = sp - 32 by bv_omega,
    show sp - 32 + 8 = sp - 24 by bv_omega, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega]
  -- push r15
  rw [ptsN_eq_bytes 8 (sp - 8) w6]
  xstep Hc with P6 writes (bytesOf 8 Gr[15]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  -- push r14
  rw [ptsN_eq_bytes 8 (sp - 16) w5, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P5 writes (bytesOf 8 Gr[14]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- push r13
  rw [ptsN_eq_bytes 8 (sp - 24) w4, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P4 writes (bytesOf 8 Gr[13]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- push r12
  rw [ptsN_eq_bytes 8 (sp - 32) w3, show sp - 32 = sp - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P3 writes (bytesOf 8 Gr[12]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- lea -0x2(%rsi),%r12d
  xstep Hc
  -- push rbp
  rw [ptsN_eq_bytes 8 (sp - 40) w2, show sp - 40 = sp - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- movslq %esi,%rbp
  have e6 : gpr32 f 6 = BitVec.ofInt 32 ((S + 2 : Nat) : Int) := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6] at hgpr
  -- push rbx
  rw [ptsN_eq_bytes 8 (sp - 48) w1, show sp - 48 = sp - 8 - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P1 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- lea 0x2(%rbp),%r13; mov %rdi,%rbx; sub $0x18,%rsp
  xstep Hc
  xstep Hc
  xstep Hc
  have hH : xd2H e sp (BitVec.ofNat 64 (S + 4)) S (f .GPR) := by
    refine ⟨by xreg; bv_omega, by xreg; exact h7, by xreg; exact xsl_sext (by omega), ?_, ?_⟩
    · xreg; exact xd2_lea _ h6 (by omega)
    · xreg; rw [xsl_sext (by omega)]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; try omega
  clear hgpr
  ihave P1 := ptsN_of_bytes $$ P1
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P4 := ptsN_of_bytes $$ P4
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P6 := ptsN_of_bytes $$ P6
  rw [show sp - 8 - 8 - 8 - 8 - 8 - 8 = sp - 48 by bv_omega, show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega,
    show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega, show sp - 8 - 8 - 8 = sp - 24 by bv_omega,
    show sp - 8 - 8 = sp - 16 by bv_omega]
  iapply (xd2_it (S := S) hcfg hrip hH hal hn (by omega) (by omega)) $$ Hc HP HW
  iintro %f1 %⟨hc1, hr1, hH1⟩ HW
  iapply (xd2_tl hc1 hr1 hH1 (by omega)) $$ Hc HW
  iintro %f2 %⟨hc2, hr2, hH2⟩ HW
  rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)] at hr2
  have hl2 := xd2St_len e.i s S
  iapply (xd2_it (S := S + 1) hc2 hr2 hH2 hal hn (by omega) (by omega)) $$ Hc HP HW
  iintro %f3 %⟨hc3, hr3, hH3⟩ HW
  iapply (xd2_tl hc3 hr3 hH3 (by omega)) $$ Hc HW
  iintro %f4 %⟨hc4, hr4, hH4⟩ HW
  rw [if_pos (by rw [show S + 1 + 3 = S + 4 by omega])] at hr4
  iapply (xd2_epi hn hc4 hr4 hH4.1 hsp hn8 hpm) $$ Hc HW P0 P1 P2 P3 P4 P5 P6 Hr Hk

end SafeJIT.X86.Sep
