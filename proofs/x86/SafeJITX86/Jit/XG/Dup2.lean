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

end SafeJIT.X86.Sep
