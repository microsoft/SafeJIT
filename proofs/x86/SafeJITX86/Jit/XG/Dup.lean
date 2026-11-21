import SafeJITX86.Jit.XG.DupD
import SafeJITX86.Jit.XG.SetLocal

/-! `gen_dup` (`src/x86_64/jit.c`): the `stype`/`ssrc` update, the epilogue, and the spec. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The state after `gen_dup` (from the state `s2` after the store). -/
def xdpPost (s2 : Jit.JS) (D : Nat) : Jit.JS :=
  { s2 with stype := s2.stype.set (D + 1) (s2.stype.getD D 0),
            ssrc := s2.ssrc.set (D + 1) (s2.ssrc.getD D (-1)) }

theorem xdp_a1 (ps : BitVec 64) (D : Nat) :
    ps + BitVec.ofNat 64 (D + 1) + 18446744073709551615#64 = ps + BitVec.ofNat 64 D := by
  rw [show BitVec.ofNat 64 (D + 1) = BitVec.ofNat 64 D + 1#64 by
    apply BitVec.eq_of_toNat_eq; simp]
  bv_omega

theorem xdp_a4 (pq : BitVec 64) (D : Nat) :
    pq + BitVec.ofNat 64 (D + 1) <<< 2#2 + 18446744073709551612#64 = pq + BitVec.ofNat 64 (4 * D) := by
  have : BitVec.ofNat 64 (D + 1) <<< 2#2 = BitVec.ofNat 64 (4 * D) + 4#64 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]
    omega
  rw [this]; bv_omega

theorem xdp_a5 (pq : BitVec 64) (D : Nat) :
    pq + BitVec.ofNat 64 (D + 1) <<< 2#2 = pq + BitVec.ofNat 64 (4 * (D + 1)) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

variable [G : EngineGS]

set_option maxHeartbeats 16000000 in
/-- From `0x40d0e5`: `stype[d] = stype[d-1]`, `ssrc[d] = ssrc[d-1]`, and the epilogue. -/
theorem xdp_tail {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s2 : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {D : Nat} {r12v m : BitVec 64}
    (hn : 42 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40d0e5#64)
    (hV : xdpV e Gr sp (D + 1) r12v m (f .GPR))
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (hpm : pm.r = true)
    (hD : D + 1 < e.fi.fc.maxStack) :
    ⊢ codeAt 0x40d060#64 xdpCode -∗ xgW e (n - 5) (sp - 40) s2 -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[12]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[13]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[14]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (xdpPost s2 D))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HW P1 P2 P3 P4 P5 Hr Hk
  have hms := e.hms
  generalize hG : f .GPR = G0 at *
  obtain ⟨h4, h3, h5, -, -, h15⟩ := hV
  ihave ⟨%htl, HT, HW⟩ := xgW_types $$ HW
  unfold xjTypes
  ihave ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩ := HT
  have hDs : D + 1 < s2.stype.length := by rw [htl.1, e.hfc]; omega
  have hDq : D + 1 < s2.ssrc.length := by rw [htl.2.1, e.hfc]; omega
  -- mov 0x140(%rbx),%rax
  rw [ptsN_eq_bytes 8 (e.j + 320#64) ps]
  xstep Hc with Pps (v := ps)
  all_goals try (rw [h3])
  all_goals try pside
  -- movzbl -1(%rax,%rbp),%edx
  ihave ⟨Pk, Ms⟩ := xg_mset8 (k := D) (by simp; omega) $$ Ms
  have hv : (s2.stype.map (BitVec.ofNat 8))[D]'(by simp; omega) = BitVec.ofNat 8 s2.stype[D] := by
    simp only [List.getElem_map]
  rw [hv, ptsN_eq_bytes 1 (ps + BitVec.ofNat 64 D) _]
  xstep Hc with Pk (v := (BitVec.ofNat 8 s2.stype[D] : BitVec (8 * 1)))
  all_goals try (rw [h5, xdp_a1])
  all_goals try pside
  ihave Pk := ptsN_of_bytes $$ Pk
  ihave Ms := Ms $$ Pk
  have hMs : mblock ps s2.stype.length ((s2.stype.map (BitVec.ofNat 8)).set D (BitVec.ofNat 8 s2.stype[D])) =
      mblock ps s2.stype.length (s2.stype.map (BitVec.ofNat 8)) := by
    rw [← hv, List.set_getElem_self]
  ihave Ms := xg_cv hMs $$ Ms
  have a4 : (f .GPR)[4]! = sp - 40 := by xreg; exact h4
  have a5 : (f .GPR)[5]! = BitVec.ofNat 64 (D + 1) := by xreg; exact h5
  have a3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have a0 : (f .GPR)[0]! = ps := by xreg
  have a2 : (f .GPR)[2]! = BitVec.setWidth 64 (BitVec.ofNat 8 s2.stype[D]) := by xreg
  have ak : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = G0[i]! := by
    intro i hi i3 i5
    have hi0 : i ≠ 0 := by rintro rfl; simp [calleeSaved] at hi
    have hi2 : i ≠ 2 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  -- mov %dl,(%rax,%rbp)
  have hgd : s2.stype.getD D 0 = s2.stype[D] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show D < s2.stype.length by omega)]
  have hd8 : BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 8 s2.stype[D])) = BitVec.ofNat 8 (s2.stype.getD D 0) := by
    rw [hgd]; apply BitVec.eq_of_toNat_eq; simp
  ihave ⟨Pk, Ms⟩ := xg_mset8 (k := D + 1) (by simp; omega) $$ Ms
  rw [ptsN_eq_bytes 1 (ps + BitVec.ofNat 64 (D + 1)) _]
  xstep Hc with Pk writes (bytesOf 1 ((BitVec.ofNat 8 (s2.stype.getD D 0) : BitVec 8) : BitVec (8 * 1)))
  all_goals try (rw [a0, a5])
  all_goals try (rw [a2, hd8])
  all_goals try pside
  ihave Pk := ptsN_of_bytes $$ Pk
  ihave Ms := Ms $$ Pk
  have b4 : (f .GPR)[4]! = sp - 40 := by first | exact a4 | (rw [hgpr]; exact a4)
  have b5 : (f .GPR)[5]! = BitVec.ofNat 64 (D + 1) := by first | exact a5 | (rw [hgpr]; exact a5)
  have b3 : (f .GPR)[3]! = e.j := by first | exact a3 | (rw [hgpr]; exact a3)
  have bk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = G0[i]! := by
    first | exact ak | (rw [hgpr]; exact ak)
  try clear hgpr
  generalize hG2 : f .GPR = G2 at *
  -- mov 0x148(%rbx),%rax
  rw [ptsN_eq_bytes 8 (e.j + 328#64) pq]
  xstep Hc with Ppq (v := pq)
  all_goals try (rw [b3])
  all_goals try pside
  -- mov -4(%rax,%rbp,4),%edx
  ihave ⟨Pq, Mq⟩ := xg_mset32 (k := D) (by simp; omega) $$ Mq
  rw [ptsN_eq_bytes 4 (pq + BitVec.ofNat 64 (4 * D)) _]
  xstep Hc with Pq (v := (s2.ssrc.map (BitVec.ofInt 32))[D]'(by simp; omega))
  all_goals try (rw [b5, xdp_a4 pq D])
  all_goals try pside
  ihave Pq := ptsN_of_bytes $$ Pq
  ihave Mq := Mq $$ Pq
  have hvq : (s2.ssrc.map (BitVec.ofInt 32))[D]'(by simp; omega) = BitVec.ofInt 32 s2.ssrc[D] := by
    simp only [List.getElem_map]
  have hMq : mblock pq (4 * s2.ssrc.length) (xjI32 ((s2.ssrc.map (BitVec.ofInt 32)).set D
      ((s2.ssrc.map (BitVec.ofInt 32))[D]'(by simp; omega)))) =
      mblock pq (4 * s2.ssrc.length) (xjI32 (s2.ssrc.map (BitVec.ofInt 32))) := by
    rw [List.set_getElem_self]
  ihave Mq := xg_cv hMq $$ Mq
  have c4 : (f .GPR)[4]! = sp - 40 := by xreg; exact b4
  have c5 : (f .GPR)[5]! = BitVec.ofNat 64 (D + 1) := by xreg; exact b5
  have c3 : (f .GPR)[3]! = e.j := by xreg; exact b3
  have c0 : (f .GPR)[0]! = pq := by xreg
  have c2 : (f .GPR)[2]! = BitVec.setWidth 64 (BitVec.ofInt 32 s2.ssrc[D]) := by
    xreg; simp only [List.getElem_map]
  have ck : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = G0[i]! := by
    intro i hi i3 i5
    have hi0 : i ≠ 0 := by rintro rfl; simp [calleeSaved] at hi
    have hi2 : i ≠ 2 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact bk i hi i3 i5
  clear hgpr
  generalize hG3 : f .GPR = G3 at *
  -- mov %edx,(%rax,%rbp,4)
  have hgq : s2.ssrc.getD D (-1) = s2.ssrc[D] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show D < s2.ssrc.length by omega)]
  have e2 : gpr32 f 2 = BitVec.ofInt 32 (s2.ssrc.getD D (-1)) := by
    simp only [gpr32, hG3, c2, hgq]; apply BitVec.eq_of_toNat_eq; simp
  ihave ⟨Pq, Mq⟩ := xg_mset32 (k := D + 1) (by simp; omega) $$ Mq
  rw [ptsN_eq_bytes 4 (pq + BitVec.ofNat 64 (4 * (D + 1))) _]
  xstep Hc with Pq writes (bytesOf 4 (BitVec.ofInt 32 (s2.ssrc.getD D (-1))))
  all_goals try (rw [c0, c5, xdp_a5])
  all_goals try (rw [e2])
  all_goals try pside
  ihave Pq := ptsN_of_bytes $$ Pq
  ihave Mq := Mq $$ Pq
  have d4 : (f .GPR)[4]! = sp - 40 := by first | exact c4 | (rw [hgpr]; exact c4)
  have d15 : (f .GPR)[15]! = Gr[15]! := by
    have : (f .GPR)[15]! = G0[15]! := by
      first | exact ck 15 (by decide) (by decide) (by decide) | (rw [hgpr]; exact ck 15 (by decide) (by decide) (by decide))
    rw [this, h15]
  try clear hgpr
  generalize hG4 : f .GPR = G4 at *
  -- pop %rbx
  rw [ptsN_eq_bytes 8 (sp - 40) Gr[3]!]
  xstep Hc with P1 (v := Gr[3]!)
  all_goals try (rw [d4])
  all_goals try mside
  have a4 : (f .GPR)[4]! = sp - 32 := by xreg; rw [d4]; bv_omega
  have ak : ∀ i ∈ [3, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi; simp at hi; rcases hi with rfl | rfl
    · xreg
    · xreg; exact d15
  clear hgpr
  generalize hG5 : f .GPR = G5 at *
  -- pop %rbp
  rw [ptsN_eq_bytes 8 (sp - 32) Gr[5]!]
  xstep Hc with P2 (v := Gr[5]!)
  all_goals try (rw [a4])
  all_goals try mside
  have a4' : (f .GPR)[4]! = sp - 24 := by xreg; rw [a4]; bv_omega
  have ak : ∀ i ∈ [3, 5, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi; simp at hi; rcases hi with rfl | rfl | rfl
    · xreg; exact ak 3 (by decide)
    · xreg
    · xreg; exact ak 15 (by decide)
  clear hgpr a4
  generalize hG6 : f .GPR = G6 at *
  -- pop %r12
  rw [ptsN_eq_bytes 8 (sp - 24) Gr[12]!]
  xstep Hc with P3 (v := Gr[12]!)
  all_goals try (rw [a4'])
  all_goals try mside
  have a4 : (f .GPR)[4]! = sp - 16 := by xreg; rw [a4']; bv_omega
  have ak : ∀ i ∈ [3, 5, 12, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl
    · xreg; exact ak 3 (by decide)
    · xreg; exact ak 5 (by decide)
    · xreg
    · xreg; exact ak 15 (by decide)
  clear hgpr a4'
  generalize hG7 : f .GPR = G7 at *
  -- pop %r13
  rw [ptsN_eq_bytes 8 (sp - 16) Gr[13]!]
  xstep Hc with P4 (v := Gr[13]!)
  all_goals try (rw [a4])
  all_goals try mside
  have a4' : (f .GPR)[4]! = sp - 8 := by xreg; rw [a4]; bv_omega
  have ak : ∀ i ∈ [3, 5, 12, 13, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl | rfl
    · xreg; exact ak 3 (by decide)
    · xreg; exact ak 5 (by decide)
    · xreg; exact ak 12 (by decide)
    · xreg
    · xreg; exact ak 15 (by decide)
  clear hgpr a4
  generalize hG8 : f .GPR = G8 at *
  -- pop %r14
  rw [ptsN_eq_bytes 8 (sp - 8) Gr[14]!]
  xstep Hc with P5 (v := Gr[14]!)
  all_goals try (rw [a4'])
  all_goals try mside
  have a4 : (f .GPR)[4]! = sp := by xreg; rw [a4']; bv_omega
  have ak : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi; simp [calleeSaved] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · xreg; exact ak 3 (by decide)
    · xreg; exact ak 5 (by decide)
    · xreg; exact ak 12 (by decide)
    · xreg; exact ak 13 (by decide)
    · xreg
    · xreg; exact ak 15 (by decide)
  clear hgpr a4'
  generalize hG9 : f .GPR = G9 at *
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
  iapply Hk $$ %f %hret [HW Ms Mq Ml Pps Ppq Ppl P1 P2 P3 P4 P5] Hr
  isplitr
  · ipureintro; trivial
  ihave Pps := ptsN_of_bytes $$ Pps
  ihave Ppq := ptsN_of_bytes $$ Ppq
  have hMs : mblock ps s2.stype.length ((s2.stype.map (BitVec.ofNat 8)).set (D + 1) (BitVec.ofNat 8 (s2.stype.getD D 0))) =
      mblock ps (s2.stype.set (D + 1) (s2.stype.getD D 0)).length
        ((s2.stype.set (D + 1) (s2.stype.getD D 0)).map (BitVec.ofNat 8)) := by simp [List.map_set]
  ihave Ms := xg_cv hMs $$ Ms
  have hMq : mblock pq (4 * s2.ssrc.length) (xjI32 ((s2.ssrc.map (BitVec.ofInt 32)).set (D + 1)
      (BitVec.ofInt 32 (s2.ssrc.getD D (-1))))) =
      mblock pq (4 * (s2.ssrc.set (D + 1) (s2.ssrc.getD D (-1))).length)
        (xjI32 ((s2.ssrc.set (D + 1) (s2.ssrc.getD D (-1))).map (BitVec.ofInt 32))) := by simp [List.map_set]
  ihave Mq := xg_cv hMq $$ Mq
  have hinv' : xjTyInv (s2.stype.set (D + 1) (s2.stype.getD D 0)) (s2.ssrc.set (D + 1) (s2.ssrc.getD D (-1)))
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
  iapply (xgW_pop (e := e) 5 (by omega) (by omega))
  rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 from rfl]
  isplitl [P1 P2 P3 P4 P5]
  · ihave P1 := ptsN_of_bytes $$ P1
    ihave P2 := ptsN_of_bytes $$ P2
    ihave P3 := ptsN_of_bytes $$ P3
    ihave P4 := ptsN_of_bytes $$ P4
    ihave P5 := ptsN_of_bytes $$ P5
    iapply slots_succ.2
    isplitl [P1]
    · iexists _; iexact P1
    rw [show sp - 40 + 8 = sp - 32 by bv_omega]
    iapply slots_succ.2
    isplitl [P2]
    · iexists _; iexact P2
    rw [show sp - 32 + 8 = sp - 24 by bv_omega]
    iapply slots_succ.2
    isplitl [P3]
    · iexists _; iexact P3
    rw [show sp - 24 + 8 = sp - 16 by bv_omega]
    iapply slots_succ.2
    isplitl [P4]
    · iexists _; iexact P4
    rw [show sp - 16 + 8 = sp - 8 by bv_omega]
    iapply slots_succ.2
    isplitl [P5]
    · iexists _; iexact P5
    iapply slots_zero
  unfold xdpPost
  iapply HW
  · ipureintro; simp
  iexists ps, pq, pl
  isplitr
  · ipureintro; exact hinv'
  iframe

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- From `0x40d136` (`xor %r13d,%r13d`): the `put32` loop. -/
theorem xdp_E {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {o : Nat} {m : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d136#64) (hV : xdpV e Gr sp D (BitVec.ofNat 64 o) m (f .GPR))
    (hn : 24 ≤ n) (hl : s.buf.length + 19 < 2 ^ 29) :
    ⊢ codeAt 0x40d060#64 xdpCode -∗ gP e Φ -∗ xgW e (n - 5) (sp - 40) s -∗
      xdpKA E Φ e n Gr sp D (BitVec.ofNat 64 o) 0x40d0e5#64
        { s with buf := s.buf ++ Jit.le32 (BitVec.ofNat 32 o) } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  generalize hG : f .GPR = G0 at *
  xstep Hc
  have hV' : xdpV e Gr sp D (BitVec.ofNat 64 o) (BitVec.ofNat 64 (8 * 0)) (f .GPR) := by
    obtain ⟨v4, v3, v5, v12, v13, v15⟩ := hV
    exact ⟨by xreg; exact v4, by xreg; exact v3, by xreg; exact v5, by xreg; exact v12,
      by xreg; try decide, by xreg; exact v15⟩
  have L := xdp_L (e := e) (Φ := Φ) (E := E) (Gr := Gr) (sp := sp) (D := D) (o := o) hn 3 0 s f (by omega)
    hcfg hrip hV' (by omega)
  rw [List.drop_zero] at L
  iapply L $$ Hc HP HW K

theorem xdp_bytes (o : Nat) (h1 : 1 ≤ o) (h2 : o < 2 ^ 31) :
    Jit.emitB 0 1 0x89 11 true 3 (o : Int) =
      [0x4c#8, 0x89#8, if o < 128 then 0x5b#8 else 0x9b#8] ++
        (if o < 128 then [BitVec.ofNat 8 o] else Jit.le32 (BitVec.ofNat 32 o)) := by
  by_cases h : o < 128
  · have hm : Jit.modOf 3 (o : Int) = 1 := by
      unfold Jit.modOf; rw [if_neg (by omega), if_pos (by omega)]
    simp only [Jit.emitB, Jit.memB, hm, if_pos h]
    simp [Jit.rexOf, Jit.RSP]
  · have hm : Jit.modOf 3 (o : Int) = 2 := by
      unfold Jit.modOf; rw [if_neg (by omega), if_neg (by omega)]
    simp only [Jit.emitB, Jit.memB, hm, if_neg h]
    simp [Jit.rexOf, Jit.RSP]

set_option maxRecDepth 100000 in
theorem xdp_model (D : Nat) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.genDup ((D + 1 : Nat) : Int)) i s =
      ((), xdpPost { (Jit.jexec (Jit.loadStack 11 (D : Int)) i s).2 with
        buf := (Jit.jexec (Jit.loadStack 11 (D : Int)) i s).2.buf ++
          Jit.emitB 0 1 0x89 11 true 3 (((i.fc.nlocals + (D + 1) : Nat) : Int) * 8) } D) := by
  have h0 : Jit.jexec (Jit.genDup ((D + 1 : Nat) : Int)) i s =
      ((), let s2 := (Jit.jexec (Jit.emit 0 1 0x89 11 true 3 (((i.fc.nlocals : Int) + ((D + 1 : Nat) : Int)) * 8)) i
          (Jit.jexec (Jit.loadStack 11 (((D + 1 : Nat) : Int) - 1)) i s).2).2
        { s2 with stype := s2.stype.set ((D + 1 : Nat) : Int).toNat (s2.stype.getD (((D + 1 : Nat) : Int) - 1).toNat 0),
                  ssrc := s2.ssrc.set ((D + 1 : Nat) : Int).toNat (s2.ssrc.getD (((D + 1 : Nat) : Int) - 1).toNat (-1)) }) := rfl
  rw [h0, show (((D + 1 : Nat) : Int) - 1) = D by omega, Int.toNat_natCast, Int.toNat_natCast, Jit.jexec_emit]
  simp only [xdpPost]
  rw [show ((i.fc.nlocals : Int) + ((D + 1 : Nat) : Int)) * 8 = (((i.fc.nlocals + (D + 1) : Nat) : Int)) * 8 by omega]

variable [SafeJIT.Holds load_stack_spec.Stmt]

set_option maxHeartbeats 16000000 in
spec_holds gen_dup_spec := by
  obtain ⟨D, rfl⟩ : ∃ D : Nat, d = ((D + 1 : Nat) : Int) := ⟨(d - 1).toNat, by omega⟩
  have hD : D + 1 < e.fi.fc.maxStack := by omega
  unfold XGSpec XGSpecR
  rw [xdp_model]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40d060#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hms := e.hms
  have hnl := e.hnl
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal ⊢
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xdpCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  ihave ⟨Hf, HW⟩ := xgW_push 5 (by omega) $$ HW
  rw [show n - 5 = n - 6 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, P4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, P5⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 by rfl, show sp - 40 - 8 = sp - 48 by bv_omega,
    show sp - 40 + 8 = sp - 32 by bv_omega, show sp - 32 + 8 = sp - 24 by bv_omega,
    show sp - 24 + 8 = sp - 16 by bv_omega, show sp - 16 + 8 = sp - 8 by bv_omega]
  -- push r14
  rw [ptsN_eq_bytes 8 (sp - 8) w5]
  xstep Hc with P5 writes (bytesOf 8 Gr[14]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  -- push r13
  rw [ptsN_eq_bytes 8 (sp - 16) w4, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P4 writes (bytesOf 8 Gr[13]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- push r12
  rw [ptsN_eq_bytes 8 (sp - 24) w3, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P3 writes (bytesOf 8 Gr[12]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- push rbp
  rw [ptsN_eq_bytes 8 (sp - 32) w2, show sp - 32 = sp - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- movslq %esi,%rbp
  have e6 : gpr32 f 6 = BitVec.ofInt 32 ((D + 1 : Nat) : Int) := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6] at hgpr
  -- mov $0xb,%esi
  xstep Hc
  -- push rbx
  rw [ptsN_eq_bytes 8 (sp - 40) w1, show sp - 40 = sp - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P1 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- lea -1(%rbp),%edx
  xstep Hc
  -- mov %rdi,%rbx
  xstep Hc
  have hf5 : (f .GPR)[5]! = BitVec.ofNat 64 (D + 1) := by xreg; exact xsl_sext (by omega)
  have hf3 : (f .GPR)[3]! = e.j := by xreg; exact h7
  have hf7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  have hf15 : (f .GPR)[15]! = Gr[15]! := by xreg
  have hf2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 (D : Int) := by
    xreg; rw [xsl_sext (by omega), xsl_r13 (by omega)]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have hf4 : (f .GPR)[4]! = sp - 40 := by xreg; bv_omega
  have hf6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 11 := by xreg; rfl
  generalize hG1 : f .GPR = G1 at *
  rw [ptsN_eq_bytes 8 (sp - 48) w0, show sp - 48 = sp - 40 - 8 by bv_omega]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d07b#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [hf4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; bv_omega
  have hcl : XGC e f &load_stack#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact hf7⟩
  ihave HS := load_stack_spec (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f) (s := s) (rd := 11) (k := D)
    hcl (by omega) (by xreg; exact hf6) (by xreg; exact hf2) (by decide) (by omega) (by omega) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact hf3
  have g5 : (f2 .GPR)[5]! = BitVec.ofNat 64 (D + 1) := by rw [hk2 5 (by decide)]; xreg; exact hf5
  have g15 : (f2 .GPR)[15]! = Gr[15]! := by rw [hk2 15 (by decide)]; xreg; exact hf15
  replace h42 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; bv_omega
  subst hra1
  clear hgpr hcfg hrip hcl hk2 hf2 hf4 hf6 hf7 hG1
  have hl1 := xg_loadStack_len 11 D e.i s
  generalize hs1 : (Jit.jexec (Jit.loadStack 11 (D : Int)) e.i s).2 = s1 at *
  rw [show n - 6 + 1 = n - 5 by omega]
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P4 := ptsN_of_bytes $$ P4
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P1 := ptsN_of_bytes $$ P1
  rw [show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega, show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega,
    show sp - 8 - 8 - 8 = sp - 24 by bv_omega, show sp - 8 - 8 = sp - 16 by bv_omega]
  have hV2 : xdpV e Gr sp (D + 1) (f2 .GPR)[12]! (f2 .GPR)[13]! (f2 .GPR) :=
    ⟨h42, g3, g5, rfl, rfl, g15⟩
  rw [show e.i.fc.nlocals = e.fi.fc.nlocals by rw [e.hfc]]
  generalize ho : (e.fi.fc.nlocals + (D + 1)) * 8 = o
  have ho1 : 1 ≤ o := by omega
  have ho2 : o < 2 ^ 31 := by omega
  rw [show (((e.fi.fc.nlocals + (D + 1) : Nat) : Int) * 8) = ((o : Nat) : Int) by omega, xdp_bytes o ho1 ho2]
  iapply (xdp_sA (D := D + 1) hcfg2 hrip2 hV2 (by omega) (by omega) (by omega)) $$ Hc HP HW
  iintro %f3 %⟨hc3, hr3, hV3⟩ HW
  rw [ho] at hV3
  iapply (xdp_sB hc3 hr3 hV3 (by omega) (by simp [xdpP]; omega)) $$ Hc HP HW
  iintro %f4 %⟨hc4, hr4, hV4⟩ HW
  have L := xdp_sC (e := e) (Φ := Φ) (E := E) (s := xdpP (xdpP s1 0x4c#8) 0x89#8)
    (n := n) (o := o) (k := e.fi.fc.nlocals + (D + 1)) hc4 hr4 hV4 (by omega)
    (by omega) (by omega) ho2 (by simp [xdpP]; omega)
  by_cases hlt : o < 128
  · rw [if_pos hlt, if_pos hlt] at L
    iapply L $$ Hc HP HW
    iintro %f5 %m5 %⟨hc5, hr5, hV5⟩ HW
    iapply (xdp_sD hc5 hr5 hV5 (by omega) (by simp [xdpP]; omega)) $$ Hc HP HW
    iintro %f6 %m6 %⟨hc6, hr6, hV6⟩ HW
    rw [if_pos hlt, if_pos hlt]
    have hS : xdpP (xdpP (xdpP (xdpP s1 0x4c#8) 0x89#8) 0x5b#8) (BitVec.ofNat 8 o) =
        { s1 with buf := s1.buf ++ ([0x4c#8, 0x89#8, 0x5b#8] ++ [BitVec.ofNat 8 o]) } := by
      simp [xdpP]
    rw [← hS]
    iapply (xdp_tail hn hc6 hr6 hV6 hsp hn8 hpm hD) $$ Hc HW P1 P2 P3 P4 P5 Hr Hk
  · rw [if_neg hlt, if_neg hlt] at L
    iapply L $$ Hc HP HW
    iintro %f5 %m5 %⟨hc5, hr5, hV5⟩ HW
    iapply (xdp_E hc5 hr5 hV5 (by omega) (by simp [xdpP]; omega)) $$ Hc HP HW
    iintro %f6 %m6 %⟨hc6, hr6, hV6⟩ HW
    rw [if_neg hlt, if_neg hlt]
    have hS : { xdpP (xdpP (xdpP s1 0x4c#8) 0x89#8) 0x9b#8 with
        buf := (xdpP (xdpP (xdpP s1 0x4c#8) 0x89#8) 0x9b#8).buf ++ Jit.le32 (BitVec.ofNat 32 o) } =
        { s1 with buf := s1.buf ++ ([0x4c#8, 0x89#8, 0x9b#8] ++ Jit.le32 (BitVec.ofNat 32 o)) } := by
      simp [xdpP]
    rw [← hS]
    iapply (xdp_tail hn hc6 hr6 hV6 hsp hn8 hpm hD) $$ Hc HW P1 P2 P3 P4 P5 Hr Hk

end SafeJIT.X86.Sep
