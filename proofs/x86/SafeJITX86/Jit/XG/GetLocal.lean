import SafeJITX86.Jit.XG.GetLocalD
import SafeJITX86.Jit.XG.Dup

/-! `gen_get_local` (`src/x86_64/jit.c`): the `stype`/`ssrc` update, the epilogue, and the spec. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The state after `gen_get_local` (from the state `s2` after the store). -/
def xglPost (s2 : Jit.JS) (l D : Nat) : Jit.JS :=
  { s2 with stype := s2.stype.set D (s2.ltype.getD l 0), ssrc := s2.ssrc.set D (l : Int) }

theorem xgl_a4 (pq : BitVec 64) (D : Nat) :
    pq + BitVec.ofNat 64 D <<< 2#2 = pq + BitVec.ofNat 64 (4 * D) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

variable [G : EngineGS]

set_option maxHeartbeats 16000000 in
/-- From `0x40da7a`: `stype[d] = ltype[l]`, `ssrc[d] = l`, and the epilogue. -/
theorem xgl_tail {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s2 : Jit.JS}
    {Gr Gx : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {l D : Nat} {r12v m : BitVec 64}
    (hn : 42 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40da7a#64)
    (hV : xglV e Gx sp D r12v m (f .GPR)) (hx : Gx[12]! = BitVec.ofNat 64 l)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (hpm : pm.r = true)
    (hlo : l < e.fi.fc.nlocals) (hD : D < e.fi.fc.maxStack) :
    ⊢ codeAt 0x40d9d0#64 xglCode -∗ xgW e (n - 7) (sp - 56) s2 -∗
      (∃ w : BitVec (8 * 8), ptsN (sp - 56) (.own 1) rwPerm 8 w) -∗
      ptsN (sp - 48) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 40) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 32) (.own 1) rwPerm 8 Gr[12]! -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[13]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[14]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[15]! -∗
      bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (xglPost s2 l D))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HW Pp P1 P2 P3 P4 P5 P6 Hr Hk
  have hms := e.hms
  have hnl := e.hnl
  generalize hG : f .GPR = G0 at *
  obtain ⟨h4, h3, h5, -, -, h12⟩ := hV
  rw [hx] at h12
  ihave ⟨%htl, HT, HW⟩ := xgW_types $$ HW
  unfold xjTypes
  ihave ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩ := HT
  have hDs : D < s2.stype.length := by rw [htl.1, e.hfc]; omega
  have hDq : D < s2.ssrc.length := by rw [htl.2.1, e.hfc]; omega
  have hLl : l < s2.ltype.length := by rw [htl.2.2.1, e.hfc]; omega
  -- mov 0x150(%rbx),%rdx
  rw [ptsN_eq_bytes 8 (e.j + 336#64) pl]
  xstep Hc with Ppl (v := pl)
  all_goals try (rw [h3])
  all_goals try pside
  -- movslq %r12d,%rax
  have e12 : gpr32 f 12 = BitVec.ofNat 32 l := by
    unfold gpr32; xreg; rw [h12]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [e12, cs_sext_ofNat (by omega)] at hgpr
  -- movzbl (%rdx,%rax,1),%edx
  ihave ⟨Pk, Ml⟩ := xg_mset8 (k := l) (by simp; omega) $$ Ml
  have hv : (s2.ltype.map (BitVec.ofNat 8))[l]'(by simp; omega) = BitVec.ofNat 8 s2.ltype[l] := by
    simp only [List.getElem_map]
  rw [hv, ptsN_eq_bytes 1 (pl + BitVec.ofNat 64 l) _]
  xstep Hc with Pk (v := (BitVec.ofNat 8 s2.ltype[l] : BitVec (8 * 1)))
  all_goals try (xreg; done)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try bv_omega)
  all_goals try pside
  ihave Pk := ptsN_of_bytes $$ Pk
  ihave Ml := Ml $$ Pk
  have hMl : mblock pl s2.ltype.length ((s2.ltype.map (BitVec.ofNat 8)).set l (BitVec.ofNat 8 s2.ltype[l])) =
      mblock pl s2.ltype.length (s2.ltype.map (BitVec.ofNat 8)) := by
    rw [← hv, List.set_getElem_self]
  ihave Ml := xg_cv hMl $$ Ml
  have a4 : (f .GPR)[4]! = sp - 56 := by xreg; exact h4
  have a5 : (f .GPR)[5]! = BitVec.ofNat 64 D := by xreg; exact h5
  have a3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have a12 : (f .GPR)[12]! = BitVec.ofNat 64 l := by xreg; exact h12
  have a2 : (f .GPR)[2]! = BitVec.setWidth 64 (BitVec.ofNat 8 s2.ltype[l]) := by xreg
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  -- mov 0x140(%rbx),%rax
  rw [ptsN_eq_bytes 8 (e.j + 320#64) ps]
  xstep Hc with Pps (v := ps)
  all_goals try (rw [a3])
  all_goals try pside
  -- mov %dl,(%rax,%rbp)
  have hgd : s2.ltype.getD l 0 = s2.ltype[l] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLl]
  have hd8 : BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 8 s2.ltype[l])) =
      BitVec.ofNat 8 (s2.ltype.getD l 0) := by
    rw [hgd]; apply BitVec.eq_of_toNat_eq; simp
  have b0 : (f .GPR)[0]! = ps := by xreg
  have b2 : (f .GPR)[2]! = BitVec.setWidth 64 (BitVec.ofNat 8 s2.ltype[l]) := by xreg; exact a2
  have b5 : (f .GPR)[5]! = BitVec.ofNat 64 D := by xreg; exact a5
  ihave ⟨Pk, Ms⟩ := xg_mset8 (k := D) (by simp; omega) $$ Ms
  rw [ptsN_eq_bytes 1 (ps + BitVec.ofNat 64 D) _]
  xstep Hc with Pk writes (bytesOf 1 ((BitVec.ofNat 8 (s2.ltype.getD l 0) : BitVec 8) : BitVec (8 * 1)))
  all_goals try (rw [b0, b5])
  all_goals try (rw [a5])
  all_goals try (rw [b2, hd8])
  all_goals try (rw [a2, hd8])
  all_goals try pside
  ihave Pk := ptsN_of_bytes $$ Pk
  ihave Ms := Ms $$ Pk
  have c4 : (f .GPR)[4]! = sp - 56 := by first | (xreg; exact a4) | (rw [hgpr]; xreg; exact a4) | (rw [hgpr]; exact a4)
  have c5 : (f .GPR)[5]! = BitVec.ofNat 64 D := by
    first | exact b5 | (rw [hgpr]; exact b5) | (xreg; exact a5) | (rw [hgpr]; xreg; exact a5)
  have c3 : (f .GPR)[3]! = e.j := by first | (rw [hgpr]; xreg; exact a3) | (xreg; exact a3) | (rw [hgpr]; exact a3)
  have c12 : (f .GPR)[12]! = BitVec.ofNat 64 l := by
    first | (rw [hgpr]; xreg; exact a12) | (xreg; exact a12) | (rw [hgpr]; exact a12)
  try clear hgpr
  generalize hG2 : f .GPR = G2 at *
  -- mov 0x148(%rbx),%rax
  rw [ptsN_eq_bytes 8 (e.j + 328#64) pq]
  xstep Hc with Ppq (v := pq)
  all_goals try (rw [c3])
  all_goals try pside
  -- mov %r12d,(%rax,%rbp,4)
  have d0 : (f .GPR)[0]! = pq := by xreg
  have d5 : (f .GPR)[5]! = BitVec.ofNat 64 D := by first | (xreg; done) | (xreg; exact c5)
  have e12 : gpr32 f 12 = BitVec.ofInt 32 (l : Int) := by
    unfold gpr32; xreg; rw [c12, BitVec.ofInt_natCast]; apply BitVec.eq_of_toNat_eq; simp; try omega
  ihave ⟨Pq, Mq⟩ := xg_mset32 (k := D) (by simp; omega) $$ Mq
  rw [ptsN_eq_bytes 4 (pq + BitVec.ofNat 64 (4 * D)) _]
  xstep Hc with Pq writes (bytesOf 4 (BitVec.ofInt 32 (l : Int)))
  all_goals try (rw [d0, d5, xgl_a4])
  all_goals try (rw [c5, xgl_a4])
  all_goals try (rw [e12])
  all_goals try pside
  ihave Pq := ptsN_of_bytes $$ Pq
  ihave Mq := Mq $$ Pq
  have d4 : (f .GPR)[4]! = sp - 56 := by
    first | (rw [hgpr]; xreg; exact c4) | (xreg; exact c4) | (rw [hgpr]; exact c4)
  try clear hgpr
  generalize hG3 : f .GPR = G3 at *
  -- add $8,%rsp
  xstep Hc
  have a4 : (f .GPR)[4]! = sp - 48 := by xreg; rw [d4]; bv_omega
  clear hgpr
  generalize hG4 : f .GPR = G4 at *
  -- pop %rbx
  rw [ptsN_eq_bytes 8 (sp - 48) Gr[3]!]
  xstep Hc with P1 (v := Gr[3]!)
  all_goals try (rw [a4])
  all_goals try mside
  have a4' : (f .GPR)[4]! = sp - 40 := by xreg; rw [a4]; bv_omega
  have ak : ∀ i ∈ [3], (f .GPR)[i]! = Gr[i]! := by
    intro i hi; simp at hi; subst hi; xreg
  clear hgpr a4
  generalize hG5 : f .GPR = G5 at *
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
  generalize hG6 : f .GPR = G6 at *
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
  generalize hG7 : f .GPR = G7 at *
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
  generalize hG8 : f .GPR = G8 at *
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
  generalize hG9 : f .GPR = G9 at *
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
  generalize hG10 : f .GPR = G10 at *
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
  iapply Hk $$ %f %hret [HW Ms Mq Ml Pps Ppq Ppl Pp P1 P2 P3 P4 P5 P6] Hr
  isplitr
  · ipureintro; trivial
  ihave Pps := ptsN_of_bytes $$ Pps
  ihave Ppq := ptsN_of_bytes $$ Ppq
  ihave Ppl := ptsN_of_bytes $$ Ppl
  have hMs : mblock ps s2.stype.length ((s2.stype.map (BitVec.ofNat 8)).set D (BitVec.ofNat 8 (s2.ltype.getD l 0))) =
      mblock ps (s2.stype.set D (s2.ltype.getD l 0)).length
        ((s2.stype.set D (s2.ltype.getD l 0)).map (BitVec.ofNat 8)) := by simp [List.map_set]
  ihave Ms := xg_cv hMs $$ Ms
  have hMq : mblock pq (4 * s2.ssrc.length) (xjI32 ((s2.ssrc.map (BitVec.ofInt 32)).set D
      (BitVec.ofInt 32 (l : Int)))) =
      mblock pq (4 * (s2.ssrc.set D (l : Int)).length)
        (xjI32 ((s2.ssrc.set D (l : Int)).map (BitVec.ofInt 32))) := by simp [List.map_set]
  ihave Mq := xg_cv hMq $$ Mq
  have hinv' : xjTyInv (s2.stype.set D (s2.ltype.getD l 0)) (s2.ssrc.set D (l : Int)) s2.ltype := by
    obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hinv
    refine ⟨by simpa using t1, by simpa using t2, t3, t4, ?_, t6, ?_⟩
    · intro x hx
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact t5 x hx
      · rw [hgd]; exact t6 _ (List.getElem_mem _)
    · intro x hx
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact t7 x hx
      · constructor <;> omega
  iapply (xgW_pop (e := e) 7 (by omega) (by omega))
  rw [show sp - BitVec.ofNat 64 (8 * 7) = sp - 56 from rfl]
  isplitl [Pp P1 P2 P3 P4 P5 P6]
  · ihave P1 := ptsN_of_bytes $$ P1
    ihave P2 := ptsN_of_bytes $$ P2
    ihave P3 := ptsN_of_bytes $$ P3
    ihave P4 := ptsN_of_bytes $$ P4
    ihave P5 := ptsN_of_bytes $$ P5
    ihave P6 := ptsN_of_bytes $$ P6
    iapply slots_succ.2
    isplitl [Pp]
    · iexact Pp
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
  unfold xglPost
  iapply HW
  · ipureintro; simp
  iexists ps, pq, pl
  isplitr
  · ipureintro; exact hinv'
  iframe

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- From `0x40dad5` (`xor %r14d,%r14d`): the `put32` loop. -/
theorem xgl_E {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {o : Nat} {m : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40dad5#64) (hV : xglV e Gr sp D (BitVec.ofNat 64 o) m (f .GPR))
    (hn : 26 ≤ n) (hl : s.buf.length + 19 < 2 ^ 29) :
    ⊢ codeAt 0x40d9d0#64 xglCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      xglKA E Φ e n Gr sp D (BitVec.ofNat 64 o) 0x40da7a#64
        { s with buf := s.buf ++ Jit.le32 (BitVec.ofNat 32 o) } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  generalize hG : f .GPR = G0 at *
  xstep Hc
  have hV' : xglV e Gr sp D (BitVec.ofNat 64 o) (BitVec.ofNat 64 (8 * 0)) (f .GPR) := by
    obtain ⟨v4, v3, v5, v12, v13, v15⟩ := hV
    exact ⟨by xreg; exact v4, by xreg; exact v3, by xreg; exact v5, by xreg; exact v12,
      by xreg; try decide, by xreg; exact v15⟩
  have L := xgl_L (e := e) (Φ := Φ) (E := E) (Gr := Gr) (sp := sp) (D := D) (o := o) hn 3 0 s f (by omega)
    hcfg hrip hV' (by omega)
  rw [List.drop_zero] at L
  iapply L $$ Hc HP HW K

theorem xgl_model (l D : Nat) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.genGetLocal l (D : Int)) i s =
      ((), xglPost { (Jit.jexec (Jit.emit 0 1 0x8b 11 true 3 ((l : Int) * 8)) i s).2 with
        buf := (Jit.jexec (Jit.emit 0 1 0x8b 11 true 3 ((l : Int) * 8)) i s).2.buf ++
          Jit.emitB 0 1 0x89 11 true 3 (((i.fc.nlocals + D : Nat) : Int) * 8) } l D) := by
  have h0 : Jit.jexec (Jit.genGetLocal l (D : Int)) i s =
      ((), let s2 := (Jit.jexec (Jit.emit 0 1 0x89 11 true 3 (((i.fc.nlocals : Int) + (D : Int)) * 8)) i
          (Jit.jexec (Jit.emit 0 1 0x8b 11 true 3 ((l : Int) * 8)) i s).2).2
        { s2 with stype := s2.stype.set (D : Int).toNat (s2.ltype.getD l 0),
                  ssrc := s2.ssrc.set (D : Int).toNat (l : Int) }) := rfl
  rw [h0]
  generalize (Jit.jexec (Jit.emit 0 1 0x8b 11 true 3 ((l : Int) * 8)) i s).2 = s1
  rw [Int.toNat_natCast, Jit.jexec_emit]
  simp only [xglPost]
  rw [show ((i.fc.nlocals : Int) + (D : Int)) * 8 = (((i.fc.nlocals + D : Nat) : Int)) * 8 by omega]

theorem xgl_lea {x : BitVec 64} {l : Nat} (h : x.setWidth 32 = BitVec.ofNat 32 l) (hl : l < 2 ^ 28) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (x <<< 3#2 + 0#64)) = BitVec.ofNat 64 (l * 8) := by
  have h' := congrArg BitVec.toNat h
  simp at h'
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

variable [SafeJIT.Holds emit_os_spec.Stmt]

set_option maxHeartbeats 16000000 in
spec_holds gen_get_local_spec := by
  obtain ⟨D, rfl⟩ : ∃ D : Nat, d = (D : Int) := ⟨d.toNat, by omega⟩
  have hD : D < e.fi.fc.maxStack := by omega
  unfold XGSpec XGSpecR
  rw [xgl_model]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40d9d0#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hms := e.hms
  have hnl := e.hnl
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal ⊢
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xglCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  ihave ⟨Hf, HW⟩ := xgW_push 7 (by omega) $$ HW
  ihave ⟨Pp, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, P4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, P5⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w6, P6⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - BitVec.ofNat 64 (8 * 7) = sp - 56 by rfl, show sp - 56 + 8 = sp - 48 by bv_omega,
    show sp - 48 + 8 = sp - 40 by bv_omega,
    show sp - 40 + 8 = sp - 32 by bv_omega, show sp - 32 + 8 = sp - 24 by bv_omega,
    show sp - 24 + 8 = sp - 16 by bv_omega, show sp - 16 + 8 = sp - 8 by bv_omega]
  -- push r15
  rw [ptsN_eq_bytes 8 (sp - 8) w6]
  xstep Hc with P6 writes (bytesOf 8 Gr[15]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  -- lea 0x0(,%rsi,8),%eax; mov $0x8b,%ecx; mov $0x1,%r9d
  xstep Hc
  xstep Hc
  xstep Hc
  -- push r14
  rw [ptsN_eq_bytes 8 (sp - 16) w5, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P5 writes (bytesOf 8 Gr[14]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- mov $0xb,%r8d
  xstep Hc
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
  -- mov %esi,%r12d
  have e6 : gpr32 f 6 = BitVec.ofNat 32 l := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6] at hgpr
  -- xor %esi,%esi
  xstep Hc
  -- push rbp
  rw [ptsN_eq_bytes 8 (sp - 40) w2, show sp - 40 = sp - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- movslq %edx,%rbp
  have e2 : gpr32 f 2 = BitVec.ofInt 32 (D : Int) := by unfold gpr32; xreg; exact h2
  xstep Hc
  rw [e2] at hgpr
  -- mov $0x1,%edx
  xstep Hc
  -- push rbx
  rw [ptsN_eq_bytes 8 (sp - 48) w1, show sp - 48 = sp - 8 - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P1 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- mov %rdi,%rbx; sub $0x8,%rsp
  xstep Hc
  xstep Hc
  have hlo' : l < 2 ^ 16 := by omega
  have hf4 : (f .GPR)[4]! = sp - 56 := by xreg; bv_omega
  have hf3 : (f .GPR)[3]! = e.j := by xreg; exact h7
  have hf7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  have hf5 : (f .GPR)[5]! = BitVec.ofNat 64 D := by xreg; exact xsl_sext (by omega)
  have hf12 : (f .GPR)[12]! = BitVec.ofNat 64 l := by
    xreg; apply BitVec.eq_of_toNat_eq; simp; omega
  have hf0 : (f .GPR)[0]! = BitVec.ofNat 64 (l * 8) := by xreg; exact xgl_lea h6 (by omega)
  have hfk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5 h12
    have hx : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 8 ∧ i ≠ 9 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have hf6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by xreg; rfl
  have hf2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by xreg; rfl
  have hf1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x8b := by xreg; rfl
  have hf8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 11 := by xreg; rfl
  have hf9 : (f .GPR)[9]!.setWidth 8 = (if true then 1#8 else 0#8) := by xreg; rfl
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  rw [show n - 7 = n - 10 + 3 by omega]
  ihave ⟨Hg, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 10 + 3 - 2 = n - 10 + 1 by omega]
  ihave ⟨⟨%v0, Q0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%v1, Q1⟩, Hg⟩ := slots_succ.1 $$ Hg
  ihave ⟨⟨%v2, Q2⟩, -⟩ := slots_succ.1 $$ Hg
  rw [show sp - 56 - BitVec.ofNat 64 (8 * 2) = sp - 72 by bv_omega, show sp - 72 - 8 = sp - 80 by bv_omega,
    show sp - 72 + 8 = sp - 64 by bv_omega]
  -- push rax
  rw [ptsN_eq_bytes 8 (sp - 64) v2, show sp - 64 = sp - 56 - 8 by bv_omega]
  xstep Hc with Q2 writes (bytesOf 8 (BitVec.ofNat 64 (l * 8)))
  all_goals try (rw [hf4])
  all_goals try (rw [hf0])
  all_goals try mside
  -- push $3
  rw [ptsN_eq_bytes 8 (sp - 72) v1, show sp - 72 = sp - 56 - 8 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 (3 : BitVec 64))
  all_goals try (rw [hf4])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 80) v0, show sp - 80 = sp - 56 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40da0e#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra2)
  all_goals try (rw [hf4])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f .GPR)[4]! = sp - 56 - 8 - 8 - 8 := by xreg; rw [hf4]
  have hgk : ∀ i, i ≠ 4 → (f .GPR)[i]! = G1[i]! := by
    intro i hi; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by rw [hgk 7 (by decide)]; exact hf7⟩
  have hvd : (BitVec.ofNat 64 (l * 8)).setWidth 32 = BitVec.ofInt 32 ((l : Int) * 8) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_ofInt]
    simp [BitVec.toInt_eq_toNat_bmod, Int.bmod]
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 10) (s := s) (va := 3) (vd := BitVec.ofNat 64 (l * 8))
    (pfx := 0) (w := 1) (opc := 0x8b) (reg := 11) (rm := 3) (mem := true)
    (disp := (l : Int) * 8) hce (by omega)
    (by rw [hgk 6 (by decide)]; exact hf6) (by rw [hgk 2 (by decide)]; exact hf2)
    (by rw [hgk 1 (by decide)]; exact hf1) (by rw [hgk 8 (by decide)]; exact hf8)
    (by rw [hgk 9 (by decide)]; exact hf9)
    (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
    (by omega))
  ihave HM := M
  rw [show sp - 56 - 8 - 8 - 8 = sp - 72 - 8 by bv_omega,
    show sp - 56 - 8 - 8 = sp - 72 by bv_omega, show sp - 56 - 8 = sp - 64 by bv_omega]
  rw [show sp - 56 - 8 - 8 - 8 = sp - 72 - 8 by bv_omega] at h4d
  iapply (xgspecR_call (ra := ra2) h4d (by bv_omega)) $$ HM HP HW [Q1 Q2] Q0
  · unfold emitArgs
    rw [h4d, show sp - 72 - 8 + 8#64 = sp - 72 by bv_omega, show sp - 72 - 8 + 16#64 = sp - 64 by bv_omega]
    ihave Q1 := ptsN_of_bytes $$ Q1
    ihave Q2 := ptsN_of_bytes $$ Q2
    iframe Q1 Q2
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Q1, Q2⟩ HW
  rw [h4d, show sp - 72 - 8 + 8#64 = sp - 72 by bv_omega, show sp - 72 - 8 + 16#64 = sp - 64 by bv_omega]
  replace h43 : (f3 .GPR)[4]! = sp - 72 := by rw [h43]; bv_omega
  have g3 : (f3 .GPR)[3]! = e.j := by rw [hk3 3 (by decide), hgk 3 (by decide), hf3]
  have g5 : (f3 .GPR)[5]! = BitVec.ofNat 64 D := by rw [hk3 5 (by decide), hgk 5 (by decide), hf5]
  have g12 : (f3 .GPR)[12]! = BitVec.ofNat 64 l := by rw [hk3 12 (by decide), hgk 12 (by decide), hf12]
  have hl1 : (Jit.jexec (Jit.emit 0 1 0x8b 11 true 3 ((l : Int) * 8)) e.i s).2.buf.length ≤ s.buf.length + 10 := by
    rw [Jit.jexec_emit]; simp only [List.length_append]
    have := xg_emitB_len 0 1 0x8b 11 true 3 ((l : Int) * 8); omega
  clear hgpr hcfg hrip M hce hk3 hgk hfk hG1
  subst hra2
  generalize hs1 : (Jit.jexec (Jit.emit 0 1 0x8b 11 true 3 ((l : Int) * 8)) e.i s).2 = s1 at *
  ihave HW := xgW_pop (e := e) (n := n - 7) (sp := sp - 56) 2 (by omega) (by bv_omega) $$ [Q1 Q2 HW]
  · rw [show sp - 56 - BitVec.ofNat 64 (8 * 2) = sp - 72 by bv_omega, show n - 7 - 2 = n - 10 + 1 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [Q1]
    · iexists _; iexact Q1
    rw [show sp - 72 + 8 = sp - 64 by bv_omega]
    iapply slots_succ.2
    isplitl [Q2]
    · iexists _; iexact Q2
    iapply slots_zero
  ihave P1 := ptsN_of_bytes $$ P1
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P4 := ptsN_of_bytes $$ P4
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P6 := ptsN_of_bytes $$ P6
  rw [show sp - 8 - 8 - 8 - 8 - 8 - 8 = sp - 48 by bv_omega, show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega,
    show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega,
    show sp - 8 - 8 - 8 = sp - 24 by bv_omega, show sp - 8 - 8 = sp - 16 by bv_omega]
  have hGl : (Gr.set! 12 (BitVec.ofNat 64 l))[12]! = BitVec.ofNat 64 l :=
    vector_set!_getElem!_self _ _ _ (by decide)
  have hV2 : xglV e (Gr.set! 12 (BitVec.ofNat 64 l)) (sp - 16) D (f3 .GPR)[13]! (f3 .GPR)[14]! (f3 .GPR) :=
    ⟨by rw [h43]; bv_omega, g3, g5, rfl, rfl, by rw [g12, hGl]⟩
  rw [show e.i.fc.nlocals = e.fi.fc.nlocals by rw [e.hfc]]
  generalize ho : (e.fi.fc.nlocals + D) * 8 = o
  have ho1 : 1 ≤ o := by omega
  have ho2 : o < 2 ^ 31 := by omega
  rw [show (((e.fi.fc.nlocals + D : Nat) : Int) * 8) = ((o : Nat) : Int) by omega, xdp_bytes o ho1 ho2]
  iapply (xgl_sA (D := D) hcfg3 hrip3 hV2 (by omega) (by omega) (by omega)) $$ Hc HP HW
  iintro %f3 %⟨hc3, hr3, hV3⟩ HW
  rw [ho] at hV3
  iapply (xgl_sB hc3 hr3 hV3 (by omega) (by simp [xglP]; omega)) $$ Hc HP HW
  iintro %f4 %⟨hc4, hr4, hV4⟩ HW
  have L := xgl_sC (e := e) (Φ := Φ) (E := E) (s := xglP (xglP s1 0x4c#8) 0x89#8)
    (n := n) (o := o) (k := e.fi.fc.nlocals + D) hc4 hr4 hV4 (by omega)
    (by omega) (by omega) ho2 (by simp [xglP]; omega)
  by_cases hlt : o < 128
  · rw [if_pos hlt, if_pos hlt] at L
    iapply L $$ Hc HP HW
    iintro %f5 %m5 %⟨hc5, hr5, hV5⟩ HW
    iapply (xgl_sD hc5 hr5 hV5 (by omega) (by simp [xglP]; omega)) $$ Hc HP HW
    iintro %f6 %m6 %⟨hc6, hr6, hV6⟩ HW
    rw [if_pos hlt, if_pos hlt]
    have hS : xglP (xglP (xglP (xglP s1 0x4c#8) 0x89#8) 0x5b#8) (BitVec.ofNat 8 o) =
        { s1 with buf := s1.buf ++ ([0x4c#8, 0x89#8, 0x5b#8] ++ [BitVec.ofNat 8 o]) } := by
      simp [xglP]
    rw [← hS]
    iapply (xgl_tail hn hc6 hr6 hV6 hGl hsp hn8 hpm hlo hD) $$ Hc HW Pp P1 P2 P3 P4 P5 P6 Hr Hk
  · rw [if_neg hlt, if_neg hlt] at L
    iapply L $$ Hc HP HW
    iintro %f5 %m5 %⟨hc5, hr5, hV5⟩ HW
    iapply (xgl_E hc5 hr5 hV5 (by omega) (by simp [xglP]; omega)) $$ Hc HP HW
    iintro %f6 %m6 %⟨hc6, hr6, hV6⟩ HW
    rw [if_neg hlt, if_neg hlt]
    have hS : { xglP (xglP (xglP s1 0x4c#8) 0x89#8) 0x9b#8 with
        buf := (xglP (xglP (xglP s1 0x4c#8) 0x89#8) 0x9b#8).buf ++ Jit.le32 (BitVec.ofNat 32 o) } =
        { s1 with buf := s1.buf ++ ([0x4c#8, 0x89#8, 0x9b#8] ++ Jit.le32 (BitVec.ofNat 32 o)) } := by
      simp [xglP]
    rw [← hS]
    iapply (xgl_tail hn hc6 hr6 hV6 hGl hsp hn8 hpm hlo hD) $$ Hc HW Pp P1 P2 P3 P4 P5 P6 Hr Hk

end SafeJIT.X86.Sep
