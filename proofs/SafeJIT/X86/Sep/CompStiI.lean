/-
`statement_inner` (`0x404080`): `while`: the body, the jump back and the exit patch (`0x404482`).
-/
import SafeJIT.X86.Sep.CompStiH

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {e : Em} {B : List (Nat × Nat)} {L : List Lp} {ls : List Loc} {n : Nat} {tb : BitVec 8}
  {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

variable [SafeJIT.Holds SafeJIT.X86.Sep.accept_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_jump_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_const_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_pop_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.parse_prec_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.vd_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.free_rt.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.patch_jump_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_jump_back_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.lb_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404482`: `loop_body`, the jump back to `e.len`, and the patch of the exit jump at `p`. -/
theorem xst_wh_body (hx : XsE pm' G0 src bs n tb) {e3 : Em} {p : Nat}
    (hX : e.Ext e3) (hs3 : e3.sp = e.sp)
    (hI : e3.Inv ((p, e.sp) :: B ++ chOpn L e.sp)) (hJ : e3.JT0 e.len e.sp) (hC : ChCt e L)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x404482#64) (hG : XsG G0 (f .GPR))
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 e.len)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 p) :
    ⊢ □ STIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstF E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗ xstLo G0 n tb -∗
      slots (G0[4]! - 368) 1 -∗ slots (G0[4]! - 360) 32 -∗
      lpS (G0[4]! - 104) ⟨G0[4]! - 104, some e.len, [], []⟩ -∗
      slots (G0[4]! - 56) 1 -∗ xstSt fa G0[7]! src bs s e3 ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hsl := hx.2.2.1
  have hal := hx.2.1
  have := stS_ge n tb
  have hk := hI.key_lt (List.mem_cons_self ..)
  have hl3 := hI.2.2.1
  iintro #HS #HC #HΦ #Hsrc HF Lo H1 H32 Hl H56 HSt
  ihave #Hc := xst_c3 $$ HC
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
  xstep Hc
  xstep Hc
  have t2 := hgpr
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404494#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  have c4 : (f .GPR)[4]! = G0[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
    exact hs8
  have c7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    exact h13
  have c6 : (f .GPR)[6]! = G0[4]! - 104 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    rw [h4]; bv_omega
  have r13 : (f .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h13
  have r5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 e.len := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h5
  have r3 : (f .GPR)[3]! = BitVec.ofNat 64 p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6,
      gpr32, t2]
    rw [h0]; apply BitVec.eq_of_toNat_eq; simp; omega
  have hC3 : ChCt e3 (⟨G0[4]! - 104, some e.len, [], []⟩ :: L) := by
    intro l hl t ht
    rcases List.mem_cons.1 hl with rfl | hl
    · cases ht; rw [hs3]; exact hJ
    · exact hC.ext hX hs3 rfl l hl t ht
  rw [bytesOf_qword ra1]
  iapply xsc_lb (e := e3) (B := (p, e.sp) :: B) (L := L) (ls := ls) hx hcfg hrip c4 c7 c6
    (by bv_omega) (by bv_omega) (by rw [hs3]; exact hI) hC3 $$ HS HC HΦ Hsrc Lo S0 HSt Hl
  iintro %f2 %⟨hX2, -⟩ Lo H1 ⟨%e4, %ls4, %l', %L2, %⟨⟨X4, hs4, I4, hL4⟩, hco⟩, HW, HGl, HV, HP, HN,
    HTl, HLp, HX', Hl⟩
  subst hra1
  have hG2 := XsG.of_ret r13 hX2
  have q5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 e.len := by
    rw [hX2.2.2.2 5 (by decide)]; exact r5
  have q3 : (f2 .GPR)[3]! = BitVec.ofNat 64 p := (hX2.2.2.2 3 (by decide)).trans r3
  obtain ⟨hct', hL2⟩ := lp_hd_ct hL4
  have hco' : l'.co = [] := hco (by rw [hct']; rfl)
  rw [hs3] at hs4 I4
  have hJ4 : e4.JT0 e.len e4.sp := by rw [hs4]; exact X4.2.1 _ _ hJ
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  clear hgpr s6 c4 c7 c6 r13 r5 r3
  ihave ⟨%w1, S0⟩ := xst_slot _ $$ H1
  have hcfg2 := hX2.1
  have hrip2 := hX2.2.1
  have g4 := hG2.1
  have g13 := hG2.2
  generalize hG3 : f2 .GPR = G3 at *
  have hs8' : G3[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [g4]; bv_omega
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40449e#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hs8'])
  all_goals try (subst hra1; mside)
  have d4 : (f2 .GPR)[4]! = G0[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
    exact hs8'
  have d7 : (f2 .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    exact g13
  have d6 : (f2 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 e.len := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    simp only [gpr32, hG3]; rw [← q5]; apply BitVec.eq_of_toNat_eq; simp
  have d13 : (f2 .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact g13
  have d3 : (f2 .GPR)[3]! = BitVec.ofNat 64 p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact q3
  rw [bytesOf_qword ra1]
  iapply xsc_ejb (e := e4) (tg := e.len) hx hcfg hrip d4 d7 d6
    (by have := hJ4.2; have := I4.2.2.2.2.2.2.1; omega) $$ HC HΦ Lo S0 HW HV Hfs HE
  iintro %f3 %⟨hX3, -⟩ Lo H1 ⟨HW, HV, Hfs, HE⟩
  subst hra1
  have hG4 := XsG.of_ret d13 hX3
  have q3' : (f3 .GPR)[3]! = BitVec.ofNat 64 p := (hX3.2.2.2 3 (by decide)).trans d3
  ihave ⟨%hok', HE⟩ := emAt_ok $$ HE
  have hj := jb_eq e4 e.len
  have hlen : e4.len + 3 ≤ 65535 := by rw [hj.1] at hok'; omega
  obtain ⟨I5, X5⟩ := e4.jumpBack_inv I4 hJ4 hlen
  have hs5 : (e4.jumpBack e.len).sp = e.sp := by rw [hj.2.1, hs4]
  have hk5 := I5.key_lt (List.mem_cons_self ..)
  clear hgpr s6 d4 d7 d6 d13 d3
  ihave ⟨%w2, S0⟩ := xst_slot _ $$ H1
  have hcfg3 := hX3.1
  have hrip3 := hX3.2.1
  have g4' := hG4.1
  have g13' := hG4.2
  generalize hG5 : f3 .GPR = G5 at *
  have hs8'' : G5[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [g4']; bv_omega
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4044a8#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hs8''])
  all_goals try (subst hra1; mside)
  have k4 : (f3 .GPR)[4]! = G0[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
    exact hs8''
  have k7 : (f3 .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    exact g13'
  have k6 : (f3 .GPR)[6]! = BitVec.ofNat 64 p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    simp only [gpr32, hG5]; rw [q3']; apply BitVec.eq_of_toNat_eq; simp; omega
  have k13 : (f3 .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact g13'
  rw [bytesOf_qword ra1]
  iapply xsc_pj (e := e4.jumpBack e.len) hcfg hrip k4 k7 k6 hk5 $$ HC S0 Hfs HE
  iintro %f4 %hX4 H1 Hfs HE
  subst hra1
  have hG6 := XsG.of_ret k13 hX4
  obtain ⟨I6, X6⟩ := Em.patch_inv' I5 hs5.symm
  have hperm : (B ++ chOpn (l' :: L2) e.sp).Perm (l'.br.map (·, e.sp) ++ (B ++ chOpn L2 e.sp)) := by
    rw [chOpn_cons, hco', List.append_nil]
    simpa [List.append_assoc] using
      (List.perm_append_comm (l₁ := B) (l₂ := l'.br.map (·, e.sp))).append_right (chOpn L2 e.sp)
  ihave Hcs := lvCs_mono (e' := (e4.jumpBack e.len).patch p) hj.2.2.1 (jb_ni e4 e.len) $$ Hcs
  iapply xst_wh_chk (e6 := (e4.jumpBack e.len).patch p) (l := l') (L' := L2) hx
    (hX.trans (X4.trans (X5.trans X6))) (by rw [Em.patch_sp, hs5]) (I6.perm hperm) hL2
    hX4.1 hX4.2.1 hG6 $$ HC HF Lo H1 H32 Hl H56 [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX']
  simp only [xstSt, pStX, Em.patch_nl, hj.2.2.2]
  iframe

end

end SafeJIT.X86.Sep
