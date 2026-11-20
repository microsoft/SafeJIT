import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpArrGeA
import SafeJITX86.Jit.XJcIterOpArrGeG
import SafeJITX86.Jit.XJcIterOpInv

/-! # `xji_case` for `GET_ELEM` (`0x40f8dc`)

The loads of the two operands, `strategy` and the dispatch to the array path (`xjo12_pa`) or the
generic path (`xjo12_pg`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def xjo12GeCode : List Byte :=
  [0x48, 0x8b, 0x44, 0x24, 0x60, 0x44, 0x8d, 0x7d, 0xfe, 0xba, 0x01, 0x00, 0x00, 0x00, 0x31, 0xf6,
   0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x41, 0xb8, 0x07, 0x00, 0x00, 0x00, 0x83, 0xed, 0x01, 0x8b,
   0x48, 0x14, 0x44, 0x01, 0xf9, 0x89, 0xc8, 0xb9, 0x8b, 0x00, 0x00, 0x00, 0xc1, 0xe0, 0x03, 0x50,
   0x6a, 0x03, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0xe8, 0xa8, 0xc4, 0xff, 0xff, 0x48, 0x8b, 0x44, 0x24,
   0x70, 0xba, 0x01, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x41, 0xb8,
   0x06, 0x00, 0x00, 0x00, 0x8b, 0x48, 0x14, 0x01, 0xe9, 0x89, 0xc8, 0xb9, 0x8b, 0x00, 0x00, 0x00,
   0xc1, 0xe0, 0x03, 0x50, 0x6a, 0x03, 0x48, 0x8d, 0xbc, 0x24, 0x80, 0x00, 0x00, 0x00, 0xe8, 0x71,
   0xc4, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x4d, 0x63, 0xd7, 0x8b, 0x54,
   0x24, 0x20, 0x48, 0x83, 0xc4, 0x20, 0x48, 0x8b, 0x70, 0x50, 0x48, 0x8b, 0x78, 0x20, 0xe8, 0x41,
   0xc0, 0xff, 0xff, 0x4c, 0x89, 0x54, 0x24, 0x08, 0x83, 0xf8, 0x04, 0x0f, 0x84, 0x49, 0x0a, 0x00,
   0x00]

theorem xjo12_ge_code : textCode ⊢ codeAt 0x40f8dc#64 xjo12GeCode := textCode_code (by decide +kernel)

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.call_m_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xh_strategy_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xh_guard_array_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xh_guard_int_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xh_elem_addr_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- **`GET_ELEM`** (`0x40f8dc`). -/
theorem xjo12_ge {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {n pc d : Nat}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat) (hfb : fb.length = fi.fc.len)
    (hn : pc < fi.fc.len) (hop : fi.fc.byte pc = 39) (hd : fi.fc.depthAt pc = (d : Int))
    (hfk : ¬ (Jit.collectsFeedback 39 = true ∧ Jit.fbAt (xjcIn fi fb) pc = 0))
    (hbuf : (Jit.jexec (Jit.genInsn pc 39 d) (xjcIn fi fb)
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)).2.buf.length < 2 ^ 27)
    (hg : XJiC g S p pmp fi.codeP pc 39 d) :
    ⊢ xjoGoal E Φ fr g os pm S p pmp fi fb pc 39
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)
      (Jit.jexec (Jit.genInsn pc 39 d) (xjcIn fi fb)
        (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)) := by
  have hTL := Jit.xji_TL_preInsn pc (xjcIn fi fb) _ (Jit.xji_traj_TL (xjcIn fi fb) n)
  have hext := (Jit.xjo5_ext pc 39 (d : Int) (xjcIn fi fb) n).1
  have hfk' : ¬ Jit.fbAt (xjcIn fi fb) pc = 0 := fun h => hfk ⟨by decide, h⟩
  generalize Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2 = s at *
  have hl0 : s.buf.length < 2 ^ 27 := by
    obtain ⟨bs, hbs⟩ := hext; rw [hbs, List.length_append] at hbuf; omega
  clear hext hbuf
  obtain ⟨hcfg, hrip, h4, h14, h13, h3, h12, h5, h0, h1, h6, h10, h15, hlo⟩ := hg
  obtain ⟨h11, h2, h7⟩ := hlo (by decide)
  replace hrip : g .RIP = 0x40f8dc#64 := hrip
  unfold xjoGoal
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave %⟨hwf, -⟩ := xjo5_fnro $$ Hfn
  ihave #Hc := (rtCtx_text.trans xjo12_ge_code) $$ HR
  have hi := (hwf.2.2.2.2.2 pc (by omega))
  rw [hd] at hi
  obtain ⟨-, hsz, hpop, hdm, -, -⟩ := hi
  simp only [Int.toNat_natCast, FnCode.effect, hop] at hsz hpop hdm
  have hd2 : 2 ≤ d := by simpa [Op.CONST, Op.GET_LOCAL, Op.GET_GLOBAL, Op.POP,
    Op.SET_LOCAL, Op.SET_GLOBAL, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.RETURN, Op.DUP, Op.DUP2, Op.ADD,
    Op.SNE, Op.JMP, Op.CALL, Op.NEW_ARRAY, Op.GET_ELEM] using hpop
  have hnl := hwf.2.2.1
  have hms := hwf.2.2.2.1
  rw [Jit.xjo12_genInsn_39' pc d (xjcIn fi fb) s hfk' hd2]
  have hfc : (xjcIn fi fb).fc = fi.fc := rfl
  have hst0 : s.stype.length = fi.fc.maxStack := hTL.1
  ihave ⟨Hp, Hsp, Hs, Hfr⟩ := xjo5_fr_open 45 (by decide) $$ Hfr
  ihave #Hnl := xjo5_nlocals $$ Hfn
  ihave ⟨#Hcp, #Hfp, #Hcode⟩ := xjo14_fn_cf $$ Hfn
  -- `emit(j, 0, 1, 0x8b, RDI, 1, RBX, LOFF(d - 2))`
  have L := xjo5_lay (S := S) 45 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega]
  generalize hG : g .GPR = G0 at *
  xstep Hc with Hp (v := p)
  all_goals try rw [h4]
  all_goals try pside
  have hrax : (f .GPR)[0]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  xstep Hc
  have g15 : gpr32 f 15 = BitVec.ofNat 32 (d - 2) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h5]
    bv_omega
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have g5' : gpr32 f 5 = BitVec.ofNat 32 d := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h5]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [g5'] at hgpr
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hrax])
  all_goals try pside
  have g1 : gpr32 f 1 = BitVec.ofNat 32 fi.fc.nlocals := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have g15b : gpr32 f 15 = BitVec.ofNat 32 (d - 2) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h5]
    bv_omega
  xstep Hc
  rw [g1, g15b] at hgpr
  have g1 : gpr32 f 1 = BitVec.ofNat 32 (fi.fc.nlocals + (d - 2)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [g1] at hgpr
  xstep Hc
  have g0 : gpr32 f 0 = BitVec.ofNat 32 (fi.fc.nlocals + (d - 2)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [g0] at hgpr
  have hrdx : (f .GPR)[0]! = BitVec.ofNat 64 ((fi.fc.nlocals + (d - 2)) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    exact xjo14_shl3 _ (by omega)
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have hk0 : ∀ i ∈ calleeSaved, i ≠ 5 → i ≠ 15 → (f .GPR)[i]! = G0[i]! := by
    intro i hi h5' h15'
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl h5' | exact absurd rfl h15' | simp (disch := decide) only [vector_set!_getElem!_ne]
  have q5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 (d - 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub] <;> omega
  have q15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 (d - 2) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h5]
    bv_omega
  generalize hF : f .GPR = F1 at *
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + (d - 2)) * 8)))
  all_goals try (rw [hsp]; (try rw [hrdx]); mside)
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hsp, show S - 8 - 8 = S - 16#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f918#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra1)
  all_goals try (rw [hsp, show S - 8 - 8 - 8 = S - 24#64 by bv_omega]; subst hra1; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x8b := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 7 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = F1[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hvd : ∀ x : Nat, x < 2 ^ 31 → (BitVec.ofNat 64 x).setWidth 32 = BitVec.ofInt 32 (x : Int) := by
    intro x hx; apply BitVec.eq_of_toNat_eq; simp <;> omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := s)
    (ra := ra1) (va := 3#64) (vd := BitVec.ofNat 64 ((fi.fc.nlocals + (d - 2)) * 8)) (rm := 3)
    (disp := (((fi.fc.nlocals + (d - 2)) * 8 : Nat) : Int))
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) (hvd _ (by omega)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega, show S - 24#64 + 8#64 = S - 16#64 by bv_omega,
    show S - 24#64 + 16#64 = S - 8#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs31 Hos Hst
  subst hra1
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = F1[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have h4' : (f2 .GPR)[4]! = S - 16#64 := by rw [h42]; bv_omega
  clear hk2 hk1 h6c h7c h4c h2c h1c h8c h9c eF hcfg hrip h42 M
  have U := xjo5_unlay (S := S) 45 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  have tl1 := Jit.xji_TL_jexec (Jit.XJiTL.emit_spec 0 1 0x8b 7 true 3
    (((fi.fc.nlocals + (d - 2)) * 8 : Nat) : Int)) _ _ hTL
  have b1 : (Jit.jexec (Jit.emit 0 1 0x8b 7 true 3 (((fi.fc.nlocals + (d - 2)) * 8 : Nat) : Int))
      (xjcIn fi fb) s).2.buf.length ≤ s.buf.length + 12 := by
    rw [Jit.jexec_emit]; simp only [List.length_append]
    have := xp_emitB_len 0 1 0x8b 7 true 3 (((fi.fc.nlocals + (d - 2)) * 8 : Nat) : Int); omega
  generalize hs1 : (Jit.jexec (Jit.emit 0 1 0x8b 7 true 3 (((fi.fc.nlocals + (d - 2)) * 8 : Nat) : Int))
      (xjcIn fi fb) s).2 = s1 at *
  -- `emit(j, 0, 1, 0x8b, RSI, 1, RBX, LOFF(d - 1))`
  have L2 := xjo5_lay (S := S) 45 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L2
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L2 $$ Hs
  rw [show S - 40#64 + 8#64 = S - 32#64 by bv_omega, show S - 40#64 + 16#64 = S - 24#64 by bv_omega]
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc with Hp (v := p)
  all_goals try (rw [h4']; rw [show S - 16#64 + 112#64 = S + 0x60#64 by bv_omega])
  all_goals try pside
  have hrax : (f .GPR)[0]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hrax])
  all_goals try pside
  have g1 : gpr32 f 1 = BitVec.ofNat 32 fi.fc.nlocals := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have g5 : gpr32 f 5 = BitVec.ofNat 32 (d - 1) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hk2' 5 (by simp [calleeSaved])]; exact q5
  xstep Hc
  rw [g1, g5] at hgpr
  have g1 : gpr32 f 1 = BitVec.ofNat 32 (fi.fc.nlocals + (d - 1)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [g1] at hgpr
  xstep Hc
  have g0 : gpr32 f 0 = BitVec.ofNat 32 (fi.fc.nlocals + (d - 1)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [g0] at hgpr
  have hrdx : (f .GPR)[0]! = BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    exact xjo14_shl3 _ (by omega)
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']
  generalize hF : f .GPR = F2 at *
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8)))
  all_goals try (rw [hsp, show S - 16#64 - 8 = S - 24#64 by bv_omega]; (try rw [hrdx]); mside)
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hsp, show S - 16#64 - 8 - 8 = S - 32#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40f94f#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra2)
  all_goals try (rw [hsp, show S - 16#64 - 8 - 8 - 8 = S - 40#64 by bv_omega]; subst hra2; mside)
  have h4c : (f .GPR)[4]! = S - 40#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x8b := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 6 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = F1[i]! := by
    intro i hi
    have := hk2' i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := s1)
    (ra := ra2) (va := 3#64) (vd := BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8)) (rm := 3)
    (disp := (((fi.fc.nlocals + (d - 1)) * 8 : Nat) : Int))
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) (hvd _ (by omega)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
  rw [h4c, show S - 40#64 - 224#64 = S - 264#64 by bv_omega, show S - 40#64 + 8#64 = S - 32#64 by bv_omega,
    show S - 40#64 + 16#64 = S - 24#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs31 Hos Hst
  subst hra2
  have hk3' : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = F1[i]! := fun i hi => (hk3 i hi).trans (hk1 i hi)
  have h4'' : (f3 .GPR)[4]! = S - 32#64 := by rw [h43]; bv_omega
  clear hk3 hk1 h6c h7c h4c h2c h1c h8c h9c eF hcfg hrip h43 M hk2' h4' hsp hrdx
  have U := xjo5_unlay (S := S) 45 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  -- `strategy(fn, pc)`
  ihave ⟨Hs44, H1⟩ := (slots_split (a := S - 360#64) (b := S - 8#64) 44 1 (by bv_omega)).1 $$ Hs
  ihave ⟨%w0, H0⟩ := xjo5_cell $$ H1
  unfold xjcPc
  icases Hpc with ⟨Hpc, Hpa⟩
  rw [ptsN_eq_bytes 4 S]
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc with Hp (v := p)
  all_goals try (rw [h4'']; rw [show S - 32#64 + 128#64 = S + 0x60#64 by bv_omega])
  all_goals try pside
  have g15 : gpr32 f 15 = BitVec.ofNat 32 (d - 2) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hk3' 15 (by simp [calleeSaved])]; exact q15
  xstep Hc
  rw [g15] at hgpr
  xstep Hc with Hpc (v := BitVec.ofNat 32 pc)
  all_goals try (rw [h4'', show S - 32#64 + 32#64 = S by bv_omega])
  all_goals try pside
  xstep Hc
  rw [ptsN_eq_bytes 8 (p + 80#64) fi.fbP, ptsN_eq_bytes 8 (p + 32#64) fi.codeP]
  xstep Hc with Hfp (v := fi.fbP)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try pside
  xstep Hc with Hcp (v := fi.codeP)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try pside
  have e1 := hgpr
  have h4s : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4'']
    all_goals bv_omega
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by rw [h4s]; rfl
  generalize hG4 : f .GPR = G4 at *
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40f96f#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra3)
  all_goals try (rw [hs8])
  all_goals try (subst hra3; mside)
  rw [bytesOf_qword ra3]
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = fi.codeP := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6c : (f .GPR)[6]! = fi.fbP := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 pc := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have M := xh_strategy_spec (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (dqc := .discard) (dqf := .own 1) (i := xjcIn fi fb) (pc := pc)
    hcfg hrip rfl (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h2c
    hn (by show pc < fb.length; omega) (by have := hwf.2.1; omega)
  rw [h4c, h7c, h6c] at M
  simp only [show (xjcIn fi fb).fc = fi.fc from rfl, show (xjcIn fi fb).fb = fb from rfl] at M
  iapply M $$ HR HΦ Hcode Hfb H0
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ ⟨%⟨hstr, hpres⟩, -, Hfb⟩ H0
  subst hra3
  ihave H0 := xji_slot $$ H0
  ihave Hs := (slots_split (a := S - 360#64) (b := S - 8#64) 44 1 (by bv_omega)).2 $$ [Hs44 H0]
  · iframe
  have q4 : (f4 .GPR)[4]! = S := by rw [h44]; bv_omega
  have hP : ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 4 → k ≠ 7 → (f4 .GPR)[k]! = G4[k]! := by
    intro k a b c d' e; rw [hpres k a b c d' e, hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm d')]
  have p10 : (f4 .GPR)[10]! = BitVec.ofNat 64 (d - 2) := by
    rw [hP 10 (by decide) (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact xjo14_sx _ (by omega)
  have p15 : (f4 .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 (d - 2) := by
    rw [hP 15 (by decide) (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hk3' 15 (by simp [calleeSaved])]; exact q15
  have p5 : (f4 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 (d - 1) := by
    rw [hP 5 (by decide) (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hk3' 5 (by simp [calleeSaved])]; exact q5
  have hcs : ∀ i ∈ calleeSaved, i ≠ 5 → i ≠ 15 → (f4 .GPR)[i]! = G0[i]! := by
    intro i hi h5' h15'
    have hi' := hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi'
    rw [hP i (by omega) (by omega) (by omega) (by omega) (by omega), e1]
    rw [← hk0 i hi h5' h15', ← hk3' i hi]
    rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl h5' | exact absurd rfl h15' | simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hP hpres hk4 M
  generalize hG5 : f4 .GPR = G5 at *
  ihave ⟨%wsp, Hsp⟩ := xjo5_cell $$ Hsp
  xstep Hc with Hsp writes (bytesOf 8 (BitVec.ofNat 64 (d - 2)))
  all_goals try (rw [q4]; (try rw [p10]); mside)
  have g0 : gpr32 f 0 = BitVec.ofNat 32 (Jit.strategy (xjcIn fi fb) pc) := by
    simp only [gpr32]; rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne]); exact hstr
  have hslt := Jit.xjo14_strat_lt (xjcIn fi fb) pc
  xstep Hc
  rw [g0, xjo14_cmpz _ _ (by omega) (by omega)] at hzf
  xstep Hc
  have r4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q4]
  have r15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 (d - 2) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, p15]
  have r5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 (d - 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, p5]
  have rcs : ∀ i ∈ calleeSaved, i ≠ 5 → i ≠ 15 → (f .GPR)[i]! = G0[i]! := by
    intro i hi h5' h15'
    rw [← hcs i hi h5' h15', hgpr]
    all_goals simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    all_goals rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl h5' | exact absurd rfl h15' | simp (disch := decide) only [vector_set!_getElem!_ne]
  have hS1 := Jit.xjo12_S1_buf (xjcIn fi fb) d s
  have hTL1 := Jit.xjo12_S1_TL (xjcIn fi fb) d s hTL
  simp only [Jit.xjo12GeS1, hfc, hs1] at hS1 hTL1
  rw [← xjo14_pc_eq]
  ihave Hpc := xjo14_pc_mk $$ [Hpc Hpa]
  · iframe
  by_cases hq4 : Jit.strategy (xjcIn fi fb) pc = 4
  · simp only [hq4, _root_.decide_true, ↓reduceIte] at hrip ⊢
    iapply (xjo12_pa (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (fi := fi) (fb := fb) (p := p)
      (s := (Jit.jexec (Jit.emit 0 1 0x8b 6 true 3 (((fi.fc.nlocals + (d - 1)) * 8 : Nat) : Int)) (xjcIn fi fb) s1).2)
      hS hsl hcfg hrip r4 r15 r5 hd2 hdm (by omega) hTL1 (by omega)) $$ HR HΦ Hfn Hp Hs Hsp Hos Hst
    iintro %f7 %⟨hcfg7, hrip7, h47, hg7, hk7⟩ Hp Hs Hsp Hos Hst
    ihave Hsp := xjo5_uncell $$ Hsp
    ihave Hfr := Hfr $$ Hp Hsp Hs
    have hcs' : ∀ i ∈ calleeSaved, i ≠ 5 → i ≠ 15 → (f7 .GPR)[i]! = G0[i]! :=
      fun i hi h5' h15' => (hk7 i hi h15').trans (rcs i hi h5' h15')
    simp only [Nat.add_zero, Jit.xjo12GeS1, hfc, hs1]
    iapply K $$ %f7 %⟨hcfg7, h47, (hcs' 14 (by simp [calleeSaved]) (by decide) (by decide)).trans h14,
      (hcs' 13 (by simp [calleeSaved]) (by decide) (by decide)).trans h13,
      (hcs' 3 (by simp [calleeSaved]) (by decide) (by decide)).trans h3,
      (hcs' 12 (by simp [calleeSaved]) (by decide) (by decide)).trans h12, .inr (.inl ⟨hrip7, hg7⟩)⟩
      Hpc Hfr Hos Hfb Hst
  · simp only [hq4, _root_.decide_false, Bool.false_eq_true, ↓reduceIte] at hrip ⊢
    iapply (xjo12_pg (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (fi := fi) (fb := fb) (p := p)
      (s := (Jit.jexec (Jit.emit 0 1 0x8b 6 true 3 (((fi.fc.nlocals + (d - 1)) * 8 : Nat) : Int)) (xjcIn fi fb) s1).2)
      hS hsl hcfg hrip r4 r15 hd2 hdm (by omega) hTL1 (by omega)) $$ HR HΦ Hfn Hp Hs Hsp Hos Hst
    iintro %f7 %⟨hcfg7, hrip7, h47, hg7, hk7⟩ Hp Hs Hsp Hos Hst
    ihave Hsp := xjo5_uncell $$ Hsp
    ihave Hfr := Hfr $$ Hp Hsp Hs
    have hcs' : ∀ i ∈ calleeSaved, i ≠ 5 → i ≠ 15 → (f7 .GPR)[i]! = G0[i]! :=
      fun i hi h5' h15' => (hk7 i hi h15').trans (rcs i hi h5' h15')
    simp only [Nat.add_zero, Jit.xjo12GeS1, hfc, hs1]
    iapply K $$ %f7 %⟨hcfg7, h47, (hcs' 14 (by simp [calleeSaved]) (by decide) (by decide)).trans h14,
      (hcs' 13 (by simp [calleeSaved]) (by decide) (by decide)).trans h13,
      (hcs' 3 (by simp [calleeSaved]) (by decide) (by decide)).trans h3,
      (hcs' 12 (by simp [calleeSaved]) (by decide) (by decide)).trans h12, .inr (.inl ⟨hrip7, hg7⟩)⟩
      Hpc Hfr Hos Hfb Hst

end

end SafeJIT.X86.Sep
