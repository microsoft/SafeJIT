import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpArr
import SafeJITX86.Jit.XJcIterOpW7C0

/-! # `xji_case` for `NEW_ARRAY` (`0x40f46c`) -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def xjo12NaCode : List Byte :=
  [0x41, 0x0f, 0xb7, 0x03, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x41, 0xb8, 0x07, 0x00, 0x00, 0x00,
   0x31, 0xf6, 0xba, 0x01, 0x00, 0x00, 0x00, 0x29, 0xc5, 0x41, 0x89, 0xc7, 0x48, 0x8b, 0x44, 0x24,
   0x60, 0x8b, 0x48, 0x14, 0x01, 0xe9, 0x89, 0xc8, 0xb9, 0x8d, 0x00, 0x00, 0x00, 0xc1, 0xe0, 0x03,
   0x50, 0x6a, 0x03, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0xe8, 0x17, 0xc9, 0xff, 0xff, 0x48, 0x8d, 0x7c,
   0x24, 0x70, 0x41, 0x0f, 0xb7, 0xd7, 0xbe, 0x06, 0x00, 0x00, 0x00, 0xe8, 0x14, 0xce, 0xff, 0xff,
   0x48, 0x8d, 0x7c, 0x24, 0x70, 0xbe, 0x30, 0x00, 0x00, 0x00, 0xe8, 0x95, 0xc7, 0xff, 0xff, 0x48,
   0x8b, 0x44, 0x24, 0x70, 0x45, 0x31, 0xc0, 0x31, 0xf6, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0xba,
   0x01, 0x00, 0x00, 0x00, 0x8b, 0x48, 0x14, 0x01, 0xe9, 0x89, 0xc8, 0xb9, 0x89, 0x00, 0x00, 0x00,
   0xc1, 0xe0, 0x03, 0x50, 0x6a, 0x03, 0x48, 0x8d, 0xbc, 0x24, 0x80, 0x00, 0x00, 0x00, 0xe8, 0xc1,
   0xc8, 0xff, 0xff, 0x48, 0x63, 0xc5]

theorem xjo12_na_code : textCode ⊢ codeAt 0x40f46c#64 xjo12NaCode := textCode_code (by decide +kernel)

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.li_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.call_m_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- **`NEW_ARRAY`** (`0x40f46c`). -/
theorem xjo12_na {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {n pc d : Nat}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hn : pc < fi.fc.len) (hop : fi.fc.byte pc = 38) (hd : fi.fc.depthAt pc = (d : Int))
    (hbuf : (Jit.jexec (Jit.genInsn pc 38 d) (xjcIn fi fb)
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)).2.buf.length < 2 ^ 27)
    (hg : XJiC g S p pmp fi.codeP pc 38 d) :
    ⊢ xjoGoal E Φ fr g os pm S p pmp fi fb pc 38
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)
      (Jit.jexec (Jit.genInsn pc 38 d) (xjcIn fi fb)
        (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)) := by
  have hTL := Jit.xji_TL_preInsn pc (xjcIn fi fb) _ (Jit.xji_traj_TL (xjcIn fi fb) n)
  rw [Jit.xjo12_genInsn_38] at hbuf ⊢
  generalize Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2 = s at *
  simp only [show (xjcIn fi fb).fc = fi.fc from rfl] at hbuf hTL ⊢
  obtain ⟨hcfg, hrip, h4, h14, h13, h3, h12, h5, h0, h1, h6, h10, h15, hlo⟩ := hg
  obtain ⟨h11, h2, h7⟩ := hlo (by decide)
  replace hrip : g .RIP = 0x40f46c#64 := hrip
  unfold xjoGoal
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave %⟨hwf, -⟩ := xjo5_fnro $$ Hfn
  ihave #Hc := (rtCtx_text.trans xjo12_na_code) $$ HR
  have hi := (hwf.2.2.2.2.2 pc (by omega))
  rw [hd] at hi
  obtain ⟨-, hsz, hpop, -, hd', -⟩ := hi
  simp only [Int.toNat_natCast, FnCode.effect, hop] at hsz hpop hd'
  have hsz' : pc + 3 ≤ fi.fc.len := hsz
  have hud : fi.fc.u16 (pc + 1) ≤ d := by simpa [Op.CONST, Op.GET_LOCAL, Op.GET_GLOBAL, Op.POP,
    Op.SET_LOCAL, Op.SET_GLOBAL, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.RETURN, Op.DUP, Op.DUP2, Op.ADD,
    Op.SNE, Op.JMP, Op.CALL, Op.NEW_ARRAY] using hpop
  have hdm' : d - fi.fc.u16 (pc + 1) + 1 ≤ fi.fc.maxStack := by simpa [Op.CONST, Op.GET_LOCAL, Op.GET_GLOBAL, Op.POP,
    Op.SET_LOCAL, Op.SET_GLOBAL, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.RETURN, Op.DUP, Op.DUP2, Op.ADD,
    Op.SNE, Op.JMP, Op.CALL, Op.NEW_ARRAY] using hd'
  have hnl := hwf.2.2.1
  have hms := hwf.2.2.2.1
  have hdm : d ≤ fi.fc.maxStack := by
    have := (hwf.2.2.2.2.2 pc (by omega)); rw [hd] at this; exact this.2.2.2.1
  generalize hu : fi.fc.u16 (pc + 1) = u at *
  have hu16 : u < 65536 := hu ▸ Jit.xjo5_u16_lt fi.fc (pc + 1)
  rw [show ((fi.fc.nlocals : Int) + ((d : Int) - (u : Int))) * 8 = (((fi.fc.nlocals + (d - u)) * 8 : Nat) : Int)
    by omega, show ((d : Int) - (u : Int)).toNat = d - u by omega] at hbuf ⊢
  simp only [Jit.xjo12Sst]
  simp only [Jit.xjo12Sst, Jit.jexec_emit, Jit.jexec_LI, Jit.jexec_CALL_M, List.length_append] at hbuf
  ihave ⟨Hp, Hsp, Hs, Hfr⟩ := xjo5_fr_open 41 (by decide) $$ Hfr
  ihave #Hnl := xjo5_nlocals $$ Hfn
  ihave #Hu := xjo5_code_u16 (i := pc + 1) (by omega) $$ Hfn
  rw [hu]
  have L := xjo5_lay (S := S) 41 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega]
  generalize hG : g .GPR = G0 at *
  xstep Hc with Hu (v := BitVec.ofNat 16 u)
  all_goals try rw [h11]
  all_goals try pside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have g5 : gpr32 f 5 = BitVec.ofNat 32 d := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h5]
    apply BitVec.eq_of_toNat_eq; simp
  have g0 : gpr32 f 0 = BitVec.ofNat 32 u := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  xstep Hc
  rw [g5, g0] at hgpr
  have g0 : gpr32 f 0 = BitVec.ofNat 32 u := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  xstep Hc
  rw [g0] at hgpr
  xstep Hc with Hp (v := p)
  all_goals try rw [h4]
  all_goals try pside
  have hrax : (f .GPR)[0]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try rw [hrax]
  all_goals try pside
  have g1 : gpr32 f 1 = BitVec.ofNat 32 fi.fc.nlocals := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have g5 : gpr32 f 5 = BitVec.ofNat 32 (d - u) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  xstep Hc
  rw [g1, g5] at hgpr
  have g1 : gpr32 f 1 = BitVec.ofNat 32 (fi.fc.nlocals + (d - u)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [g1] at hgpr
  xstep Hc
  have g0 : gpr32 f 0 = BitVec.ofNat 32 (fi.fc.nlocals + (d - u)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [g0] at hgpr
  have hrdx : (f .GPR)[0]! = BitVec.ofNat 64 ((fi.fc.nlocals + (d - u)) * 8) := by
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
  have q5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 (d - u) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub] <;> omega
  have q15 : (f .GPR)[15]! = BitVec.ofNat 64 u := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  generalize hF : f .GPR = F1 at *
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + (d - u)) * 8)))
  all_goals try (rw [hsp]; (try rw [hrdx]); mside)
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hsp, show S - 8 - 8 = S - 16#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f4a9#64 := ⟨_, rfl⟩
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
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x8d := by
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
    (ra := ra1) (va := 3#64) (vd := BitVec.ofNat 64 ((fi.fc.nlocals + (d - u)) * 8)) (rm := 3)
    (disp := (((fi.fc.nlocals + (d - u)) * 8 : Nat) : Int))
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
  have U := xjo5_unlay (S := S) 41 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  -- `LI(j, RSI, u)`
  ihave ⟨Hs38, H3⟩ := (slots_split (a := S - 328#64) (b := S - 24#64) 38 3 (by bv_omega)).1 $$ Hs
  ihave ⟨H1, H2⟩ := (slots_split (a := S - 24#64) (b := S - 16#64) 1 2 (by bv_omega)).1 $$ H3
  ihave ⟨%wr, Hr⟩ := xjo5_cell $$ H1
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  xstep Hc
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']
  generalize hF : f .GPR = F2 at *
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40f4bc#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra2)
  all_goals try (rw [hsp, show S - 16#64 - 8 = S - 24#64 by bv_omega]; subst hra2; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4']; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 6 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have h2c : (f .GPR)[2]! = BitVec.ofInt 64 (u : Int) := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hk2' 15 (by simp [calleeSaved]), q15]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = F1[i]! := by
    intro i hi
    have := hk2' i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo5_li (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb)
    (s := (Jit.jexec (Jit.emit 0 1 0x8d 7 true 3 (((fi.fc.nlocals + (d - u)) * 8 : Nat) : Int)) (xjcIn fi fb) s).2)
    (ra := ra2) (d := 6) (v := (u : Int))
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c (by decide)
    (by omega) (by omega) (by simp only [Jit.jexec_emit, List.length_append]; omega)
  rw [h4c, show S - 24#64 - 304#64 = S - 328#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs38 Hos Hst Hr
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs39 Hos Hst
  subst hra2
  have hk3' : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = F1[i]! := fun i hi => (hk3 i hi).trans (hk1 i hi)
  have h4'' : (f3 .GPR)[4]! = S - 16#64 := by rw [h43]; bv_omega
  clear hk3 hk1 h6c h7c h4c h2c eF hcfg hrip h43 M hk2' h4' hsp
  ihave Hs := (slots_split (a := S - 328#64) (b := S - 16#64) 39 2 (by bv_omega)).2 $$ [Hs39 H2]
  · iframe
  -- `CALL_M(j, H_NEW_ARRAY)`
  ihave ⟨Hs14, H3⟩ := (slots_split (a := S - 328#64) (b := S - 216#64) 14 27 (by bv_omega)).1 $$ Hs
  ihave ⟨H24, H3⟩ := (slots_split (a := S - 216#64) (b := S - 24#64) 24 3 (by bv_omega)).1 $$ H3
  ihave ⟨H1, H2⟩ := (slots_split (a := S - 24#64) (b := S - 16#64) 1 2 (by bv_omega)).1 $$ H3
  ihave ⟨%wr, Hr⟩ := xjo5_cell $$ H1
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc
  xstep Hc
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4'']
  generalize hF : f .GPR = F3 at *
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40f4cb#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra3)
  all_goals try (rw [hsp, show S - 16#64 - 8 = S - 24#64 by bv_omega]; subst hra3; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4'']; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 48 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = F1[i]! := by
    intro i hi
    have := hk3' i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo7_callm (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp)
    (s := (Jit.jexec (Jit.LI 6 (u : Int)) (xjcIn fi fb)
      (Jit.jexec (Jit.emit 0 1 0x8d 7 true 3 (((fi.fc.nlocals + (d - u)) * 8 : Nat) : Int)) (xjcIn fi fb) s).2).2)
    (ra := ra3) (off := 48)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c (by decide) (by decide)
    (by simp only [Jit.jexec_emit, Jit.jexec_LI, List.length_append]; omega)
  rw [h4c, show S - 24#64 - BitVec.ofNat 64 (8 * 24) = S - 216#64 by bv_omega] at M
  have eC : ∀ s' : Jit.JS, ({ s' with buf := s'.buf ++ Jit.callMB Jit.R_HELPERS 48 } : Jit.JS) =
      (Jit.jexec (Jit.CALL_M 13 48) (xjcIn fi fb) s').2 := fun s' => by rw [Jit.jexec_CALL_M]; rfl
  rw [eC] at M
  iapply M $$ HR HΦ H24 Hos Hst Hr
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ Hs25 Hos Hst
  subst hra3
  have hk4' : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = F1[i]! := fun i hi => (hk4 i hi).trans (hk1 i hi)
  have h4' : (f4 .GPR)[4]! = S - 16#64 := by rw [h44]; bv_omega
  clear hk4 hk1 h6c h7c h4c eF hcfg hrip h44 M hk3' h4'' hsp
  ihave Hs := (slots_split (a := S - 216#64) (b := S - 16#64) 25 2 (by bv_omega)).2 $$ [Hs25 H2]
  · iframe
  ihave Hs := (slots_split (a := S - 328#64) (b := S - 216#64) 14 27 (by bv_omega)).2 $$ [Hs14 Hs]
  · iframe
  -- the `STORE` of the result
  have L2 := xjo5_lay (S := S) 41 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L2
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L2 $$ Hs
  rw [show S - 40#64 + 8#64 = S - 32#64 by bv_omega, show S - 40#64 + 16#64 = S - 24#64 by bv_omega]
  generalize hG4 : f4 .GPR = G4 at *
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
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hrax])
  all_goals try pside
  have g1 : gpr32 f 1 = BitVec.ofNat 32 fi.fc.nlocals := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have g5 : gpr32 f 5 = BitVec.ofNat 32 (d - u) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hk4' 5 (by simp [calleeSaved])]; exact q5
  xstep Hc
  rw [g1, g5] at hgpr
  have g1 : gpr32 f 1 = BitVec.ofNat 32 (fi.fc.nlocals + (d - u)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [g1] at hgpr
  xstep Hc
  have g0 : gpr32 f 0 = BitVec.ofNat 32 (fi.fc.nlocals + (d - u)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [g0] at hgpr
  have hrdx : (f .GPR)[0]! = BitVec.ofNat 64 ((fi.fc.nlocals + (d - u)) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    exact xjo14_shl3 _ (by omega)
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']
  generalize hF : f .GPR = F4 at *
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + (d - u)) * 8)))
  all_goals try (rw [hsp, show S - 16#64 - 8 = S - 24#64 by bv_omega]; (try rw [hrdx]); mside)
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hsp, show S - 16#64 - 8 - 8 = S - 32#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra4, hra4⟩ : ∃ v : BitVec 64, v = 0x40f4ff#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra4)
  all_goals try (rw [hsp, show S - 16#64 - 8 - 8 - 8 = S - 40#64 by bv_omega]; subst hra4; mside)
  have h4c : (f .GPR)[4]! = S - 40#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x89 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = F1[i]! := by
    intro i hi
    have := hk4' i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb)
    (s := (Jit.jexec (Jit.CALL_M 13 48) (xjcIn fi fb) (Jit.jexec (Jit.LI 6 (u : Int)) (xjcIn fi fb)
      (Jit.jexec (Jit.emit 0 1 0x8d 7 true 3 (((fi.fc.nlocals + (d - u)) * 8 : Nat) : Int)) (xjcIn fi fb) s).2).2).2)
    (ra := ra4) (va := 3#64) (vd := BitVec.ofNat 64 ((fi.fc.nlocals + (d - u)) * 8)) (rm := 3)
    (disp := (((fi.fc.nlocals + (d - u)) * 8 : Nat) : Int))
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) (hvd _ (by omega)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega)
    (by simp only [Jit.jexec_emit, Jit.jexec_LI, Jit.jexec_CALL_M, List.length_append]; omega)
  rw [h4c, show S - 40#64 - 224#64 = S - 264#64 by bv_omega, show S - 40#64 + 8#64 = S - 32#64 by bv_omega,
    show S - 40#64 + 16#64 = S - 24#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f5 %⟨hcfg5, hrip5, h45, hk5⟩ Hs31 Hos Hst
  subst hra4
  have hk5' : ∀ i ∈ calleeSaved, (f5 .GPR)[i]! = F1[i]! := fun i hi => (hk5 i hi).trans (hk1 i hi)
  have h4'' : (f5 .GPR)[4]! = S - 32#64 := by rw [h45]; bv_omega
  clear hk5 hk1 h6c h7c h4c h2c h1c h8c h9c eF hcfg hrip h45 M hk4' h4' hsp hrdx
  generalize hG5 : f5 .GPR = G5 at *
  have g5 : gpr32 f5 5 = BitVec.ofNat 32 (d - u) := by
    simp only [gpr32]; rw [hG5, hk5' 5 (by simp [calleeSaved])]; exact q5
  xstep Hc
  have q4 : (f .GPR)[4]! = S - 32#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4'']
  have q0 : (f .GPR)[0]! = BitVec.ofNat 64 (d - u) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g5]
    exact xjo14_sx _ (by omega)
  have hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = F1[i]! := by
    intro i hi
    have := hk5' i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, hG5]
  have hk : d - u < (Jit.jexec (Jit.emit 0 1 0x89 0 true 3 (((fi.fc.nlocals + (d - u)) * 8 : Nat) : Int)) (xjcIn fi fb)
      (Jit.jexec (Jit.CALL_M 13 48) (xjcIn fi fb) (Jit.jexec (Jit.LI 6 (u : Int)) (xjcIn fi fb)
      (Jit.jexec (Jit.emit 0 1 0x8d 7 true 3 (((fi.fc.nlocals + (d - u)) * 8 : Nat) : Int)) (xjcIn fi fb) s).2).2).2).2.stype.length := by
    simp only [Jit.jexec_emit, Jit.jexec_LI, Jit.jexec_CALL_M]; rw [hTL.1]; exact Nat.lt_of_succ_le hdm'
  generalize (Jit.jexec (Jit.emit 0 1 0x89 0 true 3 (((fi.fc.nlocals + (d - u)) * 8 : Nat) : Int)) (xjcIn fi fb)
      (Jit.jexec (Jit.CALL_M 13 48) (xjcIn fi fb) (Jit.jexec (Jit.LI 6 (u : Int)) (xjcIn fi fb)
      (Jit.jexec (Jit.emit 0 1 0x8d 7 true 3 (((fi.fc.nlocals + (d - u)) * 8 : Nat) : Int)) (xjcIn fi fb) s).2).2).2).2 = s2 at *
  iapply (xjo5_sst (S := S) (pm := pm) hcfg hrip q4 q0 hk) $$ HR Hst
  iintro %f6 %⟨hcfg6, hrip6, h46, hg6, hk6⟩ Hst
  have U := xjo5_unlay (S := S) 41 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  ihave Hfr := Hfr $$ Hp Hsp Hs
  have hcs' : ∀ i ∈ calleeSaved, i ≠ 5 → i ≠ 15 → (f6 .GPR)[i]! = G0[i]! := by
    intro i hi h5' h15'
    refine (hk6 i ?_ ?_ ?_).trans ((hcs i hi).trans (hk0 i hi h5' h15')) <;>
      (simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; omega)
  simp only [Nat.add_zero]
  iapply K $$ %f6 %⟨hcfg6, h46, (hcs' 14 (by simp [calleeSaved]) (by decide) (by decide)).trans h14,
    (hcs' 13 (by simp [calleeSaved]) (by decide) (by decide)).trans h13,
    (hcs' 3 (by simp [calleeSaved]) (by decide) (by decide)).trans h3,
    (hcs' 12 (by simp [calleeSaved]) (by decide) (by decide)).trans h12, .inr (.inl ⟨hrip6, hg6⟩)⟩
    Hpc Hfr Hos Hfb Hst

end

end SafeJIT.X86.Sep
