import SafeJITX86.Jit.XJcIterOpBase

/-! # `xji_case` for `JMP` (`0x40c4ef`): `jump_to_pc_if(j, CC_ALWAYS, u16)`. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

theorem xjo5_genInsn_jmp (pc : Nat) (d : Int) (i : JIn) (s : JS) :
    jexec (genInsn pc 33 d) i s = (0, (jexec (jumpToPcIf none (i.fc.u16 (pc + 1))) i s).2) := by
  simp [genInsn, jexec_bind, collectsFeedback, isBinop, Sep.Op.CONST, Sep.Op.POP, Sep.Op.DUP,
    Sep.Op.DUP2, Sep.Op.GET_LOCAL, Sep.Op.SET_LOCAL, Sep.Op.GET_GLOBAL, Sep.Op.SET_GLOBAL, Sep.Op.JMP,
    Sep.Op.ADD, Sep.Op.SNE, Sep.Op.NEG, Sep.Op.DEC, Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE,
    Sep.Op.GET_ELEM, Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH]

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def xjoJmpCode : List Byte :=
  [0x41, 0x0f, 0xb7, 0x13, 0xbe, 0xff, 0xff, 0xff, 0xff, 0x48, 0x8d, 0x7c, 0x24, 0x60, 0xe8, 0xce,
   0xc1, 0xff, 0xff, 0x8b, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0xe9, 0x12, 0xf2, 0xff, 0xff]

theorem xjo5_jmp_code : textCode ⊢ codeAt 0x40c4ef#64 xjoJmpCode := textCode_code (by decide +kernel)

section
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xh_jump_to_pc_if_spec.Stmt]

set_option maxHeartbeats 8000000 in
theorem xjo5_jmp {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {n pc d : Nat}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hn : pc < fi.fc.len) (hop : fi.fc.byte pc = 33) (hd : fi.fc.depthAt pc = (d : Int))
    (hbuf : (Jit.jexec (Jit.genInsn pc 33 d) (xjcIn fi fb)
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)).2.buf.length < 2 ^ 27)
    (hg : XJiC g S p pmp fi.codeP pc 33 d) :
    ⊢ xjoGoal E Φ fr g os pm S p pmp fi fb pc 33
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)
      (Jit.jexec (Jit.genInsn pc 33 d) (xjcIn fi fb)
        (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)) := by
  have hfl := Jit.xjo5_fix_len pc (xjcIn fi fb) n
  have hbl := Jit.xjo5_len_le pc 33 d (xjcIn fi fb) n
  have hpl := Jit.xjo5_pcMap_len pc (xjcIn fi fb) n
  rw [Jit.xjo5_genInsn_jmp] at hbuf ⊢
  generalize Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2 = s at *
  rw [Jit.xjo5_genInsn_jmp] at hbl
  obtain ⟨hcfg, hrip, h4, h14, h13, h3, h12, h5, h0, h1, h6, h10, h15, hlo⟩ := hg
  obtain ⟨h11, h2, h7⟩ := hlo (by decide)
  replace hrip : g .RIP = 0x40c4ef#64 := hrip
  unfold xjoGoal
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave %⟨hwf, -⟩ := xjo5_fnro $$ Hfn
  ihave #Hc := (rtCtx_text.trans xjo5_jmp_code) $$ HR
  have hi := (hwf.2.2.2.2.2 pc (by omega))
  rw [hd] at hi
  obtain ⟨-, hsz, -, -, -, -, -, -, -, hjt, -⟩ := hi
  simp only [Int.toNat_natCast] at hjt hsz
  rw [hop] at hsz hjt
  have hsz' : pc + 3 ≤ fi.fc.len := hsz
  have ht := hjt (.inl rfl)
  have htl : fi.fc.u16 (pc + 1) < fi.fc.len := by
    unfold FnCode.depthAt at ht; split at ht <;> omega
  ihave #Hu := xjo5_code_u16 (i := pc + 1) (by omega) $$ Hfn
  generalize hG : g .GPR = G0 at *
  xstep Hc with Hu (v := BitVec.ofNat 16 (fi.fc.u16 (pc + 1)))
  all_goals try rw [h11]
  all_goals try pside
  xstep Hc
  xstep Hc
  have e1 := hgpr
  ihave ⟨Hs, Hfr⟩ := xjo5_fr_borrow 33 (by decide) $$ Hfr
  ihave ⟨Hs32, Hs1⟩ := (slots_split (b := S - 8#64) 32 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 8 (S - 8#64) w0]
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; rfl
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40c502#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have h6c : (f .GPR)[6]!.setWidth 32 = 0xffffffff#32 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hu := Jit.xjo5_u16_lt fi.fc (pc + 1)
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 (fi.fc.u16 (pc + 1)) := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  simp only [Jit.jexec_jumpToPcIf, List.length_append] at hbuf
  have M := xh_jump_to_pc_if_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (os := os)
    (pm := pm) (j := S + 0x60#64) (pmp := pmp) (i := xjcIn fi fb) (s := s) (cc := none)
    (t := fi.fc.u16 (pc + 1)) hcfg hrip rfl
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c (by simp) (by rw [hpl]; exact htl)
    (by omega) (by omega) (by omega)
  rw [h4c, show S - 8#64 - 256 = S - BitVec.ofNat 64 (8 * 33) by bv_omega] at M
  iapply M $$ HR HΦ Hs32 Hos Hst H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs32, Hos, Hst⟩ H0
  subst hra1
  ihave H0 := xji_slot $$ H0
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have h4' : (f2 .GPR)[4]! = S := by rw [h42]; bv_omega
  clear hk2 hk1 h6c h7c h4c h2c hs8 e1 hcfg hrip h42 M
  ihave ⟨Hn, Hst⟩ := xjo5_ng $$ Hst
  rw [show S + 0x60#64 + 312#64 = S + 0x198#64 by bv_omega]
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc with Hn (v := BitVec.ofNat 32 (Jit.jexec (Jit.jumpToPcIf none (fi.fc.u16 (pc + 1))) (xjcIn fi fb) s).2.guards.length)
  all_goals try rw [h4']
  all_goals try pside
  xstep Hc
  have hf : ∀ i, i ≠ 0 → (f .GPR)[i]! = G2[i]! := by
    intro i h0
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0)]
  have hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk2' i hi
    rw [hf i (by rintro rfl; simp [calleeSaved] at hi), this]
  have q4 : (f .GPR)[4]! = S := by rw [hf 4 (by decide), h4']
  have g0 : gpr32 f 0 = BitVec.ofNat 32
      (Jit.jexec (Jit.jumpToPcIf none (fi.fc.u16 (pc + 1))) (xjcIn fi fb) s).2.guards.length := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  ihave Hst := Hst $$ Hn
  ihave Hs := (slots_split (a := S - BitVec.ofNat 64 (8 * 33)) (b := S - 8#64) 32 1 (by bv_omega)).2 $$ [Hs32 H0]
  · iframe
  ihave Hfr := Hfr $$ Hs
  simp only [Nat.add_zero, show (xjcIn fi fb).fc = fi.fc from rfl]
  iapply K $$ %f %⟨hcfg, q4, (hcs 14 (by simp [calleeSaved])).trans h14,
    (hcs 13 (by simp [calleeSaved])).trans h13, (hcs 3 (by simp [calleeSaved])).trans h3,
    (hcs 12 (by simp [calleeSaved])).trans h12, .inr (.inl ⟨hrip, g0⟩)⟩ Hpc Hfr Hos Hfb Hst

end

end SafeJIT.X86.Sep
