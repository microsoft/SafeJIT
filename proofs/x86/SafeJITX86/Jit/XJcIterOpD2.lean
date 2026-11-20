import SafeJITX86.Jit.XJcIterOpD2It

/-! # `xji_case` for `DUP2` (`0x40fca8`)

A two-iteration loop over `k = d, d + 1` (`xjo5_d2it`), then `eax = nguards`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xjo5_sx16c (d : Nat) (h : d < 2 ^ 15) :
    BitVec.signExtend 64 (BitVec.setWidth 16 (BitVec.ofNat 64 d)) = BitVec.ofNat 64 d := by
  have h1 : BitVec.setWidth 16 (BitVec.ofNat 64 d) = BitVec.ofNat 16 d := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [h1]
  have hm : (BitVec.ofNat 16 d).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
  apply BitVec.eq_of_toNat_eq; simp; omega

variable [G : EngineGS]

def xjoD2ECode : List Byte :=
  [0x41, 0x89, 0xef, 0x48, 0x0f, 0xbf, 0xe8, 0x48, 0x8d, 0x45, 0x02, 0x48, 0x89, 0x44, 0x24, 0x08]

def xjoD2LCode : List Byte :=
  [0x48, 0x39, 0x6c, 0x24, 0x08, 0x0f, 0x85, 0x5d, 0xff, 0xff, 0xff, 0x8b, 0x84, 0x24, 0x98, 0x01,
   0x00, 0x00, 0xe9, 0xb9, 0xee, 0xff, 0xff]

theorem xjo5_d2e_code : textCode ⊢ codeAt 0x40fca8#64 xjoD2ECode := textCode_code (by decide +kernel)

theorem xjo5_d2l_code : textCode ⊢ codeAt 0x40fd50#64 xjoD2LCode := textCode_code (by decide +kernel)

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 8000000 in
theorem xjo5_dup2 {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {n pc d : Nat}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hn : pc < fi.fc.len) (hop : fi.fc.byte pc = 3) (hd : fi.fc.depthAt pc = (d : Int))
    (hbuf : (Jit.jexec (Jit.genInsn pc 3 d) (xjcIn fi fb)
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)).2.buf.length < 2 ^ 27)
    (hg : XJiC g S p pmp fi.codeP pc 3 d) :
    ⊢ xjoGoal E Φ fr g os pm S p pmp fi fb pc 3
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)
      (Jit.jexec (Jit.genInsn pc 3 d) (xjcIn fi fb)
        (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)) := by
  have hTL := Jit.xji_TL_preInsn pc (xjcIn fi fb) _ (Jit.xji_traj_TL (xjcIn fi fb) n)
  rw [Jit.xjo5_genInsn_dup2] at hbuf ⊢
  generalize Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2 = s at *
  have hb0 := Jit.xjo5_d2_buf (xjcIn fi fb) ((d : Int) - 1) ((d : Int) + 1) (Jit.xjoD2 (xjcIn fi fb) ((d : Int) - 2) d s)
  obtain ⟨hcfg, hrip, h4, h14, h13, h3, h12, h5, h0, h1, h6, h10, h15, hlo⟩ := hg
  replace hrip : g .RIP = 0x40fca8#64 := hrip
  unfold xjoGoal
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave %⟨hwf, -⟩ := xjo5_fnro $$ Hfn
  ihave #Hc := (rtCtx_text.trans xjo5_d2e_code) $$ HR
  ihave #Hl := (rtCtx_text.trans xjo5_d2l_code) $$ HR
  have hi := (hwf.2.2.2.2.2 pc (by omega))
  rw [hd] at hi
  obtain ⟨-, hsz, hpop, -, hd', -, -, -, -, -, -⟩ := hi
  simp only [Int.toNat_natCast] at hsz hd' hpop
  simp [FnCode.effect, hop, Op.CONST, Op.GET_LOCAL, Op.GET_GLOBAL, Op.POP, Op.SET_LOCAL, Op.SET_GLOBAL,
    Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.RETURN, Op.DUP, Op.DUP2] at hd' hpop
  have hd2 : 2 ≤ d := hpop
  have hms := hwf.2.2.2.1
  have hnl := hwf.2.2.1
  have hst : s.stype.length = fi.fc.maxStack := hTL.1
  ihave ⟨Hp, Hsp, Hs, Hfr⟩ := xjo5_fr_open 33 (by decide) $$ Hfr
  ihave ⟨%w8, H8⟩ := xjo5_cell $$ Hsp
  generalize hG : g .GPR = G0 at *
  have hx5 : gpr32 g 5 = BitVec.ofNat 32 d := by
    simp only [gpr32]; rw [hG, h5]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [hx5] at hgpr
  xstep Hc
  rw [h0, xjo5_sx16c d (by omega)] at hgpr
  xstep Hc
  have hv2 : BitVec.ofNat 64 d + 2#64 = BitVec.ofNat 64 (d + 2) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  xstep Hc with H8 writes (bytesOf 8 (BitVec.ofNat 64 (d + 2)))
  all_goals try (rw [h4]; (try rw [hv2]); mside)
  have hcs0 : ∀ i ∈ calleeSaved, i ≠ 5 → i ≠ 15 → (f .GPR)[i]! = G0[i]! := by
    intro i hi h5' h15'
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl h5' | exact absurd rfl h15' | simp (disch := decide) only [vector_set!_getElem!_ne]
  simp only at hbuf
  iapply (xjo5_d2it (S := S) (fi := fi) (fb := fb) (s := s) (j := d) (a := (d : Int) - 2) (b := (d : Int))
    hS hsl hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp; omega)
    hd2 (by omega) hnl rfl rfl (by omega) (by omega)) $$ HR HΦ Hfn Hp Hs Hos Hst
  iintro %f1 %⟨hcfg1, hrip1, h41, h51, h151, hk1⟩ Hp Hs Hos Hst
  clear hgpr hcfg hrip
  generalize hG1 : f1 .GPR = G1 at *
  xstep Hl with H8 (v := BitVec.ofNat 64 (d + 2))
  all_goals try (rw [h41])
  all_goals try mside
  xstep Hl
  have hsub1 : BitVec.ofNat 64 (d + 2) - BitVec.ofNat 64 (d + 1) = 1#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  rw [h51, hsub1] at hrip
  simp at hrip
  have hst1 : (Jit.xjoD2 (xjcIn fi fb) ((d : Int) - 2) (d : Int) s).stype.length = fi.fc.maxStack := by
    simp [Jit.xjoD2, Jit.jexec_emit, hst]
  iapply (xjo5_d2it (S := S) (fi := fi) (fb := fb) (s := Jit.xjoD2 (xjcIn fi fb) ((d : Int) - 2) (d : Int) s)
    (j := d + 1) (a := (d : Int) - 1) (b := (d : Int) + 1)
    hS hsl hcfg hrip (by rw [hgpr, h41]) (by rw [hgpr, h51]) (by rw [hgpr, h151])
    (by omega) (by omega) hnl (by push_cast; omega) (by push_cast; omega) (by omega) hbuf) $$ HR HΦ Hfn Hp Hs Hos Hst
  iintro %f2 %⟨hcfg2, hrip2, h42, h52, h152, hk2⟩ Hp Hs Hos Hst
  have hgs1 := hgpr
  clear hgpr hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hl with H8 (v := BitVec.ofNat 64 (d + 2))
  all_goals try (rw [h42])
  all_goals try mside
  xstep Hl
  rw [h52, show d + 1 + 1 = d + 2 by omega, BitVec.sub_self] at hrip
  simp at hrip
  generalize Jit.xjoD2 (xjcIn fi fb) ((d : Int) - 1) ((d : Int) + 1) (Jit.xjoD2 (xjcIn fi fb) ((d : Int) - 2) (d : Int) s) = s2 at *
  ihave ⟨Hn, Hst⟩ := xjo5_ng $$ Hst
  xstep Hl with Hn (v := BitVec.ofNat 32 s2.guards.length)
  all_goals try (rw [h42, show S + 408#64 = S + 96#64 + 312#64 by bv_omega])
  all_goals try pside
  xstep Hl
  ihave Hst := Hst $$ Hn
  ihave Hsp := xji_slot $$ [H8]
  · rw [← bytesOf_qword]; iexact H8
  ihave Hfr := Hfr $$ Hp Hsp Hs
  have hcs : ∀ i ∈ calleeSaved, i ≠ 5 → i ≠ 15 → (f .GPR)[i]! = G0[i]! := by
    intro i hi h5' h15'
    have h0' : i ≠ 0 := by
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; omega
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ h0'.symm, hk2 i hi h5' h15', hgs1, hk1 i hi h5' h15', hcs0 i hi h5' h15']
  iapply K $$ %f %⟨hcfg, ?_, (hcs 14 (by simp [calleeSaved]) (by decide) (by decide)).trans h14,
    (hcs 13 (by simp [calleeSaved]) (by decide) (by decide)).trans h13, (hcs 3 (by simp [calleeSaved]) (by decide) (by decide)).trans h3,
    (hcs 12 (by simp [calleeSaved]) (by decide) (by decide)).trans h12, .inr (.inl ⟨hrip, ?_⟩)⟩ Hpc Hfr Hos Hfb Hst
  · rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (by decide), h42]
  · simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp

end

end SafeJIT.X86.Sep
