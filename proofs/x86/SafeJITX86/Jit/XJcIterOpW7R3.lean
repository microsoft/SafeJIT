import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpW7R1
import SafeJITX86.Jit.XJcIterOpW7R2

/-! # `xji_case` for `RETURN` (`0x40c02d`) -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
variable [J : SafeJIT.Sep.JitModel] [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 8000000 in
theorem xjo7_op37 {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {n pc d : Nat}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hn : pc < fi.fc.len) (hop : fi.fc.byte pc = 37) (hd : fi.fc.depthAt pc = (d : Int))
    (hbuf : (Jit.jexec (Jit.genInsn pc 37 d) (xjcIn fi fb)
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)).2.buf.length < 2 ^ 27)
    (hg : XJiC g S p pmp fi.codeP pc 37 d) :
    ⊢ xjoGoal E Φ fr g os pm S p pmp fi fb pc 37
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)
      (Jit.jexec (Jit.genInsn pc 37 d) (xjcIn fi fb)
        (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)) := by
  rw [Jit.xjo7_genInsn_ret] at hbuf ⊢
  generalize Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2 = s at *
  simp only [Jit.xjSet4_length, List.length_append] at hbuf
  have hb5 : (Jit.branchFwdB none).length = 5 := by simp [Jit.branchFwdB]; rfl
  rw [hb5] at hbuf
  obtain ⟨hcfg, hrip, h4, h14, h13, h3, h12, h5, h0, h1, h6, h10, h15, -⟩ := hg
  replace hrip : g .RIP = 0x40c02d#64 := hrip
  unfold xjoGoal
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave %⟨hwf, -⟩ := xjo5_fnro $$ Hfn
  have hi := (hwf.2.2.2.2.2 pc (by omega))
  rw [hd] at hi
  obtain ⟨-, -, hpop, hdm, -, -, -, -, -, -, -⟩ := hi
  simp only [Int.toNat_natCast] at hpop hdm
  simp only [FnCode.effect, hop] at hpop
  have hd1 : 1 ≤ d := by
    simpa [Op.CONST, Op.GET_LOCAL, Op.GET_GLOBAL, Op.POP, Op.SET_LOCAL, Op.SET_GLOBAL,
      Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.RETURN] using hpop
  have hnl := hwf.2.2.1
  have hms := hwf.2.2.2.1
  ihave ⟨Hp, Hsp, Hs, Hfr⟩ := xjo5_fr_open 33 (by decide) $$ Hfr
  iapply (xjo7_ret1 (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (fb := fb) (s := s) hS hsl hcfg hrip h4 h5
    hd1 (by omega) hnl (by omega)) $$ HR HΦ Hfn Hp Hs Hos Hst
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ Hp Hs Hos Hst
  iapply (xjo7_ret2 (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) hS hsl hcfg1 hrip1 h41
    (by omega)) $$ HR HΦ Hs Hos Hst
  iintro %f2 %⟨hcfg2, hrip2, h42, g0, hk2⟩ Hs Hos Hst
  have hcs : ∀ i ∈ [3, 12, 13, 14], (f2 .GPR)[i]! = (g .GPR)[i]! := by
    intro i hi
    have hi' : i ∈ calleeSaved := by
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> decide
    rw [hk2 i hi, hk1 i hi']
  ihave Hfr := Hfr $$ Hp Hsp Hs
  simp only [Nat.add_zero]
  iapply K $$ %f2 %⟨hcfg2, h42, (hcs 14 (by simp)).trans h14,
    (hcs 13 (by simp)).trans h13, (hcs 3 (by simp)).trans h3,
    (hcs 12 (by simp)).trans h12, .inr (.inl ⟨hrip2, g0⟩)⟩ Hpc Hfr Hos Hfb Hst

end

end SafeJIT.X86.Sep
