import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpW7C2
import SafeJITX86.Jit.XJcIterOpW7M

/-! # `xji_case` for `CALL` (`0x40c0eb`) -/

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
variable [J : SafeJIT.Sep.JitModel] [SafeJIT.Holds SafeJIT.X86.Sep.li_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.call_m_spec.Stmt]

set_option maxHeartbeats 8000000 in
theorem xjo7_op36 {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {n pc d : Nat}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hn : pc < fi.fc.len) (hop : fi.fc.byte pc = 36) (hd : fi.fc.depthAt pc = (d : Int))
    (hbuf : (Jit.jexec (Jit.genInsn pc 36 d) (xjcIn fi fb)
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)).2.buf.length < 2 ^ 27)
    (hg : XJiC g S p pmp fi.codeP pc 36 d) :
    ⊢ xjoGoal E Φ fr g os pm S p pmp fi fb pc 36
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)
      (Jit.jexec (Jit.genInsn pc 36 d) (xjcIn fi fb)
        (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)) := by
  have htl := (Jit.xji_TL_preInsn pc (xjcIn fi fb) _ (Jit.xji_traj_TL (xjcIn fi fb) n)).1
  rw [Jit.xjo7_genInsn_call] at hbuf ⊢
  generalize Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2 = s at *
  simp only [show (xjcIn fi fb).fc = fi.fc from rfl] at *
  simp only [List.length_append] at hbuf
  obtain ⟨hcfg, hrip, h4, h14, h13, h3, h12, h5, h0, h1, h6, h10, h15, hlo⟩ := hg
  obtain ⟨h11, -, -⟩ := hlo (by decide)
  replace hrip : g .RIP = 0x40c0eb#64 := hrip
  unfold xjoGoal
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave %⟨hwf, -⟩ := xjo5_fnro $$ Hfn
  have hi := (hwf.2.2.2.2.2 pc (by omega))
  rw [hd] at hi
  obtain ⟨-, hsz, hpop, hdm, -, -, -, -, -, -, -, -⟩ := hi
  simp only [Int.toNat_natCast, FnCode.effect, hop] at hsz hpop hdm
  simp only [Op.CONST, Op.GET_LOCAL, Op.GET_GLOBAL, Op.POP, Op.SET_LOCAL, Op.SET_GLOBAL, Op.JMP_IF_FALSE,
    Op.JMP_IF_TRUE, Op.RETURN, Op.DUP, Op.DUP2, Op.ADD, Op.SNE, Op.JMP, Op.CALL] at hpop
  simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, _root_.or_false, _root_.and_false,
    if_false, if_true] at hpop
  have hsz' : pc + 1 < fi.fc.len := by simp [opSize, opArgBytes] at hsz; omega
  have hnl := hwf.2.2.1
  have hms := hwf.2.2.2.1
  have hk : ((d : Int) - 1 - (fi.fc.byte (pc + 1) : Int)) = ((d - 1 - fi.fc.byte (pc + 1) : Nat) : Int) := by
    omega
  simp only [hk, Int.toNat_natCast] at hbuf ⊢
  have hb1 := xjo7_liB_len (d := 6) (v := (fi.fc.nlocals : Int) + ((d - 1 - fi.fc.byte (pc + 1) : Nat) : Int))
  have hb2 := xjo7_liB_len (d := 2) (v := (fi.fc.byte (pc + 1) : Int))
  ihave ⟨Hp, Hsp, Hs, Hfr⟩ := xjo5_fr_open 41 (by decide) $$ Hfr
  rw [show BitVec.ofNat 64 (8 * 41) = 328#64 from rfl]
  iapply (xjo7_call1 (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (fb := fb) (s := s) (pc := pc)
    hS hsl hcfg hrip h4 h14 h5 h11 hsz' (by omega) (by omega) hnl (by omega)) $$ HR HΦ Hfn Hs Hos Hst
  iintro %f1 %⟨hcfg1, hrip1, h41, h51, hk1⟩ Hs Hos Hst
  iapply (xjo7_call2 (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (fi := fi)
    (k := d - 1 - fi.fc.byte (pc + 1)) hS hsl hcfg1 hrip1 h41 h51 (by simp; omega) (by omega) hnl
    (by simp only [List.length_append]; omega)) $$ HR HΦ Hfn Hp Hs Hos Hst
  iintro %f2 %⟨hcfg2, hrip2, h42, g0, hk2⟩ Hp Hs Hos Hst
  have hcs : ∀ i ∈ [3, 12, 13, 14], (f2 .GPR)[i]! = (g .GPR)[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  ihave Hfr := Hfr $$ Hp Hsp Hs
  simp only [Nat.add_zero, List.append_assoc]
  iapply K $$ %f2 %⟨hcfg2, h42, (hcs 14 (by simp)).trans h14,
    (hcs 13 (by simp)).trans h13, (hcs 3 (by simp)).trans h3,
    (hcs 12 (by simp)).trans h12, .inr (.inl ⟨hrip2, g0⟩)⟩ Hpc Hfr Hos Hfb Hst

end

end SafeJIT.X86.Sep
