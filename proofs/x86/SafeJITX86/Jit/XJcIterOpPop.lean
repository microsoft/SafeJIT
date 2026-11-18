import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpBase

/-! # `xji_case` for `POP`: no code (the jump table goes straight to the tail). -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xjo5_genInsn_pop (pc : Nat) (d : Int) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.genInsn pc 1 d) i s = (0, s) := by
  simp [Jit.genInsn, Jit.collectsFeedback, Jit.isBinop, Sep.Op.CONST, Sep.Op.POP,
    Sep.Op.ADD, Sep.Op.SNE, Sep.Op.NEG, Sep.Op.DEC, Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE,
    Sep.Op.GET_ELEM, Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH]

variable [G : EngineGS] [HG : HeapGS]

theorem xjo5_pop {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {n pc d : Nat}
    (hg : XJiC g S p pmp fi.codeP pc 1 d) :
    ⊢ xjoGoal E Φ fr g os pm S p pmp fi fb pc 1
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)
      (Jit.jexec (Jit.genInsn pc 1 d) (xjcIn fi fb)
        (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)) := by
  have hgd := (Jit.xjPreInsn_facts pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2).2.2.2.1
  rw [xjo5_genInsn_pop]
  obtain ⟨hcfg, hrip, h4, h14, h13, h3, h12, -⟩ := hg
  replace hrip : g .RIP = 0x40b728#64 := hrip
  unfold xjoGoal
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  iapply K $$ %g %⟨hcfg, h4, h14, h13, h3, by simpa using h12, .inr (.inr (.inl ⟨hrip, hgd⟩))⟩
    Hpc Hfr Hos Hfb Hst

end SafeJIT.X86.Sep
