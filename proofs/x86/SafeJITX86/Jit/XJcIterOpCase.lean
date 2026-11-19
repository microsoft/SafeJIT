import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpCst
import SafeJITX86.Jit.XJcIterOpPop
import SafeJITX86.Jit.XJcIterOpDup
import SafeJITX86.Jit.XJcIterOpD2
import SafeJITX86.Jit.XJcIterOpGL
import SafeJITX86.Jit.XJcIterOpSl
import SafeJITX86.Jit.XJcIterOpGG
import SafeJITX86.Jit.XJcIterOpGlob
import SafeJITX86.Jit.XJcIterOpJmp
import SafeJITX86.Jit.XJcIterOpBin2
import SafeJITX86.Jit.XJcIterOpCond5
import SafeJITX86.Jit.XJcIterOpW7R3

/-! # `xji_case`: the dispatch on the opcode

`XjoOK op` is `xji_case` for the opcode `op` (in the form `xjoGoal`); `xjo5_case_of` derives
`xji_case` from `XjoOK op` for all opcodes, and `xjo5_ok_all` assembles `XjoOK op` from the
per-opcode lemmas, with the opcodes still open as hypotheses. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-- `xji_case` for the opcode `op`. -/
structure XjoOK (op : Nat) : Prop where
  ok : ∀ {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {n pc d : Nat},
    S.toNat % 16 = 0 → 2056 ≤ S.toNat → fb.length = fi.fc.len →
    pc < fi.fc.len → fi.fc.byte pc = op → fi.fc.depthAt pc = (d : Int) →
    ¬ (Jit.collectsFeedback op = true ∧ Jit.fbAt (xjcIn fi fb) pc = 0) →
    (Jit.jexec (Jit.genInsn pc op d) (xjcIn fi fb)
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)).2.buf.length < 2 ^ 27 →
    XJiC g S p pmp fi.codeP pc op d →
    ⊢ xjoGoal E Φ fr g os pm S p pmp fi fb pc op
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)
      (Jit.jexec (Jit.genInsn pc op d) (xjcIn fi fb)
        (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2))

/-- `xji_case` from `XjoOK` for every opcode (the code is well-formed, so `op < Op.COUNT`). -/
theorem xjo5_case_of (h : ∀ op, op < 45 → XjoOK op)
    {E : CoPset} {Φ : Byte → IP} {f g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {n pc op d : Nat}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat) (hfb : fb.length = fi.fc.len)
    (hn : pc < fi.fc.len) (hop : fi.fc.byte pc = op)
    (hd : fi.fc.depthAt pc = (d : Int))
    (hfk : ¬ (Jit.collectsFeedback op = true ∧ Jit.fbAt (xjcIn fi fb) pc = 0))
    (hbuf : (Jit.jexec (Jit.genInsn pc op d) (xjcIn fi fb)
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)).2.buf.length < 2 ^ 27)
    (hg : XJiC g S p pmp fi.codeP pc op d) :
    ⊢ xjoGoal E Φ f g os pm S p pmp fi fb pc op
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)
      (Jit.jexec (Jit.genInsn pc op d) (xjcIn fi fb)
        (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)) := by
  have H := fun hlt => (h op hlt).ok (E := E) (Φ := Φ) (fr := f) (os := os) (pm := pm) (n := n)
    hS hsl hfb hn hop hd hfk hbuf hg
  unfold xjoGoal at H ⊢
  iintro #HR #HΦ #Hfn
  ihave %⟨hwf, -⟩ := xjo5_fnro $$ Hfn
  have hi := hwf.2.2.2.2.2 pc (by rw [hd]; omega)
  rw [hd] at hi
  have hlt : op < 45 := by
    have h1 := hi.1
    first
    | (rw [hop] at h1; exact h1)
    | (simp only [Int.toNat_natCast, hop] at h1; exact h1)
    | (simp only [SafeJIT.Sep.InstWF, Int.toNat_natCast, hop] at h1; exact h1)
  iapply (H hlt) $$ HR HΦ Hfn

variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.li_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xh_gen_binop_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xh_jump_to_pc_if_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.call_m_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xh_guard_int_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xh_guard_bool_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xh_strategy_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

theorem xjo5_ok0 : XjoOK 0 := ⟨fun hS hsl _ hn hop hd _ hbuf hg => xjo5_const hS hsl hn hop hd hbuf hg⟩
theorem xjo5_ok1 : XjoOK 1 := ⟨fun _ _ _ _ _ _ _ _ hg => xjo5_pop hg⟩
theorem xjo5_ok2 : XjoOK 2 := ⟨fun hS hsl _ hn hop hd _ hbuf hg => xjo5_dup hS hsl hn hop hd hbuf hg⟩
theorem xjo5_ok3 : XjoOK 3 := ⟨fun hS hsl _ hn hop hd _ hbuf hg => xjo5_dup2 hS hsl hn hop hd hbuf hg⟩
theorem xjo5_ok4 : XjoOK 4 := ⟨fun hS hsl _ hn hop hd _ hbuf hg => xjo5_gl hS hsl hn hop hd hbuf hg⟩
theorem xjo5_ok5 : XjoOK 5 := ⟨fun hS hsl _ hn hop hd _ hbuf hg => xjo5_sl hS hsl hn hop hd hbuf hg⟩
theorem xjo5_ok6 : XjoOK 6 := ⟨fun hS hsl _ hn hop hd _ hbuf hg => xjo5_gg hS hsl hn hop hd hbuf hg⟩
theorem xjo5_ok7 : XjoOK 7 := ⟨fun hS hsl _ hn hop hd _ hbuf hg => xjo5_sg hS hsl hn hop hd hbuf hg⟩
theorem xjo5_okBin (op : Nat) (hb : 8 ≤ op ∧ op ≤ 26) : XjoOK op :=
  ⟨fun hS hsl hfb hn hop hd hfk hbuf hg => xjo14_bin hS hsl hfb hn hop hb hd hfk hbuf hg⟩
theorem xjo5_ok33 : XjoOK 33 := ⟨fun hS hsl _ hn hop hd _ hbuf hg => xjo5_jmp hS hsl hn hop hd hbuf hg⟩
theorem xjo5_okCj (op : Nat) (hb : op = 34 ∨ op = 35) : XjoOK op :=
  ⟨fun hS hsl hfb hn hop hd hfk hbuf hg => xjo14_cj hS hsl hfb hn hop hb hd hfk hbuf hg⟩
theorem xjo5_ok37 : XjoOK 37 := ⟨fun hS hsl _ hn hop hd _ hbuf hg => xjo7_op37 hS hsl hn hop hd hbuf hg⟩

/-- All opcodes, with the ones still being proved (`27`–`32`, `36`, `38`–`44`) as hypotheses. -/
theorem xjo5_ok_all (h27 : XjoOK 27) (h28 : XjoOK 28) (h29 : XjoOK 29) (h30 : XjoOK 30)
    (h31 : XjoOK 31) (h32 : XjoOK 32) (h36 : XjoOK 36) (h38 : XjoOK 38) (h39 : XjoOK 39)
    (h40 : XjoOK 40) (h41 : XjoOK 41) (h42 : XjoOK 42) (h43 : XjoOK 43) (h44 : XjoOK 44) :
    ∀ op, op < 45 → XjoOK op := by
  intro op hop
  match op, hop with
  | 0, _ => exact xjo5_ok0
  | 1, _ => exact xjo5_ok1
  | 2, _ => exact xjo5_ok2
  | 3, _ => exact xjo5_ok3
  | 4, _ => exact xjo5_ok4
  | 5, _ => exact xjo5_ok5
  | 6, _ => exact xjo5_ok6
  | 7, _ => exact xjo5_ok7
  | 8, _ => exact xjo5_okBin 8 ⟨by decide, by decide⟩
  | 9, _ => exact xjo5_okBin 9 ⟨by decide, by decide⟩
  | 10, _ => exact xjo5_okBin 10 ⟨by decide, by decide⟩
  | 11, _ => exact xjo5_okBin 11 ⟨by decide, by decide⟩
  | 12, _ => exact xjo5_okBin 12 ⟨by decide, by decide⟩
  | 13, _ => exact xjo5_okBin 13 ⟨by decide, by decide⟩
  | 14, _ => exact xjo5_okBin 14 ⟨by decide, by decide⟩
  | 15, _ => exact xjo5_okBin 15 ⟨by decide, by decide⟩
  | 16, _ => exact xjo5_okBin 16 ⟨by decide, by decide⟩
  | 17, _ => exact xjo5_okBin 17 ⟨by decide, by decide⟩
  | 18, _ => exact xjo5_okBin 18 ⟨by decide, by decide⟩
  | 19, _ => exact xjo5_okBin 19 ⟨by decide, by decide⟩
  | 20, _ => exact xjo5_okBin 20 ⟨by decide, by decide⟩
  | 21, _ => exact xjo5_okBin 21 ⟨by decide, by decide⟩
  | 22, _ => exact xjo5_okBin 22 ⟨by decide, by decide⟩
  | 23, _ => exact xjo5_okBin 23 ⟨by decide, by decide⟩
  | 24, _ => exact xjo5_okBin 24 ⟨by decide, by decide⟩
  | 25, _ => exact xjo5_okBin 25 ⟨by decide, by decide⟩
  | 26, _ => exact xjo5_okBin 26 ⟨by decide, by decide⟩
  | 27, _ => exact h27
  | 28, _ => exact h28
  | 29, _ => exact h29
  | 30, _ => exact h30
  | 31, _ => exact h31
  | 32, _ => exact h32
  | 33, _ => exact xjo5_ok33
  | 34, _ => exact xjo5_okCj 34 (by decide)
  | 35, _ => exact xjo5_okCj 35 (by decide)
  | 36, _ => exact h36
  | 37, _ => exact xjo5_ok37
  | 38, _ => exact h38
  | 39, _ => exact h39
  | 40, _ => exact h40
  | 41, _ => exact h41
  | 42, _ => exact h42
  | 43, _ => exact h43
  | 44, _ => exact h44
  | _ + 45, h => exact absurd h (by omega)

end SafeJIT.X86.Sep
