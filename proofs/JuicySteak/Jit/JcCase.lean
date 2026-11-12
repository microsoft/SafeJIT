import JuicySteak.Jit.JcDisp
import JuicySteak.Jit.JcCond
import JuicySteak.Jit.JcNew
import JuicySteak.Jit.JcRet

/-! `jit_compile`: the per-opcode cases of the main loop, combined. -/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem op_cases {op : Nat} (h : op < 42) : op = Op.CONST ∨ op = Op.POP ∨ op = Op.DUP ∨ op = Op.DUP2 ∨
    op = Op.GET_LOCAL ∨ op = Op.SET_LOCAL ∨ op = Op.GET_GLOBAL ∨ op = Op.SET_GLOBAL ∨ (8 ≤ op ∧ op ≤ 26) ∨
    (27 ≤ op ∧ op ≤ 32) ∨ op = Op.JMP ∨ op = Op.JMP_IF_FALSE ∨ op = Op.JMP_IF_TRUE ∨ op = Op.CALL ∨
    op = Op.RETURN ∨ op = Op.NEW_ARRAY ∨ op = Op.GET_ELEM ∨ op = Op.SET_ELEM ∨ op = Op.GET_LENGTH := by
  simp only [Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL,
    Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM,
    Op.GET_LENGTH]
  omega

theorem jcJT_ar : ∀ op < 42, 8 ≤ op → op ≤ 32 → (jcJT op).setWidth 64 = &jit_compile+0x1154#64 := by decide

section
variable [G : JuicyGS]

set_option maxHeartbeats 4000000 in
/-- `4000792c` for a unary operator: on to `40006e68`. -/
theorem jc_un792 {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat}
    (h : JcR x y S fp fi.codeP pc op (k + 1)) (hfc : i.fc = fi.fc) (hfb : i.fb = fb)
    (hpcl : pc < fi.fc.len) (hpfb : pc < fb.length) (hop : fi.fc.byte pc = op)
    (h27o : 27 ≤ op) (h32 : op ≤ 32) (hfz : fbAt i pc ≠ 0)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k + 1 < 2 ^ 20)
    (hl : s.buf.length + 58 < 2 ^ 28) (hw : FixW s) (hg : s.guards = [])
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fi.fbP fb s -∗
      jcK x f os S fp fi.fbP fb Φ pc op (exec (genInsn pc op ((k + 1 : Nat) : Int)) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0x1154#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HI #HΦ #Hfn HW K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases c
  · sl_regs y1 hy1
    have gA : JcA x y1 S fp fi.codeP pc op (k + 1) := by
      subst hy1
      exact { toJcB := (h.toJcB.upd _ (by decide)).upd _ (by decide)
              r18 := by simp [updX, h.r18]
              r27 := by simp [updX, h.r27]
              r23 := by simp [updX, h.r23]
              r24 := by simp [updX, h.r24]
              r28 := by simp [updX, h.r28]
              r11 := by simp [updX, h.r11] }
    iapply jc_unop gA hfc hfb hpcl hpfb hop h27o h32 hfz hk hn hl hw hg hS hpm hfp $$ Hc HR HI HΦ Hfn HW K
  · exfalso; rw [h.r28, h.r0, addiw_sub op 8 (by omega) (by omega) _ (by decide)] at c; bv_omega

/-- The resource of the slot `24(sp)`. -/
abbrev jS24 (S : Addr) : IP := iprop(∃ w : BitVec 64, ptsN (S + 24#64) (.own 1) rwPerm 8 w)

set_option maxHeartbeats 16000000 in
/-- The case of the instruction `op` at `pc` (at depth `d`), entered via the jump table. -/
theorem jc_case {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc op d : Nat}
    (h : JcR x y S fp fi.codeP pc op d) (hfc : i.fc = fi.fc) (hti : i.tgts = fi.tgts) (hfb : i.fb = fb)
    (hcs : i.consts = fi.consts) (hwf : fi.fc.CodeWF) (hcn : fi.consts.length = fi.fc.nconsts)
    (hdp : fi.fc.depthAt pc = d) (hW : fi.fc.Walk pc) (hpcl : pc < fi.fc.len) (hpfb : pc < fb.length)
    (hop : fi.fc.byte pc = op) (h42 : op < 42) (hfz : ¬(collectsFeedback op ∧ fbAt i pc = 0))
    (hst : s.stype.length = fi.fc.maxStack) (hlt : s.ltype.length = max fi.fc.nlocals 1)
    (hl : s.buf.length + 64 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) (hw : FixW s) (hg : s.guards = [])
    (hpl : s.pcMap.length = fi.fc.len) (he : s.epilogue < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fi.fbP fb s -∗ jS24 S -∗
      (jS24 S -∗ jcK x f os S fp fi.fbP fb Φ pc op (exec (genInsn pc op (d : Int)) i s)) -∗
      WP (AExpr.run ⟨(jcJT op).setWidth 64, y, f⟩) {{ Φ }} := by
  have hi : fi.fc.InstWF pc d := by
    have := hwf.2.2.2.2.2 pc (by omega); rwa [hdp, Int.toNat_natCast] at this
  have hnl := hwf.2.2.1
  have hms := hwf.2.2.2.1
  unfold FnCode.InstWF at hi
  simp only [hop] at hi
  obtain ⟨hop42, hsz, hpop, hdm, hdm', -, hcst, hloc, -, -, -, -⟩ := hi
  have hcl : fi.fc.len = fi.fc.code.length := rfl
  iintro #Hc #HR #HI #HΦ #Hfn HW H24 K
  rcases op_cases h42 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h8, h26⟩ | ⟨h27, h32⟩ | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- CONST
    have hef : fi.fc.effect pc = (0, 1) := by simp [FnCode.effect, hop, Op.CONST]
    simp only [hef] at hdm'
    rw [show (jcJT Op.CONST).setWidth 64 = &jit_compile+0x10ec#64 by decide]
    ispecialize K $$ H24
    iapply jc_const h hfc hcs (by simp [opSize, opArgBytes, Op.CONST] at hsz; omega) (by rw [hcn]; exact hcst rfl)
      (by omega) (by omega) (by omega) hS hpm hfp $$ Hc HR HΦ Hfn HW K
  · -- POP
    rw [show (jcJT Op.POP).setWidth 64 = &jit_compile+0x364#64 by decide]
    ispecialize K $$ H24
    iapply jc_pop h (by simp [hg]) $$ HW K
  · -- DUP
    have hef : fi.fc.effect pc = (1, 2) := by simp [FnCode.effect, hop, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH]
    simp only [hef] at hpop hdm'
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    rw [show (jcJT Op.DUP).setWidth 64 = &jit_compile+0x108c#64 by decide]
    ispecialize K $$ H24
    iapply jc_dup h hfc (by omega) (by omega) (by omega) hS hpm hfp $$ Hc HR HΦ Hfn HW K
  · -- DUP2
    have hef : fi.fc.effect pc = (2, 4) := by simp [FnCode.effect, hop, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH]
    simp only [hef] at hpop hdm'
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
    rw [show (jcJT Op.DUP2).setWidth 64 = &jit_compile+0x101c#64 by decide]
    ispecialize K $$ H24
    iapply jc_dup2 h hfc (by omega) (by omega) (by omega) hS hpm hfp $$ Hc HR HΦ Hfn HW K
  · -- GET_LOCAL
    have hef : fi.fc.effect pc = (0, 1) := by simp [FnCode.effect, hop, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH]
    simp only [hef] at hpop hdm'
    rw [show (jcJT Op.GET_LOCAL).setWidth 64 = &jit_compile+0xfa4#64 by decide]
    ispecialize K $$ H24
    have hu := hloc (Or.inl rfl)
    iapply jc_getl h hfc (by simp [opSize, opArgBytes, Op.GET_LOCAL] at hsz; omega) (by omega) (by rw [hlt]; omega) (by omega) (by omega)
      hS hpm hfp $$ Hc HR HΦ Hfn HW K
  · -- SET_LOCAL
    have hef : fi.fc.effect pc = (1, 0) := by simp [FnCode.effect, hop, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH]
    simp only [hef] at hpop hdm'
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    rw [show (jcJT Op.SET_LOCAL).setWidth 64 = &jit_compile+0xf00#64 by decide]
    ispecialize K $$ H24
    have hu := hloc (Or.inr rfl)
    iapply jc_setl h hfc (by simp [opSize, opArgBytes, Op.SET_LOCAL] at hsz; omega) (by omega) (by rw [hlt]; omega) (by omega) (by omega)
      hS hpm hfp $$ Hc HR HΦ Hfn HW K
  · -- GET_GLOBAL
    have hef : fi.fc.effect pc = (0, 1) := by simp [FnCode.effect, hop, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH]
    simp only [hef] at hpop hdm'
    rw [show (jcJT Op.GET_GLOBAL).setWidth 64 = &jit_compile+0xe90#64 by decide]
    ispecialize K $$ H24
    iapply jc_getg h hfc (by simp [opSize, opArgBytes, Op.GET_GLOBAL] at hsz; omega) (by omega) (by omega) (by omega) hS hpm hfp $$ Hc HR HΦ Hfn HW K
  · -- SET_GLOBAL
    have hef : fi.fc.effect pc = (1, 0) := by simp [FnCode.effect, hop, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH]
    simp only [hef] at hpop hdm'
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    rw [show (jcJT Op.SET_GLOBAL).setWidth 64 = &jit_compile+0xe48#64 by decide]
    ispecialize K $$ H24
    iapply jc_setg h hfc (by simp [opSize, opArgBytes, Op.SET_GLOBAL] at hsz; omega) (by omega) (by omega) hS hpm hfp $$ Hc HR HΦ Hfn HW K
  · -- binary operators
    have hef : fi.fc.effect pc = (2, 1) := by
      simp only [FnCode.effect, hop, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    simp only [hef] at hpop hdm'
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
    have hcf : collectsFeedback op = true := by simp [collectsFeedback, isBinop, Op.ADD, Op.SNE]; omega
    have hfz' : fbAt i pc ≠ 0 := fun h0 => hfz ⟨hcf, h0⟩
    rw [jcJT_ar op h42 h8 (by omega)]
    ispecialize K $$ H24
    iapply jc_binop h hfc hti hfb hpcl hW hpfb hop h8 h26 hfz' (by omega) (by omega) (by omega) hF hw hg hpl
      hS hpm hfp $$ Hc HR HI HΦ Hfn HW K
  · -- unary operators
    have hef : fi.fc.effect pc = (1, 1) := by
      simp only [FnCode.effect, hop, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega)]
    simp only [hef] at hpop hdm'
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    have hcf : collectsFeedback op = true := by
      simp [collectsFeedback, isBinop, Op.ADD, Op.SNE, Op.NEG, Op.DEC]; omega
    have hfz' : fbAt i pc ≠ 0 := fun h0 => hfz ⟨hcf, h0⟩
    rw [jcJT_ar op h42 (by omega) (by omega)]
    ispecialize K $$ H24
    iapply jc_un792 h hfc hfb hpcl hpfb hop h27 h32 hfz' (by omega) (by omega) (by omega) hw hg
      hS hpm hfp $$ Hc HR HI HΦ Hfn HW K
  · -- JMP
    rw [show (jcJT Op.JMP).setWidth 64 = &jit_compile+0xe24#64 by decide]
    ispecialize K $$ H24
    iapply jc_jmp h hfc (by simp [opSize, opArgBytes, Op.JMP] at hsz; omega) (by omega) hF hS hpm $$ Hc HR HΦ Hfn HW K
  · -- JMP_IF_FALSE
    have hef : fi.fc.effect pc = (1, 0) := by simp [FnCode.effect, hop, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH]
    simp only [hef] at hpop hdm'
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    have hfz' : fbAt i pc ≠ 0 := fun h0 => hfz ⟨by decide, h0⟩
    rw [show (jcJT Op.JMP_IF_FALSE).setWidth 64 = &jit_compile+0x91c#64 by decide]
    iapply jc_cjump h (Or.inl rfl) hfc hfb (by simp [opSize, opArgBytes, Op.JMP_IF_FALSE] at hsz; omega) hpfb hfz' (by omega) (by omega) (by omega)
      hF hS hpm hfp $$ Hc HR HΦ Hfn HW H24 K
  · -- JMP_IF_TRUE
    have hef : fi.fc.effect pc = (1, 0) := by simp [FnCode.effect, hop, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH]
    simp only [hef] at hpop hdm'
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    have hfz' : fbAt i pc ≠ 0 := fun h0 => hfz ⟨by decide, h0⟩
    rw [show (jcJT Op.JMP_IF_TRUE).setWidth 64 = &jit_compile+0x91c#64 by decide]
    iapply jc_cjump h (Or.inr rfl) hfc hfb (by simp [opSize, opArgBytes, Op.JMP_IF_TRUE] at hsz; omega) hpfb hfz' (by omega) (by omega) (by omega)
      hF hS hpm hfp $$ Hc HR HΦ Hfn HW H24 K
  · -- CALL
    have hef : fi.fc.effect pc = (fi.fc.byte (pc + 1) + 1, 1) := by simp [FnCode.effect, hop, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH]
    simp only [hef] at hpop hdm'
    obtain ⟨k, rfl⟩ : ∃ k, d = k + fi.fc.byte (pc + 1) + 1 := ⟨d - fi.fc.byte (pc + 1) - 1, by omega⟩
    rw [show (jcJT Op.CALL).setWidth 64 = &jit_compile+0xb0c#64 by decide]
    ispecialize K $$ H24
    iapply jc_call h hfc (by simp [opSize, opArgBytes, Op.CALL] at hsz; omega) rfl (by omega) (by omega)
      (by omega) hS hpm hfp $$ Hc HR HΦ Hfn HW K
  · -- RETURN
    have hef : fi.fc.effect pc = (1, 0) := by simp [FnCode.effect, hop, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH]
    simp only [hef] at hpop hdm'
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    rw [show (jcJT Op.RETURN).setWidth 64 = &jit_compile+0xab0#64 by decide]
    ispecialize K $$ H24
    iapply jc_ret h hfc (by omega) (by omega) he hS hpm hfp $$ Hc HR HΦ Hfn HW K
  · -- NEW_ARRAY
    have hef : fi.fc.effect pc = (fi.fc.u16 (pc + 1), 1) := by simp [FnCode.effect, hop, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH]
    simp only [hef] at hpop hdm'
    obtain ⟨k, rfl⟩ : ∃ k, d = k + fi.fc.u16 (pc + 1) := ⟨d - fi.fc.u16 (pc + 1), by omega⟩
    rw [show (jcJT Op.NEW_ARRAY).setWidth 64 = &jit_compile+0x9f4#64 by decide]
    ispecialize K $$ H24
    iapply jc_new h hfc (by simp [opSize, opArgBytes, Op.NEW_ARRAY] at hsz; omega) rfl (by omega) (by omega) (by omega) hS hpm hfp
      $$ Hc HR HΦ Hfn HW K
  · -- GET_ELEM
    have hef : fi.fc.effect pc = (2, 1) := by simp [FnCode.effect, hop, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH]
    simp only [hef] at hpop hdm'
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
    have hfz' : fbAt i pc ≠ 0 := fun h0 => hfz ⟨by decide, h0⟩
    rw [show (jcJT Op.GET_ELEM).setWidth 64 = &jit_compile+0xd6c#64 by decide]
    ispecialize K $$ H24
    iapply jc_gelem h hfc hfb hpcl hpfb hfz' (by omega) (by omega) (by omega) hS hpm hfp $$ Hc HR HΦ Hfn HW K
  · -- SET_ELEM
    have hef : fi.fc.effect pc = (3, 1) := by simp [FnCode.effect, hop, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH]
    simp only [hef] at hpop hdm'
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
    have hfz' : fbAt i pc ≠ 0 := fun h0 => hfz ⟨by decide, h0⟩
    rw [show (jcJT Op.SET_ELEM).setWidth 64 = &jit_compile+0xc10#64 by decide]
    iapply jc_selem h hfc hfb hpcl hpfb hfz' (by omega) (by omega) (by omega) hS hpm hfp
      $$ Hc HR HΦ Hfn HW H24 K
  · -- GET_LENGTH
    have hef : fi.fc.effect pc = (1, 1) := by simp [FnCode.effect, hop, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH]
    simp only [hef] at hpop hdm'
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    have hfz' : fbAt i pc ≠ 0 := fun h0 => hfz ⟨by decide, h0⟩
    rw [show (jcJT Op.GET_LENGTH).setWidth 64 = &jit_compile+0xb8c#64 by decide]
    ispecialize K $$ H24
    iapply jc_glen h hfc hfb hpcl hpfb hfz' (by omega) (by omega) (by omega) hS hpm hfp $$ Hc HR HΦ Hfn HW K

end

end JuicySteak.Jit
