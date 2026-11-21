/-
`gen_prologue(j)`: `gen_prologue_spec`.
-/
import SafeJITX86.Jit.XG.GenPrologueSE
import SafeJITX86.Jit.XG.GenPrologueEnd
import SafeJITX86.Jit.XG.GenPrologueLoop2
import SafeJITX86.Jit.XG.GenPrologueR
import SafeJITX86.Jit.Intf.XGenOps

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds xrealloc_spec.Stmt] [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds li_spec.Stmt]

theorem xpr_pushes_len : ((Jit.savedRegs.map Jit.xjPushB).flatten).length ≤ 12 := by decide
theorem xpr_pops_len : ((Jit.savedRegs.reverse.map Jit.xjPopB).flatten).length ≤ 12 := by decide

set_option maxHeartbeats 64000000 in
spec_holds gen_prologue_spec := by
  unfold XGSpec XGSpecR
  rw [Jit.xpr_exec]
  dsimp only
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40eda0#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xpr_code) $$ HP
  ihave #HR := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  rw [hsp] at hn8 ⊢
  ihave ⟨Hf, HW⟩ := xgW_push 5 (by omega) $$ HW
  ihave ⟨⟨%w4, P4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w0, P0⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 by rfl, show sp - 40 + 8 = sp - 32 by bv_omega,
    show sp - 32 + 8 = sp - 24 by bv_omega, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega]
  -- push %r14
  rw [ptsN_eq_bytes 8 (sp - 8) w0]
  xstep Hc with P0 writes (bytesOf 8 Gr[14]!)
  all_goals try (rw [hsp])
  all_goals try mside
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 16) w1, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P1 writes (bytesOf 8 Gr[13]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 24) w2, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 32) w3, show sp - 32 = sp - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P3 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hsp])
  all_goals try mside
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 40) w4, show sp - 40 = sp - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P4 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hsp])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  rw [show sp - 8 - 8 = sp - 16 by bv_omega, show sp - 16 - 8 = sp - 24 by bv_omega,
    show sp - 24 - 8 = sp - 32 by bv_omega, show sp - 32 - 8 = sp - 40 by bv_omega]
  have h4S : (f .GPR)[4]! = sp - 40 := by xreg; rw [hsp]; bv_omega
  have q3 : (f .GPR)[3]! = e.j := by xreg; exact h7
  have q5 : (f .GPR)[5]! = 0x419a90#64 := by xreg
  have q13 : (f .GPR)[13]! = 0x419a90#64 := by xreg
  have q14 : (f .GPR)[14]! = 0x419aa8#64 := by xreg
  have q15 : (f .GPR)[15]! = Gr[15]! := by xreg
  clear hgpr
  have hS : (sp - 40).toNat % 16 = 0 := by bv_omega
  have hN : 43 ≤ n - 5 := by omega
  -- the push loop
  ihave ⟨Hs, Hos, HB, Hcl⟩ := xgW_buf 19 (by omega) $$ HW
  rw [show sp - 40 - BitVec.ofNat 64 (8 * 19) = sp - 40 - 152 by rfl]
  iapply (xpr_pushLoop (Φ := Φ) (E := E) (os := e.os) (pm := e.pm) (S := sp - 40) (j := e.j) (Gr := f .GPR)
    q14 q3 6 0 f s.buf rfl (by decide) ⟨hcfg, hrip, h4S, fun _ _ _ _ => rfl, by rw [q13]⟩ (by omega))
    $$ Hc HR HΦ Hs Hos HB
  iintro %f1 %⟨c1, r1, h41, hk1, -⟩ Hs Hos HB
  rw [List.drop_zero]
  ihave HW := Hcl $$ %_ %(by simp) Hs Hos HB
  have L1 : ({ s with buf := s.buf ++ (Jit.savedRegs.map Jit.xjPushB).flatten } : Jit.JS).buf.length ≤
      s.buf.length + 12 := by simp only [List.length_append]; have := xpr_pushes_len; omega
  generalize hs1 : ({ s with buf := s.buf ++ (Jit.savedRegs.map Jit.xjPushB).flatten } : Jit.JS) = s1 at *
  have j1 : (f1 .GPR)[3]! = e.j := (hk1 3 (by decide) (by decide) (by decide)).trans q3
  have k5 : (f1 .GPR)[5]! = 0x419a90#64 := (hk1 5 (by decide) (by decide) (by decide)).trans q5
  have k15 : (f1 .GPR)[15]! = Gr[15]! := (hk1 15 (by decide) (by decide) (by decide)).trans q15
  -- segment A
  iapply (xpr_segA (Φ := Φ) (E := E) (Gr := f1 .GPR) c1 r1 h41 hS (fun _ _ => rfl) j1 hN (by omega)) $$ HP HW
  iintro %f2 %hp2 HW
  have L2 := xg_emit_len 0 1 0x83 5 false 4 0 e.i s1
  generalize hs2 : (Jit.jexec (Jit.emit 0 1 0x83 5 false 4 0) e.i s1).2 = s2 at *
  have L3 : ({ s2 with buf := s2.buf ++ [8#8] } : Jit.JS).buf.length = s2.buf.length + 1 := by simp
  generalize hs3 : ({ s2 with buf := s2.buf ++ [8#8] } : Jit.JS) = s3 at *
  -- segment B
  iapply (xpr_segB (Φ := Φ) (E := E) hp2 hS j1 hN (by omega)) $$ HP HW
  iintro %f3 %hp3 HW
  have L4 := xg_emit_len 0 1 0x89 7 false 5 0 e.i s3
  generalize hs4 : (Jit.jexec (Jit.emit 0 1 0x89 7 false 5 0) e.i s3).2 = s4 at *
  have L5 := xg_emit_len 0 1 0x8b 3 true 7 8 e.i s4
  generalize hs5 : (Jit.jexec (Jit.emit 0 1 0x8b 3 true 7 8) e.i s4).2 = s5 at *
  -- segment C
  iapply (xpr_li1 (Φ := Φ) (E := E) hp3 hS j1 hN (by omega)) $$ HP HW
  iintro %f4 %hp4 HW
  have L6 := xpr_li_len 14 Jit.INT_BOX.toInt e.i s5
  generalize hs6 : (Jit.jexec (Jit.LI 14 Jit.INT_BOX.toInt) e.i s5).2 = s6 at *
  iapply (xpr_li2 (Φ := Φ) (E := E) hp4 hS j1 hN (by omega)) $$ HP HW
  iintro %f5 %hp5 HW
  have L7 := xpr_li_len 15 Jit.V_FALSE.toInt e.i s6
  generalize hs7 : (Jit.jexec (Jit.LI 15 Jit.V_FALSE.toInt) e.i s6).2 = s7 at *
  iapply (xpr_li3 (Φ := Φ) (E := E) hp5 hS j1 hN (by omega)) $$ HP HW
  iintro %f6 %hp6 HW
  have L8 := xpr_li_len 13 e.i.helpers.toInt e.i s7
  generalize hs8 : (Jit.jexec (Jit.LI 13 e.i.helpers.toInt) e.i s7).2 = s8 at *
  iapply (xpr_li4 (Φ := Φ) (E := E) hp6 hS j1 hN (by omega)) $$ HP HW
  iintro %f7 %hp7 HW
  have L9 := xpr_li_len 12 e.i.globals.toInt e.i s8
  generalize hs9 : (Jit.jexec (Jit.LI 12 e.i.globals.toInt) e.i s8).2 = s9 at *
  -- segment D
  iapply (xpr_segD (Φ := Φ) (E := E) hp7 hS j1 hN (by omega)) $$ HP HW
  iintro %f8 %hp8 HW
  have L10 := xg_emit_len 0 0 0xff 4 false 6 0 e.i s9
  generalize hs10 : (Jit.jexec (Jit.emit 0 0 0xff 4 false 6 0) e.i s9).2 = s10 at *
  have L11 : ({ s10 with deoptExit := s10.buf.length } : Jit.JS).buf.length = s10.buf.length := rfl
  generalize hs11 : ({ s10 with deoptExit := s10.buf.length } : Jit.JS) = s11 at *
  have L12 := xg_emit_len 0 0 0x89 0 true 5 16 e.i s11
  generalize hs12 : (Jit.jexec (Jit.emit 0 0 0x89 0 true 5 16) e.i s11).2 = s12 at *
  -- segment E
  iapply (xpr_segE (Φ := Φ) (E := E) hp8 hS j1 hN (by omega)) $$ HP HW
  iintro %f9 %⟨c9, r9, h49, hk9⟩ HW
  have L13 := xg_emit_len 0 0 0x89 1 true 5 20 e.i s12
  generalize hs13 : (Jit.jexec (Jit.emit 0 0 0x89 1 true 5 20) e.i s12).2 = s13 at *
  have L14 := xpr_li_len 0 1 e.i s13
  generalize hs14 : (Jit.jexec (Jit.LI 0 1) e.i s13).2 = s14 at *
  have L15 : ({ s14 with epilogue := s14.buf.length } : Jit.JS).buf.length = s14.buf.length := rfl
  generalize hs15 : ({ s14 with epilogue := s14.buf.length } : Jit.JS) = s15 at *
  have L16 := xg_emit_len 0 1 0x83 0 false 4 0 e.i s15
  generalize hs16 : (Jit.jexec (Jit.emit 0 1 0x83 0 false 4 0) e.i s15).2 = s16 at *
  have L17 : ({ s16 with buf := s16.buf ++ [8#8] } : Jit.JS).buf.length = s16.buf.length + 1 := by simp
  generalize hs17 : ({ s16 with buf := s16.buf ++ [8#8] } : Jit.JS) = s17 at *
  -- the pop loop
  have g13 : ∀ i ∈ calleeSaved, i ≠ 12 → i ≠ 13 → (f9 .GPR)[i]! = ((f1 .GPR).set! 13 0x419aa4#64)[i]! :=
    fun i hi _ _ => hk9 i hi
  have g5 : ((f1 .GPR).set! 13 0x419aa4#64)[5]! = 0x419a90#64 := by
    simp (disch := decide) only [vector_set!_getElem!_ne]; exact k5
  have g3 : ((f1 .GPR).set! 13 0x419aa4#64)[3]! = e.j := by
    simp (disch := decide) only [vector_set!_getElem!_ne]; exact j1
  ihave ⟨Hs, Hos, HB, Hcl⟩ := xgW_buf 19 (by omega) $$ HW
  rw [show sp - 40 - BitVec.ofNat 64 (8 * 19) = sp - 40 - 152 by rfl]
  iapply (xpr_popLoop (Φ := Φ) (E := E) (os := e.os) (pm := e.pm) (S := sp - 40) (j := e.j)
    (Gr := (f1 .GPR).set! 13 0x419aa4#64) g5 g3 5 f9 s17.buf (by decide)
    ⟨c9, r9, h49, g13, by rw [hk9 13 (by decide)]; simp (disch := decide) only [vector_set!_getElem!_self]⟩
    (by omega)) $$ Hc HR HΦ Hs Hos HB
  iintro %f10 %⟨c10, r10, h410, hk10, -⟩ Hs Hos HB
  rw [show Jit.savedRegs.take (5 + 1) = Jit.savedRegs from rfl]
  have j10 : (f10 .GPR)[3]! = e.j := (hk10 3 (by decide) (by decide) (by decide)).trans g3
  have k10 : (f10 .GPR)[15]! = Gr[15]! := by
    rw [hk10 15 (by decide) (by decide) (by decide)]
    simp (disch := decide) only [vector_set!_getElem!_ne]; exact k15
  -- the final byte `ret`
  iapply (xpr_sR (Φ := Φ) (E := E) (os := e.os) (pm := e.pm) (Gr := f10 .GPR) c10 r10 h410 j10 (fun _ _ => rfl)
    (by simp only [List.length_append]; have := xpr_pops_len; omega)) $$ Hc HR HΦ Hs Hos HB
  iintro %f11 %⟨c11, r11, h411, hk11⟩ Hs Hos HB
  ihave HW := Hcl $$ %_ %(by simp) Hs Hos HB
  iapply (xpr_end (Φ := Φ) (E := E) (Gr := Gr) c11 r11 h411 ((hk11 15 (by decide)).trans k10) hpm)
    $$ Hc P4 P3 P2 P1 P0 Hr
  iintro %f12 %hret Hsl Hra
  ihave HW := (xgW_pop (e := e) (n := n) (sp := sp) 5 (by omega) (by omega)) $$ [Hsl HW]
  · rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 by rfl]
    iframe Hsl HW
  iapply Hk $$ %f12 %hret [HW] Hra
  isplitr
  · ipureintro; trivial
  subst hs17
  dsimp only
  iexact HW

end SafeJIT.X86.Sep
