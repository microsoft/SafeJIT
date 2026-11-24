import SafeJIT.X86.Jit.XG.CheckFactsTag
import SafeJIT.X86.Jit.XG.BoxBool

/-! `check_facts` (`src/x86_64/jit.c`): the boolean check from `0x40e800` (`t = AT_BOOL`):
`LI` and two `emit`s, the `put8` site, `put8 2; deopt_if CC_AE`, to the join `0x40fb7b`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds emit_os_spec.Stmt]
variable [SafeJIT.Holds deopt_if_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]
variable [SafeJIT.Holds li_spec.Stmt]

set_option maxHeartbeats 64000000 in
/-- After the second `emit` (`0x40e859`): `movslq`, drop both argument pairs, the `put8` site, `xcf_dt`. -/
theorem xcf_b3 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {sp : Addr} {fv : BitVec 64} {l t : Nat} {v1 v2 v3 v4 : BitVec 64}
    (hn : 46 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40e859#64) (h4 : (f .GPR)[4]! = sp - 104)
    (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h12 : (f .GPR)[12]! = fv) (h13 : (f .GPR)[14]! = BitVec.ofNat 64 l) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 t)
    (hl : s.buf.length + 400 < 2 ^ 29) :
    ⊢ codeAt 0x40e690#64 xcfCode -∗ gP e Φ -∗ xgW e (n - 13) (sp - 104) s -∗
      ptsN (sp - 104) (.own 1) rwPerm 8 v1 -∗ ptsN (sp - 96) (.own 1) rwPerm 8 v2 -∗
      ptsN (sp - 88) (.own 1) rwPerm 8 v3 -∗ ptsN (sp - 80) (.own 1) rwPerm 8 v4 -∗
      slots (sp - 72) 3 -∗
      xcfK e Φ E n sp (xcfP e sp fv l t 0x40e786#64)
        (Jit.jexec (Jit.deoptIf (some 3)) e.i { s with buf := s.buf ++ [2#8] }).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW V1 V2 T1 T2 Sc K
  generalize hG : f .GPR = G0 at *
  -- movslq 0x10(%rbx),%rdx
  ihave ⟨Hs', Hos', HB, Cl'⟩ := xg8_open (n := n - 13) (by omega) $$ HW
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xg8_open_buf $$ HB
  ihave ⟨%hle, Bc⟩ := xg8_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave HB := xg8_close_buf hc1 hc2 $$ Hpb Hlen Hcap Bc
  ihave HW := Cl' $$ %s.buf %(le_refl _) Hs' Hos' HB
  -- add $0x20,%rsp
  xstep Hc
  have h44 : (f .GPR)[4]! = sp - 72 := by xreg; rw [h4]; bv_omega
  ihave HW := xgW_pop (e := e) (sp := sp - 72) (n := n - 9) (s := s) 4 (by omega) (by bv_omega)
    $$ [HW T1 T2 V1 V2]
  · rw [show sp - 72 - BitVec.ofNat 64 (8 * 4) = sp - 104 by bv_omega, show n - 9 - 4 = n - 13 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [V1]
    · iexists _; iexact V1
    rw [show sp - 104 + 8 = sp - 96 by bv_omega]
    iapply slots_succ.2
    isplitl [V2]
    · iexists _; iexact V2
    rw [show sp - 96 + 8 = sp - 88 by bv_omega]
    iapply slots_succ.2
    isplitl [T1]
    · iexists _; iexact T1
    rw [show sp - 88 + 8 = sp - 80 by bv_omega]
    iapply slots_succ.2
    isplitl [T2]
    · iexists _; iexact T2
    iapply slots_zero
  have w4 : (f .GPR)[4]! = sp - 72 := h44
  have w3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have w5 : (f .GPR)[5]! = BitVec.ofNat 64 t := by xreg; exact h5
  have w12 : (f .GPR)[12]! = fv := by xreg; exact h12
  have w13 : (f .GPR)[14]! = BitVec.ofNat 64 l := by xreg; exact h13
  have w2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by xreg; exact cs_sext_ofNat (by omega)
  clear hgpr
  iapply xcf_site (G0 := f .GPR) (sp := sp) (s := s) (C := 0x40e861#64) (M := 0x40e9a1#64)
    (R := 0x40e9ad#64) (T := 0x40e86e#64) (.inr (.inr (.inr ⟨rfl, rfl, rfl, rfl⟩))) hn hcfg hrip w4 w3
    (fun _ _ => rfl) w2 (by omega) $$ Hc HP HW
  iintro Cl %f4 %b4 %cap4 %⟨hcfg4, hrip4, h44', hcs4, h04, h24, hlt4, hcap4⟩ Hs Hos Hpb Hlen Hcap Bc
  iapply xcf_dt (A := 0x40e86e#64) (R := 0x40e885#64) (c := 2#8) (cc := 3) (s := s)
    (.inr ⟨rfl, rfl, rfl, rfl⟩) hn hcfg4 hrip4 h44' hal hs8 (by rw [hcs4 3 (by decide)]; exact w3)
    (by rw [hcs4 12 (by decide)]; exact w12) (by rw [hcs4 14 (by decide)]; exact w13)
    (by rw [hcs4 5 (by decide)]; exact w5) h04 h24 hlt4 hcap4 (by omega)
    $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl Sc K



set_option maxHeartbeats 64000000 in
/-- After the first `emit` (`0x40e838`): the second `emit`, then `xcf_b3`. -/
theorem xcf_b2 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {sp : Addr} {fv : BitVec 64} {l t : Nat} {v3 v4 : BitVec 64}
    (hn : 46 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40e838#64) (h42 : (f .GPR)[4]! = sp - 88)
    (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (g3 : (f .GPR)[3]! = e.j)
    (g12 : (f .GPR)[12]! = fv) (g13 : (f .GPR)[14]! = BitVec.ofNat 64 l) (g5 : (f .GPR)[5]! = BitVec.ofNat 64 t)
    (hl1 : s.buf.length + 420 < 2 ^ 29) :
    ⊢ codeAt 0x40e690#64 xcfCode -∗ gP e Φ -∗ xgW e (n - 11) (sp - 88) s -∗
      ptsN (sp - 88) (.own 1) rwPerm 8 v3 -∗ ptsN (sp - 80) (.own 1) rwPerm 8 v4 -∗
      slots (sp - 72) 3 -∗
      xcfK e Φ E n sp (xcfP e sp fv l t 0x40e786#64)
        (Jit.jexec (Jit.deoptIf (some 3)) e.i
          { (Jit.jexec (Jit.emit 0 1 0x83 7 false 11 0) e.i s).2 with
            buf := (Jit.jexec (Jit.emit 0 1 0x83 7 false 11 0) e.i s).2.buf ++ [2#8] }).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW T1 T2 Sc K
  generalize hG2 : f .GPR = G2 at *
  -- push $0; edx; r9d; push $0xb; r8d; ecx; esi; rdi; call emit
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 11 - 2 = n - 14 + 1 by omega]
  ihave ⟨⟨%w2, Q2⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%c1, V1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%c2, V2⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 88 - BitVec.ofNat 64 (8 * 2) = sp - 88 - 8 - 8 by bv_omega,
    show sp - 88 - 8 - 8 + 8 = sp - 88 - 8 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 88 - 8) c2]
  xstep Hc with V2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (first | rw [h42] | (xreg; rw [h42]))
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 88 - 8 - 8) c1]
  xstep Hc with V1 writes (bytesOf 8 (11 : BitVec 64))
  all_goals try (first | rw [h42] | (xreg; rw [h42]))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 88 - 8 - 8 - 8) w2]
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40e859#64 := ⟨_, rfl⟩
  xstep Hc with Q2 writes (bytesOf 8 ra3)
  all_goals try (first | rw [h42] | (xreg; rw [h42]))
  all_goals try (subst hra3; mside)
  rw [bytesOf_qword ra3]
  have h4d : (f .GPR)[4]! = sp - 88 - 8 - 8 - 8 := by xreg; rw [h42]
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have q3 : (f .GPR)[3]! = e.j := by xreg; exact g3
  have q5 : (f .GPR)[5]! = BitVec.ofNat 64 t := by xreg; exact g5
  have q12 : (f .GPR)[12]! = fv := by xreg; exact g12
  have q13 : (f .GPR)[14]! = BitVec.ofNat 64 l := by xreg; exact g13
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 14) (s := s) (va := 11#64) (vd := 0#64)
    (pfx := 0) (w := 1) (opc := 0x83) (reg := 7) (rm := 11) (mem := false) (disp := 0) hce (by omega)
    (by xreg <;> rfl) (by xreg <;> rfl) (by xreg <;> rfl)
    (by xreg <;> rfl) (by xreg <;> rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega))
  ihave HM := M
  iapply (xgspecR_call (ra := ra3) h4d (by bv_omega)) $$ HM HP HW [V1 V2] Q2
  · unfold emitArgs
    try rw [h4d]
    rw [show sp - 88 - 8 - 8 - 8 + 8#64 = sp - 88 - 8 - 8 by bv_omega,
      show sp - 88 - 8 - 8 - 8 + 16#64 = sp - 88 - 8 by bv_omega]
    ihave V1 := ptsN_of_bytes $$ V1
    ihave V2 := ptsN_of_bytes $$ V2
    iframe V1 V2
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨V1, V2⟩ HW
  try rw [h4d]
  rw [show sp - 88 - 8 - 8 - 8 + 8#64 = sp - 104 by bv_omega,
    show sp - 88 - 8 - 8 - 8 + 16#64 = sp - 96 by bv_omega, show sp - 88 - 8 - 8 = sp - 104 by bv_omega,
    show n - 14 + 1 = n - 13 by omega]
  subst hra3
  have hl2 := xg_emit_len 0 1 0x83 7 false 11 0 e.i s
  iapply (xcf_b3 (s := (Jit.jexec (Jit.emit 0 1 0x83 7 false 11 0) e.i s).2) hn hcfg3 hrip3
    (by rw [h43]; (try rw [h4d]); bv_omega) hal hs8
    (by rw [hk3 3 (by decide)]; exact q3) (by rw [hk3 12 (by decide)]; exact q12)
    (by rw [hk3 14 (by decide)]; exact q13) (by rw [hk3 5 (by decide)]; exact q5)
    (by omega)) $$ Hc HP HW V1 V2 T1 T2 Sc K

set_option maxHeartbeats 64000000 in
/-- The boolean check from `0x40e800`, to the join `0x40e786`. -/
theorem xcf_bool {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {sp : Addr} {fv : BitVec 64} {l t : Nat}
    (hn : 48 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40e800#64) (h4 : (f .GPR)[4]! = sp - 72)
    (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h12 : (f .GPR)[12]! = fv) (h13 : (f .GPR)[14]! = BitVec.ofNat 64 l) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 t)
    (hl : s.buf.length + 500 < 2 ^ 29) :
    ⊢ codeAt 0x40e690#64 xcfCode -∗ gP e Φ -∗ xgW e (n - 9) (sp - 72) s -∗ slots (sp - 72) 3 -∗
      xcfK e Φ E n sp (xcfP e sp fv l t 0x40e786#64) (xcfB e.i s) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Sc K
  generalize hG : f .GPR = G0 at *
  -- movabs $V_FALSE,%rdx; mov $0xb,%esi; mov %rbx,%rdi; call LI
  xstep Hc
  xstep Hc
  xstep Hc
  rw [show n - 9 = n - 10 + 1 by omega]
  ihave ⟨⟨%w0, Q0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 72 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40e817#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 72 - 8 := by xreg; rw [h4]
  have hce : XGC e f &LI#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3⟩
  have f3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have f5 : (f .GPR)[5]! = BitVec.ofNat 64 t := by xreg; exact h5
  have f12 : (f .GPR)[12]! = fv := by xreg; exact h12
  have f13 : (f .GPR)[14]! = BitVec.ofNat 64 l := by xreg; exact h13
  ihave HS := li_g (e := e) (Φ := Φ) (E := E) (n := n - 10) (f := f) (s := s) (d := 11)
    (v := Jit.V_FALSE.toInt) hce (by omega) (by xreg; rfl) (by xreg; rw [vsb_vfalse])
    (by decide) (by decide) (by decide) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW Q0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; exact f3
  have g5 : (f2 .GPR)[5]! = BitVec.ofNat 64 t := by rw [hk2 5 (by decide)]; exact f5
  have g12 : (f2 .GPR)[12]! = fv := by rw [hk2 12 (by decide)]; exact f12
  have g13 : (f2 .GPR)[14]! = BitVec.ofNat 64 l := by rw [hk2 14 (by decide)]; exact f13
  replace h4 : (f2 .GPR)[4]! = sp - 72 := by rw [h42]; (try rw [h4d]); bv_omega
  clear hgpr hk2 hcfg hrip hce h4d f3 f5 f12 f13 h3 h5 h12 h13
  subst hra1
  have hl0 : (Jit.jexec (Jit.LI 11 Jit.V_FALSE.toInt) e.i s).2.buf.length + 490 < 2 ^ 29 := by
    have := vsb_li_len 11 Jit.V_FALSE.toInt e.i s; omega
  generalize hs0 : (Jit.jexec (Jit.LI 11 Jit.V_FALSE.toInt) e.i s).2 = s0 at *
  rw [show n - 10 + 1 = n - 9 by omega]
  generalize hG1 : f2 .GPR = G1 at *
  -- push $0; r9d; r8d; push $0xb; ecx; edx; esi; rdi; call emit
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 9 - 2 = n - 12 + 1 by omega]
  ihave ⟨⟨%w1, Q1⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%b1, T1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%b2, T2⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 72 - BitVec.ofNat 64 (8 * 2) = sp - 72 - 8 - 8 by bv_omega,
    show sp - 72 - 8 - 8 + 8 = sp - 72 - 8 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 72 - 8) b2]
  xstep Hc with T2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 72 - 8 - 8) b1]
  xstep Hc with T1 writes (bytesOf 8 (11 : BitVec 64))
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 72 - 8 - 8 - 8) w1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40e838#64 := ⟨_, rfl⟩
  xstep Hc with Q1 writes (bytesOf 8 ra2)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f2 .GPR)[4]! = sp - 72 - 8 - 8 - 8 := by xreg; rw [h4]
  have hce : XGC e f2 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have q3 : (f2 .GPR)[3]! = e.j := by xreg; exact g3
  have q5 : (f2 .GPR)[5]! = BitVec.ofNat 64 t := by xreg; exact g5
  have q12 : (f2 .GPR)[12]! = fv := by xreg; exact g12
  have q13 : (f2 .GPR)[14]! = BitVec.ofNat 64 l := by xreg; exact g13
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 12) (s := s0) (va := 11#64)
    (vd := 0#64) (pfx := 0) (w := 1) (opc := 0x31) (reg := 10) (rm := 11) (mem := false) (disp := 0) hce
    (by omega) (by xreg <;> rfl) (by xreg <;> rfl) (by xreg <;> rfl)
    (by xreg <;> rfl) (by xreg <;> rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega))
  ihave HM := M
  iapply (xgspecR_call (ra := ra2) h4d (by bv_omega)) $$ HM HP HW [T1 T2] Q1
  · unfold emitArgs
    try rw [h4d]
    rw [show sp - 72 - 8 - 8 - 8 + 8#64 = sp - 72 - 8 - 8 by bv_omega,
      show sp - 72 - 8 - 8 - 8 + 16#64 = sp - 72 - 8 by bv_omega]
    ihave T1 := ptsN_of_bytes $$ T1
    ihave T2 := ptsN_of_bytes $$ T2
    iframe T1 T2
  iintro %fX %⟨hcfg2, hrip2, h42, hk2⟩ ⟨T1, T2⟩ HW
  try rw [h4d]
  rw [show sp - 72 - 8 - 8 - 8 + 8#64 = sp - 88 by bv_omega,
    show sp - 72 - 8 - 8 - 8 + 16#64 = sp - 80 by bv_omega, show sp - 72 - 8 - 8 = sp - 88 by bv_omega,
    show n - 12 + 1 = n - 11 by omega]
  have g3 : (fX .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; exact q3
  have g5 : (fX .GPR)[5]! = BitVec.ofNat 64 t := by rw [hk2 5 (by decide)]; exact q5
  have g12 : (fX .GPR)[12]! = fv := by rw [hk2 12 (by decide)]; exact q12
  have g13 : (fX .GPR)[14]! = BitVec.ofNat 64 l := by rw [hk2 14 (by decide)]; exact q13
  replace h42 : (fX .GPR)[4]! = sp - 88 := by rw [h42]; (try rw [h4d]); bv_omega
  clear hgpr hk2 hcfg hrip hce h4d M q3 q5 q12 q13
  subst hra2
  have hl1 := xg_emit_len 0 1 0x31 10 false 11 0 e.i s0
  have hB : xcfB e.i s = (Jit.jexec (Jit.deoptIf (some 3)) e.i
      { (Jit.jexec (Jit.emit 0 1 0x83 7 false 11 0) e.i (Jit.jexec (Jit.emit 0 1 0x31 10 false 11 0) e.i s0).2).2 with
        buf := (Jit.jexec (Jit.emit 0 1 0x83 7 false 11 0) e.i
          (Jit.jexec (Jit.emit 0 1 0x31 10 false 11 0) e.i s0).2).2.buf ++ [2#8] }).2 := by
    rw [← hs0]
  rw [hB]
  iapply (xcf_b2 (s := (Jit.jexec (Jit.emit 0 1 0x31 10 false 11 0) e.i s0).2) (by omega) hcfg2 hrip2 h42 hal hs8
    g3 g12 g13 g5 (by omega)) $$ Hc HP HW T1 T2 Sc K

end SafeJIT.X86.Sep
