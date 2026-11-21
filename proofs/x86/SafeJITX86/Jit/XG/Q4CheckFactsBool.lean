import SafeJITX86.Jit.XG.CheckFactsTag

/-! `check_facts` (`src/x86_64/jit.c`): the boolean check from `0x40fbf8` (`t = AT_BOOL`):
three `emit`s, the `put8` site, `put8 2; deopt_if CC_AE`, to the join `0x40fb7b`. -/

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

set_option maxHeartbeats 64000000 in
/-- After the third `emit` (`0x40fc5f`): pop its arguments, the `put8` site, `xcf_dt`. -/
theorem xcf_b3 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {sp : Addr} {fv : BitVec 64} {l t : Nat} {v1 v2 : BitVec 64}
    (hn : 46 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40fc5f#64) (h4 : (f .GPR)[4]! = sp - 88)
    (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h12 : (f .GPR)[12]! = fv) (h13 : (f .GPR)[13]! = BitVec.ofNat 64 l) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 t)
    (hl : s.buf.length + 400 < 2 ^ 29) :
    ⊢ codeAt 0x40fa70#64 xcfCode -∗ gP e Φ -∗ xgW e (n - 11) (sp - 88) s -∗
      ptsN (sp - 88) (.own 1) rwPerm 8 v1 -∗ ptsN (sp - 80) (.own 1) rwPerm 8 v2 -∗
      slots (sp - 72) 3 -∗
      xcfK e Φ E n sp (xcfP e sp fv l t 0x40fb7b#64)
        (Jit.jexec (Jit.deoptIf (some 3)) e.i { s with buf := s.buf ++ [2#8] }).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW A1 A2 Sc K
  generalize hG : f .GPR = G0 at *
  -- pop %r10; movslq 0x10(%rbx),%rdx; pop %r11
  rw [ptsN_eq_bytes 8 (sp - 88) v1]
  xstep Hc with A1 (v := v1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  ihave ⟨Hs', Hos', HB, Cl'⟩ := xg8_open (n := n - 11) (by omega) $$ HW
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xg8_open_buf $$ HB
  ihave ⟨%hle, Bc⟩ := xg8_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave HB := xg8_close_buf hc1 hc2 $$ Hpb Hlen Hcap Bc
  ihave HW := Cl' $$ %s.buf %(le_refl _) Hs' Hos' HB
  have hq : G0[4]! + 8 = sp - 80 := by rw [h4]; bv_omega
  rw [ptsN_eq_bytes 8 (sp - 80) v2]
  xstep Hc with A2 (v := v2)
  all_goals try (first | rw [hq] | (xreg; rw [hq]))
  all_goals try mside
  ihave A1 := ptsN_of_bytes $$ A1
  ihave A2 := ptsN_of_bytes $$ A2
  ihave HW := xgW_pop (e := e) (sp := sp - 72) (n := n - 9) (s := s) 2 (by omega) (by bv_omega) $$ [HW A1 A2]
  · rw [show sp - 72 - BitVec.ofNat 64 (8 * 2) = sp - 88 by bv_omega, show n - 9 - 2 = n - 11 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [A1]
    · iexists _; iexact A1
    rw [show sp - 88 + 8 = sp - 80 by bv_omega]
    iapply slots_succ.2
    isplitl [A2]
    · iexists _; iexact A2
    iapply slots_zero
  have w4 : (f .GPR)[4]! = sp - 72 := by xreg; rw [hq]; bv_omega
  have w3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have w5 : (f .GPR)[5]! = BitVec.ofNat 64 t := by xreg; exact h5
  have w12 : (f .GPR)[12]! = fv := by xreg; exact h12
  have w13 : (f .GPR)[13]! = BitVec.ofNat 64 l := by xreg; exact h13
  have w2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by xreg; exact cs_sext_ofNat (by omega)
  clear hgpr
  iapply xcf_site (G0 := f .GPR) (sp := sp) (s := s) (C := 0x40fc67#64) (M := 0x40fda1#64)
    (R := 0x40fdad#64) (T := 0x40fc74#64) (.inr (.inr (.inr ⟨rfl, rfl, rfl, rfl⟩))) hn hcfg hrip w4 w3
    (fun _ _ => rfl) w2 (by omega) $$ Hc HP HW
  iintro Cl %f4 %b4 %cap4 %⟨hcfg4, hrip4, h44', hcs4, h04, h24, hlt4, hcap4⟩ Hs Hos Hpb Hlen Hcap Bc
  iapply xcf_dt (A := 0x40fc74#64) (R := 0x40fc8b#64) (c := 2#8) (cc := 3) (s := s)
    (.inr ⟨rfl, rfl, rfl, rfl⟩) hn hcfg4 hrip4 h44' hal hs8 (by rw [hcs4 3 (by decide)]; exact w3)
    (by rw [hcs4 12 (by decide)]; exact w12) (by rw [hcs4 13 (by decide)]; exact w13)
    (by rw [hcs4 5 (by decide)]; exact w5) h04 h24 hlt4 hcap4 (by omega)
    $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl Sc K


set_option maxHeartbeats 64000000 in
/-- After the second `emit` (`0x40fc3a`): drop both argument pairs, the third `emit`, `xcf_b3`. -/
theorem xcf_b2 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {sp : Addr} {fv : BitVec 64} {l t : Nat} {v1 v2 v3 v4 : BitVec 64}
    (hn : 46 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40fc3a#64) (h4 : (f .GPR)[4]! = sp - 104)
    (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h12 : (f .GPR)[12]! = fv) (h13 : (f .GPR)[13]! = BitVec.ofNat 64 l) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 t)
    (hl : s.buf.length + 420 < 2 ^ 29) :
    ⊢ codeAt 0x40fa70#64 xcfCode -∗ gP e Φ -∗ xgW e (n - 13) (sp - 104) s -∗
      ptsN (sp - 104) (.own 1) rwPerm 8 v1 -∗ ptsN (sp - 96) (.own 1) rwPerm 8 v2 -∗
      ptsN (sp - 88) (.own 1) rwPerm 8 v3 -∗ ptsN (sp - 80) (.own 1) rwPerm 8 v4 -∗
      slots (sp - 72) 3 -∗
      xcfK e Φ E n sp (xcfP e sp fv l t 0x40fb7b#64)
        (Jit.jexec (Jit.deoptIf (some 3)) e.i
          { (Jit.jexec (Jit.emit 0 1 0x83 7 false 11 0) e.i s).2 with
            buf := (Jit.jexec (Jit.emit 0 1 0x83 7 false 11 0) e.i s).2.buf ++ [2#8] }).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW V1 V2 T1 T2 Sc K
  generalize hG : f .GPR = G0 at *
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
  have g3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have g5 : (f .GPR)[5]! = BitVec.ofNat 64 t := by xreg; exact h5
  have g12 : (f .GPR)[12]! = fv := by xreg; exact h12
  have g13 : (f .GPR)[13]! = BitVec.ofNat 64 l := by xreg; exact h13
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  -- mov $1,%edx; xor %esi,%esi; push $0; r9d; r8d; ecx; push $0xb; rdi; call emit
  xstep Hc
  xstep Hc
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 9 - 2 = n - 12 + 1 by omega]
  ihave ⟨⟨%w1, Q1⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%b1, U1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%b2, U2⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 72 - BitVec.ofNat 64 (8 * 2) = sp - 72 - 8 - 8 by bv_omega,
    show sp - 72 - 8 - 8 + 8 = sp - 72 - 8 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 72 - 8) b2]
  xstep Hc with U2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (first | rw [h44] | (xreg; rw [h44]))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 72 - 8 - 8) b1]
  xstep Hc with U1 writes (bytesOf 8 (11 : BitVec 64))
  all_goals try (first | rw [h44] | (xreg; rw [h44]))
  all_goals try mside
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 72 - 8 - 8 - 8) w1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40fc5f#64 := ⟨_, rfl⟩
  xstep Hc with Q1 writes (bytesOf 8 ra2)
  all_goals try (first | rw [h44] | (xreg; rw [h44]))
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f .GPR)[4]! = sp - 72 - 8 - 8 - 8 := by xreg; rw [h44]
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have q3 : (f .GPR)[3]! = e.j := by xreg; exact g3
  have q5 : (f .GPR)[5]! = BitVec.ofNat 64 t := by xreg; exact g5
  have q12 : (f .GPR)[12]! = fv := by xreg; exact g12
  have q13 : (f .GPR)[13]! = BitVec.ofNat 64 l := by xreg; exact g13
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 12) (s := s) (va := 11#64)
    (vd := 0#64) (pfx := 0) (w := 1) (opc := 0x83) (reg := 7) (rm := 11) (mem := false) (disp := 0) hce
    (by omega) (by xreg <;> rfl) (by xreg <;> rfl) (by xreg <;> rfl)
    (by xreg <;> rfl) (by xreg <;> rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega))
  ihave HM := M
  iapply (xgspecR_call (ra := ra2) h4d (by bv_omega)) $$ HM HP HW [U1 U2] Q1
  · unfold emitArgs
    try rw [h4d]
    rw [show sp - 72 - 8 - 8 - 8 + 8#64 = sp - 72 - 8 - 8 by bv_omega,
      show sp - 72 - 8 - 8 - 8 + 16#64 = sp - 72 - 8 by bv_omega]
    ihave U1 := ptsN_of_bytes $$ U1
    ihave U2 := ptsN_of_bytes $$ U2
    iframe U1 U2
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨U1, U2⟩ HW
  try rw [h4d]
  rw [show sp - 72 - 8 - 8 - 8 + 8#64 = sp - 88 by bv_omega,
    show sp - 72 - 8 - 8 - 8 + 16#64 = sp - 80 by bv_omega, show sp - 72 - 8 - 8 = sp - 88 by bv_omega,
    show n - 12 + 1 = n - 11 by omega]
  subst hra2
  have hl2 := xg_emit_len 0 1 0x83 7 false 11 0 e.i s
  iapply (xcf_b3 (s := (Jit.jexec (Jit.emit 0 1 0x83 7 false 11 0) e.i s).2) hn hcfg2 hrip2
    (by rw [h42]; (try rw [h4d]); bv_omega) hal hs8
    (by rw [hk2 3 (by decide)]; exact q3) (by rw [hk2 12 (by decide)]; exact q12)
    (by rw [hk2 13 (by decide)]; exact q13) (by rw [hk2 5 (by decide)]; exact q5)
    (by omega)) $$ Hc HP HW U1 U2 Sc K

set_option maxHeartbeats 64000000 in
/-- The boolean check from `0x40fbf8`, to the join `0x40fb7b`. -/
theorem xcf_bool {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {sp : Addr} {fv : BitVec 64} {l t : Nat}
    (hn : 46 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40fbf8#64) (h4 : (f .GPR)[4]! = sp - 72)
    (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h12 : (f .GPR)[12]! = fv) (h13 : (f .GPR)[13]! = BitVec.ofNat 64 l) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 t)
    (hl : s.buf.length + 500 < 2 ^ 29) :
    ⊢ codeAt 0x40fa70#64 xcfCode -∗ gP e Φ -∗ xgW e (n - 9) (sp - 72) s -∗ slots (sp - 72) 3 -∗
      xcfK e Φ E n sp (xcfP e sp fv l t 0x40fb7b#64) (xcfB e.i s) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Sc K
  generalize hG : f .GPR = G0 at *
  -- push $0; r9d; r8d; ecx; push $0xb; edx; esi; rdi; call emit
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
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 72 - 8 - 8) b1]
  xstep Hc with T1 writes (bytesOf 8 (11 : BitVec 64))
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 72 - 8 - 8 - 8) w1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40fc19#64 := ⟨_, rfl⟩
  xstep Hc with Q1 writes (bytesOf 8 ra2)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f .GPR)[4]! = sp - 72 - 8 - 8 - 8 := by xreg; rw [h4]
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3⟩
  have q3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have q5 : (f .GPR)[5]! = BitVec.ofNat 64 t := by xreg; exact h5
  have q12 : (f .GPR)[12]! = fv := by xreg; exact h12
  have q13 : (f .GPR)[13]! = BitVec.ofNat 64 l := by xreg; exact h13
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 12) (s := s) (va := 11#64)
    (vd := 0#64) (pfx := 0) (w := 1) (opc := 0x89) (reg := 10) (rm := 11) (mem := false) (disp := 0) hce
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
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨T1, T2⟩ HW
  try rw [h4d]
  rw [show sp - 72 - 8 - 8 - 8 + 8#64 = sp - 88 by bv_omega,
    show sp - 72 - 8 - 8 - 8 + 16#64 = sp - 80 by bv_omega, show sp - 72 - 8 - 8 = sp - 88 by bv_omega,
    show n - 12 + 1 = n - 11 by omega]
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; exact q3
  have g5 : (f2 .GPR)[5]! = BitVec.ofNat 64 t := by rw [hk2 5 (by decide)]; exact q5
  have g12 : (f2 .GPR)[12]! = fv := by rw [hk2 12 (by decide)]; exact q12
  have g13 : (f2 .GPR)[13]! = BitVec.ofNat 64 l := by rw [hk2 13 (by decide)]; exact q13
  replace h42 : (f2 .GPR)[4]! = sp - 88 := by rw [h42]; (try rw [h4d]); bv_omega
  clear hgpr hk2 hcfg hrip hce h4d M q3 q5 q12 q13
  subst hra2
  have hl1 : (Jit.jexec (Jit.emit 0 1 0x89 10 false 11 0) e.i s).2.buf.length + 480 < 2 ^ 29 := by
    have := xg_emit_len 0 1 0x89 10 false 11 0 e.i s; omega
  generalize hs1 : (Jit.jexec (Jit.emit 0 1 0x89 10 false 11 0) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  -- push $0; r9d; r8d; push $0xb; ecx; edx; esi; rdi; call emit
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
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40fc3a#64 := ⟨_, rfl⟩
  xstep Hc with Q2 writes (bytesOf 8 ra3)
  all_goals try (first | rw [h42] | (xreg; rw [h42]))
  all_goals try (subst hra3; mside)
  rw [bytesOf_qword ra3]
  have h4d : (f2 .GPR)[4]! = sp - 88 - 8 - 8 - 8 := by xreg; rw [h42]
  have hce : XGC e f2 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have q3 : (f2 .GPR)[3]! = e.j := by xreg; exact g3
  have q5 : (f2 .GPR)[5]! = BitVec.ofNat 64 t := by xreg; exact g5
  have q12 : (f2 .GPR)[12]! = fv := by xreg; exact g12
  have q13 : (f2 .GPR)[13]! = BitVec.ofNat 64 l := by xreg; exact g13
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 14) (s := s1) (va := 11#64) (vd := 0#64)
    (pfx := 0) (w := 1) (opc := 0x31) (reg := 15) (rm := 11) (mem := false) (disp := 0) hce (by omega)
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
  have hl2 := xg_emit_len 0 1 0x31 15 false 11 0 e.i s1
  have hB : xcfB e.i s = (Jit.jexec (Jit.deoptIf (some 3)) e.i
      { (Jit.jexec (Jit.emit 0 1 0x83 7 false 11 0) e.i (Jit.jexec (Jit.emit 0 1 0x31 15 false 11 0) e.i s1).2).2 with
        buf := (Jit.jexec (Jit.emit 0 1 0x83 7 false 11 0) e.i
          (Jit.jexec (Jit.emit 0 1 0x31 15 false 11 0) e.i s1).2).2.buf ++ [2#8] }).2 := by
    rw [← hs1]
  rw [hB]
  iapply (xcf_b2 (s := (Jit.jexec (Jit.emit 0 1 0x31 15 false 11 0) e.i s1).2) hn hcfg3 hrip3
    (by rw [h43]; (try rw [h4d]); bv_omega) hal hs8
    (by rw [hk3 3 (by decide)]; exact q3) (by rw [hk3 12 (by decide)]; exact q12)
    (by rw [hk3 13 (by decide)]; exact q13) (by rw [hk3 5 (by decide)]; exact q5)
    (by omega)) $$ Hc HP HW V1 V2 T1 T2 Sc K

end SafeJIT.X86.Sep
