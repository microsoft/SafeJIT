import SafeJIT.X86.Jit.XG.CheckFactsSite

/-! `check_facts` (`src/x86_64/jit.c`): the array check (`0x40fca8`), as `guard_array`'s, with the
register `R10` and the join `0x40fb7b` after its `deopt_if`. -/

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
/-- From `0x40fd1a` (`rax` the buffer, `rdx` its length): the second shift's `put8`, the two
`emit`s of the type check, the `put8` site, `xcf_dt`. -/
theorem xcf_a3 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {sp b : Addr} {cap : Nat} {fv : BitVec 64} {l t : Nat}
    (hn : 46 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40e91a#64) (h4 : (f .GPR)[4]! = sp - 72)
    (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h12 : (f .GPR)[12]! = fv) (h13 : (f .GPR)[14]! = BitVec.ofNat 64 l) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 t)
    (h0 : (f .GPR)[0]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length) (hlt : s.buf.length < cap)
    (hcap : cap ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 1000 < 2 ^ 29) :
    ⊢ codeAt 0x40e690#64 xcfCode -∗ gP e Φ -∗ slots (sp - 224) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      vsb_xgaCl e n sp s -∗ slots (sp - 72) 3 -∗
      xcfK e Φ E n sp (xcfP e sp fv l t 0x40e786#64)
        (Jit.jexec (Jit.deoptIf (some 5)) e.i (vsb_xgaS1 (vsb_xgaC e.i 10 (vsb_xga16 s)))).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl Sc K
  have hms := e.hms
  generalize hG : f .GPR = G0 at *
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  -- lea 0x1(%rdx),%ecx; mov $1,%r9d; xor %esi,%esi; mov %rbx,%rdi
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (s.buf.length + 1) := ⟨_, rfl⟩
  have hl' : gpr32 f 1 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  -- mov %ecx,0x10(%rbx)
  rw [ptsN_eq_bytes 4 (e.j + 16#64) _]
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try (rw [hl'])
  all_goals try pside
  -- mov $0xb,%r8d; mov $0x8b,%ecx
  xstep Hc
  xstep Hc
  -- movb $0x10,(%rax,%rdx)
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 s.buf.length) vc]
  xstep Hc with Hb writes (bytesOf 1 (16#8 : BitVec 8))
  all_goals try (first | rw [h0, h2] | (xreg; rw [h0, h2]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ Hb
  rw [← xg8_byte]
  subst hl1
  ihave Hbuf := xg8_close_buf (j := e.j) (b := b) (bs := s.buf ++ [16#8]) (cap := cap)
    (by simp; omega) (by simp; omega) $$ Hpb [Hlen] Hcap Bc
  · rw [show (s.buf ++ [16#8]).length = s.buf.length + 1 by simp]; iexact Hlen
  ihave HW := Cl $$ %(s.buf ++ [16#8]) %(by simp) Hs Hos Hbuf
  -- xor %edx,%edx; push $0; push $0xa; call emit
  xstep Hc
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
  rw [ptsN_eq_bytes 8 (sp - 72 - 8 - 8) b1]
  xstep Hc with T1 writes (bytesOf 8 (10 : BitVec 64))
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 72 - 8 - 8 - 8) w1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40e945#64 := ⟨_, rfl⟩
  xstep Hc with Q1 writes (bytesOf 8 ra2)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f .GPR)[4]! = sp - 72 - 8 - 8 - 8 := by xreg; rw [h4]
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3⟩
  have q3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have q5 : (f .GPR)[5]! = BitVec.ofNat 64 t := by xreg; exact h5
  have q12 : (f .GPR)[12]! = fv := by xreg; exact h12
  have q13 : (f .GPR)[14]! = BitVec.ofNat 64 l := by xreg; exact h13
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 12) (s := vsb_xga16 s) (va := 10#64) (vd := 0#64)
    (pfx := 0) (w := 0) (opc := 0x8b) (reg := 11) (rm := 10) (mem := true) (disp := 0) hce (by omega)
    (by xreg <;> rfl) (by xreg <;> rfl) (by xreg <;> rfl)
    (by xreg <;> rfl) (by xreg <;> rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by simp; omega))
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
  have g13 : (f2 .GPR)[14]! = BitVec.ofNat 64 l := by rw [hk2 14 (by decide)]; exact q13
  replace h42 : (f2 .GPR)[4]! = sp - 88 := by rw [h42]; (try rw [h4d]); bv_omega
  clear hgpr hk2 hcfg hrip hce h4d M q3 q5 q12 q13
  subst hra2
  have hl1 : (Jit.jexec (Jit.emit 0 0 0x8b 11 true 10 0) e.i (vsb_xga16 s)).2.buf.length + 950 < 2 ^ 29 := by
    have := xg_emit_len 0 0 0x8b 11 true 10 0 e.i (vsb_xga16 s); simp at this; omega
  generalize hs1 : (Jit.jexec (Jit.emit 0 0 0x8b 11 true 10 0) e.i (vsb_xga16 s)).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  -- second emit: push $0; edx; r9d; push $0xb; r8d; ecx; esi; rdi; call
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
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40e963#64 := ⟨_, rfl⟩
  xstep Hc with Q2 writes (bytesOf 8 ra3)
  all_goals try (first | rw [h42] | (xreg; rw [h42]))
  all_goals try (subst hra3; mside)
  rw [bytesOf_qword ra3]
  have h4d : (f2 .GPR)[4]! = sp - 88 - 8 - 8 - 8 := by xreg; rw [h42]
  have hce : XGC e f2 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have q3 : (f2 .GPR)[3]! = e.j := by xreg; exact g3
  have q5 : (f2 .GPR)[5]! = BitVec.ofNat 64 t := by xreg; exact g5
  have q12 : (f2 .GPR)[12]! = fv := by xreg; exact g12
  have q13 : (f2 .GPR)[14]! = BitVec.ofNat 64 l := by xreg; exact g13
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 14) (s := s1) (va := 11#64) (vd := 0#64)
    (pfx := 0) (w := 0) (opc := 0x83) (reg := 7) (rm := 11) (mem := false) (disp := 0) hce (by omega)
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
  have u3 : (f3 .GPR)[3]! = e.j := by rw [hk3 3 (by decide)]; exact q3
  have u5 : (f3 .GPR)[5]! = BitVec.ofNat 64 t := by rw [hk3 5 (by decide)]; exact q5
  have u12 : (f3 .GPR)[12]! = fv := by rw [hk3 12 (by decide)]; exact q12
  have u13 : (f3 .GPR)[14]! = BitVec.ofNat 64 l := by rw [hk3 14 (by decide)]; exact q13
  replace h43 : (f3 .GPR)[4]! = sp - 104 := by rw [h43]; (try rw [h4d]); bv_omega
  clear hgpr hk3 hcfg hrip hce h4d M q3 q5 q12 q13 g3 g5 g12 g13 h42
  subst hra3
  have hl2 : (Jit.jexec (Jit.emit 0 0 0x83 7 false 11 0) e.i s1).2.buf.length + 900 < 2 ^ 29 := by
    have := xg_emit_len 0 0 0x83 7 false 11 0 e.i s1; omega
  have hC : vsb_xgaC e.i 10 (vsb_xga16 s) = (Jit.jexec (Jit.emit 0 0 0x83 7 false 11 0) e.i s1).2 := by
    unfold vsb_xgaC; rw [hs1]
  rw [hC]
  generalize hs2 : (Jit.jexec (Jit.emit 0 0 0x83 7 false 11 0) e.i s1).2 = s2 at *
  generalize hG3 : f3 .GPR = G3 at *
  -- movslq 0x10(%rbx),%rdx
  ihave ⟨Hs', Hos', HB, Cl'⟩ := xg8_open (n := n - 13) (by omega) $$ HW
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xg8_open_buf $$ HB
  ihave ⟨%hle, Bc⟩ := xg8_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s2.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s2.buf.length)
  all_goals try (first | rw [u3] | (xreg; rw [u3]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave HB := xg8_close_buf hc1 hc2 $$ Hpb Hlen Hcap Bc
  ihave HW := Cl' $$ %s2.buf %(le_refl _) Hs' Hos' HB
  -- add $0x20,%rsp
  xstep Hc
  have h44 : (f3 .GPR)[4]! = sp - 72 := by xreg; rw [h43]; bv_omega
  ihave HW := xgW_pop (e := e) (sp := sp - 72) (n := n - 9) (s := s2) 4 (by omega) (by bv_omega)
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
  have w3 : (f3 .GPR)[3]! = e.j := by xreg; exact u3
  have w5 : (f3 .GPR)[5]! = BitVec.ofNat 64 t := by xreg; exact u5
  have w12 : (f3 .GPR)[12]! = fv := by xreg; exact u12
  have w13 : (f3 .GPR)[14]! = BitVec.ofNat 64 l := by xreg; exact u13
  have w2 : (f3 .GPR)[2]! = BitVec.ofNat 64 s2.buf.length := by xreg; exact cs_sext_ofNat (by omega)
  clear hgpr
  iapply xcf_site (G0 := f3 .GPR) (sp := sp) (s := s2) (C := 0x40e96b#64) (M := 0x40ea01#64)
    (R := 0x40ea0d#64) (T := 0x40e978#64) (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩))) hn hcfg hrip h44 w3
    (fun _ _ => rfl) w2 (by omega) $$ Hc HP HW
  iintro Cl %f4 %b4 %cap4 %⟨hcfg4, hrip4, h44', hcs4, h04, h24, hlt4, hcap4⟩ Hs Hos Hpb Hlen Hcap Bc
  iapply xcf_dt (A := 0x40e978#64) (R := 0x40e98f#64) (c := 1#8) (cc := 5) (s := s2)
    (.inl ⟨rfl, rfl, rfl, rfl⟩) hn hcfg4 hrip4 h44' hal hs8 (by rw [hcs4 3 (by decide)]; exact w3)
    (by rw [hcs4 12 (by decide)]; exact w12) (by rw [hcs4 14 (by decide)]; exact w13)
    (by rw [hcs4 5 (by decide)]; exact w5) h04 h24 hlt4 hcap4 (by omega)
    $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl Sc K

set_option maxHeartbeats 64000000 in
/-- After the second shift's `emit` (`0x40fd07`): pop its arguments, the `put8` site, `xcf_a3`. -/
theorem xcf_r2 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {sp : Addr} {fv : BitVec 64} {l t : Nat} {v1 v2 : BitVec 64}
    (hn : 46 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40e907#64) (h4 : (f .GPR)[4]! = sp - 88)
    (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h12 : (f .GPR)[12]! = fv) (h13 : (f .GPR)[14]! = BitVec.ofNat 64 l) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 t)
    (hl : s.buf.length + 1000 < 2 ^ 29) :
    ⊢ codeAt 0x40e690#64 xcfCode -∗ gP e Φ -∗ xgW e (n - 11) (sp - 88) s -∗
      ptsN (sp - 88) (.own 1) rwPerm 8 v1 -∗ ptsN (sp - 80) (.own 1) rwPerm 8 v2 -∗
      slots (sp - 72) 3 -∗
      xcfK e Φ E n sp (xcfP e sp fv l t 0x40e786#64)
        (Jit.jexec (Jit.deoptIf (some 5)) e.i (vsb_xgaS1 (vsb_xgaC e.i 10 (vsb_xga16 s)))).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW A1 A2 Sc K
  generalize hG : f .GPR = G0 at *

  -- pop; movslq 0x10(%rbx),%rdx; pop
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
  have w13 : (f .GPR)[14]! = BitVec.ofNat 64 l := by xreg; exact h13
  have w2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by xreg; exact cs_sext_ofNat (by omega)
  clear hgpr

  iapply xcf_site (G0 := f .GPR) (sp := sp) (s := s) (C := 0x40e90d#64) (M := 0x40ea29#64)
    (R := 0x40ea35#64) (T := 0x40e91a#64) (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩)) hn hcfg hrip w4 w3
    (fun _ _ => rfl) w2 (by omega) $$ Hc HP HW
  iintro Cl %f4 %b4 %cap4 %⟨hcfg4, hrip4, h44', hcs4, h04, h24, hlt4, hcap4⟩ Hs Hos Hpb Hlen Hcap Bc
  iapply xcf_a3 (s := s) hn hcfg4 hrip4 h44' hal hs8 (by rw [hcs4 3 (by decide)]; exact w3)
    (by rw [hcs4 12 (by decide)]; exact w12) (by rw [hcs4 14 (by decide)]; exact w13)
    (by rw [hcs4 5 (by decide)]; exact w5) h04 h24 hlt4 hcap4 (by omega)
    $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl Sc K

set_option maxHeartbeats 64000000 in
/-- From `0x40fcdc` (`rax` the buffer, `rdx` its length): the first shift's `put8`, the second
shift's `emit`, `xcf_r2`. -/
theorem xcf_a2 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {sp b : Addr} {cap : Nat} {fv : BitVec 64} {l t : Nat}
    (hn : 46 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40e8dc#64) (h4 : (f .GPR)[4]! = sp - 72)
    (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h12 : (f .GPR)[12]! = fv) (h13 : (f .GPR)[14]! = BitVec.ofNat 64 l) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 t)
    (h0 : (f .GPR)[0]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length) (hlt : s.buf.length < cap)
    (hcap : cap ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 1020 < 2 ^ 29) :
    ⊢ codeAt 0x40e690#64 xcfCode -∗ gP e Φ -∗ slots (sp - 224) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      vsb_xgaCl e n sp s -∗ slots (sp - 72) 3 -∗
      xcfK e Φ E n sp (xcfP e sp fv l t 0x40e786#64)
        (Jit.jexec (Jit.deoptIf (some 5)) e.i (vsb_xgaS1 (vsb_xgaC e.i 10 (vsb_xga16 (vsb_xgaR5 e.i 10 (vsb_xga16 s)))))).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl Sc K
  have hms := e.hms
  generalize hG : f .GPR = G0 at *
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  -- lea 0x1(%rdx),%ecx; xor %r9d,%r9d; mov $5,%r8d; xor %esi,%esi
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (s.buf.length + 1) := ⟨_, rfl⟩
  have hl' : gpr32 f 1 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  -- mov %ecx,0x10(%rbx)
  rw [ptsN_eq_bytes 4 (e.j + 16#64) _]
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try (rw [hl'])
  all_goals try pside
  -- mov %rbx,%rdi; mov $0xc1,%ecx
  xstep Hc
  xstep Hc
  -- movb $0x10,(%rax,%rdx)
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 s.buf.length) vc]
  xstep Hc with Hb writes (bytesOf 1 (16#8 : BitVec 8))
  all_goals try (first | rw [h0, h2] | (xreg; rw [h0, h2]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ Hb
  rw [← xg8_byte]
  subst hl1
  ihave Hbuf := xg8_close_buf (j := e.j) (b := b) (bs := s.buf ++ [16#8]) (cap := cap)
    (by simp; omega) (by simp; omega) $$ Hpb [Hlen] Hcap Bc
  · rw [show (s.buf ++ [16#8]).length = s.buf.length + 1 by simp]; iexact Hlen
  ihave HW := Cl $$ %(s.buf ++ [16#8]) %(by simp) Hs Hos Hbuf
  -- mov $1,%edx; push $0; push $0xa; call emit
  xstep Hc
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
  rw [ptsN_eq_bytes 8 (sp - 72 - 8 - 8) b1]
  xstep Hc with T1 writes (bytesOf 8 (10 : BitVec 64))
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 72 - 8 - 8 - 8) w1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40e907#64 := ⟨_, rfl⟩
  xstep Hc with Q1 writes (bytesOf 8 ra2)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f .GPR)[4]! = sp - 72 - 8 - 8 - 8 := by xreg; rw [h4]
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3⟩
  have q3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have q5 : (f .GPR)[5]! = BitVec.ofNat 64 t := by xreg; exact h5
  have q12 : (f .GPR)[12]! = fv := by xreg; exact h12
  have q13 : (f .GPR)[14]! = BitVec.ofNat 64 l := by xreg; exact h13
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 12) (s := vsb_xga16 s) (va := 10#64)
    (vd := 0#64) (pfx := 0) (w := 1) (opc := 0xc1) (reg := 5) (rm := 10) (mem := false) (disp := 0) hce
    (by omega) (by xreg <;> rfl) (by xreg <;> rfl) (by xreg <;> rfl)
    (by xreg <;> rfl) (by xreg <;> rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by simp; omega))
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
  subst hra2
  have hl2 : (vsb_xgaR5 e.i 10 (vsb_xga16 s)).buf.length ≤ (vsb_xga16 s).buf.length + 10 :=
    xg_emit_len 0 1 0xc1 5 false 10 0 e.i (vsb_xga16 s)
  have hl3 : (vsb_xga16 s).buf.length = s.buf.length + 1 := by simp
  iapply (xcf_r2 (s := vsb_xgaR5 e.i 10 (vsb_xga16 s)) hn hcfg2 hrip2
    (by rw [h42]; (try rw [h4d]); bv_omega) hal hs8
    (by rw [hk2 3 (by decide)]; exact q3) (by rw [hk2 12 (by decide)]; exact q12)
    (by rw [hk2 14 (by decide)]; exact q13) (by rw [hk2 5 (by decide)]; exact q5)
    (by omega)) $$ Hc HP HW T1 T2 Sc K

set_option maxHeartbeats 64000000 in
/-- After the first shift's `emit` (`0x40fcc9`): pop its arguments, the `put8` site, `xcf_a2`. -/
theorem xcf_r1 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {sp : Addr} {fv : BitVec 64} {l t : Nat} {v1 v2 : BitVec 64}
    (hn : 46 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40e8c9#64) (h4 : (f .GPR)[4]! = sp - 88)
    (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h12 : (f .GPR)[12]! = fv) (h13 : (f .GPR)[14]! = BitVec.ofNat 64 l) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 t)
    (hl : s.buf.length + 1030 < 2 ^ 29) :
    ⊢ codeAt 0x40e690#64 xcfCode -∗ gP e Φ -∗ xgW e (n - 11) (sp - 88) s -∗
      ptsN (sp - 88) (.own 1) rwPerm 8 v1 -∗ ptsN (sp - 80) (.own 1) rwPerm 8 v2 -∗
      slots (sp - 72) 3 -∗
      xcfK e Φ E n sp (xcfP e sp fv l t 0x40e786#64)
        (Jit.jexec (Jit.deoptIf (some 5)) e.i (vsb_xgaS1 (vsb_xgaC e.i 10 (vsb_xga16 (vsb_xgaR5 e.i 10 (vsb_xga16 s)))))).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW A1 A2 Sc K
  generalize hG : f .GPR = G0 at *

  -- pop; movslq 0x10(%rbx),%rdx; pop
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
  have w13 : (f .GPR)[14]! = BitVec.ofNat 64 l := by xreg; exact h13
  have w2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by xreg; exact cs_sext_ofNat (by omega)
  clear hgpr

  iapply xcf_site (G0 := f .GPR) (sp := sp) (s := s) (C := 0x40e8cf#64) (M := 0x40e9d9#64)
    (R := 0x40e9e5#64) (T := 0x40e8dc#64) (.inl ⟨rfl, rfl, rfl, rfl⟩) hn hcfg hrip w4 w3
    (fun _ _ => rfl) w2 (by omega) $$ Hc HP HW
  iintro Cl %f4 %b4 %cap4 %⟨hcfg4, hrip4, h44', hcs4, h04, h24, hlt4, hcap4⟩ Hs Hos Hpb Hlen Hcap Bc
  iapply xcf_a2 (s := s) hn hcfg4 hrip4 h44' hal hs8 (by rw [hcs4 3 (by decide)]; exact w3)
    (by rw [hcs4 12 (by decide)]; exact w12) (by rw [hcs4 14 (by decide)]; exact w13)
    (by rw [hcs4 5 (by decide)]; exact w5) h04 h24 hlt4 hcap4 (by omega)
    $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl Sc K

set_option maxHeartbeats 64000000 in
/-- The array check from `0x40fca8`: the first shift's `emit`, then `xcf_r1`. -/
theorem xcf_arr {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {sp : Addr} {fv : BitVec 64} {l t : Nat}
    (hn : 46 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40e8a8#64) (h4 : (f .GPR)[4]! = sp - 72)
    (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h12 : (f .GPR)[12]! = fv) (h13 : (f .GPR)[14]! = BitVec.ofNat 64 l) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 t)
    (hl : s.buf.length + 1100 < 2 ^ 29) :
    ⊢ codeAt 0x40e690#64 xcfCode -∗ gP e Φ -∗ xgW e (n - 9) (sp - 72) s -∗ slots (sp - 72) 3 -∗
      xcfK e Φ E n sp (xcfP e sp fv l t 0x40e786#64) (xcfA e.i s) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Sc K
  generalize hG : f .GPR = G0 at *
  -- push $0; mov $1,%edx; xor %esi,%esi; mov %rbx,%rdi; push $0xa; xor %r9d,%r9d; mov $4,%r8d;
  -- mov $0xc1,%ecx; call emit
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
  xstep Hc with T1 writes (bytesOf 8 (10 : BitVec 64))
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 72 - 8 - 8 - 8) w1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40e8c9#64 := ⟨_, rfl⟩
  xstep Hc with Q1 writes (bytesOf 8 ra2)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f .GPR)[4]! = sp - 72 - 8 - 8 - 8 := by xreg; rw [h4]
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3⟩
  have q3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have q5 : (f .GPR)[5]! = BitVec.ofNat 64 t := by xreg; exact h5
  have q12 : (f .GPR)[12]! = fv := by xreg; exact h12
  have q13 : (f .GPR)[14]! = BitVec.ofNat 64 l := by xreg; exact h13
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 12) (s := s) (va := 10#64)
    (vd := 0#64) (pfx := 0) (w := 1) (opc := 0xc1) (reg := 4) (rm := 10) (mem := false) (disp := 0) hce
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
  subst hra2
  have hl2 := xg_emit_len 0 1 0xc1 4 false 10 0 e.i s
  iapply (xcf_r1 (s := vsb_xgaR4 e.i 10 s) hn hcfg2 hrip2
    (by rw [h42]; (try rw [h4d]); bv_omega) hal hs8
    (by rw [hk2 3 (by decide)]; exact q3) (by rw [hk2 12 (by decide)]; exact q12)
    (by rw [hk2 14 (by decide)]; exact q13) (by rw [hk2 5 (by decide)]; exact q5)
    (by unfold vsb_xgaR4; omega)) $$ Hc HP HW T1 T2 Sc K

end SafeJIT.X86.Sep
