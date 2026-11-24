import SafeJIT.X86.Jit.XG.Q4CheckFactsBody

/-! `check_facts` (`src/x86_64/jit.c`): the latch `0x40e794` and the loop over the locals
(`xcf_iter`, by induction on the number of remaining locals), the epilogue (`xcf_fin`), the
prologue and `check_facts_spec`. -/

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
variable [SafeJIT.Holds tag_of_spec.Stmt]
variable [SafeJIT.Holds refine_spec.Stmt]
variable [SafeJIT.Holds li_spec.Stmt]
variable [SafeJIT.Holds load_local_spec.Stmt]

set_option maxHeartbeats 32000000 in
/-- From `0x40e7ae`: restore and return (as `xga_fin`). -/
theorem xcf_fin {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm}
    (hn : 46 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40e7ae#64) (h4 : (f .GPR)[4]! = sp - 72)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (hpm : pm.r = true) :
    ⊢ codeAt 0x40e690#64 xcfCode -∗ xgW e (n - 9) (sp - 72) s -∗ slots (sp - 72) 3 -∗ vsb_xgiFr Gr sp -∗
      bytesQ sp dq pm (qword ra) -∗ vsb_xgaRK e Φ E n sp ra dq pm Gr s -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HW Sc ⟨P3, P5, P12, P13, P14, P15⟩ Hr Hk
  -- add $0x18,%rsp
  xstep Hc
  have hq0 : (f .GPR)[4]! = sp - 48 := by xreg; rw [h4]; bv_omega
  generalize hG3 : f .GPR = G3 at *
  have a1 : sp - 48 + 8 = sp - 40 := by bv_omega
  have a2 : sp - 40 + 8 = sp - 32 := by bv_omega
  have a3 : sp - 32 + 8 = sp - 24 := by bv_omega
  have a4 : sp - 24 + 8 = sp - 16 := by bv_omega
  have a5 : sp - 16 + 8 = sp - 8 := by bv_omega
  have a6 : sp - 8 + 8 = sp := by bv_omega
  have a1' : sp - 48 + 8#64 = sp - 40 := a1
  have a2' : sp - 40 + 8#64 = sp - 32 := a2
  have a3' : sp - 32 + 8#64 = sp - 24 := a3
  have a4' : sp - 24 + 8#64 = sp - 16 := a4
  have a5' : sp - 16 + 8#64 = sp - 8 := a5
  have a6' : sp - 8 + 8#64 = sp := a6
  rw [ptsN_eq_bytes 8 (sp - 48) Gr[3]!]
  xstep Hc with P3 (v := Gr[3]!)
  all_goals try (rw [hq0])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 40) Gr[5]!]
  xstep Hc with P5 (v := Gr[5]!)
  all_goals try (first | simp only [hq0, a1, a1'] | (xreg; simp only [hq0, a1, a1']))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 32) Gr[12]!]
  xstep Hc with P12 (v := Gr[12]!)
  all_goals try (first | simp only [hq0, a1, a1', a2, a2'] | (xreg; simp only [hq0, a1, a1', a2, a2']))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 24) Gr[13]!]
  xstep Hc with P13 (v := Gr[13]!)
  all_goals try (first | simp only [hq0, a1, a1', a2, a2', a3, a3'] | (xreg; simp only [hq0, a1, a1', a2, a2', a3, a3']))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 16) Gr[14]!]
  xstep Hc with P14 (v := Gr[14]!)
  all_goals try (first | simp only [hq0, a1, a1', a2, a2', a3, a3', a4, a4'] | (xreg; simp only [hq0, a1, a1', a2, a2', a3, a3', a4, a4']))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 8) Gr[15]!]
  xstep Hc with P15 (v := Gr[15]!)
  all_goals try (first | simp only [hq0, a1, a1', a2, a2', a3, a3', a4, a4', a5, a5'] | (xreg; simp only [hq0, a1, a1', a2, a2', a3, a3', a4, a4', a5, a5']))
  all_goals try mside
  have h4e : (f .GPR)[4]! = sp := by xreg; simp only [hq0, a1, a1', a2, a2', a3, a3', a4, a4', a5, a5', a6, a6']
  have hke : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  generalize hG4 : f .GPR = G4 at *
  xstep Hc with Hr (v := ra)
  all_goals try (rw [h4e])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4e]
    · intro i hi
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), hke i hi]
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P12 := ptsN_of_bytes $$ P12
  ihave P13 := ptsN_of_bytes $$ P13
  ihave P14 := ptsN_of_bytes $$ P14
  ihave P15 := ptsN_of_bytes $$ P15
  iapply Hk $$ %f %hret [HW Sc P3 P5 P12 P13 P14 P15] Hr
  isplitr
  · ipureintro; trivial
  iapply (xgW_pop (e := e) 9 (by omega) (by omega))
  rw [show sp - BitVec.ofNat 64 (8 * 9) = sp - 72 from rfl]
  iframe HW
  iapply (vsb_xga_frame (by omega)) $$ Sc [P3 P5 P12 P13 P14 P15]
  isplitl [P3]
  · iexact P3
  isplitl [P5]
  · iexact P5
  isplitl [P12]
  · iexact P12
  isplitl [P13]
  · iexact P13
  isplitl [P14]
  · iexact P14
  iexact P15


theorem xcf_nfact (i : Jit.JIn) : Jit.nfact i ≤ 16 ∧ Jit.nfact i ≤ i.fc.nlocals := by
  unfold Jit.nfact Jit.NFACT; omega

theorem vsb_xcfN_len (i : Jit.JIn) (t : Nat) (s0 : Jit.JS) :
    (xcfN i t s0).buf.length ≤ s0.buf.length + 41 := by
  unfold xcfN xcfTe
  have h1 := vsb_xgi_tag_len 10 i s0
  generalize (Jit.jexec (Jit.tagOf 10) i s0).2 = s1 at h1 ⊢
  have h2 := xg_emit_len 0 0 0x81 7 false 11 0 i s1
  generalize (Jit.jexec (Jit.emit 0 0 0x81 7 false 11 0) i s1).2 = s2 at h2 ⊢
  dsimp only
  have h3 := vsb_deopt_len (if t = 2 then 3 else 5) i { s2 with buf := s2.buf ++ xcfBs (xcfV t) 0 }
  have h4 : (xcfBs (xcfV t) 0).length = 4 := by simp [xcfBs]
  simp only [List.length_append, h4] at h3
  omega

theorem vsb_xcfA_len (i : Jit.JIn) (s0 : Jit.JS) :
    (xcfA i s0).buf.length ≤ s0.buf.length + 49 := by
  unfold xcfA vsb_xgaS1 vsb_xgaC vsb_xgaH vsb_xga16 vsb_xgaR5 vsb_xgaR4
  have h1 := xg_emit_len 0 1 0xc1 4 false 10 0 i s0
  generalize (Jit.jexec (Jit.emit 0 1 0xc1 4 false 10 0) i s0).2 = s1 at h1 ⊢
  have h2 := xg_emit_len 0 1 0xc1 5 false 10 0 i { s1 with buf := s1.buf ++ [16#8] }
  generalize (Jit.jexec (Jit.emit 0 1 0xc1 5 false 10 0) i { s1 with buf := s1.buf ++ [16#8] }).2 = s2 at h2 ⊢
  have h3 := xg_emit_len 0 0 0x8b 11 true 10 0 i { s2 with buf := s2.buf ++ [16#8] }
  generalize (Jit.jexec (Jit.emit 0 0 0x8b 11 true 10 0) i { s2 with buf := s2.buf ++ [16#8] }).2 = s3 at h3 ⊢
  have h4 := xg_emit_len 0 0 0x83 7 false 11 0 i s3
  generalize (Jit.jexec (Jit.emit 0 0 0x83 7 false 11 0) i s3).2 = s4 at h4 ⊢
  have h5 := vsb_deopt_len 5 i { s4 with buf := s4.buf ++ [1#8] }
  simp only [List.length_append, List.length_cons, List.length_nil] at h2 h3 h5
  omega

theorem vsb_xcfB_len (i : Jit.JIn) (s0 : Jit.JS) :
    (xcfB i s0).buf.length ≤ s0.buf.length + 37 := by
  unfold xcfB xcfBe
  have h1 := vsb_li_len 11 Jit.V_FALSE.toInt i s0
  generalize (Jit.jexec (Jit.LI 11 Jit.V_FALSE.toInt) i s0).2 = s1 at h1 ⊢
  have h2 := xg_emit_len 0 1 0x31 10 false 11 0 i s1
  generalize (Jit.jexec (Jit.emit 0 1 0x31 10 false 11 0) i s1).2 = s2 at h2 ⊢
  have h3 := xg_emit_len 0 1 0x83 7 false 11 0 i s2
  generalize (Jit.jexec (Jit.emit 0 1 0x83 7 false 11 0) i s2).2 = s3 at h3 ⊢
  dsimp only
  have h4 := vsb_deopt_len 3 i { s3 with buf := s3.buf ++ [2#8] }
  simp only [List.length_append, List.length_cons, List.length_nil] at h4
  omega

theorem vsb_checkOne_len (l t : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.checkOne l t) i s).2.buf.length ≤ s.buf.length + 128 := by
  rw [xcf_checkOne]
  show (xcfC i t (xcfLd i l s)).buf.length ≤ _
  have h0 : (xcfLd i l s).buf.length ≤ s.buf.length + 10 := vsb_loadLocal_len 10 l i s
  generalize xcfLd i l s = s0 at h0 ⊢
  unfold xcfC
  split
  · have := vsb_xcfB_len i s0; omega
  split
  · have h1 := vsb_xcfN_len i 4 s0
    have h2 := vsb_xcfA_len i (xcfN i 4 s0)
    omega
  · have := vsb_xcfN_len i t s0; omega

theorem xcf_step_len (fv : BitVec 64) (l : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (if Jit.factOf fv l = Jit.AT_UNKNOWN ∨ Jit.AT_ARRAY < Jit.factOf fv l then pure ()
      else Jit.checkOne l (Jit.factOf fv l)) i s).2.buf.length ≤ s.buf.length + 128 := by
  split
  · exact Nat.le_add_right _ _
  · exact vsb_checkOne_len _ _ i s

theorem xcf_min_bv (x : BitVec 32) (h : x ≤ 65535#32) :
    (if BitVec.ofBool (x - 16#32 == 0) = 0#1 ∧ BitVec.ofBool (x - 16#32).msb =
        BitVec.ofBool (x.ssubOverflow 16#32) then 16#32 else x) = (if 16#32 < x then 16#32 else x) := by
  by_cases hx : 16#32 < x
  · rw [if_pos hx, if_pos]; revert h hx; bv_decide
  · rw [if_neg hx, if_neg]; revert h hx; bv_decide

theorem xcf_min (N : Nat) (h : N ≤ 65535) :
    (if BitVec.ofBool (BitVec.ofNat 32 N - 16#32 == 0) = 0#1 ∧ BitVec.ofBool (BitVec.ofNat 32 N - 16#32).msb =
        BitVec.ofBool ((BitVec.ofNat 32 N).ssubOverflow 16#32) then 16#32 else BitVec.ofNat 32 N) =
      BitVec.ofNat 32 (min N 16) := by
  rw [xcf_min_bv _ (by rw [BitVec.le_def]; simp; omega)]
  split <;> rename_i hc <;> rw [BitVec.lt_def] at hc <;> simp at hc
  · rw [Nat.min_eq_right (by omega)]
  · rw [Nat.min_eq_left (by omega)]

theorem xcf_jg_bv (x y : BitVec 32) (hx : x ≤ 17#32) (hy : y ≤ 17#32) :
    (BitVec.ofBool (x - y == 0) = 0#1 ∧ BitVec.ofBool (x - y).msb = BitVec.ofBool (x.ssubOverflow y)) ↔ y < x := by
  revert hx hy; bv_decide

theorem xcf_jg (a b : Nat) (ha : a ≤ 17) (hb : b ≤ 17) :
    (BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb =
        BitVec.ofBool ((BitVec.ofNat 32 a).ssubOverflow (BitVec.ofNat 32 b))) ↔ b < a := by
  rw [xcf_jg_bv _ _ (by rw [BitVec.le_def]; simp; omega) (by rw [BitVec.le_def]; simp; omega), BitVec.lt_def]
  simp; omega

set_option maxHeartbeats 64000000 in
/-- The loop from the head `0x40e6c0` with `m` locals left, to the exit `0x40e7ae`. -/
theorem xcf_iter {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {sp : Addr} {fv : BitVec 64}
    (hn : 48 ≤ n) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) :
    ∀ (m l : Nat) (s : Jit.JS) (f : Regs), l + m = Jit.nfact e.i → 0 < m →
      xcfH e sp fv l 0x40e6c0#64 f → s.buf.length + 128 * m + 1400 < 2 ^ 29 →
      ⊢ codeAt 0x40e690#64 xcfCode -∗ gP e Φ -∗ xgW e (n - 9) (sp - 72) s -∗ slots (sp - 72) 3 -∗
        (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40e7ae#64 ∧ (f' .GPR)[4]! = sp - 72⌝ -∗
          xgW e (n - 9) (sp - 72) (Jit.jexec (Jit.checkN fv l m) e.i s).2 -∗ slots (sp - 72) 3 -∗
          WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro m
  induction m with
  | zero => intro l s f _ h; omega
  | succ k ih =>
  intro l s f hlm _ hH hl
  iintro #Hc #HP HW Sc K
  have hnf := xcf_nfact e.i
  have hfc := e.hfc
  have hnl := e.hnl
  rw [hfc] at hnf
  have hjb : (Jit.jexec (Jit.checkN fv l (k + 1)) e.i s).2 = (Jit.jexec (Jit.checkN fv (l + 1) k) e.i
      (Jit.jexec (if Jit.factOf fv l = Jit.AT_UNKNOWN ∨ Jit.AT_ARRAY < Jit.factOf fv l then pure ()
        else Jit.checkOne l (Jit.factOf fv l)) e.i s).2).2 := by
    rw [Jit.checkN]; split
    · rfl
    · rw [Jit.jexec_bind]
  rw [hjb]
  have hgr := xcf_step_len fv l e.i s
  iapply (xcf_body hn hH (by omega) (by omega) hal hs8 (by omega)) $$ Hc HP HW Sc
  iintro %f %⟨hcfg, hrip, h4, h3, h12, h13, h6⟩ HW Sc
  generalize hs' : (Jit.jexec (if Jit.factOf fv l = Jit.AT_UNKNOWN ∨ Jit.AT_ARRAY < Jit.factOf fv l then pure ()
        else Jit.checkOne l (Jit.factOf fv l)) e.i s).2 = s' at *
  ihave #Hnl := gP_nl $$ HP
  ihave #Hnb := (show ptsN (e.fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 e.fi.fc.nlocals) ⊢
      bytesQ (e.fp + 20#64) .discard rwPerm (bytesOf 4 (BitVec.ofNat 32 e.fi.fc.nlocals)) by
    rw [ptsN_eq_bytes]) $$ Hnl
  generalize hG : f .GPR = G0 at *
  -- mov 0x14(%rsi),%eax
  xstep Hc with Hnb (v := BitVec.ofNat 32 e.fi.fc.nlocals)
  all_goals try (rw [h6])
  all_goals try pside
  -- mov $0x10,%edx; add $1,%r14; cmp %edx,%eax; cmovg %edx,%eax; cmp %r14d,%eax; jg
  xstep Hc
  xstep Hc
  have e13 : (f .GPR)[14]! = BitVec.ofNat 64 (l + 1) := by
    xreg; rw [h13]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add] <;> omega
  have k0 : gpr32 f 0 = BitVec.ofNat 32 e.fi.fc.nlocals := by unfold gpr32; xreg; simp
  have k2 : gpr32 f 2 = 16#32 := by unfold gpr32; xreg; rfl
  xstep Hc
  rw [k0, k2] at hzf hsf hof
  have k0' : gpr32 f 0 = BitVec.ofNat 32 e.fi.fc.nlocals := by unfold gpr32; xreg; simp
  have k2' : gpr32 f 2 = 16#32 := by unfold gpr32; xreg; rfl
  have e13' : (f .GPR)[14]! = BitVec.ofNat 64 (l + 1) := by
    xreg; rw [h13]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add] <;> omega
  clear k0 k2 e13
  xstep Hc
  rw [k0', k2'] at hgpr
  have m0 : gpr32 f 0 = BitVec.ofNat 32 (min e.fi.fc.nlocals 16) := by
    unfold gpr32; xreg; rw [xcf_min _ hnl]; simp
  have m13 : gpr32 f 14 = BitVec.ofNat 32 (l + 1) := by
    unfold gpr32; xreg; rw [h13]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add] <;> omega
  have f4 : (f .GPR)[4]! = sp - 72 := by xreg; exact h4
  have f3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have f12 : (f .GPR)[12]! = fv := by xreg; exact h12
  have f13 : (f .GPR)[14]! = BitVec.ofNat 64 (l + 1) := by
    xreg; rw [h13]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add] <;> omega
  have f6 : (f .GPR)[6]! = e.fp := by xreg; exact h6
  clear k0' k2' e13'
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  rw [m0, m13] at hzf hsf hof
  xstep Hc
  have hnfd : Jit.nfact e.i = min e.fi.fc.nlocals 16 := by unfold Jit.nfact Jit.NFACT; rw [hfc]
  have g4 : (f .GPR)[4]! = sp - 72 := by first | (rw [hgpr]; exact f4) | (xreg; exact f4)
  have g3 : (f .GPR)[3]! = e.j := by first | (rw [hgpr]; exact f3) | (xreg; exact f3)
  have g12 : (f .GPR)[12]! = fv := by first | (rw [hgpr]; exact f12) | (xreg; exact f12)
  have g13 : (f .GPR)[14]! = BitVec.ofNat 64 (l + 1) := by first | (rw [hgpr]; exact f13) | (xreg; exact f13)
  have g6 : (f .GPR)[6]! = e.fp := by first | (rw [hgpr]; exact f6) | (xreg; exact f6)
  split at hrip <;> rename_i hc
  · rw [xcf_jg _ _ (by omega) (by omega)] at hc
    have hH' : xcfH e sp fv (l + 1) 0x40e6c0#64 f := ⟨hcfg, hrip, g4, g3, g12, g13, g6⟩
    iapply (ih (l + 1) s' f (by omega) (by omega) hH' (by omega)) $$ Hc HP HW Sc K
  · rw [xcf_jg _ _ (by omega) (by omega)] at hc
    obtain rfl : k = 0 := by omega
    rw [show (Jit.jexec (Jit.checkN fv (l + 1) 0) e.i s').snd = s' from rfl]
    iapply K $$ %f %⟨hcfg, hrip, g4⟩ HW Sc

theorem xcf_jle (N : Nat) (h : N ≤ 65535) :
    (BitVec.ofBool (BitVec.ofNat 32 N == 0) = 1#1 ∨ BitVec.ofBool (BitVec.ofNat 32 N).msb ≠ 0) ↔ N = 0 := by
  have hx : BitVec.ofNat 32 N ≤ 65535#32 := by rw [BitVec.le_def]; simp; omega
  have : (BitVec.ofBool (BitVec.ofNat 32 N == 0) = 1#1 ∨ BitVec.ofBool (BitVec.ofNat 32 N).msb ≠ 0) ↔
      BitVec.ofNat 32 N = 0#32 := by
    revert hx; generalize BitVec.ofNat 32 N = x; bv_decide
  rw [this]
  constructor
  · intro h0; have := congrArg BitVec.toNat h0; simp at this; omega
  · rintro rfl; rfl

set_option maxHeartbeats 32000000 in
spec_holds check_facts_spec := by
  have hjx : Jit.jexec (Jit.checkFacts fv) e.i s = Jit.jexec (Jit.checkN fv 0 (Jit.nfact e.i)) e.i s := rfl
  unfold XGSpec XGSpecR
  rw [hjx]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40e690#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hnl := e.hnl
  have hfc := e.hfc
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xcfCode_code) $$ HP
  ihave #Hnl := gP_nl $$ HP
  ihave #Hnb := (show ptsN (e.fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 e.fi.fc.nlocals) ⊢
      bytesQ (e.fp + 20#64) .discard rwPerm (bytesOf 4 (BitVec.ofNat 32 e.fi.fc.nlocals)) by
    rw [ptsN_eq_bytes]) $$ Hnl
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  rw [hsp]
  rw [hsp] at hn8
  ihave ⟨Hf, HW⟩ := xgW_push 9 (by omega) $$ HW
  rw [show sp - BitVec.ofNat 64 (8 * 9) = sp - 72 from rfl]
  ihave ⟨Sc, Hf⟩ := (slots_split (b := sp - 8 - 8 - 8 - 8 - 8 - 8) 3 6 (by bv_omega)).1 $$ Hf
  ihave ⟨⟨%a2, S2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a3, S3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a4, S4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a5, S5⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a6, S6⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a7, S7⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 8 - 8 - 8 - 8 - 8 - 8 + 8 = sp - 8 - 8 - 8 - 8 - 8 by bv_omega,
    show sp - 8 - 8 - 8 - 8 - 8 + 8 = sp - 8 - 8 - 8 - 8 by bv_omega,
    show sp - 8 - 8 - 8 - 8 + 8 = sp - 8 - 8 - 8 by bv_omega,
    show sp - 8 - 8 - 8 + 8 = sp - 8 - 8 by bv_omega,
    show sp - 8 - 8 + 8 = sp - 8 by bv_omega]
  -- push %r15; push %r14; push %r13; push %r12
  rw [ptsN_eq_bytes 8 (sp - 8) a7]
  xstep Hc with S7 writes (bytesOf 8 Gr[15]!)
  all_goals try (simp only [hsp])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 8 - 8) a6]
  xstep Hc with S6 writes (bytesOf 8 Gr[14]!)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8) a5]
  xstep Hc with S5 writes (bytesOf 8 Gr[13]!)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8 - 8) a4]
  xstep Hc with S4 writes (bytesOf 8 Gr[12]!)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try mside
  -- mov %rsi,%r12; push %rbp; push %rbx; sub $0x18,%rsp
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8 - 8 - 8) a3]
  xstep Hc with S3 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8 - 8 - 8 - 8) a2]
  xstep Hc with S2 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try mside
  xstep Hc
  have c4 : (f .GPR)[4]! = sp - 72 := by xreg; rw [hsp]; bv_omega
  have c7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  have c12 : (f .GPR)[12]! = fv := by xreg; exact h6
  clear h6
  generalize hG1 : f .GPR = G1 at *
  -- mov (%rdi),%rsi
  ihave ⟨Hfn, HWc⟩ := xgW_fn $$ HW
  rw [ptsN_eq_bytes 8 e.j e.fp]
  xstep Hc with Hfn (v := e.fp)
  all_goals try (rw [c7])
  all_goals try pside
  -- mov 0x14(%rsi),%r10d; test %r10d,%r10d; jle
  xstep Hc with Hnb (v := BitVec.ofNat 32 e.fi.fc.nlocals)
  all_goals try (xreg; done)
  all_goals try pside
  have k0 : gpr32 f 10 = BitVec.ofNat 32 e.fi.fc.nlocals := by unfold gpr32; xreg; simp
  xstep Hc
  rw [k0] at hzf hsf
  xstep Hc
  have d4 : (f .GPR)[4]! = sp - 72 := by xreg; exact c4
  have d7 : (f .GPR)[7]! = e.j := by xreg; exact c7
  have d12 : (f .GPR)[12]! = fv := by xreg; exact c12
  have d6 : (f .GPR)[6]! = e.fp := by xreg
  clear c4 c7 c12 k0
  ihave HW := HWc $$ Hfn
  ihave P2 := ptsN_of_bytes $$ S2
  ihave P3 := ptsN_of_bytes $$ S3
  ihave P4 := ptsN_of_bytes $$ S4
  ihave P5 := ptsN_of_bytes $$ S5
  ihave P6 := ptsN_of_bytes $$ S6
  ihave P7 := ptsN_of_bytes $$ S7
  rw [show sp - 8 - 8 - 8 - 8 - 8 - 8 = sp - 48 by bv_omega, show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega,
    show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega, show sp - 8 - 8 - 8 = sp - 24 by bv_omega,
    show sp - 8 - 8 = sp - 16 by bv_omega]
  have hs8 : 8 * n ≤ sp.toNat := hn8
  have hnfd : Jit.nfact e.i = min e.fi.fc.nlocals 16 := by unfold Jit.nfact Jit.NFACT; rw [hfc]
  split at hrip <;> rename_i hz <;> rw [xcf_jle _ hnl] at hz
  · rw [show Jit.nfact e.i = 0 by omega,
      show (Jit.jexec (Jit.checkN fv 0 0) e.i s).snd = s from rfl]
    iapply (xcf_fin (s := s) (by omega) hcfg hrip d4 hsp hs8 hpm) $$ Hc HW Sc
      [P2 P3 P4 P5 P6 P7] Hr Hk
    isplitl [P2]
    · iexact P2
    isplitl [P3]
    · iexact P3
    isplitl [P4]
    · iexact P4
    isplitl [P5]
    · iexact P5
    isplitl [P6]
    · iexact P6
    iexact P7
  · -- mov %rdi,%rbx; xor %r14d,%r14d; nopw
    have g4 := d4
    have g7 := d7
    have g12 := d12
    have g6 := d6
    clear d4 d7 d12 d6
    generalize hG3 : f .GPR = G3 at *
    xstep Hc
    xstep Hc
    xstep Hc
    have hH : xcfH e sp fv 0 0x40e6c0#64 f := by
      refine ⟨hcfg, hrip, ?_, ?_, ?_, ?_, ?_⟩
      · xreg; exact g4
      · xreg; exact g7
      · xreg; exact g12
      · xreg
      · xreg; exact g6
    iapply (xcf_iter (by omega) hal hs8 (Jit.nfact e.i) 0 s f (by omega) (by omega) hH (by omega)) $$ Hc HP HW Sc
    iintro %f' %⟨hcfg', hrip', h4'⟩ HW Sc
    iapply (xcf_fin (by omega) hcfg' hrip' h4' hsp hs8 hpm) $$ Hc HW Sc [P2 P3 P4 P5 P6 P7] Hr Hk
    isplitl [P2]
    · iexact P2
    isplitl [P3]
    · iexact P3
    isplitl [P4]
    · iexact P4
    isplitl [P5]
    · iexact P5
    isplitl [P6]
    · iexact P6
    iexact P7

end SafeJIT.X86.Sep
