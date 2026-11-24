import SafeJIT.X86.SpecParam
import SafeJIT.X86.Jit.XFinal
import SafeJIT.X86.Jit.XBinSeq
import SafeJIT.X86.Jit.XCall

/-! # Leaving x86 JIT code: the deopt exit and the epilogue

The prologue, deopt exit and epilogue are emitted first and contain no patched fields, so the
final code holds them as emitted (`xj_seg_deopt`, `xj_seg_epi`). The deopt exit stores `eax`/`ecx`
(pc and stack depth) into the frame, sets `eax = 1` and falls into the epilogue, which pops the
saved registers and returns to `jit_enter`'s caller. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86

/-- The epilogue's bytes. -/
def xjEpiL : List Byte :=
  [0x48, 0x83, 0xc4, 0x08, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3]
/-- The deopt exit's bytes after the spill of the register locals. -/
def xjDeoptL : List Byte := [0x89, 0x45, 0x10, 0x89, 0x4d, 0x14, 0xb8, 0x01, 0x00, 0x00, 0x00]

theorem xjEpiB_eq : xjEpiB = xjEpiL := by decide
theorem xjDeoptT_eq : emitB 0 0 0x89 RAX true R_FRAME F_PC ++ emitB 0 0 0x89 RCX true R_FRAME F_SP ++
    xjLiB RAX 1 = xjDeoptL := by decide
theorem xjDeoptB_eq (i : JIn) : xjDeoptB i = spillB 0 (xjNl i) ++ xjDeoptL := by
  rw [← xjDeoptT_eq]; unfold xjDeoptB; simp only [List.append_assoc]

/-- The final code starts with the prologue, deopt exit and epilogue. -/
theorem xj_start_seg (i : JIn) (hf : (compile i).failed = false) :
    JSeg (compile i).buf 0 (xjStart i).buf := by
  have hle := xj_traj_buf_le i 0
  refine xb_jseg_of_getD (by simpa [xjTraj] using hle) fun k hk => ?_
  have := (xj_final_code i hf 0 k (by simpa [xjTraj] using hk)).2 (fun a t hm => by
    simp [xjTraj, xjStart_fix] at hm)
  simpa [xjTraj] using this

theorem xj_seg_deopt (i : JIn) (hf : (compile i).failed = false) :
    JSeg (compile i).buf (xjStart i).deoptExit (spillB 0 (xjNl i) ++ (xjDeoptL ++ xjEpiL)) := by
  have h := xj_start_seg i hf
  rw [xjStart_eq] at h ⊢
  simp only [xjDeoptB_eq, xjEpiB_eq] at h
  have := JSeg.right (bs := xjProB i) (bs' := spillB 0 (xjNl i) ++ (xjDeoptL ++ xjEpiL))
    (by simpa [List.append_assoc] using h)
  simpa using this

theorem xj_seg_epi (i : JIn) (hf : (compile i).failed = false) :
    JSeg (compile i).buf (xjStart i).epilogue xjEpiL := by
  have h := JSeg.right (JSeg.right (xj_seg_deopt i hf))
  rw [xjStart_eq] at h ⊢
  simp only [xjDeoptB_eq, List.length_append] at h ⊢
  rw [show (xjProB i).length + ((spillB 0 (xjNl i)).length + xjDeoptL.length) =
    (xjProB i).length + (spillB 0 (xjNl i)).length + xjDeoptL.length by omega]
  exact h

set_option hygiene false in
/-- Side goals of `xjstep` at a 4-byte store or load. -/
macro "xjside4" : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp)).canonical)
  | (simpa using hdat.readable hfit' rfl (off := 0) (by simp))
  | (simpa using hdat.writable hfit' rfl (off := 0) (by simp))
  | exact writes_store _
  | exact hdat.loadW hfit'
  | exact hdat.store (by simp) (by decide) _)

section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
variable [G : EngineGS]
set_option maxRecDepth 100000

set_option maxHeartbeats 4000000 in
/-- **The epilogue**: with `rsp = sp - 56`, pops the saved registers and returns to `ra`. -/
theorem xwp_epi {E : CoPset} {Φ : Byte → IP} {B : Addr} {C : List Byte} {n : Nat} {f : Regs}
    {sp ra : Addr} {dq : DFrac} {pr : Perm} {Gr : Vector (BitVec 64) 16}
    (hfit : x86JitFits B C.length) (hs : JSeg C n xjEpiL) (hcfg : Cfg f) (hrip : f .RIP = jpc B n)
    (h4 : (f .GPR)[4]! = sp - 56#64) (hpr : pr.r = true) :
    ⊢ codeAt B C -∗ xwds (sp - 48#64) (savedRegs.reverse.map fun r => Gr[r]!) -∗
      bytesQ sp dq pr (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f' ∧ (f' .GPR)[0]! = (f .GPR)[0]!⌝ -∗
        xwds (sp - 48#64) (savedRegs.reverse.map fun r => Gr[r]!) -∗ bytesQ sp dq pr (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  simp only [savedRegs, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, xwds]
  rw [show sp - 48#64 + 8#64 = sp - 40#64 by bv_omega, show sp - 40#64 + 8#64 = sp - 32#64 by bv_omega,
    show sp - 32#64 + 8#64 = sp - 24#64 by bv_omega, show sp - 24#64 + 8#64 = sp - 16#64 by bv_omega,
    show sp - 16#64 + 8#64 = sp - 8#64 by bv_omega]
  generalize hG : f .GPR = G0 at *
  iintro #Hc ⟨H15, H14, H13, H12, H5, H3, -⟩ Hr K
  unfold xjEpiL at hs
  xjstep Hc hs
  have h4 : (f .GPR)[4]! = sp - 48#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; rw [h4]; bv_omega
  clear hzf hsf hpf hcf hof hzmm
  generalize hG0 : f .GPR = G1 at *
  have hgpr0 := hgpr
  rw [ptsN_eq_bytes 8 (sp - 48#64) Gr[R15]!]
  xjstep Hc hs with H15 (v := Gr[R15]!)
  all_goals try rw [h4]
  all_goals try (simpa using hdat.readable hfit' rfl (n := 8) (off := 0) (by simp [bytesOf_qword, Sep.qword]))
  all_goals try (simp only [bytesOf_qword] at hdat hfit'; exact hdat.load8 hfit')
  have h4 : (f .GPR)[4]! = sp - 40#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; rw [h4]; bv_omega
  clear hzf hsf hpf hcf hof hzmm
  generalize hG1 : f .GPR = G2 at *
  have hgpr1 := hgpr
  rw [ptsN_eq_bytes 8 (sp - 40#64) Gr[R14]!]
  xjstep Hc hs with H14 (v := Gr[R14]!)
  all_goals try rw [h4]
  all_goals try (simpa using hdat.readable hfit' rfl (n := 8) (off := 0) (by simp [bytesOf_qword, Sep.qword]))
  all_goals try (simp only [bytesOf_qword] at hdat hfit'; exact hdat.load8 hfit')
  have h4 : (f .GPR)[4]! = sp - 32#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; rw [h4]; bv_omega
  clear hzf hsf hpf hcf hof hzmm
  generalize hG2 : f .GPR = G3 at *
  have hgpr2 := hgpr
  rw [ptsN_eq_bytes 8 (sp - 32#64) Gr[R13]!]
  xjstep Hc hs with H13 (v := Gr[R13]!)
  all_goals try rw [h4]
  all_goals try (simpa using hdat.readable hfit' rfl (n := 8) (off := 0) (by simp [bytesOf_qword, Sep.qword]))
  all_goals try (simp only [bytesOf_qword] at hdat hfit'; exact hdat.load8 hfit')
  have h4 : (f .GPR)[4]! = sp - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; rw [h4]; bv_omega
  clear hzf hsf hpf hcf hof hzmm
  generalize hG3 : f .GPR = G4 at *
  have hgpr3 := hgpr
  rw [ptsN_eq_bytes 8 (sp - 24#64) Gr[R12]!]
  xjstep Hc hs with H12 (v := Gr[R12]!)
  all_goals try rw [h4]
  all_goals try (simpa using hdat.readable hfit' rfl (n := 8) (off := 0) (by simp [bytesOf_qword, Sep.qword]))
  all_goals try (simp only [bytesOf_qword] at hdat hfit'; exact hdat.load8 hfit')
  have h4 : (f .GPR)[4]! = sp - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; rw [h4]; bv_omega
  clear hzf hsf hpf hcf hof hzmm
  generalize hG4 : f .GPR = G5 at *
  have hgpr4 := hgpr
  rw [ptsN_eq_bytes 8 (sp - 16#64) Gr[RBP]!]
  xjstep Hc hs with H5 (v := Gr[RBP]!)
  all_goals try rw [h4]
  all_goals try (simpa using hdat.readable hfit' rfl (n := 8) (off := 0) (by simp [bytesOf_qword, Sep.qword]))
  all_goals try (simp only [bytesOf_qword] at hdat hfit'; exact hdat.load8 hfit')
  have h4 : (f .GPR)[4]! = sp - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; rw [h4]; bv_omega
  clear hzf hsf hpf hcf hof hzmm
  generalize hG5 : f .GPR = G6 at *
  have hgpr5 := hgpr
  rw [ptsN_eq_bytes 8 (sp - 8#64) Gr[RBX]!]
  xjstep Hc hs with H3 (v := Gr[RBX]!)
  all_goals try rw [h4]
  all_goals try (simpa using hdat.readable hfit' rfl (n := 8) (off := 0) (by simp [bytesOf_qword, Sep.qword]))
  all_goals try (simp only [bytesOf_qword] at hdat hfit'; exact hdat.load8 hfit')
  have h4 : (f .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; rw [h4]; bv_omega
  clear hzf hsf hpf hcf hof hzmm
  generalize hG6 : f .GPR = G7 at *
  have hgpr6 := hgpr
  xjstep Hc hs with Hr (v := ra)
  all_goals try rw [h4]
  all_goals try (exact hdat.load8 hfit')
  all_goals try (simpa using hdat.readable hfit' hpr (n := 8) (off := 0) (by simp [Sep.qword]))
  have hx : XRet Gr sp ra f ∧ (f .GPR)[0]! = G0[0]! := by
    refine ⟨⟨hcfg, hrip, ?_, fun j hj => ?_⟩, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]
    · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [hgpr, hgpr6, hgpr5, hgpr4, hgpr3, hgpr2, hgpr1, hgpr0,
          vector_set!_getElem!_self, vector_set!_getElem!_ne] <;> rfl
    · simp (disch := decide) only [hgpr, hgpr6, hgpr5, hgpr4, hgpr3, hgpr2, hgpr1, hgpr0,
          vector_set!_getElem!_ne]
  iapply K $$ %f %hx [H15 H14 H13 H12 H5 H3] Hr
  iframe

theorem xwds_slots : ∀ (a : Addr) (vs : List (BitVec 64)), xwds a vs ⊢ slots a vs.length
  | _, [] => .rfl
  | a, v :: vs => by
    simp only [xwds, slots, List.length_cons]
    iintro ⟨Hp, Hw⟩
    isplitl [Hp]
    · iexists v; iexact Hp
    · iapply xwds_slots $$ Hw

/-- Giving back `jit_enter`'s budget: the native stack, the padding word and the saved
registers. -/
theorem xjStk_close {ε : XJEnv} (hk : 8 * xjW ε ≤ ε.sp.toNat) :
    xjStk ε ∗ slots (ε.sp - 56#64) 1 ∗ xjSaved ε ⊢ slots (ε.sp - BitVec.ofNat 64 (8 * xjW ε)) (xjW ε) := by
  have hw : 64 ≤ xjW ε := by simp only [xjW, jeW]; omega
  unfold xjSaved
  iintro ⟨Hs, Hp, Hw⟩
  ihave Hw := xwds_slots _ _ $$ Hw
  ihave Hp := slots_cat (b := ε.sp - 48#64) 1 _ (by bv_omega) $$ Hp Hw
  unfold xjStk
  have hl : (savedRegs.reverse.map fun r => ε.Gr[r]!).length = 6 := by simp [savedRegs]
  rw [hl]
  have ha : ε.sp - 56#64 = ε.sp - BitVec.ofNat 64 (8 * xjW ε) + BitVec.ofNat 64 (8 * (xjW ε - 7)) := by
    rw [show 8 * (xjW ε - 7) = 8 * xjW ε - 56 by omega]; bv_omega
  ihave Hs := slots_cat (b := ε.sp - 56#64) _ _ ha $$ Hs Hp
  iapply slots_mvk rfl (by omega) $$ Hs

set_option maxHeartbeats 1000000 in
spec_holds xwp_return := by
  unfold xjCtx xjRes0
  iintro ⟨%hc, #Hc, -, -, -, -⟩ F24 #Hv ⟨%hN, Hr, Hsv, Hpad, Hstk, F0, F8, F16, Hst, Hsl, HW, HK⟩
  obtain ⟨hin, hfit, -, -, -, -, -, hk, -, -, hpr⟩ := hc
  obtain ⟨hcfg, h4, -⟩ := hr
  have hseg := xj_seg_epi ε.i hin.2.2.2.2.2.2.1
  unfold xjSaved
  iapply xwp_epi hfit hseg hcfg hrip h4 hpr $$ Hc Hsv Hr
  iintro %f' %⟨hret, hax⟩ Hsv Hr
  ihave Hs := xjStk_close hk $$ [Hstk Hpad Hsv]
  · unfold xjSaved; iframe
  unfold xjKontR xjKont
  icases HK with ⟨-, HL, HK⟩
  iapply HK $$ %HG %f' %hret [] HL Hs HW [F0 F8 F16 F24 Hst Hsl] Hr
  · iapply epT_refl
  unfold xjOut
  ileft
  isplitr
  · ipureintro; rw [hax]; simpa [RAX] using h0
  iframe F0 F8 F16
  isplitr [Hst Hsl]
  · iexists r; iframe F24; iexact Hv
  ihave Hst := vstk_slots _ _ $$ Hst
  ihave Hs := slots_cat _ _ (by simp) $$ Hst Hsl
  iapply slots_mvk rfl (by simp; omega) $$ Hs

set_option maxHeartbeats 4000000 in
spec_holds xwp_exit := by
  iintro #Hx HR
  ihave %hc0 := (show xjCtx ε Φ ⊢ ⌜x86JitIn ε.fi ε.i⌝ by unfold xjCtx; iintro ⟨%hc, -⟩; ipureintro; exact hc.1) $$ Hx
  have hs := xj_seg_deopt ε.i hc0.2.2.2.2.2.2.1
  have hls' : ls.length = ε.i.fc.nlocals := by rw [hc0.1]; exact hls
  iapply xwp_spill hr hls' hrip hs.left $$ Hx HR
  iintro %f' %hf' HR -
  have hs := hs.right
  obtain ⟨hcfg', hrip', hG', -⟩ := hf'
  obtain ⟨⟨-, h4, -, h5⟩, -⟩ := hr
  rw [← hG'] at h4 h5 h0 h1
  clear hrip
  have hcfg := hcfg'
  have hrip := hrip'
  clear hcfg' hrip' hG'
  generalize f' = f at *
  unfold xjCtx xjResM xjRes0
  icases Hx with ⟨%hc, #Hc, #Hp, -, -, -⟩
  icases HR with ⟨⟨%hN, Hr, Hsv, Hpad, Hstk, F0, F8, F16, Hst, Hsl, HW, HK⟩, F24⟩
  obtain ⟨hin, hfit, -, -, -, hfr, -, hk, -, -, hpr⟩ := hc
  ihave %hfn := objAt_fn $$ Hp
  have hms : st.length ≤ ε.fi.fc.maxStack := by
    have := (hfn.1.2.2.2.2.2 pc (by omega)).2.2.2.1
    rw [hd] at this; simpa using this
  ihave ⟨F16, -⟩ := anyBytes_succ8 0 $$ F16
  ihave ⟨F16, F20⟩ := (word8_split _).1 $$ F16
  icases F16 with ⟨%w1, F16⟩
  icases F20 with ⟨%w2, F20⟩
  have e20 : ε.fr + 16 + 4 = ε.fr + 20 := by bv_omega
  rw [e20]
  simp only [xjDeoptL, List.cons_append, List.nil_append] at hs
  simp only [R_FRAME, RBP, RSP, RAX, RCX] at h5 h4 h0 h1
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 4 (ε.fr + 16) w1]
  xjstep Hc hs with F16 writes (bytesOf 4 (BitVec.ofNat 32 pc))
  all_goals try rw [h5]
  all_goals try (simp only [gpr32, hG, h0])
  all_goals try xjside4
  rw [ptsN_eq_bytes 4 (ε.fr + 20) w2]
  clear hzf hsf hpf hcf hof hzmm
  have hG1 := hgpr
  xjstep Hc hs with F20 writes (bytesOf 4 (BitVec.ofNat 32 st.length))
  all_goals try simp only [h5]
  all_goals try (simp only [gpr32, hG1, h1])
  all_goals try xjside4
  clear hzf hsf hpf hcf hof hzmm
  xjstep Hc hs
  have h4' : (f .GPR)[4]! = ε.sp - 56#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  unfold xjSaved
  iapply xwp_epi hfit hs hcfg hrip h4' hpr $$ Hc Hsv Hr
  iintro %f' %⟨hret, hax⟩ Hsv Hr
  ihave Hs := xjStk_close hk $$ [Hstk Hpad Hsv]
  · unfold xjSaved; iframe
  unfold xjKontR xjKont
  icases HK with ⟨-, HL, HK⟩
  iapply HK $$ %HG %f' %hret [] HL Hs HW [F0 F8 F16 F20 F24 Hst Hsl] Hr
  · iapply epT_refl
  unfold xjOut
  iright
  isplitr
  · ipureintro; rw [hax, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rfl
  iexists pc, ls, st, ε.N - (ls.length + st.length)
  isplitr
  · ipureintro; omega
  unfold frameAt
  rw [ptsN_eq_bytes 4 (ε.fr + 16), ptsN_eq_bytes 4 (ε.fr + 20)]
  iframe
  ipureintro; exact ⟨hls, hd, hms⟩

end
end SafeJIT.X86.Jit
