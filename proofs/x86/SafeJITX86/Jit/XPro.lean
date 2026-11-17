import SafeJITX86.Jit.XExit

/-! # Entering x86 JIT code: the prologue

`jit_enter` tail-jumps to the prologue at the start of the code with `rdi` the frame and `rsi`
the native entry. The prologue pushes the callee-saved registers, aligns the stack, sets up the
pinned registers and jumps to `rsi` (`xwp_pro`). -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86

/-- The prologue's bytes (for `safejit-x86_64`'s `helpers` and `vm_globals`). -/
def xjProL : List Byte :=
  [0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x48, 0x83, 0xec, 0x08,
    0x48, 0x89, 0xfd, 0x48, 0x8b, 0x5f, 0x08,
    0x49, 0xbe, 0, 0, 0, 0, 0, 0, 0xf9, 0xff, 0x49, 0xbf, 0, 0, 0, 0, 0, 0, 0xfa, 0xff,
    0x41, 0xbd, 0x20, 0x3a, 0x41, 0x00, 0x41, 0xbc, 0x20, 0xa3, 0x42, 0x00, 0xff, 0xe6]

theorem xjProB_eq (i : JIn) (hh : i.helpers = helpersAddr) (hg : i.globals = globalsAddr) :
    xjProB i = xjProL := by
  unfold xjProB; rw [hh, hg]; decide

theorem xj_seg_pro (i : JIn) (hf : (compile i).failed = false) (hh : i.helpers = helpersAddr)
    (hg : i.globals = globalsAddr) : JSeg (compile i).buf 0 xjProL := by
  have h := xj_start_seg i hf
  rw [xjStart_eq] at h
  simp only [xjProB_eq i hh hg, List.append_assoc] at h
  exact JSeg.left h

section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
variable [G : EngineGS]
set_option maxRecDepth 100000

private theorem xjp_word {a : Addr} : slots a 1 ⊢ ∃ w : BitVec (8 * 8), bytesAt a rwPerm (bytesOf 8 w) := by
  iintro L
  ihave ⟨⟨%w, L⟩, -⟩ := slots_succ.1 $$ L
  iexists w
  rw [ptsN_eq_bytes]
  iexact L

set_option maxHeartbeats 4000000 in
/-- **The prologue**: from `rsp = sp` (pointing at the return address), pushes the callee-saved
registers, aligns the stack, loads `fr->slots` and the pinned registers and jumps to `rsi`. -/
theorem xwp_pro {E : CoPset} {Φ : Byte → IP} {i : JIn} {B : Addr} {f : Regs} {sp fr sl : Addr}
    {dq : DFrac} {pm : Perm} (hok : (compile i).failed = false) (hh : i.helpers = helpersAddr)
    (hg : i.globals = globalsAddr) (hfit : x86JitFits B (compile i).buf.length) (hcfg : Cfg f)
    (hrip : f .RIP = jpc B 0) (h4 : (f .GPR)[4]! = sp) (h7 : (f .GPR)[7]! = fr) (hpr : pm.r = true) :
    ⊢ codeAt B (compile i).buf -∗ slots (sp - 56#64) 7 -∗ ptsN (fr + 8#64) dq pm 8 sl -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = (f .GPR)[RSI]! ∧ (f' .GPR)[RSP]! = sp - 56#64 ∧
          (f' .GPR)[R_SLOTS]! = sl ∧ (f' .GPR)[R_FRAME]! = fr ∧ (f' .GPR)[R_GLOBALS]! = i.globals ∧
          (f' .GPR)[R_HELPERS]! = i.helpers ∧ (f' .GPR)[R_INTBOX]! = INT_BOX ∧
          (f' .GPR)[R_FALSE]! = V_FALSE⌝ -∗
        xwds (sp - 48#64) (savedRegs.reverse.map fun r => (f .GPR)[r]!) -∗ slots (sp - 56#64) 1 -∗
        ptsN (fr + 8#64) dq pm 8 sl -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hs := xj_seg_pro i hok hh hg
  generalize hG : f .GPR = Gr at *
  have hsp0 := h4
  have hfr0 := h7
  iintro #Hc Hs Hf K
  unfold xjProL at hs
  ihave ⟨Hs, H3⟩ := (slots_split (a := sp - 56#64) (b := sp - 8#64) 6 1 (by bv_omega)).1 $$ Hs
  ihave ⟨%w0, H3⟩ := xjp_word $$ H3
  xjstep Hc hs with H3 writes (bytesOf 8 Gr[RBX]!)
  all_goals try rw [h4]
  all_goals try rw [show sp - 8 = sp - 8#64 by bv_omega]
  all_goals try (simpa using (huser 0 (by simp [bytesOf_qword, Sep.qword])).canonical)
  all_goals try (simpa using hdat.writable hfit' rfl (n := 8) (off := 0) (by simp [bytesOf_qword, Sep.qword]))
  all_goals try exact writes_store _
  all_goals try (simpa using hdat.readable hfit' rfl (n := 8) (off := 0) (by simp [bytesOf_qword, Sep.qword]))
  all_goals try exact hdat.store (n := 8) (by simp) (by decide) _
  ihave H3 := ptsN_of_bytes $$ H3
  have h4 : (f .GPR)[4]! = sp - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; bv_omega
  clear hzf hsf hpf hcf hof hzmm
  generalize hG1 : f .GPR = G1 at *
  have hgpr0 := hgpr
  ihave ⟨Hs, H5⟩ := (slots_split (a := sp - 56#64) (b := sp - 16#64) 5 1 (by bv_omega)).1 $$ Hs
  ihave ⟨%w1, H5⟩ := xjp_word $$ H5
  xjstep Hc hs with H5 writes (bytesOf 8 G1[RBP]!)
  all_goals try rw [h4]
  all_goals try rw [show sp - 8#64 - 8 = sp - 16#64 by bv_omega]
  all_goals try (simpa using (huser 0 (by simp [bytesOf_qword, Sep.qword])).canonical)
  all_goals try (simpa using hdat.writable hfit' rfl (n := 8) (off := 0) (by simp [bytesOf_qword, Sep.qword]))
  all_goals try exact writes_store _
  all_goals try (simpa using hdat.readable hfit' rfl (n := 8) (off := 0) (by simp [bytesOf_qword, Sep.qword]))
  all_goals try exact hdat.store (n := 8) (by simp) (by decide) _
  ihave H5 := ptsN_of_bytes $$ H5
  have h4 : (f .GPR)[4]! = sp - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; bv_omega
  clear hzf hsf hpf hcf hof hzmm
  generalize hG2 : f .GPR = G2 at *
  have hgpr1 := hgpr
  ihave ⟨Hs, H12⟩ := (slots_split (a := sp - 56#64) (b := sp - 24#64) 4 1 (by bv_omega)).1 $$ Hs
  ihave ⟨%w2, H12⟩ := xjp_word $$ H12
  xjstep Hc hs with H12 writes (bytesOf 8 G2[R12]!)
  all_goals try rw [h4]
  all_goals try rw [show sp - 16#64 - 8 = sp - 24#64 by bv_omega]
  all_goals try (simpa using (huser 0 (by simp [bytesOf_qword, Sep.qword])).canonical)
  all_goals try (simpa using hdat.writable hfit' rfl (n := 8) (off := 0) (by simp [bytesOf_qword, Sep.qword]))
  all_goals try exact writes_store _
  all_goals try (simpa using hdat.readable hfit' rfl (n := 8) (off := 0) (by simp [bytesOf_qword, Sep.qword]))
  all_goals try exact hdat.store (n := 8) (by simp) (by decide) _
  ihave H12 := ptsN_of_bytes $$ H12
  have h4 : (f .GPR)[4]! = sp - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; bv_omega
  clear hzf hsf hpf hcf hof hzmm
  generalize hG3 : f .GPR = G3 at *
  have hgpr2 := hgpr
  ihave ⟨Hs, H13⟩ := (slots_split (a := sp - 56#64) (b := sp - 32#64) 3 1 (by bv_omega)).1 $$ Hs
  ihave ⟨%w3, H13⟩ := xjp_word $$ H13
  xjstep Hc hs with H13 writes (bytesOf 8 G3[R13]!)
  all_goals try rw [h4]
  all_goals try rw [show sp - 24#64 - 8 = sp - 32#64 by bv_omega]
  all_goals try (simpa using (huser 0 (by simp [bytesOf_qword, Sep.qword])).canonical)
  all_goals try (simpa using hdat.writable hfit' rfl (n := 8) (off := 0) (by simp [bytesOf_qword, Sep.qword]))
  all_goals try exact writes_store _
  all_goals try (simpa using hdat.readable hfit' rfl (n := 8) (off := 0) (by simp [bytesOf_qword, Sep.qword]))
  all_goals try exact hdat.store (n := 8) (by simp) (by decide) _
  ihave H13 := ptsN_of_bytes $$ H13
  have h4 : (f .GPR)[4]! = sp - 32#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; bv_omega
  clear hzf hsf hpf hcf hof hzmm
  generalize hG4 : f .GPR = G4 at *
  have hgpr3 := hgpr
  ihave ⟨Hs, H14⟩ := (slots_split (a := sp - 56#64) (b := sp - 40#64) 2 1 (by bv_omega)).1 $$ Hs
  ihave ⟨%w4, H14⟩ := xjp_word $$ H14
  xjstep Hc hs with H14 writes (bytesOf 8 G4[R14]!)
  all_goals try rw [h4]
  all_goals try rw [show sp - 32#64 - 8 = sp - 40#64 by bv_omega]
  all_goals try (simpa using (huser 0 (by simp [bytesOf_qword, Sep.qword])).canonical)
  all_goals try (simpa using hdat.writable hfit' rfl (n := 8) (off := 0) (by simp [bytesOf_qword, Sep.qword]))
  all_goals try exact writes_store _
  all_goals try (simpa using hdat.readable hfit' rfl (n := 8) (off := 0) (by simp [bytesOf_qword, Sep.qword]))
  all_goals try exact hdat.store (n := 8) (by simp) (by decide) _
  ihave H14 := ptsN_of_bytes $$ H14
  have h4 : (f .GPR)[4]! = sp - 40#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; bv_omega
  clear hzf hsf hpf hcf hof hzmm
  generalize hG5 : f .GPR = G5 at *
  have hgpr4 := hgpr
  ihave ⟨Hs, H15⟩ := (slots_split (a := sp - 56#64) (b := sp - 48#64) 1 1 (by bv_omega)).1 $$ Hs
  ihave ⟨%w5, H15⟩ := xjp_word $$ H15
  xjstep Hc hs with H15 writes (bytesOf 8 G5[R15]!)
  all_goals try rw [h4]
  all_goals try rw [show sp - 40#64 - 8 = sp - 48#64 by bv_omega]
  all_goals try (simpa using (huser 0 (by simp [bytesOf_qword, Sep.qword])).canonical)
  all_goals try (simpa using hdat.writable hfit' rfl (n := 8) (off := 0) (by simp [bytesOf_qword, Sep.qword]))
  all_goals try exact writes_store _
  all_goals try (simpa using hdat.readable hfit' rfl (n := 8) (off := 0) (by simp [bytesOf_qword, Sep.qword]))
  all_goals try exact hdat.store (n := 8) (by simp) (by decide) _
  ihave H15 := ptsN_of_bytes $$ H15
  have h4 : (f .GPR)[4]! = sp - 48#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; bv_omega
  clear hzf hsf hpf hcf hof hzmm
  generalize hG6 : f .GPR = G6 at *
  have hgpr5 := hgpr
  xjstep Hc hs
  have h4 : (f .GPR)[4]! = sp - 56#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; bv_omega
  clear hzf hsf hpf hcf hof hzmm
  generalize hG7 : f .GPR = G7 at *
  have hgpr6 := hgpr
  xjstep Hc hs
  generalize hG8 : f .GPR = G8 at *
  have hgpr7 := hgpr
  have h7 : G8[7]! = fr := by
    simp (disch := decide) only [hgpr7, hgpr6, hgpr5, hgpr4, hgpr3, hgpr2, hgpr1, hgpr0,
      vector_set!_getElem!_ne]; exact h7
  rw [ptsN_eq_bytes 8 (fr + 8#64) sl]
  xjstep Hc hs with Hf (v := sl)
  all_goals try rw [h7]
  all_goals try (exact hdat.load8 hfit')
  all_goals try (simpa using hdat.readable hfit' hpr (n := 8) (off := 0) (by simp [Sep.qword]))
  all_goals try (simpa using (huser 0 (by simp [bytesOf_qword, Sep.qword])).canonical)
  all_goals try (simp only [bytesOf_qword] at hdat hfit'; exact hdat.load8 hfit')
  generalize hG9 : f .GPR = G9 at *
  have hgpr8 := hgpr
  xjstep Hc hs
  generalize hG10 : f .GPR = G10 at *
  have hgpr9 := hgpr
  xjstep Hc hs
  generalize hG11 : f .GPR = G11 at *
  have hgpr10 := hgpr
  xjstep Hc hs
  generalize hG12 : f .GPR = G12 at *
  have hgpr11 := hgpr
  xjstep Hc hs
  generalize hG13 : f .GPR = G13 at *
  have hgpr12 := hgpr
  xjstep Hc hs
  have hx : Cfg f ∧ f .RIP = Gr[RSI]! ∧ (f .GPR)[RSP]! = sp - 56#64 ∧
      (f .GPR)[R_SLOTS]! = sl ∧ (f .GPR)[R_FRAME]! = fr ∧ (f .GPR)[R_GLOBALS]! = i.globals ∧
      (f .GPR)[R_HELPERS]! = i.helpers ∧ (f .GPR)[R_INTBOX]! = INT_BOX ∧
      (f .GPR)[R_FALSE]! = V_FALSE := by
    simp only [RSI, RSP, R_SLOTS, R_FRAME, R_GLOBALS, R_HELPERS, R_INTBOX, R_FALSE, RBX, RBP, R12, R13,
      R14, R15, hh, hg]
    refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := decide) only [hrip, hgpr, hgpr12, hgpr11, hgpr10, hgpr9, hgpr8, hgpr7, hgpr6, hgpr5,
        hgpr4, hgpr3, hgpr2, hgpr1, hgpr0, vector_set!_getElem!_self, vector_set!_getElem!_ne]
    all_goals first | rfl | exact hfr0 | (rw [hsp0]; bv_omega)
  rw [← ptsN_eq_bytes 8 (fr + 8#64) sl]
  simp only [savedRegs, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, xwds]
  rw [show sp - 48#64 + 8#64 = sp - 40#64 by bv_omega, show sp - 40#64 + 8#64 = sp - 32#64 by bv_omega,
    show sp - 32#64 + 8#64 = sp - 24#64 by bv_omega, show sp - 24#64 + 8#64 = sp - 16#64 by bv_omega,
    show sp - 16#64 + 8#64 = sp - 8#64 by bv_omega]
  have e1 : G1[RBP]! = Gr[RBP]! := by rw [hgpr0]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have e2 : G2[R12]! = Gr[R12]! := by
    rw [hgpr1, hgpr0]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have e3 : G3[R13]! = Gr[R13]! := by
    rw [hgpr2, hgpr1, hgpr0]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have e4 : G4[R14]! = Gr[R14]! := by
    rw [hgpr3, hgpr2, hgpr1, hgpr0]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have e5 : G5[R15]! = Gr[R15]! := by
    rw [hgpr4, hgpr3, hgpr2, hgpr1, hgpr0]; simp (disch := decide) only [vector_set!_getElem!_ne]
  rw [e1, e2, e3, e4, e5]
  iapply K $$ %f %hx [H15 H14 H13 H12 H5 H3] Hs Hf
  iframe
