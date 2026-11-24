import SafeJIT.X86.Jit.XExit

/-! # Entering x86 JIT code: the prologue

`jit_enter` tail-jumps to the prologue at the start of the code with `rdi` the frame and `rsi`
the native entry. The prologue pushes the callee-saved registers, aligns the stack, sets up the
pinned registers, loads the register locals from the frame (`xwp_fillV`) and jumps to `rsi`
(`xwp_pro`). -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86

/-- The prologue's bytes up to the fill of the register locals. -/
def xjProL : List Byte :=
  [0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x48, 0x83, 0xec, 0x08,
    0x48, 0x89, 0xfd, 0x48, 0x8b, 0x5f, 0x08]

theorem xjProB_eq (i : JIn) : xjProB i = xjProL ++ fillB 0 (xjNl i) ++ [0xff, 0xe6] := by
  unfold xjProB; rfl

theorem xj_seg_pro (i : JIn) (hf : (compile i).failed = false) :
    JSeg (compile i).buf 0 (xjProL ++ (fillB 0 (xjNl i) ++ [0xff, 0xe6])) := by
  have h := xj_start_seg i hf
  rw [xjStart_eq] at h
  simp only [xjProB_eq i] at h
  exact JSeg.left (bs' := xjDeoptB i ++ xjEpiB) (by simpa only [List.append_assoc] using h)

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

omit G in
theorem xlocReg_inj {j j' : Nat} (hj : j < NLREG) (hj' : j' < NLREG) (h : locReg j = locReg j') : j = j' := by
  unfold NLREG at hj hj'
  rcases j with _ | _ | _ | _ | j <;> rcases j' with _ | _ | _ | _ | j' <;>
    first | rfl | omega | (simp [locReg, locRegs, R12, R13, R14, R15] at h)

omit G in
theorem xlocReg_lt (j : Nat) : locReg j < 16 := by
  unfold locReg locRegs; rcases j with _ | _ | _ | _ | j <;> simp [R12, R13, R14, R15]

omit G in
theorem xlocReg_mem {j : Nat} (hj : j < NLREG) : locReg j ∈ locRegs := by
  unfold NLREG at hj; unfold locReg locRegs
  rcases j with _ | _ | _ | _ | j <;> simp; omega

section
variable [HG : HeapGS]

/-- The fill code `fillB l n` loads the register locals `l ≤ j < l + n` from the frame. -/
theorem xwp_fillV {E : CoPset} {Φ : Byte → IP} {B : Addr} {C : List Byte} {a : Addr}
    (hfit : x86JitFits B C.length) :
    ∀ (n l k : Nat) (f : Regs) (vs : List (BitVec 64)), JSeg C k (fillB l n) → l + n ≤ vs.length →
      l + n ≤ NLREG → Cfg f → f .RIP = jpc B k → (f .GPR)[R_SLOTS]! = a →
    ⊢ codeAt B C -∗ vstk a vs -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = jpc B (k + (fillB l n).length) ∧
          (∀ r, (∀ j, l ≤ j → j < l + n → locReg j ≠ r) → (f' .GPR)[r]! = (f .GPR)[r]!) ∧
          ∀ j, l ≤ j → j < l + n → (f' .GPR)[locReg j]! = vs[j]?.getD 0⌝ -∗ vstk a vs -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}
  | 0, l, k, f, vs, _, _, _, hcfg, hrip, _ => by
    iintro _ Hv H
    iapply H $$ %f %⟨hcfg, by simpa [fillB] using hrip, fun _ _ => rfl, fun j h1 h2 => by omega⟩ Hv
  | n + 1, l, k, f, vs, hs, hl, hn, hcfg, hrip, ha => by
    simp only [fillB] at hs ⊢
    iintro #Hc Hv H
    have hl' : l < vs.length := by omega
    ihave ⟨Hp, #Hok, Hcl⟩ := vstk_get vs l a hl' $$ Hv
    iapply (wp_jload (xlocReg_lt l) (by decide) (by decide) (by omega) (by unfold NLREG at hn; omega)
      hs.left hfit hcfg hrip (by rw [ha]; apply BitVec.eq_of_toNat_eq; simp; omega)
      (show rwPerm.r = true by decide)) $$ Hc Hp
    iintro !> Hp %f1 %hf1
    ihave Hv := Hcl $$ %vs[l] Hp Hok
    rw [List.set_getElem_self] 
    have e1 : f1 .GPR = (f .GPR).set! (locReg l) vs[l] := hf1.2.2.1
    have hk := hs.right
    have hsl : (f1 .GPR)[R_SLOTS]! = a := by
      rw [e1, vector_set!_getElem!_ne _ _ _ _ (fun h => by
        have := xlocReg_mem (j := l) (by omega); rw [h] at this; revert this; decide)]
      exact ha
    iapply (xwp_fillV hfit n (l + 1) _ f1 vs hk (by omega) (by omega) hf1.1 hf1.2.1 hsl) $$ Hc Hv
    iintro %f2 %⟨hc2, hr2, hk2, hv2⟩ Hv
    iapply H $$ %f2 %⟨hc2, by rw [hr2]; simp [Nat.add_assoc], ?_, ?_⟩ Hv
    · intro r hr
      rw [hk2 r (fun j h1 h2 => hr j (by omega) (by omega)), e1,
        vector_set!_getElem!_ne _ _ _ _ (fun h => hr l (by omega) (by omega) h)]
    · intro j h1 h2
      by_cases hj : j = l
      · subst hj
        rw [List.getElem?_eq_getElem hl', Option.getD_some,
          hk2 _ (fun j' h1' h2' heq => absurd (xlocReg_inj (by omega) (by omega) heq) (by omega)), e1,
          vector_set!_getElem!_self _ _ _ (xlocReg_lt _)]
      · exact hv2 j (by omega) (by omega)

end

set_option maxHeartbeats 4000000 in
/-- **The prologue**: from `rsp = sp` (pointing at the return address), pushes the callee-saved
registers, aligns the stack, sets `rbp = fr`, loads `rbx = fr->slots`, fills the register locals
from the frame `R` and jumps to `rsi`. -/
theorem xwp_pro [HG : HeapGS] {E : CoPset} {Φ : Byte → IP} {i : JIn} {B : Addr} {f : Regs}
    {sp fr sl : Addr} {dq : DFrac} {pm : Perm} {R : List (BitVec 64)} (hok : (compile i).failed = false)
    (hfit : x86JitFits B (compile i).buf.length) (hcfg : Cfg f)
    (hrip : f .RIP = jpc B 0) (h4 : (f .GPR)[4]! = sp) (h7 : (f .GPR)[7]! = fr) (hpr : pm.r = true)
    (hR : xjNl i ≤ R.length) :
    ⊢ codeAt B (compile i).buf -∗ slots (sp - 56#64) 7 -∗ ptsN (fr + 8#64) dq pm 8 sl -∗ vstk sl R -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = (f .GPR)[RSI]! ∧ (f' .GPR)[RSP]! = sp - 56#64 ∧
          (f' .GPR)[R_SLOTS]! = sl ∧ (f' .GPR)[R_FRAME]! = fr ∧
          ∀ j, j < xjNl i → (f' .GPR)[locReg j]! = R[j]?.getD 0⌝ -∗
        xwds (sp - 48#64) (savedRegs.reverse.map fun r => (f .GPR)[r]!) -∗ slots (sp - 56#64) 1 -∗
        ptsN (fr + 8#64) dq pm 8 sl -∗ vstk sl R -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hs := xj_seg_pro i hok
  generalize hG : f .GPR = Gr at *
  have hsp0 := h4
  have hfr0 := h7
  iintro #Hc Hs Hf Hv K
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
  all_goals try (simpa using hdat.readable hfit' hpr (n := 8) (off := 0) (by simp))
  all_goals try (simpa using (huser 0 (by simp [bytesOf_qword, Sep.qword])).canonical)
  all_goals try (simp only [bytesOf_qword] at hdat hfit'; exact hdat.load8 hfit')
  have hgpr8 := hgpr
  have hx0 : (f .GPR)[RSP]! = sp - 56#64 ∧ (f .GPR)[R_SLOTS]! = sl ∧ (f .GPR)[R_FRAME]! = fr ∧
      (f .GPR)[RSI]! = Gr[RSI]! := by
    simp only [RSI, RSP, R_SLOTS, R_FRAME, RBX, RBP]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp (disch := decide) only [hgpr, hgpr7, hgpr6, hgpr5,
        hgpr4, hgpr3, hgpr2, hgpr1, hgpr0, vector_set!_getElem!_self, vector_set!_getElem!_ne]
    all_goals first | rfl | exact hfr0 | (rw [hsp0]; bv_omega)
  try simp only [List.nil_append] at hs
  have hsF := hs.left
  have hsJ := hs.right
  iapply (xwp_fillV hfit (xjNl i) 0 _ f R hsF (by omega) (by have := Nat.min_le_right i.fc.nlocals NLREG; simp only [xjNl]; omega) hcfg hrip hx0.2.1) $$ Hc Hv
  iintro %f2 %⟨hcfg2, hrip2, hk2, hv2⟩ Hv
  have hnl : ∀ r, r ∉ locRegs → ∀ j, 0 ≤ j → j < 0 + xjNl i → locReg j ≠ r := fun r hr j _ hj h =>
    hr (h ▸ xlocReg_mem (by have := Nat.min_le_right i.fc.nlocals NLREG; simp only [xjNl] at hj; omega))
  have hx1 : (f2 .GPR)[RSP]! = sp - 56#64 ∧ (f2 .GPR)[R_SLOTS]! = sl ∧ (f2 .GPR)[R_FRAME]! = fr ∧
      (f2 .GPR)[RSI]! = Gr[RSI]! := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hk2 _ (hnl _ (by decide))]
    · exact hx0.1
    · exact hx0.2.1
    · exact hx0.2.2.1
    · exact hx0.2.2.2
  clear hk2 hcfg hrip hgpr
  xjstep Hc hsJ
  have hx : Cfg f ∧ f .RIP = Gr[RSI]! ∧ (f .GPR)[RSP]! = sp - 56#64 ∧
      (f .GPR)[R_SLOTS]! = sl ∧ (f .GPR)[R_FRAME]! = fr ∧
      ∀ j, j < xjNl i → (f .GPR)[locReg j]! = R[j]?.getD 0 := by
    refine ⟨hcfg, by rw [hrip]; exact hx1.2.2.2, by rw [hgpr]; exact hx1.1, by rw [hgpr]; exact hx1.2.1,
      by rw [hgpr]; exact hx1.2.2.1, fun j hj => by rw [hgpr]; exact hv2 j (Nat.zero_le _) (by omega)⟩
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
  iapply K $$ %f %hx [H15 H14 H13 H12 H5 H3] Hs Hf Hv
  iframe
