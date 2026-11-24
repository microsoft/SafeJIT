import SafeJIT.X86.Jit.XGenBuf
import SafeJIT.X86.Jit.XG.Arr
import SafeJIT.X86.Jit.XG.BinopLen
import SafeJIT.X86.Jit.Intf.XGenLeaf
import SafeJIT.X86.Jit.Intf.XGenOps
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.CompState

/-! `gen_binop_generic` (`src/x86_64/jit.c`): proof of `gen_binop_generic_spec`. A frame of
six callee-saved registers (and a pad slot); `LI`, two `load_stack`s and `call_helper`, then
either a tail call to `store_stack` or (fused) an `emit` of the compare and a tail call to
`jump_to_pc_if`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `gen_binop_generic`, `0x410420`–`0x410505`. -/
def xbgCode : List Byte :=
  [0x41, 0x57, 0x41, 0x89, 0xf7, 0x41, 0x56, 0x44, 0x8d, 0x72, 0xfe, 0x41, 0x55, 0x45, 0x89, 0xc5,
   0x41, 0x54, 0x41, 0x89, 0xcc, 0x55, 0x89, 0xd5, 0x48, 0x63, 0xd6, 0xbe, 0x07, 0x00, 0x00, 0x00,
   0x53, 0x48, 0x89, 0xfb, 0x48, 0x83, 0xec, 0x08, 0xe8, 0x63, 0xc3, 0xff, 0xff, 0x44, 0x89, 0xf2,
   0xbe, 0x06, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0xe8, 0x13, 0xe6, 0xff, 0xff, 0xbe, 0x02, 0x00,
   0x00, 0x00, 0x48, 0x89, 0xdf, 0x8d, 0x55, 0xff, 0xe8, 0x03, 0xe6, 0xff, 0xff, 0x31, 0xf6, 0x48,
   0x89, 0xdf, 0xe8, 0x39, 0xc8, 0xff, 0xff, 0x45, 0x85, 0xe4, 0x79, 0x2c, 0x41, 0x83, 0xef, 0x13,
   0x44, 0x89, 0xf2, 0x48, 0x89, 0xdf, 0x41, 0x83, 0xff, 0x08, 0x19, 0xc9, 0x48, 0x83, 0xc4, 0x08,
   0x31, 0xf6, 0x5b, 0x83, 0xe1, 0x03, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0x41, 0x5e, 0x41, 0x5f, 0xe9,
   0xdc, 0xd1, 0xff, 0xff, 0x0f, 0x1f, 0x40, 0x00, 0x48, 0x89, 0xdf, 0xbe, 0x0b, 0x00, 0x00, 0x00,
   0x48, 0xba, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xfa, 0xff, 0xe8, 0xf1, 0xc2, 0xff, 0xff, 0x6a,
   0x00, 0x31, 0xf6, 0x48, 0x89, 0xdf, 0x6a, 0x00, 0x45, 0x31, 0xc9, 0xba, 0x01, 0x00, 0x00, 0x00,
   0x41, 0xb8, 0x0b, 0x00, 0x00, 0x00, 0xb9, 0x39, 0x00, 0x00, 0x00, 0xe8, 0x40, 0xbe, 0xff, 0xff,
   0x31, 0xf6, 0x41, 0x83, 0xfc, 0x23, 0x44, 0x89, 0xea, 0x40, 0x0f, 0x94, 0xc6, 0x48, 0x83, 0xc4,
   0x18, 0x48, 0x89, 0xdf, 0x83, 0xc6, 0x04, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0x41, 0x5e, 0x41,
   0x5f, 0xe9, 0xea, 0xbc, 0xff, 0xff]

/-- The call sites of `gen_binop_generic` and their targets. -/
def xbgCS : List (Addr × Addr) :=
  [(0x410448#64, 0x40c7b0#64), (0x410458#64, 0x40ea70#64), (0x410468#64, 0x40ea70#64),
   (0x410472#64, 0x40ccb0#64), (0x4104ba#64, 0x40c7b0#64), (0x4104db#64, 0x40c320#64)]

variable [G : EngineGS]

theorem xbgCode_code : textCode ⊢ codeAt 0x410420#64 xbgCode := textCode_code (by decide +kernel)

set_option maxHeartbeats 8000000 in
/-- A `call` of `gen_binop_generic`: the return address pushed below `c`. -/
theorem xbg_call {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {f : Regs} {k : Nat} {s : Jit.JS}
    {a t c : Addr} (ha : (a, t) ∈ xbgCS) (hcfg : Cfg f) (hrip : f .RIP = a) (h4 : (f .GPR)[4]! = c) :
    ⊢ codeAt 0x410420#64 xbgCode -∗ xgW e (k + 1) c s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = t ∧ f' .GPR = (f .GPR).set! 4 (c - 8)⌝ -∗ xgW e k (c - 8) s -∗
        bytesQ (c - 8) (.own 1) rwPerm (qword (a + 5#64)) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc HW K
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (c - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = a + 5#64 := ⟨_, rfl⟩
  simp only [xbgCS, List.mem_cons, List.mem_nil_iff, _root_.or_false, Prod.mk.injEq] at ha
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
  simp only [BitVec.reduceAdd] at hra1 ⊢
  rw [← h4]
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  subst hra1
  iapply K $$ %f %⟨hcfg, hrip, by rw [hgpr, h4]⟩ [HW] P0
  rw [h4]; iexact HW)


/-- A call of `gen_binop_generic` to a generator with spec `S`: the callee's result state in
the slots above `c - 8`, the callee-saved registers kept. -/
theorem xbg_cs {α} {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {f : Regs} {k : Nat} {s : Jit.JS}
    {m : Jit.JM α} {r : α → Regs → Prop} {a t c : Addr} (ha : (a, t) ∈ xbgCS) (hcfg : Cfg f)
    (hrip : f .RIP = a) (h4 : (f .GPR)[4]! = c) (h8 : 8 ≤ c.toNat)
    (S : ∀ f', Cfg f' → f' .RIP = t → f' .GPR = (f .GPR).set! 4 (c - 8) → ⊢ XGSpec e Φ E k f' s m r) :
    ⊢ codeAt 0x410420#64 xbgCode -∗ gP e Φ -∗ xgW e (k + 1) c s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = a + 5#64 ∧ (f' .GPR)[4]! = c ∧ ∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        xgW e (k + 1) c (Jit.jexec m e.i s).2 -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  iapply (xbg_call (e := e) (Φ := Φ) (E := E) (k := k) (s := s) ha hcfg hrip h4) $$ Hc HW
  iintro %f1 %⟨hc1, hr1, hg1⟩ HW Hr
  ihave HS := S f1 hc1 hr1 hg1
  iapply (xgspec_call (ra := a + 5#64) (by rw [hg1]; simp (disch := decide) only [vector_set!_getElem!_self]) h8)
    $$ HS HP HW Hr
  iintro %f' %⟨⟨hc', hr', h4', hk'⟩, -⟩ HW
  iapply K $$ %f' %⟨hc', hr', by rw [h4']; bv_omega, fun i hi => by
    rw [hk' i hi, hg1]
    have : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    simp (disch := omega) only [vector_set!_getElem!_ne]⟩ HW

/-- The type stored by the unfused path (`sub; cmp; sbb; and`). -/
theorem xbg_ty {op : Nat} (hop : op < 256) :
    (0#32 - (BitVec.ofBool ((BitVec.ofNat 32 op - 19#32).usubOverflow 8#32)).setWidth 32) &&& 3#32 =
      BitVec.ofNat 32 (if Jit.isCompare op then Jit.AT_BOOL else Jit.AT_UNKNOWN) := by
  have h : (BitVec.ofNat 32 op - 19#32).usubOverflow 8#32 = Jit.isCompare op := by
    simp only [BitVec.usubOverflow, Jit.isCompare, Jit.Op.LT, Sep.Op.SNE]
    simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (show op < 2^32 by omega)]
    by_cases h1 : 19 ≤ op ∧ op ≤ 26
    · simp only [h1.1, h1.2, decide_true, Bool.and_self, decide_eq_true_eq]; omega
    · rw [show (decide (19 ≤ op) && decide (op ≤ 26)) = false by simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega]
      simp only [decide_eq_false_iff_not]; omega
  rw [h]
  cases Jit.isCompare op <;> decide

/-- Free the frame: the seven slots below `sp` go back to the free slots. -/
theorem xbg_unframe {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} {w0 w1 w2 w3 w4 w5 w6 : BitVec 64}
    (hn : 7 ≤ n) (hs : 56 ≤ sp.toNat) :
    ⊢ xgW e (n - 7) (sp - 56) s -∗ ptsN (sp - 56) (.own 1) rwPerm 8 w0 -∗
      ptsN (sp - 48) (.own 1) rwPerm 8 w1 -∗ ptsN (sp - 40) (.own 1) rwPerm 8 w2 -∗
      ptsN (sp - 32) (.own 1) rwPerm 8 w3 -∗ ptsN (sp - 24) (.own 1) rwPerm 8 w4 -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 w5 -∗ ptsN (sp - 8) (.own 1) rwPerm 8 w6 -∗ xgW e n sp s := by
  iintro HW P0 P1 P2 P3 P4 P5 P6
  iapply xgW_pop (e := e) (sp := sp) (n := n) (s := s) 7 hn (by omega)
  rw [show sp - BitVec.ofNat 64 (8 * 7) = sp - 56 from rfl]
  iframe HW
  iapply slots_succ.2; isplitl [P0]; · iexists _; iexact P0
  rw [show sp - 56 + 8 = sp - 48 by bv_omega]
  iapply slots_succ.2; isplitl [P1]; · iexists _; iexact P1
  rw [show sp - 48 + 8 = sp - 40 by bv_omega]
  iapply slots_succ.2; isplitl [P2]; · iexists _; iexact P2
  rw [show sp - 40 + 8 = sp - 32 by bv_omega]
  iapply slots_succ.2; isplitl [P3]; · iexists _; iexact P3
  rw [show sp - 32 + 8 = sp - 24 by bv_omega]
  iapply slots_succ.2; isplitl [P4]; · iexists _; iexact P4
  rw [show sp - 24 + 8 = sp - 16 by bv_omega]
  iapply slots_succ.2; isplitl [P5]; · iexists _; iexact P5
  rw [show sp - 16 + 8 = sp - 8 by bv_omega]
  iapply slots_succ.2; isplitl [P6]; · iexists _; iexact P6
  iapply slots_zero

/-- The callee-saved registers in the body of `gen_binop_generic`. -/
structure XbgR (e : XGEnv) (d : Int) (bop tgt opw : BitVec 32) (G : Vector (BitVec 64) 16) : Prop where
  r3 : G[3]! = e.j
  r5 : G[5]!.setWidth 32 = BitVec.ofInt 32 d
  r12 : G[12]!.setWidth 32 = bop
  r13 : G[13]!.setWidth 32 = tgt
  r14 : G[14]!.setWidth 32 = BitVec.ofInt 32 (d - 2)
  r15 : G[15]!.setWidth 32 = opw

theorem xbgR_set {e : XGEnv} {d : Int} {bop tgt opw : BitVec 32} {G : Vector (BitVec 64) 16} {i : Nat}
    {v : BitVec 64} (hi : i ∉ calleeSaved) (h : XbgR e d bop tgt opw G) : XbgR e d bop tgt opw (G.set! i v) := by
  simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false, not_or] at hi
  obtain ⟨h3, h5, h12, h13, h14, h15⟩ := hi
  exact ⟨by simp (disch := omega) only [vector_set!_getElem!_ne]; exact h.r3,
    by simp (disch := omega) only [vector_set!_getElem!_ne]; exact h.r5,
    by simp (disch := omega) only [vector_set!_getElem!_ne]; exact h.r12,
    by simp (disch := omega) only [vector_set!_getElem!_ne]; exact h.r13,
    by simp (disch := omega) only [vector_set!_getElem!_ne]; exact h.r14,
    by simp (disch := omega) only [vector_set!_getElem!_ne]; exact h.r15⟩

theorem xbgR_ret {e : XGEnv} {d : Int} {bop tgt opw : BitVec 32} {G G' : Vector (BitVec 64) 16}
    (hk : ∀ i ∈ calleeSaved, G'[i]! = G[i]!) (h : XbgR e d bop tgt opw G) : XbgR e d bop tgt opw G' :=
  ⟨by rw [hk 3 (by decide)]; exact h.r3, by rw [hk 5 (by decide)]; exact h.r5,
    by rw [hk 12 (by decide)]; exact h.r12, by rw [hk 13 (by decide)]; exact h.r13,
    by rw [hk 14 (by decide)]; exact h.r14, by rw [hk 15 (by decide)]; exact h.r15⟩

/-- The model after `call_helper`. -/
def xbgTail (op : Nat) (d : Int) (branch : Option (Nat × Nat)) : Jit.JM Unit :=
  match branch with
  | some (_, target) => do
    Jit.LI Jit.T0 Jit.V_FALSE.toInt
    Jit.ALU Jit.ALU_CMP 1 Jit.RAX Jit.T0
    Jit.jumpToPcIf (some (if branch.map (·.1) = some Op.JMP_IF_TRUE then Jit.CC_NE else Jit.CC_E)) target
  | none => Jit.storeStack Jit.RAX (d - 2) (if Jit.isCompare op then Jit.AT_BOOL else Jit.AT_UNKNOWN)

variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds store_stack_spec.Stmt]
  [SafeJIT.Holds jump_to_pc_if_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- After `call_helper` (`0x410477`): the store, or the fused compare and branch. -/
theorem xbg_tail [SafeJIT.Holds li_spec.Stmt] {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f f0 : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w7 : BitVec 64}
    {op : Nat} {d : Int} {br : Option (Nat × Nat)}
    (hn : 48 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x410477#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (hG0 : f0 .GPR = Gr)
    (hR : XbgR e d (Gr[1]!.setWidth 32) (Gr[8]!.setWidth 32) (BitVec.ofNat 32 op) (f .GPR))
    (hbr : XBr f0 1 8 br) (hop : op < 256) (hd0 : 2 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hbr' : XBrOk e.fi.fc.len br)
    (hl : s.buf.length + 1024 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) (hpm : pm.r = true) :
    ⊢ codeAt 0x410420#64 xbgCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      ptsN (sp - 56) (.own 1) rwPerm 8 w7 -∗ ptsN (sp - 48) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[12]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[13]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[14]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[15]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗
        xgW e n sp (Jit.jexec (xbgTail op d br) e.i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk
  obtain ⟨hb1, hb2⟩ := hbr
  rw [hG0] at hb1 hb2
  have e12 : gpr32 f 12 = Gr[1]!.setWidth 32 := by unfold gpr32; exact hR.r12
  have g12 := hR.r12
  have g15 := hR.r15
  have g14 := hR.r14
  have g13 := hR.r13
  have g3 := hR.r3
  clear hR
  generalize hG : f .GPR = G0 at *
  -- test %r12d,%r12d; jns
  xstep Hc
  xstep Hc
  rw [e12] at hrip
  clear hzf hsf hpf hcf hof
  cases br with
  | none =>
    rw [hb1] at hrip
    rw [if_neg (by decide)] at hrip
    -- sub $0x13,%r15d; mov %r14d,%edx; mov %rbx,%rdi; cmp $8,%r15d; sbb %ecx,%ecx
    have e15 : gpr32 f 15 = BitVec.ofNat 32 op := by unfold gpr32; rw [hgpr]; exact g15
    xstep Hc
    rw [e15] at hgpr
    have e14 : gpr32 f 14 = BitVec.ofInt 32 (d - 2) := by unfold gpr32; xreg; exact g14
    xstep Hc
    rw [e14] at hgpr
    xstep Hc
    have e15b : gpr32 f 15 = BitVec.ofNat 32 op - 19#32 := by
      unfold gpr32; xreg; generalize BitVec.ofNat 32 op - 19#32 = x; bv_omega
    xstep Hc
    rw [e15b] at hcf
    xstep Hc
    rw [BitVec.sub_self] at hgpr
    clear hzf hsf hpf hcf hof
    -- add $8,%rsp; xor %esi,%esi; pop %rbx; and $3,%ecx; pop %rbp; pop %r12..%r15
    xstep Hc
    xstep Hc
    rw [ptsN_eq_bytes 8 (sp - 48) Gr[3]!, ptsN_eq_bytes 8 (sp - 40) Gr[5]!, ptsN_eq_bytes 8 (sp - 32) Gr[12]!,
      ptsN_eq_bytes 8 (sp - 24) Gr[13]!, ptsN_eq_bytes 8 (sp - 16) Gr[14]!, ptsN_eq_bytes 8 (sp - 8) Gr[15]!]
    xstep Hc with P6 (v := Gr[3]!)
    all_goals try (rw [h4, show sp - 56 + 8#64 = sp - 48 by bv_omega])
    all_goals try mside
    have e1 : gpr32 f 1 = 0#32 - BitVec.setWidth 32 (BitVec.ofBool ((BitVec.ofNat 32 op - 19#32).usubOverflow 8#32)) := by
      unfold gpr32; xreg; generalize 0#32 - BitVec.setWidth 32 _ = x; bv_omega
    xstep Hc
    rw [e1, xbg_ty hop] at hgpr
    xstep Hc with P5 (v := Gr[5]!)
    all_goals try (rw [show G0[4]! + 8#64 + 8 = sp - 40 by rw [h4]; bv_omega])
    all_goals try mside
    xstep Hc with P4 (v := Gr[12]!)
    all_goals try (rw [show G0[4]! + 8#64 + 8 + 8 = sp - 32 by rw [h4]; bv_omega])
    all_goals try mside
    xstep Hc with P3 (v := Gr[13]!)
    all_goals try (rw [show G0[4]! + 8#64 + 8 + 8 + 8 = sp - 24 by rw [h4]; bv_omega])
    all_goals try mside
    xstep Hc with P2 (v := Gr[14]!)
    all_goals try (rw [show G0[4]! + 8#64 + 8 + 8 + 8 + 8 = sp - 16 by rw [h4]; bv_omega])
    all_goals try mside
    xstep Hc with P1 (v := Gr[15]!)
    all_goals try (rw [show G0[4]! + 8#64 + 8 + 8 + 8 + 8 + 8 = sp - 8 by rw [h4]; bv_omega])
    all_goals try mside
    -- jmp store_stack
    xstep Hc
    have hsp4 : (f .GPR)[4]! = Gr[4]! := by xreg; rw [h4, hsp]; bv_omega
    have hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
      intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have hcs' : XGC e f &store_stack#64 := ⟨hcfg, hrip, by rw [hsp4, hsp]; exact hal, by xreg; exact g3⟩
    ihave P6 := ptsN_of_bytes $$ P6
    ihave P5 := ptsN_of_bytes $$ P5
    ihave P4 := ptsN_of_bytes $$ P4
    ihave P3 := ptsN_of_bytes $$ P3
    ihave P2 := ptsN_of_bytes $$ P2
    ihave P1 := ptsN_of_bytes $$ P1
    ihave HW := xbg_unframe (e := e) (n := n) (sp := sp) (s := s) (by omega) (by omega) $$ HW P7 P6 P5 P4 P3 P2 P1
    have hm : Jit.jexec (xbgTail op d none) e.i s =
        Jit.jexec (Jit.storeStack 0 (d - 2) (if Jit.isCompare op then Jit.AT_BOOL else Jit.AT_UNKNOWN)) e.i s := rfl
    rw [hm]
    have T := xgspec_tail (e := e) (Φ := Φ) (E := E) (n := n) (s := s) (G0 := Gr)
      (m := Jit.storeStack 0 (d - 2) (if Jit.isCompare op then Jit.AT_BOOL else Jit.AT_UNKNOWN)) (r := noRes)
      (ra := ra) (dq' := dq) (pm' := pm)
      (R := fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (Jit.jexec (Jit.storeStack 0 (d - 2)
        (if Jit.isCompare op then Jit.AT_BOOL else Jit.AT_UNKNOWN)) e.i s).2)) hsp4 hcs hpm
    rw [hsp] at T
    ihave HS := store_stack_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f) (s := s) (rs := 0) (k := d - 2)
      (t := if Jit.isCompare op then Jit.AT_BOOL else Jit.AT_UNKNOWN)
      hcs' (by omega) (by xreg; rfl) (by xreg; generalize BitVec.ofInt 32 (d - 2) = x; bv_omega)
      (by xreg; generalize BitVec.ofNat 32 _ = x; bv_omega) (by decide) (by omega) (by omega)
      (by split <;> decide) (by omega)
    iapply T $$ HS HP HW Hr Hk
    iintro %f' %_ HW
    isplitr
    · ipureintro; trivial
    iexact HW
  | some b =>
    obtain ⟨b1, b2⟩ := b
    obtain ⟨hb1v, hb2v⟩ := hbr' (b1, b2) rfl
    have hb2' := hb2 (b1, b2) rfl
    simp only at hb1 hb2' hb1v hb2v
    rw [hb1] at hrip g12
    rw [hb2'] at g13
    clear hb2 hbr'
    rw [if_pos (by rcases hb1v with h | h <;> rw [h] <;> decide)] at hrip
    have hmm : Jit.jexec (xbgTail op d (some (b1, b2))) e.i s =
        Jit.jexec (Jit.jumpToPcIf (some (if b1 = Op.JMP_IF_TRUE then Jit.CC_NE else Jit.CC_E)) b2) e.i
          (Jit.jexec (Jit.emit 0 1 0x39 11 false 0 0) e.i
            (Jit.jexec (Jit.LI Jit.T0 Jit.V_FALSE.toInt) e.i s).2).2 := by
      simp only [xbgTail, Option.map_some, Option.some.injEq]; rfl
    rw [hmm]
    clear hmm
    -- mov %rbx,%rdi; mov $0xb,%esi; movabs $V_FALSE,%rdx; call LI
    xstep Hc
    xstep Hc
    xstep Hc
    have z4 : (f .GPR)[4]! = sp - 56 := by xreg; exact h4
    have z7 : (f .GPR)[7]! = e.j := by xreg; exact g3
    have z6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 11 := by xreg; rfl
    have z2 : (f .GPR)[2]! = BitVec.ofInt 64 Jit.V_FALSE.toInt := by xreg; rw [BitVec.ofInt_toInt]; rfl
    have z3 : (f .GPR)[3]! = e.j := by xreg; exact g3
    have z12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 b1 := by xreg; exact g12
    have z13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 b2 := by xreg; exact g13
    clear hgpr g3 g12 g13 h4
    generalize hG1 : f .GPR = G1 at *
    rw [show n - 7 = n - 8 + 1 by omega]
    iapply (xbg_cs (e := e) (Φ := Φ) (E := E) (k := n - 8) (s := s) (m := Jit.LI Jit.T0 Jit.V_FALSE.toInt)
      (r := noRes) (a := 0x4104ba#64) (t := 0x40c7b0#64) (c := sp - 56) (by simp [xbgCS]) hcfg hrip
      (by rw [hG1, z4]) (by bv_omega)
      (fun f' hc' hr' hg' => li_g (by
        refine ⟨hc', hr', ?_, ?_⟩ <;> rw [hg', hG1] <;> simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        · bv_omega
        · exact z7) (by omega)
        (by rw [hg', hG1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact z6)
        (by rw [hg', hG1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact z2)
        (by decide) (by have := @BitVec.le_toInt 64 Jit.V_FALSE; simpa using this)
        (by have := @BitVec.toInt_lt 64 Jit.V_FALSE; simpa using this) (by omega))) $$ Hc HP HW
    iintro %f %⟨hcfg', hrip', h4, hk1⟩ HW
    have g3 : (f .GPR)[3]! = e.j := by rw [hk1 3 (by decide), hG1, z3]
    have g12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 b1 := by rw [hk1 12 (by decide), hG1, z12]
    have g13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 b2 := by rw [hk1 13 (by decide), hG1, z13]
    clear hk1 z3 z4 z6 z7 z2 z12 z13 hcfg hrip
    have hcfg := hcfg'
    have hrip : f .RIP = 0x4104bf#64 := hrip'
    clear hcfg' hrip'
    have hs0l := (Jit.jgr_LI Jit.T0 Jit.V_FALSE.toInt).h e.i s
    generalize hs0 : (Jit.jexec (Jit.LI Jit.T0 Jit.V_FALSE.toInt) e.i s).2 = s0 at *
    rw [show n - 8 + 1 = n - 7 by omega]
    generalize hGz : f .GPR = G0 at *
    -- push $0; xor %esi,%esi; mov %rbx,%rdi; xor %r9d,%r9d; push $0; mov ...; call emit
    ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
    ihave ⟨⟨%v0, Q0⟩, Hf⟩ := slots_succ.1 $$ Hf
    ihave ⟨⟨%v1, Q1⟩, -⟩ := slots_succ.1 $$ Hf
    rw [show sp - 56 - BitVec.ofNat 64 (8 * 2) = sp - 72 by bv_omega, show sp - 72 + 8 = sp - 64 by bv_omega]
    rw [ptsN_eq_bytes 8 (sp - 64) v1, show sp - 64 = sp - 56 - 8 by bv_omega]
    xstep Hc with Q1 writes (bytesOf 8 (0 : BitVec 64))
    all_goals try (rw [h4])
    all_goals try mside
    xstep Hc
    xstep Hc
    rw [ptsN_eq_bytes 8 (sp - 72) v0, show sp - 72 = sp - 56 - 8 - 8 by bv_omega]
    xstep Hc with Q0 writes (bytesOf 8 (0 : BitVec 64))
    all_goals try (rw [h4])
    all_goals try mside
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    rw [show n - 7 - 2 = n - 10 + 1 by omega]
    ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
    rw [ptsN_eq_bytes 8 (sp - 56 - 8 - 8 - 8) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4104e0#64 := ⟨_, rfl⟩
    xstep Hc with P0 writes (bytesOf 8 ra1)
    all_goals try (rw [h4])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f .GPR)[4]! = sp - 56 - 8 - 8 - 8 := by xreg; rw [h4]
    have f3 : (f .GPR)[3]! = e.j := by xreg; exact g3
    have f12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 b1 := by xreg; exact g12
    have f13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 b2 := by xreg; exact g13
    have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
    have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 10) (s := s0) (va := 0) (vd := 0)
      (pfx := 0) (w := 1) (opc := 0x39) (reg := 11) (rm := 0) (mem := false)
      (disp := 0) hce (by omega)
      (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega))
    ihave HM := M
    iapply (xgspecR_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW [Q0 Q1] P0
    · unfold emitArgs
      rw [h4d, show sp - 56 - 8 - 8 - 8 + 8#64 = sp - 56 - 8 - 8 by bv_omega,
        show sp - 56 - 8 - 8 - 8 + 16#64 = sp - 56 - 8 by bv_omega]
      ihave Q0 := ptsN_of_bytes $$ Q0
      ihave Q1 := ptsN_of_bytes $$ Q1
      iframe Q0 Q1
    iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Q0, Q1⟩ HW
    rw [h4d, show sp - 56 - 8 - 8 - 8 + 8#64 = sp - 72 by bv_omega,
      show sp - 56 - 8 - 8 - 8 + 16#64 = sp - 64 by bv_omega]
    have k3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide), f3]
    have k12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 b1 := by rw [hk2 12 (by decide), f12]
    have k13 : (f2 .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 b2 := by rw [hk2 13 (by decide), f13]
    replace h42 : (f2 .GPR)[4]! = sp - 72 := by rw [h42]; bv_omega
    clear hgpr hcfg hrip M hce hk2 f3 f12 f13
    subst hra1
    generalize hs1 : (Jit.jexec (Jit.emit 0 1 0x39 11 false 0 0) e.i s0).2 = s1 at *
    generalize hG2 : f2 .GPR = G2 at *
    -- xor %esi,%esi; cmp $0x23,%r12d; mov %r13d,%edx; sete %sil; add $0x18,%rsp; mov %rbx,%rdi; add $4,%esi
    xstep Hc
    have e12 : gpr32 f2 12 = BitVec.ofNat 32 b1 := by unfold gpr32; xreg; exact k12
    xstep Hc
    rw [e12] at hzf
    have e13 : gpr32 f2 13 = BitVec.ofNat 32 b2 := by unfold gpr32; xreg; exact k13
    xstep Hc
    rw [e13] at hgpr
    have e6 : gprAt f2 6 = 0#64 := by unfold gprAt; xreg
    xstep Hc
    rw [e6] at hgpr
    xstep Hc
    xstep Hc
    have e6' : gpr32 f2 6 = BitVec.ofNat 32 (if b1 = Op.JMP_IF_TRUE then 1 else 0) := by
      unfold gpr32; xreg; rcases hb1v with rfl | rfl <;> decide
    xstep Hc
    rw [e6'] at hgpr
    clear hzf hsf hpf hcf hof
    -- pop %rbx; pop %rbp; pop %r12..%r15
    rw [ptsN_eq_bytes 8 (sp - 48) Gr[3]!, ptsN_eq_bytes 8 (sp - 40) Gr[5]!, ptsN_eq_bytes 8 (sp - 32) Gr[12]!,
      ptsN_eq_bytes 8 (sp - 24) Gr[13]!, ptsN_eq_bytes 8 (sp - 16) Gr[14]!, ptsN_eq_bytes 8 (sp - 8) Gr[15]!]
    xstep Hc with P6 (v := Gr[3]!)
    all_goals try (rw [show G2[4]! + 24#64 = sp - 48 by rw [h42]; bv_omega])
    all_goals try mside
    xstep Hc with P5 (v := Gr[5]!)
    all_goals try (rw [show G2[4]! + 24#64 + 8 = sp - 40 by rw [h42]; bv_omega])
    all_goals try mside
    xstep Hc with P4 (v := Gr[12]!)
    all_goals try (rw [show G2[4]! + 24#64 + 8 + 8 = sp - 32 by rw [h42]; bv_omega])
    all_goals try mside
    xstep Hc with P3 (v := Gr[13]!)
    all_goals try (rw [show G2[4]! + 24#64 + 8 + 8 + 8 = sp - 24 by rw [h42]; bv_omega])
    all_goals try mside
    xstep Hc with P2 (v := Gr[14]!)
    all_goals try (rw [show G2[4]! + 24#64 + 8 + 8 + 8 + 8 = sp - 16 by rw [h42]; bv_omega])
    all_goals try mside
    xstep Hc with P1 (v := Gr[15]!)
    all_goals try (rw [show G2[4]! + 24#64 + 8 + 8 + 8 + 8 + 8 = sp - 8 by rw [h42]; bv_omega])
    all_goals try mside
    -- jmp jump_to_pc_if
    xstep Hc
    have hsp4 : (f2 .GPR)[4]! = Gr[4]! := by xreg; rw [h42, hsp]; bv_omega
    have hcs : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := by
      intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have hcs' : XGC e f2 &jump_to_pc_if#64 := ⟨hcfg, hrip, by rw [hsp4, hsp]; exact hal, by xreg; exact k3⟩
    ihave P6 := ptsN_of_bytes $$ P6
    ihave P5 := ptsN_of_bytes $$ P5
    ihave P4 := ptsN_of_bytes $$ P4
    ihave P3 := ptsN_of_bytes $$ P3
    ihave P2 := ptsN_of_bytes $$ P2
    ihave P1 := ptsN_of_bytes $$ P1
    rw [show n - 10 + 1 = n - 7 - 2 by omega, show sp - 56 - 8 - 8 = sp - 56 - BitVec.ofNat 64 (8 * 2) by bv_omega]
    ihave HW := xgW_pop (e := e) (sp := sp - 56) (n := n - 7) (s := s1) 2 (by omega) (by bv_omega) $$ [HW Q0 Q1]
    · iframe HW
      iapply slots_succ.2
      isplitl [Q0]
      · iexists _; rw [show sp - 56 - BitVec.ofNat 64 (8 * 2) = sp - 72 by bv_omega]; iexact Q0
      rw [show sp - 56 - BitVec.ofNat 64 (8 * 2) + 8 = sp - 64 by bv_omega]
      iapply slots_succ.2
      isplitl [Q1]
      · iexists _; iexact Q1
      iapply slots_zero
    ihave HW := xbg_unframe (e := e) (n := n) (sp := sp) (s := s1) (by omega) (by omega) $$ HW P7 P6 P5 P4 P3 P2 P1
    have hlen := (Jit.jgr_emit 0 1 0x39 11 false 0 0).h e.i s0
    rw [hs1] at hlen
    have T := xgspec_tail (e := e) (Φ := Φ) (E := E) (n := n) (s := s1) (G0 := Gr)
      (m := Jit.jumpToPcIf (some (if b1 = Op.JMP_IF_TRUE then Jit.CC_NE else Jit.CC_E)) b2) (r := noRes)
      (ra := ra) (dq' := dq) (pm' := pm)
      (R := fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (Jit.jexec (Jit.jumpToPcIf
        (some (if b1 = Op.JMP_IF_TRUE then Jit.CC_NE else Jit.CC_E)) b2) e.i s1).2)) hsp4 hcs hpm
    rw [hsp] at T
    ihave HS := jump_to_pc_if_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f2) (s := s1)
      (cc := some (if b1 = Op.JMP_IF_TRUE then Jit.CC_NE else Jit.CC_E)) (t := b2)
      hcs' (by omega) (by xreg; rcases hb1v with rfl | rfl <;> decide)
      (by xreg; generalize BitVec.ofNat 32 b2 = x; bv_omega)
      (by intro c hc; simp only [Option.some.injEq] at hc; subst hc; split <;> decide) hb2v
      (by omega) (by rw [hlen.2, hs0l.2]; exact hF)
    iapply T $$ HS HP HW Hr Hk
    iintro %f' %_ HW
    isplitr
    · ipureintro; trivial
    iexact HW

theorem xbg_lea {x : BitVec 64} {d : Int} (h : x.setWidth 32 = BitVec.ofInt 32 d) :
    (x + 18446744073709551614#64).setWidth 32 = BitVec.ofInt 32 (d - 2) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, ← h, show BitVec.ofInt 32 (-2) = 4294967294#32 from rfl]
  bv_omega
theorem xbg_lea1 {x : BitVec 64} {d : Int} (h : x.setWidth 32 = BitVec.ofInt 32 d) :
    (x + 18446744073709551615#64).setWidth 32 = BitVec.ofInt 32 (d - 1) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, ← h, show BitVec.ofInt 32 (-1) = 4294967295#32 from rfl]
  bv_omega
theorem xbg_sx {op : Nat} (h : op < 256) : (BitVec.ofNat 32 op).signExtend 64 = BitVec.ofInt 64 (op : Int) := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false, BitVec.ofInt_natCast]
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega

/-- The model, split before the tail (a direct `rfl` on the `jexec`s overflows the kernel). -/
theorem vsarith_bg_m (op : Nat) (d : Int) (br : Option (Nat × Nat)) : Jit.genBinopGeneric op d br = (do
    Jit.LI 7 op
    Jit.loadStack 6 (d - 2)
    Jit.loadStack 2 (d - 1)
    Jit.callHelper 0
    xbgTail op d br) := by
  cases br <;> rfl

variable [SafeJIT.Holds li_spec.Stmt] [SafeJIT.Holds load_stack_spec.Stmt] [SafeJIT.Holds call_helper_spec.Stmt]

set_option maxHeartbeats 16000000 in
spec_holds gen_binop_generic_spec := by
  have hm : Jit.jexec (Jit.genBinopGeneric op d br) e.i s =
      Jit.jexec (xbgTail op d br) e.i (Jit.jexec (Jit.callHelper 0) e.i (Jit.jexec (Jit.loadStack 2 (d - 1)) e.i
        (Jit.jexec (Jit.loadStack 6 (d - 2)) e.i (Jit.jexec (Jit.LI 7 op) e.i s).2).2).2).2 := by
    rw [vsarith_bg_m]; simp only [Jit.jexec_bind]
  unfold XGSpec XGSpecR
  rw [hm]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x410420#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hms := e.hms
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xbgCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  rw [hsp]
  ihave ⟨Hf, HW⟩ := xgW_push 7 (by omega) $$ HW
  ihave ⟨⟨%w7, P7⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w6, P6⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, P5⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, P4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, P1⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - BitVec.ofNat 64 (8 * 7) = sp - 56 by rfl, show sp - 56 + 8 = sp - 48 by bv_omega,
    show sp - 48 + 8 = sp - 40 by bv_omega, show sp - 40 + 8 = sp - 32 by bv_omega,
    show sp - 32 + 8 = sp - 24 by bv_omega, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega]
  -- push %r15; mov %esi,%r15d
  rw [ptsN_eq_bytes 8 (sp - 8) w1]
  xstep Hc with P1 writes (bytesOf 8 Gr[15]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  have e6 : gpr32 f 6 = BitVec.ofNat 32 op := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6] at hgpr
  -- push %r14; lea -2(%rdx),%r14d
  rw [ptsN_eq_bytes 8 (sp - 16) w2, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[14]!)
  all_goals try (xreg; done)
  all_goals try mside
  xstep Hc
  rw [xbg_lea h2] at hgpr
  -- push %r13; mov %r8d,%r13d; push %r12; mov %ecx,%r12d; push %rbp; mov %edx,%ebp
  rw [ptsN_eq_bytes 8 (sp - 24) w3, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P3 writes (bytesOf 8 Gr[13]!)
  all_goals try (xreg; done)
  all_goals try mside
  have e8 : gpr32 f 8 = Gr[8]!.setWidth 32 := by unfold gpr32; xreg
  xstep Hc
  rw [e8] at hgpr
  rw [ptsN_eq_bytes 8 (sp - 32) w4, show sp - 32 = sp - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P4 writes (bytesOf 8 Gr[12]!)
  all_goals try (xreg; done)
  all_goals try mside
  have e1 : gpr32 f 1 = Gr[1]!.setWidth 32 := by unfold gpr32; xreg
  xstep Hc
  rw [e1] at hgpr
  rw [ptsN_eq_bytes 8 (sp - 40) w5, show sp - 40 = sp - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P5 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; done)
  all_goals try mside
  have e2 : gpr32 f 2 = BitVec.ofInt 32 d := by unfold gpr32; xreg; exact h2
  xstep Hc
  rw [e2] at hgpr
  -- movslq %esi,%rdx; mov $7,%esi; push %rbx; mov %rdi,%rbx; sub $8,%rsp
  have e6' : gpr32 f 6 = BitVec.ofNat 32 op := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6', xbg_sx hop] at hgpr
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 48) w6, show sp - 48 = sp - 8 - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P6 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  xstep Hc
  xstep Hc
  have x4 : (f .GPR)[4]! = sp - 56 := by xreg; bv_omega
  have xR : XbgR e d (Gr[1]!.setWidth 32) (Gr[8]!.setWidth 32) (BitVec.ofNat 32 op) (f .GPR) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> xreg
    · exact h7
    all_goals exact BitVec.setWidth_setWidth_of_le _ (by decide)
  have x2 : (f .GPR)[2]! = BitVec.ofInt 64 (op : Int) := by xreg
  have x6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 7 := by xreg; rfl
  have x7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  rw [show sp - 8 - 8 - 8 - 8 - 8 - 8 = sp - 48 by bv_omega, show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega,
    show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega, show sp - 8 - 8 - 8 = sp - 24 by bv_omega,
    show sp - 8 - 8 = sp - 16 by bv_omega]
  ihave P1 := ptsN_of_bytes $$ P1
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P4 := ptsN_of_bytes $$ P4
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P6 := ptsN_of_bytes $$ P6
  clear hgpr hzf hsf hpf hcf hof e1 e2 e6 e6' e8
  generalize hG1 : f .GPR = G1 at *
  -- call LI
  rw [show n - 7 = n - 8 + 1 by omega]
  iapply (xbg_cs (e := e) (Φ := Φ) (E := E) (k := n - 8) (s := s) (m := Jit.LI 7 op) (r := noRes)
    (a := 0x410448#64) (t := 0x40c7b0#64) (c := sp - 56) (by simp [xbgCS]) hcfg hrip (by rw [hG1, x4]) (by bv_omega)
    (fun f' hc' hr' hg' => li_g (by
      refine ⟨hc', hr', ?_, ?_⟩ <;> rw [hg', hG1] <;> simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      · bv_omega
      · exact x7) (by omega)
      (by rw [hg', hG1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact x6)
      (by rw [hg', hG1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact x2)
      (by decide) (by omega) (by omega) (by omega))) $$ Hc HP HW
  iintro %f %⟨hc2, hr2, h42, hk2⟩ HW
  have xR2 := xbgR_ret hk2 (hG1 ▸ xR)
  clear hk2 xR x2 x6 x7 hcfg hrip
  have hms := e.hms
  have hs1l := (Jit.jgr_LI 7 op).h e.i s
  generalize hs1 : (Jit.jexec (Jit.LI 7 op) e.i s).2 = s1 at *
  have e14 : gpr32 f 14 = BitVec.ofInt 32 (d - 2) := by unfold gpr32; exact xR2.r14
  generalize hG2 : f .GPR = G2 at *
  -- mov %r14d,%edx; mov $6,%esi; mov %rbx,%rdi; call load_stack
  have hcfg := hc2
  have hrip : f .RIP = 0x41044d#64 := hr2
  clear hc2 hr2
  xstep Hc
  rw [e14] at hgpr
  xstep Hc
  xstep Hc
  have yR : XbgR e d (Gr[1]!.setWidth 32) (Gr[8]!.setWidth 32) (BitVec.ofNat 32 op) (f .GPR) := by
    rw [hgpr]; exact xbgR_set (by decide) (xbgR_set (by decide) (xbgR_set (by decide) xR2))
  have y4 : (f .GPR)[4]! = sp - 56 := by xreg; exact h42
  have y7 : (f .GPR)[7]! = e.j := by xreg; rw [← hG2]; exact (hG2 ▸ xR2).r3
  have y6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 6 := by xreg; rfl
  have y2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 (d - 2) := by
    xreg; exact BitVec.setWidth_setWidth_of_le _ (by decide)
  clear hgpr hzf hsf hpf hcf hof e14 xR2 h42
  generalize hG3 : f .GPR = G3 at *
  iapply (xbg_cs (e := e) (Φ := Φ) (E := E) (k := n - 8) (s := s1) (m := Jit.loadStack 6 (d - 2)) (r := noRes)
    (a := 0x410458#64) (t := 0x40ea70#64) (c := sp - 56) (by simp [xbgCS]) hcfg hrip (by rw [hG3, y4]) (by bv_omega)
    (fun f' hc' hr' hg' => load_stack_spec (by
      refine ⟨hc', hr', ?_, ?_⟩ <;> rw [hg', hG3] <;> simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      · bv_omega
      · exact y7) (by omega)
      (by rw [hg', hG3]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact y6)
      (by rw [hg', hG3]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact y2)
      (by decide) (by omega) (by omega) (fun _ _ => by omega) (by omega))) $$ Hc HP HW
  iintro %f %⟨hc3, hr3, h43, hk3⟩ HW
  have xR3 := xbgR_ret hk3 (hG3 ▸ yR)
  clear hk3 yR y2 y6 y7 hcfg hrip
  have hs2l := (Jit.jgr_loadStack 6 (d - 2)).h e.i s1
  generalize hs2 : (Jit.jexec (Jit.loadStack 6 (d - 2)) e.i s1).2 = s2 at *
  generalize hG4 : f .GPR = G4 at *
  -- mov $2,%esi; mov %rbx,%rdi; lea -1(%rbp),%edx; call load_stack
  have hcfg := hc3
  have hrip : f .RIP = 0x41045d#64 := hr3
  clear hc3 hr3
  xstep Hc
  xstep Hc
  xstep Hc
  have yR : XbgR e d (Gr[1]!.setWidth 32) (Gr[8]!.setWidth 32) (BitVec.ofNat 32 op) (f .GPR) := by
    rw [hgpr]; exact xbgR_set (by decide) (xbgR_set (by decide) (xbgR_set (by decide) xR3))
  have y4 : (f .GPR)[4]! = sp - 56 := by xreg; exact h43
  have y7 : (f .GPR)[7]! = e.j := by xreg; exact xR3.r3
  have y6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 2 := by xreg; rfl
  have y2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 (d - 1) := by
    xreg
    have := xbg_lea1 xR3.r5
    rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq]
    exact this
  clear hgpr hzf hsf hpf hcf hof xR3 h43
  generalize hG5 : f .GPR = G5 at *
  iapply (xbg_cs (e := e) (Φ := Φ) (E := E) (k := n - 8) (s := s2) (m := Jit.loadStack 2 (d - 1)) (r := noRes)
    (a := 0x410468#64) (t := 0x40ea70#64) (c := sp - 56) (by simp [xbgCS]) hcfg hrip (by rw [hG5, y4]) (by bv_omega)
    (fun f' hc' hr' hg' => load_stack_spec (by
      refine ⟨hc', hr', ?_, ?_⟩ <;> rw [hg', hG5] <;> simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      · bv_omega
      · exact y7) (by omega)
      (by rw [hg', hG5]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact y6)
      (by rw [hg', hG5]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact y2)
      (by decide) (by omega) (by omega) (fun _ _ => by omega) (by omega))) $$ Hc HP HW
  iintro %f %⟨hc4, hr4, h44, hk4⟩ HW
  have xR4 := xbgR_ret hk4 (hG5 ▸ yR)
  clear hk4 yR y2 y6 y7 hcfg hrip
  have hs3l := (Jit.jgr_loadStack 2 (d - 1)).h e.i s2
  generalize hs3 : (Jit.jexec (Jit.loadStack 2 (d - 1)) e.i s2).2 = s3 at *
  generalize hG6 : f .GPR = G6 at *
  -- xor %esi,%esi; mov %rbx,%rdi; call call_helper
  have hcfg := hc4
  have hrip : f .RIP = 0x41046d#64 := hr4
  clear hc4 hr4
  xstep Hc
  clear hzf hsf hpf hcf hof
  xstep Hc
  have yR : XbgR e d (Gr[1]!.setWidth 32) (Gr[8]!.setWidth 32) (BitVec.ofNat 32 op) (f .GPR) := by
    rw [hgpr]; exact xbgR_set (by decide) (xbgR_set (by decide) xR4)
  have y4 : (f .GPR)[4]! = sp - 56 := by xreg; exact h44
  have y7 : (f .GPR)[7]! = e.j := by xreg; exact xR4.r3
  have y6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by xreg; rfl
  clear hgpr xR4 h44
  generalize hG7 : f .GPR = G7 at *
  iapply (xbg_cs (e := e) (Φ := Φ) (E := E) (k := n - 8) (s := s3) (m := Jit.callHelper 0) (r := noRes)
    (a := 0x410472#64) (t := 0x40ccb0#64) (c := sp - 56) (by simp [xbgCS]) hcfg hrip (by rw [hG7, y4]) (by bv_omega)
    (fun f' hc' hr' hg' => call_helper_spec (by
      refine ⟨hc', hr', ?_, ?_⟩ <;> rw [hg', hG7] <;> simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      · bv_omega
      · exact y7) (by omega)
      (by rw [hg', hG7]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact y6)
      (by decide) (by omega))) $$ Hc HP HW
  iintro %f %⟨hc5, hr5, h45, hk5⟩ HW
  have xR5 := xbgR_ret hk5 (hG7 ▸ yR)
  clear hk5 yR y6 y7 hcfg hrip
  have hs4l := (Jit.jgr_callHelper 0).h e.i s3
  generalize hs4 : (Jit.jexec (Jit.callHelper 0) e.i s3).2 = s4 at *
  rw [show n - 8 + 1 = n - 7 by omega]
  iapply (xbg_tail (n := n) (s := s4) (by omega) hc5 hr5 h45 hsp hal (hsp ▸ hn8) hG xR5 hbr hop hd0 hd hbr'
    (by omega) (by rw [hs4l.2, hs3l.2, hs2l.2, hs1l.2]; omega) hpm) $$ Hc HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk

end SafeJIT.X86.Sep
