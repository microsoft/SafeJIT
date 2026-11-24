import SafeJIT.X86.Jit.XG.RetPatch
import SafeJIT.X86.Jit.Intf.XGenOps

/-! `gen_return` (`src/x86_64/jit.c`): proof of `gen_return_spec`. `load_stack`, the `emit`s of the
store and the `xor`, then the inlined `jump_back(j, j->epilogue)`: `branch_fwd` (`RetPut`,
`RetZero`) and `patch_to` (`RetPatch`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- Read `j->epilogue` from `xgW`. -/
theorem xgr_ep {e : XGEnv} {n : Nat} {c : Addr} {s : Jit.JS} :
    xgW e n c s ⊢ ⌜s.epilogue ≤ s.buf.length⌝ ∗
      ptsN (e.j + 52#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.epilogue) ∗
      (ptsN (e.j + 52#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.epilogue) -∗ xgW e n c s) := by
  unfold xgW xgR xjSt xjDE
  iintro ⟨%h8, Hs, Hos, ⟨%hf, Hb, Hpm, Hfx, ⟨Hde, Hep⟩, Hg, Ht, Hfl⟩, Hfp, Hl, Hfb, Hv, %hx⟩
  isplitr
  · ipureintro; exact hx.2.2.2.2.2.2.2.2.1
  iframe Hep
  iintro Hep
  iframe Hs Hos Hb Hpm Hfx Hde Hep Hg Ht Hfl Hfp Hl Hfb Hv
  isplitr
  · ipureintro; exact h8
  isplitr
  · ipureintro; exact hf
  ipureintro; exact hx

/-- The three callee-saved registers `gen_return` saves (`rbx` lowest). -/
abbrev xgrFr (Gr : Vector (BitVec 64) 16) (sp : Addr) : IP := iprop(
  ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! ∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! ∗
  ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]!)

set_option maxHeartbeats 32000000 in
/-- From `0x40f247`: restore and return. -/
theorem xgr_epi {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {sF : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm}
    (hn : 3 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40f247#64) (h4 : (f .GPR)[4]! = sp - 24)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat)
    (h13 : (f .GPR)[13]! = Gr[13]!) (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!)
    (hpm : pm.r = true) :
    ⊢ codeAt 0x40f190#64 xgrCode -∗ xgW e (n - 3) (sp - 24) sF -∗ xgrFr Gr sp -∗
      bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp sF)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HW ⟨P3, P5, P12⟩ Hr Hk
  generalize hG : f .GPR = G0 at *
  have a1 : sp - 24 + 8 = sp - 16 := by bv_omega
  have a2 : sp - 16 + 8 = sp - 8 := by bv_omega
  have a3 : sp - 8 + 8 = sp := by bv_omega
  have a1' : sp - 24 + 8#64 = sp - 16 := a1
  have a2' : sp - 16 + 8#64 = sp - 8 := a2
  have a3' : sp - 8 + 8#64 = sp := a3
  rw [ptsN_eq_bytes 8 (sp - 24) Gr[3]!]
  xstep Hc with P3 (v := Gr[3]!)
  all_goals try (rw [h4])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 16) Gr[5]!]
  xstep Hc with P5 (v := Gr[5]!)
  all_goals try (first | simp only [h4, a1, a1'] | (xreg; simp only [h4, a1, a1']))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 8) Gr[12]!]
  xstep Hc with P12 (v := Gr[12]!)
  all_goals try (first | simp only [h4, a1, a1', a2, a2'] | (xreg; simp only [h4, a1, a1', a2, a2']))
  all_goals try mside
  have h4e : (f .GPR)[4]! = sp := by xreg; simp only [h4, a1, a1', a2, a2', a3, a3']
  have hke : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    · exact h13
    · exact h14
    · exact h15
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
  iapply Hk $$ %f %hret [HW P3 P5 P12] Hr
  isplitr
  · ipureintro; trivial
  iapply (xgW_pop (e := e) 3 (by omega) (by omega))
  rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 from rfl]
  iframe HW
  iapply slots_succ.2
  isplitl [P3]
  · iexists _; iexact P3
  rw [a1]
  iapply slots_succ.2
  isplitl [P5]
  · iexists _; iexact P5
  rw [a2]
  iapply slots_succ.2
  isplitl [P12]
  · iexists _; iexact P12
  iapply slots_zero


/-- The state after `patch_to(j, len - 4, ep)` from `s2` (after `branch_fwd`). -/
def xgrF (s2 : Jit.JS) (ep : Nat) : Jit.JS :=
  { s2 with buf := xgrPB s2.buf (s2.buf.length - 4) (Jit.relTo (s2.buf.length - 4) ep) 4 }

theorem xgr_a2 (L L3 : Nat) (h1 : 4 ≤ L) :
    BitVec.ofNat 32 L3 - BitVec.ofNat 32 L = Jit.relTo (L - 4) L3 := by
  unfold Jit.relTo
  have : ((L3 : Int) - (((L - 4 : Nat) : Int) + 4)) = (L3 : Int) - (L : Int) := by omega
  rw [this]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega

set_option maxHeartbeats 32000000 in
/-- From `0x40f221`: the operands of `patch_to`, the patch loop and the return. -/
theorem xgr_tail {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s2 : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {ep : Nat}
    (hn : 25 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40f221#64) (h4 : (f .GPR)[4]! = sp - 24)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 ep) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 (4 - 4))
    (h13 : (f .GPR)[13]! = Gr[13]!) (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!)
    (hpm : pm.r = true) (h4l : 4 ≤ s2.buf.length) (hep : ep < 2 ^ 29) :
    ⊢ codeAt 0x40f190#64 xgrCode -∗ xgW e (n - 3) (sp - 24) s2 -∗ xgrFr Gr sp -∗
      bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (xgrF s2 ep))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HW Fr Hr Hk
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hs, Hos, HB, Cl⟩ := q5p_open (n := n - 3) (by omega) $$ HW
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := q5p_open_buf $$ HB
  -- mov 0x10(%rbx),%eax
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s2.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s2.buf.length)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  -- sub %eax,%r12d
  have e0 : gpr32 f 0 = BitVec.ofNat 32 s2.buf.length := by simp only [gpr32]; xreg; simp
  have e12 : gpr32 f 12 = BitVec.ofNat 32 ep := by
    simp only [gpr32]; xreg; rw [h12]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [e0, e12] at hgpr
  -- sub $0x4,%eax
  have e0' : gpr32 f 0 = BitVec.ofNat 32 s2.buf.length := by simp only [gpr32]; xreg; simp
  xstep Hc
  rw [e0'] at hgpr
  -- cltq
  have e0'' : gpr32 f 0 = BitVec.ofNat 32 (s2.buf.length - 4) := by
    simp only [gpr32]; xreg
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  xstep Hc
  rw [e0''] at hgpr
  have q6 : gpr32 f 12 = Jit.relTo (s2.buf.length - 4) ep := by
    simp only [gpr32]; xreg; rw [← xgr_a2 _ _ h4l]; apply BitVec.eq_of_toNat_eq; simp
  have q0 : (f .GPR)[0]! = BitVec.ofNat 64 (s2.buf.length - 4 + 0) := by
    xreg
    rw [BitVec.signExtend_eq_setWidth_of_msb_false (by simp [BitVec.msb_eq_decide]; omega)]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have q5 : (f .GPR)[5]! = BitVec.ofNat 64 (8 * 0) := by xreg; exact h5
  have q3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have q4 : (f .GPR)[4]! = sp - 24 := by xreg; exact h4
  have q13 : (f .GPR)[13]! = Gr[13]! := by xreg; exact h13
  have q14 : (f .GPR)[14]! = Gr[14]! := by xreg; exact h14
  have q15 : (f .GPR)[15]! = Gr[15]! := by xreg; exact h15
  have hPL : xgrPL (f .GPR) (Jit.relTo (s2.buf.length - 4) ep) (s2.buf.length - 4) 0 f :=
    ⟨hcfg, by simpa using hrip, q5, q0, q6, fun _ _ => rfl⟩
  have hb3L : s2.buf.length - 4 + 4 ≤ s2.buf.length := by omega
  ihave ⟨%hle, Bc⟩ := q5p_gbuf_len $$ Bc
  have hP := xgr_ploop (E := E) (Φ := Φ) (b := b) hb3L hle q3 4 0 f rfl hPL
  rw [show xgrPB s2.buf (s2.buf.length - 4) (Jit.relTo (s2.buf.length - 4) ep) 0 = s2.buf from rfl] at hP
  iapply hP $$ Hc Hpb Bc
  iintro %f3 %⟨hcfg3, hrip3, -, -, -, hk3⟩ Hpb Bc
  have hLe : BitVec.ofNat 32 s2.buf.length = BitVec.ofNat 32
      (xgrPB s2.buf (s2.buf.length - 4) (Jit.relTo (s2.buf.length - 4) ep) 4).length := by
    rw [xgrPB_length]
  rw [hLe]
  ihave HB := q5p_close_buf (by rw [xgrPB_length]; exact hc1) (by rw [xgrPB_length]; exact hc2) $$
    Hpb Hlen Hcap Bc
  ihave HW := Cl $$ %_ %(by rw [xgrPB_length]; exact Nat.le_refl _) Hs Hos HB
  unfold xgrF
  iapply (xgr_epi (by omega) hcfg3 (by simpa using hrip3) (by rw [hk3 4 (by decide)]; exact q4) hsp
    (by omega) (by rw [hk3 13 (by decide)]; exact q13) (by rw [hk3 14 (by decide)]; exact q14)
    (by rw [hk3 15 (by decide)]; exact q15) hpm) $$ Hc HW Fr Hr Hk


theorem xgr_jexec_modify (g : Jit.JS → Jit.JS) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (modify g : Jit.JM Unit) i s = ((), g s) := rfl

/-- The state before `jump_back`. -/
abbrev xgrS3 (d : Int) (i : Jit.JIn) (s : Jit.JS) : Jit.JS :=
  (Jit.jexec (Jit.emit 0 0 0x31 0 false 0 0) i (Jit.jexec (Jit.emit 0 1 0x89 0 true 5 24) i
    (Jit.jexec (Jit.loadStack 0 (d - 1)) i s).2).2).2

theorem xgr_jexec (d : Int) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.genReturn d) i s =
      ((), xgrF { vsobj_ubP (xgrS3 d i s) 0xe9#8 with buf := (vsobj_ubP (xgrS3 d i s) 0xe9#8).buf ++ List.replicate 4 0#8 }
        (xgrS3 d i s).epilogue) := by
  simp only [Jit.genReturn, Jit.STORE, Jit.ALU, Jit.ALU_XOR, Jit.RAX, Jit.R_FRAME, Jit.RBP, Jit.F_RET,
    Jit.jexec_bind, Jit.jumpBack, Jit.jumpFwd]
  rw [show (6 <<< 3 ||| 1 : Nat) = 0x31 from rfl]
  unfold xgrS3
  generalize (Jit.jexec (Jit.emit 0 0 0x31 0 false 0 0) i (Jit.jexec (Jit.emit 0 1 0x89 0 true 5 24) i
    (Jit.jexec (Jit.loadStack 0 (d - 1)) i s).2).2).2 = s3
  simp only [Jit.jexec_get, Jit.jexec_bind]
  rw [Jit.jexec_branchFwdB]
  simp only [Jit.patchTo, xgr_jexec_modify]
  have hB : Jit.branchFwdB none = [0xe9#8] ++ List.replicate 4 0#8 := by decide
  simp only [hB, xgrF, xgrPB, vsobj_ubP, List.append_assoc, List.length_append, List.length_cons,
    List.length_nil, List.length_replicate, Nat.mul_zero, Nat.mul_one, Nat.add_zero]


variable [SafeJIT.Holds load_stack_spec.Stmt] [SafeJIT.Holds emit_os_spec.Stmt]
  [SafeJIT.Holds xrealloc_spec.Stmt]

set_option maxHeartbeats 64000000 in
spec_holds gen_return_spec := by
  unfold XGSpec XGSpecR
  rw [xgr_jexec]
  unfold xgrS3
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40f190#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hms := e.hms
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xgrCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  rw [hsp] at hn8
  rw [hsp]
  ihave ⟨Hf, HW⟩ := xgW_push 3 (by omega) $$ HW
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 by rfl, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega]
  -- push %r12
  rw [ptsN_eq_bytes 8 (sp - 8) w3]
  xstep Hc with P3 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  -- lea -0x1(%rsi),%edx; xor %esi,%esi
  xstep Hc
  have hdm : BitVec.ofInt 32 (d - 1) = BitVec.ofInt 32 d - 1#32 := by
    apply BitVec.eq_of_toInt_eq
    simp only [BitVec.toInt_ofInt, BitVec.toInt_sub]
    simp [Int.bmod_def]; omega
  have e5 : ∀ x : BitVec 64, x.setWidth 32 = BitVec.ofInt 32 d →
      BitVec.setWidth 64 (BitVec.setWidth 32 (x + 18446744073709551615#64)) = (BitVec.ofInt 32 (d - 1)).setWidth 64 := by
    intro x hx; rw [hdm, ← hx]; bv_omega
  rw [e5 _ h6] at hgpr
  xstep Hc
  -- push %rbp
  rw [ptsN_eq_bytes 8 (sp - 16) w2, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- push %rbx
  rw [ptsN_eq_bytes 8 (sp - 24) w1, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P1 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- mov %rdi,%rbx
  xstep Hc
  rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega] at hgpr
  rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega, show sp - 8 - 8 = sp - 16 by bv_omega]
  -- call load_stack
  rw [show n - 3 = n - 4 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 24 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f1a1#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (xreg; done)
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 24 - 8 := by xreg
  have hce : XGC e f &load_stack#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h7⟩
  ihave HS := load_stack_spec (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f) (s := s) (rd := 0)
    (k := d - 1) hce (by omega) (by xreg; rfl) (by xreg; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega)
    (by decide) (by omega) (by omega) (fun _ _ => by omega) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact h7
  have gk : ∀ i ∈ calleeSaved, i ≠ 3 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3'
    have hx : i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 2 := by simp [calleeSaved] at hi; omega
    rw [hk2 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  replace h42 : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; bv_omega
  clear hgpr hk2 hcfg hrip hce h4d
  subst hra1
  generalize hs1 : (Jit.jexec (Jit.loadStack 0 (d - 1)) e.i s).2 = s1 at *
  have hl1 : s1.buf.length ≤ s.buf.length + 10 := by
    have := xg_loadStack_len 0 (d - 1) e.i s; rw [hs1] at this; omega
  clear hs1
  generalize hG2 : f2 .GPR = G2 at *
  -- emit(j, 0, 1, MOV, RAX, true, RBP, 24)
  rw [show n - 4 + 1 = n - 5 + 2 by omega]
  ihave ⟨Hg, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 5 + 2 - 2 = n - 6 + 1 by omega]
  ihave ⟨⟨%v0, Q0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%v1, Q1⟩, Hg⟩ := slots_succ.1 $$ Hg
  ihave ⟨⟨%v2, Q2⟩, -⟩ := slots_succ.1 $$ Hg
  rw [show sp - 24 - BitVec.ofNat 64 (8 * 2) = sp - 40 by bv_omega, show sp - 40 - 8 = sp - 48 by bv_omega,
    show sp - 40 + 8 = sp - 32 by bv_omega]
  -- push $0x18
  rw [ptsN_eq_bytes 8 (sp - 32) v2, show sp - 32 = sp - 24 - 8 by bv_omega]
  xstep Hc with Q2 writes (bytesOf 8 (0x18 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  rw [h42] at hgpr
  -- mov $0x1,%r9d; xor %r8d,%r8d
  xstep Hc
  xstep Hc
  -- push $0x5
  rw [ptsN_eq_bytes 8 (sp - 40) v1, show sp - 40 = sp - 24 - 8 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 (5 : BitVec 64))
  all_goals try mside
  -- mov $0x89,%ecx; mov $0x1,%edx; xor %esi,%esi; mov %rbx,%rdi; call emit
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 48) v0, show sp - 48 = sp - 24 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40f1c2#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra2)
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f2 .GPR)[4]! = sp - 40 - 8 := by xreg; bv_omega
  have hce : XGC e f2 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (s := s1) (va := 5) (vd := 0x18)
    (pfx := 0) (w := 1) (opc := 0x89) (reg := 0) (rm := 5) (mem := true) (disp := 24) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega))
  ihave HM := M
  rw [show sp - 24 - 8 - 8 - 8 = sp - 40 - 8 by bv_omega,
    show sp - 24 - 8 - 8 = sp - 40 by bv_omega, show sp - 24 - 8 = sp - 32 by bv_omega]
  iapply (xgspecR_call (ra := ra2) h4d (by bv_omega)) $$ HM HP HW [Q1 Q2] Q0
  · unfold emitArgs
    rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
    ihave Q1 := ptsN_of_bytes $$ Q1
    ihave Q2 := ptsN_of_bytes $$ Q2
    iframe Q1 Q2
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Q1, Q2⟩ HW
  rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
  replace h43 : (f3 .GPR)[4]! = sp - 40 := by rw [h43]; bv_omega
  have q3 : (f3 .GPR)[3]! = e.j := by rw [hk3 3 (by decide)]; xreg; exact g3
  have qk : ∀ i ∈ calleeSaved, i ≠ 3 → (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi h3'
    have hx : i ≠ 4 ∧ i ≠ 9 ∧ i ≠ 8 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hk3 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi h3'
  clear hgpr hk3 hcfg hrip hce h4d M gk g3 h42
  subst hra2
  generalize hs2 : (Jit.jexec (Jit.emit 0 1 0x89 0 true 5 24) e.i s1).2 = s2 at *
  have hl2 : s2.buf.length ≤ s1.buf.length + 10 := by
    have := xg_emit_len 0 1 0x89 0 true 5 24 e.i s1; rw [← hs2]; exact this
  clear hs2
  generalize hG3 : f3 .GPR = G3 at *
  -- emit(j, 0, 0, XOR, 0, false, 0, 0)
  rw [show n - 6 + 1 = n - 7 + 2 by omega]
  ihave ⟨Hg, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 7 + 2 - 2 = n - 8 + 1 by omega]
  ihave ⟨⟨%u0, S0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%u1, S1⟩, Hg⟩ := slots_succ.1 $$ Hg
  ihave ⟨⟨%u2, S2⟩, -⟩ := slots_succ.1 $$ Hg
  rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show sp - 56 - 8 = sp - 64 by bv_omega,
    show sp - 56 + 8 = sp - 48 by bv_omega]
  -- push $0
  rw [ptsN_eq_bytes 8 (sp - 48) u2, show sp - 48 = sp - 40 - 8 by bv_omega]
  xstep Hc with S2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h43])
  all_goals try mside
  rw [h43] at hgpr
  -- xor %edx,%edx; xor %r9d,%r9d
  xstep Hc
  xstep Hc
  -- push $0
  rw [ptsN_eq_bytes 8 (sp - 56) u1, show sp - 56 = sp - 40 - 8 - 8 by bv_omega]
  xstep Hc with S1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try mside
  -- xor %r8d,%r8d; mov $0x31,%ecx; xor %esi,%esi; mov %rbx,%rdi; call emit
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 64) u0, show sp - 64 = sp - 40 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra4, hra4⟩ : ∃ v : BitVec 64, v = 0x40f1dd#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra4)
  all_goals try (subst hra4; mside)
  rw [bytesOf_qword ra4]
  have h4d : (f3 .GPR)[4]! = sp - 56 - 8 := by xreg; bv_omega
  have hce : XGC e f3 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact q3⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 8) (s := s2) (va := 0) (vd := 0)
    (pfx := 0) (w := 0) (opc := 0x31) (reg := 0) (rm := 0) (mem := false) (disp := 0) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega))
  ihave HM := M
  rw [show sp - 40 - 8 - 8 - 8 = sp - 56 - 8 by bv_omega,
    show sp - 40 - 8 - 8 = sp - 56 by bv_omega, show sp - 40 - 8 = sp - 48 by bv_omega]
  iapply (xgspecR_call (ra := ra4) h4d (by bv_omega)) $$ HM HP HW [S1 S2] S0
  · unfold emitArgs
    rw [h4d, show sp - 56 - 8 + 8#64 = sp - 56 by bv_omega, show sp - 56 - 8 + 16#64 = sp - 48 by bv_omega]
    ihave S1 := ptsN_of_bytes $$ S1
    ihave S2 := ptsN_of_bytes $$ S2
    iframe S1 S2
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ ⟨S1, S2⟩ HW
  rw [h4d, show sp - 56 - 8 + 8#64 = sp - 56 by bv_omega, show sp - 56 - 8 + 16#64 = sp - 48 by bv_omega]
  replace h44 : (f4 .GPR)[4]! = sp - 56 := by rw [h44]; bv_omega
  have t3 : (f4 .GPR)[3]! = e.j := by rw [hk4 3 (by decide)]; xreg; exact q3
  have tk : ∀ i ∈ calleeSaved, i ≠ 3 → (f4 .GPR)[i]! = Gr[i]! := by
    intro i hi h3'
    have hx : i ≠ 4 ∧ i ≠ 9 ∧ i ≠ 8 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hk4 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact qk i hi h3'
  clear hgpr hk4 hcfg hrip hce h4d M qk q3 h43
  subst hra4
  generalize hs3 : (Jit.jexec (Jit.emit 0 0 0x31 0 false 0 0) e.i s2).2 = s3 at *
  have hl3 : s3.buf.length ≤ s2.buf.length + 10 := by
    have := xg_emit_len 0 0 0x31 0 false 0 0 e.i s2; rw [← hs3]; exact this
  clear hs3
  generalize hG4 : f4 .GPR = G4 at *
  -- give back the four argument slots
  rw [show n - 8 + 1 = n - 3 - 4 by omega]
  ihave HW := xgW_pop (e := e) (sp := sp - 24) (n := n - 3) (s := s3) 4 (by omega) (by bv_omega) $$ [HW S1 S2 Q1 Q2]
  · rw [show sp - 24 - BitVec.ofNat 64 (8 * 4) = sp - 56 by bv_omega]
    iframe HW
    iapply slots_succ.2
    isplitl [S1]
    · iexists _; iexact S1
    rw [show sp - 56 + 8 = sp - 48 by bv_omega]
    iapply slots_succ.2
    isplitl [S2]
    · iexists _; iexact S2
    rw [show sp - 48 + 8 = sp - 40 by bv_omega]
    iapply slots_succ.2
    isplitl [Q1]
    · iexists _; iexact Q1
    rw [show sp - 40 + 8 = sp - 32 by bv_omega]
    iapply slots_succ.2
    isplitl [Q2]
    · iexists _; iexact Q2
    iapply slots_zero
  -- mov 0x34(%rbx),%r12d
  ihave ⟨%hep, Hep, Hcl⟩ := xgr_ep $$ HW
  rw [ptsN_eq_bytes 4 (e.j + 52#64) (BitVec.ofNat 32 s3.epilogue)]
  xstep Hc with Hep (v := BitVec.ofNat 32 s3.epilogue)
  all_goals try (first | rw [t3] | (xreg; rw [t3]))
  all_goals try pside
  ihave HW := Hcl $$ Hep
  have r12 : (f4 .GPR)[12]! = BitVec.ofNat 64 s3.epilogue := by
    xreg; apply BitVec.eq_of_toNat_eq; simp; omega
  have hks : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 →
      (f4 .GPR)[i]! = (Gr.set! 12 (BitVec.ofNat 64 s3.epilogue))[i]! := by
    intro i hi a b
    by_cases h12 : i = 12
    · subst h12; rw [r12]; simp (disch := decide) only [vector_set!_getElem!_self]
    · have hx : i ≠ 4 := by simp [calleeSaved] at hi; omega
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact tk i hi a
  ihave P1 := ptsN_of_bytes $$ P1
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P3 := ptsN_of_bytes $$ P3
  iapply (xgr_es (Gr := Gr.set! 12 (BitVec.ofNat 64 s3.epilogue)) (sp := sp) (s := s3) (n := n) hcfg hrip
    (by xreg; exact h44) (by xreg; exact t3) hks (by omega) (by omega)) $$ Hc HP HW
  iintro %f5 %⟨⟨hcfg5, hrip5, h45, h35, -, hk5⟩, h55⟩ HW
  have hZ : xgrZ (sp - 24) e.j (Gr.set! 12 (BitVec.ofNat 64 s3.epilogue)) 0 f5 := by
    unfold xgrZ xgrR
    exact ⟨⟨hcfg5, h45, h35, hk5 12 (by decide) (by decide) (by decide), hk5 13 (by decide) (by decide)
      (by decide), hk5 14 (by decide) (by decide) (by decide), hk5 15 (by decide) (by decide) (by decide)⟩,
      by rw [hrip5]; rfl, by rw [h55]⟩
  iapply (xgr_loopZ (e := e) (Φ := Φ) (E := E) (m := n - 3) (by omega) 4 0 (vsobj_ubP s3 0xe9#8) f5 rfl hZ
    (by simp only [vsobj_ubP, List.length_append, List.length_cons, List.length_nil]; omega)) $$ Hc HP HW
  iintro %f6 %hZ6 HW
  unfold xgrZ xgrR at hZ6
  obtain ⟨⟨hcfg6, h46, h36, h126, h136, h146, h156⟩, hrip6, h56⟩ := hZ6
  rw [if_neg (by decide)] at hrip6
  simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne] at h126 h136 h146 h156
  iapply (xgr_tail (Gr := Gr) (ep := s3.epilogue) (by omega) hcfg6 hrip6 h46 hsp hn8 h36 h126 h56
    h136 h146 h156 hpm (by simp only [vsobj_ubP, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate]; omega) (by omega)) $$ Hc HW [P1 P2 P3] Hr
  · unfold xgrFr
    isplitl [P1]
    · iexact P1
    isplitl [P2]
    · iexact P2
    iexact P3
  iexact Hk

end SafeJIT.X86.Sep
