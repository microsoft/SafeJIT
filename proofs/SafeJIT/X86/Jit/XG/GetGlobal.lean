import SafeJIT.X86.Jit.XG.GetGlobalSites
import SafeJIT.X86.Jit.Intf.XGenOps

/-! `gen_get_global` (`src/x86_64/jit.c`): proof of `gen_get_global_spec`, the inlined
`emit_abs` (`LOAD_ABS T0, globals + 8 g`, sites in `GetGlobalSites`) followed by a tail call
(`jmp`) to `store_stack` (`xgspec_tail`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds xrealloc_spec.Stmt] [SafeJIT.Holds store_stack_spec.Stmt]

set_option maxHeartbeats 32000000 in
spec_holds gen_get_global_spec := by
  have hm : Jit.jexec (Jit.genGetGlobal g d) e.i s =
      Jit.jexec (Jit.storeStack 11 d 0) e.i
        (Jit.jexec (Jit.LOAD_ABS 11 (e.i.globals + BitVec.ofNat 64 (g * 8))) e.i s).2 := rfl
  unfold XGSpec XGSpecR
  rw [hm]
  generalize hs1 : (Jit.jexec (Jit.LOAD_ABS 11 (e.i.globals + BitVec.ofNat 64 (g * 8))) e.i s).2 = s1
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40d760#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans vsarith_ggCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  rw [hsp]
  rw [hsp] at hn8
  ihave ⟨Hf, HW⟩ := xgW_push 5 (by omega) $$ HW
  rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 from rfl]
  ihave ⟨⟨%a1, S1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a2, S2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a3, S3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a4, S4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a5, S5⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 40 + 8 = sp - 8 - 8 - 8 - 8 by bv_omega,
    show sp - 8 - 8 - 8 - 8 + 8 = sp - 8 - 8 - 8 by bv_omega,
    show sp - 8 - 8 - 8 + 8 = sp - 8 - 8 by bv_omega,
    show sp - 8 - 8 + 8 = sp - 8 by bv_omega]
  -- push %r14
  rw [ptsN_eq_bytes 8 (sp - 8) a5]
  xstep Hc with S5 writes (bytesOf 8 Gr[14]!)
  all_goals try (simp only [hsp])
  all_goals try mside
  -- movslq %esi,%rsi
  have e6 : gpr32 f 6 = BitVec.ofNat 32 g := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6, cs_sext_ofNat (by omega)] at hgpr
  -- push %r13
  rw [ptsN_eq_bytes 8 (sp - 8 - 8) a4]
  xstep Hc with S4 writes (bytesOf 8 Gr[13]!)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try mside
  -- lea 0x435320(,%rsi,8),%r14
  xstep Hc
  -- push %r12
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8) a3]
  xstep Hc with S3 writes (bytesOf 8 Gr[12]!)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try mside
  -- mov %edx,%r12d
  have e2 : gpr32 f 2 = BitVec.ofInt 32 d := by unfold gpr32; xreg; exact h2
  xstep Hc
  rw [e2] at hgpr
  -- push %rbp
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8 - 8) a2]
  xstep Hc with S2 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try mside
  -- push %rbx
  rw [ptsN_eq_bytes 8 (sp - 40) a1, show sp - 40 = sp - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with S1 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try mside
  -- mov %rdi,%rbx
  xstep Hc
  rw [show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega, show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega,
    show sp - 8 - 8 - 8 = sp - 24 by bv_omega, show sp - 8 - 8 = sp - 16 by bv_omega]
  have c4 : (f .GPR)[4]! = sp - 40 := by xreg; rw [hsp]; bv_omega
  have c3 : (f .GPR)[3]! = e.j := by xreg; exact h7
  have c7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  have c12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofInt 32 d := by
    xreg; generalize BitVec.ofInt 32 d = x; bv_omega
  have c13 : (f .GPR)[13]! = Gr[13]! := by xreg
  have c15 : (f .GPR)[15]! = Gr[15]! := by xreg
  have c14 : (f .GPR)[14]! = 0x435320#64 + BitVec.ofNat 64 (g * 8) := by
    xreg
    rw [BitVec.add_comm, show ∀ x : BitVec 64, x <<< 3#2 = x <<< 3 from fun _ => rfl]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  clear e6 e2
  generalize hV : f .GPR = V at *
  clear hgpr
  iapply vsarith_gg1 (s := s) (V := V) (by omega) hcfg hrip (by rw [hV]; exact c4) (by rw [hV]; exact c3)
    (by rw [hV]; exact c7) (fun _ _ _ _ => by rw [hV]) (by omega) $$ Hc HP HW
  clear hcfg hrip
  iintro %f1 %⟨hcfg, hrip, h4, h3, hV1⟩ HW
  iapply vsarith_gg2 (s := { s with buf := s.buf ++ [0x4c#8] }) (V := V) (by omega) hcfg hrip h4 h3 hV1
    (by simp; omega) $$ Hc HP HW
  clear hcfg hrip h4 h3 hV1
  iintro %f2 %⟨hcfg, hrip, h4, h3, hV1⟩ HW
  iapply vsarith_gg3 (s := { s with buf := s.buf ++ [0x4c#8] ++ [0x8b#8] }) (V := V) (by omega) hcfg hrip h4 h3 hV1
    (by simp; omega) $$ Hc HP HW
  clear hcfg hrip h4 h3 hV1
  iintro %f3 %⟨hcfg, hrip, h4, h3, hV1⟩ HW
  iapply vsarith_gg4 (s := { s with buf := s.buf ++ [0x4c#8] ++ [0x8b#8] ++ [0x1c#8] }) (V := V) (by omega)
    hcfg hrip h4 h3 hV1 (by simp; omega) $$ Hc HP HW
  clear hcfg hrip h4 h3 hV1
  iintro %f4 %hL HW
  iapply vsarith_ggL (m := n - 5) (by omega) 4 0
    { s with buf := s.buf ++ [0x4c#8] ++ [0x8b#8] ++ [0x1c#8] ++ [0x25#8] } f4 (by omega) hL (by simp; omega)
    $$ Hc HP HW
  clear hL
  iintro %f %⟨hcfg, hrip, h45, h35, -, hV5⟩ HW
  simp only [show ¬ (4 < 4) from by decide, if_false] at hrip
  have d12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofInt 32 d := by
    rw [hV5 12 (by decide) (by decide) (by decide) (by decide)]; exact c12
  have d15 : (f .GPR)[15]! = Gr[15]! := by
    rw [hV5 15 (by decide) (by decide) (by decide) (by decide)]; exact c15
  clear hV5
  generalize hG5 : f .GPR = G5 at *
  -- mov %r12d,%edx; mov %rbx,%rdi; xor %ecx,%ecx
  have g12 : gpr32 f 12 = BitVec.ofInt 32 d := by unfold gpr32; rw [hG5]; exact d12
  xstep Hc
  rw [g12] at hgpr
  xstep Hc
  xstep Hc
  -- pop %rbx
  xstep Hc with S1 (v := Gr[3]!)
  all_goals try (rw [h45])
  all_goals try mside
  -- mov $0xb,%esi
  xstep Hc
  -- pop %rbp
  xstep Hc with S2 (v := Gr[5]!)
  all_goals try (rw [h45, show sp - 40 + 8 = sp - 32 by bv_omega])
  all_goals try mside
  -- pop %r12
  xstep Hc with S3 (v := Gr[12]!)
  all_goals try (rw [h45, show sp - 40 + 8 + 8 = sp - 24 by bv_omega])
  all_goals try mside
  -- pop %r13
  xstep Hc with S4 (v := Gr[13]!)
  all_goals try (rw [h45, show sp - 40 + 8 + 8 + 8 = sp - 16 by bv_omega])
  all_goals try mside
  -- pop %r14
  xstep Hc with S5 (v := Gr[14]!)
  all_goals try (rw [h45, show sp - 40 + 8 + 8 + 8 + 8 = sp - 8 by bv_omega])
  all_goals try mside
  -- jmp store_stack
  xstep Hc
  have hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals xreg
    exact d15
  have hsp4 : (f .GPR)[4]! = Gr[4]! := by xreg; rw [h45, ← hsp]; bv_omega
  have r6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 11 := by xreg; rfl
  have r2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d := by
    xreg; generalize BitVec.ofInt 32 d = x; bv_omega
  have r1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0 := by xreg; first | rfl | bv_decide
  have hcs' : XGC e f &store_stack#64 := ⟨hcfg, hrip, by rw [hsp4, hsp]; exact hal, by xreg; exact h35⟩
  have hflat : s1 = { s with buf := s.buf ++ [0x4c#8] ++ [0x8b#8] ++ [0x1c#8] ++ [0x25#8] ++ vsarith_gBs V[14]! 0 } := by
    rw [← hs1, Jit.LOAD_ABS, Jit.jexec_emitAbs, vsarith_gBs_le32, c14, e.hglobals]
    simp only [Jit.emitAbsB, List.append_assoc]
    rfl
  have hl1 : s1.buf.length + 128 < 2 ^ 29 := by rw [hflat]; simp [vsarith_gBs]; omega
  ihave HW := xgW_pop (e := e) (sp := sp) (n := n) (s := s1) 5 (by omega) (by omega) $$ [HW S1 S2 S3 S4 S5]
  · rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 from rfl]
    isplitl [S1 S2 S3 S4 S5]
    · ihave P1 := ptsN_of_bytes $$ S1
      ihave P2 := ptsN_of_bytes $$ S2
      ihave P3 := ptsN_of_bytes $$ S3
      ihave P4 := ptsN_of_bytes $$ S4
      ihave P5 := ptsN_of_bytes $$ S5
      iapply slots_succ.2
      isplitl [P1]
      · iexists _; iexact P1
      rw [show sp - 40 + 8 = sp - 32 by bv_omega]
      iapply slots_succ.2
      isplitl [P2]
      · iexists _; iexact P2
      rw [show sp - 32 + 8 = sp - 24 by bv_omega]
      iapply slots_succ.2
      isplitl [P3]
      · iexists _; iexact P3
      rw [show sp - 24 + 8 = sp - 16 by bv_omega]
      iapply slots_succ.2
      isplitl [P4]
      · iexists _; iexact P4
      rw [show sp - 16 + 8 = sp - 8 by bv_omega]
      iapply slots_succ.2
      isplitl [P5]
      · iexists _; iexact P5
      iapply slots_zero
    · rw [hflat]; iexact HW
  have T := xgspec_tail (e := e) (Φ := Φ) (E := E) (n := n) (s := s1) (G0 := Gr) (m := Jit.storeStack 11 d 0)
    (r := noRes) (ra := ra) (dq' := dq) (pm' := pm)
    (R := fun f' => iprop(⌜noRes (Jit.jexec (Jit.storeStack 11 d 0) e.i s1).1 f'⌝ ∗
      xgW e n sp (Jit.jexec (Jit.storeStack 11 d 0) e.i s1).2)) hsp4 hcs hpm
  rw [hsp] at T
  ihave HS := store_stack_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f) (s := s1) (rs := 11) (k := d) (t := 0)
    hcs' hn r6 r2 r1 (by decide) hd0 hd (by decide) hl1
  iapply T $$ HS HP HW Hr Hk
  iintro %f' %_ HW
  isplitr
  · ipureintro; trivial
  iexact HW

end SafeJIT.X86.Sep
