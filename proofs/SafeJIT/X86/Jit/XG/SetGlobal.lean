import SafeJIT.X86.Jit.XG.SetGlobalSites
import SafeJIT.X86.Jit.Intf.XGenOps

/-! `gen_set_global` (`src/x86_64/jit.c`): proof of `gen_set_global_spec`, a call to the
generator `load_stack` (`xgspec_call`) followed by the inlined `emit_abs`
(`STORE_ABS globals + 8 g, T0`, sites in `SetGlobalSites`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds xrealloc_spec.Stmt] [SafeJIT.Holds load_stack_spec.Stmt]

set_option maxHeartbeats 32000000 in
spec_holds gen_set_global_spec := by
  have hm : Jit.jexec (Jit.genSetGlobal g d) e.i s =
      Jit.jexec (Jit.STORE_ABS (e.i.globals + BitVec.ofNat 64 (g * 8)) 11) e.i
        (Jit.jexec (Jit.loadStack 11 (d - 1)) e.i s).2 := rfl
  unfold XGSpec XGSpecR
  rw [hm]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40f4d0#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hms := e.hms
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans vsarith_sgCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  rw [hsp]
  rw [hsp] at hn8
  ihave ⟨Hf, HW⟩ := xgW_push 5 (by omega) $$ HW
  rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 from rfl, show n - 5 = n - 6 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%a1, S1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a2, S2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a3, S3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a4, S4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a5, S5⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 40 + 8 = sp - 32 by bv_omega, show sp - 32 + 8 = sp - 24 by bv_omega,
    show sp - 24 + 8 = sp - 16 by bv_omega, show sp - 16 + 8 = sp - 8 by bv_omega]
  -- push %r13
  rw [ptsN_eq_bytes 8 (sp - 8) a5]
  xstep Hc with S5 writes (bytesOf 8 Gr[13]!)
  all_goals try (simp only [hsp])
  all_goals try mside
  -- sub $1,%edx
  have e2 : gpr32 f 2 = BitVec.ofInt 32 d := by unfold gpr32; xreg; exact h2
  xstep Hc
  rw [e2] at hgpr
  -- push %r12
  rw [ptsN_eq_bytes 8 (sp - 16) a4, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with S4 writes (bytesOf 8 Gr[12]!)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try mside
  -- push %rbp
  rw [ptsN_eq_bytes 8 (sp - 24) a3, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with S3 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try mside
  -- movslq %esi,%rbp
  have e6 : gpr32 f 6 = BitVec.ofNat 32 g := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6, cs_sext_ofNat (by omega)] at hgpr
  -- mov $0xb,%esi
  xstep Hc
  -- push %rbx
  rw [ptsN_eq_bytes 8 (sp - 32) a2, show sp - 32 = sp - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with S2 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try mside
  -- mov %rdi,%rbx; lea 0x435320(,%rbp,8),%r13; sub $8,%rsp
  xstep Hc
  xstep Hc
  xstep Hc
  -- call load_stack
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) w0, show sp - 40 - 8 = sp - 8 - 8 - 8 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f4f5#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [show Gr[4]! - 8 - 8 - 8 - 8 - 8#64 - 8 = sp - 8 - 8 - 8 - 8 - 8 - 8 by rw [hsp]; rfl])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; rw [hsp]; bv_omega
  have hdm : BitVec.ofInt 32 (d - 1) = BitVec.ofInt 32 d - 1#32 := by
    apply BitVec.eq_of_toInt_eq
    simp only [BitVec.toInt_ofInt, BitVec.toInt_sub]
    simp [Int.bmod_def]; omega
  have hf3 : (f .GPR)[3]! = e.j := by xreg; exact h7
  have hf12 : (f .GPR)[12]! = Gr[12]! := by xreg
  have hf14 : (f .GPR)[14]! = Gr[14]! := by xreg
  have hf15 : (f .GPR)[15]! = Gr[15]! := by xreg
  have hf13 : (f .GPR)[13]! = 0x435320#64 + BitVec.ofNat 64 (g * 8) := by
    xreg
    rw [BitVec.add_comm, show ∀ x : BitVec 64, x <<< 3#2 = x <<< 3 from fun _ => rfl]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hcl : XGC e f &load_stack#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h7⟩
  ihave HS := load_stack_spec (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f) (s := s) (rd := 11) (k := d - 1)
    hcl (by omega) (by xreg; rfl) (by xreg; rw [hdm]; generalize BitVec.ofInt 32 d - 1#32 = x; bv_omega)
    (by decide) (by omega) (by omega) (fun _ _ => by omega) (by omega)
  rw [show sp - 8 - 8 - 8 - 8 - 8 - 8 = sp - 40 - 8 by bv_omega, show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega,
    show sp - 8 - 8 - 8 = sp - 24 by bv_omega, show sp - 8 - 8 = sp - 16 by bv_omega]
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have v4 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; bv_omega
  have v3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide), hf3]
  have v12 : (f2 .GPR)[12]! = Gr[12]! := by rw [hk2 12 (by decide), hf12]
  have v13 : (f2 .GPR)[13]! = 0x435320#64 + BitVec.ofNat 64 (g * 8) := by rw [hk2 13 (by decide), hf13]
  have v14 : (f2 .GPR)[14]! = Gr[14]! := by rw [hk2 14 (by decide), hf14]
  have v15 : (f2 .GPR)[15]! = Gr[15]! := by rw [hk2 15 (by decide), hf15]
  clear hgpr hcfg hrip hcl hk2 hf3 hf12 hf13 hf14 hf15 h42
  subst hra1
  generalize hs1 : (Jit.jexec (Jit.loadStack 11 (d - 1)) e.i s).2 = s1 at *
  have hl1 : s1.buf.length + 10 + 128 < 2 ^ 29 := by
    have := xg_loadStack_len 11 (d - 1) e.i s; rw [hs1] at this; omega
  rw [show n - 6 + 1 = n - 5 by omega]
  generalize hV : f2 .GPR = V at *
  iapply vsarith_sg1 (s := s1) (V := V) (by omega) hcfg2 hrip2 (by rw [hV]; exact v4) (by rw [hV]; exact v3)
    (fun _ _ _ _ => by rw [hV]) (by omega) $$ Hc HP HW
  iintro %f1 %⟨hcfg, hrip, h4, h3, hV1⟩ HW
  iapply vsarith_sg2 (s := { s1 with buf := s1.buf ++ [0x4c#8] }) (V := V) (by omega) hcfg hrip h4 h3 hV1
    (by simp; omega) $$ Hc HP HW
  clear hcfg hrip h4 h3 hV1
  iintro %f2 %⟨hcfg, hrip, h4, h3, hV1⟩ HW
  iapply vsarith_sg3 (s := { s1 with buf := s1.buf ++ [0x4c#8] ++ [0x89#8] }) (V := V) (by omega) hcfg hrip h4 h3 hV1
    (by simp; omega) $$ Hc HP HW
  clear hcfg hrip h4 h3 hV1
  iintro %f3 %⟨hcfg, hrip, h4, h3, hV1⟩ HW
  iapply vsarith_sg4 (s := { s1 with buf := s1.buf ++ [0x4c#8] ++ [0x89#8] ++ [0x1c#8] }) (V := V) (by omega)
    hcfg hrip h4 h3 hV1 (by simp; omega) $$ Hc HP HW
  clear hcfg hrip h4 h3 hV1
  iintro %f4 %hL HW
  iapply vsarith_sgL (m := n - 5) (by omega) 4 0
    { s1 with buf := s1.buf ++ [0x4c#8] ++ [0x89#8] ++ [0x1c#8] ++ [0x25#8] } f4 (by omega) hL (by simp; omega)
    $$ Hc HP HW
  clear hL
  iintro %f %⟨hcfg, hrip, h45, h35, -, hV5⟩ HW
  simp only [show ¬ (4 < 4) from by decide, if_false] at hrip
  have d14 : (f .GPR)[14]! = Gr[14]! := by
    rw [hV5 14 (by decide) (by decide) (by decide) (by decide)]; exact v14
  have d15 : (f .GPR)[15]! = Gr[15]! := by
    rw [hV5 15 (by decide) (by decide) (by decide) (by decide)]; exact v15
  clear hV5
  generalize hG5 : f .GPR = G5 at *
  -- add $8,%rsp
  xstep Hc
  -- pop %rbx
  xstep Hc with S2 (v := Gr[3]!)
  all_goals try (rw [h45, show sp - 40 + 8#64 = sp - 32 by bv_omega])
  all_goals try mside
  -- pop %rbp
  xstep Hc with S3 (v := Gr[5]!)
  all_goals try (rw [h45, show sp - 40 + 8#64 + 8 = sp - 24 by bv_omega])
  all_goals try mside
  -- pop %r12
  xstep Hc with S4 (v := Gr[12]!)
  all_goals try (rw [h45, show sp - 40 + 8#64 + 8 + 8 = sp - 16 by bv_omega])
  all_goals try mside
  -- pop %r13
  xstep Hc with S5 (v := Gr[13]!)
  all_goals try (rw [h45, show sp - 40 + 8#64 + 8 + 8 + 8 = sp - 8 by bv_omega])
  all_goals try mside
  -- ret
  xstep Hc with Hr (v := ra)
  all_goals try (rw [h45, show sp - 40 + 8#64 + 8 + 8 + 8 + 8 = sp by bv_omega])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, by xreg; rw [h45]; bv_omega, ?_⟩
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals xreg
    · exact d14
    · exact d15
  have hflat : (Jit.jexec (Jit.STORE_ABS (e.i.globals + BitVec.ofNat 64 (g * 8)) 11) e.i s1).2 =
      { s1 with buf := s1.buf ++ [0x4c#8] ++ [0x89#8] ++ [0x1c#8] ++ [0x25#8] ++ vsarith_gBs V[13]! 0 } := by
    rw [Jit.STORE_ABS, Jit.jexec_emitAbs, vsarith_gBs_le32, v13, e.hglobals]
    simp only [Jit.emitAbsB, List.append_assoc]
    rfl
  iapply Hk $$ %f %hret [HW S1 S2 S3 S4 S5] Hr
  isplitr
  · ipureintro; trivial
  iapply (xgW_pop (e := e) 5 (by omega) (by omega))
  rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 from rfl]
  isplitl [S1 S2 S3 S4 S5]
  · ihave P2 := ptsN_of_bytes $$ S2
    ihave P3 := ptsN_of_bytes $$ S3
    ihave P4 := ptsN_of_bytes $$ S4
    ihave P5 := ptsN_of_bytes $$ S5
    iapply slots_succ.2
    isplitl [S1]
    · iexists _; iexact S1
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

end SafeJIT.X86.Sep
