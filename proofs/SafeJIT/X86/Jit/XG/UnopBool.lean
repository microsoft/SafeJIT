import SafeJIT.X86.Jit.XG.UnopBoolPut
import SafeJIT.X86.Jit.XG.Q5Len
import SafeJIT.X86.Jit.Intf.XGenOps

/-! `gen_unop_bool` (`src/x86_64/jit.c`): proof of `gen_unop_bool_spec`: calls to `load_stack`
and `guard_bool`, the four inlined `put8`s (`UnopBoolPut`), then a tail call to `store_stack`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

variable [SafeJIT.Holds load_stack_spec.Stmt] [SafeJIT.Holds guard_bool_spec.Stmt]
  [SafeJIT.Holds store_stack_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
spec_holds gen_unop_bool_spec := by
  have hm : Jit.jexec (Jit.genUnopBool d) e.i s =
      Jit.jexec (Jit.storeStack Jit.RAX (d - 1) Jit.AT_BOOL) e.i
        (xubP (xubP (xubP (xubP (Jit.jexec (Jit.guardBool Jit.RAX (d - 1)) e.i
          (Jit.jexec (Jit.loadStack Jit.RAX (d - 1)) e.i s).2).2 0x48#8) 0x83#8) 0xf0#8) 0x01#8) := rfl
  unfold XGSpec XGSpecR
  rw [hm]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40ede0#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hms := e.hms
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xubCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  rw [hsp]
  ihave ⟨Hf, HW⟩ := xgW_push 3 (by omega) $$ HW
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 by rfl, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega]
  -- push %rbp
  rw [ptsN_eq_bytes 8 (sp - 8) w3]
  xstep Hc with P3 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  -- lea -0x1(%rsi),%ebp
  xstep Hc
  have hdm : BitVec.ofInt 32 (d - 1) = BitVec.ofInt 32 d - 1#32 := by
    apply BitVec.eq_of_toInt_eq
    simp only [BitVec.toInt_ofInt, BitVec.toInt_sub]
    simp [Int.bmod_def]; omega
  have e5 : ∀ x : BitVec 64, x.setWidth 32 = BitVec.ofInt 32 d →
      BitVec.setWidth 64 (BitVec.setWidth 32 (x + 18446744073709551615#64)) = (BitVec.ofInt 32 (d - 1)).setWidth 64 := by
    intro x hx; rw [hdm, ← hx]; bv_omega
  rw [e5 _ h6] at hgpr
  -- xor %esi,%esi
  xstep Hc
  -- push %rbx
  rw [ptsN_eq_bytes 8 (sp - 16) w2, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- mov %ebp,%edx
  have e5' : gpr32 f 5 = BitVec.ofInt 32 (d - 1) := by
    unfold gpr32; xreg; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega
  xstep Hc
  rw [e5'] at hgpr
  -- mov %rdi,%rbx; sub $8,%rsp
  xstep Hc
  xstep Hc
  rw [show sp - 8 - 8 - 8#64 = sp - 24 by bv_omega] at hgpr
  -- call load_stack
  rw [show n - 3 = n - 4 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 24 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40edf5#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (xreg; done)
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 24 - 8 := by xreg
  have hce : XGC e f &load_stack#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h7⟩
  ihave HS := load_stack_spec (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f) (s := s) (rd := Jit.RAX)
    (k := d - 1) hce (by omega) (by xreg; rfl) (by xreg; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega)
    (by decide) (by omega) (by omega) (fun _ _ => by omega) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact h7
  have g5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 (d - 1) := by
    rw [hk2 5 (by decide)]; xreg; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega
  have gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5'
    have hx : i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 2 := by simp [calleeSaved] at hi; omega
    rw [hk2 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  replace h42 : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; bv_omega
  clear hgpr hk2 hcfg hrip hce h4d
  subst hra1
  generalize hs1 : (Jit.jexec (Jit.loadStack Jit.RAX (d - 1)) e.i s).2 = s1 at *
  have hl1 : s1.buf.length ≤ s.buf.length + 10 := by
    have := xg_loadStack_len Jit.RAX (d - 1) e.i s; rw [hs1] at this; omega
  clear hs1
  have e5 : gpr32 f2 5 = BitVec.ofInt 32 (d - 1) := by unfold gpr32; exact g5
  generalize hG2 : f2 .GPR = G2 at *
  -- mov %ebp,%edx; xor %esi,%esi; mov %rbx,%rdi
  xstep Hc
  rw [e5] at hgpr
  xstep Hc
  xstep Hc
  -- call guard_bool
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 24 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ee01#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (first | (xreg; rw [h42]; done) | rw [h42])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f2 .GPR)[4]! = sp - 24 - 8 := by xreg; rw [h42]
  have hce : XGC e f2 &guard_bool#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  ihave HS := guard_bool_spec (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f2) (s := s1) (r := Jit.RAX)
    (k := d - 1) hce (by omega) (by xreg; rfl) (by xreg; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega)
    (by decide) (by omega) (by omega) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f3 %⟨⟨hcfg3, hrip3, h43, hk3⟩, -⟩ HW
  have g3' : (f3 .GPR)[3]! = e.j := by rw [hk3 3 (by decide)]; xreg; exact g3
  have g5' : (f3 .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 (d - 1) := by
    rw [hk3 5 (by decide)]; xreg; exact g5
  have gk' : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5'
    have hx : i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 2 := by simp [calleeSaved] at hi; omega
    rw [hk3 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi h3' h5'
  replace h43 : (f3 .GPR)[4]! = sp - 24 := by rw [h43]; bv_omega
  clear hgpr hk3 hcfg hrip hce h4d g3 g5 gk e5
  subst hra1
  generalize hs2 : (Jit.jexec (Jit.guardBool Jit.RAX (d - 1)) e.i s1).2 = s2 at *
  have hl2 : s2.buf.length ≤ s1.buf.length + 44 := by
    have := ((Jit.qgr_guardBool Jit.RAX (d - 1)).h e.i s1).1; rw [hs2] at this; omega
  clear hs2
  rw [show n - 4 + 1 = n - 3 by omega]
  -- the four `put8`s
  iapply xub_s1 (e := e) (n := n) (s := s2) (Gr := Gr) (sp := sp) (k := d - 1)
    ⟨hcfg3, hrip3, h43, g3', g5', gk'⟩ (by omega) (by omega) $$ Hc HP HW
  iintro %f5 %⟨hI5, -⟩ HW
  iapply xub_s2 (e := e) (n := n) (Gr := Gr) (sp := sp) (k := d - 1) hI5 (by omega)
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) $$ Hc HP HW
  iintro %f6 %⟨hI6, -⟩ HW
  iapply xub_s3 (e := e) (n := n) (Gr := Gr) (sp := sp) (k := d - 1) hI6 (by omega)
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) $$ Hc HP HW
  iintro %f7 %⟨hI7, -⟩ HW
  iapply xub_s4 (e := e) (n := n) (Gr := Gr) (sp := sp) (k := d - 1) hI7 (by omega)
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) $$ Hc HP HW
  iintro %f8 %⟨⟨hcfg, hrip, h48, h38, h58, hk8⟩, h78, h68, h18⟩ HW
  generalize hs3 : xubP (xubP (xubP (xubP s2 0x48#8) 0x83#8) 0xf0#8) 0x01#8 = s3 at *
  have hl3 : s3.buf.length = s2.buf.length + 4 := by
    rw [← hs3]; simp only [List.length_append, List.length_cons, List.length_nil]
  clear hs3
  generalize hG8 : f8 .GPR = G8 at *
  -- add $8,%rsp; mov %ebp,%edx
  xstep Hc
  have e5 : gpr32 f8 5 = BitVec.ofInt 32 (d - 1) := by unfold gpr32; xreg; exact h58
  xstep Hc
  rw [e5] at hgpr
  -- pop %rbx; pop %rbp
  have hpa : sp - 24 + 8 = sp - 8 - 8 := by bv_omega
  have hpb : sp - 8 - 8 + 8 = sp - 8 := by bv_omega
  xstep Hc with P2 (v := Gr[3]!)
  all_goals try (xreg; rw [h48]; bv_omega)
  all_goals try (rw [h48])
  all_goals try (first | (rw [show sp - 24 + 8#64 = sp - 8 - 8 by bv_omega]; mside) |
    (rw [show sp - 24 + 8#64 = sp - 16 by bv_omega]; mside))
  xstep Hc with P3 (v := Gr[5]!)
  all_goals try (xreg; rw [h48]; bv_omega)
  all_goals try (rw [h48])
  all_goals try (first | (rw [show sp - 24 + 8#64 + 8 = sp - 8 by bv_omega]; mside) | mside)
  -- jmp store_stack
  xstep Hc
  have hsp4 : (f8 .GPR)[4]! = Gr[4]! := by xreg; rw [h48, hsp]; bv_omega
  have hcs : ∀ i ∈ calleeSaved, (f8 .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      first | rfl | exact hk8 _ (by decide) (by decide) (by decide)
  have hcs' : XGC e f8 &store_stack#64 := ⟨hcfg, hrip, by rw [hsp4, hsp]; exact hal, by xreg; exact h78⟩
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P3 := ptsN_of_bytes $$ P3
  ihave HW := xgW_pop (e := e) (sp := sp) (n := n) (s := s3) 3 (by omega) (by rw [← hsp]; omega) $$ [HW P1 P2 P3]
  · rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 from rfl]
    iframe HW
    iapply slots_succ.2
    isplitl [P1]
    · iexists _; iexact P1
    rw [hpa]
    iapply slots_succ.2
    isplitl [P2]
    · iexists _; iexact P2
    rw [hpb]
    iapply slots_succ.2
    isplitl [P3]
    · iexists _; iexact P3
    iapply slots_zero
  have T := xgspec_tail (e := e) (Φ := Φ) (E := E) (n := n) (s := s3) (G0 := Gr)
    (m := Jit.storeStack Jit.RAX (d - 1) Jit.AT_BOOL)
    (r := noRes) (ra := ra) (dq' := dq) (pm' := pm)
    (R := fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (Jit.jexec (Jit.storeStack Jit.RAX (d - 1)
      Jit.AT_BOOL) e.i s3).2))
    hsp4 hcs hpm
  rw [hsp] at T
  ihave HS := store_stack_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f8) (s := s3) (rs := Jit.RAX)
    (k := d - 1) (t := Jit.AT_BOOL)
    hcs' (by omega) (by xreg; rw [h68]; rfl) (by xreg; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega)
    (by xreg; rw [h18]; rfl) (by decide) (by omega) (by omega) (by decide) (by omega)
  iapply T $$ HS HP HW Hr Hk
  iintro %f' %_ HW
  isplitr
  · ipureintro; trivial
  iexact HW

end SafeJIT.X86.Sep
