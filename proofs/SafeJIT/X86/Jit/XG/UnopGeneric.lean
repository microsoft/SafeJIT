import SafeJIT.X86.Jit.XGenBuf
import SafeJIT.X86.Jit.XG.Arr
import SafeJIT.X86.Jit.XG.VsArithCommon
import SafeJIT.X86.Jit.XG.BinopLen
import SafeJIT.X86.Jit.Intf.XGenLeaf
import SafeJIT.X86.Jit.Intf.XGenOps
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.CompState

/-! `gen_unop_generic` (`src/x86_64/jit.c`): proof of `gen_unop_generic_spec`: calls to `LI`,
`load_stack`, `call_helper`, then a tail call to `store_stack`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `gen_unop_generic`, `0x40ff60`–`0x40ffb2`. -/
def xugCode : List Byte :=
  [0x41, 0x54, 0x41, 0x89, 0xf4, 0x55, 0x8d, 0x6a, 0xff, 0x48, 0x63, 0xd6, 0xbe, 0x07, 0x00, 0x00,
   0x00, 0x53, 0x48, 0x89, 0xfb, 0xe8, 0x36, 0xc8, 0xff, 0xff, 0x89, 0xea, 0x48, 0x89, 0xdf, 0xbe,
   0x06, 0x00, 0x00, 0x00, 0xe8, 0xe7, 0xea, 0xff, 0xff, 0x48, 0x89, 0xdf, 0xbe, 0x01, 0x00, 0x00,
   0x00, 0xe8, 0x1a, 0xcd, 0xff, 0xff, 0x31, 0xc9, 0x41, 0x83, 0xfc, 0x1c, 0x89, 0xea, 0x0f, 0x94,
   0xc1, 0x48, 0x89, 0xdf, 0x31, 0xf6, 0x5b, 0x8d, 0x0c, 0x49, 0x5d, 0x41, 0x5c, 0xe9, 0xce, 0xd6,
   0xff, 0xff]

theorem xg_callHelper_len (h : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.callHelper h) i s).2.buf.length ≤ s.buf.length + 48 :=
  ((Jit.jgr_callHelper h).h i s).1

variable [G : EngineGS]

theorem xugCode_code : textCode ⊢ codeAt 0x40ff60#64 xugCode := textCode_code (by decide +kernel)

variable [SafeJIT.Holds li_spec.Stmt] [SafeJIT.Holds load_stack_spec.Stmt]
  [SafeJIT.Holds call_helper_spec.Stmt] [SafeJIT.Holds store_stack_spec.Stmt]

set_option maxHeartbeats 16000000 in
spec_holds gen_unop_generic_spec := by
  have hm : Jit.jexec (Jit.genUnopGeneric op d) e.i s =
      Jit.jexec (Jit.storeStack 0 (d - 1) (if op = Jit.Op.NOT then Jit.AT_BOOL else Jit.AT_UNKNOWN)) e.i
        (Jit.jexec (Jit.callHelper 1) e.i (Jit.jexec (Jit.loadStack 6 (d - 1)) e.i
          (Jit.jexec (Jit.LI 7 op) e.i s).2).2).2 := rfl
  unfold XGSpec XGSpecR
  rw [hm]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40ff60#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hms := e.hms
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xugCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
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
  -- mov %esi,%r12d
  have e6 : gpr32 f 6 = BitVec.ofNat 32 op := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6] at hgpr
  -- push %rbp
  rw [ptsN_eq_bytes 8 (sp - 16) w2, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- lea -0x1(%rdx),%ebp
  xstep Hc
  have hdm : BitVec.ofInt 32 (d - 1) = BitVec.ofInt 32 d - 1#32 := by
    apply BitVec.eq_of_toInt_eq
    simp only [BitVec.toInt_ofInt, BitVec.toInt_sub]
    simp [Int.bmod_def]; omega
  have e5 : ∀ x : BitVec 64, x.setWidth 32 = BitVec.ofInt 32 d →
      BitVec.setWidth 64 (BitVec.setWidth 32 (x + 18446744073709551615#64)) = (BitVec.ofInt 32 (d - 1)).setWidth 64 := by
    intro x hx; rw [hdm, ← hx]; bv_omega
  rw [e5 _ h2] at hgpr
  -- movslq %esi,%rdx; mov $7,%esi
  have e6' : gpr32 f 6 = BitVec.ofNat 32 op := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6'] at hgpr
  have hse : BitVec.signExtend 64 (BitVec.ofNat 32 op) = BitVec.ofInt 64 (op : Int) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt]
    have h1 : (BitVec.ofNat 32 op).toInt = op := by
      rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat]; split <;> omega
    rw [h1]; simp [Int.bmod_def]; omega
  rw [hse] at hgpr
  xstep Hc
  -- push %rbx
  rw [ptsN_eq_bytes 8 (sp - 24) w1, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P1 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega] at hgpr ⊢
  -- mov %rdi,%rbx
  xstep Hc
  -- call LI
  rw [show n - 3 = n - 4 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 24 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ff7a#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (xreg; done)
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 24 - 8 := by xreg
  have hce : XGC e f &LI#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h7⟩
  ihave HS := li_g (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f) (s := s) (d := 7)
    (v := (op : Int)) hce (by omega) (by xreg; rfl) (by xreg)
    (by decide) (by omega) (by omega) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact h7
  have g5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 (d - 1) := by
    rw [hk2 5 (by decide)]; xreg; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega
  have g12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 op := by
    rw [hk2 12 (by decide)]; xreg; generalize BitVec.ofNat 32 op = x; bv_omega
  have gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5' h12'
    have hx : i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 2 := by simp [calleeSaved] at hi; omega
    rw [hk2 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  replace h42 : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; bv_omega
  clear hgpr hk2 hcfg hrip hce h4d
  subst hra1
  generalize hs1 : (Jit.jexec (Jit.LI 7 (op : Int)) e.i s).2 = s1 at *
  have hl1 : s1.buf.length ≤ s.buf.length + 14 := by
    have := vsarith_li_len 7 (op : Int) e.i s; rw [hs1] at this; omega
  clear hs1
  have e5 : gpr32 f2 5 = BitVec.ofInt 32 (d - 1) := by unfold gpr32; exact g5
  generalize hG2 : f2 .GPR = G2 at *
  -- mov %ebp,%edx; mov %rbx,%rdi; mov $6,%esi
  xstep Hc
  rw [e5] at hgpr
  xstep Hc
  xstep Hc
  -- call load_stack
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 24 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ff89#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (first | (xreg; rw [h42]; done) | rw [h42])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f2 .GPR)[4]! = sp - 24 - 8 := by xreg; rw [h42]
  have hce : XGC e f2 &load_stack#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  ihave HS := load_stack_spec (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f2) (s := s1) (rd := 6)
    (k := d - 1) hce (by omega) (by xreg; rfl) (by xreg; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega)
    (by decide) (by omega) (by omega) (fun _ _ => by omega) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f3 %⟨⟨hcfg3, hrip3, h43, hk3⟩, -⟩ HW
  have g3' : (f3 .GPR)[3]! = e.j := by rw [hk3 3 (by decide)]; xreg; exact g3
  have g5' : (f3 .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 (d - 1) := by
    rw [hk3 5 (by decide)]; xreg; exact g5
  have g12' : (f3 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 op := by
    rw [hk3 12 (by decide)]; xreg; exact g12
  have gk' : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5' h12'
    have hx : i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 2 := by simp [calleeSaved] at hi; omega
    rw [hk3 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi h3' h5' h12'
  replace h43 : (f3 .GPR)[4]! = sp - 24 := by rw [h43]; bv_omega
  clear hgpr hk3 hcfg hrip hce h4d g3 g5 g12 gk e5
  subst hra1
  generalize hs2 : (Jit.jexec (Jit.loadStack 6 (d - 1)) e.i s1).2 = s2 at *
  have hl2 : s2.buf.length ≤ s1.buf.length + 128 := by
    have := xg_loadStack_len 6 (d - 1) e.i s1; rw [hs2] at this; omega
  clear hs2
  generalize hG3 : f3 .GPR = G3 at *
  -- mov %rbx,%rdi; mov $1,%esi
  xstep Hc
  xstep Hc
  -- call call_helper
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 24 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ff96#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (first | (xreg; rw [h43]; done) | rw [h43])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f3 .GPR)[4]! = sp - 24 - 8 := by xreg; rw [h43]
  have hce : XGC e f3 &call_helper#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3'⟩
  ihave HS := call_helper_spec (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f3) (s := s2)
    hce (by omega) (by xreg; rfl : (f3 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 1) (by decide) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f4 %⟨⟨hcfg4, hrip4, h44, hk4⟩, -⟩ HW
  have g3 : (f4 .GPR)[3]! = e.j := by rw [hk4 3 (by decide)]; xreg; exact g3'
  have g5 : (f4 .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 (d - 1) := by
    rw [hk4 5 (by decide)]; xreg; exact g5'
  have g12 : (f4 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 op := by
    rw [hk4 12 (by decide)]; xreg; exact g12'
  have gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f4 .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5' h12'
    have hx : i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 2 := by simp [calleeSaved] at hi; omega
    rw [hk4 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk' i hi h3' h5' h12'
  replace h44 : (f4 .GPR)[4]! = sp - 24 := by rw [h44]; bv_omega
  clear hgpr hk4 hcfg hrip hce h4d g3' g5' g12' gk'
  subst hra1
  generalize hs3 : (Jit.jexec (Jit.callHelper 1) e.i s2).2 = s3 at *
  have hl3 : s3.buf.length ≤ s2.buf.length + 128 := by
    have := xg_callHelper_len 1 e.i s2; rw [hs3] at this; omega
  clear hs3
  generalize hG4 : f4 .GPR = G4 at *
  -- xor %ecx,%ecx; cmp $0x1c,%r12d; mov %ebp,%edx; sete %cl; mov %rbx,%rdi; xor %esi,%esi
  xstep Hc
  have e12 : gpr32 f4 12 = BitVec.ofNat 32 op := by unfold gpr32; xreg; exact g12
  xstep Hc
  rw [e12] at hzf
  clear hsf hpf hcf hof
  have e5 : gpr32 f4 5 = BitVec.ofInt 32 (d - 1) := by unfold gpr32; xreg; exact g5
  xstep Hc
  rw [e5] at hgpr
  have hc1 : gprAt f4 1 = 0#64 := by unfold gprAt; xreg
  xstep Hc
  rw [hc1] at hgpr
  have hcl : (0#64 &&& ~~~255#64 ||| if BitVec.ofBool (BitVec.ofNat 32 op - 28#32 == 0) = 1#1 then 1 else 0) =
      BitVec.ofNat 64 (if op = 28 then 1 else 0) := by
    by_cases hop28 : op = 28
    · subst hop28; decide
    · have : (BitVec.ofNat 32 op - 28#32 == 0) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; intro h
        apply hop28; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_sub] at this; omega
      rw [this]; simp [hop28]
  rw [hcl] at hgpr
  xstep Hc
  xstep Hc
  -- pop %rbx; lea (%rcx,%rcx,2),%ecx; pop %rbp; pop %r12
  have hpa : sp - 24 + 8 = sp - 8 - 8 := by bv_omega
  have hpb : sp - 8 - 8 + 8 = sp - 8 := by bv_omega
  xstep Hc with P1 (v := Gr[3]!)
  all_goals try (xreg; rw [h44]; done)
  all_goals try (rw [h44])
  all_goals try mside
  xstep Hc
  xstep Hc with P2 (v := Gr[5]!)
  all_goals try (xreg; rw [h44, hpa]; done)
  all_goals try (simp only [h44, hpa])
  all_goals try mside
  xstep Hc with P3 (v := Gr[12]!)
  all_goals try (xreg; rw [h44, hpa, hpb]; done)
  all_goals try (simp only [h44, hpa, hpb])
  all_goals try mside
  -- jmp store_stack
  xstep Hc
  have hsp4 : (f4 .GPR)[4]! = Gr[4]! := by xreg; rw [h44, hsp]; bv_omega
  have hcs : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      first | rfl | exact gk _ (by decide) (by decide) (by decide) (by decide)
  have hcs' : XGC e f4 &store_stack#64 := ⟨hcfg, hrip, by rw [hsp4, hsp]; exact hal, by xreg; exact g3⟩
  ihave P1 := ptsN_of_bytes $$ P1
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P3 := ptsN_of_bytes $$ P3
  rw [show n - 4 + 1 = n - 3 by omega]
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
    (m := Jit.storeStack 0 (d - 1) (if op = Jit.Op.NOT then Jit.AT_BOOL else Jit.AT_UNKNOWN))
    (r := noRes) (ra := ra) (dq' := dq) (pm' := pm)
    (R := fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (Jit.jexec (Jit.storeStack 0 (d - 1)
      (if op = Jit.Op.NOT then Jit.AT_BOOL else Jit.AT_UNKNOWN)) e.i s3).2))
    hsp4 hcs hpm
  rw [hsp] at T
  have ht1 : (f4 .GPR)[1]!.setWidth 32 =
      BitVec.ofNat 32 (if op = Jit.Op.NOT then Jit.AT_BOOL else Jit.AT_UNKNOWN) := by
    xreg
    by_cases hop28 : op = 28
    · subst hop28; decide
    · have : op ≠ Jit.Op.NOT := hop28
      simp only [hop28, this, if_false]; decide
  ihave HS := store_stack_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f4) (s := s3) (rs := 0) (k := d - 1)
    hcs' (by omega) (by xreg; rfl) (by xreg; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega)
    ht1 (by decide) (by omega) (by omega) (by split <;> decide) (by omega)
  iapply T $$ HS HP HW Hr Hk
  iintro %f' %_ HW
  isplitr
  · ipureintro; trivial
  iexact HW

end SafeJIT.X86.Sep
