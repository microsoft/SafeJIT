import SafeJIT.X86.Jit.XGenBuf
import SafeJIT.X86.Jit.XG.Arr
import SafeJIT.X86.Jit.XG.LeafBase
import SafeJIT.X86.Jit.Intf.XGenLeaf
import SafeJIT.X86.Jit.Intf.Helpers
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.CompState

/-! `deopt_if` (`src/x86_64/jit.c`): proof of `deopt_if_spec`. `nguards` is bumped before the
call to `branch_fwd`, so the call goes to the raw `branch_fwd_spec` on the opened state. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `deopt_if`, `0x40c1a0`–`0x40c1e6`. -/
def xgdCode : List Byte :=
  [0x55, 0x53, 0x48, 0x89, 0xfb, 0x48, 0x83, 0xec, 0x08, 0x48, 0x63, 0xaf, 0x38, 0x01, 0x00, 0x00,
   0x83, 0xfd, 0x40, 0x74, 0x23, 0x8d, 0x45, 0x01, 0x89, 0x87, 0x38, 0x01, 0x00, 0x00, 0xe8, 0x5d,
   0xfe, 0xff, 0xff, 0x89, 0x44, 0xab, 0x38, 0x83, 0x83, 0x3c, 0x01, 0x00, 0x00, 0x01, 0x48, 0x83,
   0xc4, 0x08, 0x5b, 0x5d, 0xc3, 0x0f, 0x1f, 0x00, 0xc6, 0x87, 0x58, 0x01, 0x00, 0x00, 0x01, 0x48,
   0x83, 0xc4, 0x08, 0x5b, 0x5d, 0xc3]

theorem xgd_model (cc : Option Nat) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.deoptIf cc) i s = if s.guards.length = 64 then ((), { s with failed := true }) else
      ((), { s with buf := s.buf ++ Jit.branchFwdB cc,
                    guards := s.guards ++ [(s.buf ++ Jit.branchFwdB cc).length - 4],
                    nguardsTotal := s.nguardsTotal + 1 }) := by
  unfold Jit.deoptIf
  split <;> simp_all [Jit.jexec_bind, Jit.fail, Jit.jexec_branchFwdB] <;> rfl

theorem xgd_bfl (cc : Option Nat) : 5 ≤ (Jit.branchFwdB cc).length ∧ (Jit.branchFwdB cc).length ≤ 6 := by
  cases cc <;> simp [Jit.branchFwdB, Jit.le32]

theorem xgd_xtl {i : Jit.JIn} {s : Jit.JS} (cc : Option Nat) (h : XTL i s) :
    XTL i { s with buf := s.buf ++ Jit.branchFwdB cc,
                   guards := s.guards ++ [(s.buf ++ Jit.branchFwdB cc).length - 4],
                   nguardsTotal := s.nguardsTotal + 1, failed := s.failed } := by
  obtain ⟨t1, t2, t3, t4, t5, ⟨p1, p2, p3, p4, p5⟩⟩ := h
  have hb := xgd_bfl cc
  simp only [List.length_append] at hb ⊢
  refine ⟨t1, t2, t3, t4, t5, ⟨fun g hg => ?_, fun x hx => ?_, ?_, ?_, fun x hx => ?_⟩⟩
  · simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · have := p1 g hg; simp only [List.length_append]; omega
    · simp only [List.length_append]; omega
  · have := p2 x hx; simp only [List.length_append]; omega
  · simp only [List.length_append]; omega
  · simp only [List.length_append]; omega
  · have := p5 x hx; simp only [List.length_append]; omega

variable [G : EngineGS]

theorem xgdCode_code : textCode ⊢ codeAt 0x40c1a0#64 xgdCode := textCode_code (by decide +kernel)

variable [SafeJIT.Holds branch_fwd_spec.Stmt]

/-- Close the frame of `deopt_if`: its three pushed slots, the 25 slots of the call to
`branch_fwd` and the opened state. -/
theorem xgd_close {e : XGEnv} {n : Nat} {sp : Addr} {s' : Jit.JS} {w1 v2 v3 : BitVec 64}
    (hn : 30 ≤ n) (hn8 : 8 * n ≤ sp.toNat) (ht : XTL e.i s') :
    ⊢ slots (sp - 224) 24 -∗ slots (sp - 32) 1 -∗
      slots (sp - 224 - BitVec.ofNat 64 (8 * (n - 28))) (n - 28) -∗ xjOs e.os -∗ xjSt e.j e.pmp s' -∗
      ptsN e.j (.own 1) rwPerm 8 e.fp -∗ xjLoop e s'.head -∗ bytesQ e.fi.fbP (.own 1) rwPerm e.i.fb -∗
      xjVirt e s' -∗ ptsN (sp - 24) (.own 1) rwPerm 8 w1 -∗ ptsN (sp - 16) (.own 1) rwPerm 8 v2 -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 v3 -∗ xgW e n sp s' := by
  iintro H24 H1 Hs0 Hos HS Hfn HL Hfb HV P1 P2 P3
  ihave HW := xgl_close (e := e) (n := n - 28) (sp := sp - 224) (s := s') $$ [Hs0 Hos HS Hfn HL Hfb HV]
  · iframe Hs0 Hos HS Hfn HL Hfb HV
    isplitr
    · ipureintro; bv_omega
    ipureintro; exact ht
  ihave Hb := (slots_split (a := sp - 224) (b := sp - 32) 24 1 (by bv_omega)).2 $$ [H24 H1]
  · iframe H24 H1
  ihave HW := xgW_pop (e := e) (sp := sp - 24) (n := n - 3) (s := s') 25 (by omega) (by bv_omega) $$ [Hb HW]
  · rw [show sp - 24 - BitVec.ofNat 64 (8 * 25) = sp - 224 by bv_omega, show n - 3 - 25 = n - 28 by omega]
    iframe Hb HW
  iapply (xgW_pop (e := e) (sp := sp) (n := n) (s := s') 3 (by omega) (by omega))
  rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 from rfl]
  iframe HW
  iapply slots_succ.2
  isplitl [P1]
  · iexists _; iexact P1
  rw [show sp - 24 + 8 = sp - 16 by bv_omega]
  iapply slots_succ.2
  isplitl [P2]
  · iexists _; iexact P2
  rw [show sp - 16 + 8 = sp - 8 by bv_omega]
  iapply slots_succ.2
  isplitl [P3]
  · iexists _; iexact P3
  iapply slots_zero

set_option maxHeartbeats 16000000 in
spec_holds deopt_if_spec := by
  unfold XGSpec XGSpecR
  rw [xgd_model]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40c1a0#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal ⊢
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xgdCode_code) $$ HP
  ihave #HR := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  ihave ⟨Hf, HW⟩ := xgW_push 3 (by omega) $$ HW
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 by rfl, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega]
  ihave ⟨Hb, HW⟩ := xgW_push 25 (by omega) $$ HW
  rw [show sp - 24 - BitVec.ofNat 64 (8 * 25) = sp - 224 by bv_omega, show n - 3 - 25 = n - 28 by omega]
  ihave ⟨Hb, H0⟩ := (slots_split (a := sp - 224) (b := sp - 32) 24 1 (by bv_omega)).1 $$ Hb
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ H0
  ihave ⟨%h8, Hs0, Hos, HS, Hfn, HL, Hfb, HV, %ht⟩ := xgl_open $$ HW
  ihave ⟨HB, HGd, HF, Hback⟩ := xgl_xjGF $$ HS
  unfold xjGuards
  icases HGd with ⟨%vs, %⟨hg1, hg2, hg3⟩, Gv, Gn, Gt⟩
  -- push rbp; push rbx
  rw [ptsN_eq_bytes 8 (sp - 8) w3]
  xstep Hc with P3 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 16) w2, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hsp])
  all_goals try mside
  -- mov rdi,rbx; sub 8,rsp
  xstep Hc
  xstep Hc
  -- movslq 0x138(rdi),rbp
  have r7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  rw [ptsN_eq_bytes 4 (e.j + 312#64) (BitVec.ofNat 32 s.guards.length)]
  xstep Hc with Gn (v := BitVec.ofNat 32 s.guards.length)
  all_goals try (rw [h7])
  all_goals try mside
  all_goals try pside
  have hsx := cs_sext_ofNat (a := s.guards.length) (by omega)
  rw [hsx] at hgpr
  have hx5 : gpr32 f 5 = BitVec.ofNat 32 s.guards.length := by
    simp only [gpr32]; xreg
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [hx5] at hzf
  xstep Hc
  have f4 : (f .GPR)[4]! = sp - 24 := by xreg; rw [hsp]; bv_omega
  have f3 : (f .GPR)[3]! = e.j := by xreg; exact h7
  have f7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  have f5 : (f .GPR)[5]! = BitVec.ofNat 64 s.guards.length := by xreg
  have f6 : (f .GPR)[6]! = Gr[6]! := by xreg
  have fk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hgpr hx5 hsx r7
  generalize hG1 : f .GPR = G1 at *
  rw [show sp - 8 - 8 = sp - 16 by bv_omega]
  by_cases hn64 : s.guards.length = 64
  · -- the guard table is full: `failed = 1`
    rw [hn64, if_pos (by decide)] at hrip
    rw [if_pos hn64]
    unfold xjFailed
    rw [ptsN_eq_bytes 1 (e.j + 344#64)]
    xstep Hc with HF writes (bytesOf 1 (1 : BitVec (8 * 1)))
    all_goals try (rw [f7])
    all_goals try mside
    all_goals try pside
    have G4 : (f .GPR)[4]! = sp - 24 := by rw [hgpr]; exact f4
    have GK : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = Gr[i]! := by
      intro i hi h3 h5; rw [hgpr]; exact fk i hi h3 h5
    clear hgpr
    generalize hG2 : f .GPR = G2 at *
    -- add rsp 8; pop rbx; pop rbp; ret
    xstep Hc
    have g1 : (f .GPR)[4]! = sp - 16 := by xreg; rw [G4]; bv_omega
    have gk1 : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = Gr[i]! := by
      intro i hi h3 h5
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4)]; exact GK i hi h3 h5
    clear hgpr
    generalize hGa : f .GPR = Ga at *
    xstep Hc with P2 (v := Gr[3]!)
    all_goals try (rw [g1])
    all_goals try mside
    have g2 : (f .GPR)[4]! = sp - 8 := by xreg; rw [g1]; bv_omega
    have g3 : (f .GPR)[3]! = Gr[3]! := by xreg
    have gk : ∀ i ∈ calleeSaved, i ≠ 5 → (f .GPR)[i]! = Gr[i]! := by
      intro i hi h5
      by_cases h3 : i = 3
      · subst h3; exact g3
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h3), vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4)]
      exact gk1 i hi h3 h5
    clear hgpr
    generalize hGb : f .GPR = Gb at *
    xstep Hc with P3 (v := Gr[5]!)
    all_goals try (rw [g2])
    all_goals try mside
    have g4 : (f .GPR)[4]! = sp := by xreg; rw [g2]; bv_omega
    have gk' : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
      intro i hi
      by_cases h5 : i = 5
      · subst h5; xreg
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h5), vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4)]
      exact gk i hi h5
    clear hgpr
    generalize hGc : f .GPR = Gc at *
    xstep Hc with Hr (v := ra)
    all_goals try (rw [g4])
    all_goals try (exact hdat.load8 hfit)
    all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
    have hret : XRet Gr sp ra f := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4]
      · intro i hi
        have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
        rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), gk' i hi]
    iapply Hk $$ %f %hret [-Hr] Hr
    isplitr
    · ipureintro; trivial
    ihave HF := ptsN_of_bytes $$ HF
    ihave Gn := ptsN_of_bytes $$ Gn
    ihave HS := Hback $$ %s.buf %s.guards %s.nguardsTotal %true HB [Gv Gn Gt] [HF]
    · iexists vs
      iframe Gv Gn Gt
      ipureintro; exact ⟨hg1, hg2, hg3⟩
    · rw [if_pos rfl]; iexact HF
    ihave P2 := ptsN_of_bytes $$ P2
    ihave P3 := ptsN_of_bytes $$ P3
    ihave H0 := slots_of_ptsN $$ H0
    iapply (xgd_close (e := e) (n := n) (sp := sp) (s' := { s with failed := true }) hn hn8 ht)
      $$ Hb H0 Hs0 Hos HS Hfn HL Hfb HV P1 P2 P3
  · have hn' : s.guards.length < 64 := by omega
    have hz : (BitVec.ofNat 32 s.guards.length - 64#32 == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h
      have := congrArg BitVec.toNat h; simp at this; omega
    rw [hz] at hrip
    simp only [BitVec.ofBool_false] at hrip
    rw [if_neg (by decide)] at hrip
    rw [if_neg hn64]
    -- lea 1(rbp),eax; mov eax,0x138(rdi)
    xstep Hc
    have hx0 : gpr32 f 0 = BitVec.ofNat 32 (s.guards.length + 1) := by
      simp only [gpr32]; xreg; rw [f5]
      apply BitVec.eq_of_toNat_eq; simp; try omega
    xstep Hc with Gn writes (bytesOf 4 (BitVec.ofNat 32 (s.guards.length + 1)))
    all_goals try (rw [f7])
    all_goals try (rw [hx0])
    all_goals try pside
    -- call branch_fwd
    rw [ptsN_eq_bytes 8 (sp - 32) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40c1c3#64 := ⟨_, rfl⟩
    xstep Hc with H0 writes (bytesOf 8 ra1)
    all_goals try (rw [f4, show sp - 24 - 8 = sp - 32 by bv_omega])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = sp - 32 := by xreg; rw [f4]; bv_omega
    have h7c : (f .GPR)[7]! = e.j := by xreg; exact f7
    have h6c : (f .GPR)[6]!.setWidth 32 = ccW cc := by
      xreg; rw [f6]; exact h6
    have hk1 : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = Gr[i]! := by
      intro i hi h3 h5
      have hi' := hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi'
      rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | contradiction | (simp (disch := decide) only [vector_set!_getElem!_ne]; exact fk _ hi h3 h5)
    have hk3 : (f .GPR)[3]! = e.j := by xreg; exact f3
    have hk5 : (f .GPR)[5]! = BitVec.ofNat 64 s.guards.length := by xreg; exact f5
    have M := branch_fwd_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (os := e.os)
      (pm := e.pm) (j := e.j) (bs := s.buf) (cc := cc) hcfg hrip rfl (by rw [h4c]; bv_omega)
      (by rw [h4c]; bv_omega) h7c h6c hcc (by omega)
    rw [h4c, show sp - 32 - 192 = sp - 224 by bv_omega] at M
    iapply M $$ HR HΦ Hb Hos HB H0
    iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%hax, Hb, Hos, HB⟩ H0
    subst hra1
    ihave H0 := xeb_slot $$ H0
    have q3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide), hk3]
    have q5 : (f2 .GPR)[5]! = BitVec.ofNat 64 s.guards.length := by rw [hk2 5 (by decide), hk5]
    have G4 : (f2 .GPR)[4]! = sp - 24 := by
      rw [h42]; try rw [h4c]
      bv_omega
    have qk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f2 .GPR)[i]! = Gr[i]! := fun i hi h3 h5 => by
      rw [hk2 i hi, hk1 i hi h3 h5]
    clear M hgpr hcfg hrip hk1 hk2 hk3 hk5 h4c h7c h6c hx0
    generalize hG2 : f2 .GPR = G2 at *
    -- mov eax,0x38(rbx,rbp,4)
    have hlen : s.guards.length < vs.length := by omega
    ihave ⟨Wn, Kw⟩ := xgl_word_at _ s.guards.length (e.j + 56#64) hlen $$ Gv
    have hadr : G2[3]! + G2[5]! <<< 2#2 + 56#64 = e.j + 56#64 + BitVec.ofNat 64 (4 * s.guards.length) := by
      rw [q3, q5]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
    have hx0 : gpr32 f2 0 = BitVec.ofNat 32 ((s.buf ++ Jit.branchFwdB cc).length - 4) := by
      simp only [gpr32, hG2]; exact hax
    xstep Hc with Wn writes (bytesOf 4 (BitVec.ofNat 32 ((s.buf ++ Jit.branchFwdB cc).length - 4)))
    all_goals try (rw [hadr])
    all_goals try (rw [hx0])
    all_goals try pside
    -- addl $1,0x13c(rbx)
    have r3 : (f2 .GPR)[3]! = e.j := by rw [hgpr]; exact q3
    rw [ptsN_eq_bytes 4 (e.j + 316#64) (BitVec.ofNat 32 s.nguardsTotal)]
    xstep Hc with Gt writes (bytesOf 4 (BitVec.ofNat 32 s.nguardsTotal + 1#32)) (v := BitVec.ofNat 32 s.nguardsTotal)
    all_goals try (rw [r3])
    all_goals try (rw [q3])
    all_goals try pside
    all_goals try (exact hdat.load4 hfit)
    rw [show BitVec.ofNat 32 s.nguardsTotal + 1#32 = BitVec.ofNat 32 (s.nguardsTotal + 1) by rw [BitVec.ofNat_add]]
    have G4' : (f2 .GPR)[4]! = sp - 24 := by rw [hgpr]; exact G4
    have GK : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f2 .GPR)[i]! = Gr[i]! := by
      intro i hi h3 h5; rw [hgpr]; exact qk i hi h3 h5
    clear hgpr G4 qk
    have G4 := G4'
    clear G4'
    generalize hG3 : f2 .GPR = G3 at *
    generalize f2 = f at *
    -- add rsp 8; pop rbx; pop rbp; ret
    xstep Hc
    have g1 : (f .GPR)[4]! = sp - 16 := by xreg; rw [G4]; bv_omega
    have gk1 : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = Gr[i]! := by
      intro i hi h3 h5
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4)]; exact GK i hi h3 h5
    clear hgpr
    generalize hGa : f .GPR = Ga at *
    xstep Hc with P2 (v := Gr[3]!)
    all_goals try (rw [g1])
    all_goals try mside
    have g2 : (f .GPR)[4]! = sp - 8 := by xreg; rw [g1]; bv_omega
    have g3 : (f .GPR)[3]! = Gr[3]! := by xreg
    have gk : ∀ i ∈ calleeSaved, i ≠ 5 → (f .GPR)[i]! = Gr[i]! := by
      intro i hi h5
      by_cases h3 : i = 3
      · subst h3; exact g3
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h3), vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4)]
      exact gk1 i hi h3 h5
    clear hgpr
    generalize hGb : f .GPR = Gb at *
    xstep Hc with P3 (v := Gr[5]!)
    all_goals try (rw [g2])
    all_goals try mside
    have g4 : (f .GPR)[4]! = sp := by xreg; rw [g2]; bv_omega
    have gk' : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
      intro i hi
      by_cases h5 : i = 5
      · subst h5; xreg
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h5), vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4)]
      exact gk i hi h5
    clear hgpr
    generalize hGc : f .GPR = Gc at *
    xstep Hc with Hr (v := ra)
    all_goals try (rw [g4])
    all_goals try (exact hdat.load8 hfit)
    all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
    have hret : XRet Gr sp ra f := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4]
      · intro i hi
        have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
        rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), gk' i hi]
    iapply Hk $$ %f %hret [-Hr] Hr
    isplitr
    · ipureintro; trivial
    ihave Gt := ptsN_of_bytes $$ Gt
    ihave Gn := ptsN_of_bytes $$ Gn
    ihave Gv := Kw $$ %(BitVec.ofNat 32 ((s.buf ++ Jit.branchFwdB cc).length - 4)) Wn
    ihave HS := Hback $$ %(s.buf ++ Jit.branchFwdB cc) %(s.guards ++ [(s.buf ++ Jit.branchFwdB cc).length - 4])
      %(s.nguardsTotal + 1) %s.failed HB [Gv Gn Gt] HF
    · iexists vs.set s.guards.length (BitVec.ofNat 32 ((s.buf ++ Jit.branchFwdB cc).length - 4))
      simp only [List.length_append, List.length_singleton]
      iframe Gv Gn Gt
      ipureintro
      refine ⟨by omega, by simp [hg2], ?_⟩
      rw [xgl_take_set _ _ _ (by omega), hg3]; simp
    ihave P2 := ptsN_of_bytes $$ P2
    ihave P3 := ptsN_of_bytes $$ P3
    iapply (xgd_close (e := e) (n := n) (sp := sp) hn hn8 (xgd_xtl cc ht))
      $$ Hb H0 Hs0 Hos HS Hfn HL Hfb HV P1 P2 P3

end SafeJIT.X86.Sep
