import SafeJIT.X86.Jit.XG.GetPropF
import SafeJIT.X86.Jit.XG.Strat

/-! `gen_get_prop` (`src/x86_64/jit.c`): proof of `gen_get_prop_spec`. The prologue loads the
receiver (`load_stack`), computes the inline cache's address from the `u16` operand and emits it
(`LI`), calls `gen_ic_check` with `miss` in the frame; `xgp_mid` covers the hit path, the miss
patching and the helper call; then `store_stack` and the epilogue. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds branch_fwd_spec.Stmt]
  [SafeJIT.Holds xrealloc_spec.Stmt] [SafeJIT.Holds call_helper_spec.Stmt]
  [SafeJIT.Holds load_stack_spec.Stmt] [SafeJIT.Holds store_stack_spec.Stmt]
  [SafeJIT.Holds li_spec.Stmt] [SafeJIT.Holds gen_ic_check_spec.Stmt]

theorem xgp_u16_lt (fi : FnInfo) (i : Nat) : fi.fc.u16 i < 65536 := by
  unfold FnCode.u16 FnCode.byte
  have h1 := (fi.fc.code.getD i 0).isLt
  have h2 := (fi.fc.code.getD (i + 1) 0).isLt
  omega

set_option maxHeartbeats 32000000 in
spec_holds gen_get_prop_spec := by
  unfold XGSpec XGSpecR
  rw [xgp_hm]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40f9a0#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hms := e.hms
  have hlen := e.hlen
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xgpCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  have hn8' : 8 * n ≤ sp.toNat := by rw [← hsp]; exact hn8
  rw [hsp]
  ihave ⟨Hf, HW⟩ := xgW_push 7 (by omega) $$ HW
  ihave ⟨⟨%w0, P0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, P4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, P5⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w6, P6⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - BitVec.ofNat 64 (8 * 7) = sp - 56 by rfl, show sp - 56 + 8 = sp - 48 by bv_omega,
    show sp - 48 + 8 = sp - 40 by bv_omega, show sp - 40 + 8 = sp - 32 by bv_omega,
    show sp - 32 + 8 = sp - 24 by bv_omega, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega]
  -- push r14; push r13; push r12
  rw [ptsN_eq_bytes 8 (sp - 8) w6]
  xstep Hc with P6 writes (bytesOf 8 Gr[14]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  rw [ptsN_eq_bytes 8 (sp - 16) w5, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P5 writes (bytesOf 8 Gr[13]!)
  all_goals try (xreg; done)
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 24) w4, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P4 writes (bytesOf 8 Gr[12]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- movslq %esi,%r12; mov $7,%esi
  have e6 : gpr32 f 6 = BitVec.ofNat 32 pc := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6, cs_sext_ofNat (by unfold FnCode.len at hpc hlen; omega)] at hgpr
  xstep Hc
  -- push rbp; lea -1(%rdx),%ebp
  rw [ptsN_eq_bytes 8 (sp - 32) w3, show sp - 32 = sp - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P3 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; done)
  all_goals try mside
  xstep Hc
  -- push rbx
  rw [ptsN_eq_bytes 8 (sp - 40) w2, show sp - 40 = sp - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- mov %ebp,%edx; mov %rdi,%rbx; sub $0x10,%rsp
  have e5 : gpr32 f 5 = BitVec.ofInt 32 (d - 1) := by
    unfold gpr32; xreg; rw [← xq6_m1, ← h2]; generalize Gr[2]! = x; bv_omega
  xstep Hc
  rw [e5] at hgpr
  xstep Hc
  xstep Hc
  rw [show sp - 8 - 8 - 8 - 8 - 8 - 16#64 = sp - 56 by bv_omega] at hgpr
  rw [show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega, show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega,
    show sp - 8 - 8 - 8 = sp - 24 by bv_omega, show sp - 8 - 8 = sp - 16 by bv_omega]
  -- call load_stack
  rw [show n - 7 = n - 8 + 1 by omega]
  ihave ⟨⟨%v0, Q0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 56 - 8) v0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f9c1#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra1)
  all_goals try (xreg; bv_omega)
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 56 - 8 := by xreg
  have hce : XGC e f &load_stack#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h7⟩
  ihave HS := load_stack_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f) (s := s) (rd := 7)
    (k := d - 1) hce (by omega) (by xreg; rfl)
    (by xreg; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega) (by decide) (by omega) (by omega) (fun _ _ => by omega) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW Q0
  iintro %f1 %⟨⟨hcfg1, hrip1, h41, hk1⟩, -⟩ HW
  have hfk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5 h12
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | simp (disch := decide) only [vector_set!_getElem!_ne]
  have g3 : (f1 .GPR)[3]! = e.j := by rw [hk1 3 (by decide)]; xreg; exact h7
  have g5 : (f1 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 1)) := by
    rw [hk1 5 (by decide)]; xreg; rw [← xq6_m1, ← h2]; generalize Gr[2]! = x; bv_omega
  have g12 : (f1 .GPR)[12]! = BitVec.ofNat 64 pc := by rw [hk1 12 (by decide)]; xreg
  have gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f1 .GPR)[i]! = Gr[i]! := fun i hi h3 h5 h12 => by
    rw [hk1 i hi, hfk i hi h3 h5 h12]
  clear hgpr hcfg hrip hce hfk hk1 h4d
  subst hra1
  have hl1 := Sep.xg_loadStack_len 7 (d - 1) e.i s
  generalize hs1 : (Jit.jexec (Jit.loadStack 7 (d - 1)) e.i s).2 = s1 at *
  replace h41 : (f1 .GPR)[4]! = sp - 56 := by rw [h41]; bv_omega
  generalize hG1 : f1 .GPR = G1 at *
  -- mov (%rbx),%rax; mov $6,%esi; mov %rbx,%rdi
  ihave ⟨Hfn, HWc⟩ := xgW_fn $$ HW
  rw [ptsN_eq_bytes 8 e.j e.fp]
  xstep Hc with Hfn (v := e.fp)
  all_goals try (rw [g3])
  all_goals try pside
  have h0 : (f1 .GPR)[0]! = e.fp := by xreg
  ihave HW := HWc $$ Hfn
  xstep Hc
  xstep Hc
  -- mov 0x20(%rax),%rdx; mov 0x78(%rax),%rax
  ihave #Hcp := (gP_fn.trans xq6_fnRo_codeP) $$ HP
  ihave #Hcpb := (show ptsN (e.fp + 32#64) .discard rwPerm 8 e.fi.codeP ⊢
      bytesQ (e.fp + 32#64) .discard rwPerm (bytesOf 8 e.fi.codeP) by rw [ptsN_eq_bytes]) $$ Hcp
  xstep Hc with Hcpb (v := e.fi.codeP)
  all_goals try (xreg; rw [h0])
  all_goals try pside
  ihave #Hip := (gP_fn.trans xq6_fnRo_icsP) $$ HP
  ihave #Hipb := (show ptsN (e.fp + 120#64) .discard rwPerm 8 e.fi.icsP ⊢
      bytesQ (e.fp + 120#64) .discard rwPerm (bytesOf 8 e.fi.icsP) by rw [ptsN_eq_bytes]) $$ Hip
  xstep Hc with Hipb (v := e.fi.icsP)
  all_goals try (xreg; rw [h0])
  all_goals try pside
  -- movzwl 0x1(%rdx,%r12,1),%edx
  ihave #Hcode := (gP_fn.trans xq6_fnRo_code) $$ HP
  ihave #Hu := xgp_code_u16 (pc := pc) hpc $$ Hcode
  have ha : e.fi.codeP + G1[12]! + 1#64 = e.fi.codeP + BitVec.ofNat 64 (pc + 1) := by
    rw [g12, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hu (v := BitVec.ofNat 16 (e.fi.fc.u16 (pc + 1)))
  all_goals try (first | rw [ha] | (xreg; rw [ha]))
  all_goals try pside
  -- lea (%rdx,%rdx,2),%rdx; lea (%rax,%rdx,8),%rdx
  xstep Hc
  xstep Hc
  have hv := xgp_u16_lt e.fi (pc + 1)
  have g2 : (f1 .GPR)[2]! = BitVec.ofInt 64 (Jit.icAddr e.i pc) := by
    xreg
    unfold Jit.icAddr
    rw [BitVec.ofInt_toInt, e.hics, e.hfc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [Jit.IC_SIZE, Nat.shiftLeft_eq]
    have := xgp_u16_lt e.fi (pc + 1)
    rw [Nat.mod_eq_of_lt this]
    omega
  -- call LI
  have g4' : (f1 .GPR)[4]! = sp - 56 := by xreg; rw [h41]
  have g3'' : (f1 .GPR)[3]! = e.j := by xreg; rw [g3]
  have gk' : ∀ i ∈ calleeSaved, (f1 .GPR)[i]! = G1[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | simp (disch := decide) only [vector_set!_getElem!_ne]
  have g7'' : (f1 .GPR)[7]! = e.j := by xreg; rw [g3]
  have g6'' : (f1 .GPR)[6]!.setWidth 32 = 6#32 := by xreg; rfl
  clear hgpr
  generalize hH1 : f1 .GPR = H1 at *
  ihave ⟨⟨%v1, Q1⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 56 - 8) v1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40f9e7#64 := ⟨_, rfl⟩
  xstep Hc with Q1 writes (bytesOf 8 ra2)
  all_goals try (first | rw [g4'] | (xreg; rw [g4']))
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f1 .GPR)[4]! = sp - 56 - 8 := by xreg; rw [g4']
  have hce : XGC e f1 &LI#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g7''⟩
  have hl2 := Jit.xgrow_LI 6 (Jit.icAddr e.i pc) e.i s1
  ihave HS := li_g (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f1) (s := s1) (d := 6)
    (v := Jit.icAddr e.i pc) hce (by omega) (by xreg; exact g6'') (by xreg; rw [g2]) (by decide)
    (by unfold Jit.icAddr; have := BitVec.le_toInt (e.i.ics + BitVec.ofNat 64 (Jit.IC_SIZE * e.i.fc.u16 (pc + 1))); simpa using this)
    (by unfold Jit.icAddr; have := @BitVec.toInt_lt 64 (e.i.ics + BitVec.ofNat 64 (Jit.IC_SIZE * e.i.fc.u16 (pc + 1))); simpa using this)
    (by omega)
  iapply (xgspec_call (ra := ra2) h4d (by bv_omega)) $$ HS HP HW Q1
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have hfk : ∀ i ∈ calleeSaved, (f1 .GPR)[i]! = H1[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | simp (disch := decide) only [vector_set!_getElem!_ne]
  have g3' : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide), hfk 3 (by decide), g3'']
  have gk2 : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G1[i]! := fun i hi => by rw [hk2 i hi, hfk i hi, gk' i hi]
  clear hgpr hcfg hrip hce hfk hk2 h4d g2 g4' g3'' gk' g7'' g6''
  subst hra2
  generalize hs2 : (Jit.jexec (Jit.LI 6 (Jit.icAddr e.i pc)) e.i s1).2 = s2 at *
  replace h42 : (f2 .GPR)[4]! = sp - 56 := by rw [h42]; bv_omega
  generalize hG2 : f2 .GPR = G2 at *
  -- mov %rsp,%rcx; mov $6,%edx; mov %rbx,%rdi; mov $7,%esi; call gen_ic_check
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨⟨%v2, Q2⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 56 - 8) v2]
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40f9fc#64 := ⟨_, rfl⟩
  xstep Hc with Q2 writes (bytesOf 8 ra3)
  all_goals try (first | rw [h42] | (xreg; rw [h42]))
  all_goals try (subst hra3; mside)
  rw [bytesOf_qword ra3]
  have h4d : (f2 .GPR)[4]! = sp - 56 - 8 := by xreg; rw [h42]
  have hce : XGC e f2 &gen_ic_check#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3'⟩
  ihave HS := gen_ic_check_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f2) (s := s2)
    (obj := 7) (ic := 6) (miss := sp - 56) hce (by omega) (by xreg; rfl) (by xreg; rfl) (by xreg; rw [h42])
    (by decide) (by decide) (by omega)
  ihave P1 := (show ptsN (sp - 48) (.own 1) rwPerm 8 w1 ⊢ ptsN (sp - 56 + 8) (.own 1) rwPerm 8 w1 by
    rw [show sp - 56 + 8 = sp - 48 by bv_omega]) $$ P1
  ihave ⟨PA, %w3', P3'⟩ := xgp_frame_open (a := sp - 56) (w0 := w0) (w1 := w1) $$ [P0 P1]
  · isplitl [P0]
    · iexact P0
    · iexact P1
  iapply (xgspecR_call (ra := ra3) h4d (by bv_omega)) $$ HS HP HW PA Q2
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨%⟨hr3, hml⟩, Hm⟩ HW
  have hfk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G2[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | simp (disch := decide) only [vector_set!_getElem!_ne]
  have gk3 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G2[i]! := fun i hi => by rw [hk3 i hi, hfk i hi]
  clear hgpr hcfg hrip hce hfk hk3 h4d
  subst hra3
  have hl3 := Jit.xgrow_genIcCheck 7 6 e.i s2
  have hpos := Jit.xic_ms 7 6 e.i s2
  generalize hB : Jit.jexec (Jit.genIcCheck 7 6) e.i s2 = B at *
  obtain ⟨ms, s3⟩ := B
  dsimp only at hl3 hpos hml ⊢
  obtain ⟨x1, x2, x3, rfl⟩ : ∃ a b c, ms = [a, b, c] := by
    match ms, hml with
    | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
  replace h43 : (f3 .GPR)[4]! = sp - 56 := by rw [h43]; bv_omega
  -- the hit path, the miss patching and the helper call
  rw [show List.map (BitVec.ofNat 32) [x1, x2, x3] = [BitVec.ofNat 32 x1, BitVec.ofNat 32 x2, BitVec.ofNat 32 x3]
    from rfl]
  ihave ⟨M0, M1, M2⟩ := xgp_miss_open $$ Hm
  iapply (xgp_mid (e := e) (Φ := Φ) (E := E) (m := n - 8 + 1) (f := f3) (s := s3) (c := sp - 56)
    (G0 := ((f3 .GPR).set! 13 3#64).set! 14 3#64) (a := x1) (b := x2) (d := x3) (w := w3') (by omega) hcfg3 hrip3
    h43 (by bv_omega)
    (fun i _ h13 h14 => by simp (disch := omega) only [vector_set!_getElem!_ne])
    (by simp (disch := decide) only [vector_set!_getElem!_ne]; rw [gk3 3 (by decide), g3'])
    (by simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    hr3 hpos (by omega)) $$ Hc HP HW M0 M1 M2 P3'
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ Cells HW
  have gG : ∀ i ∈ calleeSaved, i ≠ 12 → i ≠ 13 → i ≠ 14 → (f4 .GPR)[i]! = G1[i]! := by
    intro i hi h12 h13 h14
    rw [hk4 i hi h12]
    simp (disch := omega) only [vector_set!_getElem!_ne]
    rw [gk3 i hi, gk2 i hi]
  have g3 : (f4 .GPR)[3]! = e.j := by rw [gG 3 (by decide) (by decide) (by decide) (by decide), g3]
  have g5 : (f4 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 1)) := by
    rw [gG 5 (by decide) (by decide) (by decide) (by decide), g5]
  have g15 : (f4 .GPR)[15]! = Gr[15]! := by
    rw [gG 15 (by decide) (by decide) (by decide) (by decide), gk 15 (by decide) (by decide) (by decide) (by decide)]
  clear gG gk gk2 gk3 hk4 g3' hpos hr3 hcfg3 hrip3 h43
  have hl4 := xgpMid_len [x1, x2, x3] e.i s3
  generalize hs4 : xgpMid [x1, x2, x3] e.i s3 = s4 at *
  generalize hG4 : f4 .GPR = G4 at *
  -- mov %ebp,%edx; mov %rbx,%rdi; xor %ecx,%ecx; xor %esi,%esi; call store_stack
  have e5 : gpr32 f4 5 = BitVec.ofInt 32 (d - 1) := by
    unfold gpr32; rw [hG4, g5]; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega
  xstep Hc
  rw [e5] at hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨⟨%v3, Q3⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 56 - 8) v3]
  obtain ⟨ra4, hra4⟩ : ∃ v : BitVec 64, v = 0x40fbb6#64 := ⟨_, rfl⟩
  xstep Hc with Q3 writes (bytesOf 8 ra4)
  all_goals try (first | rw [h44] | (xreg; rw [h44]))
  all_goals try (subst hra4; mside)
  rw [bytesOf_qword ra4]
  have h4d : (f4 .GPR)[4]! = sp - 56 - 8 := by xreg; rw [h44]
  have hce : XGC e f4 &store_stack#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  ihave HS := store_stack_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f4) (s := s4) (rs := 0)
    (k := d - 1) (t := 0) hce (by omega) (by xreg; rfl)
    (by xreg; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega)
    (by xreg; rfl) (by decide) (by omega) (by omega) (by decide) (by omega)
  iapply (xgspec_call (ra := ra4) h4d (by bv_omega)) $$ HS HP HW Q3
  iintro %f5 %⟨⟨hcfg5, hrip5, h45, hk5⟩, -⟩ HW
  have hfk : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = G4[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | simp (disch := decide) only [vector_set!_getElem!_ne]
  have a15 : (f5 .GPR)[15]! = Gr[15]! := by rw [hk5 15 (by decide), hfk 15 (by decide), g15]
  clear hgpr hcfg hrip hce hfk hk5 h4d g15
  subst hra4
  generalize hs5 : (Jit.jexec (Jit.storeStack 0 (d - 1) 0) e.i s4).2 = s5 at *
  replace h45 : (f5 .GPR)[4]! = sp - 56 := by rw [h45]; bv_omega
  generalize hG5 : f5 .GPR = G5 at *
  -- add $0x10,%rsp
  xstep Hc
  have a4 : (f5 .GPR)[4]! = sp - 40 := by xreg; rw [h45]; bv_omega
  replace a15 : (f5 .GPR)[15]! = Gr[15]! := by xreg; exact a15
  clear hgpr
  generalize hG6 : f5 .GPR = G6 at *
  -- pop %rbx; pop %rbp; pop %r12; pop %r13; pop %r14; ret
  have hpb : sp - 40 + 8 = sp - 32 := by bv_omega
  have hpc' : sp - 32 + 8 = sp - 24 := by bv_omega
  have hpd : sp - 24 + 8 = sp - 16 := by bv_omega
  have hpe : sp - 16 + 8 = sp - 8 := by bv_omega
  have hpg : sp - 8 + 8 = sp := by bv_omega
  xstep Hc with P2 (v := Gr[3]!)
  all_goals try (rw [a4])
  all_goals try mside
  xstep Hc with P3 (v := Gr[5]!)
  all_goals try (simp only [hgpr, a4, hpb])
  all_goals try (xreg; rw [a4, hpb]; done)
  all_goals try mside
  xstep Hc with P4 (v := Gr[12]!)
  all_goals try (rw [a4, hpb, hpc'])
  all_goals try mside
  xstep Hc with P5 (v := Gr[13]!)
  all_goals try (rw [a4, hpb, hpc', hpd])
  all_goals try mside
  xstep Hc with P6 (v := Gr[14]!)
  all_goals try (rw [a4, hpb, hpc', hpd, hpe])
  all_goals try mside
  have a4' : (f5 .GPR)[4]! = sp := by xreg; rw [a4, hpb, hpc', hpd, hpe, hpg]
  have a4'' : G6[4]! + 8 + 8 + 8 + 8 + 8 = sp := by rw [a4, hpb, hpc', hpd, hpe, hpg]
  xstep Hc with Hr (v := ra)
  all_goals try (first | rw [a4'] | rw [a4''])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f5 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · xreg; rw [a4'']
    · intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        first | rfl | exact a15
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P4 := ptsN_of_bytes $$ P4
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P6 := ptsN_of_bytes $$ P6
  ihave ⟨%u0, %u1, C0, C1⟩ := xgp_frame_close $$ Cells
  iapply Hk $$ %f5 %hret [HW C0 C1 P2 P3 P4 P5 P6] Hr
  isplitr
  · ipureintro; trivial
  rw [show n - 8 + 1 = n - 7 by omega]
  iapply (xgW_pop (e := e) (sp := sp) (n := n) 7 (by omega) (by omega))
  rw [show sp - BitVec.ofNat 64 (8 * 7) = sp - 56 from rfl]
  iframe HW
  iapply slots_succ.2
  isplitl [C0]
  · iexists _; iexact C0
  iapply slots_succ.2
  isplitl [C1]
  · iexists _; iexact C1
  rw [show sp - 56 + 8 + 8 = sp - 40 by bv_omega]
  iapply slots_succ.2
  isplitl [P2]
  · iexists _; iexact P2
  rw [show sp - 40 + 8 = sp - 32 by bv_omega]
  iapply slots_succ.2
  isplitl [P3]
  · iexists _; iexact P3
  rw [show sp - 32 + 8 = sp - 24 by bv_omega]
  iapply slots_succ.2
  isplitl [P4]
  · iexists _; iexact P4
  rw [show sp - 24 + 8 = sp - 16 by bv_omega]
  iapply slots_succ.2
  isplitl [P5]
  · iexists _; iexact P5
  rw [show sp - 16 + 8 = sp - 8 by bv_omega]
  iapply slots_succ.2
  isplitl [P6]
  · iexists _; iexact P6
  iapply slots_zero

end SafeJIT.X86.Sep
