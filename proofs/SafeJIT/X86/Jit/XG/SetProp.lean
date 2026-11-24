import SafeJIT.X86.Jit.XG.SetPropE
import SafeJIT.X86.Jit.XG.GetProp
import SafeJIT.X86.Jit.XG.SetElem

/-! `gen_set_prop` (`src/x86_64/jit.c`): proof of `gen_set_prop_spec`. The prologue reads the
value's static type, loads the receiver (`load_stack`), computes the inline cache's address from
the `u16` operand and emits it (`LI`), loads the value (`load_stack`) and calls `gen_ic_check` with
`miss` at `rsp + 4`; `xsp_mid` covers the hit path, the miss patching and the helper call; then
`store_stack` and the epilogue. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The two local slots of `gen_set_prop`'s frame as a spare word and `miss[0..2]` at `a + 4`. -/
theorem xsp_frame_open {a : Addr} {w0 w1 : BitVec 64} :
    ptsN a (.own 1) rwPerm 8 w0 ∗ ptsN (a + 8) (.own 1) rwPerm 8 w1 ⊢
      (∃ x : BitVec 32, ptsN a (.own 1) rwPerm 4 x) ∗ anyBytes (a + 4) 12 := by
  iintro ⟨H0, H1⟩
  ihave ⟨H0a, H0b⟩ := (ptsN8_split (dq := .own 1) (p := rwPerm) a w0).1 $$ H0
  isplitl [H0a]
  · iexists _; iexact H0a
  unfold anyBytes
  iexists bytesOf 4 (w0.extractLsb' 32 32) ++ bytesOf 8 w1
  isplitr
  · ipureintro; simp
  iapply (bytesQ_append _ _ (a + 4)).2
  simp only [bytesOf_length, ← ptsN_eq_bytes]
  iframe H0b
  rw [show a + 4 + BitVec.ofNat 64 4 = a + 8 by bv_omega]
  iexact H1

theorem xsp_frame_close {a : Addr} :
    (∃ x : BitVec 32, ptsN a (.own 1) rwPerm 4 x) ∗ xspCells (a + 4) ⊢
      ∃ w0 w1 : BitVec 64, ptsN a (.own 1) rwPerm 8 w0 ∗ ptsN (a + 8) (.own 1) rwPerm 8 w1 := by
  iintro ⟨⟨%x, H⟩, %w0, %w1, %w2, H0, H1, H2⟩
  rw [show a + 4 + BitVec.ofNat 64 (4 * 0) = a + 4 by simp, show a + 4 + BitVec.ofNat 64 (4 * 1) = a + 8 by bv_omega,
    show a + 4 + BitVec.ofNat 64 (4 * 2) = a + 8 + 4 by bv_omega]
  ihave P0 := ptsN8_join (dq := .own 1) (p := rwPerm) a _ _ $$ [H H0]
  · iframe
  ihave P1 := ptsN8_join (dq := .own 1) (p := rwPerm) (a + 8) _ _ $$ [H1 H2]
  · iframe
  iexists _, _
  iframe

variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds branch_fwd_spec.Stmt]
  [SafeJIT.Holds xrealloc_spec.Stmt] [SafeJIT.Holds call_helper_spec.Stmt]
  [SafeJIT.Holds load_stack_spec.Stmt] [SafeJIT.Holds store_stack_spec.Stmt]
  [SafeJIT.Holds li_spec.Stmt] [SafeJIT.Holds gen_ic_check_spec.Stmt]

set_option maxHeartbeats 32000000 in
spec_holds gen_set_prop_spec := by
  unfold XGSpec XGSpecR
  rw [xsp_hm]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40fc00#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hms := e.hms
  have hlen := e.hlen
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans vsobj_xspCode_code) $$ HP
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
  -- push r14; movslq %esi,%r14; mov $7,%esi
  rw [ptsN_eq_bytes 8 (sp - 8) w6]
  xstep Hc with P6 writes (bytesOf 8 Gr[14]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  have e6 : gpr32 f 6 = BitVec.ofNat 32 pc := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6, cs_sext_ofNat (by unfold FnCode.len at hpc hlen; omega)] at hgpr
  xstep Hc
  -- push r13; lea -1(%rdx),%r13d
  rw [ptsN_eq_bytes 8 (sp - 16) w5, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P5 writes (bytesOf 8 Gr[13]!)
  all_goals try (xreg; done)
  all_goals try mside
  xstep Hc
  -- push r12; movslq %r13d,%rax
  rw [ptsN_eq_bytes 8 (sp - 24) w4, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P4 writes (bytesOf 8 Gr[12]!)
  all_goals try (xreg; done)
  all_goals try mside
  have e13 : gpr32 f 13 = BitVec.ofInt 32 (d - 1) := by
    unfold gpr32; xreg; rw [← xq6_m1, ← h2]; generalize Gr[2]! = x; bv_omega
  obtain ⟨k, hk⟩ : ∃ k : Nat, d - 1 = k := ⟨(d - 1).toNat, by omega⟩
  have hk32 : BitVec.signExtend 64 (BitVec.ofInt 32 (d - 1)) = BitVec.ofNat 64 k := by
    rw [hk, show BitVec.ofInt 32 (k : Int) = BitVec.ofNat 32 k by simp]
    exact cs_sext_ofNat (by omega)
  xstep Hc
  rw [e13, hk32] at hgpr
  -- push rbp; lea -2(%rdx),%ebp
  rw [ptsN_eq_bytes 8 (sp - 32) w3, show sp - 32 = sp - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P3 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; done)
  all_goals try mside
  xstep Hc
  -- push rbx; mov %rdi,%rbx; sub $0x10,%rsp
  rw [ptsN_eq_bytes 8 (sp - 40) w2, show sp - 40 = sp - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [show sp - 8 - 8 - 8 - 8 - 8 - 16#64 = sp - 56 by bv_omega] at hgpr
  rw [show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega, show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega,
    show sp - 8 - 8 - 8 = sp - 24 by bv_omega, show sp - 8 - 8 = sp - 16 by bv_omega]
  -- mov 0x140(%rdi),%rdx; movzbl (%rdx,%rax,1),%r12d
  ihave ⟨%htl, HT, HWt⟩ := xgW_types $$ HW
  ihave HWt := xq6_types_close $$ HWt
  unfold xjTypes
  ihave ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩ := HT
  have hks : k < s.stype.length := by rw [htl.1, e.hfc]; omega
  rw [ptsN_eq_bytes 8 (e.j + 320#64) ps]
  xstep Hc with Pps (v := ps)
  all_goals try (first | rw [h7] | (xreg; rw [h7]))
  all_goals try pside
  obtain ⟨hsl, hstl, hl1', hlt, hst, hlt', hss⟩ := hinv
  have hkL : k < (s.stype.map (BitVec.ofNat 8)).length := by simp; omega
  ihave ⟨Pk, Ms⟩ := xg_mset8 (k := k) hkL $$ Ms
  rw [ptsN_eq_bytes 1 (ps + BitVec.ofNat 64 k) _]
  xstep Hc with Pk (v := (s.stype.map (BitVec.ofNat 8))[k])
  all_goals try pside
  all_goals try mside
  have hvt : s.stype.getD (d - 1).toNat 0 = s.stype[k] := by
    rw [hk, Int.toNat_natCast]; simp [List.getD_eq_getElem?_getD, hks]
  have hvt8 : s.stype[k] < 256 := hst _ (List.getElem_mem hks)
  rw [hvt]
  -- mov %ebp,%edx
  have e5 : gpr32 f 5 = BitVec.ofInt 32 (d - 2) := by
    unfold gpr32; xreg; rw [← xq6_m2, ← h2]; generalize Gr[2]! = x; bv_omega
  xstep Hc
  rw [e5] at hgpr
  have a12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 s.stype[k] := by
    xreg; simp only [List.getElem_map]; apply BitVec.eq_of_toNat_eq; simp; omega
  have a2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 (d - 2) := by
    xreg; generalize BitVec.ofInt 32 (d - 2) = x; bv_omega
  have a3 : (f .GPR)[3]! = e.j := by xreg; exact h7
  have a4 : (f .GPR)[4]! = sp - 56 := by xreg
  have a5 : (f .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 2)) := by
    xreg; rw [← xq6_m2, ← h2]; generalize Gr[2]! = x; bv_omega
  have a6 : (f .GPR)[6]!.setWidth 32 = 7#32 := by xreg; rfl
  have a7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  have a13 : (f .GPR)[13]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 1)) := by
    xreg; rw [← xq6_m1, ← h2]; generalize Gr[2]! = x; bv_omega
  have a14 : (f .GPR)[14]! = BitVec.ofNat 64 pc := by xreg
  have a15 : (f .GPR)[15]! = Gr[15]! := by xreg
  ihave Pk := ptsN_of_bytes $$ Pk
  ihave Ms := Ms $$ Pk
  rw [List.set_getElem_self]
  ihave Pps := ptsN_of_bytes $$ Pps
  ihave HW := HWt $$ [Pps Ppq Ppl Ms Mq Ml]
  · iexists ps, pq, pl
    isplitr
    · ipureintro; exact ⟨hsl, hstl, hl1', hlt, hst, hlt', hss⟩
    iframe
  clear hgpr hvt e5 e13 hk32 e6
  generalize hvv : s.stype[k] = vt at *
  generalize hGa : f .GPR = Ga at *
  -- call load_stack
  rw [show n - 7 = n - 8 + 1 by omega]
  ihave ⟨⟨%v0, Q0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 56 - 8) v0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fc34#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [a4] | (xreg; rw [a4]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 56 - 8 := by xreg; rw [a4]
  have hce : XGC e f &load_stack#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact a7⟩
  ihave HS := load_stack_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f) (s := s) (rd := 7)
    (k := d - 2) hce (by omega) (by xreg; exact a6)
    (by xreg; exact a2) (by decide) (by omega) (by omega) (fun _ _ => by omega) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW Q0
  iintro %f1 %⟨⟨hcfg1, hrip1, h41, hk1⟩, -⟩ HW
  have g3 : (f1 .GPR)[3]! = e.j := by rw [hk1 3 (by decide)]; xreg; exact a3
  have g5 : (f1 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 2)) := by
    rw [hk1 5 (by decide)]; xreg; exact a5
  have g12 : (f1 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 vt := by rw [hk1 12 (by decide)]; xreg; exact a12
  have g13 : (f1 .GPR)[13]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 1)) := by
    rw [hk1 13 (by decide)]; xreg; exact a13
  have g14 : (f1 .GPR)[14]! = BitVec.ofNat 64 pc := by rw [hk1 14 (by decide)]; xreg; exact a14
  have g15 : (f1 .GPR)[15]! = Gr[15]! := by rw [hk1 15 (by decide)]; xreg; exact a15
  clear hgpr hcfg hrip hce hk1 h4d a2 a3 a4 a5 a6 a7 a12 a13 a14 a15
  subst hra1
  have hl1 := Sep.xg_loadStack_len 7 (d - 2) e.i s
  generalize hs1 : (Jit.jexec (Jit.loadStack 7 (d - 2)) e.i s).2 = s1 at *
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
  -- movzwl 0x1(%rdx,%r14,1),%edx
  ihave #Hcode := (gP_fn.trans xq6_fnRo_code) $$ HP
  ihave #Hu := xgp_code_u16 (pc := pc) hpc $$ Hcode
  have ha : e.fi.codeP + G1[14]! + 1#64 = e.fi.codeP + BitVec.ofNat 64 (pc + 1) := by
    rw [g14, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hu (v := BitVec.ofNat 16 (e.fi.fc.u16 (pc + 1)))
  all_goals try (first | rw [ha] | (xreg; rw [ha]))
  all_goals try pside
  -- lea (%rdx,%rdx,2),%rdx; lea (%rax,%rdx,8),%rdx
  xstep Hc
  xstep Hc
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
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40fc5a#64 := ⟨_, rfl⟩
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
  have gk2 : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G1[i]! := fun i hi => by rw [hk2 i hi, hfk i hi, gk' i hi]
  clear hgpr hcfg hrip hce hfk hk2 h4d g2 g4' g3'' gk' g7'' g6''
  subst hra2
  generalize hs2 : (Jit.jexec (Jit.LI 6 (Jit.icAddr e.i pc)) e.i s1).2 = s2 at *
  replace h42 : (f2 .GPR)[4]! = sp - 56 := by rw [h42]; bv_omega
  have f3' : (f2 .GPR)[3]! = e.j := by rw [gk2 3 (by decide), g3]
  have f13 : (f2 .GPR)[13]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 1)) := by rw [gk2 13 (by decide), g13]
  generalize hG2 : f2 .GPR = G2 at *
  -- mov %r13d,%edx; mov $2,%esi; mov %rbx,%rdi; call load_stack
  have e13' : gpr32 f2 13 = BitVec.ofInt 32 (d - 1) := by
    unfold gpr32; rw [hG2, f13]; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega
  xstep Hc
  rw [e13'] at hgpr
  xstep Hc
  xstep Hc
  ihave ⟨⟨%v2, Q2⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 56 - 8) v2]
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40fc6a#64 := ⟨_, rfl⟩
  xstep Hc with Q2 writes (bytesOf 8 ra3)
  all_goals try (first | rw [h42] | (xreg; rw [h42]))
  all_goals try (subst hra3; mside)
  rw [bytesOf_qword ra3]
  have h4d : (f2 .GPR)[4]! = sp - 56 - 8 := by xreg; rw [h42]
  have hce : XGC e f2 &load_stack#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact f3'⟩
  have hl3 := Sep.xg_loadStack_len 2 (d - 1) e.i s2
  ihave HS := load_stack_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f2) (s := s2) (rd := 2)
    (k := d - 1) hce (by omega) (by xreg; rfl)
    (by xreg; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega) (by decide) (by omega) (by omega) (fun _ _ => by omega) (by omega)
  iapply (xgspec_call (ra := ra3) h4d (by bv_omega)) $$ HS HP HW Q2
  iintro %f3 %⟨⟨hcfg3, hrip3, h43, hk3⟩, -⟩ HW
  have hfk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G2[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | simp (disch := decide) only [vector_set!_getElem!_ne]
  have gk3 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G1[i]! := fun i hi => by rw [hk3 i hi, hfk i hi, gk2 i hi]
  clear hgpr hcfg hrip hce hfk hk3 h4d
  subst hra3
  generalize hs3 : (Jit.jexec (Jit.loadStack 2 (d - 1)) e.i s2).2 = s3 at *
  replace h43 : (f3 .GPR)[4]! = sp - 56 := by rw [h43]; bv_omega
  have f3'' : (f3 .GPR)[3]! = e.j := by rw [gk3 3 (by decide), g3]
  generalize hG3 : f3 .GPR = G3 at *
  -- lea 0x4(%rsp),%rcx; mov $6,%edx; mov %rbx,%rdi; mov $7,%esi; call gen_ic_check
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨⟨%v3, Q3⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 56 - 8) v3]
  obtain ⟨ra4, hra4⟩ : ∃ v : BitVec 64, v = 0x40fc81#64 := ⟨_, rfl⟩
  xstep Hc with Q3 writes (bytesOf 8 ra4)
  all_goals try (first | rw [h43] | (xreg; rw [h43]))
  all_goals try (subst hra4; mside)
  rw [bytesOf_qword ra4]
  have h4d : (f3 .GPR)[4]! = sp - 56 - 8 := by xreg; rw [h43]
  have hce : XGC e f3 &gen_ic_check#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact f3''⟩
  ihave HS := gen_ic_check_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f3) (s := s3)
    (obj := 7) (ic := 6) (miss := sp - 56 + 4) hce (by omega) (by xreg; rfl) (by xreg; rfl) (by xreg; rw [h43]; rfl)
    (by decide) (by decide) (by omega)
  ihave P1 := (show ptsN (sp - 48) (.own 1) rwPerm 8 w1 ⊢ ptsN (sp - 56 + 8) (.own 1) rwPerm 8 w1 by
    rw [show sp - 56 + 8 = sp - 48 by bv_omega]) $$ P1
  ihave ⟨PX, PA⟩ := xsp_frame_open (a := sp - 56) (w0 := w0) (w1 := w1) $$ [P0 P1]
  · isplitl [P0]
    · iexact P0
    · iexact P1
  iapply (xgspecR_call (ra := ra4) h4d (by bv_omega)) $$ HS HP HW PA Q3
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ ⟨%⟨hr4, hml⟩, Hm⟩ HW
  have hfk : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G3[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | simp (disch := decide) only [vector_set!_getElem!_ne]
  have gk4 : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = G1[i]! := fun i hi => by rw [hk4 i hi, hfk i hi, gk3 i hi]
  clear hgpr hcfg hrip hce hfk hk4 h4d
  subst hra4
  have hl4 := Jit.xgrow_genIcCheck 7 6 e.i s3
  have hpos := Jit.xic_ms 7 6 e.i s3
  generalize hB : Jit.jexec (Jit.genIcCheck 7 6) e.i s3 = B at *
  obtain ⟨ms, s4⟩ := B
  dsimp only at hl4 hpos hml ⊢
  obtain ⟨x1, x2, x3, rfl⟩ : ∃ a b c, ms = [a, b, c] := by
    match ms, hml with
    | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
  replace h44 : (f4 .GPR)[4]! = sp - 56 := by rw [h44]; bv_omega
  -- the hit path, the miss patching and the helper call
  rw [show List.map (BitVec.ofNat 32) [x1, x2, x3] = [BitVec.ofNat 32 x1, BitVec.ofNat 32 x2, BitVec.ofNat 32 x3]
    from rfl]
  ihave ⟨M0, M1, M2⟩ := xgp_miss_open $$ Hm
  iapply (xsp_mid (e := e) (Φ := Φ) (E := E) (m := n - 8 + 1) (f := f4) (s := s4) (c := sp - 56)
    (G0 := (f4 .GPR).set! 14 3#64) (a := x1) (b := x2) (d := x3) (by omega) hcfg4 hrip4
    h44 (by bv_omega)
    (fun i _ h14 => by simp (disch := omega) only [vector_set!_getElem!_ne])
    (by simp (disch := decide) only [vector_set!_getElem!_ne]; rw [gk4 3 (by decide), g3])
    (by simp (disch := decide) only [vector_set!_getElem!_self])
    hr4 hpos (by omega)) $$ Hc HP HW M0 M1 M2
  iintro %f5 %⟨hcfg5, hrip5, h45, hk5⟩ Cells HW
  have gG : ∀ i ∈ calleeSaved, i ≠ 13 → i ≠ 14 → (f5 .GPR)[i]! = G1[i]! := by
    intro i hi h13 h14
    rw [hk5 i hi h13]
    simp (disch := omega) only [vector_set!_getElem!_ne]
    rw [gk4 i hi]
  have g3 : (f5 .GPR)[3]! = e.j := by rw [gG 3 (by decide) (by decide) (by decide), g3]
  have g5 : (f5 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 2)) := by
    rw [gG 5 (by decide) (by decide) (by decide), g5]
  have g12 : (f5 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 vt := by
    rw [gG 12 (by decide) (by decide) (by decide)]; exact g12
  have g15 : (f5 .GPR)[15]! = Gr[15]! := by rw [gG 15 (by decide) (by decide) (by decide), g15]
  clear gG gk2 gk3 gk4 hk5 hpos hr4 hcfg4 hrip4 h44
  have hl5 := xspMid_len [x1, x2, x3] e.i s4
  generalize hs5 : xspMid [x1, x2, x3] e.i s4 = s5 at *
  generalize hG5 : f5 .GPR = G5 at *
  -- mov %r12d,%ecx; mov %ebp,%edx; mov %rbx,%rdi; xor %esi,%esi; call store_stack
  have e12 : gpr32 f5 12 = BitVec.ofNat 32 vt := by unfold gpr32; rw [hG5]; exact g12
  xstep Hc
  rw [e12] at hgpr
  have e5 : gpr32 f5 5 = BitVec.ofInt 32 (d - 2) := by
    unfold gpr32; xreg; rw [g5]; generalize BitVec.ofInt 32 (d - 2) = x; bv_omega
  xstep Hc
  rw [e5] at hgpr
  xstep Hc
  xstep Hc
  ihave ⟨⟨%v4, Q4⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 56 - 8) v4]
  obtain ⟨ra5, hra5⟩ : ∃ v : BitVec 64, v = 0x40feab#64 := ⟨_, rfl⟩
  xstep Hc with Q4 writes (bytesOf 8 ra5)
  all_goals try (first | rw [h45] | (xreg; rw [h45]))
  all_goals try (subst hra5; mside)
  rw [bytesOf_qword ra5]
  have h4d : (f5 .GPR)[4]! = sp - 56 - 8 := by xreg; rw [h45]
  have hce : XGC e f5 &store_stack#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  ihave HS := store_stack_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f5) (s := s5) (rs := 0)
    (k := d - 2) (t := vt) hce (by omega) (by xreg; rfl)
    (by xreg; generalize BitVec.ofInt 32 (d - 2) = x; bv_omega)
    (by xreg; generalize BitVec.ofNat 32 vt = x; bv_omega) (by decide) (by omega) (by omega) (by omega) (by omega)
  iapply (xgspec_call (ra := ra5) h4d (by bv_omega)) $$ HS HP HW Q4
  iintro %f6 %⟨⟨hcfg6, hrip6, h46, hk6⟩, -⟩ HW
  have hfk : ∀ i ∈ calleeSaved, (f5 .GPR)[i]! = G5[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | simp (disch := decide) only [vector_set!_getElem!_ne]
  have a15 : (f6 .GPR)[15]! = Gr[15]! := by rw [hk6 15 (by decide), hfk 15 (by decide), g15]
  clear hgpr hcfg hrip hce hfk hk6 h4d g15
  subst hra5
  generalize hs6 : (Jit.jexec (Jit.storeStack 0 (d - 2) vt) e.i s5).2 = s6 at *
  replace h46 : (f6 .GPR)[4]! = sp - 56 := by rw [h46]; bv_omega
  generalize hG6 : f6 .GPR = G6 at *
  -- add $0x10,%rsp
  xstep Hc
  have a4 : (f6 .GPR)[4]! = sp - 40 := by xreg; rw [h46]; bv_omega
  replace a15 : (f6 .GPR)[15]! = Gr[15]! := by xreg; exact a15
  clear hgpr
  generalize hG7 : f6 .GPR = G7 at *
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
  have a4' : (f6 .GPR)[4]! = sp := by xreg; rw [a4, hpb, hpc', hpd, hpe, hpg]
  have a4'' : G7[4]! + 8 + 8 + 8 + 8 + 8 = sp := by rw [a4, hpb, hpc', hpd, hpe, hpg]
  xstep Hc with Hr (v := ra)
  all_goals try (first | rw [a4'] | rw [a4''])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f6 := by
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
  ihave ⟨%u0, %u1, C0, C1⟩ := xsp_frame_close $$ [PX Cells]
  · iframe
  iapply Hk $$ %f6 %hret [HW C0 C1 P2 P3 P4 P5 P6] Hr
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
