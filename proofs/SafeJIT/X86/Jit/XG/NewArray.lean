import SafeJIT.X86.Jit.XG.NewArrayG
import SafeJIT.X86.Jit.XG.Call

/-! `gen_new_array` (`src/x86_64/jit.c`): proof of `gen_new_array_spec`: the `LEA` is emitted
inline (`xna_s1`, `xna_s2`, `xna_L3`), then an `LI` call, a `call_helper` call and a tail call to
`store_stack`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xna_emitB (q : Nat) (hq : 8 * q < 2 ^ 31) :
    Jit.emitB 0 1 0x8d 7 true 3 ((8 * q : Nat) : Int) = [0x48#8, 0x8d#8] ++ xnaLea q := by
  unfold Jit.emitB Jit.memB xnaLea
  have hr : Jit.rexOf 1 7 3 = 0x48 := by decide
  simp only [hr]
  by_cases h0 : q = 0
  · subst h0; decide
  by_cases h1 : 8 * q < 128
  · have hm : Jit.modOf 3 ((8 * q : Nat) : Int) = 1 := by
      unfold Jit.modOf; rw [if_neg (by omega), if_pos (by omega)]
    simp only [hm, if_neg h0, if_pos h1]
    simp [Jit.RSP]
    apply BitVec.eq_of_toNat_eq; simp; omega
  · have hm : Jit.modOf 3 ((8 * q : Nat) : Int) = 2 := by
      unfold Jit.modOf; rw [if_neg (by omega), if_neg (by omega)]
    simp only [hm, if_neg h0, if_neg h1]
    simp [Jit.RSP]
    congr 1

theorem xna_k (d : Int) (na : Nat) :
    BitVec.ofInt 32 d - BitVec.ofNat 32 na = BitVec.ofInt 32 (d - na) := by
  rw [show d - na = d + -(na : Int) by omega]
  simp only [BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.sub_eq_add_neg]

theorem xna_q (nl q : Nat) (k : Int) (hq : (q : Int) = nl + k) :
    BitVec.ofNat 32 nl + BitVec.ofInt 32 k = BitVec.ofNat 32 q := by
  rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add, hq]

theorem xnaLea_len (q : Nat) : (xnaLea q).length ≤ 5 := by
  unfold xnaLea; by_cases h0 : q = 0 <;> by_cases h1 : 8 * q < 128 <;> simp [h0, h1, Jit.le32]

variable [G : EngineGS]

variable [SafeJIT.Holds li_spec.Stmt] [SafeJIT.Holds call_helper_spec.Stmt]
  [SafeJIT.Holds store_stack_spec.Stmt] [SafeJIT.Holds xrealloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
spec_holds gen_new_array_spec := by
  have hnl := e.hnl
  have hms := e.hms
  obtain ⟨q, hq⟩ : ∃ q : Nat, (q : Int) = e.fi.fc.nlocals + (d - na) := ⟨Int.toNat ((e.fi.fc.nlocals : Int) + (d - (na : Int))), by omega⟩
  have hm : Jit.jexec (Jit.genNewArray na d) e.i s =
      Jit.jexec (Jit.storeStack 0 (d - na) 0) e.i
        (Jit.jexec (Jit.callHelper 6) e.i
          (Jit.jexec (Jit.LI 6 na) e.i
            { s with buf := s.buf ++ [0x48#8, 0x8d#8] ++ xnaLea q }).2).2 := by
    have : Jit.jexec (Jit.genNewArray na d) e.i s =
      Jit.jexec (Jit.storeStack 0 (d - na) 0) e.i
        (Jit.jexec (Jit.callHelper 6) e.i
          (Jit.jexec (Jit.LI 6 na) e.i
            (Jit.jexec (Jit.emit 0 1 0x8d 7 true 3 ((e.fi.fc.nlocals + (d - na)) * 8)) e.i s).2).2).2 := by
      rw [← e.hfc]; rfl
    rw [this, Jit.jexec_emit, show ((e.fi.fc.nlocals : Int) + (d - na)) * 8 = ((8 * q : Nat) : Int) by omega,
      xna_emitB q (by omega), List.append_assoc]
  unfold XGSpec XGSpecR
  rw [hm]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40d9e0#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xnaCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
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
  -- push r15
  rw [ptsN_eq_bytes 8 (sp - 8) w6]
  xstep Hc with P6 writes (bytesOf 8 Gr[15]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  -- sub %esi,%edx
  have e2 : gpr32 f 2 = BitVec.ofInt 32 d := by unfold gpr32; xreg; exact h2
  have e6 : gpr32 f 6 = BitVec.ofNat 32 na := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e2, e6, xna_k] at hgpr
  -- push r14
  rw [ptsN_eq_bytes 8 (sp - 16) w5, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P5 writes (bytesOf 8 Gr[14]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- push r13
  rw [ptsN_eq_bytes 8 (sp - 24) w4, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P4 writes (bytesOf 8 Gr[13]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- push r12
  rw [ptsN_eq_bytes 8 (sp - 32) w3, show sp - 32 = sp - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P3 writes (bytesOf 8 Gr[12]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- mov %edx,%r12d
  have e2 : gpr32 f 2 = BitVec.ofInt 32 (d - na) := by unfold gpr32; xreg; simp
  xstep Hc
  rw [e2] at hgpr
  -- push rbp
  rw [ptsN_eq_bytes 8 (sp - 40) w2, show sp - 40 = sp - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- mov %esi,%ebp
  have e6 : gpr32 f 6 = BitVec.ofNat 32 na := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6] at hgpr
  -- push rbx
  rw [ptsN_eq_bytes 8 (sp - 48) w1, show sp - 48 = sp - 8 - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P1 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- mov %rdi,%rbx; sub $8,%rsp
  xstep Hc
  xstep Hc
  rw [show sp - 8 - 8 - 8 - 8 - 8 - 8 = sp - 48 by bv_omega, show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega,
    show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega, show sp - 8 - 8 - 8 = sp - 24 by bv_omega,
    show sp - 8 - 8 = sp - 16 by bv_omega]
  -- mov (%rdi),%rax
  have h7' : (f .GPR)[7]! = e.j := by xreg; exact h7
  ihave #Hnl := gP_nl $$ HP
  ihave #Hnb := (show ptsN (e.fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 e.fi.fc.nlocals) ⊢
      bytesQ (e.fp + 20#64) .discard rwPerm (bytesOf 4 (BitVec.ofNat 32 e.fi.fc.nlocals)) by
    rw [ptsN_eq_bytes]) $$ Hnl
  ihave ⟨Hfn, HWc⟩ := xgW_fn $$ HW
  rw [ptsN_eq_bytes 8 e.j e.fp]
  xstep Hc with Hfn (v := e.fp)
  all_goals try (first | rw [h7] | rw [h7'])
  all_goals try pside
  have h0 : (f .GPR)[0]! = e.fp := by xreg
  xstep Hc with Hnb (v := BitVec.ofNat 32 e.fi.fc.nlocals)
  all_goals try (rw [h0])
  all_goals try pside
  -- add %edx,%r14d
  have e14 : gpr32 f 14 = BitVec.ofNat 32 e.fi.fc.nlocals := by unfold gpr32; xreg; simp
  have e2 : gpr32 f 2 = BitVec.ofInt 32 (d - na) := by unfold gpr32; xreg; simp
  xstep Hc
  rw [e14, e2, xna_q _ _ _ hq] at hgpr
  ihave HW := HWc $$ Hfn
  -- open the buffer
  ihave ⟨Hs, Hos, HB, Cl⟩ := xq6p_open (n := n - 7) (by omega) $$ HW
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xq6p_open_buf $$ HB
  ihave ⟨%hle, Bc⟩ := xq6p_gbuf_len $$ Bc
  -- movslq 0x10(%rdi),%rdx
  have h7' : (f .GPR)[7]! = e.j := by xreg; exact h7
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (first | rw [h7] | rw [h7'] | (xreg; rw [h7']))
  all_goals try pside
  -- mov 0x8(%rdi),%rdi
  rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
  xstep Hc with Hpb (v := b)
  all_goals try (first | rw [h7] | rw [h7'] | (xreg; rw [h7']))
  all_goals try pside
  -- lea 0(,%r14,8),%r13d
  xstep Hc
  have g13 : (f .GPR)[13]! = BitVec.ofNat 64 (8 * q) := by
    xreg
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  have g14 : (f .GPR)[14]! = BitVec.ofNat 64 q := by
    xreg; apply BitVec.eq_of_toNat_eq; simp; omega
  have g3 : (f .GPR)[3]! = e.j := by xreg; exact h7
  have g7 : (f .GPR)[7]! = b := by xreg
  have g2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by
    xreg; rw [cs_sext_ofNat (by omega)]
  have g4 : (f .GPR)[4]! = sp - 56 := by xreg; bv_omega
  have g5 : (f .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofNat 32 na) := by xreg
  have g12 : (f .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - na)) := by xreg
  have g15 : (f .GPR)[15]! = Gr[15]! := by xreg
  clear hgpr
  have hs1 := xna_s1 (e := e) (Φ := Φ) (E := E) (m := n - 7) (s := s) (c := sp - 56) (b := b) (cap := cap)
    (G0 := f .GPR) hcfg hrip g4 (fun _ _ => rfl) g3 g7 g2 hle hc1 (by omega)
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hlen := ptsN_of_bytes $$ Hlen
  iapply hs1 $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ HW
  iapply (xna_s2 (e := e) (Φ := Φ) (E := E) (m := n - 7) (G0 := f .GPR) (by omega) hcfg1 hrip1 h41 hk1 g3
    (by simp; omega)) $$ Hc HP HW
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ HW
  iapply (xna_L3 (e := e) (Φ := Φ) (E := E) (m := n - 7) (G0 := f .GPR) (q := q) (by omega) hcfg2 hrip2 h42 hk2
    g3 g14 g13 (by omega) (by simp; omega)) $$ Hc HP HW
  have hb : { { { s with buf := s.buf ++ [0x48#8] } with buf := { s with buf := s.buf ++ [0x48#8] }.buf ++ [0x8d#8] } with
      buf := { { s with buf := s.buf ++ [0x48#8] } with buf := { s with buf := s.buf ++ [0x48#8] }.buf ++ [0x8d#8] }.buf ++
        xnaLea q } = { s with buf := s.buf ++ [0x48#8, 0x8d#8] ++ xnaLea q } := by simp
  rw [hb, g5, g12]
  iintro %f3 %⟨hcfg3, hrip3, h43, h33, h53, h123⟩ HW
  have hl1 : (s.buf ++ [0x48#8, 0x8d#8] ++ xnaLea q).length ≤ s.buf.length + 7 := by
    have := xnaLea_len q; simp; omega
  generalize hs1 : { s with buf := s.buf ++ [0x48#8, 0x8d#8] ++ xnaLea q } = s1 at *
  replace hl1 : s1.buf.length ≤ s.buf.length + 7 := by rw [← hs1]; exact hl1
  rw [hsp] at hn8
  clear hcfg hrip hcfg1 hrip1 h41 hk1 hcfg2 hrip2 h42 hk2 g2 g7 g13 g14 g4 g5 g12 g15 g3
  generalize hG3 : f3 .GPR = G3 at *
  -- movslq %ebp,%rdx
  have e5 : gpr32 f3 5 = BitVec.ofInt 32 (na : Int) := by
    unfold gpr32; rw [hG3, h53, BitVec.ofInt_natCast]; simp
  xstep Hc
  rw [e5, xq6_sext _ (by omega) (by omega)] at hgpr
  -- mov %rbx,%rdi; mov $6,%esi; call LI
  xstep Hc
  xstep Hc
  rw [show n - 7 = n - 8 + 1 by omega]
  ihave ⟨⟨%v0, Q0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 56 - 8) v0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40da72#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra1)
  all_goals try (rw [h43])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f3 .GPR)[4]! = sp - 56 - 8 := by xreg; rw [h43]
  have hce : XGC e f3 &LI#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h33⟩
  have hl2 := Jit.xgrow_LI 6 na e.i s1
  ihave HS := li_g (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f3) (s := s1) (d := 6)
    (v := na) hce (by omega) (by xreg; rfl) (by xreg) (by decide) (by omega) (by omega) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW Q0
  iintro %f4 %⟨⟨hcfg4, hrip4, h44, hk4⟩, -⟩ HW
  have hfk : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G3[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | simp (disch := decide) only [vector_set!_getElem!_ne]
  have g3 : (f4 .GPR)[3]! = e.j := by rw [hk4 3 (by decide), hfk 3 (by decide), h33]
  have g12 : (f4 .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - na)) := by
    rw [hk4 12 (by decide), hfk 12 (by decide), h123]
  clear hgpr hcfg hrip hce hfk hk4 h4d
  subst hra1
  generalize hs2 : (Jit.jexec (Jit.LI 6 na) e.i s1).2 = s2 at *
  replace h44 : (f4 .GPR)[4]! = sp - 56 := by rw [h44]; bv_omega
  generalize hG4 : f4 .GPR = G4 at *
  -- mov %rbx,%rdi; mov $6,%esi; call call_helper
  xstep Hc
  xstep Hc
  ihave ⟨⟨%v0, Q0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 56 - 8) v0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40da7f#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra1)
  all_goals try (rw [h44])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f4 .GPR)[4]! = sp - 56 - 8 := by xreg; rw [h44]
  have hce : XGC e f4 &call_helper#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  ihave HS := call_helper_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f4) (s := s2)
    hce (by omega) (show (f4 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 6 by xreg; rfl) (by decide) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW Q0
  iintro %f5 %⟨⟨hcfg5, hrip5, h45, hk5⟩, -⟩ HW
  have hfk : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = G4[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | simp (disch := decide) only [vector_set!_getElem!_ne]
  replace g3 : (f5 .GPR)[3]! = e.j := by rw [hk5 3 (by decide), hfk 3 (by decide), g3]
  replace g12 : (f5 .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - na)) := by
    rw [hk5 12 (by decide), hfk 12 (by decide), g12]
  clear hgpr hcfg hrip hce hfk hk5 h4d
  subst hra1
  generalize hs3 : (Jit.jexec (Jit.callHelper 6) e.i s2).2 = s3 at *
  have hl3 := xq6_callHelper_len 6 e.i s2
  rw [hs3] at hl3
  replace h45 : (f5 .GPR)[4]! = sp - 56 := by rw [h45]; bv_omega
  generalize hG5 : f5 .GPR = G5 at *
  -- add $8,%rsp; mov %r12d,%edx; mov %rbx,%rdi; xor %ecx,%ecx
  xstep Hc
  have e12 : gpr32 f5 12 = BitVec.ofInt 32 (d - na) := by
    unfold gpr32; xreg; rw [g12]; generalize BitVec.ofInt 32 (d - na) = x; bv_omega
  xstep Hc
  rw [e12] at hgpr
  xstep Hc
  xstep Hc
  have a4 : (f5 .GPR)[4]! = sp - 48 := by xreg; rw [h45]; bv_omega
  have a7 : (f5 .GPR)[7]! = e.j := by xreg; exact g3
  have a1 : (f5 .GPR)[1]! = 0 := by xreg; rfl
  have a2 : (f5 .GPR)[2]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - na)) := by xreg
  clear hgpr
  generalize hG6 : f5 .GPR = G6 at *
  -- pop %rbx; xor %esi,%esi
  xstep Hc with P1 (v := Gr[3]!)
  all_goals try (rw [a4])
  all_goals try mside
  xstep Hc
  -- pop %rbp; pop %r12; pop %r13; pop %r14; pop %r15
  have hpa : sp - 48 + 8 = sp - 40 := by bv_omega
  have hpb : sp - 40 + 8 = sp - 32 := by bv_omega
  have hpc : sp - 32 + 8 = sp - 24 := by bv_omega
  have hpd : sp - 24 + 8 = sp - 16 := by bv_omega
  have hpe : sp - 16 + 8 = sp - 8 := by bv_omega
  xstep Hc with P2 (v := Gr[5]!)
  all_goals try (simp only [hgpr, a4, hpa])
  all_goals try (xreg; rw [a4, hpa]; done)
  all_goals try mside
  xstep Hc with P3 (v := Gr[12]!)
  all_goals try (rw [a4, hpa, hpb])
  all_goals try mside
  xstep Hc with P4 (v := Gr[13]!)
  all_goals try (rw [a4, hpa, hpb, hpc])
  all_goals try mside
  xstep Hc with P5 (v := Gr[14]!)
  all_goals try (rw [a4, hpa, hpb, hpc, hpd])
  all_goals try mside
  xstep Hc with P6 (v := Gr[15]!)
  all_goals try (rw [a4, hpa, hpb, hpc, hpd, hpe])
  all_goals try mside
  -- jmp store_stack
  xstep Hc
  have hsp4 : (f5 .GPR)[4]! = Gr[4]! := by xreg; rw [a4, hsp]; bv_omega
  have hcs : ∀ i ∈ calleeSaved, (f5 .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hcs' : XGC e f5 &store_stack#64 := ⟨hcfg, hrip, by rw [hsp4, hsp]; exact hal, by xreg; exact a7⟩
  ihave P1 := ptsN_of_bytes $$ P1
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P4 := ptsN_of_bytes $$ P4
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P6 := ptsN_of_bytes $$ P6
  rw [show n - 8 + 1 = n - 7 by omega]
  ihave HW := xgW_pop (e := e) (sp := sp) (n := n) (s := s3) 7 (by omega) (by omega) $$ [HW P0 P1 P2 P3 P4 P5 P6]
  · rw [show sp - BitVec.ofNat 64 (8 * 7) = sp - 56 from rfl]
    iframe HW
    iapply slots_succ.2
    isplitl [P0]
    · iexists _; iexact P0
    rw [show sp - 56 + 8 = sp - 48 by bv_omega]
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
    rw [hpc]
    iapply slots_succ.2
    isplitl [P4]
    · iexists _; iexact P4
    rw [hpd]
    iapply slots_succ.2
    isplitl [P5]
    · iexists _; iexact P5
    rw [hpe]
    iapply slots_succ.2
    isplitl [P6]
    · iexists _; iexact P6
    iapply slots_zero
  have T := xgspec_tail (e := e) (Φ := Φ) (E := E) (n := n) (s := s3) (G0 := Gr)
    (m := Jit.storeStack 0 (d - na) 0) (r := noRes) (ra := ra) (dq' := dq) (pm' := pm)
    (R := fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (Jit.jexec (Jit.storeStack 0 (d - na) 0) e.i s3).2))
    hsp4 hcs hpm
  rw [hsp] at T
  ihave HS := store_stack_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f5) (s := s3) (rs := 0)
    (k := d - na) (t := 0)
    hcs' (by omega) (by xreg; rfl) (by xreg; rw [a2]; generalize BitVec.ofInt 32 (d - na) = x; bv_omega)
    (by xreg; rw [a1]; rfl) (by decide) (by omega) (by omega) (by decide) (by omega)
  iapply T $$ HS HP HW Hr Hk
  iintro %f' %_ HW
  isplitr
  · ipureintro; trivial
  iexact HW
