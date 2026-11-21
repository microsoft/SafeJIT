import SafeJITX86.Jit.XGenBuf
import SafeJITX86.Jit.XG.Arr
import SafeJITX86.Jit.XG.Call
import SafeJITX86.Jit.XG.Strat
import SafeJITX86.Jit.XG.Grow
import SafeJITX86.Jit.Intf.XGenLeaf
import SafeJITX86.Jit.Intf.XGenOps
import SafeJITX86.Sep.StepTac
import SafeJITX86.Sep.LeafPtsN
import SafeJITX86.Sep.CompState

/-! `gen_get_length` (`src/x86_64/jit.c`): proof of `gen_get_length_spec`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `gen_get_length`, `0x40f7f0`–`0x40f88e`. -/
def xglenCode : List Byte :=
  [0x41, 0x54, 0x41, 0x89, 0xf4, 0xbe, 0x07, 0x00, 0x00, 0x00, 0x55, 0x8d, 0x6a, 0xff, 0x53, 0x89,
   0xea, 0x48, 0x89, 0xfb, 0xe8, 0x27, 0xd8, 0xff, 0xff, 0x48, 0x8b, 0x03, 0x44, 0x89, 0xe2, 0x48,
   0x8b, 0x70, 0x50, 0x48, 0x8b, 0x78, 0x20, 0xe8, 0x44, 0xc3, 0xff, 0xff, 0x83, 0xf8, 0x04, 0x74,
   0x1f, 0x48, 0x89, 0xdf, 0xbe, 0x05, 0x00, 0x00, 0x00, 0xe8, 0x42, 0xc7, 0xff, 0xff, 0x89, 0xea,
   0x48, 0x89, 0xdf, 0x31, 0xc9, 0x5b, 0x31, 0xf6, 0x5d, 0x41, 0x5c, 0xe9, 0x20, 0xd4, 0xff, 0xff,
   0x89, 0xea, 0x48, 0x89, 0xdf, 0xbe, 0x07, 0x00, 0x00, 0x00, 0xe8, 0xd1, 0xfc, 0xff, 0xff, 0x6a,
   0x04, 0xb9, 0x8b, 0x00, 0x00, 0x00, 0x31, 0xd2, 0x6a, 0x07, 0x48, 0x89, 0xdf, 0x41, 0xb9, 0x01,
   0x00, 0x00, 0x00, 0x45, 0x31, 0xc0, 0x31, 0xf6, 0xe8, 0x53, 0xc9, 0xff, 0xff, 0x48, 0x89, 0xdf,
   0x31, 0xf6, 0xe8, 0x99, 0xd3, 0xff, 0xff, 0x58, 0x48, 0x89, 0xdf, 0x5a, 0xb9, 0x01, 0x00, 0x00,
   0x00, 0x5b, 0x89, 0xea, 0x31, 0xf6, 0x5d, 0x41, 0x5c, 0xe9, 0xd2, 0xd3, 0xff, 0xff]

theorem xq6_m1 (d : Int) : BitVec.ofInt 32 d - 1 = BitVec.ofInt 32 (d - 1) := by
  rw [show d - 1 = d + -1 by omega]
  simp only [BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
  rfl

theorem xq6_strat_eq : ∀ S < 16, (BitVec.ofBool (BitVec.ofNat 32 S - 4#32 == 0) = 1#1 ↔ S = 4) := by
  decide

theorem xq6_strategy_lt (i : Jit.JIn) (pc : Nat) : Jit.strategy i pc < 16 := by
  unfold Jit.strategy
  dsimp only
  repeat' split
  all_goals decide

variable [G : EngineGS]

theorem xglenCode_code : textCode ⊢ codeAt 0x40f7f0#64 xglenCode := textCode_code (by decide +kernel)

variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds strategy_spec.Stmt]
  [SafeJIT.Holds call_helper_spec.Stmt] [SafeJIT.Holds store_stack_spec.Stmt]
  [SafeJIT.Holds load_stack_spec.Stmt] [SafeJIT.Holds guard_array_spec.Stmt]
  [SafeJIT.Holds box_int_spec.Stmt]

set_option hygiene false in
/-- The callee-saved registers survive a `Vector.set!` chain that misses them. -/
macro "xq6_cs" : tactic => `(tactic|
  (intro i hi
   rw [hgpr]
   simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
   rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
     first | contradiction | simp (disch := decide) only [vector_set!_getElem!_ne]))

set_option maxHeartbeats 16000000 in
spec_holds gen_get_length_spec := by
  have hm : Jit.jexec (Jit.genGetLength pc d) e.i s =
      Jit.jexec (if Jit.strategy e.i pc ≠ 4 then
          (Jit.callHelper 5 >>= fun _ => Jit.storeStack 0 (d - 1) 0)
        else (Jit.guardArray 7 (d - 1) >>= fun _ => Jit.emit 0 0 0x8b 0 true 7 4 >>= fun _ =>
          Jit.boxInt 0 >>= fun _ => Jit.storeStack 0 (d - 1) 1)) e.i
        (Jit.jexec (Jit.loadStack 7 (d - 1)) e.i s).2 := rfl
  unfold XGSpec XGSpecR
  rw [hm]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40f7f0#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hms := e.hms
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xglenCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  have hn8' : 8 * n ≤ sp.toNat := by rw [← hsp]; exact hn8
  rw [hsp]
  ihave ⟨Hf, HW⟩ := xgW_push 3 (by omega) $$ HW
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 by rfl, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega, show n - 3 = n - 4 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  -- push r12
  rw [ptsN_eq_bytes 8 (sp - 8) w3]
  xstep Hc with P3 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  -- mov %esi,%r12d; mov $7,%esi
  have e6 : gpr32 f 6 = BitVec.ofNat 32 pc := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6] at hgpr
  xstep Hc
  -- push rbp
  rw [ptsN_eq_bytes 8 (sp - 16) w2, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- lea -1(%rdx),%ebp
  xstep Hc
  -- push rbx
  rw [ptsN_eq_bytes 8 (sp - 24) w1, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P1 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- mov %ebp,%edx; mov %rdi,%rbx
  have e5 : gpr32 f 5 = BitVec.ofInt 32 (d - 1) := by
    unfold gpr32; xreg; rw [← xq6_m1, ← h2]; generalize Gr[2]! = x; bv_omega
  xstep Hc
  rw [e5] at hgpr
  xstep Hc
  -- call load_stack
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f809#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1, show sp - 8 - 8 - 8 - 8 = sp - 24 - 8 by bv_omega,
    show sp - 8 - 8 - 8 = sp - 24 by bv_omega, show sp - 8 - 8 = sp - 16 by bv_omega]
  have h4d : (f .GPR)[4]! = sp - 24 - 8 := by xreg; bv_omega
  have hce : XGC e f &load_stack#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h7⟩
  ihave HS := load_stack_spec (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f) (s := s) (rd := 7)
    (k := d - 1) hce (by omega) (by xreg; rfl)
    (by xreg; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega) (by decide) (by omega) (by omega) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have hfk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5 h12
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | simp (disch := decide) only [vector_set!_getElem!_ne]
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact h7
  have g5 : (f2 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 1)) := by
    rw [hk2 5 (by decide)]; xreg; rw [← xq6_m1, ← h2]; generalize Gr[2]! = x; bv_omega
  have g12 : (f2 .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofNat 32 pc) := by rw [hk2 12 (by decide)]; xreg
  have gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f2 .GPR)[i]! = Gr[i]! := fun i hi h3 h5 h12 => by
    rw [hk2 i hi, hfk i hi h3 h5 h12]
  clear hgpr hcfg hrip hce hfk hk2 h4d
  subst hra1
  have hl1 := Sep.xg_loadStack_len 7 (d - 1) e.i s
  generalize hs1 : (Jit.jexec (Jit.loadStack 7 (d - 1)) e.i s).2 = s1 at *
  replace h42 : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; bv_omega
  generalize hG2 : f2 .GPR = G2 at *
  -- mov (%rbx),%rax; mov %r12d,%edx
  ihave ⟨Hfn, HWc⟩ := xgW_fn $$ HW
  rw [ptsN_eq_bytes 8 e.j e.fp]
  xstep Hc with Hfn (v := e.fp)
  all_goals try (rw [g3])
  all_goals try pside
  have h0 : (f2 .GPR)[0]! = e.fp := by xreg
  ihave HW := HWc $$ Hfn
  have e12 : gpr32 f2 12 = BitVec.ofNat 32 pc := by
    unfold gpr32; xreg; rw [g12]; generalize BitVec.ofNat 32 pc = x; bv_omega
  xstep Hc
  rw [e12] at hgpr
  -- mov 0x50(%rax),%rsi; mov 0x20(%rax),%rdi
  ihave #Hfb := (gP_fn.trans xq6_fnRo_fbP) $$ HP
  ihave #Hfbb := (show ptsN (e.fp + 80#64) .discard rwPerm 8 e.fi.fbP ⊢
      bytesQ (e.fp + 80#64) .discard rwPerm (bytesOf 8 e.fi.fbP) by rw [ptsN_eq_bytes]) $$ Hfb
  xstep Hc with Hfbb (v := e.fi.fbP)
  all_goals try (rw [h0])
  all_goals try pside
  ihave #Hcp := (gP_fn.trans xq6_fnRo_codeP) $$ HP
  ihave #Hcpb := (show ptsN (e.fp + 32#64) .discard rwPerm 8 e.fi.codeP ⊢
      bytesQ (e.fp + 32#64) .discard rwPerm (bytesOf 8 e.fi.codeP) by rw [ptsN_eq_bytes]) $$ Hcp
  xstep Hc with Hcpb (v := e.fi.codeP)
  all_goals try (xreg; rw [h0])
  all_goals try pside
  -- call strategy
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 24 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f81c#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [h42])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  iapply (xq6_strat (c := sp - 24) (pc := pc) hcfg hrip (by xreg; rw [h42]) (by bv_omega) (by bv_omega)
    (by xreg) (by xreg) (by xreg; generalize BitVec.ofNat 32 pc = x; bv_omega) hpc) $$ HP HW P0
  iintro %f3 %⟨hcfg3, hrip3, h43, hax, hk3⟩ HW
  replace g3 : (f3 .GPR)[3]! = e.j := by rw [hk3 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; xreg; exact g3
  replace g5 : (f3 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 1)) := by
    rw [hk3 5 (by decide) (by decide) (by decide) (by decide) (by decide)]; xreg; exact g5
  replace gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f3 .GPR)[i]! = Gr[i]! := fun i hi h3 h5 h12 => by
    have hx : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 7 ∧ i ≠ 6 := by simp [calleeSaved] at hi; omega
    rw [hk3 i hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1, ← gk i hi h3 h5 h12]
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  replace g12 : (f3 .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofNat 32 pc) := by
    rw [hk3 12 (by decide) (by decide) (by decide) (by decide) (by decide)]; xreg; exact g12
  clear hgpr hcfg hrip hk3
  subst hra1
  generalize hG3 : f3 .GPR = G3 at *
  -- cmp $4,%eax; je
  have e0 : gpr32 f3 0 = BitVec.ofNat 32 (Jit.strategy e.i pc) := by unfold gpr32; rw [hG3]; exact hax
  xstep Hc
  rw [e0] at hzf
  xstep Hc
  have hst := xq6_strat_eq _ (xq6_strategy_lt e.i pc)
  have hl1' : s1.buf.length + 2038 < 2 ^ 29 := by omega
  clear hl hl1
  split at hrip
  · -- `je` taken: an array
    rename_i hz
    have hS : Jit.strategy e.i pc = 4 := hst.1 hz
    rw [if_neg (by rw [hS]; decide)]
    simp only [Jit.jexec_bind]
    -- mov %ebp,%edx; mov %rbx,%rdi; mov $7,%esi; call guard_array
    have e5 : gpr32 f3 5 = BitVec.ofInt 32 (d - 1) := by
      unfold gpr32; rw [hgpr, g5]; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega
    xstep Hc
    rw [e5] at hgpr
    xstep Hc
    xstep Hc
    ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
    rw [ptsN_eq_bytes 8 (sp - 24 - 8) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f84f#64 := ⟨_, rfl⟩
    xstep Hc with P0 writes (bytesOf 8 ra1)
    all_goals try (rw [h43])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f3 .GPR)[4]! = sp - 24 - 8 := by xreg; rw [h43]
    have hce : XGC e f3 &guard_array#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
    ihave HS := guard_array_spec (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f3) (s := s1) (r := 7)
      (k := d - 1) hce (by omega) (by xreg; rfl)
      (by xreg; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega) (by decide) (by omega) (by omega) (by omega)
    iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
    iintro %f4 %⟨⟨hcfg4, hrip4, h44, hk4⟩, -⟩ HW
    have hfk : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G3[i]! := by xq6_cs
    replace g3 : (f4 .GPR)[3]! = e.j := by rw [hk4 3 (by decide), hfk 3 (by decide), g3]
    replace g5 : (f4 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 1)) := by
      rw [hk4 5 (by decide), hfk 5 (by decide), g5]
    replace gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f4 .GPR)[i]! = Gr[i]! := fun i hi h3 h5 h12 => by
      rw [hk4 i hi, hfk i hi, gk i hi h3 h5 h12]
    clear hgpr hcfg hrip hce hfk hk4 h4d
    subst hra1
    have hl2 := Jit.xgrow_guardArray 7 (d - 1) e.i s1
    generalize hs2 : (Jit.jexec (Jit.guardArray 7 (d - 1)) e.i s1).2 = s2 at *
    replace h44 : (f4 .GPR)[4]! = sp - 24 := by rw [h44]; bv_omega
    generalize hG4 : f4 .GPR = G4 at *
    -- push $4; mov $0x8b,%ecx; xor %edx,%edx; push $7
    ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
    ihave ⟨⟨%q1, Q1⟩, Hf⟩ := slots_succ.1 $$ Hf
    ihave ⟨⟨%q2, Q2⟩, -⟩ := slots_succ.1 $$ Hf
    rw [show sp - 24 - BitVec.ofNat 64 (8 * 2) = sp - 40 by bv_omega, show sp - 40 + 8 = sp - 32 by bv_omega,
      show n - 4 + 1 - 2 = n - 6 + 1 by omega]
    ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
    rw [ptsN_eq_bytes 8 (sp - 32) q2, show sp - 32 = sp - 24 - 8 by bv_omega]
    xstep Hc with Q2 writes (bytesOf 8 (4 : BitVec 64))
    all_goals try (rw [h44])
    all_goals try mside
    xstep Hc
    xstep Hc
    rw [ptsN_eq_bytes 8 (sp - 40) q1, show sp - 40 = sp - 24 - 8 - 8 by bv_omega]
    xstep Hc with Q1 writes (bytesOf 8 (7 : BitVec 64))
    all_goals try (rw [h44])
    all_goals try mside
    -- mov %rbx,%rdi; mov $1,%r9d; xor %r8d,%r8d; xor %esi,%esi; call emit
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    rw [ptsN_eq_bytes 8 (sp - 24 - 8 - 8 - 8) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f86d#64 := ⟨_, rfl⟩
    xstep Hc with P0 writes (bytesOf 8 ra1)
    all_goals try (rw [h44])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f4 .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h44]; bv_omega
    have hce : XGC e f4 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
    have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (s := s2) (va := 7) (vd := 4)
      (pfx := 0) (w := 0) (opc := 0x8b) (reg := 0) (rm := 7) (mem := true)
      (disp := 4) hce (by omega)
      (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by rfl) (by rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega))
    ihave HM := M
    rw [show sp - 24 - 8 - 8 - 8 = sp - 40 - 8 by bv_omega, show sp - 24 - 8 - 8 = sp - 40 by bv_omega,
      show sp - 24 - 8 = sp - 32 by bv_omega]
    iapply (xgspecR_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW [Q1 Q2] P0
    · unfold emitArgs
      rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
      ihave Q1 := ptsN_of_bytes $$ Q1
      ihave Q2 := ptsN_of_bytes $$ Q2
      iframe Q1 Q2
    iintro %f5 %⟨hcfg5, hrip5, h45, hk5⟩ ⟨Q1, Q2⟩ HW
    rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
    have hfk : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = G4[i]! := by xq6_cs
    replace g3 : (f5 .GPR)[3]! = e.j := by rw [hk5 3 (by decide), hfk 3 (by decide), g3]
    replace g5 : (f5 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 1)) := by
      rw [hk5 5 (by decide), hfk 5 (by decide), g5]
    replace gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f5 .GPR)[i]! = Gr[i]! := fun i hi h3 h5 h12 => by
      rw [hk5 i hi, hfk i hi, gk i hi h3 h5 h12]
    clear hgpr hcfg hrip hce hfk hk5 h4d M
    subst hra1
    have hl3 := Sep.xg_emit_len 0 0 0x8b 0 true 7 4 e.i s2
    generalize hs3 : (Jit.jexec (Jit.emit 0 0 0x8b 0 true 7 4) e.i s2).2 = s3 at *
    replace h45 : (f5 .GPR)[4]! = sp - 40 := by rw [h45]; bv_omega
    generalize hG5 : f5 .GPR = G5 at *
    -- mov %rbx,%rdi; xor %esi,%esi; call box_int
    xstep Hc
    xstep Hc
    ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
    rw [ptsN_eq_bytes 8 (sp - 40 - 8) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f877#64 := ⟨_, rfl⟩
    xstep Hc with P0 writes (bytesOf 8 ra1)
    all_goals try (rw [h45])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f5 .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h45]
    have hce : XGC e f5 &box_int#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
    ihave HS := box_int_spec (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f5) (s := s3) (r := 0)
      hce (by omega) (by xreg; rfl) (by decide) (by omega)
    iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
    iintro %f6 %⟨⟨hcfg6, hrip6, h46, hk6⟩, -⟩ HW
    have hfk : ∀ i ∈ calleeSaved, (f5 .GPR)[i]! = G5[i]! := by xq6_cs
    replace g3 : (f6 .GPR)[3]! = e.j := by rw [hk6 3 (by decide), hfk 3 (by decide), g3]
    replace g5 : (f6 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 1)) := by
      rw [hk6 5 (by decide), hfk 5 (by decide), g5]
    replace gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f6 .GPR)[i]! = Gr[i]! := fun i hi h3 h5 h12 => by
      rw [hk6 i hi, hfk i hi, gk i hi h3 h5 h12]
    clear hgpr hcfg hrip hce hfk hk6 h4d
    subst hra1
    have hl4 := Jit.xgrow_boxInt 0 e.i s3
    generalize hs4 : (Jit.jexec (Jit.boxInt 0) e.i s3).2 = s4 at *
    replace h46 : (f6 .GPR)[4]! = sp - 40 := by rw [h46]; bv_omega
    generalize hG6 : f6 .GPR = G6 at *
    -- pop %rax; mov %rbx,%rdi; pop %rdx; mov $1,%ecx
    rw [ptsN_eq_bytes 8 (sp - 40) 7, ptsN_eq_bytes 8 (sp - 32) 4]
    xstep Hc with Q1 (v := (7 : BitVec 64))
    all_goals try (rw [h46])
    all_goals try mside
    xstep Hc
    xstep Hc with Q2 (v := (4 : BitVec 64))
    all_goals try (rw [h46, show sp - 40 + 8 = sp - 32 by bv_omega])
    all_goals try mside
    xstep Hc
    have a4 : (f6 .GPR)[4]! = sp - 24 := by xreg; rw [h46]; bv_omega
    have a7 : (f6 .GPR)[7]! = e.j := by xreg; exact g3
    have a1 : (f6 .GPR)[1]! = 1 := by xreg; rfl
    have a5 : (f6 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 1)) := by xreg; exact g5
    have ak : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f6 .GPR)[i]! = Gr[i]! := by
      intro i hi h3 h5 h12
      have hx : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi h3 h5 h12
    clear hgpr
    generalize hG7 : f6 .GPR = G7 at *
    -- pop %rbx; mov %ebp,%edx; xor %esi,%esi; pop %rbp; pop %r12; jmp store_stack
    xstep Hc with P1 (v := Gr[3]!)
    all_goals try (rw [a4])
    all_goals try mside
    have e5 : gpr32 f6 5 = BitVec.ofInt 32 (d - 1) := by
      unfold gpr32; xreg; rw [a5]; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega
    xstep Hc
    rw [e5] at hgpr
    xstep Hc
    have hpa : sp - 24 + 8 = sp - 16 := by bv_omega
    have hpb : sp - 16 + 8 = sp - 8 := by bv_omega
    xstep Hc with P2 (v := Gr[5]!)
    all_goals try (simp only [hgpr, a4, hpa])
    all_goals try (xreg; rw [a4, hpa]; done)
    all_goals try mside
    xstep Hc with P3 (v := Gr[12]!)
    all_goals try (rw [a4, hpa, hpb])
    all_goals try mside
    xstep Hc
    have hsp4 : (f6 .GPR)[4]! = Gr[4]! := by xreg; rw [a4, hsp]; bv_omega
    have hcs : ∀ i ∈ calleeSaved, (f6 .GPR)[i]! = Gr[i]! := by
      intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        first | rfl | exact ak _ (by decide) (by decide) (by decide) (by decide)
    have hcs' : XGC e f6 &store_stack#64 := ⟨hcfg, hrip, by rw [hsp4, hsp]; exact hal, by xreg; exact a7⟩
    ihave Q1 := ptsN_of_bytes $$ Q1
    ihave Q2 := ptsN_of_bytes $$ Q2
    ihave P1 := ptsN_of_bytes $$ P1
    ihave P2 := ptsN_of_bytes $$ P2
    ihave P3 := ptsN_of_bytes $$ P3
    ihave HW := xgW_pop (e := e) (sp := sp - 24) (n := n - 3) (s := s4) 2 (by omega) (by bv_omega) $$ [HW Q1 Q2]
    · rw [show sp - 24 - BitVec.ofNat 64 (8 * 2) = sp - 40 by bv_omega, show n - 3 - 2 = n - 6 + 1 by omega]
      iframe HW
      iapply slots_succ.2
      isplitl [Q1]
      · iexists _; iexact Q1
      rw [show sp - 40 + 8 = sp - 32 by bv_omega]
      iapply slots_succ.2
      isplitl [Q2]
      · iexists _; iexact Q2
      iapply slots_zero
    ihave HW := xgW_pop (e := e) (sp := sp) (n := n) (s := s4) 3 (by omega) (by rw [← hsp]; omega) $$ [HW P1 P2 P3]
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
    have T := xgspec_tail (e := e) (Φ := Φ) (E := E) (n := n) (s := s4) (G0 := Gr)
      (m := Jit.storeStack 0 (d - 1) 1) (r := noRes) (ra := ra) (dq' := dq) (pm' := pm)
      (R := fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (Jit.jexec (Jit.storeStack 0 (d - 1) 1) e.i s4).2))
      hsp4 hcs hpm
    rw [hsp] at T
    ihave HS := store_stack_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f6) (s := s4) (rs := 0)
      (k := d - 1) (t := 1)
      hcs' (by omega) (by xreg; rfl) (by xreg; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega)
      (by xreg; rw [a1]; rfl) (by decide) (by omega) (by omega) (by decide) (by omega)
    iapply T $$ HS HP HW Hr Hk
    iintro %f' %_ HW
    isplitr
    · ipureintro; trivial
    iexact HW
  · -- generic
    rename_i hz
    have hS : Jit.strategy e.i pc ≠ 4 := fun h => hz (hst.2 h)
    rw [if_pos hS]
    simp only [Jit.jexec_bind]
    -- mov %rbx,%rdi; mov $5,%esi; call call_helper
    xstep Hc
    xstep Hc
    ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
    rw [ptsN_eq_bytes 8 (sp - 24 - 8) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f82e#64 := ⟨_, rfl⟩
    xstep Hc with P0 writes (bytesOf 8 ra1)
    all_goals try (rw [h43])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f3 .GPR)[4]! = sp - 24 - 8 := by xreg; rw [h43]
    have hce : XGC e f3 &call_helper#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
    ihave HS := call_helper_spec (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f3) (s := s1)
      hce (by omega) (show (f3 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 5 by xreg; rfl) (by decide) (by omega)
    iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
    iintro %f5 %⟨⟨hcfg5, hrip5, h45, hk5⟩, -⟩ HW
    have hfk : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G3[i]! := by xq6_cs
    replace g3 : (f5 .GPR)[3]! = e.j := by rw [hk5 3 (by decide), hfk 3 (by decide), g3]
    replace g5 : (f5 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 1)) := by
      rw [hk5 5 (by decide), hfk 5 (by decide), g5]
    replace gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f5 .GPR)[i]! = Gr[i]! := fun i hi h3 h5 h12 => by
      rw [hk5 i hi, hfk i hi, gk i hi h3 h5 h12]
    clear hgpr hcfg hrip hce hfk hk5 h4d
    subst hra1
    have hl2 := Jit.xgrow_callHelper 5 e.i s1
    generalize hs2 : (Jit.jexec (Jit.callHelper 5) e.i s1).2 = s2 at *
    replace h45 : (f5 .GPR)[4]! = sp - 24 := by rw [h45]; bv_omega
    generalize hG5 : f5 .GPR = G5 at *
    -- mov %ebp,%edx; mov %rbx,%rdi; xor %ecx,%ecx
    have e5 : gpr32 f5 5 = BitVec.ofInt 32 (d - 1) := by
      unfold gpr32; rw [hG5, g5]; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega
    xstep Hc
    rw [e5] at hgpr
    xstep Hc
    xstep Hc
    have a4 : (f5 .GPR)[4]! = sp - 24 := by xreg; rw [h45]
    have a7 : (f5 .GPR)[7]! = e.j := by xreg; exact g3
    have a1 : (f5 .GPR)[1]! = 0 := by xreg; rfl
    have a2 : (f5 .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 (d - 1) := by
      xreg; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega
    have ak : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f5 .GPR)[i]! = Gr[i]! := by
      intro i hi h3 h5 h12
      have hx : i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi h3 h5 h12
    clear hgpr
    generalize hG6 : f5 .GPR = G6 at *
    -- pop %rbx; xor %esi,%esi; pop %rbp; pop %r12; jmp store_stack
    xstep Hc with P1 (v := Gr[3]!)
    all_goals try (rw [a4])
    all_goals try mside
    xstep Hc
    have hpa : sp - 24 + 8 = sp - 16 := by bv_omega
    have hpb : sp - 16 + 8 = sp - 8 := by bv_omega
    xstep Hc with P2 (v := Gr[5]!)
    all_goals try (simp only [hgpr, a4, hpa])
    all_goals try (xreg; rw [a4, hpa]; done)
    all_goals try mside
    xstep Hc with P3 (v := Gr[12]!)
    all_goals try (rw [a4, hpa, hpb])
    all_goals try mside
    xstep Hc
    have hsp4 : (f5 .GPR)[4]! = Gr[4]! := by xreg; rw [a4, hsp]; bv_omega
    have hcs : ∀ i ∈ calleeSaved, (f5 .GPR)[i]! = Gr[i]! := by
      intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        first | rfl | exact ak _ (by decide) (by decide) (by decide) (by decide)
    have hcs' : XGC e f5 &store_stack#64 := ⟨hcfg, hrip, by rw [hsp4, hsp]; exact hal, by xreg; exact a7⟩
    ihave P1 := ptsN_of_bytes $$ P1
    ihave P2 := ptsN_of_bytes $$ P2
    ihave P3 := ptsN_of_bytes $$ P3
    rw [show n - 4 + 1 = n - 3 by omega]
    ihave HW := xgW_pop (e := e) (sp := sp) (n := n) (s := s2) 3 (by omega) (by rw [← hsp]; omega) $$ [HW P1 P2 P3]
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
    have T := xgspec_tail (e := e) (Φ := Φ) (E := E) (n := n) (s := s2) (G0 := Gr)
      (m := Jit.storeStack 0 (d - 1) 0) (r := noRes) (ra := ra) (dq' := dq) (pm' := pm)
      (R := fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (Jit.jexec (Jit.storeStack 0 (d - 1) 0) e.i s2).2))
      hsp4 hcs hpm
    rw [hsp] at T
    ihave HS := store_stack_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f5) (s := s2) (rs := 0)
      (k := d - 1) (t := 0)
      hcs' (by omega) (by xreg; rfl) (by xreg; exact a2)
      (by xreg; rw [a1]; rfl) (by decide) (by omega) (by omega) (by decide) (by omega)
    iapply T $$ HS HP HW Hr Hk
    iintro %f' %_ HW
    isplitr
    · ipureintro; trivial
    iexact HW

end SafeJIT.X86.Sep
