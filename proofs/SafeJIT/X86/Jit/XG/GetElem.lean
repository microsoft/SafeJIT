import SafeJIT.X86.Jit.XGenBuf
import SafeJIT.X86.Jit.XG.Arr
import SafeJIT.X86.Jit.XG.Call
import SafeJIT.X86.Jit.XG.Strat
import SafeJIT.X86.Jit.XG.Grow
import SafeJIT.X86.Jit.Intf.XGenLeaf
import SafeJIT.X86.Jit.Intf.XGenOps
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.CompState

/-! `gen_get_elem` (`src/x86_64/jit.c`): proof of `gen_get_elem_spec`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `gen_get_elem`, `0x40f6d0`–`0x40f7a2`. -/
def xgelCode : List Byte :=
  [0x41, 0x54, 0x44, 0x8d, 0x62, 0xfe, 0x55, 0x8d, 0x6a, 0xff, 0x89, 0xf2, 0x53, 0x48, 0x8b, 0x07,
   0x48, 0x89, 0xfb, 0x48, 0x8b, 0x48, 0x50, 0x48, 0x8b, 0x78, 0x20, 0x48, 0x89, 0xce, 0xe8, 0x3d,
   0xc5, 0xff, 0xff, 0x44, 0x89, 0xe2, 0x83, 0xf8, 0x04, 0x74, 0x45, 0xbe, 0x07, 0x00, 0x00, 0x00,
   0x48, 0x89, 0xdf, 0xe8, 0x68, 0xf3, 0xff, 0xff, 0xbe, 0x06, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf,
   0x89, 0xea, 0xe8, 0x59, 0xf3, 0xff, 0xff, 0xbe, 0x03, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0xe8,
   0x8c, 0xd5, 0xff, 0xff, 0x44, 0x89, 0xe2, 0x48, 0x89, 0xdf, 0x31, 0xc9, 0x5b, 0x31, 0xf6, 0x5d,
   0x41, 0x5c, 0xe9, 0x49, 0xdf, 0xff, 0xff, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x31, 0xf6, 0x48, 0x89, 0xdf, 0xe8, 0x26, 0xf3, 0xff, 0xff, 0x89, 0xea, 0xbe, 0x01, 0x00, 0x00,
   0x00, 0x48, 0x89, 0xdf, 0xe8, 0x17, 0xf3, 0xff, 0xff, 0x44, 0x89, 0xe2, 0x31, 0xf6, 0x48, 0x89,
   0xdf, 0xe8, 0x5a, 0xec, 0xff, 0xff, 0x89, 0xea, 0xbe, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf,
   0xe8, 0x8b, 0xdb, 0xff, 0xff, 0x48, 0x89, 0xdf, 0xe8, 0x83, 0xdc, 0xff, 0xff, 0x6a, 0x00, 0xba,
   0x01, 0x00, 0x00, 0x00, 0x45, 0x31, 0xc0, 0x6a, 0x0b, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0xb9,
   0x8b, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x48, 0x89, 0xdf, 0xe8, 0x82, 0xcb, 0xff, 0xff, 0x58, 0x5a,
   0xeb, 0x82]

variable [G : EngineGS]

theorem xgelCode_code : textCode ⊢ codeAt 0x40f6d0#64 xgelCode := textCode_code (by decide +kernel)

variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds strategy_spec.Stmt]
  [SafeJIT.Holds call_helper_spec.Stmt] [SafeJIT.Holds store_stack_spec.Stmt]
  [SafeJIT.Holds load_stack_spec.Stmt] [SafeJIT.Holds guard_array_spec.Stmt]
  [SafeJIT.Holds guard_int_spec.Stmt] [SafeJIT.Holds elem_addr_spec.Stmt]

set_option maxHeartbeats 16000000 in
spec_holds gen_get_elem_spec := by
  have hm : Jit.jexec (Jit.genGetElem pc d) e.i s =
      Jit.jexec (if Jit.strategy e.i pc ≠ 4 then
          (Jit.loadStack 7 (d - 2) >>= fun _ => Jit.loadStack 6 (d - 1) >>= fun _ =>
            Jit.callHelper 3 >>= fun _ => Jit.storeStack 0 (d - 2) 0)
        else (Jit.loadStack 0 (d - 2) >>= fun _ => Jit.loadStack 1 (d - 1) >>= fun _ =>
          Jit.guardArray 0 (d - 2) >>= fun _ => Jit.guardInt 1 (d - 1) >>= fun _ =>
          Jit.elemAddr >>= fun _ => Jit.emit 0 1 0x8b 0 true 11 0 >>= fun _ =>
          Jit.storeStack 0 (d - 2) 0)) e.i s := rfl
  unfold XGSpec XGSpecR
  rw [hm]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40f6d0#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hms := e.hms
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xgelCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  have hn8' : 8 * n ≤ sp.toNat := by rw [← hsp]; exact hn8
  rw [hsp]
  ihave ⟨Hf, HW⟩ := xgW_push 3 (by omega) $$ HW
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 by rfl, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega, show n - 3 = n - 4 + 1 by omega]
  -- push r12; lea -2(%rdx),%r12d
  rw [ptsN_eq_bytes 8 (sp - 8) w3]
  xstep Hc with P3 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  xstep Hc
  -- push rbp; lea -1(%rdx),%ebp; mov %esi,%edx
  rw [ptsN_eq_bytes 8 (sp - 16) w2, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; done)
  all_goals try mside
  rw [show sp - 8 - 8 = sp - 16 by bv_omega]
  xstep Hc
  have e6 : gpr32 f 6 = BitVec.ofNat 32 pc := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6] at hgpr
  -- push rbx
  rw [ptsN_eq_bytes 8 (sp - 24) w1, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P1 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega]
  -- mov (%rdi),%rax; mov %rdi,%rbx
  have g7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  ihave ⟨Hfn, HWc⟩ := xgW_fn $$ HW
  rw [ptsN_eq_bytes 8 e.j e.fp]
  xstep Hc with Hfn (v := e.fp)
  all_goals try (first | rw [g7] | rw [h7])
  all_goals try pside
  have h0 : (f .GPR)[0]! = e.fp := by xreg
  ihave HW := HWc $$ Hfn
  xstep Hc
  -- mov 0x50(%rax),%rcx; mov 0x20(%rax),%rdi; mov %rcx,%rsi
  ihave #Hfb := (gP_fn.trans xq6_fnRo_fbP) $$ HP
  ihave #Hfbb := (show ptsN (e.fp + 80#64) .discard rwPerm 8 e.fi.fbP ⊢
      bytesQ (e.fp + 80#64) .discard rwPerm (bytesOf 8 e.fi.fbP) by rw [ptsN_eq_bytes]) $$ Hfb
  xstep Hc with Hfbb (v := e.fi.fbP)
  all_goals try (first | (xreg; rw [h0]) | rw [h0])
  all_goals try pside
  ihave #Hcp := (gP_fn.trans xq6_fnRo_codeP) $$ HP
  ihave #Hcpb := (show ptsN (e.fp + 32#64) .discard rwPerm 8 e.fi.codeP ⊢
      bytesQ (e.fp + 32#64) .discard rwPerm (bytesOf 8 e.fi.codeP) by rw [ptsN_eq_bytes]) $$ Hcp
  xstep Hc with Hcpb (v := e.fi.codeP)
  all_goals try (first | (xreg; rw [h0]) | rw [h0])
  all_goals try pside
  xstep Hc
  have hk0 : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5 h12
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | simp (disch := decide) only [vector_set!_getElem!_ne]
  have g3 : (f .GPR)[3]! = e.j := by xreg; exact h7
  have g5 : (f .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 1)) := by
    xreg; rw [← xq6_m1, ← h2]; generalize Gr[2]! = x; bv_omega
  have g12 : (f .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 2)) := by
    xreg; rw [← xq6_m2, ← h2]; generalize Gr[2]! = x; bv_omega
  have g2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 pc := by
    xreg; generalize BitVec.ofNat 32 pc = x; bv_omega
  have h40 : (f .GPR)[4]! = sp - 24 := by xreg; try bv_omega
  have g7c : (f .GPR)[7]! = e.fi.codeP := by xreg
  have g6f : (f .GPR)[6]! = e.fi.fbP := by xreg
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  -- call strategy
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 24 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f6f3#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [h40])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  iapply (xq6_strat (c := sp - 24) (pc := pc) hcfg hrip (by xreg; rw [h40]) (by bv_omega) (by bv_omega)
    (by xreg; exact g7c) (by xreg; exact g6f) (by xreg; exact g2) hpc) $$ HP HW P0
  iintro %f3 %⟨hcfg3, hrip3, h43, hax, hk3⟩ HW
  have hk3' : ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 4 → k ≠ 7 → k ≠ 6 → (f3 .GPR)[k]! = G1[k]! := by
    intro k a b c d' e' f'
    rw [hk3 k a b c d' e', hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  replace g3 : (f3 .GPR)[3]! = e.j := by rw [hk3' 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g3]
  replace g5 : (f3 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 1)) := by
    rw [hk3' 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g5]
  replace g12 : (f3 .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 2)) := by
    rw [hk3' 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g12]
  have gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f3 .GPR)[i]! = Gr[i]! := fun i hi h3 h5 h12 => by
    have hx : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 7 ∧ i ≠ 6 := by simp [calleeSaved] at hi; omega
    rw [hk3' i hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2, hk0 i hi h3 h5 h12]
  clear hgpr hcfg hrip hk3 hk3' hk0 g2 g7 h0 g7c g6f
  subst hra1
  generalize hG3 : f3 .GPR = G3 at *
  -- mov %r12d,%edx; cmp $4,%eax; je
  have e12 : gpr32 f3 12 = BitVec.ofInt 32 (d - 2) := by
    unfold gpr32; rw [hG3, g12]; generalize BitVec.ofInt 32 (d - 2) = x; bv_omega
  xstep Hc
  rw [e12] at hgpr
  have e0 : gpr32 f3 0 = BitVec.ofNat 32 (Jit.strategy e.i pc) := by unfold gpr32; xreg; exact hax
  xstep Hc
  rw [e0] at hzf
  xstep Hc
  have hst := xq6_strat_eq _ (xq6_strategy_lt e.i pc)
  split at hrip
  · -- `je` taken: an array
    rename_i hz
    have hS : Jit.strategy e.i pc = 4 := hst.1 hz
    rw [if_neg (by rw [hS]; decide)]
    simp only [Jit.jexec_bind]
    have h4f3 : G3[4]! = sp - 24 := by rw [h43]; try bv_omega
    -- xor %esi,%esi; mov %rbx,%rdi; call load_stack
    xstep Hc
    xstep Hc
    ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
    rw [ptsN_eq_bytes 8 (sp - 24 - 8) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f74a#64 := ⟨_, rfl⟩
    xstep Hc with P0 writes (bytesOf 8 ra1)
    all_goals try (first | (xreg; rw [h4f3]) | rw [h4f3])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f3 .GPR)[4]! = sp - 24 - 8 := by xreg; rw [h4f3]
    have hce : XGC e f3 &load_stack#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
    ihave HS := load_stack_spec (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f3) (s := s) (rd := 0)
      (k := d - 2) hce (by omega) (by xreg; rfl)
      (by xreg; generalize BitVec.ofInt 32 (d - 2) = x; bv_omega) (by decide) (by omega) (by omega)
      (fun _ _ => by omega) (by omega)
    iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
    iintro %f4 %⟨⟨hcfgf4, hripf4, h4f4, hkf4⟩, -⟩ HW
    have hfk : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G3[i]! := by xq6_cs
    replace g3 : (f4 .GPR)[3]! = e.j := by rw [hkf4 3 (by decide), hfk 3 (by decide), g3]
    replace g5 : (f4 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 1)) := by
      rw [hkf4 5 (by decide), hfk 5 (by decide), g5]
    replace g12 : (f4 .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 2)) := by
      rw [hkf4 12 (by decide), hfk 12 (by decide), g12]
    replace gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f4 .GPR)[i]! = Gr[i]! :=
      fun i hi h3 h5 h12 => by rw [hkf4 i hi, hfk i hi, gk i hi h3 h5 h12]
    clear hgpr hcfg hrip hce hfk hkf4 h4d
    subst hra1
    have hls1 := Sep.xg_loadStack_len 0 (d - 2) e.i s
    generalize hs1 : (Jit.jexec (Jit.loadStack 0 (d - 2)) e.i s).2 = s1 at *
    replace h4f4 : (f4 .GPR)[4]! = sp - 24 := by rw [h4f4]; bv_omega
    generalize hGf4 : f4 .GPR = Gf4 at *
    -- mov %ebp,%edx; mov $1,%esi; mov %rbx,%rdi; call load_stack
    have e5 : gpr32 f4 5 = BitVec.ofInt 32 (d - 1) := by
      unfold gpr32; rw [hGf4, g5]; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega
    xstep Hc
    rw [e5] at hgpr
    xstep Hc
    xstep Hc
    ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
    rw [ptsN_eq_bytes 8 (sp - 24 - 8) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f759#64 := ⟨_, rfl⟩
    xstep Hc with P0 writes (bytesOf 8 ra1)
    all_goals try (first | (xreg; rw [h4f4]) | rw [h4f4])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f4 .GPR)[4]! = sp - 24 - 8 := by xreg; rw [h4f4]
    have hce : XGC e f4 &load_stack#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
    ihave HS := load_stack_spec (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f4) (s := s1) (rd := 1)
      (k := d - 1) hce (by omega) (by xreg; rfl)
      (by xreg; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega) (by decide) (by omega) (by omega)
      (fun _ _ => by omega) (by omega)
    iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
    iintro %f5 %⟨⟨hcfgf5, hripf5, h4f5, hkf5⟩, -⟩ HW
    have hfk : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = Gf4[i]! := by xq6_cs
    replace g3 : (f5 .GPR)[3]! = e.j := by rw [hkf5 3 (by decide), hfk 3 (by decide), g3]
    replace g5 : (f5 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 1)) := by
      rw [hkf5 5 (by decide), hfk 5 (by decide), g5]
    replace g12 : (f5 .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 2)) := by
      rw [hkf5 12 (by decide), hfk 12 (by decide), g12]
    replace gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f5 .GPR)[i]! = Gr[i]! :=
      fun i hi h3 h5 h12 => by rw [hkf5 i hi, hfk i hi, gk i hi h3 h5 h12]
    clear hgpr hcfg hrip hce hfk hkf5 h4d
    subst hra1
    have hls2 := Sep.xg_loadStack_len 1 (d - 1) e.i s1
    generalize hs2 : (Jit.jexec (Jit.loadStack 1 (d - 1)) e.i s1).2 = s2 at *
    replace h4f5 : (f5 .GPR)[4]! = sp - 24 := by rw [h4f5]; bv_omega
    generalize hGf5 : f5 .GPR = Gf5 at *
    -- mov %r12d,%edx; xor %esi,%esi; mov %rbx,%rdi; call guard_array
    have e12 : gpr32 f5 12 = BitVec.ofInt 32 (d - 2) := by
      unfold gpr32; rw [hGf5, g12]; generalize BitVec.ofInt 32 (d - 2) = x; bv_omega
    xstep Hc
    rw [e12] at hgpr
    xstep Hc
    xstep Hc
    ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
    rw [ptsN_eq_bytes 8 (sp - 24 - 8) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f766#64 := ⟨_, rfl⟩
    xstep Hc with P0 writes (bytesOf 8 ra1)
    all_goals try (first | (xreg; rw [h4f5]) | rw [h4f5])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f5 .GPR)[4]! = sp - 24 - 8 := by xreg; rw [h4f5]
    have hce : XGC e f5 &guard_array#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
    ihave HS := guard_array_spec (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f5) (s := s2) (r := 0)
      (k := d - 2) hce (by omega) (by xreg; rfl)
      (by xreg; generalize BitVec.ofInt 32 (d - 2) = x; bv_omega) (by decide) (by omega) (by omega) (by omega)
    iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
    iintro %f6 %⟨⟨hcfgf6, hripf6, h4f6, hkf6⟩, -⟩ HW
    have hfk : ∀ i ∈ calleeSaved, (f5 .GPR)[i]! = Gf5[i]! := by xq6_cs
    replace g3 : (f6 .GPR)[3]! = e.j := by rw [hkf6 3 (by decide), hfk 3 (by decide), g3]
    replace g5 : (f6 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 1)) := by
      rw [hkf6 5 (by decide), hfk 5 (by decide), g5]
    replace g12 : (f6 .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 2)) := by
      rw [hkf6 12 (by decide), hfk 12 (by decide), g12]
    replace gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f6 .GPR)[i]! = Gr[i]! :=
      fun i hi h3 h5 h12 => by rw [hkf6 i hi, hfk i hi, gk i hi h3 h5 h12]
    clear hgpr hcfg hrip hce hfk hkf6 h4d
    subst hra1
    have hls3 := Jit.xgrow_guardArray 0 (d - 2) e.i s2
    generalize hs3 : (Jit.jexec (Jit.guardArray 0 (d - 2)) e.i s2).2 = s3 at *
    replace h4f6 : (f6 .GPR)[4]! = sp - 24 := by rw [h4f6]; bv_omega
    generalize hGf6 : f6 .GPR = Gf6 at *
    -- mov %ebp,%edx; mov $1,%esi; mov %rbx,%rdi; call guard_int
    have e5 : gpr32 f6 5 = BitVec.ofInt 32 (d - 1) := by
      unfold gpr32; rw [hGf6, g5]; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega
    xstep Hc
    rw [e5] at hgpr
    xstep Hc
    xstep Hc
    ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
    rw [ptsN_eq_bytes 8 (sp - 24 - 8) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f775#64 := ⟨_, rfl⟩
    xstep Hc with P0 writes (bytesOf 8 ra1)
    all_goals try (first | (xreg; rw [h4f6]) | rw [h4f6])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f6 .GPR)[4]! = sp - 24 - 8 := by xreg; rw [h4f6]
    have hce : XGC e f6 &guard_int#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
    ihave HS := guard_int_spec (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f6) (s := s3) (r := 1)
      (k := d - 1) hce (by omega) (by xreg; rfl)
      (by xreg; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega) (by decide) (by omega) (by omega) (by omega)
    iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
    iintro %f7 %⟨⟨hcfgf7, hripf7, h4f7, hkf7⟩, -⟩ HW
    have hfk : ∀ i ∈ calleeSaved, (f6 .GPR)[i]! = Gf6[i]! := by xq6_cs
    replace g3 : (f7 .GPR)[3]! = e.j := by rw [hkf7 3 (by decide), hfk 3 (by decide), g3]
    replace g5 : (f7 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 1)) := by
      rw [hkf7 5 (by decide), hfk 5 (by decide), g5]
    replace g12 : (f7 .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 2)) := by
      rw [hkf7 12 (by decide), hfk 12 (by decide), g12]
    replace gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f7 .GPR)[i]! = Gr[i]! :=
      fun i hi h3 h5 h12 => by rw [hkf7 i hi, hfk i hi, gk i hi h3 h5 h12]
    clear hgpr hcfg hrip hce hfk hkf7 h4d
    subst hra1
    have hls4 := Jit.xgrow_guardInt 1 (d - 1) e.i s3
    generalize hs4 : (Jit.jexec (Jit.guardInt 1 (d - 1)) e.i s3).2 = s4 at *
    replace h4f7 : (f7 .GPR)[4]! = sp - 24 := by rw [h4f7]; bv_omega
    generalize hGf7 : f7 .GPR = Gf7 at *
    -- mov %rbx,%rdi; call elem_addr
    xstep Hc
    ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
    rw [ptsN_eq_bytes 8 (sp - 24 - 8) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f77d#64 := ⟨_, rfl⟩
    xstep Hc with P0 writes (bytesOf 8 ra1)
    all_goals try (first | (xreg; rw [h4f7]) | rw [h4f7])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f7 .GPR)[4]! = sp - 24 - 8 := by xreg; rw [h4f7]
    have hce : XGC e f7 &elem_addr#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
    ihave HS := elem_addr_spec (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f7) (s := s4)
      hce (by omega) (by omega)
    iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
    iintro %f8 %⟨⟨hcfgf8, hripf8, h4f8, hkf8⟩, -⟩ HW
    have hfk : ∀ i ∈ calleeSaved, (f7 .GPR)[i]! = Gf7[i]! := by xq6_cs
    replace g3 : (f8 .GPR)[3]! = e.j := by rw [hkf8 3 (by decide), hfk 3 (by decide), g3]
    replace g5 : (f8 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 1)) := by
      rw [hkf8 5 (by decide), hfk 5 (by decide), g5]
    replace g12 : (f8 .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 2)) := by
      rw [hkf8 12 (by decide), hfk 12 (by decide), g12]
    replace gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f8 .GPR)[i]! = Gr[i]! :=
      fun i hi h3 h5 h12 => by rw [hkf8 i hi, hfk i hi, gk i hi h3 h5 h12]
    clear hgpr hcfg hrip hce hfk hkf8 h4d
    subst hra1
    have hls5 := Jit.xgrow_elemAddr e.i s4
    generalize hs5 : (Jit.jexec Jit.elemAddr e.i s4).2 = s5 at *
    replace h4f8 : (f8 .GPR)[4]! = sp - 24 := by rw [h4f8]; bv_omega
    generalize hGf8 : f8 .GPR = Gf8 at *
    -- push $0; mov $1,%edx; xor %r8d,%r8d; push $0xb; mov $1,%r9d; mov $0x8b,%ecx; xor %esi,%esi;
    -- mov %rbx,%rdi; call emit
    ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
    ihave ⟨⟨%q1, Q1⟩, Hf⟩ := slots_succ.1 $$ Hf
    ihave ⟨⟨%q2, Q2⟩, -⟩ := slots_succ.1 $$ Hf
    rw [show sp - 24 - BitVec.ofNat 64 (8 * 2) = sp - 40 by bv_omega, show sp - 40 + 8 = sp - 32 by bv_omega,
      show n - 4 + 1 - 2 = n - 6 + 1 by omega]
    ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
    rw [ptsN_eq_bytes 8 (sp - 32) q2, show sp - 32 = sp - 24 - 8 by bv_omega]
    xstep Hc with Q2 writes (bytesOf 8 (0 : BitVec 64))
    all_goals try (rw [h4f8])
    all_goals try mside
    xstep Hc
    xstep Hc
    rw [ptsN_eq_bytes 8 (sp - 40) q1, show sp - 40 = sp - 24 - 8 - 8 by bv_omega]
    xstep Hc with Q1 writes (bytesOf 8 (11 : BitVec 64))
    all_goals try (first | (xreg; rw [h4f8]) | rw [h4f8])
    all_goals try mside
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    rw [ptsN_eq_bytes 8 (sp - 24 - 8 - 8 - 8) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f79e#64 := ⟨_, rfl⟩
    xstep Hc with P0 writes (bytesOf 8 ra1)
    all_goals try (first | (xreg; rw [h4f8]) | rw [h4f8])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f8 .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h4f8]; bv_omega
    have hce : XGC e f8 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
    have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (s := s5) (va := 11) (vd := 0)
      (pfx := 0) (w := 1) (opc := 0x8b) (reg := 0) (rm := 11) (mem := true)
      (disp := 0) hce (by omega)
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
    iintro %f9 %⟨hcfg9, hrip9, h49, hk9⟩ ⟨Q1, Q2⟩ HW
    rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
    have hfk : ∀ i ∈ calleeSaved, (f8 .GPR)[i]! = Gf8[i]! := by xq6_cs
    replace g3 : (f9 .GPR)[3]! = e.j := by rw [hk9 3 (by decide), hfk 3 (by decide), g3]
    replace g5 : (f9 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 1)) := by
      rw [hk9 5 (by decide), hfk 5 (by decide), g5]
    replace g12 : (f9 .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 2)) := by
      rw [hk9 12 (by decide), hfk 12 (by decide), g12]
    replace gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f9 .GPR)[i]! = Gr[i]! :=
      fun i hi h3 h5 h12 => by rw [hk9 i hi, hfk i hi, gk i hi h3 h5 h12]
    clear hgpr hcfg hrip hce hfk hk9 h4d M
    subst hra1
    have hl6 := Sep.xg_emit_len 0 1 0x8b 0 true 11 0 e.i s5
    generalize hs6 : (Jit.jexec (Jit.emit 0 1 0x8b 0 true 11 0) e.i s5).2 = s6 at *
    replace h49 : (f9 .GPR)[4]! = sp - 40 := by rw [h49]; bv_omega
    generalize hG9 : f9 .GPR = G9 at *
    -- pop %rax; pop %rdx; jmp
    rw [ptsN_eq_bytes 8 (sp - 40) 11, ptsN_eq_bytes 8 (sp - 32) 0]
    xstep Hc with Q1 (v := (11 : BitVec 64))
    all_goals try (rw [h49])
    all_goals try mside
    xstep Hc with Q2 (v := (0 : BitVec 64))
    all_goals try (first | (rw [h49, show sp - 40 + 8 = sp - 32 by bv_omega]) | (xreg; rw [h49, show sp - 40 + 8 = sp - 32 by bv_omega]))
    all_goals try mside
    xstep Hc
    ihave Q1 := ptsN_of_bytes $$ Q1
    ihave Q2 := ptsN_of_bytes $$ Q2
    ihave HW := xgW_pop (e := e) (sp := sp - 24) (n := n - 3) (s := s6) 2 (by omega) (by bv_omega) $$ [HW Q1 Q2]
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
    rw [show n - 3 = n - 4 + 1 by omega]
    -- mov %r12d,%edx; mov %rbx,%rdi; xor %ecx,%ecx
    have e12 : gpr32 f9 12 = BitVec.ofInt 32 (d - 2) := by
      unfold gpr32; xreg; rw [g12]; generalize BitVec.ofInt 32 (d - 2) = x; bv_omega
    xstep Hc
    rw [e12] at hgpr
    xstep Hc
    xstep Hc
    have a4 : (f9 .GPR)[4]! = sp - 24 := by xreg; rw [h49]; bv_omega
    have a7 : (f9 .GPR)[7]! = e.j := by xreg; exact g3
    have a1 : (f9 .GPR)[1]! = 0 := by xreg; rfl
    have a2 : (f9 .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 (d - 2) := by
      xreg; generalize BitVec.ofInt 32 (d - 2) = x; bv_omega
    have ak : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f9 .GPR)[i]! = Gr[i]! := by
      intro i hi h3 h5 h12
      have hx : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi h3 h5 h12
    clear hgpr
    generalize hGt : f9 .GPR = Gt at *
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
    have hsp4 : (f9 .GPR)[4]! = Gr[4]! := by xreg; rw [a4, hsp]; bv_omega
    have hcs : ∀ i ∈ calleeSaved, (f9 .GPR)[i]! = Gr[i]! := by
      intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        first | rfl | exact ak _ (by decide) (by decide) (by decide) (by decide)
    have hcs' : XGC e f9 &store_stack#64 := ⟨hcfg, hrip, by rw [hsp4, hsp]; exact hal, by xreg; exact a7⟩
    ihave P1 := ptsN_of_bytes $$ P1
    ihave P2 := ptsN_of_bytes $$ P2
    ihave P3 := ptsN_of_bytes $$ P3
    rw [show n - 4 + 1 = n - 3 by omega]
    ihave HW := xgW_pop (e := e) (sp := sp) (n := n) (s := s6) 3 (by omega) (by rw [← hsp]; omega) $$ [HW P1 P2 P3]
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
    have T := xgspec_tail (e := e) (Φ := Φ) (E := E) (n := n) (s := s6) (G0 := Gr)
      (m := Jit.storeStack 0 (d - 2) 0) (r := noRes) (ra := ra) (dq' := dq) (pm' := pm)
      (R := fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (Jit.jexec (Jit.storeStack 0 (d - 2) 0) e.i s6).2))
      hsp4 hcs hpm
    rw [hsp] at T
    ihave HS := store_stack_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f9) (s := s6) (rs := 0)
      (k := d - 2) (t := 0)
      hcs' (by omega) (by xreg; rfl) (by xreg; exact a2)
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
    have h4f3 : G3[4]! = sp - 24 := by rw [h43]; try bv_omega
    -- mov $7,%esi; mov %rbx,%rdi; call load_stack
    xstep Hc
    xstep Hc
    ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
    rw [ptsN_eq_bytes 8 (sp - 24 - 8) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f708#64 := ⟨_, rfl⟩
    xstep Hc with P0 writes (bytesOf 8 ra1)
    all_goals try (first | (xreg; rw [h4f3]) | rw [h4f3])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f3 .GPR)[4]! = sp - 24 - 8 := by xreg; rw [h4f3]
    have hce : XGC e f3 &load_stack#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
    ihave HS := load_stack_spec (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f3) (s := s) (rd := 7)
      (k := d - 2) hce (by omega) (by xreg; rfl)
      (by xreg; generalize BitVec.ofInt 32 (d - 2) = x; bv_omega) (by decide) (by omega) (by omega)
      (fun _ _ => by omega) (by omega)
    iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
    iintro %f4 %⟨⟨hcfgf4, hripf4, h4f4, hkf4⟩, -⟩ HW
    have hfk : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G3[i]! := by xq6_cs
    replace g3 : (f4 .GPR)[3]! = e.j := by rw [hkf4 3 (by decide), hfk 3 (by decide), g3]
    replace g5 : (f4 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 1)) := by
      rw [hkf4 5 (by decide), hfk 5 (by decide), g5]
    replace g12 : (f4 .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 2)) := by
      rw [hkf4 12 (by decide), hfk 12 (by decide), g12]
    replace gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f4 .GPR)[i]! = Gr[i]! :=
      fun i hi h3 h5 h12 => by rw [hkf4 i hi, hfk i hi, gk i hi h3 h5 h12]
    clear hgpr hcfg hrip hce hfk hkf4 h4d
    subst hra1
    have hls1 := Sep.xg_loadStack_len 7 (d - 2) e.i s
    generalize hs1 : (Jit.jexec (Jit.loadStack 7 (d - 2)) e.i s).2 = s1 at *
    replace h4f4 : (f4 .GPR)[4]! = sp - 24 := by rw [h4f4]; bv_omega
    generalize hGf4 : f4 .GPR = Gf4 at *
    -- mov $6,%esi; mov %rbx,%rdi; mov %ebp,%edx; call load_stack
    xstep Hc
    xstep Hc
    have e5 : gpr32 f4 5 = BitVec.ofInt 32 (d - 1) := by
      unfold gpr32; xreg; rw [g5]; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega
    xstep Hc
    rw [e5] at hgpr
    ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
    rw [ptsN_eq_bytes 8 (sp - 24 - 8) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f717#64 := ⟨_, rfl⟩
    xstep Hc with P0 writes (bytesOf 8 ra1)
    all_goals try (first | (xreg; rw [h4f4]) | rw [h4f4])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f4 .GPR)[4]! = sp - 24 - 8 := by xreg; rw [h4f4]
    have hce : XGC e f4 &load_stack#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
    ihave HS := load_stack_spec (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f4) (s := s1) (rd := 6)
      (k := d - 1) hce (by omega) (by xreg; rfl)
      (by xreg; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega) (by decide) (by omega) (by omega)
      (fun _ _ => by omega) (by omega)
    iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
    iintro %f5 %⟨⟨hcfgf5, hripf5, h4f5, hkf5⟩, -⟩ HW
    have hfk : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = Gf4[i]! := by xq6_cs
    replace g3 : (f5 .GPR)[3]! = e.j := by rw [hkf5 3 (by decide), hfk 3 (by decide), g3]
    replace g5 : (f5 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 1)) := by
      rw [hkf5 5 (by decide), hfk 5 (by decide), g5]
    replace g12 : (f5 .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 2)) := by
      rw [hkf5 12 (by decide), hfk 12 (by decide), g12]
    replace gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f5 .GPR)[i]! = Gr[i]! :=
      fun i hi h3 h5 h12 => by rw [hkf5 i hi, hfk i hi, gk i hi h3 h5 h12]
    clear hgpr hcfg hrip hce hfk hkf5 h4d
    subst hra1
    have hls2 := Sep.xg_loadStack_len 6 (d - 1) e.i s1
    generalize hs2 : (Jit.jexec (Jit.loadStack 6 (d - 1)) e.i s1).2 = s2 at *
    replace h4f5 : (f5 .GPR)[4]! = sp - 24 := by rw [h4f5]; bv_omega
    generalize hGf5 : f5 .GPR = Gf5 at *
    -- mov $3,%esi; mov %rbx,%rdi; call call_helper
    xstep Hc
    xstep Hc
    ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
    rw [ptsN_eq_bytes 8 (sp - 24 - 8) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f724#64 := ⟨_, rfl⟩
    xstep Hc with P0 writes (bytesOf 8 ra1)
    all_goals try (first | (xreg; rw [h4f5]) | rw [h4f5])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f5 .GPR)[4]! = sp - 24 - 8 := by xreg; rw [h4f5]
    have hce : XGC e f5 &call_helper#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
    ihave HS := call_helper_spec (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f5) (s := s2)
      hce (by omega) (show (f5 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 3 by xreg; rfl) (by decide) (by omega)
    iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
    iintro %f6 %⟨⟨hcfgf6, hripf6, h4f6, hkf6⟩, -⟩ HW
    have hfk : ∀ i ∈ calleeSaved, (f5 .GPR)[i]! = Gf5[i]! := by xq6_cs
    replace g3 : (f6 .GPR)[3]! = e.j := by rw [hkf6 3 (by decide), hfk 3 (by decide), g3]
    replace g5 : (f6 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 1)) := by
      rw [hkf6 5 (by decide), hfk 5 (by decide), g5]
    replace g12 : (f6 .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 2)) := by
      rw [hkf6 12 (by decide), hfk 12 (by decide), g12]
    replace gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f6 .GPR)[i]! = Gr[i]! :=
      fun i hi h3 h5 h12 => by rw [hkf6 i hi, hfk i hi, gk i hi h3 h5 h12]
    clear hgpr hcfg hrip hce hfk hkf6 h4d
    subst hra1
    have hls3 := Jit.xgrow_callHelper 3 e.i s2
    generalize hs3 : (Jit.jexec (Jit.callHelper 3) e.i s2).2 = s3 at *
    replace h4f6 : (f6 .GPR)[4]! = sp - 24 := by rw [h4f6]; bv_omega
    generalize hGf6 : f6 .GPR = Gf6 at *
    -- mov %r12d,%edx; mov %rbx,%rdi; xor %ecx,%ecx
    have e12 : gpr32 f6 12 = BitVec.ofInt 32 (d - 2) := by
      unfold gpr32; rw [hGf6, g12]; generalize BitVec.ofInt 32 (d - 2) = x; bv_omega
    xstep Hc
    rw [e12] at hgpr
    xstep Hc
    xstep Hc
    have a4 : (f6 .GPR)[4]! = sp - 24 := by xreg; rw [h4f6]
    have a7 : (f6 .GPR)[7]! = e.j := by xreg; exact g3
    have a1 : (f6 .GPR)[1]! = 0 := by xreg; rfl
    have a2 : (f6 .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 (d - 2) := by
      xreg; generalize BitVec.ofInt 32 (d - 2) = x; bv_omega
    have ak : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f6 .GPR)[i]! = Gr[i]! := by
      intro i hi h3 h5 h12
      have hx : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi h3 h5 h12
    clear hgpr
    generalize hGt : f6 .GPR = Gt at *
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
    have hsp4 : (f6 .GPR)[4]! = Gr[4]! := by xreg; rw [a4, hsp]; bv_omega
    have hcs : ∀ i ∈ calleeSaved, (f6 .GPR)[i]! = Gr[i]! := by
      intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        first | rfl | exact ak _ (by decide) (by decide) (by decide) (by decide)
    have hcs' : XGC e f6 &store_stack#64 := ⟨hcfg, hrip, by rw [hsp4, hsp]; exact hal, by xreg; exact a7⟩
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
      (m := Jit.storeStack 0 (d - 2) 0) (r := noRes) (ra := ra) (dq' := dq) (pm' := pm)
      (R := fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (Jit.jexec (Jit.storeStack 0 (d - 2) 0) e.i s3).2))
      hsp4 hcs hpm
    rw [hsp] at T
    ihave HS := store_stack_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f6) (s := s3) (rs := 0)
      (k := d - 2) (t := 0)
      hcs' (by omega) (by xreg; rfl) (by xreg; exact a2)
      (by xreg; rw [a1]; rfl) (by decide) (by omega) (by omega) (by decide) (by omega)
    iapply T $$ HS HP HW Hr Hk
    iintro %f' %_ HW
    isplitr
    · ipureintro; trivial
    iexact HW

end SafeJIT.X86.Sep
