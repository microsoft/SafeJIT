import SafeJITX86.Jit.XG.GetElem

/-! `gen_set_elem` (`src/x86_64/jit.c`): proof of `gen_set_elem_spec`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `gen_set_elem`, `0x40f970`–`0x40fa68`. -/
def xgseCode : List Byte :=
  [0x41, 0x56, 0x44, 0x8d, 0x72, 0xfe, 0x41, 0x55, 0x44, 0x8d, 0x6a, 0xfd, 0x41, 0x54, 0x41, 0x89,
   0xf4, 0xbe, 0x07, 0x00, 0x00, 0x00, 0x55, 0x8d, 0x6a, 0xff, 0x44, 0x89, 0xea, 0x53, 0x48, 0x89,
   0xfb, 0xe8, 0x9a, 0xd6, 0xff, 0xff, 0x44, 0x89, 0xf2, 0xbe, 0x06, 0x00, 0x00, 0x00, 0x48, 0x89,
   0xdf, 0xe8, 0x8a, 0xd6, 0xff, 0xff, 0x89, 0xea, 0xbe, 0x02, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf,
   0xe8, 0x7b, 0xd6, 0xff, 0xff, 0x48, 0x8b, 0x83, 0x40, 0x01, 0x00, 0x00, 0x48, 0x63, 0xd5, 0x0f,
   0xb6, 0x2c, 0x10, 0x48, 0x8b, 0x03, 0x44, 0x89, 0xe2, 0x48, 0x8b, 0x70, 0x50, 0x48, 0x8b, 0x78,
   0x20, 0xe8, 0x8a, 0xc1, 0xff, 0xff, 0x83, 0xf8, 0x04, 0x74, 0x25, 0x48, 0x89, 0xdf, 0xbe, 0x04,
   0x00, 0x00, 0x00, 0xe8, 0x88, 0xc5, 0xff, 0xff, 0x89, 0xe9, 0x44, 0x89, 0xea, 0x48, 0x89, 0xdf,
   0x31, 0xf6, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0x41, 0x5e, 0xe9, 0x61, 0xd2, 0xff, 0xff, 0x90,
   0x44, 0x89, 0xea, 0x48, 0x89, 0xdf, 0xbe, 0x07, 0x00, 0x00, 0x00, 0xe8, 0x10, 0xfb, 0xff, 0xff,
   0x44, 0x89, 0xf2, 0xbe, 0x06, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0xe8, 0x40, 0xe4, 0xff, 0xff,
   0x48, 0x89, 0xdf, 0xe8, 0x38, 0xea, 0xff, 0xff, 0x6a, 0x00, 0x48, 0x89, 0xdf, 0xb9, 0x89, 0x00,
   0x00, 0x00, 0x6a, 0x0b, 0xba, 0x01, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x41, 0xb9, 0x01, 0x00, 0x00,
   0x00, 0x41, 0xb8, 0x02, 0x00, 0x00, 0x00, 0xe8, 0x74, 0xc7, 0xff, 0xff, 0x58, 0x89, 0xe9, 0x5a,
   0x48, 0x89, 0xdf, 0x44, 0x89, 0xea, 0x5b, 0xbe, 0x02, 0x00, 0x00, 0x00, 0x5d, 0x41, 0x5c, 0x41,
   0x5d, 0x41, 0x5e, 0xe9, 0xf8, 0xd1, 0xff, 0xff]

theorem xq6_m3 (d : Int) : BitVec.ofInt 32 d - 3 = BitVec.ofInt 32 (d - 3) := by
  rw [show d - 3 = d + -3 by omega]
  simp only [BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
  rfl

theorem xq6_stypeAt_bind {α : Type} (k : Int) (g : Nat → Jit.JM α) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.stypeAt k >>= g) i s = Jit.jexec (g (s.stype.getD k.toNat 0)) i s := rfl

variable [G : EngineGS]

theorem xq6_types_close {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    (∀ st ss lt, ⌜st.length = s.stype.length ∧ ss.length = s.ssrc.length ∧ lt.length = s.ltype.length⌝ -∗
        xjTypes e.j st ss lt -∗ xgW e n sp { s with stype := st, ssrc := ss, ltype := lt }) ⊢
      xjTypes e.j s.stype s.ssrc s.ltype -∗ xgW e n sp s := by
  iintro H HT
  iapply H $$ %s.stype %s.ssrc %s.ltype %⟨rfl, rfl, rfl⟩ HT

theorem xgseCode_code : textCode ⊢ codeAt 0x40f970#64 xgseCode := textCode_code (by decide +kernel)

variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds strategy_spec.Stmt]
  [SafeJIT.Holds call_helper_spec.Stmt] [SafeJIT.Holds store_stack_spec.Stmt]
  [SafeJIT.Holds load_stack_spec.Stmt] [SafeJIT.Holds guard_array_spec.Stmt]
  [SafeJIT.Holds guard_int_spec.Stmt] [SafeJIT.Holds elem_addr_spec.Stmt]

set_option maxHeartbeats 16000000 in
spec_holds gen_set_elem_spec := by
  have hm : Jit.jexec (Jit.genSetElem pc d) e.i s =
      Jit.jexec (Jit.stypeAt (d - 1) >>= fun vt => if Jit.strategy e.i pc ≠ 4 then
          (Jit.callHelper 4 >>= fun _ => Jit.storeStack 0 (d - 3) vt)
        else (Jit.guardArray 7 (d - 3) >>= fun _ => Jit.guardInt 6 (d - 2) >>= fun _ =>
          Jit.elemAddr >>= fun _ => Jit.emit 0 1 0x89 2 true 11 0 >>= fun _ =>
          Jit.storeStack 2 (d - 3) vt)) e.i
        (Jit.jexec (Jit.loadStack 2 (d - 1)) e.i (Jit.jexec (Jit.loadStack 6 (d - 2)) e.i
          (Jit.jexec (Jit.loadStack 7 (d - 3)) e.i s).2).2).2 := rfl
  unfold XGSpec XGSpecR
  rw [hm]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40f970#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hms := e.hms
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xgseCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  have hn8' : 8 * n ≤ sp.toNat := by rw [← hsp]; exact hn8
  rw [hsp]
  ihave ⟨Hf, HW⟩ := xgW_push 5 (by omega) $$ HW
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, P4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, P5⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 by rfl, show sp - 40 + 8 = sp - 32 by bv_omega,
    show sp - 32 + 8 = sp - 24 by bv_omega, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega, show n - 5 = n - 6 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  -- push r14; lea -2(%rdx),%r14d
  rw [ptsN_eq_bytes 8 (sp - 8) w5]
  xstep Hc with P5 writes (bytesOf 8 Gr[14]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  xstep Hc
  -- push r13; lea -3(%rdx),%r13d
  rw [ptsN_eq_bytes 8 (sp - 16) w4, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P4 writes (bytesOf 8 Gr[13]!)
  all_goals try (xreg; done)
  all_goals try mside
  xstep Hc
  -- push r12; mov %esi,%r12d; mov $7,%esi
  rw [ptsN_eq_bytes 8 (sp - 24) w3, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P3 writes (bytesOf 8 Gr[12]!)
  all_goals try (xreg; done)
  all_goals try mside
  have e6 : gpr32 f 6 = BitVec.ofNat 32 pc := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6] at hgpr
  xstep Hc
  -- push rbp; lea -1(%rdx),%ebp; mov %r13d,%edx
  rw [ptsN_eq_bytes 8 (sp - 32) w2, show sp - 32 = sp - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; done)
  all_goals try mside
  xstep Hc
  have e13 : gpr32 f 13 = BitVec.ofInt 32 (d - 3) := by
    unfold gpr32; xreg; rw [← xq6_m3, ← h2]; generalize Gr[2]! = x; bv_omega
  xstep Hc
  rw [e13] at hgpr
  -- push rbx; mov %rdi,%rbx
  rw [ptsN_eq_bytes 8 (sp - 40) w1, show sp - 40 = sp - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P1 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  xstep Hc
  -- call load_stack
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8 - 8 - 8 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f996#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (xreg; done)
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1, show sp - 8 - 8 - 8 - 8 - 8 - 8 = sp - 40 - 8 by bv_omega,
    show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega, show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega,
    show sp - 8 - 8 - 8 = sp - 24 by bv_omega, show sp - 8 - 8 = sp - 16 by bv_omega]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; bv_omega
  have hce : XGC e f &load_stack#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h7⟩
  ihave HS := load_stack_spec (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f) (s := s) (rd := 7)
    (k := d - 3) hce (by omega) (by xreg; rfl)
    (by xreg; generalize BitVec.ofInt 32 (d - 3) = x; bv_omega) (by decide) (by omega) (by omega) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have hfk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → i ≠ 14 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5 h12 h13 h14
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | simp (disch := decide) only [vector_set!_getElem!_ne]
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact h7
  have g5 : (f2 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 1)) := by
    rw [hk2 5 (by decide)]; xreg; rw [← xq6_m1, ← h2]; generalize Gr[2]! = x; bv_omega
  have g12 : (f2 .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofNat 32 pc) := by rw [hk2 12 (by decide)]; xreg
  have g13 : (f2 .GPR)[13]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 3)) := by
    rw [hk2 13 (by decide)]; xreg; rw [← xq6_m3, ← h2]; generalize Gr[2]! = x; bv_omega
  have g14 : (f2 .GPR)[14]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 2)) := by
    rw [hk2 14 (by decide)]; xreg; rw [← xq6_m2, ← h2]; generalize Gr[2]! = x; bv_omega
  have gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → i ≠ 14 → (f2 .GPR)[i]! = Gr[i]! :=
    fun i hi h3 h5 h12 h13 h14 => by rw [hk2 i hi, hfk i hi h3 h5 h12 h13 h14]
  clear hgpr hcfg hrip hce hfk hk2 h4d
  subst hra1
  have hl1 := Sep.xg_loadStack_len 7 (d - 3) e.i s
  generalize hs1 : (Jit.jexec (Jit.loadStack 7 (d - 3)) e.i s).2 = s1 at *
  replace h42 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; bv_omega
  generalize hG2 : f2 .GPR = G2 at *
  -- mov %r14d,%edx; mov $6,%esi; mov %rbx,%rdi; call load_stack
  have e14 : gpr32 f2 14 = BitVec.ofInt 32 (d - 2) := by
    unfold gpr32; rw [hG2, g14]; generalize BitVec.ofInt 32 (d - 2) = x; bv_omega
  xstep Hc
  rw [e14] at hgpr
  xstep Hc
  xstep Hc
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f9a6#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [h42])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f2 .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h42]
  have hce : XGC e f2 &load_stack#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  ihave HS := load_stack_spec (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f2) (s := s1) (rd := 6)
    (k := d - 2) hce (by omega) (by xreg; rfl)
    (by xreg; generalize BitVec.ofInt 32 (d - 2) = x; bv_omega) (by decide) (by omega) (by omega) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f3 %⟨⟨hcfg3, hrip3, h43, hk3⟩, -⟩ HW
  have hfk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G2[i]! := by xq6_cs
  replace g3 : (f3 .GPR)[3]! = e.j := by rw [hk3 3 (by decide), hfk 3 (by decide), g3]
  replace g5 : (f3 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 1)) := by
    rw [hk3 5 (by decide), hfk 5 (by decide), g5]
  replace g12 : (f3 .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofNat 32 pc) := by
    rw [hk3 12 (by decide), hfk 12 (by decide), g12]
  replace g13 : (f3 .GPR)[13]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 3)) := by
    rw [hk3 13 (by decide), hfk 13 (by decide), g13]
  replace g14 : (f3 .GPR)[14]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 2)) := by
    rw [hk3 14 (by decide), hfk 14 (by decide), g14]
  replace gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → i ≠ 14 → (f3 .GPR)[i]! = Gr[i]! :=
    fun i hi h3 h5 h12 h13 h14 => by rw [hk3 i hi, hfk i hi, gk i hi h3 h5 h12 h13 h14]
  clear hgpr hcfg hrip hce hfk hk3 h4d
  subst hra1
  have hl2 := Sep.xg_loadStack_len 6 (d - 2) e.i s1
  generalize hs2 : (Jit.jexec (Jit.loadStack 6 (d - 2)) e.i s1).2 = s2 at *
  replace h43 : (f3 .GPR)[4]! = sp - 40 := by rw [h43]; bv_omega
  generalize hG3 : f3 .GPR = G3 at *
  -- mov %ebp,%edx; mov $2,%esi; mov %rbx,%rdi; call load_stack
  have e5 : gpr32 f3 5 = BitVec.ofInt 32 (d - 1) := by
    unfold gpr32; rw [hG3, g5]; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega
  xstep Hc
  rw [e5] at hgpr
  xstep Hc
  xstep Hc
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f9b5#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [h43])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f3 .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h43]
  have hce : XGC e f3 &load_stack#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  ihave HS := load_stack_spec (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f3) (s := s2) (rd := 2)
    (k := d - 1) hce (by omega) (by xreg; rfl)
    (by xreg; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega) (by decide) (by omega) (by omega) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f4 %⟨⟨hcfg4, hrip4, h44, hk4⟩, -⟩ HW
  have hfk : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G3[i]! := by xq6_cs
  replace g3 : (f4 .GPR)[3]! = e.j := by rw [hk4 3 (by decide), hfk 3 (by decide), g3]
  replace g5 : (f4 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 1)) := by
    rw [hk4 5 (by decide), hfk 5 (by decide), g5]
  replace g12 : (f4 .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofNat 32 pc) := by
    rw [hk4 12 (by decide), hfk 12 (by decide), g12]
  replace g13 : (f4 .GPR)[13]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 3)) := by
    rw [hk4 13 (by decide), hfk 13 (by decide), g13]
  replace g14 : (f4 .GPR)[14]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 2)) := by
    rw [hk4 14 (by decide), hfk 14 (by decide), g14]
  replace gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → i ≠ 14 → (f4 .GPR)[i]! = Gr[i]! :=
    fun i hi h3 h5 h12 h13 h14 => by rw [hk4 i hi, hfk i hi, gk i hi h3 h5 h12 h13 h14]
  clear hgpr hcfg hrip hce hfk hk4 h4d
  subst hra1
  have hl3 := Sep.xg_loadStack_len 2 (d - 1) e.i s2
  generalize hs3 : (Jit.jexec (Jit.loadStack 2 (d - 1)) e.i s2).2 = s3 at *
  replace h44 : (f4 .GPR)[4]! = sp - 40 := by rw [h44]; bv_omega
  rw [xq6_stypeAt_bind]
  generalize hG4 : f4 .GPR = G4 at *
  -- mov 0x140(%rbx),%rax; movslq %ebp,%rdx; movzbl (%rax,%rdx,1),%ebp
  ihave ⟨%htl, HT, HWt⟩ := xgW_types $$ HW
  ihave HWt := xq6_types_close $$ HWt
  unfold xjTypes
  ihave ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩ := HT
  obtain ⟨k, hk⟩ : ∃ k : Nat, d - 1 = k := ⟨(d - 1).toNat, by omega⟩
  have hks : k < s3.stype.length := by rw [htl.1, e.hfc]; omega
  rw [ptsN_eq_bytes 8 (e.j + 320#64) ps]
  xstep Hc with Pps (v := ps)
  all_goals try (rw [g3])
  all_goals try pside
  have e5 : gpr32 f4 5 = BitVec.ofInt 32 (d - 1) := by
    unfold gpr32; xreg; rw [g5]; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega
  xstep Hc
  rw [e5] at hgpr
  obtain ⟨hsl, hstl, hl1', hlt, hst, hlt', hss⟩ := hinv
  have hk32 : BitVec.signExtend 64 (BitVec.ofInt 32 (d - 1)) = BitVec.ofNat 64 k := by
    rw [hk, show BitVec.ofInt 32 (k : Int) = BitVec.ofNat 32 k by simp]
    exact cs_sext_ofNat (by omega)
  rw [hk32] at hgpr
  have hkL : k < (s3.stype.map (BitVec.ofNat 8)).length := by simp; omega
  ihave ⟨Pk, Ms⟩ := xg_mset8 (k := k) hkL $$ Ms
  rw [ptsN_eq_bytes 1 (ps + BitVec.ofNat 64 k) _]
  xstep Hc with Pk (v := (s3.stype.map (BitVec.ofNat 8))[k])
  all_goals try pside
  all_goals try mside
  have hvt : s3.stype.getD (d - 1).toNat 0 = s3.stype[k] := by
    rw [hk, Int.toNat_natCast]; simp [List.getD_eq_getElem?_getD, hks]
  have hvt8 : s3.stype[k] < 256 := hst _ (List.getElem_mem hks)
  rw [hvt]
  have a5 : (f4 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 s3.stype[k] := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    simp only [List.getElem_map]; apply BitVec.eq_of_toNat_eq; simp; omega
  have a3 : (f4 .GPR)[3]! = e.j := by xreg; exact g3
  have a4 : (f4 .GPR)[4]! = sp - 40 := by xreg; exact h44
  have a12 : (f4 .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofNat 32 pc) := by xreg; exact g12
  have a13 : (f4 .GPR)[13]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 3)) := by xreg; exact g13
  have a14 : (f4 .GPR)[14]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 2)) := by xreg; exact g14
  have ak : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → i ≠ 14 → (f4 .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5 h12 h13 h14
    have hx : i ≠ 0 ∧ i ≠ 2 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi h3 h5 h12 h13 h14
  ihave Pk := ptsN_of_bytes $$ Pk
  ihave Ms := Ms $$ Pk
  rw [List.set_getElem_self]
  ihave Pps := ptsN_of_bytes $$ Pps
  ihave HW := HWt $$ [Pps Ppq Ppl Ms Mq Ml]
  · iexists ps, pq, pl
    isplitr
    · ipureintro; exact ⟨hsl, hstl, hl1', hlt, hst, hlt', hss⟩
    iframe
  clear hgpr g3 g5 g12 g13 g14 gk h44 e5 hk32 hvt
  generalize hvv : s3.stype[k] = vt at *
  generalize hG5 : f4 .GPR = G5 at *
  -- mov (%rbx),%rax; mov %r12d,%edx
  ihave ⟨Hfn, HWc⟩ := xgW_fn $$ HW
  rw [ptsN_eq_bytes 8 e.j e.fp]
  xstep Hc with Hfn (v := e.fp)
  all_goals try (rw [a3])
  all_goals try pside
  have h0 : (f4 .GPR)[0]! = e.fp := by xreg
  ihave HW := HWc $$ Hfn
  have e12 : gpr32 f4 12 = BitVec.ofNat 32 pc := by
    unfold gpr32; xreg; rw [a12]; generalize BitVec.ofNat 32 pc = x; bv_omega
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
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f9d6#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (xreg; rw [a4]; done)
  all_goals try (rw [a4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  iapply (xq6_strat (c := sp - 40) (pc := pc) hcfg hrip (by xreg; rw [a4]) (by bv_omega) (by bv_omega)
    (by xreg) (by xreg) (by xreg; generalize BitVec.ofNat 32 pc = x; bv_omega) hpc) $$ HP HW P0
  iintro %f5 %⟨hcfg5, hrip5, h45, hax, hk5⟩ HW
  have g3 : (f5 .GPR)[3]! = e.j := by
    rw [hk5 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; xreg; exact a3
  have g5 : (f5 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 vt := by
    rw [hk5 5 (by decide) (by decide) (by decide) (by decide) (by decide)]; xreg; exact a5
  have g13 : (f5 .GPR)[13]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 3)) := by
    rw [hk5 13 (by decide) (by decide) (by decide) (by decide) (by decide)]; xreg; exact a13
  have g14 : (f5 .GPR)[14]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 2)) := by
    rw [hk5 14 (by decide) (by decide) (by decide) (by decide) (by decide)]; xreg; exact a14
  have gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → i ≠ 14 → (f5 .GPR)[i]! = Gr[i]! :=
    fun i hi h3 h5 h12 h13 h14 => by
    have hx : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 7 ∧ i ≠ 6 := by simp [calleeSaved] at hi; omega
    rw [hk5 i hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1, ← ak i hi h3 h5 h12 h13 h14]
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr hcfg hrip hk5 a3 a5 a12 a13 a14 ak a4
  subst hra1
  generalize hG6 : f5 .GPR = G6 at *
  -- cmp $4,%eax; je
  have e0 : gpr32 f5 0 = BitVec.ofNat 32 (Jit.strategy e.i pc) := by unfold gpr32; rw [hG6]; exact hax
  xstep Hc
  rw [e0] at hzf
  xstep Hc
  have hst' := xq6_strat_eq _ (xq6_strategy_lt e.i pc)
  have hl3' : s3.buf.length + 2018 < 2 ^ 29 := by omega
  clear hl hl1 hl2 hl3
  split at hrip
  · -- `je` taken: an array
    rename_i hz
    have hS : Jit.strategy e.i pc = 4 := hst'.1 hz
    rw [if_neg (by rw [hS]; decide)]
    simp only [Jit.jexec_bind]
    -- mov %r13d,%edx; mov %rbx,%rdi; mov $7,%esi; call guard_array
    have e13 : gpr32 f5 13 = BitVec.ofInt 32 (d - 3) := by
      unfold gpr32; rw [hgpr, g13]; generalize BitVec.ofInt 32 (d - 3) = x; bv_omega
    xstep Hc
    rw [e13] at hgpr
    xstep Hc
    xstep Hc
    ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
    rw [ptsN_eq_bytes 8 (sp - 40 - 8) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fa10#64 := ⟨_, rfl⟩
    xstep Hc with P0 writes (bytesOf 8 ra1)
    all_goals try (rw [h45])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f5 .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h45]
    have hce : XGC e f5 &guard_array#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
    ihave HS := guard_array_spec (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f5) (s := s3) (r := 7)
      (k := d - 3) hce (by omega) (by xreg; rfl)
      (by xreg; generalize BitVec.ofInt 32 (d - 3) = x; bv_omega) (by decide) (by omega) (by omega) (by omega)
    iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
    iintro %f6 %⟨⟨hcfg6, hrip6, h46, hk6⟩, -⟩ HW
    have hfk : ∀ i ∈ calleeSaved, (f5 .GPR)[i]! = G6[i]! := by xq6_cs
    replace g3 : (f6 .GPR)[3]! = e.j := by rw [hk6 3 (by decide), hfk 3 (by decide), g3]
    replace g5 : (f6 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 vt := by
      rw [hk6 5 (by decide), hfk 5 (by decide), g5]
    replace g13 : (f6 .GPR)[13]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 3)) := by
      rw [hk6 13 (by decide), hfk 13 (by decide), g13]
    replace g14 : (f6 .GPR)[14]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 2)) := by
      rw [hk6 14 (by decide), hfk 14 (by decide), g14]
    replace gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → i ≠ 14 → (f6 .GPR)[i]! = Gr[i]! :=
      fun i hi h3 h5 h12 h13 h14 => by rw [hk6 i hi, hfk i hi, gk i hi h3 h5 h12 h13 h14]
    clear hgpr hcfg hrip hce hfk hk6 h4d
    subst hra1
    have hl4 := Jit.xgrow_guardArray 7 (d - 3) e.i s3
    generalize hs4 : (Jit.jexec (Jit.guardArray 7 (d - 3)) e.i s3).2 = s4 at *
    replace h46 : (f6 .GPR)[4]! = sp - 40 := by rw [h46]; bv_omega
    generalize hG7 : f6 .GPR = G7 at *
    -- mov %r14d,%edx; mov $6,%esi; mov %rbx,%rdi; call guard_int
    have e14 : gpr32 f6 14 = BitVec.ofInt 32 (d - 2) := by
      unfold gpr32; rw [hG7, g14]; generalize BitVec.ofInt 32 (d - 2) = x; bv_omega
    xstep Hc
    rw [e14] at hgpr
    xstep Hc
    xstep Hc
    ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
    rw [ptsN_eq_bytes 8 (sp - 40 - 8) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fa20#64 := ⟨_, rfl⟩
    xstep Hc with P0 writes (bytesOf 8 ra1)
    all_goals try (rw [h46])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f6 .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h46]
    have hce : XGC e f6 &guard_int#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
    ihave HS := guard_int_spec (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f6) (s := s4) (r := 6)
      (k := d - 2) hce (by omega) (by xreg; rfl)
      (by xreg; generalize BitVec.ofInt 32 (d - 2) = x; bv_omega) (by decide) (by omega) (by omega) (by omega)
    iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
    iintro %f7 %⟨⟨hcfg7, hrip7, h47, hk7⟩, -⟩ HW
    have hfk : ∀ i ∈ calleeSaved, (f6 .GPR)[i]! = G7[i]! := by xq6_cs
    replace g3 : (f7 .GPR)[3]! = e.j := by rw [hk7 3 (by decide), hfk 3 (by decide), g3]
    replace g5 : (f7 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 vt := by
      rw [hk7 5 (by decide), hfk 5 (by decide), g5]
    replace g13 : (f7 .GPR)[13]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 3)) := by
      rw [hk7 13 (by decide), hfk 13 (by decide), g13]
    have g14' : (f7 .GPR)[14]! = G7[14]! := by rw [hk7 14 (by decide), hfk 14 (by decide)]
    replace gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → i ≠ 14 → (f7 .GPR)[i]! = Gr[i]! :=
      fun i hi h3 h5 h12 h13 h14 => by rw [hk7 i hi, hfk i hi, gk i hi h3 h5 h12 h13 h14]
    clear hgpr hcfg hrip hce hfk hk7 h4d
    subst hra1
    have hl5 := Jit.xgrow_guardInt 6 (d - 2) e.i s4
    generalize hs5 : (Jit.jexec (Jit.guardInt 6 (d - 2)) e.i s4).2 = s5 at *
    replace h47 : (f7 .GPR)[4]! = sp - 40 := by rw [h47]; bv_omega
    generalize hG8 : f7 .GPR = G8 at *
    -- mov %rbx,%rdi; call elem_addr
    xstep Hc
    ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
    rw [ptsN_eq_bytes 8 (sp - 40 - 8) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fa28#64 := ⟨_, rfl⟩
    xstep Hc with P0 writes (bytesOf 8 ra1)
    all_goals try (rw [h47])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f7 .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h47]
    have hce : XGC e f7 &elem_addr#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
    ihave HS := elem_addr_spec (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f7) (s := s5)
      hce (by omega) (by omega)
    iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
    iintro %f8 %⟨⟨hcfg8, hrip8, h48, hk8⟩, -⟩ HW
    have hfk : ∀ i ∈ calleeSaved, (f7 .GPR)[i]! = G8[i]! := by xq6_cs
    replace g3 : (f8 .GPR)[3]! = e.j := by rw [hk8 3 (by decide), hfk 3 (by decide), g3]
    replace g5 : (f8 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 vt := by
      rw [hk8 5 (by decide), hfk 5 (by decide), g5]
    replace g13 : (f8 .GPR)[13]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 3)) := by
      rw [hk8 13 (by decide), hfk 13 (by decide), g13]
    replace g14' : (f8 .GPR)[14]! = G7[14]! := by rw [hk8 14 (by decide), hfk 14 (by decide), g14']
    replace gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → i ≠ 14 → (f8 .GPR)[i]! = Gr[i]! :=
      fun i hi h3 h5 h12 h13 h14 => by rw [hk8 i hi, hfk i hi, gk i hi h3 h5 h12 h13 h14]
    clear hgpr hcfg hrip hce hfk hk8 h4d
    subst hra1
    have hl6 := Jit.xgrow_elemAddr e.i s5
    generalize hs6 : (Jit.jexec Jit.elemAddr e.i s5).2 = s6 at *
    replace h48 : (f8 .GPR)[4]! = sp - 40 := by rw [h48]; bv_omega
    generalize hG9 : f8 .GPR = G9 at *
    -- push $0; mov %rbx,%rdi; mov $0x89,%ecx; push $0xb
    ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
    ihave ⟨⟨%q1, Q1⟩, Hf⟩ := slots_succ.1 $$ Hf
    ihave ⟨⟨%q2, Q2⟩, -⟩ := slots_succ.1 $$ Hf
    rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show sp - 56 + 8 = sp - 48 by bv_omega,
      show n - 6 + 1 - 2 = n - 8 + 1 by omega]
    ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
    rw [ptsN_eq_bytes 8 (sp - 48) q2, show sp - 48 = sp - 40 - 8 by bv_omega]
    xstep Hc with Q2 writes (bytesOf 8 (0 : BitVec 64))
    all_goals try (rw [h48])
    all_goals try mside
    xstep Hc
    xstep Hc
    rw [ptsN_eq_bytes 8 (sp - 56) q1, show sp - 56 = sp - 40 - 8 - 8 by bv_omega]
    xstep Hc with Q1 writes (bytesOf 8 (11 : BitVec 64))
    all_goals try (rw [h48])
    all_goals try mside
    -- mov $1,%edx; xor %esi,%esi; mov $1,%r9d; mov $2,%r8d; call emit
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    rw [ptsN_eq_bytes 8 (sp - 40 - 8 - 8 - 8) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fa4c#64 := ⟨_, rfl⟩
    xstep Hc with P0 writes (bytesOf 8 ra1)
    all_goals try (rw [h48])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f8 .GPR)[4]! = sp - 56 - 8 := by xreg; rw [h48]; bv_omega
    have hce : XGC e f8 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
    have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 8) (s := s6) (va := 11) (vd := 0)
      (pfx := 0) (w := 1) (opc := 0x89) (reg := 2) (rm := 11) (mem := true)
      (disp := 0) hce (by omega)
      (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by rfl) (by rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega))
    ihave HM := M
    rw [show sp - 40 - 8 - 8 - 8 = sp - 56 - 8 by bv_omega, show sp - 40 - 8 - 8 = sp - 56 by bv_omega,
      show sp - 40 - 8 = sp - 48 by bv_omega]
    iapply (xgspecR_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW [Q1 Q2] P0
    · unfold emitArgs
      rw [h4d, show sp - 56 - 8 + 8#64 = sp - 56 by bv_omega, show sp - 56 - 8 + 16#64 = sp - 48 by bv_omega]
      ihave Q1 := ptsN_of_bytes $$ Q1
      ihave Q2 := ptsN_of_bytes $$ Q2
      iframe Q1 Q2
    iintro %f9 %⟨hcfg9, hrip9, h49, hk9⟩ ⟨Q1, Q2⟩ HW
    rw [h4d, show sp - 56 - 8 + 8#64 = sp - 56 by bv_omega, show sp - 56 - 8 + 16#64 = sp - 48 by bv_omega]
    have hfk : ∀ i ∈ calleeSaved, (f8 .GPR)[i]! = G9[i]! := by xq6_cs
    replace g3 : (f9 .GPR)[3]! = e.j := by rw [hk9 3 (by decide), hfk 3 (by decide), g3]
    replace g5 : (f9 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 vt := by
      rw [hk9 5 (by decide), hfk 5 (by decide), g5]
    replace g13 : (f9 .GPR)[13]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 3)) := by
      rw [hk9 13 (by decide), hfk 13 (by decide), g13]
    replace g14' : (f9 .GPR)[14]! = G7[14]! := by rw [hk9 14 (by decide), hfk 14 (by decide), g14']
    replace gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → i ≠ 14 → (f9 .GPR)[i]! = Gr[i]! :=
      fun i hi h3 h5 h12 h13 h14 => by rw [hk9 i hi, hfk i hi, gk i hi h3 h5 h12 h13 h14]
    clear hgpr hcfg hrip hce hfk hk9 h4d M
    subst hra1
    have hl7 := Sep.xg_emit_len 0 1 0x89 2 true 11 0 e.i s6
    generalize hs7 : (Jit.jexec (Jit.emit 0 1 0x89 2 true 11 0) e.i s6).2 = s7 at *
    replace h49 : (f9 .GPR)[4]! = sp - 56 := by rw [h49]; bv_omega
    generalize hG10 : f9 .GPR = G10 at *
    -- pop %rax; mov %ebp,%ecx; pop %rdx; mov %rbx,%rdi; mov %r13d,%edx
    rw [ptsN_eq_bytes 8 (sp - 56) 11, ptsN_eq_bytes 8 (sp - 48) 0]
    xstep Hc with Q1 (v := (11 : BitVec 64))
    all_goals try (rw [h49])
    all_goals try mside
    have e5 : gpr32 f9 5 = BitVec.ofNat 32 vt := by unfold gpr32; xreg; exact g5
    xstep Hc
    rw [e5] at hgpr
    xstep Hc with Q2 (v := (0 : BitVec 64))
    all_goals try (rw [h49, show sp - 56 + 8 = sp - 48 by bv_omega])
    all_goals try (xreg; rw [h49, show sp - 56 + 8 = sp - 48 by bv_omega]; done)
    all_goals try mside
    xstep Hc
    have e13 : gpr32 f9 13 = BitVec.ofInt 32 (d - 3) := by
      unfold gpr32; xreg; rw [g13]; generalize BitVec.ofInt 32 (d - 3) = x; bv_omega
    xstep Hc
    rw [e13] at hgpr
    have a4 : (f9 .GPR)[4]! = sp - 40 := by xreg; rw [h49]; bv_omega
    have a7 : (f9 .GPR)[7]! = e.j := by xreg; exact g3
    have a1 : (f9 .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 vt := by
      xreg; generalize BitVec.ofNat 32 vt = x; bv_omega
    have a2 : (f9 .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 (d - 3) := by
      xreg; generalize BitVec.ofInt 32 (d - 3) = x; bv_omega
    have ak : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → i ≠ 14 → (f9 .GPR)[i]! = Gr[i]! := by
      intro i hi h3 h5 h12 h13 h14
      have hx : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi h3 h5 h12 h13 h14
    clear hgpr
    generalize hG11 : f9 .GPR = G11 at *
    -- pop %rbx; mov $2,%esi; pop %rbp; pop %r12; pop %r13; pop %r14; jmp store_stack
    xstep Hc with P1 (v := Gr[3]!)
    all_goals try (rw [a4])
    all_goals try mside
    xstep Hc
    have hpa : sp - 40 + 8 = sp - 32 := by bv_omega
    have hpb : sp - 32 + 8 = sp - 24 := by bv_omega
    have hpc' : sp - 24 + 8 = sp - 16 := by bv_omega
    have hpd : sp - 16 + 8 = sp - 8 := by bv_omega
    xstep Hc with P2 (v := Gr[5]!)
    all_goals try (simp only [hgpr, a4, hpa])
    all_goals try (xreg; rw [a4, hpa]; done)
    all_goals try mside
    xstep Hc with P3 (v := Gr[12]!)
    all_goals try (rw [a4, hpa, hpb])
    all_goals try mside
    xstep Hc with P4 (v := Gr[13]!)
    all_goals try (rw [a4, hpa, hpb, hpc'])
    all_goals try mside
    xstep Hc with P5 (v := Gr[14]!)
    all_goals try (rw [a4, hpa, hpb, hpc', hpd])
    all_goals try mside
    xstep Hc
    have hsp4 : (f9 .GPR)[4]! = Gr[4]! := by xreg; rw [a4, hsp]; bv_omega
    have hcs : ∀ i ∈ calleeSaved, (f9 .GPR)[i]! = Gr[i]! := by
      intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        first | rfl | exact ak _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hcs' : XGC e f9 &store_stack#64 := ⟨hcfg, hrip, by rw [hsp4, hsp]; exact hal, by xreg; exact a7⟩
    ihave Q1 := ptsN_of_bytes $$ Q1
    ihave Q2 := ptsN_of_bytes $$ Q2
    ihave P1 := ptsN_of_bytes $$ P1
    ihave P2 := ptsN_of_bytes $$ P2
    ihave P3 := ptsN_of_bytes $$ P3
    ihave P4 := ptsN_of_bytes $$ P4
    ihave P5 := ptsN_of_bytes $$ P5
    ihave HW := xgW_pop (e := e) (sp := sp - 40) (n := n - 5) (s := s7) 2 (by omega) (by bv_omega) $$ [HW Q1 Q2]
    · rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show n - 5 - 2 = n - 8 + 1 by omega]
      iframe HW
      iapply slots_succ.2
      isplitl [Q1]
      · iexists _; iexact Q1
      rw [show sp - 56 + 8 = sp - 48 by bv_omega]
      iapply slots_succ.2
      isplitl [Q2]
      · iexists _; iexact Q2
      iapply slots_zero
    ihave HW := xgW_pop (e := e) (sp := sp) (n := n) (s := s7) 5 (by omega) (by rw [← hsp]; omega) $$ [HW P1 P2 P3 P4 P5]
    · rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 from rfl]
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
      rw [hpc']
      iapply slots_succ.2
      isplitl [P4]
      · iexists _; iexact P4
      rw [hpd]
      iapply slots_succ.2
      isplitl [P5]
      · iexists _; iexact P5
      iapply slots_zero
    have T := xgspec_tail (e := e) (Φ := Φ) (E := E) (n := n) (s := s7) (G0 := Gr)
      (m := Jit.storeStack 2 (d - 3) vt) (r := noRes) (ra := ra) (dq' := dq) (pm' := pm)
      (R := fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (Jit.jexec (Jit.storeStack 2 (d - 3) vt) e.i s7).2))
      hsp4 hcs hpm
    rw [hsp] at T
    ihave HS := store_stack_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f9) (s := s7) (rs := 2)
      (k := d - 3) (t := vt)
      hcs' (by omega) (by xreg; rfl) (by xreg; exact a2)
      (by xreg; exact a1) (by decide) (by omega) (by omega) (by omega) (by omega)
    iapply T $$ HS HP HW Hr Hk
    iintro %f' %_ HW
    isplitr
    · ipureintro; trivial
    iexact HW
  · -- generic
    rename_i hz
    have hS : Jit.strategy e.i pc ≠ 4 := fun h => hz (hst'.2 h)
    rw [if_pos hS]
    simp only [Jit.jexec_bind]
    -- mov %rbx,%rdi; mov $4,%esi; call call_helper
    xstep Hc
    xstep Hc
    ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
    rw [ptsN_eq_bytes 8 (sp - 40 - 8) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f9e8#64 := ⟨_, rfl⟩
    xstep Hc with P0 writes (bytesOf 8 ra1)
    all_goals try (rw [h45])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f5 .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h45]
    have hce : XGC e f5 &call_helper#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
    ihave HS := call_helper_spec (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f5) (s := s3)
      hce (by omega) (show (f5 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 4 by xreg; rfl) (by decide) (by omega)
    iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
    iintro %f6 %⟨⟨hcfg6, hrip6, h46, hk6⟩, -⟩ HW
    have hfk : ∀ i ∈ calleeSaved, (f5 .GPR)[i]! = G6[i]! := by xq6_cs
    replace g3 : (f6 .GPR)[3]! = e.j := by rw [hk6 3 (by decide), hfk 3 (by decide), g3]
    replace g5 : (f6 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 vt := by
      rw [hk6 5 (by decide), hfk 5 (by decide), g5]
    replace g13 : (f6 .GPR)[13]! = BitVec.setWidth 64 (BitVec.ofInt 32 (d - 3)) := by
      rw [hk6 13 (by decide), hfk 13 (by decide), g13]
    replace gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → i ≠ 14 → (f6 .GPR)[i]! = Gr[i]! :=
      fun i hi h3 h5 h12 h13 h14 => by rw [hk6 i hi, hfk i hi, gk i hi h3 h5 h12 h13 h14]
    clear hgpr hcfg hrip hce hfk hk6 h4d
    subst hra1
    have hl4 := Jit.xgrow_callHelper 4 e.i s3
    generalize hs4 : (Jit.jexec (Jit.callHelper 4) e.i s3).2 = s4 at *
    replace h46 : (f6 .GPR)[4]! = sp - 40 := by rw [h46]; bv_omega
    generalize hG7 : f6 .GPR = G7 at *
    -- mov %ebp,%ecx; mov %r13d,%edx; mov %rbx,%rdi; xor %esi,%esi
    have e5 : gpr32 f6 5 = BitVec.ofNat 32 vt := by unfold gpr32; rw [hG7]; exact g5
    xstep Hc
    rw [e5] at hgpr
    have e13 : gpr32 f6 13 = BitVec.ofInt 32 (d - 3) := by
      unfold gpr32; xreg; rw [g13]; generalize BitVec.ofInt 32 (d - 3) = x; bv_omega
    xstep Hc
    rw [e13] at hgpr
    xstep Hc
    xstep Hc
    have a4 : (f6 .GPR)[4]! = sp - 40 := by xreg; rw [h46]
    have a7 : (f6 .GPR)[7]! = e.j := by xreg; exact g3
    have a1 : (f6 .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 vt := by
      xreg; generalize BitVec.ofNat 32 vt = x; bv_omega
    have a2 : (f6 .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 (d - 3) := by
      xreg; generalize BitVec.ofInt 32 (d - 3) = x; bv_omega
    have a6 : (f6 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
      xreg; first | rfl | bv_omega | bv_decide
    have ak : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → i ≠ 14 → (f6 .GPR)[i]! = Gr[i]! := by
      intro i hi h3 h5 h12 h13 h14
      have hx : i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi h3 h5 h12 h13 h14
    clear hgpr
    generalize hG8 : f6 .GPR = G8 at *
    -- pop %rbx; pop %rbp; pop %r12; pop %r13; pop %r14; jmp store_stack
    have hpa : sp - 40 + 8 = sp - 32 := by bv_omega
    have hpb : sp - 32 + 8 = sp - 24 := by bv_omega
    have hpc' : sp - 24 + 8 = sp - 16 := by bv_omega
    have hpd : sp - 16 + 8 = sp - 8 := by bv_omega
    xstep Hc with P1 (v := Gr[3]!)
    all_goals try (rw [a4])
    all_goals try mside
    xstep Hc with P2 (v := Gr[5]!)
    all_goals try (rw [a4, hpa])
    all_goals try mside
    xstep Hc with P3 (v := Gr[12]!)
    all_goals try (rw [a4, hpa, hpb])
    all_goals try mside
    xstep Hc with P4 (v := Gr[13]!)
    all_goals try (rw [a4, hpa, hpb, hpc'])
    all_goals try mside
    xstep Hc with P5 (v := Gr[14]!)
    all_goals try (rw [a4, hpa, hpb, hpc', hpd])
    all_goals try mside
    xstep Hc
    have hsp4 : (f6 .GPR)[4]! = Gr[4]! := by xreg; rw [a4, hsp]; bv_omega
    have hcs : ∀ i ∈ calleeSaved, (f6 .GPR)[i]! = Gr[i]! := by
      intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        first | rfl | exact ak _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hcs' : XGC e f6 &store_stack#64 := ⟨hcfg, hrip, by rw [hsp4, hsp]; exact hal, by xreg; exact a7⟩
    ihave P1 := ptsN_of_bytes $$ P1
    ihave P2 := ptsN_of_bytes $$ P2
    ihave P3 := ptsN_of_bytes $$ P3
    ihave P4 := ptsN_of_bytes $$ P4
    ihave P5 := ptsN_of_bytes $$ P5
    rw [show n - 6 + 1 = n - 5 by omega]
    ihave HW := xgW_pop (e := e) (sp := sp) (n := n) (s := s4) 5 (by omega) (by rw [← hsp]; omega) $$ [HW P1 P2 P3 P4 P5]
    · rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 from rfl]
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
      rw [hpc']
      iapply slots_succ.2
      isplitl [P4]
      · iexists _; iexact P4
      rw [hpd]
      iapply slots_succ.2
      isplitl [P5]
      · iexists _; iexact P5
      iapply slots_zero
    have T := xgspec_tail (e := e) (Φ := Φ) (E := E) (n := n) (s := s4) (G0 := Gr)
      (m := Jit.storeStack 0 (d - 3) vt) (r := noRes) (ra := ra) (dq' := dq) (pm' := pm)
      (R := fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (Jit.jexec (Jit.storeStack 0 (d - 3) vt) e.i s4).2))
      hsp4 hcs hpm
    rw [hsp] at T
    ihave HS := store_stack_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f6) (s := s4) (rs := 0)
      (k := d - 3) (t := vt)
      hcs' (by omega) (by xreg; exact a6) (by xreg; exact a2)
      (by xreg; exact a1) (by decide) (by omega) (by omega) (by omega) (by omega)
    iapply T $$ HS HP HW Hr Hk
    iintro %f' %_ HW
    isplitr
    · ipureintro; trivial
    iexact HW

end SafeJIT.X86.Sep
