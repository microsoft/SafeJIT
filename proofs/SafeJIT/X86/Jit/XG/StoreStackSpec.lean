import SafeJIT.X86.Jit.XG.StoreStack
import SafeJIT.X86.BridgeMemAluVsb

/-! `store_stack` (`src/x86_64/jit.c`): the proof of `store_stack_spec`, from the prologue
through the `virt` test and the two `emit` paths to the join `vsb_ss_join`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The `virt` byte of `xgW`. -/
theorem vsb_xgW_vb {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ptsN (e.j + 377#64) (.own 1) rwPerm 1 (if s.virt then (1 : BitVec (8 * 1)) else 0) ∗
      (ptsN (e.j + 377#64) (.own 1) rwPerm 1 (if s.virt then (1 : BitVec (8 * 1)) else 0) -∗
        xgW e n sp s) := by
  unfold xgW xgR xjVirt
  iintro ⟨%hk, Hs, Hos, HS, Hfn, HL, Hfb, ⟨%pk, %pa, %hvi, Vv, R⟩, %ht⟩
  iframe Vv
  iintro Vv
  isplitr
  · ipureintro; exact hk
  iframe Hs Hos HS Hfn HL Hfb
  isplitl [Vv R]
  · iexists pk, pa
    isplitr
    · ipureintro; exact hvi
    iframe Vv R
  ipureintro; exact ht

theorem vsb_ss_mod4 (k : Nat) (hk : k < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 k &&& 3#32 - 0) = BitVec.ofNat 64 (k % 4) := by
  rw [show (3#32 - 0 : BitVec 32) = 3#32 from rfl]
  have h : BitVec.ofNat 32 k &&& 3#32 = BitVec.ofNat 32 (k % 4) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show (3 % 2 ^ 32 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [h]
  have hx : BitVec.ofNat 32 (k % 4) < 4#32 := by rw [BitVec.lt_def]; simp; omega
  have : BitVec.signExtend 64 (BitVec.ofNat 32 (k % 4)) = BitVec.setWidth 64 (BitVec.ofNat 32 (k % 4)) := by
    generalize BitVec.ofNat 32 (k % 4) = x at hx; bv_decide
  rw [this]; apply BitVec.eq_of_toNat_eq; simp; omega

variable [SafeJIT.Holds emit_os_spec.Stmt]

set_option hygiene false in
/-- The common tail of the `virt` path: close the virtual stack and the two pushed slots, then
`vsb_ss_join`. -/
local macro "vsb_ss_vtail" : tactic => `(tactic| (
    ihave Ppk := ptsN_of_bytes $$ Ppk
    ihave Ppa := ptsN_of_bytes $$ Ppa
    have hMk : mblock pk s1.pkind.length ((s1.pkind.map (BitVec.ofNat 8)).set k 1#8) =
        mblock pk (s1.pkind.set k Jit.P_REG).length ((s1.pkind.set k Jit.P_REG).map (BitVec.ofNat 8)) := by
      simp [List.map_set, Jit.P_REG]
    ihave Mk := xg_cv hMk $$ Mk
    have hMa : mblock pa (8 * s1.parg.length) (wordsBytes (s1.parg.set k 0)) =
        mblock pa (8 * (s1.parg.set k 0).length) (wordsBytes (s1.parg.set k 0)) := by
      simp
    ihave Ma := xg_cv hMa $$ Ma
    have hvi2 := vsb_sp_inv (k := k) (kind := Jit.P_REG) (a := 0) hvi (by decide)
      (fun h => by simp [Jit.P_REG, Jit.P_LOCAL] at h) (by omega)
    ihave HW := KV $$ %s1.virt %(if k < s1.pb then k else s1.pb) %(s1.pkind.set k Jit.P_REG)
      %(s1.parg.set k 0) %s1.spb %s1.spk %s1.spa [Vv Vpb Ppk Mk Ppa Ma Vspb Vspk Vspa]
    · iexists pk, pa
      isplitr
      · ipureintro; exact hvi2
      iframe
    ihave P6 := ptsN_of_bytes $$ P6
    ihave P7 := ptsN_of_bytes $$ P7
    ihave HW := (xgW_pop (e := e) (sp := sp - 40) (n := n - 5) 2 (by omega) (by bv_omega)) $$ [P6 P7 HW]
    · rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show n - 5 - 2 = n - 8 + 1 by omega]
      iframe HW
      iapply slots_succ.2
      isplitl [P7]
      · iexists _; iexact P7
      rw [show sp - 56 + 8 = sp - 48 by bv_omega]
      iapply slots_succ.2
      isplitl [P6]
      · iexists _; iexact P6
      iapply slots_zero
    iapply (vsb_ss_join (e := e) (Φ := Φ) (E := E) (n := n) (Gr := Gr) (sp := sp) (ra := ra) (dq := dq)
      (pm := pm) (k := k) (t := t) hcfg (by rw [hrip] <;> rfl) r3 r12 r13 r4 rk hpm (by omega) ht
      (by omega) hn8) $$ Hc HW P1 P2 P3 P4 P5 Hr Hk
))

set_option maxHeartbeats 16000000 in
spec_holds store_stack_spec := by
  obtain ⟨k, rfl⟩ : ∃ k' : Nat, k = k' := ⟨k.toNat, by omega⟩
  unfold XGSpec XGSpecR
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40d680#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hnl := e.hnl
  have hms := e.hms
  have hfc := e.hfc
  have hz : (BitVec.ofNat 32 rs).setWidth 64 = BitVec.ofNat 64 rs := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal ⊢
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans vsbSsCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  ihave ⟨Hf, HW⟩ := xgW_push 5 (by omega) $$ HW
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, P4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, P5⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 by rfl, show sp - 40 + 8 = sp - 32 by bv_omega,
    show sp - 32 + 8 = sp - 24 by bv_omega, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega]
  -- push %r13
  rw [ptsN_eq_bytes 8 (sp - 8) w5]
  xstep Hc with P5 writes (bytesOf 8 Gr[13]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  -- mov %esi,%r8d
  have e6 : gpr32 f 6 = BitVec.ofNat 32 rs := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6, hz] at hgpr
  -- mov %ecx,%r13d
  have e1 : gpr32 f 1 = BitVec.ofNat 32 t := by unfold gpr32; xreg; exact h1
  xstep Hc
  rw [e1] at hgpr
  -- push %r12
  rw [ptsN_eq_bytes 8 (sp - 16) w4, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P4 writes (bytesOf 8 Gr[12]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- movslq %edx,%r12
  have e2 : gpr32 f 2 = BitVec.ofNat 32 k := by unfold gpr32; xreg; rw [h2]; simp
  xstep Hc
  have hk32 : BitVec.signExtend 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 k := cs_sext_ofNat (by omega)
  rw [e2, hk32] at hgpr
  -- push %rbp
  rw [ptsN_eq_bytes 8 (sp - 24) w3, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P3 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- mov %r12,%rbp
  xstep Hc
  -- push %rbx
  rw [ptsN_eq_bytes 8 (sp - 32) w2, show sp - 32 = sp - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- mov %rdi,%rbx; sub $8,%rsp
  xstep Hc
  xstep Hc
  -- cmpb $0,0x179(%rdi); je
  ihave ⟨Vv, KV⟩ := vsb_xgW_vb $$ HW
  rw [ptsN_eq_bytes 1 (e.j + 377#64) _]
  xstep Hc with Vv (v := (if s.virt then (1 : BitVec (8 * 1)) else 0))
  all_goals try (rw [h7])
  all_goals try pside
  ihave HW := KV $$ Vv
  xstep Hc
  have a4 : (f .GPR)[4]! = sp - 40 := by xreg; bv_omega
  have a3 : (f .GPR)[3]! = e.j := by xreg; exact h7
  have a7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  have a5 : (f .GPR)[5]! = BitVec.ofNat 64 k := by xreg
  have a12 : (f .GPR)[12]! = BitVec.ofNat 64 k := by xreg
  have a13 : BitVec.setWidth 8 (f .GPR)[13]! = BitVec.ofNat 8 t := by
    xreg; apply BitVec.eq_of_toNat_eq; simp
  have a8 : (f .GPR)[8]! = BitVec.ofNat 64 rs := by xreg
  have ak : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h5 h12 h13
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hGa : f .GPR = Ga at *
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P4 := ptsN_of_bytes $$ P4
  ihave P5 := ptsN_of_bytes $$ P5
  rw [show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega, show sp - 8 - 8 - 8 = sp - 24 by bv_omega,
    show sp - 8 - 8 = sp - 16 by bv_omega]
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 5 - 2 = n - 8 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%w7, P7⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w6, P6⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show sp - 56 - 8 = sp - 64 by bv_omega,
    show sp - 56 + 8 = sp - 48 by bv_omega]
  cases hv : s.virt
  · simp only [hv] at hrip
    rw [if_pos (by decide)] at hrip
    rw [vsb_ss_jexec_f rs k t e.i s hv, hfc]
    -- mov (%rdi),%rax
    ihave #Hnl := gP_nl $$ HP
    ihave ⟨Hfn, HWc⟩ := xgW_fn $$ HW
    rw [ptsN_eq_bytes 8 e.j e.fp]
    xstep Hc with Hfn (v := e.fp)
    all_goals try (rw [a7])
    all_goals try pside
    ihave HW := HWc $$ Hfn
    -- mov $1,%edx; mov $1,%r9d; xor %esi,%esi; mov $0x89,%ecx
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    -- add 0x14(%rax),%ebp
    have b5 : gpr32 f 5 = BitVec.ofNat 32 k := by unfold gpr32; xreg; rw [a5]; simp
    have b0 : (f .GPR)[0]! = e.fp := by xreg
    ihave Hnb := (show ptsN (e.fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 e.fi.fc.nlocals) ⊢
        bytesQ (e.fp + 20#64) .discard rwPerm (bytesOf 4 (BitVec.ofNat 32 e.fi.fc.nlocals)) by
      rw [ptsN_eq_bytes]) $$ Hnl
    xstep Hc with Hnb (v := BitVec.ofNat 32 e.fi.fc.nlocals)
    all_goals try (rw [b0])
    all_goals try pside
    rw [b5] at hgpr
    -- shl $3,%ebp
    have c5 : gpr32 f 5 = BitVec.ofNat 32 k + BitVec.ofNat 32 e.fi.fc.nlocals := by
      unfold gpr32; xreg; simp
    xstep Hc
    rw [c5, show (3#8 &&& 31#8) = 3#8 from rfl] at hgpr
    have hvd : (BitVec.setWidth 64 ((BitVec.ofNat 32 k + BitVec.ofNat 32 e.fi.fc.nlocals) <<< 3#8)).setWidth 32 =
        BitVec.ofInt 32 (((e.fi.fc.nlocals : Int) + (k : Int)) * 8) := by
      rw [show (((e.fi.fc.nlocals : Int) + (k : Int)) * 8) = (((e.fi.fc.nlocals + k) * 8 : Nat) : Int) by
        push_cast; rfl, BitVec.ofInt_natCast]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      omega
    generalize hvv : BitVec.setWidth 64 ((BitVec.ofNat 32 k + BitVec.ofNat 32 e.fi.fc.nlocals) <<< 3#8) = vd at *
    -- push %rbp; push $3; call emit
    rw [ptsN_eq_bytes 8 (sp - 48) w6]
    xstep Hc with P6 writes (bytesOf 8 vd)
    all_goals try (rw [show Ga[4]! - 8 = sp - 48 by rw [a4]; bv_omega])
    all_goals try (rw [show (f .GPR)[5]! = vd by xreg])
    all_goals try mside
    rw [ptsN_eq_bytes 8 (sp - 56) w7]
    xstep Hc with P7 writes (bytesOf 8 (3 : BitVec 64))
    all_goals try (rw [show Ga[4]! - 8 - 8 = sp - 56 by rw [a4]; bv_omega])
    all_goals try mside
    rw [ptsN_eq_bytes 8 (sp - 64) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d753#64 := ⟨_, rfl⟩
    xstep Hc with P0 writes (bytesOf 8 ra1)
    all_goals try (rw [show Ga[4]! - 8 - 8 - 8 = sp - 64 by rw [a4]; bv_omega])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f .GPR)[4]! = sp - 56 - 8 := by xreg; rw [a4]; bv_omega
    have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact a7⟩
    have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 8) (s := s) (va := 3) (vd := vd)
      (pfx := 0) (w := 1) (opc := 0x89) (reg := rs) (rm := 3) (mem := true)
      (disp := ((e.fi.fc.nlocals : Int) + (k : Int)) * 8) hce (by omega)
      (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
      (by xreg; rw [a8]; apply BitVec.eq_of_toNat_eq; simp <;> omega) (by xreg; rfl)
      (by decide) hvd (by decide) (by decide) (by decide) hrs (by decide) (by omega) (by omega)
      (by omega))
    ihave HM := M
    rw [show sp - 64 = sp - 56 - 8 by bv_omega]
    iapply (xgspecR_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW [P6 P7] P0
    · unfold emitArgs
      rw [h4d, show sp - 56 - 8 + 8#64 = sp - 56 by bv_omega, show sp - 56 - 8 + 16#64 = sp - 48 by bv_omega]
      ihave P6 := ptsN_of_bytes $$ P6
      ihave P7 := ptsN_of_bytes $$ P7
      iframe P6 P7
    have hfk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
      intro i hi h3 h5 h12 h13
      have hx : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 9 := by simp [calleeSaved] at hi; omega
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact ak i hi h3 h5 h12 h13
    have hf3 : (f .GPR)[3]! = e.j := by xreg; exact a3
    have hf12 : (f .GPR)[12]! = BitVec.ofNat 64 k := by xreg; exact a12
    have hf13 : BitVec.setWidth 8 (f .GPR)[13]! = BitVec.ofNat 8 t := by xreg; exact a13
    iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨P7, P6⟩ HW
    rw [h4d, show sp - 56 - 8 + 8#64 = sp - 56 by bv_omega, show sp - 56 - 8 + 16#64 = sp - 48 by bv_omega]
    have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide), hf3]
    have g12 : (f2 .GPR)[12]! = BitVec.ofNat 64 k := by rw [hk2 12 (by decide), hf12]
    have g13 : BitVec.setWidth 8 (f2 .GPR)[13]! = BitVec.ofNat 8 t := by rw [hk2 13 (by decide), hf13]
    have gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f2 .GPR)[i]! = Gr[i]! :=
      fun i hi h3 h5 h12 h13 => by rw [hk2 i hi, hfk i hi h3 h5 h12 h13]
    clear hgpr hcfg hrip M hce hfk hf3 hf12 hf13 hk2
    subst hra1
    generalize hG2 : f2 .GPR = G2 at *
    -- pop %rax; pop %rdx; jmp
    rw [ptsN_eq_bytes 8 (sp - 56) 3, ptsN_eq_bytes 8 (sp - 48) vd]
    xstep Hc with P7 (v := 3)
    all_goals try (rw [show G2[4]! = sp - 56 by rw [h42]; bv_omega])
    all_goals try mside
    xstep Hc with P6 (v := vd)
    all_goals try (rw [show G2[4]! + 8 = sp - 48 by rw [h42]; bv_omega])
    all_goals try mside
    xstep Hc
    ihave P6 := ptsN_of_bytes $$ P6
    ihave P7 := ptsN_of_bytes $$ P7
    ihave HW := (xgW_pop (e := e) (sp := sp - 40) (n := n - 5) 2 (by omega) (by bv_omega)) $$ [P6 P7 HW]
    · rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show n - 5 - 2 = n - 8 + 1 by omega]
      iframe HW
      iapply slots_succ.2
      isplitl [P7]
      · iexists _; iexact P7
      rw [show sp - 56 + 8 = sp - 48 by bv_omega]
      iapply slots_succ.2
      isplitl [P6]
      · iexists _; iexact P6
      iapply slots_zero
    iapply (vsb_ss_join (e := e) (Φ := Φ) (E := E) (n := n) (Gr := Gr) (sp := sp) (ra := ra) (dq := dq)
      (pm := pm) (k := k) (t := t) hcfg hrip (by xreg; exact g3) (by xreg; exact g12) (by xreg; exact g13)
      (by xreg; rw [h42]; bv_omega) ?_ hpm (by omega) ht (by omega) hn8) $$ Hc HW P1 P2 P3 P4 P5 Hr Hk
    intro i hi h3 h5 h12 h13
    have hx : i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 4 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi h3 h5 h12 h13
  · simp only [hv] at hrip
    rw [if_neg (by decide)] at hrip
    rw [vsb_ss_jexec_v rs k t e.i s hv]
    have b12 : gpr32 f 12 = BitVec.ofNat 32 k := by unfold gpr32; rw [hGa, a12]; simp
    -- mov %r12d,%edx
    xstep Hc
    rw [b12] at hgpr
    -- push $0
    rw [ptsN_eq_bytes 8 (sp - 48) w6]
    xstep Hc with P6 writes (bytesOf 8 (0 : BitVec 64))
    all_goals try (rw [show Ga[4]! - 8 = sp - 48 by rw [a4]; bv_omega])
    all_goals try mside
    -- mov $0x89,%ecx; xor %esi,%esi
    xstep Hc
    xstep Hc
    -- sar $0x1f,%edx
    have c2 : gpr32 f 2 = BitVec.ofNat 32 k := by unfold gpr32; xreg; simp
    xstep Hc
    have hkx : BitVec.ofNat 32 k < 0x80000000#32 := by rw [BitVec.lt_def]; simp; omega
    have hs0 : (BitVec.ofNat 32 k).sshiftRight' 31#8 = 0 := by
      generalize BitVec.ofNat 32 k = x at hkx; bv_decide
    rw [c2, hs0, show BitVec.setWidth 64 (0 : BitVec 32) = 0 from rfl] at hgpr
    -- xor %r9d,%r9d; shr $0x1e,%edx
    xstep Hc
    have d2 : gpr32 f 2 = 0 := by unfold gpr32; xreg; rfl
    xstep Hc
    rw [d2, show (0 : BitVec 32) >>> (30#8 &&& 31#8) = 0 from rfl,
      show BitVec.setWidth 64 (0 : BitVec 32) = 0 from rfl] at hgpr
    -- lea (%r12,%rdx,1),%eax; and $3,%eax; sub %edx,%eax; mov $1,%edx; cltq
    xstep Hc
    have e0 : gpr32 f 0 = BitVec.ofNat 32 k := by unfold gpr32; xreg; rw [a12]; simp
    xstep Hc
    rw [e0] at hgpr
    have f0 : gpr32 f 0 = BitVec.ofNat 32 k &&& 3#32 := by unfold gpr32; xreg; simp
    have f2 : gpr32 f 2 = 0 := by unfold gpr32; xreg; rfl
    xstep Hc
    rw [f0, f2] at hgpr
    xstep Hc
    have g0 : gpr32 f 0 = BitVec.ofNat 32 k &&& 3#32 - 0 := by unfold gpr32; xreg; simp
    xstep Hc
    rw [g0, vsb_ss_mod4 k (by omega)] at hgpr
    -- mov 0x419dd0(,%rax,4),%eax
    have hm4 : k % 4 < 4 := Nat.mod_lt _ (by decide)
    generalize hm : k % 4 = m at *
    have hadr : BitVec.ofNat 64 m <<< 2#2 + 4300240#64 = BitVec.ofNat 64 (0x419dd0 + 4 * m) := by
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;> decide
    ihave #HC := gP_ctx $$ HP
    ihave %hpr := rtCtx_pm $$ HC
    ihave #Hj := vscore_pool_ro (pm := e.pm) hm4 $$ HC
    xstep Hc with Hj (v := BitVec.ofNat 32 (Jit.pool.getD m 0))
    all_goals try (rw [hadr])
    all_goals try (simpa using (huser 0 (by simp [bytesOf])).canonical)
    all_goals try (rw [BitVec.add_zero]; exact hdat.load4 hfit)
    all_goals try (simpa using hdat.readable hfit hpr (n := 4) (off := 0) (by simp [bytesOf]))
    all_goals try (exact hdat.load4 hfit)
    all_goals try (simpa using hdat.load4 hfit)
    -- push %rax
    rw [ptsN_eq_bytes 8 (sp - 56) w7]
    xstep Hc with P7 writes (bytesOf 8 (BitVec.setWidth 64 (BitVec.ofNat 32 (Jit.pool.getD m 0))))
    all_goals try (rw [show Ga[4]! - 8 - 8 = sp - 56 by rw [a4]; bv_omega])
    all_goals try (rw [show (f .GPR)[0]! = BitVec.setWidth 64 (BitVec.ofNat 32 (Jit.pool.getD m 0)) by xreg])
    all_goals try mside
    -- call emit
    rw [ptsN_eq_bytes 8 (sp - 64) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d6d8#64 := ⟨_, rfl⟩
    xstep Hc with P0 writes (bytesOf 8 ra1)
    all_goals try (rw [show Ga[4]! - 8 - 8 - 8 = sp - 64 by rw [a4]; bv_omega])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f .GPR)[4]! = sp - 56 - 8 := by xreg; rw [a4]; bv_omega
    have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact a7⟩
    have hpreg : Jit.preg k = Jit.pool.getD m 0 := by simp [Jit.preg, Jit.NPOOL, hm]
    have hva : (BitVec.setWidth 64 (BitVec.ofNat 32 (Jit.pool.getD m 0))).setWidth 32 =
        BitVec.ofNat 32 (Jit.preg k) := by
      rw [hpreg]; apply BitVec.eq_of_toNat_eq; simp
    have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 8) (s := s)
      (va := BitVec.setWidth 64 (BitVec.ofNat 32 (Jit.pool.getD m 0))) (vd := 0)
      (pfx := 0) (w := 1) (opc := 0x89) (reg := rs) (rm := Jit.preg k) (mem := false) (disp := 0)
      hce (by omega)
      (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
      (by xreg; rw [a8]; apply BitVec.eq_of_toNat_eq; simp <;> omega) (by xreg; rfl)
      hva (by decide) (by decide) (by decide) (by decide) hrs (vscore_preg_lt k) (by decide) (by decide)
      (by omega))
    ihave HM := M
    rw [show sp - 64 = sp - 56 - 8 by bv_omega]
    iapply (xgspecR_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW [P6 P7] P0
    · unfold emitArgs
      rw [h4d, show sp - 56 - 8 + 8#64 = sp - 56 by bv_omega, show sp - 56 - 8 + 16#64 = sp - 48 by bv_omega]
      ihave P6 := ptsN_of_bytes $$ P6
      ihave P7 := ptsN_of_bytes $$ P7
      iframe P6 P7
    have hfk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
      intro i hi h3 h5 h12 h13
      have hx : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 9 := by simp [calleeSaved] at hi; omega
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact ak i hi h3 h5 h12 h13
    have hf3 : (f .GPR)[3]! = e.j := by xreg; exact a3
    have hf12 : (f .GPR)[12]! = BitVec.ofNat 64 k := by xreg; exact a12
    have hf13 : BitVec.setWidth 8 (f .GPR)[13]! = BitVec.ofNat 8 t := by xreg; exact a13
    iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨P7, P6⟩ HW
    rw [h4d, show sp - 56 - 8 + 8#64 = sp - 56 by bv_omega, show sp - 56 - 8 + 16#64 = sp - 48 by bv_omega]
    have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide), hf3]
    have g12 : (f2 .GPR)[12]! = BitVec.ofNat 64 k := by rw [hk2 12 (by decide), hf12]
    have g13 : BitVec.setWidth 8 (f2 .GPR)[13]! = BitVec.ofNat 8 t := by rw [hk2 13 (by decide), hf13]
    have gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f2 .GPR)[i]! = Gr[i]! :=
      fun i hi h3 h5 h12 h13 => by rw [hk2 i hi, hfk i hi h3 h5 h12 h13]
    clear hgpr hcfg hrip M hce hfk hf3 hf12 hf13 hk2
    subst hra1
    generalize hs1 : (Jit.jexec (Jit.emit 0 1 137 rs false (Jit.preg k) 0) e.i s).2 = s1 at *
    generalize hG2 : f2 .GPR = G2 at *
    ihave ⟨%htl, HV, KV⟩ := xgW_virt $$ HW
    unfold xjVirt
    ihave ⟨%pk, %pa, %hvi, Vv, Vpb, Ppk, Mk, Ppa, Ma, Vspb, Vspk, Vspa⟩ := HV
    have hvi' := hvi
    obtain ⟨hv1, hv2, hv3, hv4, -⟩ := hvi'
    have hdk : k < s1.pkind.length := by rw [hv3, hfc]; omega
    have hda : k < s1.parg.length := by rw [hv4, hfc]; omega
    -- mov 0x180(%rbx),%rax
    rw [ptsN_eq_bytes 8 (e.j + 384#64) pk]
    xstep Hc with Ppk (v := pk)
    all_goals try (rw [g3])
    all_goals try pside
    have a0 : (f2 .GPR)[0]! = pk := by xreg
    have a3 : (f2 .GPR)[3]! = e.j := by xreg; exact g3
    have a12 : (f2 .GPR)[12]! = BitVec.ofNat 64 k := by xreg; exact g12
    have a13 : BitVec.setWidth 8 (f2 .GPR)[13]! = BitVec.ofNat 8 t := by xreg; exact g13
    have a4 : (f2 .GPR)[4]! = sp - 56 := by xreg; rw [h42]; bv_omega
    have ak : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f2 .GPR)[i]! = Gr[i]! := by
      intro i hi h3 h5 h12 h13
      have h0 : i ≠ 0 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0), gk i hi h3 h5 h12 h13]
    clear hgpr g3 g12 g13 gk h42
    generalize hG3 : f2 .GPR = G3 at *
    -- movb $1,(%rax,%r12,1)
    ihave ⟨Pk, Mk⟩ := xg_mset8 (k := k) (by simp; omega) $$ Mk
    rw [ptsN_eq_bytes 1 (pk + BitVec.ofNat 64 k) _]
    have hadr1 : pk + BitVec.ofNat 64 k <<< 0#2 = pk + BitVec.ofNat 64 k := by simp
    iapply (wp_step_w _ (bytesOf 1 ((1#8 : BitVec 8) : BitVec (8 * 1))) ?hlen ?hS) $$ Hc Pk
    case hlen => rw [bytesOf_length, bytesOf_length]
    case hS =>
      intro μ os hcode hdat hfit huser
      x86_step (cycle_store_imm8_sx0_rex (x := 0x42#8) (b := 0x04#8) (s := 0x20#8) (i := 1#8))
      all_goals try (rw [a0, a12])
      all_goals try (rw [hadr1])
      all_goals try pside
      all_goals try (simpa using hdat.readable hfit rfl (n := 1) (off := 0) (by simp [bytesOf]))
      all_goals try (simpa using hdat.writable hfit rfl (n := 1) (off := 0) (by simp [bytesOf]))
      all_goals try (exact hdat.store (n := 1) (by simp [bytesOf]) (by decide) _)
    iintro !> Pk %f %hpost
    obtain ⟨hcfg, hrip, hgpr, -, -, -, -, -, -⟩ := hpost
    ihave Pk := ptsN_of_bytes $$ Pk
    ihave Mk := Mk $$ Pk
    have b3 : (f .GPR)[3]! = e.j := by rw [hgpr]; exact a3
    have b12 : (f .GPR)[12]! = BitVec.ofNat 64 k := by rw [hgpr]; exact a12
    have b13 : BitVec.setWidth 8 (f .GPR)[13]! = BitVec.ofNat 8 t := by rw [hgpr]; exact a13
    have b4 : (f .GPR)[4]! = sp - 56 := by rw [hgpr]; exact a4
    have bk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
      intro i hi h3 h5 h12 h13; rw [hgpr]; exact ak i hi h3 h5 h12 h13
    clear hgpr a0 a3 a12 a13 a4 ak
    generalize hG4 : f .GPR = G4 at *
    -- mov 0x188(%rbx),%rax
    rw [ptsN_eq_bytes 8 (e.j + 392#64) pa]
    xstep Hc with Ppa (v := pa)
    all_goals try (rw [b3])
    all_goals try pside
    have c0 : (f .GPR)[0]! = pa := by xreg
    have c3 : (f .GPR)[3]! = e.j := by xreg; exact b3
    have c12 : (f .GPR)[12]! = BitVec.ofNat 64 k := by xreg; exact b12
    have c13 : BitVec.setWidth 8 (f .GPR)[13]! = BitVec.ofNat 8 t := by xreg; exact b13
    have c4 : (f .GPR)[4]! = sp - 56 := by xreg; exact b4
    have ck : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
      intro i hi h3 h5 h12 h13
      have h0 : i ≠ 0 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0), bk i hi h3 h5 h12 h13]
    clear hgpr b3 b12 b13 b4 bk
    generalize hG5 : f .GPR = G5 at *
    -- movq $0,(%rax,%r12,8)
    ihave ⟨Pa, Ma⟩ := xgl_mset64 (vs := s1.parg) (k := k) hda $$ Ma
    rw [ptsN_eq_bytes 8 (pa + BitVec.ofNat 64 (8 * k)) _]
    have hadr8 : pa + BitVec.ofNat 64 k <<< 3#2 = pa + BitVec.ofNat 64 (8 * k) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]; omega
    iapply (wp_step_w _ (bytesOf 8 (BitVec.signExtend 64 (0#32))) ?hlen ?hS) $$ Hc Pa
    case hlen => rw [bytesOf_length, bytesOf_length]
    case hS =>
      intro μ os hcode hdat hfit huser
      x86_step (cycle_store_imm32_q_sx0 (x := 0x4a#8) (b := 0x04#8) (s := 0xe0#8) (i := 0#32))
      all_goals try (rw [c0, c12])
      all_goals try (rw [hadr8])
      all_goals try pside
      all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf]))
      all_goals try (simpa using hdat.writable hfit rfl (n := 8) (off := 0) (by simp [bytesOf]))
      all_goals try (exact hdat.store (n := 8) (by simp [bytesOf]) (by decide) _)
    iintro !> Pa %f %hpost
    obtain ⟨hcfg, hrip, hgpr, -, -, -, -, -, -⟩ := hpost
    ihave Pa := ptsN_of_bytes $$ Pa
    rw [show (BitVec.signExtend 64 (0#32) : BitVec 64) = 0 by decide]
    ihave Ma := Ma $$ Pa
    have d3 : (f .GPR)[3]! = e.j := by rw [hgpr]; exact c3
    have d12 : (f .GPR)[12]! = BitVec.ofNat 64 k := by rw [hgpr]; exact c12
    have d13 : BitVec.setWidth 8 (f .GPR)[13]! = BitVec.ofNat 8 t := by rw [hgpr]; exact c13
    have d4 : (f .GPR)[4]! = sp - 56 := by rw [hgpr]; exact c4
    have dk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
      intro i hi h3 h5 h12 h13; rw [hgpr]; exact ck i hi h3 h5 h12 h13
    clear hgpr c0 c3 c12 c13 c4 ck
    generalize hG6 : f .GPR = G6 at *
    -- pop %rcx; pop %rsi
    rw [ptsN_eq_bytes 8 (sp - 56) (BitVec.setWidth 64 (BitVec.ofNat 32 (Jit.pool.getD m 0))),
      ptsN_eq_bytes 8 (sp - 48) 0]
    xstep Hc with P7 (v := BitVec.setWidth 64 (BitVec.ofNat 32 (Jit.pool.getD m 0)))
    all_goals try (rw [d4])
    all_goals try mside
    xstep Hc with P6 (v := 0)
    all_goals try (rw [show G6[4]! + 8 = sp - 48 by rw [d4]; bv_omega])
    all_goals try mside
    have e3 : (f .GPR)[3]! = e.j := by xreg; exact d3
    have e12 : (f .GPR)[12]! = BitVec.ofNat 64 k := by xreg; exact d12
    have e13 : BitVec.setWidth 8 (f .GPR)[13]! = BitVec.ofNat 8 t := by xreg; exact d13
    have e4 : (f .GPR)[4]! = sp - 40 := by xreg; rw [d4]; bv_omega
    have ek : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
      intro i hi h3 h5 h12 h13
      have hx : i ≠ 1 ∧ i ≠ 4 ∧ i ≠ 6 := by simp [calleeSaved] at hi; omega
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact dk i hi h3 h5 h12 h13
    clear hgpr d3 d12 d13 d4 dk
    generalize hG7 : f .GPR = G7 at *
    -- cmp 0x17c(%rbx),%r12d; jge
    have dk32 : gpr32 f 12 = BitVec.ofNat 32 k := by
      simp only [gpr32]; rw [hG7, e12]; apply BitVec.eq_of_toNat_eq; simp <;> omega
    rw [ptsN_eq_bytes 4 (e.j + 380#64) _]
    xstep Hc with Vpb (v := BitVec.ofNat 32 s1.pb)
    all_goals try (rw [e3])
    all_goals try pside
    all_goals try xgside4
    have f3 : (f .GPR)[3]! = e.j := by rw [hgpr, e3]
    have f12 : (f .GPR)[12]! = BitVec.ofNat 64 k := by rw [hgpr, e12]
    have f13 : BitVec.setWidth 8 (f .GPR)[13]! = BitVec.ofNat 8 t := by rw [hgpr]; exact e13
    have f4 : (f .GPR)[4]! = sp - 40 := by rw [hgpr, e4]
    have fk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
      intro i hi h3 h5 h12 h13; rw [hgpr]; exact ek i hi h3 h5 h12 h13
    have hdpb := dk32
    clear hgpr e3 e12 e13 e4 ek
    generalize hG8 : f .GPR = G8 at *
    xstep Hc
    rw [hdpb] at hrip
    simp only [vsb_ge (show k < 2 ^ 31 by omega) hv1] at hrip
    have q3 : (f .GPR)[3]! = e.j := by rw [hgpr, f3]
    have q12 : (f .GPR)[12]! = BitVec.ofNat 64 k := by rw [hgpr, f12]
    have q13 : BitVec.setWidth 8 (f .GPR)[13]! = BitVec.ofNat 8 t := by rw [hgpr]; exact f13
    have q4 : (f .GPR)[4]! = sp - 40 := by rw [hgpr, f4]
    have qk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
      intro i hi h3 h5 h12 h13; rw [hgpr]; exact fk i hi h3 h5 h12 h13
    have q32 : gpr32 f 12 = BitVec.ofNat 32 k := by
      simp only [gpr32]; rw [q12]; apply BitVec.eq_of_toNat_eq; simp <;> omega
    clear hgpr f3 f12 f13 f4 fk
    generalize hG9 : f .GPR = G9 at *
    by_cases hge : s1.pb ≤ k
    · rw [if_pos hge] at hrip
      ihave Vpb := xg_cv (P := bytesQ (e.j + 380#64) (.own 1) rwPerm (bytesOf 4 (BitVec.ofNat 32 s1.pb)))
        (Q := ptsN (e.j + 380#64) (.own 1) rwPerm 4
        (BitVec.ofNat 32 (if k < s1.pb then k else s1.pb))) (by rw [if_neg (by omega), ptsN_eq_bytes]) $$ Vpb
      have r3 : (f .GPR)[3]! = e.j := by rw [hG9, q3]
      have r12 : (f .GPR)[12]! = BitVec.ofNat 64 k := by rw [hG9, q12]
      have r13 : BitVec.setWidth 8 (f .GPR)[13]! = BitVec.ofNat 8 t := by rw [hG9]; exact q13
      have r4 : (f .GPR)[4]! = sp - 40 := by rw [hG9, q4]
      have rk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
        intro i hi h3 h5 h12 h13; rw [hG9]; exact qk i hi h3 h5 h12 h13
      vsb_ss_vtail
    · rw [if_neg hge] at hrip
      xstep Hc with Vpb writes (bytesOf 4 (BitVec.ofNat 32 k))
      all_goals try (rw [q3])
      all_goals try (rw [q32])
      all_goals try pside
      all_goals try xgside4
      ihave Vpb := xg_cv (P := bytesQ (e.j + 380#64) (.own 1) rwPerm (bytesOf 4 (BitVec.ofNat 32 k)))
        (Q := ptsN (e.j + 380#64) (.own 1) rwPerm 4
        (BitVec.ofNat 32 (if k < s1.pb then k else s1.pb))) (by rw [if_pos (by omega), ptsN_eq_bytes]) $$ Vpb
      have r3 : (f .GPR)[3]! = e.j := by rw [hgpr, q3]
      have r12 : (f .GPR)[12]! = BitVec.ofNat 64 k := by rw [hgpr, q12]
      have r13 : BitVec.setWidth 8 (f .GPR)[13]! = BitVec.ofNat 8 t := by rw [hgpr]; exact q13
      have r4 : (f .GPR)[4]! = sp - 40 := by rw [hgpr, q4]
      have rk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
        intro i hi h3 h5 h12 h13; rw [hgpr]; exact qk i hi h3 h5 h12 h13
      vsb_ss_vtail

end SafeJIT.X86.Sep
