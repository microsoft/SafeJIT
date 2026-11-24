import SafeJIT.X86.Jit.XG.Materialize
import SafeJIT.X86.Jit.XG.FlushBelowL

/-! `load_stack` (`src/x86_64/jit.c`): proof of `load_stack_spec`. Below `pb` (or without the
virtual stack) a load from the frame (`0x40ea85`); else by the kind of the pending slot `k`:
`mov rd, preg(k)` (`P_REG`, `0x40eaf8`), a tail call to `load_local` (`P_LOCAL`) or to
`load_const` (`P_CONST`/`P_MEM`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `load_stack`, `0x40ea70`–`0x40eb2d`. -/
def xlsCode : List Byte :=
  [0x48, 0x83, 0xec, 0x08, 0x39, 0x97, 0x7c, 0x01, 0x00, 0x00, 0x7f, 0x09, 0x80, 0xbf, 0x79, 0x01,
   0x00, 0x00, 0x00, 0x75, 0x33, 0x48, 0x8b, 0x07, 0x41, 0x89, 0xf0, 0x31, 0xf6, 0xb9, 0x8b, 0x00,
   0x00, 0x00, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x03, 0x50, 0x14, 0xc1, 0xe2, 0x03, 0x52, 0xba,
   0x01, 0x00, 0x00, 0x00, 0x6a, 0x03, 0xe8, 0x75, 0xd8, 0xff, 0xff, 0x59, 0x5e, 0x48, 0x83, 0xc4,
   0x08, 0xc3, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x48, 0x8b, 0x87, 0x80, 0x01, 0x00, 0x00, 0x48,
   0x63, 0xca, 0x0f, 0xb6, 0x04, 0x08, 0x3c, 0x01, 0x74, 0x2e, 0x48, 0x8b, 0x97, 0x88, 0x01, 0x00,
   0x00, 0x48, 0x8b, 0x14, 0xca, 0x3c, 0x02, 0x74, 0x0f, 0x48, 0x83, 0xc4, 0x08, 0xe9, 0xee, 0xdf,
   0xff, 0xff, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x48, 0x83, 0xc4, 0x08, 0xe9, 0x3f, 0xea, 0xff,
   0xff, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0x89, 0xd1, 0x6a, 0x00, 0x45, 0x31, 0xc9, 0xc1,
   0xf9, 0x1f, 0x56, 0x31, 0xf6, 0xc1, 0xe9, 0x1e, 0x8d, 0x04, 0x0a, 0xba, 0x01, 0x00, 0x00, 0x00,
   0x83, 0xe0, 0x03, 0x29, 0xc8, 0xb9, 0x89, 0x00, 0x00, 0x00, 0x48, 0x98, 0x44, 0x8b, 0x04, 0x85,
   0xd0, 0x9d, 0x41, 0x00, 0xe8, 0xf7, 0xd7, 0xff, 0xff, 0x58, 0x5a, 0xeb, 0x80]

theorem xls_m_frm (e : XGEnv) (rd : Nat) (k : Int) (s : Jit.JS) (h : k < s.pb ∨ s.virt = false) :
    Jit.jexec (Jit.loadStack rd k) e.i s =
      Jit.jexec (Jit.emit 0 1 0x8b rd true 3 ((e.fi.fc.nlocals + k) * 8)) e.i s := by
  simp only [Jit.loadStack, Jit.stackOff, Jit.LOAD, Jit.R_SLOTS, Jit.RBX, h, if_true,
    Jit.jexec_bind, Jit.jexec_read, Jit.jexec_pure, Jit.jexec_get, e.hfc]

theorem xls_m_reg (e : XGEnv) (rd : Nat) (k : Int) (s : Jit.JS) (h : ¬(k < s.pb ∨ s.virt = false))
    (hk : s.pkind.getD k.toNat 0 = 1) :
    Jit.jexec (Jit.loadStack rd k) e.i s = Jit.jexec (Jit.emit 0 1 0x89 (Jit.preg k.toNat) false rd 0) e.i s := by
  simp only [Jit.loadStack, Jit.MOV, Jit.P_REG, h, hk, if_false, if_true,
    Jit.jexec_bind, Jit.jexec_get]

theorem xls_m_loc (e : XGEnv) (rd : Nat) (k : Int) (s : Jit.JS) (h : ¬(k < s.pb ∨ s.virt = false))
    (hk : s.pkind.getD k.toNat 0 = 2) :
    Jit.jexec (Jit.loadStack rd k) e.i s = Jit.jexec (Jit.loadLocal rd (s.parg.getD k.toNat 0).toNat) e.i s := by
  simp only [Jit.loadStack, Jit.P_REG, Jit.P_LOCAL, h, hk, if_false, if_true,
    Jit.jexec_bind, Jit.jexec_get]
  simp

theorem xls_m_cst (e : XGEnv) (rd : Nat) (k : Int) (s : Jit.JS) (h : ¬(k < s.pb ∨ s.virt = false))
    (h1 : s.pkind.getD k.toNat 0 ≠ 1) (h2 : s.pkind.getD k.toNat 0 ≠ 2) :
    Jit.jexec (Jit.loadStack rd k) e.i s = Jit.jexec (Jit.loadConst rd (s.parg.getD k.toNat 0)) e.i s := by
  simp only [Jit.loadStack, Jit.P_REG, Jit.P_LOCAL, h, h1, h2, if_false,
    Jit.jexec_bind, Jit.jexec_get]

theorem xls_jg (p : Nat) (k : Int) (hp : p < 2 ^ 31) (hk0 : -2 ^ 27 ≤ k) (hk : k < 2 ^ 27) :
    (BitVec.ofBool (BitVec.ofNat 32 p - BitVec.ofInt 32 k == 0) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 p - BitVec.ofInt 32 k).msb =
        BitVec.ofBool ((BitVec.ofNat 32 p).ssubOverflow (BitVec.ofInt 32 k))) ↔ k < p := by
  have key : ∀ x y : BitVec 32, (BitVec.ofBool (x - y == 0) = 0#1 ∧
      BitVec.ofBool (x - y).msb = BitVec.ofBool (x.ssubOverflow y)) ↔ y.slt x := by
    intro x y; bv_decide
  rw [key, BitVec.slt_iff_toInt_lt, ← BitVec.ofInt_natCast, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  have h1 : k.bmod (2 ^ 32) = k := Int.bmod_eq_of_le (by omega) (by omega)
  have h2 : (p : Int).bmod (2 ^ 32) = p := Int.bmod_eq_of_le (by omega) (by omega)
  rw [h1, h2]

variable [G : EngineGS]

theorem xlsCode_code : textCode ⊢ codeAt 0x40ea70#64 xlsCode := textCode_code (by decide +kernel)

variable [SafeJIT.Holds emit_os_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `0x40ea85`: `LOAD(j, rd, R_SLOTS, stack_off(j, k))`, then the epilogue. -/
theorem xls_frm {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n rd : Nat} {k : Int} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {sp ra : Addr} {dq : DFrac} {pm : Perm}
    (hn : 40 ≤ n) (hn8 : 8 * n ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hrd : rd < 16)
    (hk0 : -2 ^ 27 ≤ k) (hk : k < 2 ^ 27) (hl : s.buf.length + 128 < 2 ^ 29)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40ea85#64) (h4 : (f .GPR)[4]! = sp - 8) (h7 : (f .GPR)[7]! = e.j)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 rd) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 k)
    (hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true) :
    ⊢ gP e Φ -∗ xgW e n sp s -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.emit 0 1 0x8b rd true 3 ((e.fi.fc.nlocals + k) * 8)) e.i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hnl := e.hnl
  have hz : (BitVec.ofNat 32 rd).setWidth 64 = BitVec.ofNat 64 rd := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have e6 : gpr32 f 6 = BitVec.ofNat 32 rd := h6
  have e2 : gpr32 f 2 = BitVec.ofInt 32 k := h2
  generalize hG : f .GPR = G0 at *
  iintro #HP HW Hr Hk
  ihave #Hc := (gP_text.trans xlsCode_code) $$ HP
  ihave #Hnl := gP_nl $$ HP
  ihave #Hnb := (show ptsN (e.fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 e.fi.fc.nlocals) ⊢
      bytesQ (e.fp + 20#64) .discard rwPerm (bytesOf 4 (BitVec.ofNat 32 e.fi.fc.nlocals)) by
    rw [ptsN_eq_bytes]) $$ Hnl
  ihave ⟨Hf, HW⟩ := xgW_push 3 (by omega) $$ HW
  rw [show n - 3 = n - 4 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨Hfn, HWc⟩ := xgW_fn $$ HW
  rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 by rfl, show sp - 24 - 8 = sp - 32 by bv_omega,
    show sp - 24 + 8 = sp - 16 by bv_omega]
  -- mov (%rdi),%rax
  rw [ptsN_eq_bytes 8 e.j e.fp]
  xstep Hc with Hfn (v := e.fp)
  all_goals try (rw [h7])
  all_goals try pside
  have e6 : gpr32 f 6 = BitVec.ofNat 32 rd := by unfold gpr32; xreg; exact h6
  -- mov %esi,%r8d; xor %esi,%esi; mov $0x8b,%ecx; mov $1,%r9d
  xstep Hc
  rw [e6, hz] at hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  -- add 0x14(%rax),%edx
  have h0 : (f .GPR)[0]! = e.fp := by xreg
  have e2 : gpr32 f 2 = BitVec.ofInt 32 k := by unfold gpr32; xreg; exact h2
  xstep Hc with Hnb (v := BitVec.ofNat 32 e.fi.fc.nlocals)
  all_goals try (rw [h0])
  all_goals try pside
  rw [e2] at hgpr
  have e2 : gpr32 f 2 = BitVec.ofInt 32 k + BitVec.ofNat 32 e.fi.fc.nlocals := by
    unfold gpr32; xreg; simp
  -- shl $3,%edx
  xstep Hc
  rw [e2, show (3#8 &&& 31#8) = 3#8 from rfl] at hgpr
  have hvd : (BitVec.setWidth 64 ((BitVec.ofInt 32 k + BitVec.ofNat 32 e.fi.fc.nlocals) <<< 3#8)).setWidth 32 =
      BitVec.ofInt 32 ((e.fi.fc.nlocals + k) * 8) := by
    rw [show ∀ x : BitVec 32, x <<< 3#8 = x <<< 3 from fun _ => rfl, xg_stackOff_bv]; simp
  generalize hvv : BitVec.setWidth 64 ((BitVec.ofInt 32 k + BitVec.ofNat 32 e.fi.fc.nlocals) <<< 3#8) = vd at *
  have h2v : (f .GPR)[2]! = vd := by xreg
  -- push %rdx; mov $1,%edx; push $3; call emit
  rw [ptsN_eq_bytes 8 (sp - 16) w2]
  xstep Hc with P2 writes (bytesOf 8 vd)
  all_goals try (rw [h2v])
  all_goals try (rw [show G0[4]! - 8 = sp - 16 from by rw [h4]; bv_omega])
  all_goals try mside
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 24) w1]
  xstep Hc with P1 writes (bytesOf 8 (3 : BitVec 64))
  all_goals try (rw [show G0[4]! - 8 - 8 = sp - 24 from by rw [h4]; bv_omega])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40eaab#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [show G0[4]! - 8 - 8 - 8 = sp - 32 from by rw [h4]; bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 24 - 8 := by xreg; rw [h4]; bv_omega
  have hfk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    have hx : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 8 ∧ i ≠ 9 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hcs i hi
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h7⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 4) (s := s) (va := 3) (vd := vd)
    (pfx := 0) (w := 1) (opc := 0x8b) (reg := rd) (rm := 3) (mem := true) (disp := (e.fi.fc.nlocals + k) * 8) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; simp) (by xreg; rfl)
    (by decide) hvd (by decide) (by decide) (by decide) hrd (by decide) (by omega) (by omega)
    (by omega))
  ihave HM := M
  ihave HW := HWc $$ Hfn
  rw [show sp - 32 = sp - 24 - 8 by bv_omega]
  iapply (xgspecR_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW [P1 P2] P0
  · unfold emitArgs
    rw [h4d, show sp - 24 - 8 + 8#64 = sp - 24 by bv_omega, show sp - 24 - 8 + 16#64 = sp - 16 by bv_omega]
    ihave P1 := ptsN_of_bytes $$ P1
    ihave P2 := ptsN_of_bytes $$ P2
    iframe P1 P2
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨P1, P2⟩ HW
  rw [h4d, show sp - 24 - 8 + 8#64 = sp - 24 by bv_omega, show sp - 24 - 8 + 16#64 = sp - 16 by bv_omega]
  have gk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := fun i hi => by rw [hk2 i hi, hfk i hi]
  clear hgpr hcfg hrip M hce hfk hk2
  subst hra1
  generalize hs1 : (Jit.jexec (Jit.emit 0 1 0x8b rd true 3 ((e.fi.fc.nlocals + k) * 8)) e.i s).2 = s1 at *
  replace h42 : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; bv_omega
  generalize hG2 : f2 .GPR = G2 at *
  -- pop %rcx; pop %rsi; add $8,%rsp; ret
  rw [ptsN_eq_bytes 8 (sp - 24) 3, ptsN_eq_bytes 8 (sp - 16) vd]
  xstep Hc with P1 (v := 3)
  all_goals try (rw [h42])
  all_goals try mside
  have q4 : (f2 .GPR)[4]! = sp - 16 := by xreg; rw [h42]; bv_omega
  have qk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    have hx : i ≠ 1 ∧ i ≠ 4 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi
  clear hgpr
  generalize hG3 : f2 .GPR = G3 at *
  xstep Hc with P2 (v := vd)
  all_goals try (rw [q4])
  all_goals try mside
  have q4' : (f2 .GPR)[4]! = sp - 8 := by xreg; rw [q4]; bv_omega
  have qk' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    have hx : i ≠ 6 ∧ i ≠ 4 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact qk i hi
  clear hgpr
  generalize hG4 : f2 .GPR = G4 at *
  xstep Hc
  have q4'' : (f2 .GPR)[4]! = sp := by xreg; rw [q4']; bv_omega
  have qk'' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    have hx : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact qk' i hi
  clear hgpr
  generalize hG5 : f2 .GPR = G5 at *
  xstep Hc with Hr (v := ra)
  all_goals try (rw [q4''])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f2 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, q4'']
    · intro i hi
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), qk'' i hi]
  ihave P1 := ptsN_of_bytes $$ P1
  ihave P2 := ptsN_of_bytes $$ P2
  iapply Hk $$ %f2 %hret [HW Hf P1 P2] Hr
  isplitr
  · ipureintro; trivial
  iapply (xgW_pop (e := e) 3 (by omega) (by omega))
  rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 from rfl, show n - 3 = n - 4 + 1 by omega]
  iframe HW
  iapply slots_succ.2
  isplitl [P1]
  · iexists _; iexact P1
  rw [show sp - 24 + 8 = sp - 16 by bv_omega]
  iapply slots_succ.2
  isplitl [P2]
  · iexists _; iexact P2
  iexact Hf

end SafeJIT.X86.Sep
