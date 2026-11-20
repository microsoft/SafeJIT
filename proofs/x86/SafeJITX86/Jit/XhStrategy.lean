import SafeJITX86.Jit.Intf.XGen
import SafeJITX86.Jit.PutBase
import SafeJITX86.Sep.Lemmas

/-! `strategy.isra.0` (`0x40b9b0`, `src/x86_64/jit.c`): proof of `xh_strategy_spec`. -/
set_option linter.unusedSectionVars false
namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def xhStratCode : List Byte :=
  [0x48, 0x63, 0xd2, 0x0f, 0xb6, 0x04, 0x16, 0x48, 0x01, 0xd7, 0x85, 0xc0, 0x74, 0x72, 0x0f, 0xb6,
   0x17, 0x80, 0xfa, 0x23, 0x76, 0x1a, 0x83, 0xea, 0x27, 0x80, 0xfa, 0x02, 0x77, 0x4f, 0x83, 0xf8,
   0x08, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0xc1, 0xe0, 0x02, 0xc3, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x80, 0xfa, 0x21, 0x77, 0x33, 0x80, 0xfa, 0x1c, 0x74, 0x2e, 0x83, 0xf8, 0x01, 0x74, 0x56, 0x8d,
   0x48, 0xff, 0x31, 0xc0, 0x83, 0xf9, 0x02, 0x77, 0x4c, 0x80, 0xfa, 0x20, 0x77, 0x47, 0x48, 0xb8,
   0x00, 0x0f, 0xf8, 0xcf, 0x01, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xa3, 0xd0, 0x0f, 0x92, 0xc0, 0x0f,
   0xb6, 0xc0, 0x01, 0xc0, 0xc3, 0x0f, 0x1f, 0x00, 0x83, 0xf8, 0x04, 0x74, 0x23, 0x83, 0xf8, 0x01,
   0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xb8, 0x05, 0x00, 0x00, 0x00, 0xc3, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xb8, 0x03, 0x00, 0x00, 0x00, 0xc3]

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

theorem xh_strat_code : textCode ⊢ codeAt 0x40b9b0#64 xhStratCode := textCode_code (by decide +kernel)

def xhStratBV (c b : BitVec 8) : BitVec 32 :=
  if b = 0 then 5
  else if c = 0x27 ∨ c = 0x28 ∨ c = 0x29 then (if b = 8 then 4 else 0)
  else if c = 0x1c ∨ c = 0x22 ∨ c = 0x23 then (if b = 4 then 3 else if b = 1 then 1 else 0)
  else if b = 1 then 1
  else if (b &&& 0xfc) = 0 ∧ (c ≤ 0x20 ∧ ((0x1cff80f00#64 >>> c.toNat) &&& 1) = 1) then 2
  else 0

set_option maxRecDepth 100000 in
private theorem xhs_l1 : ∀ n < 256, (BitVec.ofNat 8 n = 0x27 ∨ BitVec.ofNat 8 n = 0x28 ∨ BitVec.ofNat 8 n = 0x29) ↔
    (n = Sep.Op.GET_ELEM ∨ n = Sep.Op.SET_ELEM ∨ n = Sep.Op.GET_LENGTH) := by decide +kernel
set_option maxRecDepth 100000 in
private theorem xhs_l2 : ∀ n < 256, (BitVec.ofNat 8 n = 0x1c ∨ BitVec.ofNat 8 n = 0x22 ∨ BitVec.ofNat 8 n = 0x23) ↔
    (n = Sep.Op.JMP_IF_FALSE ∨ n = Sep.Op.JMP_IF_TRUE ∨ n = Jit.Op.NOT) := by decide +kernel
set_option maxRecDepth 100000 in
private theorem xhs_l3 : ∀ n < 256, (BitVec.ofNat 8 n ≤ 0x20 ∧ ((0x1cff80f00#64 >>> (BitVec.ofNat 8 n).toNat) &&& 1) = 1) ↔
    Jit.doubleOk n = true := by decide +kernel

theorem xh_strategy_bv (i : Jit.JIn) (pc : Nat) :
    BitVec.ofNat 32 (Jit.strategy i pc) = xhStratBV (i.fc.code.getD pc 0) (i.fb.getD pc 0) := by
  have hop : i.fc.byte pc = (i.fc.code.getD pc 0).toNat := rfl
  unfold Jit.strategy Jit.fbAt
  rw [hop]
  dsimp only
  generalize i.fc.code.getD pc 0 = c
  generalize i.fb.getD pc 0 = b
  have hb : ∀ k : Nat, k < 256 → (b.toNat = k ↔ b = BitVec.ofNat 8 k) := by
    intro k hk; constructor
    · rintro rfl; simp
    · rintro rfl; simp; omega
  have hm : (b.toNat &&& 0xfc = 0) ↔ (b &&& 0xfc = 0) := by
    constructor <;> intro h
    · apply BitVec.eq_of_toNat_eq; simpa using h
    · have := congrArg BitVec.toNat h; simpa using this
  simp only [Jit.FB_INT, Jit.FB_BOOL, Jit.FB_ARRAY, hb 0 (by decide), hb 1 (by decide), hb 4 (by decide), hb 8 (by decide), hm]
  obtain ⟨n, hn, rfl⟩ : ∃ n, n < 256 ∧ c = BitVec.ofNat 8 n := ⟨c.toNat, c.isLt, by simp⟩
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  unfold xhStratBV
  simp only [xhs_l1 n hn, xhs_l2 n hn, xhs_l3 n hn]
  repeat' split
  all_goals first | rfl | (exfalso; simp_all)


set_option hygiene false in
macro "xhs_fix" : tactic => `(tactic| (
  try simp (disch := decide) only [gpr32, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hgpr
  try simp (disch := decide) only [gpr32, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hzf
  try simp (disch := decide) only [gpr32, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hcf))

set_option hygiene false in
macro "xhs_step" : tactic => `(tactic| first
  | split at hrip
  | ((fail_if_success first
        | guard_hyp hrip : f .RIP = 0x40b9be#64 | guard_hyp hrip : f .RIP = 0x40b9da#64
        | guard_hyp hrip : f .RIP = 0x40ba14#64 | guard_hyp hrip : f .RIP = 0x40ba26#64
        | guard_hyp hrip : f .RIP = 0x40ba35#64 | guard_hyp hrip : f .RIP = 0x40ba45#64)
     xstep Hc
     xhs_fix))

set_option hygiene false in
macro "xhs_ret" : tactic => `(tactic| (
  xstep Hc with Hra (v := ra)
  · simp (disch := decide) only [vector_set!_getElem!_ne, hsp]; exact hdat.load8 hfit
  · simp (disch := decide) only [vector_set!_getElem!_ne, hsp]
    simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hsp]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rw [hgpr]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
  iapply K $$ %f %hret [Hcd Hfb] Hra
  isplitr
  · ipureintro
    refine ⟨?_, fun k k0 k1 k2 k4 k7 => by rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]⟩
    rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [xh_strategy_bv, hb]
    try rw [hc]
    generalize i.fc.code.getD pc 0 = c at *
    unfold xhStratBV
    clear hb hx h2 hG
    bv_decide
  · isplitl [Hcd]
    · iexact Hcd
    · iexact Hfb))

set_option maxHeartbeats 8000000 in
spec_holds xh_strategy_spec := by
  replace hrip : f .RIP = 0x40b9b0#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #HR #HΦ Hcd Hfb Hra K
  ihave #Hc := (rtCtx_text.trans xh_strat_code) $$ HR
  have hx : BitVec.signExtend 64 (gpr32 f 2) = BitVec.ofNat 64 pc := by
    simp only [gpr32, hG, h2]
    rw [BitVec.signExtend_eq_setWidth_of_msb_false]
    · apply BitVec.eq_of_toNat_eq; simp; omega
    · rw [BitVec.msb_eq_decide]; simp; omega
  have hpF : pc < i.fb.length := hpf
  clear hpf
  xstep Hc
  rw [hx] at hgpr
  xstep Hc with Hfb (v := i.fb.getD pc 0)
  · exact (huser pc hpF).canonical
  · exact hdat.load1 hpF
  · exact hdat.readable hfit rfl (n := 1) (off := pc) (by omega)
  generalize hb : i.fb.getD pc 0 = b at *
  repeat' xhs_step
  rotate_left
  · xstep Hc with Hcd (v := i.fc.code.getD pc 0)
    · exact (huser pc hpc).canonical
    · exact hdat.load1 hpc
    · exact hdat.readable hfit rfl (n := 1) (off := pc) (by omega)
    generalize hc : i.fc.code.getD pc 0 = c at *
    xhs_fix
    repeat' xhs_step
    all_goals xhs_ret
  · xhs_ret

end SafeJIT.X86.Sep
