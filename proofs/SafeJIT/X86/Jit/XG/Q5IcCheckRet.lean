import SafeJIT.X86.Jit.XG.IcCheckCode
import SafeJIT.X86.Jit.Intf.XGenOps

/-! `gen_ic_check` (`src/x86_64/jit.c`): the epilogue from `0x40e2b1` (`add $0x28,%rsp`,
`mov $3,%eax`, restore the six callee-saved registers, `ret`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The six callee-saved registers `gen_ic_check` saves (`rbx` lowest). -/
abbrev q5icFr (Gr : Vector (BitVec 64) 16) (sp : Addr) : IP := iprop(
  ptsN (sp - 48) (.own 1) rwPerm 8 Gr[3]! ∗ ptsN (sp - 40) (.own 1) rwPerm 8 Gr[5]! ∗
  ptsN (sp - 32) (.own 1) rwPerm 8 Gr[12]! ∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[13]! ∗
  ptsN (sp - 16) (.own 1) rwPerm 8 Gr[14]! ∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[15]!)

set_option maxHeartbeats 32000000 in
theorem q5ic_ret {Φ : Byte → IP} {E : CoPset} {f : Regs}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40e2b1#64) (h4 : (f .GPR)[4]! = sp - 88)
    (hsp : Gr[4]! = sp) (hpm : pm.r = true) :
    ⊢ codeAt 0x40e0a0#64 xiccCode -∗ q5icFr Gr sp -∗ bytesQ sp dq pm (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f' ∧ eaxRes 3 f'⌝ -∗ q5icFr Gr sp -∗ bytesQ sp dq pm (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc ⟨P3, P5, P12, P13, P14, P15⟩ Hr Hk
  generalize hG : f .GPR = G0 at *
  -- add $0x28,%rsp; mov $3,%eax
  xstep Hc
  xstep Hc
  have h4' : (f .GPR)[4]! = sp - 48 := by xreg; rw [h4]; bv_omega
  have h0' : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 3 := by xreg; rfl
  clear h4
  generalize hG1 : f .GPR = G1 at *
  have a1 : sp - 48 + 8 = sp - 40 := by bv_omega
  have a2 : sp - 40 + 8 = sp - 32 := by bv_omega
  have a3 : sp - 32 + 8 = sp - 24 := by bv_omega
  have a4 : sp - 24 + 8 = sp - 16 := by bv_omega
  have a5 : sp - 16 + 8 = sp - 8 := by bv_omega
  have a6 : sp - 8 + 8 = sp := by bv_omega
  have a1' : sp - 48 + 8#64 = sp - 40 := a1
  have a2' : sp - 40 + 8#64 = sp - 32 := a2
  have a3' : sp - 32 + 8#64 = sp - 24 := a3
  have a4' : sp - 24 + 8#64 = sp - 16 := a4
  have a5' : sp - 16 + 8#64 = sp - 8 := a5
  have a6' : sp - 8 + 8#64 = sp := a6
  rw [ptsN_eq_bytes 8 (sp - 48) Gr[3]!]
  xstep Hc with P3 (v := Gr[3]!)
  all_goals try (rw [h4'])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 40) Gr[5]!]
  xstep Hc with P5 (v := Gr[5]!)
  all_goals try (first | simp only [h4', a1, a1'] | (xreg; simp only [h4', a1, a1']))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 32) Gr[12]!]
  xstep Hc with P12 (v := Gr[12]!)
  all_goals try (first | simp only [h4', a1, a1', a2, a2'] | (xreg; simp only [h4', a1, a1', a2, a2']))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 24) Gr[13]!]
  xstep Hc with P13 (v := Gr[13]!)
  all_goals try (first | simp only [h4', a1, a1', a2, a2', a3, a3'] |
    (xreg; simp only [h4', a1, a1', a2, a2', a3, a3']))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 16) Gr[14]!]
  xstep Hc with P14 (v := Gr[14]!)
  all_goals try (first | simp only [h4', a1, a1', a2, a2', a3, a3', a4, a4'] |
    (xreg; simp only [h4', a1, a1', a2, a2', a3, a3', a4, a4']))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 8) Gr[15]!]
  xstep Hc with P15 (v := Gr[15]!)
  all_goals try (first | simp only [h4', a1, a1', a2, a2', a3, a3', a4, a4', a5, a5'] |
    (xreg; simp only [h4', a1, a1', a2, a2', a3, a3', a4, a4', a5, a5']))
  all_goals try mside
  have h4e : (f .GPR)[4]! = sp := by xreg; simp only [h4', a1, a1', a2, a2', a3, a3', a4, a4', a5, a5', a6, a6']
  have h0e : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 3 := by xreg; exact h0'
  have hke : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  generalize hG4 : f .GPR = G4 at *
  xstep Hc with Hr (v := ra)
  all_goals try (rw [h4e])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4e]
    · intro i hi
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), hke i hi]
  have hres : eaxRes 3 f := by
    show (f .GPR)[0]!.setWidth 32 = _
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h0e
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P12 := ptsN_of_bytes $$ P12
  ihave P13 := ptsN_of_bytes $$ P13
  ihave P14 := ptsN_of_bytes $$ P14
  ihave P15 := ptsN_of_bytes $$ P15
  iapply Hk $$ %f %⟨hret, hres⟩ [P3 P5 P12 P13 P14 P15] Hr
  isplitl [P3]; iexact P3; isplitl [P5]; iexact P5; isplitl [P12]; iexact P12
  isplitl [P13]; iexact P13; isplitl [P14]; iexact P14; iexact P15

end SafeJIT.X86.Sep
