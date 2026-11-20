/-
`guard_array`: the `stype[k] == AT_ARRAY` test after the shift block (`0x40d1fc`).
-/
import SafeJITX86.Jit.XhGuardArrayS2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
theorem xga_ck {G0 : Vector (BitVec 64) 16} {f : Regs} {sp j pmp : Addr} {k : Nat} {s : Jit.JS}
    (hf : xgaJ2 sp j G0 f) (h12 : G0[12]! = BitVec.ofNat 64 k) (hk : k < s.stype.length) :
    ⊢ codeAt 0x40d160#64 xgaCode -∗ xjSt j pmp s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = (if s.stype.getD k 0 = 4 then 0x40d20e#64 else 0x40d2e0#64) ∧
          (f' .GPR)[4]! = sp - 40 ∧ (f' .GPR)[3]! = j ∧ ∀ i ∈ calleeSaved, (f' .GPR)[i]! = G0[i]!⌝ -∗
        xjSt j pmp s -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h4, h3, hkk⟩ := hf
  have hr12 := hkk 12 (by decide)
  rw [h12] at hr12
  generalize hG : f .GPR = G1 at *
  iintro #Hc HS K
  ihave ⟨HT, Hback⟩ := xga_xjT $$ HS
  unfold xjTypes
  icases HT with ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩
  unfold mblock
  icases Ms with ⟨%hms, Ms1, Ms2, Ms⟩
  obtain ⟨hTsl, hTst, hTl1, hTlt, hT1, hT2, hT3⟩ := hinv
  rw [ptsN_eq_bytes 8 (j + 320#64) ps]
  xstep Hc with Pps (v := ps)
  all_goals try (rw [h3])
  all_goals try mside
  ihave ⟨Bk, Kb⟩ := xga_byte_at _ k ps (by simp; omega) $$ Ms
  xstep Hc with Bk (v := ((s.stype.map (BitVec.ofNat 8))[k]! : BitVec (8 * 1)))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, hr12])
  all_goals try mside
  all_goals try pside
  have hb : (s.stype.map (BitVec.ofNat 8))[k]! = BitVec.ofNat 8 (s.stype.getD k 0) := by
    simp [List.getD_eq_getElem?_getD, hk]
  have hT : s.stype.getD k 0 < 256 := by
    apply hT1; simp [List.getD_eq_getElem?_getD, hk]
  have hq : (BitVec.ofNat 8 (s.stype.getD k 0) - 4#8 == 0) = decide (s.stype.getD k 0 = 4) := by
    by_cases h : s.stype.getD k 0 = 4
    · rw [h]; decide
    · rw [decide_eq_false h, beq_eq_false_iff_ne]; intro he
      have h2 : BitVec.ofNat 8 (s.stype.getD k 0) = 4#8 := by bv_omega
      have := congrArg BitVec.toNat h2; simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt hT] at this; exact h this
  rw [hb, hq] at hzf
  xstep Hc
  have r3 : (f .GPR)[3]! = j := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3]
  have r4 : (f .GPR)[4]! = sp - 40 := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]
  have rk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by
    rw [← hkk i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]
  have hr : f .RIP = (if s.stype.getD k 0 = 4 then 0x40d20e#64 else 0x40d2e0#64) := by
    rw [hrip]; by_cases h : s.stype.getD k 0 = 4 <;> simp only [h, decide_true, decide_false, ↓reduceIte] <;> decide
  ihave Ms := Kb $$ %((s.stype.map (BitVec.ofNat 8))[k]! : BitVec (8 * 1)) Bk
  ihave Pps := ptsN_of_bytes $$ Pps
  have hqs : (s.stype.map (BitVec.ofNat 8)).set k (s.stype.map (BitVec.ofNat 8))[k]! = s.stype.map (BitVec.ofNat 8) := by
    rw [getElem!_pos _ k (by simp; omega)]; exact List.set_getElem_self _
  rw [hqs]
  iapply K $$ %f %⟨hcfg, hr, r4, r3, rk⟩
  iapply Hback
  iexists ps, pq, pl
  isplitr
  · ipureintro; exact ⟨hTsl, hTst, hTl1, hTlt, hT1, hT2, hT3⟩
  iframe Pps; iframe Ppq; iframe Ppl; iframe Mq; iframe Ml
  iframe
  ipureintro; exact hms

end SafeJIT.X86.Sep
