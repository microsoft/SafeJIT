/-
`gen_binop`, integer path, DIV: the two inlined `put8`s (`0x48` at `0x40ab19`, `0x99` at `0x40ab53`)
with their grow paths.
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopIDivP

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

/-- The grown capacity. -/
def xgbi10Nc (n : Nat) : Nat := if n = 0 then 4096 else 2 * n

set_option maxHeartbeats 8000000 in
/-- The grow path of the first `put8` (`0x40ab26` → `0x40ab49`). -/
theorem xgbi10_Dg {f : Regs} {pm : Perm} {sp j b : Addr} {os : OS} {bs : List Byte} {wc : BitVec 32}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40ab26#64)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 bs.length) (h7 : (f .GPR)[7]! = b) (hl : bs.length < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboPool sp [] -∗ xjOs os -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b bs.length bs -∗
      (∀ f' (b' : Addr), ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40ab49#64 ∧ (f' .GPR)[0]! = BitVec.ofNat 64 bs.length ∧
          (f' .GPR)[7]! = b' ∧ ∀ k ∈ calleeSaved, (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        xgboPool sp [] -∗ xjOs os -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
        ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (xgbi10Nc bs.length)) -∗
        gbuf b' (xgbi10Nc bs.length) bs -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hp Hos Hpb Hlen Hcap Bc K
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  xstep Hc
  have hx : gpr32 f 0 = BitVec.ofNat 32 (xgbi10Nc bs.length) := by
    simp (disch := decide) only [gpr32, hgpr, e3, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self, h0]
    unfold xgbi10Nc
    by_cases hz : bs.length = 0
    · simp [hz]
    · rw [if_neg hz, if_pos]
      · apply BitVec.eq_of_toNat_eq; simp; omega
      · have : (BitVec.setWidth 32 (BitVec.ofNat 64 bs.length) == 0) = false := by
          simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
        rw [this]; rfl
  have hn1 : bs.length < xgbi10Nc bs.length := by unfold xgbi10Nc; split <;> omega
  have hn2 : xgbi10Nc bs.length < 2 ^ 31 := by unfold xgbi10Nc; split <;> omega
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]
  have hf4 : (f .GPR)[4]! = G0[4]! := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]
  have hf3 : (f .GPR)[3]! = j := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3]
  have hf7 : (f .GPR)[7]! = b := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h7]
  have hx0 : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (xgbi10Nc bs.length) := hx
  clear e1 e2 e3
  generalize hG1 : f .GPR = G1 at *
  rw [ptsN_eq_bytes 4 (j + 20#64) wc]
  xstep Hc with Hcap writes (bytesOf 4 (BitVec.ofNat 32 (xgbi10Nc bs.length)))
  all_goals try (rw [hf3])
  all_goals try (rw [hx])
  all_goals try pside
  ihave Hcap := ptsN_of_bytes $$ Hcap
  have eS := hgpr
  xstep Hc
  have hkc : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by
    have : i ≠ 6 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hk1 i hi
  iapply xgbi10_xr (j := j) (sp := sp) (a := 0x40ab39#64) (Or.inl rfl)
    ⟨hcfg, by simp (disch := decide) only [hgpr, eS, vector_set!_getElem!_ne, hf4, h4],
      by simp (disch := decide) only [hgpr, eS, vector_set!_getElem!_ne, hf3]⟩ hrip
    (by simp (disch := decide) only [hgpr, eS, vector_set!_getElem!_ne, hf7])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_self, gpr32, eS]; rw [hx0]; exact cs_sext_ofNat hn2)
    (by omega) (by unfold xgbi10Nc; split <;> omega) hn2 $$ Hc HR HΦ Hp Hos Bc
  iintro %f2 %⟨⟨hcfg2, h42, h32⟩, hrip2, hk2⟩ Hp Hos Bc
  simp only [BitVec.reduceAdd] at hrip2
  generalize hG2 : f2 .GPR = G2 at *
  obtain ⟨b2, hb2⟩ : ∃ v : BitVec 64, v = G2[0]! := ⟨_, rfl⟩
  rw [ptsN_eq_bytes 8 (j + 8#64) b]
  xstep Hc with Hpb writes (bytesOf 8 b2)
  all_goals try (rw [h32])
  all_goals try (subst hb2; mside)
  xstep Hc
  have e1 := hgpr
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne, h32])
  all_goals try pside
  ihave Hpb := ptsN_of_bytes $$ Hpb
  subst hb2
  iapply K $$ %f %(G2[0]!) %⟨⟨hcfg, by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e1, h42],
      by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e1, h32]⟩, hrip,
    by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact cs_sext_ofNat (by omega),
    by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e1, vector_set!_getElem!_self],
    fun k hk => by
      have : k ≠ 0 ∧ k ≠ 7 := by simp [calleeSaved] at hk; omega
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne, e1]
      rw [hk2 k hk, hkc k hk]⟩
    Hp Hos Hpb Hlen Hcap Bc


set_option maxHeartbeats 8000000 in
/-- The grow path of the second `put8` (`0x40b1e5` → `0x40ab64`). -/
theorem xgbi10_Eg {f : Regs} {pm : Perm} {sp j b : Addr} {os : OS} {bs : List Byte} {wc : BitVec 32}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40b1e5#64)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 bs.length) (hl : bs.length < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboPool sp [] -∗ xjOs os -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b bs.length bs -∗
      (∀ f' (b' : Addr), ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40ab64#64 ∧ (f' .GPR)[0]! = BitVec.ofNat 64 bs.length ∧
          (f' .GPR)[2]! = b' ∧ ∀ k ∈ calleeSaved, (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        xgboPool sp [] -∗ xjOs os -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
        ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (xgbi10Nc bs.length)) -∗
        gbuf b' (xgbi10Nc bs.length) bs -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hp Hos Hpb Hlen Hcap Bc K
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  rw [ptsN_eq_bytes 8 (j + 8#64) b]
  xstep Hc with Hpb (v := b)
  all_goals try (simp (disch := decide) only [hgpr, e3, e2, e1, vector_set!_getElem!_ne, h3])
  all_goals try mside
  have e4 := hgpr
  xstep Hc
  have hx : gpr32 f 0 = BitVec.ofNat 32 (xgbi10Nc bs.length) := by
    simp (disch := decide) only [gpr32, hgpr, e4, e3, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self, h0]
    unfold xgbi10Nc
    by_cases hz : bs.length = 0
    · simp [hz]
    · rw [if_neg hz, if_pos]
      · apply BitVec.eq_of_toNat_eq; simp; omega
      · have : (BitVec.setWidth 32 (BitVec.ofNat 64 bs.length) == 0) = false := by
          simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
        rw [this]; rfl
  have hn1 : bs.length < xgbi10Nc bs.length := by unfold xgbi10Nc; split <;> omega
  have hn2 : xgbi10Nc bs.length < 2 ^ 31 := by unfold xgbi10Nc; split <;> omega
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]
  have hf4 : (f .GPR)[4]! = G0[4]! := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]
  have hf3 : (f .GPR)[3]! = j := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3]
  have hf7 : (f .GPR)[7]! = b := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hx0 : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (xgbi10Nc bs.length) := hx
  clear e1 e2 e3 e4
  generalize hG1 : f .GPR = G1 at *
  rw [ptsN_eq_bytes 4 (j + 20#64) wc]
  xstep Hc with Hcap writes (bytesOf 4 (BitVec.ofNat 32 (xgbi10Nc bs.length)))
  all_goals try (rw [hf3])
  all_goals try (rw [hx])
  all_goals try pside
  ihave Hcap := ptsN_of_bytes $$ Hcap
  have eS := hgpr
  xstep Hc
  have hkc : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by
    have : i ≠ 6 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hk1 i hi
  iapply xgbi10_xr (j := j) (sp := sp) (a := 0x40b1fc#64) (Or.inr rfl)
    ⟨hcfg, by simp (disch := decide) only [hgpr, eS, vector_set!_getElem!_ne, hf4, h4],
      by simp (disch := decide) only [hgpr, eS, vector_set!_getElem!_ne, hf3]⟩ hrip
    (by simp (disch := decide) only [hgpr, eS, vector_set!_getElem!_ne, hf7])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_self, gpr32, eS]; rw [hx0]; exact cs_sext_ofNat hn2)
    (by omega) (by unfold xgbi10Nc; split <;> omega) hn2 $$ Hc HR HΦ Hp Hos Bc
  iintro %f2 %⟨⟨hcfg2, h42, h32⟩, hrip2, hk2⟩ Hp Hos Bc
  simp only [BitVec.reduceAdd] at hrip2
  generalize hG2 : f2 .GPR = G2 at *
  obtain ⟨b2, hb2⟩ : ∃ v : BitVec 64, v = G2[0]! := ⟨_, rfl⟩
  xstep Hc with Hpb writes (bytesOf 8 b2)
  all_goals try (rw [h32])
  all_goals try (subst hb2; mside)
  xstep Hc
  have e1 := hgpr
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne, h32])
  all_goals try pside
  xstep Hc
  have e2 := hgpr
  ihave Hpb := ptsN_of_bytes $$ Hpb
  subst hb2
  iapply K $$ %f %(G2[0]!) %⟨⟨hcfg, by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e2, e1, h42],
      by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e2, e1, h32]⟩, hrip,
    by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact cs_sext_ofNat (by omega),
    by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e2, e1, vector_set!_getElem!_self],
    fun k hk => by
      have : k ≠ 0 ∧ k ≠ 2 := by simp [calleeSaved] at hk; omega
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne, e2, e1]
      rw [hk2 k hk, hkc k hk]⟩
    Hp Hos Hpb Hlen Hcap Bc
