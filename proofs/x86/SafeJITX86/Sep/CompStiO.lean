/-
`statement_inner` (`0x404080`): `for`: `end_scope` (`0x404a15`), the `break` patching loop
(`0x4049b8`) and the frees (`0x4049fb`).
-/
import SafeJITX86.Sep.CompStiI

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {e : Em} {B : List (Nat × Nat)} {L : List Lp} {ls : List Loc} {n : Nat} {tb : BitVec 8}
  {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404a59`: `end_scope`'s loop in the `for` statement: drop trailing locals deeper than the
scope. -/
theorem xfor_es_loop {nl : Nat} :
    ∀ (k : Nat) (ls : List Loc) (f : Regs), ls.length = k + 1 → Cfg f → f .RIP = 0x404a59#64 →
    XsG G0 (f .GPR) → (f .GPR)[0]! = BitVec.ofNat 64 (k + 1) → (f .GPR)[6]! = lcE s k + 16#64 →
    (f .GPR)[2]! = s →
    ⊢ □ cCtx pm fa fn -∗ lcAt s ls nl -∗
      (∀ f' ls', ⌜Cfg f' ∧ f' .RIP = 0x404165#64 ∧ XsG G0 (f' .GPR)⌝ -∗ lcAt s ls' nl -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}
  | k, ls, f, hl, hcfg, hrip, hG, h0, h6, h2 => by
    obtain ⟨ls0, l, rfl⟩ : ∃ ls0 l, ls = ls0 ++ [l] := by
      have h : ls ≠ [] := by rintro rfl; simp at hl
      exact ⟨ls.dropLast, ls.getLast h, (List.dropLast_concat_getLast h).symm⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hl
    have hl0 : ls0.length = k := by omega
    iintro #HC Hl K
    ihave #Hc := xst_c6 $$ HC
    ihave ⟨%hok, HA, HF, Hnn, Hns, Hsd, #Hnm⟩ := lcAt_eq.1 $$ Hl
    obtain ⟨hlen, hnl, hls⟩ := hok
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    ihave ⟨HA, HE⟩ := (locArr_snoc s l ls0 0).1 $$ HA
    rw [Nat.zero_add, hl0]
    unfold entAt
    ihave ⟨E0, E1, E2, E3, E4⟩ := HE
    have g0 : gpr32 f 0 - 1#32 = BitVec.ofNat 32 k := by
      simp only [gpr32, h0]; apply BitVec.eq_of_toNat_eq; simp; omega
    have h4 := hG.1
    have h13 := hG.2
    generalize hG' : f .GPR = Gr at *
    xstep Hc
    rw [g0] at hgpr
    have s1 := hgpr
    simp only [ptsN_eq_bytes]
    xstep Hc with E3 (v := l.dep)
    all_goals try (rw [h6]; pside)
    xstep Hc
    split at hrip
    · have q0 : gpr32 f 0 = BitVec.ofNat 32 k := by
        simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp
      xstep Hc with Hnn writes (bytesOf 4 (BitVec.ofNat 32 k))
      all_goals try (rw [q0])
      all_goals try (rw [h2]; pside)
      have s2 := hgpr
      xstep Hc
      have s3 := hgpr
      have q1 : gpr32 f 0 = BitVec.ofNat 32 k := by
        simp only [gpr32, hgpr]
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp
      xstep Hc
      have s4 := hgpr
      have hz0 := hzf
      xstep Hc
      ihave Hnn := ptsN_of_bytes $$ Hnn
      ihave E0 := ptsN_of_bytes $$ E0
      ihave E1 := ptsN_of_bytes $$ E1
      ihave E2 := ptsN_of_bytes $$ E2
      ihave E3 := ptsN_of_bytes $$ E3
      ihave Hns := ptsN_of_bytes $$ Hns
      have hLo : LocOk ls0 nl := ⟨by omega, hnl, fun l' hl' => hls l' (by simp [hl'])⟩
      icases E4 with ⟨%w4, E4⟩
      ihave E4 := ptsN_of_bytes $$ E4
      ihave HS := entAt_slots _ l $$ [E0 E1 E2 E3 E4]
      · unfold entAt; iframe
      ihave HF := (slots_split (a := lcE s k) (b := lcE s (k + 1)) 3 (3 * (1024 - (k + 1)))
        (lcE_succ s _ (by omega))).2 $$ [HS HF]
      · iframe HS
        rw [List.length_append, List.length_singleton, hl0]; iexact HF
      ihave #Hnm' : [∗list] l' ∈ ls0, cstrQ l'.p .discard rwPerm l'.name $$ [Hnm]
      · ihave ⟨H, -⟩ := BigSepL.bigSepL_snoc.1 $$ Hnm; iexact H
      ihave Hsd : ∃ sd : BitVec 32, ptsN (s + 24664#64) (.own 1) rwPerm 4 sd $$ [Hsd]
      · icases Hsd with ⟨%sd, Hsd⟩; iexists sd; rw [ptsN_eq_bytes]; iexact Hsd
      ihave Hl : lcAt s ls0 nl $$ [HA HF Hnn Hns Hsd]
      · iapply lcAt_eq.2
        isplitr; · ipureintro; exact hLo
        iframe HA
        rw [hl0]
        isplitl [HF]
        · iapply slots_mvk rfl (by omega) $$ HF
        iframe
        imodintro; iexact Hnm'
      have hG2 : XsG G0 (f .GPR) := by xsg
      split at hrip <;> rename_i hz
      · iapply K $$ %f %ls0 %⟨hcfg, hrip, hG2⟩ Hl
      · rcases k with _ | k
        · simp [q1] at hz
        iapply xfor_es_loop k ls0 f hl0 hcfg hrip hG2 ?_ ?_ ?_ $$ HC Hl K
        · xsreg; apply BitVec.eq_of_toNat_eq; simp; omega
        · xsreg; rw [h6, lcE_succ s _ (by omega)]; bv_omega
        · xsreg; exact h2
    · xstep Hc
      have hG2 : XsG G0 (f .GPR) := by xsg
      iapply K $$ %f %(ls0 ++ [l]) %⟨hcfg, hrip, hG2⟩
      iapply lcAt_eq.2
      isplitr; · ipureintro; exact ⟨by simp; omega, hnl, hls⟩
      ihave Hnn := ptsN_of_bytes $$ Hnn
      ihave E0 := ptsN_of_bytes $$ E0
      ihave E1 := ptsN_of_bytes $$ E1
      ihave E2 := ptsN_of_bytes $$ E2
      ihave E3 := ptsN_of_bytes $$ E3
      ihave Hns := ptsN_of_bytes $$ Hns
      icases E4 with ⟨%w4, E4⟩
      ihave E4 := ptsN_of_bytes $$ E4
      isplitl [HA E0 E1 E2 E3 E4]
      · iapply (locArr_snoc s l ls0 0).2; iframe HA; rw [Nat.zero_add, hl0]; unfold entAt; iframe
      simp only [List.length_append, List.length_cons, List.length_nil]
      iframe
      isplitl [Hsd]
      · icases Hsd with ⟨%sd, Hsd⟩; iexists sd; rw [ptsN_eq_bytes]; iexact Hsd
      imodintro; iexact Hnm

end

end SafeJIT.X86.Sep
