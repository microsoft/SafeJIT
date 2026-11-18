/-
`gen_binop`: the generic path's unfused result store (`0x40a4ad` to the epilogue at `0x40a50f`).
-/
import SafeJITX86.Jit.XhGenBinopG
import SafeJITX86.Jit.XhGenBinopK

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
/-- `pop rcx; pop rsi` after the store's `call emit` (`0x40a50d` to `0x40a50f`). -/
theorem xgbo_hcc {f : Regs} {sp j : Addr} {va vd : BitVec 64}
    (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40a50d#64) (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ xgboPool sp [va, vd] -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40a50f#64⌝ -∗ xgboPool sp [] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  replace h4 : (f .GPR)[4]! = sp - 72 := by rw [h4]; simp; bv_omega
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hp K
  ihave ⟨Hw, Kp⟩ := xgbo_pop (sp := sp) (l := [vd]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ([vd].length + 1)) = sp - 72 by simp; bv_omega]
  xstep Hc with Hw (v := va)
  all_goals try (rw [h4])
  all_goals try mside
  ihave Hp := Kp $$ %va Hw
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have g4 : G1[4]! = sp - 64 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega
  ihave ⟨Hw, Kp⟩ := xgbo_pop (sp := sp) (l := []) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([] : List (BitVec 64)).length + 1)) = sp - 64 by simp; bv_omega]
  xstep Hc with Hw (v := vd)
  all_goals try (rw [g4])
  all_goals try mside
  ihave Hp := Kp $$ %vd Hw
  have r4 : (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * 0) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]; bv_omega
  have r3 : (f .GPR)[3]! = j := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h3
  iapply K $$ %f %⟨⟨hcfg, r4, r3⟩, hrip⟩
  iexact Hp

/-- The store's emitted bytes `STORE [rbx + (nl + k) * 8], rax`. -/
abbrev xgboStB (nl k : Nat) : List Byte := Jit.emitB 0 1 0x89 0 true 3 (((nl + k) * 8 : Nat) : Int)

set_option maxHeartbeats 8000000 in
/-- The unfused result store `storeStack RAX k T` and the epilogue (`0x40a4ad` onwards). -/
theorem xgbo_gu [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] {Gr : Vector (BitVec 64) 16}
    {f : Regs} {pm : Perm} {sp ra j p pmp : Addr} {dq dq' : DFrac} {pm' : Perm}
    {os : OS} {s : Jit.JS} {op nl k : Nat}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40a4ad#64) (h13 : (f .GPR)[13]!.setWidth 32 = 0xffffffff#32)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 op) (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 k)
    (hnl : nl + k < 2 ^ 20) (hop : op < 2 ^ 31) (hk : k < s.stype.length)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hpr' : pm'.r = true) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗
      □ ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 nl) -∗ xgboF sp j p pmp dq os [] s -∗
      xgboFr sp Gr ra dq' pm' -∗
      xgboK E Φ sp ra dq' pm' Gr j p dq os pmp
        { s with buf := s.buf ++ xgboStB nl k,
                 stype := s.stype.set k (if Jit.isCompare op then 3 else 0), ssrc := s.ssrc.set k (-1) } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ #Pnl HF Fr K
  iapply xgbo_una hR hrip h13 h5 h12 hnl hop hal hsl $$ Hc Pnl HF
  iintro %f1 %w %⟨hR1, hrip1, hc1, r7, r6, r2, r1, r8, r9, hw, r12, r5⟩ HF
  iapply xgbo_ec (l := []) (pfx := 0) (w := 1) (opc := 0x89) (reg := 0) (mem := true) (rm := 3)
    (disp := (((nl + k) * 8 : Nat) : Int)) (by simp [xgboES]) hR1 hrip1 (Or.inl rfl) hal hsl r7 r6 r2 r1 r8 r9
    rfl (by rw [BitVec.ofInt_natCast]; exact hw) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) hl $$ Hc HR HΦ HF
  iintro %f2 %⟨hR2, hrip2, hc2⟩ HF
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  obtain ⟨hcfg2, h42, h32⟩ := hR2
  have hT : (if Jit.isCompare op then 3 else 0) < 256 := by split <;> omega
  iapply xgbo_ty (a := 0x40a4f3#64) (T := if Jit.isCompare op then 3 else 0) (dl := 0) (k := k)
    hcfg2 (by rw [hrip2]; rfl)
    (Or.inl ⟨rfl, rfl, rfl, by rw [hc2 5 (by decide)]; exact r5⟩) h32
    (by rw [hc2 12 (by decide)]; exact r12) (by simpa using hk) hT $$ Hc HS
  iintro %f3 %⟨hcfg3, hrip3, h43, hc3⟩ HS
  iapply xgbo_hcc (j := j) ⟨hcfg3, by rw [h43, h42]; simp, by rw [hc3 3 (by decide) (by decide), h32]⟩
    hrip3 hal hsl $$ Hc Hp
  iintro %f4 %⟨hR4, hrip4⟩ Hp
  iapply xgbo_end hR4 (Or.inl hrip4) hpr' $$ Hc [Hp Pj Hos HS] Fr K
  unfold xgboF
  iframe

end SafeJIT.X86.Sep
