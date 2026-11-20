/-
`gen_binop`, integer path, arithmetic ops: the dispatch from `0x40db8c` through the jump table at
`0x40dc68` to the per-case specs, and the tail; proves `xgbi_ar_spec`.
-/
import SafeJITX86.Jit.XhGenBinopIS
import SafeJITX86.Jit.XhGenBinopI1
import SafeJITX86.Jit.XhGenBinopI2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

theorem xgbi15_jt_has : ∀ n, n < 11 →
    RoHas (BitVec.ofNat 64 (0x4197a0 + 8 * n)) (qword (xgbiTgt (n + 8))) := by
  decide +kernel

theorem xgbi15_jt {pm : Perm} {op : Nat} (h1 : 8 ≤ op) (h2 : op ≤ 18) :
    rtCtx pm ⊢ bytesQ (BitVec.ofNat 64 (0x4197a0 + 8 * (op - 8))) .discard pm (qword (xgbiTgt op)) := by
  have := xgbi15_jt_has (op - 8) (by omega)
  rw [Nat.sub_add_cancel h1] at this
  exact rtCtx_ro.trans (roImg_bytes this)

theorem xgbi15_w32 (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by bv_decide

set_option maxHeartbeats 8000000 in
/-- The dispatch `0x40db8c` → `0x40dc60` → `jmp *0x4197a0(,%rbp,8)`. -/
theorem xgbi15_dsp {f : Regs} {pm : Perm} {sp j : Addr} {op : Nat}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40db8c#64)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 op) (ho1 : 8 ≤ op) (ho2 : op ≤ 18) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = xgbiTgt op ∧ (f' .GPR)[12]! = (f .GPR)[12]!⌝ -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  have hops : op = 8 ∨ op = 9 ∨ op = 10 ∨ op = 11 ∨ op = 12 ∨ op = 13 ∨ op = 14 ∨ op = 15 ∨ op = 16 ∨
    op = 17 ∨ op = 18 := by omega
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR K
  ihave %hpr := rtCtx_pm $$ HR
  ihave #Hj := xgbi15_jt (pm := pm) ho1 ho2 $$ HR
  xstep Hc
  have hx : gpr32 f 0 = BitVec.ofNat 32 op + 4294967277#32 := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [← h5]; bv_decide
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  xstep Hc
  rw [hx, if_pos (by rcases hops with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)] at hrip
  have e2 := hgpr
  have hy0 : gpr32 f 5 = BitVec.ofNat 32 op := by
    simp only [gpr32, e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5
  xstep Hc
  rw [hy0] at hgpr
  have e3 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have hz : G2[5]! = BitVec.ofNat 64 (op - 8) := by
    rw [e3]; simp (disch := decide) only [vector_set!_getElem!_self]
    rcases hops with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have had : BitVec.ofNat 64 (op - 8) <<< 3#2 + 4273760#64 = BitVec.ofNat 64 (4273760 + 8 * (op - 8)) := by
    rcases hops with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hy : gpr32 f 5 = BitVec.ofNat 32 op - 8#32 := by
    simp only [gpr32, hG2, e3]; simp (disch := decide) only [vector_set!_getElem!_self]; exact xgbi15_w32 _
  xstep Hc
  xstep Hc
  rw [hy, if_neg (by rcases hops with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)] at hrip
  xstep Hc with Hj (v := xgbiTgt op)
  all_goals try rw [hz, had]
  all_goals try (simpa using (huser 0 (by simp [qword])).canonical)
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpr (n := 8) (off := 0) (by simp [qword]))
  have hg : ∀ k, k ≠ 0 → k ≠ 5 → G2[k]! = G0[k]! := by
    intro k a b; rw [e3, e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  iapply K $$ %f %⟨⟨hcfg, by rw [hgpr, hg 4 (by decide) (by decide), h4],
    by rw [hgpr, hg 3 (by decide) (by decide), h3]⟩, hrip, by rw [hgpr, hg 12 (by decide) (by decide)]⟩

section ar
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.box_int_spec.Stmt]
variable [SafeJIT.Holds xgbi_arH_spec.Stmt] [SafeJIT.Holds xgbi_arL_spec.Stmt]

set_option maxHeartbeats 8000000 in
spec_holds xgbi_ar_spec := by
  have ho : 8 ≤ op ∧ op ≤ 18 := by
    simp [Jit.isBinop, Jit.isCompare, Sep.Op.ADD, Sep.Op.SNE, Jit.Op.LT] at hop hcmp; omega
  have hl' : s.buf.length + 1024 < 2 ^ 29 := by omega
  have hlen := xgbi15_ia_len op i s
  have hst := Jit.xgbi15_ia_st op i s
  iintro #Hc #HR #HΦ #Pnl HF Fr K
  rw [xgbi15_jar hd]
  iapply xgbi15_dsp hR hrip h5 ho.1 ho.2 $$ Hc HR
  iintro %f1 %⟨hR1, hrip1, h121⟩
  rcases (show (op = 10 ∨ op = 11 ∨ op = 12) ∨ (op = 8 ∨ op = 9 ∨ 13 ≤ op ∧ op ≤ 18) by omega) with hH | hL
  · iapply xgbi_arH_spec (i := i) hH hR1 hrip1 hal hsl hl' $$ Hc HR HΦ HF
    iintro %f2 %⟨hR2, hrip2, h122⟩ HF
    iapply xgbi15_tl (k := d - 2) (nl := i.fc.nlocals) hR2 hrip2 (by rw [h122, h121]; exact h12) (by omega)
      (by rw [hst]; omega) hal hsl hpr' (by omega) $$ Hc HR HΦ Pnl HF Fr K
  · iapply xgbi_arL_spec (i := i) hL hR1 hrip1 hal hsl hl' $$ Hc HR HΦ HF
    iintro %f2 %⟨hR2, hrip2, h122⟩ HF
    iapply xgbi15_tl (k := d - 2) (nl := i.fc.nlocals) hR2 hrip2 (by rw [h122, h121]; exact h12) (by omega)
      (by rw [hst]; omega) hal hsl hpr' (by omega) $$ Hc HR HΦ Pnl HF Fr K

end ar

end SafeJIT.X86.Sep
