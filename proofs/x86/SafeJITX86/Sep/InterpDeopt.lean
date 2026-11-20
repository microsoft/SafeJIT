/-
`handle_deopt(f)` (`0x405170`): count a deoptimization of `f->fn`, drop its JIT code and reset
its tiering counters, or disable the JIT for it once `opt.max_deopts` is reached.
-/
import SafeJITX86.Sep.InterpTrace
import SafeJIT.Sep.Model.Strtol

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]

set_option maxRecDepth 100000

/-- A byte of `opt`. -/
theorem vb_ro_b {E : Addr} {ob : List Byte} (k : Nat) (hk : k < 16) :
    vmRo E ob ⊢ (&opt#64 + BitVec.ofNat 64 k) ↦ₘ{.discard} ⟨rwPerm, ob.getD k 0⟩ := by
  unfold vmRo; iintro ⟨%h, -, Hb, -⟩
  ihave ⟨Hb, -⟩ := bytesQ_read _ k _ (by omega) $$ Hb
  iexact Hb

/-- `opt.trace_jit` (`opt + 12`) is off. -/
theorem vb_ro_tj {E : Addr} {ob : List Byte} :
    vmRo E ob ⊢ ptsN (&opt#64 + 12#64) .discard rwPerm 1 0#8 := by
  iintro #H
  ihave %h := (show vmRo E ob ⊢ ⌜ob.getD 12 0 = 0⌝ by
    unfold vmRo; iintro ⟨%h, -⟩; ipureintro; exact h.2.1) $$ H
  ihave Hb := vb_ro_b 12 (by decide) $$ H
  rw [h]; iapply cell_ptsN1 $$ Hb

/-- A 4-byte field of `opt`. -/
theorem vb_ro_w4 {E : Addr} {ob : List Byte} (k : Nat) (hk : k + 4 ≤ 16) :
    vmRo E ob ⊢ ∃ w, ptsN (&opt#64 + BitVec.ofNat 64 k) .discard rwPerm 4 w := by
  unfold vmRo; iintro ⟨%h, -, Hb, -⟩
  ihave ⟨Hb, -⟩ := bytesQ_mid _ k 4 _ (by omega) $$ Hb
  obtain ⟨w, hw⟩ := bytesOf_surj (n := 4) (bs := (ob.drop k).take 4) (by simp; omega)
  iexists w; rw [ptsN_eq_bytes, hw]; iexact Hb

section
variable [HG : HeapGS]

set_option maxHeartbeats 8000000 in
/-- **`handle_deopt(fr)`** (`0x405170`), called with the `struct Frame` `fr` of `p`. -/
theorem vb_hdeopt {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {Ee : Addr} {ob : List Byte} {p : Addr} {fi : FnInfo} {fr : Addr}
    (hcfg : Cfg f) (hrip : f .RIP = 0x405170#64) (hpr' : pm'.r = true) (h7 : (f .GPR)[7]! = fr) :
    ⊢ codeAt 0x405170#64 vbHdCode -∗ □ vmRo Ee ob -∗ □ objAt p (.fn fi) -∗
      ptsN fr (.own 1) rwPerm 8 p -∗ slots ((f .GPR)[4]! - 8) 1 -∗ rtWorld -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(ptsN fr (.own 1) rwPerm 8 p ∗
        slots ((f .GPR)[4]! - 8) 1 ∗ rtWorld)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #Hc #HRo #Ho Hf Hs HW Hra K
  ihave #O12 := vb_ro_tj $$ HRo
  ihave ⟨%o8, #O8⟩ := vb_ro_w4 8 (by decide) $$ HRo
  ihave ⟨Hb, Hcl⟩ := vb_rtWorld_fn $$ Ho HW
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j, %nj, %hfb, Hfb, Hca, Hlo, Hde, Hj, -, Hn, #Hcs⟩
  ihave ⟨⟨%s0, S0⟩, -⟩ := slots_succ.1 $$ Hs
  ihave H88 := (word8_split (p + 88#64)).2 $$ [Hca Hlo]
  · isplitl [Hca]; · iexists calls; iexact Hca
    iexists loops; iapply ptsN_mv (by bv_omega) $$ Hlo
  icases H88 with ⟨%cl, H88⟩
  rw [ptsN_eq_bytes 8 (sp - 8) s0, ptsN_eq_bytes 8 fr p, ptsN_eq_bytes 1 (&opt#64 + 12#64),
    ptsN_eq_bytes 4 (&opt#64 + BitVec.ofNat 64 8), ptsN_eq_bytes 4 (p + 96#64),
    ptsN_eq_bytes 8 (p + 104#64), ptsN_eq_bytes 8 (p + 88#64), ptsN_eq_bytes 1 (p + 112#64)]
  xstep Hc with S0 writes (bytesOf 8 Gr[3]!)
  all_goals vc_side (try rw [hsp])
  all_goals vc_side (try pside)
  have r7 : (f .GPR)[7]! = fr := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  xstep Hc with Hf (v := p)
  all_goals vc_side (try rw [h7])
  all_goals vc_side (try pside)
  have r3 : (f .GPR)[3]! = p := by rw [hgpr]; exact vector_set!_getElem!_self _ _ _ (by decide)
  have r4 : (f .GPR)[4]! = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]
  have rk : ∀ i, i ≠ 3 → i ≠ 4 → (f .GPR)[i]! = Gr[i]! := by
    intro i h3 h4; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hF : f .GPR = F at *
  xstep Hc with O12 (v := 0#8)
  all_goals vc_side (try pside)
  xstep Hc with Hde (v := deopts)
  all_goals vc_side (try rw [r3])
  all_goals vc_side (try pside)
  xstep Hc
  have e2 : gpr32 f 2 = deopts + 1 := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_self]; bv_decide
  xstep Hc with Hde writes (bytesOf 4 (deopts + 1))
  all_goals vc_side (try rw [r3])
  all_goals vc_side (try rw [e2])
  all_goals vc_side (try pside)
  have q3 : (f .GPR)[3]! = p := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, r3]
  have q4 : (f .GPR)[4]! = sp - 8 := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, r4]
  have qk : ∀ i, i ≠ 0 → i ≠ 2 → (f .GPR)[i]! = F[i]! := by
    intro i h0 h2; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hF2 : f .GPR = F2 at *
  xstep Hc
  simp (config := {decide := true}) only [↓reduceIte] at hrip
  xstep Hc with O8 (v := o8)
  all_goals vc_side (try pside)
  xstep Hc with Hj writes (bytesOf 8 0#64)
  all_goals vc_side (try rw [q3])
  all_goals vc_side (try pside)
  xstep Hc with H88 writes (bytesOf 8 0#64)
  all_goals vc_side (try rw [q3])
  all_goals vc_side (try pside)
  xstep Hc
  split at hrip
  rotate_left
  focus
    xstep Hc with O12 (v := 0#8)
    all_goals vc_side (try pside)
    xstep Hc with Hn writes (bytesOf 1 1#8)
    all_goals vc_side (try rw [q3])
    all_goals vc_side (try pside)
    xstep Hc
    simp (config := {decide := true}) only [↓reduceIte] at hrip
  all_goals
    xstep Hc with S0 (v := Gr[3]!)
    all_goals vc_side (try rw [q4])
    all_goals vc_side (try pside)
    have q48 : F2[4]! + 8 = sp := by rw [q4]; bv_omega
    xstep Hc with Hra (v := ra)
    all_goals try rw [q48]
    all_goals try (exact hdat.load8 hfit)
    all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
    have hret : XRet Gr sp ra f := by
      refine ⟨hcfg, hrip, ?_, fun i hi => ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, q48]
      · rw [hgpr]
        simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
          rw [qk _ (by decide) (by decide), rk _ (by decide) (by decide)]
    try simp only [← ptsN_eq_bytes]
    ihave S0 := slots_of_ptsN $$ S0
    ihave H88 := (word8_split (p + 88#64)).1 $$ [H88]
    · iexists _; iexact H88
    icases H88 with ⟨⟨%ca, Hca⟩, ⟨%lo, Hlo⟩⟩
    iapply K $$ %f %hret [Hf S0 Hcl Hfb Hca Hlo Hde Hj Hn] Hra
    simp only []
    iframe Hf S0
    iapply Hcl
    iexists fb, ca, lo, _, 0, _
    iframe Hfb Hca Hde Hj Hn
    isplitr; · ipureintro; exact hfb
    isplitl [Hlo]; · iapply ptsN_mv (by bv_omega) $$ Hlo
    isplitr; · unfold jitOk; ileft; ipureintro; rfl
    iexact Hcs

end

end SafeJIT.X86.Sep
