/-
`canon_nan.constprop.0` (`0x4090f0`, `src/x86_64/jit.c`): the loop appending the zero `rel32`
placeholder (`0x409152`).
-/
import SafeJITX86.Jit.XCnS2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] {os : OS}
variable {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
/-- The loop at `0x409152` from `ebp = n` on. -/
theorem xcn_loop (n : Nat) : ∀ {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr}
    {bs : List Byte}, 0 < n → n ≤ 4 → Cfg f → f .RIP = 0x409152#64 → (f .GPR)[4]! = s → Gr[3]! = j →
    Gr[5]! = BitVec.ofNat 64 n → xpK Gr f → bs.length + n < 2 ^ 29 →
    ⊢ codeAt 0x4090f0#64 xcnCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xpPost (Gr.set! 5 0#64) s (fun r => r = 0x40916e#64) f'⌝ -∗
        slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j (bs ++ List.replicate n 0#8) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  induction n with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ m ih =>
  intro Gr f pm s j bs _ hn hcfg hrip h4 hj h5 hr hl
  iintro #Hc #HR #HΦ Hs HW HB K
  iapply xcn_sz (Gr := Gr) (pm := pm) (bs := bs) hcfg hrip h4 hj hr (by omega) $$ Hc HR HΦ Hs HW HB
  iintro %f1 %⟨hc1, hr1, h41, hk1⟩ Hs HW HB
  clear hcfg hrip
  have hrip : f1 .RIP = 0x409169#64 := hr1
  have hcfg := hc1
  unfold xpK at hk1
  generalize hG : f1 .GPR = G1 at *
  have h51 : gpr32 f1 5 = BitVec.ofNat 32 (m + 1) := by
    simp only [gpr32, hG, hk1 5 (by decide), h5]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [h51] at hgpr hzf
  xstep Hc
  all_goals
    have hk4 : (f .GPR)[4]! = s := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h41]
    have hK' : xpK (Gr.set! 5 (BitVec.ofNat 64 m)) f := fun i hi => by
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        (try exact hk1 _ (by decide)) <;> (apply BitVec.eq_of_toNat_eq; simp; omega)
    rcases m with _ | m
    · iapply K $$ %f %⟨hcfg, by rw [hrip]; decide, hk4, by simpa using hK'⟩ Hs HW [HB]
      simp only [List.replicate]; iexact HB
    · have hne : (BitVec.ofNat 32 (m + 1 + 1) - 1#32 == 0) = false := by
        simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
      rw [hne, if_pos (by decide)] at hrip
      iapply (ih (Gr := Gr.set! 5 (BitVec.ofNat 64 (m + 1))) (bs := bs ++ [0#8]) (by omega) (by omega) hcfg hrip hk4
        (by simp (disch := decide) only [vector_set!_getElem!_ne, hj])
        (by simp (disch := decide) only [vector_set!_getElem!_self]) hK' (by simp; omega))
        $$ Hc HR HΦ Hs HW HB
      iintro %f' %⟨h1, h2, h3, h4'⟩ Hs HW HB
      iapply K $$ %f' %⟨h1, h2, h3, by simpa using h4'⟩ Hs HW [HB]
      rw [show bs ++ List.replicate (m + 1 + 1) 0#8 = bs ++ [0#8] ++ List.replicate (m + 1) 0#8 by
        simp [List.replicate_succ]]; iexact HB

end SafeJIT.X86.Sep
