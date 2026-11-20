/-
`LI` (`0x40c2d0`, `src/x86_64/jit.c`): the `mov r32, imm32` path from `0x40c2f8` to the epilogue.
-/
import SafeJITX86.Jit.XLiLoopA
import SafeJITX86.Jit.XLiS1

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

theorem xli_or8 (y : BitVec 64) (z : BitVec 8) : (y &&& ~~~255#64 ||| z.setWidth 64).setWidth 8 = z := by
  bv_decide

theorem xli_b8 (d : Nat) (hd : d < 16) :
    BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 d &&& 7#32)) ||| 184#8 = BitVec.ofNat 8 (0xb8 ||| d % 8) := by
  have : ∀ d : Fin 16, BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 d.val &&& 7#32)) ||| 184#8 =
      BitVec.ofNat 8 (0xb8 ||| d.val % 8) := by decide
  exact this ⟨d, hd⟩

set_option maxHeartbeats 8000000 in
theorem xli_pA {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte} {d : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c2f8#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h5 : Gr[5]!.setWidth 32 = BitVec.ofNat 32 d) (hd : d < 16) (hr : xpK Gr f) (hl : bs.length + 5 < 2 ^ 29) :
    ⊢ codeAt 0x40c2d0#64 xliCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40c343#64 ∧ (f' .GPR)[4]! = s ∧ xliK Gr f'⌝ -∗
        slots (s - 152) 19 -∗ xjOs os -∗
        xjBuf j (bs ++ [BitVec.ofNat 8 (0xb8 ||| d % 8)] ++ xliB Gr[12]! 0 4) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  have hr5 := hr 5 (by decide)
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW HB K
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 8 (j + 8#64) b]
  have hx5 : gpr32 f 5 = BitVec.ofNat 32 d := by simp only [gpr32, hG, hr5, h5]
  xstep Hc
  rw [hx5] at hgpr
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h3])
  all_goals try pside
  xstep Hc with Hpb (v := b)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h3])
  all_goals try mside
  xstep Hc
  obtain ⟨v5, hv5⟩ : ∃ v, (f .GPR)[5]! = v := ⟨_, rfl⟩
  have hb8 : (Gr.set! 5 v5)[5]!.setWidth 8 = BitVec.ofNat 8 (0xb8 ||| d % 8) := by
    simp (disch := decide) only [vector_set!_getElem!_self]
    rw [← hv5, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [xli_or8, xli_b8 d hd]
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hpb := ptsN_of_bytes $$ Hpb
  iapply xli_sb8a (Gr := Gr.set! 5 v5) (pm := pm) (bs := bs) (b := b) (cap := cap) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4])
    (by simp (disch := decide) only [vector_set!_getElem!_ne, hj])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact cs_sext_ofNat (by omega))
    hc1 hle
    (fun i hi => by
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hr _ (by decide)
      · simp (disch := decide) only [vector_set!_getElem!_self]; exact hv5
      all_goals rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hr _ (by decide))
    (by omega) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
  iintro %f1 %⟨hc1', hr1, h41, hk1⟩ Hs HW HB
  rw [hb8]
  unfold xpK at hk1
  clear hgpr hcfg hrip
  have hrip : f1 .RIP = 0x40c31a#64 := hr1
  have hcfg := hc1'
  generalize hG1 : f1 .GPR = G1 at *
  xstep Hc
  obtain ⟨G2, hG2⟩ : ∃ G2, f .GPR = G2 := ⟨_, rfl⟩
  have e5 : G2[5]! = BitVec.ofNat 64 (8 * 0) := by
    rw [← hG2, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; try first | rfl | simp
  have eK : ∀ i ∈ calleeSaved, i ≠ 5 → G2[i]! = Gr[i]! := by
    intro i hi h5'
    rw [← hG2, hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl h5' |
      (simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hk1 _ (by decide)]
       simp (disch := decide) only [vector_set!_getElem!_ne])
  iapply xli_loopA 4 (Gr := G2) (pm := pm) (k := 0) (bs := bs ++ [BitVec.ofNat 8 (0xb8 ||| d % 8)])
    rfl (by omega) hcfg hrip (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h41])
    ((eK 3 (by decide) (by decide)).trans hj) e5 (fun i _ => by rw [hG2]) (by simp; omega)
    $$ Hc HR HΦ Hs HW HB
  iintro %f' %⟨h1, h2, h3, h4'⟩ Hs HW HB
  rw [eK 12 (by decide) (by decide)]
  iapply K $$ %f' %⟨h1, h2, h3, fun i hi => by
    rw [h4' i hi]; simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl <;> exact eK _ (by decide) (by decide)⟩ Hs HW HB

end SafeJIT.X86.Sep
