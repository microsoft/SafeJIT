/-
`LI` (`0x40c7b0`, `src/x86_64/jit.c`): the `mov r64, imm64` path from `0x40c86c` to the epilogue.
-/
import SafeJIT.X86.Jit.XLiLoopC
import SafeJIT.X86.Jit.XLiS2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] {os : OS}
variable {E : CoPset} {Φ : Byte → IP}

theorem xli_ss (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by bv_decide

theorem xli_rex (d : Nat) (hd : d < 16) :
    (BitVec.setWidth 64 ((BitVec.ofNat 32 d).sshiftRight' (3#8 &&& 31#8) &&& 1#32 ||| 72#32)).setWidth 8 =
      BitVec.ofNat 8 (0x48 ||| d / 8 % 2) := by
  have : ∀ d : Fin 16, (BitVec.setWidth 64 ((BitVec.ofNat 32 d.val).sshiftRight' (3#8 &&& 31#8) &&& 1#32 ||| 72#32)).setWidth 8 =
      BitVec.ofNat 8 (0x48 ||| d.val / 8 % 2) := by decide
  exact this ⟨d, hd⟩

theorem xli_rb (x : BitVec 64) (d : Nat) (hd : d < 16) (h : x.setWidth 32 = BitVec.ofNat 32 d) :
    ((x &&& 7#64) ||| 0xb8#64).setWidth 8 = BitVec.ofNat 8 (0xb8 ||| d % 8) := by
  have e : ((x &&& 7#64) ||| 0xb8#64).setWidth 8 = ((x.setWidth 32).setWidth 8 &&& 7#8) ||| 0xb8#8 := by bv_decide
  rw [e, h]
  have : ∀ d : Fin 16, ((BitVec.ofNat 32 d.val).setWidth 8 &&& 7#8) ||| 0xb8#8 = BitVec.ofNat 8 (0xb8 ||| d.val % 8) := by
    decide
  exact this ⟨d, hd⟩

set_option maxHeartbeats 8000000 in
theorem xli_pC {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte} {d : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c86c#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h7 : (f .GPR)[7]! = j) (h6 : gpr32 f 6 = BitVec.ofNat 32 d)
    (h5 : Gr[5]!.setWidth 32 = BitVec.ofNat 32 d) (hd : d < 16) (hr : xpK Gr f) (hl : bs.length + 10 < 2 ^ 29) :
    ⊢ codeAt 0x40c7b0#64 xliCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40c823#64 ∧ (f' .GPR)[4]! = s ∧ xliK Gr f'⌝ -∗
        slots (s - 152) 19 -∗ xjOs os -∗
        xjBuf j (bs ++ [BitVec.ofNat 8 (0x48 ||| d / 8 % 2), BitVec.ofNat 8 (0xb8 ||| d % 8)] ++ xliB Gr[12]! 0 8) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW HB K
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 8 (j + 8#64) b]
  xstep Hc
  rw [h6] at hgpr
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h7])
  all_goals try pside
  xstep Hc with Hpb (v := b)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h7])
  all_goals try mside
  have hx1 : gpr32 f 13 = BitVec.ofNat 32 d := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact xli_ss _
  xstep Hc
  rw [hx1] at hgpr
  have hx2 : gpr32 f 13 = (BitVec.ofNat 32 d).sshiftRight' (3#8 &&& 31#8) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    exact xli_ss _
  xstep Hc
  rw [hx2] at hgpr
  have hx3 : gpr32 f 13 = (BitVec.ofNat 32 d).sshiftRight' (3#8 &&& 31#8) &&& 1#32 := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    exact xli_ss _
  xstep Hc
  rw [hx3] at hgpr
  obtain ⟨v13, hv13⟩ : ∃ v, (f .GPR)[13]! = v := ⟨_, rfl⟩
  have hb13 : (Gr.set! 13 v13)[13]!.setWidth 8 = BitVec.ofNat 8 (0x48 ||| d / 8 % 2) := by
    simp (disch := decide) only [vector_set!_getElem!_self]
    rw [← hv13, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    exact xli_rex d hd
  have hb5 : (xliRB (Gr.set! 13 v13))[5]!.setWidth 8 = BitVec.ofNat 8 (0xb8 ||| d % 8) := by
    unfold xliRB
    simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    exact xli_rb _ d hd h5
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hpb := ptsN_of_bytes $$ Hpb
  iapply xli_srex (Gr := Gr.set! 13 v13) (pm := pm) (bs := bs) (b := b) (cap := cap) hcfg hrip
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
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hr _ (by decide)
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hr _ (by decide)
      · simp (disch := decide) only [vector_set!_getElem!_self]; exact hv13
      all_goals rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hr _ (by decide))
    (by omega) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
  iintro %f1 %⟨hc1', hr1, h41, hk1⟩ Hs HW HB
  rw [hb13]
  iapply xli_sb8c (Gr := xliRB (Gr.set! 13 v13)) (pm := pm) (bs := bs ++ [BitVec.ofNat 8 (0x48 ||| d / 8 % 2)])
    hc1' hr1 h41 (by unfold xliRB; simp (disch := decide) only [vector_set!_getElem!_ne, hj]) hk1
    (by simp; omega) $$ Hc HR HΦ Hs HW HB
  iintro %f2 %⟨hc2', hr2, h42, hk2⟩ Hs HW HB
  rw [hb5]
  unfold xpK at hk2
  clear hgpr hcfg hrip
  have hrip : f2 .RIP = 0x40c8b8#64 := hr2
  have hcfg := hc2'
  generalize hG2' : f2 .GPR = G1 at *
  xstep Hc
  xstep Hc
  obtain ⟨G2, hG2⟩ : ∃ G2, f .GPR = G2 := ⟨_, rfl⟩
  have e5 : G2[5]! = BitVec.ofNat 64 (8 * 0) := by
    rw [← hG2, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; try first | rfl | simp
  have eK : ∀ i ∈ calleeSaved, i ≠ 5 → i ≠ 13 → G2[i]! = Gr[i]! := by
    intro i hi h5' h13'
    rw [← hG2, hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl h5' | exact absurd rfl h13' |
      (simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hk2 _ (by decide)]
       unfold xliRB
       simp (disch := decide) only [vector_set!_getElem!_ne])
  iapply xli_loopC 8 (Gr := G2) (pm := pm) (k := 0)
    (bs := bs ++ [BitVec.ofNat 8 (0x48 ||| d / 8 % 2)] ++ [BitVec.ofNat 8 (0xb8 ||| d % 8)])
    rfl (by omega) hcfg hrip (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h42])
    ((eK 3 (by decide) (by decide) (by decide)).trans hj) e5 (fun i _ => by rw [hG2]) (by simp; omega)
    $$ Hc HR HΦ Hs HW HB
  iintro %f' %⟨h1, h2, h3, h4'⟩ Hs HW HB
  rw [eK 12 (by decide) (by decide) (by decide)]
  rw [show ∀ (X : List Byte) (a c : Byte), bs ++ [a] ++ [c] ++ X = bs ++ [a, c] ++ X by intros; simp]
  iapply K $$ %f' %⟨h1, h2, h3, fun i hi => by
    rw [h4' i hi]; simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl <;> exact eK _ (by decide) (by decide) (by decide)⟩ Hs HW HB

end SafeJIT.X86.Sep
