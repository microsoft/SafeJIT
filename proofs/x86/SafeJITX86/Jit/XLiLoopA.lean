/-
`LI` (`0x408dd0`, `src/x86_64/jit.c`): the `imm32` byte loop of `mov r32, imm32` (`0x408e1c`).
-/
import SafeJITX86.Jit.XLiS3

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes `x >> 8k`, …, `x >> 8(k + m - 1)` (low bytes) appended by `LI`'s byte loops. -/
def xliB (x : BitVec 64) : Nat → Nat → List Byte
  | _, 0 => []
  | k, m + 1 => (x >>> (8 * k)).setWidth 8 :: xliB x (k + 1) m

/-- `rbx`, `r14` and `r15` agree with `Gr`. -/
def xliK (Gr : Vector (BitVec 64) 16) (f : Regs) : Prop :=
  ∀ i ∈ [3, 14, 15], (f .GPR)[i]! = Gr[i]!

/-- The callee-saved registers after the loop prologue `mov r13d, r12d; …; shr r13d, cl`. -/
def xliA13 (Gr : Vector (BitVec 64) 16) (k : Nat) : Vector (BitVec 64) 16 :=
  Gr.set! 13 ((Gr[12]!.setWidth 32 >>> (BitVec.ofNat 8 (8 * k))).setWidth 64)

theorem xli_n32 (k : Nat) (hk : k < 4) :
    ((BitVec.ofNat 32 (8 * k)).setWidth 64).setWidth 8 &&& 31#8 = BitVec.ofNat 8 (8 * k) := by
  have : ∀ k : Fin 4, ((BitVec.ofNat 32 (8 * k.val)).setWidth 64).setWidth 8 &&& 31#8 = BitVec.ofNat 8 (8 * k.val) := by
    decide
  exact this ⟨k, hk⟩

theorem xli_ss32 (x : BitVec 64) : ((x.setWidth 32).setWidth 64).setWidth 32 = x.setWidth 32 := by
  bv_decide

theorem xli_ofNat32 (k : Nat) (hk : k < 9) (x : BitVec 64) (h : x = BitVec.ofNat 64 (8 * k)) :
    x.setWidth 32 = BitVec.ofNat 32 (8 * k) := by
  subst h; apply BitVec.eq_of_toNat_eq; simp <;> omega

theorem xli_byA (x : BitVec 64) (k : Nat) (hk : k < 4) :
    ((x.setWidth 32 >>> (BitVec.ofNat 8 (8 * k))).setWidth 64).setWidth 8 = (x >>> (8 * k)).setWidth 8 := by
  rcases k with _ | _ | _ | _ | k
  all_goals first | omega | bv_decide

theorem xli_add8 (k : Nat) (hk : k < 8) (x : BitVec 64) (h : x = BitVec.ofNat 64 (8 * k)) :
    (x.setWidth 32 + 8#32).setWidth 64 = BitVec.ofNat 64 (8 * (k + 1)) := by
  subst h; apply BitVec.eq_of_toNat_eq; simp <;> omega

theorem xli_ne32 (k : Nat) (hk : k < 3) : (BitVec.ofNat 32 (8 * (k + 1)) - 32#32 == 0) = false := by
  rcases k with _ | _ | _ | k
  all_goals first | omega | rfl

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] {os : OS}
variable {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
theorem xli_bA {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte} {k : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x408e1c#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h5 : Gr[5]! = BitVec.ofNat 64 (8 * k)) (hk : k < 4) (hr : xpK Gr f) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x408dd0#64 xliCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xpPost (xliAdd (xliA13 Gr k)) s (fun r => r = 0x408e3e#64) f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗
        xjBuf j (bs ++ [(Gr[12]! >>> (8 * k)).setWidth 8]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  have hr12 := hr 12 (by decide)
  have hr5 := hr 5 (by decide)
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW HB K
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 8 (j + 8#64) b]
  have hx12 : gpr32 f 12 = Gr[12]!.setWidth 32 := by simp only [gpr32, hG, hr12]
  xstep Hc
  rw [hx12] at hgpr
  have hx5 : gpr32 f 5 = BitVec.ofNat 32 (8 * k) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    exact xli_ofNat32 k (by omega) _ (hr5.trans h5)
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
  have hx13 : gpr32 f 13 = Gr[12]!.setWidth 32 := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact xli_ss32 _
  have hn : ((f .GPR)[1]!).setWidth 8 &&& 31#8 = BitVec.ofNat 8 (8 * k) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact xli_n32 k hk
  xstep Hc
  rw [hx13, xli_n32 k hk] at hgpr
  have hy : ((xliA13 Gr k)[13]!).setWidth 8 = (Gr[12]! >>> (8 * k)).setWidth 8 := by
    unfold xliA13; simp (disch := decide) only [vector_set!_getElem!_self]; exact xli_byA _ k hk
  rw [← hy]
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hpb := ptsN_of_bytes $$ Hpb
  iapply xli_sla (Gr := xliA13 Gr k) (pm := pm) (bs := bs) (b := b) (cap := cap) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4])
    (by unfold xliA13; simp (disch := decide) only [vector_set!_getElem!_ne, hj])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact cs_sext_ofNat (by omega))
    hc1 hle
    (fun i hi => by
      rw [hgpr]; unfold xliA13
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> exact hr _ (by decide))
    (by omega) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc K

theorem xli_kA (Gr : Vector (BitVec 64) 16) (k : Nat) :
    (xliAdd (xliA13 Gr k))[3]! = Gr[3]! ∧ (xliAdd (xliA13 Gr k))[12]! = Gr[12]! ∧
    (xliAdd (xliA13 Gr k))[14]! = Gr[14]! ∧ (xliAdd (xliA13 Gr k))[15]! = Gr[15]! ∧
    (xliAdd (xliA13 Gr k))[5]! = (Gr[5]!.setWidth 32 + 8#32).setWidth 64 := by
  unfold xliAdd xliA13
  simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  exact ⟨trivial, trivial, trivial, trivial, trivial⟩

set_option maxHeartbeats 8000000 in
/-- The loop at `0x408e1c` from `ebp = 8k` on, `k + m = 4`. -/
theorem xli_loopA (m : Nat) : ∀ {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte}
    {k : Nat}, k + m = 4 → 0 < m → Cfg f → f .RIP = 0x408e1c#64 → (f .GPR)[4]! = s → Gr[3]! = j →
    Gr[5]! = BitVec.ofNat 64 (8 * k) → xpK Gr f → bs.length + m < 2 ^ 29 →
    ⊢ codeAt 0x408dd0#64 xliCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x408e43#64 ∧ (f' .GPR)[4]! = s ∧ xliK Gr f'⌝ -∗
        slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j (bs ++ xliB Gr[12]! k m) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  induction m with
  | zero => intro _ _ _ _ _ _ _ _ h; omega
  | succ m ih =>
  intro Gr f pm s j bs k hkm _ hcfg hrip h4 hj h5 hr hl
  iintro #Hc #HR #HΦ Hs HW HB K
  iapply xli_bA (Gr := Gr) (pm := pm) (bs := bs) (k := k) hcfg hrip h4 hj h5 (by omega) hr (by omega) $$ Hc HR HΦ Hs HW HB
  iintro %f1 %⟨hc1, hr1, h41, hk1'⟩ Hs HW HB
  clear hcfg hrip
  have hrip : f1 .RIP = 0x408e3e#64 := hr1
  have hcfg := hc1
  unfold xpK at hk1'
  obtain ⟨e3, e12, e14, e15, e5⟩ := xli_kA Gr k
  have h5' : (xliAdd (xliA13 Gr k))[5]! = BitVec.ofNat 64 (8 * (k + 1)) := by
    rw [e5]; exact xli_add8 k (by omega) _ h5
  generalize hG : f1 .GPR = G1 at *
  have h51 : gpr32 f1 5 = BitVec.ofNat 32 (8 * (k + 1)) := by
    simp only [gpr32, hG, hk1' 5 (by decide)]; exact xli_ofNat32 (k + 1) (by omega) _ h5'
  xstep Hc
  rw [h51] at hzf
  xstep Hc
  all_goals
    have hk3 : (f .GPR)[3]! = j := by rw [hgpr, hk1' 3 (by decide), e3, hj]
    have hk4 : (f .GPR)[4]! = s := by rw [hgpr]; exact h41
    have hK' : xpK (xliAdd (xliA13 Gr k)) f := fun i hi => by rw [hgpr]; exact hk1' i hi
    have hK : xliK Gr f := by
      intro i hi; simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact hk3.trans hj.symm
      · rw [hgpr, hk1' 14 (by decide), e14]
      · rw [hgpr, hk1' 15 (by decide), e15]
    rcases m with _ | m
    · obtain rfl : k = 3 := by omega
      iapply K $$ %f %⟨hcfg, by rw [hrip]; decide, hk4, hK⟩ Hs HW [HB]
      rw [show xliB Gr[12]! 3 (0 + 1) = [BitVec.setWidth 8 (Gr[12]! >>> (8 * 3))] from rfl]; iexact HB
    · have hne : (BitVec.ofNat 32 (8 * (k + 1)) - 32#32 == 0) = false := by
        exact xli_ne32 k (by omega)
      rw [hne, if_pos (by decide)] at hrip
      iapply (ih (Gr := xliAdd (xliA13 Gr k)) (bs := bs ++ [BitVec.setWidth 8 (Gr[12]! >>> (8 * k))])
        (k := k + 1) (by omega) (by omega) hcfg hrip hk4 (e3.trans hj) h5' hK' (by simp; omega))
        $$ Hc HR HΦ Hs HW HB
      iintro %f' %⟨h1, h2, h3, h4'⟩ Hs HW HB
      have h4'' : xliK Gr f' := by
        intro i hi; rw [h4' i hi]
        simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl <;> first | exact e3 | exact e14 | exact e15
      iapply K $$ %f' %⟨h1, h2, h3, h4''⟩ Hs HW [HB]
      rw [e12]; simp only [xliB, List.append_assoc, List.singleton_append]; iexact HB

end SafeJIT.X86.Sep
