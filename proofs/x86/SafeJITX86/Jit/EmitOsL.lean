import SafeJITX86.Jit.EmitOsS

/-! `emit` (`0x4088c0`): the 32-bit displacement loop (`0x408bc0`) and the end of `emit`. -/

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

/-- The epilogue points of `emit` (`0x408992`, `0x408a53`, `0x408b33`) with `rsp = s`. -/
def xeoEnd (s : Addr) (f : Regs) : Prop :=
  Cfg f ∧ (f .RIP = 0x408992#64 ∨ f .RIP = 0x408a53#64 ∨ f .RIP = 0x408b33#64) ∧ (f .GPR)[4]! = s

/-- The continuation at an epilogue of `emit`, having appended `bs` to the buffer. -/
def xeoK (E : CoPset) (Φ : Byte → IP) (os : OS) (s j : Addr) (bs : List Byte) : IP :=
  iprop(∀ f', ⌜xeoEnd s f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

/-- The bytes of the remaining `n` iterations of the displacement loop. -/
def xeoDB (D : BitVec 32) : Nat → List Byte
  | 0 => []
  | n + 1 => (D >>> (8 * (3 - n))).setWidth 8 :: xeoDB D n

theorem xeoDB_le32 (D : BitVec 32) : xeoDB D 4 = SafeJIT.X86.Jit.le32 D := by
  simp only [xeoDB, SafeJIT.X86.Jit.le32, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide

set_option maxHeartbeats 8000000 in
/-- One iteration `0x408bc2` of the displacement loop, up to the loop test. -/
theorem xeo12_lD32 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {k : Nat}
    {bs : List Byte} {D : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x408bc2#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (h5 : Gr[5]! = BitVec.ofNat 64 (8 * k)) (h12 : Gr[12]!.setWidth 32 = D) (hk : k < 4)
    (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x4088c0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xpPost ((Gr.set! 13 (BitVec.setWidth 64 (D >>> (8 * k)))).set! 5 (BitVec.ofNat 64 (8 * (k + 1)))) s
          (fun r => r = 0x408be4#64) f'⌝ -∗
        slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j (bs ++ [(D >>> (8 * k)).setWidth 8]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  have h5f : (f .GPR)[5]! = BitVec.ofNat 64 (8 * k) := (hr 5 (by decide)).trans h5
  have h12f : (f .GPR)[12]!.setWidth 32 = D := by rw [hr 12 (by decide)]; exact h12
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW HB K
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 8 (j + 8#64) b]
  xstep Hc
  xeo_norm
  xstep Hc
  xeo_norm
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3])
  all_goals try pside
  xeo_norm
  xstep Hc with Hpb (v := b)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3])
  all_goals try mside
  xeo_norm
  xstep Hc
  xeo_norm
  have hk13 : (f .GPR)[13]! = BitVec.setWidth 64 (D >>> (8 * k)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> bv_decide
  have hk4 : (f .GPR)[4]! = s := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact cs_sext_ofNat (by omega)
  have hk7 : (f .GPR)[7]! = b := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hkr : xpK (Gr.set! 13 (BitVec.setWidth 64 (D >>> (8 * k)))) f := (fun i hi => by
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      · simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact hr _ (by decide)
      · simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact hr _ (by decide)
      · simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact hr _ (by decide)
      · rw [hk13]; simp (disch := decide) only [vector_set!_getElem!_self]
      · simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact hr _ (by decide)
      · simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact hr _ (by decide))
  clear hgpr
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hlen := ptsN_of_bytes $$ Hlen
  iapply xeo12_sD32 (E := E) (Φ := Φ) (os := os) (pm := pm) (Gr := Gr.set! 13 (BitVec.setWidth 64 (D >>> (8 * k))))
    (k := k) hcfg hrip hk4 (by simp (disch := decide) only [vector_set!_getElem!_ne, hj]) hk2 hk7
    (by simp (disch := decide) only [vector_set!_getElem!_ne, h5]) hk hkr (by omega) hle (by omega)
    $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
  iintro %f2 %hp Hs HW HB
  iapply K $$ %f2 %hp Hs HW
  rw [show (D >>> (8 * k)).setWidth 8 = (Gr.set! 13 (BitVec.setWidth 64 (D >>> (8 * k))))[13]!.setWidth 8 by
    simp (disch := decide) only [vector_set!_getElem!_self]; bv_decide]
  iexact HB

set_option maxHeartbeats 8000000 in
/-- The remaining `n + 1` iterations of the displacement loop from `0x408bc2`, then `jmp 0x408992`. -/
theorem xeo12_Dk {pm : Perm} {s j : Addr} {D : BitVec 32} (n : Nat) :
    ∀ {Gr : Vector (BitVec 64) 16} {f : Regs} {bs : List Byte}, n < 4 → Cfg f → f .RIP = 0x408bc2#64 →
    (f .GPR)[4]! = s → Gr[3]! = j → xpK Gr f → Gr[5]! = BitVec.ofNat 64 (8 * (3 - n)) →
    Gr[12]!.setWidth 32 = D → bs.length + n + 1 < 2 ^ 29 →
    ⊢ codeAt 0x4088c0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      xeoK E Φ os s j (bs ++ xeoDB D (n + 1)) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  induction n with
  | zero =>
    intro Gr f bs hn hcfg hrip h4 hj hr h5 h12 hl
    unfold xeoK
    iintro #Hc #HR #HΦ Hs HW HB K
    iapply xeo12_lD32 (E := E) (Φ := Φ) (os := os) (pm := pm) (k := 3) hcfg hrip h4 hj hr h5 h12 (by omega)
      (by omega) $$ Hc HR HΦ Hs HW HB
    iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ Hs HW HB
    have h51 : (f1 .GPR)[5]! = BitVec.ofNat 64 (8 * (3 + 1)) := (hk1 5 (by decide)).trans
      (by simp (disch := decide) only [vector_set!_getElem!_self])
    clear hcfg hrip h4 hr
    unfold xpK at hk1
    generalize hG1 : f1 .GPR = G1 at *
    have hx5 : gpr32 f1 5 = BitVec.ofNat 32 (8 * (3 + 1)) := by
      simp only [gpr32, hG1, h51]; apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    rw [hx5] at hzf
    xstep Hc
    replace hrip : f .RIP = 0x408be9#64 := by rw [hrip]; decide
    xstep Hc
    iapply K $$ %f %⟨hcfg, Or.inl hrip, by rw [hgpr]; exact h41⟩ Hs HW
    rw [show bs ++ xeoDB D (0 + 1) = bs ++ [(D >>> (8 * 3)).setWidth 8] by simp [xeoDB]]
    iexact HB
  | succ n ih =>
    intro Gr f bs hn hcfg hrip h4 hj hr h5 h12 hl
    iintro #Hc #HR #HΦ Hs HW HB K
    iapply xeo12_lD32 (E := E) (Φ := Φ) (os := os) (pm := pm) (k := 3 - (n + 1)) hcfg hrip h4 hj hr h5 h12
      (by omega) (by omega) $$ Hc HR HΦ Hs HW HB
    iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ Hs HW HB
    have h51 : (f1 .GPR)[5]! = BitVec.ofNat 64 (8 * (3 - (n + 1) + 1)) := (hk1 5 (by decide)).trans
      (by simp (disch := decide) only [vector_set!_getElem!_self])
    clear hcfg hrip h4
    have hk1' := hk1
    unfold xpK at hk1
    generalize hG1 : f1 .GPR = G1 at *
    have hx5 : gpr32 f1 5 = BitVec.ofNat 32 (8 * (3 - (n + 1) + 1)) := by
      simp only [gpr32, hG1, h51]; apply BitVec.eq_of_toNat_eq; simp <;> omega
    xstep Hc
    rw [hx5] at hzf
    xstep Hc
    replace hrip : f1 .RIP = 0x408bc2#64 := by
      rw [hrip]; rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl <;> decide
    iapply ih (Gr := (Gr.set! 13 (BitVec.setWidth 64 (D >>> (8 * (3 - (n + 1)))))).set! 5
        (BitVec.ofNat 64 (8 * (3 - (n + 1) + 1)))) (by omega) hcfg hrip (by rw [hgpr]; exact h41)
      (by simp (disch := decide) only [vector_set!_getElem!_ne, hj])
      (fun i hi => by rw [hgpr]; exact hk1 i hi)
      (by simp (disch := decide) only [vector_set!_getElem!_self]; congr 2; omega)
      (by simp (disch := decide) only [vector_set!_getElem!_ne, h12])
      (by simp; omega) $$ Hc HR HΦ Hs HW HB
    rw [show bs ++ [(D >>> (8 * (3 - (n + 1)))).setWidth 8] ++ xeoDB D (n + 1) = bs ++ xeoDB D (n + 1 + 1) by
      simp [xeoDB]]
    iexact K

set_option maxHeartbeats 8000000 in
/-- The disp32 bytes (`0x408bc0`: `xor ebp, ebp` and the loop). -/
theorem xeo12_pD32 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte}
    {disp : Int}
    (hcfg : Cfg f) (hrip : f .RIP = 0x408bc0#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (h12 : Gr[12]!.setWidth 32 = BitVec.ofInt 32 disp) (hl : bs.length + 4 < 2 ^ 29) :
    ⊢ codeAt 0x4088c0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      xeoK E Φ os s j (bs ++ SafeJIT.X86.Jit.le32 (BitVec.ofInt 32 disp)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW HB K
  xstep Hc
  rw [← xeoDB_le32]
  iapply xeo12_Dk (E := E) (Φ := Φ) (os := os) (pm := pm) (Gr := Gr.set! 5 0#64) 3 (by omega) hcfg hrip
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4])
    (by simp (disch := decide) only [vector_set!_getElem!_ne, hj])
    (fun i hi => by
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        first | exact hr _ (by decide) | decide)
    (by simp (disch := decide) only [vector_set!_getElem!_self])
    (by simp (disch := decide) only [vector_set!_getElem!_ne, h12]) hl $$ Hc HR HΦ Hs HW HB K

end SafeJIT.X86.Sep
