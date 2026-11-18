import SafeJITX86.Jit.EmitOsP3

/-! `emit` (`0x4088c0`): the opcode-escape and prefix bytes. -/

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

theorem xeo_jg (opc : Nat) (h : opc < 65536) :
    (BitVec.ofBool (BitVec.ofNat 32 opc - 255#32 == 0) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 opc - 255#32).msb =
        BitVec.ofBool ((BitVec.ofNat 32 opc).ssubOverflow 255#32)) ↔ 255 < opc := by
  have h1 : BitVec.ofNat 32 opc < 65536#32 := by simp [BitVec.lt_def]; omega
  have h2 : (255 < opc ↔ 255#32 < BitVec.ofNat 32 opc) := by simp [BitVec.lt_def]; omega
  rw [h2]; generalize BitVec.ofNat 32 opc = x at h1 ⊢
  bv_decide

theorem xeo_jle (opc : Nat) (h : opc < 65536) :
    (BitVec.ofBool (BitVec.ofNat 32 opc - 255#32 == 0) = 1#1 ∨
      BitVec.ofBool (BitVec.ofNat 32 opc - 255#32).msb ≠
        BitVec.ofBool ((BitVec.ofNat 32 opc).ssubOverflow 255#32)) ↔ opc ≤ 255 := by
  have h1 : BitVec.ofNat 32 opc < 65536#32 := by simp [BitVec.lt_def]; omega
  have h2 : (opc ≤ 255 ↔ BitVec.ofNat 32 opc ≤ 255#32) := by simp [BitVec.le_def]; omega
  rw [h2]; generalize BitVec.ofNat 32 opc = x at h1 ⊢
  bv_decide

theorem xeo_sar8 (opc : Nat) (h : opc < 65536) :
    BitVec.setWidth 32 (BitVec.setWidth 64 ((BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 opc))).sshiftRight'
      (8#8 &&& 31#8))) = BitVec.ofNat 32 (opc / 256) := by
  have h1 : BitVec.ofNat 32 opc < 65536#32 := by simp [BitVec.lt_def]; omega
  have h2 : BitVec.ofNat 32 (opc / 256) = BitVec.ofNat 32 opc >>> 8 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  rw [h2]; generalize BitVec.ofNat 32 opc = x at h1 ⊢
  bv_decide

theorem xeo_hi8 (opc : Nat) (h : opc < 65536) :
    (BitVec.ofNat 32 (opc / 256)).setWidth 8 = BitVec.ofNat 8 (opc / 256) := by
  apply BitVec.eq_of_toNat_eq; simp; try omega

/-- The opcode byte and the r/m operand. -/
def xeoPO (opc reg rm : Nat) (mem : Bool) (disp : Int) : List Byte :=
  BitVec.ofNat 8 (opc % 256) :: xeoPM mem ((reg % 8) <<< 3 ||| rm % 8) (rm % 8) disp

/-- `xeoK` with the spill cells at `s + 8` and `s + 12` returned. -/
def xeoK2 (E : CoPset) (Φ : Byte → IP) (os : OS) (s j : Addr) (bs : List Byte) : IP :=
  iprop(∀ a8 a12, ptsN (s + 8#64) (.own 1) rwPerm 4 a8 -∗ ptsN (s + 12#64) (.own 1) rwPerm 4 a12 -∗
    xeoK E Φ os s j bs)

set_option maxHeartbeats 8000000 in
/-- The opcode escape byte (`0x408a94`). -/
theorem xeo12_pH {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte}
    {opc reg rm : Nat} {disp : Int} {mem : Bool} {a8 a12 : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x408a94#64) (h4 : (f .GPR)[4]! = s)
    (hj : Gr[3]! = j) (hr : xpK Gr f)
    (h5 : Gr[5]!.setWidth 32 = BitVec.ofNat 32 reg) (hreg : reg < 16)
    (h13 : Gr[13]!.setWidth 32 = BitVec.ofNat 32 rm) (hrm : rm < 16)
    (h12 : Gr[12]!.setWidth 32 = BitVec.ofInt 32 disp) (hd1 : -2 ^ 31 ≤ disp) (hd2 : disp < 2 ^ 31)
    (h14 : Gr[14]!.setWidth 8 = if mem then 1#8 else 0#8)
    (h15 : Gr[15]!.setWidth 32 = BitVec.ofNat 32 opc) (hopc : opc < 65536)
    (hl : bs.length + 8 < 2 ^ 29) :
    ⊢ codeAt 0x4088c0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (s + 8#64) (.own 1) rwPerm 4 a8 -∗ ptsN (s + 12#64) (.own 1) rwPerm 4 a12 -∗ xjBuf j bs -∗
      xeoK2 E Φ os s j (bs ++ BitVec.ofNat 8 (opc / 256) :: xeoPO opc reg rm mem disp) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  have hr' := hr
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  unfold xeoK2
  iintro #Hc #HR #HΦ Hs HW H8 H12 HB K
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 8 (j + 8#64) b]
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
  have hq1 : gpr32 f 1 = BitVec.ofNat 32 (opc / 256) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    exact xeo_sar8 opc hopc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hlen := ptsN_of_bytes $$ Hlen
  iapply xeo12_sH (E := E) (Φ := Φ) (os := os) (pm := pm) (Gr := Gr) hcfg hrip
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]) hj
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact cs_sext_ofNat (by omega))
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]) hq1
    (fun i hi => by
      rw [← hr i hi]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [hgpr, vector_set!_getElem!_ne])
    (by omega) hle (by omega) $$ Hc HR HΦ Hs HW H8 H12 Hpb Hlen Hcap Bc
  iintro %f2 %a8' %a12' %⟨hc2, hr2, h42, hk2⟩ Hs HW H8 H12 HB
  iapply xeo12_pO (E := E) (Φ := Φ) (os := os) (pm := pm) (disp := disp) (mem := mem) hc2 (Or.inr hr2) h42
    hj hk2 h5 hreg h13 hrm h12 hd1 hd2 h14 h15 (by simp; omega) $$ Hc HR HΦ Hs HW HB
  rw [xeo_hi8 opc hopc, List.append_assoc, List.singleton_append,
    show BitVec.ofNat 8 (opc % 256) :: xeoPM mem ((reg % 8) <<< 3 ||| rm % 8) (rm % 8) disp =
      xeoPO opc reg rm mem disp from rfl]
  iapply K $$ H8 H12

/-- The opcode bytes and the r/m operand. -/
def xeoPA (opc reg rm : Nat) (mem : Bool) (disp : Int) : List Byte :=
  (if opc > 0xff then [BitVec.ofNat 8 (opc / 256)] else []) ++ xeoPO opc reg rm mem disp

set_option maxHeartbeats 8000000 in
/-- The opcode test (`0x408907` / `0x408a87`): `cmp r15d, 0xff`. -/
theorem xeo12_pA {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte}
    {opc reg rm : Nat} {disp : Int} {mem : Bool} {a8 a12 : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x408907#64 ∨ f .RIP = 0x408a87#64) (h4 : (f .GPR)[4]! = s)
    (hj : Gr[3]! = j) (hr : xpK Gr f)
    (h5 : Gr[5]!.setWidth 32 = BitVec.ofNat 32 reg) (hreg : reg < 16)
    (h13 : Gr[13]!.setWidth 32 = BitVec.ofNat 32 rm) (hrm : rm < 16)
    (h12 : Gr[12]!.setWidth 32 = BitVec.ofInt 32 disp) (hd1 : -2 ^ 31 ≤ disp) (hd2 : disp < 2 ^ 31)
    (h14 : Gr[14]!.setWidth 8 = if mem then 1#8 else 0#8)
    (h15 : Gr[15]!.setWidth 32 = BitVec.ofNat 32 opc) (hopc : opc < 65536)
    (hl : bs.length + 8 < 2 ^ 29) :
    ⊢ codeAt 0x4088c0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (s + 8#64) (.own 1) rwPerm 4 a8 -∗ ptsN (s + 12#64) (.own 1) rwPerm 4 a12 -∗ xjBuf j bs -∗
      xeoK2 E Φ os s j (bs ++ xeoPA opc reg rm mem disp) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hx : gpr32 f 15 = BitVec.ofNat 32 opc := by simp only [gpr32]; rw [hr 15 (by decide)]; exact h15
  iintro #Hc #HR #HΦ Hs HW H8 H12 HB K
  by_cases ho : 255 < opc
  · rw [show xeoPA opc reg rm mem disp = BitVec.ofNat 8 (opc / 256) :: xeoPO opc reg rm mem disp by
      simp [xeoPA, ho]]
    have hgo : ∀ f1 : Regs, Cfg f1 → f1 .RIP = 0x408a94#64 → f1 .GPR = f .GPR →
        ⊢ codeAt 0x4088c0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
          ptsN (s + 8#64) (.own 1) rwPerm 4 a8 -∗ ptsN (s + 12#64) (.own 1) rwPerm 4 a12 -∗ xjBuf j bs -∗
          xeoK2 E Φ os s j (bs ++ BitVec.ofNat 8 (opc / 256) :: xeoPO opc reg rm mem disp) -∗
          WP (AExpr.run f1) @ Stuckness.NotStuck; E {{ Φ }} := fun f1 hc1 hr1 hg1 =>
      xeo12_pH hc1 hr1 (by rw [hg1]; exact h4) hj (fun i hi => by rw [hg1]; exact hr i hi)
        h5 hreg h13 hrm h12 hd1 hd2 h14 h15 hopc hl
    rcases hrip with hrip | hrip
    · xstep Hc
      rw [hx] at hzf hsf hof
      xstep Hc
      rw [if_pos ((xeo_jg opc hopc).mpr ho)] at hrip
      iapply hgo f hcfg hrip (by rw [hgpr]) $$ Hc HR HΦ Hs HW H8 H12 HB K
    · xstep Hc
      rw [hx] at hzf hsf hof
      xstep Hc
      rw [if_neg (fun h => absurd ((xeo_jle opc hopc).mp h) (by omega))] at hrip
      iapply hgo f hcfg hrip (by rw [hgpr]) $$ Hc HR HΦ Hs HW H8 H12 HB K
  · rw [show xeoPA opc reg rm mem disp = xeoPO opc reg rm mem disp by simp [xeoPA, ho]]
    unfold xeoK2
    have hgo : ∀ f1 : Regs, Cfg f1 → f1 .RIP = 0x408914#64 → f1 .GPR = f .GPR →
        ⊢ codeAt 0x4088c0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
          xeoK E Φ os s j (bs ++ xeoPO opc reg rm mem disp) -∗
          WP (AExpr.run f1) @ Stuckness.NotStuck; E {{ Φ }} := fun f1 hc1 hr1 hg1 =>
      xeo12_pO hc1 (Or.inl hr1) (by rw [hg1]; exact h4) hj (fun i hi => by rw [hg1]; exact hr i hi)
        h5 hreg h13 hrm h12 hd1 hd2 h14 h15 (by omega)
    ihave K := K $$ H8 H12
    rcases hrip with hrip | hrip
    · xstep Hc
      rw [hx] at hzf hsf hof
      xstep Hc
      rw [if_neg (fun h => ho ((xeo_jg opc hopc).mp h))] at hrip
      iapply hgo f hcfg hrip (by rw [hgpr]) $$ Hc HR HΦ Hs HW HB K
    · xstep Hc
      rw [hx] at hzf hsf hof
      xstep Hc
      rw [if_pos ((xeo_jle opc hopc).mpr (by omega))] at hrip
      iapply hgo f hcfg hrip (by rw [hgpr]) $$ Hc HR HΦ Hs HW HB K

end SafeJIT.X86.Sep
