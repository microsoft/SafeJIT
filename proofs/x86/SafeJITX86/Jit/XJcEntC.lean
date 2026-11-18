import SafeJITX86.Jit.XJcEntB

/-! # The entry of `jit_compile`, part C

The inlined `PUSH`es of the callee-saved registers (`0x40b319` → `0x40b395`): a loop over the
table `{3, 5, 12, 13, 14, 15}` at `0x4139b0`, appending `xjPushB r` for each. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

variable [G : EngineGS]

theorem xje_sx2 (n : Nat) (h : n < 2 ^ 31) : BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  have h0 : ∀ b : BitVec 32, b < 0x80000000#32 → BitVec.signExtend 64 b = BitVec.setWidth 64 b := by
    intro b hb; bv_decide
  rw [h0 _ (by rw [BitVec.lt_def]; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem xje_kz : ∀ k < 6,
    (0x4139c8#64 - BitVec.ofNat 64 (0x4139b0 + 4 * (k + 1)) == 0) = decide (k = 5) := by decide

set_option maxHeartbeats 8000000 in
/-- The room path of the push loop (`0x40b320`): append the byte in `bpl`, then loop or exit. -/
theorem xje_pb {E : CoPset} {Φ : Byte → IP} {f : Regs} {S p b : Addr} {k : Nat} {y : Byte} {w : BitVec 32}
    {code : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40b320#64) (h4 : (f .GPR)[4]! = S) (h14 : (f .GPR)[14]! = p)
    (h13 : (f .GPR)[13]! = BitVec.ofNat 64 (0x4139b0 + 4 * k)) (h15 : (f .GPR)[15]! = 0x4139c8#64)
    (h7 : (f .GPR)[7]! = b) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 code.length)
    (h5 : (f .GPR)[5]!.setWidth 8 = y) (hk : k < 6) (hn : code.length < 4096) :
    ⊢ codeAt 0x40b280#64 xjeCA -∗ ptsN (S + 0x70#64) (.own 1) rwPerm 4 w -∗
      ptsN (S + 0x74#64) (.own 1) rwPerm 4 4096#32 -∗ gbuf b 4096 code -∗
      (∀ f', ⌜Cfg f' ∧ (f' .GPR)[4]! = S ∧ (f' .GPR)[14]! = p ∧ (f' .GPR)[7]! = b ∧
          (f' .GPR)[15]! = 0x4139c8#64 ∧ (k = 5 → f' .RIP = 0x40b395#64) ∧
          (k < 5 → f' .RIP = 0x40b33c#64 ∧ (f' .GPR)[13]! = BitVec.ofNat 64 (0x4139b0 + 4 * (k + 1)) ∧
            (f' .GPR)[3]! = BitVec.ofNat 64 (code.length + 1) ∧ (f' .GPR)[12]!.setWidth 32 = 4096#32)⌝ -∗
        ptsN (S + 0x70#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        ptsN (S + 0x74#64) (.own 1) rwPerm 4 4096#32 -∗ gbuf b 4096 (code ++ [y]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hlen Hcap Bc K
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  generalize hG : f .GPR = G0 at *
  xstep Hc
  have a0 : (f .GPR)[0]! = BitVec.ofNat 64 (code.length + 1) := by
    xjnq; rw [h3]; apply BitVec.eq_of_toNat_eq; simp; omega
  have a3 : (f .GPR)[3]! = BitVec.ofNat 64 code.length := by xjnq; exact h3
  have a4 : (f .GPR)[4]! = S := by xjnq; exact h4
  have a5 : (f .GPR)[5]!.setWidth 8 = y := by xjnq; exact h5
  have a7 : (f .GPR)[7]! = b := by xjnq; exact h7
  have a13 : (f .GPR)[13]! = BitVec.ofNat 64 (0x4139b0 + 4 * k) := by xjnq; exact h13
  have a14 : (f .GPR)[14]! = p := by xjnq; exact h14
  have a15 : (f .GPR)[15]! = 0x4139c8#64 := by xjnq; exact h15
  clear hzf hsf hpf hcf hof hzmm
  generalize hG1 : f .GPR = G1 at *
  clear hgpr
  xstep Hc
  have b0 : (f .GPR)[0]! = BitVec.ofNat 64 (code.length + 1) := by xjnq; exact a0
  have b3 : (f .GPR)[3]! = BitVec.ofNat 64 code.length := by xjnq; exact a3
  have b4 : (f .GPR)[4]! = S := by xjnq; exact a4
  have b5 : (f .GPR)[5]!.setWidth 8 = y := by xjnq; exact a5
  have b7 : (f .GPR)[7]! = b := by xjnq; exact a7
  have b13 : (f .GPR)[13]! = BitVec.ofNat 64 (0x4139b0 + 4 * (k + 1)) := by
    xjnq; rw [a13]; apply BitVec.eq_of_toNat_eq; simp; omega
  have b14 : (f .GPR)[14]! = p := by xjnq; exact a14
  have b15 : (f .GPR)[15]! = 0x4139c8#64 := by xjnq; exact a15
  clear hzf hsf hpf hcf hof hzmm
  generalize hG2 : f .GPR = G2 at *
  clear hgpr
  rw [ptsN_eq_bytes 1 _ vc]
  xstep Hc with Hb writes (bytesOf 1 y)
  all_goals try (rw [b7, b3])
  all_goals try (rw [b5])
  all_goals try (pside)
  have c0 : gpr32 f 0 = BitVec.ofNat 32 (code.length + 1) := by
    unfold gpr32; rw [show (f .GPR)[0]! = BitVec.ofNat 64 (code.length + 1) by (xjeq) <;> exact b0]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [ptsN_eq_bytes 4 (S + 0x70#64) w]
  xstep Hc with Hlen writes (bytesOf 4 (BitVec.ofNat 32 (code.length + 1)))
  all_goals try (rw [b4])
  all_goals try (rw [c0])
  all_goals try (pside)
  have d13 : (f .GPR)[13]! = BitVec.ofNat 64 (0x4139b0 + 4 * (k + 1)) := by (xjeq) <;> exact b13
  have d15 : (f .GPR)[15]! = 0x4139c8#64 := by (xjeq) <;> exact b15
  xstep Hc
  have hz : (G2[15]! - G2[13]! == 0) = decide (k = 5) := by rw [b15, b13]; exact xje_kz k hk
  have e4 : (f .GPR)[4]! = S := by rw [hgpr]; exact b4
  have e7 : (f .GPR)[7]! = b := by rw [hgpr]; exact b7
  have e14 : (f .GPR)[14]! = p := by rw [hgpr]; exact b14
  have e15 : (f .GPR)[15]! = 0x4139c8#64 := by rw [hgpr]; exact b15
  have e13 : (f .GPR)[13]! = BitVec.ofNat 64 (0x4139b0 + 4 * (k + 1)) := by rw [hgpr]; exact b13
  have e0 : (f .GPR)[0]! = BitVec.ofNat 64 (code.length + 1) := by rw [hgpr]; exact b0
  rw [hz] at hzf
  clear hsf hpf hcf hof hzmm
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ %y Hb
  rw [← xp_byte code y]
  xstep Hc
  have g4 : (f .GPR)[4]! = S := by rw [hgpr]; exact b4
  have g7 : (f .GPR)[7]! = b := by rw [hgpr]; exact b7
  have g14 : (f .GPR)[14]! = p := by rw [hgpr]; exact b14
  have g15 : (f .GPR)[15]! = 0x4139c8#64 := by rw [hgpr]; exact b15
  have g13 : (f .GPR)[13]! = BitVec.ofNat 64 (0x4139b0 + 4 * (k + 1)) := by rw [hgpr]; exact b13
  have g0 : (f .GPR)[0]! = BitVec.ofNat 64 (code.length + 1) := by rw [hgpr]; exact b0
  by_cases hk5 : k = 5
  · rw [if_pos (by simp [hk5])] at hrip
    iapply K $$ %f %⟨hcfg, g4, g14, g7, g15, fun _ => hrip, fun h => absurd hk5 (by omega)⟩ Hlen Hcap Bc
  · rw [if_neg (by simp [hk5])] at hrip
    clear hzf hz
    generalize hG3 : f .GPR = G3 at *
    clear hgpr
    rw [ptsN_eq_bytes 4 (S + 0x74#64) 4096#32]
    xstep Hc with Hcap (v := 4096#32)
    all_goals try (rw [g4]; pside)
    have i0 : (f .GPR)[0]! = BitVec.ofNat 64 (code.length + 1) := by xjnq; exact g0
    have i12 : (f .GPR)[12]!.setWidth 32 = 4096#32 := by xjnq
    have j0 : gpr32 f 0 = BitVec.ofNat 32 (code.length + 1) := by
      unfold gpr32; rw [i0]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    xstep Hc
    iapply K $$ %f %⟨hcfg, by xjnq; exact g4, by xjnq; exact g14, by xjnq; exact g7, by xjnq; exact g15,
      fun h => absurd h hk5, fun _ => ⟨hrip, by xjnq; exact g13,
        by xjnq; rw [j0]; exact xje_sx2 _ (by omega), by xjnq⟩⟩ Hlen Hcap Bc

