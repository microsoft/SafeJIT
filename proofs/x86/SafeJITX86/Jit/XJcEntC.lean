import SafeJITX86.Jit.XJcEntB

/-! # The entry of `jit_compile`, part C

The inlined `PUSH`es of the callee-saved registers (`0x40e819` → `0x40e895`): a loop over the
table `{3, 5, 12, 13, 14, 15}` at `0x419bd0`, appending `xjPushB r` for each. -/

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
    (0x419be8#64 - BitVec.ofNat 64 (0x419bd0 + 4 * (k + 1)) == 0) = decide (k = 5) := by decide

set_option maxHeartbeats 8000000 in
/-- The room path of the push loop (`0x40e820`): append the byte in `bpl`, then loop or exit. -/
theorem xje_pb {E : CoPset} {Φ : Byte → IP} {f : Regs} {S p b : Addr} {k : Nat} {y : Byte} {w : BitVec 32}
    {code : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40e820#64) (h4 : (f .GPR)[4]! = S) (h14 : (f .GPR)[14]! = p)
    (h13 : (f .GPR)[13]! = BitVec.ofNat 64 (0x419bd0 + 4 * k)) (h15 : (f .GPR)[15]! = 0x419be8#64)
    (h7 : (f .GPR)[7]! = b) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 code.length)
    (h5 : (f .GPR)[5]!.setWidth 8 = y) (hk : k < 6) (hn : code.length < 4096) :
    ⊢ codeAt 0x40e780#64 xjeCA -∗ ptsN (S + 0x70#64) (.own 1) rwPerm 4 w -∗
      ptsN (S + 0x74#64) (.own 1) rwPerm 4 4096#32 -∗ gbuf b 4096 code -∗
      (∀ f', ⌜Cfg f' ∧ (f' .GPR)[4]! = S ∧ (f' .GPR)[14]! = p ∧ (f' .GPR)[7]! = b ∧
          (f' .GPR)[15]! = 0x419be8#64 ∧ (k = 5 → f' .RIP = 0x40e895#64) ∧
          (k < 5 → f' .RIP = 0x40e83c#64 ∧ (f' .GPR)[13]! = BitVec.ofNat 64 (0x419bd0 + 4 * (k + 1)) ∧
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
  have a13 : (f .GPR)[13]! = BitVec.ofNat 64 (0x419bd0 + 4 * k) := by xjnq; exact h13
  have a14 : (f .GPR)[14]! = p := by xjnq; exact h14
  have a15 : (f .GPR)[15]! = 0x419be8#64 := by xjnq; exact h15
  clear hzf hsf hpf hcf hof hzmm
  generalize hG1 : f .GPR = G1 at *
  clear hgpr
  xstep Hc
  have b0 : (f .GPR)[0]! = BitVec.ofNat 64 (code.length + 1) := by xjnq; exact a0
  have b3 : (f .GPR)[3]! = BitVec.ofNat 64 code.length := by xjnq; exact a3
  have b4 : (f .GPR)[4]! = S := by xjnq; exact a4
  have b5 : (f .GPR)[5]!.setWidth 8 = y := by xjnq; exact a5
  have b7 : (f .GPR)[7]! = b := by xjnq; exact a7
  have b13 : (f .GPR)[13]! = BitVec.ofNat 64 (0x419bd0 + 4 * (k + 1)) := by
    xjnq; rw [a13]; apply BitVec.eq_of_toNat_eq; simp; omega
  have b14 : (f .GPR)[14]! = p := by xjnq; exact a14
  have b15 : (f .GPR)[15]! = 0x419be8#64 := by xjnq; exact a15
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
  have d13 : (f .GPR)[13]! = BitVec.ofNat 64 (0x419bd0 + 4 * (k + 1)) := by (xjeq) <;> exact b13
  have d15 : (f .GPR)[15]! = 0x419be8#64 := by (xjeq) <;> exact b15
  xstep Hc
  have hz : (G2[15]! - G2[13]! == 0) = decide (k = 5) := by rw [b15, b13]; exact xje_kz k hk
  have e4 : (f .GPR)[4]! = S := by rw [hgpr]; exact b4
  have e7 : (f .GPR)[7]! = b := by rw [hgpr]; exact b7
  have e14 : (f .GPR)[14]! = p := by rw [hgpr]; exact b14
  have e15 : (f .GPR)[15]! = 0x419be8#64 := by rw [hgpr]; exact b15
  have e13 : (f .GPR)[13]! = BitVec.ofNat 64 (0x419bd0 + 4 * (k + 1)) := by rw [hgpr]; exact b13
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
  have g15 : (f .GPR)[15]! = 0x419be8#64 := by rw [hgpr]; exact b15
  have g13 : (f .GPR)[13]! = BitVec.ofNat 64 (0x419bd0 + 4 * (k + 1)) := by rw [hgpr]; exact b13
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


theorem xje_jg : ∀ r < 16,
    (BitVec.ofBool (BitVec.ofNat 32 r - 7#32 == 0) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 r - 7#32).msb = BitVec.ofBool ((BitVec.ofNat 32 r).ssubOverflow 7#32))
    ↔ 8 ≤ r := by decide

theorem xje_and7 : ∀ r < 16,
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 r &&& 7#32)) = BitVec.ofNat 32 (r % 8) := by decide

theorem xje_or50 : ∀ t < 8,
    BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 t ||| 80#32)) = BitVec.ofNat 8 (0x50 ||| t) := by decide

set_option maxHeartbeats 8000000 in
/-- `0x40e845`: `bpl := 0x50 | r & 7`, the room test (taken), then `xje_pb`. -/
theorem xje_p345 {E : CoPset} {Φ : Byte → IP} {f : Regs} {S p b : Addr} {k r : Nat} {w : BitVec 32}
    {code : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40e845#64) (h4 : (f .GPR)[4]! = S) (h14 : (f .GPR)[14]! = p)
    (h13 : (f .GPR)[13]! = BitVec.ofNat 64 (0x419bd0 + 4 * k)) (h15 : (f .GPR)[15]! = 0x419be8#64)
    (h7 : (f .GPR)[7]! = b) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 code.length)
    (h12 : (f .GPR)[12]!.setWidth 32 = 4096#32)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 r) (hr : r < 16) (hk : k < 6) (hn : code.length < 4095) :
    ⊢ codeAt 0x40e780#64 xjeCA -∗ ptsN (S + 0x70#64) (.own 1) rwPerm 4 w -∗
      ptsN (S + 0x74#64) (.own 1) rwPerm 4 4096#32 -∗ gbuf b 4096 code -∗
      (∀ f', ⌜Cfg f' ∧ (f' .GPR)[4]! = S ∧ (f' .GPR)[14]! = p ∧ (f' .GPR)[7]! = b ∧
          (f' .GPR)[15]! = 0x419be8#64 ∧ (k = 5 → f' .RIP = 0x40e895#64) ∧
          (k < 5 → f' .RIP = 0x40e83c#64 ∧ (f' .GPR)[13]! = BitVec.ofNat 64 (0x419bd0 + 4 * (k + 1)) ∧
            (f' .GPR)[3]! = BitVec.ofNat 64 (code.length + 1) ∧ (f' .GPR)[12]!.setWidth 32 = 4096#32)⌝ -∗
        ptsN (S + 0x70#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        ptsN (S + 0x74#64) (.own 1) rwPerm 4 4096#32 -∗
        gbuf b 4096 (code ++ [BitVec.ofNat 8 (0x50 ||| r % 8)]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hlen Hcap Bc K
  have q5 : gpr32 f 5 = BitVec.ofNat 32 r := by unfold gpr32; exact h5
  generalize hG : f .GPR = G0 at *
  xstep Hc
  have q5' : gpr32 f 5 = BitVec.ofNat 32 (r % 8) := by
    unfold gpr32; xjnq; rw [q5]; exact xje_and7 r hr
  have a3 : (f .GPR)[3]! = BitVec.ofNat 64 code.length := by xjnq; exact h3
  have a4 : (f .GPR)[4]! = S := by xjnq; exact h4
  have a7 : (f .GPR)[7]! = b := by xjnq; exact h7
  have a12 : (f .GPR)[12]!.setWidth 32 = 4096#32 := by xjnq; exact h12
  have a13 : (f .GPR)[13]! = BitVec.ofNat 64 (0x419bd0 + 4 * k) := by xjnq; exact h13
  have a14 : (f .GPR)[14]! = p := by xjnq; exact h14
  have a15 : (f .GPR)[15]! = 0x419be8#64 := by xjnq; exact h15
  clear hzf hsf hpf hcf hof hzmm
  generalize hG1 : f .GPR = G1 at *
  clear hgpr
  xstep Hc
  have b5 : (f .GPR)[5]!.setWidth 8 = BitVec.ofNat 8 (0x50 ||| r % 8) := by
    xjnq; rw [q5']; exact xje_or50 _ (Nat.mod_lt _ (by omega))
  have b3 : (f .GPR)[3]! = BitVec.ofNat 64 code.length := by xjnq; exact a3
  have b4 : (f .GPR)[4]! = S := by xjnq; exact a4
  have b7 : (f .GPR)[7]! = b := by xjnq; exact a7
  have b12 : (f .GPR)[12]!.setWidth 32 = 4096#32 := by xjnq; exact a12
  have b13 : (f .GPR)[13]! = BitVec.ofNat 64 (0x419bd0 + 4 * k) := by xjnq; exact a13
  have b14 : (f .GPR)[14]! = p := by xjnq; exact a14
  have b15 : (f .GPR)[15]! = 0x419be8#64 := by xjnq; exact a15
  have t3 : gpr32 f 3 = BitVec.ofNat 32 code.length := by
    unfold gpr32; rw [b3]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have t12 : gpr32 f 12 = 4096#32 := by unfold gpr32; exact b12
  clear hzf hsf hpf hcf hof hzmm
  generalize hG2 : f .GPR = G2 at *
  clear hgpr
  xstep Hc
  rw [t3, t12, show (BitVec.ofNat 32 code.length - 4096#32 == 0) = false by
    rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega] at hzf
  xstep Hc
  rw [if_pos (by decide)] at hrip
  iapply xje_pb (E := E) (Φ := Φ) (k := k) (S := S) (p := p) (b := b) (code := code)
    (y := BitVec.ofNat 8 (0x50 ||| r % 8)) hcfg hrip (by rw [hgpr]; exact b4) (by rw [hgpr]; exact b14)
    (by rw [hgpr]; exact b13) (by rw [hgpr]; exact b15) (by rw [hgpr]; exact b7) (by rw [hgpr]; exact b3)
    (by rw [hgpr]; exact b5) hk (by omega) $$ Hc Hlen Hcap Bc
  iintro %f' %hf Hlen Hcap Bc
  iapply K $$ %f' %hf Hlen Hcap Bc

set_option maxHeartbeats 8000000 in
/-- The push loop's head (`0x40e83c`) for a register `r < 8`. -/
theorem xje_plo {E : CoPset} {Φ : Byte → IP} {f : Regs} {S p b : Addr} {k r : Nat} {w : BitVec 32}
    {pm : Perm} {code : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40e83c#64) (h4 : (f .GPR)[4]! = S) (h14 : (f .GPR)[14]! = p)
    (h13 : (f .GPR)[13]! = BitVec.ofNat 64 (0x419bd0 + 4 * k)) (h15 : (f .GPR)[15]! = 0x419be8#64)
    (h7 : (f .GPR)[7]! = b) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 code.length)
    (h12 : (f .GPR)[12]!.setWidth 32 = 4096#32) (hpm : pm.r = true)
    (hr : r < 8) (hk : k < 6) (hn : code.length < 4095) :
    ⊢ codeAt 0x40e780#64 xjeCA -∗ ptsN (BitVec.ofNat 64 (0x419bd0 + 4 * k)) .discard pm 4 (BitVec.ofNat 32 r) -∗
      ptsN (S + 0x70#64) (.own 1) rwPerm 4 w -∗
      ptsN (S + 0x74#64) (.own 1) rwPerm 4 4096#32 -∗ gbuf b 4096 code -∗
      (∀ f', ⌜Cfg f' ∧ (f' .GPR)[4]! = S ∧ (f' .GPR)[14]! = p ∧ (f' .GPR)[7]! = b ∧
          (f' .GPR)[15]! = 0x419be8#64 ∧ (k = 5 → f' .RIP = 0x40e895#64) ∧
          (k < 5 → f' .RIP = 0x40e83c#64 ∧ (f' .GPR)[13]! = BitVec.ofNat 64 (0x419bd0 + 4 * (k + 1)) ∧
            (f' .GPR)[3]! = BitVec.ofNat 64 (code ++ Jit.xjPushB r).length ∧
            (f' .GPR)[12]!.setWidth 32 = 4096#32)⌝ -∗
        ptsN (S + 0x70#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code ++ Jit.xjPushB r).length) -∗
        ptsN (S + 0x74#64) (.own 1) rwPerm 4 4096#32 -∗
        gbuf b 4096 (code ++ Jit.xjPushB r) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Ht Hlen Hcap Bc K
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 4 _ (BitVec.ofNat 32 r)]
  xstep Hc with Ht (v := BitVec.ofNat 32 r)
  all_goals try (rw [h13]; pside)
  all_goals try (rw [h13]; simpa using hdat.readable hfit hpm (off := 0) (by simp))
  all_goals try (rw [h13, BitVec.add_zero]; exact hdat.loadW hfit)
  have q5 : gpr32 f 5 = BitVec.ofNat 32 r := by
    unfold gpr32; xjnq; generalize BitVec.ofNat 32 r = x; bv_decide
  have a5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 r := q5
  have a3 : (f .GPR)[3]! = BitVec.ofNat 64 code.length := by xjnq; exact h3
  have a4 : (f .GPR)[4]! = S := by xjnq; exact h4
  have a7 : (f .GPR)[7]! = b := by xjnq; exact h7
  have a12 : (f .GPR)[12]!.setWidth 32 = 4096#32 := by xjnq; exact h12
  have a13 : (f .GPR)[13]! = BitVec.ofNat 64 (0x419bd0 + 4 * k) := by xjnq; exact h13
  have a14 : (f .GPR)[14]! = p := by xjnq; exact h14
  have a15 : (f .GPR)[15]! = 0x419be8#64 := by xjnq; exact h15
  clear hzf hsf hpf hcf hof hzmm
  generalize hG1 : f .GPR = G1 at *
  clear hgpr
  xstep Hc
  xstep Hc
  rw [q5] at hrip
  rw [if_neg (by rw [xje_jg r (by omega)]; omega)] at hrip
  have h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 r := by rw [hgpr]; exact a5
  iapply xje_p345 (E := E) (Φ := Φ) (k := k) (r := r) (S := S) (p := p) (b := b) (code := code) hcfg hrip
    (by rw [hgpr]; exact a4) (by rw [hgpr]; exact a14) (by rw [hgpr]; exact a13) (by rw [hgpr]; exact a15)
    (by rw [hgpr]; exact a7) (by rw [hgpr]; exact a3) (by rw [hgpr]; exact a12) h5 (by omega) hk hn
    $$ Hc Hlen Hcap Bc
  iintro %f' %hf Hlen Hcap Bc
  rw [show Jit.xjPushB r = [BitVec.ofNat 8 (0x50 ||| r % 8)] by
    simp only [Jit.xjPushB, if_neg (show ¬ r ≥ 8 by omega)]; rfl]
  simp only [List.length_append, List.length_singleton]
  iapply K $$ %f' %hf Hlen Hcap Bc

set_option maxHeartbeats 8000000 in
/-- The push loop's head (`0x40e83c`) for a register `8 ≤ r < 16`: the `REX.B` prefix, then `xje_p345`. -/
theorem xje_phi {E : CoPset} {Φ : Byte → IP} {f : Regs} {S p b : Addr} {k r : Nat} {w : BitVec 32}
    {pm : Perm} {code : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40e83c#64) (h4 : (f .GPR)[4]! = S) (h14 : (f .GPR)[14]! = p)
    (h13 : (f .GPR)[13]! = BitVec.ofNat 64 (0x419bd0 + 4 * k)) (h15 : (f .GPR)[15]! = 0x419be8#64)
    (h7 : (f .GPR)[7]! = b) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 code.length)
    (h12 : (f .GPR)[12]!.setWidth 32 = 4096#32) (hpm : pm.r = true)
    (hr : 8 ≤ r) (hr' : r < 16) (hk : k < 6) (hn : code.length < 4094) :
    ⊢ codeAt 0x40e780#64 xjeCA -∗ ptsN (BitVec.ofNat 64 (0x419bd0 + 4 * k)) .discard pm 4 (BitVec.ofNat 32 r) -∗
      ptsN (S + 0x70#64) (.own 1) rwPerm 4 w -∗
      ptsN (S + 0x74#64) (.own 1) rwPerm 4 4096#32 -∗ gbuf b 4096 code -∗
      (∀ f', ⌜Cfg f' ∧ (f' .GPR)[4]! = S ∧ (f' .GPR)[14]! = p ∧ (f' .GPR)[7]! = b ∧
          (f' .GPR)[15]! = 0x419be8#64 ∧ (k = 5 → f' .RIP = 0x40e895#64) ∧
          (k < 5 → f' .RIP = 0x40e83c#64 ∧ (f' .GPR)[13]! = BitVec.ofNat 64 (0x419bd0 + 4 * (k + 1)) ∧
            (f' .GPR)[3]! = BitVec.ofNat 64 (code ++ Jit.xjPushB r).length ∧
            (f' .GPR)[12]!.setWidth 32 = 4096#32)⌝ -∗
        ptsN (S + 0x70#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code ++ Jit.xjPushB r).length) -∗
        ptsN (S + 0x74#64) (.own 1) rwPerm 4 4096#32 -∗
        gbuf b 4096 (code ++ Jit.xjPushB r) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Ht Hlen Hcap Bc K
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 4 _ (BitVec.ofNat 32 r)]
  xstep Hc with Ht (v := BitVec.ofNat 32 r)
  all_goals try (rw [h13]; pside)
  all_goals try (rw [h13]; simpa using hdat.readable hfit hpm (off := 0) (by simp))
  all_goals try (rw [h13, BitVec.add_zero]; exact hdat.loadW hfit)
  have q5 : gpr32 f 5 = BitVec.ofNat 32 r := by
    unfold gpr32; xjnq; generalize BitVec.ofNat 32 r = x; bv_decide
  have a5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 r := q5
  have a3 : (f .GPR)[3]! = BitVec.ofNat 64 code.length := by xjnq; exact h3
  have a4 : (f .GPR)[4]! = S := by xjnq; exact h4
  have a7 : (f .GPR)[7]! = b := by xjnq; exact h7
  have a12 : (f .GPR)[12]!.setWidth 32 = 4096#32 := by xjnq; exact h12
  have a13 : (f .GPR)[13]! = BitVec.ofNat 64 (0x419bd0 + 4 * k) := by xjnq; exact h13
  have a14 : (f .GPR)[14]! = p := by xjnq; exact h14
  have a15 : (f .GPR)[15]! = 0x419be8#64 := by xjnq; exact h15
  clear hzf hsf hpf hcf hof hzmm
  generalize hG1 : f .GPR = G1 at *
  clear hgpr
  xstep Hc
  xstep Hc
  rw [q5] at hrip
  rw [if_pos (by rw [xje_jg r (by omega)]; omega)] at hrip
  have t3 : gpr32 f 3 = BitVec.ofNat 32 code.length := by
    unfold gpr32; rw [hgpr, a3]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have t12 : gpr32 f 12 = 4096#32 := by unfold gpr32; rw [hgpr]; exact a12
  clear hzf hsf hpf hcf hof hzmm
  xstep Hc
  rw [t3, t12, show (BitVec.ofNat 32 code.length - 4096#32 == 0) = false by
    rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega] at hzf
  xstep Hc
  rw [if_neg (by decide)] at hrip
  clear hzf hsf hpf hcf hof hzmm
  xstep Hc
  have c0 : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (code.length + 1) := by
    xjnq; rw [a3]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add]; omega
  have c3 : (f .GPR)[3]! = BitVec.ofNat 64 code.length := by xjnq; exact a3
  have c4 : (f .GPR)[4]! = S := by xjnq; exact a4
  have c5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 r := by xjnq; exact a5
  have c7 : (f .GPR)[7]! = b := by xjnq; exact a7
  have c12 : (f .GPR)[12]!.setWidth 32 = 4096#32 := by xjnq; exact a12
  have c13 : (f .GPR)[13]! = BitVec.ofNat 64 (0x419bd0 + 4 * k) := by xjnq; exact a13
  have c14 : (f .GPR)[14]! = p := by xjnq; exact a14
  have c15 : (f .GPR)[15]! = 0x419be8#64 := by xjnq; exact a15
  clear hzf hsf hpf hcf hof hzmm
  generalize hG2 : f .GPR = G2 at *
  clear hgpr
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  rw [ptsN_eq_bytes 1 _ vc]
  xstep Hc with Hb writes (bytesOf 1 (0x41#8 : BitVec 8))
  all_goals try (rw [c7, c3])
  all_goals try (pside)
  have d0 : gpr32 f 0 = BitVec.ofNat 32 (code.length + 1) := by unfold gpr32; rw [hgpr]; exact c0
  rw [ptsN_eq_bytes 4 (S + 0x70#64) w]
  xstep Hc with Hlen writes (bytesOf 4 (BitVec.ofNat 32 (code.length + 1)))
  all_goals try (rw [c4])
  all_goals try (rw [d0])
  all_goals try (pside)
  have d0' : gpr32 f 0 = BitVec.ofNat 32 (code.length + 1) := by unfold gpr32; rw [hgpr]; exact c0
  xstep Hc
  xstep Hc
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ %(0x41#8) Hb
  rw [← xp_byte code]
  iapply xje_p345 (E := E) (Φ := Φ) (k := k) (r := r) (S := S) (p := p) (b := b) (code := code ++ [0x41#8])
    hcfg hrip (by xjnq; exact c4) (by xjnq; exact c14) (by xjnq; exact c13) (by xjnq; exact c15)
    (by xjnq; exact c7) (by xjnq; rw [d0']; simp only [List.length_append, List.length_singleton]; exact xje_sx2 _ (by omega))
    (by xjnq; exact c12) (by xjnq; exact c5) hr' hk (by simp; omega)
    $$ Hc Hlen Hcap Bc
  iintro %f' %hf Hlen Hcap Bc
  simp only [List.length_append, List.length_singleton, List.append_assoc] at hf ⊢
  rw [show Jit.xjPushB r = [0x41#8, BitVec.ofNat 8 (0x50 ||| r % 8)] by
    simp only [Jit.xjPushB, if_pos (show r ≥ 8 from hr)]; rfl]
  simp only [List.length_append, List.length_cons, List.length_nil, List.singleton_append]
  iapply K $$ %f' %hf Hlen Hcap Bc

section grow
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- The first iteration of the push loop (`0x40e819`): the buffer is `NULL`, so it is allocated
(`xrealloc(NULL, 4096)`), then `PUSH rbx` is appended. -/
theorem xje_pfirst {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {S p : Addr} {pm : Perm}
    {v1 : BitVec 64} {v2 v3 : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40e819#64) (h4 : (f .GPR)[4]! = S) (h14 : (f .GPR)[14]! = p)
    (h13 : (f .GPR)[13]! = 0x419bd0#64) (h15 : (f .GPR)[15]! = 0x419be8#64)
    (h3 : (f .GPR)[3]! = 0#64) (h12 : (f .GPR)[12]! = 0#64) (hS : S.toNat % 16 = 0) (hS2 : 2056 ≤ S.toNat)
    (hS3 : S.toNat + 0x1c8 < 2 ^ 47) :
    ⊢ codeAt 0x40e780#64 xjeCA -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 152#64) 19 -∗ xjOs os -∗
      ptsN 0x419bd0#64 .discard pm 4 3#32 -∗
      ptsN (S + 0x68#64) (.own 1) rwPerm 8 v1 -∗ ptsN (S + 0x70#64) (.own 1) rwPerm 4 v2 -∗
      ptsN (S + 0x74#64) (.own 1) rwPerm 4 v3 -∗
      (∀ f' b, ⌜Cfg f' ∧ f' .RIP = 0x40e83c#64 ∧ (f' .GPR)[4]! = S ∧ (f' .GPR)[14]! = p ∧
          (f' .GPR)[7]! = b ∧ (f' .GPR)[15]! = 0x419be8#64 ∧ (f' .GPR)[13]! = 0x419bd4#64 ∧
          (f' .GPR)[3]! = 1#64 ∧ (f' .GPR)[12]!.setWidth 32 = 4096#32⌝ -∗
        slots (S - 152#64) 19 -∗ xjOs os -∗ ptsN (S + 0x68#64) (.own 1) rwPerm 8 b -∗
        ptsN (S + 0x70#64) (.own 1) rwPerm 4 1#32 -∗ ptsN (S + 0x74#64) (.own 1) rwPerm 4 4096#32 -∗
        gbuf b 4096 [0x53#8] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs Hos #Ht P68 P70 P74 K
  ihave %hpm := rtCtx_pm $$ HR
  generalize hG : f .GPR = G0 at *
  xstep Hc
  have a3 : (f .GPR)[3]! = 0#64 := by xjnq; exact h3
  have a4 : (f .GPR)[4]! = S := by xjnq; exact h4
  have a7 : (f .GPR)[7]! = 0#64 := by xjnq
  have a12 : (f .GPR)[12]! = 0#64 := by xjnq; exact h12
  have a13 : (f .GPR)[13]! = 0x419bd0#64 := by xjnq; exact h13
  have a14 : (f .GPR)[14]! = p := by xjnq; exact h14
  have a15 : (f .GPR)[15]! = 0x419be8#64 := by xjnq; exact h15
  clear hzf hsf hpf hcf hof hzmm
  generalize hG1 : f .GPR = G1 at *
  clear hgpr
  xstep Hc
  rw [ptsN_eq_bytes 4 _ 3#32]
  xstep Hc with Ht (v := 3#32)
  all_goals try (rw [a13]; pside)
  all_goals try (rw [a13]; simpa using hdat.readable hfit hpm (off := 0) (by simp))
  have q5 : (f .GPR)[5]!.setWidth 32 = 3#32 := by xjnq
  have b3 : (f .GPR)[3]! = 0#64 := by xjnq; exact a3
  have b4 : (f .GPR)[4]! = S := by xjnq; exact a4
  have b7 : (f .GPR)[7]! = 0#64 := by xjnq; exact a7
  have b12 : (f .GPR)[12]! = 0#64 := by xjnq; exact a12
  have b13 : (f .GPR)[13]! = 0x419bd0#64 := by xjnq; exact a13
  have b14 : (f .GPR)[14]! = p := by xjnq; exact a14
  have b15 : (f .GPR)[15]! = 0x419be8#64 := by xjnq; exact a15
  clear hzf hsf hpf hcf hof hzmm
  generalize hG2 : f .GPR = G2 at *
  clear hgpr
  have q5x : gpr32 f 5 = 3#32 := by unfold gpr32; rw [hG2]; exact q5
  xstep Hc
  xstep Hc
  rw [q5x, if_neg (by decide)] at hrip
  clear hzf hsf hpf hcf hof hzmm
  have q5b : gpr32 f 5 = 3#32 := by unfold gpr32; rw [hgpr]; exact q5
  xstep Hc
  have q5' : (f .GPR)[5]!.setWidth 32 = 3#32 := by xjnq; rw [q5b]; decide
  have c3 : (f .GPR)[3]! = 0#64 := by xjnq; exact b3
  have c4 : (f .GPR)[4]! = S := by xjnq; exact b4
  have c7 : (f .GPR)[7]! = 0#64 := by xjnq; exact b7
  have c12 : (f .GPR)[12]! = 0#64 := by xjnq; exact b12
  have c13 : (f .GPR)[13]! = 0x419bd0#64 := by xjnq; exact b13
  have c14 : (f .GPR)[14]! = p := by xjnq; exact b14
  have c15 : (f .GPR)[15]! = 0x419be8#64 := by xjnq; exact b15
  clear hzf hsf hpf hcf hof hzmm
  generalize hG3 : f .GPR = G3 at *
  clear hgpr
  have q5c : gpr32 f 5 = 3#32 := by unfold gpr32; rw [hG3]; exact q5'
  xstep Hc
  have c5 : (f .GPR)[5]!.setWidth 8 = 0x53#8 := by xjnq; rw [q5c]; decide
  have d3 : (f .GPR)[3]! = 0#64 := by xjnq; exact c3
  have d4 : (f .GPR)[4]! = S := by xjnq; exact c4
  have d7 : (f .GPR)[7]! = 0#64 := by xjnq; exact c7
  have d12 : (f .GPR)[12]! = 0#64 := by xjnq; exact c12
  have d13 : (f .GPR)[13]! = 0x419bd0#64 := by xjnq; exact c13
  have d14 : (f .GPR)[14]! = p := by xjnq; exact c14
  have d15 : (f .GPR)[15]! = 0x419be8#64 := by xjnq; exact c15
  have t3 : gpr32 f 3 = 0#32 := by unfold gpr32; rw [d3]; rfl
  have t12 : gpr32 f 12 = 0#32 := by unfold gpr32; rw [d12]; rfl
  clear hzf hsf hpf hcf hof hzmm
  generalize hG4 : f .GPR = G4 at *
  clear hgpr
  xstep Hc
  rw [t3, t12] at hzf
  xstep Hc
  rw [if_neg (by decide)] at hrip
  clear hzf hsf hpf hcf hof hzmm
  have t3' : gpr32 f 3 = 0#32 := by unfold gpr32; rw [hgpr, d3]; rfl
  xstep Hc
  rw [t3'] at hzf
  xstep Hc
  rw [if_pos (by decide)] at hrip
  clear hzf hsf hpf hcf hof hzmm
  xstep Hc
  xstep Hc
  xstep Hc
  have e0 : gpr32 f 0 = 4096#32 := by unfold gpr32; rw [hgpr]; xjns; rfl
  rw [ptsN_eq_bytes 4 (S + 0x74#64) v3]
  xstep Hc with P74 writes (bytesOf 4 4096#32)
  all_goals try (rw [show G4[4]! = S from d4])
  all_goals try (rw [e0])
  all_goals try (pside)
  ihave P74 := ptsN_of_bytes $$ P74
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := S - 8#64) 18 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 8 (S - 8#64) w1]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40e863#64 := ⟨_, rfl⟩
  have e4 : (f .GPR)[4]! = S := by rw [hgpr]; xjns; exact d4
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [show G4[4]! - 8 = S - 8#64 by rw [d4]; rfl])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = S - 8#64 := by rw [hgpr]; xjns; rw [d4]; try rfl
  have h7c : (f .GPR)[7]! = 0#64 := by rw [hgpr]; xjns; exact d7
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 4096 := by rw [hgpr]; xjns
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G4[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (try xjns)
  ihave Bn := gbuf_nil0' (a := (f .GPR)[7]!) (n := 0) (l := []) h7c rfl rfl
  have M := xp_xrealloc_os (os := os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (cap := 0) (n := 4096) (bs := []) hcfg (by rw [hrip]; try rfl) rfl h6c (by simp) (by omega) (by omega)
  rw [h4c, show S - 8#64 - 144 = S - 152#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs Hos Bn H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, Hos, Bc⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  ihave Hs := slots_cat 18 1 (by bv_omega) $$ Hs H0
  clear hgpr hcfg hrip
  generalize hG5 : f2 .GPR = G5 at *
  have g3 : G5[3]! = 0#64 := by rw [hk2 3 (by decide), hk1 3 (by decide), d3]
  have g5 : G5[5]!.setWidth 8 = 0x53#8 := by rw [hk2 5 (by decide), hk1 5 (by decide), c5]
  have g12 : G5[12]! = 0#64 := by rw [hk2 12 (by decide), hk1 12 (by decide), d12]
  have g13 : G5[13]! = 0x419bd0#64 := by rw [hk2 13 (by decide), hk1 13 (by decide), d13]
  have g14 : G5[14]! = p := by rw [hk2 14 (by decide), hk1 14 (by decide), d14]
  have g15 : G5[15]! = 0x419be8#64 := by rw [hk2 15 (by decide), hk1 15 (by decide), d15]
  have g4 : G5[4]! = S := by rw [h42]; bv_omega
  clear hk1 hk2 h42
  obtain ⟨b, hb⟩ : ∃ v : BitVec 64, v = G5[0]! := ⟨_, rfl⟩
  rw [ptsN_eq_bytes 8 (S + 0x68#64) v1]
  xstep Hc with P68 writes (bytesOf 8 b)
  all_goals try (rw [g4])
  all_goals try (subst hb; mside)
  ihave P68 := ptsN_of_bytes $$ P68
  xstep Hc
  xstep Hc
  subst hb
  iapply xje_pb (E := E) (Φ := Φ) (k := 0) (S := S) (p := p) (b := G5[0]!) (code := []) (y := 0x53#8) hcfg hrip
    (by xjnq; exact g4) (by xjnq; exact g14) (by xjnq; exact g13) (by xjnq; exact g15)
    (by xjnq <;> first | rfl | simp) (by xjnq; exact g3) (by xjnq; exact g5) (by omega) (by simp) $$ Hc P70 P74 Bc
  rw [List.nil_append]
  iintro %f' %⟨hc', h4', h14', h7', h15', -, hlt⟩ P70 P74 Bc
  obtain ⟨hr', h13', h3', h12'⟩ := hlt (by omega)
  iapply K $$ %f' %(G5[0]!) %⟨hc', hr', h4', h14', h7', h15', h13', h3', h12'⟩ Hs Hos P68 P70 P74 Bc

theorem xje_tq {pm : Perm} {a : Addr} {r : Nat} (h : RoHas a (bytesOf 4 (BitVec.ofNat 32 r))) :
    rtCtx pm ⊢ ptsN a .discard pm 4 (BitVec.ofNat 32 r) := by
  rw [ptsN_eq_bytes]; exact rtCtx_ro.trans (roImg_bytes h)

/-- The bytes of the inlined `PUSH`es. -/
abbrev xjePB : List Byte := (Jit.savedRegs.map Jit.xjPushB).flatten

set_option maxHeartbeats 16000000 in
/-- The whole `PUSH` loop, `0x40e819` → `0x40e895`: a fresh 4096-byte buffer holding `xjePB`. -/
theorem xje_push {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {S p : Addr} {pm : Perm}
    {v1 : BitVec 64} {v2 v3 : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40e819#64) (h4 : (f .GPR)[4]! = S) (h14 : (f .GPR)[14]! = p)
    (h13 : (f .GPR)[13]! = 0x419bd0#64) (h15 : (f .GPR)[15]! = 0x419be8#64)
    (h3 : (f .GPR)[3]! = 0#64) (h12 : (f .GPR)[12]! = 0#64) (hS : S.toNat % 16 = 0) (hS2 : 2056 ≤ S.toNat)
    (hS3 : S.toNat + 0x1c8 < 2 ^ 47) :
    ⊢ codeAt 0x40e780#64 xjeCA -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 152#64) 19 -∗ xjOs os -∗
      ptsN (S + 0x68#64) (.own 1) rwPerm 8 v1 -∗ ptsN (S + 0x70#64) (.own 1) rwPerm 4 v2 -∗
      ptsN (S + 0x74#64) (.own 1) rwPerm 4 v3 -∗
      (∀ f' b, ⌜Cfg f' ∧ f' .RIP = 0x40e895#64 ∧ (f' .GPR)[4]! = S ∧ (f' .GPR)[14]! = p⌝ -∗
        slots (S - 152#64) 19 -∗ xjOs os -∗ ptsN (S + 0x68#64) (.own 1) rwPerm 8 b -∗
        ptsN (S + 0x70#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 xjePB.length) -∗
        ptsN (S + 0x74#64) (.own 1) rwPerm 4 4096#32 -∗ gbuf b 4096 xjePB -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs Hos P68 P70 P74 K
  ihave %hpm := rtCtx_pm $$ HR
  ihave #Q0 := xje_tq (pm := pm) (a := 0x419bd0#64) (r := 3) (by decide +kernel) $$ HR
  ihave #Q1 := xje_tq (pm := pm) (a := BitVec.ofNat 64 (0x419bd0 + 4 * 1)) (r := 5) (by decide +kernel) $$ HR
  ihave #Q2 := xje_tq (pm := pm) (a := BitVec.ofNat 64 (0x419bd0 + 4 * 2)) (r := 12) (by decide +kernel) $$ HR
  ihave #Q3 := xje_tq (pm := pm) (a := BitVec.ofNat 64 (0x419bd0 + 4 * 3)) (r := 13) (by decide +kernel) $$ HR
  ihave #Q4 := xje_tq (pm := pm) (a := BitVec.ofNat 64 (0x419bd0 + 4 * 4)) (r := 14) (by decide +kernel) $$ HR
  ihave #Q5 := xje_tq (pm := pm) (a := BitVec.ofNat 64 (0x419bd0 + 4 * 5)) (r := 15) (by decide +kernel) $$ HR
  iapply xje_pfirst (E := E) (Φ := Φ) (S := S) (p := p) hcfg hrip h4 h14 h13 h15 h3 h12 hS hS2 hS3 $$
    Hc HR HΦ Hs Hos Q0 P68 P70 P74
  iintro %f1 %b %⟨c1, r1, a1, e1, g1, t1, d1, x1, w1⟩ Hs Hos P68 P70 P74 Bc
  iapply xje_plo (E := E) (Φ := Φ) (k := 1) (r := 5) (S := S) (p := p) (b := b) (code := [0x53#8])
    c1 r1 a1 e1 (by rw [d1]) t1 g1 (by rw [x1]; try rfl) w1 hpm (by decide) (by decide) (by decide) $$
    Hc Q1 P70 P74 Bc
  iintro %f2 %⟨c2, a2, e2, g2, t2, -, h2⟩ P70 P74 Bc
  obtain ⟨r2, d2, x2, w2⟩ := h2 (by decide)
  iapply xje_phi (E := E) (Φ := Φ) (k := 2) (r := 12) (S := S) (p := p) (b := b)
    (code := [0x53#8] ++ Jit.xjPushB 5)
    c2 r2 a2 e2 (by rw [d2]) t2 g2 x2 w2 hpm (by decide) (by decide) (by decide) (by decide) $$
    Hc Q2 P70 P74 Bc
  iintro %f3 %⟨c3, a3, e3, g3, t3, -, h3⟩ P70 P74 Bc
  obtain ⟨r3, d3, x3, w3⟩ := h3 (by decide)
  iapply xje_phi (E := E) (Φ := Φ) (k := 3) (r := 13) (S := S) (p := p) (b := b)
    (code := [0x53#8] ++ Jit.xjPushB 5 ++ Jit.xjPushB 12)
    c3 r3 a3 e3 (by rw [d3]) t3 g3 x3 w3 hpm (by decide) (by decide) (by decide) (by decide) $$
    Hc Q3 P70 P74 Bc
  iintro %f4 %⟨c4, a4, e4, g4, t4, -, h4⟩ P70 P74 Bc
  obtain ⟨r4, d4, x4, w4⟩ := h4 (by decide)
  iapply xje_phi (E := E) (Φ := Φ) (k := 4) (r := 14) (S := S) (p := p) (b := b)
    (code := [0x53#8] ++ Jit.xjPushB 5 ++ Jit.xjPushB 12 ++ Jit.xjPushB 13)
    c4 r4 a4 e4 (by rw [d4]) t4 g4 x4 w4 hpm (by decide) (by decide) (by decide) (by decide) $$
    Hc Q4 P70 P74 Bc
  iintro %f5 %⟨c5, a5, e5, g5, t5, -, h5⟩ P70 P74 Bc
  obtain ⟨r5, d5, x5, w5⟩ := h5 (by decide)
  iapply xje_phi (E := E) (Φ := Φ) (k := 5) (r := 15) (S := S) (p := p) (b := b)
    (code := [0x53#8] ++ Jit.xjPushB 5 ++ Jit.xjPushB 12 ++ Jit.xjPushB 13 ++ Jit.xjPushB 14)
    c5 r5 a5 e5 (by rw [d5]) t5 g5 x5 w5 hpm (by decide) (by decide) (by decide) (by decide) $$
    Hc Q5 P70 P74 Bc
  iintro %f6 %⟨c6, a6, e6, -, -, h6, -⟩ P70 P74 Bc
  have hE : [0x53#8] ++ Jit.xjPushB 5 ++ Jit.xjPushB 12 ++ Jit.xjPushB 13 ++ Jit.xjPushB 14 ++
      Jit.xjPushB 15 = xjePB := by decide
  rw [hE]
  iapply K $$ %f6 %b %⟨c6, h6 rfl, a6, e6⟩ Hs Hos P68 P70 P74 Bc

end grow

end SafeJIT.X86.Sep
