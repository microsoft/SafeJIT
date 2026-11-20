import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcEntD6

/-! # The entry of `jit_compile`, part D: the epilogue's `POP` loop (`0x40eaa7` → `0x40eb0a`) -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

/-- The `POP`s of the epilogue. -/
abbrev xjd7Pops : List Byte := (Jit.savedRegs.reverse.map Jit.xjPopB).flatten

theorem xjd7_pops_len : xjd7Pops.length = 10 := by decide

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 2000000 in
/-- A later iteration of the `POP` loop, from the previous one's postcondition. -/
theorem xjd7_st {f : Regs} {pm : Perm} {S p a b : Addr} {os : OS} {bs : List Byte} {cap r : Nat}
    (ha : a ≠ 0x419bf0#64) (hI : xjd7It S p a bs.length b cap f)
    (hr : r < 16) (hsl : 2056 ≤ S.toNat) (hbc : bs.length ≤ cap)
    (hcap : cap ≤ max 4096 (2 * bs.length)) (hl : bs.length + 34 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ bytesQ (a - 4#64) .discard pm (bytesOf 4 (BitVec.ofNat 32 r)) -∗
      slots (S - 2056#64) 257 -∗ xjOs os -∗
      ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f' b' cap', ⌜xjd7It S p (a - 4#64) (bs ++ Jit.xjPopB r).length b' cap' f' ∧
          (bs ++ Jit.xjPopB r).length ≤ cap' ∧ cap' ≤ max 4096 (2 * (bs ++ Jit.xjPopB r).length)⌝ -∗
        slots (S - 2056#64) 257 -∗ xjOs os -∗ ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (bs ++ Jit.xjPopB r).length) -∗
        ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap') -∗
        gbuf b' cap' (bs ++ Jit.xjPopB r) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hI
  rw [if_neg ha] at h7
  exact xjd7_it h1 h7.1 h2 h3 h7.2 h4 h6 h5 hr hsl hbc hcap hl

theorem xjd7_tq {pm : Perm} {a : Addr} {r : Nat} (h : RoHas a (bytesOf 4 (BitVec.ofNat 32 r))) :
    rtCtx pm ⊢ bytesQ a .discard pm (bytesOf 4 (BitVec.ofNat 32 r)) :=
  rtCtx_ro.trans (roImg_bytes h)

set_option maxHeartbeats 4000000 in
/-- The `POP` loop: `popAll (savedRegs.reverse)`, from `0x40eaa7` (`rbp` at the table's end). -/
theorem xjd7_lp {f : Regs} {pm : Perm} {S p b : Addr} {os : OS} {bs : List Byte} {cap : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40eaa7#64) (h4 : (f .GPR)[4]! = S) (h14 : (f .GPR)[14]! = p)
    (h5 : (f .GPR)[5]! = 0x419c04#64) (h7 : (f .GPR)[7]! = b)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 bs.length)
    (h15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 cap)
    (hsl : 2056 ≤ S.toNat) (hbc : bs.length ≤ cap)
    (hcap : cap ≤ max 4096 (2 * bs.length)) (hl : bs.length + 64 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗
      ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f' b' cap', ⌜xjd7It S p 0x419bf0#64 (bs ++ xjd7Pops).length b' cap' f' ∧
          (bs ++ xjd7Pops).length ≤ cap' ∧ cap' ≤ max 4096 (2 * (bs ++ xjd7Pops).length)⌝ -∗
        slots (S - 2056#64) 257 -∗ xjOs os -∗ ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (bs ++ xjd7Pops).length) -∗
        ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap') -∗
        gbuf b' cap' (bs ++ xjd7Pops) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hP : bs ++ xjd7Pops = bs ++ Jit.xjPopB 15 ++ Jit.xjPopB 14 ++ Jit.xjPopB 13 ++ Jit.xjPopB 12 ++
      Jit.xjPopB 5 ++ Jit.xjPopB 3 := by simp [xjd7Pops, Jit.savedRegs, Jit.RBX, Jit.RBP, Jit.R12, Jit.R13, Jit.R14, Jit.R15]
  have hA : (0x419c04#64 : Addr) - 4#64 - 4#64 - 4#64 - 4#64 - 4#64 = 0x419bf0#64 := by decide
  rw [hP, ← hA]
  have hL : ∀ r, (Jit.xjPopB r).length ≤ 2 := by intro r; unfold Jit.xjPopB; split <;> simp
  have l1 := hL 15; have l2 := hL 14; have l3 := hL 13; have l4 := hL 12; have l5 := hL 5
  iintro #HR #HΦ Hs Hos Hpb Hlen Hcap Bc K
  ihave #Q0 := xjd7_tq (pm := pm) (a := 0x419c04#64) (r := 15) (by decide +kernel) $$ HR
  ihave #Q1 := xjd7_tq (pm := pm) (a := 0x419c04#64 - 4#64) (r := 14) (by decide +kernel) $$ HR
  ihave #Q2 := xjd7_tq (pm := pm) (a := 0x419c04#64 - 4#64 - 4#64) (r := 13) (by decide +kernel) $$ HR
  ihave #Q3 := xjd7_tq (pm := pm) (a := 0x419c04#64 - 4#64 - 4#64 - 4#64) (r := 12) (by decide +kernel) $$ HR
  ihave #Q4 := xjd7_tq (pm := pm) (a := 0x419c04#64 - 4#64 - 4#64 - 4#64 - 4#64) (r := 5) (by decide +kernel) $$ HR
  ihave #Q5 := xjd7_tq (pm := pm) (a := 0x419c04#64 - 4#64 - 4#64 - 4#64 - 4#64 - 4#64) (r := 3)
    (by decide +kernel) $$ HR
  iapply xjd7_it (r := 15) hcfg hrip h4 h14 h5 h7 h12 h15 (by decide) hsl hbc hcap (by omega) $$
    HR HΦ Q0 Hs Hos Hpb Hlen Hcap Bc
  iintro %f1 %b1 %c1 %⟨i1, j1, k1⟩ Hs Hos Hpb Hlen Hcap Bc
  iapply xjd7_st (r := 14) (by decide) i1 (by decide) hsl j1 k1 (by simp; omega) $$
    HR HΦ Q1 Hs Hos Hpb Hlen Hcap Bc
  iintro %f2 %b2 %c2 %⟨i2, j2, k2⟩ Hs Hos Hpb Hlen Hcap Bc
  iapply xjd7_st (r := 13) (by decide) i2 (by decide) hsl j2 k2 (by simp; omega) $$
    HR HΦ Q2 Hs Hos Hpb Hlen Hcap Bc
  iintro %f3 %b3 %c3 %⟨i3, j3, k3⟩ Hs Hos Hpb Hlen Hcap Bc
  iapply xjd7_st (r := 12) (by decide) i3 (by decide) hsl j3 k3 (by simp; omega) $$
    HR HΦ Q3 Hs Hos Hpb Hlen Hcap Bc
  iintro %f4 %b4 %c4 %⟨i4, j4, k4⟩ Hs Hos Hpb Hlen Hcap Bc
  iapply xjd7_st (r := 5) (by decide) i4 (by decide) hsl j4 k4 (by simp; omega) $$
    HR HΦ Q4 Hs Hos Hpb Hlen Hcap Bc
  iintro %f5 %b5 %c5 %⟨i5, j5, k5⟩ Hs Hos Hpb Hlen Hcap Bc
  iapply xjd7_st (r := 3) (by decide) i5 (by decide) hsl j5 k5 (by simp; omega) $$
    HR HΦ Q5 Hs Hos Hpb Hlen Hcap Bc
  iintro %f6 %b6 %c6 %⟨i6, j6, k6⟩ Hs Hos Hpb Hlen Hcap Bc
  iapply K $$ %f6 %b6 %c6 %⟨i6, j6, k6⟩ Hs Hos Hpb Hlen Hcap Bc

end SafeJIT.X86.Sep
