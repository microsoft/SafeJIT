import SafeJITX86.Jit.EmitOsT2
import SafeJITX86.Jit.EmitOsC
import SafeJITX86.Jit.EmitOsCx

/-! `emit` (`0x40bdc0`): the complete `put8` sites (capacity check, growth, append). -/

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
/-- The SIB byte site `0x40bf13`. -/
theorem xeo12_sS {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j b : Addr} {cap : Nat}
    {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bf1b#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length) (h7 : (f .GPR)[7]! = b)
    (hr : xpK Gr f) (hc1 : cap ≤ max 4096 (2 * bs.length)) (hle : bs.length ≤ cap)
    (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f', ⌜xpPost Gr s (fun r => r = 0x40bf2e#64) f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗
        xjBuf j (bs ++ [(0x24#8 : BitVec 8)]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs HW Hpb Hlen Hcap Bc K
  iapply xeo12_cS (Gr := Gr) hcfg hrip h4 hj h2 h7 hr hc1 hle hl $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
  unfold xicJ
  iintro %f1 %b1 %cap1 %⟨⟨hc1', hr1, h41, hk1⟩, h71, h21, hlt1, hcap1⟩ Hs HW Hpb Hlen Hcap Bc
  iapply xeo12_tS (E := E) (Φ := Φ) hc1' hr1 h41 hj hk1 h71 h21 hlt1 hcap1 (by omega) $$ Hc Hpb Hlen Hcap Bc
  iintro %f2 %hp HB
  iapply K $$ %f2 %hp Hs HW HB

set_option maxHeartbeats 8000000 in
/-- The disp8 site `0x40bf38`. -/
theorem xeo12_sD8 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j b : Addr} {cap : Nat}
    {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bf40#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length) (h7 : (f .GPR)[7]! = b)
    (hr : xpK Gr f) (hc1 : cap ≤ max 4096 (2 * bs.length)) (hle : bs.length ≤ cap)
    (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f', ⌜xpPost Gr s (fun r => r = 0x40bf53#64) f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗
        xjBuf j (bs ++ [Gr[12]!.setWidth 8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs HW Hpb Hlen Hcap Bc K
  iapply xeo12_cD8 (Gr := Gr) hcfg hrip h4 hj h2 h7 hr hc1 hle hl $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
  unfold xicJ
  iintro %f1 %b1 %cap1 %⟨⟨hc1', hr1, h41, hk1⟩, h71, h21, hlt1, hcap1⟩ Hs HW Hpb Hlen Hcap Bc
  iapply xeo12_tD8 (E := E) (Φ := Φ) hc1' hr1 h41 hj hk1 h71 h21 hlt1 hcap1 (by omega) $$ Hc Hpb Hlen Hcap Bc
  iintro %f2 %hp HB
  iapply K $$ %f2 %hp Hs HW HB

set_option maxHeartbeats 8000000 in
/-- The register ModRM site `0x40c018`. -/
theorem xeo12_sM0 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j b : Addr} {cap : Nat}
    {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c024#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length) (h7 : (f .GPR)[7]! = b)
    (hr : xpK Gr f) (hc1 : cap ≤ max 4096 (2 * bs.length)) (hle : bs.length ≤ cap)
    (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f', ⌜xpPost Gr s (fun r => r = 0x40c033#64) f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗
        xjBuf j (bs ++ [Gr[5]!.setWidth 8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs HW Hpb Hlen Hcap Bc K
  iapply xeo12_cM0 (Gr := Gr) hcfg hrip h4 hj h2 h7 hr hc1 hle hl $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
  unfold xicJ
  iintro %f1 %b1 %cap1 %⟨⟨hc1', hr1, h41, hk1⟩, h71, h21, hlt1, hcap1⟩ Hs HW Hpb Hlen Hcap Bc
  iapply xeo12_tM0 (E := E) (Φ := Φ) hc1' hr1 h41 hj hk1 h71 h21 hlt1 hcap1 (by omega) $$ Hc Hpb Hlen Hcap Bc
  iintro %f2 %hp HB
  iapply K $$ %f2 %hp Hs HW HB

set_option maxHeartbeats 8000000 in
/-- A memory ModRM site (cmp at `0x40bed5`). -/
theorem xeo12_sM1a {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j b : Addr} {cap : Nat}
    {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bed5#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length) (h7 : (f .GPR)[7]! = b)
    (hr : xpK Gr f) (hc1 : cap ≤ max 4096 (2 * bs.length)) (hle : bs.length ≤ cap)
    (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f', ⌜xpPost Gr s (fun r => r = 0x40be74#64 ∨ r = 0x40bf09#64) f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗
        xjBuf j (bs ++ [Gr[5]!.setWidth 8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs HW Hpb Hlen Hcap Bc K
  iapply xeo12_cM1a (Gr := Gr) hcfg hrip h4 hj h2 h7 hr hc1 hle hl $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
  isplit
  · unfold xicJ
    iintro %f1 %b1 %cap1 %⟨⟨hc1', hr1, h41, hk1⟩, h71, h21, hlt1, hcap1⟩ Hs HW Hpb Hlen Hcap Bc
    iapply xeo12_tM1a (E := E) (Φ := Φ) hc1' hr1 h41 hj hk1 h71 h21 hlt1 hcap1 (by omega) $$ Hc Hpb Hlen Hcap Bc
    iintro %f2 %hp HB
    iapply K $$ %f2 %⟨hp.1, Or.inl hp.2.1, hp.2.2⟩ Hs HW HB
  · unfold xicJ
    iintro %f1 %b1 %cap1 %⟨⟨hc1', hr1, h41, hk1⟩, h71, h21, hlt1, hcap1⟩ Hs HW Hpb Hlen Hcap Bc
    iapply xeo12_tM1b (E := E) (Φ := Φ) hc1' hr1 h41 hj hk1 h71 h21 hlt1 hcap1 (by omega) $$ Hc Hpb Hlen Hcap Bc
    iintro %f2 %hp HB
    iapply K $$ %f2 %⟨hp.1, Or.inr hp.2.1, hp.2.2⟩ Hs HW HB

set_option maxHeartbeats 8000000 in
/-- A memory ModRM site (cmp at `0x40be65`). -/
theorem xeo12_sM1b {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j b : Addr} {cap : Nat}
    {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40be65#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length) (h7 : (f .GPR)[7]! = b)
    (hr : xpK Gr f) (hc1 : cap ≤ max 4096 (2 * bs.length)) (hle : bs.length ≤ cap)
    (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f', ⌜xpPost Gr s (fun r => r = 0x40be74#64 ∨ r = 0x40bf09#64) f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗
        xjBuf j (bs ++ [Gr[5]!.setWidth 8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs HW Hpb Hlen Hcap Bc K
  iapply xeo12_cM1b (Gr := Gr) hcfg hrip h4 hj h2 h7 hr hc1 hle hl $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
  isplit
  · unfold xicJ
    iintro %f1 %b1 %cap1 %⟨⟨hc1', hr1, h41, hk1⟩, h71, h21, hlt1, hcap1⟩ Hs HW Hpb Hlen Hcap Bc
    iapply xeo12_tM1a (E := E) (Φ := Φ) hc1' hr1 h41 hj hk1 h71 h21 hlt1 hcap1 (by omega) $$ Hc Hpb Hlen Hcap Bc
    iintro %f2 %hp HB
    iapply K $$ %f2 %⟨hp.1, Or.inl hp.2.1, hp.2.2⟩ Hs HW HB
  · unfold xicJ
    iintro %f1 %b1 %cap1 %⟨⟨hc1', hr1, h41, hk1⟩, h71, h21, hlt1, hcap1⟩ Hs HW Hpb Hlen Hcap Bc
    iapply xeo12_tM1b (E := E) (Φ := Φ) hc1' hr1 h41 hj hk1 h71 h21 hlt1 hcap1 (by omega) $$ Hc Hpb Hlen Hcap Bc
    iintro %f2 %hp HB
    iapply K $$ %f2 %⟨hp.1, Or.inr hp.2.1, hp.2.2⟩ Hs HW HB

set_option maxHeartbeats 8000000 in
/-- The opcode byte site (cmp at `0x40be1c`). -/
theorem xeo12_sO1 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j b : Addr} {cap : Nat}
    {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40be1c#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length) (h7 : (f .GPR)[7]! = b)
    (hr : xpK Gr f) (hc1 : cap ≤ max 4096 (2 * bs.length)) (hle : bs.length ≤ cap)
    (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f', ⌜xpPost ((Gr.set! 13 (BitVec.setWidth 64 (Gr[13]!.setWidth 32 &&& 7#32))).set! 5
          (BitVec.setWidth 64 ((Gr[5]!.setWidth 32 <<< 3 &&& 0x38#32) ||| (Gr[13]!.setWidth 32 &&& 7#32))))
          s (fun r => r = 0x40be3c#64) f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗
        xjBuf j (bs ++ [Gr[15]!.setWidth 8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs HW Hpb Hlen Hcap Bc K
  iapply xeo12_cO1 (Gr := Gr) hcfg hrip h4 hj h2 h7 hr hc1 hle hl $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
  unfold xicJ
  iintro %f1 %b1 %cap1 %⟨⟨hc1', hr1, h41, hk1⟩, h71, h21, hlt1, hcap1⟩ Hs HW Hpb Hlen Hcap Bc
  iapply xeo12_tO (E := E) (Φ := Φ) hc1' hr1 h41 hj hk1 rfl rfl rfl h71 h21 hlt1 hcap1 (by omega) $$ Hc Hpb Hlen Hcap Bc
  iintro %f2 %hp HB
  iapply K $$ %f2 %hp Hs HW HB

set_option maxHeartbeats 8000000 in
/-- The opcode byte site (cmp at `0x40bfbc`). -/
theorem xeo12_sO2 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j b : Addr} {cap : Nat}
    {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bfbc#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length) (h7 : (f .GPR)[7]! = b)
    (hr : xpK Gr f) (hc1 : cap ≤ max 4096 (2 * bs.length)) (hle : bs.length ≤ cap)
    (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f', ⌜xpPost ((Gr.set! 13 (BitVec.setWidth 64 (Gr[13]!.setWidth 32 &&& 7#32))).set! 5
          (BitVec.setWidth 64 ((Gr[5]!.setWidth 32 <<< 3 &&& 0x38#32) ||| (Gr[13]!.setWidth 32 &&& 7#32))))
          s (fun r => r = 0x40be3c#64) f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗
        xjBuf j (bs ++ [Gr[15]!.setWidth 8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs HW Hpb Hlen Hcap Bc K
  iapply xeo12_cO2 (Gr := Gr) hcfg hrip h4 hj h2 h7 hr hc1 hle hl $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
  unfold xicJ
  iintro %f1 %b1 %cap1 %⟨⟨hc1', hr1, h41, hk1⟩, h71, h21, hlt1, hcap1⟩ Hs HW Hpb Hlen Hcap Bc
  iapply xeo12_tO (E := E) (Φ := Φ) hc1' hr1 h41 hj hk1 rfl rfl rfl h71 h21 hlt1 hcap1 (by omega) $$ Hc Hpb Hlen Hcap Bc
  iintro %f2 %hp HB
  iapply K $$ %f2 %hp Hs HW HB

set_option maxHeartbeats 8000000 in
/-- The disp32 loop site (cmp at `0x40c0d2`). -/
theorem xeo12_sD32 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j b : Addr} {cap : Nat}
    {bs : List Byte} {k : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c0d2#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length) (h7 : (f .GPR)[7]! = b)
    (h5 : Gr[5]! = BitVec.ofNat 64 (8 * k)) (hk : k < 4)
    (hr : xpK Gr f) (hc1 : cap ≤ max 4096 (2 * bs.length)) (hle : bs.length ≤ cap)
    (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f', ⌜xpPost (Gr.set! 5 (BitVec.ofNat 64 (8 * (k + 1)))) s (fun r => r = 0x40c0e4#64) f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗
        xjBuf j (bs ++ [Gr[13]!.setWidth 8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs HW Hpb Hlen Hcap Bc K
  iapply xeo12_cD32 (Gr := Gr) hcfg hrip h4 hj h2 h7 hr hc1 hle hl $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
  unfold xicJ
  iintro %f1 %b1 %cap1 %⟨⟨hc1', hr1, h41, hk1⟩, h71, h21, hlt1, hcap1⟩ Hs HW Hpb Hlen Hcap Bc
  iapply xeo12_tD32 (E := E) (Φ := Φ) hc1' hr1 h41 hj hk1 h5 rfl hk h71 h21 hlt1 hcap1 (by omega) $$ Hc Hpb Hlen Hcap Bc
  iintro %f2 %hp HB
  iapply K $$ %f2 %hp Hs HW HB

set_option maxHeartbeats 8000000 in
/-- The prefix site (cmp at `0x40bffb`). -/
theorem xeo12_sP {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j b : Addr} {cap : Nat}
    {bs : List Byte} {a8 a12 : BitVec 32} {u2 u10 : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bffb#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h2 : (f .GPR)[1]! = BitVec.ofNat 64 bs.length) (h7 : (f .GPR)[7]! = b) (hq2 : gpr32 f 2 = u2) (hq10 : gpr32 f 10 = u10)
    (hr : xpK Gr f) (hc1 : cap ≤ max 4096 (2 * bs.length)) (hle : bs.length ≤ cap)
    (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (s + 8#64) (.own 1) rwPerm 4 a8 -∗ ptsN (s + 12#64) (.own 1) rwPerm 4 a12 -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f' (a8 a12 : BitVec 32), ⌜xpPost Gr s (fun r => r = 0x40c00e#64) f' ∧ gpr32 f' 2 = u2⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗
        ptsN (s + 8#64) (.own 1) rwPerm 4 a8 -∗ ptsN (s + 12#64) (.own 1) rwPerm 4 a12 -∗
        xjBuf j (bs ++ [u10.setWidth 8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs HW H8 H12 Hpb Hlen Hcap Bc K
  iapply xeo12_cP (Gr := Gr) hcfg hrip h4 hj h2 h7 hq2 hq10 hr hc1 hle hl $$ Hc HR HΦ Hs HW H8 H12 Hpb Hlen Hcap Bc
  unfold xeoJ
  iintro %f1 %b1 %cap1 %a8' %a12' %⟨⟨hc1', hr1, h41, hk1⟩, h71, h21, hlt1, hcap1, hqs⟩ Hs HW H8 H12 Hpb Hlen Hcap Bc
  iapply xeo12_tP (E := E) (Φ := Φ) hc1' hr1 h41 hj hk1 h71 h21 (hqs (10, u10) (by simp)) (hqs (2, u2) (by simp)) hlt1 hcap1 (by omega) $$ Hc Hpb Hlen Hcap Bc
  iintro %f2 %hp HB
  iapply K $$ %f2 %a8' %a12' %hp Hs HW H8 H12 HB

set_option maxHeartbeats 8000000 in
/-- The REX site (cmp at `0x40bf70`). -/
theorem xeo12_sX {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j b : Addr} {cap : Nat}
    {bs : List Byte} {a8 a12 : BitVec 32} {u2 : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bf70#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h2 : (f .GPR)[1]! = BitVec.ofNat 64 bs.length) (h7 : (f .GPR)[7]! = b) (hq2 : gpr32 f 2 = u2)
    (hr : xpK Gr f) (hc1 : cap ≤ max 4096 (2 * bs.length)) (hle : bs.length ≤ cap)
    (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (s + 8#64) (.own 1) rwPerm 4 a8 -∗ ptsN (s + 12#64) (.own 1) rwPerm 4 a12 -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f' (a8 a12 : BitVec 32), ⌜xpPost Gr s (fun r => r = 0x40bf87#64) f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗
        ptsN (s + 8#64) (.own 1) rwPerm 4 a8 -∗ ptsN (s + 12#64) (.own 1) rwPerm 4 a12 -∗
        xjBuf j (bs ++ [(u2 ||| 0x40#32).setWidth 8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs HW H8 H12 Hpb Hlen Hcap Bc K
  iapply xeo12_cX (Gr := Gr) hcfg hrip h4 hj h2 h7 hq2 hr hc1 hle hl $$ Hc HR HΦ Hs HW H8 H12 Hpb Hlen Hcap Bc
  unfold xeoJ
  iintro %f1 %b1 %cap1 %a8' %a12' %⟨⟨hc1', hr1, h41, hk1⟩, h71, h21, hlt1, hcap1, hqs⟩ Hs HW H8 H12 Hpb Hlen Hcap Bc
  iapply xeo12_tX (E := E) (Φ := Φ) hc1' hr1 h41 hj hk1 h71 h21 (hqs (2, u2) (by simp)) hlt1 hcap1 (by omega) $$ Hc Hpb Hlen Hcap Bc
  iintro %f2 %hp HB
  iapply K $$ %f2 %a8' %a12' %hp Hs HW H8 H12 HB

set_option maxHeartbeats 8000000 in
/-- The `0x0F` opcode-escape site (cmp at `0x40bfa2`). -/
theorem xeo12_sH {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j b : Addr} {cap : Nat}
    {bs : List Byte} {a8 a12 : BitVec 32} {u1 : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bfa2#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length) (h7 : (f .GPR)[7]! = b) (hq1 : gpr32 f 1 = u1)
    (hr : xpK Gr f) (hc1 : cap ≤ max 4096 (2 * bs.length)) (hle : bs.length ≤ cap)
    (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (s + 8#64) (.own 1) rwPerm 4 a8 -∗ ptsN (s + 12#64) (.own 1) rwPerm 4 a12 -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f' (a8 a12 : BitVec 32), ⌜xpPost Gr s (fun r => r = 0x40bfb4#64) f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗
        ptsN (s + 8#64) (.own 1) rwPerm 4 a8 -∗ ptsN (s + 12#64) (.own 1) rwPerm 4 a12 -∗
        xjBuf j (bs ++ [u1.setWidth 8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs HW H8 H12 Hpb Hlen Hcap Bc K
  iapply xeo12_cH (Gr := Gr) hcfg hrip h4 hj h2 h7 hq1 hr hc1 hle hl $$ Hc HR HΦ Hs HW H8 H12 Hpb Hlen Hcap Bc
  unfold xeoJ
  iintro %f1 %b1 %cap1 %a8' %a12' %⟨⟨hc1', hr1, h41, hk1⟩, h71, h21, hlt1, hcap1, hqs⟩ Hs HW H8 H12 Hpb Hlen Hcap Bc
  iapply xeo12_tH (E := E) (Φ := Φ) hc1' hr1 h41 hj hk1 h71 h21 (hqs (1, u1) (by simp)) hlt1 hcap1 (by omega) $$ Hc Hpb Hlen Hcap Bc
  iintro %f2 %hp HB
  iapply K $$ %f2 %a8' %a12' %hp Hs HW H8 H12 HB

end SafeJIT.X86.Sep
