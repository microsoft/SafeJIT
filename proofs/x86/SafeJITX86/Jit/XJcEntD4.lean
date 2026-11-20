import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcEntD3

/-! # The entry of `jit_compile`, part D: the call, the deopt exit and the epilogue's `add` (`0x40e987` → `0x40ea41`) -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 4000000 in
/-- `0x40e987`: `emit(j, 0, 0, 0xff, 4, false, RSI, 0)` (`jmp rsi`). -/
theorem xjd7_sh {f : Regs} {pm : Perm} {S p : Addr} {os : OS} {bs : List Byte}
    (hI : xjd7I p 0x40e987#64 S f) (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hl : bs.length + 16 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗ xjBuf (S + 0x60#64) bs -∗
      (∀ f', ⌜xjd7I p 0x40e9a7#64 (S - 16#64) f'⌝ -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗
        xjBuf (S + 0x60#64) (bs ++ Jit.emitB 0 0 0xff 4 false 6 0) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h4, h14⟩ := hI
  iintro #HR #HΦ Hs Hos HB K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave #Hc := xje_cC $$ Ht
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hs, %S1, P1⟩ := x14_top 256 (b := S - 8#64) (by bv_omega) $$ Hs
  ihave ⟨Hs, %S2, P2⟩ := x14_top 255 (b := S - 16#64) (by bv_omega) $$ Hs
  ihave ⟨Hs, %S3, P3⟩ := x14_top 254 (b := S - 24#64) (by bv_omega) $$ Hs
  obtain ⟨z0, hz0⟩ : ∃ v : BitVec 64, v = 0#64 := ⟨_, rfl⟩
  xstep Hc with P1 writes (bytesOf 8 z0)
  all_goals try (rw [h4])
  all_goals try (subst hz0; xd7m)
  xstep Hc
  xstep Hc
  obtain ⟨z6, hz6⟩ : ∃ v : BitVec 64, v = 6#64 := ⟨_, rfl⟩
  xstep Hc with P2 writes (bytesOf 8 z6)
  all_goals try (rw [h4])
  all_goals try (subst hz6; xd7m)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x40e9a7#64 := ⟨_, rfl⟩
  xstep Hc with P3 writes (bytesOf 8 ra)
  all_goals try (rw [h4])
  all_goals try (subst hra; xd7m)
  have M := xjd7_em (n := 2) (E := E) (Φ := Φ) (pm := pm) (os := os) (S := S) (j := S + 0x60#64) (ra := ra)
    (bs := bs) (pfx := 0) (w := 0) (opc := 0xff) (reg := 4) (rm := 6) (mem := false) (disp := 0)
    (va := z6) (vd := z0) (Or.inl rfl) hcfg hrip (by xd7r [h4]) hS hsl
    (by xd7r [h4]) (by xrg) (by xrg) (by xrg) (by xrg) (by xrg)
    (by rw [hz6]; decide) (by rw [hz0]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hl
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] at M
  rw [show S - BitVec.ofNat 64 16 + 8#64 = S - 8#64 by bv_omega,
    show S - BitVec.ofNat 64 16 + 16#64 = S by bv_omega] at M
  ihave Hz := (slots_zero (a := S))
  iapply M $$ HR HΦ Hs P3 P2 P1 Hz Hos HB
  iintro %f2 %hr Hs Hos HB
  subst hra
  iapply K $$ %f2 %(xjd7_ret (Gr := f .GPR) (sp := S - 24#64) hr (by xd7r [h14]) (by bv_omega)) Hs Hos HB

set_option maxHeartbeats 4000000 in
/-- `0x40e9d8`: `add rsp, 0x20` and `emit(j, 0, 0, 0x89, ECX, true, RBP, 20)` (`mov [rbp + 20], ecx`). -/
theorem xjd7_sj {f : Regs} {pm : Perm} {S p : Addr} {os : OS} {bs : List Byte}
    (hI : xjd7I p 0x40e9d8#64 (S - 32#64) f) (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hl : bs.length + 16 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗ xjBuf (S + 0x60#64) bs -∗
      (∀ f', ⌜xjd7I p 0x40e9ff#64 (S - 16#64) f'⌝ -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗
        xjBuf (S + 0x60#64) (bs ++ Jit.emitB 0 0 0x89 1 true 5 20) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h4, h14⟩ := hI
  iintro #HR #HΦ Hs Hos HB K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave #Hc := xje_cC $$ Ht
  generalize hG : f .GPR = G0 at *
  xstep Hc
  have h4 : (f .GPR)[4]! = S := by xd7r [h4]
  have h14 : (f .GPR)[14]! = p := by xd7r [h14]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨Hs, %S1, P1⟩ := x14_top 256 (b := S - 8#64) (by bv_omega) $$ Hs
  ihave ⟨Hs, %S2, P2⟩ := x14_top 255 (b := S - 16#64) (by bv_omega) $$ Hs
  ihave ⟨Hs, %S3, P3⟩ := x14_top 254 (b := S - 24#64) (by bv_omega) $$ Hs
  xstep Hc
  xstep Hc
  obtain ⟨z20, hz20⟩ : ∃ v : BitVec 64, v = 0x14#64 := ⟨_, rfl⟩
  xstep Hc with P1 writes (bytesOf 8 z20)
  all_goals try (rw [h4])
  all_goals try (subst hz20; xd7m)
  xstep Hc
  xstep Hc
  xstep Hc
  obtain ⟨z5, hz5⟩ : ∃ v : BitVec 64, v = 5#64 := ⟨_, rfl⟩
  xstep Hc with P2 writes (bytesOf 8 z5)
  all_goals try (rw [h4])
  all_goals try (subst hz5; xd7m)
  xstep Hc
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x40e9ff#64 := ⟨_, rfl⟩
  xstep Hc with P3 writes (bytesOf 8 ra)
  all_goals try (rw [h4])
  all_goals try (subst hra; xd7m)
  have M := xjd7_em (n := 2) (E := E) (Φ := Φ) (pm := pm) (os := os) (S := S) (j := S + 0x60#64) (ra := ra)
    (bs := bs) (pfx := 0) (w := 0) (opc := 0x89) (reg := 1) (rm := 5) (mem := true) (disp := 20)
    (va := z5) (vd := z20) (Or.inl rfl) hcfg hrip (by xd7r [h4]) hS hsl
    (by xd7r [h4]) (by xrg) (by xrg) (by xrg) (by xrg) (by xrg)
    (by rw [hz5]; decide) (by rw [hz20]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hl
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] at M
  rw [show S - BitVec.ofNat 64 16 + 8#64 = S - 8#64 by bv_omega,
    show S - BitVec.ofNat 64 16 + 16#64 = S by bv_omega] at M
  ihave Hz := (slots_zero (a := S))
  iapply M $$ HR HΦ Hs P3 P2 P1 Hz Hos HB
  iintro %f2 %hr Hs Hos HB
  subst hra
  iapply K $$ %f2 %(xjd7_ret (Gr := f .GPR) (sp := S - 24#64) hr (by xd7r [h14]) (by bv_omega)) Hs Hos HB

variable [SafeJIT.Holds SafeJIT.X86.Sep.li_spec.Stmt] in
set_option maxHeartbeats 4000000 in
/-- `0x40e9ff`: `LI(j, EAX, 1)`. -/
theorem xjd7_sk {f : Regs} {pm : Perm} {S p : Addr} {os : OS} {bs : List Byte}
    (hI : xjd7I p 0x40e9ff#64 (S - 16#64) f) (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hl : bs.length + 16 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗ xjBuf (S + 0x60#64) bs -∗
      (∀ f', ⌜xjd7I p 0x40ea10#64 (S - 16#64) f'⌝ -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗
        xjBuf (S + 0x60#64) (bs ++ Jit.liB 0 1) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h4, h14⟩ := hI
  iintro #HR #HΦ Hs Hos HB K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave #Hc := xje_cC $$ Ht
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hs, %S1, P1⟩ := x14_top 256 (b := S - 8#64) (by bv_omega) $$ Hs
  ihave ⟨Hs, %S2, P2⟩ := x14_top 255 (b := S - 16#64) (by bv_omega) $$ Hs
  ihave ⟨Hs, %S3, P3⟩ := x14_top 254 (b := S - 24#64) (by bv_omega) $$ Hs
  xstep Hc
  xstep Hc
  xstep Hc
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x40ea10#64 := ⟨_, rfl⟩
  xstep Hc with P3 writes (bytesOf 8 ra)
  all_goals try (rw [h4])
  all_goals try (subst hra; xd7m)
  have M := xjd7_li (n := 2) (E := E) (Φ := Φ) (pm := pm) (os := os) (S := S) (j := S + 0x60#64) (ra := ra)
    (d := 0) (v := 1) (bs := bs) (Or.inr rfl) hcfg hrip (by xd7r [h4]) hS hsl (by xd7r [h4]) (by xrg) (by xd7r [])
    (by decide) (by decide) (by decide) hl
  try simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] at M
  ihave Hz := (slots_zero (a := S - 16#64))
  ihave Hz := x14_untop 0 (b := S - 16#64) (by bv_omega) $$ Hz P2
  ihave Hz := x14_untop 1 (b := S - 8#64) (by bv_omega) $$ Hz P1
  iapply M $$ HR HΦ Hs P3 Hz Hos HB
  iintro %f2 %hr Hs Hos HB
  subst hra
  iapply K $$ %f2 %(xjd7_ret (Gr := f .GPR) (sp := S - 24#64) (p := p) hr (by xd7r [h14]) (by bv_omega)) Hs Hos HB

set_option maxHeartbeats 4000000 in
/-- `0x40e9a7`: `deopt_exit = len` and `emit(j, 0, 0, 0x89, EAX, true, RBP, 16)` (`mov [rbp + 16], eax`). -/
theorem xjd7_si {f : Regs} {pm : Perm} {S p : Addr} {os : OS} {bs : List Byte} {de : Nat}
    (hI : xjd7I p 0x40e9a7#64 (S - 16#64) f) (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hl : bs.length + 16 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗ xjBuf (S + 0x60#64) bs -∗
      ptsN (S + 0x60#64 + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 de) -∗
      (∀ f', ⌜xjd7I p 0x40e9d8#64 (S - 32#64) f'⌝ -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗
        xjBuf (S + 0x60#64) (bs ++ Jit.emitB 0 0 0x89 0 true 5 16) -∗
        ptsN (S + 0x60#64 + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h4, h14⟩ := hI
  iintro #HR #HΦ Hs Hos HB Hde K
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave #Hc := xje_cC $$ Ht
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 16#64)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (rw [h4])
  all_goals try xd7m
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have e0 : gpr32 f 0 = BitVec.ofNat 32 bs.length := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 48#64)]
  xstep Hc with Hde writes (bytesOf 4 (BitVec.ofNat 32 bs.length))
  all_goals try (rw [h4])
  all_goals try (rw [e0])
  all_goals try xd7m
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hde := ptsN_of_bytes $$ Hde
  ihave HB := xjd7_cl (j := S + 0x60#64) (bs := bs) hc1 hc2 $$ Hpb Hlen Hcap Bc
  ihave ⟨Hs, %S1, P1⟩ := x14_top 256 (b := S - 8#64) (by bv_omega) $$ Hs
  ihave ⟨Hs, %S2, P2⟩ := x14_top 255 (b := S - 16#64) (by bv_omega) $$ Hs
  ihave ⟨Hs, %S3, P3⟩ := x14_top 254 (b := S - 24#64) (by bv_omega) $$ Hs
  ihave ⟨Hs, %S4, P4⟩ := x14_top 253 (b := S - 32#64) (by bv_omega) $$ Hs
  ihave ⟨Hs, %S5, P5⟩ := x14_top 252 (b := S - 40#64) (by bv_omega) $$ Hs
  obtain ⟨z16, hz16⟩ : ∃ v : BitVec 64, v = 0x10#64 := ⟨_, rfl⟩
  xstep Hc with P3 writes (bytesOf 8 z16)
  all_goals try (rw [h4])
  all_goals try (subst hz16; xd7m)
  obtain ⟨z5, hz5⟩ : ∃ v : BitVec 64, v = 5#64 := ⟨_, rfl⟩
  xstep Hc with P4 writes (bytesOf 8 z5)
  all_goals try (rw [h4])
  all_goals try (subst hz5; xd7m)
  xstep Hc
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x40e9d8#64 := ⟨_, rfl⟩
  xstep Hc with P5 writes (bytesOf 8 ra)
  all_goals try (rw [h4])
  all_goals try (subst hra; xd7m)
  have M := xjd7_em (n := 4) (E := E) (Φ := Φ) (pm := pm) (os := os) (S := S) (j := S + 0x60#64) (ra := ra)
    (bs := bs) (pfx := 0) (w := 0) (opc := 0x89) (reg := 0) (rm := 5) (mem := true) (disp := 16)
    (va := z5) (vd := z16) (Or.inr rfl) hcfg hrip (by xd7r [h4]) hS hsl
    (by xd7r [h4]) (by xrg) (by xrg) (by xrg) (by xrg) (by xrg)
    (by rw [hz5]; decide) (by rw [hz16]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hl
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] at M
  rw [show S - BitVec.ofNat 64 32 + 8#64 = S - 24#64 by bv_omega,
    show S - BitVec.ofNat 64 32 + 16#64 = S - 16#64 by bv_omega] at M
  ihave Hz := (slots_zero (a := S - 16#64))
  ihave Hz := x14_untop 0 (b := S - 16#64) (by bv_omega) $$ Hz P2
  ihave Hz := x14_untop 1 (b := S - 8#64) (by bv_omega) $$ Hz P1
  iapply M $$ HR HΦ Hs P5 P4 P3 Hz Hos HB
  iintro %f2 %hr Hs Hos HB
  subst hra
  iapply K $$ %f2 %(xjd7_ret (Gr := f .GPR) (sp := S - 40#64) (p := p) hr (by xd7r [h14]) (by bv_omega)) Hs Hos HB Hde

set_option maxHeartbeats 4000000 in
/-- `0x40ea10`: `epilogue = len` and `emit(j, 0, 1, 0x83, 0, false, RSP, 0)` (the `add rsp` of `ALUI8`). -/
theorem xjd7_sl {f : Regs} {pm : Perm} {S p : Addr} {os : OS} {bs : List Byte} {ep : Nat}
    (hI : xjd7I p 0x40ea10#64 (S - 16#64) f) (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hl : bs.length + 16 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗ xjBuf (S + 0x60#64) bs -∗
      ptsN (S + 0x60#64 + 52#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ep) -∗
      (∀ f', ⌜xjd7I p 0x40ea41#64 (S - 32#64) f'⌝ -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗
        xjBuf (S + 0x60#64) (bs ++ Jit.emitB 0 1 0x83 0 false 4 0) -∗
        ptsN (S + 0x60#64 + 52#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h4, h14⟩ := hI
  iintro #HR #HΦ Hs Hos HB Hde K
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave #Hc := xje_cC $$ Ht
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 16#64)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (rw [h4])
  all_goals try xd7m
  xstep Hc
  xstep Hc
  have e0 : gpr32 f 0 = BitVec.ofNat 32 bs.length := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 52#64)]
  xstep Hc with Hde writes (bytesOf 4 (BitVec.ofNat 32 bs.length))
  all_goals try (rw [h4])
  all_goals try (rw [e0])
  all_goals try xd7m
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hde := ptsN_of_bytes $$ Hde
  ihave HB := xjd7_cl (j := S + 0x60#64) (bs := bs) hc1 hc2 $$ Hpb Hlen Hcap Bc
  ihave ⟨Hs, %S1, P1⟩ := x14_top 256 (b := S - 8#64) (by bv_omega) $$ Hs
  ihave ⟨Hs, %S2, P2⟩ := x14_top 255 (b := S - 16#64) (by bv_omega) $$ Hs
  ihave ⟨Hs, %S3, P3⟩ := x14_top 254 (b := S - 24#64) (by bv_omega) $$ Hs
  ihave ⟨Hs, %S4, P4⟩ := x14_top 253 (b := S - 32#64) (by bv_omega) $$ Hs
  ihave ⟨Hs, %S5, P5⟩ := x14_top 252 (b := S - 40#64) (by bv_omega) $$ Hs
  obtain ⟨zd0, hzd0⟩ : ∃ v : BitVec 64, v = 0#64 := ⟨_, rfl⟩
  xstep Hc with P3 writes (bytesOf 8 zd0)
  all_goals try (rw [h4])
  all_goals try (subst hzd0; xd7m)
  obtain ⟨z4, hz4⟩ : ∃ v : BitVec 64, v = 4#64 := ⟨_, rfl⟩
  xstep Hc with P4 writes (bytesOf 8 z4)
  all_goals try (rw [h4])
  all_goals try (subst hz4; xd7m)
  xstep Hc
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x40ea41#64 := ⟨_, rfl⟩
  xstep Hc with P5 writes (bytesOf 8 ra)
  all_goals try (rw [h4])
  all_goals try (subst hra; xd7m)
  have M := xjd7_em (n := 4) (E := E) (Φ := Φ) (pm := pm) (os := os) (S := S) (j := S + 0x60#64) (ra := ra)
    (bs := bs) (pfx := 0) (w := 1) (opc := 0x83) (reg := 0) (rm := 4) (mem := false) (disp := 0)
    (va := z4) (vd := zd0) (Or.inr rfl) hcfg hrip (by xd7r [h4]) hS hsl
    (by xd7r [h4]) (by xrg) (by xrg) (by xrg) (by xrg) (by xrg)
    (by rw [hz4]; decide) (by rw [hzd0]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hl
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] at M
  rw [show S - BitVec.ofNat 64 32 + 8#64 = S - 24#64 by bv_omega,
    show S - BitVec.ofNat 64 32 + 16#64 = S - 16#64 by bv_omega] at M
  ihave Hz := (slots_zero (a := S - 16#64))
  ihave Hz := x14_untop 0 (b := S - 16#64) (by bv_omega) $$ Hz P2
  ihave Hz := x14_untop 1 (b := S - 8#64) (by bv_omega) $$ Hz P1
  iapply M $$ HR HΦ Hs P5 P4 P3 Hz Hos HB
  iintro %f2 %hr Hs Hos HB
  subst hra
  iapply K $$ %f2 %(xjd7_ret (Gr := f .GPR) (sp := S - 40#64) (p := p) hr (by xd7r [h14]) (by bv_omega)) Hs Hos HB Hde

end SafeJIT.X86.Sep
