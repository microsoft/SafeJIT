import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcEntD2

/-! # The entry of `jit_compile`, part D: the prologue's loads (`0x40b400` → `0x40b510`) -/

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

set_option maxHeartbeats 2000000 in
/-- `0x40b400`: `emit(j, 0, 1, 0x8b, RBX, true, RDI, 8)` (`mov rbx, [rdi + 8]`). -/
theorem xjd7_sc {f : Regs} {pm : Perm} {S p : Addr} {os : OS} {bs : List Byte}
    (hI : xjd7I p 0x40b400#64 (S - 16#64) f) (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hl : bs.length + 16 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗ xjBuf (S + 0x60#64) bs -∗
      (∀ f', ⌜xjd7I p 0x40b429#64 (S - 32#64) f'⌝ -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗
        xjBuf (S + 0x60#64) (bs ++ Jit.emitB 0 1 0x8b 3 true 7 8) -∗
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
  ihave ⟨Hs, %S4, P4⟩ := x14_top 253 (b := S - 32#64) (by bv_omega) $$ Hs
  ihave ⟨Hs, %S5, P5⟩ := x14_top 252 (b := S - 40#64) (by bv_omega) $$ Hs
  obtain ⟨z8, hz8⟩ : ∃ v : BitVec 64, v = 8#64 := ⟨_, rfl⟩
  xstep Hc with P3 writes (bytesOf 8 z8)
  all_goals try (rw [h4])
  all_goals try (subst hz8; xd7m)
  xstep Hc
  xstep Hc
  obtain ⟨z7, hz7⟩ : ∃ v : BitVec 64, v = 7#64 := ⟨_, rfl⟩
  xstep Hc with P4 writes (bytesOf 8 z7)
  all_goals try (rw [h4])
  all_goals try (subst hz7; xd7m)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x40b429#64 := ⟨_, rfl⟩
  xstep Hc with P5 writes (bytesOf 8 ra)
  all_goals try (rw [h4])
  all_goals try (subst hra; xd7m)
  have M := xjd7_em (n := 4) (E := E) (Φ := Φ) (pm := pm) (os := os) (S := S) (j := S + 0x60#64) (ra := ra)
    (bs := bs) (pfx := 0) (w := 1) (opc := 0x8b) (reg := 3) (rm := 7) (mem := true) (disp := 8)
    (va := z7) (vd := z8) (Or.inr rfl) hcfg hrip (by xd7r [h4]) hS hsl
    (by xd7r [h4]) (by xrg) (by xrg) (by xrg) (by xrg) (by xrg)
    (by rw [hz7]; decide) (by rw [hz8]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hl
  try simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] at M
  rw [show S - BitVec.ofNat 64 32 + 8#64 = S - 24#64 by bv_omega,
    show S - BitVec.ofNat 64 32 + 16#64 = S - 16#64 by bv_omega] at M
  ihave Hz := (slots_zero (a := S - 16#64))
  ihave Hz := x14_untop 0 (b := S - 16#64) (by bv_omega) $$ Hz P2
  ihave Hz := x14_untop 1 (b := S - 8#64) (by bv_omega) $$ Hz P1
  iapply M $$ HR HΦ Hs P5 P4 P3 Hz Hos HB
  iintro %f2 %hr Hs Hos HB
  subst hra
  iapply K $$ %f2 %(xjd7_ret (Gr := f .GPR) (sp := S - 40#64) hr (by xd7r [h14]) (by bv_omega)) Hs Hos HB

variable [SafeJIT.Holds SafeJIT.X86.Sep.li_spec.Stmt]

theorem xjd7_liB_len {d : Nat} {v : Int} : (Jit.liB d v).length ≤ 14 := by
  unfold Jit.liB; split
  · split <;> simp [Jit.le32]
  · split
    · have := xp_emitB_len 0 1 0xc7 0 false d 0; simp [Jit.le32]; omega
    · simp [Jit.le32]

set_option maxHeartbeats 4000000 in
/-- `0x40b429`: `add rsp, 0x20` and the four `LI`s of the pinned registers. -/
theorem xjd7_sd {f : Regs} {pm : Perm} {S p : Addr} {os : OS} {bs : List Byte}
    (hI : xjd7I p 0x40b429#64 (S - 32#64) f) (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hl : bs.length + 64 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗ xjBuf (S + 0x60#64) bs -∗
      (∀ f', ⌜xjd7I p 0x40b487#64 S f'⌝ -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗
        xjBuf (S + 0x60#64) (bs ++ Jit.liB 14 (0xfff9000000000000#64).toInt ++ Jit.liB 15 (0xfffa000000000000#64).toInt ++
          Jit.liB 13 0x413a20 ++ Jit.liB 12 0x42a320) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h4, h14⟩ := hI
  have l1 := xjd7_liB_len (d := 14) (v := (0xfff9000000000000#64).toInt)
  have l2 := xjd7_liB_len (d := 15) (v := (0xfffa000000000000#64).toInt)
  have l3 := xjd7_liB_len (d := 13) (v := 0x413a20)
  iintro #HR #HΦ Hs Hos HB K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave #Hc := xje_cC $$ Ht
  generalize hG : f .GPR = G0 at *
  xstep Hc
  have h4 : (f .GPR)[4]! = S := by xd7r [h4]
  have h14 : (f .GPR)[14]! = p := by xd7r [h14]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %w1, P1⟩ := x14_top 256 (b := S - 8#64) (by bv_omega) $$ Hs
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x40b446#64 := ⟨_, rfl⟩
  xstep Hc with P1 writes (bytesOf 8 ra)
  all_goals try (rw [h4])
  all_goals try (subst hra; xd7m)
  have M := xjd7_li (n := 0) (E := E) (Φ := Φ) (pm := pm) (os := os) (S := S) (j := S + 0x60#64) (ra := ra)
    (d := 14) (v := (0xfff9000000000000#64).toInt) (bs := bs) (Or.inl rfl) hcfg hrip (by xd7r [h4]) hS hsl (by xd7r [h4]) (by xrg) (by xd7r [BitVec.ofInt_toInt])
    (by decide) (by decide) (by decide) (by (try simp only [List.length_append]); omega)
  try simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] at M
  ihave Hz := (slots_zero (a := S - BitVec.ofNat 64 0))
  iapply M $$ HR HΦ Hs P1 Hz Hos HB
  iintro %f2 %hr Hs Hos HB
  subst hra
  obtain ⟨hcfg, hrip, h4, h14⟩ := xjd7_ret (Gr := f .GPR) (sp := S - 8#64) (sp' := S) (p := p) hr (by xd7r [h14]) (by bv_omega)
  clear M
  generalize hG1 : f2 .GPR = G1 at *
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %w1, P1⟩ := x14_top 256 (b := S - 8#64) (by bv_omega) $$ Hs
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x40b45f#64 := ⟨_, rfl⟩
  xstep Hc with P1 writes (bytesOf 8 ra)
  all_goals try (rw [h4])
  all_goals try (subst hra; xd7m)
  have M := xjd7_li (n := 0) (E := E) (Φ := Φ) (pm := pm) (os := os) (S := S) (j := S + 0x60#64) (ra := ra)
    (d := 15) (v := (0xfffa000000000000#64).toInt) (bs := bs ++ Jit.liB 14 (0xfff9000000000000#64).toInt) (Or.inl rfl) hcfg hrip (by xd7r [h4]) hS hsl (by xd7r [h4]) (by xrg) (by xd7r [BitVec.ofInt_toInt])
    (by decide) (by decide) (by decide) (by (try simp only [List.length_append]); omega)
  try simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] at M
  ihave Hz := (slots_zero (a := S - BitVec.ofNat 64 0))
  iapply M $$ HR HΦ Hs P1 Hz Hos HB
  iintro %f2 %hr Hs Hos HB
  subst hra
  obtain ⟨hcfg, hrip, h4, h14⟩ := xjd7_ret (Gr := f .GPR) (sp := S - 8#64) (sp' := S) (p := p) hr (by xd7r [h14]) (by bv_omega)
  clear M
  generalize hG1 : f2 .GPR = G1 at *
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %w1, P1⟩ := x14_top 256 (b := S - 8#64) (by bv_omega) $$ Hs
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x40b473#64 := ⟨_, rfl⟩
  xstep Hc with P1 writes (bytesOf 8 ra)
  all_goals try (rw [h4])
  all_goals try (subst hra; xd7m)
  have M := xjd7_li (n := 0) (E := E) (Φ := Φ) (pm := pm) (os := os) (S := S) (j := S + 0x60#64) (ra := ra)
    (d := 13) (v := 0x413a20) (bs := bs ++ Jit.liB 14 (0xfff9000000000000#64).toInt ++ Jit.liB 15 (0xfffa000000000000#64).toInt) (Or.inl rfl) hcfg hrip (by xd7r [h4]) hS hsl (by xd7r [h4]) (by xrg) (by xd7r [])
    (by decide) (by decide) (by decide) (by (try simp only [List.length_append]); omega)
  try simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] at M
  ihave Hz := (slots_zero (a := S - BitVec.ofNat 64 0))
  iapply M $$ HR HΦ Hs P1 Hz Hos HB
  iintro %f2 %hr Hs Hos HB
  subst hra
  obtain ⟨hcfg, hrip, h4, h14⟩ := xjd7_ret (Gr := f .GPR) (sp := S - 8#64) (sp' := S) (p := p) hr (by xd7r [h14]) (by bv_omega)
  clear M
  generalize hG1 : f2 .GPR = G1 at *
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %w1, P1⟩ := x14_top 256 (b := S - 8#64) (by bv_omega) $$ Hs
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x40b487#64 := ⟨_, rfl⟩
  xstep Hc with P1 writes (bytesOf 8 ra)
  all_goals try (rw [h4])
  all_goals try (subst hra; xd7m)
  have M := xjd7_li (n := 0) (E := E) (Φ := Φ) (pm := pm) (os := os) (S := S) (j := S + 0x60#64) (ra := ra)
    (d := 12) (v := 0x42a320) (bs := bs ++ Jit.liB 14 (0xfff9000000000000#64).toInt ++ Jit.liB 15 (0xfffa000000000000#64).toInt ++ Jit.liB 13 0x413a20) (Or.inl rfl) hcfg hrip (by xd7r [h4]) hS hsl (by xd7r [h4]) (by xrg) (by xd7r [])
    (by decide) (by decide) (by decide) (by (try simp only [List.length_append]); omega)
  try simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] at M
  ihave Hz := (slots_zero (a := S - BitVec.ofNat 64 0))
  iapply M $$ HR HΦ Hs P1 Hz Hos HB
  iintro %f2 %hr Hs Hos HB
  subst hra
  obtain ⟨hcfg, hrip, h4, h14⟩ := xjd7_ret (Gr := f .GPR) (sp := S - 8#64) (sp' := S) (p := p) hr (by xd7r [h14]) (by bv_omega)
  clear M
  generalize hG1 : f2 .GPR = G1 at *
  iapply K $$ %f2 %⟨hcfg, hrip, by rw [hG1]; exact h4, by rw [hG1]; exact h14⟩ Hs Hos HB

end SafeJIT.X86.Sep
