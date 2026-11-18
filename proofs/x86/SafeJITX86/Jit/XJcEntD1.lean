import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcEntD0
import SafeJITX86.Jit.Xh14Tac

/-! # The entry of `jit_compile`, part D: `sub rsp, 8` and `mov rbp, rdi` (`0x40b395` → `0x40b400`) -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

set_option hygiene false in
/-- A register fact from the current `hgpr` and the given facts. -/
macro "xd7r" " [" hs:term,* "]" : tactic => `(tactic| (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne,
  vector_set!_getElem!_self, BitVec.xor_self, $[$hs:term],*]; (try bv_omega)))

set_option hygiene false in
macro "xd7a" : tactic => `(tactic| first | rfl | bv_omega)

set_option hygiene false in
/-- Side goals of a memory access at an address equal to the resource's. -/
macro "xd7m" : tactic => `(tactic| first
  | exact x14_canon huser (by simp) (by xd7a)
  | exact x14_readable hdat hfit rfl (by simp) (by xd7a)
  | exact x14_writable hdat hfit rfl (by simp) (by xd7a)
  | exact x14_loadW hdat hfit (by xd7a)
  | exact x14_writes _ (by xd7a) (by simp)
  | exact x14_store hdat (by simp) (by decide) _ (by xd7a))

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x40b395`: `emit(j, 0, 1, 0x83, 5, false, RSP, 0)` (the `sub rsp` of `ALUI8`). -/
theorem xjd7_sa {f : Regs} {pm : Perm} {S p : Addr} {os : OS} {bs : List Byte}
    (hI : xjd7I p 0x40b395#64 S f) (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hl : bs.length + 16 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗ xjBuf (S + 0x60#64) bs -∗
      (∀ f', ⌜xjd7I p 0x40b3b8#64 (S - 16#64) f'⌝ -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗
        xjBuf (S + 0x60#64) (bs ++ Jit.emitB 0 1 0x83 5 false 4 0) -∗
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
  all_goals try (subst hz0; xq)
  xstep Hc
  xstep Hc
  xstep Hc
  obtain ⟨z4, hz4⟩ : ∃ v : BitVec 64, v = 4#64 := ⟨_, rfl⟩
  xstep Hc with P2 writes (bytesOf 8 z4)
  all_goals try (rw [h4])
  all_goals try (subst hz4; xq)
  xstep Hc
  xstep Hc
  xstep Hc
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x40b3b8#64 := ⟨_, rfl⟩
  xstep Hc with P3 writes (bytesOf 8 ra)
  all_goals try (rw [h4])
  all_goals try (subst hra; xq)
  have M := xjd7_em (n := 2) (E := E) (Φ := Φ) (pm := pm) (os := os) (S := S) (j := S + 0x60#64) (ra := ra)
    (bs := bs) (pfx := 0) (w := 1) (opc := 0x83) (reg := 5) (rm := 4) (mem := false) (disp := 0)
    (va := z4) (vd := z0) (Or.inl rfl) hcfg hrip (by xd7r [h4]) hS hsl
    (by xd7r [h4]) (by xrg) (by xrg) (by xrg) (by xrg) (by xrg)
    (by rw [hz4]; decide) (by rw [hz0]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hl
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] at M
  rw [show S - BitVec.ofNat 64 16 + 8#64 = S - 8#64 by bv_omega,
    show S - BitVec.ofNat 64 16 + 16#64 = S by bv_omega] at M
  ihave Hz := (slots_zero (a := S))
  iapply M $$ HR HΦ Hs P3 P2 P1 Hz Hos HB
  iintro %f2 %hr Hs Hos HB
  subst hra
  iapply K $$ %f2 %(xjd7_ret (Gr := f .GPR) (sp := S - 24#64) hr (by xd7r [h14]) (by bv_omega)) Hs Hos HB

set_option maxHeartbeats 1000000 in
theorem xjd7_sb2 {f : Regs} {pm : Perm} {S p b : Addr} {os : OS} {bs : List Byte} {cap : Nat}
    (hI : xjd7I p 0x40b3d2#64 S f) (h0 : (f .GPR)[0]! = b) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 bs.length)
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat) (hlt : bs.length < cap)
    (hcap : cap ≤ max 4096 (2 * (bs.length + 1))) (hl : bs.length + 32 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗
      ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f', ⌜xjd7I p 0x40b400#64 (S - 16#64) f'⌝ -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗
        xjBuf (S + 0x60#64) (bs ++ [8] ++ Jit.emitB 0 1 0x89 7 false 5 0) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h4, h14⟩ := hI
  iintro #HR #HΦ Hs Hos Hpb Hlen Hcap Bc K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave #Hc := xje_cC $$ Ht
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  generalize hG : f .GPR = G0 at *
  xstep Hc
  rw [ptsN_eq_bytes 1 _ vc]
  xstep Hc with Hb writes (bytesOf 1 (8 : Byte))
  all_goals try (rw [h0, h3])
  all_goals try xd7m
  xstep Hc
  xstep Hc
  have e2 : gpr32 f 2 = BitVec.ofNat 32 (bs.length + 1) := by
    unfold gpr32; xd7r [h3]
    try (apply BitVec.eq_of_toNat_eq; simp; omega)
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 16#64)]
  xstep Hc with Hlen writes (bytesOf 4 (BitVec.ofNat 32 (bs.length + 1)))
  all_goals try (rw [h4])
  all_goals try (rw [e2])
  all_goals try xd7m
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %S1, P1⟩ := x14_top 256 (b := S - 8#64) (by bv_omega) $$ Hs
  ihave ⟨Hs, %S2, P2⟩ := x14_top 255 (b := S - 16#64) (by bv_omega) $$ Hs
  ihave ⟨Hs, %S3, P3⟩ := x14_top 254 (b := S - 24#64) (by bv_omega) $$ Hs
  obtain ⟨z0, hz0⟩ : ∃ v : BitVec 64, v = 0#64 := ⟨_, rfl⟩
  xstep Hc with P1 writes (bytesOf 8 z0)
  all_goals try (rw [h4])
  all_goals try (subst hz0; xd7m)
  obtain ⟨z5, hz5⟩ : ∃ v : BitVec 64, v = 5#64 := ⟨_, rfl⟩
  xstep Hc with P2 writes (bytesOf 8 z5)
  all_goals try (rw [h4])
  all_goals try (subst hz5; xd7m)
  xstep Hc
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x40b400#64 := ⟨_, rfl⟩
  xstep Hc with P3 writes (bytesOf 8 ra)
  all_goals try (rw [h4])
  all_goals try (subst hra; xd7m)
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ %(8 : Byte) Hb
  rw [← xp_byte bs 8]
  ihave HB := xjd7_cl (j := S + 0x60#64) (bs := bs ++ [8]) (by simp; omega) (by simp; omega) $$ Hpb
    [Hlen] Hcap Bc
  · rw [show (bs ++ [(8 : Byte)]).length = bs.length + 1 by simp]; iexact Hlen
  have M := xjd7_em (n := 2) (E := E) (Φ := Φ) (pm := pm) (os := os) (S := S) (j := S + 0x60#64) (ra := ra)
    (bs := bs ++ [8]) (pfx := 0) (w := 1) (opc := 0x89) (reg := 7) (rm := 5) (mem := false) (disp := 0)
    (va := z5) (vd := z0) (Or.inl rfl) hcfg hrip (by xd7r [h4]) hS hsl
    (by xd7r [h4]) (by xrg) (by xrg) (by xrg) (by xrg) (by xrg)
    (by rw [hz5]; decide) (by rw [hz0]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp; omega)
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] at M
  rw [show S - BitVec.ofNat 64 16 + 8#64 = S - 8#64 by bv_omega,
    show S - BitVec.ofNat 64 16 + 16#64 = S by bv_omega] at M
  ihave Hz := (slots_zero (a := S))
  iapply M $$ HR HΦ Hs P3 P2 P1 Hz Hos HB
  iintro %f2 %hr Hs Hos HB
  subst hra
  iapply K $$ %f2 %(xjd7_ret (Gr := f .GPR) (sp := S - 24#64) hr (by xd7r [h14]) (by bv_omega)) Hs Hos HB

end SafeJIT.X86.Sep
