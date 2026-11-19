import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpUnBoolC

/-! # `xji_case`, unary operators with bool feedback: the `ALUI8` emit and the `put8(1)` dispatch
(`0x40d913` → `0x40d951` / `0x40db21`) -/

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
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x40d913`: `emit(j, 0, 1, 0x83, 6, false, 0, 0)`, then the inline `put8(1)`. -/
theorem xjo7u_D {f : Regs} {V : Vector (BitVec 64) 16} {pm : Perm} {S p pmp : Addr} {os : OS}
    {nl k : Nat} {i : Jit.JIn} {sb : Jit.JS}
    (hI : xjo7uI V 0x40d913#64 S f) (h5 : V[5]! = BitVec.ofNat 64 k)
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat) (hk : k < sb.stype.length) (hkn : nl + k < 2 ^ 20)
    (hl : sb.buf.length + 128 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ bytesQ (p + 20#64) .discard rwPerm (bytesOf 4 (BitVec.ofNat 32 nl)) -∗
      slots (S - 2056#64) 257 -∗ bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗
      bytesAt (S + 8#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 k)) -∗ xjOs os -∗ xjSt (S + 0x60#64) pmp sb -∗
      xjo7uK E Φ V S p pmp k os
        { (Jit.jexec (Jit.emit 0 1 0x89 0 true 3 (((nl + k) * 8 : Nat) : Int)) i
            { sb with buf := sb.buf ++ Jit.emitB 0 1 0x83 6 false 0 0 ++ [1] }).2 with
          stype := sb.stype.set k 3, ssrc := sb.ssrc.set k (-1) } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h4, hV⟩ := hI
  iintro #HR #HΦ #Hnl Hs Hp H8 Hos Hst K
  ihave ⟨HB, Kst⟩ := xjo5_st_buf $$ Hst
  ihave #Hc := (rtCtx_text.trans xjo7u_a_code) $$ HR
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
  xstep Hc with P2 writes (bytesOf 8 z0)
  all_goals try (rw [h4])
  all_goals try (subst hz0; xq)
  xstep Hc
  xstep Hc
  xstep Hc
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x40d936#64 := ⟨_, rfl⟩
  xstep Hc with P3 writes (bytesOf 8 ra)
  all_goals try (rw [h4])
  all_goals try (subst hra; xq)
  have M := xjd7_em (n := 2) (E := E) (Φ := Φ) (pm := pm) (os := os) (S := S) (j := S + 0x60#64) (ra := ra)
    (bs := sb.buf) (pfx := 0) (w := 1) (opc := 0x83) (reg := 6) (rm := 0) (mem := false) (disp := 0)
    (va := z0) (vd := z0) (Or.inl rfl) hcfg hrip (by xd7r [h4]) hS hsl
    (by xd7r [h4]) (by xrg) (by xrg) (by xrg) (by xrg) (by xrg)
    (by rw [hz0]; decide) (by rw [hz0]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] at M
  rw [show S - BitVec.ofNat 64 16 + 8#64 = S - 8#64 by bv_omega,
    show S - BitVec.ofNat 64 16 + 16#64 = S by bv_omega] at M
  ihave Hz := (slots_zero (a := S))
  iapply M $$ HR HΦ Hs P3 P2 P1 Hz Hos HB
  iintro %f2 %hr Hs Hos HB
  subst hra
  have hI2 := xjo7u_ret (V := V) (sp := S - 24#64) hr (by xj7v) (show S - 24#64 + 8#64 = S - 16#64 by bv_omega)
  clear hgpr hrip hcfg M hr hV
  obtain ⟨hcfg, hrip, h4, hV⟩ := hI2
  have hEl := xp_emitB_len 0 1 0x83 6 false 0 0
  generalize hbs : sb.buf ++ Jit.emitB 0 1 0x83 6 false 0 0 = bs at *
  have hbl : bs.length ≤ sb.buf.length + 10 := by rw [← hbs, List.length_append]; omega
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hbc, Bc⟩ := xp_gbuf_len $$ Bc
  generalize hG1 : f2 .GPR = G1 at *
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 16#64)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (rw [h4])
  all_goals try xd7m
  ihave ⟨Hs, %w1, P1⟩ := x14_top 256 (b := S - 8#64) (by bv_omega) $$ Hs
  ihave ⟨Hs, %w2, P2⟩ := x14_top 255 (b := S - 16#64) (by bv_omega) $$ Hs
  xstep Hc with P2 (v := w2)
  all_goals try (rw [h4])
  all_goals try xd7m
  xstep Hc with P1 (v := w1)
  all_goals try (rw [h4])
  all_goals try xd7m
  ihave Hs := x14_untop 255 (b := S - 16#64) (by bv_omega) $$ Hs P2
  ihave Hs := x14_untop 256 (b := S - 8#64) (by bv_omega) $$ Hs P1
  have hsx := cs_sext_ofNat (a := bs.length) (by omega)
  have e15 : gpr32 f2 15 = BitVec.ofNat 32 bs.length := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsx]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have g15 : (f2 .GPR)[15]! = BitVec.ofNat 64 bs.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsx]
  have g4 : (f2 .GPR)[4]! = S := by xd7r [h4]
  have gV : ∀ i, (i = 3 ∨ i = 5 ∨ i = 12 ∨ i = 13 ∨ i = 14) → (f2 .GPR)[i]! = V[i]! := by xj7v
  clear hgpr hV
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 20#64)]
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (rw [h4])
  all_goals try xd7m
  xstep Hc
  rw [e15] at hrip
  have m15 : (f2 .GPR)[15]! = BitVec.ofNat 64 bs.length := by rw [hgpr]; exact g15
  have m4 : (f2 .GPR)[4]! = S := by rw [hgpr]; exact g4
  have hV : ∀ i, (i = 3 ∨ i = 5 ∨ i = 12 ∨ i = 13 ∨ i = 14) → (f2 .GPR)[i]! = V[i]! := by
    intro i hi; rw [hgpr]; exact gV i hi
  clear hgpr hzf hsf hpf hcf hof gV
  generalize hG2 : f2 .GPR = G2 at *
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases heq : bs.length = cap
  · rw [if_pos (by rw [xjd7_eqc (by omega) (by omega)]; exact heq)] at hrip
    iapply xjo7u_G (E := E) (Φ := Φ) (f := f2) (V := V) (pm := pm) (S := S) (p := p) (pmp := pmp) (b := b)
      (os := os) (nl := nl) (k := k) (cap := cap) (i := i)
      (sc := { sb with buf := bs })
      ⟨hcfg, hrip, by rw [hG2]; exact m4, by rw [hG2]; exact hV⟩ (by rw [hG2]; exact m15) h5 hS hsl hk hkn
      heq (show bs.length + 64 < 2 ^ 29 by omega) $$ HR HΦ Hnl Hs Hp H8 Hos Hpb Hlen Hcap Bc Kst K
  · rw [if_neg (by rw [xjd7_eqc (by omega) (by omega)]; exact heq)] at hrip
    rw [ptsN_eq_bytes 8 (S + 0x60#64 + 8#64)]
    xstep Hc with Hpb (v := b)
    all_goals try (rw [m4])
    all_goals try xd7m
    ihave Hpb := ptsN_of_bytes $$ Hpb
    iapply xjo7u_E (E := E) (Φ := Φ) (f := f2) (V := V) (pm := pm) (S := S) (p := p) (pmp := pmp) (b := b)
      (os := os) (nl := nl) (k := k) (cap := cap) (i := i)
      (sc := { sb with buf := bs })
      ⟨hcfg, hrip, by xd7r [m4], by xj7v⟩ (by xd7r []) (by xd7r [m15]) h5 hS hsl hk hkn
      (show bs.length < cap by omega) (show cap ≤ max 4096 (2 * (bs.length + 1)) by omega)
      (show bs.length + 64 < 2 ^ 29 by omega) $$ HR HΦ Hnl Hs Hp H8 Hos Hpb Hlen Hcap Bc Kst K

end SafeJIT.X86.Sep
