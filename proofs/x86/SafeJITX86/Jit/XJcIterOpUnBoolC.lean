import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpUnBoolB

/-! # `xji_case`, unary operators with bool feedback: the grow path of the inline `put8(1)`
(`0x411021` → `0x410e51`) -/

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
/-- The `rbx, rbp, r12, r13, r14` clause of `xjo7uI` from `hgpr` and `hV`. -/
macro "xj7v" : tactic => `(tactic| (intro i hi; rcases hi with rfl | rfl | rfl | rfl | rfl <;>
  (rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne]); exact hV _ (by decide))))

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 4000000 in
/-- `0x411031`: `cap = nc; buf = xrealloc(buf, nc)`, then back to `0x410e51`. -/
theorem xjo7u_G1 {f : Regs} {V : Vector (BitVec 64) 16} {pm : Perm} {S p pmp b : Addr} {os : OS}
    {nl k cap nc : Nat} {i : Jit.JIn} {sc : Jit.JS}
    (hI : xjo7uI V 0x411031#64 S f) (h15 : (f .GPR)[15]! = BitVec.ofNat 64 sc.buf.length)
    (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc) (h0 : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 nc)
    (h5 : V[5]! = BitVec.ofNat 64 k)
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat) (hk : k < sc.stype.length) (hkn : nl + k < 2 ^ 20)
    (hlt : sc.buf.length < nc) (hbc : sc.buf.length ≤ cap) (hcap : nc ≤ max 4096 (2 * (sc.buf.length + 1)))
    (hn1 : nc < 2 ^ 31) (hl : sc.buf.length + 64 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ bytesQ (p + 20#64) .discard rwPerm (bytesOf 4 (BitVec.ofNat 32 nl)) -∗
      slots (S - 2056#64) 257 -∗ bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗
      bytesAt (S + 8#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 k)) -∗ xjOs os -∗
      ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 sc.buf.length) -∗
      ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap sc.buf -∗
      (∀ bs, xjBuf (S + 0x60#64) bs -∗ xjSt (S + 0x60#64) pmp { sc with buf := bs }) -∗
      xjo7uK E Φ V S p pmp k os
        { (Jit.jexec (Jit.emit 0 1 0x89 0 true 3 (((nl + k) * 8 : Nat) : Int)) i
            { sc with buf := sc.buf ++ [1] }).2 with
          stype := sc.stype.set k 3, ssrc := sc.ssrc.set k (-1) } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h4, hV⟩ := hI
  iintro #HR #HΦ #Hnl Hs Hp H8 Hos Hpb Hlen Hcap Bc Kst K
  ihave #Hc := (rtCtx_text.trans xjo7u_g_code) $$ HR
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 8 (S + 0x60#64 + 8#64)]
  xstep Hc with Hpb (v := b)
  all_goals try (rw [h4])
  all_goals try xd7m
  have e0 : gpr32 f 0 = BitVec.ofNat 32 nc := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h0
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 20#64)]
  xstep Hc with Hcap writes (bytesOf 4 (BitVec.ofNat 32 nc))
  all_goals try (rw [h4])
  all_goals try (rw [e0])
  all_goals try xd7m
  ihave ⟨Hs, %S1, P1⟩ := x14_top 256 (b := S - 8#64) (by bv_omega) $$ Hs
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x41103f#64 := ⟨_, rfl⟩
  xstep Hc with P1 writes (bytesOf 8 ra)
  all_goals try (rw [h4])
  all_goals try (subst hra; xd7m)
  have M := xjd7_xr (E := E) (Φ := Φ) (pm := pm) (os := os) (S := S) (ra := ra) (b := b) (cap := cap)
    (nc := nc) (bs := sc.buf) hcfg hrip (by xd7r [h4]) hsl (by xd7r []) (by xd7r [h6]) (by omega) (by omega) hn1
  iapply M $$ HR HΦ Hs P1 Hos Bc
  iintro %f2 %hr Hs Hos Bc
  have k15 : (f2 .GPR)[15]! = BitVec.ofNat 64 sc.buf.length := by rw [hr.2.2.2 15 (by decide)]; xd7r [h15]
  have hV2 : ∀ i, (i = 3 ∨ i = 5 ∨ i = 12 ∨ i = 13 ∨ i = 14) → (f2 .GPR)[i]! = V[i]! := by
    intro i hi; rw [hr.2.2.2 i (xjo7u_cs hi)]
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hV _ (by decide))
  have k4 : (f2 .GPR)[4]! = S := by rw [hr.2.2.1]; bv_omega
  have hc2 := hr.1
  have hr2 := hr.2.1
  subst hra
  clear hgpr hrip hcfg M hr hV
  generalize hb2 : (f2 .GPR)[0]! = b2 at *
  generalize hG2 : f2 .GPR = G2 at *
  rename_i hV0
  have hV := hV2
  xstep Hc with Hpb writes (bytesOf 8 b2)
  all_goals try (rw [k4])
  all_goals try (rw [hb2])
  all_goals try xd7m
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  iapply xjo7u_E (E := E) (Φ := Φ) (f := f2) (V := V) (pm := pm) (S := S) (p := p) (pmp := pmp) (b := b2) (os := os)
    (nl := nl) (k := k) (cap := nc) (i := i) (sc := sc)
    ⟨hcfg, hrip, by xd7r [k4], by xj7v⟩ (by xd7r [hb2]) (by xd7r [k15]) h5 hS hsl hk hkn hlt hcap hl $$ HR HΦ Hnl
    Hs Hp H8 Hos Hpb Hlen Hcap Bc Kst K

set_option maxHeartbeats 4000000 in
/-- `0x411021` (`len == cap`): `nc = len ? 2 * len : 4096`, then `0x411031`. -/
theorem xjo7u_G {f : Regs} {V : Vector (BitVec 64) 16} {pm : Perm} {S p pmp b : Addr} {os : OS}
    {nl k cap : Nat} {i : Jit.JIn} {sc : Jit.JS}
    (hI : xjo7uI V 0x411021#64 S f) (h15 : (f .GPR)[15]! = BitVec.ofNat 64 sc.buf.length)
    (h5 : V[5]! = BitVec.ofNat 64 k)
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat) (hk : k < sc.stype.length) (hkn : nl + k < 2 ^ 20)
    (heq : sc.buf.length = cap) (hl : sc.buf.length + 64 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ bytesQ (p + 20#64) .discard rwPerm (bytesOf 4 (BitVec.ofNat 32 nl)) -∗
      slots (S - 2056#64) 257 -∗ bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗
      bytesAt (S + 8#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 k)) -∗ xjOs os -∗
      ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 sc.buf.length) -∗
      ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap sc.buf -∗
      (∀ bs, xjBuf (S + 0x60#64) bs -∗ xjSt (S + 0x60#64) pmp { sc with buf := bs }) -∗
      xjo7uK E Φ V S p pmp k os
        { (Jit.jexec (Jit.emit 0 1 0x89 0 true 3 (((nl + k) * 8 : Nat) : Int)) i
            { sc with buf := sc.buf ++ [1] }).2 with
          stype := sc.stype.set k 3, ssrc := sc.ssrc.set k (-1) } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h4, hV⟩ := hI
  iintro #HR #HΦ #Hnl Hs Hp H8 Hos Hpb Hlen Hcap Bc Kst K
  ihave #Hc := (rtCtx_text.trans xjo7u_g_code) $$ HR
  generalize hG : f .GPR = G0 at *
  have q15 : gpr32 f 15 = BitVec.ofNat 32 sc.buf.length := by
    unfold gpr32; rw [hG, h15]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  xstep Hc
  xstep Hc
  rw [q15] at hrip
  by_cases hz : sc.buf.length = 0
  · rw [if_pos (by rw [hz]; decide)] at hrip
    xstep Hc
    xstep Hc
    xstep Hc
    iapply xjo7u_G1 (E := E) (Φ := Φ) (f := f) (V := V) (pm := pm) (S := S) (p := p) (pmp := pmp) (b := b)
      (os := os) (nl := nl) (k := k) (cap := cap) (nc := 4096) (i := i) (sc := sc)
      ⟨hcfg, hrip, by xd7r [h4], by xj7v⟩ (by xd7r [h15]) (by xd7r []) (by xd7r []) h5 hS hsl hk hkn
      (by omega) (by omega) (by omega) (by omega) hl $$ HR HΦ Hnl Hs Hp H8 Hos Hpb Hlen Hcap Bc Kst K
  · have hz0 : BitVec.ofBool (BitVec.ofNat 32 sc.buf.length == 0) = 0#1 := by
      rw [xjd7_nzc (by omega)]; exact hz
    rw [if_neg (by rw [hz0]; decide)] at hrip
    xstep Hc
    have p0 : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (2 * sc.buf.length) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h15]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add]; omega
    have p0' : gpr32 f 0 = BitVec.ofNat 32 (2 * sc.buf.length) := p0
    have hsx2 := cs_sext_ofNat (a := 2 * sc.buf.length) (by omega)
    xstep Hc
    rw [p0', hsx2] at hgpr
    iapply xjo7u_G1 (E := E) (Φ := Φ) (f := f) (V := V) (pm := pm) (S := S) (p := p) (pmp := pmp) (b := b)
      (os := os) (nl := nl) (k := k) (cap := cap) (nc := 2 * sc.buf.length) (i := i) (sc := sc)
      ⟨hcfg, hrip, by xd7r [h4], by xj7v⟩ (by xd7r [h15]) (by xd7r [])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h15]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add]; omega) h5 hS hsl hk hkn
      (by omega) (by omega) (by omega) (by omega) hl $$ HR HΦ Hnl Hs Hp H8 Hos Hpb Hlen Hcap Bc Kst K

end SafeJIT.X86.Sep
