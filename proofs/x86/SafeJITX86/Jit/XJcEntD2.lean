import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcEntD1

/-! # The entry of `jit_compile`, part D: the first `put(j, 8)` (`0x40b3b8` → `0x40b400`) -/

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

theorem xjd7_eqc {a c : Nat} (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) :
    (BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 c == 0) = 1#1) = (a = c) := by
  by_cases h : a = c
  · subst h; simp
  · have : BitVec.ofNat 32 a - BitVec.ofNat 32 c ≠ 0 := by
      intro e; apply h; have := congrArg BitVec.toNat e; simp at this; omega
    have h2 : (BitVec.ofNat 32 a - BitVec.ofNat 32 c == 0#32) = false := by simpa using this
    simp [h2, h]

theorem xjd7_nzc {a : Nat} (ha : a < 2 ^ 32) :
    (BitVec.ofBool (BitVec.ofNat 32 a == 0) = 0#1) = (a ≠ 0) := by
  by_cases h : a = 0
  · subst h; simp
  · have : BitVec.ofNat 32 a ≠ 0 := by
      intro e; apply h; have := congrArg BitVec.toNat e; simp at this; omega
    have h2 : (BitVec.ofNat 32 a == 0#32) = false := by simpa using this
    simp [h2, h]

set_option maxHeartbeats 2000000 in
/-- `0x40ce24`: the grow path of the first `put`: `xrealloc` the buffer to `nc` bytes. -/
theorem xjd7_sbg {f : Regs} {pm : Perm} {S p b : Addr} {os : OS} {bs : List Byte} {cap nc : Nat}
    (hI : xjd7I p 0x40ce24#64 S f) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 bs.length)
    (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc) (h0 : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 nc)
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat) (hlt : bs.length < nc) (hbc : bs.length ≤ cap)
    (hcap : nc ≤ max 4096 (2 * (bs.length + 1))) (hn1 : nc < 2 ^ 31) (hl : bs.length + 32 < 2 ^ 29) :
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
  ihave #Hc := xje_cG2 $$ Ht
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 8 (S + 0x60#64 + 8#64)]
  xstep Hc with Hpb (v := b)
  all_goals try (rw [h4])
  all_goals try xd7m
  have e0 : gpr32 f 0 = BitVec.ofNat 32 nc := by unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h0
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 20#64)]
  xstep Hc with Hcap writes (bytesOf 4 (BitVec.ofNat 32 nc))
  all_goals try (rw [h4])
  all_goals try (rw [e0])
  all_goals try xd7m
  ihave ⟨Hs, %S1, P1⟩ := x14_top 256 (b := S - 8#64) (by bv_omega) $$ Hs
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x40ce32#64 := ⟨_, rfl⟩
  xstep Hc with P1 writes (bytesOf 8 ra)
  all_goals try (rw [h4])
  all_goals try (subst hra; xd7m)
  have M := xjd7_xr (E := E) (Φ := Φ) (pm := pm) (os := os) (S := S) (ra := ra) (b := b) (cap := cap)
    (nc := nc) (bs := bs) hcfg hrip (by xd7r [h4]) hsl (by xd7r []) (by xd7r [h6]) (by omega) (by omega) hn1
  iapply M $$ HR HΦ Hs P1 Hos Bc
  iintro %f2 %hr Hs Hos Bc
  have k3 : (f2 .GPR)[3]! = BitVec.ofNat 64 bs.length := by rw [hr.2.2.2 3 (by decide)]; xd7r [h3]
  have k14 : (f2 .GPR)[14]! = p := by rw [hr.2.2.2 14 (by decide)]; xd7r [h14]
  have k4 : (f2 .GPR)[4]! = S := by rw [hr.2.2.1]; bv_omega
  have hc2 := hr.1
  have hr2 := hr.2.1
  subst hra
  clear hgpr hrip hcfg M hr
  generalize hb2 : (f2 .GPR)[0]! = b2 at *
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc with Hpb writes (bytesOf 8 b2)
  all_goals try (rw [k4])
  all_goals try (rw [hb2])
  all_goals try xd7m
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  iapply xjd7_sb2 (E := E) (Φ := Φ) (f := f) (pm := pm) (S := S) (p := p) (b := b2) (os := os) (bs := bs) (cap := nc)
    ⟨hcfg, hrip, by xd7r [k4], by xd7r [k14]⟩ (by xd7r [hb2]) (by xd7r [k3]) hS hsl hlt hcap hl $$ HR HΦ Hs Hos
    Hpb Hlen Hcap Bc K

set_option maxHeartbeats 2000000 in
/-- `0x40b3b8`: `put(j, 8)` (the `mov rbp, rdi` REX.W) and `emit(j, 0, 1, 0x89, RDI, false, RBP, 0)`. -/
theorem xjd7_sb {f : Regs} {pm : Perm} {S p : Addr} {os : OS} {bs : List Byte}
    (hI : xjd7I p 0x40b3b8#64 (S - 16#64) f) (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hl : bs.length + 32 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗ xjBuf (S + 0x60#64) bs -∗
      (∀ f', ⌜xjd7I p 0x40b400#64 (S - 16#64) f'⌝ -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗
        xjBuf (S + 0x60#64) (bs ++ [8] ++ Jit.emitB 0 1 0x89 7 false 5 0) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h4, h14⟩ := hI
  iintro #HR #HΦ Hs Hos HB K
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hbc, Bc⟩ := xp_gbuf_len $$ Bc
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave #Hc := xje_cC $$ Ht
  generalize hG : f .GPR = G0 at *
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
  have e3 : gpr32 f 3 = BitVec.ofNat 32 bs.length := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsx]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have g3 : (f .GPR)[3]! = BitVec.ofNat 64 bs.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsx]
  have g4 : (f .GPR)[4]! = S := by xd7r [h4]
  have g14 : (f .GPR)[14]! = p := by xd7r [h14]
  clear hgpr
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 20#64)]
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (rw [h4])
  all_goals try xd7m
  xstep Hc
  rw [e3] at hrip
  have m3 : (f .GPR)[3]! = BitVec.ofNat 64 bs.length := by rw [hgpr]; exact g3
  have m4 : (f .GPR)[4]! = S := by rw [hgpr]; exact g4
  have m14 : (f .GPR)[14]! = p := by rw [hgpr]; exact g14
  clear hgpr hzf hsf hpf hcf hof
  generalize hG1 : f .GPR = G1 at *
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases heq : bs.length = cap
  · rw [if_pos (by rw [xjd7_eqc (by omega) (by omega)]; exact heq)] at hrip
    ihave #Hc2 := xje_cG2 $$ Ht
    have q3 : gpr32 f 3 = BitVec.ofNat 32 bs.length := by
      unfold gpr32; rw [hG1, m3]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    xstep Hc2
    xstep Hc2
    rw [q3] at hrip
    have n3 : (f .GPR)[3]! = BitVec.ofNat 64 bs.length := by rw [hgpr]; exact m3
    have n4 : (f .GPR)[4]! = S := by rw [hgpr]; exact m4
    have n14 : (f .GPR)[14]! = p := by rw [hgpr]; exact m14
    clear hgpr hzf hsf hpf hcf hof
    generalize hG2 : f .GPR = G2 at *
    by_cases hz : bs.length = 0
    · rw [if_neg (by rw [xjd7_nzc (by omega)]; exact fun h => h hz)] at hrip
      xstep Hc2
      xstep Hc2
      iapply xjd7_sbg (E := E) (Φ := Φ) (f := f) (pm := pm) (S := S) (p := p) (b := b) (os := os) (bs := bs)
        (cap := cap) (nc := 4096)
        ⟨hcfg, hrip, by xd7r [n4], by xd7r [n14]⟩ (by xd7r [n3]) (by xd7r []) (by xd7r []) hS hsl (by omega) hbc
        (by omega) (by omega) hl $$ HR HΦ Hs Hos Hpb Hlen Hcap Bc K
    · rw [if_pos (by rw [xjd7_nzc (by omega)]; exact hz)] at hrip
      xstep Hc2
      have p0 : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (2 * bs.length) := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, n3]
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add]; omega
      have p0' : gpr32 f 0 = BitVec.ofNat 32 (2 * bs.length) := p0
      have hsx2 := cs_sext_ofNat (a := 2 * bs.length) (by omega)
      xstep Hc2
      rw [p0', hsx2] at hgpr
      xstep Hc2
      iapply xjd7_sbg (E := E) (Φ := Φ) (f := f) (pm := pm) (S := S) (p := p) (b := b) (os := os) (bs := bs)
        (cap := cap) (nc := 2 * bs.length)
        ⟨hcfg, hrip, by xd7r [n4], by xd7r [n14]⟩ (by xd7r [n3]) (by xd7r [])
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, n3]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add]; omega) hS hsl (by omega) hbc
        (by omega) (by omega) hl $$ HR HΦ Hs Hos Hpb Hlen Hcap Bc K
  · rw [if_neg (by rw [xjd7_eqc (by omega) (by omega)]; exact heq)] at hrip
    rw [ptsN_eq_bytes 8 (S + 0x60#64 + 8#64)]
    xstep Hc with Hpb (v := b)
    all_goals try (rw [m4])
    all_goals try xd7m
    ihave Hpb := ptsN_of_bytes $$ Hpb
    iapply xjd7_sb2 (E := E) (Φ := Φ) (f := f) (pm := pm) (S := S) (p := p) (b := b) (os := os) (bs := bs) (cap := cap)
      ⟨hcfg, hrip, by xd7r [m4], by xd7r [m14]⟩ (by xd7r []) (by xd7r [m3]) hS hsl (by omega) (by omega) hl $$ HR HΦ Hs Hos
      Hpb Hlen Hcap Bc K

end SafeJIT.X86.Sep
