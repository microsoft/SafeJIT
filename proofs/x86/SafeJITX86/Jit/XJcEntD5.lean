import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcEntD4

/-! # The entry of `jit_compile`, part D: the epilogue's `POP` loop (`0x40b5a7`) -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

theorem xjd7_eq64 {x y : BitVec 64} : (BitVec.ofBool (x - y == 0) = 1#1) = (x = y) := by
  by_cases h : x = y
  · subst h; simp
  · have : x - y ≠ 0 := by intro e; apply h; bv_omega
    have h2 : (x - y == 0#64) = false := by simpa using this
    simp [h2, h]

/-- After a `POP` byte of the loop (`0x40b588`): the next table entry, or the loop's exit. -/
def xjd7Nx (S p a : Addr) (len : Nat) (r13 : BitVec 64) (r15 : BitVec 32) (f : Regs) : Prop :=
  Cfg f ∧ (f .GPR)[4]! = S ∧ (f .GPR)[14]! = p ∧ (f .GPR)[15]!.setWidth 32 = r15 ∧
  (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (len + 1) ∧
  (if a = 0x4139b0#64 then f .RIP = 0x40b60a#64 ∧ (f .GPR)[13]! = r13
   else f .RIP = 0x40b5a7#64 ∧ (f .GPR)[5]! = a - 4#64)

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 2000000 in
/-- `0x40b588`: store the `POP` byte `bl` and step the table pointer. -/
theorem xjd7_la1 {f : Regs} {pm : Perm} {S p a b : Addr} {bs : List Byte} {cap : Nat} {y : Byte}
    {r13 : BitVec 64} {c15 : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40b588#64) (h4 : (f .GPR)[4]! = S) (h14 : (f .GPR)[14]! = p)
    (h5 : (f .GPR)[5]! = a) (h7 : (f .GPR)[7]! = b) (h13e : (f .GPR)[13]! = r13)
    (h15 : (f .GPR)[15]!.setWidth 32 = c15)
    (h13 : r13.setWidth 32 = BitVec.ofNat 32 bs.length) (h3 : (f .GPR)[3]!.setWidth 8 = y)
    (hlt : bs.length < cap) (hl : bs.length + 32 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗ gbuf b cap bs -∗
      (∀ f', ⌜xjd7Nx S p a bs.length r13 c15 f' ∧ (f' .GPR)[7]! = b⌝ -∗
        ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (bs.length + 1)) -∗
        gbuf b cap (bs ++ [y]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst h13e h15
  iintro #HR Hlen Bc K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave #Hc := xje_cC $$ Ht
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  have hsx := cs_sext_ofNat (a := bs.length) (by omega)
  have g13 : gpr32 f 13 = BitVec.ofNat 32 bs.length := h13
  generalize hG : f .GPR = G0 at *
  xstep Hc
  rw [g13, hsx] at hgpr
  xstep Hc
  have e3 : (f .GPR)[3]!.setWidth 8 = y := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h3
  rw [ptsN_eq_bytes 1 _ vc]
  xstep Hc with Hb writes (bytesOf 1 y)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h7])
  all_goals try (rw [e3])
  all_goals try (rw [h7])
  all_goals try (rw [h3])
  all_goals try xd7m
  xstep Hc
  have e12 : gpr32 f 12 = BitVec.ofNat 32 (bs.length + 1) := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat h13
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add] at this ⊢; omega
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 16#64)]
  xstep Hc with Hlen writes (bytesOf 4 (BitVec.ofNat 32 (bs.length + 1)))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (rw [e12])
  all_goals try xd7m
  xstep Hc
  xstep Hc
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ %y Hb
  rw [← xp_byte bs y]
  have r12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (bs.length + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat h13
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add] at this ⊢; omega
  by_cases ha : a = 0x4139b0#64
  · rw [if_pos (by rw [h5, xjd7_eq64]; exact ha)] at hrip
    iapply K $$ %f %⟨⟨hcfg, by xd7r [h4], by xd7r [h14], by xd7r [], r12, by
      rw [if_pos ha]; exact ⟨hrip, by xd7r []⟩⟩, by xd7r [h7]⟩ Hlen Bc

  · rw [if_neg (by rw [h5, xjd7_eq64]; exact ha)] at hrip
    xstep Hc
    iapply K $$ %f %⟨⟨hcfg, by xd7r [h4], by xd7r [h14], by xd7r [], by xd7r [r12], by
      rw [if_neg ha]; exact ⟨hrip, by xd7r [h5]⟩⟩, by xd7r [h7]⟩ Hlen Bc

theorem xjd7_zc {a : Nat} (ha : a < 2 ^ 32) :
    (BitVec.ofBool (BitVec.ofNat 32 a == 0) = 1#1) = (a = 0) := by
  by_cases h : a = 0
  · subst h; simp
  · have : BitVec.ofNat 32 a ≠ 0 := by
      intro e; apply h; have := congrArg BitVec.toNat e; simp at this; omega
    have h2 : (BitVec.ofNat 32 a == 0#32) = false := by simpa using this
    simp [h2, h]

theorem xjd7_nec {a c : Nat} (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) :
    (BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 c == 0) = 0#1) = (a ≠ c) := by
  by_cases h : a = c
  · subst h; simp
  · have : BitVec.ofNat 32 a - BitVec.ofNat 32 c ≠ 0 := by
      intro e; apply h; have := congrArg BitVec.toNat e; simp at this; omega
    have h2 : (BitVec.ofNat 32 a - BitVec.ofNat 32 c == 0#32) = false := by simpa using this
    simp [h2, h]

section grow
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 2000000 in
/-- `0x40b5ca`: the loop's grow path: `xrealloc` to `nc` bytes, then store the byte. -/
theorem xjd7_lag {f : Regs} {pm : Perm} {S p a b : Addr} {os : OS} {bs : List Byte} {cap nc : Nat} {y : Byte}
    {r13 : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40b5ca#64) (h4 : (f .GPR)[4]! = S) (h14 : (f .GPR)[14]! = p)
    (h5 : (f .GPR)[5]! = a) (h7 : (f .GPR)[7]! = b) (h13e : (f .GPR)[13]! = r13)
    (h15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (h13 : r13.setWidth 32 = BitVec.ofNat 32 bs.length) (h3 : (f .GPR)[3]!.setWidth 8 = y)
    (hsl : 2056 ≤ S.toNat) (hlt : bs.length < nc) (hbc : bs.length ≤ cap) (hn1 : nc < 2 ^ 31)
    (hl : bs.length + 32 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗
      ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f' b', ⌜xjd7Nx S p a bs.length r13 (BitVec.ofNat 32 nc) f' ∧ (f' .GPR)[7]! = b'⌝ -∗
        slots (S - 2056#64) 257 -∗ xjOs os -∗ ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (bs.length + 1)) -∗
        ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nc) -∗
        gbuf b' nc (bs ++ [y]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ Hs Hos Hpb Hlen Hcap Bc K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave #Hc := xje_cD $$ Ht
  have e15 : gpr32 f 15 = BitVec.ofNat 32 nc := h15
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 20#64)]
  xstep Hc with Hcap writes (bytesOf 4 (BitVec.ofNat 32 nc))
  all_goals try (rw [h4])
  all_goals try (rw [e15])
  all_goals try xd7m
  ihave ⟨Hs, %S1, P1⟩ := x14_top 256 (b := S - 8#64) (by bv_omega) $$ Hs
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x40b5d4#64 := ⟨_, rfl⟩
  xstep Hc with P1 writes (bytesOf 8 ra)
  all_goals try (rw [h4])
  all_goals try (subst hra; xd7m)
  have M := xjd7_xr (E := E) (Φ := Φ) (pm := pm) (os := os) (S := S) (ra := ra) (b := b) (cap := cap)
    (nc := nc) (bs := bs) hcfg hrip (by xd7r [h4]) hsl (by xd7r [h7]) (by xd7r [h6]) (by omega) (by omega) hn1
  iapply M $$ HR HΦ Hs P1 Hos Bc
  iintro %f2 %hr Hs Hos Bc
  have k3 : (f2 .GPR)[3]!.setWidth 8 = y := by rw [hr.2.2.2 3 (by decide)]; xd7r [h3]
  have k5 : (f2 .GPR)[5]! = a := by rw [hr.2.2.2 5 (by decide)]; xd7r [h5]
  have k13 : (f2 .GPR)[13]! = r13 := by rw [hr.2.2.2 13 (by decide)]; xd7r [h13e]
  have k15 : (f2 .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 nc := by rw [hr.2.2.2 15 (by decide)]; xd7r [h15]
  have k14 : (f2 .GPR)[14]! = p := by rw [hr.2.2.2 14 (by decide)]; xd7r [h14]
  have k4 : (f2 .GPR)[4]! = S := by rw [hr.2.2.1]; bv_omega
  have hc2 := hr.1
  have hr2 := hr.2.1
  subst hra
  clear hgpr hrip hcfg M hr
  generalize hb2 : (f2 .GPR)[0]! = b2 at *
  generalize hG2 : f2 .GPR = G2 at *
  rw [ptsN_eq_bytes 8 (S + 0x60#64 + 8#64)]
  xstep Hc with Hpb writes (bytesOf 8 b2)
  all_goals try (rw [k4])
  all_goals try (rw [hb2])
  all_goals try xd7m
  xstep Hc
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  iapply xjd7_la1 (E := E) (Φ := Φ) (f := f) (pm := pm) (S := S) (p := p) (a := a) (b := b2) (bs := bs) (cap := nc)
    (y := y) (r13 := r13) (c15 := BitVec.ofNat 32 nc) hcfg hrip (by xd7r [k4]) (by xd7r [k14]) (by xd7r [k5])
    (by xd7r [hb2]) (by xd7r [k13]) (by xd7r [k15]) h13 (by xd7r [k3]) hlt hl $$ HR Hlen Bc
  iintro %f3 %hf3 Hlen Bc
  iapply K $$ %f3 %b2 %hf3 Hs Hos Hpb Hlen Hcap Bc

set_option maxHeartbeats 2000000 in
/-- `0x40b5b2`: `put(j, 0x58 | r & 7)` (the `POP` opcode byte), with the grow path. -/
theorem xjd7_la {f : Regs} {pm : Perm} {S p a b : Addr} {os : OS} {bs : List Byte} {cap r : Nat}
    {r13 : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40b5b2#64) (h4 : (f .GPR)[4]! = S) (h14 : (f .GPR)[14]! = p)
    (h5 : (f .GPR)[5]! = a) (h7 : (f .GPR)[7]! = b) (h13e : (f .GPR)[13]! = r13)
    (h15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 cap)
    (h13 : r13.setWidth 32 = BitVec.ofNat 32 bs.length) (h3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 r)
    (hr : r < 16) (hsl : 2056 ≤ S.toNat) (hbc : bs.length ≤ cap) (hcap : cap ≤ max 4096 (2 * bs.length))
    (hl : bs.length + 32 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗
      ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f' b' cap', ⌜xjd7Nx S p a bs.length r13 (BitVec.ofNat 32 cap') f' ∧ (f' .GPR)[7]! = b' ∧
          bs.length + 1 ≤ cap' ∧ cap' ≤ max 4096 (2 * (bs.length + 1))⌝ -∗
        slots (S - 2056#64) 257 -∗ xjOs os -∗ ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (bs.length + 1)) -∗
        ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap') -∗
        gbuf b' cap' (bs ++ [BitVec.ofNat 8 (0x58 ||| r % 8)]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ Hs Hos Hpb Hlen Hcap Bc K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave #Hc := xje_cD $$ Ht
  have g3 : gpr32 f 3 = BitVec.ofNat 32 r := h3
  generalize hG : f .GPR = G0 at *
  xstep Hc
  rw [g3] at hgpr
  have e3 : gpr32 f 3 = BitVec.ofNat 32 r &&& 7#32 := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [e3] at hgpr
  have y3 : (f .GPR)[3]!.setWidth 8 = BitVec.ofNat 8 (0x58 ||| r % 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    exact (by decide : ∀ r, r < 16 → BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 r &&& 7#32 ||| 88#32)) =
      BitVec.ofNat 8 (88 ||| r % 8)) r hr
  have e13 : gpr32 f 13 = BitVec.ofNat 32 bs.length := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h13e]; exact h13
  have e15 : gpr32 f 15 = BitVec.ofNat 32 cap := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h15
  have m4 : (f .GPR)[4]! = S := by xd7r [h4]
  have m5 : (f .GPR)[5]! = a := by xd7r [h5]
  have m7 : (f .GPR)[7]! = b := by xd7r [h7]
  have m13 : (f .GPR)[13]! = r13 := by xd7r [h13e]
  have m14 : (f .GPR)[14]! = p := by xd7r [h14]
  have m15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 cap := by xd7r [h15]
  clear hgpr hzf hsf hpf hcf hof
  generalize hG1 : f .GPR = G1 at *
  have q13 : G1[13]!.setWidth 32 = BitVec.ofNat 32 bs.length := by rw [← hG1]; exact e13
  xstep Hc
  rw [e13, e15] at hzf
  xstep Hc
  try rw [hzf] at hrip
  by_cases heq : bs.length = cap
  · rw [if_neg (by rw [xjd7_nec (by omega) (by omega)]; exact fun h => h heq)] at hrip
    have f13 : gpr32 f 13 = BitVec.ofNat 32 bs.length := by unfold gpr32; rw [hgpr]; exact q13
    xstep Hc
    rw [f13] at hzf
    xstep Hc
    try rw [hzf] at hrip
    clear hzf hsf hpf hcf hof

    have n4 : (f .GPR)[4]! = S := by rw [hgpr]; exact m4
    have n5 : (f .GPR)[5]! = a := by rw [hgpr]; exact m5
    have n7 : (f .GPR)[7]! = b := by rw [hgpr]; exact m7
    have n13 : (f .GPR)[13]! = r13 := by rw [hgpr]; exact m13
    have n14 : (f .GPR)[14]! = p := by rw [hgpr]; exact m14
    have n3 : (f .GPR)[3]!.setWidth 8 = BitVec.ofNat 8 (0x58 ||| r % 8) := by rw [hgpr]; exact y3
    have n13w : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 bs.length := by rw [hgpr]; exact q13
    generalize hG2 : f .GPR = G2 at *
    by_cases hz : bs.length = 0
    · rw [if_pos (by rw [xjd7_zc (by omega)]; exact hz)] at hrip
      xstep Hc
      xstep Hc
      xstep Hc
      iapply xjd7_lag (E := E) (Φ := Φ) (f := f) (pm := pm) (S := S) (p := p) (a := a) (b := b) (os := os)
        (bs := bs) (cap := cap) (nc := 4096) (y := BitVec.ofNat 8 (0x58 ||| r % 8)) (r13 := r13) hcfg hrip
        (by xd7r [n4]) (by xd7r [n14]) (by xd7r [n5]) (by xd7r [n7]) (by xd7r [n13]) (by xd7r []) (by xd7r [])
        h13 (by xd7r [n3]) hsl (by omega) hbc (by omega) hl $$ HR HΦ Hs Hos Hpb Hlen Hcap Bc
      iintro %f3 %b3 %hf3 Hs Hos Hpb Hlen Hcap Bc
      iapply K $$ %f3 %b3 %4096 %⟨hf3.1, hf3.2, by omega, by omega⟩ Hs Hos Hpb Hlen Hcap Bc
    · rw [if_neg (by rw [xjd7_zc (by omega)]; exact hz)] at hrip
      xstep Hc
      have p15 : gpr32 f 15 = BitVec.ofNat 32 (2 * bs.length) := by
        unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat n13w
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add] at this ⊢; omega
      have hsx2 := cs_sext_ofNat (a := 2 * bs.length) (by omega)
      xstep Hc
      rw [p15, hsx2] at hgpr
      iapply xjd7_lag (E := E) (Φ := Φ) (f := f) (pm := pm) (S := S) (p := p) (a := a) (b := b) (os := os)
        (bs := bs) (cap := cap) (nc := 2 * bs.length) (y := BitVec.ofNat 8 (0x58 ||| r % 8)) (r13 := r13) hcfg hrip
        (by xd7r [n4]) (by xd7r [n14]) (by xd7r [n5]) (by xd7r [n7]) (by xd7r [n13])
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
            apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat n13w
            simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add] at this ⊢; omega)
        (by xd7r [])
        h13 (by xd7r [n3]) hsl (by omega) hbc (by omega) hl $$ HR HΦ Hs Hos Hpb Hlen Hcap Bc
      iintro %f3 %b3 %hf3 Hs Hos Hpb Hlen Hcap Bc
      iapply K $$ %f3 %b3 %(2 * bs.length) %⟨hf3.1, hf3.2, by omega, by omega⟩ Hs Hos Hpb Hlen Hcap Bc
  · rw [if_pos (by rw [xjd7_nec (by omega) (by omega)]; exact heq)] at hrip
    iapply xjd7_la1 (E := E) (Φ := Φ) (f := f) (pm := pm) (S := S) (p := p) (a := a) (b := b) (bs := bs)
      (cap := cap) (y := BitVec.ofNat 8 (0x58 ||| r % 8)) (r13 := r13) (c15 := BitVec.ofNat 32 cap) hcfg hrip
      (by xd7r [m4]) (by xd7r [m14]) (by xd7r [m5]) (by xd7r [m7]) (by xd7r [m13]) (by xd7r [m15]) h13
      (by xd7r [y3]) (by omega) hl $$ HR Hlen Bc
    iintro %f3 %hf3 Hlen Bc
    iapply K $$ %f3 %b %cap %⟨hf3.1, hf3.2, by omega, by omega⟩ Hs Hos Hpb Hlen Hcap Bc

end grow

end SafeJIT.X86.Sep
