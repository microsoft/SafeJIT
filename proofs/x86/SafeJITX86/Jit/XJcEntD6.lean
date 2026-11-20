import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcEntD5

/-! # The entry of `jit_compile`, part D: one iteration of the epilogue's `POP` loop (`0x40eaa7`) -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

/-- After one iteration of the `POP` loop: the next iteration (`0x40eaa7`), or the loop's exit. -/
def xjd7It (S p a : Addr) (n : Nat) (b : Addr) (cap : Nat) (f : Regs) : Prop :=
  Cfg f ∧ (f .GPR)[4]! = S ∧ (f .GPR)[14]! = p ∧ (f .GPR)[7]! = b ∧
  (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 cap ∧ (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 n ∧
  (if a = 0x419bf0#64 then f .RIP = 0x40eb0a#64 ∧ (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (n - 1)
   else f .RIP = 0x40eaa7#64 ∧ (f .GPR)[5]! = a - 4#64)

theorem xjd7_nx_it {S p a b : Addr} {len cap : Nat} {r13 : BitVec 64} {f : Regs}
    (h : xjd7Nx S p a len r13 (BitVec.ofNat 32 cap) f) (h7 : (f .GPR)[7]! = b)
    (h13 : r13.setWidth 32 = BitVec.ofNat 32 len) : xjd7It S p a (len + 1) b cap f := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, h7, h4, h5, ?_⟩
  split
  · rw [if_pos ‹_›] at h6; exact ⟨h6.1, by rw [h6.2]; simpa using h13⟩
  · rw [if_neg ‹_›] at h6; exact h6

theorem xjd7_eqc2 {a c : Nat} (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) :
    (BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 c == 0) = 1#1) = (a = c) := by
  by_cases h : a = c
  · subst h; simp
  · have : BitVec.ofNat 32 a - BitVec.ofNat 32 c ≠ 0 := by
      intro e; apply h; have := congrArg BitVec.toNat e; simp at this; omega
    have h2 : (BitVec.ofNat 32 a - BitVec.ofNat 32 c == 0#32) = false := by simpa using this
    simp [h2, h]

theorem xjd7_nzc2 {a : Nat} (ha : a < 2 ^ 32) :
    (BitVec.ofBool (BitVec.ofNat 32 a == 0) = 0#1) = (a ≠ 0) := by
  by_cases h : a = 0
  · subst h; simp
  · have : BitVec.ofNat 32 a ≠ 0 := by
      intro e; apply h; have := congrArg BitVec.toNat e; simp at this; omega
    have h2 : (BitVec.ofNat 32 a == 0#32) = false := by simpa using this
    simp [h2, h]

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 2000000 in
/-- `0x40eae9`: `put(j, 0x41)` (the `POP`'s REX prefix), then the opcode byte. -/
theorem xjd7_lr1 {f : Regs} {pm : Perm} {S p a b : Addr} {os : OS} {bs : List Byte} {cap r : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40eae9#64) (h4 : (f .GPR)[4]! = S) (h14 : (f .GPR)[14]! = p)
    (h5 : (f .GPR)[5]! = a) (h7 : (f .GPR)[7]! = b)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 bs.length)
    (h15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 cap)
    (h3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 r)
    (hr8 : 8 ≤ r) (hr : r < 16) (hsl : 2056 ≤ S.toNat) (hlt : bs.length < cap)
    (hcap : cap ≤ max 4096 (2 * (bs.length + 1))) (hl : bs.length + 34 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗
      ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f' b' cap', ⌜xjd7It S p a (bs ++ Jit.xjPopB r).length b' cap' f' ∧
          (bs ++ Jit.xjPopB r).length ≤ cap' ∧ cap' ≤ max 4096 (2 * (bs ++ Jit.xjPopB r).length)⌝ -∗
        slots (S - 2056#64) 257 -∗ xjOs os -∗ ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (bs ++ Jit.xjPopB r).length) -∗
        ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap') -∗
        gbuf b' cap' (bs ++ Jit.xjPopB r) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hB : bs ++ Jit.xjPopB r = bs ++ [0x41] ++ [BitVec.ofNat 8 (0x58 ||| r % 8)] := by
    simp [Jit.xjPopB, show r ≥ 8 from hr8]
  rw [hB]
  iintro #HR #HΦ Hs Hos Hpb Hlen Hcap Bc K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave #Hc := xje_cD $$ Ht
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  have hsx := cs_sext_ofNat (a := bs.length) (by omega)
  have g12 : gpr32 f 12 = BitVec.ofNat 32 bs.length := h12
  generalize hG : f .GPR = G0 at *
  xstep Hc
  have e13 : gpr32 f 13 = BitVec.ofNat 32 (bs.length + 1) := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat h12
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add] at this ⊢; omega
  have q13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (bs.length + 1) := e13
  have g12b : gpr32 f 12 = BitVec.ofNat 32 bs.length := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h12
  have m4 : (f .GPR)[4]! = S := by xd7r [h4]
  have m5 : (f .GPR)[5]! = a := by xd7r [h5]
  have m7 : (f .GPR)[7]! = b := by xd7r [h7]
  have m14 : (f .GPR)[14]! = p := by xd7r [h14]
  have m15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 cap := by xd7r [h15]
  have m3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 r := by xd7r [h3]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  rw [g12b, hsx] at hgpr
  have e13' : gpr32 f 13 = BitVec.ofNat 32 (bs.length + 1) := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q13
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 16#64)]
  xstep Hc with Hlen writes (bytesOf 4 (BitVec.ofNat 32 (bs.length + 1)))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, m4])
  all_goals try (rw [e13'])
  all_goals try xd7m
  rw [ptsN_eq_bytes 1 _ vc]
  xstep Hc with Hb writes (bytesOf 1 (0x41#8))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, m7])
  all_goals try (rw [m7])
  all_goals try xd7m
  xstep Hc
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ %(0x41#8) Hb
  rw [← xp_byte bs 0x41#8]
  have hlen1 : bs.length + 1 = (bs ++ [0x41#8]).length := by simp
  rw [hlen1]
  iapply xjd7_la (E := E) (Φ := Φ) (f := f) (pm := pm) (S := S) (p := p) (a := a) (b := b) (os := os)
    (bs := bs ++ [0x41#8]) (cap := cap) (r := r) (r13 := (f .GPR)[13]!) hcfg hrip (by xd7r [m4]) (by xd7r [m14])
    (by xd7r [m5]) (by xd7r [m7]) rfl (by xd7r [m15]) (by rw [← hlen1]; xd7r [q13]) (by xd7r [m3]) hr hsl
    (by simp; omega) (by simp; omega) (by simp; omega) $$ HR HΦ Hs Hos Hpb Hlen Hcap Bc
  iintro %f3 %b3 %cap3 %hf3 Hs Hos Hpb Hlen Hcap Bc
  have hL : (bs ++ [0x41#8]).length + 1 = (bs ++ [0x41] ++ [BitVec.ofNat 8 (0x58 ||| r % 8)]).length := by simp
  rw [hL]
  iapply K $$ %f3 %b3 %cap3 %⟨by rw [← hL]; exact xjd7_nx_it hf3.1 hf3.2.1 (by rw [← hlen1]; xd7r [q13]),
    by rw [← hL]; omega, by rw [← hL]; omega⟩ Hs Hos Hpb Hlen Hcap Bc

set_option maxHeartbeats 2000000 in
/-- `0x40f2fb`: the REX `put`'s grow path: `xrealloc` to `nc` bytes. -/
theorem xjd7_lrg {f : Regs} {pm : Perm} {S p a b : Addr} {os : OS} {bs : List Byte} {cap nc r : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40f2fb#64) (h4 : (f .GPR)[4]! = S) (h14 : (f .GPR)[14]! = p)
    (h5 : (f .GPR)[5]! = a) (h7 : (f .GPR)[7]! = b)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 bs.length)
    (h15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (h3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 r)
    (hr8 : 8 ≤ r) (hr : r < 16) (hsl : 2056 ≤ S.toNat) (hlt : bs.length < nc) (hbc : bs.length ≤ cap)
    (hcap : nc ≤ max 4096 (2 * (bs.length + 1))) (hn1 : nc < 2 ^ 31) (hl : bs.length + 34 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗
      ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f' b' cap', ⌜xjd7It S p a (bs ++ Jit.xjPopB r).length b' cap' f' ∧
          (bs ++ Jit.xjPopB r).length ≤ cap' ∧ cap' ≤ max 4096 (2 * (bs ++ Jit.xjPopB r).length)⌝ -∗
        slots (S - 2056#64) 257 -∗ xjOs os -∗ ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (bs ++ Jit.xjPopB r).length) -∗
        ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap') -∗
        gbuf b' cap' (bs ++ Jit.xjPopB r) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ Hs Hos Hpb Hlen Hcap Bc K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave #Hc := xje_cG1 $$ Ht
  have e15 : gpr32 f 15 = BitVec.ofNat 32 nc := h15
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 20#64)]
  xstep Hc with Hcap writes (bytesOf 4 (BitVec.ofNat 32 nc))
  all_goals try (rw [h4])
  all_goals try (rw [e15])
  all_goals try xd7m
  ihave ⟨Hs, %S1, P1⟩ := x14_top 256 (b := S - 8#64) (by bv_omega) $$ Hs
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x40f305#64 := ⟨_, rfl⟩
  xstep Hc with P1 writes (bytesOf 8 ra)
  all_goals try (rw [h4])
  all_goals try (subst hra; xd7m)
  have M := xjd7_xr (E := E) (Φ := Φ) (pm := pm) (os := os) (S := S) (ra := ra) (b := b) (cap := cap)
    (nc := nc) (bs := bs) hcfg hrip (by xd7r [h4]) hsl (by xd7r [h7]) (by xd7r [h6]) (by omega) (by omega) hn1
  iapply M $$ HR HΦ Hs P1 Hos Bc
  iintro %f2 %hr Hs Hos Bc
  have k3 : (f2 .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 r := by rw [hr.2.2.2 3 (by decide)]; xd7r [h3]
  have k5 : (f2 .GPR)[5]! = a := by rw [hr.2.2.2 5 (by decide)]; xd7r [h5]
  have k12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 bs.length := by rw [hr.2.2.2 12 (by decide)]; xd7r [h12]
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
  iapply xjd7_lr1 (E := E) (Φ := Φ) (f := f) (pm := pm) (S := S) (p := p) (a := a) (b := b2) (os := os) (bs := bs)
    (cap := nc) (r := r) hcfg hrip (by xd7r [k4]) (by xd7r [k14]) (by xd7r [k5]) (by xd7r [hb2]) (by xd7r [k12])
    (by xd7r [k15]) (by xd7r [k3]) hr8 hr hsl hlt hcap hl $$ HR HΦ Hs Hos Hpb Hlen Hcap Bc K

set_option maxHeartbeats 2000000 in
/-- `0x40eae0`: `put(j, 0x41)` with its grow path, then the opcode byte. -/
theorem xjd7_lr {f : Regs} {pm : Perm} {S p a b : Addr} {os : OS} {bs : List Byte} {cap r : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40eae0#64) (h4 : (f .GPR)[4]! = S) (h14 : (f .GPR)[14]! = p)
    (h5 : (f .GPR)[5]! = a) (h7 : (f .GPR)[7]! = b)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 bs.length)
    (h15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 cap)
    (h3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 r)
    (hr8 : 8 ≤ r) (hr : r < 16) (hsl : 2056 ≤ S.toNat) (hbc : bs.length ≤ cap)
    (hcap : cap ≤ max 4096 (2 * bs.length)) (hl : bs.length + 34 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗
      ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f' b' cap', ⌜xjd7It S p a (bs ++ Jit.xjPopB r).length b' cap' f' ∧
          (bs ++ Jit.xjPopB r).length ≤ cap' ∧ cap' ≤ max 4096 (2 * (bs ++ Jit.xjPopB r).length)⌝ -∗
        slots (S - 2056#64) 257 -∗ xjOs os -∗ ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (bs ++ Jit.xjPopB r).length) -∗
        ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap') -∗
        gbuf b' cap' (bs ++ Jit.xjPopB r) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ Hs Hos Hpb Hlen Hcap Bc K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave #Hc := xje_cD $$ Ht
  have e12 : gpr32 f 12 = BitVec.ofNat 32 bs.length := h12
  have e15 : gpr32 f 15 = BitVec.ofNat 32 cap := h15
  generalize hG : f .GPR = G0 at *
  xstep Hc
  rw [e12, e15] at hzf
  xstep Hc
  try rw [hzf] at hrip
  by_cases heq : bs.length = cap
  · rw [if_pos (by rw [xjd7_eqc2 (by omega) (by omega)]; exact heq)] at hrip
    ihave #Hc2 := xje_cG1 $$ Ht
    have f12 : gpr32 f 12 = BitVec.ofNat 32 bs.length := by unfold gpr32; rw [hgpr]; exact h12
    xstep Hc2
    rw [f12] at hzf
    xstep Hc2
    try rw [hzf] at hrip
    clear hzf hsf hpf hcf hof
    have n4 : (f .GPR)[4]! = S := by rw [hgpr]; exact h4
    have n5 : (f .GPR)[5]! = a := by rw [hgpr]; exact h5
    have n7 : (f .GPR)[7]! = b := by rw [hgpr]; exact h7
    have n12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 bs.length := by rw [hgpr]; exact h12
    have n14 : (f .GPR)[14]! = p := by rw [hgpr]; exact h14
    have n3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 r := by rw [hgpr]; exact h3
    generalize hG2 : f .GPR = G2 at *
    by_cases hz : bs.length = 0
    · rw [if_neg (by rw [xjd7_nzc2 (by omega)]; exact fun h => h hz)] at hrip
      xstep Hc2
      xstep Hc2
      iapply xjd7_lrg (E := E) (Φ := Φ) (f := f) (pm := pm) (S := S) (p := p) (a := a) (b := b) (os := os)
        (bs := bs) (cap := cap) (nc := 4096) (r := r) hcfg hrip
        (by xd7r [n4]) (by xd7r [n14]) (by xd7r [n5]) (by xd7r [n7]) (by xd7r [n12]) (by xd7r []) (by xd7r [])
        (by xd7r [n3]) hr8 hr hsl (by omega) hbc (by omega) (by omega) hl $$ HR HΦ Hs Hos Hpb Hlen Hcap Bc K
    · rw [if_pos (by rw [xjd7_nzc2 (by omega)]; exact hz)] at hrip
      xstep Hc2
      have p15 : gpr32 f 15 = BitVec.ofNat 32 (2 * bs.length) := by
        unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat n12
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add] at this ⊢; omega
      have hsx2 := cs_sext_ofNat (a := 2 * bs.length) (by omega)
      xstep Hc2
      rw [p15, hsx2] at hgpr
      xstep Hc2
      iapply xjd7_lrg (E := E) (Φ := Φ) (f := f) (pm := pm) (S := S) (p := p) (a := a) (b := b) (os := os)
        (bs := bs) (cap := cap) (nc := 2 * bs.length) (r := r) hcfg hrip
        (by xd7r [n4]) (by xd7r [n14]) (by xd7r [n5]) (by xd7r [n7]) (by xd7r [n12])
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
            apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat n12
            simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add] at this ⊢; omega)
        (by xd7r []) (by xd7r [n3]) hr8 hr hsl (by omega) hbc (by omega) (by omega) hl $$
        HR HΦ Hs Hos Hpb Hlen Hcap Bc K
  · rw [if_neg (by rw [xjd7_eqc2 (by omega) (by omega)]; exact heq)] at hrip
    iapply xjd7_lr1 (E := E) (Φ := Φ) (f := f) (pm := pm) (S := S) (p := p) (a := a) (b := b) (os := os) (bs := bs)
      (cap := cap) (r := r) hcfg hrip (by xd7r [h4]) (by xd7r [h14]) (by xd7r [h5]) (by xd7r [h7]) (by xd7r [h12])
      (by xd7r [h15]) (by xd7r [h3]) hr8 hr hsl (by omega) (by omega) hl $$ HR HΦ Hs Hos Hpb Hlen Hcap Bc K

set_option maxHeartbeats 2000000 in
/-- `0x40eaa7`: one iteration of the `POP` loop: `pop(j, r)` for the table entry `r` at `a`. -/
theorem xjd7_it {f : Regs} {pm : Perm} {S p a b : Addr} {os : OS} {bs : List Byte} {cap r : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40eaa7#64) (h4 : (f .GPR)[4]! = S) (h14 : (f .GPR)[14]! = p)
    (h5 : (f .GPR)[5]! = a) (h7 : (f .GPR)[7]! = b)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 bs.length)
    (h15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 cap)
    (hr : r < 16) (hsl : 2056 ≤ S.toNat) (hbc : bs.length ≤ cap)
    (hcap : cap ≤ max 4096 (2 * bs.length)) (hl : bs.length + 34 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ bytesQ a .discard pm (bytesOf 4 (BitVec.ofNat 32 r)) -∗
      slots (S - 2056#64) 257 -∗ xjOs os -∗
      ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f' b' cap', ⌜xjd7It S p a (bs ++ Jit.xjPopB r).length b' cap' f' ∧
          (bs ++ Jit.xjPopB r).length ≤ cap' ∧ cap' ≤ max 4096 (2 * (bs ++ Jit.xjPopB r).length)⌝ -∗
        slots (S - 2056#64) 257 -∗ xjOs os -∗ ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (bs ++ Jit.xjPopB r).length) -∗
        ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap') -∗
        gbuf b' cap' (bs ++ Jit.xjPopB r) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ #Hq Hs Hos Hpb Hlen Hcap Bc K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave #Hc := xje_cD $$ Ht
  have e12 : gpr32 f 12 = BitVec.ofNat 32 bs.length := h12
  generalize hG : f .GPR = G0 at *
  xstep Hc with Hq (v := BitVec.ofNat 32 r)
  all_goals try (rw [h5])
  all_goals try exact x14_readable hdat hfit hpm (by simp) (by xd7a)
  all_goals try xd7m
  have e3 : gpr32 f 3 = BitVec.ofNat 32 r := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have g12 : gpr32 f 12 = BitVec.ofNat 32 bs.length := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h12
  xstep Hc
  rw [g12] at hgpr
  have f3 : gpr32 f 3 = BitVec.ofNat 32 r := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [f3] at hzf hsf hof
  xstep Hc
  have key : ∀ x, x < 16 → ((BitVec.ofBool (BitVec.ofNat 32 x - 7#32 == 0) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 x - 7#32).msb = BitVec.ofBool ((BitVec.ofNat 32 x).ssubOverflow 7#32)) ↔
      8 ≤ x) := by decide
  have m4 : (f .GPR)[4]! = S := by xd7r [h4]
  have m5 : (f .GPR)[5]! = a := by xd7r [h5]
  have m7 : (f .GPR)[7]! = b := by xd7r [h7]
  have m12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 bs.length := by xd7r [h12]
  have m13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 bs.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; apply BitVec.eq_of_toNat_eq; simp
  have m14 : (f .GPR)[14]! = p := by xd7r [h14]
  have m15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 cap := by xd7r [h15]
  have m3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 r := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  clear hgpr hzf hsf hpf hcf hof
  generalize hG1 : f .GPR = G1 at *
  by_cases hr8 : 8 ≤ r
  · rw [if_pos ((key r hr).2 hr8)] at hrip
    iapply xjd7_lr (E := E) (Φ := Φ) (f := f) (pm := pm) (S := S) (p := p) (a := a) (b := b) (os := os) (bs := bs)
      (cap := cap) (r := r) hcfg hrip (by rw [hG1]; exact m4) (by rw [hG1]; exact m14) (by rw [hG1]; exact m5)
      (by rw [hG1]; exact m7) (by rw [hG1]; exact m12) (by rw [hG1]; exact m15) (by rw [hG1]; exact m3) hr8 hr hsl
      hbc hcap hl $$ HR HΦ Hs Hos Hpb Hlen Hcap Bc K
  · rw [if_neg (fun h => hr8 ((key r hr).1 h))] at hrip
    have hB : bs ++ Jit.xjPopB r = bs ++ [BitVec.ofNat 8 (0x58 ||| r % 8)] := by
      simp [Jit.xjPopB, show ¬ r ≥ 8 from hr8]
    rw [hB]
    iapply xjd7_la (E := E) (Φ := Φ) (f := f) (pm := pm) (S := S) (p := p) (a := a) (b := b) (os := os)
      (bs := bs) (cap := cap) (r := r) (r13 := (f .GPR)[13]!) hcfg hrip (by rw [hG1]; exact m4)
      (by rw [hG1]; exact m14) (by rw [hG1]; exact m5) (by rw [hG1]; exact m7) rfl (by rw [hG1]; exact m15)
      (by rw [hG1]; exact m13) (by rw [hG1]; exact m3) hr hsl hbc hcap (by omega) $$ HR HΦ Hs Hos Hpb Hlen Hcap Bc
    iintro %f3 %b3 %cap3 %hf3 Hs Hos Hpb Hlen Hcap Bc
    have hL : bs.length + 1 = (bs ++ [BitVec.ofNat 8 (0x58 ||| r % 8)]).length := by simp
    rw [hL]
    iapply K $$ %f3 %b3 %cap3 %⟨by rw [← hL]; exact xjd7_nx_it hf3.1 hf3.2.1 (by rw [hG1]; exact m13),
      by rw [← hL]; omega, by rw [← hL]; omega⟩ Hs Hos Hpb Hlen Hcap Bc

end SafeJIT.X86.Sep
