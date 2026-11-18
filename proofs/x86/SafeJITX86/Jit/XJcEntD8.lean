import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcEntD7

/-! # The entry of `jit_compile`, part D: the second `put(j, 8)` (`0x40b541`) and the `POP` loop -/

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
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 2000000 in
/-- `0x40b568`: store the `8` (`REX.W` of `add rsp, 8`), then the `POP` loop. -/
theorem xjd7_sm2 {f : Regs} {pm : Perm} {S p b : Addr} {os : OS} {bs : List Byte} {cap : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40b568#64) (h4 : (f .GPR)[4]! = S) (h14 : (f .GPR)[14]! = p)
    (h3 : (f .GPR)[3]! = BitVec.ofNat 64 bs.length)
    (h15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 cap)
    (hsl : 2056 ≤ S.toNat) (hlt : bs.length < cap)
    (hcap : cap ≤ max 4096 (2 * (bs.length + 1))) (hl : bs.length + 96 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗ ptsN (S + 16#64) (.own 1) rwPerm 8 b -∗
      ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f' b' cap', ⌜xjd7It S p 0x4139b0#64 (bs ++ [8] ++ xjd7Pops).length b' cap' f' ∧
          (bs ++ [8] ++ xjd7Pops).length ≤ cap' ∧ cap' ≤ max 4096 (2 * (bs ++ [8] ++ xjd7Pops).length)⌝ -∗
        slots (S - 2056#64) 257 -∗ xjOs os -∗ slots (S + 16#64) 1 -∗
        ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (bs ++ [8] ++ xjd7Pops).length) -∗
        ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap') -∗
        gbuf b' cap' (bs ++ [8] ++ xjd7Pops) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ Hs Hos H16 Hpb Hlen Hcap Bc K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave #Hc := xje_cC $$ Ht
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 8 (S + 16#64)]
  xstep Hc with H16 (v := b)
  all_goals try (rw [h4])
  all_goals try xd7m
  xstep Hc
  xstep Hc
  have e12 : gpr32 f 12 = BitVec.ofNat 32 (bs.length + 1) := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add]; omega
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 16#64)]
  xstep Hc with Hlen writes (bytesOf 4 (BitVec.ofNat 32 (bs.length + 1)))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (rw [e12])
  all_goals try xd7m
  rw [ptsN_eq_bytes 1 _ vc]
  xstep Hc with Hb writes (bytesOf 1 (8#8))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3])
  all_goals try xd7m
  xstep Hc
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave H16 := ptsN_of_bytes $$ H16
  ihave H16 := slots_of_ptsN $$ H16
  ihave Bc := Kc $$ %(8#8) Hb
  rw [← xp_byte bs 8#8]
  have hlen1 : bs.length + 1 = (bs ++ [8#8]).length := by simp
  rw [hlen1]
  iapply xjd7_lp (E := E) (Φ := Φ) (f := f) (pm := pm) (S := S) (p := p) (b := b) (os := os)
    (bs := bs ++ [8#8]) (cap := cap) hcfg hrip (by xd7r [h4]) (by xd7r [h14]) (by xd7r []) (by xd7r [])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3]
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add,
          List.length_append, List.length_singleton]; omega)
    (by xd7r [h15]) hsl (by simp; omega) (by simp; omega) (by simp; omega) $$ HR HΦ Hs Hos Hpb Hlen Hcap Bc
  iintro %f3 %b3 %cap3 %hf3 Hs Hos Hpb Hlen Hcap Bc
  iapply K $$ %f3 %b3 %cap3 %hf3 Hs Hos H16 Hpb Hlen Hcap Bc

end SafeJIT.X86.Sep
