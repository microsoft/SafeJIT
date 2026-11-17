import SafeJITX86.Sep.PropSetBase
import SafeJITX86.Sep.Heap
import SafeJITX86.Sep.Intf.Malloc
import SafeJITX86.Sep.Intf.Realloc

set_option linter.unusedSectionVars false
/-! `rt_set_prop` adding a property: the store and inline-cache update (`0x408248`), the
growth of the slots with `realloc` (`0x408232`) and the allocation of a new shape (`0x4082d8`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The `stdio`, allocator and OS part of `rtWorld`, passed along `rt_set_prop`. -/
abbrev spW (os : OS) : IP := iprop(osIs os ∗ stdStreams os ∗ errno ∗ allocInv)

/-- The continuation of `rt_set_prop`'s object paths, at its return (`0x4081ba`). -/
abbrev spK (E : CoPset) (Φ : Byte → IP) (S w ic p : Addr) (n : Nat) (os : OS) : IP :=
  iprop(∀ f', ⌜Cfg f' ∧ f' .RIP = 0x4081ba#64 ∧ (f' .GPR)[4]! = S - 56 ∧ (f' .GPR)[14]! = w⌝ -∗
    objBodyO p -∗ icCell ic n -∗ shapesInv -∗ slots (S - 1616) 196 -∗ spW os -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

theorem sp_zx (n : Nat) (h : n < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem sp_w32 (a : Nat) : BitVec.setWidth 32 (BitVec.ofNat 64 a) = BitVec.ofNat 32 a := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mod_mod_of_dvd]

theorem sp_lo2 (a b : BitVec 64) :
    (BitVec.setWidth 128 a).extractLsb' 0 64 ++ (BitVec.setWidth 128 b).extractLsb' 0 64 = a ++ b := by
  bv_decide

theorem sp_ex0 (a b : BitVec 64) : (a ++ b).extractLsb' 0 64 = b := by bv_decide
theorem sp_ex64 (a b : BitVec 64) : (a ++ b).extractLsb' 64 64 = a := by bv_decide

theorem sp_x8 (n : Nat) (h : n < 2 ^ 32) :
    BitVec.ofNat 64 n <<< 3#2 = BitVec.ofNat 64 (8 * n) := by
  have key : ∀ x : BitVec 64, x <<< 3#2 = x * 8#64 := by intro x; bv_decide
  rw [key]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega

set_option maxHeartbeats 16000000 in
/-- `0x408248`: store `w` in the new slot `L` (`L` in EAX, the slots in RDI), set the shape to
`t` (RBX), and point the inline cache at the transition if `t` has at most 4 properties. -/
theorem sp_tail {E : CoPset} {Φ : Byte → IP} {S w ic p sh t d w0 : Addr} {n cap : Nat}
    {ns : List Nat} {vs : List (BitVec 64)} {rest : List Byte} {os : OS} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = 0x408248#64)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 ns.length) (h3 : (f .GPR)[3]! = t)
    (h4 : (f .GPR)[4]! = S - 56) (h7 : (f .GPR)[7]! = d) (h12 : (f .GPR)[12]! = p)
    (h13 : (f .GPR)[13]! = ic) (h14 : (f .GPR)[14]! = w) (h15 : (f .GPR)[15]! = sh)
    (hc : vs.length = ns.length ∧ ns.length < cap ∧ 4 ≤ cap ∧ cap ≤ 8192) :
    ⊢ codeAt 0x408180#64 spCode -∗ □ valOk w -∗ □ shapeAt sh ns -∗ □ shapeAt t (n :: ns) -∗
      □ ([∗list] v ∈ vs, valOk v) -∗
      ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ ptsN (p + 8#64) (.own 1) rwPerm 8 w0 -∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ mblock d (8 * cap) (wordsBytes vs ++ rest) -∗
      icCell ic n -∗ shapesInv -∗ slots (S - 1616) 196 -∗ spW os -∗ spK E Φ S w ic p n os -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Hx #Hsa #Hst #Hvs Hcap Hsh Hdp Hm HI HS Hs HW K
  ihave %hns := sp_shapeAt_nodup $$ Hst
  have hl4 : ns.length < 4096 := by
    have := nodup_len_le hns.1 hns.2; simp at this; omega
  ihave ⟨%par, %⟨ht0, htal, -⟩, -, -, -, -, #Ht12, -⟩ := (show shapeAt t (n :: ns) ⊢ iprop(∃ par : Addr,
      ⌜t ≠ 0 ∧ t.toNat % 8 = 0 ∧ n ∉ ns⌝ ∗ (G.γs ↪◯MAP[t]{.discard} (n :: ns)) ∗ propName n ∗
      ptsN t .discard rwPerm 8 par ∗ ptsN (t + 8#64) .discard rwPerm 4 (BitVec.ofNat 32 n) ∗
      ptsN (t + 12#64) .discard rwPerm 4 (BitVec.ofNat 32 (ns.length + 1)) ∗ shapeAt par ns) from .rfl) $$ Hst
  unfold mblock
  icases Hm with ⟨%hmb, Hbh, Hbp, Hb⟩
  have hlen := hmb.2.2.2
  simp only [List.length_append, wordsBytes_length] at hlen
  have hr8 : 8 ≤ rest.length := by omega
  ihave ⟨⟨%w', He⟩, Hbc⟩ := obj_push vs rest d hr8 $$ Hb
  rw [hc.1]
  generalize hF : f .GPR = F0 at *
  rw [ptsN_eq_bytes 4 (t + 12#64), ptsN_eq_bytes 8 (d + BitVec.ofNat 64 (8 * ns.length)),
    ptsN_eq_bytes 8 (p + 8#64)]
  xstep Hc
  have e1 := hgpr
  xstep Hc with Ht12 (v := BitVec.ofNat 32 (ns.length + 1))
  gside
  have e2 := hgpr
  xstep Hc with He writes (bytesOf 8 w)
  all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h7, h0, h14, gpr32, e1, e2, hF, sp_zx _ (show ns.length < 2 ^ 32 by omega),
    sp_x8 _ (show ns.length < 2 ^ 32 by omega)]))
  all_goals pl_noniris (try mside)
  have e3 := hgpr
  xstep Hc with Hsh writes (bytesOf 8 t)
  all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h12, h3, e1, e2, e3, hF]))
  all_goals pl_noniris (try mside)
  have e4 := hgpr
  xstep Hc
  have g4 : (f .GPR)[4]! = S - 56 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have g14 : (f .GPR)[14]! = w := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h14]
  ihave Hb := Hbc $$ [He]
  · rw [ptsN_eq_bytes]; iexact He
  ihave Hsh := ptsN_of_bytes $$ Hsh
  ihave Ho := objO_close (rest := rest.drop 8) (vs := vs ++ [w]) (ns := n :: ns)
      ⟨by simp; omega, by simp; omega, hc.2.2⟩ $$ Hcap Hsh Hdp [Hbh Hbp Hb] Hst [Hvs]
  · unfold mblock
    isplitr
    · ipureintro
      refine ⟨hmb.1, hmb.2.1, hmb.2.2.1, ?_⟩
      simp only [List.length_append, wordsBytes_length, List.length_drop, List.length_cons,
        List.length_nil]; omega
    isplitl [Hbh]; · iexact Hbh
    isplitl [Hbp]; · iexact Hbp
    iexact Hb
  · iapply BigSepL.bigSepL_snoc.2
    isplitl; · iexact Hvs
    iexact Hx
  split at hrip
  · iapply K $$ %f %⟨hcfg, hrip, g4, g14⟩ Ho HI HS Hs HW
  rename_i hb
  have hL : ns.length < 4 := by
    refine Nat.lt_of_not_le fun hc4 => hb ?_
    have hx : (4#32 : BitVec 32) < BitVec.ofNat 32 (ns.length + 1) := by
      rw [BitVec.lt_def]; simp; omega
    generalize BitVec.ofNat 32 (ns.length + 1) = x at hb hx
    revert hx; bv_decide
  clear hzf hsf hpf hcf hof
  unfold icCell
  icases HI with ⟨%sh0, %nx0, %sl0, Hi0, Hi1, Hi2, Hi3, -⟩
  rw [ptsN_eq_bytes 4 (ic + 20#64), ptsN_eq_bytes 8 ic, ptsN_eq_bytes 8 (ic + 8#64)]
  have e5 := hgpr
  xstep Hc
  xstep Hc
  have e6 := hgpr
  xstep Hc with Hi3 writes (bytesOf 4 (BitVec.ofNat 32 ns.length))
  all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h13, h0, gpr32, e1, e2, e3, e4, e5, e6, hF, sp_w32]))
  all_goals pl_noniris (try mside4)
  xstep Hc
  have hz : (f .ZMM)[0]!.extractLsb' 0 128 = t ++ sh := by
    rw [hzmm]
    simp (disch := decide) only [vector_set!_getElem!_self, setXmm_lo, h3, h15]
    exact sp_lo2 t sh
  clear hzmm
  have e7 := hgpr
  ihave B : bytesAt ic rwPerm (bytesOf 8 sh0 ++ bytesOf 8 nx0) $$ [Hi0 Hi1]
  · iapply (bytesQ_append _ _ _).2
    isplitl [Hi0]; · iexact Hi0
    rw [bytesOf_length]; iexact Hi1
  xstep Hc with B writes (bytesOf 16 (t ++ sh))
  all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h13, e1, e2, e3, e4, e5, e6, e7, hF]))
  all_goals pl_noniris (try (erw [hz]))
  all_goals pl_noniris (try (simpa using (huser 0 (by simp)).canonical))
  all_goals pl_noniris (try (simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp)))
  all_goals pl_noniris (try (simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp)))
  all_goals pl_noniris (try (simp only [BitVec.add_zero, List.length_append, bytesOf_length]))
  all_goals pl_noniris (try (exact writes_store _))
  all_goals pl_noniris (try (exact hdat.store (n := 16) (by simp) (by decide) _))
  have e8 := hgpr
  xstep Hc
  rw [bytesOf_16', sp_ex0, sp_ex64]
  ihave ⟨B0, B1⟩ := (bytesQ_append _ _ _).1 $$ B
  rw [bytesOf_length]
  ihave B0 := ptsN_of_bytes $$ B0
  ihave B1 := ptsN_of_bytes $$ B1
  ihave Hi3 := ptsN_of_bytes $$ Hi3
  have g4' : (f .GPR)[4]! = S - 56 := by
    simp (disch := decide) only [hgpr, e8, e7, e6, e5, e4, e3, e2, e1, hF, vector_set!_getElem!_ne, h4]
  have g14' : (f .GPR)[14]! = w := by
    simp (disch := decide) only [hgpr, e8, e7, e6, e5, e4, e3, e2, e1, hF, vector_set!_getElem!_ne, h14]
  iapply K $$ %f %⟨hcfg, hrip, g4', g14'⟩ Ho [B0 B1 Hi2 Hi3] HS Hs HW
  iapply sp_ic_close $$ B0 B1 Hi2 Hi3 []
  unfold icOk; iright; iexists ns
  isplit
  · iexact Hsa
  · iright; isplit
    · ipureintro; refine ⟨ht0, by simp; omega, hL⟩
    · iexact Hst

end heap
end SafeJIT.X86.Sep
