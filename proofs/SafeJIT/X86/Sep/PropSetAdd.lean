import SafeJIT.X86.Sep.PropSetBase
import SafeJIT.X86.Sep.Heap
import SafeJIT.X86.Sep.Intf.Malloc
import SafeJIT.X86.Sep.Intf.Realloc
import SafeJIT.X86.Sep.InstallNatives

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

section oom
variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]

set_option maxHeartbeats 4000000 in
/-- `0x408385`: `malloc` failed; print "out of memory" and exit(1), with RSP 8 below `sp`. -/
theorem sp_oom {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm} {sp : Addr}
    (hcfg : Cfg f) (hrip : f .RIP = 0x408385#64) (h40 : (f .GPR)[4]! = sp - 8) (hpm : pm.r = true) :
    ⊢ codeAt 0x408180#64 spCode -∗ textCode -∗ □ rtRo pm -∗ slots (sp - 128) 16 -∗ osIs os -∗
      stdStreams os -∗ Φ 1 -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG0 : f .GPR = G0 at *
  iintro #Hc #Ht #HR Hs Hos ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hout⟩ HΦ
  icases HR with ⟨#Hm, -⟩
  ihave ⟨Hs, Hs2⟩ := (slots_split (a := sp - 128) (b := sp - 16) 14 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 &stderr#64, ptsN_eq_bytes 8 (sp - 16) w0]
  xstep Hc
  xstep Hc
  xstep Hc
  have h7 : (f .GPR)[7]! = 0x4183ec#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h2 : (f .GPR)[2]! = 14#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6 : (f .GPR)[6]! = 1#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h4 : (f .GPR)[4]! = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h40]
  clear hgpr
  generalize hGr : f .GPR = Gr at *
  inoomtail 0x4083a0#64 0x4083aa#64

end oom

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The `stdio`, allocator and OS part of `rtWorld`, passed along `rt_set_prop`. -/
abbrev spW (os : OS) : IP := iprop(osIs os ∗ stdStreams os ∗ errno ∗ allocInv)

/-- The continuation of `rt_set_prop`'s object paths, at its return (`0x4081ba`). -/
abbrev spK (E : CoPset) (Φ : Byte → IP) (S w ic p : Addr) (n : Nat) (os : OS) : IP :=
  iprop(∀ f', ⌜Cfg f' ∧ f' .RIP = 0x4081ba#64 ∧ (f' .GPR)[4]! = S - 56 ∧ (f' .GPR)[14]! = w⌝ -∗
    objBodyO p -∗ icCell ic n -∗ shapesInv -∗ slots (S - 1632) 198 -∗ spW os -∗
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
      icCell ic n -∗ shapesInv -∗ slots (S - 1632) 198 -∗ spW os -∗ spK E Φ S w ic p n os -∗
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

set_option hygiene false in
/-- The side conditions of an `n`-byte load from owned bytes. -/
macro "rside " n:term:max : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp [bytesOf])).canonical)
  | (simpa using hdat.readable hfit rfl (n := $n) (off := 0) (by simp [bytesOf]))
  | exact hdat.loadW hfit)

theorem sp_cf (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofBool ((BitVec.ofNat 32 a).usubOverflow (BitVec.ofNat 32 b)) = 0#1 ↔ b ≤ a := by
  simp only [BitVec.usubOverflow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases h : a < b <;> simp [h] <;> omega

theorem sp_z32 (a : Nat) (h : a < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 a) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem sp_dbl2 (c : Nat) (h : 2 * c < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 c + BitVec.ofNat 32 c) = BitVec.ofNat 64 (2 * c) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

theorem sp_ne0 (m : Nat) (h0 : 0 < m) (h : m < 2 ^ 64) :
    ¬ BitVec.ofBool (BitVec.ofNat 64 m == 0) = 1#1 := by
  have : BitVec.ofNat 64 m ≠ 0 := by
    intro e; have := congrArg BitVec.toNat e; simp at this; omega
  rw [show (BitVec.ofNat 64 m == 0) = false by simpa using this]; decide

theorem sp_gsplit {S : Addr} (hsl : 1640 ≤ S.toNat) :
    slots (S - 1632) 198 ⊣⊢
      slots (S - 1632) 180 ∗ (slots (S - 192) 8 ∗ (slots (S - 128) 8 ∗ slots (S - 64) 2)) := by
  rw [show (198 : Nat) = 180 + (8 + (8 + 2)) from rfl]
  refine (slots_split _ _ ?_).trans (sep_congr .rfl ((slots_split _ _ ?_).trans
    (sep_congr .rfl (slots_split _ _ ?_)))) <;> bv_omega

variable [SafeJIT.Holds realloc_spec.Stmt] [SafeJIT.Holds oom_part.Stmt]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x408232`: add the property `n` (the new shape `t` in RBX): grow the slots (doubling `cap`)
with `realloc` if they are full, then store it (`sp_tail`). -/
theorem sp_add {E : CoPset} {Φ : Byte → IP} {S w ic p sh t d w0 : Addr} {n cap : Nat}
    {ns : List Nat} {vs : List (BitVec 64)} {rest : List Byte} {os : OS} {pm : Perm} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = 0x408232#64) (hsl : 1640 ≤ S.toNat) (h3 : (f .GPR)[3]! = t)
    (h4 : (f .GPR)[4]! = S - 56) (h12 : (f .GPR)[12]! = p)
    (h13 : (f .GPR)[13]! = ic) (h14 : (f .GPR)[14]! = w) (h15 : (f .GPR)[15]! = sh)
    (hc : vs.length = ns.length ∧ ns.length ≤ cap ∧ 4 ≤ cap ∧ cap ≤ 8192) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x408180#64 spCode -∗ □ valOk w -∗ □ shapeAt sh ns -∗
      □ shapeAt t (n :: ns) -∗ □ ([∗list] v ∈ vs, valOk v) -∗
      ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ ptsN (p + 8#64) (.own 1) rwPerm 8 w0 -∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ mblock d (8 * cap) (wordsBytes vs ++ rest) -∗
      icCell ic n -∗ shapesInv -∗ slots (S - 1632) 198 -∗ spW os -∗ spK E Φ S w ic p n os -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Hx #Hsa #Hst #Hvs Hcap Hsh Hdp Hm HI HS Hs HW K
  ihave #Ht := rtCtx_text $$ HC
  ihave #HR := rtCtx_rt $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave %hns := sp_shapeAt_nodup $$ Hst
  have hl4 : ns.length < 4096 := by
    have := nodup_len_le hns.1 hns.2; simp at this; omega
  ihave #Hn12 := shapeAt_nprops rfl $$ Hsa
  rw [ptsN_eq_bytes 4 (sh + 12#64), ptsN_eq_bytes 4 (p + 4#64), ptsN_eq_bytes 8 (p + 16#64)]
  generalize hF : f .GPR = F0 at *
  xstep Hc with Hn12 (v := BitVec.ofNat 32 ns.length)
  all_goals pl_noniris (try (simp only [h15]))
  all_goals pl_noniris (rside 4)
  have e1 := hgpr
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne, h12, e1]))
  all_goals pl_noniris (rside 4)
  have e2 := hgpr
  xstep Hc with Hdp (v := d)
  all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne, h12, e1, e2]))
  all_goals pl_noniris (rside 8)
  have e3 := hgpr
  have q0 : gpr32 f 0 = BitVec.ofNat 32 ns.length := by
    rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have q2 : gpr32 f 2 = BitVec.ofNat 32 cap := by
    rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  xstep Hc
  simp only [q0, q2] at hrip
  have g0 : (f .GPR)[0]! = BitVec.ofNat 64 ns.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact sp_z32 _ (by omega)
  have g7 : (f .GPR)[7]! = d := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have gk : ∀ j ∈ [3, 4, 12, 13, 14, 15], (f .GPR)[j]! = F0[j]! := by
    intro j hj; rw [hgpr]
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  by_cases hb : ns.length < cap
  · rw [if_neg (fun h => absurd ((sp_cf _ _ (by omega) (by omega)).1 h) (by omega))] at hrip
    ihave Hcap := ptsN_of_bytes $$ Hcap
    ihave Hdp := ptsN_of_bytes $$ Hdp
    iapply (sp_tail (cap := cap) hcfg hrip g0 ((gk 3 (by simp)).trans h3) ((gk 4 (by simp)).trans h4) g7
      ((gk 12 (by simp)).trans h12) ((gk 13 (by simp)).trans h13) ((gk 14 (by simp)).trans h14)
      ((gk 15 (by simp)).trans h15) ⟨hc.1, by omega, hc.2.2⟩) $$ Hc Hx Hsa Hst Hvs Hcap Hsh Hdp Hm HI HS Hs HW K
  rw [if_pos ((sp_cf _ _ (by omega) (by omega)).2 (by omega))] at hrip
  have hcl : ns.length = cap := by omega
  clear hzf hsf hpf hcf hof
  have q2' : gpr32 f 2 = BitVec.ofNat 32 cap := by
    rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [q2', sp_dbl2 cap (by omega)] at hgpr
  xstep Hc
  xstep Hc
  rw [sp_x8 _ (by omega), BitVec.add_zero] at hgpr
  have e4 := hgpr
  xstep Hc with Hcap writes (bytesOf 4 (BitVec.ofNat 32 (2 * cap)))
  all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h12, e4, gpr32, sp_w32]))
  all_goals pl_noniris (try mside4)
  xstep Hc
  xstep Hc
  rw [if_neg (sp_ne0 _ (by omega) (by omega))] at hgpr
  clear hzf hsf hpf hcf hof
  ihave ⟨A0, A1, A2, B⟩ := (sp_gsplit hsl).1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, B1⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (S - 64) w1]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x408348#64 := ⟨_, rfl⟩
  have hs64 : (f .GPR)[4]! - 8 = S - 64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  have e5 := hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs64])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = S - 64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs64]
  have h6c : (f .GPR)[6]!.toNat = 8 * (2 * cap) := by
    rw [hgpr, e5]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    simp; omega
  have h7c : (f .GPR)[7]! = d := by
    rw [hgpr, e5]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  icases HW with ⟨Hos, HSt, He, HA⟩
  ihave ⟨%hmb, Hmh, Hmp, Hmd⟩ := mblock_eq.1 $$ Hm
  have hr := hmb.2.2.2
  have M := realloc_spec (E := E) (Φ := Φ) (os := os) (bs := wordsBytes vs ++ rest) (ra := ra1)
    (dq' := .own 1) (pm' := rwPerm) rfl hcfg hrip
  rw [h4c, h6c, h7c, show S - 64 - 64 = S - 128 by bv_omega, hr] at M
  iapply M $$ Ht HA Hos He A2 H0 [Hmh Hmp Hmd]
  · iright; iapply mblock_eq.2; iframe; ipureintro; exact ⟨hmb.1, hmb.2.1, hmb.2.2.1, hr⟩
  iintro %f2 %v %⟨hcfg2, hrip2, h02, h42, hk2⟩ HRR HA A2 Hos He H0
  subst hra1
  have gk : ∀ j ∈ [3, 12, 13, 14, 15], (f2 .GPR)[j]! = F0[j]! := by
    intro j hj
    rw [hk2 j (by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj ⊢; omega), hgpr, e5]
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have g3 := (gk 3 (by simp)).trans h3
  have g12 := (gk 12 (by simp)).trans h12
  have g13 := (gk 13 (by simp)).trans h13
  have g14 := (gk 14 (by simp)).trans h14
  have g15 := (gk 15 (by simp)).trans h15
  have g4 : (f2 .GPR)[4]! = S - 56 := by rw [h42]; bv_omega
  clear gk hk2 M h4c h6c h7c hgpr e5 hs64 hrip hcfg
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  xstep Hc
  rw [← bytesOf_qword (4227912#64 : BitVec 64)]
  ihave H0 := ptsN_of_bytes $$ H0
  ihave H0 := slots_of_ptsN $$ H0
  by_cases hv : v = 0
  · subst hv
    rw [if_pos (by rw [h02]; decide)] at hrip
    ihave ⟨⟨%w2, H0⟩, -⟩ := slots_succ.1 $$ H0
    rw [ptsN_eq_bytes 8 (S - 64) w2]
    have hs64 : (f2 .GPR)[4]! - 8 = S - 64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g4]; bv_omega
    obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x408385#64 := ⟨_, rfl⟩
    have e6 := hgpr
    generalize hG3 : f2 .GPR = G3 at *
    xstep Hc with H0 writes (bytesOf 8 ra2)
    all_goals try (rw [hs64])
    all_goals try (subst hra2; mside)
    have h4c : (f2 .GPR)[4]! = S - 64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs64]
    ihave Hs := slots_cat 8 8 (by bv_omega) $$ A1 A2
    have X := oom_part (E := E) (Φ := Φ) (os := os) (pm := pm) hcfg hrip hpm
    rw [h4c, show S - 64 - 128 = S - 192 by bv_omega] at X
    iapply X $$ Ht HR Hs Hos HSt HΦ
  rw [if_neg (by rw [h02, show (v == 0) = false by simpa using hv]; decide)] at hrip
  icases HRR with (⟨(%h | %h), -⟩ | Hn)
  · exact absurd h hv
  · exfalso; rw [hr] at h; omega
  rw [hr, List.append_assoc]
  have e6 := hgpr
  xstep Hc with Hdp writes (bytesOf 8 v)
  all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne,
    vector_set!_getElem!_self, g12, e6, h02]))
  all_goals pl_noniris (try mside)
  have e7 := hgpr
  xstep Hc with Hn12 (v := BitVec.ofNat 32 ns.length)
  all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne, g15, e6, e7]))
  all_goals pl_noniris (rside 4)
  have e8 := hgpr
  xstep Hc
  have r0 : (f2 .GPR)[0]! = BitVec.ofNat 64 ns.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact sp_z32 _ (by omega)
  have r7 : (f2 .GPR)[7]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h02]
  have rk : ∀ j ∈ [3, 4, 12, 13, 14, 15], (f2 .GPR)[j]! = G2[j]! := by
    intro j hj; rw [hgpr]
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hdp := ptsN_of_bytes $$ Hdp
  ihave B := slots_cat 1 1 (by bv_omega) $$ H0 B1
  rw [show S - 64 - 64 = S - 128 by bv_omega]
  ihave Hs := (sp_gsplit hsl).2 $$ [A0 A1 A2 B]
  · iframe
  iapply (sp_tail (cap := 2 * cap) hcfg hrip r0 ((rk 3 (by simp)).trans g3) ((rk 4 (by simp)).trans g4) r7
    ((rk 12 (by simp)).trans g12) ((rk 13 (by simp)).trans g13) ((rk 14 (by simp)).trans g14)
    ((rk 15 (by simp)).trans g15) ⟨hc.1, by omega, by omega, by omega⟩)
    $$ Hc Hx Hsa Hst Hvs Hcap Hsh Hdp Hn HI HS Hs [Hos HSt He HA] K
  · unfold spW; iframe

end heap
end SafeJIT.X86.Sep
