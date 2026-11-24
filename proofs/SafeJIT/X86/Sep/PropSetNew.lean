import SafeJIT.X86.Sep.PropSetAdd

set_option linter.unusedSectionVars false
/-! `rt_set_prop` allocating the shape that adds a property (`0x4082d8`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem sp_pk0 (a b : BitVec 32) :
    ((BitVec.setWidth 128 b).extractLsb' 32 32 ++ (BitVec.setWidth 128 a).extractLsb' 32 32 ++
      (BitVec.setWidth 128 b).extractLsb' 0 32 ++ (BitVec.setWidth 128 a).extractLsb' 0 32).extractLsb' 0 64
      = b ++ a := by bv_decide

theorem sp_ww (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by bv_decide

theorem sp_inc (a : Nat) : BitVec.ofNat 32 a + 1#32 = BitVec.ofNat 32 (a + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

theorem sp_b8 (a b : BitVec 32) : bytesOf 8 (b ++ a) = bytesOf 4 a ++ bytesOf 4 b := by
  simp only [bytesOf, Nat.reduceMul, List.cons_append, List.nil_append, List.cons.injEq]
  and_intros <;> first | trivial | bv_decide

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds realloc_spec.Stmt] [SafeJIT.Holds oom_part.Stmt]
variable [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds fwrite_spec.Stmt]
variable [SafeJIT.Holds libc_exit_spec.Stmt]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x4082d8`: allocate the shape `t` adding the property `n` to `sh` (`malloc(32)`), link it
as the first child of `sh`, and add the property (`sp_add`). -/
theorem sp_new {E : CoPset} {Φ : Byte → IP} {S w ic p sh d w0 : Addr} {n cap : Nat}
    {ns : List Nat} {vs : List (BitVec 64)} {rest : List Byte} {os : OS} {pm : Perm} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = 0x4082d8#64) (hsl : 1640 ≤ S.toNat)
    (h4 : (f .GPR)[4]! = S - 56) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 n) (h12 : (f .GPR)[12]! = p)
    (h13 : (f .GPR)[13]! = ic) (h14 : (f .GPR)[14]! = w) (h15 : (f .GPR)[15]! = sh) (hn : n ∉ ns)
    (hc : vs.length = ns.length ∧ ns.length ≤ cap ∧ 4 ≤ cap ∧ cap ≤ 8192) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x408180#64 spCode -∗ □ valOk w -∗ □ shapeAt sh ns -∗
      □ propName n -∗ □ ([∗list] v ∈ vs, valOk v) -∗
      ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ ptsN (p + 8#64) (.own 1) rwPerm 8 w0 -∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ mblock d (8 * cap) (wordsBytes vs ++ rest) -∗
      icCell ic n -∗ shapesInv -∗ slots (S - 1632) 198 -∗ spW os -∗ spK E Φ S w ic p n os -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Hx #Hsa #Hpn #Hvs Hcap Hsh Hdp Hm HI HS Hs HW K
  ihave #Ht := rtCtx_text $$ HC
  ihave #HR := rtCtx_rt $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave %hn4 := sp_propName_lt $$ Hpn
  ihave %hns := sp_shapeAt_nodup $$ Hsa
  have hl4 : ns.length < 4096 := by
    have hall : ∀ m ∈ n :: ns, m < 4096 := by
      intro m hm
      rcases List.mem_cons.1 hm with h | h
      · rw [h]; exact hn4
      · exact hns.2 m h
    have := nodup_len_le (N := 4096) (List.nodup_cons.2 ⟨hn, hns.1⟩) hall
    simp at this; omega
  ihave #Hn12 := shapeAt_nprops rfl $$ Hsa
  icases HW with ⟨Hos, HSt, He, HA⟩
  ihave ⟨A0, A1, A2, B⟩ := (sp_gsplit hsl).1 $$ Hs
  ihave ⟨A2a, A2b⟩ := (slots_split (a := S - 128) (b := S - 96) 4 4 (by bv_omega)).1 $$ A2
  ihave ⟨⟨%w1, H0⟩, B1⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (S - 64) w1]
  generalize hF : f .GPR = F0 at *
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4082e2#64 := ⟨_, rfl⟩
  have hs64 : (f .GPR)[4]! - 8 = S - 64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs64])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = S - 64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs64]
  have h7c : (f .GPR)[7]!.toNat = 32 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try rfl
  have hk : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[i]! = F0[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := malloc_spec (E := E) (Φ := Φ) (os := os) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    hcfg hrip rfl
  rw [h4c, h7c, show S - 64 - 32 = S - 96 by bv_omega] at M
  iapply M $$ Ht HA Hos He A2b H0
  iintro %f2 %v %⟨hcfg2, hrip2, h02, h42, hk2⟩ Hv HA A2b Hos He H0
  subst hra1
  have g : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f2 .GPR)[i]! = F0[i]! := fun i hi => (hk2 i hi).trans (hk i hi)
  have g5 := (g 5 (by simp)).trans h5
  have g12 := (g 12 (by simp)).trans h12
  have g13 := (g 13 (by simp)).trans h13
  have g14 := (g 14 (by simp)).trans h14
  have g15 := (g 15 (by simp)).trans h15
  have g4 : (f2 .GPR)[4]! = S - 56 := by rw [h42]; bv_omega
  clear g hk2 hk M h4c h7c hgpr e1 hs64 hrip hcfg hG1 h5 h12 h13 h14 h15 h4
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  xstep Hc
  rw [h02] at hrip hgpr
  by_cases hv : v = 0
  · subst hv
    rw [if_pos (by decide)] at hrip
    ihave ⟨A1a, A1b⟩ := (slots_split (a := S - 192) (b := S - 176) 2 6 (by bv_omega)).1 $$ A1
    ihave H0 := slot_of_qword'' $$ H0
    ihave X := slots_cat 6 4 (by bv_omega) $$ A1b A2a
    ihave X := slots_cat 10 4 (by bv_omega) $$ X A2b
    ihave X := slots_cat 14 1 (by bv_omega) $$ X H0
    ihave X := slots_cat 15 1 (by bv_omega) $$ X B1
    iapply (sp_oom (sp := S - 48) hcfg hrip (by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g4]; bv_omega) hpm) $$
      Hc Ht HR [X] Hos HSt HΦ
    rw [show S - 48 - 128 = S - 176 by bv_omega]; iexact X
  have hvb : (v == 0) = false := by simpa using hv
  rw [hvb, if_neg (by decide)] at hrip
  icases Hv with (%h0 | Hm)
  · exact absurd h0 hv
  ihave ⟨%hb, -, -, Hm⟩ := mblock_eq.1 $$ Hm
  ihave ⟨Hv0, Hv8, Hv16, Hv24⟩ := sp_shape_blk $$ Hm
  ihave ⟨%k, Hk, Hadd⟩ := sp_shapes_add hn ⟨hv, by omega⟩ $$ Hsa Hpn HS
  rw [ptsN_eq_bytes 8 v, ptsN_eq_bytes 8 (v + 8#64), ptsN_eq_bytes 8 (v + 16#64),
    ptsN_eq_bytes 8 (v + 24#64), ptsN_eq_bytes 8 (sh + 16#64), ptsN_eq_bytes 4 (sh + 12#64)]
  have e2 := hgpr
  xstep Hc with Hv0 writes (bytesOf 8 sh)
  all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne,
    vector_set!_getElem!_self, e2, g15, h02]))
  all_goals pl_noniris (try mside)
  have e3 := hgpr
  xstep Hc with Hn12 (v := BitVec.ofNat 32 ns.length)
  all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne, g15, e3]))
  all_goals pl_noniris (rside 4)
  xstep Hc
  have e4 := hgpr
  xstep Hc with Hv16 writes (bytesOf 8 0#64)
  all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne,
    vector_set!_getElem!_self, e4, e3, e2, h02]))
  all_goals pl_noniris (try mside)
  have q0 : gpr32 f2 0 = BitVec.ofNat 32 ns.length := by
    rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact sp_ww _
  xstep Hc
  xstep Hc
  simp only [q0, sp_inc] at hgpr hzmm
  have e5 := hgpr
  xstep Hc with Hk (v := k)
  all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne, g15, e5]))
  all_goals pl_noniris (try (rside 8))
  all_goals pl_noniris (try mside)
  xstep Hc
  have hz : (f2 .ZMM)[0]!.extractLsb' 0 64 = BitVec.ofNat 32 (ns.length + 1) ++ BitVec.ofNat 32 n := by
    rw [hzmm]
    simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, setXmm_lo64,
      setXmm_lo, sp_pk0, g5, sp_w32, sp_ww]
  clear hzmm
  have e6 := hgpr
  xstep Hc with Hv24 writes (bytesOf 8 k)
  all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne,
    vector_set!_getElem!_self, e6, h02]))
  all_goals pl_noniris (try mside)
  have e7 := hgpr
  xstep Hc with Hv8 writes (bytesOf 8 (BitVec.ofNat 32 (ns.length + 1) ++ BitVec.ofNat 32 n))
  all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne,
    vector_set!_getElem!_self, e7, h02]))
  all_goals pl_noniris (try (erw [hz]))
  all_goals pl_noniris (try mside)
  have e8 := hgpr
  xstep Hc with Hk writes (bytesOf 8 v)
  all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne,
    vector_set!_getElem!_self, e8, g15]))
  all_goals pl_noniris (try mside)
  xstep Hc
  ihave Hv0 := ptsN_of_bytes $$ Hv0
  ihave Hv24 := ptsN_of_bytes $$ Hv24
  ihave Hk := ptsN_of_bytes $$ Hk
  rw [sp_b8]
  ihave ⟨N8, N12⟩ := (bytesQ_append _ _ _).1 $$ Hv8
  rw [bytesOf_length, show v + 8#64 + BitVec.ofNat 64 4 = v + 12#64 by bv_omega]
  ihave N8 := ptsN_of_bytes $$ N8
  ihave N12 := ptsN_of_bytes $$ N12
  imod Hadd $$ Hk Hv0 N8 N12 Hv16 Hv24 with ⟨HS, #Hst⟩
  ihave H0 := slot_of_qword'' $$ H0
  rw [show S - 64 - 32 = S - 96 by bv_omega, show S - 64 + 8 = S - 56 by bv_omega]
  ihave A2 := slots_cat 4 4 (by bv_omega) $$ A2a A2b
  ihave B := slots_cat 1 1 (by bv_omega) $$ H0 B1
  ihave Hs := (sp_gsplit hsl).2 $$ [A0 A1 A2 B]
  · iframe
  have r : ∀ j ∈ [4, 12, 13, 14, 15], (f2 .GPR)[j]! = G2[j]! := by
    intro j hj; rw [hgpr]
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have r3 : (f2 .GPR)[3]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  iapply (sp_add (t := v) hcfg hrip hsl r3 ((r 4 (by simp)).trans g4) ((r 12 (by simp)).trans g12)
    ((r 13 (by simp)).trans g13) ((r 14 (by simp)).trans g14) ((r 15 (by simp)).trans g15) hc)
    $$ HC HΦ Hc Hx Hsa Hst Hvs Hcap Hsh Hdp Hm HI HS Hs [Hos HSt He HA] K
  unfold spW; iframe

end heap
end SafeJIT.X86.Sep
