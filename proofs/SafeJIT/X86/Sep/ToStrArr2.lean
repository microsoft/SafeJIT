import SafeJIT.X86.Sep.ToStrArr1
import SafeJIT.X86.Sep.Intf.Realloc

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! `to_string`'s array join: the buffer's grow loop (`0x406a13`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The grow loop's exit at `0x406a1c`: the buffer `b'` of `cap'` bytes has room for the
comma, the element's text and the terminator. -/
abbrev tsaGK (E : CoPset) (Φ : Byte → IP) (sp s : Addr) (dq : DFrac) (len pos : Nat)
    (G0 : Vector (BitVec 64) 16) (R : IP) : IP :=
  iprop(∀ f' b' cap' bs', ⌜Cfg f' ∧ f' .RIP = 0x406a1c#64 ∧ (f' .GPR)[4]! = sp - 216 ∧
      (f' .GPR)[14]! = b' ∧ (f' .GPR)[13]! = BitVec.ofNat 64 cap' ∧ (f' .GPR)[3]! = s ∧
      (f' .GPR)[2]! = BitVec.ofNat 64 len ∧ (f' .GPR)[12]! = G0[12]! ∧ (f' .GPR)[15]! = G0[15]! ∧
      len + pos + 2 ≤ cap' ∧ cap' < 2 ^ 31⌝ -∗
    slots (sp - 1808) 198 -∗ slots (sp - 224) 1 -∗ rtWorldL [s] -∗
    ptsN (s + 4#64) dq rwPerm 4 (BitVec.ofNat 32 len) -∗ mblock b' cap' bs' -∗ R -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

variable [SafeJIT.Holds realloc_spec.Stmt] [SafeJIT.Holds oom_part.Stmt]

private theorem tsg_cf {cap len pos : Nat} (hc1 : cap < 2 ^ 31) (hlp : pos + 1 + len ≤ 1073741799) :
    (BitVec.ofBool ((BitVec.ofNat 64 cap).usubOverflow (BitVec.ofNat 64 (len + pos + 2))) = 1#1) ↔
      cap < len + pos + 2 := by
  simp [BitVec.usubOverflow, Nat.mod_eq_of_lt (show cap < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show len + pos + 2 < 2 ^ 64 by omega)]
  by_cases h : cap < len + pos + 2 <;> simp [h]

private theorem tsg_mlen {p : Addr} {n : Nat} {bs : List Byte} :
    mblock p n bs ⊢ ⌜bs.length = n⌝ ∗ mblock p n bs := by
  iintro Hm
  ihave ⟨%h, H1, H2, H3⟩ := mblock_eq.1 $$ Hm
  isplitr
  · ipureintro; exact h.2.2.2
  · iapply mblock_eq.2; iframe; ipureintro; exact h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- One round of the grow loop at `0x406a13`. -/
theorem tsa_grow1 {E : CoPset} {Φ : Byte → IP} {sp s b : Addr} {pm : Perm} {dq : DFrac} {R : IP}
    {f : Regs} {len pos cap : Nat} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x406a13#64) (h4 : (f .GPR)[4]! = sp - 216)
    (h14 : (f .GPR)[14]! = b) (h13 : (f .GPR)[13]! = BitVec.ofNat 64 cap) (h3 : (f .GPR)[3]! = s)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 (pos + 2)) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 len)
    (hlp : pos + 1 + len ≤ 0x3fffffe7) (hc0 : 0 < cap) (hc1 : cap < 2 ^ 31)
    (IH : ∀ {f' : Regs} {b' : Addr} {cap' : Nat} {bs' : List Byte}, Cfg f' → f' .RIP = 0x406a13#64 →
      (f' .GPR)[4]! = sp - 216 → (f' .GPR)[14]! = b' → (f' .GPR)[13]! = BitVec.ofNat 64 cap' →
      (f' .GPR)[3]! = s → (f' .GPR)[5]! = BitVec.ofNat 64 (pos + 2) →
      (f' .GPR)[2]! = BitVec.ofNat 64 len → (f' .GPR)[12]! = (f .GPR)[12]! →
      (f' .GPR)[15]! = (f .GPR)[15]! → cap < cap' → cap' < 2 ^ 31 →
      ⊢ □ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ codeAt 0x406350#64 tsCode -∗ slots (sp - 1808) 198 -∗ slots (sp - 224) 1 -∗ rtWorldL [s] -∗
        ptsN (s + 4#64) dq rwPerm 4 (BitVec.ofNat 32 len) -∗ mblock b' cap' bs' -∗ R -∗
        tsaGK E Φ sp s dq len pos (f .GPR) R -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) :
    ⊢ □ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ ⌜pm.r = true⌝ -∗ codeAt 0x406350#64 tsCode -∗
      slots (sp - 1808) 198 -∗ slots (sp - 224) 1 -∗ rtWorldL [s] -∗
      ptsN (s + 4#64) dq rwPerm 4 (BitVec.ofNat 32 len) -∗ mblock b cap bs -∗ R -∗
      tsaGK E Φ sp s dq len pos (f .GPR) R -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Ht #HR #HΦ %hpm #Hc Hs Hr HW Hl Hm HR' K
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  have hsum : G0[2]! + G0[5]! = BitVec.ofNat 64 (len + pos + 2) := by
    rw [h2, h5]; apply BitVec.eq_of_toNat_eq; simp; omega
  rw [hsum, h13] at hcf
  have hGa := hgpr
  clear hgpr hzf hsf hpf hof
  xstep Hc
  have hk : ∀ j, j ≠ 0 → (f .GPR)[j]! = G0[j]! := by
    intro j hj; rw [hgpr]; exact vector_set!_getElem!_ne _ _ _ _ (Ne.symm hj)
  by_cases hlt : cap < len + pos + 2
  · rw [if_pos ((tsg_cf hc1 hlp).2 hlt)] at hrip
    clear hcf hk
    have e1 := hgpr
    xstep Hc
    have hdbl : G0[13]! + G0[13]! = BitVec.ofNat 64 (2 * cap) := by
      rw [h13]; apply BitVec.eq_of_toNat_eq; simp; omega
    have hz : BitVec.ofBool (BitVec.ofNat 64 (2 * cap) == 0) = 0#1 := by
      have : (BitVec.ofNat 64 (2 * cap) == 0) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; intro h
        have := congrArg BitVec.toNat h; simp at this; omega
      rw [this]; rfl
    rw [hdbl] at hgpr hzf
    clear hsf hpf hcf hof
    xstep Hc
    xstep Hc
    xstep Hc
    rw [hz, if_pos rfl] at hgpr
    clear hzf hsf hpf hcf hof
    unfold rtWorldL
    icases HW with ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
    ihave ⟨%hbl, Hm⟩ := tsg_mlen $$ Hm
    ihave ⟨Hs, A⟩ := (slots_split (b := sp - 288) 190 8 (by bv_omega)).1 $$ Hs
    ihave ⟨⟨%w0, Hr⟩, -⟩ := slots_succ.1 $$ Hr
    rw [ptsN_eq_bytes 8 (sp - 224) w0]
    have hs8 : (f .GPR)[4]! - 8 = sp - 224 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x406a04#64 := ⟨_, rfl⟩
    have e2 := hgpr
    generalize hG1 : f .GPR = G1 at *
    xstep Hc with Hr writes (bytesOf 8 ra1)
    all_goals try (rw [hs8])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = sp - 224 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
    have h6c : (f .GPR)[6]!.toNat = 2 * cap := by
      rw [hgpr, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      simp; omega
    have h7c : (f .GPR)[7]! = b := by
      rw [hgpr, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h14]
    have M := realloc_spec (E := E) (Φ := Φ) (os := os) (bs := bs) (ra := ra1)
      (dq' := .own 1) (pm' := rwPerm) rfl hcfg hrip
    rw [h4c, h6c, h7c, show sp - 224 - 64 = sp - 288 by bv_omega, hbl] at M
    iapply M $$ Ht HA Hos He A Hr [Hm]
    · iright; iexact Hm
    iintro %f2 %v %⟨hcfg2, hrip2, h02, h42, hk2⟩ HRR HA A Hos He Hr
    subst hra1
    have gk : ∀ j ∈ [3, 5, 12, 13, 14, 15], (f2 .GPR)[j]! = G1[j]! := by
      intro j hj; rw [hk2 j hj, hgpr]
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
    have g3 : (f2 .GPR)[3]! = s := by
      rw [gk 3 (by simp), e2]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
    have g5 : (f2 .GPR)[5]! = BitVec.ofNat 64 (pos + 2) := by
      rw [gk 5 (by simp), e2]; simp (disch := decide) only [vector_set!_getElem!_ne, h5]
    have g12 : (f2 .GPR)[12]! = G0[12]! := by
      rw [gk 12 (by simp), e2]; simp (disch := decide) only [vector_set!_getElem!_ne]
    have g13 : (f2 .GPR)[13]! = BitVec.ofNat 64 (2 * cap) := by
      rw [gk 13 (by simp), e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have g14 : (f2 .GPR)[14]! = b := by
      rw [gk 14 (by simp), e2]; simp (disch := decide) only [vector_set!_getElem!_ne, h14]
    have g15 : (f2 .GPR)[15]! = G0[15]! := by
      rw [gk 15 (by simp), e2]; simp (disch := decide) only [vector_set!_getElem!_ne]
    have g4 : (f2 .GPR)[4]! = sp - 216 := by rw [h42]; bv_omega
    clear gk hk2 M h4c h6c h7c hgpr e2 e1 hs8 hrip hcfg
    generalize hG2 : f2 .GPR = G2 at *
    xstep Hc
    xstep Hc
    xstep Hc
    rw [← bytesOf_qword (0x406a04#64 : BitVec 64)]
    ihave Hr := ptsN_of_bytes $$ Hr
    ihave Hr := slots_of_ptsN $$ Hr
    by_cases hv : v = 0
    · subst hv
      rw [if_pos (by rw [h02]; decide)] at hrip
      ihave ⟨⟨%w1, Hr⟩, -⟩ := slots_succ.1 $$ Hr
      rw [ptsN_eq_bytes 8 (sp - 224) w1]
      have hs8 : (f2 .GPR)[4]! - 8 = sp - 224 := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g4]; bv_omega
      obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x406b86#64 := ⟨_, rfl⟩
      generalize hG3 : f2 .GPR = G3 at *
      xstep Hc with Hr writes (bytesOf 8 ra2)
      all_goals try (rw [hs8])
      all_goals try (subst hra2; mside)
      have h4c : (f2 .GPR)[4]! = sp - 224 := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
      ihave Hs := slots_cat 190 8 (by bv_omega) $$ Hs A
      ihave ⟨-, Hs⟩ := (slots_split (b := sp - 352) 182 16 (by bv_omega)).1 $$ Hs
      have X := oom_part (E := E) (Φ := Φ) (os := os) (pm := pm) hcfg hrip hpm
      rw [h4c, show sp - 224 - 128 = sp - 352 by bv_omega] at X
      iapply X $$ Ht HR Hs Hos HS HΦ
    rw [if_neg (by rw [h02, show (v == 0) = false by simpa using hv]; decide)] at hrip
    icases HRR with (⟨(%h | %h), -⟩ | Hn)
    · exact absurd h hv
    · exfalso; rw [hbl] at h; omega
    have e3 := hgpr
    rw [ptsN_eq_bytes 4 (s + 4#64)]
    xstep Hc with Hl (v := BitVec.ofNat 32 len)
    all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, g3, hgpr])
    all_goals try pside
    have hlen4 : BitVec.setWidth 64 (BitVec.ofNat 32 len) = BitVec.ofNat 64 len := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [← ptsN_eq_bytes 4 (s + 4#64)]
    ihave Hs := slots_cat 190 8 (by bv_omega) $$ Hs A
    iapply (IH (b' := v) (cap' := 2 * cap) hcfg hrip ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega) (by omega)) $$
      Ht HR HΦ Hc Hs Hr [Hos HS He HA HH Hbn Hd Hsd] Hl Hn HR' K
    all_goals first
      | (unfold rtWorldL; iexists os; iframe)
      | (try rw [hgpr]); (try rw [e3]); simp (disch := decide) only [vector_set!_getElem!_ne,
          vector_set!_getElem!_self, g3, g4, g5, g12, g13, g15, h02, hlen4]
  · rw [if_neg (mt (tsg_cf hc1 hlp).1 hlt)] at hrip
    have hK : Cfg f ∧ f .RIP = 0x406a1c#64 ∧ (f .GPR)[4]! = sp - 216 ∧
      (f .GPR)[14]! = b ∧ (f .GPR)[13]! = BitVec.ofNat 64 cap ∧ (f .GPR)[3]! = s ∧
      (f .GPR)[2]! = BitVec.ofNat 64 len ∧
      (f .GPR)[12]! = G0[12]! ∧ (f .GPR)[15]! = G0[15]! ∧ len + pos + 2 ≤ cap ∧ cap < 2 ^ 31 := by
      refine ⟨hcfg, hrip, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, hc1⟩ <;>
        first | (rw [hk _ (by decide)]; assumption) | exact hk _ (by decide)
    iapply K $$ %f %b %cap %bs %hK Hs Hr HW Hl Hm HR'

/-- The grow loop at `0x406a13`, by induction on the remaining capacity growth. -/
theorem tsa_grow {E : CoPset} {Φ : Byte → IP} {sp s : Addr} {pm : Perm} {dq : DFrac} {R : IP}
    {len pos : Nat} (G0 : Vector (BitVec 64) 16) (hlp : pos + 1 + len ≤ 0x3fffffe7) :
    ∀ (n : Nat) {f : Regs} {b : Addr} {cap : Nat} {bs : List Byte}, 2 ^ 31 - cap = n →
    Cfg f → f .RIP = 0x406a13#64 → (f .GPR)[4]! = sp - 216 →
    (f .GPR)[14]! = b → (f .GPR)[13]! = BitVec.ofNat 64 cap → (f .GPR)[3]! = s →
    (f .GPR)[5]! = BitVec.ofNat 64 (pos + 2) → (f .GPR)[2]! = BitVec.ofNat 64 len →
    (f .GPR)[12]! = G0[12]! → (f .GPR)[15]! = G0[15]! → 0 < cap → cap < 2 ^ 31 →
    ⊢ □ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ ⌜pm.r = true⌝ -∗ codeAt 0x406350#64 tsCode -∗
      slots (sp - 1808) 198 -∗ slots (sp - 224) 1 -∗ rtWorldL [s] -∗
      ptsN (s + 4#64) dq rwPerm 4 (BitVec.ofNat 32 len) -∗ mblock b cap bs -∗ R -∗
      tsaGK E Φ sp s dq len pos G0 R -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n IHn =>
  intro f b cap bs hn hcfg hrip h4 h14 h13 h3 h5 h2 h12 h15 hc0 hc1
  iintro #Ht #HR #HΦ %hpm #Hc Hs Hr HW Hl Hm HR' K
  have hK : tsaGK E Φ sp s dq len pos G0 R = tsaGK E Φ sp s dq len pos (f .GPR) R := by
    simp only [tsaGK, h12, h15]
  rw [hK]
  iapply (tsa_grow1 hcfg hrip h4 h14 h13 h3 h5 h2 hlp hc0 hc1 ?_) $$ Ht HR HΦ %hpm Hc Hs Hr HW Hl Hm HR' K
  intro f' b' cap' bs' hcfg' hrip' h4' h14' h13' h3' h5' h2' h12' h15' hcc hc1'
  iintro #Ht #HR #HΦ Hc Hs Hr HW Hl Hm HR' K
  rw [← hK]
  iapply (IHn (2 ^ 31 - cap') (by omega) rfl hcfg' hrip' h4' h14' h13' h3' h5' h2' (h12'.trans h12)
    (h15'.trans h15) (by omega) hc1') $$ Ht HR HΦ %hpm Hc Hs Hr HW Hl Hm HR' K

end heap

end SafeJIT.X86.Sep
