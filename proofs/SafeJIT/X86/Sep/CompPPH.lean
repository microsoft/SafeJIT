/-
`primary_postfix` (`0x402620`): the object literal `{ ... }` (`0x402cca`, the call of
`object_literal` in `primary_postfix.cold` at `0x401000`).
-/
import SafeJIT.X86.Sep.CompPPG

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.object_literal_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `0x401000` (`primary_postfix.cold`): `object_literal(c)`, then the join point `0x40267b`. -/
theorem pp_cold_obj (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hinv : e0.Inv opn)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x401000#64) (h3 : (f .GPR)[3]! = G0[7]!)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) :
    ⊢ □ ppP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗
      ppFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ ppLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e0 ls -∗ nestAt G0[7]! n -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  ihave #Ht := lx_text' $$ HC
  ihave #Hd := pp_cold $$ Ht
  have hs := ppS_succ hn
  have hm : ppS (n + 1) + 14 ≤ ppS n - 32 := by omega
  have hG := pp_G hn hsl
  ihave ⟨Hb, Hsp, S1⟩ := pl_open (ppS (n + 1) + 14) hn hm hsl rfl $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 128) w0]
  generalize hG0 : f .GPR = Gr at *
  have hs0 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 128 := by rw [h4]; bv_omega
  xstep Hd
  have s1 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x401008#64 := ⟨_, rfl⟩
  xstep Hd with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs0])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  subst hra1
  try simp only [BitVec.reduceAdd, BitVec.reduceSignExtend] at hrip
  have h4' : (f .GPR)[4]! = G0[4]! - 128 := by
    simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_self, vector_set!_getElem!_ne]
    exact hs0
  have h7' : (f .GPR)[7]! = G0[7]! := by
    simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_self, vector_set!_getElem!_ne]
    exact h3
  have h3' : (f .GPR)[3]! = G0[7]! := by
    simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_self, vector_set!_getElem!_ne]
    exact h3
  have M := object_literal_spec (E := E) (Φ := Φ) (ra := 0x401008#64) (dq' := .own 1)
    (pm' := rwPerm) (pm := pm) (fa := fa) (fn := fn) (src := src) (bs := bs) (s := s) (e := e0)
    (opn := opn) (ls := ls) (n := n) hcfg hrip rfl (by rw [h4']; bv_omega)
    (by rw [h4']; unfold ppS at *; bv_omega) hn hinv hbs hsrc
  rw [h4', h7'] at M
  iapply M $$ HPI HC HΦ Hsrc Hsp HW HGl HV HPs HN S0
  iintro %f2 %⟨hcfg2, hrip2, hsp2, hcs2⟩ ⟨Hsp, HQ⟩ S0
  unfold ppiPost
  icases HQ with ⟨%e', %hok, HW, HGl, HV, HPs, HN⟩
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := pl_close (ppS (n + 1) + 14) hn hm hsl rfl $$ Hb Hsp S0
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hd
  iapply pp_k0 hok hcfg hrip ?_ ?_ $$ Hc IH HF Lo HW HGl HV HPs HN
  · rw [hgpr, hcs2 3 (by decide), h3']
  · rw [hgpr, hsp2]; bv_omega

variable [SafeJIT.Holds SafeJIT.X86.Sep.accept_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `0x402cca`: `accept(c, "{")`, then `object_literal` (cold) or on to `0x402cdf`. -/
theorem pp_st_obj (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hinv : e0.Inv opn)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402cca#64) (h3 : (f .GPR)[3]! = G0[7]!)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) :
    ⊢ □ ppP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗
      ppFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ ppLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e0 ls -∗ nestAt G0[7]! n -∗
      ppNx E Φ ra dq' pm' fa src bs s e0 opn ls n G0 0x402cdf#64 (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HP HF Lo HW HGl HV HPs HN K
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  ihave %hpm := lx_pm' $$ HC
  ihave #Hw := ol_lit pp_lbrace_ro (by decide) $$ HC
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  generalize hG : f .GPR = Gr at *
  xstep Hc
  have s1 := hgpr
  xstep Hc
  have s2 := hgpr
  have c6 : (f .GPR)[6]! = 0x41811b#64 := by
    simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl
  have c7 : (f .GPR)[7]! = G0[7]! := by
    simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try exact h3
  have c4 : (f .GPR)[4]! = G0[4]! - 120 := by
    simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]; try exact h4
  have M := pp_accept (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) (src := src) (p := pm)
    (w := [123]) hpm hal hn hsl hbs (a := 0x402cd2#64) (by decide) hcfg hrip c4 c7
  rw [c6] at M
  iapply M $$ Hc HC HΦ Hsrc Hw Lo HV HW HT
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Lo HV HW HT
  have hk : ∀ j ∈ calleeSaved, (f2 .GPR)[j]! = Gr[j]! := by
    intro j hj; rw [hk2 j hj]
    simp only [hgpr, s1]
    repeat rw [ppcs_set hj (by decide)]
  have g3 : (f2 .GPR)[3]! = G0[7]! := by rw [hk 3 (by decide)]; exact h3
  clear hk2 c6 c7 c4 M s1 s2
  clear hrip hcfg
  have hcfg := hcfg2
  have hrip := hrip2
  simp only [BitVec.reduceAdd] at hrip
  clear hrip2 hcfg2
  generalize hG2 : f2 .GPR = G2 at *
  ihave HPs : pStX G0[7]! src bs s e0 ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (pp_cold_obj hal hn hsl hbs hsrc hinv hcfg hrip (by ppk g3) (by ppk h42)) $$ HP HF Lo HW
      HGl HV HPs HN
  · iapply K $$ %f2 %⟨hcfg, hrip, by ppk h42, fun j hj => by ppk (hk j hj)⟩ HF Lo HW HGl HV HPs HN

end

end SafeJIT.X86.Sep
