/-
`primary_postfix` (`0x402620`): the keyword constants `true`, `false`, `null` and `undefined`
(`accept` then `emit_const`), the first stages of the body's `accept` chain.
-/
import SafeJIT.X86.Sep.CompPPC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

theorem pp_true_ro : RoHas 0x4180ea#64 ([116, 114, 117, 101] ++ [0]) := by decide +kernel
theorem pp_false_ro : RoHas 0x4180ef#64 ([102, 97, 108, 115, 101] ++ [0]) := by decide +kernel
theorem pp_null_ro : RoHas 0x4180f5#64 ([110, 117, 108, 108] ++ [0]) := by decide +kernel
theorem pp_undef_ro : RoHas 0x4180fa#64
    ([117, 110, 100, 101, 102, 105, 110, 101, 100] ++ [0]) := by decide +kernel
theorem pp_lparen_ro : RoHas 0x418104#64 ([40] ++ [0]) := by decide +kernel
theorem pp_lbrack_ro : RoHas 0x418117#64 ([91] ++ [0]) := by decide +kernel
theorem pp_lbrace_ro : RoHas 0x41811b#64 ([123] ++ [0]) := by decide +kernel
theorem pp_rparen_ro : RoHas 0x418529#64 ([41] ++ [0]) := by decide +kernel
theorem pp_rbrack_ro : RoHas 0x418421#64 ([93] ++ [0]) := by decide +kernel

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The body's persistent context. -/
abbrev ppP (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (pm : Perm)
    (fa : Addr) (fn : List Byte) (src : Addr) (bs : List Byte) (s : Addr) (e0 : Em)
    (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) (G0 : Vector (BitVec 64) 16) : IP :=
  iprop(codeAt 0x402620#64 ppCode ∗ PPIX ∗ cCtx pm fa fn ∗ Φ 1 ∗ cstrQ src .discard rwPerm bs ∗
    ppH E Φ ra dq' pm' fa src bs s e0 opn ls n G0)

/-- A later stage of the body (at `a`), with the callee-saved registers of `Gr`. -/
abbrev ppNx (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (fa : Addr)
    (src : Addr) (bs : List Byte) (s : Addr) (e0 : Em) (opn : List (Nat × Nat)) (ls : List Loc)
    (n : Nat) (G0 : Vector (BitVec 64) 16) (a : Addr) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(∀ f2, ⌜Cfg f2 ∧ f2 .RIP = a ∧ (f2 .GPR)[4]! = G0[4]! - 120 ∧
      ∀ j ∈ calleeSaved, (f2 .GPR)[j]! = Gr[j]!⌝ -∗
    ppFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ ppLo G0 n -∗ rtWorld -∗ globalsInv -∗
    cpVarsF fa -∗ pStX G0[7]! src bs s e0 ls -∗ nestAt G0[7]! n -∗
    WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }})

theorem ppcs_set {Gr : Vector (BitVec 64) 16} {j k : Nat} (hj : j ∈ calleeSaved)
    (hk : k ∉ calleeSaved) (v : BitVec 64) : (Gr.set! k v)[j]! = Gr[j]! :=
  vector_set!_getElem!_ne _ _ _ _ (by rintro rfl; exact hk hj)

theorem ppP_mk : ⊢ codeAt 0x402620#64 ppCode -∗ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
    □ cstrQ src .discard rwPerm bs -∗ □ ppH E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗
    □ ppP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 := by
  iintro #Hc #HPI #HC #HΦ #Hsrc #IH
  imodintro
  isplitr; · iexact Hc
  isplitr; · iexact HPI
  isplitr; · iexact HC
  isplitr; · iexact HΦ
  isplitr; · iexact Hsrc
  iexact IH

set_option hygiene false in
/-- A register kept through steps that may or may not have written the GPRs. -/
macro "ppk" h:term : tactic => `(tactic| first | exact $h | kept $h | (rw [hgpr]; exact $h))

variable [SafeJIT.Holds SafeJIT.X86.Sep.accept_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_const_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_const(c, v)` at `a` for a keyword constant, then the join point `0x40267b`. -/
theorem pp_kconst (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) (hinv : e0.Inv opn) {a : Addr}
    (ha : a = 0x402676#64 ∨ a = 0x4026df#64 ∨ a = 0x402b80#64 ∨ a = 0x402c01#64)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h3 : (f .GPR)[3]! = G0[7]!) (h4 : (f .GPR)[4]! = G0[4]! - 120) (h7 : (f .GPR)[7]! = G0[7]!)
    (hv : IsSpecial (f .GPR)[6]!) :
    ⊢ □ ppP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗
      ppFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ ppLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e0 ls -∗ nestAt G0[7]! n -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HP HF Lo HW HGl HV HPs HN
  icases HP with ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩
  ihave #Hv : □ valOk (f .GPR)[6]! $$ []
  · imodintro; iapply special_valOk hv
  have hc : (a, 0x401f20#64) ∈ ppCalls := by
    rcases ha with rfl | rfl | rfl | rfl <;> decide
  iapply (pp_ec hal hn hsl hc hcfg hrip h4 h7 (e := e0) ⟨Em.Ext.refl e0, hinv, rfl, rfl, Em.PS.refl _⟩)
    $$ Hc HC HΦ Hv Lo HV HW HPs
  iintro %f2 %e' %⟨⟨hcfg2, hrip2, h42, hk2⟩, hok⟩ Lo HV HW HPs
  have g3 : (f2 .GPR)[3]! = G0[7]! := by rw [hk2 3 (by decide), h3]
  clear hk2
  rcases ha with rfl | rfl | rfl | rfl
  · iapply (pp_k0 hok hcfg2 (by rw [hrip2]; rfl) g3 h42) $$ Hc IH HF Lo HW HGl HV HPs HN
  all_goals
    clear hrip hcfg h3 h4 h7 hv
    have hcfg := hcfg2
    have hrip := hrip2
    simp only [BitVec.reduceAdd] at hrip
    clear hrip2 hcfg2
    generalize hG2 : f2 .GPR = G2 at *
    xstep Hc
    iapply (pp_k0 hok hcfg hrip (by kept g3) (by kept h42)) $$ Hc IH HF Lo HW HGl HV HPs HN

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x402b8a`: `accept(c, "undefined")`; if so `emit_const`, else go on at `0x402b9b`. -/
theorem pp_st_undef (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30) (hinv : e0.Inv opn)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402b8a#64) (h3 : (f .GPR)[3]! = G0[7]!)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) :
    ⊢ □ ppP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗
      ppFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ ppLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e0 ls -∗ nestAt G0[7]! n -∗
      ppNx E Φ ra dq' pm' fa src bs s e0 opn ls n G0 0x402b9b#64 (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HP HF Lo HW HGl HV HPs HN K
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  ihave %hpm := lx_pm' $$ HC
  ihave #Hw := ol_lit pp_undef_ro (by decide) $$ HC
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  generalize hG : f .GPR = Gr at *
  xstep Hc
  xstep Hc
  have c6 : (f .GPR)[6]! = 0x4180fa#64 := by oreg; try rfl
  have c7 : (f .GPR)[7]! = G0[7]! := by oreg; first | exact h3 | exact h7
  have M := pp_accept (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) (src := src) (p := pm)
    (w := [117, 110, 100, 101, 102, 105, 110, 101, 100]) hpm hal hn hsl hbs (a := 0x402b92#64) (by decide) hcfg hrip (by ppk h4) c7
  rw [c6] at M
  iapply M $$ Hc HC HΦ Hsrc Hw Lo HV HW HT
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Lo HV HW HT
  have hk : ∀ j ∈ calleeSaved, (f2 .GPR)[j]! = Gr[j]! := by
    intro j hj; rw [hk2 j hj]; first | (rw [hgpr]; repeat rw [ppcs_set hj (by decide)]) | rfl
  have g3 : (f2 .GPR)[3]! = G0[7]! := by rw [hk 3 (by decide), h3]
  clear hk2 c6 c7 M
  ihave HPs : pStX G0[7]! src bs s e0 ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  clear hrip hcfg
  have hcfg := hcfg2
  have hrip := hrip2
  simp only [BitVec.reduceAdd] at hrip
  clear hrip2 hcfg2
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  split at hrip
  · xstep Hc
    xstep Hc
    iapply (pp_kconst hal hn hsl hinv (a := 0x402c01#64) (by simp) hcfg hrip (by oreg; exact g3)
      (by oreg; exact h42) (by oreg; exact g3) (by oreg; unfold IsSpecial; exact ⟨by decide, by decide⟩)) $$ HP HF Lo HW HGl HV HPs HN
  · iapply K $$ %f2 %⟨hcfg, hrip, by ppk h42, fun j hj => by ppk (hk j hj)⟩ HF Lo HW HGl HV HPs HN

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x4026bd`: `accept(c, "null")`; if so `emit_const`, else go on at `0x402b8a`. -/
theorem pp_st_null (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30) (hinv : e0.Inv opn)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4026bd#64) (h3 : (f .GPR)[3]! = G0[7]!)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) :
    ⊢ □ ppP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗
      ppFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ ppLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e0 ls -∗ nestAt G0[7]! n -∗
      ppNx E Φ ra dq' pm' fa src bs s e0 opn ls n G0 0x402b9b#64 (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HP HF Lo HW HGl HV HPs HN K
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  ihave %hpm := lx_pm' $$ HC
  ihave #Hw := ol_lit pp_null_ro (by decide) $$ HC
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  generalize hG : f .GPR = Gr at *
  xstep Hc
  xstep Hc
  have c6 : (f .GPR)[6]! = 0x4180f5#64 := by oreg; try rfl
  have c7 : (f .GPR)[7]! = G0[7]! := by oreg; first | exact h3 | exact h7
  have M := pp_accept (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) (src := src) (p := pm)
    (w := [110, 117, 108, 108]) hpm hal hn hsl hbs (a := 0x4026c5#64) (by decide) hcfg hrip (by ppk h4) c7
  rw [c6] at M
  iapply M $$ Hc HC HΦ Hsrc Hw Lo HV HW HT
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Lo HV HW HT
  have hk : ∀ j ∈ calleeSaved, (f2 .GPR)[j]! = Gr[j]! := by
    intro j hj; rw [hk2 j hj]; first | (rw [hgpr]; repeat rw [ppcs_set hj (by decide)]) | rfl
  have g3 : (f2 .GPR)[3]! = G0[7]! := by rw [hk 3 (by decide), h3]
  clear hk2 c6 c7 M
  ihave HPs : pStX G0[7]! src bs s e0 ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  clear hrip hcfg
  have hcfg := hcfg2
  have hrip := hrip2
  simp only [BitVec.reduceAdd] at hrip
  clear hrip2 hcfg2
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (pp_st_undef hal hn hsl hbs hinv hcfg hrip (by ppk g3) (by ppk h42)) $$ HP HF Lo HW HGl HV HPs HN
    iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩
    iapply K $$ %f3 %⟨hcfg3, hrip3, h43, fun j hj => (hk3 j hj).trans (by ppk (hk j hj))⟩
  · xstep Hc
    xstep Hc
    iapply (pp_kconst hal hn hsl hinv (a := 0x4026df#64) (by simp) hcfg hrip (by oreg; exact g3)
      (by oreg; exact h42) (by oreg; exact g3) (by oreg; unfold IsSpecial; exact ⟨by decide, by decide⟩)) $$ HP HF Lo HW HGl HV HPs HN

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x4026a8`: `accept(c, "false")`; if so `emit_const`, else go on at `0x4026bd`. -/
theorem pp_st_false (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30) (hinv : e0.Inv opn)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4026a8#64) (h3 : (f .GPR)[3]! = G0[7]!)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) :
    ⊢ □ ppP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗
      ppFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ ppLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e0 ls -∗ nestAt G0[7]! n -∗
      ppNx E Φ ra dq' pm' fa src bs s e0 opn ls n G0 0x402b9b#64 (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HP HF Lo HW HGl HV HPs HN K
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  ihave %hpm := lx_pm' $$ HC
  ihave #Hw := ol_lit pp_false_ro (by decide) $$ HC
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  generalize hG : f .GPR = Gr at *
  xstep Hc
  xstep Hc
  have c6 : (f .GPR)[6]! = 0x4180ef#64 := by oreg; try rfl
  have c7 : (f .GPR)[7]! = G0[7]! := by oreg; first | exact h3 | exact h7
  have M := pp_accept (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) (src := src) (p := pm)
    (w := [102, 97, 108, 115, 101]) hpm hal hn hsl hbs (a := 0x4026b0#64) (by decide) hcfg hrip (by ppk h4) c7
  rw [c6] at M
  iapply M $$ Hc HC HΦ Hsrc Hw Lo HV HW HT
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Lo HV HW HT
  have hk : ∀ j ∈ calleeSaved, (f2 .GPR)[j]! = Gr[j]! := by
    intro j hj; rw [hk2 j hj]; first | (rw [hgpr]; repeat rw [ppcs_set hj (by decide)]) | rfl
  have g3 : (f2 .GPR)[3]! = G0[7]! := by rw [hk 3 (by decide), h3]
  clear hk2 c6 c7 M
  ihave HPs : pStX G0[7]! src bs s e0 ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  clear hrip hcfg
  have hcfg := hcfg2
  have hrip := hrip2
  simp only [BitVec.reduceAdd] at hrip
  clear hrip2 hcfg2
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  split at hrip
  · xstep Hc
    xstep Hc
    iapply (pp_kconst hal hn hsl hinv (a := 0x402b80#64) (by simp) hcfg hrip (by oreg; exact g3)
      (by oreg; exact h42) (by oreg; exact g3) (by oreg; unfold IsSpecial; exact ⟨by decide, by decide⟩)) $$ HP HF Lo HW HGl HV HPs HN
  · iapply (pp_st_null hal hn hsl hbs hinv hcfg hrip (by ppk g3) (by ppk h42)) $$ HP HF Lo HW HGl HV HPs HN
    iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩
    iapply K $$ %f3 %⟨hcfg3, hrip3, h43, fun j hj => (hk3 j hj).trans (by ppk (hk j hj))⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x40265b`: `accept(c, "true")`; if so `emit_const`, else go on at `0x4026a8`. -/
theorem pp_st_true (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30) (hinv : e0.Inv opn)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40265b#64) (h3 : (f .GPR)[3]! = G0[7]!)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h7 : (f .GPR)[7]! = G0[7]!) :
    ⊢ □ ppP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗
      ppFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ ppLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e0 ls -∗ nestAt G0[7]! n -∗
      ppNx E Φ ra dq' pm' fa src bs s e0 opn ls n G0 0x402b9b#64 (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HP HF Lo HW HGl HV HPs HN K
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  ihave %hpm := lx_pm' $$ HC
  ihave #Hw := ol_lit pp_true_ro (by decide) $$ HC
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  generalize hG : f .GPR = Gr at *
  xstep Hc
  have c6 : (f .GPR)[6]! = 0x4180ea#64 := by oreg; try rfl
  have c7 : (f .GPR)[7]! = G0[7]! := by oreg; first | exact h3 | exact h7
  have M := pp_accept (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) (src := src) (p := pm)
    (w := [116, 114, 117, 101]) hpm hal hn hsl hbs (a := 0x402660#64) (by decide) hcfg hrip (by ppk h4) c7
  rw [c6] at M
  iapply M $$ Hc HC HΦ Hsrc Hw Lo HV HW HT
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Lo HV HW HT
  have hk : ∀ j ∈ calleeSaved, (f2 .GPR)[j]! = Gr[j]! := by
    intro j hj; rw [hk2 j hj]; first | (rw [hgpr]; repeat rw [ppcs_set hj (by decide)]) | rfl
  have g3 : (f2 .GPR)[3]! = G0[7]! := by rw [hk 3 (by decide), h3]
  clear hk2 c6 c7 M
  ihave HPs : pStX G0[7]! src bs s e0 ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  clear hrip hcfg
  have hcfg := hcfg2
  have hrip := hrip2
  simp only [BitVec.reduceAdd] at hrip
  clear hrip2 hcfg2
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (pp_st_false hal hn hsl hbs hinv hcfg hrip (by ppk g3) (by ppk h42)) $$ HP HF Lo HW HGl HV HPs HN
    iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩
    iapply K $$ %f3 %⟨hcfg3, hrip3, h43, fun j hj => (hk3 j hj).trans (by ppk (hk j hj))⟩
  · xstep Hc
    xstep Hc
    iapply (pp_kconst hal hn hsl hinv (a := 0x402676#64) (by simp) hcfg hrip (by oreg; exact g3)
      (by oreg; exact h42) (by oreg; exact g3) (by oreg; unfold IsSpecial; exact ⟨by decide, by decide⟩)) $$ HP HF Lo HW HGl HV HPs HN

end

end SafeJIT.X86.Sep
