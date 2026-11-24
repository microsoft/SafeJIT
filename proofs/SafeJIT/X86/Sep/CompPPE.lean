/-
`primary_postfix` (`0x402620`): the nesting counter around the recursive calls of
`parse_prec_inner`, and the parenthesised expression `( e )` (`0x402b9b`).
-/
import SafeJIT.X86.Sep.CompPPD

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
variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `++c->nesting > 1000`: fail with "nesting too deep" (`0x402be8`), else go on (at `b`). -/
theorem pp_nest_inc (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) {a b : Addr}
    (ha : (a = 0x402805#64 ∧ b = 0x40281f#64) ∨ (a = 0x4029df#64 ∧ b = 0x4029f9#64) ∨
      (a = 0x402bac#64 ∧ b = 0x402bc2#64) ∨ (a = 0x402c28#64 ∧ b = 0x402c3e#64))
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a) (h3 : (f .GPR)[3]! = G0[7]!)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) :
    ⊢ codeAt 0x402620#64 ppCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ ppLo G0 n -∗ cpVarsF fa -∗
      rtWorld -∗ nestAt G0[7]! n -∗
      (∀ f2, ⌜Cfg f2 ∧ f2 .RIP = b ∧ n + 1 ≤ 1000 ∧
          ∀ j, j ≠ 0 → (f2 .GPR)[j]! = (f .GPR)[j]!⌝ -∗
        ppLo G0 n -∗ cpVarsF fa -∗ rtWorld -∗ nestAt G0[7]! (n + 1) -∗
        WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ Lo HV HW HN K
  generalize hG : f .GPR = Gr at *
  unfold nestAt
  rw [ptsN_eq_bytes 4 (G0[7]! + 136#64)]
  have h1 : BitVec.ofNat 32 (n + 1) ≤ 1001#32 := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; show n + 1 ≤ 1001; omega
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    xstep Hc with HN (v := BitVec.ofNat 32 n)
    all_goals try rw [h3]
    all_goals try pside4
    have s1 := hgpr
    xstep Hc
    have s2 := hgpr
    xstep Hc with HN writes (bytesOf 4 (BitVec.ofNat 32 (n + 1)))
    all_goals try rw [h3]
    all_goals try pside4
    all_goals try (simp (disch := decide) only [gpr32, s2, s1, vector_set!_getElem!_self]; rw [ppr_inc]; pside4)
    have s3 := hgpr
    xstep Hc
    have s4 := hgpr
    xstep Hc
    have s5 := hgpr
    split at hrip <;> rename_i hz <;>
      simp (disch := decide) only [gpr32, s4, s3, s2, s1, vector_set!_getElem!_self, Functions.RAX,
        ppr_inc] at hz
    · -- "nesting too deep"
      xstep Hc
      xstep Hc
      iapply (pp_err_lit (w := cMsg "nesting too deep") hn hal hsl (a := 0x402bef#64) (by decide)
        hcfg hrip (by kept (by first | exact h4 | (rw [s2, s1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4)))
        (by oreg; exact nest_msg) (by decide) (by decide)) $$ Hc HC HΦ Lo HV HW
    · have hn1 : n + 1 ≤ 1000 := by
        have := ppr_le h1 hz; rw [BitVec.le_def] at this; simp at this; omega
      ihave HN := ptsN_of_bytes $$ HN
      iapply K $$ %f %⟨hcfg, hrip, hn1, ?_⟩ Lo HV HW HN
      intro j hj
      simp (disch := omega) only [s5, s4, s3, s2, s1, vector_set!_getElem!_ne]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `--c->nesting` (at `a`, then `a + 7`). -/
theorem pp_nest_dec {a : Addr}
    (ha : a = 0x40282f#64 ∨ a = 0x402a09#64 ∨ a = 0x402bcf#64 ∨ a = 0x402c4f#64)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a) (h3 : (f .GPR)[3]! = G0[7]!) (_hn : n + 1 ≤ 1000) :
    ⊢ codeAt 0x402620#64 ppCode -∗ nestAt G0[7]! (n + 1) -∗
      (∀ f2, ⌜Cfg f2 ∧ f2 .RIP = a + 7 ∧ f2 .GPR = f .GPR⌝ -∗ nestAt G0[7]! n -∗
        WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HN K
  generalize hG : f .GPR = Gr at *
  unfold nestAt
  ihave HN := ppr_bytes $$ HN
  rcases ha with rfl | rfl | rfl | rfl
  all_goals
    xstep Hc with HN writes (bytesOf 4 (BitVec.ofNat 32 n)) (v := BitVec.ofNat 32 (n + 1))
    all_goals try (rw [h3])
    all_goals try pside4
    · rw [show BitVec.ofNat 32 (n + 1) - 1#32 = BitVec.ofNat 32 n by
        apply BitVec.eq_of_toNat_eq; simp; omega]
      pside4
    ihave HN := ptsN_of_bytes $$ HN
    iapply K $$ %f %⟨hcfg, hrip, ?_⟩ HN
    first | exact hG | (rw [hgpr]) | rfl

variable [SafeJIT.Holds SafeJIT.X86.Sep.accept_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x402b9b`: `accept(c, "(")`; if so `( e )` and the join point, else go on at `0x402c0b`. -/
theorem pp_st_paren (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hinv : e0.Inv opn)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402b9b#64) (h3 : (f .GPR)[3]! = G0[7]!)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) :
    ⊢ □ ppP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗
      ppFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ ppLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e0 ls -∗ nestAt G0[7]! n -∗
      ppNx E Φ ra dq' pm' fa src bs s e0 opn ls n G0 0x402c0b#64 (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HP HF Lo HW HGl HV HPs HN K
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  ihave %hpm := lx_pm' $$ HC
  ihave #Hw := ol_lit pp_lparen_ro (by decide) $$ HC
  ihave #Hw2 := ol_lit pp_rparen_ro (by decide) $$ HC
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  generalize hG : f .GPR = Gr at *
  xstep Hc
  have s1 := hgpr
  xstep Hc
  have c6 : (f .GPR)[6]! = 0x418104#64 := by
    simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl
  have c7 : (f .GPR)[7]! = G0[7]! := by
    simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try exact h3
  have c4 : (f .GPR)[4]! = G0[4]! - 120 := by
    simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]; try exact h4
  have M := pp_accept (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) (src := src) (p := pm)
    (w := [40]) hpm hal hn hsl hbs (a := 0x402ba3#64) (by decide) hcfg hrip c4 c7
  rw [c6] at M
  iapply M $$ Hc HC HΦ Hsrc Hw Lo HV HW HT
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Lo HV HW HT
  have hk : ∀ j ∈ calleeSaved, (f2 .GPR)[j]! = Gr[j]! := by
    intro j hj; rw [hk2 j hj]; simp only [hgpr, s1]; repeat rw [ppcs_set hj (by decide)]
  have g3 : (f2 .GPR)[3]! = G0[7]! := by rw [hk 3 (by decide), h3]
  clear hk2 c6 c7 c4 M s1
  clear hrip hcfg
  have hcfg := hcfg2
  have hrip := hrip2
  simp only [BitVec.reduceAdd] at hrip
  clear hrip2 hcfg2
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  split at hrip
  · ihave HPs : pStX G0[7]! src bs s e0 ls $$ [HT Hfs HE Hcs Hlc]
    · unfold pStX; iframe
    iapply K $$ %f2 %⟨hcfg, hrip, by ppk h42, fun j hj => by ppk (hk j hj)⟩ HF Lo HW HGl HV HPs HN
  · iapply (pp_nest_inc hal hn hsl (a := 0x402bac#64) (b := 0x402bc2#64) (by simp) hcfg hrip
      (by ppk g3) (by ppk h42)) $$ Hc HC HΦ Lo HV HW HN
    iintro %f3 %⟨hcfg3, hrip3, hn1, hk3⟩ Lo HV HW HN
    have g33 : (f3 .GPR)[3]! = G0[7]! := by rw [hk3 3 (by decide)]; ppk g3
    have g34 : (f3 .GPR)[4]! = G0[4]! - 120 := by rw [hk3 4 (by decide)]; ppk h42
    clear hrip hcfg
    have hcfg := hcfg3
    have hrip := hrip3
    clear hrip3 hcfg3
    generalize hG3 : f3 .GPR = G3 at *
    xstep Hc
    have s1 := hgpr
    xstep Hc
    ihave HPs : pStX G0[7]! src bs s e0 ls $$ [HT Hfs HE Hcs Hlc]
    · unfold pStX; iframe
    iapply (pp_ppi (src := src) hn1 hal hsl hbs hsrc (a := 0x402bca#64) (by decide) hcfg hrip
      (by simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]; try exact g34)
      (by simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try exact g33)
      (by simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
      hinv) $$ Hc HPI HC HΦ Hsrc Lo HW HGl HV HPs HN
    iintro %f4 %e' %⟨⟨hcfg4, hrip4, h44, hk4⟩, hok⟩ Lo HW HGl HV HPs HN
    have g43 : (f4 .GPR)[3]! = G0[7]! := by
      rw [hk4 3 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]; try exact g33
    clear hrip hcfg s1
    have hcfg := hcfg4
    have hrip := hrip4
    simp only [BitVec.reduceAdd] at hrip
    clear hrip4 hcfg4
    iapply (pp_nest_dec (a := 0x402bcf#64) (by simp) hcfg hrip g43 hn1) $$ Hc HN
    iintro %f5 %⟨hcfg5, hrip5, hg5⟩ HN
    rw [← hg5] at g43 h44
    clear hrip hcfg
    have hcfg := hcfg5
    have hrip := hrip5
    simp only [BitVec.reduceAdd] at hrip
    clear hrip5 hcfg5
    generalize hG5 : f5 .GPR = G5 at *
    xstep Hc
    have s1 := hgpr
    xstep Hc
    have c6 : (f5 .GPR)[6]! = 0x418529#64 := by
      simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl
    have c7 : (f5 .GPR)[7]! = G0[7]! := by
      simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try exact g43
    have c4 : (f5 .GPR)[4]! = G0[4]! - 120 := by
      simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]; try exact h44
    unfold pStX
    icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
    have M := pp_expect (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) (src := src) (p := pm)
      (w := [41]) hpm hal hn hsl hbs hsrc (by decide) (a := 0x402bde#64) (by decide) hcfg hrip c4 c7
      (by rw [c6]; decide)
    rw [c6] at M
    iapply M $$ Hc HC HΦ Hsrc Hw2 Lo HV HW HT
    iintro %f6 %⟨hcfg6, hrip6, h46, hk6⟩ Lo HV HW HT
    have g63 : (f6 .GPR)[3]! = G0[7]! := by
      rw [hk6 3 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]; try exact g43
    ihave HPs : pStX G0[7]! src bs s e' ls $$ [HT Hfs HE Hcs Hlc]
    · unfold pStX; iframe
    clear hrip hcfg
    have hcfg := hcfg6
    have hrip := hrip6
    simp only [BitVec.reduceAdd] at hrip
    clear hrip6 hcfg6
    xstep Hc
    iapply (pp_k0 hok hcfg hrip (by ppk g63) (by ppk h46)) $$ Hc IH HF Lo HW HGl HV HPs HN

end

end SafeJIT.X86.Sep
