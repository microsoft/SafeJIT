/-
`parse_prec_inner` (`0x402e50`): the prefix operators `!`, `-`, `~` and `+` (`0x4030c7`,
`0x40303c`, `0x4034af`, `0x40311e`): the operand at precedence `13` (nested), then the unary
opcode, then the operator loop.
-/
import SafeJIT.X86.Sep.CompPKH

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
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- A unary operator: `parse_prec_inner(c, 13)` (nested), then `emit_op_effect(c, op, 1, 1)`,
then the operator loop. -/
theorem pki_un (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hinv : e0.Inv opn) {a : Addr}
    {op : Nat} (ha : (a = 0x4030c7#64 ∧ op = 28) ∨ (a = 0x40303c#64 ∧ op = 29) ∨
      (a = 0x4034af#64 ∧ op = 30) ∨ (a = 0x40311e#64 ∧ op = 27))
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!) :
    ⊢ pkB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e0 f := by
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  have hop1 : 27 ≤ op ∧ op ≤ 30 := by omega
  rcases ha with ⟨rfl, hop⟩ | ⟨rfl, hop⟩ | ⟨rfl, hop⟩ | ⟨rfl, hop⟩
  all_goals
    iapply (pk_nest_inc hal hn hsl (a := _) (b := _)
      (by repeat (first | exact Or.inl ⟨rfl, rfl⟩ | apply Or.inr)) hcfg hrip h5 h4)
      $$ Hc HC HΦ Lo HV HW HN
    iintro %f1 %⟨hcfg1, hrip1, hn1, hk1⟩ Lo HV HW HN
    have g4 : (f1 .GPR)[4]! = G0[4]! - 120 := by rw [hk1 4 (by decide), h4]
    have g5 : (f1 .GPR)[5]! = G0[7]! := by rw [hk1 5 (by decide), h5]
    clear hk1 hrip hcfg h4 h5
    have hcfg := hcfg1
    have hrip := hrip1
    clear hrip1 hcfg1
    generalize hG1 : f1 .GPR = G1 at *
    xstep Hc
    have s1 := hgpr
    xstep Hc
    iapply (pk_ppi (prec := 13) (by omega) hn1 hal hsl hbs hsrc (a := _) (by decide)
      hcfg hrip (by ppk g4)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact g5)
      (by
        rw [hgpr]; simp (disch := decide) only [s1, gpr32, vector_set!_getElem!_ne,
          vector_set!_getElem!_self, hG1]
        all_goals first | rfl | decide) hinv)
      $$ Hc HPI HC HΦ Hsrc Lo HW HGl HV HPs HN
    iintro %f2 %e' %⟨⟨hcfg2, hrip2, h42, hk2⟩, hok2⟩ Lo HW HGl HV HPs HN
    have k5 : (f2 .GPR)[5]! = G0[7]! := by
      rw [hk2 5 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]
      exact g5
    clear hk2 s1 hrip hcfg
    have hcfg := hcfg2
    have hrip := hrip2
    simp only [BitVec.reduceAdd] at hrip
    clear hrip2 hcfg2
    iapply (pk_nest_dec (a := _) (by simp) hcfg hrip k5 hn1) $$ Hc HN
    iintro %f3 %⟨hcfg3, hrip3, hg3⟩ HN
    clear hrip hcfg
    have hcfg := hcfg3
    have hrip := hrip3
    simp only [BitVec.reduceAdd] at hrip
    clear hrip3 hcfg3
    rw [← hg3] at k5 h42
    clear hg3
    generalize hG3 : f3 .GPR = G3 at *
    xstep Hc
    have s1 := hgpr
    xstep Hc
    have s2 := hgpr
    xstep Hc
    have s3 := hgpr
    xstep Hc
    have hsp : 1 ≤ e'.sp := by have := hok2.2.2.1; omega
    have M := pk_eoe (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) (s := s) (e := e')
      (op := op) (pops := 1) (pushes := 1) hal hn hsl (a := _) (by decide) hcfg hrip
      (by simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne]; exact h42)
      (by
        simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne,
          vector_set!_getElem!_self]
        exact k5)
      (by
        rw [hop]
        simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne,
          vector_set!_getElem!_self, gpr32]
        all_goals first | rfl | decide)
      (by
        simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne,
          vector_set!_getElem!_self, gpr32]
        all_goals first | rfl | decide)
      (by
        simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne,
          vector_set!_getElem!_self, gpr32]
        all_goals first | rfl | decide)
      (by omega) hsp (by omega)
    unfold pStX
    icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
    iapply M $$ Hc HC HΦ Lo HV HW Hfs HE
    iintro %f4 %⟨⟨hcfg4, hrip4, h44, hk4⟩, -⟩ Lo HV HW Hfs HE
    have k45 : (f4 .GPR)[5]! = G0[7]! := by
      rw [hk4 5 (by decide)]
      simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne]; exact k5
    ihave ⟨%hb2, HE⟩ := emAt_ok $$ HE
    have ok3 := pk_un_ok hok2 hop1.1 hop1.2 hb2.2 hb2.1
    simp only [BitVec.reduceAdd] at hrip4
    iapply (pk_back ok3 (a := _) (by simp [pkBack]) hcfg4 hrip4 k45 h44)
      $$ HP HF Lo HW HGl HV [HT Hfs HE Hcs Hlc] HN
    unfold pStX lvCs
    rw [eoe_nc, eoe_ni, eoe_nl]
    iframe

end

end SafeJIT.X86.Sep
