/-
`parse_prec_inner` (`0x402e50`): a plain assignment `lv = e` (`0x4034fc`): the right operand at
precedence `1` (nested), then `store_lv` (`0x403022`); and no assignment (`0x40316b`):
`load_lv(c, lv)`, then the operator loop.
-/
import SafeJIT.X86.Sep.CompPKK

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
  [SafeJIT.Holds SafeJIT.X86.Sep.store_lv_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4034fc`: `lv = e`. -/
theorem pkm_plain (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} {kd : BitVec 32} {i : Nat}
    {w : BitVec 64} (hok : ExprOk e0 e opn (lvW kd)) (hlv : LvC e kd i)
    (k0 : kd ≠ 0#32) (hw : w.extractLsb' 0 32 = kd ∧ w.extractLsb' 32 32 = BitVec.ofNat 32 i)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4034fc#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!) :
    ⊢ codeAt 0x402e50#64 pkCode -∗ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ □ lvPN kd i -∗
      pkFL E Φ ra dq' pm' fa src bs s e0 opn ls n G0 w -∗ pkLo G0 n -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HPI #HC #HΦ #Hsrc #Hpn HF Lo HW HGl HV HPs HN
  iapply (pk_nest_inc hal hn hsl (a := 0x4034fc#64) (b := 0x403516#64)
    (by decide) hcfg hrip h5 h4)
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
  iapply (pk_ppi (prec := 1) (by omega) hn1 hal hsl hbs hsrc (a := 0x40351e#64) (by decide)
    hcfg hrip (by ppk g4)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact g5)
    (by
      rw [hgpr]; simp (disch := decide) only [s1, gpr32, vector_set!_getElem!_ne,
        vector_set!_getElem!_self, hG1]
      all_goals first | rfl | decide) hok.2.1)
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
  have ok3 := hok.trans hok2
  have hlv' : LvC e' kd i :=
    ⟨hlv.1, hlv.2.1, fun h => by rw [ok3.2.2.2.1, ← hok.2.2.2.1]; exact hlv.2.2.1 h, hlv.2.2.2⟩
  iapply (pkk_tail hpr' hal hn hsl ok3 hlv' k0 hw hcfg hrip (by ppk h42) (by ppk k5))
    $$ Hc HC HΦ Hpn HF Lo HW HGl HV HPs HN

variable [SafeJIT.Holds SafeJIT.X86.Sep.load_lv_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x40316b`: no assignment: `load_lv(c, lv)`, then the operator loop. -/
theorem pkm_load (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) {e : Em} {kd : BitVec 32} {i : Nat}
    {w : BitVec 64} (hok : ExprOk e0 e opn (lvW kd)) (hlv : LvC e kd i)
    (hw : w.extractLsb' 0 32 = kd ∧ w.extractLsb' 32 32 = BitVec.ofNat 32 i)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40316b#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!) :
    ⊢ □ pkP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗ □ lvPN kd i -∗
      pkFL E Φ ra dq' pm' fa src bs s e0 opn ls n G0 w -∗ pkLo G0 n -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HP #Hpn HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  icases HF with ⟨H15, H14, H13, H12, H5, H3, Sw, Hl, Hra, K⟩
  generalize hG0 : f .GPR = Gr at *
  rw [ptsN_eq_bytes 8 (G0[4]! - 120) w]
  xstep Hc with Sw (v := w)
  all_goals try (exact canonical_at (user_canonical0 (by simp) huser) (by rw [h4] <;> bv_omega))
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload h4)
  have s1 := hgpr
  xstep Hc
  have a4 : (f .GPR)[4]! = G0[4]! - 120 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s1]; exact h4
  have a5 : (f .GPR)[5]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s1]; exact h5
  have a6 : (f .GPR)[6]! = w := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s1]
  have a7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s1]
    exact h5
  clear s1 hgpr
  try rw [← bytesOf_qword w]
  ihave Sw := ptsN_of_bytes $$ Sw
  ihave HF : pkFL E Φ ra dq' pm' fa src bs s e0 opn ls n G0 w $$ [H15 H14 H13 H12 H5 H3 Sw Hl Hra K]
  · unfold pkFL; iframe
  ihave HF := pkk_fl $$ HF
  iapply (pk_llv hal hn hsl (a := 0x403172#64) (by decide) hcfg hrip a4 a7
    (by rw [a6]; exact hw.1) (by rw [a6]; exact hw.2) hok hlv) $$ Hc HC HΦ Hpn Lo HW HV HPs
  iintro %f1 %⟨⟨hcfg1, hrip1, h41, hk1⟩, ok1⟩ Lo HW HV HPs
  have b5 : (f1 .GPR)[5]! = G0[7]! := by rw [hk1 5 (by decide)]; exact a5
  simp only [BitVec.reduceAdd] at hrip1
  iapply (pk_back ok1 (a := _) (by simp [pkBack]) hcfg1 hrip1 b5 h41)
    $$ HP HF Lo HW HGl HV HPs HN

end

end SafeJIT.X86.Sep
