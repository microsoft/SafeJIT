/-
`parse_prec_inner` (`0x402e50`): the operator loop's invariant `pkH` (at `0x403088`), the
jumps back to it, and a binary operator with an opcode (`0x40325c`).
-/
import SafeJIT.X86.Sep.CompPKB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

/-- The opcodes of the binary operators with one (indices `3`-`21`). -/
theorem pk_bop : ∀ j < 22, 3 ≤ j → pkBO j = BitVec.ofNat 32 (pkBOL.getD j 0) ∧
    8 ≤ pkBOL.getD j 0 ∧ pkBOL.getD j 0 ≤ 26 ∧ pkBP j ≤ 12 := by
  decide +kernel

theorem pk_sw3264 (v : BitVec 32) : (v.setWidth 64).setWidth 32 = v := by bv_decide

/-- The sites that reload the token kind and jump back to the loop head `0x403088`. -/
def pkBack : List Addr :=
  [0x403081#64, 0x40310c#64, 0x403163#64, 0x403177#64, 0x403295#64, 0x4034f4#64, 0x4035c1#64,
   0x403677#64, 0x403709#64]

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The operator loop's invariant at `0x403088`: one more value (the left operand) on the stack. -/
abbrev pkH (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (fa src : Addr)
    (bs : List Byte) (s : Addr) (e0 : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat)
    (G0 : Vector (BitVec 64) 16) : IP :=
  iprop(∀ (f : Regs) (e : Em), ⌜Cfg f ∧ f .RIP = 0x403088#64 ∧ (f .GPR)[5]! = G0[7]! ∧
      (f .GPR)[4]! = G0[4]! - 120 ∧ ExprOk e0 e opn 1⌝ -∗
    pkFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ pkLo G0 n -∗ rtWorld -∗ globalsInv -∗
    cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
    WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

/-- The body's persistent context. -/
abbrev pkP (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (pm : Perm)
    (fa : Addr) (fn : List Byte) (src : Addr) (bs : List Byte) (s : Addr) (e0 : Em)
    (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) (G0 : Vector (BitVec 64) 16) : IP :=
  iprop(codeAt 0x402e50#64 pkCode ∗ PPIX ∗ cCtx pm fa fn ∗ Φ 1 ∗ cstrQ src .discard rwPerm bs ∗
    pkH E Φ ra dq' pm' fa src bs s e0 opn ls n G0)

theorem pkP_mk : ⊢ codeAt 0x402e50#64 pkCode -∗ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
    □ cstrQ src .discard rwPerm bs -∗ □ pkH E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗
    □ pkP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 := by
  iintro #Hc #HPI #HC #HΦ #Hsrc #IH
  imodintro
  isplitr; · iexact Hc
  isplitr; · iexact HPI
  isplitr; · iexact HC
  isplitr; · iexact HΦ
  isplitr; · iexact Hsrc
  iexact IH

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `edx = c->cur.kind`, then back to the loop head. -/
theorem pk_back {e : Em} (hok : ExprOk e0 e opn 1) {a : Addr} (ha : a ∈ pkBack) {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = a) (h5 : (f .GPR)[5]! = G0[7]!)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) :
    ⊢ □ pkP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗
      pkFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ pkLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HP HF Lo HW HGl HV HPs HN
  icases HP with ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩
  generalize hG : f .GPR = Gr at *
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩ := cTkX_eq.1 $$ HT
  ihave ⟨%hb1, K1, P1, X1, N1, L1, M1, St1, Q1, P12, #D1⟩ := tokAtX_eq.1 $$ T1
  rw [ptsN_eq_bytes 4 (G0[7]! + 32#64)]
  simp only [pkBack, List.mem_cons, List.mem_nil_iff, _root_.or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    xstep Hc with K1 (v := t1.kind)
    all_goals try rw [h5]
    all_goals try (exact (user_canonical0 (by simp) huser))
    all_goals try (exact hdat.load4 hfit)
    all_goals try (exact hdat.readable4 hfit rfl)
    ihave K1 := ptsN_of_bytes $$ K1
    ihave T1 := tkX_close hb1 $$ K1 P1 X1 N1 L1 M1 St1 Q1 P12 D1
    ihave HT := cTkX_intro $$ HL T1 T2
    have c5 : (f .GPR)[5]! = G0[7]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5
    have c4 : (f .GPR)[4]! = G0[4]! - 120 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
    clear hgpr
    generalize hG1 : f .GPR = G1 at *
    xstep Hc
    iapply IH $$ %f %e %⟨hcfg, hrip, by ppk c5, by ppk c4, hok⟩ HF Lo HW HGl HV [HT Hfs HE Hcs Hlc] HN
    unfold pStX; iframe

variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `0x40325c`: a binary operator `j` with an opcode: the right operand at precedence
`prec_j + 1` (nested), then `emit_op(c, op_j)`. -/
theorem pk_binop (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {j : Nat} (hj3 : 3 ≤ j) (hj : j < 22)
    {e : Em} (hok : ExprOk e0 e opn 1) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40325c#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!)
    (h12 : (f .GPR)[12]! = 0x418d00#64 + BitVec.ofNat 64 (16 * j))
    (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (pkBP j + 1)) :
    ⊢ □ pkP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗
      pkFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ pkLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  obtain ⟨bo1, bo2, bo3, bo4⟩ := pk_bop j hj hj3
  iapply (pk_nest_inc hal hn hsl (a := 0x40325c#64) (b := 0x403276#64) (by simp) hcfg hrip h5 h4)
    $$ Hc HC HΦ Lo HV HW HN
  iintro %f1 %⟨hcfg1, hrip1, hn1, hk1⟩ Lo HV HW HN
  have g4 : (f1 .GPR)[4]! = G0[4]! - 120 := by rw [hk1 4 (by decide), h4]
  have g5 : (f1 .GPR)[5]! = G0[7]! := by rw [hk1 5 (by decide), h5]
  have g12 : (f1 .GPR)[12]! = 0x418d00#64 + BitVec.ofNat 64 (16 * j) := by rw [hk1 12 (by decide), h12]
  have g13 : (f1 .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (pkBP j + 1) := by
    rw [hk1 13 (by decide), h13]
  clear hk1 hrip hcfg h4 h5 h12 h13
  have hcfg := hcfg1
  have hrip := hrip1
  clear hrip1 hcfg1
  generalize hG1 : f1 .GPR = G1 at *
  xstep Hc
  have s1 := hgpr
  xstep Hc
  iapply (pk_ppi (prec := pkBP j + 1) (by omega) hn1 hal hsl hbs hsrc (a := 0x40327c#64) (by decide)
    hcfg hrip (by ppk g4) (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact g5)
    (by
      rw [hgpr]; simp (disch := decide) only [s1, gpr32, vector_set!_getElem!_ne,
        vector_set!_getElem!_self, hG1]
      rw [ppf_sw32]; exact g13) hok.2.1)
    $$ Hc HPI HC HΦ Hsrc Lo HW HGl HV HPs HN
  iintro %f2 %e' %⟨⟨hcfg2, hrip2, h42, hk2⟩, hok2⟩ Lo HW HGl HV HPs HN
  have k5 : (f2 .GPR)[5]! = G0[7]! := by
    rw [hk2 5 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]; exact g5
  have k12 : (f2 .GPR)[12]! = 0x418d00#64 + BitVec.ofNat 64 (16 * j) := by
    rw [hk2 12 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]; exact g12
  clear hk2 s1 hrip hcfg
  have hcfg := hcfg2
  have hrip := hrip2
  simp only [BitVec.reduceAdd] at hrip
  clear hrip2 hcfg2
  iapply (pk_nest_dec (a := 0x403281#64) (by simp) hcfg hrip k5 hn1) $$ Hc HN
  iintro %f3 %⟨hcfg3, hrip3, hg3⟩ HN
  clear hrip hcfg
  have hcfg := hcfg3
  have hrip := hrip3
  simp only [BitVec.reduceAdd] at hrip
  clear hrip3 hcfg3
  rw [← hg3] at k5 k12 h42
  clear hg3
  generalize hG3 : f3 .GPR = G3 at *
  ihave %hpm := lx_pm' $$ HC
  ihave #Hw := lx_ro (pm := pm) (fa := fa) (fn := fn) (pk_bo j hj) $$ HC
  have q12 : G3[12]! + 12#64 = 0x418d00#64 + BitVec.ofNat 64 (16 * j) + 12#64 := by rw [k12]
  xstep Hc with Hw (v := pkBO j)
  all_goals try exact canonical_at (user_canonical0 (by simp) huser) q12
  all_goals try exact load_at q12 (hdat.load4 hfit)
  all_goals try exact readable_at (hdat.readable4 hfit hpm) q12
  have s1 := hgpr
  xstep Hc
  have hsp : 2 ≤ e'.sp := by have := hok.2.2.1; have := hok2.2.2.1; omega
  have M := pk_eop (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) (s := s) (e := e')
    (op := pkBOL.getD j 0) hal hn hsl (a := 0x403290#64) (by decide) hcfg hrip
    (by ppk h42) (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, s1,
      vector_set!_getElem!_ne]; exact k5)
    (by
      rw [hgpr]; simp (disch := decide) only [s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rw [pk_sw3264, bo1])
    (by omega)
    (by rw [(pk_bin_pp ⟨pkBOL.getD j 0, by omega⟩ bo2).1]; exact hsp)
  obtain ⟨pp1, pp2⟩ := pk_bin_pp ⟨pkBOL.getD j 0, by omega⟩ bo2
  simp only at pp1 pp2
  rw [pp1, pp2] at M
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  iapply M $$ Hc HC HΦ Lo HV HW Hfs HE
  iintro %f4 %⟨⟨hcfg4, hrip4, h44, hk4⟩, -⟩ Lo HV HW Hfs HE
  have k45 : (f4 .GPR)[5]! = G0[7]! := by
    rw [hk4 5 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]; exact k5
  ihave ⟨%hb2, HE⟩ := emAt_ok $$ HE
  have ok3 := pk_bin_ok hok hok2 bo2 bo3 hb2.2 hb2.1
  simp only [BitVec.reduceAdd] at hrip4
  iapply (pk_back ok3 (a := 0x403295#64) (by simp [pkBack]) hcfg4 hrip4 k45 h44)
    $$ HP HF Lo HW HGl HV [HT Hfs HE Hcs Hlc] HN
  unfold pStX lvCs
  rw [eoe_nc, eoe_ni, eoe_nl]
  iframe

end

end SafeJIT.X86.Sep
