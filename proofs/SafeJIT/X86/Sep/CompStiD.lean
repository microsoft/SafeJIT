/-
`statement_inner` (`0x404080`): the nesting counter (`++c->nest > 1000`, `c->nest--`) and pure
lemmas about statements.
-/
import SafeJIT.X86.Sep.CompStiC
import SafeJIT.Sep.Model.CompStmtB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

theorem xst_StE_of_expr {e e' : Em} {B : List (Nat × Nat)} {L : List Lp}
    (h : ExprOk e e' (B ++ chOpn L e.sp) 0) : StE e e' B L L :=
  ⟨h.1, h.2.2.1, h.2.1, rfl⟩

theorem xst_StE_pop {e e1 : Em} {B : List (Nat × Nat)} {L : List Lp}
    (h : ExprOk e e1 (B ++ chOpn L e.sp) 1) (hL : e1.emitPop.len ≤ 65535) :
    StE e e1.emitPop B L L := by
  obtain ⟨X, I, hs, -, P⟩ := h
  have hps := P.of_sp (by omega)
  obtain ⟨I', X', hs'⟩ := Em.emitPop_inv' I hps (by omega) hL
  exact ⟨X.trans X', by omega, I', rfl⟩

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {e : Em} {B : List (Nat × Nat)} {L : List Lp} {ls : List Loc} {n : Nat} {tb : BitVec 8}
  {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `++c->nest > 1000` (a syntax error) at `0x4040c4`, `0x40424d`, `0x4042b9`, `0x404390`. -/
theorem xst_ninc (hx : XsE pm' G0 src bs n tb) {f : Regs} (hcfg : Cfg f) {pc' : Addr}
    (hrip : f .RIP = 0x4040c4#64 ∧ pc' = 0x4040e0#64 ∨ f .RIP = 0x40424d#64 ∧ pc' = 0x404269#64 ∨
      f .RIP = 0x4042b9#64 ∧ pc' = 0x4042d5#64 ∨ f .RIP = 0x404390#64 ∧ pc' = 0x4043a8#64)
    (hG : XsG G0 (f .GPR)) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ xstLo G0 n tb -∗ slots (G0[4]! - 368) 1 -∗
      rtWorld -∗ nestAt G0[7]! n -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = pc' ∧ n + 1 ≤ 1000 ∧
          ∀ i, i ≠ 0 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        cpVarsF fa -∗ xstLo G0 n tb -∗ slots (G0[4]! - 368) 1 -∗ rtWorld -∗
        nestAt G0[7]! (n + 1) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ HV Lo H1 HW HN K
  have hx' := hx
  obtain ⟨hpr', hal, hsl, hn, hbs, hsrc⟩ := hx'
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  have h1 : BitVec.ofNat 32 (n + 1) ≤ 1001#32 := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; show n + 1 ≤ 1001; omega
  unfold nestAt
  rw [ptsN_eq_bytes 4 (G0[7]! + 136#64)]
  rcases hrip with ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩
  · ihave #Hc := xst_c1 $$ HC
    xstep Hc with HN (v := BitVec.ofNat 32 n)
    all_goals try (rw [h13])
    all_goals try pside4
    have s2 := hgpr
    xstep Hc
    have s3 := hgpr
    xstep Hc with HN writes (bytesOf 4 (BitVec.ofNat 32 (n + 1)))
    all_goals try (rw [h13])
    all_goals try pside4
    · simp (disch := decide) only [gpr32, s3, s2, vector_set!_getElem!_self]
      rw [ppr_inc]
      pside4
    have s4 := hgpr
    xstep Hc
    have s5 := hgpr
    xstep Hc
    have kk : ∀ i, i ≠ 0 → (f .GPR)[i]! = Gr[i]! := by
      intro i hi; simp (disch := omega) only [hgpr, s5, s4, s3, s2, vector_set!_getElem!_ne]
    split at hrip <;> rename_i hz <;>
      simp (disch := decide) only [gpr32, s4, s3, s2, vector_set!_getElem!_self, Functions.RAX,
        ppr_inc] at hz
    · have hG2 : XsG G0 (f .GPR) := ⟨(kk 4 (by decide)).trans hG.1, (kk 13 (by decide)).trans h13⟩
      iapply xst_err hx hcfg (Or.inl hrip) hG2 $$ HC HΦ HV Lo H1 HW
    · have hn1 : n + 1 ≤ 1000 := by
        have := ppr_le h1 hz; rw [BitVec.le_def] at this; simp at this; omega
      ihave HN := ptsN_of_bytes $$ HN
      iapply K $$ %f %⟨hcfg, hrip, hn1, kk⟩ HV Lo H1 HW HN
  all_goals
    ihave #Hc := xst_c2 $$ HC
    xstep Hc with HN (v := BitVec.ofNat 32 n)
    all_goals try (rw [h13])
    all_goals try pside4
    have s2 := hgpr
    xstep Hc
    have s3 := hgpr
    xstep Hc with HN writes (bytesOf 4 (BitVec.ofNat 32 (n + 1)))
    all_goals try (rw [h13])
    all_goals try pside4
    · simp (disch := decide) only [gpr32, s3, s2, vector_set!_getElem!_self]
      rw [ppr_inc]
      pside4
    have s4 := hgpr
    xstep Hc
    have s5 := hgpr
    xstep Hc
    have kk : ∀ i, i ≠ 0 → (f .GPR)[i]! = Gr[i]! := by
      intro i hi; simp (disch := omega) only [hgpr, s5, s4, s3, s2, vector_set!_getElem!_ne]
    split at hrip <;> rename_i hz <;>
      simp (disch := decide) only [gpr32, s4, s3, s2, vector_set!_getElem!_self, Functions.RAX,
        ppr_inc] at hz
    · have hG2 : XsG G0 (f .GPR) := ⟨(kk 4 (by decide)).trans hG.1, (kk 13 (by decide)).trans h13⟩
      iapply xst_err hx hcfg (Or.inl hrip) hG2 $$ HC HΦ HV Lo H1 HW
    · have hn1 : n + 1 ≤ 1000 := by
        have := ppr_le h1 hz; rw [BitVec.le_def] at this; simp at this; omega
      ihave HN := ptsN_of_bytes $$ HN
      iapply K $$ %f %⟨hcfg, hrip, hn1, kk⟩ HV Lo H1 HW HN

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `c->nest--` at `0x4040ec`, `0x404276`, `0x4042e2`, `0x40435a`, `0x4043ad`. -/
theorem xst_ndec {f : Regs} (hcfg : Cfg f) {pc' : Addr} {c : Addr} (hn : n + 1 < 2 ^ 32)
    (hrip : f .RIP = 0x4040ec#64 ∧ pc' = 0x4040f4#64 ∨ f .RIP = 0x404276#64 ∧ pc' = 0x40427e#64 ∨
      f .RIP = 0x4042e2#64 ∧ pc' = 0x4042ea#64 ∨ f .RIP = 0x40435a#64 ∧ pc' = 0x404362#64 ∨
      f .RIP = 0x4043ad#64 ∧ pc' = 0x4043b5#64)
    (h13 : (f .GPR)[13]! = c) :
    ⊢ □ cCtx pm fa fn -∗ nestAt c (n + 1) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = pc' ∧ f' .GPR = f .GPR⌝ -∗ nestAt c n -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC HN K
  generalize hG' : f .GPR = Gr at *
  ihave HN := ppr_bytes $$ HN
  have hsub : BitVec.ofNat 32 (n + 1) - 1#32 = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rcases hrip with ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩
  · ihave #Hc := xst_c1 $$ HC
    xstep Hc with HN writes (bytesOf 4 (BitVec.ofNat 32 n)) (v := BitVec.ofNat 32 (n + 1))
    all_goals try (rw [h13])
    all_goals try pside4
    · rw [hsub]; pside4
    ihave HN := ptsN_of_bytes $$ HN
    iapply K $$ %f %⟨hcfg, hrip, hgpr⟩ HN
  all_goals
    ihave #Hc := xst_c2 $$ HC
    xstep Hc with HN writes (bytesOf 4 (BitVec.ofNat 32 n)) (v := BitVec.ofNat 32 (n + 1))
    all_goals try (rw [h13])
    all_goals try pside4
    · rw [hsub]; pside4
    ihave HN := ptsN_of_bytes $$ HN
    iapply K $$ %f %⟨hcfg, hrip, hgpr⟩ HN

end

end SafeJIT.X86.Sep
