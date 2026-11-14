import SafeJIT.Holds
import SafeJIT.Jit.Final
import SafeJIT.Jit.Intf.Emit
import SafeJIT.Sep.Intf.Malloc

/-! The interface of `SafeJIT.Jit.Prologue`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-!
# The prologue, deopt exit and epilogue

The words `genPrologue` emits, where they end up in the final code, and the specifications of
the deopt exit and the epilogue.
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- `addi rd, a, imm`. -/
abbrev wADDI (rd a : Nat) (imm : Int) : W := (Instr.addi (rg rd) (rg a) (BitVec.ofInt 12 imm)).encode
/-- `sw rs, off(base)`. -/
abbrev wSW (rs base : Nat) (off : Int) : W :=
  (Instr.sw (rg base) (rg rs) ((BitVec.ofInt 12 off).extractLsb' 5 7)
    ((BitVec.ofInt 12 off).extractLsb' 0 5)).encode
/-- `jalr rd, imm(a)`. -/
abbrev wJALR (rd a : Nat) (imm : Int) : W := (Instr.jalr (rg rd) (rg a) (BitVec.ofInt 12 imm)).encode
def saveCode : Nat → List Nat → List W
  | _, [] => []
  | k, r :: rs => wSD r SP (k * 8) :: saveCode (k + 1) rs
def restoreCode : Nat → List Nat → List W
  | _, [] => []
  | k, r :: rs => wLD r SP (k * 8) :: restoreCode (k + 1) rs
theorem exec_saveRegs (k : Nat) (rs : List Nat) (h : ∀ r ∈ rs, r < 32) (i : JIn) (s : JS) :
    exec (saveRegs k rs) i s = ((), { s with buf := s.buf ++ saveCode k rs }) := by
  induction rs generalizing k s with
  | nil => simp [saveRegs, saveCode, exec_pure]
  | cons r rs ih =>
    simp only [saveRegs, saveCode, exec_bind, SD_eq _ (h r List.mem_cons_self) (show SP < 32 by decide),
      exec_put, ih (k + 1) (fun r hr => h r (List.mem_cons_of_mem _ hr)), List.append_assoc,
      List.cons_append, List.nil_append]
theorem exec_restoreRegs (k : Nat) (rs : List Nat) (h : ∀ r ∈ rs, r < 32) (i : JIn) (s : JS) :
    exec (restoreRegs k rs) i s = ((), { s with buf := s.buf ++ restoreCode k rs }) := by
  induction rs generalizing k s with
  | nil => simp [restoreRegs, restoreCode, exec_pure]
  | cons r rs ih =>
    simp only [restoreRegs, restoreCode, exec_bind, LD_eq _ (h r List.mem_cons_self) (show SP < 32 by decide),
      exec_put, ih (k + 1) (fun r hr => h r (List.mem_cons_of_mem _ hr)), List.append_assoc,
      List.cons_append, List.nil_append]
/-- The code before the deopt exit: save registers, set up the pinned registers, and jump to
the entry point in `a1`. -/
def proCode (i : JIn) : List W :=
  [wADDI SP SP (-64)] ++ saveCode 0 savedRegs ++ [wADDI S5 A0 0, wLD S1 A0 F_SLOTS] ++
    liCode S2 INT_BOX.toInt ++ liCode S3 V_FALSE.toInt ++ liCode S4 TAG_INT ++
    liCode S6 i.helpers.toInt ++ liCode S7 i.globals.toInt ++ [wJALR ZERO A1 0]
/-- The deopt exit: `f->pc = t0; f->sp = t1; a0 = 1`, falling into the epilogue. -/
def deoptCode : List W := [wSW T0 S5 F_PC, wSW T1 S5 F_SP, wADDI A0 ZERO 1]
/-- The epilogue: restore registers and return. -/
def epiCode : List W := restoreCode 0 savedRegs ++ [wADDI SP SP 64, wJALR ZERO RA 0]
theorem toInt_range (v : BitVec 64) : -2 ^ 63 ≤ v.toInt ∧ v.toInt < 2 ^ 63 :=
  ⟨by have := v.le_toInt; simpa using this, by have := v.toInt_lt; simpa using this⟩
theorem startState_eq (i : JIn) :
    startState i = { faState i (initState i) with
      buf := proCode i ++ deoptCode ++ epiCode
      deoptExit := (proCode i).length
      epilogue := (proCode i).length + 3 } := by
  have hs : ∀ r ∈ savedRegs, r < 32 := by decide
  have r1 := toInt_range INT_BOX; have r2 := toInt_range V_FALSE
  have r3 := toInt_range i.helpers; have r4 := toInt_range i.globals
  simp only [startState, genPrologue, exec_bind, exec_read, exec_len, exec_modify,
    ADDI_eq _ (show SP < 32 by decide) (show SP < 32 by decide),
    ADDI_eq _ (show S5 < 32 by decide) (show A0 < 32 by decide),
    ADDI_eq _ (show A0 < 32 by decide) (show ZERO < 32 by decide),
    ADDI_eq _ (show SP < 32 by decide) (show SP < 32 by decide),
    LD_eq _ (show S1 < 32 by decide) (show A0 < 32 by decide),
    SW_eq _ (show T0 < 32 by decide) (show S5 < 32 by decide),
    SW_eq _ (show T1 < 32 by decide) (show S5 < 32 by decide),
    JALR_eq _ (show ZERO < 32 by decide) (show A1 < 32 by decide),
    JALR_eq _ (show ZERO < 32 by decide) (show RA < 32 by decide),
    exec_put, exec_saveRegs _ _ hs, exec_restoreRegs _ _ hs,
    exec_LI (show S2 < 32 by decide) _ r1.1 r1.2, exec_LI (show S3 < 32 by decide) _ r2.1 r2.2,
    exec_LI (show S4 < 32 by decide) TAG_INT (by decide) (by decide),
    exec_LI (show S6 < 32 by decide) _ r3.1 r3.2, exec_LI (show S7 < 32 by decide) _ r4.1 r4.2]
  simp [proCode, deoptCode, epiCode, faState, initState]
  exact ⟨by decide, by omega⟩
theorem compile_len (i : JIn) (n : Nat) : (traj i n).2.buf.length ≤ (compile i).buf.length := by
  obtain ⟨-, hb, -⟩ := loopEnd_fixC i n
  obtain ⟨-, h2, -⟩ := genFixups_exec (loopEnd i).fix i (loopEnd i) (loopEnd_nodup i)
  rw [compile_eq, h2]; exact hb.length_le
/-- Code emitted without fixups appears unchanged in the final code. -/
theorem seg_traj {i : JIn} {n p : Nat} {ws : List W} (hok : (compile i).failed = false)
    (h : Seg (traj i n).2.buf p ws)
    (hp : p + ws.length ≤ (traj i n).2.buf.length)
    (hf : ∀ k t, (k, t) ∈ (traj i n).2.fix → k < p ∨ p + ws.length ≤ k) :
    Seg (compile i).buf p ws := by
  intro k hk
  have hl := compile_len i n
  have e := (final_code i hok n (p + k) (by omega)).2 (fun t ht => by have := hf _ t ht; omega)
  rw [← h k hk, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show p + k < (compile i).buf.length by omega),
    List.getElem?_eq_getElem (show p + k < (traj i n).2.buf.length by omega), Option.getD_some] at e
  rw [e]
/-! ## Saving and restoring registers -/

section
variable [G : EngineGS]

/-- Owned 8-byte words `vs` from `a` up. -/
def wds : Addr → List (BitVec 64) → IP
  | _, [] => emp
  | a, v :: vs => iprop(ptsN a (.own 1) rwPerm 8 v ∗ wds (a + 8) vs)
theorem wds_slots : ∀ (a : Addr) (vs : List (BitVec 64)), wds a vs ⊢ slots a vs.length
  | _, [] => .rfl
  | a, v :: vs => by
    simp only [wds, slots, List.length_cons]
    iintro ⟨Hp, Hw⟩
    isplitl [Hp]
    · iexists v; iexact Hp
    · iapply wds_slots $$ Hw
/-- The epilogue restores the callee-saved registers and returns to `x0 ra`. -/
spec_theorem wp_epi {E : CoPset} {B : Addr} {i : JIn} (hok : (compile i).failed = false)
    {x x0 f : Nat → BitVec 64} {Φ : Byte → IP} (hsp : x SP + 64 = x0 SP) (hal : (x SP).toNat % 8 = 0)
    (hx : ∀ j, j ∉ callerSaved → j ∉ savedRegs → j ≠ SP → x j = x0 j) :
    ⊢ codeAt B (compile i).buf -∗ wds (x SP) (savedRegs.map x0) -∗
      (∀ x', ⌜Clobbers x0 x' callerSaved ∧ x' A0 = x A0⌝ -∗ wds (x SP) (savedRegs.map x0) -∗
        WP (AExpr.run ⟨x0 RA &&& ~~~1#64, x', f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B ((proCode i).length + 3), x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}

/-- The deopt exit stores `t0`/`t1` into `f->pc`/`f->sp` and returns 1 through the epilogue. -/
spec_theorem wp_deopt {E : CoPset} {B : Addr} {i : JIn} (hok : (compile i).failed = false)
    {x f : Nat → BitVec 64} {w1 w2 : BitVec 32} {Φ : Byte → IP} (hx0 : x 0 = 0)
    (hal : (x S5).toNat % 8 = 0) :
    ⊢ codeAt B (compile i).buf -∗ ptsN (x S5 + 16) (.own 1) rwPerm 4 w1 -∗
      ptsN (x S5 + 20) (.own 1) rwPerm 4 w2 -∗
      ▷ (ptsN (x S5 + 16) (.own 1) rwPerm 4 ((x T0).extractLsb' 0 32) -∗
        ptsN (x S5 + 20) (.own 1) rwPerm 4 ((x T1).extractLsb' 0 32) -∗
        WP (AExpr.run ⟨ipc B ((proCode i).length + 3), updX x A0 1, f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B (proCode i).length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}

/-- The registers after the prologue. -/
def proX (i : JIn) (x : Nat → BitVec 64) (sl : BitVec 64) : Nat → BitVec 64 :=
  updX (updX (updX (updX (updX (updX (updX (updX x SP (x SP - 64)) S5 (x A0)) S1 sl) S2 INT_BOX)
    S3 V_FALSE) S4 (BitVec.ofInt 64 TAG_INT)) S6 i.helpers) S7 i.globals
/-- The prologue saves the callee-saved registers below `sp`, loads the pinned registers and
jumps to the entry point `a1`. -/
spec_theorem wp_pro {E : CoPset} {B : Addr} {i : JIn} (hok : (compile i).failed = false)
    {x f : Nat → BitVec 64} {dq : DFrac} {pm : Perm} {sl : BitVec 64} {Φ : Byte → IP} (hx0 : x 0 = 0)
    (hal : (x SP).toNat % 8 = 0) (hA0 : (x A0).toNat % 8 = 0) (hpr : pm.r = true) :
    ⊢ codeAt B (compile i).buf -∗ slots (x SP - 64) 8 -∗ ptsN (x A0 + 8) dq pm 8 sl -∗
      ▷ (wds (x SP - 64) (savedRegs.map x) -∗ ptsN (x A0 + 8) dq pm 8 sl -∗
        WP (AExpr.run ⟨x A1 &&& ~~~1#64, proX i x sl, f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B 0, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}

end

end SafeJIT.Jit
