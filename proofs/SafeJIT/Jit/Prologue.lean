import SafeJIT.Jit.Final
import SafeJIT.Jit.Emit
import SafeJIT.Sep.Malloc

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

/-- The number of locals kept in registers. -/
def nlr (i : JIn) : Nat := min i.fc.nlocals NLREG

theorem nlr_le (i : JIn) : nlr i ≤ NLREG := Nat.min_le_right _ _

theorem locReg_lt (l : Nat) : locReg l < 32 := by
  match l with
  | 0 | 1 | 2 | 3 | 4 => decide
  | _ + 5 => simp [locReg, locRegs]

/-- `sd R(l), 8l(s1)` for `n` register locals from `l` on. -/
def spillCode : Nat → Nat → List W
  | _, 0 => []
  | l, n + 1 => wSD (locReg l) S1 (l * 8) :: spillCode (l + 1) n

/-- `ld R(l), 8l(s1)` for `n` register locals from `l` on. -/
def fillCode : Nat → Nat → List W
  | _, 0 => []
  | l, n + 1 => wLD (locReg l) S1 (l * 8) :: fillCode (l + 1) n

@[simp] theorem spillCode_length : ∀ l n, (spillCode l n).length = n
  | _, 0 => rfl
  | l, n + 1 => by simp [spillCode, spillCode_length (l + 1) n]

@[simp] theorem fillCode_length : ∀ l n, (fillCode l n).length = n
  | _, 0 => rfl
  | l, n + 1 => by simp [fillCode, fillCode_length (l + 1) n]

theorem exec_spillN (i : JIn) : ∀ (l n : Nat) (s : JS),
    exec (spillN l n) i s = ((), { s with buf := s.buf ++ spillCode l n })
  | _, 0, s => by simp [spillN, spillCode, exec_pure]
  | l, n + 1, s => by
    simp only [spillN, spillCode, exec_bind, SD_eq _ (locReg_lt l) (show S1 < 32 by decide),
      exec_put, exec_spillN i (l + 1) n, List.append_assoc, List.cons_append, List.nil_append]

theorem exec_fillN (i : JIn) : ∀ (l n : Nat) (s : JS),
    exec (fillN l n) i s = ((), { s with buf := s.buf ++ fillCode l n })
  | _, 0, s => by simp [fillN, fillCode, exec_pure]
  | l, n + 1, s => by
    simp only [fillN, fillCode, exec_bind, LD_eq _ (locReg_lt l) (show S1 < 32 by decide),
      exec_put, exec_fillN i (l + 1) n, List.append_assoc, List.cons_append, List.nil_append]

theorem exec_spillLocals (i : JIn) (s : JS) :
    exec spillLocals i s = ((), { s with buf := s.buf ++ spillCode 0 (nlr i) }) := by
  simp only [spillLocals, nlreg, exec_bind, exec_read, exec_pure, exec_spillN, nlr]

theorem exec_fillLocals (i : JIn) (s : JS) :
    exec fillLocals i s = ((), { s with buf := s.buf ++ fillCode 0 (nlr i) }) := by
  simp only [fillLocals, nlreg, exec_bind, exec_read, exec_pure, exec_fillN, nlr]

/-- The code before loading the register locals: save registers and set up the pinned
registers. -/
def proCode0 (i : JIn) : List W :=
  [wADDI SP SP (-112)] ++ saveCode 0 savedRegs ++ [wADDI S5 A0 0, wLD S1 A0 F_SLOTS] ++
    liCode S2 INT_BOX.toInt ++ liCode S3 V_FALSE.toInt ++ liCode S4 TAG_INT ++
    liCode S6 i.helpers.toInt ++ liCode S7 i.globals.toInt

/-- The code before the deopt exit: the prologue proper, loading the register locals and
jumping to the entry point in `a1`. -/
def proCode (i : JIn) : List W := proCode0 i ++ fillCode 0 (nlr i) ++ [wJALR ZERO A1 0]

/-- The deopt exit: spill the register locals, `f->pc = t0; f->sp = t1; a0 = 1`, falling into
the epilogue. -/
def deoptCode (i : JIn) : List W :=
  spillCode 0 (nlr i) ++ [wSW T0 S5 F_PC, wSW T1 S5 F_SP, wADDI A0 ZERO 1]

/-- The epilogue: restore registers and return. -/
def epiCode : List W := restoreCode 0 savedRegs ++ [wADDI SP SP 112, wJALR ZERO RA 0]

/-- The position of the epilogue. -/
def epiOff (i : JIn) : Nat := (proCode i).length + nlr i + 3

theorem deoptCode_length (i : JIn) : (deoptCode i).length = nlr i + 3 := by simp [deoptCode]

theorem toInt_range (v : BitVec 64) : -2 ^ 63 ≤ v.toInt ∧ v.toInt < 2 ^ 63 :=
  ⟨by have := v.le_toInt; simpa using this, by have := v.toInt_lt; simpa using this⟩

theorem startState_eq (i : JIn) :
    startState i = { faState i (initState i) with
      buf := proCode i ++ deoptCode i ++ epiCode
      deoptExit := (proCode i).length
      epilogue := epiOff i } := by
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
    exec_LI (show S6 < 32 by decide) _ r3.1 r3.2, exec_LI (show S7 < 32 by decide) _ r4.1 r4.2,
    exec_spillLocals, exec_fillLocals]
  simp [proCode, proCode0, deoptCode, epiCode, epiOff, faState, initState]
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

omit G in
theorem slot_off (k : Nat) (hk : k < 256) (s : Addr) :
    s + (BitVec.ofInt 12 ((k : Int) * 8)).signExtend 64 = s + BitVec.ofNat 64 (8 * k) := by
  rw [sext_12_64 _ (by omega) (by omega), show (k : Int) * 8 = ((8 * k : Nat) : Int) by omega,
    BitVec.ofInt_natCast]

theorem wp_save {E : CoPset} {B : Addr} {C : List W} {f : Nat → BitVec 64} {Φ : Byte → IP} :
    ∀ (rs : List Nat) (k n : Nat) (x : Nat → BitVec 64) (a : Addr),
    (∀ r ∈ rs, r < 32) → k + rs.length ≤ 256 → (x SP).toNat % 8 = 0 →
    x SP + BitVec.ofNat 64 (8 * k) = a → Seg C n (saveCode k rs) →
    ⊢ codeAt B C -∗ slots a rs.length -∗
      (wds a (rs.map x) -∗ WP (AExpr.run ⟨ipc B (n + rs.length), x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B n, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}
  | [], k, n, x, a, _, _, _, _, _ => by
    iintro _ _ H; simp only [List.map_nil, wds, List.length_nil, Nat.add_zero]; iapply H; iempintro
  | r :: rs, k, n, x, a, hr, hk, hal, ha, hs => by
    simp only [saveCode, Seg.cons] at hs
    simp only [List.length_cons, slots]
    iintro #Hc ⟨⟨%w, Hp⟩, Hs⟩ H
    iapply (wp_jit_sd (w := w) hs.1 (hr r List.mem_cons_self) (by decide)
      (by rw [slot_off k (by simp at hk; omega)]; exact ha) (by subst ha; simp at hk; bv_omega)
      rfl rfl) $$ Hc Hp
    iintro !> Hp
    iapply (wp_save rs (k + 1) (n + 1) x (a + 8) (fun r h => hr r (List.mem_cons_of_mem _ h))
      (by simp at hk; omega) hal (by subst ha; bv_omega) hs.2) $$ Hc Hs
    iintro Hw
    simp only [List.map_cons, wds, List.length_cons, show n + 1 + rs.length = n + (rs.length + 1) by omega]
    iapply H; isplitl [Hp]; iexact Hp; iexact Hw

theorem wp_save' {E : CoPset} {B : Addr} {C : List W} {f : Nat → BitVec 64} {Φ : Byte → IP}
    (rs : List Nat) (k n m : Nat) (x : Nat → BitVec 64) (a : Addr) (hm : rs.length = m)
    (h1 : ∀ r ∈ rs, r < 32) (h2 : k + rs.length ≤ 256) (h3 : (x SP).toNat % 8 = 0)
    (h4 : x SP + BitVec.ofNat 64 (8 * k) = a) (h5 : Seg C n (saveCode k rs)) :
    ⊢ codeAt B C -∗ slots a m -∗
      (wds a (rs.map x) -∗ WP (AExpr.run ⟨ipc B (n + m), x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B n, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst hm; exact wp_save rs k n x a h1 h2 h3 h4 h5

/-- Load `vs` into the registers `rs`. -/
def loadX (x : Nat → BitVec 64) : List Nat → List (BitVec 64) → Nat → BitVec 64
  | r :: rs, v :: vs => loadX (updX x r v) rs vs
  | _, _ => x

theorem wp_restore {E : CoPset} {B : Addr} {C : List W} {f : Nat → BitVec 64} {Φ : Byte → IP} :
    ∀ (rs : List Nat) (vs : List (BitVec 64)) (k n : Nat) (x : Nat → BitVec 64) (a : Addr),
    (∀ r ∈ rs, r < 32 ∧ r ≠ SP) → rs.length = vs.length → k + rs.length ≤ 256 →
    (x SP).toNat % 8 = 0 → x SP + BitVec.ofNat 64 (8 * k) = a → Seg C n (restoreCode k rs) →
    ⊢ codeAt B C -∗ wds a vs -∗
      (wds a vs -∗ WP (AExpr.run ⟨ipc B (n + rs.length), loadX x rs vs, f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B n, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}
  | [], _, k, n, x, a, _, _, _, _, _, _ => by
    iintro _ Hw H; simp only [List.length_nil, Nat.add_zero, loadX]; iapply H $$ Hw
  | _ :: _, [], _, _, _, _, _, hl, _, _, _, _ => by simp at hl
  | r :: rs, v :: vs, k, n, x, a, hr, hl, hk, hal, ha, hs => by
    simp only [restoreCode, Seg.cons] at hs
    have hr0 := hr r List.mem_cons_self
    simp only [wds]
    iintro #Hc ⟨Hp, Hw⟩ H
    iapply (wp_jit_ld hs.1 hr0.1 (by decide)
      (by rw [slot_off k (by simp at hk; omega)]; exact ha) (by subst ha; simp at hk; bv_omega) rfl) $$ Hc Hp
    iintro !> Hp
    have hsp : updX x r v SP = x SP := by simp [updX, Ne.symm hr0.2]
    iapply (wp_restore rs vs (k + 1) (n + 1) (updX x r v) (a + 8)
      (fun r h => hr r (List.mem_cons_of_mem _ h)) (by simpa using hl) (by simp at hk; omega)
      (by rw [hsp]; exact hal) (by rw [hsp]; subst ha; bv_omega) hs.2) $$ Hc Hw
    iintro Hw
    simp only [loadX, List.length_cons, show n + 1 + rs.length = n + (rs.length + 1) by omega]
    iapply H; isplitl [Hp]; iexact Hp; iexact Hw

theorem wds_slots : ∀ (a : Addr) (vs : List (BitVec 64)), wds a vs ⊢ slots a vs.length
  | _, [] => .rfl
  | a, v :: vs => by
    simp only [wds, slots, List.length_cons]
    iintro ⟨Hp, Hw⟩
    isplitl [Hp]
    · iexists v; iexact Hp
    · iapply wds_slots $$ Hw

omit G in
theorem loadX_map (y : Nat → BitVec 64) :
    ∀ (rs : List Nat) (x : Nat → BitVec 64), (∀ r ∈ rs, r ≠ 0) → ∀ j,
      loadX x rs (rs.map y) j = if j ∈ rs then y j else x j
  | [], _, _, _ => by simp [loadX]
  | r :: rs, x, h, j => by
    simp only [List.map_cons, loadX]
    rw [loadX_map y rs _ (fun r hr => h r (List.mem_cons_of_mem _ hr))]
    by_cases hj : j ∈ rs
    · simp [hj]
    · by_cases e : j = r
      · subst e; simp [updX, h j List.mem_cons_self]
      · simp [hj, e, updX]

omit G in
theorem seg_start {i : JIn} (hok : (compile i).failed = false) :
    Seg (compile i).buf 0 (proCode i ++ deoptCode i ++ epiCode) := by
  have h := seg_traj (i := i) (n := 0) (p := 0) (ws := proCode i ++ deoptCode i ++ epiCode) hok
  simp only [traj, startState_eq, Nat.zero_add] at h
  exact h (fun k hk => by simp) (Nat.le_refl _) (fun k t ht => by simp [faState, initState] at ht)

omit G in
theorem sext0 : (0#12).signExtend 64 = 0#64 := by decide

/-- The epilogue restores the callee-saved registers and returns to `x0 ra`. -/
theorem wp_epi {E : CoPset} {B : Addr} {i : JIn} (hok : (compile i).failed = false)
    {x x0 f : Nat → BitVec 64} {Φ : Byte → IP} (hsp : x SP + 112 = x0 SP) (hal : (x SP).toNat % 8 = 0)
    (hx : ∀ j, j ∉ callerSaved → j ∉ savedRegs → j ≠ SP → x j = x0 j) :
    ⊢ codeAt B (compile i).buf -∗ wds (x SP) (savedRegs.map x0) -∗
      (∀ x', ⌜Clobbers x0 x' callerSaved ∧ x' A0 = x A0⌝ -∗ wds (x SP) (savedRegs.map x0) -∗
        WP (AExpr.run ⟨x0 RA &&& ~~~1#64, x', f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B (epiOff i), x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨-, hs⟩ := Seg.append.1 (seg_start hok)
  obtain ⟨hr, hs⟩ := Seg.append.1 hs
  have hpe : (proCode i ++ deoptCode i).length = epiOff i := by
    simp only [List.length_append, deoptCode_length, epiOff]; omega
  rw [hpe] at hr hs
  have hrl : (restoreCode 0 savedRegs).length = 13 := by decide
  simp only [Seg.cons, hrl, Nat.zero_add] at hr hs
  iintro #Hc Hw H
  iapply (wp_restore savedRegs (savedRegs.map x0) 0 _ x (x SP) (by decide) (by simp) (by decide) hal
    (by simp) hr) $$ Hc Hw
  iintro Hw
  have hl : savedRegs.length = 13 := rfl
  rw [hl]
  iapply (wp_jit_addi hs.1 (by decide) (by decide)) $$ Hc
  inext
  iapply (wp_jit_jalr hs.2.1 (by decide) (by decide)) $$ Hc
  inext
  have hlx := loadX_map x0 savedRegs x (by decide)
  have e112 : BitVec.signExtend 64 (BitVec.ofInt 12 112) = 112#64 := by decide
  have e0 : BitVec.signExtend 64 (BitVec.ofInt 12 0) = 0#64 := by decide
  have hpc : ∀ v, updX (loadX x savedRegs (savedRegs.map x0)) SP v RA = x0 RA := by
    intro v; simp only [updX, hlx]; simp [savedRegs, RA, SP]
  rw [e0, BitVec.add_zero, hpc]
  iapply H
  · ipureintro
    refine ⟨fun j hj => ?_, ?_⟩
    rotate_left
    · simp only [updX, hlx]
      simp [savedRegs, A0, SP, ZERO, RA, S0, S1, S2, S3, S4, S5, S6, S7, S8, S9, S10, S11]
    simp only [updX, hlx, e112]
    simp only [show ZERO = 0 from rfl, ne_eq, not_true_eq_false, _root_.and_false, if_false]
    by_cases h0 : j = SP
    · subst h0; simp only [show SP ≠ 0 by decide, not_false_eq_true, _root_.and_self, if_true,
        show SP ∉ savedRegs by decide, if_false]; exact hsp
    · simp only [h0, _root_.false_and, if_false]
      split
      · rfl
      · exact (hx j hj ‹_› h0).symm ▸ rfl
  · iexact Hw

/-- The deopt exit, after spilling the register locals, stores `t0`/`t1` into `f->pc`/`f->sp`
and returns 1 through the epilogue. -/
theorem wp_deopt {E : CoPset} {B : Addr} {i : JIn} (hok : (compile i).failed = false)
    {x f : Nat → BitVec 64} {w1 w2 : BitVec 32} {Φ : Byte → IP} (hx0 : x 0 = 0)
    (hal : (x S5).toNat % 8 = 0) :
    ⊢ codeAt B (compile i).buf -∗ ptsN (x S5 + 16) (.own 1) rwPerm 4 w1 -∗
      ptsN (x S5 + 20) (.own 1) rwPerm 4 w2 -∗
      ▷ (ptsN (x S5 + 16) (.own 1) rwPerm 4 ((x T0).extractLsb' 0 32) -∗
        ptsN (x S5 + 20) (.own 1) rwPerm 4 ((x T1).extractLsb' 0 32) -∗
        WP (AExpr.run ⟨ipc B (epiOff i), updX x A0 1, f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B ((proCode i).length + nlr i), x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hs, -⟩ := Seg.append.1 (seg_start hok)
  obtain ⟨-, hs⟩ := Seg.append.1 hs
  simp only [deoptCode, Nat.zero_add] at hs
  obtain ⟨-, hs⟩ := Seg.append.1 hs
  simp only [spillCode_length, Seg.cons] at hs
  iintro #Hc H1 H2 H
  iapply (wp_jit_sw hs.1 (by decide) (by decide) (congrArg _ (by decide)) (by bv_omega) rfl rfl) $$ Hc H1
  iintro !> H1
  iapply (wp_jit_sw hs.2.1 (by decide) (by decide) (congrArg _ (by decide)) (by bv_omega) rfl rfl) $$ Hc H2
  iintro !> H2
  iapply (wp_jit_addi hs.2.2.1 (by decide) (by decide)) $$ Hc
  iintro !>
  have e1 : x ZERO + BitVec.signExtend 64 (BitVec.ofInt 12 1) = 1 := by
    rw [show ZERO = 0 from rfl, hx0]; decide
  rw [e1, show (proCode i).length + nlr i + 1 + 1 + 1 = epiOff i by unfold epiOff; omega]
  iapply H $$ H1 H2

/-- The registers after the prologue. -/
def proX (i : JIn) (x : Nat → BitVec 64) (sl : BitVec 64) : Nat → BitVec 64 :=
  updX (updX (updX (updX (updX (updX (updX (updX x SP (x SP - 112)) S5 (x A0)) S1 sl) S2 INT_BOX)
    S3 V_FALSE) S4 (BitVec.ofInt 64 TAG_INT)) S6 i.helpers) S7 i.globals

/-- The prologue saves the callee-saved registers below `sp` and loads the pinned registers,
reaching the code that loads the register locals. -/
theorem wp_pro {E : CoPset} {B : Addr} {i : JIn} (hok : (compile i).failed = false)
    {x f : Nat → BitVec 64} {dq : DFrac} {pm : Perm} {sl : BitVec 64} {Φ : Byte → IP} (hx0 : x 0 = 0)
    (hal : (x SP).toNat % 8 = 0) (hA0 : (x A0).toNat % 8 = 0) (hpr : pm.r = true) :
    ⊢ codeAt B (compile i).buf -∗ slots (x SP - 112) 13 -∗ ptsN (x A0 + 8) dq pm 8 sl -∗
      ▷ (wds (x SP - 112) (savedRegs.map x) -∗ ptsN (x A0 + 8) dq pm 8 sl -∗
        WP (AExpr.run ⟨ipc B (proCode0 i).length, proX i x sl, f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B 0, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hp, -⟩ := Seg.append.1 (seg_start hok)
  obtain ⟨hp, -⟩ := Seg.append.1 hp
  simp only [proCode] at hp
  obtain ⟨hp, -⟩ := Seg.append.1 hp
  obtain ⟨hp, -⟩ := Seg.append.1 hp
  simp only [proCode0] at hp
  obtain ⟨hp, h7⟩ := Seg.append.1 hp
  obtain ⟨hp, h6⟩ := Seg.append.1 hp
  obtain ⟨hp, h4⟩ := Seg.append.1 hp
  obtain ⟨hp, h3⟩ := Seg.append.1 hp
  obtain ⟨hp, h2⟩ := Seg.append.1 hp
  obtain ⟨hp, hal2⟩ := Seg.append.1 hp
  obtain ⟨ha, hsv⟩ := Seg.append.1 hp
  have hsl : (saveCode 0 savedRegs).length = 13 := by decide
  simp only [List.length_append, List.length_cons, List.length_nil, hsl, Nat.zero_add, Seg.cons]
    at ha hsv hal2 h2 h3 h4 h6 h7
  iintro #Hc Hs Hl H
  iapply (wp_jit_addi ha.1 (by decide) (by decide)) $$ Hc
  iintro !>
  have e1 : x SP + BitVec.signExtend 64 (BitVec.ofInt 12 (-112)) = x SP - 112 := by
    have : BitVec.signExtend 64 (BitVec.ofInt 12 (-112)) = -112#64 := by decide
    rw [this]; bv_omega
  rw [e1]
  have hm : savedRegs.map (updX x SP (x SP - 112)) = savedRegs.map x :=
    List.map_congr_left fun r hr => by
      have : r ≠ SP := by revert hr; decide +revert
      simp [updX, this]
  rw [show (0 : Nat) + 1 = 1 from rfl]
  iapply (wp_save' savedRegs 0 1 13 (updX x SP (x SP - 112)) (x SP - 112) rfl (by decide) (by decide)
    (by rw [updX_same _ _ _ (by decide)]; bv_omega) (by rw [updX_same _ _ _ (by decide)]; bv_omega) hsv) $$ Hc Hs
  iintro Hw
  rw [hm]
  iapply (wp_jit_addi hal2.1 (by decide) (by decide)) $$ Hc
  iintro !>
  iapply (wp_jit_ld hal2.2.1 (by decide) (by decide)
    (by rw [updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide)]; exact congrArg _ (by decide))
    (by bv_omega) hpr) $$ Hc Hl
  iintro !> Hl
  have r1 := toInt_range INT_BOX; have r2 := toInt_range V_FALSE
  have r3 := toInt_range i.helpers; have r4 := toInt_range i.globals
  iapply (wp_li (by decide) (by decide) _ r1.1 r1.2 h2 (by simp [hx0])) $$ Hc
  iintro !>
  iapply (wp_li (by decide) (by decide) _ r2.1 r2.2 h3 (by simp [hx0])) $$ Hc
  iintro !>
  iapply (wp_li (by decide) (by decide) _ (by decide) (by decide) h4 (by simp [hx0])) $$ Hc
  iintro !>
  iapply (wp_li (by decide) (by decide) _ r3.1 r3.2 h6 (by simp [hx0])) $$ Hc
  iintro !>
  iapply (wp_li (by decide) (by decide) _ r4.1 r4.2 h7 (by simp [hx0])) $$ Hc
  iintro !>
  have hlen : (proCode0 i).length = 1 + 13 + (1 + 1) + (liCode S2 INT_BOX.toInt).length +
      (liCode S3 V_FALSE.toInt).length + (liCode S4 TAG_INT).length + (liCode S6 i.helpers.toInt).length +
      (liCode S7 i.globals.toInt).length := by
    simp only [proCode0, List.length_append, List.length_cons, List.length_nil, hsl]
  rw [← hlen]
  have e0 : BitVec.signExtend 64 (BitVec.ofInt 12 0) = 0#64 := by decide
  simp only [e0, BitVec.add_zero, BitVec.ofInt_toInt]
  simp (disch := decide) only [updX_ne]
  unfold proX; iapply H $$ Hw Hl

/-- The jump to the entry point `a1` after loading the register locals. -/
theorem wp_proJ {E : CoPset} {B : Addr} {i : JIn} (hok : (compile i).failed = false)
    {x f : Nat → BitVec 64} {Φ : Byte → IP} :
    ⊢ codeAt B (compile i).buf -∗
      ▷ WP (AExpr.run ⟨x A1 &&& ~~~1#64, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B ((proCode0 i).length + nlr i), x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hp, -⟩ := Seg.append.1 (seg_start hok)
  obtain ⟨hp, -⟩ := Seg.append.1 hp
  simp only [proCode] at hp
  obtain ⟨-, hj⟩ := Seg.append.1 hp
  simp only [List.length_append, fillCode_length, Seg.cons, Nat.zero_add] at hj
  iintro #Hc H
  iapply (wp_jit_jalr hj.1 (by decide) (by decide)) $$ Hc
  iintro !>
  have e0 : BitVec.signExtend 64 (BitVec.ofInt 12 0) = 0#64 := by decide
  simp only [e0, BitVec.add_zero, show ZERO = 0 from rfl, updX_zero]
  iexact H

omit G in
/-- The code that loads the register locals. -/
theorem seg_fill {i : JIn} (hok : (compile i).failed = false) :
    Seg (compile i).buf (proCode0 i).length (fillCode 0 (nlr i)) := by
  obtain ⟨hp, -⟩ := Seg.append.1 (seg_start hok)
  obtain ⟨hp, -⟩ := Seg.append.1 hp
  simp only [proCode] at hp
  obtain ⟨hp, -⟩ := Seg.append.1 hp
  simpa using (Seg.append.1 hp).2

omit G in
/-- The code that spills the register locals at the deopt exit. -/
theorem seg_spill {i : JIn} (hok : (compile i).failed = false) :
    Seg (compile i).buf (proCode i).length (spillCode 0 (nlr i)) := by
  obtain ⟨hp, -⟩ := Seg.append.1 (seg_start hok)
  obtain ⟨-, hp⟩ := Seg.append.1 hp
  simpa using (Seg.append.1 hp).1

end

end SafeJIT.Jit
