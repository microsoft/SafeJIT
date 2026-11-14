import SafeJIT.Jit.Intf.Prologue
import SafeJIT.Jit.Final
import SafeJIT.Jit.Intf.Emit
import SafeJIT.Sep.Intf.Malloc

set_option linter.unusedSectionVars false

/-!
# The prologue, deopt exit and epilogue

The words `genPrologue` emits, where they end up in the final code, and the specifications of
the deopt exit and the epilogue.
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## Saving and restoring registers -/

section
variable [G : EngineGS]

variable [Holds SafeJIT.Jit.wp_li.Stmt]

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
    Seg (compile i).buf 0 (proCode i ++ deoptCode ++ epiCode) := by
  have h := seg_traj (i := i) (n := 0) (p := 0) (ws := proCode i ++ deoptCode ++ epiCode) hok
  simp only [traj, startState_eq, Nat.zero_add] at h
  exact h (fun k hk => by simp) (Nat.le_refl _) (fun k t ht => by simp [faState, initState] at ht)

omit G in
theorem sext0 : (0#12).signExtend 64 = 0#64 := by decide

spec_holds wp_epi := by
  obtain ⟨-, hs⟩ := Seg.append.1 (seg_start hok)
  obtain ⟨hr, hs⟩ := Seg.append.1 hs
  simp only [List.length_append, deoptCode, Nat.zero_add, List.length_cons, List.length_nil] at hr hs
  have hrl : (restoreCode 0 savedRegs).length = 8 := by decide
  simp only [Seg.cons, hrl] at hs
  iintro #Hc Hw H
  iapply (wp_restore savedRegs (savedRegs.map x0) 0 _ x (x SP) (by decide) (by simp) (by decide) hal
    (by simp) hr) $$ Hc Hw
  iintro Hw
  have hl : savedRegs.length = 8 := rfl
  rw [hl]
  iapply (wp_jit_addi hs.1 (by decide) (by decide)) $$ Hc
  inext
  iapply (wp_jit_jalr hs.2.1 (by decide) (by decide)) $$ Hc
  inext
  have hlx := loadX_map x0 savedRegs x (by decide)
  have e64 : BitVec.signExtend 64 (BitVec.ofInt 12 64) = 64#64 := by decide
  have e0 : BitVec.signExtend 64 (BitVec.ofInt 12 0) = 0#64 := by decide
  have hpc : ∀ v, updX (loadX x savedRegs (savedRegs.map x0)) SP v RA = x0 RA := by
    intro v; simp only [updX, hlx]; simp [savedRegs, RA, SP]
  rw [e0, BitVec.add_zero, hpc]
  iapply H
  · ipureintro
    refine ⟨fun j hj => ?_, ?_⟩
    rotate_left
    · simp only [updX, hlx]; simp [savedRegs, A0, SP, ZERO, RA, S1, S2, S3, S4, S5, S6, S7]
    simp only [updX, hlx, e64]
    simp only [show ZERO = 0 from rfl, ne_eq, not_true_eq_false, _root_.and_false, if_false]
    by_cases h0 : j = SP
    · subst h0; simp only [show SP ≠ 0 by decide, not_false_eq_true, _root_.and_self, if_true,
        show SP ∉ savedRegs by decide, if_false]; exact hsp
    · simp only [h0, _root_.false_and, if_false]
      split
      · rfl
      · exact (hx j hj ‹_› h0).symm ▸ rfl
  · iexact Hw

spec_holds wp_deopt := by
  obtain ⟨hs, -⟩ := Seg.append.1 (seg_start hok)
  obtain ⟨-, hs⟩ := Seg.append.1 hs
  simp only [deoptCode, Seg.cons, Nat.zero_add] at hs
  iintro #Hc H1 H2 H
  iapply (wp_jit_sw hs.1 (by decide) (by decide) (congrArg _ (by decide)) (by bv_omega) rfl rfl) $$ Hc H1
  iintro !> H1
  iapply (wp_jit_sw hs.2.1 (by decide) (by decide) (congrArg _ (by decide)) (by bv_omega) rfl rfl) $$ Hc H2
  iintro !> H2
  iapply (wp_jit_addi hs.2.2.1 (by decide) (by decide)) $$ Hc
  iintro !>
  have e1 : x ZERO + BitVec.signExtend 64 (BitVec.ofInt 12 1) = 1 := by
    rw [show ZERO = 0 from rfl, hx0]; decide
  rw [e1, show (proCode i).length + 1 + 1 + 1 = (proCode i).length + 3 by omega]
  iapply H $$ H1 H2

spec_holds wp_pro := by
  obtain ⟨hp, -⟩ := Seg.append.1 (seg_start hok)
  obtain ⟨hp, -⟩ := Seg.append.1 hp
  simp only [proCode] at hp
  obtain ⟨hp, hj⟩ := Seg.append.1 hp
  obtain ⟨hp, h7⟩ := Seg.append.1 hp
  obtain ⟨hp, h6⟩ := Seg.append.1 hp
  obtain ⟨hp, h4⟩ := Seg.append.1 hp
  obtain ⟨hp, h3⟩ := Seg.append.1 hp
  obtain ⟨hp, h2⟩ := Seg.append.1 hp
  obtain ⟨hp, hal2⟩ := Seg.append.1 hp
  obtain ⟨ha, hsv⟩ := Seg.append.1 hp
  have hsl : (saveCode 0 savedRegs).length = 8 := by decide
  simp only [List.length_append, List.length_cons, List.length_nil, hsl, Nat.zero_add, Seg.cons]
    at ha hsv hal2 h2 h3 h4 h6 h7 hj
  iintro #Hc Hs Hl H
  iapply (wp_jit_addi ha.1 (by decide) (by decide)) $$ Hc
  iintro !>
  have e1 : x SP + BitVec.signExtend 64 (BitVec.ofInt 12 (-64)) = x SP - 64 := by
    have : BitVec.signExtend 64 (BitVec.ofInt 12 (-64)) = -64#64 := by decide
    rw [this]; bv_omega
  rw [e1]
  have hm : savedRegs.map (updX x SP (x SP - 64)) = savedRegs.map x :=
    List.map_congr_left fun r hr => by
      have : r ≠ SP := by revert hr; decide +revert
      simp [updX, this]
  rw [show (0 : Nat) + 1 = 1 from rfl]
  iapply (wp_save' savedRegs 0 1 8 (updX x SP (x SP - 64)) (x SP - 64) rfl (by decide) (by decide)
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
  iapply (wp_jit_jalr hj.1 (by decide) (by decide)) $$ Hc
  iintro !>
  have e0 : BitVec.signExtend 64 (BitVec.ofInt 12 0) = 0#64 := by decide
  simp only [e0, BitVec.add_zero, BitVec.ofInt_toInt, show ZERO = 0 from rfl, updX_zero]
  simp (disch := decide) only [updX_ne]
  unfold proX; iapply H $$ Hw Hl

end

end SafeJIT.Jit
