import SafeJIT.Jit.Cond

/-!
# Arithmetic in JIT code

Calls of the runtime functions `rt_binop`/`rt_unop` (which use the world and native stack) and
the step proofs of the binary and unary operators.
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## Calls of runtime functions that use the world -/

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

/-- The usual continuation of a runtime function using `W` words of native stack. -/
abbrev rtK (x f : Nat → BitVec 64) (W nj : Nat) (Φ : Byte → IP) (P : BitVec 64 → Prop) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FKeep f f'⌝ -∗ □ valOk (x' 10) -∗ ⌜P (x' 10)⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * W)) W -∗ rtWorld -∗ joinSt nj -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

/-- Borrow `W` words of native stack below `sp`, the runtime's world and the join state. -/
theorem jResM_rt {W : Nat} (hW : W ≤ jeW - 14 + vcW ε.nj (ε.d + 1)) :
    jResM ε Φ ls st ⊢ slots (ε.x0 SP - 112 - BitVec.ofNat 64 (8 * W)) W ∗ rtWorld ∗ joinSt ε.nj ∗
      (slots (ε.x0 SP - 112 - BitVec.ofNat 64 (8 * W)) W -∗ rtWorld -∗ joinSt ε.nj -∗ jResM ε Φ ls st) := by
  unfold jResM jStk
  iintro ⟨%hN, Hw, Hs, F0, F8, F16, F24, Hv, Hsl, ⟨HW, HG, HJ, HD⟩, HK⟩
  generalize hM : jeW - 14 + vcW ε.nj (ε.d + 1) = M at hW ⊢
  have e : M = (M - W) + W := by omega
  rw [e]
  ihave ⟨Hs1, Hs2⟩ := (slots_split (b := ε.x0 SP - 112 - BitVec.ofNat 64 (8 * W)) (M - W) W (by
    rw [show 8 * (M - W + W) = 8 * (M - W) + 8 * W by omega, BitVec.ofNat_add]; bv_omega)).1 $$ Hs
  iframe
  iintro Hs2 HW HJ
  isplitl []; · ipureintro; exact hN
  iframe
  isplitl [Hs1 Hs2]
  · iapply (slots_split (b := ε.x0 SP - 112 - BitVec.ofNat 64 (8 * W)) (M - W) W (by
      rw [show 8 * (M - W + W) = 8 * (M - W) + 8 * W by omega, BitVec.ofNat_add]; bv_omega)).2
    iframe
  isplitl [HW]; · iexact HW
  isplitl [HG]; · iexact HG
  isplitl [HJ]; · iexact HJ
  iexact HD

theorem jCtx_sp : jCtx ε Φ ⊢ ⌜(ε.x0 SP).toNat % 16 = 0 ∧ 8 * (jeW + vcW ε.nj (ε.d + 1)) ≤ (ε.x0 SP).toNat ∧
    ε.nj ≤ 1000 ∧ ε.x0 3 = gpAddr⌝ := by
  unfold jCtx; iintro ⟨%h, -⟩; ipureintro
  exact ⟨h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

theorem jCtx_Φ1 : jCtx ε Φ ⊢ □ Φ 1 := by
  unfold jCtx; iintro ⟨-, -, -, -, #H, -⟩; iexact H

/-- A call of the runtime helper `h`, whose specification uses `W` words of native stack and
the world and returns a valid value; `Q` are its preconditions on the arguments. -/
theorem wp_rtCall {h W : Nat} {Q : IP} {P : BitVec 64 → Prop} [Persistent Q] (hh : h < 11)
    (hW : W ≤ jeW - 14 + vcW ε.nj (ε.d + 1))
    (hspec : ∀ y g, y 0 = 0 → y 3 = gpAddr → (y 2).toNat % 16 = 0 → 8 * W ≤ (y 2).toNat →
      y 10 = x 10 → y 11 = x 11 → y 12 = x 12 → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ Q -∗ slots (y 2 - BitVec.ofNat 64 (8 * W)) W -∗ rtWorld -∗
        joinSt ε.nj -∗ rtK y g W ε.nj Φ P -∗ WP (AExpr.run ⟨helperFn h, y, g⟩) {{ Φ }})
    (hr : RegsOk ε x ls) (hls : ls.length = ε.i.fc.nlocals) (hs : StW s)
    (hc : CF ε.i q s (exec (callHelper h) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ Q -∗ jRes ε Φ ls st -∗
      ▷ (∀ x' f', ⌜RegsOk ε x' ls ∧ FKeep f f' ∧ P (x' A0)⌝ -∗ □ valOk (x' A0) -∗ jRes ε Φ ls st -∗
        WP (AExpr.run ⟨ipc ε.B (exec (callHelper h) ε.i s).2.buf.length, x', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj #HQ R K
  ihave #Hc := jCtx_code $$ Hj
  ihave #HC := jCtx_rt $$ Hj
  ihave #HΦ := jCtx_Φ1 $$ Hj
  ihave %hsp := jCtx_sp $$ Hj
  obtain ⟨h16, hk, hnj, hgp⟩ := hsp
  have hlt : s.buf.length < (compile ε.i).buf.length :=
    (hc.2 s.buf.length (Nat.le_refl _) (by rw [callHelper_len]; omega)).1
  ihave %ht : ⌜TextPC (ipc ε.B s.buf.length)⌝ $$ [Hc]
  · unfold codeAt; icases Hc with ⟨%h, -⟩; ipureintro; exact h _ hlt
  iapply (wp_callHelper hh hr hls hs hc) $$ Hj R
  iintro !> R
  ihave ⟨Hl, HW, HJ, Hb⟩ := jResM_rt hW $$ R
  generalize hy : updX (updX x T0 (helperFn h)) RA (ipc ε.B (exec (callHelper h) ε.i s).2.buf.length) = y
  have hr1 : RegsOk ε y ls := hy ▸ (hr.upd (by decide) _).ra _
  have hy2 : y 2 = ε.x0 SP - 112 := hr1.2.1
  have hy3 : y 3 = gpAddr := by
    rw [← hgp]; exact hr1.2.2.2.2.2.2.2.2.2.1 3 (by decide) (by decide) (by decide)
  have hyx : ∀ j, j ≠ T0 → j ≠ RA → y j = x j := fun j h1 h2 => by
    rw [← hy, updX_ne _ _ _ _ h2, updX_ne _ _ _ _ h1]
  have hjeW : jeW = 64 := rfl
  have hsl : 8 * W ≤ (y 2).toNat := by rw [hy2]; rw [hjeW] at hk hW; bv_omega
  iapply (hspec y f hr1.1 hy3 (by rw [hy2]; rw [hjeW] at hk; bv_omega) hsl
    (hyx 10 (by decide) (by decide)) (hyx 11 (by decide) (by decide)) (hyx 12 (by decide) (by decide)) hnj)
    $$ HC HΦ HQ [Hl] HW HJ
  · rw [hy2]; iexact Hl
  iintro %x' %f' %⟨hcl, hfk⟩ #Hv %hP Hl HW HJ
  have e1 : y 1 = ipc ε.B (exec (callHelper h) ε.i s).2.buf.length := by
    rw [← hy]; exact updX_same _ _ _ (by decide)
  rw [e1, ipc_even ht]
  iapply K $$ %x' %f' %⟨hr1.clob hcl, hfk, hP⟩ []
  · rw [show x' A0 = x' 10 from rfl]; imodintro; iexact Hv
  iapply jRes_ofM
  iapply Hb $$ [Hl] HW HJ
  rw [hy2]; iexact Hl

omit G HG in
theorem boW_le : boW ε.nj ≤ jeW - 14 + vcW ε.nj (ε.d + 1) := by
  unfold vcW vcR; omega

omit G HG in
theorem uoW_le : uoW ε.nj ≤ jeW - 14 + vcW ε.nj (ε.d + 1) := by
  unfold vcW vcR; omega

/-- `rt_binop(a0 = op, a1, a2)`. -/
theorem wp_binopH (hr : RegsOk ε x ls) (hls : ls.length = ε.i.fc.nlocals) (hs : StW s) (hc : CF ε.i q s (exec (callHelper H_BINOP) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ □ valOk (x A1) -∗ □ valOk (x A2) -∗ jRes ε Φ ls st -∗
      ▷ (∀ x' f', ⌜RegsOk ε x' ls ∧ FKeep f f' ∧ boP (x A0) (x' A0)⌝ -∗ □ valOk (x' A0) -∗ jRes ε Φ ls st -∗
        WP (AExpr.run ⟨ipc ε.B (exec (callHelper H_BINOP) ε.i s).2.buf.length, x', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj #Ha #Hb R K
  iapply (wp_rtCall (Q := iprop(□ valOk (x A1) ∗ □ valOk (x A2))) (P := boP (x A0)) (show H_BINOP < 11 by decide) boW_le
    (fun y g h0 h3 h16 hsl h10 h11 h12 hnj => by
      iintro #HC #HΦ ⟨#Ha, #Hb⟩ Hl HW HJ K
      rw [show helperFn H_BINOP = &rt_binop#64 by decide, show x A0 = y 10 from h10.symm]
      iapply (rt_binop_spec (pm := ε.pm) h0 h3 h16 hsl hnj) $$ HC HΦ [] [] Hl HW HJ K
      · rw [h11, show x A1 = x 11 from rfl]; imodintro; iexact Ha
      · rw [h12, show x A2 = x 12 from rfl]; imodintro; iexact Hb)
    hr hls hs hc) $$ Hj [] R K
  isplitl []
  · iexact Ha
  · iexact Hb

/-- `rt_unop(a0 = op, a1)`. -/
theorem wp_unopH (hr : RegsOk ε x ls) (hls : ls.length = ε.i.fc.nlocals) (hs : StW s) (hc : CF ε.i q s (exec (callHelper H_UNOP) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ □ valOk (x A1) -∗ jRes ε Φ ls st -∗
      ▷ (∀ x' f', ⌜RegsOk ε x' ls ∧ FKeep f f' ∧ uoP (x A0) (x' A0)⌝ -∗ □ valOk (x' A0) -∗ jRes ε Φ ls st -∗
        WP (AExpr.run ⟨ipc ε.B (exec (callHelper H_UNOP) ε.i s).2.buf.length, x', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj #Ha R K
  iapply (wp_rtCall (Q := iprop(□ valOk (x A1))) (P := uoP (x A0)) (show H_UNOP < 11 by decide) uoW_le
    (fun y g h0 h3 h16 hsl h10 h11 _ hnj => by
      iintro #HC #HΦ #Ha Hl HW HJ K
      rw [show helperFn H_UNOP = &rt_unop#64 by decide, show x A0 = y 10 from h10.symm]
      iapply (rt_unop_spec (pm := ε.pm) h0 h3 h16 hsl hnj) $$ HC HΦ [] Hl HW HJ K
      rw [h11, show x A1 = x 11 from rfl]; imodintro; iexact Ha)
    hr hls hs hc) $$ Hj Ha R K

end

/-! ## The generic paths of `genBinop` and `genUnop` (calling the runtime) -/

/-- The code after the call of `rt_binop` in the generic path of `genBinop`. -/
def binTail (op : Nat) (d : Int) : Option (Nat × Nat) → JM Unit
  | some (nop, t) => jumpToPcUnless (if nop = Sep.Op.JMP_IF_TRUE then BEQ else BNE) A0 S3 t
  | none => storeStack A0 (d - 2) (if isCompare op then AT_BOOL else AT_UNKNOWN)

theorem exec_genBinopG {pc op : Nat} {d : Int} {br : Option (Nat × Nat)} {i : JIn} {s : JS}
    (h1 : strategy i pc ≠ S_INT) (h2 : strategy i pc ≠ S_DOUBLE) (hop : op < 2 ^ 32)
    (o1 : -2 ^ 63 ≤ ((i.fc.nlocals : Int) + (d - 2)) * 8) (o2 : ((i.fc.nlocals : Int) + (d - 2)) * 8 < 2 ^ 63)
    (o3 : -2 ^ 63 ≤ ((i.fc.nlocals : Int) + (d - 1)) * 8) (o4 : ((i.fc.nlocals : Int) + (d - 1)) * 8 < 2 ^ 63) :
    exec (genBinop pc op d br) i s =
      exec (callHelper H_BINOP >>= fun _ => binTail op d br) i { s with buf := (s.buf ++ liCode A0 op ++
        ldxCode A1 S1 (((i.fc.nlocals : Int) + (d - 2)) * 8) ++
        ldxCode A2 S1 (((i.fc.nlocals : Int) + (d - 1)) * 8)) } := by
  simp only [genBinop, exec_bind, exec_read, h1, h2, if_false, loadStack_exec,
    exec_LI (show A0 < 32 by decide) (op : Int) (by omega) (by omega),
    exec_LDX (show A1 < 32 by decide) (show S1 < 32 by decide) _ o1 o2,
    exec_LDX (show A2 < 32 by decide) (show S1 < 32 by decide) _ o3 o4]
  rcases br with _ | ⟨nop, t⟩ <;> simp [binTail, List.append_assoc]

/-- `genInsn` fuses the comparison at `pc` with the conditional jump after it. -/
def binFused (i : JIn) (pc op : Nat) : Prop :=
  isCompare op ∧ pc + 1 < i.fc.len ∧ (i.fc.byte (pc + 1) = Op.JMP_IF_FALSE ∨ i.fc.byte (pc + 1) = Op.JMP_IF_TRUE) ∧
    i.tgts.getD (pc + 1) 0 = 0

theorem exec_BinN {pc op : Nat} {d : Int} {i : JIn} {s : JS} (hb : isBinop op) (hfb : fbAt i pc ≠ 0)
    (hn : ¬ binFused i pc op) : exec (genInsn pc op d) i s = (0, (exec (genBinop pc op d none) i s).2) := by
  unfold binFused at hn
  unfold isBinop at hb; simp only [Sep.Op.ADD, Sep.Op.SNE, decide_eq_true_eq] at hb
  obtain ⟨hb1, hb2⟩ := hb
  have h : op = 8 ∨ op = 9 ∨ op = 10 ∨ op = 11 ∨ op = 12 ∨ op = 13 ∨ op = 14 ∨ op = 15 ∨ op = 16 ∨ op = 17 ∨ op = 18 ∨ op = 19 ∨ op = 20 ∨ op = 21 ∨ op = 22 ∨ op = 23 ∨ op = 24 ∨ op = 25 ∨ op = 26 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all +decide [genInsn, exec_bind, exec_read, exec_map, opSize, opArgBytes]

theorem exec_BinF {pc op : Nat} {d : Int} {i : JIn} {s : JS} (hb : isBinop op) (hfb : fbAt i pc ≠ 0)
    (hu : binFused i pc op) : exec (genInsn pc op d) i s =
      (1 + opArgBytes (i.fc.byte (pc + 1)), { (exec (genBinop pc op d (some (i.fc.byte (pc + 1), i.fc.u16 (pc + 2)))) i s).2 with
        pcMap := (exec (genBinop pc op d (some (i.fc.byte (pc + 1), i.fc.u16 (pc + 2)))) i s).2.pcMap.set (pc + 1) (-1) }) := by
  unfold binFused at hu
  unfold isBinop at hb; simp only [Sep.Op.ADD, Sep.Op.SNE, decide_eq_true_eq] at hb
  obtain ⟨hb1, hb2⟩ := hb
  have h : op = 8 ∨ op = 9 ∨ op = 10 ∨ op = 11 ∨ op = 12 ∨ op = 13 ∨ op = 14 ∨ op = 15 ∨ op = 16 ∨ op = 17 ∨ op = 18 ∨ op = 19 ∨ op = 20 ∨ op = 21 ∨ op = 22 ∨ op = 23 ∨ op = 24 ∨ op = 25 ∨ op = 26 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all +decide [genInsn, exec_bind, exec_read, exec_map, opSize, opArgBytes]

theorem isBinop_lt {op : Nat} (hb : isBinop op) : op < 2 ^ 32 := by
  unfold isBinop at hb; simp [Sep.Op.ADD, Sep.Op.SNE] at hb; omega

theorem exec_Un {pc op : Nat} {d : Int} {i : JIn} {s : JS} (h1 : 27 ≤ op) (h2 : op ≤ 32) (hfb : fbAt i pc ≠ 0) :
    exec (genInsn pc op d) i s = (0, (exec (genUnop pc op d) i s).2) := by
  have h : op = 27 ∨ op = 28 ∨ op = 29 ∨ op = 30 ∨ op = 31 ∨ op = 32 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all +decide [genInsn, exec_bind, exec_read, exec_map]

theorem exec_genUnopG {pc op : Nat} {d : Int} {i : JIn} {s : JS}
    (h1 : strategy i pc ≠ S_INT) (h2 : strategy i pc ≠ S_BOOL) (h3 : strategy i pc ≠ S_DOUBLE) (hop : op < 2 ^ 32)
    (o1 : -2 ^ 63 ≤ ((i.fc.nlocals : Int) + (d - 1)) * 8) (o2 : ((i.fc.nlocals : Int) + (d - 1)) * 8 < 2 ^ 63) :
    exec (genUnop pc op d) i s =
      exec (callHelper H_UNOP >>= fun _ => storeStack A0 (d - 1) (if op = Op.NOT then AT_BOOL else AT_UNKNOWN)) i
        { s with buf := s.buf ++ (liCode A0 op ++ ldxCode A1 S1 (((i.fc.nlocals : Int) + (d - 1)) * 8)) } := by
  simp only [genUnop, exec_bind, exec_read, h1, h2, h3, if_false, loadStack_exec,
    exec_LI (show A0 < 32 by decide) (op : Int) (by omega) (by omega),
    exec_LDX (show A1 < 32 by decide) (show S1 < 32 by decide) _ o1 o2]
  simp [List.append_assoc]

section
open Std.Do

theorem unG_spec (op : Nat) (k : Int) (σ : Snap) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (callHelper H_UNOP >>= fun _ =>
      storeStack A0 k (if op = Op.NOT then AT_BOOL else AT_UNKNOWN)) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen

theorem binTail_spec (op : Nat) (d : Int) (br : Option (Nat × Nat)) (σ : Snap) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ binTail op d br ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  rcases br with _ | ⟨nop, t⟩
  · exact storeStack_spec _ _ _ σ
  · exact jumpToPcUnless_spec _ _ _ _ σ

theorem binG_spec (op : Nat) (d : Int) (br : Option (Nat × Nat)) (σ : Snap) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (callHelper H_BINOP >>= fun _ => binTail op d br) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [binTail_spec]

end

theorem exec_storeStack {rs : Nat} (h1 : rs < 32) (k : Int) (t : Nat) {i : JIn} {s : JS}
    (o1 : -2 ^ 63 ≤ ((i.fc.nlocals : Int) + k) * 8) (o2 : ((i.fc.nlocals : Int) + k) * 8 < 2 ^ 63) :
    exec (storeStack rs k t) i s = ((), { s with
      buf := s.buf ++ sdxCode rs S1 (((i.fc.nlocals : Int) + k) * 8),
      stype := s.stype.set k.toNat t, ssrc := s.ssrc.set k.toNat (-1) }) := by
  simp [storeStack, exec_bind, stackOff_exec, exec_SDX h1 (show S1 < 32 by decide) _ o1 o2, exec_modify]

theorem boP_bool {op : Nat} {r : BitVec 64} (hop : op < 2 ^ 32) (h : boP (BitVec.ofInt 64 (op : Int)) r)
    (hc : isCompare op = true) : r = V_TRUE ∨ r = V_FALSE := by
  have e : (BitVec.ofInt 64 (op : Int)).toNat = op := by
    rw [BitVec.toNat_ofInt]; omega
  unfold isCompare at hc; simp [Op.LT, Sep.Op.SNE] at hc
  have := h (by rw [e]; exact ⟨hc.1, hc.2⟩)
  unfold isBoolV at this; unfold V_TRUE V_FALSE; omega

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

open Std.Do in
/-- The generic binary operator (calling `rt_binop`) after loading its arguments. -/
theorem wp_binGenNone {op : Nat} {a b : BitVec 64} (hop : op < 2 ^ 32) (hr : RegsOk ε x ls)
    (h0 : x A0 = BitVec.ofInt 64 (op : Int)) (h1 : x A1 = a) (h2 : x A2 = b)
    (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals) (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (callHelper H_BINOP >>= fun _ => binTail op ((st ++ [a, b]).length : Int) none) ε.i s).2) :
    ⊢ jCtx ε Φ -∗
      KF ε Φ (exec (callHelper H_BINOP >>= fun _ => binTail op ((st ++ [a, b]).length : Int) none) ε.i s).2
        (st.length + 1) -∗
      tyOk s ls (st ++ [a, b]) -∗ jRes ε Φ ls (st ++ [a, b]) -∗ □ valOk a -∗ □ valOk b -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj K #Ht R #Ha #Hb HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  obtain ⟨c0, c1⟩ := CF.bind (f := fun _ => binTail op ((st ++ [a, b]).length : Int) none)
    (fun σ => callHelper_spec _ σ) (fun σ => binTail_spec _ _ _ σ) hs hc
  have s1 := (ext_exec (fun σ => callHelper_spec H_BINOP σ) ε.i hs).sw
  obtain ⟨e1, e2, e3⟩ := callHelper_types H_BINOP ε.i s
  simp only [exec_bind] at c1 ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (callHelper H_BINOP) ε.i s).2 = s2 := ⟨_, rfl⟩
  rw [hs2] at c1 s1 e1 e2 e3
  have hk : ((st ++ [a, b]).length : Int) - 2 = (st.length : Int) := by simp
  simp only [binTail, hk] at c1 ⊢
  rw [exec_storeStack (show A0 < 32 by decide) _ _ (by omega) (by omega)] at c1 ⊢
  have hC := CF.app' s1 (ws := sdxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) (by simp) (by rfl) (by rfl) c1
  iapply (wp_binopH (x := x) (ls := ls) (st := st ++ [a, b]) hr hls hs c0) $$ Hj [] [] R
  · rw [h1]; iexact Ha
  · rw [h2]; iexact Hb
  iintro !> %x' %f' %⟨hr', hfk, hP⟩ #Hr R
  rw [hs2]
  rw [show st ++ [a, b] = (st ++ [a]) ++ [b] by simp] at *
  ihave R := jRes_pop $$ R
  iapply (wp_stF (ls := ls) (st := st ++ [a]) (j := ε.i.fc.nlocals + st.length) (show A0 < 32 by decide)
    (by decide) hC hr' (by push_cast; rfl) (by simp; omega) (by omega) (ls' := ls) (st' := st ++ [x' A0])
    ⟨by rw [← hls, List.set_append_right _ _ (by omega)]; simp, rfl⟩) $$ Hj R Hr
  iintro !> R
  unfold KF
  simp only [List.length_append]
  iapply K $$ %_ %(f') %ls %(st ++ [x' A0]) %⟨hr'.scr _ _, hf.trans hfk, hls, by simp⟩ [] R HV
  iapply (tyOk_pushT (s := s2) (t := if isCompare op then AT_BOOL else AT_UNKNOWN) (by simp) (by simp) (by simp))
  isplit
  · iapply (tyOk_congr e1 e2 e3)
    iapply tyOk_pop
    iapply tyOk_pop $$ Ht
  · iapply tyV_triv
    · split <;> decide
    · intro ht
      split at ht
      · rename_i hcmp; rw [h0] at hP; exact boP_bool hop hP hcmp
      · exact absurd ht (by decide)

open Std.Do in
/-- The generic comparison fused with a conditional jump, after loading its arguments. -/
theorem wp_binGenSome {op nop t : Nat} {a b : BitVec 64} (hr : RegsOk ε x ls)
    (h1 : x A1 = a) (h2 : x A2 = b) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hd : ε.i.fc.depthAt t = st.length) (hs : StW s)
    (hc : CF ε.i q s (exec (callHelper H_BINOP >>= fun _ => binTail op ((st ++ [a, b]).length : Int) (some (nop, t))) ε.i s).2) :
    ⊢ jCtx ε Φ -∗
      KF ε Φ (exec (callHelper H_BINOP >>= fun _ => binTail op ((st ++ [a, b]).length : Int) (some (nop, t))) ε.i s).2
        st.length -∗ ▷ KJ ε Φ t -∗
      tyOk s ls (st ++ [a, b]) -∗ jRes ε Φ ls (st ++ [a, b]) -∗ □ valOk a -∗ □ valOk b -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj K KJ #Ht R #Ha #Hb #HV
  obtain ⟨c0, c1⟩ := CF.bind (f := fun _ => binTail op ((st ++ [a, b]).length : Int) (some (nop, t)))
    (fun σ => callHelper_spec _ σ) (fun σ => binTail_spec _ _ _ σ) hs hc
  have s1 := (ext_exec (fun σ => callHelper_spec H_BINOP σ) ε.i hs).sw
  obtain ⟨e1, e2, e3⟩ := callHelper_types H_BINOP ε.i s
  simp only [exec_bind] at c1 ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (callHelper H_BINOP) ε.i s).2 = s2 := ⟨_, rfl⟩
  rw [hs2] at c1 s1 e1 e2 e3
  simp only [binTail] at c1 ⊢
  iapply (wp_binopH (x := x) (ls := ls) (st := st ++ [a, b]) hr hls hs c0) $$ Hj [] [] R
  · rw [h1]; iexact Ha
  · rw [h2]; iexact Hb
  iintro !> %x' %f' %⟨hr', hfk, -⟩ #Hr R
  rw [hs2]
  rw [show st ++ [a, b] = (st ++ [a]) ++ [b] by simp] at *
  ihave R := jRes_pop $$ R
  iapply (wp_cjTail (v := a) (show A0 < 32 by decide) (show S3 < 32 by decide)
    (by unfold BrF3; split <;> decide) hr' (hf.trans hfk) hls hd s1 c1) $$ Hj K KJ [] R HV
  iapply (tyOk_congr e1 e2 e3)
  iapply tyOk_pop
  iapply tyOk_pop $$ Ht

/-- Load `op` and the operands `a` (stack slot `k`) and `b` (slot `k + 1`) into `A0`–`A2`. -/
theorem wp_binArgs {op n : Nat} {a b : BitVec 64} (hop : op < 2 ^ 32) (hr : RegsOk ε x ls)
    (hls : ls.length = ε.i.fc.nlocals) (hN : ls.length + st.length + 2 < 2 ^ 59)
    (hC : Seg (compile ε.i).buf n (liCode A0 op ++ ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) ++
      ldxCode A2 S1 (((ε.i.fc.nlocals : Int) + (st.length + 1)) * 8))) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls (st ++ [a, b]) -∗
      ▷ (∀ x', ⌜RegsOk ε x' ls ∧ x' A0 = BitVec.ofInt 64 (op : Int) ∧ x' A1 = a ∧ x' A2 = b⌝ -∗
        jRes ε Φ ls (st ++ [a, b]) -∗ □ valOk a -∗ □ valOk b -∗
        WP (AExpr.run ⟨ipc ε.B (n + (liCode A0 op).length + (ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)).length +
          (ldxCode A2 S1 (((ε.i.fc.nlocals : Int) + (st.length + 1)) * 8)).length), x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B n, x, f⟩) {{ Φ }} := by
  iintro #Hj R K
  ihave #Hc := jCtx_code $$ Hj
  obtain ⟨c12, c3⟩ := Seg.append.1 hC
  obtain ⟨c1, c2⟩ := Seg.append.1 c12
  simp only [List.length_append, ← Nat.add_assoc] at c2 c3
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨-, -, haE, -⟩ := hp
  iapply (wp_li (show A0 < 32 by decide) (by decide) _ (by omega) (by omega) c1 hr.1) $$ Hc
  iintro !>
  have hr1 := hr.upd (j := A0) (by decide) (BitVec.ofInt 64 (op : Int))
  have hja : ε.i.fc.nlocals + st.length < (ls ++ (st ++ [a, b])).length := by simp; omega
  have hjb : ε.i.fc.nlocals + (st.length + 1) < (ls ++ (st ++ [a, b])).length := by simp; omega
  have hva : (ls ++ (st ++ [a, b]))[ε.i.fc.nlocals + st.length] = a := by
    rw [List.getElem_append_right (by omega)]; simp [hls]
  have hvb : (ls ++ (st ++ [a, b]))[ε.i.fc.nlocals + (st.length + 1)] = b := by
    rw [List.getElem_append_right (by omega)]; simp [hls]
  iapply (wp_ldF (ls := ls) (st := st ++ [a, b]) (j := ε.i.fc.nlocals + st.length) (show A1 < 32 by decide)
    c2 hr1 (by push_cast; rfl) hja (by omega)) $$ Hj R
  rw [hva]
  iintro !> R #Ha
  have hr2 := (hr1.scr S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)).upd (j := A1) (by decide)
    a
  iapply (wp_ldF (ls := ls) (st := st ++ [a, b]) (j := ε.i.fc.nlocals + (st.length + 1)) (show A2 < 32 by decide)
    c3 hr2 (by push_cast; rfl) hjb (by omega)) $$ Hj R
  rw [hvb]
  iintro !> R #Hb
  iapply K $$ %_ %⟨(hr2.scr _ _).upd (by decide) _, ?_, ?_, ?_⟩ R Ha Hb
  all_goals (simp only [updX, scr, A0, A1, A2, S1, T6]; repeat' split) <;> simp_all

/-- Peel the argument loads off the generic `genBinop` path. -/
theorem wp_genBinopG {pc op : Nat} {br : Option (Nat × Nat)} {a b : BitVec 64}
    (h1 : strategy ε.i pc ≠ S_INT) (h2 : strategy ε.i pc ≠ S_DOUBLE) (hop : op < 2 ^ 32)
    (hr : RegsOk ε x ls) (hls : ls.length = ε.i.fc.nlocals) (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genBinop pc op (st ++ [a, b]).length br) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls (st ++ [a, b]) -∗ tyOk s ls (st ++ [a, b]) -∗
      (∀ x' (s' : JS), ⌜RegsOk ε x' ls ∧ x' A0 = BitVec.ofInt 64 (op : Int) ∧ x' A1 = a ∧ x' A2 = b ∧ StW s' ∧
          CF ε.i q s' (exec (callHelper H_BINOP >>= fun _ => binTail op ((st ++ [a, b]).length : Int) br) ε.i s').2 ∧
          (exec (callHelper H_BINOP >>= fun _ => binTail op ((st ++ [a, b]).length : Int) br) ε.i s').2 =
            (exec (genBinop pc op (st ++ [a, b]).length br) ε.i s).2⌝ -∗
        jRes ε Φ ls (st ++ [a, b]) -∗ tyOk s' ls (st ++ [a, b]) -∗ □ valOk a -∗ □ valOk b -∗
        WP (AExpr.run ⟨ipc ε.B s'.buf.length, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj R #Ht K
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have hk1 : (((st ++ [a, b]).length : Nat) : Int) - 2 = (st.length : Int) := by simp
  have hk2 : (((st ++ [a, b]).length : Nat) : Int) - 1 = (st.length : Int) + 1 := by simp; omega
  have e := exec_genBinopG (i := ε.i) (s := s) (d := (st ++ [a, b]).length) (br := br) h1 h2 hop
    (by omega) (by omega) (by omega) (by omega)
  rw [hk1, hk2] at e
  rw [e] at hc
  simp only [List.append_assoc] at hc e
  generalize hP : liCode A0 op ++ (ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) ++
    ldxCode A2 S1 (((ε.i.fc.nlocals : Int) + (st.length + 1)) * 8)) = P at hc e
  have hs1 : StW { s with buf := s.buf ++ P } := StW.app hs (by simp) rfl rfl
  obtain ⟨c0, c1⟩ := CF.split (by simp)
    (ext_exec (fun σ => binG_spec op _ br σ) ε.i hs1) hc
  have hC := CF.app hs rfl c0
  subst hP
  iapply (wp_binArgs (op := op) (a := a) (b := b) hop hr hls (by omega) (by rw [List.append_assoc]; exact hC)) $$ Hj R
  iintro !> %x' %⟨hr', e0, e1, e2⟩ R #Ha #Hb
  have hl : ({ s with buf := s.buf ++ (liCode A0 op ++ (ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) ++
      ldxCode A2 S1 (((ε.i.fc.nlocals : Int) + (st.length + 1)) * 8))) } : JS).buf.length =
      s.buf.length + (liCode A0 op).length + (ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)).length +
        (ldxCode A2 S1 (((ε.i.fc.nlocals : Int) + (st.length + 1)) * 8)).length := by simp; omega
  rw [← hl]
  iapply K $$ %x' %_ %⟨hr', e0, e1, e2, hs1, c1, congrArg Prod.snd e.symm⟩ R [] Ha Hb
  iapply (tyOk_congr (s := s) (by rfl) (by rfl) (by rfl))
  iexact Ht

theorem KF_pcMap (p : List Int) (n : Nat) : KF ε Φ { s with pcMap := p } n = KF ε Φ s n := rfl

/-- A binary operator compiled to a call of `rt_binop` (no feedback-based strategy). -/
theorem wp_BinGN {pc op : Nat} {a b : BitVec 64} (hb : isBinop op) (hfb : fbAt ε.i pc ≠ 0)
    (hn : ¬ binFused ε.i pc op) (h1 : strategy ε.i pc ≠ S_INT) (h2 : strategy ε.i pc ≠ S_DOUBLE)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls (st ++ [a, b]) -∗ jRes ε Φ ls (st ++ [a, b]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  have hop := isBinop_lt hb
  rw [exec_BinN hb hfb hn] at hc ⊢
  iintro #Hj K #Ht R HV
  iapply (wp_genBinopG h1 h2 hop hr hls hms hs hc) $$ Hj R Ht
  iintro %x' %s' %⟨hr', e0, e1, e2, hs', c', e⟩ R #Ht' #Ha #Hb
  have W := wp_binGenNone (ε := ε) (Φ := Φ) (f := f) (ls := ls) hop hr' e0 e1 e2 hf hls hms hs' c'
  rw [e] at W
  iapply W $$ Hj K Ht' R Ha Hb HV

/-- A comparison compiled to a call of `rt_binop`, fused with the following conditional jump. -/
theorem wp_BinGF {pc op : Nat} {a b : BitVec 64} (hb : isBinop op) (hfb : fbAt ε.i pc ≠ 0)
    (hu : binFused ε.i pc op) (h1 : strategy ε.i pc ≠ S_INT) (h2 : strategy ε.i pc ≠ S_DOUBLE)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hd : ε.i.fc.depthAt (ε.i.fc.u16 (pc + 2)) = st.length) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 st.length -∗
      ▷ KJ ε Φ (ε.i.fc.u16 (pc + 2)) -∗
      tyOk s ls (st ++ [a, b]) -∗ jRes ε Φ ls (st ++ [a, b]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  have hop := isBinop_lt hb
  rw [exec_BinF hb hfb hu] at hc ⊢
  rw [KF_pcMap]
  replace hc : CF ε.i q s (exec (genBinop pc op (st ++ [a, b]).length
    (some (ε.i.fc.byte (pc + 1), ε.i.fc.u16 (pc + 2)))) ε.i s).2 := hc
  iintro #Hj K KJ #Ht R HV
  iapply (wp_genBinopG h1 h2 hop hr hls hms hs hc) $$ Hj R Ht
  iintro %x' %s' %⟨hr', e0, e1, e2, hs', c', e⟩ R #Ht' #Ha #Hb
  have W := wp_binGenSome (ε := ε) (Φ := Φ) (f := f) (ls := ls) hr' e1 e2 hf hls hd hs' c'
  rw [e] at W
  iapply W $$ Hj K KJ Ht' R Ha Hb HV

/-- A unary operator compiled to a call of `rt_unop` (no feedback-based strategy). -/
theorem wp_UnG {pc op : Nat} {a : BitVec 64} (ho1 : 27 ≤ op) (ho2 : op ≤ 32) (hfb : fbAt ε.i pc ≠ 0)
    (h1 : strategy ε.i pc ≠ S_INT) (h2 : strategy ε.i pc ≠ S_BOOL) (h3 : strategy ε.i pc ≠ S_DOUBLE)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [a]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc op (st ++ [a]).length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls (st ++ [a]) -∗ jRes ε Φ ls (st ++ [a]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have hk : (((st ++ [a]).length : Nat) : Int) - 1 = (st.length : Int) := by simp
  have e := exec_genUnopG (i := ε.i) (s := s) (d := (st ++ [a]).length) h1 h2 h3 (show op < 2 ^ 32 by omega)
    (by omega) (by omega)
  rw [hk] at e
  rw [exec_Un ho1 ho2 hfb, e] at hc ⊢
  simp only at hc ⊢
  generalize hP : liCode A0 op ++ ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) = P at hc ⊢
  have hs1 : StW { s with buf := s.buf ++ P } := StW.app hs (by simp) rfl rfl
  obtain ⟨c0, c1⟩ := CF.split (by simp) (ext_exec (fun σ => unG_spec op _ σ) ε.i hs1) hc
  have hC := CF.app hs rfl c0
  subst hP
  obtain ⟨cl, cd⟩ := Seg.append.1 hC
  ihave #Hc := jCtx_code $$ Hj
  iapply (wp_li (show A0 < 32 by decide) (by decide) _ (by omega) (by omega) cl hr.1) $$ Hc
  iintro !>
  have hr1 := hr.upd (j := A0) (by decide) (BitVec.ofInt 64 (op : Int))
  have hja : ε.i.fc.nlocals + st.length < (ls ++ (st ++ [a])).length := by simp; omega
  have hva : (ls ++ (st ++ [a]))[ε.i.fc.nlocals + st.length] = a := by
    rw [List.getElem_append_right (by omega)]; simp [hls]
  iapply (wp_ldF (ls := ls) (st := st ++ [a]) (j := ε.i.fc.nlocals + st.length) (show A1 < 32 by decide)
    cd hr1 (by push_cast; rfl) hja (by omega)) $$ Hj R
  rw [hva]
  iintro !> R #Ha
  have hr2 := (hr1.scr S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)).upd (j := A1) (by decide) a
  rw [show s.buf.length + (liCode A0 op).length + (ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)).length =
    ({ s with buf := s.buf ++ (liCode A0 op ++ ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) } : JS).buf.length
    by simp; omega]
  generalize hS : ({ s with buf := s.buf ++ (liCode A0 op ++ ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) } : JS) = s' at hs1 c1 ⊢
  generalize hX : updX (scr (updX x A0 (BitVec.ofInt 64 (op : Int))) S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) A1 a = x2 at hr2 ⊢
  have hx0 : x2 A0 = BitVec.ofInt 64 (op : Int) := by
    subst hX; simp only [updX, scr, A0, A1, S1, T6]; repeat' split
    all_goals simp_all
  have hx1 : x2 A1 = a := by subst hX; simp [updX, A1]
  obtain ⟨c2, c3⟩ := CF.bind (f := fun _ => storeStack A0 (st.length : Int) (if op = Op.NOT then AT_BOOL else AT_UNKNOWN))
    (fun σ => callHelper_spec _ σ) (fun σ => storeStack_spec _ _ _ σ) hs1 c1
  have s2w := (ext_exec (fun σ => callHelper_spec H_UNOP σ) ε.i hs1).sw
  obtain ⟨e1, e2, e3⟩ := callHelper_types H_UNOP ε.i s'
  simp only [exec_bind] at c3 ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (callHelper H_UNOP) ε.i s').2 = s2 := ⟨_, rfl⟩
  rw [hs2] at c3 s2w e1 e2 e3
  rw [exec_storeStack (show A0 < 32 by decide) _ _ (by omega) (by omega)] at c3 ⊢
  have hC2 := CF.app' s2w (ws := sdxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) (by simp) (by rfl) (by rfl) c3
  iapply (wp_unopH (x := x2) (ls := ls) (st := st ++ [a]) hr2 hls hs1 c2) $$ Hj [] R
  · rw [hx1]; iexact Ha
  iintro !> %x' %f' %⟨hr', hfk, hP⟩ #Hr R
  rw [hs2]
  iapply (wp_stF (ls := ls) (st := st ++ [a]) (j := ε.i.fc.nlocals + st.length) (show A0 < 32 by decide)
    (by decide) hC2 hr' (by push_cast; rfl) (by simp; omega) (by omega) (ls' := ls) (st' := st ++ [x' A0])
    ⟨by rw [← hls, List.set_append_right _ _ (by omega)]; simp, rfl⟩) $$ Hj R Hr
  iintro !> R
  unfold KF
  simp only [List.length_append]
  iapply K $$ %_ %(f') %ls %(st ++ [x' A0]) %⟨hr'.scr _ _, hf.trans hfk, hls, by simp⟩ [] R HV
  iapply (tyOk_pushT (s := s2) (t := if op = Op.NOT then AT_BOOL else AT_UNKNOWN) (by simp) (by simp) (by simp))
  isplit
  · iapply (tyOk_congr e1 e2 e3)
    subst hS
    iapply (tyOk_congr (s := s) (by rfl) (by rfl) (by rfl))
    iapply tyOk_pop $$ Ht
  · iapply tyV_triv
    · split <;> decide
    · intro ht
      split at ht
      · rename_i hn; rw [hx0] at hP
        have := hP (by rw [BitVec.toNat_ofInt]; simp [Op.NOT] at hn; omega)
        unfold isBoolV at this; unfold V_TRUE V_FALSE; omega
      · exact absurd ht (by decide)

end

end SafeJIT.Jit
