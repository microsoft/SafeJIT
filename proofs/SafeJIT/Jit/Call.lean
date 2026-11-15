import SafeJIT.Jit.NewArr
import SafeJIT.Jit.ArrElem

/-!
# JIT code for `CALL`
-/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

set_option maxHeartbeats 4000000 in
/-- `rt_call(f, slot, argc)` (`400050e4`): load the callee `f->slots[slot]` and tail-call
`vm_call(callee, &f->slots[slot + 1], argc)`. -/
theorem rt_call_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fr a c : Addr} {k : Nat}
    (hx0 : x 0 = 0) (hfr : x 10 = fr) (hk : x 11 = BitVec.ofNat 64 k) (hfa : fr.toNat % 8 = 0)
(ha : a.toNat % 8 = 0) (hak : a.toNat + 8 * (k + 1) < 2 ^ 64) :
    ⊢ □ rtCtx pm -∗ ptsN (fr + 8) (.own 1) rwPerm 8 a -∗ ptsN (a + BitVec.ofNat 64 (8 * k)) (.own 1) rwPerm 8 c -∗
      (∀ y, ⌜y 0 = 0 ∧ y 10 = c ∧ y 11 = a + BitVec.ofNat 64 (8 * (k + 1)) ∧
          ∀ j, j ≠ 10 → j ≠ 11 → j ≠ 14 → j ≠ 15 → y j = x j⌝ -∗
        ptsN (fr + 8) (.own 1) rwPerm 8 a -∗ ptsN (a + BitVec.ofNat 64 (8 * k)) (.own 1) rwPerm 8 c -∗
        WP (AExpr.run ⟨&vm_call#64, y, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&rt_call#64, x, f⟩) {{ Φ }} := by
  have e3 : x 11 <<< 3#6 = BitVec.ofNat 64 (8 * k) := by
    rw [hk, show (3#6 : BitVec 6) = BitVec.ofInt 6 3 from rfl, SafeJIT.Jit.shl3_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  iintro #HC Hfa Hc0 K
  ihave #Hc := rtCtx_text $$ HC
  sl_step Hc
  try any_goals bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hc0
  try any_goals bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have hp : y 0 = 0 ∧ y 10 = c ∧ y 11 = a + BitVec.ofNat 64 (8 * (k + 1)) ∧
      ∀ j, j ≠ 10 → j ≠ 11 → j ≠ 14 → j ≠ 15 → y j = x j := by
    subst hy
    refine ⟨by simp [updX, hx0], by simp [updX], ?_, fun j h1 h2 h3 h4 => by simp [updX, h1, h2, h3, h4]⟩
    simp only [updX, e3, true_and, ne_eq]
    rw [show 8 * (k + 1) = 8 * k + 8 by omega, BitVec.ofNat_add]; rfl
  iapply K $$ %y %hp Hfa Hc0

end SafeJIT.Sep

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def caS (k : Int) : JM Unit := callHelper H_CALL >>= fun _ => storeStack A0 k AT_UNKNOWN
def caC (argc : Nat) (k : Int) : JM Unit := LI A2 argc >>= fun _ => caS k
def caB (n : Int) (argc : Nat) (k : Int) : JM Unit := LI A1 n >>= fun _ => caC argc k
def caA (n : Int) (argc : Nat) (k : Int) : JM Unit := ADDI A0 S5 0 >>= fun _ => caB n argc k

theorem exec_CALL {pc : Nat} {d : Int} {i : JIn} {s : JS} :
    exec (genInsn pc Sep.Op.CALL d) i s =
      (0, (exec (caA ((i.fc.nlocals : Int) + (d - 1 - i.fc.byte (pc + 1))) (i.fc.byte (pc + 1))
        (d - 1 - i.fc.byte (pc + 1))) i s).2) := by
  simp +decide [genInsn, exec_bind, exec_read, exec_map, caA, caB, caC, caS]

section
open Std.Do
theorem addi_spec (a b : Nat) (c : Int) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ ADDI a b c ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold ADDI; mvcgen
theorem caS_spec (k : Int) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ caS k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold caS; mvcgen
theorem caC_spec (argc : Nat) (k : Int) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ caC argc k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ :=
  @jm_bind_spec _ _ (LI A2 argc) (caS k) (fun σ => LI_spec A2 argc σ) (caS_spec k) σ
theorem caB_spec (n : Int) (argc : Nat) (k : Int) (σ : Snap) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ caB n argc k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ :=
  @jm_bind_spec _ _ (LI A1 n) (caC argc k) (fun σ => LI_spec A1 n σ) (caC_spec argc k) σ
end

theorem addi_ext (a b : Nat) (c : Int) (i : JIn) {s : JS} (h : StW s) : Ext s (exec (ADDI a b c) i s).2 :=
  ext_exec (addi_spec a b c) i h

theorem caA_cf {n : Int} {argc : Nat} {k : Int} {i : JIn} {q : Nat} {s : JS} (hs : StW s)
    (hc : CF i q s (exec (caA n argc k) i s).2) :
    CF i q s (exec (ADDI A0 S5 0) i s).2 ∧
      CF i q (exec (ADDI A0 S5 0) i s).2 (exec (caB n argc k) i (exec (ADDI A0 S5 0) i s).2).2 :=
  CF.bindK (addi_spec A0 S5 0) (caB_spec n argc k) hs hc
theorem caB_cf {n : Int} {argc : Nat} {k : Int} {i : JIn} {q : Nat} {s : JS} (hs : StW s)
    (hc : CF i q s (exec (caB n argc k) i s).2) :
    CF i q s (exec (LI A1 n) i s).2 ∧ CF i q (exec (LI A1 n) i s).2 (exec (caC argc k) i (exec (LI A1 n) i s).2).2 :=
  CF.bindK (fun σ => LI_spec A1 n σ) (caC_spec argc k) hs hc
theorem caC_cf {argc : Nat} {k : Int} {i : JIn} {q : Nat} {s : JS} (hs : StW s)
    (hc : CF i q s (exec (caC argc k) i s).2) :
    CF i q s (exec (LI A2 argc) i s).2 ∧ CF i q (exec (LI A2 argc) i s).2 (exec (caS k) i (exec (LI A2 argc) i s).2).2 :=
  CF.bindK (fun σ => LI_spec A2 argc σ) (caS_spec k) hs hc
theorem caS_cf {k : Int} {i : JIn} {q : Nat} {s : JS} (hs : StW s)
    (hc : CF i q s (exec (caS k) i s).2) :
    CF i q s (exec (callHelper H_CALL) i s).2 ∧ CF i q (exec (callHelper H_CALL) i s).2
      (exec (storeStack A0 k AT_UNKNOWN) i (exec (callHelper H_CALL) i s).2).2 :=
  CF.bindK (fun σ => callHelper_spec H_CALL σ) (fun σ => storeStack_spec A0 k AT_UNKNOWN σ) hs hc

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

theorem jCtx_call : jCtx ε Φ ⊢ ⌜ε.fr.toNat % 8 = 0 ∧ ε.d < 20000 ∧ ε.a.toNat + 8 * ε.N = ε.E.toNat⌝ ∗
    □ vmRo ε.E ε.ob := by
  unfold jCtx; iintro ⟨%h, -, -, -, -, #H⟩
  isplitl []
  · ipureintro; exact ⟨h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩
  · iexact H

/-- Open `jRes` for a call: the callee `c` and the arguments `args` on top of the operand stack,
with the values below, the free words above, `vcW` words of native stack, the world and the
continuation. They close up again in any heap epoch. -/
theorem jRes_kB :
    jRes ε Φ ls st ⊢ ⌜ε.Bl.toNat % 8 = 0 ∧ ε.Bl.toNat + 8 * ε.rs.length = ε.a.toNat ∧
      ε.Bl.toNat + 0x800000 = ε.E.toNat⌝ ∗ jRes ε Φ ls st := by
  unfold jRes jResM jKontR
  iintro ⟨%lm, %hl, ⟨%hN, Hw, Hs, F0, F8, F16, F24, Hv, Hsl, HW, ⟨%hB, HL, HK⟩⟩, #Hl⟩
  isplitl []; · ipureintro; exact hB
  iexists lm
  isplitl []; · ipureintro; exact hl
  isplitl [Hw Hs F0 F8 F16 F24 Hv Hsl HW HL HK]
  · isplitl []; · ipureintro; exact hN
    iframe
    ipureintro; exact hB
  · iexact Hl

theorem jResM_call {c : BitVec 64} {args : List (BitVec 64)} :
    jResM ε Φ ls (st ++ c :: args) ⊢ ⌜ls.length + st.length + 1 + args.length ≤ ε.N⌝ ∗
      ptsN (ε.fr + 8) (.own 1) rwPerm 8 ε.a ∗
      ptsN (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (.own 1) rwPerm 8 c ∗ □ valOk c ∗
      vstk ε.a (ls ++ st) ∗
      vstk (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) args ∗
      slots (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)) + BitVec.ofNat 64 (8 * args.length))
        (ε.N - (ls.length + st.length + 1 + args.length)) ∗
      slots (ε.x0 SP - 112 - BitVec.ofNat 64 (8 * vcW ε.nj (ε.d + 1))) (vcW ε.nj (ε.d + 1)) ∗
      vmWorld ε.nj (ε.d + 1) ∗ jKontR ε Φ ∗
      (∀ HG1 : HeapGS, ptsN (ε.fr + 8) (.own 1) rwPerm 8 ε.a -∗
        slots (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (ε.N - (ls.length + st.length)) -∗
        slots (ε.x0 SP - 112 - BitVec.ofNat 64 (8 * vcW ε.nj (ε.d + 1))) (vcW ε.nj (ε.d + 1)) -∗
        vstk (HG := HG1) ε.a (ls ++ st) -∗ vmWorld (HG := HG1) ε.nj (ε.d + 1) -∗
        jKontR (HG := HG1) ε Φ -∗ jResM (HG := HG1) ε Φ ls st) := by
  unfold jResM jStk
  iintro ⟨%hN, Hw, Hs, F0, F8, F16, F24, Hv, Hsl, HW, HK⟩
  generalize hV : vcW ε.nj (ε.d + 1) = V
  ihave ⟨Hs1, Hs2⟩ := (slots_split (b := ε.x0 SP - 112 - BitVec.ofNat 64 (8 * V)) (jeW - 14) V (by
    rw [show 8 * (jeW - 14 + V) = 8 * (jeW - 14) + 8 * V by omega, BitVec.ofNat_add]; bv_omega)).1 $$ Hs
  rw [← List.append_assoc]
  ihave ⟨Hv, Ha⟩ := (vstk_split (ls ++ st) (c :: args) (b := ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp)).1 $$ Hv
  simp only [vstk]
  icases Ha with ⟨Hc, #Hok, Ha⟩
  simp only [List.length_append, List.length_cons] at hN ⊢
  isplitl []; · ipureintro; omega
  iframe F8 Hc Hok Hs2 HW Hv HK
  isplitl [Ha]
  · rw [show ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) + 8 =
      ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)) by
      rw [show 8 * (ls.length + st.length + 1) = 8 * (ls.length + st.length) + 8 by omega, BitVec.ofNat_add,
        BitVec.add_assoc]; rfl]
    iexact Ha
  isplitl [Hsl]
  · rw [show ε.N - (ls.length + (st.length + (args.length + 1))) = ε.N - (ls.length + st.length + 1 + args.length)
      by omega]
    iapply (slots_mv (by
      rw [show 8 * (ls.length + (st.length + (args.length + 1))) = 8 * (ls.length + st.length + 1) +
        8 * args.length by omega, BitVec.ofNat_add, BitVec.add_assoc])) $$ Hsl
  iintro %HG1 F8 Hsl Hs2 Hv HW HK
  isplitl []; · ipureintro; omega
  iframe
  iapply (slots_split (b := ε.x0 SP - 112 - BitVec.ofNat 64 (8 * V)) (jeW - 14) V (by
    rw [show 8 * (jeW - 14 + V) = 8 * (jeW - 14) + 8 * V by omega, BitVec.ofNat_add]; bv_omega)).2
  iframe

/-- A call of the runtime helper `h` that may change the float registers as `FKeep` allows and
whose specification takes the resources `Q` and returns `Q2`, using `W` words of native stack. -/
theorem wp_rtCallF {h W : Nat} {Q : IP} {Q2 : (Nat → BitVec 64) → IP} (hh : h < 11)
    (hW : W ≤ jeW - 14 + vcW ε.nj (ε.d + 1))
    (hspec : ∀ y, y 0 = 0 → y 3 = gpAddr → (y 2).toNat % 16 = 0 → 8 * W ≤ (y 2).toNat →
      y 10 = x 10 → y 11 = x 11 → y 12 = x 12 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ Q -∗ slots (y 2 - BitVec.ofNat 64 (8 * W)) W -∗
        (∀ x' f', ⌜Clobbers y x' callerSaved ∧ FKeep f f'⌝ -∗ Q2 x' -∗ slots (y 2 - BitVec.ofNat 64 (8 * W)) W -∗
          WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨helperFn h, y, f⟩) {{ Φ }})
    (hr : RegsOk ε x ls) (hls : ls.length = ε.i.fc.nlocals) (hs : StW s)
    (hc : CF ε.i q s (exec (callHelper h) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls st -∗
      ▷ (jResM ε Φ ls st -∗ Q ∗ slots (ε.x0 SP - 112 - BitVec.ofNat 64 (8 * W)) W ∗
        (∀ x' f', ⌜RegsOk ε x' ls ∧ FKeep f f'⌝ -∗ Q2 x' -∗ slots (ε.x0 SP - 112 - BitVec.ofNat 64 (8 * W)) W -∗
          WP (AExpr.run ⟨ipc ε.B (exec (callHelper h) ε.i s).2.buf.length, x', f'⟩) {{ Φ }})) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj R K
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
  ihave ⟨HQ, Hl, K⟩ := K $$ R
  generalize hy : updX (updX x T0 (helperFn h)) RA (ipc ε.B (exec (callHelper h) ε.i s).2.buf.length) = y
  have hr1 : RegsOk ε y ls := hy ▸ (hr.upd (by decide) _).ra _
  have hy2 : y 2 = ε.x0 SP - 112 := hr1.2.1
  have hy3 : y 3 = gpAddr := by
    rw [← hgp]; exact hr1.2.2.2.2.2.2.2.2.2.1 3 (by decide) (by decide) (by decide)
  have hyx : ∀ j, j ≠ T0 → j ≠ RA → y j = x j := fun j h1 h2 => by
    rw [← hy, updX_ne _ _ _ _ h2, updX_ne _ _ _ _ h1]
  have hjeW : jeW = 64 := rfl
  have hsl : 8 * W ≤ (y 2).toNat := by rw [hy2]; rw [hjeW] at hk hW; bv_omega
  iapply (hspec y hr1.1 hy3 (by rw [hy2]; rw [hjeW] at hk; bv_omega) hsl
    (hyx 10 (by decide) (by decide)) (hyx 11 (by decide) (by decide)) (hyx 12 (by decide) (by decide)))
    $$ HC HΦ HQ [Hl]
  · rw [hy2]; iexact Hl
  iintro %x' %f' %hcl HQ2 Hl
  have e1 : y 1 = ipc ε.B (exec (callHelper h) ε.i s).2.buf.length := by
    rw [← hy]; exact updX_same _ _ _ (by decide)
  rw [e1, ipc_even ht]
  iapply K $$ %x' %f' %⟨hr1.clob hcl.1, hcl.2⟩ HQ2 [Hl]
  rw [hy2]; iexact Hl

omit G HG in
theorem vcW_le : vcW ε.nj (ε.d + 1) ≤ jeW - 14 + vcW ε.nj (ε.d + 1) := by omega

/-- `CALL argc` on the stack `st ++ c :: args` with `args.length = argc`. -/
theorem wp_CALL {pc : Nat} {c : BitVec 64} {args : List (BitVec 64)} (hb : ε.i.fc.byte (pc + 1) = args.length)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 1 + args.length ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc Sep.Op.CALL (st ++ c :: args).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ (∀ HG1 : HeapGS, jCtx (HG := HG1) ε Φ -∗
        KF (HG := HG1) ε Φ (exec (genInsn pc Sep.Op.CALL (st ++ c :: args).length) ε.i s).2 (st.length + 1)) -∗
      tyOk s ls (st ++ c :: args) -∗ jRes ε Φ ls (st ++ c :: args) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj K #Ht R #HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  ihave ⟨%hcl, #Hro⟩ := jCtx_call $$ Hj
  obtain ⟨hfr8, hd, hE⟩ := hcl
  ihave #Hc := jCtx_code $$ Hj
  rw [exec_CALL] at hc ⊢
  rw [hb, show (((st ++ c :: args).length : Nat) : Int) - 1 - (args.length : Nat) = (st.length : Int) by
    simp; omega] at hc ⊢
  dsimp only at hc ⊢
  obtain ⟨c0, c1⟩ := caA_cf hs hc
  unfold caA
  have s1 := (addi_ext A0 S5 0 ε.i hs).sw
  obtain ⟨a2, a3⟩ := ty_ADDI A0 S5 0 ε.i s
  have a1 : (exec (ADDI A0 S5 0) ε.i s).2.stype = s.stype := stype_ADDI _ _ _ _ _
  simp only [exec_bind]
  generalize hS1 : (exec (ADDI A0 S5 0) ε.i s).2 = SA at s1 c1 a1 a2 a3 ⊢
  obtain ⟨c1, c2⟩ := caB_cf s1 c1
  unfold caB
  have s2 := (li_ext A1 ((ε.i.fc.nlocals : Int) + st.length) ε.i s1).sw
  obtain ⟨b1, b2, b3⟩ := ty_LI A1 ((ε.i.fc.nlocals : Int) + st.length) ε.i SA (by decide) (by omega) (by omega)
  simp only [exec_bind]
  generalize hS2 : (exec (LI A1 ((ε.i.fc.nlocals : Int) + st.length)) ε.i SA).2 = SB at s2 c2 b1 b2 b3 ⊢
  obtain ⟨c2, c3⟩ := caC_cf s2 c2
  unfold caC
  have s3 := (li_ext A2 (args.length : Int) ε.i s2).sw
  obtain ⟨d1, d2, d3⟩ := ty_LI A2 (args.length : Int) ε.i SB (by decide) (by omega) (by omega)
  simp only [exec_bind]
  generalize hS3 : (exec (LI A2 (args.length : Int)) ε.i SB).2 = SC at s3 c3 d1 d2 d3 ⊢
  obtain ⟨c3, c4⟩ := caS_cf s3 c3
  unfold caS
  have s4 := (ch_ext H_CALL ε.i s3).sw
  obtain ⟨e1, e2, e3⟩ := callHelper_types H_CALL ε.i SC
  simp only [exec_bind]
  generalize hS4 : (exec (callHelper H_CALL) ε.i SC).2 = SD at s4 c4 e1 e2 e3 ⊢
  rw [exec_storeStack (show A0 < 32 by decide) _ _ (by omega) (by omega)] at c4 ⊢
  -- the arguments
  iapply (wp_ADDI (rd := A0) (a := S5) (imm := 0) (by decide) (by decide) hs c0) $$ Hc
  rw [hS1]; iintro !>
  have hr1 := hr.upd (j := A0) (by decide) (x S5 + (BitVec.ofInt 12 0).signExtend 64)
  iapply (wp_LI (rd := A1) (v := (ε.i.fc.nlocals : Int) + st.length) (by decide) (by decide) (by omega) (by omega)
    hr1.1 s1 c1) $$ Hc
  rw [hS2]; iintro !>
  have hr2 := hr1.upd (j := A1) (by decide) (BitVec.ofInt 64 ((ε.i.fc.nlocals : Int) + st.length))
  iapply (wp_LI (rd := A2) (v := (args.length : Int)) (by decide) (by decide) (by omega) (by omega) hr2.1 s2 c2) $$ Hc
  rw [hS3]; iintro !>
  generalize hx3 : updX (updX (updX x A0 (x S5 + (BitVec.ofInt 12 0).signExtend 64)) A1
    (BitVec.ofInt 64 ((ε.i.fc.nlocals : Int) + st.length))) A2 (BitVec.ofInt 64 (args.length : Int)) = x3
  have hr3 : RegsOk ε x3 ls := hx3 ▸ hr2.upd (j := A2) (by decide) _
  have hx10 : x3 10 = ε.fr := by
    rw [← hx3, ← hr.2.2.2.2.2.2.1]; simp [updX, A0, A1, A2, S5]
  have hx11 : x3 11 = BitVec.ofNat 64 (ls.length + st.length) := by
    rw [← hx3, hls, show ((ε.i.fc.nlocals : Int) + st.length) = ((ε.i.fc.nlocals + st.length : Nat) : Int) by
      push_cast; rfl, ← BitVec.ofInt_natCast]; simp [updX, A1, A2]
  have hx12 : x3 12 = BitVec.ofNat 64 args.length := by
    rw [← hx3]; simp [updX, A2]
  -- the call
  ihave ⟨%hB, R⟩ := jRes_kB $$ R
  ihave ⟨%hN, R⟩ := jRes_len $$ R
  simp only [List.length_append, List.length_cons] at hN
  ihave %hsp := jCtx_sp $$ Hj
  obtain ⟨-, -, hnj, -⟩ := hsp
  have hA : (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))).toNat =
      ε.a.toNat + 8 * (ls.length + st.length + 1) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hcA : ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) = ε.a + BitVec.ofNat 64 (8 * (ls ++ st).length) := by
    simp
  -- the roots of the call: everything below the arguments
  generalize hRR : ε.rs ++ (ls ++ st ++ [c]) = RR
  iapply (wp_rtCallF (W := vcW ε.nj (ε.d + 1))
    (Q := iprop(VC ∗ ptsN (ε.fr + 8) (.own 1) rwPerm 8 ε.a ∗ vstk ε.Bl RR ∗
      □ vmRo ε.E ε.ob ∗ vstk (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) args ∗
      slots (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)) + BitVec.ofNat 64 (8 * args.length))
        (ε.N - (ls.length + st.length + 1 + args.length)) ∗ vmWorld ε.nj (ε.d + 1)))
    (Q2 := fun x' => iprop(∃ HG' : HeapGS, epT HG HG' RR ∗ □ valOk (HG := HG') (x' 10) ∗
      ptsN (ε.fr + 8) (.own 1) rwPerm 8 ε.a ∗ vstk (HG := HG') ε.Bl RR ∗
      slots (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)))
        (args.length + (ε.N - (ls.length + st.length + 1 + args.length))) ∗
      vmWorld (HG := HG') ε.nj (ε.d + 1)))
    (show H_CALL < 11 by decide) vcW_le
    (fun y h0 h3 h16 hsl h10 h11 h12 => by
      unfold VC
      iintro #HC #HΦ ⟨#HV, F8, HL, #Hro, Ha, Hsl, HW⟩ Hl K
      ihave ⟨HL, Hv⟩ := (vstk_roots (B := ε.Bl) (a := ε.a) ε.rs (ls ++ st ++ [c]) hB.2.1).2 $$ [HL]
      · rw [hRR]; iexact HL
      ihave ⟨Hv, Hc0, #Hok⟩ := vstk_pop hcA $$ Hv
      rw [show helperFn H_CALL = &rt_call#64 by decide]
      iapply (rt_call_spec (x := y) (fr := ε.fr) (a := ε.a) (c := c) (k := ls.length + st.length) h0
        (h10.trans hx10) (h11.trans hx11) hfr8 ha8 (by omega)) $$ HC F8 Hc0
      iintro %y2 %hy2 F8 Hc0
      obtain ⟨g0, g10, g11, gx⟩ := hy2
      have g1 : y2 1 = y 1 := gx 1 (by decide) (by decide) (by decide) (by decide)
      have g2 : y2 2 = y 2 := gx 2 (by decide) (by decide) (by decide) (by decide)
      have g3 : y2 3 = y 3 := gx 3 (by decide) (by decide) (by decide) (by decide)
      have g12 : y2 12 = y 12 := gx 12 (by decide) (by decide) (by decide) (by decide)
      iapply HV $$ %HG %y2 %f %ε.nj %(ε.d + 1) %(ε.N - (ls.length + st.length + 1 + args.length)) %Φ %ε.pm
        %ε.E %ε.ob %args %⟨g0, g3.trans h3, g2 ▸ h16, g2 ▸ hsl, hnj, by omega, by rw [g12, h12, hx12],
          by omega, by rw [g11, hA]; omega, by rw [g11, hA]; omega⟩ HC HΦ Hro [] [Ha] [Hsl] [Hl] HW [K F8 Hc0 HL Hv]
      · rw [g10]; iexact Hok
      · rw [g11]; iexact Ha
      · rw [g11]; iexact Hsl
      · rw [g2]; iexact Hl
      unfold vcKR
      iexists ε.Bl, RR
      isplitl []
      · ipureintro; refine ⟨hB.1, ?_, ?_⟩
        · rw [g11, hA, ← hRR]; simp; omega
        · rw [← hRR]; simp; have := hB.2.1; have := hB.2.2; omega
      isplitl [HL Hv Hc0]
      · rw [← hRR]
        iapply (vstk_roots (B := ε.Bl) (a := ε.a) ε.rs (ls ++ st ++ [c]) hB.2.1).1
        iframe HL
        iapply vstk_push hcA
        iframe Hv Hc0 Hok
      unfold vcK
      iintro %HG' %x' %f' %hk #T #Hv HL Hsl Hl HW
      rw [g1]
      iapply K $$ %x' %f' %⟨Clobbers.trans (fun j hj => gx j (by rintro rfl; exact hj (by decide))
          (by rintro rfl; exact hj (by decide)) (by rintro rfl; exact hj (by decide))
          (by rintro rfl; exact hj (by decide))) hk.1, hk.2⟩ [Hv F8 HL Hsl HW] [Hl]
      · iexists HG'; iframe T Hv F8 HL HW; rw [g11]; iexact Hsl
      · rw [g2]; iexact Hl)
    hr3 hls s3 c3) $$ Hj R
  iintro !> R
  ihave ⟨-, F8, Hc0, #Hok, Hv, Ha, Hsl, Hl, HW, HKR, Hcl⟩ := jResM_call $$ R
  unfold jKontR
  icases HKR with ⟨-, HL, HK⟩
  isplitl [F8 HL Hv Hc0 Ha Hsl HW]
  · isplitl []; · iexact HV
    iframe F8 Hro Ha Hsl HW
    rw [← hRR]
    iapply (vstk_roots (B := ε.Bl) (a := ε.a) ε.rs (ls ++ st ++ [c]) hB.2.1).1
    iframe HL
    iapply vstk_push hcA
    iframe Hv Hc0 Hok
  iframe Hl
  rw [hS4]
  iintro %x' %f' %⟨hr', hfk⟩ ⟨%HG1, #T, #Hv1, F8, HL, Hsl, HW⟩ Hl
  have hR : ∀ v ∈ ε.rs, v ∈ RR := fun v h => hRR ▸ List.mem_append_left _ h
  have hR2 : ∀ v ∈ ls ++ st, v ∈ RR := fun v h => hRR ▸ List.mem_append_right _ (List.mem_append_left _ h)
  ihave HK := jKont_epoch (HG := HG) (HG1 := HG1) hR $$ T HK
  ihave #Hj1 := jCtx_epoch (HG := HG) (HG1 := HG1) $$ T Hj
  ihave #Ht1 := tyOk_epoch (HG := HG) (HG1 := HG1) (s := s) hR2 $$ T []
  · iapply (tyOk_drop (HG := HG) (c :: args)) $$ Ht
  ihave ⟨HL, Hv⟩ := (vstk_roots (B := ε.Bl) (a := ε.a) ε.rs (ls ++ st ++ [c]) hB.2.1).2 $$ [HL]
  · rw [hRR]; iexact HL
  ihave ⟨Hv, Hc0, -⟩ := vstk_pop hcA $$ Hv
  ihave Hsl := (slots_give1 (b := ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (c := ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) (by
      rw [show 8 * (ls.length + st.length + 1) = 8 * (ls.length + st.length) + 8 by omega, BitVec.ofNat_add,
        BitVec.add_assoc]; rfl)) $$ [Hc0 Hsl]
  · iframe
  rw [show args.length + (ε.N - (ls.length + st.length + 1 + args.length)) + 1 = ε.N - (ls.length + st.length)
    by omega]
  ihave R := Hcl $$ %HG1 F8 Hsl Hl Hv HW [HL HK]
  · iframe HL HK; ipureintro; exact hB
  ihave R := jRes_ofM (HG := HG1) $$ R
  have hC := CF.app' s4 (ws := sdxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) (by simp) (by rfl) (by rfl) c4
  iapply (wp_pushF (ls := ls) (st := st) (rs := A0) (show A0 < 32 by decide) (by decide) hC hr'
    (by rw [hls]; push_cast; rfl) (by omega) (by omega)) $$ Hj1 R [Hv1]
  · imodintro; rw [show x' A0 = x' 10 from rfl]; iexact Hv1
  iintro !> R
  ihave K := K $$ %HG1 Hj1
  unfold KF
  simp only [List.length_append]
  ihave HV' : ▷ VC $$ []
  · inext; iexact HV
  iapply K $$ %_ %f' %ls %(st ++ [x' A0]) %⟨hr'.scr _ _, hf.trans hfk, hls, by simp⟩ [] R HV'
  iapply (tyOk_pushT (s := SD) (t := AT_UNKNOWN) (by simp) (by simp) (by simp))
  isplit
  · iapply (tyOk_congr (e1.trans (d1.trans (b1.trans a1))) (e2.trans (d2.trans (b2.trans a2)))
      (e3.trans (d3.trans (b3.trans a3))))
    iexact Ht1
  · iapply (tyV_triv (by decide) (fun h => absurd h (by decide)))

end
end SafeJIT.Jit
