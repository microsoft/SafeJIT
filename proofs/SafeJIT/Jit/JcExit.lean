import SafeJIT.Jit.FixLoop
import SafeJIT.Jit.JcPro

/-! `jit_compile`: from the main loop to the return (fixups, `mmap`, the `struct JitCode`). -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem fixWords_get (F : List (Nat × Nat)) (k : Nat) (hk : k < F.length) :
    (fixWords F)[2 * k]? = some (BitVec.ofNat 32 F[k].1) ∧
      (fixWords F)[2 * k + 1]? = some (BitVec.ofNat 32 F[k].2) := by
  induction F generalizing k with
  | nil => simp at hk
  | cons e F ih =>
    cases k with
    | zero => simp [fixWords]
    | succ k =>
      have := ih k (by simp at hk; omega)
      simp only [fixWords, List.flatMap_cons] at this ⊢
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, show 2 * k + 2 + 1 = 2 * k + 1 + 2 by omega]
      simpa using this

theorem genFixups_cons (a t : Nat) (fs : List (Nat × Nat)) (i : JIn) (s : JS) :
    (exec (genFixups ((a, t) :: fs)) i s).2 =
      (exec (genFixups fs) i (if s.pcMap.getD t (-1) < 0 then { s with failed := true }
        else (exec (patchTo a (s.pcMap.getD t (-1)).toNat) i s).2)).2 := by
  simp only [genFixups, exec_bind, exec_get]
  by_cases h : s.pcMap.getD t (-1) < 0
  · simp only [h, if_true, fail, exec_bind, exec_modify]
  · simp only [h, if_false, exec_bind]

theorem slt_ofInt0 {v : Int} (h1 : -2 ^ 31 ≤ v) (h2 : v < 2 ^ 31) :
    (BitVec.ofInt 64 v).slt 0#64 = true ↔ v < 0 := by
  rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_ofInt, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
  simp

/-- What the fixups loop needs to know about the state after the main loop. -/
theorem loopEnd_exit {i : JIn} (hw : i.fc.CodeWF) :
    (∀ v ∈ (loopEnd i).pcMap, -2 ^ 31 ≤ v ∧ v < 2 ^ 28) ∧ (loopEnd i).pcMap.length < 2 ^ 28 ∧
      (loopEnd i).buf.length < 2 ^ 28 ∧
      ∀ e ∈ (loopEnd i).fix, e.2 < (loopEnd i).pcMap.length ∧ e.1 < (loopEnd i).buf.length := by
  have hl : (loopEnd i).pcMap.length = i.fc.len := by rw [loopEnd_eq]; exact (traj_pcMapOK i _).1
  have h65 := hw.2.1
  refine ⟨fun v hv => ?_, by omega, ?_, fun e he => ⟨hl ▸ loopEnd_fixLt hw e he, ?_⟩⟩
  · obtain ⟨t, ht, hvt⟩ := List.getElem_of_mem hv
    obtain ⟨v', hv', hm1, hm2⟩ := loopEnd_pcMap i (t := t) (by omega)
    rw [List.getElem?_eq_getElem ht, hvt] at hv'
    cases hv'
    by_cases h0 : 0 ≤ v
    · obtain ⟨m, -, -, rfl⟩ := hm2 h0
      have := (traj_bounds hw m).1; omega
    · omega
  · rw [loopEnd_eq]; have := (traj_bounds hw i.fc.len).1; omega
  · exact (loopEnd_fixC i 0).2.2.1 e he

macro "jce" h:ident : tactic => `(tactic| (repeat (first | exact $h | refine JcE.upd ?_ _ (by decide))))

section
variable [G : EngineGS]

theorem code_rd (ws : List W) (rest : List Byte) (b : Addr) (i : Nat) (w : W) (hi : ws[i]? = some w) :
    bytesAt b rwPerm (codeBytes ws ++ rest) ⊢
      ptsN (b + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 w ∗
      (ptsN (b + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 w -∗ bytesAt b rwPerm (codeBytes ws ++ rest)) := by
  have hl : i < ws.length := by
    rcases Nat.lt_or_ge i ws.length with h | h
    · exact h
    · simp [List.getElem?_eq_none h] at hi
  have e : ws[i] = w := by simpa [List.getElem?_eq_getElem hl] using hi
  iintro H
  ihave ⟨Hw, K⟩ := code_upd ws rest b i hl $$ H
  rw [e]; iframe Hw
  iintro Hw
  ihave H := K $$ %w Hw
  rw [← e, List.set_getElem_self]; iexact H

theorem code_rd0 (ws : List W) (b : Addr) (i : Nat) (w : W) (hi : ws[i]? = some w) :
    bytesAt b rwPerm (codeBytes ws) ⊢
      ptsN (b + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 w ∗
      (ptsN (b + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 w -∗ bytesAt b rwPerm (codeBytes ws)) := by
  have := code_rd ws [] b i w hi
  simp only [List.append_nil] at this
  exact this

theorem code_instrs {p : Perm} (hx : p.x = true) : ∀ (C : List W) (B : Addr),
    bytesQ B .discard p (codeBytes C) ∗ cleanN B (codeBytes C).length ⊢
      □ ∀ n w, ⌜C[n]? = some w⌝ → instrAt (ipc B n) w
  | [], _ => by
    iintro _; imodintro; iintro %n %w %h; simp at h
  | w :: C, B => by
    rw [show codeBytes (w :: C) = bytesOf 4 w ++ codeBytes C by simp [codeBytes]]
    iintro ⟨H, #Hk⟩
    ihave ⟨#H1, #H2⟩ := (bytesQ_append _ _ B).1 $$ H
    rw [List.length_append, bytesOf_length]
    ihave ⟨#K1, #K2⟩ := cleanN_add 4 B _ $$ Hk
    ihave #IH := code_instrs hx C _ $$ [H2 K2]
    · iframe H2 K2
    imodintro; iintro %n %w' %h
    cases n with
    | zero =>
      simp at h; subst h
      unfold instrAt; iexists p
      isplitr; · ipureintro; exact hx
      rw [show ipc B 0 = B by simp]
      isplitr
      · rw [ptsN_eq_bytes]; iexact H1
      · iexact K1
    | succ n =>
      rw [show ipc B (n + 1) = ipc (B + BitVec.ofNat 64 4) n by
        simp only [ipc]; apply BitVec.eq_of_toNat_eq; simp; omega]
      iapply IH; ipureintro; simpa using h

/-- Executable bytes (in user memory away from the CLINT) holding `C`, coherent with the
instruction cache, are JIT code. -/
theorem codeAt_intro {p : Perm} {B : Addr} (hx : p.x = true) (C : List W) (rest : List Byte)
    (hB : B.toNat % 4 = 0) (hr : B.toNat + 4 * C.length ≤ 2 ^ 38)
    (hcl : B.toNat + 4 * C.length ≤ 0x2000000 ∨ 0x20C0000 ≤ B.toNat) :
    bytesQ B .discard p (codeBytes C ++ rest) ∗ cleanN B (codeBytes C ++ rest).length ⊢ codeAt B C := by
  iintro ⟨H, #Hk⟩
  ihave ⟨#H, -⟩ := (bytesQ_append _ _ B).1 $$ H
  rw [List.length_append]
  ihave ⟨#Hk, -⟩ := cleanN_add _ B _ $$ Hk
  ihave #Hi := code_instrs hx C B $$ [H Hk]
  · iframe H Hk
  unfold codeAt
  isplit
  · ipureintro; intro n hn
    simp only [ipc, TextPC, DataAddr]
    have h4 : (B + BitVec.ofNat 64 (4 * n)).toNat = B.toNat + 4 * n := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine ⟨by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_umod, h4]; simp; omega, ?_⟩
    rcases hcl with h | h
    · left; constructor <;> bv_omega
    · right; constructor <;> bv_omega
  · iexact Hi

/-- What the fixups loop reads: `nfix`, the `fix` array and `pc_map`. -/
abbrev fxR (S fxP pmP : Addr) (F : List (Nat × Nat)) (rest : List Byte) (P : List Int) : IP :=
  iprop(ptsN (S + 32 + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 F.length) ∗
    bytesAt fxP rwPerm (codeBytes (fixWords F) ++ rest) ∗ bytesAt pmP rwPerm (codeBytes (P.map (BitVec.ofInt 32))))

/-- One fixup applied. -/
def fxStep (i : JIn) (e : Nat × Nat) (s : JS) : JS :=
  if s.pcMap.getD e.2 (-1) < 0 then { s with failed := true }
  else (exec (patchTo e.1 (s.pcMap.getD e.2 (-1)).toNat) i s).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `40006aa4`: one iteration of the fixups loop. -/
theorem fx_step {x y f : Nat → BitVec 64} {Φ : Byte → IP} {i : JIn} {S fp fxP pmP : Addr}
    {F : List (Nat × Nat)} {rest : List Byte} {P : List Int} {k : Nat} {s : JS}
    (hF : ∀ e ∈ F, e.2 < P.length) (hP : ∀ v ∈ P, -2 ^ 31 ≤ v ∧ v < 2 ^ 28) (hPl : P.length < 2 ^ 28)
    (hFl : F.length < 2 ^ 28) (hS : S.toNat % 16 = 0) (hfa : fxP.toNat % 16 = 0) (hpa : pmP.toNat % 16 = 0)
    (hk : k < F.length) (hsP : s.pcMap = P) (hbl : s.buf.length < 2 ^ 28)
    (hb : ∀ e ∈ F, e.1 < s.buf.length) (hE : JcE x y S fp) (h19 : y 19 = pmP)
    (h9 : y 9 = fxP + BitVec.ofNat 64 (8 * k)) (h18 : y 18 = BitVec.ofNat 64 k) (h20 : y 20 = 1#64)
    (h14 : y 14 = BitVec.ofNat 64 F.length) :
    ⊢ textCode -∗ jBuf (S + 32) s.buf -∗ jFailed (S + 32) s.failed -∗ fxR S fxP pmP F rest P -∗
      (∀ y', ⌜JcE x y' S fp ∧ y' 19 = pmP ∧ y' 9 = fxP + BitVec.ofNat 64 (8 * (k + 1)) ∧
          y' 18 = BitVec.ofNat 64 (k + 1) ∧ y' 20 = 1#64 ∧ y' 14 = BitVec.ofNat 64 F.length⌝ -∗
        jBuf (S + 32) (fxStep i F[k] s).buf -∗ jFailed (S + 32) (fxStep i F[k] s).failed -∗
        fxR S fxP pmP F rest P -∗
        WP (AExpr.run ⟨if k + 1 < F.length then &jit_compile+0x3dc#64 else &jit_compile+0x40c#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x3dc#64, y, f⟩) {{ Φ }} := by
  iintro #Hc HJ HF ⟨H40, Hfx, Hpm⟩ K
  obtain ⟨hw1, hw2⟩ := fixWords_get F k hk
  ihave ⟨Hw, Hfx⟩ := code_rd _ rest fxP (2 * k + 1) _ hw2 $$ Hfx
  sl_step Hc with Hw
  all_goals try (rw [h9]; bv_omega)
  ihave Hfx := Hfx $$ Hw
  have ht := hF _ (List.getElem_mem hk)
  have hPt := hP _ (List.getElem_mem ht)
  have hpt : (P.map (BitVec.ofInt 32))[F[k].2]? = some (BitVec.ofInt 32 P[F[k].2]) := by simp [ht]
  ihave ⟨Hw, Hpm⟩ := code_rd0 _ pmP _ _ hpt $$ Hpm
  rw [sext_ofNat (by omega)]
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hw
  all_goals try (simp only [h19, shl2])
  rw [sext_ofInt32 _ hPt.1 (by omega)]
  sl_step Hc
  sl_cases c
  · rw [hE.r0] at c
    have hneg : P[F[k].2] < 0 := (slt_ofInt0 hPt.1 (by omega)).1 c
    have hst : fxStep i F[k] s = { s with failed := true } := by
      unfold fxStep; rw [hsP, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]; simp [hneg]
    ispecialize Hpm $$ Hw
    unfold jFailed
    sl_step Hc with HF
    all_goals try (rw [hE.r2]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    rw [h18, addiw1 k (by omega), h14, slt_ofNat64 (by omega) (by omega), h20,
      show (if (!decide (k + 1 < F.length)) = true then &jit_compile+0x40c#64 else &jit_compile+0x3dc#64) =
        (if k + 1 < F.length then &jit_compile+0x3dc#64 else &jit_compile+0x40c#64) by
          by_cases hc : k + 1 < F.length <;> simp [hc]]
    iapply K $$ %_ %⟨by jce hE, by simp [updX, h19], by simp [updX, h9]; bv_omega, by simp [updX],
      by simp [updX, h20], by simp [updX, h14]⟩ [HJ] [HF]
    · rw [hst]; iexact HJ
    · rw [hst, show BitVec.extractLsb' 0 8 1#64 = (1 : BitVec 8) from rfl]; simp only [if_true]; iexact HF
    · unfold fxR; iframe H40 Hfx Hpm
  · rw [hE.r0] at c
    have hnn : 0 ≤ P[F[k].2] := by
      exact Int.not_lt.1 (fun h => c ((slt_ofInt0 hPt.1 (by omega)).2 h))
    have hv : BitVec.ofInt 64 P[F[k].2] = BitVec.ofNat 64 P[F[k].2].toNat := by
      conv => lhs; rw [← Int.toNat_of_nonneg hnn]
      exact BitVec.ofInt_natCast 64 _
    have hat := hb _ (List.getElem_mem hk)
    have hst : fxStep i F[k] s = (exec (patchTo F[k].1 P[F[k].2].toNat) i s).2 := by
      unfold fxStep; rw [hsP, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
      simp [show ¬P[F[k].2] < 0 by omega]
    ispecialize Hpm $$ Hw
    ihave ⟨Hw, Hfx⟩ := code_rd _ rest fxP (2 * k) _ hw1 $$ Hfx
    sl_step Hc with Hw
    all_goals try (rw [h9]; bv_omega)
    ihave Hfx := Hfx $$ Hw
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y2 hy2
    have g2 : JcE x y2 S fp := by subst hy2; jce hE
    have e10 : y2 10 = S + 32 := by subst hy2; simp [updX, hE.r2]
    iapply patch_bin (x := y2) (ws := s.buf) (fb := s.failed) (at_ := F[k].1) (t := P[F[k].2].toNat) g2.r0 hat
      (by omega) (by rw [e10]; bv_omega) (by subst hy2; simp [updX]; exact sext_ofNat (by omega))
      (by subst hy2; simp [updX, hv]) $$ Hc [HJ] [HF]
    · rw [e10]; iexact HJ
    · rw [e10]; iexact HF
    rw [e10]
    iintro %y3 %hc HJ HF
    have g3 := g2.clob hc
    rw [show y2 1 &&& 18446744073709551614#64 = &jit_compile+0x400#64 by subst hy2; simp [updX]]
    sl_step Hc with H40
    all_goals try (rw [g3.r2]; bv_omega)
    sl_step Hc
    sl_step Hc
    have e18 : y3 18 = BitVec.ofNat 64 (k + 1) := by
      rw [hc 18 (by decide)]; subst hy2; simp [updX, h18]; exact addiw1 k (by omega)
    have e9 : y3 9 = y 9 := by rw [hc 9 (by decide)]; subst hy2; simp [updX]
    have e19 : y3 19 = y 19 := by rw [hc 19 (by decide)]; subst hy2; simp [updX]
    have e20 : y3 20 = y 20 := by rw [hc 20 (by decide)]; subst hy2; simp [updX]
    rw [sext_ofNat (by omega), e18, slt_ofNat64 (by omega) (by omega),
      show (if decide (k + 1 < F.length) = true then &jit_compile+0x3dc#64 else &jit_compile+0x40c#64) =
        (if k + 1 < F.length then &jit_compile+0x3dc#64 else &jit_compile+0x40c#64) by
          by_cases hc : k + 1 < F.length <;> simp [hc]]
    iapply K $$ %_ %⟨by jce g3, by simp [updX, e19, h19], by simp [updX, e9, h9]; bv_omega,
      by simp [updX, e18], by simp [updX, e20, h20], by simp [updX]⟩ [HJ] [HF]
    · rw [hst, exec_patchTo]; iexact HJ
    · rw [hst, exec_patchTo]; iexact HF
    · unfold fxR; iframe H40 Hfx Hpm

omit G in
theorem fxStep_keep (i : JIn) (e : Nat × Nat) (s : JS) :
    (fxStep i e s).pcMap = s.pcMap ∧ (fxStep i e s).buf.length = s.buf.length := by
  unfold fxStep; split
  · exact ⟨rfl, rfl⟩
  · rw [exec_patchTo]; simp

omit G in
theorem genFixups_drop (F : List (Nat × Nat)) (k : Nat) (hk : k < F.length) (i : JIn) (s : JS) :
    (exec (genFixups (F.drop k)) i s).2 = (exec (genFixups (F.drop (k + 1))) i (fxStep i F[k] s)).2 := by
  rw [List.drop_eq_getElem_cons hk]
  obtain ⟨a, t⟩ := F[k]
  rw [genFixups_cons]; rfl

set_option maxHeartbeats 8000000 in
/-- `40006aa4`: the fixups loop, from the `k`-th fixup on. -/
theorem fx_loop {x f : Nat → BitVec 64} {Φ : Byte → IP} {i : JIn} {S fp fxP pmP : Addr}
    {F : List (Nat × Nat)} {rest : List Byte} {P : List Int}
    (hF : ∀ e ∈ F, e.2 < P.length) (hP : ∀ v ∈ P, -2 ^ 31 ≤ v ∧ v < 2 ^ 28) (hPl : P.length < 2 ^ 28)
    (hFl : F.length < 2 ^ 28) (hS : S.toNat % 16 = 0) (hfa : fxP.toNat % 16 = 0) (hpa : pmP.toNat % 16 = 0) :
    ∀ (m k : Nat) (y : Nat → BitVec 64) (s : JS), k + m + 1 = F.length → s.pcMap = P →
      s.buf.length < 2 ^ 28 → (∀ e ∈ F, e.1 < s.buf.length) → JcE x y S fp → y 19 = pmP →
      y 9 = fxP + BitVec.ofNat 64 (8 * k) → y 18 = BitVec.ofNat 64 k → y 20 = 1#64 →
      y 14 = BitVec.ofNat 64 F.length →
      ⊢ textCode -∗ jBuf (S + 32) s.buf -∗ jFailed (S + 32) s.failed -∗ fxR S fxP pmP F rest P -∗
        (∀ y', ⌜JcE x y' S fp⌝ -∗ jBuf (S + 32) (exec (genFixups (F.drop k)) i s).2.buf -∗
          jFailed (S + 32) (exec (genFixups (F.drop k)) i s).2.failed -∗ fxR S fxP pmP F rest P -∗
          WP (AExpr.run ⟨&jit_compile+0x40c#64, y', f⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&jit_compile+0x3dc#64, y, f⟩) {{ Φ }} := by
  intro m
  induction m with
  | zero =>
    intro k y s hk hsP hbl hb hE h19 h9 h18 h20 h14
    iintro #Hc HJ HF HR K
    iapply fx_step (i := i) (k := k) (s := s) hF hP hPl hFl hS hfa hpa (by omega) hsP hbl hb hE h19 h9 h18
      h20 h14 $$ Hc HJ HF HR
    iintro %y' ⟨%hE', -⟩ HJ HF HR
    rw [if_neg (by omega), genFixups_drop F k (by omega), show k + 1 = F.length by omega, List.drop_length]
    simp only [genFixups, exec_pure]
    iapply K $$ %y' %hE' HJ HF HR
  | succ m ih =>
    intro k y s hk hsP hbl hb hE h19 h9 h18 h20 h14
    iintro #Hc HJ HF HR K
    iapply fx_step (i := i) (k := k) (s := s) hF hP hPl hFl hS hfa hpa (by omega) hsP hbl hb hE h19 h9 h18
      h20 h14 $$ Hc HJ HF HR
    iintro %y' ⟨%hE', %h19', %h9', %h18', %h20', %h14'⟩ HJ HF HR
    rw [if_pos (by omega), genFixups_drop F k (by omega)]
    have hkp := fxStep_keep i F[k] s
    iapply ih (k + 1) y' (fxStep i F[k] s) (by omega) (by rw [hkp.1, hsP]) (by rw [hkp.2]; exact hbl)
      (by rw [hkp.2]; exact hb) hE' h19' h9' h18' h20' h14' $$ Hc HJ HF HR K

omit G in
theorem genFixups_eq (fs : List (Nat × Nat)) (i : JIn) (s : JS) :
    ∃ b fl, (exec (genFixups fs) i s).2 = { s with buf := b, failed := fl } := by
  induction fs generalizing s with
  | nil => exact ⟨s.buf, s.failed, rfl⟩
  | cons f fs ih =>
    obtain ⟨a, t⟩ := f
    rw [genFixups_cons]
    split
    · obtain ⟨b, fl, h⟩ := ih { s with failed := true }; exact ⟨b, fl, h⟩
    · rw [exec_patchTo]; obtain ⟨b, fl, h⟩ := ih _; exact ⟨b, fl, h⟩

theorem jcW_open {os : OS} {S fp fbP : Addr} {fb : List Byte} {s : JS} :
    jcW os S fp fbP fb s ⊢ slots (S - 368) 46 ∗ osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗
      jBuf (S + 32) s.buf ∗ jFailed (S + 32) s.failed ∗ jGuards (S + 32) s.guards s.nguardsTotal ∗
      jTypes (S + 32) s.stype s.ssrc s.ltype ∗ jFix (S + 32) s.fix ∗ ptsN (S + 32) (.own 1) rwPerm 8 fp ∗
      slots (S - 464) 12 ∗ (∃ w : BitVec 64, ptsN S (.own 1) rwPerm 8 w) ∗ jPcMap (S + 32) s.pcMap ∗
      jDE (S + 32) s.deoptExit s.epilogue ∗ bytesQ fbP (.own 1) rwPerm fb := by
  unfold jcW jcX
  iintro ⟨HG, Hx1, Hx2, Hx3, Hx4, Hx5⟩
  ihave ⟨-, Hos, HS, He, HA, HJ, HF, HGd, HT, Hfix, Hfn, Hsl⟩ := gbW_open 0 (by omega) $$ HG
  simp only [Nat.sub_zero]
  iframe Hos HS He HA HJ HF HGd HT Hfix Hfn Hsl Hx1 Hx2 Hx3 Hx4 Hx5

theorem jcW_close {os : OS} {S fp fbP : Addr} {fb : List Byte} {s : JS} (b : List W) (fl : Bool) :
    slots (S - 368) 46 ∗ osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗ jBuf (S + 32) b ∗
      jFailed (S + 32) fl ∗ jGuards (S + 32) s.guards s.nguardsTotal ∗
      jTypes (S + 32) s.stype s.ssrc s.ltype ∗ jFix (S + 32) s.fix ∗ ptsN (S + 32) (.own 1) rwPerm 8 fp ∗
      slots (S - 464) 12 ∗ (∃ w : BitVec 64, ptsN S (.own 1) rwPerm 8 w) ∗ jPcMap (S + 32) s.pcMap ∗
      jDE (S + 32) s.deoptExit s.epilogue ∗ bytesQ fbP (.own 1) rwPerm fb ⊢
      jcW os S fp fbP fb { s with buf := b, failed := fl } := by
  unfold jcW
  iintro ⟨Hs, Hos, HS, He, HA, HJ, HF, HG, HT, HX, Hfn, Hx1, Hx2, Hx3, Hx4, Hx5⟩
  isplitr [Hx1 Hx2 Hx3 Hx4 Hx5]
  · iapply gbW_close (s := { s with buf := b, failed := fl }) 0 (by omega)
    iframe Hos HS He HA HJ HF HG HT HX Hfn
    isplitl []
    · simp only [slots]; iempintro
    · simp only [Nat.sub_zero]; iexact Hs
  · unfold jcX; iframe Hx1 Hx2 Hx3 Hx4 Hx5

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `40006a78`: the fixups. -/
theorem jc_fix {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {i : JIn} {S fp fbP : Addr}
    {fb : List Byte} (hw : i.fc.CodeWF) (hS : S.toNat % 16 = 0) (hE : JcE x y S fp) :
    ⊢ textCode -∗ jcW os S fp fbP fb (loopEnd i) -∗
      (∀ y', ⌜JcE x y' S fp⌝ -∗ jcW os S fp fbP fb (compile i) -∗
        WP (AExpr.run ⟨&jit_compile+0x40c#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x3b0#64, y, f⟩) {{ Φ }} := by
  iintro #Hc HW K
  ihave ⟨Hsl, Hos, HS, He, HA, HJ, HF, HGd, HT, Hfix, Hfn, Hs12, Hw, Hpm, HDE, Hfb⟩ := jcW_open $$ HW
  unfold jFix
  icases Hfix with ⟨%fxP, %cap, %rest, %hfl, Hp, Hn, Hcap, Hob⟩
  unfold jPcMap
  icases Hpm with ⟨%pmP, Hpp, Hpm⟩
  sl_step Hc with Hn
  all_goals try (rw [hE.r2]; bv_omega)
  rw [sext_ofNat (by omega)]
  sl_step Hc
  have hF0 : compile i = (exec (genFixups ((loopEnd i).fix.drop 0)) i (loopEnd i)).2 := by
    rw [List.drop_zero]; exact compile_eq i
  obtain ⟨b, fl, hce⟩ := genFixups_eq ((loopEnd i).fix.drop 0) i (loopEnd i)
  rw [hF0, hce]
  sl_cases c
  · have h0 : (loopEnd i).fix = [] := by
      rw [hE.r0] at c
      have := (slt_ofNat64 (a := 0) (b := (loopEnd i).fix.length) (by omega) (by omega))
      simp at c this; rw [this] at c; exact List.eq_nil_of_length_eq_zero (by simpa using c)
    have e := hce
    rw [h0] at e
    simp only [List.drop_nil, genFixups, exec_pure] at e
    have eb : b = (loopEnd i).buf := by rw [congrArg JS.buf e]
    have ef : fl = (loopEnd i).failed := by rw [congrArg JS.failed e]
    subst eb ef
    iapply K $$ %_ %(by jce hE)
    iapply jcW_close
    iframe Hsl Hos HS He HA HJ HF HGd HT Hfn Hs12 Hw HDE Hfb
    isplitr [Hpp Hpm]
    · unfold jFix; iexists fxP; iexists cap; iexists rest; iframe Hp Hcap Hob
      isplitr; · ipureintro; exact hfl
      iexact Hn
    · unfold jPcMap; iexists pmP; iframe Hpp Hpm
  · have hne : (loopEnd i).fix ≠ [] := by
      intro h; apply c; rw [h, hE.r0]; decide
    obtain ⟨hP, hPl, hbl, hfb⟩ := loopEnd_exit hw
    unfold oldBlk
    icases Hob with (⟨%h1, %h2⟩ | Hob)
    · exfalso
      have := congrArg List.length h2
      simp [codeBytes_length, fixWords_length] at this
      exact hne (List.eq_nil_of_length_eq_zero (by omega))
    unfold mblock
    icases Hob with ⟨%hm, Hm1, Hm2, Hfx⟩
    icases Hpm with ⟨%hq, Hq1, Hq2, Hpm⟩
    sl_step Hc with Hpp
    all_goals try (simp [updX, hE.r2]; bv_omega)
    sl_step Hc with Hp
    all_goals try (simp [updX, hE.r2]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y2 hy2
    have hl0 : 0 < (loopEnd i).fix.length := List.length_pos_iff.2 hne
    iapply fx_loop (i := i) (F := (loopEnd i).fix) (P := (loopEnd i).pcMap) (rest := rest)
      (fun e he => (hfb e he).1) hP hPl hfl.2.2.1 hS hm.1 hq.1 ((loopEnd i).fix.length - 1) 0 y2 (loopEnd i)
      (by omega) rfl hbl (fun e he => (hfb e he).2) (by subst hy2; jce hE) (by subst hy2; simp [updX])
      (by subst hy2; simp [updX]) (by subst hy2; simp [updX, hE.r0]) (by subst hy2; simp [updX, hE.r0])
      (by subst hy2; simp [updX]) $$ Hc HJ HF [Hn Hfx Hpm]
    · unfold fxR; iframe Hn Hfx Hpm
    iintro %y' %hE' HJ HF ⟨Hn, Hfx, Hpm⟩
    iapply K $$ %_ %hE'
    rw [hce]; dsimp only
    iapply jcW_close
    iframe Hsl Hos HS He HA HJ HF HGd HT Hfn Hs12 Hw HDE Hfb
    isplitr [Hpp Hq1 Hq2 Hpm]
    · unfold jFix oldBlk mblock; iexists fxP; iexists cap; iexists rest; iframe Hp Hcap Hn
      isplitr; · ipureintro; exact hfl
      iright; iframe Hm1 Hm2 Hfx; ipureintro; exact hm
    · unfold jPcMap mblock; iexists pmP; iframe Hpp Hq1 Hq2 Hpm; ipureintro; exact hq

end
end SafeJIT.Jit
