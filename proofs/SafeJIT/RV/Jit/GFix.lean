import SafeJIT.RV.Jit.GPro

/-! # `apply_fixups`: patching the jumps to bytecode pcs -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem gf_fixWords_get (F : List (Nat × Nat)) (k : Nat) (hk : k < F.length) :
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

theorem gf_genFixups_cons (a t : Nat) (fs : List (Nat × Nat)) (i : JIn) (s : JS) :
    (exec (genFixups ((a, t) :: fs)) i s).2 =
      (exec (genFixups fs) i (if s.pcMap.getD t (-1) < 0 then { s with failed := true }
        else (exec (patchTo a (s.pcMap.getD t (-1)).toNat) i s).2)).2 := by
  simp only [genFixups, exec_bind, exec_get]
  by_cases h : s.pcMap.getD t (-1) < 0
  · simp only [h, if_true, fail, exec_bind, exec_modify]
  · simp only [h, if_false, exec_bind]

theorem gf_slt_ofInt0 {v : Int} (h1 : -2 ^ 31 ≤ v) (h2 : v < 2 ^ 31) :
    (BitVec.ofInt 64 v).slt 0#64 = true ↔ v < 0 := by
  rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_ofInt, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
  simp

theorem gf_sext_ofInt32 (v : Int) (h1 : -2 ^ 31 ≤ v) (h2 : v < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 v) = BitVec.ofInt 64 v := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega)]
  simp [BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]

/-- One fixup applied. -/
def gfxStep (i : JIn) (e : Nat × Nat) (s : JS) : JS :=
  if s.pcMap.getD e.2 (-1) < 0 then { s with failed := true }
  else (exec (patchTo e.1 (s.pcMap.getD e.2 (-1)).toNat) i s).2

theorem gfxStep_keep (i : JIn) (e : Nat × Nat) (s : JS) :
    (gfxStep i e s).pcMap = s.pcMap ∧ (gfxStep i e s).buf.length = s.buf.length := by
  unfold gfxStep; split
  · exact ⟨rfl, rfl⟩
  · rw [exec_patchTo]; simp

theorem gf_genFixups_drop (F : List (Nat × Nat)) (k : Nat) (hk : k < F.length) (i : JIn) (s : JS) :
    (exec (genFixups (F.drop k)) i s).2 = (exec (genFixups (F.drop (k + 1))) i (gfxStep i F[k] s)).2 := by
  rw [List.drop_eq_getElem_cons hk]
  obtain ⟨a, t⟩ := F[k]
  rw [gf_genFixups_cons]; rfl

theorem gf_genFixups_eq (fs : List (Nat × Nat)) (i : JIn) (s : JS) :
    ∃ b fl, (exec (genFixups fs) i s).2 = { s with buf := b, failed := fl } := by
  induction fs generalizing s with
  | nil => exact ⟨s.buf, s.failed, rfl⟩
  | cons f fs ih =>
    obtain ⟨a, t⟩ := f
    rw [gf_genFixups_cons]
    split
    · obtain ⟨b, fl, h⟩ := ih { s with failed := true }; exact ⟨b, fl, h⟩
    · rw [exec_patchTo]; obtain ⟨b, fl, h⟩ := ih _; exact ⟨b, fl, h⟩

/-- The registers the fixups loop may change. -/
def fxL : List Nat := [1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31]

variable [G : EngineGS] [GDeps]

theorem gf_code_rd (ws : List W) (rest : List Byte) (b : Addr) (i : Nat) (w : W) (hi : ws[i]? = some w) :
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

theorem gf_code_rd0 (ws : List W) (b : Addr) (i : Nat) (w : W) (hi : ws[i]? = some w) :
    bytesAt b rwPerm (codeBytes ws) ⊢
      ptsN (b + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 w ∗
      (ptsN (b + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 w -∗ bytesAt b rwPerm (codeBytes ws)) := by
  have := gf_code_rd ws [] b i w hi
  simp only [List.append_nil] at this
  exact this

/-- What the fixups loop reads: `nfix`, the `fix` array and `pc_map`. -/
abbrev gfxR (j fxP pmP : Addr) (F : List (Nat × Nat)) (rest : List Byte) (P : List Int) : IP :=
  iprop(ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 F.length) ∗
    bytesAt fxP rwPerm (codeBytes (fixWords F) ++ rest) ∗ bytesAt pmP rwPerm (codeBytes (P.map (BitVec.ofInt 32))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- An iteration of the loop at `apply_fixups+0x4c`. -/
theorem fx_step1 {e : GEnv} {Φ : Byte → IP} {f x : Nat → BitVec 64} {fxP pmP : Addr}
    {F : List (Nat × Nat)} {rest : List Byte} {P : List Int} {k : Nat} {s : JS}
    (hF : ∀ e ∈ F, e.2 < P.length) (hP : ∀ v ∈ P, -2 ^ 31 ≤ v ∧ v < 2 ^ 28) (hPl : P.length < 2 ^ 28)
    (hFl : F.length < 2 ^ 28) (hfa : fxP.toNat % 16 = 0) (hpa : pmP.toNat % 16 = 0)
    (hk : k < F.length) (hsP : s.pcMap = P) (hbl : s.buf.length < 2 ^ 28)
    (hb : ∀ e ∈ F, e.1 < s.buf.length)
    (x0 : x 0 = 0) (x18 : x 18 = e.j) (x19 : x 19 = pmP)
    (x8 : x 8 = fxP + BitVec.ofNat 64 (8 * k)) (x9 : x 9 = BitVec.ofNat 64 k) (x20 : x 20 = 1#64)
    (x14 : x 14 = BitVec.ofNat 64 F.length) :
    ⊢ textCode -∗ jBuf e.j s.buf -∗ jFailed e.j s.failed -∗ gfxR e.j fxP pmP F rest P -∗
      (∀ x', ⌜Clobbers x x' fxL ∧ x' 8 = fxP + BitVec.ofNat 64 (8 * (k + 1)) ∧
          x' 9 = BitVec.ofNat 64 (k + 1) ∧ x' 14 = BitVec.ofNat 64 F.length⌝ -∗
        jBuf e.j (gfxStep e.i F[k] s).buf -∗ jFailed e.j (gfxStep e.i F[k] s).failed -∗
        gfxR e.j fxP pmP F rest P -∗
        WP (AExpr.run ⟨if k + 1 < F.length then &apply_fixups+0x4c#64 else &apply_fixups+0x7c#64, x', f⟩)
          {{ Φ }}) -∗
      WP (AExpr.run ⟨&apply_fixups+0x4c#64, x, f⟩) {{ Φ }} := by
  iintro #Hc HJ HF ⟨H40, Hfx, Hpm⟩ K
  obtain ⟨hw1, hw2⟩ := gf_fixWords_get F k hk
  have ht := hF _ (List.getElem_mem hk)
  have hPt := hP _ (List.getElem_mem ht)
  have hpt : (P.map (BitVec.ofInt 32))[F[k].2]? = some (BitVec.ofInt 32 P[F[k].2]) := by simp [ht]
  have hj := e.hj
  ihave ⟨Hw, Hfx⟩ := gf_code_rd _ rest fxP (2 * k + 1) _ hw2 $$ Hfx
  rinit x
  sl_step Hc with Hw
  all_goals try (rw [x8]; bv_omega)
  ihave Hfx := Hfx $$ Hw
  ihave ⟨Hw, Hpm⟩ := gf_code_rd0 _ pmP _ _ hpt $$ Hpm
  rw [sext_ofNat (by omega)]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hw
  all_goals try (rw [x19, shl2]; try bv_omega)
  rw [gf_sext_ofInt32 _ hPt.1 (by omega)]
  ispecialize Hpm $$ Hw
  sl_step Hc
  sl_cases c
  · skip
    have hneg : P[F[k].2] < 0 := (gf_slt_ofInt0 hPt.1 (by omega)).1 c
    have hst : gfxStep e.i F[k] s = { s with failed := true } := by
      unfold gfxStep; rw [hsP, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]; simp [hneg]
    unfold jFailed
    sl_step Hc with HF
    all_goals try (rw [x18]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    rw [x9, addiw1 k (by omega), x14, slt_ofNat64 (by omega) (by omega), x20,
      show (if (!decide (k + 1 < F.length)) = true then (1073794980#64 : BitVec 64) else 1073794932#64) =
        (if k + 1 < F.length then 1073794932#64 else 1073794980#64) by
          by_cases hc : k + 1 < F.length <;> simp [hc]]
    sl_regs z hz
    rcarry hz
    iapply K $$ %z %⟨by unfold fxL; rret, by rw [x8]; bv_omega, x9, x14⟩ [HJ] [HF]
    · rw [hst]; iexact HJ
    · rw [hst, show BitVec.extractLsb' 0 8 1#64 = (1 : BitVec 8) from rfl]; simp only [if_true]; iexact HF
    · unfold gfxR; iframe H40 Hfx Hpm
  · skip
    have hnn : 0 ≤ P[F[k].2] := Int.not_lt.1 (fun h => c ((gf_slt_ofInt0 hPt.1 (by omega)).2 h))
    have hv : BitVec.ofInt 64 P[F[k].2] = BitVec.ofNat 64 P[F[k].2].toNat := by
      conv => lhs; rw [← Int.toNat_of_nonneg hnn]
      exact BitVec.ofInt_natCast 64 _
    have hat := hb _ (List.getElem_mem hk)
    have hst : gfxStep e.i F[k] s = (exec (patchTo F[k].1 P[F[k].2].toNat) e.i s).2 := by
      unfold gfxStep; rw [hsP, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
      simp [show ¬P[F[k].2] < 0 by omega]
    ihave ⟨Hw, Hfx⟩ := gf_code_rd _ rest fxP (2 * k) _ hw1 $$ Hfx
    sl_step Hc with Hw
    all_goals try (rw [x8]; bv_omega)
    ihave Hfx := Hfx $$ Hw
    rw [sext_ofNat (by omega)]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y2 hy2
    rcarry hy2
    iapply patch_bin (x := y2) (ws := s.buf) (fb := s.failed) (at_ := F[k].1) (t := P[F[k].2].toNat) x0 hat
      (by omega) (by rw [r10]; exact hj) r11 (by rw [r12, hv]) $$ Hc [HJ] [HF]
    · rw [r10]; iexact HJ
    · rw [r10]; iexact HF
    rw [r10, r1]
    iintro %y3 %hc HJ HF
    rcarry hc
    sl_step Hc with H40
    all_goals try (rw [x18]; bv_omega)
    sl_step Hc
    rw [addiw1 k (by omega)] at x9
    rw [x9, sext_ofNat (by omega), slt_ofNat64 (by omega) (by omega),
      show (if decide (k + 1 < F.length) = true then (1073794932#64 : BitVec 64) else 1073794980#64) =
        (if k + 1 < F.length then 1073794932#64 else 1073794980#64) by
          by_cases hc : k + 1 < F.length <;> simp [hc]]
    sl_regs z hz
    rcarry hz
    iapply K $$ %z %⟨by unfold fxL; rret, by rw [x8]; bv_omega, x9, by rw [r14]⟩ [HJ] [HF]
    · rw [hst, exec_patchTo]; iexact HJ
    · rw [hst, exec_patchTo]; iexact HF
    · unfold gfxR; iframe H40 Hfx Hpm


set_option maxHeartbeats 8000000 in
/-- The fixups loop at `apply_fixups+0x4c`, from the `k`-th fixup on. -/
theorem fx_loop {e : GEnv} {Φ : Byte → IP} {f : Nat → BitVec 64} {fxP pmP : Addr}
    {F : List (Nat × Nat)} {rest : List Byte} {P : List Int}
    (hF : ∀ e ∈ F, e.2 < P.length) (hP : ∀ v ∈ P, -2 ^ 31 ≤ v ∧ v < 2 ^ 28) (hPl : P.length < 2 ^ 28)
    (hFl : F.length < 2 ^ 28) (hfa : fxP.toNat % 16 = 0) (hpa : pmP.toNat % 16 = 0) :
    ∀ (m k : Nat) (x : Nat → BitVec 64) (s : JS), k + m + 1 = F.length → s.pcMap = P →
      s.buf.length < 2 ^ 28 → (∀ e ∈ F, e.1 < s.buf.length) →
      x 0 = 0 → x 18 = e.j → x 19 = pmP → x 8 = fxP + BitVec.ofNat 64 (8 * k) →
      x 9 = BitVec.ofNat 64 k → x 20 = 1#64 → x 14 = BitVec.ofNat 64 F.length →
      ⊢ textCode -∗ jBuf e.j s.buf -∗ jFailed e.j s.failed -∗ gfxR e.j fxP pmP F rest P -∗
        (∀ x', ⌜Clobbers x x' fxL⌝ -∗ jBuf e.j (exec (genFixups (F.drop k)) e.i s).2.buf -∗
          jFailed e.j (exec (genFixups (F.drop k)) e.i s).2.failed -∗ gfxR e.j fxP pmP F rest P -∗
          WP (AExpr.run ⟨&apply_fixups+0x7c#64, x', f⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&apply_fixups+0x4c#64, x, f⟩) {{ Φ }} := by
  intro m
  induction m with
  | zero =>
    intro k x s hk hsP hbl hb x0 x18 x19 x8 x9 x20 x14
    iintro #Hc HJ HF HR K
    iapply fx_step1 (e := e) (k := k) (s := s) hF hP hPl hFl hfa hpa (by omega) hsP hbl hb x0 x18 x19
      x8 x9 x20 x14 $$ Hc HJ HF HR
    iintro %x' ⟨%hc, -⟩ HJ HF HR
    rw [if_neg (by omega), gf_genFixups_drop F k (by omega), show k + 1 = F.length by omega, List.drop_length]
    simp only [genFixups, exec_pure]
    iapply K $$ %x' %hc HJ HF HR
  | succ m ih =>
    intro k x s hk hsP hbl hb x0 x18 x19 x8 x9 x20 x14
    iintro #Hc HJ HF HR K
    iapply fx_step1 (e := e) (k := k) (s := s) hF hP hPl hFl hfa hpa (by omega) hsP hbl hb x0 x18 x19
      x8 x9 x20 x14 $$ Hc HJ HF HR
    iintro %x' ⟨%hc, %x8', %x9', %x14'⟩ HJ HF HR
    rw [if_pos (by omega), gf_genFixups_drop F k (by omega)]
    have hkp := gfxStep_keep e.i F[k] s
    iapply ih (k + 1) x' (gfxStep e.i F[k] s) (by omega) (by rw [hkp.1, hsP]) (by rw [hkp.2]; exact hbl)
      (by rw [hkp.2]; exact hb) (by rw [hc 0 (by decide)]; exact x0) (by rw [hc 18 (by decide)]; exact x18)
      (by rw [hc 19 (by decide)]; exact x19) x8' x9' (by rw [hc 20 (by decide)]; exact x20) x14' $$ Hc HJ HF HR
    iintro %x'' %hc' HJ HF HR
    iapply K $$ %x'' %(Clobbers.trans hc hc') HJ HF HR

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
theorem w_applyFixups {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS}
    (hn : 6 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y)
    (hP : ∀ v ∈ s.pcMap, -2 ^ 31 ≤ v ∧ v < 2 ^ 28) (hPl : s.pcMap.length < 2 ^ 28)
    (hbl : s.buf.length < 2 ^ 28) (hfb : ∀ x ∈ s.fix, x.2 < s.pcMap.length ∧ x.1 < s.buf.length) :
    ⊢ GSpec e Φ n &apply_fixups#64 y f s (genFixups s.fix) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ HW K
  obtain ⟨b, fl, hce⟩ := gf_genFixups_eq s.fix e.i s
  ihave ⟨Hk, Hs, HG⟩ := (gW_split 6 hn hn').1 $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HF, HGd, HT, HV⟩, HX, Hfn, HM, HD, HB, %hTL⟩
  unfold jFix
  icases HX with ⟨%fxP, %cap, %rest, %hfl, Hp, Hn, Hcap, Hob⟩
  unfold jMaps jPcMap
  icases HM with ⟨⟨%pmP, Hpp, Hpm⟩, HLp⟩
  have hsp0 := hc.sp
  have hr0 := hc.r0
  have hr3 := hc.r3
  have hr10 := hc.r10
  rinit y
  have hj := e.hj
  sl_step Hc with Hn
  all_goals try ((try rfacts); bv_omega)
  rw [sext_ofNat (by omega)]
  sl_step Hc
  sl_cases c
  · have h0 : s.fix = [] := by
      have := (slt_ofNat64 (a := 0) (b := s.fix.length) (by omega) (by omega))
      simp at c this; rw [this] at c; exact List.eq_nil_of_length_eq_zero (by simpa using c)
    have e0 : (exec (genFixups s.fix) e.i s).2 = s := by rw [h0]; rfl
    rw [e0]
    sl_step Hc
    sl_regs z hz
    rcarry hz
    iapply K $$ %z %⟨by rret, trivial⟩
    iapply (gW_split 6 hn hn').2
    unfold gR jCore
    iframe Hk Hs Hos HS He HA HJ HF HGd HT HV Hfn HD HB
    isplitr [Hpp Hpm HLp]
    · unfold jFix; iexists fxP; iexists cap; iexists rest; iframe Hp Hcap Hob
      isplitr; · ipureintro; exact hfl
      iexact Hn
    · unfold jMaps jPcMap; isplitl [Hpp Hpm HLp]; · iframe HLp; iexists pmP; iframe Hpp Hpm
      ipureintro; exact hTL
  · have hne : s.fix ≠ [] := by
      intro h; apply c; rw [h]; decide
    have hl0 : 0 < s.fix.length := List.length_pos_iff.2 hne
    unfold oldBlk
    icases Hob with (⟨%h1, %h2⟩ | Hob)
    · exfalso
      have := congrArg List.length h2
      simp [codeBytes_length, fixWords_length] at this
      exact hne (List.eq_nil_of_length_eq_zero (by omega))
    unfold mblock
    icases Hob with ⟨%hm, Hm1, Hm2, Hfx⟩
    icases Hpm with ⟨%hq, Hq1, Hq2, Hpm⟩
    rw [show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl]
    ihave ⟨⟨%w0, F0⟩, Hk⟩ := slots_succ.1 $$ Hk
    ihave ⟨⟨%w1, F1⟩, Hk⟩ := slots_succ.1 $$ Hk
    ihave ⟨⟨%w2, F2⟩, Hk⟩ := slots_succ.1 $$ Hk
    ihave ⟨⟨%w3, F3⟩, Hk⟩ := slots_succ.1 $$ Hk
    ihave ⟨⟨%w4, F4⟩, Hk⟩ := slots_succ.1 $$ Hk
    ihave ⟨⟨%w5, F5⟩, -⟩ := slots_succ.1 $$ Hk
    sl_step Hc
    sl_step Hc with F4
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc with F3
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc with F2
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc with F1
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc with F0
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc with Hpp
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc with Hp
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc with F5
    all_goals try ((try rfacts); bv_omega)
    sl_steps Hc
    sl_regs z hz
    rcarry hz
    sl_step Hc
    iapply fx_loop (e := e) (F := s.fix) (P := s.pcMap) (rest := rest)
      (fun x hx => (hfb x hx).1) hP hPl hfl.2.2.1 hm.1 hq.1 (s.fix.length - 1) 0 z s
      (by omega) rfl hbl (fun x hx => (hfb x hx).2) hr0 r18 r19 (by rw [r8]; simp) (by rw [r9]; rfl) r20 r14
      $$ Hc HJ HF [Hn Hfx Hpm]
    · unfold gfxR; iframe Hn Hfx Hpm
    iintro %x' %hcl HJ HF ⟨Hn, Hfx, Hpm⟩
    simp only [List.drop_zero]
    rcarry hcl
    sl_step Hc with F5
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc with F4
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc with F3
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc with F2
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc with F1
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc with F0
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc
    sl_step Hc
    sl_regs z2 hz2
    rcarry hz2
    iapply K $$ %z2 %⟨by rret, trivial⟩
    rw [hce]
    iapply (gW_split 6 hn hn').2
    unfold gR jCore
    dsimp only
    iframe Hs Hos HS He HA HJ HF HGd HT HV Hfn HD HB
    isplitl [F0 F1 F2 F3 F4 F5]
    · rw [show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl]
      iapply slots_succ.2; isplitl [F0]; · iexists _; iexact F0
      iapply slots_succ.2; isplitl [F1]; · iexists _; iexact F1
      iapply slots_succ.2; isplitl [F2]; · iexists _; iexact F2
      iapply slots_succ.2; isplitl [F3]; · iexists _; iexact F3
      iapply slots_succ.2; isplitl [F4]; · iexists _; iexact F4
      iapply slots_succ.2; isplitl [F5]; · iexists _; iexact F5
      simp only [slots]; iempintro
    isplitr [Hpp Hq1 Hq2 Hpm HLp]
    · unfold jFix oldBlk mblock; iexists fxP; iexists cap; iexists rest; iframe Hp Hcap Hn
      isplitr; · ipureintro; exact hfl
      iright; iframe Hm1 Hm2 Hfx; ipureintro; exact hm
    · unfold jMaps jPcMap mblock; isplitl [Hpp Hq1 Hq2 Hpm HLp]; · iframe HLp; iexists pmP; iframe Hpp Hq1 Hq2 Hpm; ipureintro; exact hq
      ipureintro; exact hTL

end SafeJIT.Jit
