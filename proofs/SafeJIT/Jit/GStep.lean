import SafeJIT.Jit.GStub
import SafeJIT.Jit.GVKeep
import SafeJIT.Jit.GStepM
import SafeJIT.Jit.GStepS

/-! # `gen_step`: one iteration of the main loop of `jit_compile` -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- `pc_map` after `clearPcMap a n`. -/
def gClr : Nat → Nat → List Int → List Int
  | _, 0, P => P
  | a, n + 1, P => gClr (a + 1) n (P.set a (-1))

theorem gExec_clearPcMap (a n : Nat) (i : JIn) (s : JS) :
    exec (clearPcMap a n) i s = ((), { s with pcMap := gClr a n s.pcMap }) := by
  induction n generalizing a s with
  | zero => rfl
  | succ n ih => simp only [clearPcMap, exec_bind, exec_setPcMap, ih]; rfl

theorem gClr_length (a n : Nat) (P : List Int) : (gClr a n P).length = P.length := by
  induction n generalizing a P with
  | zero => rfl
  | succ n ih => simp [gClr, ih]

theorem gFixW_len_le {s : JS} (h : FixW s) : s.fix.length ≤ s.buf.length := by
  have hn : (s.fix.map Prod.fst).Nodup := h.2.1.imp (fun h => Nat.ne_of_lt h)
  have hs : s.fix.map Prod.fst ⊆ List.range s.buf.length := by
    intro a ha; simp only [List.mem_map] at ha; obtain ⟨f, hf, rfl⟩ := ha
    exact List.mem_range.2 (h.1 f hf)
  simpa using (List.subperm_of_subset hn hs).length_le

theorem gPreInsn_keep (pc : Nat) (i : JIn) (t : JS) :
    (preInsn pc i t).pcMap.length = t.pcMap.length ∧ (preInsn pc i t).deoptExit = t.deoptExit ∧
      (preInsn pc i t).epilogue = t.epilogue ∧ (preInsn pc i t).guards = [] := by
  unfold preInsn; dsimp only
  repeat' split
  all_goals simp [faState]

/-- What `genInsn` keeps of the state before it. -/
theorem gGenInsn_post (pc op : Nat) (d : Int) (i : JIn) (t : JS) (hw : FixW t) (hg : t.guards = []) :
    let r := (exec (genInsn pc op d) i t).2
    r.pcMap.length = t.pcMap.length ∧ r.deoptExit = t.deoptExit ∧ r.epilogue = t.epilogue ∧ StW r := by
  intro r
  have h0 : Pre (snap t (pc + 1)) t :=
    ⟨pfx_snap _ _ hw, by simp [snap, hg], by simp [hg], by simp [hg]⟩
  have h1 := triple_exec (genInsn_spec pc op d _ (by simp [snap]; omega)) i _ h0
  obtain ⟨⟨-, -, hL, hD, hE, -, hC, -⟩, -, -, hG⟩ := h1
  simp only [snap] at hL hD hE
  exact ⟨hL, hD, hE, hC.weak, hG⟩

theorem gGenStub_keep (pc : Nat) (i : JIn) (t : JS) (hw : StW t) :
    (exec (genStub pc) i t).2.pcMap = t.pcMap ∧ (exec (genStub pc) i t).2.deoptExit = t.deoptExit ∧
      (exec (genStub pc) i t).2.epilogue = t.epilogue ∧ StW (exec (genStub pc) i t).2 := by
  have := triple_exec (genStub_spec pc (snap0 t) rfl) i t (pre_snap0 t hw)
  simpa using this

/-- The result of `gen_step`: the number of bytecode bytes consumed. -/
def stepRes (k : {k : Nat // 0 < k}) (v : BitVec 64) : Prop := v = BitVec.ofNat 64 k.1

variable [G : EngineGS] [GDeps]

theorem gCode_upd0 (ws : List W) (b : Addr) (i : Nat) (hi : i < ws.length) :
    bytesAt b rwPerm (codeBytes ws) ⊢
      ptsN (b + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 ws[i] ∗
      (∀ w : W, ptsN (b + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 w -∗
        bytesAt b rwPerm (codeBytes (ws.set i w))) := by
  have := code_upd ws [] b i hi
  simp only [List.append_nil] at this
  exact this

/-- `pc_map` and `len`, opened. -/
theorem gW_pre {e : GEnv} {n : Nat} {sp : Addr} {s : JS} :
    gW e n sp s ⊢ ∃ p : Addr, ⌜p.toNat % 16 = 0 ∧ p.toNat + 4 * s.pcMap.length < 2 ^ 64⌝ ∗
      ptsN (e.j + 24#64) (.own 1) rwPerm 8 p ∗ bytesAt p rwPerm (codeBytes (s.pcMap.map (BitVec.ofInt 32))) ∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) ∗
      (∀ P : List Int, ⌜P.length = s.pcMap.length⌝ -∗ ptsN (e.j + 24#64) (.own 1) rwPerm 8 p -∗
        bytesAt p rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗
        ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
        gW e n sp { s with pcMap := P }) := by
  iintro HW
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore jPcMap mblock
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, ⟨%p, Hpp, ⟨%hm, M1, M2, Hb⟩⟩, HD, HB, %hTL⟩
  ihave ⟨Hlen, HJk⟩ := jBuf_len e.j _ $$ HJ
  iexists p
  isplitr
  · ipureintro; exact ⟨hm.1, by have := hm.2.2.1; omega⟩
  iframe Hpp Hb Hlen
  iintro %P %hP Hpp Hb Hlen
  ihave HJ := HJk $$ Hlen
  iapply gW_close
  unfold gR jCore jPcMap mblock
  iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HD HB
  isplitl [Hpp M1 M2 Hb]
  · iexists p
    rw [hP]
    iframe Hpp M1 M2 Hb
    ipureintro
    refine ⟨hm.1, hm.2.1, hm.2.2.1, ?_⟩
    rw [codeBytes_length]; simp [hP]
  · ipureintro; exact hTL

omit G in
theorem gSext16_neg (v : BitVec 16) : (BitVec.signExtend 64 v).slt 0#64 = true ↔ v.toInt < 0 := by
  rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_signExtend_of_le (by decide)]
  simp

omit G in
theorem gSext_add {a b : Nat} (h : a + b < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a) + BitVec.extractLsb' 0 32 (BitVec.ofNat 64 b)) =
      BitVec.ofNat 64 (a + b) := by
  rw [← sext_ofNat h]; congr 1; apply BitVec.eq_of_toNat_eq; simp

omit G in
theorem gClr_zero (a : Nat) (P : List Int) : gClr a 0 P = P := rfl

omit G in
theorem gSw_lw (a : Nat) :
    BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 a)) = BitVec.ofInt 32 (a : Int) := by
  rw [BitVec.ofInt_natCast]
  generalize BitVec.ofNat 32 a = v
  bv_decide

/-- `nguards`, to be cleared. -/
theorem gW_clrg {e : GEnv} {n : Nat} {sp : Addr} {s : JS} :
    gW e n sp s ⊢ ptsN (e.j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.guards.length) ∗
      (ptsN (e.j + 312#64) (.own 1) rwPerm 4 0 -∗ gW e n sp { s with guards := [] }) := by
  iintro HW
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore jGuards
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, ⟨%vs, %hg, Hg, Hn, Ht⟩, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  iframe Hn
  iintro Hn
  iapply gW_close
  unfold gR jCore jGuards
  iframe Hs Hos HS He HA HJ HFl HT HV HF HX HM HD HB
  isplitl [Hg Hn Ht]
  · iexists vs
    iframe Hg Hn Ht
    ipureintro; exact ⟨by simp, hg.2.1, by simp⟩
  · ipureintro; exact hTL


set_option maxHeartbeats 8000000 in
/-- The loop at `gen_step+0x274` storing `-1` into `pc_map[j+1..E]` (unreachable instructions). -/
theorem step_loopA {f : Nat → BitVec 64} {Φ : Byte → IP} (p : Addr) (E : Nat)
    (hp : p.toNat + 4 * E + 4 < 2 ^ 64) (hpa : p.toNat % 16 = 0) :
    ∀ (m j : Nat) (x : Nat → BitVec 64) (P : List Int), j + m + 1 = E → E < P.length →
      x 15 = p + BitVec.ofNat 64 (4 * j) → x 14 = p + BitVec.ofNat 64 (4 * E) →
      x 13 = 18446744073709551615#64 →
      ⊢ textCode -∗ bytesAt p rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗
        (∀ x', ⌜Clobbers x x' [15]⌝ -∗
          bytesAt p rwPerm (codeBytes ((gClr (j + 1) (m + 1) P).map (BitVec.ofInt 32))) -∗
          WP (AExpr.run ⟨&gen_step+0x280#64, x', f⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&gen_step+0x274#64, x, f⟩) {{ Φ }} := by
  intro m
  induction m with
  | zero =>
    intro j x P hj hP h15 h14 h13
    iintro #Hc HB K
    ihave ⟨Hw, HB⟩ := gCode_upd0 _ p (j + 1) (by simp; omega) $$ HB
    sl_step Hc with Hw
    all_goals try (rw [h15]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_cases c
    · exfalso; apply c; rw [h14]; simp [updX, h15]; rw [← hj]; bv_omega
    iapply K $$ %_ %(fun r hr => by simp at hr; simp [updX, hr])
    ispecialize HB $$ Hw
    rw [h13, show BitVec.extractLsb' 0 32 (18446744073709551615#64) = BitVec.ofInt 32 (-1) from rfl,
      ← List.map_set, show gClr (j + 1) (0 + 1) P = P.set (j + 1) (-1) from rfl]
    iexact HB
  | succ m ih =>
    intro j x P hj hP h15 h14 h13
    iintro #Hc HB K
    ihave ⟨Hw, HB⟩ := gCode_upd0 _ p (j + 1) (by simp; omega) $$ HB
    sl_step Hc with Hw
    all_goals try (rw [h15]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_cases c
    · ispecialize HB $$ Hw
      rw [h13, show BitVec.extractLsb' 0 32 (18446744073709551615#64) = BitVec.ofInt 32 (-1) from rfl,
        ← List.map_set, show gClr (j + 1) (m + 1 + 1) P = gClr (j + 1 + 1) (m + 1) (P.set (j + 1) (-1)) from rfl]
      iapply ih (j + 1) _ (P.set (j + 1) (-1)) (by omega) (by simp; omega)
        (by simp [updX, h15]; bv_omega) (by simp [updX, h14]) (by simp [updX, h13]) $$ Hc HB
      iintro %x' %hx' HB
      iapply K $$ %x' %(fun r hr => by simp at hr; rw [hx' r (by simp; exact hr)]; simp [updX, hr])
      iexact HB
    · exfalso; apply c; rw [h14]; simp [updX, h15]; bv_omega

set_option maxHeartbeats 8000000 in
/-- The loop at `gen_step+0x1c4` storing `-1` into `pc_map[j..E-1]`. -/
theorem step_loopB {f : Nat → BitVec 64} {Φ : Byte → IP} (p : Addr) (E : Nat)
    (hp : p.toNat + 4 * E < 2 ^ 64) (hpa : p.toNat % 16 = 0) (hE : E < 2 ^ 31) :
    ∀ (m j : Nat) (x : Nat → BitVec 64) (P : List Int), j + m + 1 = E → E ≤ P.length →
      x 15 = p + BitVec.ofNat 64 (4 * j) → x 11 = BitVec.ofNat 64 j → x 20 = BitVec.ofNat 64 E →
      x 14 = 18446744073709551615#64 →
      ⊢ textCode -∗ bytesAt p rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗
        (∀ x', ⌜Clobbers x x' [11, 15]⌝ -∗
          bytesAt p rwPerm (codeBytes ((gClr j (m + 1) P).map (BitVec.ofInt 32))) -∗
          WP (AExpr.run ⟨&gen_step+0x1d4#64, x', f⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&gen_step+0x1c4#64, x, f⟩) {{ Φ }} := by
  intro m
  induction m with
  | zero =>
    intro j x P hj hP h15 h11 h20 h14
    iintro #Hc HB K
    ihave ⟨Hw, HB⟩ := gCode_upd0 _ p j (by simp; omega) $$ HB
    sl_step Hc with Hw
    all_goals try (rw [h15]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_cases c
    · exfalso; revert c; simp [updX, h11, h20]; rw [gAddiw_p1 (by omega), slt_ofNat64 (by omega) (by omega)]
      simp; omega
    iapply K $$ %_ %(fun r hr => by simp at hr; simp [updX, hr.1, hr.2])
    ispecialize HB $$ Hw
    rw [h14, show BitVec.extractLsb' 0 32 (18446744073709551615#64) = BitVec.ofInt 32 (-1) from rfl,
      ← List.map_set, show gClr j (0 + 1) P = P.set j (-1) from rfl]
    iexact HB
  | succ m ih =>
    intro j x P hj hP h15 h11 h20 h14
    iintro #Hc HB K
    ihave ⟨Hw, HB⟩ := gCode_upd0 _ p j (by simp; omega) $$ HB
    sl_step Hc with Hw
    all_goals try (rw [h15]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_cases c
    · ispecialize HB $$ Hw
      rw [h14, show BitVec.extractLsb' 0 32 (18446744073709551615#64) = BitVec.ofInt 32 (-1) from rfl,
        ← List.map_set, show gClr j (m + 1 + 1) P = gClr (j + 1) (m + 1) (P.set j (-1)) from rfl]
      iapply ih (j + 1) _ (P.set j (-1)) (by omega) (by simp; omega)
        (by simp [updX, h15]; bv_omega) (by simp [updX, h11]; exact gAddiw_p1 (by omega))
        (by simp [updX, h20]) (by simp [updX, h14]) $$ Hc HB
      iintro %x' %hx' HB
      iapply K $$ %x' %(fun r hr => by
        simp at hr; rw [hx' r (by simp; exact hr)]; simp [updX, hr.1, hr.2])
      iexact HB
    · exfalso; apply c; simp [updX, h11, h20]; rw [gAddiw_p1 (by omega), slt_ofNat64 (by omega) (by omega)]
      simp; omega

/-- The registers `gen_step` may have changed before its final restores. -/
def stepT : List Nat :=
  [1, 2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31]

/-- The frame of `gen_step`: the ten saved registers (`s1`, `s3`, `s4` as `w7`, `w5`, `w4`). -/
abbrev stFr (y : Nat → BitVec 64) (w4 w5 w7 : BitVec 64) : IP :=
  iprop(ptsN (y 2 - 80#64) (.own 1) rwPerm 8 (y 24) ∗ ptsN (y 2 - 80#64 + 8#64) (.own 1) rwPerm 8 (y 23) ∗
    ptsN (y 2 - 80#64 + 16#64) (.own 1) rwPerm 8 (y 22) ∗ ptsN (y 2 - 80#64 + 24#64) (.own 1) rwPerm 8 (y 21) ∗
    ptsN (y 2 - 80#64 + 32#64) (.own 1) rwPerm 8 w4 ∗ ptsN (y 2 - 80#64 + 40#64) (.own 1) rwPerm 8 w5 ∗
    ptsN (y 2 - 80#64 + 48#64) (.own 1) rwPerm 8 (y 18) ∗ ptsN (y 2 - 80#64 + 56#64) (.own 1) rwPerm 8 w7 ∗
    ptsN (y 2 - 80#64 + 64#64) (.own 1) rwPerm 8 (y 8) ∗ ptsN (y 2 - 80#64 + 72#64) (.own 1) rwPerm 8 (y 1))

set_option maxHeartbeats 16000000 in
/-- The epilogue of `gen_step` at `+0x1e0` (`s1`, `s3`, `s4` already restored): return `s8`. -/
theorem step_ret {e : GEnv} {Φ : Byte → IP} {n : Nat} {f y x : Nat → BitVec 64} {t : JS} {k : Nat}
    {w4 w5 w7 : BitVec 64}
    (hn : 10 ≤ n) (hn' : n < 2 ^ 60) (hsp : (y 2).toNat % 16 = 0) (hT : Clobbers y x stepT)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (x2 : x 2 = y 2 - 80#64) (x24 : x 24 = BitVec.ofNat 64 k)
    (x9 : x 9 = y 9) (x19 : x 19 = y 19) (x20 : x 20 = y 20) :
    ⊢ gP e Φ -∗ gW e (n - 10) (y 2 - 80#64) t -∗ stFr y w4 w5 w7 -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧ y' 10 = BitVec.ofNat 64 k⌝ -∗ gW e n (y 2) t -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_step+0x1e0#64, x, f⟩) {{ Φ }} := by
  unfold gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ HW ⟨F0, F1, F2, F3, F4, F5, F6, F7, F8, F9⟩ K
  unfold stepT at hT
  have hclT := hT
  clear hT
  sl_step Hc with F9
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F8
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F6
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F3
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F2
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F1
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc
  sl_step Hc with F0
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc
  sl_regs z hz
  rcarry hz
  sl_step Hc
  rw [r1]
  iapply K $$ %z %⟨by rret, by rfacts⟩
  iapply (gW_push 10 (by omega) hn').2
  rw [show BitVec.ofNat 64 (8 * 10) = 80#64 from rfl]
  isplitl [F0 F1 F2 F3 F4 F5 F6 F7 F8 F9]
  · iapply (slots10_close (w0 := y 24) (w1 := y 23) (w2 := y 22) (w3 := y 21) (w4 := w4) (w5 := w5)
      (w6 := y 18) (w7 := w7) (w8 := y 8) (w9 := y 1))
    isplitl [F0]; · iapply ptsN_mv (by bv_omega) $$ F0
    isplitl [F1]; · iapply ptsN_mv (by bv_omega) $$ F1
    isplitl [F2]; · iapply ptsN_mv (by bv_omega) $$ F2
    isplitl [F3]; · iapply ptsN_mv (by bv_omega) $$ F3
    isplitl [F4]; · iapply ptsN_mv (by bv_omega) $$ F4
    isplitl [F5]; · iapply ptsN_mv (by bv_omega) $$ F5
    isplitl [F6]; · iapply ptsN_mv (by bv_omega) $$ F6
    isplitl [F7]; · iapply ptsN_mv (by bv_omega) $$ F7
    isplitl [F8]; · iapply ptsN_mv (by bv_omega) $$ F8
    iapply ptsN_mv (by bv_omega) $$ F9
  · iapply gW_congr (by rfacts <;> bv_omega) rfl $$ HW

set_option maxHeartbeats 16000000 in
/-- The epilogue of `gen_step` at `+0x1d4`: restore `s1`, `s3`, `s4` and return `s8`. -/
theorem step_ret1 {e : GEnv} {Φ : Byte → IP} {n : Nat} {f y x : Nat → BitVec 64} {t : JS} {k : Nat}
    (hn : 10 ≤ n) (hn' : n < 2 ^ 60) (hsp : (y 2).toNat % 16 = 0) (hT : Clobbers y x stepT)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (x2 : x 2 = y 2 - 80#64) (x24 : x 24 = BitVec.ofNat 64 k) :
    ⊢ gP e Φ -∗ gW e (n - 10) (y 2 - 80#64) t -∗ stFr y (y 20) (y 19) (y 9) -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧ y' 10 = BitVec.ofNat 64 k⌝ -∗ gW e n (y 2) t -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_step+0x1d4#64, x, f⟩) {{ Φ }} := by
  iintro #HP HW ⟨F0, F1, F2, F3, F4, F5, F6, F7, F8, F9⟩ K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  unfold stepT at hT
  have hclT := hT
  clear hT
  sl_step Hc with F7
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F5
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F4
  all_goals try ((try rfacts); bv_omega)
  sl_regs z hz
  rcarry hz
  iapply step_ret (y := y) (x := z) (k := k) (w4 := y 20) (w5 := y 19) (w7 := y 9) hn hn' hsp (by unfold stepT; rret)
    (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts)
    $$ [] HW [F0 F1 F2 F3 F4 F5 F6 F7 F8 F9] K
  · unfold gP; iframe Hc HR HΦ Hfi
  · unfold stFr; iframe F0 F1 F2 F3 F4 F5 F6 F7 F8 F9

set_option maxHeartbeats 16000000 in
/-- `gen_step+0x1a8` (after `gen_stub`): clear `pc_map[pc+1..pc+k-1]` and return `k`. -/
theorem step_end {e : GEnv} {Φ : Byte → IP} {n : Nat} {f y x : Nat → BitVec 64} {t : JS} {pc k : Nat}
    (hn : 10 ≤ n) (hn' : n < 2 ^ 60) (hsp : (y 2).toNat % 16 = 0) (hT : Clobbers y x stepT)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (x2 : x 2 = y 2 - 80#64) (x24 : x 24 = BitVec.ofNat 64 k)
    (x8 : x 8 = BitVec.ofNat 64 pc) (x9 : x 9 = e.j) (x18 : x 18 = BitVec.ofNat 64 (4 * pc))
    (x20 : x 20 = BitVec.ofNat 64 (pc + k))
    (hk : 1 ≤ k) (hpk : pc + k ≤ t.pcMap.length) (hk' : k < 2 ^ 20) (hpc : pc < 2 ^ 20) :
    ⊢ gP e Φ -∗ gW e (n - 10) (y 2 - 80#64) t -∗ stFr y (y 20) (y 19) (y 9) -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧ y' 10 = BitVec.ofNat 64 k⌝ -∗
        gW e n (y 2) (exec (clearPcMap (pc + 1) (k - 1)) e.i t).2 -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_step+0x1a8#64, x, f⟩) {{ Φ }} := by
  iintro #HP HW HF K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  rw [gExec_clearPcMap]
  dsimp only
  unfold stepT at hT
  have hclT := hT
  clear hT
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [x24, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, slt_ofNat64 (by omega) (by omega)]
  sl_cases c
  · have hk1 : k = 1 := by simp at c; omega
    subst hk1
    sl_regs z hz
    rcarry hz
    iapply step_ret1 (y := y) (x := z) (t := t) (k := 1) hn hn' hsp (by unfold stepT; rret)
      (by rfacts) (by rfacts) (by rfacts) (by rfacts) $$ [] HW HF
    · unfold gP; iframe Hc HR HΦ Hfi
    iintro %y' %hy' HW
    iapply K $$ %y' %hy'
    rw [show (1 - 1 : Nat) = 0 from rfl, gClr_zero]
    iexact HW
  have hk2 : 2 ≤ k := by simp at c; omega
  ihave ⟨%p, %⟨hpa, hpl⟩, Hpp, HB, Hl, HWk⟩ := gW_pre $$ HW
  sl_step Hc with Hpp
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  sl_steps Hc
  sl_regs z hz
  rcarry hz
  have hlp := step_loopB (f := f) (Φ := Φ) p (pc + k) (by omega) hpa (by omega) (k - 2) (pc + 1) z t.pcMap
    (by omega) hpk (by rfacts; bv_omega) (by rfacts; rw [gAddiw_p1 (by omega)]) (by rfacts) (by rfacts)
  iapply hlp $$ Hc HB
  iintro %z2 %hz2 HB
  clear hlp
  rcarry hz2
  ihave HW := HWk $$ %(gClr (pc + 1) (k - 2 + 1) t.pcMap) %(gClr_length _ _ _) Hpp HB Hl
  iapply step_ret1 (y := y) (x := z2) (k := k) hn hn' hsp (by unfold stepT; rret)
    (by rfacts) (by rfacts) (by rfacts) (by rfacts) $$ [] HW HF
  · unfold gP; iframe Hc HR HΦ Hfi
  iintro %y' %hy' HW
  iapply K $$ %y' %hy'
  rw [show k - 1 = k - 2 + 1 by omega]
  iexact HW

set_option maxHeartbeats 16000000 in
/-- `gen_step+0x19c`: `gen_stub`, then clear `pc_map[pc+1..pc+k-1]` and return `k`. -/
theorem step_stub {e : GEnv} {Φ : Byte → IP} {n : Nat} {f y x : Nat → BitVec 64} {t : JS} {pc k : Nat}
    (hn : 90 ≤ n) (hn' : n < 2 ^ 60) (hsp : (y 2).toNat % 16 = 0) (hT : Clobbers y x stepT)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (x2 : x 2 = y 2 - 80#64) (x24 : x 24 = BitVec.ofNat 64 k)
    (x8 : x 8 = BitVec.ofNat 64 pc) (x9 : x 9 = e.j) (x18 : x 18 = BitVec.ofNat 64 (4 * pc))
    (x20 : x 20 = BitVec.ofNat 64 (pc + k))
    (hk : 1 ≤ k) (hpk : pc + k ≤ t.pcMap.length) (hk' : k < 2 ^ 20) (hpc : pc < e.fi.fc.len)
    (hlen : e.fi.fc.len ≤ 65535)
    (hsw : StW t) (hl : t.buf.length + 130 < 2 ^ 28) (hde : t.deoptExit < 2 ^ 28)
    (hsb : e.i.fc.nlocals + t.spb + 8 < 2 ^ 20) :
    ⊢ gP e Φ -∗ gW e (n - 10) (y 2 - 80#64) t -∗ stFr y (y 20) (y 19) (y 9) -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧ y' 10 = BitVec.ofNat 64 k⌝ -∗
        gW e n (y 2) (exec (clearPcMap (pc + 1) (k - 1)) e.i (exec (genStub pc) e.i t).2).2 -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_step+0x19c#64, x, f⟩) {{ Φ }} := by
  iintro #HP HW HF K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  unfold stepT at hT
  have hclT := hT
  clear hT
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hp := w_stub (e := e) (Φ := Φ) (n := n - 10) (y := z) (f := f) (s := t) (pc := pc)
    (by omega) (by omega) ⟨by rfacts, by rfacts, by rfacts; bv_omega, by rfacts⟩ (by rfacts) hpc hsw.2
    (by omega) hde hsb
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts) rfl $$ HW
  iintro %y3 %⟨hcl3, -⟩ HW
  clear hp
  rcarry hcl3
  obtain ⟨s1, -, -, -⟩ := gGenStub_keep pc e.i t hsw
  iapply step_end (y := y) (x := y3) (k := k) (by omega) hn' hsp (by unfold stepT; rret)
    (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts)
    hk (by rw [s1]; exact hpk) hk' (by omega) $$ [] [HW] HF K
  · unfold gP; iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts) rfl $$ HW

open Std.Do in
omit G in
theorem triple_execI {α} {m : JM α} {P : JIn → JS → Prop} {Q : α → JIn → JS → Prop}
    (h : ⦃fun i s => ⌜P i s⌝⦄ m ⦃⇓ r i s => ⌜Q r i s⌝⦄) (i : JIn) (s : JS) (hs : P i s) :
    Q (exec m i s).1 i (exec m i s).2 := by
  have := h i s hs
  simpa [exec, Std.Do.wp, Std.Do.Triple] using this

omit G in
theorem gFlush_keep (m : Int) (i : JIn) (t : JS) (hw : StW t) :
    (exec (flushBelow m) i t).2.pcMap = t.pcMap ∧ (exec (flushBelow m) i t).2.deoptExit = t.deoptExit ∧
      (exec (flushBelow m) i t).2.epilogue = t.epilogue ∧ StW (exec (flushBelow m) i t).2 := by
  have := triple_exec (flushBelow_spec m (snap0 t)) i t (pre_snap0 t hw)
  simpa using this

/-- The `virt` byte, read. -/
theorem gW_virtR {e : GEnv} {n : Nat} {sp : Addr} {s : JS} :
    gW e n sp s ⊢ ptsN (e.j + 345#64) (.own 1) rwPerm 1 (if s.virt then 1 else 0) ∗
      (ptsN (e.j + 345#64) (.own 1) rwPerm 1 (if s.virt then 1 else 0) -∗ gW e n sp s) := by
  iintro HW
  ihave ⟨Hv, HK⟩ := gW_virt $$ HW
  iframe Hv
  iintro Hv
  ihave HW := HK $$ %s.virt Hv
  iexact HW

set_option maxHeartbeats 32000000 in
/-- `gen_step+0x190`: the flush before a merge point at the next pc, then `gen_stub` and the end. -/
theorem step_nx {e : GEnv} {Φ : Byte → IP} {n : Nat} {f y x : Nat → BitVec 64} {t : JS} {pc k : Nat}
    (hn : 90 ≤ n) (hn' : n < 2 ^ 60) (hsp : (y 2).toNat % 16 = 0) (hT : Clobbers y x stepT)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (x2 : x 2 = y 2 - 80#64) (x24 : x 24 = BitVec.ofNat 64 k)
    (x20 : x 20 = BitVec.ofNat 64 k) (x8 : x 8 = BitVec.ofNat 64 pc) (x9 : x 9 = e.j)
    (x18 : x 18 = BitVec.ofNat 64 (4 * pc)) (x22 : x 22 = e.fp)
    (hk : 1 ≤ k) (hpk : pc + k ≤ e.fi.fc.len) (hpc : pc < e.fi.fc.len) (hlen : e.fi.fc.len ≤ 65535)
    (hnl : e.fi.fc.nlocals ≤ 65535) (hms : e.fi.fc.maxStack ≤ 30001) (hti : e.i.tgts = e.fi.tgts)
    (hnd : pc + k < e.fi.fc.len →
      0 ≤ e.fi.fc.depthAt (pc + k) ∧ (e.fi.fc.depthAt (pc + k)).toNat ≤ e.fi.fc.maxStack)
    (hTL : TL e.i t) (hsw : StW t) (hpl : t.pcMap.length = e.fi.fc.len)
    (hl : t.buf.length + 400 < 2 ^ 28) (hde : t.deoptExit < 2 ^ 28)
    (hsb : e.i.fc.nlocals + t.spb + 8 < 2 ^ 20) :
    ⊢ gP e Φ -∗ gW e (n - 10) (y 2 - 80#64) t -∗ stFr y (y 20) (y 19) (y 9) -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧ y' 10 = BitVec.ofNat 64 k⌝ -∗
        gW e n (y 2) (exec (clearPcMap (pc + 1) (k - 1)) e.i (exec (genStub pc) e.i
          (if pc + k < e.i.fc.len ∧ e.i.tgts.getD (pc + k) 0 ≠ 0 then
            (exec (flushBelow (e.i.fc.depthAt (pc + k))) e.i t).2 else t)).2).2 -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_step+0x190#64, x, f⟩) {{ Φ }} := by
  iintro #HP HW HF K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  unfold stepT at hT
  have hclT := hT
  clear hT
  have hfc := e.hfc
  have hfp := e.hfp
  ihave %hwf := gRo_wf $$ Hfi
  ihave #Hlen := gRo_len $$ Hfi
  sl_step Hc with Hlen
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc
  sl_step Hc
  simp only [x20, x8]
  rw [gSext_add (by omega), sext_ofNat (by omega), slt_ofNat64 (by omega) (by omega)]
  sl_cases c
  · have hnx : k + pc < e.fi.fc.len := by simpa using c
    ihave ⟨Ht, Hts⟩ := gRo_tgts $$ Hfi
    ihave ⟨Htb, -⟩ := bytesQ_read _ (k + pc) e.fi.tgtP (by omega) $$ Hts
    sl_step Hc with Ht
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc
    sl_step Hc with Htb
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc
    sl_cases c2
    · have ht0 : e.i.tgts.getD (pc + k) 0 = 0 := by
        rw [hti, Nat.add_comm]; generalize e.fi.tgts.getD (k + pc) 0 = b at c2 ⊢; bv_omega
      rw [if_neg (by rw [ht0]; simp)]
      sl_regs z hz
      rcarry hz
      iapply step_stub (y := y) (x := z) (k := k) hn hn' hsp (by unfold stepT; rret)
        (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts)
        (by rfacts; rw [Nat.add_comm]) hk (by omega) (by omega) hpc hlen hsw (by omega) hde hsb
        $$ [] HW HF K
      unfold gP; iframe Hc HR HΦ Hfi
    have ht1 : e.i.tgts.getD (pc + k) 0 ≠ 0 := by
      rw [hti, Nat.add_comm]; generalize e.fi.tgts.getD (k + pc) 0 = b at c2 ⊢; bv_omega
    obtain ⟨hd0, hdm⟩ := hnd (by omega)
    ihave #⟨%⟨hdl, hdal⟩, Hdp, Hdep⟩ := gRo_dep $$ Hfi
    ihave Hd := gHalfs_elem e.fi.fc.depth (k + pc) e.fi.depthP (by omega) $$ Hdep
    sl_step Hc with Hdp
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hd
    all_goals try ((try rfacts); bv_omega)
    all_goals try ((try rfacts); rw [gShl1 (by omega)])
    sl_step Hc
    sl_regs z hz
    rcarry hz
    have hdep : e.fi.fc.depthAt (pc + k) = (e.fi.fc.depth[k + pc]).toInt := by
      rw [Nat.add_comm]; unfold Sep.FnCode.depthAt; simp [hnx, List.getD_eq_getElem?_getD, hdl]
    have hsx : BitVec.signExtend 64 e.fi.fc.depth[k + pc] =
        BitVec.ofNat 64 (e.fi.fc.depthAt (pc + k)).toNat := by
      rw [sext16_ofInt, ← hdep, ← BitVec.ofInt_natCast, Int.toNat_of_nonneg hd0]
    have hp := w_flushBelow (e := e) (Φ := Φ) (n := n - 10) (y := z) (f := f) (s := t)
      (d := (e.fi.fc.depthAt (pc + k)).toNat) (by omega) (by omega)
      ⟨by rfacts, by rfacts, by rfacts; bv_omega, by rfacts⟩ (by rfacts; exact hsx)
      (by rw [hTL.1, hfc]; exact hdm) (by rw [hfc]; omega) (by omega)
    unfold GSpec gP at hp
    iapply hp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts) rfl $$ HW
    iintro %y1 %⟨hcl, -⟩ HW
    clear hp
    rcarry hcl
    sl_step Hc
    rw [if_pos ⟨by rw [hfc]; omega, ht1⟩,
      show e.i.fc.depthAt (pc + k) = (((e.fi.fc.depthAt (pc + k)).toNat : Nat) : Int) by rw [hfc]; omega]
    obtain ⟨f1, f2, -, f4⟩ := gFlush_keep (((e.fi.fc.depthAt (pc + k)).toNat : Nat) : Int) e.i t hsw
    have fg := (flushBelow_grows (((e.fi.fc.depthAt (pc + k)).toNat : Nat) : Int) (by omega)).le e.i t
      (by rw [hfc]; exact hnl)
    have fs := triple_exec (SK.flushBelow_spec (σ := ⟨0, t.spb, t.spk, t.spa, t.virt⟩)
      (((e.fi.fc.depthAt (pc + k)).toNat : Nat) : Int)) e.i t ⟨Nat.zero_le _, rfl, rfl, rfl, rfl⟩
    sl_regs z2 hz2
    rcarry hz2
    iapply step_stub (y := y) (x := z2) (k := k) hn hn' hsp (by unfold stepT; rret)
      (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts)
      (by rfacts; rw [Nat.add_comm]) hk (by rw [f1]; omega) (by omega) hpc hlen f4 (by omega)
      (by rw [f2]; exact hde) (by rw [fs.2.1]; exact hsb)
      $$ [] HW HF K
    unfold gP; iframe Hc HR HΦ Hfi
  have hnx : ¬ (k + pc < e.fi.fc.len) := by simpa using c
  rw [if_neg (by rw [hfc]; omega)]
  sl_regs z hz
  rcarry hz
  iapply step_stub (y := y) (x := z) (k := k) hn hn' hsp (by unfold stepT; rret)
    (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts)
    (by rfacts; rw [Nat.add_comm]) hk (by omega) (by omega) hpc hlen hsw (by omega) hde hsb
    $$ [] HW HF K
  unfold gP; iframe Hc HR HΦ Hfi

set_option maxHeartbeats 32000000 in
/-- `gen_step+0x160`: `gen_insn`, the reset of the pending base (non-virtual ops), the flush
before a following merge point, `gen_stub` and the end of the step. -/
theorem step_tail {e : GEnv} {Φ : Byte → IP} {n : Nat} {f y x : Nat → BitVec 64} {u : JS} {pc op d : Nat}
    (hn : 90 ≤ n) (hn' : n < 2 ^ 60) (hsp : (y 2).toNat % 16 = 0) (hT : Clobbers y x stepT)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (x2 : x 2 = y 2 - 80#64)
    (x8 : x 8 = BitVec.ofNat 64 pc) (x9 : x 9 = e.j) (x18 : x 18 = BitVec.ofNat 64 (4 * pc))
    (x20 : x 20 = BitVec.ofNat 64 (opSize op)) (x21 : x 21 = BitVec.ofNat 64 op)
    (x22 : x 22 = e.fp) (x23 : x 23 = BitVec.ofNat 64 d)
    (hop : e.fi.fc.byte pc = op) (hpc : pc < e.fi.fc.len) (hi : e.fi.fc.InstWF pc d)
    (hdd : e.fi.fc.depthAt pc = d) (hwf : e.fi.fc.CodeWF)
    (hnl : e.fi.fc.nlocals ≤ 65535) (hms : e.fi.fc.maxStack ≤ 30001) (hlen : e.fi.fc.len ≤ 65535)
    (hcs : e.i.consts = e.fi.consts) (hti : e.i.tgts = e.fi.tgts) (hics : e.i.ics = e.fi.icsP)
    (hTL : TL e.i u) (hw : FixW u) (hg : u.guards = []) (hpl : u.pcMap.length = e.fi.fc.len)
    (hl : u.buf.length + 1000 < 2 ^ 28) (hde : u.deoptExit < 2 ^ 28) (hep : u.epilogue < 2 ^ 28)
    (hsb : u.spb ≤ d)
    (hnx : pc + opSize op + (exec (genInsn pc op d) e.i u).1 ≤ e.fi.fc.len) :
    ⊢ gP e Φ -∗ gW e (n - 10) (y 2 - 80#64) u -∗ stFr y (y 20) (y 19) (y 9) -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧
          y' 10 = BitVec.ofNat 64 (opSize op + (exec (genInsn pc op d) e.i u).1)⌝ -∗
        gW e n (y 2) (exec (clearPcMap (pc + 1) (opSize op + (exec (genInsn pc op d) e.i u).1 - 1)) e.i
          (exec (genStub pc) e.i (bodyS3 pc op d e.i u)).2).2 -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_step+0x160#64, x, f⟩) {{ Φ }} := by
  iintro #HP HW HF K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  unfold stepT at hT
  have hclT := hT
  clear hT
  have hfc := e.hfc
  have hT' := hTL
  unfold TL at hT'; rw [hfc] at hT'
  have hfl := gFixW_len_le hw
  have hb : e.i.fc.byte pc = op := by rw [hfc]; exact hop
  have hd' : e.i.fc.depthAt pc = (d : Int) := by rw [hfc, hdd]
  have hnd : ∀ s : JS, pc + opSize op + (exec (genInsn pc op d) e.i s).1 < e.fi.fc.len →
      0 ≤ e.fi.fc.depthAt (pc + opSize op + (exec (genInsn pc op d) e.i s).1) ∧
      (e.fi.fc.depthAt (pc + opSize op + (exec (genInsn pc op d) e.i s).1)).toNat ≤ e.fi.fc.maxStack := by
    intro s h
    have h0 := nx_depth (i := e.i) (pc := pc) (s := s) (by rw [hfc]; exact hwf) (by rw [hd']; omega)
      (by rw [hb, hd', hfc]; exact h)
    rw [hb, hd', hfc] at h0
    exact ⟨h0, depth_ms hwf h0⟩
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hp := w_insn (e := e) (Φ := Φ) (n := n - 10) (y := z) (f := f) (s := u) (pc := pc)
    (op := op) (d := d) (by omega) (by omega) ⟨by rfacts, by rfacts, by rfacts; bv_omega, by rfacts⟩
    (by rfacts) (by rfacts) (by rfacts) hop hpc hi hnl hms hcs hti hics hT'.1 hT'.2.2.1
    (by omega) (by omega) hep hw hg hpl
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts) rfl $$ HW
  iintro %y1 %⟨hcl, hr1⟩ HW
  clear hp
  rcarry hcl
  obtain ⟨g1, g2, -, g4⟩ := gGenInsn_post pc op (d : Int) e.i u hw hg
  have hi0 := hi
  unfold FnCode.InstWF at hi0
  simp only [hop] at hi0
  obtain ⟨hop45, -, -, hdm, -⟩ := hi0
  have hop' : op < 256 := by have : op < 45 := hop45; omega
  have hgr := (genInsn_grows pc op (d : Int) hop' (by simp; omega)).le e.i u (by rw [hfc]; exact hnl)
  have hTL1 := triple_execI (TL.genInsn_spec pc op (d : Int)) e.i u hTL
  have hsk := triple_exec (SK.genInsn_spec (σ := ⟨0, u.spb, u.spk, u.spa, u.virt⟩) pc op (d : Int)) e.i u
    ⟨⟨Nat.zero_le _, rfl, rfl, rfl, rfl⟩, rfl⟩
  have hspb : (exec (genInsn pc op (d : Int)) e.i u).2.spb = u.spb := hsk.2.1
  have hnd' := hnd u
  have hk1 : 1 ≤ opSize op := by unfold opSize; omega
  unfold bodyS3
  dsimp only
  generalize hr : exec (genInsn pc op (d : Int)) e.i u = r at hnx hr1 g1 g2 g4 hgr hTL1 hspb hnd' ⊢
  rw [show pc + opSize op + r.1 = pc + (opSize op + r.1) from Nat.add_assoc _ _ _] at hnd' ⊢
  have e20 : y1 20 = BitVec.ofNat 64 (opSize op) := by rfacts
  ihave ⟨Hv, HW⟩ := gW_virtR $$ HW
  sl_step Hc with Hv
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  sl_step Hc
  rw [e20, hr1, gSext_add (by omega)]
  sl_step Hc
  sl_step Hc
  sl_cases c
  · have hv : r.2.virt = true := by revert c; cases r.2.virt <;> simp
    ispecialize HW $$ Hv
    rw [show (if (!r.2.virt) = true then { r.2 with pb := INT_MAX } else r.2) = r.2 by simp [hv]]
    sl_regs z2 hz2
    rcarry hz2
    iapply step_nx (y := y) (x := z2) (k := opSize op + r.1) hn hn' hsp (by unfold stepT; rret)
      (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts)
      (by rfacts) (by omega) (by omega) hpc hlen hnl hms hti hnd' hTL1 g4 (by rw [g1, hpl]) (by omega)
      (by rw [g2]; exact hde) (by rw [hspb, hfc]; omega)
      $$ [] HW HF K
    unfold gP; iframe Hc HR HΦ Hfi
  have hv : r.2.virt = false := by revert c; cases r.2.virt <;> simp
  ispecialize HW $$ Hv
  rw [show (if (!r.2.virt) = true then { r.2 with pb := INT_MAX } else r.2) = { r.2 with pb := INT_MAX } by
    simp [hv]]
  ihave ⟨%-, Hp, HW⟩ := gW_pb $$ HW
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hp
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  rw [show (2147483647#32 : BitVec 32) = BitVec.ofNat 32 INT_MAX from rfl]
  ihave HW := HW $$ %INT_MAX %(by decide) Hp
  sl_regs z2 hz2
  rcarry hz2
  iapply step_nx (y := y) (x := z2) (k := opSize op + r.1) (t := { r.2 with pb := INT_MAX }) hn hn' hsp
    (by unfold stepT; rret)
    (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts)
    (by rfacts) (by omega) (by omega) hpc hlen hnl hms hti hnd' hTL1 g4 (by rw [← hpl, ← g1])
    (by show r.2.buf.length + 400 < 2 ^ 28; omega)
    (by show r.2.deoptExit < 2 ^ 28; rw [g2]; exact hde) (by show _ + r.2.spb + 8 < _; rw [hspb, hfc]; omega)
    $$ [] HW HF K
  unfold gP; iframe Hc HR HΦ Hfi


omit G in
theorem gGetD_set {α} (l : List α) (i j : Nat) (a d : α) :
    (l.set i a).getD j d = if i = j ∧ j < l.length then a else l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases hl : i < l.length
    · simp [hl]
    · simp [hl, List.getElem?_eq_none (Nat.le_of_not_lt hl)]
  · simp [h]

omit G in
/-- Every snapshot entry is an old one or a pending one, in pairs. -/
theorem snapL_pair (pk : List Nat) (pa : List (BitVec 64)) (pb : Nat) :
    ∀ (c k : Nat) (L : List Nat) (A : List (BitVec 64)), L.length = A.length → ∀ idx : Nat,
      ((snapL pk 0 pb k c L).getD idx 0 = L.getD idx 0 ∧ (snapL pa 0 pb k c A).getD idx 0 = A.getD idx 0) ∨
      ∃ j, (snapL pk 0 pb k c L).getD idx 0 = pk.getD j 0 ∧ (snapL pa 0 pb k c A).getD idx 0 = pa.getD j 0 := by
  intro c
  induction c with
  | zero => intro k L A _ idx; exact Or.inl ⟨rfl, rfl⟩
  | succ c ih =>
    intro k L A hLA idx
    simp only [snapL]
    rcases ih (k + 1) (L.set (k - pb) (pk.getD k 0)) (A.set (k - pb) (pa.getD k 0)) (by rw [List.length_set, List.length_set, hLA]) idx with ⟨h1, h2⟩ | h
    · rw [h1, h2, gGetD_set, gGetD_set, hLA]
      by_cases hi : k - pb = idx ∧ idx < A.length
      · rw [if_pos hi, if_pos hi]; exact Or.inr ⟨k, rfl, rfl⟩
      · rw [if_neg hi, if_neg hi]; exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr h

omit G in
theorem gGetD_lt {l : List Nat} (h : ∀ t ∈ l, t < 256) (j : Nat) : l.getD j 0 < 256 := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : l[j]? with
  | none => simp
  | some v => simp only [Option.getD_some]; exact h v (List.mem_of_getElem? hj)

omit G in
theorem snapOk_snapL {pb spb : Nat} {pk spk : List Nat} {pa spa : List (BitVec 64)} (k c : Nat)
    (h : vInv pb pk pa spb spk spa) :
    snapOk pb (snapL pk 0 pb k c spk) (snapL pa 0 pb k c spa) := by
  obtain ⟨-, -, h3, h4, h5, -, h7, h8, h9, h10⟩ := h
  have hLA : spk.length = spa.length := by omega
  refine ⟨h5, by rw [snapL_length, h3], by rw [snapL_length, h4], ?_, ?_⟩
  · intro t ht
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ht
    have e : (snapL pk 0 pb k c spk)[idx] = (snapL pk 0 pb k c spk).getD idx 0 := by
      simp [List.getD_eq_getElem?_getD, hidx]
    rw [e]
    rcases snapL_pair pk pa pb c k spk spa hLA idx with ⟨h1, -⟩ | ⟨j, h1, -⟩
    · rw [h1]; exact gGetD_lt h8 idx
    · rw [h1]; exact gGetD_lt h7 j
  · intro idx hl
    rcases snapL_pair pk pa pb c k spk spa hLA idx with ⟨h1, h2⟩ | ⟨j, h1, h2⟩
    · rw [h1] at hl; rw [h2]; exact h10 idx hl
    · rw [h1] at hl; rw [h2]; exact h9 j hl

omit G in
theorem gSext_sub {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a) - BitVec.extractLsb' 0 32 (BitVec.ofNat 64 b)) =
      BitVec.ofNat 64 (a - b) := by
  have e : BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a) - BitVec.extractLsb' 0 32 (BitVec.ofNat 64 b) =
      BitVec.ofNat 32 (a - b) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [e, sext_ofNat (by omega)]

omit G in
theorem gTr32 (a : Nat) : BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a) = BitVec.ofNat 32 a := by
  apply BitVec.eq_of_toNat_eq; simp <;> omega

/-- The state after the snapshot of `c` pending slots. -/
def snapS (c : Nat) (v : JS) : JS :=
  { v with spb := v.pb, spk := snapL v.pkind 0 v.pb v.pb c v.spk, spa := snapL v.parg 0 v.pb v.pb c v.spa }

set_option maxHeartbeats 16000000 in
/-- `gen_step+0x114`: the snapshot of `c` slots, skipped if `a` (the unclamped count) is `0`. -/
theorem snap_go {f : Nat → BitVec 64} {Φ : Byte → IP} (j ppk ppa : Addr) (pb c a : Nat) (pk : List Nat)
    (pa : List (BitVec 64)) (hj : j.toNat % 8 = 0) (hpa8 : ppa.toNat % 8 = 0) (hc : c ≤ 8)
    (hpbc : pb + c ≤ pk.length) (hpal : pa.length = pk.length) (hpb : pb < 2 ^ 31) (hk : ∀ t ∈ pk, t < 256)
    (ha : a < 2 ^ 31) (hac : a = 0 ↔ c = 0) (x : Nat → BitVec 64) (L : List Nat) (A : List (BitVec 64))
    (hL : L.length = 8) (hA : A.length = 8)
    (x15 : x 15 = BitVec.ofNat 64 a) (x16 : x 16 = BitVec.ofNat 64 c) (x17 : x 17 = BitVec.ofNat 64 pb)
    (x9 : x 9 = j) (x0 : x 0 = 0) :
    ⊢ textCode -∗ ptsN (j + 352#64) (.own 1) rwPerm 8 ppk -∗ ptsN (j + 360#64) (.own 1) rwPerm 8 ppa -∗
      bytesAt ppk rwPerm (pk.map (BitVec.ofNat 8)) -∗ bytesAt ppa rwPerm (wordsBytes pa) -∗
      bytesAt (j + 372#64) rwPerm (L.map (BitVec.ofNat 8)) -∗ bytesAt (j + 384#64) rwPerm (wordsBytes A) -∗
      (∀ x', ⌜Clobbers x x' [10, 11, 12, 13, 14, 15]⌝ -∗
        ptsN (j + 352#64) (.own 1) rwPerm 8 ppk -∗ ptsN (j + 360#64) (.own 1) rwPerm 8 ppa -∗
        bytesAt ppk rwPerm (pk.map (BitVec.ofNat 8)) -∗ bytesAt ppa rwPerm (wordsBytes pa) -∗
        bytesAt (j + 372#64) rwPerm ((snapL pk 0 pb pb c L).map (BitVec.ofNat 8)) -∗
        bytesAt (j + 384#64) rwPerm (wordsBytes (snapL pa 0 pb pb c A)) -∗
        WP (AExpr.run ⟨&gen_step+0x160#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_step+0x114#64, x, f⟩) {{ Φ }} := by
  iintro #Hc Hk1 Ha1 Hk Ha Sk Sa K
  rinit x
  sl_step Hc
  rw [x15]
  sl_cases c0
  · have hc0 : c = 0 := by
      apply hac.1; revert c0; rw [show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
        slt_ofNat64 (by omega) (by omega)]; simp
    subst hc0
    iapply K $$ %x %(fun _ _ => rfl) Hk1 Ha1 Hk Ha [Sk] [Sa]
    · rw [show snapL pk 0 pb pb 0 L = L from rfl]; iexact Sk
    · rw [show snapL pa 0 pb pb 0 A = A from rfl]; iexact Sa
  have hc0 : c ≠ 0 := by
    intro h; have := hac.2 h; subst this; simp at c0
  sl_step Hc with Ha1
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with Hk1
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  rcarry hz
  iapply snap_loop j ppk ppa pb c pk pa hj hpa8 hc hpbc hpal hpb hk (c - 1) 0 z L A (by omega) hL hA
    (by rfacts; try rfl) (by rfacts) (by rfacts) (by rfacts; rw [shl3_nat, Nat.add_zero]) (by rfacts; simp) (by rfacts)
    (by rfacts) $$ Hc Hk Ha Sk Sa
  iintro %x' %hx Hk Ha Sk Sa
  rw [Nat.add_zero, show c - 1 + 1 = c by omega]
  iapply K $$ %x' %(Clobbers.trans (Clobbers.mono hclT (by decide)) (Clobbers.mono hx (by decide)))
    Hk1 Ha1 Hk Ha Sk Sa


omit G in
theorem gTL_snapS {i : JIn} {v : JS} (c : Nat) (h : TL i v) : TL i (snapS c v) := by
  unfold TL snapS at *; simp only [snapL_length]; exact h

set_option maxHeartbeats 64000000 in
/-- `gen_step+0xfc` (after the flush): the snapshot, then `+0x160`. -/
theorem step_snap {e : GEnv} {Φ : Byte → IP} {n : Nat} {f y x : Nat → BitVec 64} {v : JS} {pc op d : Nat}
    (hn : 90 ≤ n) (hn' : n < 2 ^ 60) (hsp : (y 2).toNat % 16 = 0) (hT : Clobbers y x stepT)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (x2 : x 2 = y 2 - 80#64)
    (x8 : x 8 = BitVec.ofNat 64 pc) (x9 : x 9 = e.j) (x18 : x 18 = BitVec.ofNat 64 (4 * pc))
    (x19 : x 19 = BitVec.ofNat 64 d)
    (x20 : x 20 = BitVec.ofNat 64 (opSize op)) (x21 : x 21 = BitVec.ofNat 64 op)
    (x22 : x 22 = e.fp) (x23 : x 23 = BitVec.ofNat 64 d)
    (hop : e.fi.fc.byte pc = op) (hpc : pc < e.fi.fc.len) (hi : e.fi.fc.InstWF pc d)
    (hdd : e.fi.fc.depthAt pc = d) (hwf : e.fi.fc.CodeWF)
    (hnl : e.fi.fc.nlocals ≤ 65535) (hms : e.fi.fc.maxStack ≤ 30001) (hlen : e.fi.fc.len ≤ 65535)
    (hcs : e.i.consts = e.fi.consts) (hti : e.i.tgts = e.fi.tgts) (hics : e.i.ics = e.fi.icsP)
    (hw : FixW v) (hg : v.guards = []) (hpl : v.pcMap.length = e.fi.fc.len)
    (hl : v.buf.length + 1000 < 2 ^ 28) (hde : v.deoptExit < 2 ^ 28) (hep : v.epilogue < 2 ^ 28)
    (hpbd : v.pb ≤ d)
    (hnx : pc + opSize op + (exec (genInsn pc op d) e.i (snapS (min (d - v.pb) 8) v)).1 ≤ e.fi.fc.len) :
    ⊢ gP e Φ -∗ gW e (n - 10) (y 2 - 80#64) v -∗ stFr y (y 20) (y 19) (y 9) -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧
          y' 10 = BitVec.ofNat 64 (opSize op + (exec (genInsn pc op d) e.i (snapS (min (d - v.pb) 8) v)).1)⌝ -∗
        gW e n (y 2) (exec (clearPcMap (pc + 1)
            (opSize op + (exec (genInsn pc op d) e.i (snapS (min (d - v.pb) 8) v)).1 - 1)) e.i
          (exec (genStub pc) e.i (bodyS3 pc op d e.i (snapS (min (d - v.pb) 8) v))).2).2 -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_step+0xfc#64, x, f⟩) {{ Φ }} := by
  iintro #HP HW HF K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  unfold stepT at hT
  have hclT := hT
  clear hT
  have hfc := e.hfc
  have hj := e.hj
  have hdm : d ≤ e.fi.fc.maxStack := by
    have := depth_ms hwf (by rw [hdd]; omega); rw [hdd] at this; simpa using this
  ihave ⟨%hTL, HW⟩ := gW_tl $$ HW
  have hT' := hTL
  unfold TL at hT'; rw [hfc] at hT'
  ihave ⟨%ppk, %ppa, %⟨hpa8, hv, -⟩, Hpb, Hpk, Hpa, Hsb, Kb, Ab, Sk, Sa, HWk⟩ := gW_snapO $$ HW
  have hv' := hv
  obtain ⟨hv1, -, hv3, hv4, hv5, -, hv7, -, -, -⟩ := hv'
  have e17 : BitVec.signExtend 64 (BitVec.ofNat 32 v.pb) = BitVec.ofNat 64 v.pb := sext_ofNat (by omega)
  sl_step Hc with Hpb
  all_goals try ((try rfacts); bv_omega)
  rw [e17]
  sl_step Hc
  sl_step Hc
  rw [x19, gSext_sub hpbd (by omega)]
  sl_step Hc with Hsb
  all_goals try ((try rfacts); bv_omega)
  rw [gTr32]
  sl_step Hc
  sl_step Hc
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, slt_ofNat64 (by omega) (by omega)]
  sl_cases c1
  · have e8 : min (d - v.pb) 8 = 8 := by simp at c1; omega
    rw [e8] at hnx ⊢
    sl_step Hc
    sl_step Hc
    sl_regs z hz
    rcarry hz
    iapply snap_go e.j ppk ppa v.pb 8 (d - v.pb) v.pkind v.parg hj hpa8 (Nat.le_refl _)
      (by rw [hT'.2.2.2.1]; omega) hv1 (by omega) hv7 (by omega) (by simp at c1; omega) z v.spk v.spa hv3 hv4
      (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) $$ Hc Hpk Hpa Kb Ab Sk Sa
    iintro %x' %hx Hpk Hpa Kb Ab Sk Sa
    ihave HW := HWk $$ %v.pb %(snapL v.pkind 0 v.pb v.pb 8 v.spk) %(snapL v.parg 0 v.pb v.pb 8 v.spa)
      %(snapOk_snapL _ _ hv) Hpb Hpk Hpa Hsb Kb Ab Sk Sa
    rcarry hx
    ihave HW : gW e (n - 10) (y 2 - 80#64) (snapS 8 v) $$ [HW]
    · unfold snapS; iexact HW
    iapply step_tail (y := y) (x := x') (u := snapS 8 v) hn hn' hsp (by unfold stepT; rret)
      (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts)
      (by rfacts) (by rfacts) hop hpc hi hdd hwf hnl hms hlen hcs hti hics (gTL_snapS 8 hTL) hw hg hpl hl hde
      hep hpbd hnx $$ [] HW HF K
    unfold gP; iframe Hc HR HΦ Hfi
  have e8 : min (d - v.pb) 8 = d - v.pb := by simp at c1; omega
  rw [e8] at hnx ⊢
  sl_regs z hz
  rcarry hz
  iapply snap_go e.j ppk ppa v.pb (d - v.pb) (d - v.pb) v.pkind v.parg hj hpa8 (by simp at c1; omega)
    (by rw [hT'.2.2.2.1]; omega) hv1 (by omega) hv7 (by omega) Iff.rfl z v.spk v.spa hv3 hv4
    (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) $$ Hc Hpk Hpa Kb Ab Sk Sa
  iintro %x' %hx Hpk Hpa Kb Ab Sk Sa
  ihave HW := HWk $$ %v.pb %(snapL v.pkind 0 v.pb v.pb (d - v.pb) v.spk)
    %(snapL v.parg 0 v.pb v.pb (d - v.pb) v.spa) %(snapOk_snapL _ _ hv) Hpb Hpk Hpa Hsb Kb Ab Sk Sa
  rcarry hx
  ihave HW : gW e (n - 10) (y 2 - 80#64) (snapS (d - v.pb) v) $$ [HW]
  · unfold snapS; iexact HW
  iapply step_tail (y := y) (x := x') (u := snapS (d - v.pb) v) hn hn' hsp (by unfold stepT; rret)
    (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts)
    (by rfacts) (by rfacts) hop hpc hi hdd hwf hnl hms hlen hcs hti hics (gTL_snapS _ hTL) hw hg hpl hl hde
    hep hpbd hnx $$ [] HW HF K
  unfold gP; iframe Hc HR HΦ Hfi


/-- The state after the flush below `m`. -/
def flSt (i : JIn) (m : Nat) (w : JS) : JS := (exec (flushBelow (m : Int)) i w).2

omit G in
theorem vkF_ge {i : JIn} {sty : List Nat} {pc op : Nat} {d : Int} (hd : 0 ≤ d) : -1 ≤ vkF i sty pc op d := by
  unfold vkF; repeat' split
  all_goals omega

omit G in
/-- `bodyHd` as the binary does it. -/
theorem bodyHd_eq (pc op d : Nat) (i : JIn) (t : JS) (hk : keepC (vkF i t.stype pc op d) ≤ d) :
    (exec (bodyHd pc op d) i t).2 =
      snapS (min (d - (flSt i (d - (keepC (vkF i t.stype pc op d)).toNat)
          { t with virt := decide (0 ≤ vkF i t.stype pc op d) }).pb) 8)
        (flSt i (d - (keepC (vkF i t.stype pc op d)).toNat) { t with virt := decide (0 ≤ vkF i t.stype pc op d) }) := by
  have e := exec_virtKeep pc op d i t
  have e1 := exec_virtKeep_fst pc op d i t
  have hk0 := St.keepC_nonneg (vkF i t.stype pc op d)
  simp only [bodyHd, exec_bind, exec_get, exec_modify, exec_snapN]
  generalize exec (virtKeep pc op d) i t = K at e e1
  obtain ⟨k, K⟩ := K
  dsimp only at e e1 ⊢
  subst e e1
  have hsub : ∀ a : Int, 0 ≤ a → a ≤ d → (d : Int) - a = ((d - a.toNat : Nat) : Int) := by
    intro a h1 h2; omega
  rw [hsub _ hk0 hk]
  unfold flSt snapS
  generalize exec (flushBelow _) i _ = R
  obtain ⟨u, R⟩ := R
  dsimp only
  rw [show min ((d : Int) - R.pb).toNat NPOOL = min (d - R.pb) 8 by simp only [NPOOL]; omega]

omit G in
theorem gSlt6 (k : Int) (h1 : -1 ≤ k) (h2 : k < 2 ^ 31) : (6#64 : BitVec 64).slt (BitVec.ofInt 64 k) = decide (6 < k) := by
  rcases (by omega : k = -1 ∨ 0 ≤ k) with h | h
  · subst h; decide
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [BitVec.ofInt_natCast, show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl,
      slt_ofNat64 (by omega) (by omega)]
    simp only [decide_eq_decide]; constructor <;> intro <;> omega

set_option maxHeartbeats 16000000 in
/-- `gen_step+0xf0`: `flush_below(d - kc)`, then the snapshot. -/
theorem step_fl {e : GEnv} {Φ : Byte → IP} {n : Nat} {f y x : Nat → BitVec 64} {w : JS} {pc op d kc : Nat}
    (hn : 90 ≤ n) (hn' : n < 2 ^ 60) (hsp : (y 2).toNat % 16 = 0) (hT : Clobbers y x stepT)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (x2 : x 2 = y 2 - 80#64)
    (x8 : x 8 = BitVec.ofNat 64 pc) (x9 : x 9 = e.j) (x18 : x 18 = BitVec.ofNat 64 (4 * pc))
    (x19 : x 19 = BitVec.ofNat 64 d) (x11 : x 11 = BitVec.ofNat 64 kc)
    (x20 : x 20 = BitVec.ofNat 64 (opSize op)) (x21 : x 21 = BitVec.ofNat 64 op)
    (x22 : x 22 = e.fp) (x23 : x 23 = BitVec.ofNat 64 d)
    (hop : e.fi.fc.byte pc = op) (hpc : pc < e.fi.fc.len) (hi : e.fi.fc.InstWF pc d)
    (hdd : e.fi.fc.depthAt pc = d) (hwf : e.fi.fc.CodeWF)
    (hnl : e.fi.fc.nlocals ≤ 65535) (hms : e.fi.fc.maxStack ≤ 30001) (hlen : e.fi.fc.len ≤ 65535)
    (hcs : e.i.consts = e.fi.consts) (hti : e.i.tgts = e.fi.tgts) (hics : e.i.ics = e.fi.icsP)
    (hw : StW w) (hg : w.guards = []) (hpl : w.pcMap.length = e.fi.fc.len)
    (hl : w.buf.length + 1300 < 2 ^ 28) (hde : w.deoptExit < 2 ^ 28) (hep : w.epilogue < 2 ^ 28)
    (hpbd : w.pb ≤ d) (hkc : kc ≤ d)
    (hnx : pc + opSize op + (exec (genInsn pc op d) e.i
      (snapS (min (d - (flSt e.i (d - kc) w).pb) 8) (flSt e.i (d - kc) w))).1 ≤ e.fi.fc.len) :
    ⊢ gP e Φ -∗ gW e (n - 10) (y 2 - 80#64) w -∗ stFr y (y 20) (y 19) (y 9) -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧
          y' 10 = BitVec.ofNat 64 (opSize op + (exec (genInsn pc op d) e.i
            (snapS (min (d - (flSt e.i (d - kc) w).pb) 8) (flSt e.i (d - kc) w))).1)⌝ -∗
        gW e n (y 2) (exec (clearPcMap (pc + 1)
            (opSize op + (exec (genInsn pc op d) e.i
              (snapS (min (d - (flSt e.i (d - kc) w).pb) 8) (flSt e.i (d - kc) w))).1 - 1)) e.i
          (exec (genStub pc) e.i (bodyS3 pc op d e.i
            (snapS (min (d - (flSt e.i (d - kc) w).pb) 8) (flSt e.i (d - kc) w)))).2).2 -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_step+0xf0#64, x, f⟩) {{ Φ }} := by
  iintro #HP HW HF K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  unfold stepT at hT
  have hclT := hT
  clear hT
  have hfc := e.hfc
  have hdm : d ≤ e.fi.fc.maxStack := by
    have := depth_ms hwf (by rw [hdd]; omega); rw [hdd] at this; simpa using this
  ihave ⟨%hTL, HW⟩ := gW_tl $$ HW
  sl_step Hc
  rw [x19, x11, gSext_sub hkc (by omega)]
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hp := w_flushBelow (e := e) (Φ := Φ) (n := n - 10) (y := z) (f := f) (s := w) (d := d - kc)
    (by omega) (by omega) ⟨by rfacts, by rfacts, by rfacts; bv_omega, by rfacts⟩ (by rfacts)
    (by rw [hTL.1, hfc]; omega) (by rw [hfc]; omega) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  clear hp
  rcarry hcl
  obtain ⟨f1, f2, f3, f4⟩ := gFlush_keep ((d - kc : Nat) : Int) e.i w hw
  have fg := (flushBelow_grows ((d - kc : Nat) : Int) (by omega)).le e.i w (by rw [hfc]; omega)
  have fx := exec_flushBelow e.i ((d - kc : Nat) : Int) w (fun _ => by rw [hfc]; omega)
  ihave HW : gW e (n - 10) (y 2 - 80#64) (flSt e.i (d - kc) w) $$ [HW]
  · unfold flSt; iexact HW
  iapply step_snap (y := y) (x := y1) (v := flSt e.i (d - kc) w) hn hn' hsp (by unfold stepT; rret)
    (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts)
    (by rfacts) (by rfacts) (by rfacts) hop hpc hi hdd hwf hnl hms hlen hcs hti hics f4.1
    (by unfold flSt; rw [fx]; exact hg) (by unfold flSt; rw [f1]; exact hpl) (by unfold flSt; omega)
    (by unfold flSt; rw [f2]; exact hde) (by unfold flSt; rw [f3]; exact hep)
    (by unfold flSt; rw [fx]; dsimp only; split <;> omega) hnx $$ [] HW HF K
  unfold gP; iframe Hc HR HΦ Hfi


omit G in
theorem gVirtB (k : Int) (h1 : -1 ≤ k) (h2 : k < 2 ^ 31) :
    BitVec.extractLsb' 0 8 (BitVec.signExtend 64
      (BitVec.extractLsb' 0 32 (BitVec.ofInt 64 k ^^^ 18446744073709551615#64) >>> 31#5)) =
      (if decide (0 ≤ k) = true then 1 else 0 : BitVec 8) := by
  rcases (by omega : k = -1 ∨ 0 ≤ k) with h | h
  · subst h; decide
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp only [BitVec.ofInt_natCast, h, decide_true, if_true]
    have hb : BitVec.ofNat 64 m < 2147483648#64 := by
      rw [BitVec.lt_def]; simp; omega
    generalize BitVec.ofNat 64 m = b at hb
    bv_decide

omit G in
theorem gClampLo (k : Int) (h1 : -1 ≤ k) (h2 : k ≤ 6) :
    BitVec.ofInt 64 k &&& (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofInt 64 k)) ^^^
      18446744073709551615#64).sshiftRight 63 = BitVec.ofNat 64 (keepC k).toNat := by
  rcases (by omega : k = -1 ∨ 0 ≤ k) with h | h
  · subst h; rw [keepC_neg (by omega)]; decide
  · rw [keepC_of h h2]
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp only [BitVec.ofInt_natCast, Int.toNat_natCast]
    have hb : BitVec.ofNat 64 m < 7#64 := by
      rw [BitVec.lt_def]; simp; omega
    generalize BitVec.ofNat 64 m = b at hb
    bv_decide

omit G in
theorem keepC_of6 (k : Int) (h : 6 < k) : (keepC k).toNat = 6 := by
  unfold keepC; simp only [NPOOL]; repeat' split
  all_goals omega

set_option maxHeartbeats 32000000 in
/-- `gen_step+0xac`: the `pc_map` store, `virt_keep`, the `virt` flag, and the clamp of `keep`. -/
theorem step_mid {e : GEnv} {Φ : Byte → IP} {n : Nat} {f y x : Nat → BitVec 64} {t u : JS}
    {pc op d : Nat} {p : BitVec 64}
    (hn : 90 ≤ n) (hn' : n < 2 ^ 60) (hsp : (y 2).toNat % 16 = 0) (hT : Clobbers y x stepT)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (x2 : x 2 = y 2 - 80#64)
    (x8 : x 8 = BitVec.ofNat 64 pc) (x9 : x 9 = e.j) (x18 : x 18 = BitVec.ofNat 64 (4 * pc))
    (x19 : x 19 = BitVec.ofNat 64 d) (x15 : x 15 = p + BitVec.ofNat 64 (4 * pc))
    (x20 : x 20 = BitVec.ofNat 64 (opSize op)) (x21 : x 21 = BitVec.ofNat 64 op)
    (x22 : x 22 = e.fp) (x23 : x 23 = BitVec.ofNat 64 d)
    (hpa : p.toNat % 16 = 0) (hpp : p.toNat + 4 * t.pcMap.length < 2 ^ 64)
    (hop : e.fi.fc.byte pc = op) (hpc : pc < e.fi.fc.len) (hi : e.fi.fc.InstWF pc d)
    (hdd : e.fi.fc.depthAt pc = d) (hwf : e.fi.fc.CodeWF)
    (hnl : e.fi.fc.nlocals ≤ 65535) (hms : e.fi.fc.maxStack ≤ 30001) (hlen : e.fi.fc.len ≤ 65535)
    (hcs : e.i.consts = e.fi.consts) (hti : e.i.tgts = e.fi.tgts) (hics : e.i.ics = e.fi.icsP)
    (hu : u = { t with pcMap := t.pcMap.set pc t.buf.length })
    (hTL : TL e.i u) (hw : FixW u) (hg : u.guards = []) (hpl : u.pcMap.length = e.fi.fc.len)
    (hl : u.buf.length + 1300 < 2 ^ 28) (hde : u.deoptExit < 2 ^ 28) (hep : u.epilogue < 2 ^ 28)
    (hpbd : u.pb ≤ d)
    (hnx : pc + opSize op + (exec (genBody pc op d) e.i u).1 ≤ e.fi.fc.len) :
    ⊢ gP e Φ -∗
      ptsN (e.j + 24#64) (.own 1) rwPerm 8 p -∗ bytesAt p rwPerm (codeBytes (t.pcMap.map (BitVec.ofInt 32))) -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t.buf.length) -∗
      (∀ P : List Int, ⌜P.length = t.pcMap.length⌝ -∗ ptsN (e.j + 24#64) (.own 1) rwPerm 8 p -∗
        bytesAt p rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗
        ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t.buf.length) -∗
        gW e (n - 10) (y 2 - 80#64) { t with pcMap := P }) -∗
      stFr y (y 20) (y 19) (y 9) -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧
          y' 10 = BitVec.ofNat 64 (opSize op + (exec (genBody pc op d) e.i u).1)⌝ -∗
        gW e n (y 2) (exec (clearPcMap (pc + 1) (opSize op + (exec (genBody pc op d) e.i u).1 - 1))
          e.i (exec (genBody pc op d) e.i u).2).2 -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_step+0xac#64, x, f⟩) {{ Φ }} := by
  iintro #HP Hpp HB Hl HWk HF K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  unfold stepT at hT
  have hclT := hT
  clear hT
  have hfc := e.hfc
  have hdm : d ≤ e.fi.fc.maxStack := by
    have := depth_ms hwf (by rw [hdd]; omega); rw [hdd] at this; simpa using this
  have hpl' : pc < t.pcMap.length := by
    have : u.pcMap.length = t.pcMap.length := by rw [hu]; simp
    omega
  have hbl : u.buf = t.buf := by subst hu; rfl
  ihave ⟨Hw, HB⟩ := gCode_upd0 _ p pc (by simp; omega) $$ HB
  sl_step Hc with Hl
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hw
  all_goals try ((try rfacts); bv_omega)
  ihave HB : bytesAt p rwPerm (codeBytes ((t.pcMap.set pc (t.buf.length : Int)).map (BitVec.ofInt 32)))
    $$ [HB Hw]
  · rw [List.map_set, ← gSw_lw]; iapply HB $$ Hw
  ihave HW := HWk $$ %(t.pcMap.set pc (t.buf.length : Int)) %(by simp) Hpp HB Hl
  rw [← hu]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hi0 := hi
  unfold FnCode.InstWF at hi0
  simp only [hop] at hi0
  obtain ⟨hop45, -⟩ := hi0
  obtain ⟨hjif, hbin⟩ := instWF_pops hi
  rw [hop] at hjif hbin
  have hTL' := hTL
  unfold TL at hTL'; rw [hfc] at hTL'
  have hp := w_vkeep (e := e) (Φ := Φ) (n := n - 10) (y := z) (f := f) (s := u) (pc := pc) (op := op)
    (d := d) ⟨by rfacts, by rfacts, by rfacts; bv_omega, by rfacts⟩ (by rfacts) (by rfacts) (by rfacts)
    hop hpc (by omega) hop45 hjif (by simp only [hTL'.1]; omega) (by omega) hti
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts) rfl $$ HW
  iintro %y1 %⟨hcl, hr⟩ HW
  clear hp
  rcarry hcl
  rw [exec_virtKeep] at *
  rw [exec_virtKeep_fst] at hr
  have hk := keepC_le_d (i := e.i) (sty := u.stype) (pc := pc) hjif hbin
  have hk0 := St.keepC_nonneg (vkF e.i u.stype pc op d)
  have hk6 := keepC_le (vkF e.i u.stype pc op d)
  have hkg := vkF_ge (i := e.i) (sty := u.stype) (pc := pc) (op := op) (d := (d : Int)) (by omega)
  rw [genBody_split, bodyHd_eq pc op d e.i u hk] at hnx ⊢
  dsimp only at hnx ⊢
  have hkd := vkF_le (i := e.i) (sty := u.stype) (pc := pc) hjif hbin
  generalize vkF e.i u.stype pc op ↑d = k at *
  ihave ⟨Hv, HVk⟩ := gW_virt $$ HW
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hv
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  rw [hr, gVirtB k hkg (by omega)]
  ihave HW := HVk $$ %(decide (0 ≤ k)) Hv
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [hr, gSlt6 k hkg (by omega)]
  sl_cases c
  · sl_step Hc
    sl_step Hc
    sl_regs z2 hz2
    rcarry hz2
    iapply step_fl (y := y) (x := z2) (w := { u with virt := decide (0 ≤ k) }) (kc := (keepC k).toNat) hn hn' hsp
      (by unfold stepT; rret) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts)
      (by rfacts) (by rfacts; rw [keepC_of6 k (by simpa using c)]) (by rfacts) (by rfacts) (by rfacts) (by rfacts)
      hop hpc hi hdd hwf hnl hms hlen hcs hti hics ⟨hw, by intro g hg'; simp [hg] at hg'⟩ hg hpl hl hde hep
      hpbd (by omega) hnx $$ [] HW HF K
    unfold gP; iframe Hc HR HΦ Hfi
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs z2 hz2
    rcarry hz2
    have X11 : z2 11 = BitVec.ofNat 64 (keepC k).toNat := by
      rfacts
      exact gClampLo k hkg (by simpa using c)
    iapply step_fl (y := y) (x := z2) (w := { u with virt := decide (0 ≤ k) }) (kc := (keepC k).toNat) hn hn' hsp
      (by unfold stepT; rret) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts)
      (by rfacts) X11 (by rfacts) (by rfacts) (by rfacts) (by rfacts)
      hop hpc hi hdd hwf hnl hms hlen hcs hti hics ⟨hw, by intro g hg'; simp [hg] at hg'⟩ hg hpl hl hde hep
      hpbd (by omega) hnx $$ [] HW HF K
    unfold gP; iframe Hc HR HΦ Hfi



/-- `gW_pre`, together with `nguards` and the pending base (all kept open across the prologue). -/
theorem gW_pre3 {e : GEnv} {n : Nat} {sp : Addr} {s : JS} :
    gW e n sp s ⊢ ∃ p : Addr, ⌜p.toNat % 16 = 0 ∧ p.toNat + 4 * s.pcMap.length < 2 ^ 64 ∧ s.pb < 2 ^ 31⌝ ∗
      ptsN (e.j + 24#64) (.own 1) rwPerm 8 p ∗ bytesAt p rwPerm (codeBytes (s.pcMap.map (BitVec.ofInt 32))) ∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) ∗
      ptsN (e.j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.guards.length) ∗
      ptsN (e.j + 348#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.pb) ∗
      (∀ (g : List Nat) (pb' : Nat), ⌜(g = [] ∨ g = s.guards) ∧ pb' < 2 ^ 31⌝ -∗
        ptsN (e.j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 g.length) -∗
        ptsN (e.j + 348#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 pb') -∗
        ∀ P : List Int, ⌜P.length = s.pcMap.length⌝ -∗ ptsN (e.j + 24#64) (.own 1) rwPerm 8 p -∗
        bytesAt p rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗
        ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
        gW e n sp { s with pcMap := P, guards := g, pb := pb' }) := by
  iintro HW
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore jPcMap mblock jGuards
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, ⟨%vs, %hg, Hg, Hn, Ht⟩, HT, HV⟩, HF, HX,
    ⟨%p, Hpp, ⟨%hm, M1, M2, Hb⟩⟩, HD, HB, %hTL⟩
  ihave ⟨Hlen, HJk⟩ := jBuf_len e.j _ $$ HJ
  ihave ⟨%hpb, Hp, HVk⟩ := jVirt_pb e.j $$ HV
  iexists p
  isplitr
  · ipureintro; exact ⟨hm.1, by have := hm.2.2.1; omega, hpb⟩
  iframe Hpp Hb Hlen Hn Hp
  iintro %g %pb' %⟨hgg, hpb'⟩ Hn Hp %P %hP Hpp Hb Hlen
  ihave HJ := HJk $$ Hlen
  ihave HV := HVk $$ %pb' %hpb' Hp
  iapply gW_close
  unfold gR jCore jPcMap mblock jGuards
  iframe Hs Hos HS He HA HJ HFl HT HV HF HX HD HB
  isplitl [Hg Hn Ht]
  · rcases hgg with rfl | rfl
    · iexists vs
      iframe Hg Hn Ht
      ipureintro; exact ⟨by simp, hg.2.1, by simp⟩
    · iexists vs
      iframe Hg Hn Ht
      ipureintro; exact hg
  isplitl [Hpp M1 M2 Hb]
  · iexists p
    rw [hP]
    iframe Hpp M1 M2 Hb
    ipureintro
    refine ⟨hm.1, hm.2.1, hm.2.2.1, ?_⟩
    rw [codeBytes_length]; simp [hP]
  · ipureintro; exact hTL


omit G in
theorem gPreInsn_pb (pc : Nat) (i : JIn) (s : JS) (h : 0 ≤ i.fc.depthAt pc) :
    (preInsn pc i s).pb ≤ (i.fc.depthAt pc).toNat := by
  unfold preInsn; dsimp only
  repeat' split
  all_goals simp_all [faState]
  all_goals omega

omit G in
theorem gPreInsn_fixW (pc : Nat) (i : JIn) (s : JS) (h : FixW s) : FixW (preInsn pc i s) := by
  show FixC 0 0 _ _; rw [(preInsn_fix pc i s).1, (preInsn_fix pc i s).2]; exact h

/-- The closing wand of `gW_pre3`. -/
abbrev gWk3 (e : GEnv) (n : Nat) (sp : Addr) (s : JS) (p : Addr) : IP :=
  iprop(∀ (g : List Nat) (pb' : Nat), ⌜(g = [] ∨ g = s.guards) ∧ pb' < 2 ^ 31⌝ -∗
    ptsN (e.j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 g.length) -∗
    ptsN (e.j + 348#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 pb') -∗
    ∀ P : List Int, ⌜P.length = s.pcMap.length⌝ -∗ ptsN (e.j + 24#64) (.own 1) rwPerm 8 p -∗
    bytesAt p rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗
    ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
    gW e n sp { s with pcMap := P, guards := g, pb := pb' })

set_option maxHeartbeats 32000000 in
/-- `gen_step+0x9c`: the branch target check (with `forget_all`), then `+0xac`. -/
theorem step_tg {e : GEnv} {Φ : Byte → IP} {n : Nat} {f y x : Nat → BitVec 64} {s : JS}
    {pc op d pb' : Nat} {p : BitVec 64}
    (hn : 90 ≤ n) (hn' : n < 2 ^ 60) (hsp : (y 2).toNat % 16 = 0) (hT : Clobbers y x stepT)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (x2 : x 2 = y 2 - 80#64)
    (x8 : x 8 = BitVec.ofNat 64 pc) (x9 : x 9 = e.j) (x18 : x 18 = BitVec.ofNat 64 (4 * pc))
    (x19 : x 19 = BitVec.ofNat 64 d) (x15 : x 15 = p + BitVec.ofNat 64 (4 * pc))
    (x20 : x 20 = BitVec.ofNat 64 (opSize op)) (x21 : x 21 = BitVec.ofNat 64 op)
    (x22 : x 22 = e.fp) (x23 : x 23 = BitVec.ofNat 64 d)
    (hpa : p.toNat % 16 = 0) (hpp : p.toNat + 4 * s.pcMap.length < 2 ^ 64)
    (hop : e.fi.fc.byte pc = op) (hpc : pc < e.fi.fc.len) (hi : e.fi.fc.InstWF pc d)
    (hdd : e.fi.fc.depthAt pc = d) (hwf : e.fi.fc.CodeWF)
    (hnl : e.fi.fc.nlocals ≤ 65535) (hms : e.fi.fc.maxStack ≤ 30001) (hlen : e.fi.fc.len ≤ 65535)
    (hcs : e.i.consts = e.fi.consts) (hti : e.i.tgts = e.fi.tgts) (hics : e.i.ics = e.fi.icsP)
    (hTL : TL e.i s) (hw : FixW s) (hpl : s.pcMap.length = e.fi.fc.len)
    (hl : s.buf.length + 1300 < 2 ^ 28) (hde : s.deoptExit < 2 ^ 28) (hep : s.epilogue < 2 ^ 28)
    (hpb : pb' = if (d : Int) < s.pb then d else s.pb)
    (hnx : pc + opSize op + (exec (genBody pc op d) e.i (preInsn pc e.i s)).1 ≤ e.fi.fc.len) :
    ⊢ gP e Φ -∗
      ptsN (e.j + 24#64) (.own 1) rwPerm 8 p -∗
      bytesAt p rwPerm (codeBytes ((s.pcMap.set pc (-1)).map (BitVec.ofInt 32))) -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 312#64) (.own 1) rwPerm 4 0 -∗
      ptsN (e.j + 348#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 pb') -∗
      gWk3 e (n - 10) (y 2 - 80#64) s p -∗
      stFr y (y 20) (y 19) (y 9) -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧
          y' 10 = BitVec.ofNat 64 (opSize op + (exec (genBody pc op d) e.i (preInsn pc e.i s)).1)⌝ -∗
        gW e n (y 2) (exec (clearPcMap (pc + 1) (opSize op + (exec (genBody pc op d) e.i (preInsn pc e.i s)).1 - 1))
          e.i (exec (genBody pc op d) e.i (preInsn pc e.i s)).2).2 -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_step+0x9c#64, x, f⟩) {{ Φ }} := by
  iintro #HP Hpp HB Hl Hn Hpb HWk HF K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  unfold stepT at hT
  have hclT := hT
  clear hT
  have hfc := e.hfc
  have hd' : e.i.fc.depthAt pc = (d : Int) := by rw [hfc, hdd]
  have hdm : d ≤ e.fi.fc.maxStack := by
    have := depth_ms hwf (by rw [hdd]; omega); rw [hdd] at this; simpa using this
  have hpb31 : pb' < 2 ^ 31 := by rw [hpb]; split <;> omega
  ihave %⟨-, htl⟩ := gRo_wf $$ Hfi
  ihave ⟨Ht, Hts⟩ := gRo_tgts $$ Hfi
  ihave ⟨Htb, -⟩ := bytesQ_read _ pc e.fi.tgtP (by omega) $$ Hts
  have hfp := e.hfp
  sl_step Hc with Ht
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc
  sl_step Hc with Htb
  all_goals try (rfacts <;> bv_omega)
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hpre := gPreInsn_pb pc e.i s (by omega)
  have hpfx := gPreInsn_fixW pc e.i s hw
  obtain ⟨k1, k2, k3, k4⟩ := gPreInsn_keep pc e.i s
  obtain ⟨-, f2⟩ := preInsn_fix pc e.i s
  have hT' := TL.preInsn pc hTL
  sl_cases c
  · have ht1 : ¬ e.i.tgts.getD pc 0 = 0 := by
      rw [hti]; generalize e.fi.tgts.getD pc 0 = b at c ⊢; bv_omega
    sl_step Hc with Hpb
    all_goals try ((try rfacts); have := e.hj; bv_omega)
    ihave HW := HWk $$ %([] : List Nat) %d %⟨Or.inl rfl, by omega⟩ Hn [Hpb] %(s.pcMap.set pc (-1)) %(by simp) Hpp HB Hl
    · rw [show z 19 = BitVec.ofNat 64 d by rfacts]
      rw [show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 d) = BitVec.ofNat 32 d by
        apply BitVec.eq_of_toNat_eq; simp]
      iexact Hpb
    sl_step Hc
    sl_step Hc
    sl_regs z6 hz6
    rcarry hz6
    have hp := w_forgetAll (e := e) (Φ := Φ) (n := n - 10) (y := z6) (f := f)
      (s := { s with pcMap := s.pcMap.set pc (-1), guards := [], pb := d }) (by omega) (by omega)
      ⟨by rfacts, by rfacts, by rfacts <;> bv_omega, by rfacts⟩ (by unfold TL at hTL ⊢; exact hTL)
    unfold GSpec gP at hp
    iapply hp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
    iintro %y1 %⟨hcl, -⟩ HW
    clear hp
    rcarry hcl
    rw [exec_forgetAll]
    ihave ⟨%p', %⟨hpa', hpp'⟩, Hpp, HB, Hl, HWk⟩ := gW_pre $$ HW
    sl_step Hc with Hpp
    all_goals try ((try rfacts); have := e.hj; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_regs z7 hz7
    rcarry hz7
    have hu : preInsn pc e.i s = { faState e.i { s with pcMap := s.pcMap.set pc (-1), guards := [], pb := d } with
        pcMap := (faState e.i { s with pcMap := s.pcMap.set pc (-1), guards := [], pb := d }).pcMap.set pc
          (faState e.i { s with pcMap := s.pcMap.set pc (-1), guards := [], pb := d }).buf.length } := by
      unfold preInsn; simp only [ne_eq, ht1, not_false_eq_true, if_true, hd']
      split <;> rfl
    iapply step_mid (y := y) (x := z7) (t := faState e.i { s with pcMap := s.pcMap.set pc (-1), guards := [], pb := d })
      (u := preInsn pc e.i s) (op := op) (d := d) hn hn' hsp
      (by unfold stepT; rret) (by rfacts) (by rfacts) (by rfacts <;> bv_omega) (by rfacts) (by rfacts)
      (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) hpa'
      (by simpa [faState] using hpp') hop hpc hi hdd hwf hnl hms hlen hcs hti hics hu hT' hpfx k4
      (by rw [k1, hpl]) (by rw [f2]; omega) (by rw [k2]; exact hde) (by rw [k3]; exact hep)
      (by rw [hd'] at hpre; simpa using hpre) hnx
      $$ [] Hpp HB Hl [HWk] HF K
    · unfold gP; iframe Hc HR HΦ Hfi
    · iintro %P %hP Hpp HB Hl
      ihave HW := HWk $$ %P %hP Hpp HB Hl
      iapply gW_congr (by bv_omega) rfl $$ HW
  · have ht0 : e.i.tgts.getD pc 0 = 0 := by
      rw [hti]; simp only [Decidable.not_not] at c
      generalize e.fi.tgts.getD pc 0 = b at c ⊢; bv_omega
    have hu : preInsn pc e.i s = { { s with pcMap := s.pcMap.set pc (-1), guards := [], pb := pb' } with
        pcMap := (s.pcMap.set pc (-1)).set pc s.buf.length } := by
      unfold preInsn; simp only [ht0, ne_eq, not_true_eq_false, if_false, hd']
      rw [hpb]; split <;> rfl
    iapply step_mid (y := y) (x := z) (t := { s with pcMap := s.pcMap.set pc (-1), guards := [], pb := pb' })
      (u := preInsn pc e.i s) (op := op) (d := d) hn hn' hsp
      (by unfold stepT; rret) (by rfacts) (by rfacts) (by rfacts <;> bv_omega) (by rfacts) (by rfacts)
      (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) hpa
      (by simpa using hpp) hop hpc hi hdd hwf hnl hms hlen hcs hti hics hu hT' hpfx k4
      (by rw [k1, hpl]) (by rw [f2]; omega) (by rw [k2]; exact hde) (by rw [k3]; exact hep)
      (by rw [hd'] at hpre; simpa using hpre) hnx
      $$ [] Hpp HB Hl [HWk Hn Hpb] HF K
    · unfold gP; iframe Hc HR HΦ Hfi
    · iintro %P %hP Hpp HB Hl
      iapply HWk $$ %([] : List Nat) %pb' %⟨Or.inl rfl, hpb31⟩ Hn Hpb %P %(by simpa using hP) Hpp HB Hl


set_option maxHeartbeats 64000000 in
/-- **`gen_step`**: one iteration of the main loop of `jit_compile`. -/
theorem w_step {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {pc : Nat}
    (hn : 90 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 pc)
    (hpc : pc < e.fi.fc.len) (hop : e.fi.fc.byte pc < Op.COUNT)
    (hnx : pc + (exec (genStep pc) e.i s).1.1 ≤ e.fi.fc.len)
    (hcs : e.i.consts = e.fi.consts) (hti : e.i.tgts = e.fi.tgts) (hics : e.i.ics = e.fi.icsP)
    (hTL : TL e.i s) (hw : FixW s) (hpl : s.pcMap.length = e.fi.fc.len)
    (hl : s.buf.length + 1300 < 2 ^ 28) (hde : s.deoptExit < 2 ^ 28) (hep : s.epilogue < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_step#64 y f s (genStep pc) stepRes := by
  have hfc := e.hfc
  unfold GSpec
  iintro #HP HW K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  ihave #⟨%⟨hdl, hdal⟩, Hdp, Hdep⟩ := gRo_dep $$ Hfi
  ihave %⟨hwf, htl⟩ := gRo_wf $$ Hfi
  have hlen : e.fi.fc.len ≤ 65535 := hwf.2.1
  ihave #⟨Hcp, Hcb⟩ := gRo_code $$ Hfi
  ihave ⟨Ha, -⟩ := bytesQ_read _ pc e.fi.codeP (by unfold FnCode.len at hpc; omega) $$ Hcb
  ihave HI := gRo_img $$ Hfi
  ihave HT := roImg_bytes (pm := e.pm) 6864 _ oabT_img (by decide) $$ HI
  ihave ⟨#Ho, -⟩ := tbl_rd _ 45 (e.fi.fc.byte pc) hop (&_etext#64 + BitVec.ofNat 64 6864)
    (&op_operand_bytes#64 + BitVec.ofNat 64 (4 * e.fi.fc.byte pc)) (by bv_omega) $$ HT
  have hpcd : pc < e.fi.fc.depth.length := by omega
  ihave Hd := gHalfs_elem e.fi.fc.depth pc e.fi.depthP hpcd $$ Hdep
  ihave ⟨Hf, HW⟩ := (gW_push 10 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 10) = 80#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, F4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, F5⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w6, F6⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w7, F7⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w8, F8⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w9, F9⟩, -⟩ := slots_succ.1 $$ Hf
  have hsp0 := hc.sp
  ihave F1 := ptsN_mv (b := y 2 - 80#64 + 8#64) (by bv_omega) $$ F1
  ihave F2 := ptsN_mv (b := y 2 - 80#64 + 16#64) (by bv_omega) $$ F2
  ihave F3 := ptsN_mv (b := y 2 - 80#64 + 24#64) (by bv_omega) $$ F3
  ihave F4 := ptsN_mv (b := y 2 - 80#64 + 32#64) (by bv_omega) $$ F4
  ihave F5 := ptsN_mv (b := y 2 - 80#64 + 40#64) (by bv_omega) $$ F5
  ihave F6 := ptsN_mv (b := y 2 - 80#64 + 48#64) (by bv_omega) $$ F6
  ihave F7 := ptsN_mv (b := y 2 - 80#64 + 56#64) (by bv_omega) $$ F7
  ihave F8 := ptsN_mv (b := y 2 - 80#64 + 64#64) (by bv_omega) $$ F8
  ihave F9 := ptsN_mv (b := y 2 - 80#64 + 72#64) (by bv_omega) $$ F9
  have y10 : y 10 = e.j := hc.r10
  have y0 : y 0 = 0 := hc.r0
  rinit y
  have hfp := e.hfp
  ihave ⟨Hfn, HW⟩ := gW_fn $$ HW
  sl_step Hc
  sl_step Hc with F2
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with Hfn
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  ispecialize HW $$ Hfn
  ihave ⟨%p, %⟨hpa, hpp, hpbs⟩, Hpp, HB, Hl, Hn, Hpb, HWk⟩ := gW_pre3 $$ HW
  ihave ⟨Hw, HB⟩ := gCode_upd0 _ p pc (by simp; omega) $$ HB
  sl_step Hc with F8
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F6
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with Hcp
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F1
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F0
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc
  sl_step Hc with F9
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F3
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with Ha
  all_goals try ((try rfacts); bv_omega)
  rw [byte_bv]
  sl_step Hc with Hdp
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hpp
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [shl2_nat]
  sl_step Hc
  sl_step Hc
  have hpmr := e.hpm
  sl_step Hc with Ho
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with Hd
  all_goals try ((try rfacts); bv_omega)
  all_goals try ((try rfacts); rw [gShl1 (by omega)])
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hw
  all_goals try ((try rfacts); bv_omega)
  all_goals try ((try rfacts); rw [shl2_nat])
  have hop45 : e.fi.fc.byte pc < 45 := hop
  rw [oabT_sx _ hop45]
  sl_step Hc
  rw [gAddiw_p1 (by unfold opArgBytes; split <;> (try split) <;> omega)]
  sl_regs z hz
  rcarry hz
  ihave HB : bytesAt p rwPerm (codeBytes ((s.pcMap.set pc (-1)).map (BitVec.ofInt 32))) $$ [HB Hw]
  · rw [List.map_set, show BitVec.ofInt 32 (-1) = 4294967295#32 from rfl]; iapply HB $$ Hw
  have hdep : e.i.fc.depthAt pc = (e.fi.fc.depth[pc]).toInt := by
    rw [e.hfc]; unfold Sep.FnCode.depthAt; simp [hpc, List.getD_eq_getElem?_getD, hdl]
  have hdb := BitVec.toInt_lt (x := e.fi.fc.depth[pc])
  have hdb' := BitVec.le_toInt (x := e.fi.fc.depth[pc])
  sl_step Hc
  have hab : opArgBytes (e.fi.fc.byte pc) + 1 = opSize (e.fi.fc.byte pc) := by unfold opSize; omega
  have hab2 : opArgBytes (e.fi.fc.byte pc) ≤ 2 := by unfold opArgBytes; split <;> (try split) <;> omega
  rw [genStep_exec] at hnx ⊢
  sl_cases c
  · have hneg : e.i.fc.depthAt pc < 0 := by
      rw [hdep]; rw [r23] at c; exact (gSext16_neg _).1 c
    rw [if_pos hneg] at hnx ⊢
    simp only at hnx
    rw [hfc] at hnx
    ihave HWk := HWk $$ %s.guards %s.pb %⟨Or.inr rfl, hpbs⟩ Hn Hpb
    sl_step Hc
    sl_step Hc
    rw [r24, hab, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, slt_ofNat64 (by omega) (by omega)]
    sl_cases c2
    · have hk1 : opSize (e.fi.fc.byte pc) = 1 := by simp at c2; omega
      ihave HW := HWk $$ %(s.pcMap.set pc (-1)) %(by simp) Hpp HB Hl
      sl_regs z2 hz2
      rcarry hz2
      iapply step_ret (y := y) (x := z2) (t := { s with pcMap := s.pcMap.set pc (-1) })
        (k := opSize (e.fi.fc.byte pc)) (by omega) (by omega) hsp0 (by unfold stepT; rret)
        (by rfacts) (by rfacts) (by rfacts <;> bv_omega) (by rfacts; rw [hab]) (hclT 9 (by decide))
        (hclT 19 (by decide)) (hclT 20 (by decide)) $$ [] HW [F0 F1 F2 F3 F4 F5 F6 F7 F8 F9]
      · unfold gP; iframe Hc HR HΦ Hfi
      · unfold stFr; iframe F0 F1 F2 F3 F4 F5 F6 F7 F8 F9
      iintro %y' %⟨hy1, hy2⟩ HW
      iapply K $$ %y' %⟨hy1, by show y' 10 = BitVec.ofNat 64 (opSize (e.i.fc.byte pc)); rw [hy2, hfc]⟩
      rw [hfc, hk1, gExec_clearPcMap, Nat.sub_self, gClr_zero]
      iexact HW
    have hk2 : 2 ≤ opSize (e.fi.fc.byte pc) := by simp at c2; omega
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs z3 hz3
    rcarry hz3
    have hlp := step_loopA (f := f) (Φ := Φ) p (pc + opArgBytes (e.fi.fc.byte pc)) (by omega) hpa
      (opArgBytes (e.fi.fc.byte pc) - 1) pc z3 (s.pcMap.set pc (-1)) (by omega) (by simp; omega)
      (by rfacts) (by rfacts; rw [← BitVec.ofNat_add, shl2_nat, Nat.add_comm (opArgBytes _)]) (by rfacts)
    iapply hlp $$ Hc HB
    iintro %z4 %hz4 HB
    clear hlp
    rcarry hz4
    ihave HW := HWk $$ %(gClr (pc + 1) (opArgBytes (e.fi.fc.byte pc) - 1 + 1) (s.pcMap.set pc (-1)))
      %(by rw [gClr_length]; simp) Hpp HB Hl
    sl_step Hc
    sl_regs z5 hz5
    rcarry hz5
    iapply step_ret (y := y) (x := z5) (k := opSize (e.fi.fc.byte pc)) (by omega) (by omega) hsp0
      (by unfold stepT; rret) (by rfacts) (by rfacts) (by rfacts <;> bv_omega) (by rfacts; rw [hab])
      (hclT 9 (by decide)) (hclT 19 (by decide)) (hclT 20 (by decide)) $$ [] HW [F0 F1 F2 F3 F4 F5 F6 F7 F8 F9]
    · unfold gP; iframe Hc HR HΦ Hfi
    · unfold stFr; iframe F0 F1 F2 F3 F4 F5 F6 F7 F8 F9
    iintro %y' %⟨hy1, hy2⟩ HW
    iapply K $$ %y' %⟨hy1, by show y' 10 = BitVec.ofNat 64 (opSize (e.i.fc.byte pc)); rw [hy2, hfc]⟩
    rw [hfc, gExec_clearPcMap, show opSize (e.fi.fc.byte pc) - 1 = opArgBytes (e.fi.fc.byte pc) - 1 + 1 by omega]
    iexact HW
  · have hnn : 0 ≤ e.fi.fc.depthAt pc := by
      rw [← hfc, hdep]; rw [r23] at c
      have := mt (gSext16_neg e.fi.fc.depth[pc]).2 c; omega
    rw [if_neg (by rw [hfc]; omega)] at hnx ⊢
    simp only [postStub] at hnx
    have hdd : e.i.fc.depthAt pc = (((e.fi.fc.depthAt pc).toNat : Nat) : Int) := by
      rw [hfc]; exact (Int.toNat_of_nonneg hnn).symm
    rw [hdd, hfc] at hnx
    have hi := hwf.2.2.2.2.2 pc hnn
    have hnl : e.fi.fc.nlocals ≤ 65535 := hwf.2.2.1
    have hms : e.fi.fc.maxStack ≤ 30001 := hwf.2.2.2.1
    have hd23 : z 23 = BitVec.ofNat 64 (e.fi.fc.depthAt pc).toNat := by
      rw [r23, sext16_ofInt, ← hdep, hdd, BitVec.ofInt_natCast]
    have hdm : (e.fi.fc.depthAt pc).toNat ≤ e.fi.fc.maxStack := by
      have := depth_ms hwf hnn; simpa using this
    sl_step Hc with Hpb
    all_goals try ((try rfacts); have := e.hj; bv_omega)
    sl_step Hc with F7
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc with F5
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc with F4
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc with Hn
    all_goals try ((try rfacts); have := e.hj; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    rw [hd23, sext_ofNat hpbs, slt_ofNat64 (by omega) (by omega)]
    have hsx : BitVec.signExtend 64 e.fi.fc.depth[pc] = BitVec.ofNat 64 (e.fi.fc.depthAt pc).toNat := by
      rw [← r23]; exact hd23
    have ey9 : z 9 = y 9 := hclT 9 (by decide)
    have ey19 : z 19 = y 19 := hclT 19 (by decide)
    have ey20 : z 20 = y 20 := hclT 20 (by decide)
    ihave F7 : ptsN (y 2 - 80#64 + 56#64) (.own 1) rwPerm 8 (y 9) $$ [F7]
    · rw [← ey9]; iexact F7
    ihave F5 : ptsN (y 2 - 80#64 + 40#64) (.own 1) rwPerm 8 (y 19) $$ [F5]
    · rw [← ey19]; iexact F5
    ihave F4 : ptsN (y 2 - 80#64 + 32#64) (.own 1) rwPerm 8 (y 20) $$ [F4]
    · rw [← ey20]; iexact F4
    sl_cases c3
    · sl_regs z6 hz6
      rcarry hz6
      iapply step_tg (y := y) (x := z6) (s := s) (op := e.fi.fc.byte pc) (d := (e.fi.fc.depthAt pc).toNat)
        (pb' := s.pb) (p := p) hn hn' hsp0 (by unfold stepT; rret) (by rfacts) (by rfacts)
        (by rfacts <;> bv_omega) (by rfacts) (by rfacts) (by rfacts) (by rfacts <;> exact hsx) (by rfacts)
        (by rfacts; rw [hab]) (by rfacts) (by rfacts) (by rfacts <;> exact hsx) hpa hpp rfl hpc hi
        (Int.toNat_of_nonneg hnn).symm hwf hnl hms hlen hcs hti hics hTL hw hpl hl hde hep
        (by rw [if_neg (by simp at c3; omega)]) (by omega)
        $$ [] Hpp HB Hl Hn Hpb HWk [F0 F1 F2 F3 F4 F5 F6 F7 F8 F9]
      · unfold gP; iframe Hc HR HΦ Hfi
      · unfold stFr; iframe F0 F1 F2 F3 F4 F5 F6 F7 F8 F9
      iintro %y' %⟨hy1, hy2⟩ HW
      iapply K $$ %y' %⟨hy1, by
        show y' 10 = BitVec.ofNat 64 (opSize (e.i.fc.byte pc) + (postStub pc e.i s).1)
        unfold postStub; rw [hy2, hdd, hfc]⟩
      simp only [postStub]
      rw [hdd, hfc]
      iexact HW
    · sl_step Hc with Hpb
      all_goals try ((try rfacts); have := e.hj; bv_omega)
      ihave Hpb : ptsN (e.j + 348#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (e.fi.fc.depthAt pc).toNat) $$ [Hpb]
      · rw [hd23, show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (e.fi.fc.depthAt pc).toNat) =
            BitVec.ofNat 32 (e.fi.fc.depthAt pc).toNat by apply BitVec.eq_of_toNat_eq; simp]
        iexact Hpb
      sl_regs z6 hz6
      rcarry hz6
      iapply step_tg (y := y) (x := z6) (s := s) (op := e.fi.fc.byte pc) (d := (e.fi.fc.depthAt pc).toNat)
        (pb' := (e.fi.fc.depthAt pc).toNat) (p := p) hn hn' hsp0 (by unfold stepT; rret) (by rfacts) (by rfacts)
        (by rfacts <;> bv_omega) (by rfacts) (by rfacts) (by rfacts) (by rfacts <;> exact hsx) (by rfacts)
        (by rfacts; rw [hab]) (by rfacts) (by rfacts) (by rfacts <;> exact hsx) hpa hpp rfl hpc hi
        (Int.toNat_of_nonneg hnn).symm hwf hnl hms hlen hcs hti hics hTL hw hpl hl hde hep
        (by rw [if_pos (by simp at c3; omega)]) (by omega)
        $$ [] Hpp HB Hl Hn Hpb HWk [F0 F1 F2 F3 F4 F5 F6 F7 F8 F9]
      · unfold gP; iframe Hc HR HΦ Hfi
      · unfold stFr; iframe F0 F1 F2 F3 F4 F5 F6 F7 F8 F9
      iintro %y' %⟨hy1, hy2⟩ HW
      iapply K $$ %y' %⟨hy1, by
        show y' 10 = BitVec.ofNat 64 (opSize (e.i.fc.byte pc) + (postStub pc e.i s).1)
        unfold postStub; rw [hy2, hdd, hfc]⟩
      simp only [postStub]
      rw [hdd, hfc]
      iexact HW

end SafeJIT.Jit
