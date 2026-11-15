import SafeJIT.Jit.GStub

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
  simp only [SafeJIT.Jit.preInsn]; split <;> simp [faState]

/-- What `genInsn` keeps of the state before it. -/
theorem gGenInsn_post (pc op : Nat) (d : Int) (i : JIn) (t : JS) (hw : FixW t) :
    let r := (exec (genInsn pc op d) i (preInsn pc i t)).2
    r.pcMap.length = t.pcMap.length ∧ r.deoptExit = t.deoptExit ∧ r.epilogue = t.epilogue ∧ StW r := by
  intro r
  obtain ⟨hf, hb⟩ := preInsn_fix pc i t
  have hl : (preInsn pc i t).pcMap.length = t.pcMap.length := (gPreInsn_keep pc i t).1
  have hd : (preInsn pc i t).deoptExit = t.deoptExit ∧ (preInsn pc i t).epilogue = t.epilogue :=
    ⟨(gPreInsn_keep pc i t).2.1, (gPreInsn_keep pc i t).2.2.1⟩
  have h0 : Pre (snap (preInsn pc i t) (pc + 1)) (preInsn pc i t) :=
    ⟨pfx_snap _ _ (by show FixC 0 0 _ _; rw [hf, hb]; exact hw), by simp [snap],
      by simp [SafeJIT.Jit.preInsn]⟩
  have h1 := triple_exec (genInsn_spec pc op d _ (by simp [snap]; omega)) i _ h0
  obtain ⟨⟨-, -, hL, hD, hE, -, hC, -⟩, -, -, hG⟩ := h1
  simp only [snap] at hL hD hE
  exact ⟨hL.trans hl, hD.trans hd.1, hE.trans hd.2, hC.weak, hG⟩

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
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT⟩, HF, HX, ⟨%p, Hpp, ⟨%hm, M1, M2, Hb⟩⟩, HD, HB⟩
  ihave ⟨Hlen, HJk⟩ := jBuf_len e.j _ $$ HJ
  iexists p
  isplitr
  · ipureintro; exact ⟨hm.1, by have := hm.2.2.1; omega⟩
  iframe Hpp Hb Hlen
  iintro %P %hP Hpp Hb Hlen
  ihave HJ := HJk $$ Hlen
  iapply gW_close
  unfold gR jCore jPcMap mblock
  iframe Hs Hos HS He HA HJ HFl HGd HT HF HX HD HB
  iexists p
  rw [hP]
  iframe Hpp M1 M2 Hb
  ipureintro
  refine ⟨hm.1, hm.2.1, hm.2.2.1, ?_⟩
  rw [codeBytes_length]; simp [hP]

set_option maxHeartbeats 8000000 in
/-- The loop at `gen_step+0x13c` storing `-1` into `pc_map[j+1..E]` (unreachable instructions). -/
theorem step_loopA {f : Nat → BitVec 64} {Φ : Byte → IP} (p : Addr) (E : Nat)
    (hp : p.toNat + 4 * E + 4 < 2 ^ 64) (hpa : p.toNat % 16 = 0) :
    ∀ (m j : Nat) (x : Nat → BitVec 64) (P : List Int), j + m + 1 = E → E < P.length →
      x 15 = p + BitVec.ofNat 64 (4 * j) → x 14 = p + BitVec.ofNat 64 (4 * E) →
      x 13 = 18446744073709551615#64 →
      ⊢ textCode -∗ bytesAt p rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗
        (∀ x', ⌜Clobbers x x' [15]⌝ -∗
          bytesAt p rwPerm (codeBytes ((gClr (j + 1) (m + 1) P).map (BitVec.ofInt 32))) -∗
          WP (AExpr.run ⟨&gen_step+0x148#64, x', f⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&gen_step+0x13c#64, x, f⟩) {{ Φ }} := by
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
/-- The loop at `gen_step+0xd0` storing `-1` into `pc_map[j..E-1]`. -/
theorem step_loopB {f : Nat → BitVec 64} {Φ : Byte → IP} (p : Addr) (E : Nat)
    (hp : p.toNat + 4 * E < 2 ^ 64) (hpa : p.toNat % 16 = 0) (hE : E < 2 ^ 31) :
    ∀ (m j : Nat) (x : Nat → BitVec 64) (P : List Int), j + m + 1 = E → E ≤ P.length →
      x 15 = p + BitVec.ofNat 64 (4 * j) → x 14 = BitVec.ofNat 64 j → x 11 = BitVec.ofNat 64 E →
      x 13 = 18446744073709551615#64 →
      ⊢ textCode -∗ bytesAt p rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗
        (∀ x', ⌜Clobbers x x' [14, 15]⌝ -∗
          bytesAt p rwPerm (codeBytes ((gClr j (m + 1) P).map (BitVec.ofInt 32))) -∗
          WP (AExpr.run ⟨&gen_step+0xe0#64, x', f⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&gen_step+0xd0#64, x, f⟩) {{ Φ }} := by
  intro m
  induction m with
  | zero =>
    intro j x P hj hP h15 h14 h11 h13
    iintro #Hc HB K
    ihave ⟨Hw, HB⟩ := gCode_upd0 _ p j (by simp; omega) $$ HB
    sl_step Hc with Hw
    all_goals try (rw [h15]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_cases c
    · exfalso; revert c; simp [updX, h14, h11]; rw [gAddiw_p1 (by omega), slt_ofNat64 (by omega) (by omega)]
      simp; omega
    iapply K $$ %_ %(fun r hr => by simp at hr; simp [updX, hr.1, hr.2])
    ispecialize HB $$ Hw
    rw [h13, show BitVec.extractLsb' 0 32 (18446744073709551615#64) = BitVec.ofInt 32 (-1) from rfl,
      ← List.map_set, show gClr j (0 + 1) P = P.set j (-1) from rfl]
    iexact HB
  | succ m ih =>
    intro j x P hj hP h15 h14 h11 h13
    iintro #Hc HB K
    ihave ⟨Hw, HB⟩ := gCode_upd0 _ p j (by simp; omega) $$ HB
    sl_step Hc with Hw
    all_goals try (rw [h15]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_cases c
    · ispecialize HB $$ Hw
      rw [h13, show BitVec.extractLsb' 0 32 (18446744073709551615#64) = BitVec.ofInt 32 (-1) from rfl,
        ← List.map_set, show gClr j (m + 1 + 1) P = gClr (j + 1) (m + 1) (P.set j (-1)) from rfl]
      iapply ih (j + 1) _ (P.set j (-1)) (by omega) (by simp; omega)
        (by simp [updX, h15]; bv_omega) (by simp [updX, h14]; exact gAddiw_p1 (by omega))
        (by simp [updX, h11]) (by simp [updX, h13]) $$ Hc HB
      iintro %x' %hx' HB
      iapply K $$ %x' %(fun r hr => by
        simp at hr; rw [hx' r (by simp; exact hr)]; simp [updX, hr.1, hr.2])
      iexact HB
    · exfalso; apply c; simp [updX, h14, h11]; rw [gAddiw_p1 (by omega), slt_ofNat64 (by omega) (by omega)]
      simp; omega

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

/-- The registers `gen_step` may have changed before its final restores. -/
def stepT : List Nat := [1, 2, 8, 9, 18, 19, 20, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31]

set_option maxHeartbeats 16000000 in
/-- The epilogue of `gen_step` (`+0xe8`): restore `ra`, `s1`, `s3`, `s4` and return `s4`. -/
theorem step_ret {e : GEnv} {Φ : Byte → IP} {n : Nat} {f y x : Nat → BitVec 64} {t : JS} {k : Nat}
    {w0 w1 w4 w6 : BitVec 64}
    (hn : 8 ≤ n) (hn' : n < 2 ^ 60) (hsp : (y 2).toNat % 16 = 0) (hT : Clobbers y x stepT)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (x2 : x 2 = y 2 - 64#64) (x20 : x 20 = BitVec.ofNat 64 k)
    (x8 : x 8 = y 8) (x18 : x 18 = y 18) :
    ⊢ gP e Φ -∗ gW e (n - 8) (y 2 - 64#64) t -∗
      ptsN (y 2 - 64#64) (.own 1) rwPerm 8 w0 -∗ ptsN (y 2 - 64#64 + 8#64) (.own 1) rwPerm 8 w1 -∗
      ptsN (y 2 - 64#64 + 16#64) (.own 1) rwPerm 8 (y 20) -∗
      ptsN (y 2 - 64#64 + 24#64) (.own 1) rwPerm 8 (y 19) -∗
      ptsN (y 2 - 64#64 + 32#64) (.own 1) rwPerm 8 w4 -∗
      ptsN (y 2 - 64#64 + 40#64) (.own 1) rwPerm 8 (y 9) -∗
      ptsN (y 2 - 64#64 + 48#64) (.own 1) rwPerm 8 w6 -∗
      ptsN (y 2 - 64#64 + 56#64) (.own 1) rwPerm 8 (y 1) -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧ y' 10 = BitVec.ofNat 64 k⌝ -∗ gW e n (y 2) t -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_step+0xe8#64, x, f⟩) {{ Φ }} := by
  unfold gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ HW F0 F1 F2 F3 F4 F5 F6 F7 K
  unfold stepT at hT
  have hclT := hT
  clear hT
  sl_step Hc with F7
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F5
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F3
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc
  sl_step Hc with F2
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc
  sl_regs z hz
  rcarry hz
  sl_step Hc
  rw [r1]
  iapply K $$ %z %⟨by rret, by rfacts⟩
  iapply (gW_push 8 (by omega) hn').2
  rw [show BitVec.ofNat 64 (8 * 8) = 64#64 from rfl]
  isplitl [F0 F1 F2 F3 F4 F5 F6 F7]
  · iapply slots8_close
    iframe F0
    isplitl [F1]; · iapply ptsN_mv (by bv_omega) $$ F1
    isplitl [F2]; · iapply ptsN_mv (by bv_omega) $$ F2
    isplitl [F3]; · iapply ptsN_mv (by bv_omega) $$ F3
    isplitl [F4]; · iapply ptsN_mv (by bv_omega) $$ F4
    isplitl [F5]; · iapply ptsN_mv (by bv_omega) $$ F5
    isplitl [F6]; · iapply ptsN_mv (by bv_omega) $$ F6
    iapply ptsN_mv (by bv_omega) $$ F7
  · iapply gW_congr (by rfacts <;> bv_omega) rfl $$ HW

set_option maxHeartbeats 16000000 in
/-- The epilogue of `gen_step` (the copy at `+0x148`): restore `ra`, `s1`, `s3`, `s4` and return `s4`. -/
theorem step_ret2 {e : GEnv} {Φ : Byte → IP} {n : Nat} {f y x : Nat → BitVec 64} {t : JS} {k : Nat}
    {w0 w1 w4 w6 : BitVec 64}
    (hn : 8 ≤ n) (hn' : n < 2 ^ 60) (hsp : (y 2).toNat % 16 = 0) (hT : Clobbers y x stepT)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (x2 : x 2 = y 2 - 64#64) (x20 : x 20 = BitVec.ofNat 64 k)
    (x8 : x 8 = y 8) (x18 : x 18 = y 18) :
    ⊢ gP e Φ -∗ gW e (n - 8) (y 2 - 64#64) t -∗
      ptsN (y 2 - 64#64) (.own 1) rwPerm 8 w0 -∗ ptsN (y 2 - 64#64 + 8#64) (.own 1) rwPerm 8 w1 -∗
      ptsN (y 2 - 64#64 + 16#64) (.own 1) rwPerm 8 (y 20) -∗
      ptsN (y 2 - 64#64 + 24#64) (.own 1) rwPerm 8 (y 19) -∗
      ptsN (y 2 - 64#64 + 32#64) (.own 1) rwPerm 8 w4 -∗
      ptsN (y 2 - 64#64 + 40#64) (.own 1) rwPerm 8 (y 9) -∗
      ptsN (y 2 - 64#64 + 48#64) (.own 1) rwPerm 8 w6 -∗
      ptsN (y 2 - 64#64 + 56#64) (.own 1) rwPerm 8 (y 1) -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧ y' 10 = BitVec.ofNat 64 k⌝ -∗ gW e n (y 2) t -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_step+0x148#64, x, f⟩) {{ Φ }} := by
  unfold gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ HW F0 F1 F2 F3 F4 F5 F6 F7 K
  unfold stepT at hT
  have hclT := hT
  clear hT
  sl_step Hc with F7
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F5
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F3
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc
  sl_step Hc with F2
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc
  sl_regs z hz
  rcarry hz
  sl_step Hc
  rw [r1]
  iapply K $$ %z %⟨by rret, by rfacts⟩
  iapply (gW_push 8 (by omega) hn').2
  rw [show BitVec.ofNat 64 (8 * 8) = 64#64 from rfl]
  isplitl [F0 F1 F2 F3 F4 F5 F6 F7]
  · iapply slots8_close
    iframe F0
    isplitl [F1]; · iapply ptsN_mv (by bv_omega) $$ F1
    isplitl [F2]; · iapply ptsN_mv (by bv_omega) $$ F2
    isplitl [F3]; · iapply ptsN_mv (by bv_omega) $$ F3
    isplitl [F4]; · iapply ptsN_mv (by bv_omega) $$ F4
    isplitl [F5]; · iapply ptsN_mv (by bv_omega) $$ F5
    isplitl [F6]; · iapply ptsN_mv (by bv_omega) $$ F6
    iapply ptsN_mv (by bv_omega) $$ F7
  · iapply gW_congr (by rfacts <;> bv_omega) rfl $$ HW

set_option maxHeartbeats 16000000 in
/-- After `gen_stub` (`+0xb0`): `pc_map[pc+1..pc+k-1] = -1`, then return `k`. -/
theorem step_end {e : GEnv} {Φ : Byte → IP} {n : Nat} {f y x : Nat → BitVec 64} {t : JS} {pc k : Nat}
    {w0 w1 : BitVec 64}
    (hn : 8 ≤ n) (hn' : n < 2 ^ 60) (hsp : (y 2).toNat % 16 = 0) (hT : Clobbers y x stepT)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (x2 : x 2 = y 2 - 64#64) (x20 : x 20 = BitVec.ofNat 64 k)
    (x9 : x 9 = BitVec.ofNat 64 pc) (x18 : x 18 = e.j) (x19 : x 19 = BitVec.ofNat 64 (4 * pc))
    (hk : 1 ≤ k) (hpk : pc + k ≤ t.pcMap.length) (hk' : k < 2 ^ 20) (hpc : pc < 2 ^ 20) :
    ⊢ gP e Φ -∗ gW e (n - 8) (y 2 - 64#64) t -∗
      ptsN (y 2 - 64#64) (.own 1) rwPerm 8 w0 -∗ ptsN (y 2 - 64#64 + 8#64) (.own 1) rwPerm 8 w1 -∗
      ptsN (y 2 - 64#64 + 16#64) (.own 1) rwPerm 8 (y 20) -∗
      ptsN (y 2 - 64#64 + 24#64) (.own 1) rwPerm 8 (y 19) -∗
      ptsN (y 2 - 64#64 + 32#64) (.own 1) rwPerm 8 (y 18) -∗
      ptsN (y 2 - 64#64 + 40#64) (.own 1) rwPerm 8 (y 9) -∗
      ptsN (y 2 - 64#64 + 48#64) (.own 1) rwPerm 8 (y 8) -∗
      ptsN (y 2 - 64#64 + 56#64) (.own 1) rwPerm 8 (y 1) -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧ y' 10 = BitVec.ofNat 64 k⌝ -∗
        gW e n (y 2) (exec (clearPcMap (pc + 1) (k - 1)) e.i t).2 -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_step+0xb0#64, x, f⟩) {{ Φ }} := by
  iintro #HP HW F0 F1 F2 F3 F4 F5 F6 F7 K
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
  sl_step Hc
  rw [x20, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, slt_ofNat64 (by omega) (by omega)]
  sl_cases c
  · have hk1 : k = 1 := by simp at c; omega
    subst hk1
    sl_step Hc with F6
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc with F4
    all_goals try ((try rfacts); bv_omega)
    sl_regs z hz
    rcarry hz
    iapply step_ret (y := y) (x := z) (t := t) (k := 1) hn hn' hsp (by unfold stepT; rret)
      (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) $$ [] HW F0 F1 F2 F3 F4 F5 F6 F7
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
    (by omega) hpk (by rfacts; bv_omega) (by rfacts; rw [gAddiw_p1 (by omega)])
    (by rfacts; rw [gSext_add (by omega)]; congr 1; omega) (by rfacts)
  iapply hlp $$ Hc HB
  iintro %z2 %hz2 HB
  clear hlp
  rcarry hz2
  ihave HW := HWk $$ %(gClr (pc + 1) (k - 2 + 1) t.pcMap) %(gClr_length _ _ _) Hpp HB Hl
  sl_step Hc with F6
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F4
  all_goals try ((try rfacts); bv_omega)
  sl_regs z3 hz3
  rcarry hz3
  iapply step_ret (y := y) (x := z3) (k := k) hn hn' hsp (by unfold stepT; rret)
    (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) $$ [] HW F0 F1 F2 F3 F4 F5 F6 F7
  · unfold gP; iframe Hc HR HΦ Hfi
  iintro %y' %hy' HW
  iapply K $$ %y' %hy'
  rw [show k - 1 = k - 2 + 1 by omega]
  iexact HW

theorem gTL_preInsn {i : JIn} {t : JS} (pc : Nat) (h : TL i t) : TL i (preInsn pc i t) := by
  unfold SafeJIT.Jit.preInsn TL at *; split <;> simp_all [faState]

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
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, ⟨%vs, %hg, Hg, Hn, Ht⟩, HT⟩, HF, HX, HM, HD, HB⟩
  iframe Hn
  iintro Hn
  iapply gW_close
  unfold gR jCore jGuards
  iframe Hs Hos HS He HA HJ HFl HT HF HX HM HD HB
  iexists vs
  iframe Hg Hn Ht
  ipureintro; exact ⟨by simp, hg.2.1, by simp⟩

set_option maxHeartbeats 16000000 in
/-- The main path of `gen_step` (`+0x88`): `pc_map[pc] = len`, `nguards = 0`, `gen_insn`, `gen_stub`,
then clear the operand bytes. `t` is the state after the optional `forget_all`, with `pc_map` opened. -/
theorem step_main {e : GEnv} {Φ : Byte → IP} {n : Nat} {f y x : Nat → BitVec 64} {s t : JS}
    {pc op d : Nat} {w0 w1 p : BitVec 64}
    (hn : 74 ≤ n) (hn' : n < 2 ^ 60) (hsp : (y 2).toNat % 16 = 0) (hT : Clobbers y x stepT)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (x2 : x 2 = y 2 - 64#64)
    (x9 : x 9 = BitVec.ofNat 64 pc) (x18 : x 18 = e.j) (x19 : x 19 = BitVec.ofNat 64 (4 * pc))
    (x8 : x 8 = BitVec.ofNat 64 (opSize op)) (x12 : x 12 = BitVec.ofNat 64 op)
    (x13 : x 13 = BitVec.ofNat 64 d) (x15 : x 15 = p + BitVec.ofNat 64 (4 * pc))
    (hpa : p.toNat % 16 = 0) (hpp : p.toNat + 4 * t.pcMap.length < 2 ^ 64)
    (hop : e.fi.fc.byte pc = op) (hpc : pc < e.fi.fc.len) (hi : e.fi.fc.InstWF pc d)
    (hnl : e.fi.fc.nlocals ≤ 65535) (hms : e.fi.fc.maxStack ≤ 30001) (hlen : e.fi.fc.len ≤ 65535)
    (hcs : e.i.consts = e.fi.consts) (hti : e.i.tgts = e.fi.tgts) (hics : e.i.ics = e.fi.icsP)
    (hTL : TL e.i s) (hw : FixW s) (hl : s.buf.length + 200 < 2 ^ 28) (hpl : s.pcMap.length = e.fi.fc.len)
    (hde : s.deoptExit < 2 ^ 28) (hep : s.epilogue < 2 ^ 28)
    (hu : preInsn pc e.i s = { t with pcMap := t.pcMap.set pc t.buf.length, guards := [] })
    (htl : t.pcMap.length = s.pcMap.length)
    (hnx : pc + opSize op + (exec (genInsn pc op d) e.i (preInsn pc e.i s)).1 ≤ e.fi.fc.len) :
    ⊢ gP e Φ -∗
      ptsN (e.j + 24#64) (.own 1) rwPerm 8 p -∗ bytesAt p rwPerm (codeBytes (t.pcMap.map (BitVec.ofInt 32))) -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t.buf.length) -∗
      (∀ P : List Int, ⌜P.length = t.pcMap.length⌝ -∗ ptsN (e.j + 24#64) (.own 1) rwPerm 8 p -∗
        bytesAt p rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗
        ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t.buf.length) -∗
        gW e (n - 8) (y 2 - 64#64) { t with pcMap := P }) -∗
      ptsN (y 2 - 64#64) (.own 1) rwPerm 8 w0 -∗ ptsN (y 2 - 64#64 + 8#64) (.own 1) rwPerm 8 w1 -∗
      ptsN (y 2 - 64#64 + 16#64) (.own 1) rwPerm 8 (y 20) -∗
      ptsN (y 2 - 64#64 + 24#64) (.own 1) rwPerm 8 (y 19) -∗
      ptsN (y 2 - 64#64 + 32#64) (.own 1) rwPerm 8 (y 18) -∗
      ptsN (y 2 - 64#64 + 40#64) (.own 1) rwPerm 8 (y 9) -∗
      ptsN (y 2 - 64#64 + 48#64) (.own 1) rwPerm 8 (y 8) -∗
      ptsN (y 2 - 64#64 + 56#64) (.own 1) rwPerm 8 (y 1) -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧
          y' 10 = BitVec.ofNat 64 (opSize op + (exec (genInsn pc op d) e.i (preInsn pc e.i s)).1)⌝ -∗
        gW e n (y 2) (exec (clearPcMap (pc + 1) (opSize op + (exec (genInsn pc op d) e.i (preInsn pc e.i s)).1 - 1))
          e.i (exec (genStub pc) e.i (exec (genInsn pc op d) e.i (preInsn pc e.i s)).2).2).2 -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_step+0x88#64, x, f⟩) {{ Φ }} := by
  iintro #HP Hpp HB Hl HWk F0 F1 F2 F3 F4 F5 F6 F7 K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  unfold stepT at hT
  have hclT := hT
  clear hT
  have hpl' : pc < t.pcMap.length := by omega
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
  ihave ⟨Hn, HW⟩ := gW_clrg $$ HW
  sl_step Hc with Hn
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  ispecialize HW $$ Hn
  rw [← hu]
  clear hu
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hfc := e.hfc
  obtain ⟨k1, k2, k3, k4⟩ := gPreInsn_keep pc e.i s
  obtain ⟨f1, f2⟩ := preInsn_fix pc e.i s
  have hT' := gTL_preInsn pc hTL
  unfold TL at hT'; rw [hfc] at hT'
  have hfl := gFixW_len_le hw
  have hp := w_insn (e := e) (Φ := Φ) (n := n - 8) (y := z) (f := f) (s := preInsn pc e.i s) (pc := pc)
    (op := op) (d := d) (by omega) (by omega) ⟨by rfacts, by rfacts, by rfacts; bv_omega, by rfacts⟩
    (by rfacts) (by rfacts) (by rfacts) hop hpc hi hnl hms hcs hti hics hT'.1 hT'.2.2
    (by rw [f2]; omega) (by rw [f1]; omega) (by rw [k3]; exact hep)
    (by show FixC 0 0 _ _; rw [f1, f2]; exact hw) k4 (by rw [k1, hpl])
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts) rfl $$ HW
  iintro %y1 %⟨hcl, hr1⟩ HW
  clear hp
  rcarry hcl
  obtain ⟨g1, g2, -, g4⟩ := gGenInsn_post pc op (d : Int) e.i s hw
  have hi0 := hi
  unfold FnCode.InstWF at hi0
  simp only [hop] at hi0
  obtain ⟨hop45, -, -, hdm, -⟩ := hi0
  have hop' : op < 256 := by have : op < 45 := hop45; omega
  have hgr := (genInsn_grows pc op (d : Int) hop' (by simp; omega)).le e.i (preInsn pc e.i s)
    (by rw [hfc]; exact hnl)
  generalize hr : exec (genInsn pc op (d : Int)) e.i (preInsn pc e.i s) = r at hnx hr1 g1 g2 g4 hgr ⊢
  rw [f2] at hgr
  have hk : 1 ≤ opSize op := by unfold opSize; omega
  have e8 : y1 8 = BitVec.ofNat 64 (opSize op) := by rfacts
  sl_step Hc
  rw [e8, hr1, gSext_add (by omega)]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z2 hz2
  rcarry hz2
  have hp := w_stub (e := e) (Φ := Φ) (n := n - 8) (y := z2) (f := f) (s := r.2) (pc := pc)
    (by omega) (by omega) ⟨by rfacts, by rfacts, by rfacts; bv_omega, by rfacts⟩ (by rfacts) hpc g4.2
    (by omega) (by rw [g2]; exact hde)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts) rfl $$ HW
  iintro %y3 %⟨hcl3, -⟩ HW
  clear hp
  rcarry hcl3
  obtain ⟨s1, -, -, -⟩ := gGenStub_keep pc e.i r.2 g4
  iapply step_end (y := y) (x := y3) (k := opSize op + r.1) (by omega) hn' hsp (by unfold stepT; rret)
    (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by omega)
    (by rw [s1, g1]; omega) (by omega) (by omega) $$ [] [HW] F0 F1 F2 F3 F4 F5 F6 F7 K
  · unfold gP; iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts) rfl $$ HW

set_option maxHeartbeats 32000000 in
/-- **`gen_step`**: one iteration of the main loop of `jit_compile`. -/
theorem w_step {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {pc : Nat}
    (hn : 74 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 pc)
    (hpc : pc < e.fi.fc.len) (hop : e.fi.fc.byte pc < Op.COUNT)
    (hnx : pc + (exec (genStep pc) e.i s).1.1 ≤ e.fi.fc.len)
    (hcs : e.i.consts = e.fi.consts) (hti : e.i.tgts = e.fi.tgts) (hics : e.i.ics = e.fi.icsP)
    (hTL : TL e.i s) (hw : FixW s) (hpl : s.pcMap.length = e.fi.fc.len)
    (hl : s.buf.length + 200 < 2 ^ 28) (hde : s.deoptExit < 2 ^ 28) (hep : s.epilogue < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_step#64 y f s (genStep pc) stepRes := by
  have hfc := e.hfc
  unfold GSpec
  iintro #HP HW K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  ihave #⟨%⟨hdl, hdal⟩, Hdp, Hdep⟩ := gRo_dep $$ Hfi
  ihave %hwf := gRo_wf $$ Hfi
  have hlen : e.fi.fc.len ≤ 65535 := hwf.1.2.1
  ihave #⟨Hcp, Hcb⟩ := gRo_code $$ Hfi
  ihave ⟨Ha, -⟩ := bytesQ_read _ pc e.fi.codeP (by unfold FnCode.len at hpc; omega) $$ Hcb
  ihave HI := gRo_img $$ Hfi
  ihave HT := roImg_bytes (pm := e.pm) 6864 _ oabT_img (by decide) $$ HI
  ihave ⟨#Ho, -⟩ := tbl_rd _ 45 (e.fi.fc.byte pc) hop (&_etext#64 + BitVec.ofNat 64 6864)
    (&op_operand_bytes#64 + BitVec.ofNat 64 (4 * e.fi.fc.byte pc)) (by bv_omega) $$ HT
  have hpcd : pc < e.fi.fc.depth.length := by omega
  ihave Hd := gHalfs_elem e.fi.fc.depth pc e.fi.depthP hpcd $$ Hdep
  ihave ⟨Hf, HW⟩ := (gW_push 8 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 8) = 64#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, F4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, F5⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w6, F6⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w7, F7⟩, -⟩ := slots_succ.1 $$ Hf
  have hsp0 := hc.sp
  ihave F1 := ptsN_mv (b := y 2 - 64#64 + 8#64) (by bv_omega) $$ F1
  ihave F2 := ptsN_mv (b := y 2 - 64#64 + 16#64) (by bv_omega) $$ F2
  ihave F3 := ptsN_mv (b := y 2 - 64#64 + 24#64) (by bv_omega) $$ F3
  ihave F4 := ptsN_mv (b := y 2 - 64#64 + 32#64) (by bv_omega) $$ F4
  ihave F5 := ptsN_mv (b := y 2 - 64#64 + 40#64) (by bv_omega) $$ F5
  ihave F6 := ptsN_mv (b := y 2 - 64#64 + 48#64) (by bv_omega) $$ F6
  ihave F7 := ptsN_mv (b := y 2 - 64#64 + 56#64) (by bv_omega) $$ F7
  have y10 : y 10 = e.j := hc.r10
  have y0 : y 0 = 0 := hc.r0
  rinit y
  have hsp0 := hc.sp
  have hfp := e.hfp
  ihave ⟨Hfn, HW⟩ := gW_fn $$ HW
  sl_step Hc with Hfn
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  ispecialize HW $$ Hfn
  ihave ⟨%p, %⟨hpa, hpp⟩, Hpp, HB, Hl, HWk⟩ := gW_pre $$ HW
  ihave ⟨Hw, HB⟩ := gCode_upd0 _ p pc (by simp; omega) $$ HB
  sl_step Hc
  sl_step Hc with F5
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with Hcp
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F3
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F2
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc
  sl_step Hc with F7
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with Ha
  all_goals try ((try rfacts); bv_omega)
  rw [byte_bv]
  sl_step Hc with Hdp
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [shl2_nat]
  sl_step Hc with Hpp
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  sl_step Hc
  sl_step Hc
  have hpmr := e.hpm
  sl_step Hc with Ho
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc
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
      rw [hdep]; rw [r13] at c; exact (gSext16_neg _).1 c
    rw [if_pos hneg] at hnx ⊢
    simp only at hnx
    rw [hfc] at hnx
    sl_step Hc
    sl_step Hc
    rw [r20, hab, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, slt_ofNat64 (by omega) (by omega)]
    sl_cases c2
    · have hk1 : opSize (e.fi.fc.byte pc) = 1 := by simp at c2; omega
      ihave HW := HWk $$ %(s.pcMap.set pc (-1)) %(by simp) Hpp HB Hl
      sl_regs z2 hz2
      rcarry hz2
      iapply step_ret (y := y) (x := z2) (t := { s with pcMap := s.pcMap.set pc (-1) })
        (k := opSize (e.fi.fc.byte pc)) (by omega) (by omega) hsp0 (by unfold stepT; rret)
        (by rfacts) (by rfacts) (by rfacts <;> bv_omega) (by rfacts; rw [hab]) (hclT 8 (by decide))
        (hclT 18 (by decide)) $$ [] HW F0 F1 F2 F3 F4 F5 F6 F7
      · unfold gP; iframe Hc HR HΦ Hfi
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
    iapply step_ret2 (y := y) (x := z4) (k := opSize (e.fi.fc.byte pc)) (by omega) (by omega) hsp0
      (by unfold stepT; rret) (by rfacts) (by rfacts) (by rfacts <;> bv_omega) (by rfacts; rw [hab])
      (hclT 8 (by decide)) (hclT 18 (by decide)) $$ [] HW F0 F1 F2 F3 F4 F5 F6 F7
    · unfold gP; iframe Hc HR HΦ Hfi
    iintro %y' %⟨hy1, hy2⟩ HW
    iapply K $$ %y' %⟨hy1, by show y' 10 = BitVec.ofNat 64 (opSize (e.i.fc.byte pc)); rw [hy2, hfc]⟩
    rw [hfc, gExec_clearPcMap, show opSize (e.fi.fc.byte pc) - 1 = opArgBytes (e.fi.fc.byte pc) - 1 + 1 by omega]
    iexact HW
  have hnn : 0 ≤ e.fi.fc.depthAt pc := by
    rw [← hfc, hdep]; rw [r13] at c
    have := mt (gSext16_neg e.fi.fc.depth[pc]).2 c; omega
  rw [if_neg (by rw [hfc]; omega)] at hnx ⊢
  simp only [postStub] at hnx
  have hdd : e.i.fc.depthAt pc = (((e.fi.fc.depthAt pc).toNat : Nat) : Int) := by
    rw [hfc]; exact (Int.toNat_of_nonneg hnn).symm
  rw [hdd, hfc] at hnx
  have hi := hwf.1.2.2.2.2.2 pc hnn
  have hd13 : z 13 = BitVec.ofNat 64 (e.fi.fc.depthAt pc).toNat := by
    rw [r13, sext16_ofInt, ← hdep, hdd, BitVec.ofInt_natCast]
  have hsx : BitVec.signExtend 64 e.fi.fc.depth[pc] = BitVec.ofNat 64 (e.fi.fc.depthAt pc).toNat := by
    rw [← r13]; exact hd13
  have hz8 : z 8 = y 8 := hclT 8 (by decide)
  have hz18 : z 18 = y 18 := hclT 18 (by decide)
  have hnl : e.fi.fc.nlocals ≤ 65535 := hwf.1.2.2.1
  have hms : e.fi.fc.maxStack ≤ 30001 := hwf.1.2.2.2.1
  ihave ⟨Ht, Hts⟩ := gRo_tgts $$ Hfi
  ihave ⟨Htb, -⟩ := bytesQ_read _ pc e.fi.tgtP (by omega) $$ Hts
  sl_step Hc with Ht
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F6
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F4
  all_goals try ((try rfacts); bv_omega)
  rw [hz8, hz18]
  sl_step Hc
  sl_step Hc with Htb
  all_goals try (rfacts <;> bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z5 hz5
  rcarry hz5
  sl_cases c3
  · have ht1 : ¬ e.i.tgts.getD pc 0 = 0 := by
      rw [hti]; generalize e.fi.tgts.getD pc 0 = b at c3 ⊢; bv_omega
    sl_step Hc with F1
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc with F0
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc
    ihave HW := HWk $$ %(s.pcMap.set pc (-1)) %(by simp) Hpp HB Hl
    sl_regs z6 hz6
    rcarry hz6
    have hp := w_forgetAll (e := e) (Φ := Φ) (n := n - 8) (y := z6) (f := f)
      (s := { s with pcMap := s.pcMap.set pc (-1) }) (by omega) (by omega)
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
    sl_step Hc with F1
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc with F0
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc
    sl_step Hc
    sl_regs z7 hz7
    rcarry hz7
    iapply step_main (y := y) (x := z7) (t := faState e.i { s with pcMap := s.pcMap.set pc (-1) })
      (op := e.fi.fc.byte pc) (d := (e.fi.fc.depthAt pc).toNat) (by omega) (by omega) hsp0
      (by unfold stepT; rret) (by rfacts) (by rfacts) (by rfacts <;> bv_omega) (by rfacts) (by rfacts)
      (by rfacts) (by rfacts; rw [hab]) (by rfacts) (by rfacts; exact hsx) (by rfacts) hpa'
      (by simpa using hpp') rfl hpc hi hnl hms hlen hcs hti hics hTL hw hl hpl hde hep
      (by unfold preInsn; simp only [ne_eq, ht1, not_false_eq_true, if_true]) (by simp [faState])
      (by omega)
      $$ [] Hpp HB Hl [HWk] F0 F1 F2 F3 F4 F5 F6 F7
    · unfold gP; iframe Hc HR HΦ Hfi
    · iintro %P %hP Hpp HB Hl
      ihave HW := HWk $$ %P %hP Hpp HB Hl
      iapply gW_congr (by bv_omega) rfl $$ HW
    iintro %y' %⟨hy1, hy2⟩ HW
    iapply K $$ %y' %⟨hy1, by
      show y' 10 = BitVec.ofNat 64 (opSize (e.i.fc.byte pc) + (postStub pc e.i s).1)
      unfold postStub; rw [hy2, hdd, hfc]⟩
    simp only [postStub]
    rw [hdd, hfc]
    iexact HW
  · have ht0 : e.i.tgts.getD pc 0 = 0 := by
      rw [hti]; simp only [Decidable.not_not] at c3
      generalize e.fi.tgts.getD pc 0 = b at c3 ⊢; bv_omega
    iapply step_main (y := y) (x := z5) (t := { s with pcMap := s.pcMap.set pc (-1) })
      (op := e.fi.fc.byte pc) (d := (e.fi.fc.depthAt pc).toNat) (by omega) (by omega) hsp0
      (by unfold stepT; rret) (by rfacts) (by rfacts) (by rfacts <;> bv_omega) (by rfacts) (by rfacts)
      (by rfacts) (by rfacts; rw [hab]) (by rfacts) (by rfacts; exact hsx) (by rfacts) hpa
      (by simpa using hpp) rfl hpc hi hnl hms hlen hcs hti hics hTL hw hl hpl hde hep
      (by unfold preInsn; simp only [ht0, ne_eq, not_true_eq_false, if_false]) (by simp) (by omega)
      $$ [] Hpp HB Hl [HWk] F0 F1 F2 F3 F4 F5 F6 F7
    · unfold gP; iframe Hc HR HΦ Hfi
    · iintro %P %hP Hpp HB Hl
      iapply HWk $$ %P %(by simpa using hP) Hpp HB Hl
    iintro %y' %⟨hy1, hy2⟩ HW
    iapply K $$ %y' %⟨hy1, by
      show y' 10 = BitVec.ofNat 64 (opSize (e.i.fc.byte pc) + (postStub pc e.i s).1)
      unfold postStub; rw [hy2, hdd, hfc]⟩
    simp only [postStub]
    rw [hdd, hfc]
    iexact HW

end SafeJIT.Jit
