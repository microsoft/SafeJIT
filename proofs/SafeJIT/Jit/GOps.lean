import SafeJIT.Jit.GGuard
import SafeJIT.Jit.GGen

/-! # Simple per-opcode generators: `gen_set_global`, `gen_dup`, `gen_get_local`, … -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- `gen_set_global(j, g, d)`. -/
def genSetGlobal (g : Nat) (d : Int) : JM Unit := do
  loadStack T0 (d - 1)
  SDX T0 S7 (g * 8)

/-- Copy stack slot `a` to slot `b` (with its type facts). -/
def dupStep (a b : Int) : JM Unit := do
  loadStack T0 a
  SDX T0 S1 (← stackOff b)
  modify fun s => { s with stype := s.stype.set b.toNat (s.stype.getD a.toNat 0),
                           ssrc := s.ssrc.set b.toNat (s.ssrc.getD a.toNat (-1)) }

/-- The state after `dupStep a b`. -/
def dupSt (i : JIn) (a b : Nat) (s : JS) : JS :=
  { s with
    buf := s.buf ++ ldxCode T0 S1 (((i.fc.nlocals : Int) + a) * 8) ++ sdxCode T0 S1 (((i.fc.nlocals : Int) + b) * 8)
    stype := s.stype.set b (s.stype.getD a 0)
    ssrc := s.ssrc.set b (s.ssrc.getD a (-1)) }

theorem exec_dupStep {i : JIn} {s : JS} {a b : Nat} (ha : i.fc.nlocals + a < 2 ^ 20)
    (hb : i.fc.nlocals + b < 2 ^ 20) : exec (dupStep a b) i s = ((), dupSt i a b s) := by
  simp only [dupStep, exec_bind, loadStack_exec, stackOff_exec, exec_modify, Int.toNat_natCast]
  rw [exec_LDX (by decide) (by decide) _ (by omega) (by omega)]
  dsimp only
  rw [exec_SDX (by decide) (by decide) _ (by omega) (by omega)]
  rfl

/-- `gen_dup(j, d)`. -/
def genDup (d : Int) : JM Unit := dupStep (d - 1) d

/-- `gen_dup2(j, d)`. -/
def genDup2 (d : Int) : JM Unit := do
  dupStep (d - 2) d
  dupStep (d - 1) (d + 1)

theorem sext_ext_ofNat {b : Nat} (hb : b < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 b)) = BitVec.ofNat 64 b := by
  rw [ex32, sext_ofNat hb]

theorem sext_addw {a b : Nat} (c : BitVec 64) (h : BitVec.ofNat 64 a + c = BitVec.ofNat 64 b)
    (hb : b < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a + c)) = BitVec.ofNat 64 b := by
  rw [h, sext_ext_ofNat hb]

theorem sdx_len' (rd b : Nat) (off : Int) (h1 : -2 ^ 31 ≤ off) (h2 : off < 2 ^ 31) :
    (sdxCode rd b off).length ≤ 4 := by
  have := liCode_short T6 off h1 h2
  unfold sdxCode; split <;> simp <;> omega

variable [G : EngineGS] [GDeps]

omit G in
theorem tyInv_copy {st : List Nat} {ss : List Int} {lt : List Nat} {a b : Nat} (h : tyInv st ss lt)
    (ha : a < st.length) : tyInv (st.set b (st.getD a 0)) (ss.set b (ss.getD a (-1))) lt := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hq : a < ss.length := by omega
  refine ⟨by simp [h1], by simp [h2], h3, h4, ?_, h6, ?_⟩
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | hx
    · exact h5 x hx
    · subst hx; exact h5 _ (by simp [List.getD_eq_getElem?_getD, ha])
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | hx
    · exact h7 x hx
    · subst hx; exact h7 _ (by simp [List.getD_eq_getElem?_getD, hq])

/-- Copy `stype[a]`/`ssrc[a]` to slot `b`, in the order the code accesses them. -/
theorem ty_copy (j : Addr) {st : List Nat} {ss : List Int} {lt : List Nat} (a b : Nat) (ha : a < st.length)
    (hb : b < st.length) :
    jTypes j st ss lt ⊢ ∃ ps pq : Addr, ⌜pq.toNat % 4 = 0⌝ ∗
      ptsN (j + 320#64) (.own 1) rwPerm 8 ps ∗ ptsN (j + 328#64) (.own 1) rwPerm 8 pq ∗
      (ps + BitVec.ofNat 64 a) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 (st.getD a 0)⟩ ∗
      ((ps + BitVec.ofNat 64 a) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 (st.getD a 0)⟩ -∗
        ∃ b0 : Byte, (ps + BitVec.ofNat 64 b) ↦ₘ{.own 1} ⟨rwPerm, b0⟩ ∗
        ((ps + BitVec.ofNat 64 b) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 (st.getD a 0)⟩ -∗
          ptsN (pq + BitVec.ofNat 64 (4 * a)) (.own 1) rwPerm 4 (BitVec.ofInt 32 (ss.getD a (-1))) ∗
          (ptsN (pq + BitVec.ofNat 64 (4 * a)) (.own 1) rwPerm 4 (BitVec.ofInt 32 (ss.getD a (-1))) -∗
            ∃ w0 : W, ptsN (pq + BitVec.ofNat 64 (4 * b)) (.own 1) rwPerm 4 w0 ∗
            (ptsN (pq + BitVec.ofNat 64 (4 * b)) (.own 1) rwPerm 4 (BitVec.ofInt 32 (ss.getD a (-1))) -∗
              ptsN (j + 320#64) (.own 1) rwPerm 8 ps -∗ ptsN (j + 328#64) (.own 1) rwPerm 8 pq -∗
              jTypes j (st.set b (st.getD a 0)) (ss.set b (ss.getD a (-1))) lt)))) := by
  unfold jTypes
  iintro ⟨%ps, %pq, %pl, %hinv, Hps, Hpq, Hpl, Ms, Mq, Ml⟩
  have hinv' := tyInv_copy (b := b) hinv ha
  have hka : a < ss.length := by rw [hinv.1]; exact ha
  have hkb : b < ss.length := by rw [hinv.1]; exact hb
  unfold mblock
  icases Ms with ⟨%hm, M1, M2, Hb⟩
  icases Mq with ⟨%hmq, Q1, Q2, Hq⟩
  iexists ps; iexists pq
  isplitr; · ipureintro; have := hmq.1; omega
  iframe Hps Hpq
  ihave ⟨Ha, Wa⟩ := bytesQ_read _ a ps (by simp; omega) $$ Hb
  rw [getD_map8]
  iframe Ha
  iintro Ha
  ihave Hb := Wa $$ Ha
  ihave ⟨Hb', Wb⟩ := bytesQ_write _ b ps (by simp; omega) $$ Hb
  iexists _; iframe Hb'
  iintro Hb'
  ihave Hb := Wb $$ %(BitVec.ofNat 8 (st.getD a 0)) Hb'
  ihave ⟨Hwa, Hqa⟩ := code_upd (ss.map (BitVec.ofInt 32)) [] pq a (by simpa using hka) $$ [Hq]
  · rw [List.append_nil]; iexact Hq
  rw [getD_mapI ss a hka]
  iframe Hwa
  iintro Hwa
  ihave Hq := Hqa $$ %(BitVec.ofInt 32 (ss.getD a (-1))) Hwa
  rw [← getD_mapI ss a hka, List.set_getElem_self]
  ihave ⟨Hwb, Hqb⟩ := code_upd (ss.map (BitVec.ofInt 32)) [] pq b (by simpa using hkb) $$ Hq
  iexists _; iframe Hwb
  iintro Hwb Hps Hpq
  rw [getD_mapI ss a hka]
  ihave Hq := Hqb $$ %(BitVec.ofInt 32 (ss.getD a (-1))) Hwb
  iexists ps; iexists pq; iexists pl
  iframe Hps Hpq Hpl Ml
  isplitr; · ipureintro; exact hinv'
  isplitl [M1 M2 Hb]
  · isplitr; · ipureintro; simpa using hm
    simp only [List.length_set]; iframe M1 M2
    rw [map8_set]; iexact Hb
  isplitr; · ipureintro; simpa [codeBytes_length] using hmq
  simp only [List.length_set]; iframe Q1 Q2
  rw [List.append_nil, ← List.map_set]
  iexact Hq

set_option maxHeartbeats 8000000 in
theorem w_setGlobal {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {g d : Nat}
    (hn : 44 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 g)
    (h12 : y 12 = BitVec.ofNat 64 d) (hg : g < 65536) (hd1 : 1 ≤ d)
    (hd : e.i.fc.nlocals + d < 2 ^ 20) (hl : s.buf.length + 11 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_set_global#64 y f s (genSetGlobal g (d : Int)) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ HW K
  unfold genSetGlobal
  rw [exec_bind, show (d : Int) - 1 = ((d - 1 : Nat) : Int) by omega]
  ihave ⟨Hf, HW⟩ := (gW_push 4 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, -⟩ := slots_succ.1 $$ Hf
  rinit y
  have hsp0 := hc.sp
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have h12' : z 12 = BitVec.ofNat 64 (d - 1) := by
    rw [h12, show d = d - 1 + 1 by omega]; exact sext_pred (by omega)
  have hp := w_ldstack (e := e) (Φ := Φ) (n := n - 4) (y := z) (f := f) (s := s) (rd := T0) (k := d - 1)
    (by omega) (by omega) hc h11 h12' (by decide) (by omega) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rw [r2]; bv_omega) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  rcarry hcl
  sl_steps Hc
  all_goals try bv_omega
  sl_regs z2 hz2
  rcarry hz2
  have h13 : z2 13 = BitVec.ofInt 64 ((g : Int) * 8) := by
    rw [r13, ls_e2 (by omega), show ((g : Int) * 8) = ((8 * g : Nat) : Int) by omega, BitVec.ofInt_natCast]
  have hc2 : GC e z2 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
  have hret : Clobbers y z2 callerSaved := by rret
  have hl1 : (exec (loadStack T0 ((d - 1 : Nat) : Int)) e.i s).2.buf.length + 7 < 2 ^ 28 := by
    rw [loadStack_exec, exec_LDX (by decide) (by decide) _ (by omega) (by omega)]
    have := ldx_len' T0 S1 (((e.i.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) * 8) (by omega) (by omega)
    simp only [List.length_append]; omega
  ihave HW := gW_congr (sp' := y 2 - 32#64) (by bv_omega) rfl $$ HW
  sl_step Hc
  iapply gspec_tail hret r1 (by rfacts; bv_omega)
    (w_sdx (e := e) (Φ := Φ) (n := n) (f := f) (rd := T0) (base := S7) (by omega) hn' hc2 r11 r12 h13 (by decide) (by decide)
      (by omega) (by omega) hl1) $$ [] [HW F0 F1 F2 F3] K
  · unfold gP; iframe Hc HR HΦ Hfi
  · iapply (gW_push 4 (by omega) hn').2
    rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
    isplitl [F0 F1 F2 F3]
    · iapply slots4_close (a := y 2); iframe F0
      isplitl [F1]; · iapply ptsN_mv (by bv_omega) $$ F1
      isplitl [F2]; · iapply ptsN_mv (by bv_omega) $$ F2
      iapply ptsN_mv (by bv_omega) $$ F3
    · iapply gW_congr (by bv_omega) rfl $$ HW

set_option maxHeartbeats 8000000 in
theorem w_dup {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {d : Nat}
    (hn : 44 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 d) (hd1 : 1 ≤ d)
    (hds : d < s.stype.length) (hd : e.i.fc.nlocals + d < 2 ^ 20) (hl : s.buf.length + 11 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_dup#64 y f s (genDup (d : Int)) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ HW K
  ihave #Hnl := gRo_nl $$ Hfi
  unfold genDup dupStep
  rw [exec_bind, show (d : Int) - 1 = ((d - 1 : Nat) : Int) by omega]
  ihave ⟨Hf, HW⟩ := (gW_push 4 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, -⟩ := slots_succ.1 $$ Hf
  rinit y
  have hsp0 := hc.sp
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have h12' : z 12 = BitVec.ofNat 64 (d - 1) := by
    rw [r12, show d = d - 1 + 1 by omega]; exact sext_pred (by omega)
  have hp := w_ldstack (e := e) (Φ := Φ) (n := n - 4) (y := z) (f := f) (s := s) (rd := T0) (k := d - 1)
    (by omega) (by omega) hc h11 h12' (by decide) (by omega) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rw [r2]; bv_omega) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  rcarry hcl
  rw [loadStack_exec, exec_LDX (show T0 < 32 by decide) (show S1 < 32 by decide) _ (by omega) (by omega)]
  have hlx := ldx_len' T0 S1 (((e.i.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) * 8) (by omega) (by omega)
  generalize hs1 : ({ s with buf := s.buf ++ ldxCode T0 S1 (((e.i.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) * 8) } : JS) = s1
  have hst : s1.stype = s.stype := by rw [← hs1]
  have hl1 : s1.buf.length ≤ s.buf.length + 4 := by rw [← hs1]; simp; omega
  simp only [exec_bind, stackOff_exec, exec_modify]
  rw [← e.hfc]
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR
  icases HG with ⟨Hos, HS, He, HA, HJC, HF, HX, HM, HD, HB⟩
  have hj := e.hj
  have hy8 : y1 8 = e.j ∧ True := ⟨r8, trivial⟩
  rw [← r8] at hj ⊢
  sl_step Hc with HX
  all_goals try bv_omega
  sl_steps Hc
  sl_step Hc with Hnl
  all_goals try (have := e.hfp; bv_omega)
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z2 hz2
  rcarry hz2
  rw [stk_off hd] at r13
  have ho : -2 ^ 31 ≤ ((e.i.fc.nlocals : Int) + d) * 8 ∧ ((e.i.fc.nlocals : Int) + d) * 8 < 2 ^ 31 := by omega
  have hc2 : GC e z2 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
  have hsd := w_sdx (e := e) (Φ := Φ) (n := n - 4) (y := z2) (f := f) (s := s1) (rd := T0) (base := S1)
    (off := ((e.i.fc.nlocals : Int) + d) * 8) (by omega) (by omega) hc2 r11 r12 r13 (by decide) (by decide)
    ho.1 ho.2 (by omega)
  unfold GSpec gP at hsd
  rw [hy8.1]
  iapply hsd $$ [] [Hs Hos HS He HA HJC HF HX HM HD HB]
  · iframe Hc HR HΦ Hfi
  · iapply gW_close; unfold gR; rw [r2]
    iframe Hos HS He HA HJC HF HX HM HD HB
    iapply slots_mv (by bv_omega) $$ Hs
  iintro %y2 %⟨hcl, -⟩ HW
  rcarry hcl
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  rw [exec_SDX (by decide) (by decide) _ (by omega) (by omega)]
  dsimp only
  ihave ⟨%ps, %pq, %hpq, Hps, Hpq, Ha, Hcl⟩ := ty_copy (e.j) (d - 1) d (by rw [hst]; omega) (by rw [hst]; omega) $$ HT
  sl_steps Hc
  all_goals try (have := e.hj; bv_omega)
  sl_step Hc with Ha
  all_goals try (rfacts; bv_omega)
  ihave ⟨%b0, Hb, Hcl⟩ := Hcl $$ Ha
  sl_step Hc with Hb
  all_goals try (rfacts; bv_omega)
  ihave ⟨Hw, Hcl⟩ := Hcl $$ Hb
  sl_steps Hc
  all_goals try (have := e.hj; bv_omega)
  sl_step Hc with Hw
  all_goals try (rw [r9, shl2]; bv_omega)
  all_goals try (rfacts; bv_omega)
  ihave ⟨%w4, Hw4, Hcl⟩ := Hcl $$ Hw
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc with Hw4
  all_goals try (rw [r9, shl2]; done)
  all_goals try (rfacts; bv_omega)
  rw [show ∀ x : BitVec 32, BitVec.extractLsb' 0 32 (BitVec.signExtend 64 x) = x by intro x; bv_decide]
  sl_steps Hc
  sl_regs z3 hz3
  rcarry hz3
  sl_step Hc
  rw [r1]
  iapply K $$ %z3 %⟨by rret, trivial⟩
  ihave HT := Hcl $$ Hw4 Hps Hpq
  iapply (gW_push 4 (by omega) hn').2
  rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
  isplitl [F0 F1 F2 F3]
  · iapply slots4_close (a := y 2); iframe F0
    isplitl [F1]; · iapply ptsN_mv (by bv_omega) $$ F1
    isplitl [F2]; · iapply ptsN_mv (by bv_omega) $$ F2
    iapply ptsN_mv (by bv_omega) $$ F3
  iapply gW_close
  unfold gR jCore
  dsimp only
  simp only [Int.toNat_natCast]
  rw [show (S1 : Nat) = 9 from rfl]
  iframe Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB
  isplitl [Hs]
  · iapply slots_mv (by bv_omega) $$ Hs
  ipureintro; tl_close

/-- Registers `gen_dup2`'s loop body may change. -/
def dupL : List Nat := [1, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 28, 29, 30, 31]

set_option maxHeartbeats 16000000 in
/-- One iteration of `gen_dup2`'s loop (`+0x28` to the `bne` at `+0x88`): copy slot `a` to slot `a + 2`. -/
theorem dup2_it {e : GEnv} {Φ : Byte → IP} {m : Nat} {z f : Nat → BitVec 64} {st : JS} {sp : Addr} {a b : Nat} (hb : b = a + 2)
    (hm : 40 ≤ m) (hm' : m < 2 ^ 60) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = sp)
    (hsp : sp.toNat % 16 = 0) (r9 : z 9 = e.j) (r8 : z 8 = BitVec.ofNat 64 a)
    (r18 : z 18 = BitVec.ofNat 64 b) (hds : a + 2 < st.stype.length)
    (hd : e.i.fc.nlocals + a + 2 < 2 ^ 20) (hl : st.buf.length + 11 < 2 ^ 28) :
    ⊢ gP e Φ -∗ gW e m sp st -∗
      (∀ z', ⌜Clobbers z z' dupL ∧ z' 8 = BitVec.ofNat 64 (a + 1) ∧ z' 18 = BitVec.ofNat 64 (b + 1)⌝ -∗
        gW e m sp (dupSt e.i a b st) -∗ WP (AExpr.run ⟨&gen_dup2+0x88#64, z', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_dup2+0x28#64, z, f⟩) {{ Φ }} := by
  subst hb
  unfold gP
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ HW K
  ihave #Hnl := gRo_nl $$ Hfi
  rw [← e.hfc]
  rinit z
  sl_steps Hc
  sl_step Hc
  sl_regs zA hzA
  rcarry hzA
  have hc : GC e zA := ⟨by assumption, by assumption, by rfacts; exact hsp, by assumption⟩
  have hp := w_ldstack (e := e) (Φ := Φ) (n := m) (y := zA) (f := f) (s := st) (rd := T0) (k := a)
    hm hm' hc (by assumption) (by assumption) (by decide) (by omega) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rw [r2]) rfl $$ HW
  iintro %yA1 %⟨hcl, -⟩ HW
  rcarry hcl
  ihave HW := gW_congr (s' := { st with buf := st.buf ++ ldxCode T0 S1 (((e.i.fc.nlocals : Int) + (a : Int)) * 8) })
    rfl (by rw [loadStack_exec, exec_LDX (by decide) (by decide) _ (by omega) (by omega)]) $$ HW
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR
  icases HG with ⟨Hos, HS, He, HA, HJC, HF, HX, HM, HD, HB⟩
  have hj := e.hj
  have hy9 : yA1 9 = e.j ∧ True := ⟨r9, trivial⟩
  rw [← r9] at hj ⊢
  sl_step Hc with HX
  all_goals try bv_omega
  sl_steps Hc
  sl_step Hc with Hnl
  all_goals try (have := e.hfp; bv_omega)
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs zA2 hzA2
  rcarry hzA2
  rw [sext_addw (b := a + 2) _ (by bv_omega) (by omega), BitVec.add_comm, stk_off (by omega)] at r13
  have ho : -2 ^ 31 ≤ ((e.i.fc.nlocals : Int) + ((a + 2 : Nat) : Int)) * 8 ∧
      ((e.i.fc.nlocals : Int) + ((a + 2 : Nat) : Int)) * 8 < 2 ^ 31 := by omega
  have := ldx_len' T0 S1 (((e.i.fc.nlocals : Int) + (a : Int)) * 8) (by omega) (by omega)
  have hcc : GC e zA2 := ⟨by assumption, by assumption, by rfacts; exact hsp, by assumption⟩
  have hsd := w_sdx (e := e) (Φ := Φ) (n := m) (y := zA2) (f := f)
    (s := { st with buf := st.buf ++ ldxCode T0 S1 (((e.i.fc.nlocals : Int) + (a : Int)) * 8) })
    (rd := T0) (base := S1) (off := ((e.i.fc.nlocals : Int) + ((a + 2 : Nat) : Int)) * 8) hm hm' hcc
    (by assumption) (by assumption) (by assumption) (by decide) (by decide) ho.1 ho.2
    (by simp only [List.length_append]; omega)
  unfold GSpec gP at hsd
  rw [hy9.1]
  iapply hsd $$ [] [Hs Hos HS He HA HJC HF HX HM HD HB]
  · iframe Hc HR HΦ Hfi
  · iapply gW_close; unfold gR; try rw [r2]
    iframe Hos HS He HA HJC HF HX HM HD HB
    iapply slots_mv (by first | rfl | (rfacts; bv_omega) | bv_omega) $$ Hs
  iintro %yA2 %⟨hcl, -⟩ HW
  rcarry hcl
  ihave HW := gW_congr (s' := { st with
      buf := st.buf ++ ldxCode T0 S1 (((e.i.fc.nlocals : Int) + (a : Int)) * 8) ++
        sdxCode T0 S1 (((e.i.fc.nlocals : Int) + ((a + 2 : Nat) : Int)) * 8) })
    rfl (by rw [exec_SDX (by decide) (by decide) _ (by omega) (by omega)]) $$ HW
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  dsimp only at *
  ihave ⟨%ps, %pq, %hpq, Hps, Hpq, Ha, Hcl⟩ := ty_copy (e.j) a (a + 2) (by omega) (by omega) $$ HT
  sl_steps Hc
  all_goals try (have := e.hj; bv_omega)
  sl_step Hc with Ha
  all_goals try (rfacts; bv_omega)
  ihave ⟨%b0, Hb, Hcl⟩ := Hcl $$ Ha
  sl_steps Hc
  sl_step Hc with Hb
  all_goals try (rfacts; bv_omega)
  ihave ⟨Hw, Hcl⟩ := Hcl $$ Hb
  sl_steps Hc
  all_goals try (have := e.hj; bv_omega)
  sl_step Hc with Hw
  all_goals try (rw [r18, shl2]; bv_omega)
  all_goals try (rfacts; bv_omega)
  ihave ⟨%w6, Hw6, Hcl⟩ := Hcl $$ Hw
  sl_step Hc with Hw6
  all_goals try (rw [r18, shl2]; done)
  all_goals try (rfacts; bv_omega)
  rw [show ∀ x : BitVec 32, BitVec.extractLsb' 0 32 (BitVec.signExtend 64 x) = x by intro x; bv_decide]
  ihave HT := Hcl $$ Hw6 Hps Hpq
  sl_regs zA3 hzA3
  rcarry hzA3
  rw [sext_addw (b := a + 1) _ (by bv_omega) (by omega)] at r8
  rw [show BitVec.ofNat 64 (a + 2) + 1#64 = BitVec.ofNat 64 (a + 2 + 1) by bv_omega] at r18
  have hcz : Clobbers z zA3 dupL := by
    apply clob_close hclT
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, _root_.and_true]
    and_intros
    all_goals first
      | exact fun hn => absurd (by decide) hn
      | (intro _; rfacts; done)
      | (intro _; rfacts; bv_omega)
  iapply K $$ %zA3 %⟨hcz, r8, r18⟩
  iapply gW_close; unfold gR jCore dupSt
  dsimp only
  iframe Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB
  iapply slots_mv (by first | rfl | (rfacts; bv_omega) | bv_omega) $$ Hs

set_option maxHeartbeats 16000000 in
theorem w_dup2 {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {d : Nat}
    (hn : 46 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 d) (hd1 : 2 ≤ d)
    (hds : d + 1 < s.stype.length) (hd : e.i.fc.nlocals + d + 1 < 2 ^ 20) (hl : s.buf.length + 22 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_dup2#64 y f s (genDup2 (d : Int)) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ HW K
  unfold genDup2
  rw [exec_bind, show (d : Int) - 2 = ((d - 2 : Nat) : Int) by omega,
    show (d : Int) - 1 = ((d - 1 : Nat) : Int) by omega, show (d : Int) + 1 = ((d + 1 : Nat) : Int) by omega,
    exec_dupStep (by omega) (by omega), exec_dupStep (by omega) (by omega)]
  have hl2 : (dupSt e.i (d - 2) d s).buf.length ≤ s.buf.length + 11 := by
    unfold dupSt; simp only [List.length_append]
    have := ldx_len' T0 S1 (((e.i.fc.nlocals : Int) + ((d - 2 : Nat) : Int)) * 8) (by omega) (by omega)
    have := sdx_len' T0 S1 (((e.i.fc.nlocals : Int) + ((d : Nat) : Int)) * 8) (by omega) (by omega)
    omega
  have hs2 : (dupSt e.i (d - 2) d s).stype.length = s.stype.length := by unfold dupSt; simp
  ihave ⟨Hf, HW⟩ := (gW_push 6 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, F4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, F5⟩, -⟩ := slots_succ.1 $$ Hf
  rinit y
  have hsp0 := hc.sp
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_regs zA hzA
  rcarry hzA
  rw [sext_addw (b := d - 2) _ (by bv_omega) (by omega)] at r8
  rw [sext_ext_ofNat (by omega)] at r19
  have hp := dup2_it (e := e) (Φ := Φ) (m := n - 6) (z := zA) (f := f) (st := s) (sp := y 2 + 18446744073709551568#64) (a := d - 2) (b := d) (by omega)
    (by omega) (by omega) (by assumption) (by assumption) r2 (by bv_omega) (by assumption) r8
    r18 (by omega) (by omega) (by omega)
  unfold gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by bv_omega) rfl $$ HW
  iintro %zB %⟨hcl, a8, a18⟩ HW
  rcarry hcl
  sl_step Hc
  rw [if_pos (by rw [a8, r19]; intro h; have := congrArg BitVec.toNat h; simp at this; omega)]
  have hp := dup2_it (e := e) (Φ := Φ) (m := n - 6) (z := zB) (f := f) (st := dupSt e.i (d - 2) d s)
    (sp := y 2 + 18446744073709551568#64) (a := d - 1) (b := d + 1) (by omega) (by omega) (by omega) (by assumption) (by assumption) (by first | assumption | (rfacts; bv_omega))
    (by bv_omega) (by assumption) (by rw [a8]; congr 1; omega)
    a18 (by rw [hs2]; omega) (by omega) (by omega)
  unfold gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iexact HW
  iintro %zC %⟨hcl, b8, b18⟩ HW
  rcarry hcl
  sl_step Hc
  rw [if_neg (by rw [b8, r19, show d - 1 + 1 = d by omega]; simp)]
  sl_steps Hc
  all_goals try bv_omega
  sl_regs zD hzD
  rcarry hzD
  sl_step Hc
  rw [r1]
  iapply K $$ %zD %⟨by rret, trivial⟩
  iapply (gW_push 6 (by omega) hn').2
  rw [show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl]
  isplitl [F0 F1 F2 F3 F4 F5]
  · iapply slots6_close (a := y 2 - 48#64); iframe F0 F1 F2 F3 F4 F5
  iapply gW_congr (by bv_omega) rfl $$ HW


end SafeJIT.Jit
