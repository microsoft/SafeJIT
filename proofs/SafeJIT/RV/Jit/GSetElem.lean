import SafeJIT.RV.Jit.GElem

/-! `gen_set_elem`. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def seTail (st : Nat) (ka ki : Int) (vt : Nat) : JM Unit :=
  if st ≠ S_ARRAY then do
    callHelper H_SET_ELEM
    storeStack A0 ka vt
  else do
    guardArray A0 ka
    guardInt A1 ki
    LWU T0 A0 AR_LEN
    SLLI A1 A1 32
    SRLI A1 A1 32
    deoptIf BGEU A1 T0
    LD T0 A0 AR_DATA
    SLLI A1 A1 3
    ADD T0 T0 A1
    SD A2 T0 0
    storeStack A2 ka vt

theorem genSE_eq {pc d : Nat} (hd3 : 3 ≤ d) :
    genSetElem pc (d : Int) = (do
      loadStack A0 ((d - 3 : Nat) : Int)
      loadStack A1 ((d - 2 : Nat) : Int)
      loadStack A2 ((d - 1 : Nat) : Int)
      let vt ← stypeAt ((d - 1 : Nat) : Int)
      let i ← read
      seTail (strategy i pc) ((d - 3 : Nat) : Int) ((d - 2 : Nat) : Int) vt) := by
  have h1 : (d : Int) - 1 = ((d - 1 : Nat) : Int) := by omega
  have h2 : (d : Int) - 2 = ((d - 2 : Nat) : Int) := by omega
  have h3 : (d : Int) - 3 = ((d - 3 : Nat) : Int) := by omega
  unfold genSetElem seTail
  rw [h1, h2, h3]

theorem exec_stypeAt_bind {α} (k : Nat) (m : Nat → JM α) (i : JIn) (s : JS) :
    exec (do let t ← stypeAt (k : Int); m t) i s = exec (m (s.stype.getD k 0)) i s := by
  simp only [exec_bind, stypeAt, exec_get, exec_pure, Int.toNat_natCast]

theorem sext_sub3 {d : Nat} (h1 : 3 ≤ d) (h : d < 2 ^ 28) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 d + 18446744073709551613#64)) =
      BitVec.ofNat 64 (d - 3) := by
  have e : BitVec.ofNat 64 (d - 3) = BitVec.ofNat 64 d - 3#64 := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [e]
  have hx : BitVec.ofNat 64 d < 268435456#64 := by apply BitVec.lt_def.2; simp; omega
  have hx2 : 3#64 ≤ BitVec.ofNat 64 d := by apply BitVec.le_def.2; simp; omega
  generalize BitVec.ofNat 64 d = x at *
  bv_decide

theorem zext8 {v : Nat} (h : v < 256) : BitVec.setWidth 64 (BitVec.ofNat 8 v) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq; simp; omega

/-- The state after the code between the guards and `store_stack`. -/
def seS (s : JS) : JS :=
  let s1 := deoptRes BGEU A1 T0
    { s with buf := s.buf ++ [0x456283#32] ++ [0x2059593#32] ++ [0x205d593#32] }
  { s1 with buf := s1.buf ++ [0x1053283#32] ++ [0x359593#32] ++ [0xb282b3#32] ++ [0xc2b023#32] }

theorem exec_seArr (ka : Int) (vt : Nat) (i : JIn) (s : JS) :
    exec (do
      LWU T0 A0 AR_LEN
      SLLI A1 A1 32
      SRLI A1 A1 32
      deoptIf BGEU A1 T0
      LD T0 A0 AR_DATA
      SLLI A1 A1 3
      ADD T0 T0 A1
      SD A2 T0 0
      storeStack A2 ka vt) i s = exec (storeStack A2 ka vt) i (seS s) := by
  simp only [exec_bind, exec_deoptIf'', show LWU T0 A0 AR_LEN = put 0x456283#32 from rfl,
    show SLLI A1 A1 32 = put 0x2059593#32 from rfl, show SRLI A1 A1 32 = put 0x205d593#32 from rfl,
    show LD T0 A0 AR_DATA = put 0x1053283#32 from rfl, show SLLI A1 A1 3 = put 0x359593#32 from rfl,
    show ADD T0 T0 A1 = put 0xb282b3#32 from rfl, show SD A2 T0 0 = put 0xc2b023#32 from rfl, exec_put]
  rfl

theorem seS_facts (s : JS) : (seS s).stype = s.stype ∧ (seS s).buf.length ≤ s.buf.length + 8 := by
  unfold seS deoptRes
  split <;> simp <;> omega

variable [G : EngineGS] [GDeps]

-- The shared `store_stack` tail call at 0x4000de9c, from state `$st`.
set_option hygiene false in
local macro "se_tail " rs:term ", " st:term : tactic => `(tactic| (
  sl_steps Hc
  all_goals try bv_omega
  repeat (sl_pc_notin 1073799932; sl_step Hc; all_goals try bv_omega)
  sl_pc_is 1073799932
  sl_regs zt hzt
  rcarry hzt
  have hret : Clobbers y zt callerSaved := by rret
  have hs := w_storeStack (e := e) (Φ := Φ) (n := n) (y := zt) (f := f) (rs := $rs) (k := d - 3)
    (t := vt) (s := $st)
    (by omega) hn' ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rfacts; try rfl) (by rfacts) (by rfacts; try exact zext8 hty) (by decide) (by omega) (by omega) (by omega) (by omega)
  unfold GSpec gP at hs
  sl_step Hc
  iapply hs $$ [] [HW F0 F1 F2 F3 F4 F5]
  · iframe Hc HR HΦ Hfi
  · rw [r2]
    iapply (gW_push 6 (by omega) hn').2
    rw [show BitVec.ofNat 64 (6 * 8) = 48#64 from rfl,
      show y 2 + 18446744073709551568#64 + 48#64 = y 2 by bv_omega]
    isplitl [F0 F1 F2 F3 F4 F5]
    · iapply slots6_close (a := y 2 - 48#64)
      iframe F0 F1 F2 F3 F4 F5
    · iapply gW_congr (by bv_omega) rfl $$ HW
  iintro %y5 %⟨hcl5, -⟩ HW
  rw [r1]
  iapply K $$ %y5 %⟨hret.trans hcl5, trivial⟩
  iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW))

-- A `put(j, $w)` call from state `$st`.
set_option hygiene false in
local macro "se_put " w:term ", " st:term : tactic => `(tactic| (
  sl_steps Hc
  sl_step Hc
  sl_regs zp hzp
  rcarry hzp
  have hpt := w_put (e := e) (Φ := Φ) (n := n - 6) (y := zp) (f := f) (s := $st)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by (try simp only [List.length_append, List.length_cons, List.length_nil]); omega)
  rw [show (zp 11).setWidth 32 = $w by rfacts; rfl] at hpt
  unfold GSpec gP at hpt
  iapply hpt $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %yd %⟨hcl, -⟩ HW
  rcarry hcl
  ihave HW := gW_congr rfl (congrArg Prod.snd (exec_put _ _ _)) $$ HW))

-- A `load_stack(j, $rd, $k)` call from state `$st`.
set_option hygiene false in
local macro "se_ld " rd:term ", " k:term ", " st:term : tactic => `(tactic| (
  sl_steps Hc
  sl_step Hc
  sl_regs zl hzl
  rcarry hzl
  have hp := w_ldstack (e := e) (Φ := Φ) (n := n - 6) (y := zl) (f := f) (s := $st) (rd := $rd) (k := $k)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rfacts; try rfl) (by rfacts) (by decide) (by omega) (by first | omega | (rw [hL1t]; omega) | (rw [hL2t, hL1t]; omega)) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %yl %⟨hcl, -⟩ HW
  rcarry hcl))

set_option maxHeartbeats 32000000 in
theorem w_setElem {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {pc d : Nat}
    (hn : 58 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 pc)
    (h12 : y 12 = BitVec.ofNat 64 d) (hpc : pc < e.fi.fc.len) (hd3 : 3 ≤ d)
    (hd : e.i.fc.nlocals + d < 2 ^ 20) (hds : d ≤ s.stype.length)
    (hl : s.buf.length + 86 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_set_elem#64 y f s (genSetElem pc (d : Int)) noRes := by
  rw [genSE_eq hd3]
  have ho : e.i.fc.byte pc = (e.fi.fc.code.getD pc 0).toNat := by rw [e.hfc]; rfl
  have hb : fbAt e.i pc = (e.i.fb.getD pc 0).toNat := rfl
  unfold GSpec gP
  rw [exec_bind, exec_bind, exec_bind]
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ HW K
  ihave ⟨%hloc, HW⟩ := gW_loc $$ HW
  ihave ⟨Hf, HW⟩ := (gW_push 6 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (6 * 8) = 48#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, F4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, F5⟩, -⟩ := slots_succ.1 $$ Hf
  rinit y
  have hsp0 := hc.sp
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z hz
  rcarry hz
  replace r19 : z 19 = BitVec.ofNat 64 (d - 3) := by rw [r19]; exact sext_sub3 (by omega) (by omega)
  replace r20 : z 20 = BitVec.ofNat 64 (d - 2) := by rw [r20]; exact sext_sub2 (by omega) (by omega)
  replace r9 : z 9 = BitVec.ofNat 64 (d - 1) := by rw [r9]; exact sext_pred' (by omega) (by omega)
  have hp := w_ldstack (e := e) (Φ := Φ) (n := n - 6) (y := z) (f := f) (s := s) (rd := A0) (k := d - 3)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by assumption) (by rw [h12]; exact sext_sub3 (by omega) (by omega)) (by decide) (by omega) (by (try simp only); omega) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  rcarry hcl
  have ⟨hL1t, hL1l⟩ := ls_facts (rd := A0) (k := d - 3) e.i s (by decide) (by omega) hloc
  have hloc0 := ls_loc (rd := A0) (k := ((d - 3 : Nat) : Int)) (by decide) e.i (by unfold SmallS; omega) s hloc
  generalize (exec (loadStack A0 ((d - 3 : Nat) : Int)) e.i s).2 = s0 at hL1t hL1l hloc0 ⊢
  se_ld A1, d - 2, s0
  have ⟨hL2t, hL2l⟩ := ls_facts (rd := A1) (k := d - 2) e.i s0 (by decide) (by omega) hloc0
  have hloc1 := ls_loc (rd := A1) (k := ((d - 2 : Nat) : Int)) (by decide) e.i (by unfold SmallS; omega) s0 hloc0
  generalize (exec (loadStack A1 ((d - 2 : Nat) : Int)) e.i s0).2 = s1 at hL2t hL2l hloc1 ⊢
  se_ld A2, d - 1, s1
  have ⟨hL3t, hL3l⟩ := ls_facts (rd := A2) (k := d - 1) e.i s1 (by decide) (by omega) hloc1
  generalize (exec (loadStack A2 ((d - 1 : Nat) : Int)) e.i s1).2 = s2 at hL3t hL3l ⊢
  rw [hL1t] at hL2t; rw [hL2t] at hL3t
  rw [exec_stypeAt_bind, exec_bind, exec_read]
  ihave #Hfb := gRo_fb $$ Hfi
  ihave #⟨Hcp, Hcb⟩ := gRo_code $$ Hfi
  have hfbl := e.hfbl
  ihave ⟨Ha, Wa⟩ := bytesQ_read _ pc e.fi.codeP (by unfold FnCode.len at hpc; omega) $$ Hcb
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  ihave ⟨%ps, %hty, Hps, Hk, Hcl⟩ := ty_read e.j (d - 1) (by rw [hL3t]; omega) $$ HT
  ihave ⟨Hb, Wb⟩ := bytesQ_read _ pc e.fbp (by omega) $$ HB
  have hj := e.hj
  rw [← hc.r10] at hj
  sl_step Hc with HX
  all_goals try exact hj
  all_goals try exact hc.r10
  all_goals try exact e.hj
  all_goals try (rfacts; first | exact hj | exact e.hj)
  sl_step Hc with Hps
  all_goals try (rfacts; first | exact hj | exact e.hj)
  all_goals try (rfacts; bv_omega)
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc with Hfb
  all_goals try (have := e.hfp; bv_omega)
  sl_step Hc with Hcp
  all_goals try (have := e.hfp; bv_omega)
  sl_steps Hc
  sl_step Hc with Hk
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  sl_regs z1 hz1
  rcarry hz1
  have SS := strategy_spec (x := z1) (f := f) (Φ := Φ) (dq1 := .discard) (dq2 := .own 1)
    (o := e.fi.fc.code.getD pc 0) (b := e.i.fb.getD pc 0) (i := e.i) (by assumption) (by rfacts) ho hb
  rw [r10, r11, ← e.hfb] at SS
  iapply SS $$ Hc Ha Hb
  iintro - Hb %z2 %⟨hcl, hst⟩
  rcarry hcl
  ihave HB := Wb $$ Hb
  ihave HT := Hcl $$ Hps Hk
  iclear Ha Wa
  ihave HW : gW e (n - 6) (y 2 + 18446744073709551568#64) s2 $$
      [Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB]
  · unfold gW gR jCore; iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB; ipureintro; exact hTL
  have hsl := strategy_le e.i pc
  generalize strategy e.i pc = st at *
  generalize s2.stype.getD (d - 1) 0 = vt at *
  sl_steps Hc
  sl_step Hc
  sl_cases c
  · have hst4 : st = 4 := by
      (try simp only [updX] at c); (try simp at c); (try rw [hst] at c)
      exact (bv_small_eq (by omega) (by decide)).1 c
    unfold seTail; simp only [S_ARRAY]
    rw [if_neg (by omega), exec_bind]
    sl_steps Hc
    sl_step Hc
    sl_regs zb hzb
    rcarry hzb
    have hp := w_guardArray (e := e) (Φ := Φ) (n := n - 6) (y := zb) (f := f) (s := s2) (r := A0) (k := d - 3)
      (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      (by rfacts; try rfl) (by rfacts) (by decide) (by rw [hL3t]; omega) (by omega)
    unfold GSpec gP at hp
    iapply hp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
    iintro %yb %⟨hcl, -⟩ HW
    rcarry hcl
    have ⟨hGt, hGl, _⟩ := ga_facts A0 (d - 3) e.i s2
    generalize (exec (guardArray A0 ((d - 3 : Nat) : Int)) e.i s2).2 = s3' at hGt hGl ⊢
    rw [exec_bind]
    sl_steps Hc
    sl_step Hc
    sl_regs zi hzi
    rcarry hzi
    have hp := w_guardInt (e := e) (Φ := Φ) (n := n - 6) (y := zi) (f := f) (s := s3') (r := A1) (k := d - 2)
      (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      (by rfacts; try rfl) (by rfacts) (by decide) (by rw [hGt, hL3t]; omega) (by omega)
    unfold GSpec gP at hp
    iapply hp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
    iintro %yi %⟨hcl, -⟩ HW
    rcarry hcl
    have ⟨hIt, hIl⟩ := gi_facts' A1 (d - 2) e.i s3'
    generalize (exec (guardInt A1 ((d - 2 : Nat) : Int)) e.i s3').2 = s3 at hIt hIl ⊢
    rw [exec_seArr]
    se_put 0x456283#32, s3
    se_put 0x2059593#32, { s3 with buf := s3.buf ++ [0x456283#32] }
    se_put 0x205d593#32, { s3 with buf := s3.buf ++ [0x456283#32] ++ [0x2059593#32] }
    sl_steps Hc
    sl_step Hc
    sl_regs zq hzq
    rcarry hzq
    have hdp := w_deopt (e := e) (Φ := Φ) (n := n - 6) (y := zq) (f := f)
      (s := { s3 with buf := s3.buf ++ [0x456283#32] ++ [0x2059593#32] ++ [0x205d593#32] })
      (f3 := BGEU) (rs1 := A1) (rs2 := T0)
      (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      (by rfacts; try rfl) (by rfacts; try rfl) (by rfacts; try rfl) (by decide) (by decide) (by decide)
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    unfold GSpec gP at hdp
    iapply hdp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
    iintro %yq %⟨hcl, -⟩ HW
    rcarry hcl
    ihave HW := gW_congr rfl (exec_deoptIf' _ _ _ _ _) $$ HW
    generalize hs4 : deoptRes BGEU A1 T0
      { s3 with buf := s3.buf ++ [0x456283#32] ++ [0x2059593#32] ++ [0x205d593#32] } = s4
    have h4l : s4.buf.length ≤ s3.buf.length + 4 := by
      subst hs4; unfold deoptRes; split <;> simp <;> omega
    se_put 0x1053283#32, s4
    se_put 0x359593#32, { s4 with buf := s4.buf ++ [0x1053283#32] }
    se_put 0xb282b3#32, { s4 with buf := s4.buf ++ [0x1053283#32] ++ [0x359593#32] }
    se_put 0xc2b023#32, { s4 with buf := s4.buf ++ [0x1053283#32] ++ [0x359593#32] ++ [0xb282b3#32] }
    have ⟨hSt, hSl⟩ := seS_facts s3
    have hgs : seS s3 = { s4 with buf := s4.buf ++ [0x1053283#32] ++ [0x359593#32] ++ [0xb282b3#32] ++
        [0xc2b023#32] } := by subst hs4; rfl
    rw [hgs] at hSt hSl ⊢
    clear hgs
    ihave HW := gW_congr (s' := { s4 with buf := s4.buf ++ [0x1053283#32] ++ [0x359593#32] ++ [0xb282b3#32] ++
        [0xc2b023#32] }) rfl rfl $$ HW
    generalize { s4 with buf := s4.buf ++ [0x1053283#32] ++ [0x359593#32] ++ [0xb282b3#32] ++
        [0xc2b023#32] } = sT at hSt hSl ⊢
    have hT : sT.stype.length = s.stype.length := by rw [hSt, hIt, hGt, hL3t]
    have hB : sT.buf.length ≤ s.buf.length + 74 := by omega
    se_tail A2, sT
  have hst4 : st ≠ 4 := fun h => c (by (try simp only [updX]); (try simp); (try rw [hst]); (try rw [h]); (try rfl))
  unfold seTail; simp only [S_ARRAY]
  rw [if_pos hst4, exec_bind, exec_callHelper']
  sl_steps Hc
  sl_step Hc
  sl_regs zb hzb
  rcarry hzb
  have hch := w_callHelper (e := e) (Φ := Φ) (n := n - 6) (y := zb) (f := f) (h := H_SET_ELEM) (s := s2)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rfacts; try rfl) (by decide) (by omega)
  unfold GSpec gP at hch
  iapply hch $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %yc %⟨hcl, -⟩ HW
  rcarry hcl
  ihave HW := gW_congr rfl (congrArg Prod.snd (exec_callHelper' H_SET_ELEM e.i s2)) $$ HW
  have hT : ({ s2 with buf := s2.buf ++ chW e.i H_SET_ELEM } : JS).stype.length = s.stype.length := by
    show s2.stype.length = _; rw [hL3t]
  have hB : ({ s2 with buf := s2.buf ++ chW e.i H_SET_ELEM } : JS).buf.length ≤ s.buf.length + 74 := by
    have := chW_len e.i 0; simp only [chW, List.length_append, List.length_cons, List.length_nil] at this ⊢; omega
  generalize ({ s2 with buf := s2.buf ++ chW e.i H_SET_ELEM } : JS) = sT at hT hB ⊢
  se_tail A0, sT
end SafeJIT.Jit
