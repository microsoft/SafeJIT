import SafeJIT.RV.Jit.GCond

/-! `gen_get_length`. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def glTail (st : Nat) (k : Int) : JM Unit :=
  if st ≠ S_ARRAY then do
    callHelper H_GET_LENGTH
    storeStack A0 k AT_UNKNOWN
  else do
    guardArray A0 k
    LWU A3 A0 AR_LEN
    boxInt A3
    storeStack A3 k AT_INT

theorem genGL_eq {pc d : Nat} (hd1 : 1 ≤ d) :
    genGetLength pc (d : Int) = (do
      loadStack A0 ((d - 1 : Nat) : Int)
      let i ← read
      glTail (strategy i pc) ((d - 1 : Nat) : Int)) := by
  have hk : (d : Int) - 1 = ((d - 1 : Nat) : Int) := by omega
  unfold genGetLength glTail
  rw [hk]

theorem ga_facts (r k : Nat) (i : JIn) (s : JS) :
    (exec (guardArray r (k : Int)) i s).2.stype.length = s.stype.length ∧
      (exec (guardArray r (k : Int)) i s).2.buf.length ≤ s.buf.length + 8 ∧
      (exec (guardArray r (k : Int)) i s).2.fix = s.fix := by
  by_cases h : s.stype.getD k 0 = AT_ARRAY
  · rw [exec_guardArray_pos r k i s h]; simp
  · rw [exec_guardArray_neg r k i s h, exec_refine']
    unfold refineRes refineTy gaS1 deoptRes
    repeat' split
    all_goals simp
    all_goals omega

theorem lwu_len : LWU A3 A0 AR_LEN = put 0x456683#32 := rfl

variable [G : EngineGS] [GDeps]

theorem slots4_close' {a : Addr} {w0 w1 w2 w3 : BitVec 64} :
    ptsN a (.own 1) rwPerm 8 w0 ∗ ptsN (a + 8) (.own 1) rwPerm 8 w1 ∗ ptsN (a + 8 + 8) (.own 1) rwPerm 8 w2 ∗
      ptsN (a + 8 + 8 + 8) (.own 1) rwPerm 8 w3 ⊢ slots a 4 := by
  iintro ⟨F0, F1, F2, F3⟩
  iapply slots_succ.2; isplitl [F0]; · iexists _; iexact F0
  iapply slots_succ.2; isplitl [F1]; · iexists _; iexact F1
  iapply slots_succ.2; isplitl [F2]; · iexists _; iexact F2
  iapply slots_succ.2; isplitl [F3]; · iexists _; iexact F3
  simp only [slots]; iempintro

-- The `store_stack` tail call from state `s2`.
set_option hygiene false in
local macro "gl_tail " rs:term ", " ty:term ", " st:term : tactic => `(tactic| (
  sl_steps Hc
  all_goals try bv_omega
  sl_regs zt hzt
  rcarry hzt
  have hret : Clobbers y zt callerSaved := by rret
  have hs := w_storeStack (e := e) (Φ := Φ) (n := n) (y := zt) (f := f) (rs := $rs) (k := d - 1)
    (t := $ty) (s := $st)
    (by omega) hn' ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rfacts; try rfl) (by rfacts) (by rfacts; try rfl) (by decide) (by omega) (by omega) (by decide) (by omega)
  unfold GSpec gP at hs
  sl_step Hc
  iapply hs $$ [] [HW F0 F1 F2 F3]
  · iframe Hc HR HΦ Hfi
  · rw [r2]
    iapply (gW_push 4 (by omega) hn').2
    rw [show BitVec.ofNat 64 (4 * 8) = 32#64 from rfl,
      show y 2 + 18446744073709551584#64 + 32#64 = y 2 by bv_omega]
    isplitl [F0 F1 F2 F3]
    · iapply slots4_close' (a := y 2 - 32#64)
      iframe F0 F1 F2 F3
    · iapply gW_congr (by bv_omega) rfl $$ HW
  iintro %y5 %⟨hcl5, -⟩ HW
  rw [r1]
  iapply K $$ %y5 %⟨hret.trans hcl5, trivial⟩
  iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW))

set_option maxHeartbeats 32000000 in
theorem w_getLength {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {pc d : Nat}
    (hn : 56 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 pc)
    (h12 : y 12 = BitVec.ofNat 64 d) (hpc : pc < e.fi.fc.len) (hd1 : 1 ≤ d)
    (hd : e.i.fc.nlocals + d < 2 ^ 20) (hds : d ≤ s.stype.length)
    (hl : s.buf.length + 42 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_get_length#64 y f s (genGetLength pc (d : Int)) noRes := by
  rw [genGL_eq hd1]
  have ho : e.i.fc.byte pc = (e.fi.fc.code.getD pc 0).toNat := by rw [e.hfc]; rfl
  have hb : fbAt e.i pc = (e.i.fb.getD pc 0).toNat := rfl
  unfold GSpec gP
  rw [exec_bind, exec_bind, exec_read]
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ HW K
  ihave ⟨%hloc, HW⟩ := gW_loc $$ HW
  ihave ⟨Hf, HW⟩ := (gW_push 4 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (4 * 8) = 32#64 from rfl]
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
  replace r9 : z 9 = BitVec.ofNat 64 (d - 1) := by rw [r9]; exact sext_pred' (by omega) (by omega)
  have hp := w_ldstack (e := e) (Φ := Φ) (n := n - 4) (y := z) (f := f) (s := s) (rd := A0) (k := d - 1)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by assumption) (by rw [h12]; exact sext_pred' (by omega) (by omega)) (by decide) (by omega) (by (try simp only); omega) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  rcarry hcl
  have ⟨hL1t, hL1l⟩ := ls_facts (rd := A0) (k := d - 1) e.i s (by decide) (by omega) hloc
  have hL1f := ls_fix (rd := A0) (k := d - 1) e.i s (by decide) (by omega)
  generalize (exec (loadStack A0 ((d - 1 : Nat) : Int)) e.i s).2 = s1 at hL1t hL1l hL1f ⊢
  ihave #Hfb := gRo_fb $$ Hfi
  ihave #⟨Hcp, Hcb⟩ := gRo_code $$ Hfi
  have hfbl := e.hfbl
  ihave ⟨Ha, Wa⟩ := bytesQ_read _ pc e.fi.codeP (by unfold FnCode.len at hpc; omega) $$ Hcb
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR
  icases HG with ⟨Hos, HS, He, HA, HJC, HF, HX, HM, HD, HB, %hTL⟩
  ihave ⟨Hb, Wb⟩ := bytesQ_read _ pc e.fbp (by omega) $$ HB
  have hj := e.hj
  rw [← hc.r10] at hj
  sl_step Hc with HX
  all_goals try exact hj
  all_goals try exact hc.r10
  all_goals try exact e.hj
  all_goals try (rfacts; first | exact hj | exact e.hj)
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc with Hfb
  all_goals try (have := e.hfp; bv_omega)
  sl_step Hc with Hcp
  all_goals try (have := e.hfp; bv_omega)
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
  iclear Ha Wa
  ihave HW : gW e (n - 4) (y 2 + 18446744073709551584#64) s1 $$ [Hs Hos HS He HA HJC HF HX HM HD HB]
  · unfold gW gR; iframe Hs Hos HS He HA HJC HF HX HM HD HB; ipureintro; exact hTL
  have hsl := strategy_le e.i pc
  generalize strategy e.i pc = st at *
  sl_steps Hc
  sl_step Hc
  sl_cases c
  · have hst4 : st = 4 := by
      (try simp only [updX] at c); (try simp at c); (try rw [hst] at c)
      exact (bv_small_eq (by omega) (by decide)).1 c
    unfold glTail; simp only [S_ARRAY]
    rw [if_neg (by omega), exec_bind]
    sl_steps Hc
    sl_step Hc
    sl_regs zb hzb
    rcarry hzb
    have hp := w_guardArray (e := e) (Φ := Φ) (n := n - 4) (y := zb) (f := f) (s := s1) (r := A0) (k := d - 1)
      (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      (by rfacts; try rfl) (by rfacts) (by decide) (by rw [hL1t]; omega) (by omega)
    unfold GSpec gP at hp
    iapply hp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
    iintro %yb %⟨hcl, -⟩ HW
    rcarry hcl
    have ⟨hGt, hGl, hGf⟩ := ga_facts A0 (d - 1) e.i s1
    generalize (exec (guardArray A0 ((d - 1 : Nat) : Int)) e.i s1).2 = s2 at hGt hGl hGf ⊢
    rw [exec_bind, lwu_len, exec_put, exec_bind, exec_boxInt']
    sl_steps Hc
    sl_step Hc
    sl_regs zp hzp
    rcarry hzp
    have hpt := w_put (e := e) (Φ := Φ) (n := n - 4) (y := zp) (f := f) (s := s2)
      (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by omega)
    rw [show (zp 11).setWidth 32 = 0x456683#32 by rfacts; rfl] at hpt
    unfold GSpec gP at hpt
    iapply hpt $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
    iintro %yd %⟨hcl, -⟩ HW
    rcarry hcl
    rw [exec_put]
    sl_steps Hc
    sl_step Hc
    sl_regs zx hzx
    rcarry hzx
    have hbx := w_boxInt (e := e) (Φ := Φ) (n := n - 4) (y := zx) (f := f) (r := A3)
      (s := { s2 with buf := s2.buf ++ [0x456683#32] })
      (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      (by rfacts; try rfl) (by decide) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    unfold GSpec gP at hbx
    iapply hbx $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
    iintro %yx %⟨hcl, -⟩ HW
    rcarry hcl
    rw [exec_boxInt']
    generalize hs3 : { { s2 with buf := s2.buf ++ [0x456683#32] } with
      buf := { s2 with buf := s2.buf ++ [0x456683#32] }.buf ++ bxW A3 } = s3
    have hT : s3.stype.length = s.stype.length := by subst hs3; show s2.stype.length = _; rw [hGt, hL1t]
    have hB : s3.buf.length ≤ s.buf.length + 26 := by
      subst hs3; simp only [bxW, List.length_append, List.length_cons, List.length_nil]; omega
    gl_tail A3, AT_INT, s3
  have hst4 : st ≠ 4 := fun h => c (by (try simp only [updX]); (try simp); (try rw [hst]); (try rw [h]); (try rfl))
  unfold glTail; simp only [S_ARRAY]
  rw [if_pos hst4, exec_bind, exec_callHelper']
  sl_steps Hc
  sl_step Hc
  sl_regs zb hzb
  rcarry hzb
  have hch := w_callHelper (e := e) (Φ := Φ) (n := n - 4) (y := zb) (f := f) (h := H_GET_LENGTH) (s := s1)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rfacts; try rfl) (by decide) (by omega)
  unfold GSpec gP at hch
  iapply hch $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %yc %⟨hcl, -⟩ HW
  rcarry hcl
  rw [exec_callHelper']
  generalize hs2 : { s1 with buf := s1.buf ++ chW e.i H_GET_LENGTH } = s2
  have hT : s2.stype.length = s.stype.length := by subst hs2; show s1.stype.length = _; rw [hL1t]
  have hB : s2.buf.length ≤ s.buf.length + 26 := by
    subst hs2; have := chW_len e.i 0; simp only [chW, List.length_append, List.length_cons, List.length_nil] at this ⊢; omega
  gl_tail A0, AT_UNKNOWN, s2

end SafeJIT.Jit
