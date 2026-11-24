import SafeJIT.RV.Jit.GBinopDisp

/-! `gen_cond_jump`. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def cjTail (st ty : Nat) (jw : Prop) [Decidable jw] (k : Int) (t : Nat) : JM Unit :=
  if st = S_BOOL ∨ ty = AT_BOOL then do
    guardBool A0 k
    jumpToPcUnless (if jw then BEQ else BNE) A0 S3 t
  else if st = S_INT then do
    guardInt A0 k
    jumpToPcUnless (if jw then BEQ else BNE) A0 ZERO t
  else do
    callHelper H_TRUTHY
    ANDI A0 A0 0xff
    jumpToPcUnless (if jw then BEQ else BNE) A0 ZERO t

theorem genCJ_eq {pc op d t : Nat} (hd1 : 1 ≤ d) :
    genCondJump pc op (d : Int) t = (do
      let i ← read
      loadStack A0 ((d - 1 : Nat) : Int)
      let ty ← stypeAt ((d - 1 : Nat) : Int)
      cjTail (strategy i pc) ty (op = Sep.Op.JMP_IF_TRUE) ((d - 1 : Nat) : Int) t) := by
  have hk : (d : Int) - 1 = ((d - 1 : Nat) : Int) := by omega
  unfold genCondJump cjTail
  rw [hk]

theorem cj_f3 {op : Nat} (hop : op < 256) :
    (if (0 : BitVec 64) < BitVec.ofNat 64 op + 18446744073709551581#64 then (1 : BitVec 64) else 0) =
      BitVec.ofNat 64 (if op = Sep.Op.JMP_IF_TRUE then BEQ else BNE) := by
  simp only [Sep.Op.JMP_IF_TRUE]
  by_cases ho : op = 35
  · subst ho; simp [BEQ]
  · rw [if_neg ho, if_pos]; · rfl
    have h1 : BitVec.ofNat 64 op ≠ 35#64 := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    bv_omega

theorem bv_small_eq {a v : Nat} (ha : a < 256) (hv : v < 256) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 v ↔ a = v :=
  ⟨fun h => (ofNat_eq_small (by omega) (by omega)).1 h, fun h => by rw [h]⟩

theorem ty_eq3 {a : Nat} (ha : a < 256) : BitVec.setWidth 64 (BitVec.ofNat 8 a) = 3#64 ↔ a = 3 := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · rintro rfl; rfl

theorem gb_fix (r k : Nat) (i : JIn) (s : JS) : (exec (guardBool r (k : Int)) i s).2.fix = s.fix := by
  by_cases h : s.stype.getD k 0 = AT_BOOL
  · rw [exec_guardBool_triv (by simpa using h)]
  · rw [exec_guardBool_r r k i s h, exec_refine']; simp only [refineRes, deoptRes]; split <;> rfl

theorem ls_fix {rd k : Nat} (i : JIn) (s : JS) (hrd : rd < 32) (hk : i.fc.nlocals + k < 2 ^ 20) :
    (exec (loadStack rd (k : Int)) i s).2.fix = s.fix := by
  rw [exec_loadStack hrd i (by unfold SmallS; omega)]

theorem andi_ff : ANDI A0 A0 0xff = put 0x0ff57513#32 := rfl

theorem exec_cj_pre {i : JIn} {s : JS} {k : Nat} (hk : i.fc.nlocals + k < 2 ^ 20) (m : Nat → JM Unit) :
    exec (do loadStack A0 (k : Int); let ty ← stypeAt (k : Int); m ty) i s =
      exec (m (s.stype.getD k 0)) i (exec (loadStack A0 (k : Int)) i s).2 := by
  have : (exec (loadStack A0 (k : Int)) i s).2.stype = s.stype := by
    rw [exec_loadStack (by decide) i (by unfold SmallS; omega)]
  simp only [exec_bind, stypeAt, exec_get, exec_pure, Int.toNat_natCast, this]

variable [G : EngineGS] [GDeps]

-- From the shared epilogue to the `jump_to_pc_unless` tail call, in state `s2`.
set_option hygiene false in
local macro "cj_tail " rs2:term : tactic => `(tactic| (
  sl_steps Hc
  all_goals try bv_omega
  repeat (sl_pc_notin 1073797916; sl_step Hc; all_goals try bv_omega)
  sl_pc_is 1073797916
  sl_regs zt hzt
  rcarry hzt
  have hret : Clobbers y zt callerSaved := by rret
  have hGfl : s2.fix.length = s.fix.length := by rw [hGf]
  have hs := w_jtpu (e := e) (Φ := Φ) (n := n) (y := zt) (f := f) (rs1 := A0) (rs2 := $rs2) (t := t)
    (f3 := if op = Sep.Op.JMP_IF_TRUE then BEQ else BNE) (s := s2)
    (by omega) hn' ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rfacts) (by rfacts; try rfl) (by rfacts; try rfl) (by rfacts) (by split <;> decide) (by decide) (by decide)
    (by omega) (by omega) htl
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

set_option hygiene false in
local macro "cj_bool" : tactic => `(tactic| (
  rw [exec_bind]
  sl_steps Hc
  sl_step Hc
  sl_regs zb hzb
  rcarry hzb
  have hp := w_guardBool (e := e) (Φ := Φ) (n := n - 6) (y := zb) (f := f) (s := s1) (r := A0) (k := d - 1)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rfacts; try rfl) (by rfacts) (by decide) (by rw [hL1t]; omega) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %yb %⟨hcl, -⟩ HW
  rcarry hcl
  have ⟨hGt, hGl⟩ := gb_facts A0 (d - 1) e.i s1
  have hGf := gb_fix A0 (d - 1) e.i s1
  generalize (exec (guardBool A0 ((d - 1 : Nat) : Int)) e.i s1).2 = s2 at hGt hGl hGf ⊢
  rw [hL1f] at hGf
  cj_tail S3))

set_option maxHeartbeats 32000000 in
theorem w_condJump {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {pc op d t : Nat}
    (hn : 58 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 pc)
    (h12 : y 12 = BitVec.ofNat 64 op) (h13 : y 13 = BitVec.ofNat 64 d) (h14 : y 14 = BitVec.ofNat 64 t)
    (hpc : pc < e.fi.fc.len) (hop : op < 256) (ht : t < 2 ^ 16) (htl : t < e.i.fc.len) (hd1 : 1 ≤ d)
    (hd : e.i.fc.nlocals + d < 2 ^ 20) (hds : d ≤ s.stype.length)
    (hl : s.buf.length + 31 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_cond_jump#64 y f s (genCondJump pc op (d : Int) t) noRes := by
  rw [genCJ_eq hd1]
  have ho : e.i.fc.byte pc = (e.fi.fc.code.getD pc 0).toNat := by rw [e.hfc]; rfl
  have hb : fbAt e.i pc = (e.i.fb.getD pc 0).toNat := rfl
  unfold GSpec gP
  rw [exec_bind, exec_read, exec_cj_pre (by omega)]
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ HW K
  ihave ⟨Hf, HW⟩ := (gW_push 6 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (6 * 8) = 48#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, F4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, F5⟩, -⟩ := slots_succ.1 $$ Hf
  ihave #Hfb := gRo_fb $$ Hfi
  ihave #⟨Hcp, Hcb⟩ := gRo_code $$ Hfi
  have hfbl := e.hfbl
  ihave ⟨Ha, Wa⟩ := bytesQ_read _ pc e.fi.codeP (by unfold FnCode.len at hpc; omega) $$ Hcb
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR
  icases HG with ⟨Hos, HS, He, HA, HJC, HF, HX, HM, HD, HB, %hTL⟩
  ihave ⟨Hb, Wb⟩ := bytesQ_read _ pc e.fbp (by omega) $$ HB
  rinit y
  have hsp0 := hc.sp
  have r0y : y 0 = 0 := hc.r0
  have hj := e.hj
  rw [← hc.r10] at hj
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc with HX
  all_goals try exact hj
  all_goals try exact hc.r10
  all_goals try exact e.hj
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc with Hfb
  all_goals try (have := e.hfp; bv_omega)
  sl_step Hc with Hcp
  all_goals try (have := e.hfp; bv_omega)
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z hz
  rcarry hz
  replace r18 : z 18 = BitVec.ofNat 64 (d - 1) := by rw [r18]; exact sext_pred' (by omega) (by omega)
  have SS := strategy_spec (x := z) (f := f) (Φ := Φ) (dq1 := .discard) (dq2 := .own 1)
    (o := e.fi.fc.code.getD pc 0) (b := e.i.fb.getD pc 0) (i := e.i) (by assumption) (by assumption) ho hb
  rw [r10, h11, ← e.hfb] at SS
  iapply SS $$ Hc Ha Hb
  iintro - Hb %z1 %⟨hcl, hst⟩
  rcarry hcl
  ihave HB := Wb $$ Hb
  iclear Ha Wa
  ihave HW : gW e (n - 6) (y 2 - 48#64) s $$ [Hs Hos HS He HA HJC HF HX HM HD HB]
  · unfold gW gR; iframe Hs Hos HS He HA HJC HF HX HM HD HB; ipureintro; exact hTL
  ihave ⟨%hloc, HW⟩ := gW_loc $$ HW
  have hsl := strategy_le e.i pc
  generalize strategy e.i pc = st at *
  sl_steps Hc
  sl_step Hc
  sl_regs z2 hz2
  rcarry hz2
  have hp := w_ldstack (e := e) (Φ := Φ) (n := n - 6) (y := z2) (f := f) (s := s) (rd := A0) (k := d - 1)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by assumption) (by assumption) (by decide) (by omega) (by omega) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  rcarry hcl
  have ⟨hL1t, hL1l⟩ := ls_facts (rd := A0) (k := d - 1) e.i s (by decide) (by omega) hloc
  have hL1f := ls_fix (rd := A0) (k := d - 1) e.i s (by decide) (by omega)
  generalize (exec (loadStack A0 ((d - 1 : Nat) : Int)) e.i s).2 = s1 at hL1t hL1l hL1f ⊢
  rw [← hL1t]
  sl_steps Hc
  rw [r9, cj_f3 hop]
  sl_regs z3 hz3
  rcarry hz3
  sl_step Hc
  sl_cases c
  · have hst : st = 3 := by rw [r19, r13] at c; exact (bv_small_eq (by omega) (by decide)).1 c
    unfold cjTail; simp only [S_BOOL, AT_BOOL, S_INT]; rw [if_pos (Or.inl hst)]
    cj_bool
  have hst3 : st ≠ 3 := fun h => c (by rw [r19, r13, h])
  ihave ⟨%ps, %hty, Hps, Hk, Hcl⟩ := gW_ty (d - 1) (by rw [hL1t]; omega) $$ HW
  sl_step Hc with Hps
  all_goals try (rfacts; bv_omega)
  sl_steps Hc
  sl_step Hc with Hk
  all_goals try (rfacts; bv_omega)
  ihave HW := Hcl $$ Hps Hk
  sl_step Hc
  sl_cases c2
  · have hty3 : s1.stype.getD (d - 1) 0 = 3 := by
      (try simp only [updX] at c2); (try simp at c2); (try rw [r13] at c2); exact (ty_eq3 hty).1 c2
    unfold cjTail; simp only [S_BOOL, AT_BOOL, S_INT]; rw [if_pos (Or.inr hty3)]
    cj_bool
  have hty3 : s1.stype.getD (d - 1) 0 ≠ 3 := fun h => c2 (by rw [List.getD_eq_getElem?_getD] at h; (try simp only [updX]); (try simp); (try rw [r13]); (try rw [h]); (try rfl))
  unfold cjTail; simp only [S_BOOL, AT_BOOL, S_INT]; rw [if_neg (by simp only [not_or]; exact ⟨hst3, hty3⟩)]
  sl_steps Hc
  sl_step Hc
  sl_cases c3
  · have hst1 : st = 1 := by
      (try simp only [updX] at c3); (try simp at c3); (try rw [r19] at c3); exact (bv_small_eq (by omega) (by decide)).1 c3
    rw [if_pos hst1, exec_bind]
    sl_steps Hc
    sl_step Hc
    sl_regs zb hzb
    rcarry hzb
    have hp := w_guardInt (e := e) (Φ := Φ) (n := n - 6) (y := zb) (f := f) (s := s1) (r := A0) (k := d - 1)
      (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      (by rfacts; try rfl) (by rfacts) (by decide) (by rw [hL1t]; omega) (by omega)
    unfold GSpec gP at hp
    iapply hp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
    iintro %yb %⟨hcl, -⟩ HW
    rcarry hcl
    have ⟨hGt, hGl⟩ := gi_facts' A0 (d - 1) e.i s1
    have hGf := gi_fix A0 (d - 1) e.i s1
    generalize (exec (guardInt A0 ((d - 1 : Nat) : Int)) e.i s1).2 = s2 at hGt hGl hGf ⊢
    rw [hL1f] at hGf
    cj_tail ZERO
  have hst1 : st ≠ 1 := fun h => c3 (by (try simp only [updX]); (try simp); (try rw [r19]); (try rw [h]); (try rfl))
  rw [if_neg hst1, exec_bind, exec_bind, exec_callHelper', andi_ff]
  sl_steps Hc
  sl_step Hc
  sl_regs zb hzb
  rcarry hzb
  have hch := w_callHelper (e := e) (Φ := Φ) (n := n - 6) (y := zb) (f := f) (h := H_TRUTHY) (s := s1)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rfacts; try rfl) (by decide) (by omega)
  unfold GSpec gP at hch
  iapply hch $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %yc %⟨hcl, -⟩ HW
  rcarry hcl
  rw [exec_callHelper']
  sl_steps Hc
  sl_step Hc
  sl_regs zp hzp
  rcarry hzp
  have hpt := w_put (e := e) (Φ := Φ) (n := n - 6) (y := zp) (f := f) (s := { s1 with buf := s1.buf ++ chW e.i H_TRUTHY })
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by have := chW_len e.i 0; simp only [chW, List.length_append, List.length_cons, List.length_nil] at this ⊢; omega)
  rw [show (zp 11).setWidth 32 = 0x0ff57513#32 by rfacts; rfl] at hpt
  unfold GSpec gP at hpt
  iapply hpt $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %yd %⟨hcl, -⟩ HW
  rcarry hcl
  rw [exec_put]
  generalize hs2 : { s1 with buf := s1.buf ++ chW e.i H_TRUTHY ++ [0x0ff57513#32] } = s2
  have hGl : s2.buf.length ≤ s1.buf.length + 8 := by
    subst hs2; have := chW_len e.i 0; simp only [chW, List.length_append, List.length_cons, List.length_nil] at this ⊢; omega
  have hGf : s2.fix = s.fix := by subst hs2; exact hL1f
  cj_tail ZERO

end SafeJIT.Jit
