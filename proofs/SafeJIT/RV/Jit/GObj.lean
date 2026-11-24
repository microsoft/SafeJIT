import SafeJIT.RV.Jit.GSetProp

/-! `gen_obj_op`: dispatch on the opcode to `NEW_OBJECT`, `gen_get_prop` or `gen_set_prop`. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [GDeps]

set_option maxHeartbeats 32000000 in
/-- `gen_obj_op(j, pc, d)`. -/
theorem w_objOp {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {pc d : Nat}
    (hn : 66 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 pc)
    (h12 : y 12 = BitVec.ofNat 64 d) (hpc : pc < e.fi.fc.len)
    (hpc2 : e.i.fc.byte pc ≠ 42 → pc + 2 < e.fi.fc.len)
    (hd1 : e.i.fc.byte pc = 43 → 1 ≤ d) (hd2 : e.i.fc.byte pc ≠ 42 → e.i.fc.byte pc ≠ 43 → 2 ≤ d)
    (hd : e.i.fc.nlocals + d < 2 ^ 20) (hds : d ≤ s.stype.length)
    (hk42 : e.i.fc.byte pc = 42 → d < s.stype.length) (hics : e.i.ics = e.fi.icsP)
    (hl : s.buf.length + 90 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_obj_op#64 y f s (genObjOp pc (d : Int)) noRes := by
  have ho : e.i.fc.byte pc = (e.fi.fc.code.getD pc 0).toNat := by rw [e.hfc]; rfl
  have hnlr : nlr e.i ≤ 5 := nlr_le e.i
  unfold GSpec gP
  rw [exec_genObjOp]
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ HW K
  ihave #⟨Hcp, Hcb⟩ := gRo_code $$ Hfi
  ihave ⟨Ha, Wa⟩ := bytesQ_read _ pc e.fi.codeP (by unfold FnCode.len at hpc; omega) $$ Hcb
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR
  icases HG with ⟨Hos, HS, He, HA, HJC, HF, HX, HM, HD, HB⟩
  rinit y
  have hsp0 := hc.sp
  have r0y : y 0 = 0 := hc.r0
  have hj := e.hj
  rw [← hc.r10] at hj
  sl_step Hc with HX
  all_goals try exact hj
  all_goals try exact hc.r10
  all_goals try exact e.hj
  sl_steps Hc
  sl_step Hc with Hcp
  all_goals try (have := e.hfp; bv_omega)
  sl_steps Hc
  sl_step Hc with Ha
  all_goals try (rw [h11])
  iclear Ha Wa
  ihave HW : gW e n (y 2) s $$ [Hs Hos HS He HA HJC HF HX HM HD HB]
  · unfold gW gR; iframe Hs Hos HS He HA HJC HF HX HM HD HB
  generalize e.fi.fc.code.getD pc 0 = o at *
  sl_step Hc
  sl_cases c
  · have hb : e.i.fc.byte pc = 42 := by rw [ho]; bv_omega
    rw [if_pos hb, exec_bind]
    ihave ⟨Hf, HW⟩ := (gW_push 4 (by omega) hn').1 $$ HW
    rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
    ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
    ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
    ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
    ihave ⟨⟨%w3, F3⟩, -⟩ := slots_succ.1 $$ Hf
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc
    sl_regs z hz
    rcarry hz
    have hch := w_callHelper (e := e) (Φ := Φ) (n := n - 4) (y := z) (f := f) (h := H_NEW_OBJECT) (s := s)
      (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      (by rfacts <;> rfl) (by decide) (by omega)
    unfold GSpec gP at hch
    iapply hch $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
    iintro %yh %⟨hcl, -⟩ HW
    rcarry hcl
    clear hch
    ihave F1 := ptsN_mv (b := yh 2 + 8#64) (by rfacts <;> bv_omega) $$ F1
    ihave F2 := ptsN_mv (b := yh 2 + 16#64) (by rfacts <;> bv_omega) $$ F2
    ihave F3 := ptsN_mv (b := yh 2 + 24#64) (by rfacts <;> bv_omega) $$ F3
    sl_steps Hc
    all_goals try (rfacts; bv_omega)
    sl_step Hc
    sl_regs zr hzr
    rcarry hzr
    have hret : Clobbers y zr callerSaved := by rret
    have hc : GC e zr := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    iapply gspec_tail hret (by first | assumption | rfacts) (by rfacts; bv_omega)
      (w_storeStack (e := e) (Φ := Φ) (n := n) (f := f) (rs := A0) (k := d) (t := AT_UNKNOWN)
        (s := (exec (callHelper H_NEW_OBJECT) e.i s).2) (by omega) hn' hc
        (by rfacts <;> rfl) (by rfacts <;> rfl) (by rfacts <;> rfl) (by decide) hd
        (by simp only [exec_callHelper']; exact hk42 hb) (by decide) (by rw [callHelper_len]; omega))
      $$ [] [HW F0 F1 F2 F3] K
    · unfold gP; iframe Hc HR HΦ Hfi
    · iapply (gW_push 4 (by omega) hn').2
      rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
      isplitl [F0 F1 F2 F3]
      · ihave F0 := ptsN_mv (b := y 2 - 32#64) (by (try rfacts) <;> bv_omega) $$ F0
        ihave F1 := ptsN_mv (b := y 2 - 32#64 + 8#64) (by rfacts <;> bv_omega) $$ F1
        ihave F2 := ptsN_mv (b := y 2 - 32#64 + 16#64) (by rfacts <;> bv_omega) $$ F2
        ihave F3 := ptsN_mv (b := y 2 - 32#64 + 24#64) (by rfacts <;> bv_omega) $$ F3
        sl_slots Hf : slots (y 2 - 32#64) 4
        iexact Hf
      · iapply gW_congr (by (try rfacts) <;> bv_omega) rfl $$ HW
  · have c42 := c
    sl_steps Hc
    sl_step Hc
    sl_cases c
    · have hb : e.i.fc.byte pc = 43 := by rw [ho]; bv_omega
      rw [if_neg (by omega), if_pos hb]
      sl_step Hc
      sl_regs z hz
      rcarry hz
      have hret : Clobbers y z callerSaved := by rret
      have hc : GC e z := ⟨by assumption, by assumption, by rw [hclT 2 (by decide)]; exact hsp0, by assumption⟩
      iapply gspec_tail hret (hclT 1 (by decide)) (hclT 2 (by decide))
        (w_getProp (e := e) (Φ := Φ) (n := n) (f := f) (s := s) (pc := pc) (d := d) (by omega) hn' hc (by first | assumption | rfacts) (by first | assumption | rfacts) (hpc2 (by omega)) (hd1 hb) hd hds hics (by omega)) $$ [] [HW] K
      · unfold gP; iframe Hc HR HΦ Hfi
      · iexact HW
    · have hb42 : e.i.fc.byte pc ≠ 42 := by rw [ho]; bv_omega
      have hb43 : e.i.fc.byte pc ≠ 43 := by rw [ho]; bv_omega
      rw [if_neg hb42, if_neg hb43]
      sl_step Hc
      sl_regs z hz
      rcarry hz
      have hret : Clobbers y z callerSaved := by rret
      have hc : GC e z := ⟨by assumption, by assumption, by rw [hclT 2 (by decide)]; exact hsp0, by assumption⟩
      iapply gspec_tail hret (hclT 1 (by decide)) (hclT 2 (by decide))
        (w_setProp (e := e) (Φ := Φ) (n := n) (f := f) (s := s) (pc := pc) (d := d) (by omega) hn' hc
          (by first | assumption | rfacts) (by first | assumption | rfacts) (hpc2 hb42) (hd2 hb42 hb43) hd hds hics
          (by omega)) $$ [] [HW] K
      · unfold gP; iframe Hc HR HΦ Hfi
      · iexact HW

end SafeJIT.Jit
