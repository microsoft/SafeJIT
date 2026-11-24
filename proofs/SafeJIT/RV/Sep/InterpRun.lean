/-
The interpreter loop (`run`, inlined into `vm_call`): its state at the dispatch
(`40004834`), and the step back to it after an instruction (`4000496c`).
-/
import SafeJIT.RV.Sep.Intf.InterpRun
import SafeJIT.RV.Sep.Interp

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

/-! ### The VM stack -/

/-! ### Function objects in the heap -/

/-! ### The loop state -/

theorem runLoop_hereL {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {p : Addr} {fi : FnInfo}
    {a : Addr} : ▷ runLoop x f nj d m Φ p fi a ⊢ ▷ runLoopAt x f nj d m Φ p fi a := by
  iintro H !>
  iapply runLoop_here $$ H

/-- `op_operand_bytes` at `4000fa20`. -/
def opArgTbl (k : Nat) : BitVec 32 := BitVec.ofNat 32 (opArgBytes k)

omit G HG in
theorem opArgTbl_img : (postText.drop 6864).take (tblB opArgTbl 45).length = tblB opArgTbl 45 := by
  decide +kernel

omit G HG in
theorem opSize_lt {op : Nat} : opSize op ≤ 3 := by unfold opSize opArgBytes; split <;> (try split) <;> omega

omit G HG in
theorem shl2_ofNat (k : Nat) : BitVec.ofNat 64 k <<< (2#6) = BitVec.ofNat 64 (4 * k) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mul_comm, Nat.mul_mod]

/-- A constant of a live function. -/
theorem const_cell {p : Addr} {fi : FnInfo} {i : Nat} (h : i < fi.consts.length) :
    objAt p (.fn fi) ⊢ ptsN (p + 48#64) .discard rwPerm 8 fi.constsP ∗
      ptsN (fi.constsP + BitVec.ofNat 64 (8 * i)) .discard rwPerm 8 fi.consts[i] := by
  unfold objAt objRo objRest fnRo
  iintro ⟨-, -, -, -, ⟨-, -, -, -, -, -, Hp, -, -, -, -, -, Hc, -⟩, -⟩
  iframe Hp
  have e := arr_elem (dq := .discard) (p := rwPerm) fi.consts [] i fi.constsP h
  rw [List.append_nil] at e
  ihave ⟨Hb, -⟩ := e $$ Hc
  iexact Hb

section run
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}

set_option maxHeartbeats 8000000 in

spec_holds run_adv := by
  obtain ⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩ := hrs
  unfold rcx
  iintro #⟨HC, HΦ, HR, Ho, Hcs, HJ, HV⟩ IH Hs
  ihave IH := runLoop_hereL $$ IH
  unfold runLoopAt
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%hpm, -, -, HI⟩ := rtCtx_open $$ HC
  ihave HT := roImg_bytes (pm := pm) 6864 _ opArgTbl_img (by decide) $$ HI
  ihave ⟨Ht, -⟩ := tbl_rd _ 45 _ hop (&_etext#64 + BitVec.ofNat 64 6864)
    (&op_operand_bytes#64 + BitVec.ofNat 64 (4 * fi.fc.byte pc)) (by bv_omega) $$ HT
  sl_step Hc
  sl_step Hc
  sl_step Hc with Ht
  case haa => rw [h27, h8, shl2_ofNat]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  iapply IH $$ %w %g %(pc + opSize (fi.fc.byte pc)) %ls %st %n [] Hs
  ipureintro
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hg⟩
  all_goals subst hw
  all_goals first | (guard_target =~ Clobbers _ _ _; lclob h4; done) | sl_simp
  all_goals try assumption
  rw [h22]
  have hk : opArgTbl (fi.fc.byte pc) = BitVec.ofNat 32 (opArgBytes (fi.fc.byte pc)) := rfl
  rw [hk]
  have := @opSize_lt (fi.fc.byte pc)
  unfold opSize at hpc this ⊢
  generalize opArgBytes (fi.fc.byte pc) = k at hpc this ⊢
  have hP : (BitVec.ofNat 64 pc) < 65536#64 := by
    rw [BitVec.lt_def]; simp; omega
  rw [show pc + (1 + k) = pc + (1 + k) from rfl, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 pc = P at hP ⊢
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl <;> simp only [Nat.reduceAdd] <;> bv_decide

theorem slots_take1 {b c : Addr} {n : Nat} (hc : c = b + 8) :
    slots b (n + 1) ⊢ (∃ w : BitVec 64, ptsN b (.own 1) rwPerm 8 w) ∗ slots c n := hc ▸ slots_succ.1

set_option maxHeartbeats 8000000 in

spec_holds op_get_local := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  have hw := wf_at hfx.wf hd
  unfold FnCode.InstWF FnCode.effect at hw
  simp only [hop, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL,
    Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL,
    Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.COUNT] at hw
  simp at hw
  obtain ⟨hlen, -, hd1, -, hidx, hnext, -⟩ := hw
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := hfx.fits; omega⟩
  ihave ⟨#HC, #HΦ, #HRo, #Ho, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  ihave #Hb1 := code_cell (i := pc + 1) (by omega) $$ Ho
  ihave #Hb2 := code_cell (i := pc + 2) (by omega) $$ Ho
  have hu : fi.fc.u16 (pc + 1) < (ls ++ st).length := by simp; omega
  ihave ⟨Hl, #Hlv, Hvc⟩ := vstk_read (a := a) (ls ++ st) _ hu $$ Hv
  ihave ⟨⟨%w, Hw⟩, Hsl⟩ := slots_succ.1 $$ Hsl
  sl_step Hc with Hb2
  sl_step Hc with Hb1
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hl
  case haa => rw [h9, u16_bv]; rfl
  case hal => have := hfx.al; bv_omega
  sl_step Hc
  any_goals (have := hfx.al; bv_omega)
  sl_step Hc
  ihave Hv := Hvc $$ Hl
  ihave Hv := vstk_push (a := a) (vs := ls ++ st) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ [Hv Hw]
  · iframe Hv Hw; iexact Hlv
  sl_regs w hw
  iapply run_adv (pc := pc) (ls := ls) (st := st ++ [(ls ++ st)[fi.fc.u16 (pc + 1)]]) (n := n) ?rs hg
    (by rw [← hw]; sl_simp; exact h8) (by rw [hop]; decide)
    (by rw [hop]; have := hfx.wf.2.1; show pc + 3 < 65536; omega) $$ HR IH
  case rs => rs_close hw
  unfold rsRes
  rw [hop, ← List.append_assoc]
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]
    exact ⟨hls, by simpa [opSize, opArgBytes, Op.GET_LOCAL] using hnext, hd1, by omega⟩
  iframe Hv
  isplitl [Hsl]
  · iapply slots_mv ?_ $$ Hsl
    simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega
  have hi : fi.fc.u16 (pc + 1) < ls.length := by omega
  iapply rsFr_stepE (Bc.Step.getLocal hop hi) ?_ $$ Hfr
  simp only [Bc.St.mk.injEq, true_and]
  refine ⟨rfl, ?_⟩
  rw [List.getElem_append_left hi]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

set_option maxHeartbeats 8000000 in

spec_holds op_pop := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  have hw := wf_at hfx.wf hd
  have hlen := hw.2.1
  have hpop := hw.2.2.1
  have hd1 := hw.2.2.2.2.1
  have hnext := hw.2.2.2.2.2.2.2.2.2.2.1
  simp only [FnCode.effect, hop, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL,
    Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL,
    Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM] at hlen hpop hd1 hnext
  simp at hlen hpop hd1 hnext
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  ihave ⟨#HC, #HΦ, #HRo, #Ho, #Hcs, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  obtain ⟨st, v, rfl⟩ := pop1 hpop
  simp only [List.length_append, List.length_cons, List.length_nil] at h21 hm hnext hsm hpop
  rw [← List.append_assoc]
  ihave ⟨Hv, Ht, -⟩ := vstk_pop (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (by simp) $$ Hv
  sl_step Hc
  sl_step Hc
  have hb : a + BitVec.ofNat 64 (8 * (ls.length + (st ++ [v]).length)) =
      a + BitVec.ofNat 64 (8 * (ls.length + st.length)) + 8 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega
  ihave Hsl := slots_mv hb $$ Hsl
  ihave Hsl := slots_give1 rfl $$ [Ht Hsl]
  · iframe
  sl_regs w hw
  iapply run_adv (pc := pc) (ls := ls) (st := st) (n := n + 1) ?rs hg
    (by rw [← hw]; sl_simp; exact h8) (by rw [hop]; decide)
    (by rw [hop]; have := hfx.wf.2.1; show pc + 1 < 65536; omega) $$ HR IH
  case rs => rs_close hw
  unfold rsRes
  rw [hop, show opSize Op.POP = 1 from rfl]
  isplitr
  · ipureintro; simp at hm hnext hsm ⊢
    exact ⟨hls, by simpa using hnext, by omega, by omega⟩
  iframe Hv Hsl
  iapply rsFr_stepE (Bc.Step.pop hop) ?_ $$ Hfr
  rfl

set_option maxHeartbeats 8000000 in

spec_holds op_dup := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  have hw := wf_at hfx.wf hd
  have hlen := hw.2.1
  have hpop := hw.2.2.1
  have hd1 := hw.2.2.2.2.1
  have hnext := hw.2.2.2.2.2.2.2.2.2.2.1
  simp only [FnCode.effect, hop, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL,
    Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL,
    Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM] at hlen hpop hd1 hnext
  simp at hlen hpop hd1 hnext
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  ihave ⟨#HC, #HΦ, #HRo, #Ho, #Hcs, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := hfx.fits; omega⟩
  have hu : ls.length + st.length - 1 < (ls ++ st).length := by simp; omega
  ihave ⟨Ht, #Htv, Hvc⟩ := vstk_read (a := a) (ls ++ st) _ hu $$ Hv
  ihave ⟨⟨%w, Hw⟩, Hsl⟩ := slots_succ.1 $$ Hsl
  sl_step Hc with Ht
  any_goals (have := hfx.al; bv_omega)
  sl_step Hc
  sl_step Hc
  any_goals (have := hfx.al; bv_omega)
  sl_step Hc
  ihave Hv := Hvc $$ Ht
  ihave Hv := vstk_push (a := a) (vs := ls ++ st) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ [Hv Hw]
  · iframe Hv Hw; iexact Htv
  sl_regs w hw
  iapply run_adv (pc := pc) (ls := ls) (st := st ++ [(ls ++ st)[ls.length + st.length - 1]]) (n := n) ?rs hg
    (by rw [← hw]; sl_simp; exact h8) (by rw [hop]; decide)
    (by rw [hop]; have := hfx.wf.2.1; show pc + 1 < 65536; omega) $$ HR IH
  case rs => rs_close hw
  unfold rsRes
  rw [hop, show opSize Op.DUP = 1 from rfl, ← List.append_assoc]
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]
    exact ⟨hls, by omega, by omega, by omega⟩
  iframe Hv
  isplitl [Hsl]
  · iapply slots_mv ?_ $$ Hsl
    simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega
  obtain ⟨st0, v0, rfl⟩ := pop1 (show 1 ≤ st.length by omega)
  iapply rsFr_stepE (Bc.Step.dup hop) ?_ $$ Hfr
  simp

set_option maxHeartbeats 8000000 in

spec_holds op_dup2 := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  have hw := wf_at hfx.wf hd
  have hlen := hw.2.1
  have hpop := hw.2.2.1
  have hd1 := hw.2.2.2.2.1
  have hnext := hw.2.2.2.2.2.2.2.2.2.2.1
  simp only [FnCode.effect, hop, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL,
    Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL,
    Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM] at hlen hpop hd1 hnext
  simp at hlen hpop hd1 hnext
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  ihave ⟨#HC, #HΦ, #HRo, #Ho, #Hcs, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by have := hfx.fits; omega⟩
  have hu1 : ls.length + st.length - 1 < (ls ++ st).length := by simp; omega
  have hu2 : ls.length + st.length - 2 < (ls ++ st).length := by simp; omega
  ihave ⟨Ht, #Htv, Hvc⟩ := vstk_read (a := a) (ls ++ st) _ hu1 $$ Hv
  sl_step Hc with Ht
  any_goals (have := hfx.al; bv_omega)
  ihave Hv := Hvc $$ Ht
  ihave ⟨Ht, #Huv, Hvc⟩ := vstk_read (a := a) (ls ++ st) _ hu2 $$ Hv
  sl_step Hc with Ht
  any_goals (have := hfx.al; bv_omega)
  ihave Hv := Hvc $$ Ht
  ihave ⟨⟨%w1, Hw1⟩, Hsl⟩ := slots_succ.1 $$ Hsl
  ihave ⟨⟨%w2, Hw2⟩, Hsl⟩ := slots_succ.1 $$ Hsl
  sl_step Hc
  sl_step Hc
  any_goals (have := hfx.al; bv_omega)
  sl_step Hc
  any_goals (have := hfx.al; bv_omega)
  sl_step Hc
  ihave Hv := vstk_push (a := a) (vs := ls ++ st) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ [Hv Hw1]
  · iframe Hv Hw1; iexact Huv
  ihave Hv := vstk_push (a := a) (vs := ls ++ st ++ [(ls ++ st)[ls.length + st.length - 2]])
    (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)) + 8) (by simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega) $$ [Hv Hw2]
  · iframe Hv Hw2; iexact Htv
  sl_regs w hw
  iapply run_adv (pc := pc) (ls := ls) (st := st ++ [(ls ++ st)[ls.length + st.length - 2], (ls ++ st)[ls.length + st.length - 1]]) (n := n) ?rs hg
    (by rw [← hw]; sl_simp; exact h8) (by rw [hop]; decide)
    (by rw [hop]; have := hfx.wf.2.1; show pc + 1 < 65536; omega) $$ HR IH
  case rs => rs_close hw
  unfold rsRes
  rw [hop, show opSize Op.DUP2 = 1 from rfl]
  rw [show ∀ u v : BitVec 64, ls ++ (st ++ [u, v]) = ls ++ st ++ [u] ++ [v] by simp]
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]
    exact ⟨hls, by omega, by omega, by omega⟩
  iframe Hv
  isplitl [Hsl]
  · iapply slots_mv ?_ $$ Hsl
    simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega
  obtain ⟨st1, v1, rfl⟩ := pop1 (show 1 ≤ st.length by omega)
  obtain ⟨st0, v0, rfl⟩ := pop1 (show 1 ≤ st1.length by simp at *; omega)
  iapply rsFr_stepE2 (Bc.Step.dup2 (pc := pc) (ls := ls) (st := st0) (u := v0) (v := v1) hop) (by simp) ?_ $$ Hfr
  simp only [Bc.St.mk.injEq, true_and]
  simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_cons,
    List.length_nil]
  rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
    List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
  have h1 : ls.length + (st0.length + (0 + 1 + 1)) - 2 - ls.length - st0.length = 0 := by omega
  have h2 : ls.length + (st0.length + (0 + 1 + 1)) - 1 - ls.length - st0.length = 1 := by omega
  simp [h1, h2]

set_option maxHeartbeats 8000000 in

spec_holds op_set_local := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  have hw := wf_at hfx.wf hd
  have hlen := hw.2.1
  have hpop := hw.2.2.1
  have hd1 := hw.2.2.2.2.1
  have hnext := hw.2.2.2.2.2.2.2.2.2.2.1
  simp only [FnCode.effect, hop, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL,
    Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL,
    Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM] at hlen hpop hd1 hnext
  simp at hlen hpop hd1 hnext
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  ihave ⟨#HC, #HΦ, #HRo, #Ho, #Hcs, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  obtain ⟨st, v, rfl⟩ := pop1 hpop
  simp only [List.length_append, List.length_cons, List.length_nil] at h21 hm hnext hsm hpop
  have hidx : fi.fc.u16 (pc + 1) < fi.fc.nlocals := hw.2.2.2.2.2.2.2.1 (by rw [hop]; simp [Op.SET_LOCAL])
  ihave #Hb1 := code_cell (i := pc + 1) (by omega) $$ Ho
  ihave #Hb2 := code_cell (i := pc + 2) (by omega) $$ Ho
  rw [← List.append_assoc]
  ihave ⟨Hv, Ht, #Htv⟩ := vstk_pop (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (by simp) $$ Hv
  have hu : fi.fc.u16 (pc + 1) < (ls ++ st).length := by simp; omega
  ihave ⟨Hl, -, Hvc⟩ := vstk_get (ls ++ st) _ a hu $$ Hv
  sl_step Hc with Hb2
  sl_step Hc with Hb1
  sl_step Hc with Ht
  any_goals (have := hfx.al; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hl
  case haa => rw [h9, u16_bv]; rfl
  case hal => have := hfx.al; bv_omega
  sl_step Hc
  sl_step Hc
  ihave Hv := Hvc $$ %v Hl Htv
  rw [List.set_append_left _ _ (by omega)]
  have hb : a + BitVec.ofNat 64 (8 * (ls.length + (st ++ [v]).length)) =
      a + BitVec.ofNat 64 (8 * (ls.length + st.length)) + 8 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega
  ihave Hsl := slots_mv hb $$ Hsl
  ihave Hsl := slots_give1 rfl $$ [Ht Hsl]
  · iframe
  sl_regs w hw
  iapply run_adv (pc := pc) (ls := ls.set (fi.fc.u16 (pc + 1)) v) (st := st) (n := n + 1) ?rs hg
    (by rw [← hw]; sl_simp; exact h8) (by rw [hop]; decide)
    (by rw [hop]; have := hfx.wf.2.1; show pc + 3 < 65536; omega) $$ HR IH
  case rs => rs_close hw
  unfold rsRes
  rw [hop, show opSize Op.SET_LOCAL = 3 from rfl]
  isplitr
  · ipureintro; simp only [List.length_set]
    exact ⟨hls, by omega, by omega, by omega⟩
  rw [List.length_set]
  iframe Hv Hsl
  iapply rsFr_stepE (Bc.Step.setLocal hop (by omega)) ?_ $$ Hfr
  rfl

set_option maxHeartbeats 8000000 in

spec_holds op_const := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  have hw := wf_at hfx.wf hd
  have hlen := hw.2.1
  have hpop := hw.2.2.1
  have hd1 := hw.2.2.2.2.1
  have hnext := hw.2.2.2.2.2.2.2.2.2.2.1
  simp only [FnCode.effect, hop, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL,
    Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL,
    Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM] at hlen hpop hd1 hnext
  simp at hlen hpop hd1 hnext
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  ihave ⟨#HC, #HΦ, #HRo, #Ho, #Hcs, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := hfx.fits; omega⟩
  have hidx : fi.fc.u16 (pc + 1) < fi.consts.length := by
    rw [hfx.ncs]; exact hw.2.2.2.2.2.2.1 (by rw [hop])
  ihave #Hb1 := code_cell (i := pc + 1) (by omega) $$ Ho
  ihave #Hb2 := code_cell (i := pc + 2) (by omega) $$ Ho
  ihave ⟨#Hcp, #Hk⟩ := const_cell hidx $$ Ho
  ihave #Hkv := (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hidx)) $$ Hcs
  ihave ⟨⟨%w, Hw⟩, Hsl⟩ := slots_succ.1 $$ Hsl
  sl_step Hc with Hb2
  sl_step Hc with Hb1
  ihave %hfn := objAt_fn $$ Ho
  ihave %hpa := objAt_al $$ Ho
  sl_step Hc with Hcp
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hk
  case haa => rw [u16_bv]; rfl
  sl_step Hc
  sl_step Hc
  any_goals (have := hfx.al; bv_omega)
  sl_step Hc
  ihave Hv := vstk_push (a := a) (vs := ls ++ st) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ [Hv Hw]
  · iframe Hv Hw; iexact Hkv
  sl_regs w hw
  iapply run_adv (pc := pc) (ls := ls) (st := st ++ [fi.consts[fi.fc.u16 (pc + 1)]]) (n := n) ?rs hg
    (by rw [← hw]; sl_simp; exact h8) (by rw [hop]; decide)
    (by rw [hop]; have := hfx.wf.2.1; show pc + 3 < 65536; omega) $$ HR IH
  case rs => rs_close hw
  unfold rsRes
  rw [hop, show opSize Op.CONST = 3 from rfl]
  rw [← List.append_assoc]
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]
    exact ⟨hls, by omega, by omega, by omega⟩
  iframe Hv
  isplitl [Hsl]
  · iapply slots_mv ?_ $$ Hsl
    simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega
  iapply rsFr_stepE (Bc.Step.const (w := fi.consts[fi.fc.u16 (pc + 1)]) hop (.inl (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]))) ?_ $$ Hfr
  rfl

set_option maxHeartbeats 8000000 in

spec_holds op_get_global := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  have hw := wf_at hfx.wf hd
  have hlen := hw.2.1
  have hpop := hw.2.2.1
  have hd1 := hw.2.2.2.2.1
  have hnext := hw.2.2.2.2.2.2.2.2.2.2.1
  simp only [FnCode.effect, hop, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL,
    Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL,
    Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM] at hlen hpop hd1 hnext
  simp at hlen hpop hd1 hnext
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  ihave ⟨#HC, #HΦ, #HRo, #Ho, #Hcs, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := hfx.fits; omega⟩
  have hidx : fi.fc.u16 (pc + 1) < 4096 := hw.2.2.2.2.2.2.2.2.1 (by rw [hop]; simp [Op.GET_GLOBAL])
  ihave #Hb1 := code_cell (i := pc + 1) (by omega) $$ Ho
  ihave #Hb2 := code_cell (i := pc + 2) (by omega) $$ Ho
  ihave ⟨HG, Hfr⟩ := rsFr_globals $$ Hfr
  ihave ⟨%v, Hg, #Hgv, Hgc⟩ := globals_get hidx $$ HG
  ihave ⟨⟨%w, Hw⟩, Hsl⟩ := slots_succ.1 $$ Hsl
  sl_step Hc with Hb2
  sl_step Hc with Hb1
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hg
  case haa => rw [u16_bv]; rfl
  sl_step Hc
  any_goals (have := hfx.al; bv_omega)
  sl_step Hc
  ihave HG := Hgc $$ Hg
  ihave Hfr := Hfr $$ HG
  ihave Hv := vstk_push (a := a) (vs := ls ++ st) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ [Hv Hw]
  · iframe Hv Hw; iexact Hgv
  sl_regs w hw
  iapply run_adv (pc := pc) (ls := ls) (st := st ++ [v]) (n := n) ?rs hg
    (by rw [← hw]; sl_simp; exact h8) (by rw [hop]; decide)
    (by rw [hop]; have := hfx.wf.2.1; show pc + 3 < 65536; omega) $$ HR IH
  case rs => rs_close hw
  unfold rsRes
  rw [hop, show opSize Op.GET_GLOBAL = 3 from rfl]
  rw [← List.append_assoc]
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]
    exact ⟨hls, by omega, by omega, by omega⟩
  iframe Hv
  isplitl [Hsl]
  · iapply slots_mv ?_ $$ Hsl
    simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega
  iapply rsFr_stepE (Bc.Step.getGlobal _ hop) ?_ $$ Hfr
  rfl

set_option maxHeartbeats 8000000 in

spec_holds op_set_global := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  have hw := wf_at hfx.wf hd
  have hlen := hw.2.1
  have hpop := hw.2.2.1
  have hd1 := hw.2.2.2.2.1
  have hnext := hw.2.2.2.2.2.2.2.2.2.2.1
  simp only [FnCode.effect, hop, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL,
    Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL,
    Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM] at hlen hpop hd1 hnext
  simp at hlen hpop hd1 hnext
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  ihave ⟨#HC, #HΦ, #HRo, #Ho, #Hcs, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  obtain ⟨st, v, rfl⟩ := pop1 hpop
  simp only [List.length_append, List.length_cons, List.length_nil] at h21 hm hnext hsm hpop
  have hidx : fi.fc.u16 (pc + 1) < 4096 := hw.2.2.2.2.2.2.2.2.1 (by rw [hop]; simp [Op.SET_GLOBAL])
  ihave #Hb1 := code_cell (i := pc + 1) (by omega) $$ Ho
  ihave #Hb2 := code_cell (i := pc + 2) (by omega) $$ Ho
  rw [← List.append_assoc]
  ihave ⟨Hv, Ht, #Htv⟩ := vstk_pop (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (by simp) $$ Hv
  ihave ⟨HG, Hfr⟩ := rsFr_globals $$ Hfr
  ihave ⟨%u, Hg, Hgc⟩ := globals_put hidx $$ HG
  sl_step Hc with Hb2
  sl_step Hc with Hb1
  sl_step Hc with Ht
  any_goals (have := hfx.al; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hg
  case haa => rw [u16_bv]; rfl
  sl_step Hc
  sl_step Hc
  ihave HG := Hgc $$ %v Hg Htv
  ihave Hfr := Hfr $$ HG
  have hb : a + BitVec.ofNat 64 (8 * (ls.length + (st ++ [v]).length)) =
      a + BitVec.ofNat 64 (8 * (ls.length + st.length)) + 8 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega
  ihave Hsl := slots_mv hb $$ Hsl
  ihave Hsl := slots_give1 rfl $$ [Ht Hsl]
  · iframe
  sl_regs w hw
  iapply run_adv (pc := pc) (ls := ls) (st := st) (n := n + 1) ?rs hg
    (by rw [← hw]; sl_simp; exact h8) (by rw [hop]; decide)
    (by rw [hop]; have := hfx.wf.2.1; show pc + 3 < 65536; omega) $$ HR IH
  case rs => rs_close hw
  unfold rsRes
  rw [hop, show opSize Op.SET_GLOBAL = 3 from rfl]
  isplitr
  · ipureintro
    exact ⟨hls, by omega, by omega, by omega⟩
  iframe Hv Hsl
  iapply rsFr_stepE (Bc.Step.setGlobal hop) ?_ $$ Hfr
  rfl

end run
end SafeJIT.Sep
