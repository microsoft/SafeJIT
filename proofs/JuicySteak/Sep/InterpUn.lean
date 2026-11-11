/-
The interpreter's unary instructions: the operators `NEG` … `DEC` (via `rt_unop`), `GET_LENGTH`,
and the conditional jumps.
-/
import JuicySteak.Sep.InterpBin

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

section run
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}

/-- The opcodes that replace the top of the stack. -/
def UnOp (op : Nat) : Prop := (27 ≤ op ∧ op ≤ 32) ∨ op = 41

omit G HG in
theorem un_wf {fc : FnCode} {pc k : Nat} (hop : UnOp (fc.byte pc)) (hw : fc.InstWF pc k) :
    opSize (fc.byte pc) = 1 ∧ 1 ≤ k ∧ fc.depthAt (pc + 1) = (k : Int) ∧ k ≤ fc.maxStack ∧
      pc + 1 ≤ fc.len := by
  have h : fc.byte pc = 27 ∨ fc.byte pc = 28 ∨ fc.byte pc = 29 ∨ fc.byte pc = 30 ∨
      fc.byte pc = 31 ∨ fc.byte pc = 32 ∨ fc.byte pc = 41 := by unfold UnOp at hop; omega
  simp only [FnCode.InstWF, FnCode.effect, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2,
    Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE,
    Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.COUNT] at hw ⊢
  rcases h with h | h | h | h | h | h | h <;> simp [h] at hw ⊢ <;> omega

/-- The registers inside a unary instruction: the loop's, with `s0` the opcode. -/
structure UH0 (x y : Nat → BitVec 64) (fi : FnInfo) (p a : Addr) (pc : Nat) (ls st : List (BitVec 64)) :
    Prop extends RS x y fi p a pc (ls.length + st.length + 1) where
  h8 : y 8 = BitVec.ofNat 64 (fi.fc.byte pc)
  hop : UnOp (fi.fc.byte pc)

omit G HG in
theorem UH0.clob {y y' : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)}
    (h : UH0 x y fi p a pc ls st) (hc : Clobbers y y' (1 :: callerSaved)) : UH0 x y' fi p a pc ls st :=
  ⟨h.toRS.clob hc, by rw [hc 8 (by decide)]; exact h.h8, h.hop⟩

set_option maxHeartbeats 8000000 in
/-- `40004968`: replace the top of the stack by `a0` and advance. -/
theorem un_st {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {v : BitVec 64}
    {n : Nat} (hfx : Fix fi a E m) (hb : UH0 x y fi p a pc ls st) (hg : FKeep f g) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ □ valOk (y 10) -∗
      rsRes x f nj d m Φ p fi a pc ls (st ++ [v]) n -∗
      WP (AExpr.run ⟨&vm_call_body+0x314#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH #Hr Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h8, hop⟩ := hb
  obtain ⟨hsz, -, hnext, hd1, hlen⟩ := un_wf hop (wf_at hfx.wf hd)
  simp only [List.length_append, List.length_cons, List.length_nil] at hd hm hsm hnext hd1
  ihave ⟨#HC, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  rw [← List.append_assoc]
  ihave ⟨Hv, Ht, -⟩ := vstk_pop (a := a) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ Hv
  sl_step Hc with Ht
  any_goals (have := hfx.al; bv_omega)
  ihave Hv := vstk_push (a := a) (vs := ls ++ st) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ [Hv Ht]
  · iframe Hv Ht; iexact Hr
  sl_regs w hw
  iapply run_adv (pc := pc) (ls := ls) (st := st ++ [y 10]) (n := n) ?rs hg
    (by rw [← hw]; sl_simp; exact h8) (by unfold UnOp at hop; omega)
    (by rw [hsz]; have := hfx.wf.2.1; omega) $$ HR IH
  case rs => rs_close hw
  unfold rsRes
  rw [hsz]
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]
    exact ⟨hls, by first | (rw [hnext]; done) | (rw [hnext]; omega), by omega, by omega⟩
  rw [← List.append_assoc, show w 10 = y 10 by rw [← hw]; sl_simp]
  iframe Hv Hfr
  iapply slots_mv ?_ $$ Hsl
  simp only [List.length_append, List.length_cons, List.length_nil]

set_option maxHeartbeats 8000000 in
/-- `40004958`: record the feedback bits `a5`, then store `a0`. -/
theorem un_fb {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {v : BitVec 64}
    {n : Nat} (hfx : Fix fi a E m) (hb : UH0 x y fi p a pc ls st) (hg : FKeep f g) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ □ valOk (y 10) -∗
      rsRes x f nj d m Φ p fi a pc ls (st ++ [v]) n -∗
      WP (AExpr.run ⟨&vm_call_body+0x304#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH #Hr Hs
  have hb' := hb
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h8, hop⟩ := hb'
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  have hpc := depth_pc hs.2.1
  ihave ⟨#HC, #HΦ, #HRo, #Ho, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨HW, Hfc⟩ := rsFr_world $$ Hfr
  ihave ⟨%b, Hb, Hbc⟩ := rtWorld_fb hpc $$ Ho HW
  sl_step Hc
  sl_step Hc with Hb
  sl_step Hc
  sl_step Hc with Hb
  ihave HW := Hbc $$ Hb
  ihave Hfr := Hfc $$ HW
  sl_regs w hw
  iapply un_st (v := v) hfx (hb.clob (by rw [← hw]; eclobu (fun _ _ => rfl))) hg $$ HR IH [] [Hv Hsl Hfr]
  · rw [show w 10 = y 10 by rw [← hw]; sl_simp]; iexact Hr
  unfold rsRes; iframe; ipureintro; exact hs

set_option hygiene false in
macro "un_go" : tactic => `(tactic| (
  sl_regs w hw
  iapply un_fb hfx (hrs.clob (by rw [← hw]; eclobu hx1)) (hg.trans hf1) $$ HR IH [] Hs
  rw [show w 10 = x1 10 by rw [← hw]; sl_simp]; iexact Hr))

set_option maxHeartbeats 16000000 in
/-- The unary operators `NEG` … `DEC` (`4000490c`). -/
theorem op_unop {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hds : DS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (hop : 27 ≤ fi.fc.byte pc ∧ fi.fc.byte pc ≤ 32) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x2b8#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  obtain ⟨-, h1le, -, -, -⟩ := un_wf (Or.inl hop) (wf_at hfx.wf hd)
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  obtain ⟨st, v, rfl⟩ := pop1 h1le
  simp only [List.length_append, List.length_cons, List.length_nil] at h21 hd hm hsm
  have hrs : UH0 x y fi p a pc ls st :=
    ⟨⟨h0, h3, h4, h2, h9, h19, h20, by rw [h21, Nat.add_assoc], h22, h23, h24, h25, h26, h27⟩,
      h8, Or.inl hop⟩
  have huw : vcF + uoW nj ≤ vcW nj d := by unfold vcW vcR; omega
  have hF : vcF = 20 := rfl
  have hsl := hxf.sl
  have hsp := hxf.sp
  ihave ⟨#HC, #HΦ, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  rw [← List.append_assoc]
  ihave ⟨Hv, Ht, #Htv⟩ := vstk_pop (a := a) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ Hv
  ihave ⟨⟨%w0, H0⟩, Hl, HW, HJ, Hfc⟩ := rsFr_call (k := uoW nj) (by omega) hsl $$ Hfr
  sl_step Hc with Ht
  any_goals (have := hfx.al; bv_omega)
  sl_step Hc
  sl_step Hc with H0
  sl_step Hc
  sl_regs z hz
  have hzA : Clobbers y z (1 :: callerSaved) := by subst hz; eclobu (fun _ _ => rfl)
  have hz2 : z 2 = x 2 - 160 := by subst hz; sl_simp; exact h2
  ihave Hl := slots_mv (b := z 2 - BitVec.ofNat 64 (8 * uoW nj)) (by rw [hz2]) $$ Hl
  iapply rt_unop_spec (x := z) (pm := pm) (by subst hz; sl_simp)
    (by subst hz; sl_simp; exact h3) (by rw [hz2]; bv_omega) (by rw [hz2]; bv_omega) hxf.nj
    $$ HC HΦ [] Hl HW HJ
  · rw [show z 11 = v by subst hz; sl_simp]; iexact Htv
  iintro %x1 %f1 %⟨hc1, hf1⟩ #Hr %_ Hl HW HJ
  sl_ret hz
  have hx1 : Clobbers y x1 (1 :: callerSaved) :=
    hzA.trans (hc1.mono fun j hj => List.mem_cons_of_mem _ hj)
  have hx12 : x1 2 = x 2 - 160 := (hx1 2 (by decide)).trans h2
  have hx10 : x1 0 = 0 := (hx1 0 (by decide)).trans h0
  have hx18 : x1 8 = BitVec.ofNat 64 (fi.fc.byte pc) := (hx1 8 (by decide)).trans h8
  sl_step Hc with H0
  ihave Hl := slots_mv (b := x 2 - 160 - BitVec.ofNat 64 (8 * uoW nj)) (by rw [hz2]) $$ Hl
  ihave Hfr := Hfc $$ H0 Hl HW HJ
  ihave Hv := vstk_push (a := a) (vs := ls ++ st) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ [Hv Ht]
  · iframe Hv Ht; iexact Htv
  ihave Hs : rsRes x f nj d m Φ p fi a pc ls (st ++ [v]) n $$ [Hv Hsl Hfr]
  · unfold rsRes; rw [← List.append_assoc]; iframe; ipureintro
    simp only [List.length_append, List.length_cons, List.length_nil]; exact ⟨hls, hd, hsm, hm⟩
  repeat' (first | un_go | sl_step Hc | sl_cases hc)

set_option maxHeartbeats 16000000 in
/-- `40004aec`: record the feedback bits `a5` and call `rt_get_length` on the top of the stack. -/
theorem gl_call {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {v : BitVec 64}
    {n : Nat} (hfx : Fix fi a E m) (hxf : XF x nj d) (hb : UH0 x y fi p a pc ls st) (hg : FKeep f g) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗
      rsRes x f nj d m Φ p fi a pc ls (st ++ [v]) n -∗
      WP (AExpr.run ⟨&vm_call_body+0x498#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hs
  have hb' := hb
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h8, hop⟩ := hb'
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  have hpc := depth_pc hs.2.1
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have huw : vcF + 172 ≤ vcW nj d := by unfold vcW vcR; omega
  have hF : vcF = 20 := rfl
  have hsl := hxf.sl
  have hsp := hxf.sp
  ihave ⟨#HC, #HΦ, #HRo, #Ho, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨HW, Hfc⟩ := rsFr_world $$ Hfr
  ihave ⟨%b, Hb, Hbc⟩ := rtWorld_fb hpc $$ Ho HW
  sl_step Hc
  sl_step Hc with Hb
  sl_step Hc
  sl_step Hc with Hb
  ihave HW := Hbc $$ Hb
  ihave Hfr := Hfc $$ HW
  rw [← List.append_assoc]
  ihave ⟨Hv, Ht, #Htv⟩ := vstk_pop (a := a) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ Hv
  ihave ⟨⟨%w0, H0⟩, Hl, HW, HJ, Hfc⟩ := rsFr_call (k := 172) (by omega) hsl $$ Hfr
  sl_step Hc with Ht
  any_goals (have := hfx.al; bv_omega)
  sl_step Hc
  sl_regs z hz
  have hzA : Clobbers y z (1 :: callerSaved) := by subst hz; eclobu (fun _ _ => rfl)
  have hz2 : z 2 = x 2 - 160 := by subst hz; sl_simp; exact h2
  ihave Hl := slots_mv (b := z 2 - 1376#64) (by rw [hz2]; try rfl) $$ Hl
  iapply rt_get_length_spec (x := z) (pm := pm) (by subst hz; sl_simp)
    (by subst hz; sl_simp; exact h3) (by rw [hz2]; bv_omega) (by rw [hz2]; bv_omega)
    $$ HC [] Hl HW HΦ
  · rw [show z 10 = v by subst hz; sl_simp]; iexact Htv
  iintro %x1 %hc1 #Hr Hl HW
  sl_ret hz
  have hx1 : Clobbers y x1 (1 :: callerSaved) :=
    hzA.trans (hc1.mono fun j hj => List.mem_cons_of_mem _ hj)
  ihave Hl := slots_mv (b := x 2 - 160 - BitVec.ofNat 64 (8 * 172)) (by rw [hz2]; try rfl) $$ Hl
  ihave Hfr := Hfc $$ H0 Hl HW HJ
  ihave Hv := vstk_push (a := a) (vs := ls ++ st) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ [Hv Ht]
  · iframe Hv Ht; iexact Htv
  sl_step Hc
  sl_regs w hw
  iapply un_st (v := v) hfx (hb.clob (by rw [← hw]; eclobu hx1)) hg $$ HR IH [] [Hv Hsl Hfr]
  · rw [show w 10 = x1 10 by rw [← hw]; sl_simp]; iexact Hr
  unfold rsRes; rw [← List.append_assoc]; iframe; ipureintro; exact ⟨hls, hd, hsm, hm⟩

set_option hygiene false in
macro "gl_go" : tactic => `(tactic| (
  sl_regs w hw
  iapply gl_call hfx hxf (hrs.clob (by rw [← hw]; eclobu (fun _ _ => rfl))) hg $$ HR IH Hs))

set_option maxHeartbeats 16000000 in
/-- `GET_LENGTH` (`40004ad4`). -/
theorem op_getlen {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hds : DS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (hop : fi.fc.byte pc = 41) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x480#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  obtain ⟨-, h1le, -, -, -⟩ := un_wf (Or.inr hop) (wf_at hfx.wf hd)
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  obtain ⟨st, v, rfl⟩ := pop1 h1le
  simp only [List.length_append, List.length_cons, List.length_nil] at h21 hd hm hsm
  have hrs : UH0 x y fi p a pc ls st :=
    ⟨⟨h0, h3, h4, h2, h9, h19, h20, by rw [h21, Nat.add_assoc], h22, h23, h24, h25, h26, h27⟩,
      h8, Or.inr hop⟩
  ihave ⟨#HC, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  rw [← List.append_assoc]
  ihave ⟨Hv, Ht, #Htv⟩ := vstk_pop (a := a) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ Hv
  sl_step Hc with Ht
  any_goals (have := hfx.al; bv_omega)
  ihave Hv := vstk_push (a := a) (vs := ls ++ st) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ [Hv Ht]
  · iframe Hv Ht; iexact Htv
  ihave Hs : rsRes x f nj d m Φ p fi a pc ls (st ++ [v]) n $$ [Hv Hsl Hfr]
  · unfold rsRes; rw [← List.append_assoc]; iframe; ipureintro
    simp only [List.length_append, List.length_cons, List.length_nil]; exact ⟨hls, hd, hsm, hm⟩
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases hc
  · ihave Hv' := valOk_open v $$ Htv
    icases Hv' with (%hn | %hs | ⟨%k, %ht, #Ho⟩)
    · exfalso; unfold IsNum at hn; rcases hn with h | h <;> bv_decide
    · exfalso; obtain ⟨h1, -⟩ := hs; bv_decide
    have t5 : v <<< 16#6 >>> 16#6 = v &&& ptrMask := by unfold ptrMask; bv_decide
    ihave %hpa := objAt_pure $$ Ho
    ihave ⟨%dqT, Hty, HretT⟩ := rsRes_ty $$ Hs Ho
    repeat' (first | (ihave Hs := HretT $$ Hty; gl_go) | sl_step Hc | sl_cases hb |
      (rw [t5]; sl_step Hc with Hty) | (have := hpa.1; omega))
  · repeat' (first | gl_go | sl_step Hc)

omit G HG in
theorem jif_wf {fc : FnCode} {pc k : Nat} (hop : fc.byte pc = 34 ∨ fc.byte pc = 35)
    (hw : fc.InstWF pc k) :
    opSize (fc.byte pc) = 3 ∧ 1 ≤ k ∧ fc.depthAt (pc + 3) = ((k - 1 : Nat) : Int) ∧
      fc.depthAt (fc.u16 (pc + 1)) = ((k - 1 : Nat) : Int) ∧ pc + 3 ≤ fc.len := by
  simp only [FnCode.InstWF, FnCode.effect, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2,
    Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE,
    Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.COUNT] at hw ⊢
  obtain ⟨-, h2, h3, -, h5, -, -, -, -, h10, h11, -⟩ := hw
  rcases hop with h | h <;> simp only [h] at h2 h3 h5 h10 h11 ⊢ <;> simp at h2 h3 h5 h10 h11 ⊢ <;> omega

omit G HG in
theorem u16_v (b1 b2 : Byte) :
    BitVec.setWidth 64 b2 <<< (8#6) ||| BitVec.setWidth 64 b1 =
      BitVec.ofNat 64 (b1.toNat + 256 * b2.toNat) := by
  have h1 := b1.isLt; have h2 := b2.isLt
  have e : BitVec.ofNat 64 (b1.toNat + 256 * b2.toNat) =
      BitVec.setWidth 64 b1 + 256#64 * BitVec.setWidth 64 b2 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_add]
  rw [e]; bv_decide

omit G HG in
theorem updX_eta {x : Nat → BitVec 64} {i : Nat} {v : BitVec 64} (h : x i = v) : x = updX x i v := by
  funext j; unfold updX; split
  · next hj => rw [hj.1, h]
  · rfl

set_option hygiene false in
macro "jif_regs" : tactic => `(tactic| (
  sl_regs w hw
  obtain ⟨k0, k3, k4, k2, k9, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hrs.clob hx1
  have k8 : x1 8 = BitVec.ofNat 64 (fi.fc.byte pc) := (hx1 8 (by decide)).trans h8))

set_option hygiene false in
macro "jif_adv" : tactic => `(tactic| (
  jif_regs
  iapply run_adv (pc := pc) (ls := ls) (st := st) (n := n + 1) ?rs (hg.trans hf1.fkeep)
    (by rw [← hw]; sl_simp; first | exact k8 | (rw [← e8]; exact k8)) (by omega) (by rw [hsz]; have := hfx.wf.2.1; omega) $$ HR IH
  case rs => rs_close hw
  unfold rsRes; rw [hsz]; iframe Hv Hsl Hfr; ipureintro
  exact ⟨hls, by rw [hnext]; try simp, by omega, by omega⟩))

set_option hygiene false in
macro "jif_jmp" : tactic => `(tactic| (
  jif_regs
  ihave IH := runLoop_here $$ IH
  unfold runLoopAt
  iapply IH $$ %w %f1 %(fi.fc.u16 (pc + 1)) %ls %st %(n + 1) [] [Hv Hsl Hfr]
  · ipureintro
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hg.trans hf1.fkeep⟩ <;>
      rw [← hw] <;> first | (guard_target =~ Clobbers _ _ _; lclob (by assumption); done) | sl_simp <;>
      try with_reducible assumption
    rw [u16_v]; try rfl
  unfold rsRes; iframe Hv Hsl Hfr; ipureintro
  exact ⟨hls, by rw [hjmp]; try simp, by omega, by omega⟩))

set_option hygiene false in
macro "jif_jb" : tactic => `(tactic| (
  sl_step Hc with Hb2
  try any_goals (have := hfx.al; bv_omega)
  sl_step Hc with Hb1
  try any_goals (have := hfx.al; bv_omega)
  sl_step Hc; sl_step Hc; sl_step Hc
  jif_jmp))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `400049cc`: record the feedback bits `a5`, call `rt_truthy` on `a0` (the popped condition) and
either advance or jump to the target. -/
theorem jif_call {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hrs : RS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (h8 : y 8 = BitVec.ofNat 64 (fi.fc.byte pc))
    (h13 : y 13 = fi.codeP + BitVec.ofNat 64 pc) (hop : fi.fc.byte pc = 34 ∨ fi.fc.byte pc = 35)
    (hd : fi.fc.depthAt pc = ((st.length + 1 : Nat) : Int)) (hls : ls.length = fi.fc.nlocals)
    (hsm : st.length + 1 ≤ fi.fc.maxStack) (hm : ls.length + st.length + (n + 1) = m) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ □ valOk (y 10) -∗ vstk a (ls ++ st) -∗
      slots (a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (n + 1) -∗ rsFr x f nj d m Φ p a -∗
      WP (AExpr.run ⟨&vm_call_body+0x378#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH #Hr Hv Hsl Hfr
  have hpc := depth_pc hd
  obtain ⟨hsz, -, hnext, hjmp, hlen⟩ := jif_wf hop (wf_at hfx.wf hd)
  have hF : vcF = 20 := rfl
  have : vcF ≤ vcW nj d := by unfold vcW; omega
  have hsl := hxf.sl
  ihave ⟨#HC, #HΦ, #HRo, #Ho, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  ihave #Hb1 := code_cell (i := pc + 1) (by omega) $$ Ho
  ihave #Hb2 := code_cell (i := pc + 2) (by omega) $$ Ho
  ihave ⟨⟨%w0, H0⟩, Hl, HW, HJ, Hfc⟩ := rsFr_call (k := 0) (by omega) hsl $$ Hfr
  ihave ⟨%b, Hb, Hbc⟩ := rtWorld_fb hpc $$ Ho HW
  have hsp := hxf.sp
  obtain ⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩ := id hrs
  sl_step Hc
  sl_step Hc with Hb
  sl_step Hc with H0
  sl_step Hc
  sl_step Hc with Hb
  ihave HW := Hbc $$ Hb
  sl_step Hc
  sl_regs z hz
  have hzA : Clobbers y z (1 :: callerSaved) := by subst hz; eclobu (fun _ _ => rfl)
  iapply rt_truthy_spec (x := z) (pm := pm) (by subst hz; sl_simp; try exact h0) $$ HC [] HW
  · rw [show z 10 = y 10 by subst hz; sl_simp]; iexact Hr
  iintro %x1 %f1 %⟨hc1, hf1, h10⟩ HW
  sl_ret hz
  have hx1 : Clobbers y x1 (1 :: callerSaved) :=
    hzA.trans (hc1.mono fun j hj => List.mem_cons_of_mem _ hj)
  have hx12 : x1 2 = x 2 - 160 := (hx1 2 (by decide)).trans h2
  have e8 : x1 8 = 34#64 ∨ x1 8 = 35#64 := by
    rw [(hx1 8 (by decide)).trans h8]; rcases hop with h | h <;> rw [h] <;> simp
  rcases h10 with e10 | e10 <;> rcases e8 with e8 | e8 <;> rw [updX_eta e8, updX_eta e10]
  all_goals
    sl_step Hc
    sl_step Hc
    sl_step Hc with H0
    ihave Hfr := Hfc $$ H0 Hl HW HJ
    sl_step Hc
    try simp (config := {decide := true}) only [↓reduceIte]
  · jif_jb
  · jif_adv
  · jif_adv
  · jif_jb

set_option hygiene false in
macro "jif_go" : tactic => `(tactic| (
  sl_regs w hw
  iapply jif_call (y := w) hfx hxf ?rs hg (by rw [← hw]; sl_simp; exact h8)
    (by rw [← hw]; sl_simp; exact h13) hop (by omega) hls (by omega) (by omega) $$ HR IH [] Hv Hsl Hfr
  case rs => rs_close hw
  rw [show w 10 = v by rw [← hw]; sl_simp]; iexact Htv))

set_option maxHeartbeats 16000000 in
/-- `JMP_IF_FALSE` and `JMP_IF_TRUE` (`40004984`). -/
theorem op_jif {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hds : DS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (hop : fi.fc.byte pc = 34 ∨ fi.fc.byte pc = 35) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x330#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  obtain ⟨-, h1le, -, -, -⟩ := jif_wf hop (wf_at hfx.wf hd)
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  obtain ⟨st, v, rfl⟩ := pop1 h1le
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at h21 hd hm hsm
  ihave ⟨#HC, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  rw [← List.append_assoc]
  ihave ⟨Hv, Ht, #Htv⟩ := vstk_pop (a := a) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ Hv
  sl_step Hc with Ht
  any_goals (have := hfx.al; bv_omega)
  ihave Hsl := slots_give1 (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (c := a + BitVec.ofNat 64 (8 * (ls.length + (st ++ [v]).length)))
    (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
          show ∀ k, 8 * (ls.length + (k + 1)) = 8 * (ls.length + k) + 8 from fun k => by omega,
          BitVec.ofNat_add, BitVec.add_assoc]; rfl) $$ [Ht Hsl]
  · iframe Ht Hsl
  repeat' (first | jif_go | sl_step Hc | sl_cases hc)

end run
end JuicySteak.Sep
