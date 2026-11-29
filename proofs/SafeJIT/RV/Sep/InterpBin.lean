/-
The interpreter's binary operators (`ADD` … `SNE`, handler at `40004854`): the `int32` fast
paths inline, everything else through `rt_binop`.
-/
import SafeJIT.RV.Sep.Intf.InterpBin
import SafeJIT.RV.Sep.Intf.InterpRun

set_option linter.unusedSectionVars false

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [Holds SafeJIT.Sep.rt_binop_spec.Stmt]
variable [Holds SafeJIT.Sep.run_adv.Stmt]
variable [HG : HeapGS]

section run
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}

omit G HG in
theorem bin_wf {fc : FnCode} {pc k : Nat} (hop : 8 ≤ fc.byte pc ∧ fc.byte pc ≤ 26)
    (hw : fc.InstWF pc k) :
    opSize (fc.byte pc) = 1 ∧ 2 ≤ k ∧ fc.depthAt (pc + 1) = ((k - 1 : Nat) : Int) ∧
      k - 1 ≤ fc.maxStack ∧ pc + 1 ≤ fc.len := by
  have hs : opSize (fc.byte pc) = 1 := by
    unfold opSize opArgBytes; rw [if_neg (by omega), if_neg (by omega)]
  have he : fc.effect pc = (2, 1) := by
    unfold FnCode.effect
    simp only [Op.CONST, Op.GET_LOCAL, Op.GET_GLOBAL, Op.POP, Op.SET_LOCAL, Op.SET_GLOBAL,
      Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.RETURN, Op.DUP, Op.DUP2, Op.ADD, Op.SNE]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hop]
  unfold FnCode.InstWF at hw
  simp only [he, hs] at hw
  obtain ⟨-, h1, h2, -, h4, -, -, -, -, -, h10, -⟩ := hw
  refine ⟨hs, h2, ?_, by omega, h1⟩
  rw [h10 ⟨by simp [Op.JMP]; omega, by simp [Op.RETURN]; omega⟩]; congr 1; omega

/-- The registers inside the binop handler: the loop's, with `s0` the opcode and `a3` the
stack pointer after the instruction. -/
structure BH0 (x y : Nat → BitVec 64) (fi : FnInfo) (p a : Addr) (pc : Nat) (ls st : List (BitVec 64)) :
    Prop extends RS x y fi p a pc (ls.length + st.length + 2) where
  h8 : y 8 = BitVec.ofNat 64 (fi.fc.byte pc)
  hop : 8 ≤ fi.fc.byte pc ∧ fi.fc.byte pc ≤ 26
  h13 : y 13 = a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))

/-- `BH0`, with the operands still in `a1` and `a2`. -/
structure BH (x y : Nat → BitVec 64) (fi : FnInfo) (p a : Addr) (pc : Nat) (ls st : List (BitVec 64))
    (va vb : BitVec 64) : Prop extends BH0 x y fi p a pc ls st where
  h11 : y 11 = va
  h12 : y 12 = vb

omit G HG in
theorem BH0.clob {y y' : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)}
    (h : BH0 x y fi p a pc ls st) (hc : Clobbers y y' (1 :: callerSaved)) (h13 : y' 13 = y 13) :
    BH0 x y' fi p a pc ls st :=
  ⟨h.toRS.clob hc, by rw [hc 8 (by decide)]; exact h.h8, h.hop, h13.trans h.h13⟩

set_option maxHeartbeats 8000000 in
/-- `40004900`: store the result `a0` over the first operand and advance. -/
theorem bin_st {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {va vb : BitVec 64}
    {n : Nat} (hfx : Fix fi a E m) (hb : BH0 x y fi p a pc ls st) (hg : FKeep f g)
    (hR : Bc.BinRes (fi.fc.byte pc) va vb (y 10)) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ □ valOk (y 10) -∗
      rsRes x f nj d m Φ p fi a pc ls (st ++ [va, vb]) n -∗
      WP (AExpr.run ⟨&vm_call_body+0x2ac#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH #Hr Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h8, hop, h13⟩ := hb
  have hpc := depth_pc hd
  obtain ⟨hsz, -, hnext, hd1, hlen⟩ := bin_wf hop (wf_at hfx.wf hd)
  simp only [List.length_append, List.length_cons, List.length_nil] at hd hm hsm hnext hd1
  ihave ⟨#HC, #HΦ, #HRo, #Ho, #Hcs, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  rw [show ls ++ (st ++ [va, vb]) = ls ++ st ++ [va] ++ [vb] by simp]
  ihave ⟨Hv, Hb, -⟩ := vstk_pop (a := a) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)))
    (by simp only [List.length_append, List.length_cons, List.length_nil]; try bv_omega) $$ Hv
  ihave ⟨Hv, Ha, -⟩ := vstk_pop (a := a) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (by simp) $$ Hv
  sl_step Hc with Ha
  any_goals (have := hfx.al; bv_omega)
  sl_step Hc
  sl_step Hc
  ihave Hv := vstk_push (a := a) (vs := ls ++ st) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ [Hv Ha]
  · iframe Hv Ha; iexact Hr
  have hsb : a + BitVec.ofNat 64 (8 * (ls.length + (st ++ [va, vb]).length)) =
      a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)) + 8 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega
  ihave Hsl := slots_mv hsb $$ Hsl
  ihave Hsl := slots_give1 rfl $$ [Hb Hsl]
  · iframe
  sl_regs w hw
  iapply run_adv (pc := pc) (ls := ls) (st := st ++ [y 10]) (n := n + 1) ?rs hg
    (by rw [← hw]; sl_simp; exact h8) (by omega) (by rw [hsz]; have := hfx.wf.2.1; omega) $$ HR IH
  case rs => rs_close hw
  unfold rsRes
  rw [hsz]
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]
    exact ⟨hls, by rw [hnext]; omega, by omega, by omega⟩
  rw [← List.append_assoc]
  ihave Hfr := rsFr_step (pc := pc) (ls := ls) (Bc.Step.binop (y 10) (by simp only [Op.ADD]; omega) (by simp only [Op.SNE]; omega) hR) $$ Hfr
  iframe Hv Hfr
  iapply slots_mv ?_ $$ Hsl
  simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega

set_option maxHeartbeats 8000000 in
/-- `40004f08`: record an `int32` result in the feedback, then store it. -/
theorem bin_fb1 {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {va vb : BitVec 64}
    {n : Nat} (hfx : Fix fi a E m) (hb : BH0 x y fi p a pc ls st) (hg : FKeep f g)
    (hR : Bc.BinRes (fi.fc.byte pc) va vb (y 10)) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ □ valOk (y 10) -∗
      rsRes x f nj d m Φ p fi a pc ls (st ++ [va, vb]) n -∗
      WP (AExpr.run ⟨&vm_call_body+0x8b4#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH #Hr Hs
  have hb' := hb
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h8, hop, h13⟩ := hb'
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  have hpc := depth_pc hs.2.1
  ihave ⟨#HC, #HΦ, #HRo, #Ho, #Hcs, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨HW, Hfc⟩ := rsFr_world $$ Hfr
  ihave ⟨%b, Hb, Hbc⟩ := rtWorld_fb hpc $$ Ho HW
  sl_step Hc
  sl_step Hc with Hb
  sl_step Hc
  sl_step Hc with Hb
  sl_step Hc
  ihave HW := Hbc $$ Hb
  ihave Hfr := Hfc $$ HW
  sl_regs w hw
  iapply bin_st (va := va) (vb := vb) hfx (hb.clob (by rw [← hw]; eclobu (fun _ _ => rfl))
    (by rw [← hw]; sl_simp)) hg
    (by rw [show w 10 = y 10 by rw [← hw]; sl_simp]; exact hR) $$ HR IH [] [Hv Hsl Hfr]
  · rw [show w 10 = y 10 by rw [← hw]; sl_simp]; iexact Hr
  unfold rsRes; iframe; ipureintro; exact hs

set_option maxHeartbeats 8000000 in
/-- `40004f40`: box the `int32` in `a4`. -/
theorem bin_box {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {va vb : BitVec 64}
    {n : Nat} (hfx : Fix fi a E m) (hb : BH0 x y fi p a pc ls st) (hg : FKeep f g)
    (hlt : fi.fc.byte pc < 19) (hII : Bc.IsInt va ∧ Bc.IsInt vb)
    (hI : ∀ u, Bc.bitOp (fi.fc.byte pc) (Bc.lo32 va) (Bc.lo32 vb) = some u → Bc.lo32 (y 14) = u)
    (hA : ∀ v, Bc.arith (fi.fc.byte pc) (Bc.lo32 va).toInt (Bc.lo32 vb).toInt = some v →
      Bc.IsI32 v ∧ Bc.lo32 (y 14) = BitVec.ofInt 32 v) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗
      rsRes x f nj d m Φ p fi a pc ls (st ++ [va, vb]) n -∗
      WP (AExpr.run ⟨&vm_call_body+0x8ec#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hs
  ihave ⟨#HC, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  iterate 6 sl_step Hc
  sl_regs w hw
  iapply bin_fb1 (va := va) (vb := vb) hfx (hb.clob (by rw [← hw]; eclobu (fun _ _ => rfl))
    (by rw [← hw]; sl_simp)) hg ⟨fun h => absurd h (by omega), fun _ _ u hu => by
      have := hb.h0
      rw [← hw]; sl_simp; rw [← hI u hu]; unfold Bc.mkInt Bc.lo32; bv_decide,
      fun _ _ _ hm hn _ v hv _ => by
      rw [hm.int hII.1, hn.int hII.2] at hv
      exact .inl ⟨(hA v hv).1, by
      have := hb.h0
      rw [← hw]; sl_simp; rw [← (hA v hv).2]; unfold Bc.mkInt Bc.lo32; bv_decide⟩,
      fun _ _ _ _ _ _ hc => absurd (Bc.cmpZ_range hc).1 (by omega)⟩ $$ HR IH [] Hs
  iapply isNum_valOk
  have := hb.h0; rw [← hw]; sl_simp; unfold IsNum; right; bv_decide

set_option maxHeartbeats 16000000 in
/-- `40004f64`: an `int32` fast path that does not apply; record a double and call
`rt_binop`. -/
theorem bin_slow {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {va vb : BitVec 64}
    {n : Nat} (hfx : Fix fi a E m) (hxf : XF x nj d) (hb : BH x y fi p a pc ls st va vb)
    (hg : FKeep f g) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗
      rsRes x f nj d m Φ p fi a pc ls (st ++ [va, vb]) n -∗
      WP (AExpr.run ⟨&vm_call_body+0x910#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hs
  have hb' := hb
  obtain ⟨⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h8, hop, h13⟩, h11, h12⟩ := hb'
  have hbw : vcF + boW nj ≤ vcW nj d := by unfold vcW vcR; omega
  have hF : vcF = 20 := rfl
  have hsl := hxf.sl
  have hsp := hxf.sp
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  have hpc := depth_pc hs.2.1
  ihave ⟨#HC, #HΦ, #HRo, #Ho, #Hcs, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  rw [show ls ++ (st ++ [va, vb]) = (ls ++ st) ++ [va, vb] by simp]
  ihave ⟨Hv, #Hva, #Hvb⟩ := vstk_ops $$ Hv
  ihave ⟨⟨%w0, H0⟩, Hl, HW, HJ, Hfc⟩ := rsFr_call (k := boW nj) (by omega) hsl $$ Hfr
  ihave ⟨%b, Hb, Hbc⟩ := rtWorld_fb hpc $$ Ho HW
  sl_step Hc
  sl_step Hc with Hb
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hb
  ihave HW := Hbc $$ Hb
  sl_step Hc
  sl_regs z hz
  have hzA : Clobbers y z (1 :: callerSaved) := by subst hz; eclobu (fun _ _ => rfl)
  have hz2 : z 2 = x 2 - 160 := by subst hz; sl_simp; exact h2
  ihave Hl := slots_mv (b := z 2 - BitVec.ofNat 64 (8 * boW nj)) (by rw [hz2]) $$ Hl
  iapply rt_binop_spec (x := z) (pm := pm) (by subst hz; sl_simp)
    (by subst hz; sl_simp; exact h3) (by rw [hz2]; bv_omega) (by rw [hz2]; bv_omega) hxf.nj
    $$ HC HΦ [] [] Hl HW HJ
  · rw [show z 11 = va by subst hz; sl_simp; exact h11]; iexact Hva
  · rw [show z 12 = vb by subst hz; sl_simp; exact h12]; iexact Hvb
  iintro %x1 %f1 %⟨hc1, hf1⟩ #Hr %hP Hl HW HJ
  sl_ret hz
  have e10 : (z 10).toNat = fi.fc.byte pc := by
    rw [show z 10 = BitVec.ofNat 64 (fi.fc.byte pc) by subst hz; sl_simp; exact h8]
    simp only [BitVec.toNat_ofNat]; omega
  have e11 : z 11 = va := by subst hz; sl_simp; exact h11
  have e12 : z 12 = vb := by subst hz; sl_simp; exact h12
  have hR1 : Bc.BinRes (fi.fc.byte pc) va vb (x1 10) :=
    ⟨fun h => hP.1 (by rw [e10]; omega), fun ha hb u hu =>
      hP.2.1 (by rw [e11]; exact ha) (by rw [e12]; exact hb) u (by rw [e10, e11, e12]; exact hu),
      fun hF mm nn ha hb h18 v hv hi => hP.2.2.1 hF mm nn (by rw [e11]; exact ha) (by rw [e12]; exact hb)
        (by rw [e10, e11, e12]; exact h18) v (by rw [e10]; exact hv) hi,
      fun hF mm nn ha hb c hc => hP.2.2.2 hF mm nn (by rw [e11]; exact ha) (by rw [e12]; exact hb) c
        (by rw [e10]; exact hc)⟩
  have hx1 : Clobbers y x1 (1 :: callerSaved) :=
    hzA.trans (hc1.mono fun j hj => List.mem_cons_of_mem _ hj)
  have hx12 : x1 2 = x 2 - 160 := (hx1 2 (by decide)).trans h2
  sl_step Hc
  sl_step Hc
  ihave Hl := slots_mv (b := x 2 - 160 - BitVec.ofNat 64 (8 * boW nj)) (by rw [hz2]) $$ Hl
  ihave Hfr := Hfc $$ H0 Hl HW HJ
  sl_regs w hw
  iapply bin_st (va := va) (vb := vb) hfx (hb.toBH0.clob (by rw [← hw]; eclobu hx1)
    (by rw [← hw]; sl_simp)) (hg.trans hf1)
    (by rw [show w 10 = x1 10 by rw [← hw]; sl_simp]; exact hR1) $$ HR IH [] [Hv Hsl Hfr]
  · rw [show w 10 = x1 10 by rw [← hw]; sl_simp]; iexact Hr
  unfold rsRes
  rw [show ls ++ (st ++ [va, vb]) = (ls ++ st) ++ [va, vb] by simp]
  iframe; ipureintro; exact hs

omit G HG in
theorem BH.clob {y y' : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {va vb : BitVec 64}
    (h : BH x y fi p a pc ls st va vb) (hc : Clobbers y y' (1 :: callerSaved)) (h13 : y' 13 = y 13)
    (h11 : y' 11 = y 11) (h12 : y' 12 = y 12) : BH x y' fi p a pc ls st va vb :=
  ⟨h.toBH0.clob hc h13, h11.trans h.h11, h12.trans h.h12⟩

set_option maxHeartbeats 16000000 in
/-- `400048dc`: record the operand types in the feedback and call `rt_binop`. -/
theorem bin_gen {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {va vb : BitVec 64}
    {n : Nat} (hfx : Fix fi a E m) (hxf : XF x nj d) (hb : BH x y fi p a pc ls st va vb)
    (hg : FKeep f g) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗
      rsRes x f nj d m Φ p fi a pc ls (st ++ [va, vb]) n -∗
      WP (AExpr.run ⟨&vm_call_body+0x288#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hs
  have hb' := hb
  obtain ⟨⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h8, hop, h13⟩, h11, h12⟩ := hb'
  have hbw : vcF + boW nj ≤ vcW nj d := by unfold vcW vcR; omega
  have hF : vcF = 20 := rfl
  have hsl := hxf.sl
  have hsp := hxf.sp
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  have hpc := depth_pc hs.2.1
  ihave ⟨#HC, #HΦ, #HRo, #Ho, #Hcs, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  rw [show ls ++ (st ++ [va, vb]) = (ls ++ st) ++ [va, vb] by simp]
  ihave ⟨Hv, #Hva, #Hvb⟩ := vstk_ops $$ Hv
  ihave ⟨⟨%w0, H0⟩, Hl, HW, HJ, Hfc⟩ := rsFr_call (k := boW nj) (by omega) hsl $$ Hfr
  ihave ⟨%b, Hb, Hbc⟩ := rtWorld_fb hpc $$ Ho HW
  sl_step Hc
  sl_step Hc with Hb
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hb
  ihave HW := Hbc $$ Hb
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hzA : Clobbers y z (1 :: callerSaved) := by subst hz; eclobu (fun _ _ => rfl)
  have hz2 : z 2 = x 2 - 160 := by subst hz; sl_simp; exact h2
  ihave Hl := slots_mv (b := z 2 - BitVec.ofNat 64 (8 * boW nj)) (by rw [hz2]) $$ Hl
  iapply rt_binop_spec (x := z) (pm := pm) (by subst hz; sl_simp)
    (by subst hz; sl_simp; exact h3) (by rw [hz2]; bv_omega) (by rw [hz2]; bv_omega) hxf.nj
    $$ HC HΦ [] [] Hl HW HJ
  · rw [show z 11 = va by subst hz; sl_simp; exact h11]; iexact Hva
  · rw [show z 12 = vb by subst hz; sl_simp; exact h12]; iexact Hvb
  iintro %x1 %f1 %⟨hc1, hf1⟩ #Hr %hP Hl HW HJ
  sl_ret hz
  have e10 : (z 10).toNat = fi.fc.byte pc := by
    rw [show z 10 = BitVec.ofNat 64 (fi.fc.byte pc) by subst hz; sl_simp; exact h8]
    simp only [BitVec.toNat_ofNat]; omega
  have e11 : z 11 = va := by subst hz; sl_simp; exact h11
  have e12 : z 12 = vb := by subst hz; sl_simp; exact h12
  have hR1 : Bc.BinRes (fi.fc.byte pc) va vb (x1 10) :=
    ⟨fun h => hP.1 (by rw [e10]; omega), fun ha hb u hu =>
      hP.2.1 (by rw [e11]; exact ha) (by rw [e12]; exact hb) u (by rw [e10, e11, e12]; exact hu),
      fun hF mm nn ha hb h18 v hv hi => hP.2.2.1 hF mm nn (by rw [e11]; exact ha) (by rw [e12]; exact hb)
        (by rw [e10, e11, e12]; exact h18) v (by rw [e10]; exact hv) hi,
      fun hF mm nn ha hb c hc => hP.2.2.2 hF mm nn (by rw [e11]; exact ha) (by rw [e12]; exact hb) c
        (by rw [e10]; exact hc)⟩
  have hx1 : Clobbers y x1 (1 :: callerSaved) :=
    hzA.trans (hc1.mono fun j hj => List.mem_cons_of_mem _ hj)
  have hx12 : x1 2 = x 2 - 160 := (hx1 2 (by decide)).trans h2
  sl_step Hc
  ihave Hl := slots_mv (b := x 2 - 160 - BitVec.ofNat 64 (8 * boW nj)) (by rw [hz2]) $$ Hl
  ihave Hfr := Hfc $$ H0 Hl HW HJ
  sl_regs w hw
  iapply bin_st (va := va) (vb := vb) hfx (hb.toBH0.clob (by rw [← hw]; eclobu hx1)
    (by rw [← hw]; sl_simp)) (hg.trans hf1)
    (by rw [show w 10 = x1 10 by rw [← hw]; sl_simp]; exact hR1) $$ HR IH [] [Hv Hsl Hfr]
  · rw [show w 10 = x1 10 by rw [← hw]; sl_simp]; iexact Hr
  unfold rsRes
  rw [show ls ++ (st ++ [va, vb]) = (ls ++ st) ++ [va, vb] by simp]
  iframe; ipureintro; exact hs

set_option maxHeartbeats 8000000 in
/-- `400048b0`: classify the second operand, then the generic path. -/
theorem bin_clsb {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {va vb : BitVec 64}
    {n : Nat} (hfx : Fix fi a E m) (hxf : XF x nj d) (hb : BH x y fi p a pc ls st va vb)
    (hg : FKeep f g) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗
      rsRes x f nj d m Φ p fi a pc ls (st ++ [va, vb]) n -∗
      WP (AExpr.run ⟨&vm_call_body+0x25c#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hs
  ihave ⟨#HC, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  have := hb.h0
  repeat' (first | bin_go bin_gen | sl_step Hc | sl_cases hc)

def binTbl : Nat → BitVec 32
  | 0 => &vm_call_body+0x904#32
  | 1 => &vm_call_body+0x8dc#32
  | 2 => &vm_call_body+0x95c#32
  | 3 => &vm_call_body+0x944#32
  | 4 => &vm_call_body+0x93c#32
  | 5 => &vm_call_body+0x934#32
  | 6 => &vm_call_body+0x9a8#32
  | 7 => &vm_call_body+0x9a0#32
  | 8 => &vm_call_body+0x998#32
  | 9 => &vm_call_body+0x988#32
  | 10 => &vm_call_body+0x9c4#32
  | 11 => &vm_call_body+0x9b0#32
  | 12 => &vm_call_body+0x9d8#32
  | 13 => &vm_call_body+0x974#32
  | 14 => &vm_call_body+0x89c#32
  | 15 => &vm_call_body+0x8c8#32
  | 16 => &vm_call_body+0x89c#32
  | 17 => &vm_call_body+0x8c8#32
  | _ => 0#32

omit G HG in
theorem binTbl_img : (postText.drop 7212).take (tblB binTbl 18).length = tblB binTbl 18 := by
  decide +kernel

set_option hygiene false in
/-- Leave an `int32` fast path at one of its joins. -/
macro "bin_fin" : tactic => `(tactic| first
  | (sl_regs w hw
     iapply bin_box (va := va) (vb := vb) hfx (hb.toBH0.clob (by rw [← hw]; eclobu (fun _ _ => rfl))
       (by rw [← hw]; sl_simp)) hg (by omega) hII
       (fun u hu => by
         (try rw [hkk] at hu)
         (try rw [hk8] at hu)
         first
         | (exfalso; simp [Bc.bitOp] at hu; done)
         | (simp only [Bc.bitOp, Option.some.injEq, reduceIte, Nat.reduceEqDiff] at hu
            subst hu
            have h11 := hb.h11; have h12 := hb.h12
            subst h11 h12
            rw [← hw]; sl_simp; unfold Bc.lo32; bv_decide))
       (fun v hv => by
         (try rw [hkk] at hv)
         (try rw [hk8] at hv)
         have h11 := hb.h11; have h12 := hb.h12
         subst h11 h12
         rcases Bc.arith_some hv with ⟨ho, rfl⟩ | ⟨ho, rfl⟩ | ⟨ho, rfl⟩ | ⟨ho, ⟨hy0, hd, -⟩, rfl⟩ | ⟨ho, rfl⟩ <;>
         first
         | (exfalso; revert ho; decide)
         | (refine ⟨?_, ?_⟩
            · first
              | (refine Bc.i32_add _ _ ?_; (try sl_simp at *); unfold Bc.lo32 at *; bv_decide)
              | (refine Bc.i32_sub _ _ ?_; (try sl_simp at *); unfold Bc.lo32 at *; bv_decide)
              | (refine Bc.i32_mul _ _ ?_; (try sl_simp at *); unfold Bc.lo32 at *; bv_decide)
              | (refine Bc.i32_div _ _ ?_; (try sl_simp at *); unfold Bc.lo32 at *; bv_decide)
              | (simp only [BitVec.ofInt_toInt]; refine Bc.i32_nat _ ?_
                 (try sl_simp at *); unfold Bc.lo32 at *; bv_decide)
            · first
              | (simp only [BitVec.ofInt_toInt, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
                 rw [← hw]; sl_simp; unfold Bc.lo32; bv_decide)
              | (simp only [Bc.ofInt_add, Bc.ofInt_sub, Bc.ofInt_mul]
                 rw [← hw]; sl_simp; unfold Bc.lo32; bv_decide)
              | (have hyb := Bc.ne_zero_of_toInt hy0
                 rw [Bc.ofInt_div _ _ hd, ← hw]; sl_simp; (try sl_simp at *); unfold Bc.lo32 at *; bv_decide))) $$ HR IH Hs)
  | bin_go bin_slow
  | (sl_regs w hw
     iapply bin_fb1 (va := va) (vb := vb) hfx (hb.toBH0.clob (by rw [← hw]; eclobu (fun _ _ => rfl))
       (by rw [← hw]; sl_simp)) hg
       ⟨fun h19 => by
         first
         | (exfalso; omega)
         | (rw [← hw]; sl_simp; unfold Bc.IsBool Bc.vTrue Bc.vFalse; first | bv_decide | (split <;> bv_decide)),
        fun _ _ u hu => by
          (try rw [hkk] at hu)
          (try rw [hk8] at hu)
          exfalso; simp [Bc.bitOp] at hu,
        fun _ _ _ _ _ _ v hv _ => by
          (try rw [hkk] at hv)
          (try rw [hk8] at hv)
          exfalso; simp [Bc.arith] at hv,
        Bc.CmpRes.of_int hII fun _ c hc => by
          (try rw [hkk] at hc)
          (try rw [hk8] at hc)
          first
          | (exfalso; simp [Bc.cmpOp] at hc; done)
          | (simp (config := { decide := true }) only [Bc.cmpOp, Option.some.injEq, reduceIte,
               Nat.reduceEqDiff, true_or, or_true, or_self] at hc
             subst hc
             have h11 := hb.h11; have h12 := hb.h12
             subst h11 h12
             rw [← hw]; sl_simp; unfold Bc.boolV Bc.vTrue Bc.vFalse Bc.lo32
             first | bv_decide | (split <;> bv_decide) | (split <;> split <;> bv_decide))⟩
       $$ HR IH [] Hs
     iapply special_valOk; rw [← hw]; sl_simp; unfold IsSpecial ptrMask
     first | bv_decide | (split <;> bv_decide)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `40004e50`: both operands are `int32`s; the fast paths. -/
theorem bin_int {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {va vb : BitVec 64}
    {n : Nat} (hfx : Fix fi a E m) (hxf : XF x nj d) (hb : BH x y fi p a pc ls st va vb)
    (hg : FKeep f g) (h15 : y 15 = BitVec.ofNat 64 (fi.fc.byte pc)) (hII : Bc.IsInt va ∧ Bc.IsInt vb) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗
      rsRes x f nj d m Φ p fi a pc ls (st ++ [va, vb]) n -∗
      WP (AExpr.run ⟨&vm_call_body+0x7fc#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hs
  ihave ⟨#HC, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%hpm, -, -, HI⟩ := rtCtx_open $$ HC
  ihave HT := roImg_bytes (pm := pm) 7212 _ binTbl_img (by decide) $$ HI
  have hop := hb.hop
  have := hb.h0
  by_cases hk8 : fi.fc.byte pc = 8
  · rw [hk8] at h15
    repeat' (first | bin_fin | sl_step Hc | bin_cs)
  have hk9 : fi.fc.byte pc - 9 < 18 := by omega
  ihave ⟨Ht, -⟩ := tbl_rd binTbl 18 _ hk9 (&_etext#64 + BitVec.ofNat 64 7212)
    (&rodata+0x1c2c#64 + BitVec.ofNat 64 (4 * (fi.fc.byte pc - 9))) (by bv_omega) $$ HT
  generalize hkk : fi.fc.byte pc = k at h15 hop hk8 hk9 ⊢
  have hk : k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try simp only [binTbl, Nat.reduceSub]
    repeat' (first | bin_fin | sl_step Hc | sl_step Hc with Ht | bin_cs | (simp only [h15]; bv_decide))

omit G HG in
theorem bin_isInt2 {u v t1 t2 : BitVec 64} (h1 : t1 = u >>> 48 ∧ t2 = 65529#64) (h2 : t1 = t2)
    (h3 : ¬¬ v >>> 48#6 = t1) : Bc.IsInt u ∧ Bc.IsInt v := by
  obtain ⟨rfl, rfl⟩ := h1
  unfold Bc.IsInt; constructor <;> bv_decide

set_option hygiene false in
macro "bin_goi" : tactic => `(tactic| (
  sl_regs w hw
  iapply bin_int hfx hxf (hb.clob (by rw [← hw]; eclobu (fun _ _ => rfl)) (by rw [← hw]; sl_simp)
    (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp)) hg (by rw [← hw]; sl_simp; exact hz15)
    (by rw [← hb.h11, ← hb.h12]; exact bin_isInt2 hzt ‹z 10 = z 14› hc) $$ HR IH Hs))

set_option maxHeartbeats 16000000 in
/-- `4000485c`: the operands are loaded; dispatch on their types. -/
theorem bin_cls {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {va vb : BitVec 64}
    {n : Nat} (hfx : Fix fi a E m) (hxf : XF x nj d)
    (hrs : RS x y fi p a pc (ls.length + st.length + 2)) (hg : FKeep f g)
    (h8 : y 8 = BitVec.ofNat 64 (fi.fc.byte pc)) (hop : 8 ≤ fi.fc.byte pc ∧ fi.fc.byte pc ≤ 26)
    (h11 : y 11 = va) (h12 : y 12 = vb) (h15 : y 15 = BitVec.ofNat 64 (fi.fc.byte pc)) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗
      rsRes x f nj d m Φ p fi a pc ls (st ++ [va, vb]) n -∗
      WP (AExpr.run ⟨&vm_call_body+0x208#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hs
  ihave ⟨#HC, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  have := hrs.h0
  have h21 := hrs.h21
  iterate 4 sl_step Hc
  sl_regs z hz
  have hb : BH x z fi p a pc ls st va vb :=
    ⟨⟨hrs.clob (by rw [← hz]; eclobu (fun _ _ => rfl)), by rw [← hz]; sl_simp; exact h8, hop,
      by rw [← hz]; sl_simp; rw [h21]; bv_omega⟩, by rw [← hz]; sl_simp; exact h11,
      by rw [← hz]; sl_simp; exact h12⟩
  have hz15 : z 15 = BitVec.ofNat 64 (fi.fc.byte pc) := by rw [← hz]; sl_simp; exact h15
  have hzt : z 10 = z 11 >>> 48 ∧ z 14 = 0xFFF9#64 := by
    constructor <;> (rw [← hz]; sl_simp) <;> (try bv_decide)
  clear hz
  have := hb.h0
  repeat' (first | bin_go bin_gen | bin_go bin_clsb | bin_goi | sl_step Hc | sl_cases hc)

set_option maxHeartbeats 8000000 in

spec_holds op_bin := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  obtain ⟨-, h2le, -, -, -⟩ := bin_wf hop (wf_at hfx.wf hd)
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  ihave ⟨#HC, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  obtain ⟨st, va, vb, rfl⟩ := pop2 h2le
  simp only [List.length_append, List.length_cons, List.length_nil] at h21 hd hm hsm
  rw [show ls ++ (st ++ [va, vb]) = ls ++ st ++ [va] ++ [vb] by simp]
  ihave ⟨Hv, Hb, #Hvb⟩ := vstk_pop (a := a) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)))
    (by simp only [List.length_append, List.length_cons, List.length_nil]; try bv_omega) $$ Hv
  ihave ⟨Hv, Ha, #Hva⟩ := vstk_pop (a := a) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ Hv
  sl_step Hc with Ha
  any_goals (have := hfx.al; bv_omega)
  sl_step Hc with Hb
  any_goals (have := hfx.al; bv_omega)
  sl_regs w hw
  iapply bin_cls (va := va) (vb := vb) hfx hxf ?rs hg (by rw [← hw]; sl_simp; exact h8) hop
    (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp; exact h15) $$ HR IH
  case rs => rs_close hw
  unfold rsRes
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]
    exact ⟨hls, hd, hsm, by omega⟩
  iframe Hsl Hfr
  rw [show ls ++ (st ++ [va, vb]) = ls ++ st ++ [va] ++ [vb] by simp]
  iapply vstk_push (a := a) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)))
    (by simp only [List.length_append, List.length_cons, List.length_nil]; try bv_omega)
  iframe Hb Hvb
  iapply vstk_push (a := a) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (by simp)
  iframe; iexact Hva

end run
end SafeJIT.Sep
