/-
The interpreter's `NEW_ARRAY` instruction.
-/
import JuicySteak.Sep.InterpUn

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

theorem vstk_bytes : ∀ (vs : List (BitVec 64)) (a : Addr),
    vstk a vs ⊢ bytesQ a (.own 1) rwPerm (wordsBytes vs)
  | [], _ => by simp only [vstk, wordsBytes, List.flatMap_nil, bytesQ]; exact .rfl
  | v :: vs, a => by
    simp only [vstk]
    iintro ⟨H, -, Hs⟩
    ihave Hs := vstk_bytes vs (a + 8) $$ Hs
    rw [show wordsBytes (v :: vs) = bytesOf 8 v ++ wordsBytes vs by simp [wordsBytes]]
    iapply (bytesQ_append _ _ a).2
    rw [bytesOf_length, ← ptsN_eq_bytes]
    iframe H; iexact Hs

section run
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}

omit G HG in
theorem nwa_wf {fc : FnCode} {pc k : Nat} (hop : fc.byte pc = 38) (hw : fc.InstWF pc k) :
    opSize (fc.byte pc) = 3 ∧ fc.u16 (pc + 1) ≤ k ∧
      fc.depthAt (pc + 3) = ((k - fc.u16 (pc + 1) + 1 : Nat) : Int) ∧
      k - fc.u16 (pc + 1) + 1 ≤ fc.maxStack ∧ pc + 3 ≤ fc.len := by
  simp only [FnCode.InstWF, FnCode.effect, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2,
    Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE,
    Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.COUNT] at hw ⊢
  obtain ⟨-, h2, h3, -, h5, -, -, -, -, -, h11, -⟩ := hw
  simp only [hop] at h2 h3 h5 h11 ⊢; simp at h2 h3 h5 h11 ⊢; omega

set_option maxHeartbeats 16000000 in
/-- `NEW_ARRAY k` (`40004cf4`). -/
theorem op_newarr {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hds : DS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (hop : fi.fc.byte pc = 38) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call+0x6a0#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  obtain ⟨hsz, hk, hnext, hd1, hlen⟩ := nwa_wf hop (wf_at hfx.wf hd)
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  obtain ⟨s, es, rfl, hes⟩ : ∃ s es, st = s ++ es ∧ es.length = fi.fc.u16 (pc + 1) :=
    ⟨st.take (st.length - fi.fc.u16 (pc + 1)), st.drop (st.length - fi.fc.u16 (pc + 1)),
      by simp, by simp; omega⟩
  simp only [List.length_append] at h21 hd hm hsm hnext hd1 hk
  have hF : vcF = 20 := rfl
  have : vcF + 24 ≤ vcW nj d := by unfold vcW vcR; omega
  have hsl := hxf.sl
  have hsp := hxf.sp
  have hfit := hfx.fits
  have hms := hfx.wf.2.2.2.1
  have hal := hfx.al
  ihave ⟨#HC, #HΦ, #HRo, #Ho, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  ihave #Hb1 := code_cell (i := pc + 1) (by omega) $$ Ho
  ihave #Hb2 := code_cell (i := pc + 2) (by omega) $$ Ho
  rw [← List.append_assoc]
  ihave ⟨Hv, He⟩ := (vstk_split (ls ++ s) es (b := a + BitVec.ofNat 64 (8 * (ls.length + s.length)))
    (by simp)).1 $$ Hv
  ihave ⟨He, #Hes⟩ := vstk_valOk es _ $$ He
  ihave He := vstk_bytes es _ $$ He
  ihave ⟨⟨%w0, H0⟩, Hl, HW, HJ, Hfc⟩ := rsFr_call (k := 24) (by omega) hsl $$ Hfr
  sl_step Hc with Hb2
  try any_goals bv_omega
  sl_step Hc with Hb1
  try any_goals bv_omega
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_step Hc with H0
  sl_step Hc
  sl_regs z hz
  have hzA : Clobbers y z (1 :: callerSaved) := by subst hz; eclobu (fun _ _ => rfl)
  have hz2 : z 2 = x 2 - 160 := by subst hz; sl_simp; exact h2
  have e : (fi.fc.code.getD (pc + 1) 0).toNat + 256 * (fi.fc.code.getD (pc + 2) 0).toNat =
      es.length := by rw [hes]; rfl
  have hy10 : y 21 - (BitVec.setWidth 64 (fi.fc.code.getD (pc + 2) 0) <<< 8#6 |||
      BitVec.setWidth 64 (fi.fc.code.getD (pc + 1) 0)) <<< 3#6 =
      a + BitVec.ofNat 64 (8 * (ls.length + s.length)) := by
    rw [u16_bv, e, h21, show 8 * (ls.length + (s.length + es.length)) =
      8 * (ls.length + s.length) + 8 * es.length by omega, BitVec.ofNat_add, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  have hz10 : z 10 = a + BitVec.ofNat 64 (8 * (ls.length + s.length)) := by
    subst hz; sl_simp; exact hy10
  have hz11 : z 11 = BitVec.ofNat 64 es.length := by
    subst hz; sl_simp; rw [u16_v, hes]; rfl
  ihave Hl := slots_mv (b := z 2 - 192#64) (by rw [hz2]; try rfl) $$ Hl
  iapply rt_new_array_spec (x := z) (pm := pm) (dq := .own 1) (ps := rwPerm) (vs := es)
    (by subst hz; sl_simp) (by subst hz; sl_simp; exact h3) (by rw [hz2]; bv_omega)
    (by rw [hz2]; bv_omega) rfl (by omega) hz11 $$ HC HΦ Hes Hl HW [He]
  · rw [hz10]; iexact He
  iintro %x1 %q %hc1 %hq #Hq He Hl HW
  sl_ret hz
  have hx1 : Clobbers y x1 (1 :: callerSaved) :=
    hzA.trans (hc1.mono fun j hj => List.mem_cons_of_mem _ hj)
  obtain ⟨k0, k3, k4, k2, k9, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ :=
    (show RS x y fi p a pc (ls.length + (s.length + es.length)) from
      ⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩).clob hx1
  have k8 : x1 8 = BitVec.ofNat 64 (fi.fc.byte pc) := (hx1 8 (by decide)).trans h8
  sl_step Hc with H0
  ihave Hl := slots_mv (b := x 2 - 160 - BitVec.ofNat 64 (8 * 24)) (by rw [hz2]; try rfl) $$ Hl
  ihave Hfr := Hfc $$ H0 Hl HW HJ
  rw [hz10]
  ihave He := bytes_slots es.length _ (wordsBytes es) (wordsBytes_length es) $$ He
  ihave Hsl := (slots_split (a := a + BitVec.ofNat 64 (8 * (ls.length + s.length)))
    (b := a + BitVec.ofNat 64 (8 * (ls.length + (s.length + es.length)))) es.length n
    (by rw [show 8 * (ls.length + (s.length + es.length)) = 8 * (ls.length + s.length) + 8 * es.length
      by omega, BitVec.ofNat_add, BitVec.add_assoc])).2 $$ [He Hsl]
  · iframe He; rw [show s.length + es.length = (s ++ es).length by simp]; iexact Hsl
  obtain ⟨n', hn'⟩ : ∃ n', es.length + n = n' + 1 := ⟨es.length + n - 1, by omega⟩
  rw [hn']
  ihave ⟨⟨%w, Hw⟩, Hsl⟩ := slots_succ.1 $$ Hsl
  sl_step Hc
  try any_goals exact hy10
  sl_step Hc with Hw
  try any_goals exact hy10
  ihave Hv := vstk_push (a := a) (vs := ls ++ s) (b := a + BitVec.ofNat 64 (8 * (ls.length + s.length)))
    (by simp) $$ [Hv Hw]
  · iframe Hv Hw; rw [hq]; iapply objAt_valOk $$ Hq
  sl_step Hc
  sl_regs w hw
  iapply run_adv (pc := pc) (ls := ls) (st := s ++ [x1 10]) (n := n') ?rs hg
    (by rw [← hw]; sl_simp; exact k8) (by omega) (by rw [hsz]; have := hfx.wf.2.1; omega) $$ HR IH
  case rs =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← hw] <;>
      first | (guard_target =~ Clobbers _ _ _; lclob (by assumption); done) | sl_simp <;>
      first | with_reducible assumption | skip
    rw [hy10, List.length_append, List.length_singleton,
      show 8 * (ls.length + (s.length + 1)) = 8 * (ls.length + s.length) + 8 by omega,
      BitVec.ofNat_add, BitVec.add_assoc]
    try rfl
  unfold rsRes
  rw [hsz, ← List.append_assoc]
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]
    exact ⟨hls, by rw [hnext]; congr 1; omega, by omega, by omega⟩
  iframe Hv Hfr
  iapply slots_mv ?_ $$ Hsl
  simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega

end run
end JuicySteak.Sep
