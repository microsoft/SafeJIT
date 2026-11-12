/-
The interpreter's property instructions `NEW_OBJECT`, `GET_PROP` and `SET_PROP`: the dispatch
sends opcodes above `41` to `40005a54`, which calls `run_prop_op` (`40004d74`).
-/
import JuicySteak.Sep.PropOp
import JuicySteak.Sep.NewObject
import JuicySteak.Sep.InterpElem

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

/-- The inline-cache fields of a live function. -/
theorem objAt_ics {p : Addr} {fi : FnInfo} :
    objAt p (.fn fi) ⊢ ⌜fi.ics.length < 2 ^ 16 ∧ fi.icsP.toNat % 8 = 0 ∧
      ∀ pc, 0 ≤ fi.fc.depthAt pc → (fi.fc.byte pc = Op.GET_PROP ∨ fi.fc.byte pc = Op.SET_PROP) →
        fi.fc.u16 (pc + 1) < fi.ics.length⌝ ∗
      ptsN (p + 120#64) .discard rwPerm 8 fi.icsP ∗ □ ([∗list] n ∈ fi.ics, propName n) := by
  unfold objAt objRo objRest fnIcRo
  iintro ⟨-, -, -, -, -, %h, H120, -, #Hp⟩
  isplitr; · ipureintro; exact h
  iframe H120; iexact Hp

/-- The code pointer of a live function. -/
theorem objAt_code {p : Addr} {fi : FnInfo} :
    objAt p (.fn fi) ⊢ ptsN (p + 32#64) .discard rwPerm 8 fi.codeP := by
  unfold objAt objRo objRest fnRo
  iintro ⟨-, -, -, -, ⟨-, -, -, -, H32, -⟩, -⟩
  iexact H32

theorem globalsInv_ic : globalsInv ⊢ shapesInv ∗ icLoans ∗ (shapesInv -∗ icLoans -∗ globalsInv) := by
  unfold globalsInv globalsAt
  iintro ⟨%ns, %rest, %vals, %h, H1, H2, H3, #H4, #H5, H6, H7, H8⟩
  iframe H7 H8
  iintro H7 H8
  iexists ns, rest, vals
  iframe; isplitr; · ipureintro; exact h
  isplit <;> iassumption

theorem shapesInv_root : shapesInv ⊢ □ shapeAt rootShapeA [] ∗ shapesInv := by
  unfold shapesInv
  iintro ⟨#Hr, H⟩
  isplitl []
  · imodintro; iexact Hr
  iframe H; iexact Hr

section wf
omit G HG

theorem nob_wf {fc : FnCode} {pc k : Nat} (hop : fc.byte pc = 42) (hw : fc.InstWF pc k) :
    opSize (fc.byte pc) = 1 ∧ fc.depthAt (pc + 1) = ((k + 1 : Nat) : Int) ∧ k + 1 ≤ fc.maxStack ∧
      pc + 1 ≤ fc.len := by
  simp only [FnCode.InstWF, FnCode.effect, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2,
    Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE,
    Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH,
    Op.NEW_OBJECT, Op.GET_PROP, Op.SET_PROP, Op.COUNT] at hw ⊢
  obtain ⟨-, h2, h3, -, h5, -, -, -, -, -, h11, -⟩ := hw
  simp only [hop] at h2 h3 h5 h11 ⊢; simp at h2 h3 h5 h11 ⊢; omega

theorem gp_wf {fc : FnCode} {pc k : Nat} (hop : fc.byte pc = 43) (hw : fc.InstWF pc k) :
    opSize (fc.byte pc) = 3 ∧ 1 ≤ k ∧ fc.depthAt (pc + 3) = (k : Int) ∧ k ≤ fc.maxStack ∧
      pc + 3 ≤ fc.len := by
  simp only [FnCode.InstWF, FnCode.effect, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2,
    Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE,
    Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH,
    Op.NEW_OBJECT, Op.GET_PROP, Op.SET_PROP, Op.COUNT] at hw ⊢
  obtain ⟨-, h2, h3, h4, h5, -, -, -, -, -, h11, -⟩ := hw
  simp only [hop] at h2 h3 h5 h11 ⊢; simp at h2 h3 h5 h11 ⊢; omega

theorem sp_wf {fc : FnCode} {pc k : Nat} (hop : fc.byte pc = 44) (hw : fc.InstWF pc k) :
    opSize (fc.byte pc) = 3 ∧ 2 ≤ k ∧ fc.depthAt (pc + 3) = ((k - 1 : Nat) : Int) ∧
      pc + 3 ≤ fc.len := by
  simp only [FnCode.InstWF, FnCode.effect, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2,
    Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE,
    Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH,
    Op.NEW_OBJECT, Op.GET_PROP, Op.SET_PROP, Op.COUNT] at hw ⊢
  obtain ⟨-, h2, h3, -, h5, -, -, -, -, -, h11, -⟩ := hw
  simp only [hop] at h2 h3 h5 h11 ⊢; simp at h2 h3 h5 h11 ⊢; omega

theorem ic_off (k : Nat) (hk : k < 2 ^ 16) :
    BitVec.ofNat 64 k * 24#64 = BitVec.ofNat 64 (24 * k) := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem lr_of_cs5 {j : Nat} (h : j ∈ 21 :: 1 :: 2 :: 8 :: 9 :: callerSaved) : j ∈ loopRegs := by
  simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h
  exact mem_lr (by omega) (by omega)

end wf

/-- `sl_step`, after deciding the branch conditions on constants. -/
macro "sl_stepi " h:ident : tactic =>
  `(tactic| ((try simp (config := {decide := true}) only [ite_true, ite_false]); sl_step $h))

section run
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}

/-- `rsFr_call`, with the shapes and the inline-cache loans of the globals. -/
theorem rsFr_callG {k : Nat} (hk : k ≤ vcW nj d - vcF) (hx : 8 * vcW nj d ≤ (x 2).toNat) :
    rsFr x f nj d m Φ p a ⊢ (∃ w, ptsN (x 2 - 160) (.own 1) rwPerm 8 w) ∗
      slots (x 2 - 160 - BitVec.ofNat 64 (8 * k)) k ∗ rtWorld ∗ shapesInv ∗ icLoans ∗
      (∀ w, ptsN (x 2 - 160) (.own 1) rwPerm 8 w -∗ slots (x 2 - 160 - BitVec.ofNat 64 (8 * k)) k -∗
        rtWorld -∗ shapesInv -∗ icLoans -∗ rsFr x f nj d m Φ p a) := by
  have hF : vcF = 20 := rfl
  have : 20 ≤ vcW nj d := by unfold vcW vcF; omega
  have := hx
  have hb : x 2 - 160 - BitVec.ofNat 64 (8 * k) = x 2 - BitVec.ofNat 64 (8 * vcW nj d) +
      BitVec.ofNat 64 (8 * (vcW nj d - vcF - k)) := by rw [hF] at hk ⊢; bv_omega
  unfold rsFr
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, ⟨HW, HG, HJ, HD⟩, HK⟩
  ihave ⟨HS, HI, Hgk⟩ := globalsInv_ic $$ HG
  ihave ⟨⟨%w, H0⟩, H1⟩ := slots_succ.1 $$ H1
  ihave ⟨H7, H8⟩ := (slots_split_top k hk hb).1 $$ H7
  isplitl [H0]; · iexists w; iexact H0
  iframe H8 HW HS HI
  iintro %w' H0 H8 HW HS HI
  iframe H2 H3 H4 H5 H6 HK
  isplitl [H0 H1]
  · iapply slots_succ.2; iframe H1; iexists w'; iexact H0
  isplitl [H7 H8]
  · iapply (slots_split_top k hk hb).2; iframe
  isplitl [HW]; · iexact HW
  isplitl [HS HI Hgk]; · iapply Hgk $$ HS HI
  iframe

omit G HG in
theorem ic_u16v (b1 b2 : Byte) :
    BitVec.setWidth 64 b2 <<< (8#6) ||| BitVec.setWidth 64 b1 =
      BitVec.ofNat 64 (b1.toNat + 256 * b2.toNat) := by
  have h1 := b1.isLt; have h2 := b2.isLt
  have e : BitVec.ofNat 64 (b1.toNat + 256 * b2.toNat) =
      BitVec.setWidth 64 b1 + 256#64 * BitVec.setWidth 64 b2 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_add]
  rw [e]; bv_decide

theorem ic_mul (fc : FnCode) (pc : Nat) (h : fc.u16 (pc + 1) < 2 ^ 16) :
    (BitVec.setWidth 64 (fc.code.getD (pc + 2) 0) <<< (8#6) ||| BitVec.setWidth 64 (fc.code.getD (pc + 1) 0)) *
      24#64 = BitVec.ofNat 64 (24 * fc.u16 (pc + 1)) := by
  rw [ic_u16v, ← ic_off _ h]; rfl

set_option maxHeartbeats 32000000 in
/-- `NEW_OBJECT` (`40005a54`, `40004dac`). -/
theorem ip_new {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hds : DS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (hop : fi.fc.byte pc = 42) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0xa80#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  obtain ⟨hsz, hnext, hd1, hlen⟩ := nob_wf hop (wf_at hfx.wf hd)
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  have : vcF + (18 + 4) ≤ vcW nj d := by unfold vcW vcR vcF; omega
  have hF : vcF = 20 := rfl
  have hsl := hxf.sl
  have hsp := hxf.sp
  have hfit := hfx.fits
  have hal := hfx.al
  have htop := hfx.top
  have hE := hfx.E38
  have hcb : fi.fc.code.getD pc 0 = 42#8 := BitVec.eq_of_toNat_eq hop
  ihave ⟨#HC, #HΦ, #HRo, #Ho, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  ihave #Hb := code_cell (i := pc) hpc $$ Ho
  ihave #H32 := objAt_code $$ Ho
  ihave %hpa := objAt_pure $$ Ho
  ihave ⟨HGl, Hgc⟩ := rsFr_globals $$ Hfr
  ihave ⟨HS, HIc, Hgc2⟩ := globalsInv_ic $$ HGl
  ihave ⟨#Hroot, HS⟩ := shapesInv_root $$ HS
  ihave HGl := Hgc2 $$ HS HIc
  ihave Hfr := Hgc $$ HGl
  ihave ⟨⟨%w0, H0⟩, Hl, HW, HJ, Hfc⟩ := rsFr_call (k := 18 + 4) (by omega) hsl $$ Hfr
  ihave ⟨Hl, Hp⟩ := (slots_split (a := x 2 - 160 - BitVec.ofNat 64 (8 * (18 + 4))) (b := x 2 - 192)
    18 4 (by bv_omega)).1 $$ Hl
  ihave ⟨⟨%v0, P0⟩, Hp⟩ := slots_succ.1 $$ Hp
  ihave ⟨⟨%v1, P1⟩, Hp⟩ := slots_succ.1 $$ Hp
  ihave ⟨⟨%v2, P2⟩, Hp⟩ := slots_succ.1 $$ Hp
  ihave ⟨⟨%v3, P3⟩, Hp⟩ := slots_succ.1 $$ Hp
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  ihave ⟨⟨%w, Hw⟩, Hsl⟩ := slots_succ.1 $$ Hsl
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_step Hc with H32
  all_goals try (rw [h23]; try bv_omega)
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc with P2
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with P3
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with P1
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc with Hb
  all_goals try (rw [h22]; try bv_omega)
  simp only [hcb]
  sl_stepi Hc; sl_stepi Hc; sl_stepi Hc; sl_stepi Hc; sl_stepi Hc; sl_stepi Hc; sl_stepi Hc
  sl_stepi Hc
  sl_stepi Hc
  sl_regs z hz
  have hzA : Clobbers y z (1 :: 2 :: 8 :: 9 :: callerSaved) := by subst hz; eclobu (fun _ _ => rfl)
  have hz2 : z 2 = x 2 - 192 := by subst hz; sl_simp; rw [h2]; bv_omega
  have hz8 : z 8 = a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := by subst hz; sl_simp; exact h21
  have hz9 : z 9 = a + BitVec.ofNat 64 (8 * (ls.length + st.length)) + 8 := by
    subst hz; sl_simp; rw [h21]; try rfl
  ihave Hl := slots_mv (b := z 2 - 144) (by rw [hz2]; bv_omega) $$ Hl
  iapply rt_new_object_spec (x := z) (pm := pm) (by subst hz; sl_simp; try exact h0)
    (by subst hz; sl_simp; try exact h3) (by rw [hz2]; bv_omega) (by rw [hz2]; bv_omega) $$ HC HΦ Hroot Hl HW
  iintro %x1 %q %hc1 %hq #Hq Hl HW
  sl_ret hz
  have hx1 : Clobbers y x1 (1 :: 2 :: 8 :: 9 :: callerSaved) :=
    hzA.trans (hc1.mono fun j hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))))
  have hx12 : x1 2 = x 2 - 192 := (hc1 2 (by decide)).trans hz2
  have hx18 : x1 8 = a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := (hc1 8 (by decide)).trans hz8
  have hx19 : x1 9 = a + BitVec.ofNat 64 (8 * (ls.length + st.length)) + 8 := (hc1 9 (by decide)).trans hz9
  sl_step Hc with Hw
  all_goals try (rw [hx18]; try bv_omega)
  sl_step Hc
  sl_step Hc with P3
  all_goals try ((try rw [hx12]); try bv_omega)
  sl_step Hc with P2
  all_goals try ((try rw [hx12]); try bv_omega)
  sl_step Hc
  sl_step Hc with P1
  all_goals try ((try rw [hx12]); try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  ihave Hl := slots_mv (b := x 2 - 160 - BitVec.ofNat 64 (8 * (18 + 4)))
    (by rw [hz2]; bv_omega) $$ Hl
  ihave Hp : slots (x 2 - 192) 4 $$ [P0 P1 P2 P3]
  · iapply slots_succ.2; isplitl [P0]; · iexists _; iexact P0
    iapply slots_succ.2; isplitl [P1]; · iexists _; iapply (ptsN_mv ?_) $$ P1; (try rw [hx12]); try bv_omega
    iapply slots_succ.2; isplitl [P2]; · iexists _; iapply (ptsN_mv ?_) $$ P2; (try rw [hx12]); try bv_omega
    iapply slots_succ.2; isplitl [P3]; · iexists _; iapply (ptsN_mv ?_) $$ P3; (try rw [hx12]); try bv_omega
    iapply slots_zero
  ihave Hl := (slots_split (a := x 2 - 160 - BitVec.ofNat 64 (8 * (18 + 4))) (b := x 2 - 192)
    18 4 (by bv_omega)).2 $$ [Hl Hp]
  · iframe
  ihave Hfr := Hfc $$ H0 Hl HW HJ
  ihave Hv := vstk_push (a := a) (vs := ls ++ st) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ [Hv Hw]
  · iframe Hv Hw; rw [hq]; imodintro; iapply objAt_valOk $$ Hq
  have hxu : Clobbers y u (21 :: 1 :: 2 :: 8 :: 9 :: callerSaved) := by
    rw [← hu]; eclobu (hx1.mono fun _ h => List.mem_cons_of_mem 21 h)
  iapply run_adv (pc := pc) (ls := ls) (st := st ++ [x1 10]) (n := n') ?rs hg
    (by rw [← hu]; sl_simp; exact h8) (by omega) (by rw [hsz]; have := hfx.wf.2.1; omega) $$ HR IH
  case rs =>
    refine ⟨(hxu 0 (by decide)).trans h0, (hxu 3 (by decide)).trans h3,
      h4.trans (hxu.mono fun _ => lr_of_cs5), ?_, ?_, (hxu 19 (by decide)).trans h19,
      (hxu 20 (by decide)).trans h20, ?_, (hxu 22 (by decide)).trans h22,
      (hxu 23 (by decide)).trans h23, (hxu 24 (by decide)).trans h24, (hxu 25 (by decide)).trans h25,
      (hxu 26 (by decide)).trans h26, (hxu 27 (by decide)).trans h27⟩
    · rw [← hu]; sl_simp; (try rw [hx12]); try bv_omega
    · rw [← hu]; sl_simp; exact h9
    · rw [← hu]; sl_simp; rw [hx19]; simp only [List.length_append, List.length_singleton]; bv_omega
  unfold rsRes
  rw [hsz]
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]
    exact ⟨hls, by rw [hnext], by omega, by omega⟩
  rw [← List.append_assoc]
  iframe Hv Hfr
  iapply slots_mv ?_ $$ Hsl
  simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega

set_option maxHeartbeats 32000000 in
/-- `GET_PROP k` (`40005a54`, `40004dbc`). -/
theorem ip_get {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hds : DS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (hop : fi.fc.byte pc = 43) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0xa80#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  obtain ⟨hsz, h1le, hnext, -, hlen⟩ := gp_wf hop (wf_at hfx.wf hd)
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  have : vcF + (174 + 4) ≤ vcW nj d := by unfold vcW vcR vcF; omega
  have hF : vcF = 20 := rfl
  have hsl := hxf.sl
  have hsp := hxf.sp
  have hfit := hfx.fits
  have hal := hfx.al
  have htop := hfx.top
  have hE := hfx.E38
  have hcb : fi.fc.code.getD pc 0 = 43#8 := BitVec.eq_of_toNat_eq hop
  ihave ⟨#HC, #HΦ, #HRo, #Ho, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  ihave #Hb := code_cell (i := pc) hpc $$ Ho
  ihave #Hb1 := code_cell (i := pc + 1) (by omega) $$ Ho
  ihave #Hb2 := code_cell (i := pc + 2) (by omega) $$ Ho
  ihave #H32 := objAt_code $$ Ho
  ihave %hpa := objAt_pure $$ Ho
  ihave ⟨%hic, #H120, #Hns⟩ := objAt_ics $$ Ho
  obtain ⟨hic16, hicA, hicB⟩ := hic
  have hk := hicB pc (by rw [hd]; omega) (Or.inl hop)
  have hk16 : fi.fc.u16 (pc + 1) < 2 ^ 16 := by omega
  ihave #Hpn := BigSepL.bigSepL_lookup (List.getElem?_eq_getElem hk) $$ Hns
  obtain ⟨st, v, rfl⟩ := pop1 h1le
  simp only [List.length_append, List.length_cons, List.length_nil] at h21 hd hm hsm hpc hnext
  rw [show ls ++ (st ++ [v]) = ls ++ st ++ [v] by simp]
  ihave ⟨Hv, Hx, #Hvv⟩ := vstk_pop (a := a) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ Hv
  ihave ⟨⟨%w0, H0⟩, Hl, HW, HS, HIc, Hfc⟩ := rsFr_callG (k := 174 + 4) (by omega) hsl $$ Hfr
  imod ic_lend hk $$ Ho HW HIc with ⟨HW, Hi, Hloan⟩
  ihave ⟨Hl, Hp⟩ := (slots_split (a := x 2 - 160 - BitVec.ofNat 64 (8 * (174 + 4))) (b := x 2 - 192)
    174 4 (by bv_omega)).1 $$ Hl
  ihave ⟨⟨%v0, P0⟩, Hp⟩ := slots_succ.1 $$ Hp
  ihave ⟨⟨%v1, P1⟩, Hp⟩ := slots_succ.1 $$ Hp
  ihave ⟨⟨%v2, P2⟩, Hp⟩ := slots_succ.1 $$ Hp
  ihave ⟨⟨%v3, P3⟩, Hp⟩ := slots_succ.1 $$ Hp
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_step Hc with H32
  all_goals try (rw [h23]; try bv_omega)
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc with P2
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with P3
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with P1
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc with Hb
  all_goals try (rw [h22]; try bv_omega)
  simp only [hcb]
  sl_stepi Hc; sl_stepi Hc; sl_stepi Hc
  try simp (config := {decide := true}) only [ite_true, ite_false]
  sl_step Hc with Hb2
  all_goals try (rw [h22]; try bv_omega)
  sl_step Hc with Hb1
  all_goals try (rw [h22]; try bv_omega)
  sl_step Hc with H120
  all_goals try (rw [h23]; try bv_omega)
  all_goals try bv_omega
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_step Hc with Hx
  all_goals try (rw [h21]; bv_omega)
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs z hz
  have hzA : Clobbers y z (1 :: 2 :: 8 :: 9 :: callerSaved) := by subst hz; eclobu (fun _ _ => rfl)
  have hz2 : z 2 = x 2 - 192 := by subst hz; sl_simp; rw [h2]; bv_omega
  have hz8 : z 8 = a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)) := by subst hz; sl_simp; exact h21
  have hz9 : z 9 = a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)) := by subst hz; sl_simp; exact h21
  have hz10 : z 10 = v := by subst hz; sl_simp
  have hz11 : z 11 = icAddr fi (fi.fc.u16 (pc + 1)) := by
    subst hz; sl_simp; rw [ic_mul _ _ hk16]
  ihave Hl := slots_mv (b := z 2 - 1392) (by rw [hz2]; bv_omega) $$ Hl
  have spec := rt_get_prop_spec (x := z) (f := g) (Φ := Φ) (pm := pm) (n := fi.ics[fi.fc.u16 (pc + 1)])
    (by subst hz; sl_simp; try exact h0) (by subst hz; sl_simp; try exact h3) (by rw [hz2]; bv_omega)
    (by rw [hz2]; bv_omega) (by rw [hz11]; unfold icAddr; bv_omega)
  rw [hz10, hz11] at spec
  iapply spec $$ HC Hvv Hpn Hi Hl HW HΦ
  iintro %x1 %hc1 #Hv' Hi Hl HW
  sl_ret hz
  have hx1 : Clobbers y x1 (1 :: 2 :: 8 :: 9 :: callerSaved) :=
    hzA.trans (hc1.mono fun j hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))))
  have hx12 : x1 2 = x 2 - 192 := (hc1 2 (by decide)).trans hz2
  have hx18 : x1 8 = a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)) := (hc1 8 (by decide)).trans hz8
  have hx19 : x1 9 = a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)) := (hc1 9 (by decide)).trans hz9
  sl_step Hc with Hx
  all_goals try (rw [hx18]; try bv_omega)
  sl_step Hc
  sl_step Hc with P3
  all_goals try ((try rw [hx12]); try bv_omega)
  sl_step Hc with P2
  all_goals try ((try rw [hx12]); try bv_omega)
  sl_step Hc
  sl_step Hc with P1
  all_goals try ((try rw [hx12]); try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  imod ic_return hk $$ Ho HW Hi Hloan with ⟨HW, HIc⟩
  ihave Hl := slots_mv (b := x 2 - 160 - BitVec.ofNat 64 (8 * (174 + 4)))
    (by rw [hz2]; bv_omega) $$ Hl
  ihave Hp : slots (x 2 - 192) 4 $$ [P0 P1 P2 P3]
  · iapply slots_succ.2; isplitl [P0]; · iexists _; iexact P0
    iapply slots_succ.2; isplitl [P1]; · iexists _; iapply (ptsN_mv ?_) $$ P1; (try rw [hx12]); try bv_omega
    iapply slots_succ.2; isplitl [P2]; · iexists _; iapply (ptsN_mv ?_) $$ P2; (try rw [hx12]); try bv_omega
    iapply slots_succ.2; isplitl [P3]; · iexists _; iapply (ptsN_mv ?_) $$ P3; (try rw [hx12]); try bv_omega
    iapply slots_zero
  ihave Hl := (slots_split (a := x 2 - 160 - BitVec.ofNat 64 (8 * (174 + 4))) (b := x 2 - 192)
    174 4 (by bv_omega)).2 $$ [Hl Hp]
  · iframe
  ihave Hfr := Hfc $$ H0 Hl HW HS HIc
  ihave Hv := vstk_push (a := a) (vs := ls ++ st) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ [Hv Hx]
  · iframe Hv Hv'; iapply (ptsN_mv ?_) $$ Hx; (try rw [hx18]); try bv_omega
  have hxu : Clobbers y u (21 :: 1 :: 2 :: 8 :: 9 :: callerSaved) := by
    rw [← hu]; eclobu (hx1.mono fun _ h => List.mem_cons_of_mem 21 h)
  iapply run_adv (pc := pc) (ls := ls) (st := st ++ [x1 10]) (n := n) ?rs hg
    (by rw [← hu]; sl_simp; exact h8) (by omega) (by rw [hsz]; have := hfx.wf.2.1; omega) $$ HR IH
  case rs =>
    refine ⟨(hxu 0 (by decide)).trans h0, (hxu 3 (by decide)).trans h3,
      h4.trans (hxu.mono fun _ => lr_of_cs5), ?_, ?_, (hxu 19 (by decide)).trans h19,
      (hxu 20 (by decide)).trans h20, ?_, (hxu 22 (by decide)).trans h22,
      (hxu 23 (by decide)).trans h23, (hxu 24 (by decide)).trans h24, (hxu 25 (by decide)).trans h25,
      (hxu 26 (by decide)).trans h26, (hxu 27 (by decide)).trans h27⟩
    · rw [← hu]; sl_simp; (try rw [hx12]); try bv_omega
    · rw [← hu]; sl_simp; exact h9
    · rw [← hu]; sl_simp; rw [hx19]; simp only [List.length_append, List.length_singleton]; bv_omega
  unfold rsRes
  rw [hsz]
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]
    exact ⟨hls, by rw [hnext]; try (push_cast; omega), by omega, by omega⟩
  rw [← List.append_assoc]
  iframe Hv Hfr
  iapply slots_mv ?_ $$ Hsl
  simp only [List.length_append, List.length_cons, List.length_nil]; try bv_omega

set_option maxHeartbeats 32000000 in
/-- `SET_PROP k` (`40005a54`, `40004df0`). -/
theorem ip_set {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hds : DS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (hop : fi.fc.byte pc = 44) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0xa80#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  obtain ⟨hsz, h2le, hnext, hlen⟩ := sp_wf hop (wf_at hfx.wf hd)
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  have : vcF + (178 + 4) ≤ vcW nj d := by unfold vcW vcR vcF; omega
  have hF : vcF = 20 := rfl
  have hsl := hxf.sl
  have hsp := hxf.sp
  have hfit := hfx.fits
  have hal := hfx.al
  have htop := hfx.top
  have hE := hfx.E38
  have hcb : fi.fc.code.getD pc 0 = 44#8 := BitVec.eq_of_toNat_eq hop
  ihave ⟨#HC, #HΦ, #HRo, #Ho, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  ihave #Hb := code_cell (i := pc) hpc $$ Ho
  ihave #Hb1 := code_cell (i := pc + 1) (by omega) $$ Ho
  ihave #Hb2 := code_cell (i := pc + 2) (by omega) $$ Ho
  ihave #H32 := objAt_code $$ Ho
  ihave %hpa := objAt_pure $$ Ho
  ihave ⟨%hic, #H120, #Hns⟩ := objAt_ics $$ Ho
  obtain ⟨hic16, hicA, hicB⟩ := hic
  have hk := hicB pc (by rw [hd]; omega) (Or.inr hop)
  have hk16 : fi.fc.u16 (pc + 1) < 2 ^ 16 := by omega
  ihave #Hpn := BigSepL.bigSepL_lookup (List.getElem?_eq_getElem hk) $$ Hns
  obtain ⟨st, vo, vw, rfl⟩ := pop2 h2le
  simp only [List.length_append, List.length_cons, List.length_nil] at h21 hd hm hsm hpc hnext
  rw [show ls ++ (st ++ [vo, vw]) = ls ++ st ++ [vo] ++ [vw] by simp]
  ihave ⟨Hv, Hy, #Hvw⟩ := vstk_pop (a := a) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)))
    (by simp only [List.length_append, List.length_cons, List.length_nil]; try bv_omega) $$ Hv
  ihave ⟨Hv, Hx, #Hvo⟩ := vstk_pop (a := a) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ Hv
  ihave ⟨⟨%w0, H0⟩, Hl, HW, HS, HIc, Hfc⟩ := rsFr_callG (k := 178 + 4) (by omega) hsl $$ Hfr
  imod ic_lend hk $$ Ho HW HIc with ⟨HW, Hi, Hloan⟩
  ihave ⟨Hl, Hp⟩ := (slots_split (a := x 2 - 160 - BitVec.ofNat 64 (8 * (178 + 4))) (b := x 2 - 192)
    178 4 (by bv_omega)).1 $$ Hl
  ihave ⟨⟨%v0, P0⟩, Hp⟩ := slots_succ.1 $$ Hp
  ihave ⟨⟨%v1, P1⟩, Hp⟩ := slots_succ.1 $$ Hp
  ihave ⟨⟨%v2, P2⟩, Hp⟩ := slots_succ.1 $$ Hp
  ihave ⟨⟨%v3, P3⟩, Hp⟩ := slots_succ.1 $$ Hp
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_step Hc with H32
  all_goals try (rw [h23]; try bv_omega)
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc with P2
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with P3
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with P1
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc with Hb
  all_goals try (rw [h22]; try bv_omega)
  simp only [hcb]
  sl_stepi Hc; sl_stepi Hc; sl_stepi Hc; sl_stepi Hc; sl_stepi Hc
  try simp (config := {decide := true}) only [ite_true, ite_false]
  sl_step Hc with Hb2
  all_goals try (rw [h22]; try bv_omega)
  sl_step Hc with Hb1
  all_goals try (rw [h22]; try bv_omega)
  sl_step Hc with H120
  all_goals try (rw [h23]; try bv_omega)
  all_goals try bv_omega
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_step Hc with Hy
  all_goals try (rw [h21]; bv_omega)
  sl_step Hc with Hx
  all_goals try (rw [h21]; bv_omega)
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs z hz
  have hzA : Clobbers y z (1 :: 2 :: 8 :: 9 :: callerSaved) := by subst hz; eclobu (fun _ _ => rfl)
  have hz2 : z 2 = x 2 - 192 := by subst hz; sl_simp; rw [h2]; bv_omega
  have hz8 : z 8 = a + BitVec.ofNat 64 (8 * (ls.length + st.length + 2)) := by subst hz; sl_simp; exact h21
  have hz9 : z 9 = a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)) := by
    subst hz; sl_simp; rw [h21]; bv_omega
  have hz10 : z 10 = vo := by subst hz; sl_simp
  have hz12 : z 12 = vw := by subst hz; sl_simp
  have hz11 : z 11 = icAddr fi (fi.fc.u16 (pc + 1)) := by
    subst hz; sl_simp; rw [ic_mul _ _ hk16]
  ihave Hl := slots_mv (b := z 2 - 1424) (by rw [hz2]; bv_omega) $$ Hl
  have spec := rt_set_prop_spec (x := z) (f := g) (Φ := Φ) (pm := pm) (n := fi.ics[fi.fc.u16 (pc + 1)])
    (by subst hz; sl_simp; try exact h0) (by subst hz; sl_simp; try exact h3) (by rw [hz2]; bv_omega)
    (by rw [hz2]; bv_omega) (by rw [hz11]; unfold icAddr; bv_omega)
  rw [hz10, hz11, hz12] at spec
  iapply spec $$ HC Hvo Hvw Hpn Hi Hl HW HS HΦ
  iintro %x1 %hc Hi Hl HW HS
  obtain ⟨hc1, hx10⟩ := hc
  sl_ret hz
  have hx1 : Clobbers y x1 (1 :: 2 :: 8 :: 9 :: callerSaved) :=
    hzA.trans (hc1.mono fun j hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))))
  have hx12 : x1 2 = x 2 - 192 := (hc1 2 (by decide)).trans hz2
  have hx18 : x1 8 = a + BitVec.ofNat 64 (8 * (ls.length + st.length + 2)) := (hc1 8 (by decide)).trans hz8
  have hx19 : x1 9 = a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)) := (hc1 9 (by decide)).trans hz9
  sl_step Hc with Hx
  all_goals try (rw [hx18]; try bv_omega)
  sl_step Hc
  sl_step Hc with P3
  all_goals try ((try rw [hx12]); try bv_omega)
  sl_step Hc with P2
  all_goals try ((try rw [hx12]); try bv_omega)
  sl_step Hc
  sl_step Hc with P1
  all_goals try ((try rw [hx12]); try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  imod ic_return hk $$ Ho HW Hi Hloan with ⟨HW, HIc⟩
  ihave Hl := slots_mv (b := x 2 - 160 - BitVec.ofNat 64 (8 * (178 + 4)))
    (by rw [hz2]; bv_omega) $$ Hl
  ihave Hp : slots (x 2 - 192) 4 $$ [P0 P1 P2 P3]
  · iapply slots_succ.2; isplitl [P0]; · iexists _; iexact P0
    iapply slots_succ.2; isplitl [P1]; · iexists _; iapply (ptsN_mv ?_) $$ P1; (try rw [hx12]); try bv_omega
    iapply slots_succ.2; isplitl [P2]; · iexists _; iapply (ptsN_mv ?_) $$ P2; (try rw [hx12]); try bv_omega
    iapply slots_succ.2; isplitl [P3]; · iexists _; iapply (ptsN_mv ?_) $$ P3; (try rw [hx12]); try bv_omega
    iapply slots_zero
  ihave Hl := (slots_split (a := x 2 - 160 - BitVec.ofNat 64 (8 * (178 + 4))) (b := x 2 - 192)
    178 4 (by bv_omega)).2 $$ [Hl Hp]
  · iframe
  ihave Hfr := Hfc $$ H0 Hl HW HS HIc
  ihave Hv := vstk_push (a := a) (vs := ls ++ st) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ [Hv Hx]
  · iframe Hv; rw [hx10]; iframe Hvw; iapply (ptsN_mv ?_) $$ Hx; (try rw [hx18]); try bv_omega
  have hxu : Clobbers y u (21 :: 1 :: 2 :: 8 :: 9 :: callerSaved) := by
    rw [← hu]; eclobu (hx1.mono fun _ h => List.mem_cons_of_mem 21 h)
  iapply run_adv (pc := pc) (ls := ls) (st := st ++ [vw]) (n := n + 1) ?rs hg
    (by rw [← hu]; sl_simp; exact h8) (by omega) (by rw [hsz]; have := hfx.wf.2.1; omega) $$ HR IH
  case rs =>
    refine ⟨(hxu 0 (by decide)).trans h0, (hxu 3 (by decide)).trans h3,
      h4.trans (hxu.mono fun _ => lr_of_cs5), ?_, ?_, (hxu 19 (by decide)).trans h19,
      (hxu 20 (by decide)).trans h20, ?_, (hxu 22 (by decide)).trans h22,
      (hxu 23 (by decide)).trans h23, (hxu 24 (by decide)).trans h24, (hxu 25 (by decide)).trans h25,
      (hxu 26 (by decide)).trans h26, (hxu 27 (by decide)).trans h27⟩
    · rw [← hu]; sl_simp; (try rw [hx12]); try bv_omega
    · rw [← hu]; sl_simp; exact h9
    · rw [← hu]; sl_simp; rw [hx19]; simp only [List.length_append, List.length_singleton]; bv_omega
  unfold rsRes
  rw [hsz]
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]
    exact ⟨hls, by rw [hnext]; try (push_cast; omega), by omega, by omega⟩
  rw [← List.append_assoc]
  iframe Hv Hfr
  iapply slots_succ.2
  isplitl [Hy]
  · iexists _; iapply (ptsN_mv ?_) $$ Hy
    simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega
  iapply slots_mv ?_ $$ Hsl
  simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega

set_option maxHeartbeats 4000000 in
/-- The property instructions, at `40005a54`. -/
theorem op_prop {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hds : DS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (hop : 42 ≤ fi.fc.byte pc) (hop' : fi.fc.byte pc < 45) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0xa80#64, y, g⟩) {{ Φ }} := by
  rcases (by omega : fi.fc.byte pc = 42 ∨ fi.fc.byte pc = 43 ∨ fi.fc.byte pc = 44) with h | h | h
  · exact ip_new hfx hxf hds hg h
  · exact ip_get hfx hxf hds hg h
  · exact ip_set hfx hxf hds hg h

end run
end JuicySteak.Sep
