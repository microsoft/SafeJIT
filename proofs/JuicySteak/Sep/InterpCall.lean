/-
The interpreter's call instructions: `RETURN` and `CALL`.
-/
import JuicySteak.Sep.InterpBin

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

theorem slots_c {a b : Addr} {k : Nat} {w : BitVec (8 * 8)} (h : b = a + 8) :
    ptsN a (.own 1) rwPerm 8 w ∗ slots b k ⊢ slots a (k + 1) := by
  iintro ⟨H, Hs⟩
  iapply slots_succ.2
  isplitl [H]; · iexists w; iexact H
  iapply slots_mv h $$ Hs

theorem slots_c0 {a : Addr} {w : BitVec (8 * 8)} : ptsN a (.own 1) rwPerm 8 w ⊢ slots a 1 := by
  simp only [slots]; iintro H; isplitl [H]; · iexists w; iexact H
  iempintro

/-- `vm_call`'s 20-word frame, put back together. -/
theorem vcFr_close (x : Nat → BitVec 64) {p a : Addr} (hx : 160 ≤ (x 2).toNat) :
    slots (x 2 - 160) 2 ∗ ptsN (x 2 - 144) (.own 1) rwPerm 8 p ∗ ptsN (x 2 - 136) (.own 1) rwPerm 8 a ∗
      word8 (x 2 - 128) ∗ slots (x 2 - 120) 2 ∗ vcSaved (x 2 - 160) x ⊢ slots (x 2 - 160) 20 := by
  unfold vcSaved
  iintro ⟨H1, H2, H3, ⟨%w4, H4⟩, H5, Sv⟩
  sl_unsave Sv
  sl_slots H : slots (x 2 - 160) 20
  iexact H

/-- The native stack handed back by `vm_call`. -/
theorem vcStack_close (x : Nat → BitVec 64) {nj d : Nat} (hx : 8 * vcW nj d ≤ (x 2).toNat) :
    slots (x 2 - 160) 20 ∗ slots (x 2 - BitVec.ofNat 64 (8 * vcW nj d)) (vcW nj d - vcF) ⊢
      slots (x 2 - BitVec.ofNat 64 (8 * vcW nj d)) (vcW nj d) := by
  have hF : vcF = 20 := rfl
  have : 20 ≤ vcW nj d := by unfold vcW vcF; omega
  iintro ⟨H1, H2⟩
  iapply slots_mvk rfl (show vcW nj d - vcF + 20 = vcW nj d by omega) $$ [H1 H2]
  iapply (slots_split (b := x 2 - 160) (vcW nj d - vcF) 20 (by rw [hF]; bv_omega)).2
  iframe

omit G HG in
theorem call_wf {fc : FnCode} {pc k : Nat} (hop : fc.byte pc = 36) (hw : fc.InstWF pc k) :
    opSize (fc.byte pc) = 2 ∧ fc.byte (pc + 1) + 1 ≤ k ∧
      fc.depthAt (pc + 2) = ((k - (fc.byte (pc + 1) + 1) + 1 : Nat) : Int) ∧
      k - (fc.byte (pc + 1) + 1) + 1 ≤ fc.maxStack ∧ pc + 2 ≤ fc.len := by
  simp only [FnCode.InstWF, FnCode.effect, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2,
    Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE,
    Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.COUNT] at hw ⊢
  obtain ⟨-, h2, h3, -, h5, -, -, -, -, -, h11, -⟩ := hw
  simp only [hop] at h2 h3 h5 h11 ⊢; simp at h2 h3 h5 h11 ⊢; omega

/-- The native stack and world a nested `vm_call` gets from the loop's frame. -/
theorem rsFr_vc {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {p a : Addr} (hd : d < 20000)
    (hx : 8 * vcW nj d ≤ (x 2).toNat) :
    rsFr x f nj d m Φ p a ⊢
      slots (x 2 - 160 - BitVec.ofNat 64 (8 * vcW nj (d + 1))) (vcW nj (d + 1)) ∗ vmWorld nj (d + 1) ∗
      ∃ (B : Addr) (rs : List (BitVec 64)), ⌜B.toNat % 8 = 0 ∧ B.toNat + 8 * rs.length = (x 11).toNat ∧
        rs.length + m = 0x100000⌝ ∗
      vstk B rs ∗
      (∀ HG1 : HeapGS, epT HG HG1 rs -∗ vstk (HG := HG1) B rs -∗
        slots (x 2 - 160 - BitVec.ofNat 64 (8 * vcW nj (d + 1))) (vcW nj (d + 1)) -∗
        vmWorld (HG := HG1) nj (d + 1) -∗ rsFr (HG := HG1) x f nj d m Φ p a) := by
  have hF : vcF = 20 := rfl
  have hk : vcW nj (d + 1) ≤ vcW nj d - vcF := by unfold vcW vcL vcF jeW; omega
  have : 20 ≤ vcW nj d := by unfold vcW vcF; omega
  have := hx
  have hb : x 2 - 160 - BitVec.ofNat 64 (8 * vcW nj (d + 1)) = x 2 - BitVec.ofNat 64 (8 * vcW nj d) +
      BitVec.ofNat 64 (8 * (vcW nj d - vcF - vcW nj (d + 1))) := by rw [hF] at hk ⊢; bv_omega
  unfold rsFr
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, HW, HK⟩
  unfold vcKR
  icases HK with ⟨%B, %rs, %hB, HL, HK⟩
  ihave ⟨H7, H8⟩ := (slots_split_top _ hk hb).1 $$ H7
  iframe H8 HW
  iexists B, rs
  isplitr; · ipureintro; exact hB
  iframe HL
  iintro %HG1 #T HL H8 HW
  iframe H1 H2 H3 H4 H5 H6 HW
  isplitl [H7 H8]; · iapply (slots_split_top _ hk hb).2; iframe
  ihave HK := vcKR_mk (HG := HG) (HG1 := HG1) hB $$ T HL HK
  unfold vcKR; iexact HK

omit G HG in
theorem add3_cancel (a A B : BitVec 64) : a + (A + 8 + B) + (0 - B) = a + A + 8 := by bv_omega

omit G HG in
theorem add_m8 (A : BitVec 64) : A + 8 + 18446744073709551608#64 = A := by bv_omega

omit G HG in
theorem sub_cancel3 (a A B : BitVec 64) : a + (A + 8 + B) - B = a + A + 8 := by bv_omega

omit G HG in
theorem call_args_al {a : Addr} {k r m : Nat} {E : Addr} (hal : a.toNat % 8 = 0)
    (htop : a.toNat + 8 * m = E.toNat) (hE : E.toNat ≤ 2 ^ 38) (hm : k + 1 + r = m) :
    (a + BitVec.ofNat 64 (8 * k) + 8).toNat % 8 = 0 ∧
      (a + BitVec.ofNat 64 (8 * k) + 8).toNat + 8 * r = E.toNat := by
  subst hm; bv_omega

omit G HG in
theorem call_sp {s : BitVec 64} {k : Nat} (h1 : s.toNat % 16 = 0) (h2 : 8 * k + 160 ≤ s.toNat) :
    (s - 160).toNat % 16 = 0 ∧ 8 * k ≤ (s - 160).toNat := by bv_omega

omit G HG in
theorem ofs3 (a : Addr) (k r : Nat) :
    a + BitVec.ofNat 64 (8 * (k + 1 + r)) = a + BitVec.ofNat 64 (8 * k) + 8 + BitVec.ofNat 64 (8 * r) := by
  rw [show 8 * (k + 1 + r) = 8 * k + 8 + 8 * r by omega, BitVec.ofNat_add, BitVec.ofNat_add]
  simp only [BitVec.add_assoc]; rfl

section run
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}

set_option maxHeartbeats 16000000 in
/-- `vm_call`'s epilogue at `40004d2c`: return `a0` to the caller, handing back the VM stack. -/
theorem vc_ret {y g : Nat → BitVec 64} (hxf : XF x nj d) (h0 : y 0 = 0) (h3 : y 3 = gpAddr)
    (h4 : Clobbers x y loopRegs) (h2 : y 2 = x 2 - 160) (hx0 : x 0 = 0) (hx3 : x 3 = gpAddr)
    (hg : FKeep f g) :
    ⊢ textCode -∗ □ valOk (y 10) -∗ slots (x 11) m -∗ rsFr x f nj d m Φ p a -∗
      WP (AExpr.run ⟨&vm_call_body+0x6d8#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #Hvv Hsl Hfr
  have hsl := hxf.sl
  have hsp := hxf.sp
  unfold rsFr vcSaved
  icases Hfr with ⟨H1, H2, H3, H4, H5, Sv, H7, ⟨HW, HG, HJ, HD⟩, HK⟩
  sl_unsave Sv
  ihave HD := (show cdIs (d + 1) ⊢ ptsN cdA (.own 1) rwPerm 4 (BitVec.ofNat 32 (d + 1)) from .rfl) $$ HD
  sl_step Hc with HD
  sl_step Hc
  try any_goals bv_omega
  sl_step Hc
  try any_goals bv_omega
  sl_step Hc
  sl_step Hc
  try any_goals bv_omega
  sl_step Hc
  try any_goals bv_omega
  sl_step Hc
  try any_goals bv_omega
  sl_step Hc
  try any_goals bv_omega
  sl_step Hc with HD
  sl_step Hc
  sl_step Hc
  try any_goals bv_omega
  sl_step Hc
  try any_goals bv_omega
  sl_step Hc
  try any_goals bv_omega
  sl_step Hc
  try any_goals bv_omega
  sl_step Hc
  try any_goals bv_omega
  sl_step Hc
  try any_goals bv_omega
  sl_step Hc
  try any_goals bv_omega
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hc : Clobbers x w callerSaved := by
    intro j hj
    by_cases hl : j ∈ loopRegs
    · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 8 ∨ j = 9 ∨ (18 ≤ j ∧ j ≤ 27) := by
        simp only [loopRegs, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hl hj
        omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | ⟨hj1, hj2⟩
      · rw [← hw, hx0]; simp [h0]
      · rw [← hw]; simp
      · rw [← hw]; simp [h2, BitVec.sub_add_cancel]
      · rw [← hw, hx3]; simp [h3]
      · rw [← hw]; simp
      · rw [← hw]; simp
      · have : j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨
          j = 27 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [← hw]; simp)
    · have : j = 4 ∨ 32 ≤ j :=
        if h : j < 32 ∧ j ≠ 4 then absurd (mem_lr h.1 h.2) hl else by omega
      rw [← h4 j hl, ← hw]
      simp (disch := omega) only [updX_ne]
  have hv : w 10 = y 10 := by rw [← hw]; simp
  have hdd : BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.ofNat 32 (d + 1)) + 18446744073709551615#64))) =
      BitVec.ofNat 32 d := by
    have e : BitVec.ofNat 32 (d + 1) = BitVec.ofNat 32 d + 1 := by
      rw [BitVec.ofNat_add]; rfl
    rw [e]; generalize BitVec.ofNat 32 d = b; bv_decide
  rw [hdd]
  have h20 : 20 ≤ vcW nj d := by unfold vcW vcF; omega
  sl_saved Sv : savedAt (x 2 - 160) x (vcSvL ++ vcDeoptL)
  ihave Hs := vcFr_close x (by omega) $$ [H1 H2 H3 H4 H5 Sv]
  · unfold vcSaved; iframe
  ihave Hs := vcStack_close x hsl $$ [Hs H7]
  · iframe
  iapply vcKR_ret $$ HK %w %g %⟨hc, hg⟩ [] [Hsl] [Hs] [HW HG HJ HD]
  · rw [hv]; iexact Hvv
  · iexact Hsl
  · iexact Hs
  · ihave HD := (show ptsN cdA (.own 1) rwPerm 4 (BitVec.ofNat 32 d) ⊢ cdIs d from .rfl) $$ HD
    isplitl [HW]; · iexact HW
    isplitl [HG]; · iexact HG
    isplitl [HJ]; · iexact HJ
    iexact HD


set_option maxHeartbeats 16000000 in
/-- `RETURN` (`40004d28`): return the top of the operand stack from `vm_call`. -/
theorem op_return {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hds : DS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (hop : fi.fc.byte pc = Op.RETURN) (hx0 : x 0 = 0) (hx3 : x 3 = gpAddr)
    (hxa : x 11 = a) :
    ⊢ rcx pm Φ E ob p fi -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x6d4#64, y, g⟩) {{ Φ }} := by
  iintro #HR Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hw := wf_at hfx.wf hd
  have hpop := hw.2.2.1
  simp only [FnCode.effect, hop, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL,
    Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL,
    Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM] at hpop
  simp at hpop
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  have hal := hfx.al
  ihave ⟨#HC, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  obtain ⟨st, v, rfl⟩ := pop1 hpop
  simp only [List.length_append, List.length_cons, List.length_nil] at h21 hm
  rw [← List.append_assoc]
  ihave ⟨Hv, Ht, #Hvv⟩ := vstk_pop (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (by simp) $$ Hv
  sl_step Hc with Ht
  try any_goals bv_omega
  sl_regs w hw
  ihave Hv := vstk_slots _ _ $$ Hv
  ihave Hsl := slots_mvk (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) (by
    simp only [List.length_append, List.length_singleton, Nat.add_assoc]) rfl $$ Hsl
  ihave Hv := slots_mvk (b := a) (k' := ls.length + st.length) rfl (by simp only [List.length_append]) $$ Hv
  ihave Hsl := slots_give1 (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (c := a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) (by
    rw [show 8 * (ls.length + st.length + 1) = 8 * (ls.length + st.length) + 8 by omega,
      BitVec.ofNat_add, BitVec.add_assoc]; rfl) $$ [Ht Hsl]
  · iframe
  ihave Hsl := (slots_split (a := a) (ls.length + st.length) (n + 1) rfl).2 $$ [Hv Hsl]
  · iframe
  ihave Hsl := slots_mvk (b := x 11) (k' := m) hxa.symm (by omega) $$ Hsl
  iapply vc_ret hxf (by rw [← hw]; sl_simp; try exact h0) (by rw [← hw]; sl_simp; try exact h3)
    (by rw [← hw]; lclob h4) (by rw [← hw]; sl_simp; try exact h2) hx0 hx3 hg $$ Hc [] Hsl Hfr
  rw [← hw]; sl_simp; iexact Hvv

set_option maxHeartbeats 16000000 in
/-- `CALL argc` (`40004ba8`): a nested `vm_call` on the callee and its `argc` arguments. -/
theorem op_call {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hds : DS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (hop : fi.fc.byte pc = 36) (hxa : x 11 = a) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x554#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  obtain ⟨hsz, hk, hnext, hd1, hlen⟩ := call_wf hop (wf_at hfx.wf hd)
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  obtain ⟨s, c, args, rfl, has⟩ : ∃ s c args, st = s ++ c :: args ∧ args.length = fi.fc.byte (pc + 1) :=
    ⟨st.take (st.length - (fi.fc.byte (pc + 1) + 1)), st[st.length - (fi.fc.byte (pc + 1) + 1)]'(by omega),
      st.drop (st.length - fi.fc.byte (pc + 1)),
      by
        conv => lhs; rw [← List.take_append_drop (st.length - (fi.fc.byte (pc + 1) + 1)) st]
        congr 1
        rw [show st.length - fi.fc.byte (pc + 1) = (st.length - (fi.fc.byte (pc + 1) + 1)) + 1 by omega,
          List.drop_eq_getElem_cons],
      by simp; omega⟩
  simp only [List.length_append, List.length_cons] at h21 hd hm hsm hnext hd1 hk
  have hsl := hxf.sl
  have hsp := hxf.sp
  have hdd := hxf.d
  have hal := hfx.al
  have htop := hfx.top
  have hE := hfx.E38
  have hb8 : fi.fc.byte (pc + 1) < 256 := by
    unfold FnCode.byte; exact (fi.fc.code.getD (pc + 1) 0).isLt
  ihave ⟨#HC, #HΦ, #HRo, #Ho, -, -, #HV⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  ihave #Hb1 := code_cell (i := pc + 1) (by omega) $$ Ho
  rw [← List.append_assoc]
  ihave ⟨Hv, Hca⟩ := (vstk_split (ls ++ s) (c :: args) (b := a + BitVec.ofNat 64 (8 * (ls.length + s.length)))
    (by simp)).1 $$ Hv
  simp only [vstk]
  icases Hca with ⟨Hcl, #Hcv, Has⟩
  ihave ⟨Hst, Hw, %B, %rs, %hB, HL, Hfc⟩ := rsFr_vc hdd hsl $$ Hfr
  have e1 : ∀ b : BitVec 8, BitVec.signExtend 64 (0#32 - BitVec.extractLsb' 0 32 (BitVec.setWidth 64 b)) <<< 3#6 =
      0 - BitVec.setWidth 64 b <<< 3#6 := by intro b; bv_decide
  have e2 : BitVec.setWidth 64 (fi.fc.code.getD (pc + 1) 0) <<< 3#6 = BitVec.ofNat 64 (8 * args.length) := by
    apply BitVec.eq_of_toNat_eq
    have : (fi.fc.code.getD (pc + 1) 0).toNat = args.length := has.symm
    rw [← this]; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have eA : y 21 + (0 - BitVec.ofNat 64 (8 * args.length)) =
      a + BitVec.ofNat 64 (8 * (ls.length + s.length)) + 8 := by
    rw [h21, show 8 * (ls.length + (s.length + (args.length + 1))) =
      8 * (ls.length + s.length) + 8 + 8 * args.length by omega, BitVec.ofNat_add, BitVec.ofNat_add]
    exact add3_cancel _ _ _
  sl_step Hc with Hb1
  try any_goals bv_omega
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_step Hc with Hcl
  try any_goals (rw [e1, e2, eA, add_m8])
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs z hz
  have hP : y 21 - BitVec.setWidth 64 (fi.fc.code.getD (pc + 1) 0) <<< 3#6 =
      a + BitVec.ofNat 64 (8 * (ls.length + s.length)) + 8 := by
    rw [e2, h21, show 8 * (ls.length + (s.length + (args.length + 1))) =
      8 * (ls.length + s.length) + 8 + 8 * args.length by omega, BitVec.ofNat_add, BitVec.ofNat_add]
    exact sub_cancel3 _ _ _
  have hz11 : z 11 = a + BitVec.ofNat 64 (8 * (ls.length + s.length)) + 8 := by
    rw [← hz]; sl_simp; exact hP
  have hz21 : z 21 = a + BitVec.ofNat 64 (8 * (ls.length + s.length)) + 8 := by
    rw [← hz]; sl_simp; exact hP
  have hz10 : z 10 = c := by rw [← hz]; sl_simp
  have hz12 : z 12 = BitVec.ofNat 64 args.length := by
    have : (fi.fc.code.getD (pc + 1) 0).toNat = args.length := has.symm
    rw [← hz]; sl_simp; apply BitVec.eq_of_toNat_eq; rw [← this]; simp
  have hz2 : z 2 = x 2 - 160 := by rw [← hz]; sl_simp; exact h2
  have hz1 : z 1 = &vm_call_body+0x578#64 := by rw [← hz]; sl_simp
  have hzL : Clobbers x z loopRegs := by rw [← hz]; lclob h4
  have hW : vcW nj (d + 1) + 20 ≤ vcW nj d := by unfold vcW vcL vcF jeW; omega
  obtain ⟨hs1, hs2⟩ := call_sp (k := vcW nj (d + 1)) hsp (by omega)
  obtain ⟨ha1, ha2⟩ := call_args_al (k := ls.length + s.length) (r := args.length + n) hal htop hE
    (by omega)
  have hBa : B.toNat + 8 * rs.length = a.toNat := by
    rw [hB.2.1, hxa]
  unfold VC
  iapply HV $$ %HG %z %g %nj %(d + 1) %n %Φ %pm %E %ob %args [] HC HΦ HRo [] [Has] [Hsl] [Hst] [Hw]
  · ipureintro
    refine ⟨?_, ?_, ?_, ?_, hxf.nj, by omega, hz12, by omega, ?_, ?_⟩
    · rw [← hz]; sl_simp; try exact h0
    · rw [← hz]; sl_simp; try exact h3
    · rw [hz2]; exact hs1
    · rw [hz2]; exact hs2
    · rw [hz11]; exact ha1
    · rw [hz11]; exact ha2
  · rw [hz10]; iexact Hcv
  · rw [hz11]; iexact Has
  · rw [hz11, show ls.length + (s +++ c :: args).length = ls.length + s.length + 1 + args.length by simp; omega]
    iapply slots_mv (by first | exact ofs3 _ _ _ | exact (ofs3 _ _ _).symm) $$ Hsl
  · rw [hz2]; iexact Hst
  · iexact Hw
  ihave Hv := vstk_push (a := a) (vs := ls ++ s) (b := a + BitVec.ofNat 64 (8 * (ls.length + s.length)))
    (by simp) $$ [Hv Hcl]
  · iframe Hv Hcl; iexact Hcv
  ihave HL := (vstk_roots (B := B) (a := a) rs _ hBa).1 $$ [HL Hv]
  · iframe
  unfold vcKR
  iexists B, rs ++ (ls ++ s ++ [c])
  isplitr
  · ipureintro; refine ⟨hB.1, ?_, ?_⟩
    · rw [hz11]; simp only [List.length_append, List.length_singleton]
      have := hfx.top; have := hfx.E38; bv_omega
    · simp only [List.length_append, List.length_singleton]; have := hB.2.2; omega
  iframe HL
  iintro %HG1 %x' %f' %⟨hc', hf'⟩ #T #Hr HL Hsl Hst Hw
  ihave ⟨HL, Hv⟩ := (vstk_roots (B := B) (a := a) rs _ hBa).2 $$ HL
  ihave ⟨Hv, Hcl, -⟩ := vstk_pop (a := a) (vs := ls ++ s) (b := a + BitVec.ofNat 64 (8 * (ls.length + s.length)))
    (by simp) $$ Hv
  ihave Hfc := Hfc $$ %HG1 [] HL
  · iapply epT_mono (HG := HG) (HG' := HG1) (fun v h => List.mem_append_left _ h) $$ T
  ihave #HR1 := rcx_epoch (HG := HG) (HG1 := HG1) $$ T HR
  ihave IH := runLoop_epochL (HG := HG) (HG1 := HG1) $$ T IH
  sl_ret hz
  have hx'L : Clobbers x x' loopRegs := hzL.trans (hc'.mono fun _ h => lr_of_cs (List.mem_cons_of_mem _ h))
  have hx21 : x' 21 = a + BitVec.ofNat 64 (8 * (ls.length + s.length)) + 8 := (hc' 21 (by decide)).trans hz21
  sl_step Hc
  try any_goals (rw [hx21, add_m8])
  sl_step Hc
  sl_regs w hw
  subst hw
  have hxy : ∀ j, j ∉ callerSaved → j ≠ 0 → j ≠ 1 → j ≠ 21 → x' j = y j := by
    intro j hj h0j h1j h21j
    have : j ≠ 10 ∧ j ≠ 11 ∧ j ≠ 12 ∧ j ≠ 14 ∧ j ≠ 15 := by
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj; omega
    rw [hc' j hj, ← hz]
    simp (disch := omega) only [updX_ne]
  ihave Hst := slots_mv (b := x 2 - 160 - BitVec.ofNat 64 (8 * vcW nj (d + 1))) (by rw [hz2]) $$ Hst
  ihave Hfr := Hfc $$ Hst Hw
  ihave Hv := vstk_push (a := a) (vs := ls ++ s) (b := a + BitVec.ofNat 64 (8 * (ls.length + s.length)))
    (by simp) $$ [Hv Hcl]
  · iframe Hv Hcl; iexact Hr
  ihave Hsl := slots_mv (b := a + BitVec.ofNat 64 (8 * (ls.length + (s ++ [x' 10]).length)))
    (by rw [hz11, List.length_append, List.length_singleton, ← Nat.add_assoc, show 8 * (ls.length + s.length + 1) =
      8 * (ls.length + s.length) + 8 by omega, BitVec.ofNat_add, BitVec.add_assoc]; rfl) $$ Hsl
  iapply run_adv (a := a) (nj := nj) (d := d) (m := m) (pc := pc) (ls := ls) (st := s ++ [x' 10]) (n := args.length + n) ?rs (hg.trans hf')
    ?h8 (by omega) (by rw [hsz]; have := hfx.wf.2.1; omega) $$ HR1 [IH]
  case h8 => exact (hxy 8 (by decide) (by decide) (by decide) (by decide)).trans h8
  case rs =>
    refine ⟨?_, ?_, hx'L, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hc' 0 (by decide), ← hz]; simp [h0]
    · rw [hxy 3 (by decide) (by decide) (by decide) (by decide), h3]
    · rw [hc' 2 (by decide), hz2]
    · rw [hxy 9 (by decide) (by decide) (by decide) (by decide), h9]
    · rw [hxy 19 (by decide) (by decide) (by decide) (by decide), h19]
    · rw [hxy 20 (by decide) (by decide) (by decide) (by decide), h20]
    · rw [hx21, List.length_append, List.length_singleton, ← Nat.add_assoc, show 8 * (ls.length + s.length + 1) =
        8 * (ls.length + s.length) + 8 by omega, BitVec.ofNat_add, BitVec.add_assoc]; rfl
    · rw [hxy 22 (by decide) (by decide) (by decide) (by decide), h22]
    · rw [hxy 23 (by decide) (by decide) (by decide) (by decide), h23]
    · rw [hxy 24 (by decide) (by decide) (by decide) (by decide), h24]
    · rw [hxy 25 (by decide) (by decide) (by decide) (by decide), h25]
    · rw [hxy 26 (by decide) (by decide) (by decide) (by decide), h26]
    · rw [hxy 27 (by decide) (by decide) (by decide) (by decide), h27]
  · iexact IH
  unfold rsRes; rw [hsz, show ls ++ (s ++ [x' 10]) = ls ++ s ++ [x' 10] by simp]; iframe Hv Hsl Hfr; ipureintro
  refine ⟨hls, by rw [hnext]; simp; omega, by simp; omega, by simp; omega⟩

end run
end JuicySteak.Sep
