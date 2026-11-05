import JuicySteak.Jit.JcLoop
import JuicySteak.Jit.ForgetAllBin

/-! `jit_compile`: the head of the main loop (`4000694c`), up to the dispatch on the opcode. -/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The registers at `400069bc`, the dispatch on the opcode `op` at `pc` (depth `d`). -/
structure JcA (x y : Nat → BitVec 64) (S fp : Addr) (codeP : Addr) (pc op d : Nat) : Prop extends
    JcB x y S fp pc where
  r18 : y 18 = BitVec.ofNat 64 (pc + opSize op)
  r27 : y 27 = BitVec.ofNat 64 (pc + opSize op)
  r23 : y 23 = BitVec.ofNat 64 d
  r24 : y 24 = BitVec.ofNat 64 op
  r28 : y 28 = BitVec.ofNat 64 op
  r11 : y 11 = codeP

section
variable [G : JuicyGS]

omit G in
theorem sext16_slt0 (v : BitVec 16) : (BitVec.signExtend 64 v).slt 0#64 = true ↔ v.toInt < 0 := by
  rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_signExtend_of_le (by decide)]; simp

omit G in
theorem JcH.step {x y y' : Nat → BitVec 64} {S fp : Addr} {pc n r : Nat} (h : JcH x y S fp pc)
    (hr : r ∈ jhFree) (h25 : y' 25 = BitVec.ofNat 64 n) (e : ∀ j, j ≠ r → j ≠ 25 → y' j = y j) :
    JcH x y' S fp n :=
  (h.setpc n).agree hr (fun j hj => by
    by_cases h2 : j = 25
    · subst h2; simp [updX, h25]
    · simp [updX, h2, e j hj h2])

omit G in
theorem preInsn_nt {pc : Nat} {i : JIn} {t : JS} (h : i.tgts.getD pc 0 = 0) :
    preInsn pc i t = { t with pcMap := (t.pcMap.set pc (-1)).set pc t.buf.length, guards := [] } := by
  unfold preInsn; dsimp only; rw [if_neg (by simpa using h)]

omit G in
theorem preInsn_t {pc : Nat} {i : JIn} {t : JS} (h : i.tgts.getD pc 0 ≠ 0) :
    preInsn pc i t = { faState i { t with pcMap := t.pcMap.set pc (-1) } with
      pcMap := (t.pcMap.set pc (-1)).set pc t.buf.length, guards := [] } := by
  unfold preInsn; dsimp only; rw [if_pos h]; rfl

omit G in
theorem st32_len {n : Nat} (h : n < 2 ^ 31) :
    BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 n)) = BitVec.ofInt 32 (n : Int) := by
  rw [sext_ofNat h, BitVec.ofInt_natCast]; apply BitVec.eq_of_toNat_eq; simp

omit G in
theorem JcH.toB {x y : Nat → BitVec 64} {S fp : Addr} {pc : Nat} (h : JcH x y S fp pc)
    (h9 : y 9 = BitVec.ofNat 64 (4 * pc)) (h19 : y 19 = BitVec.ofNat 64 (2 * pc)) : JcB x y S fp pc :=
  ⟨h.r0, h.r2, h.r3, h.r8, h9, h19, h.r20, h.r21, h.r22, h.r25, h.r26, h.ro⟩

theorem gbW_eqpm {os : OS} {j fp sp : Addr} {dq : DFrac} {s s' : JS}
    (h : { s with pcMap := [] } = { s' with pcMap := [] }) : gbW os j fp dq sp s ⊢ gbW os j fp dq sp s' := by
  have e : s' = { s with pcMap := s'.pcMap } := by cases s; cases s'; simp at h ⊢; simp [h]
  rw [e]; exact gbW_pm

theorem fnRo_ms {fp : Addr} {fi : FnInfo} :
    fnRo fp fi ⊢ ptsN (fp + 24#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.maxStack) := by
  unfold fnRo
  iintro ⟨-, -, -, Hp, -⟩
  iexact Hp

theorem fnRo_dep {fp : Addr} {fi : FnInfo} :
    fnRo fp fi ⊢ ⌜fi.depthP.toNat % 2 = 0⌝ ∗ ptsN (fp + 64#64) .discard rwPerm 8 fi.depthP ∗
      bytesQ fi.depthP .discard rwPerm (halfsBytes fi.fc.depth) := by
  unfold fnRo
  iintro ⟨%h, -, -, -, -, -, -, -, Hdp, -, -, -, -, Hdep, -⟩
  iframe Hdp Hdep; ipureintro; exact h.2.2.2.2.2.1

set_option maxHeartbeats 8000000 in
/-- A call of `forget_all(j)`. -/
theorem w_forgetAll {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {i : JIn} {s : JS}
    {j fp : Addr} {dq : DFrac} {fi : FnInfo} {P : Addr}
    (hy0 : y 0 = 0) (hsp : (y 2).toNat % 16 = 0) (hj : j.toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (h10 : y 10 = j) (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) (hfc : i.fc = fi.fc)
    (hT : TL i s) :
    ⊢ textCode -∗ □ fnRo fp fi -∗ gbW os j fp dq (y 2) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gbW os j fp dq (y 2) (faState i s) -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x400052e0#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #Hfn HW K
  ihave #Hnl := fnRo_nl $$ Hfn
  ihave #Hms := fnRo_ms $$ Hfn
  rw [← hfc] at *
  unfold gbW
  icases HW with ⟨Hs, Hos, HS, He, HA, HC, HX, Hf⟩
  ihave ⟨Hs1, Hs2⟩ := (slots_split (a := y 2 - 368) (b := y 2 - BitVec.ofNat 64 (8 * 2)) 44 2
    (by bv_omega)).1 $$ Hs
  iapply forget_all_bin y f os Φ i s fp dq hy0 hsp (by rw [h10]; exact hj) hfp hT.1 hT.2.2
    $$ Hc Hnl Hms [Hf] Hs2 Hos HS He HA [HC]
  · rw [h10]; iexact Hf
  · rw [h10]; iexact HC
  iintro Hf %y' %hc Hs2 Hos HS He HA HC
  rw [h1, hP]
  iapply K $$ %y' %hc
  rw [exec_forgetAll, h10, show (faState i s).fix = s.fix from rfl]
  iframe Hos HS He HA HC HX Hf
  iapply (slots_split (a := y 2 - 368) (b := y 2 - BitVec.ofNat 64 (8 * 2)) 44 2 (by bv_omega)).2
  iframe Hs1 Hs2

theorem gbW_clrg {os : OS} {j fp sp : Addr} {dq : DFrac} {s : JS} :
    gbW os j fp dq sp s ⊢ ptsN (j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.guards.length) ∗
      (ptsN (j + 312#64) (.own 1) rwPerm 4 0 -∗ gbW os j fp dq sp { s with guards := [] }) := by
  unfold gbW jCore jGuards
  iintro ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, ⟨%vs, %hg, Hg, Hn, Ht⟩, HT⟩, HX, Hfn⟩
  isplitl [Hn]
  · iexact Hn
  iintro Hn
  iframe Hs Hos HS He HA HJ HF HT HX Hfn
  iexists vs
  iframe Hg Hn Ht
  ipureintro; exact ⟨by simp, hg.2.1, by simp⟩

set_option maxHeartbeats 8000000 in
/-- The loop at `40006e20` storing `-1` into `pc_map[j+1..e]` (unreachable instructions). -/
theorem pcm_loop4 {f : Nat → BitVec 64} {Φ : Byte → IP} (p : Addr) (e : Nat)
    (hp : p.toNat + 4 * e + 4 < 2 ^ 64) (hpa : p.toNat % 16 = 0) :
    ∀ (m j : Nat) (y : Nat → BitVec 64) (P : List Int), j + m + 1 = e → e < P.length →
      y 15 = p + BitVec.ofNat 64 (4 * j) → y 14 = p + BitVec.ofNat 64 (4 * e) →
      y 26 = 18446744073709551615#64 →
      ⊢ textCode -∗ bytesAt p rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗
        (∀ y', ⌜∀ r, r ≠ 15 → y' r = y r⌝ -∗
          bytesAt p rwPerm (codeBytes ((clrL (j + 1) (m + 1) P).map (BitVec.ofInt 32))) -∗
          WP (AExpr.run ⟨0x40006e2c#64, y', f⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨0x40006e20#64, y, f⟩) {{ Φ }} := by
  intro m
  induction m with
  | zero =>
    intro j y P hj hP h15 h14 h26
    iintro #Hc HB K
    ihave ⟨Hw, HB⟩ := code_upd0 _ p (j + 1) (by simp; omega) $$ HB
    sl_step Hc with Hw
    all_goals try (rw [h15]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_cases c
    · exfalso; apply c; rw [h14]; simp [updX, h15]; rw [← hj]; bv_omega
    iapply K $$ %_ %(fun r hr => by simp [updX, hr])
    ispecialize HB $$ Hw
    rw [h26, show BitVec.extractLsb' 0 32 (18446744073709551615#64) = BitVec.ofInt 32 (-1) from rfl,
      ← List.map_set, show clrL (j + 1) (0 + 1) P = P.set (j + 1) (-1) from rfl]
    iexact HB
  | succ m ih =>
    intro j y P hj hP h15 h14 h26
    iintro #Hc HB K
    ihave ⟨Hw, HB⟩ := code_upd0 _ p (j + 1) (by simp; omega) $$ HB
    sl_step Hc with Hw
    all_goals try (rw [h15]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_cases c
    · ispecialize HB $$ Hw
      rw [h26, show BitVec.extractLsb' 0 32 (18446744073709551615#64) = BitVec.ofInt 32 (-1) from rfl,
        ← List.map_set, show clrL (j + 1) (m + 1 + 1) P = clrL (j + 1 + 1) (m + 1) (P.set (j + 1) (-1)) from rfl]
      iapply ih (j + 1) _ (P.set (j + 1) (-1)) (by omega) (by simp; omega)
        (by simp [updX, h15]; bv_omega) (by simp [updX, h14]) (by simp [updX, h26]) $$ Hc HB
      iintro %y' %hy' HB
      iapply K $$ %y' %(fun r hr => by rw [hy' r hr]; simp [updX, hr])
      iexact HB
    · exfalso; apply c; rw [h14]; simp [updX, h15]; bv_omega

set_option maxHeartbeats 16000000 in
/-- `4000694c`: the head of an iteration of the main loop. Unreachable instructions (`depth < 0`)
only clear their `pc_map` entries; the others (after resetting the types at jump targets) go to the
dispatch on the opcode. -/
theorem jc_head {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc : Nat} {t : JS}
    (h : JcH x y S fp pc) (hfc : i.fc = fi.fc) (hti : i.tgts = fi.tgts) (hbl : t.buf.length < 2 ^ 28) (hpc : pc < fi.fc.len) (hwk : fi.fc.Walk pc)
    (hpl : t.pcMap.length = fi.fc.len) (hT : TL i t)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ roImg pm -∗ □ fnRo fp fi -∗ jcW os S fp fi.fbP fb t -∗
      (⌜fi.fc.depthAt pc < 0⌝ -∗ ∀ y', ⌜JcH x y' S fp (pc + opSize (fi.fc.byte pc))⌝ -∗
        jcW os S fp fi.fbP fb (exec (clearPcMap (pc + 1) (opSize (fi.fc.byte pc) - 1)) i
          { t with pcMap := t.pcMap.set pc (-1) }).2 -∗
        WP (AExpr.run ⟨if pc + opSize (fi.fc.byte pc) < fi.fc.len then 0x4000694c#64 else 0x40006a78#64, y', f⟩)
          {{ Φ }}) -∗
      (⌜0 ≤ fi.fc.depthAt pc⌝ -∗ ∀ y', ⌜JcA x y' S fp fi.codeP pc (fi.fc.byte pc) (fi.fc.depthAt pc).toNat⌝ -∗
        jcW os S fp fi.fbP fb (preInsn pc i t) -∗ WP (AExpr.run ⟨0x400069bc#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x4000694c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HI #Hfn HW K1 K2
  ihave %hpure := fnRo_pure $$ Hfn
  obtain ⟨hwf, htl, hW⟩ := hpure
  obtain ⟨hop, hsz⟩ := hW pc hwk hpc
  have hlen : fi.fc.len = fi.fc.code.length := rfl
  have hl16 := hwf.2.1
  have hdl : pc < fi.fc.depth.length := by rw [hwf.2.2.2.2.1]; exact hpc
  generalize hopd : fi.fc.byte pc = op at hop hsz ⊢
  ihave ⟨#Hcp, #Hfbp⟩ := fnRo_ptrs $$ Hfn
  ihave #Hcode := fnRo_code $$ Hfn
  ihave ⟨#Hb, -⟩ := bytesQ_read _ pc fi.codeP (by omega) $$ Hcode
  ihave ⟨%hd2, #Hdp, #Hdep⟩ := fnRo_dep $$ Hfn
  ihave #Hd := halfs_elem _ pc fi.depthP hdl $$ Hdep
  ihave HT := roImg_bytes (pm := pm) 6572 _ jcArgTbl_img (by decide) $$ HI
  ihave ⟨#Ht, -⟩ := tbl_rd _ 42 op (by unfold Op.COUNT at hop; omega) (0x4000e074#64 + BitVec.ofNat 64 6572)
    (0x4000fa20#64 + BitVec.ofNat 64 (4 * op)) (by bv_omega) $$ HT
  unfold jcW jcX jPcMap
  icases HW with ⟨HG, Hsl, Hsp, ⟨%p, Hpp, Hm⟩, HDE, Hfb⟩
  ihave Hpp := ptsN_mv (b := S + 56) (by bv_omega) $$ Hpp
  ihave ⟨%hp4, Hw, Hmk⟩ := mb32_rw p _ pc (by omega) $$ Hm
  sl_step Hc with Hcp
  all_goals try (rw [h.r8]; done)
  all_goals try (rw [h.r8]; bv_omega)
  sl_step Hc with Hdp
  all_goals try (rw [h.r8]; done)
  all_goals try (rw [h.r8]; bv_omega)
  sl_step Hc with Hpp
  all_goals try (rw [h.r2]; done)
  all_goals try (rw [h.r2]; bv_omega)
  sl_step Hc
  sl_step Hc with Hb
  all_goals try (rw [h.r25]; done)
  have hb8 : BitVec.setWidth 64 (fi.fc.code.getD pc 0) = BitVec.ofNat 64 op := by
    rw [← hopd]; apply BitVec.eq_of_toNat_eq; simp [Sep.FnCode.byte]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Ht
  case haa => rw [h.r20, hb8, shl2_ofNat']
  have h2pc : BitVec.ofNat 64 pc <<< 1#6 = BitVec.ofNat 64 (2 * pc) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; rw [Nat.mul_comm, Nat.mul_mod]
  sl_step Hc with Hd
  all_goals try (rw [h.r25, h2pc]; done)
  all_goals try (rw [h.r25, h2pc]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hw
  all_goals try (rw [h.r25, shl2_ofNat']; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have hdep : fi.fc.depthAt pc = (fi.fc.depth[pc]).toInt := by
    unfold Sep.FnCode.depthAt; simp [hpc, List.getD_eq_getElem?_getD, hdl]
  have hoa : opArgBytes op ≤ 2 := by unfold opArgBytes; split <;> (try split) <;> omega
  have hsx : BitVec.signExtend 64 (jcArgTbl op) = BitVec.ofNat 64 (opArgBytes op) := sext_ofNat (by omega)
  have e12 : y1 12 = BitVec.ofNat 64 (opArgBytes op) := by subst hy1; simp [updX]; exact hsx
  have e10 : y1 10 = BitVec.ofNat 64 (opSize op) := by
    subst hy1; simp [updX]; rw [hsx, addiw_p1 (by omega)]; unfold opSize; rw [Nat.add_comm]
  have e23 : y1 23 = BitVec.signExtend 64 fi.fc.depth[pc] := by subst hy1; simp [updX]
  ihave Hm := Hmk $$ %(-1) [Hw]
  · rw [h.r26, show BitVec.extractLsb' 0 32 (18446744073709551615#64) = BitVec.ofInt 32 (-1) from rfl]
    iexact Hw
  sl_cases c
  · have hneg : fi.fc.depthAt pc < 0 := by
      rw [hdep]; apply (sext16_slt0 _).1
      first | (rw [← h.r0]; exact c) | (subst hy1; simpa [updX, h.r0] using c)
    have e0 : y1 0 = 0 := by subst hy1; simp [updX, h.r0]
    have e13 : y1 13 = p := by subst hy1; simp [updX]
    have e15 : y1 15 = p + BitVec.ofNat 64 (4 * pc) := by subst hy1; simp [updX, h.r25, shl2_nat]
    have e25 : y1 25 = BitVec.ofNat 64 pc := by subst hy1; simp [updX, h.r25]
    have e26 : y1 26 = 18446744073709551615#64 := by subst hy1; simp [updX, h.r26]
    have e27 : y1 27 = BitVec.ofNat 64 (opSize op) := by
      rw [← e10]; subst hy1; simp [updX]
    have g1 : JcH x y1 S fp pc := by subst hy1; jch; exact h
    have hs3 : opSize op ≤ 3 := by unfold opSize; omega
    have hpn : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y1 27) + BitVec.extractLsb' 0 32 (y1 25)) =
        BitVec.ofNat 64 (pc + opSize op) := by
      rw [e27, e25, show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (opSize op)) +
          BitVec.extractLsb' 0 32 (BitVec.ofNat 64 pc) = BitVec.ofNat 32 (pc + opSize op) by
        apply BitVec.eq_of_toNat_eq; simp; omega]
      exact sext_ofNat (by omega)
    have hs13 : opSize op = 1 ∨ opSize op = 2 ∨ opSize op = 3 := by unfold opSize; omega
    unfold mblock
    icases Hm with ⟨%hm, Hm1, Hm2, HB⟩
    sl_step Hc
    sl_step Hc
    sl_cases c2
    · have hs1 : opSize op = 1 := by
        rw [e10] at c2; try rw [e0] at c2
        rcases hs13 with e | e | e <;> rw [e] at c2 ⊢ <;> revert c2 <;> decide
      sl_step Hc
      sl_step Hc
      sl_regs y2 hy2
      have g2 : JcH x y2 S fp (pc + opSize op) :=
        g1.step (r := 14) (by decide) (by subst hy2; simp [updX]; exact hpn)
          (fun j h1 h2 => by subst hy2; simp [updX, h1, h2])
      iapply jc_test (fi := fi) (pc := pc + opSize op) g2 (by omega) hfp $$ Hc Hfn
      iintro %y' %h'
      iapply K1 $$ %hneg %y' %h'
      rw [exec_clearPcMap, hs1, show clrL (pc + 1) (1 - 1) (t.pcMap.set pc (-1)) = t.pcMap.set pc (-1) from rfl]
      isplitl [HG]
      · iapply gbW_pm (s := t); iexact HG
      ihave Hpp := ptsN_mv (b := S + 32 + 24#64) (by bv_omega) $$ Hpp
      iframe Hsl Hsp HDE Hfb
      iexists p; simp only [List.length_set]; iframe Hpp Hm1 Hm2 HB
      ipureintro; exact hm
    · have hs2 : 2 ≤ opSize op := by
        rw [e10] at c2; try rw [e0] at c2
        rcases hs13 with e | e | e <;> rw [e] at c2 ⊢ <;> revert c2 <;> decide
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_regs y3 hy3
      have hl4 := codeBytes_length ((t.pcMap.set pc (-1)).map (BitVec.ofInt 32))
      simp only [List.length_map, List.length_set] at hl4
      have ha1 : opArgBytes op = opSize op - 1 := by unfold opSize; omega
      iapply pcm_loop4 (f := f) (Φ := Φ) p (pc + opArgBytes op) (by omega) hm.1 (opArgBytes op - 1) pc y3
        (t.pcMap.set pc (-1)) (by omega) (by simp; omega)
        (by subst hy3; simp [updX, e15])
        (by
          subst hy3; simp [updX, e13, e12, e25]
          rw [shl2_nat, shl2_nat, ← BitVec.ofNat_add]; congr 2; omega)
        (by subst hy3; simp [updX, e26]) $$ Hc HB
      iintro %y4 %hy4 HB
      sl_step Hc
      sl_step Hc
      have k27 : y4 27 = y1 27 := by rw [hy4 27 (by decide)]; subst hy3; simp [updX]
      have k25 : y4 25 = y1 25 := by rw [hy4 25 (by decide)]; subst hy3; simp [updX]
      have g3 : JcH x y3 S fp pc := by subst hy3; jch; exact g1
      sl_regs y5 hy5
      have g2 : JcH x y5 S fp (pc + opSize op) :=
        (g3.agree (by decide) hy4).step (r := 14) (by decide) (by subst hy5; simp [updX]; rw [k27, k25]; exact hpn)
          (fun j h1 h2 => by subst hy5; simp [updX, h2])
      iapply jc_test (fi := fi) (pc := pc + opSize op) g2 (by omega) hfp $$ Hc Hfn
      iintro %y' %h'
      iapply K1 $$ %hneg %y' %h'
      rw [exec_clearPcMap, show opArgBytes op - 1 + 1 = opSize op - 1 by omega]
      isplitl [HG]
      · iapply gbW_pm (s := t); iexact HG
      ihave Hpp := ptsN_mv (b := S + 32 + 24#64) (by bv_omega) $$ Hpp
      iframe Hsl Hsp HDE Hfb
      iexists p; simp only [clrL_length, List.length_set]; iframe Hpp Hm1 Hm2
      isplitr
      · ipureintro; refine ⟨hm.1, hm.2.1, hm.2.2.1, ?_⟩
        rw [codeBytes_length]; simp [clrL_length]
      iexact HB
  · have hd : 0 ≤ fi.fc.depthAt pc := by
      rw [hdep]; apply Classical.byContradiction; intro hlt; apply c
      have := (sext16_slt0 fi.fc.depth[pc]).2 (by omega)
      first | (rw [← h.r0] at this; exact this) | (subst hy1; simpa [updX, h.r0] using this)
    iclear K1
    have e8 : y1 8 = fp := by subst hy1; simp [updX, h.r8]
    have e25 : y1 25 = BitVec.ofNat 64 pc := by subst hy1; simp [updX, h.r25]
    ihave ⟨#Htp, #Htg⟩ := fnRo_tgts $$ Hfn
    ihave ⟨#Htb, -⟩ := bytesQ_read _ pc fi.tgtP (by omega) $$ Htg
    sl_step Hc with Htp
    all_goals try (rw [e8]; done)
    all_goals try (rw [e8]; bv_omega)
    sl_step Hc
    sl_step Hc with Htb
    all_goals try (rw [e25]; done)
    sl_step Hc
    have e0 : y1 0 = 0 := by subst hy1; simp [updX, h.r0]
    have e2 : y1 2 = S := by subst hy1; simp [updX, h.r2]
    have e11 : y1 11 = fi.codeP := by subst hy1; simp [updX]
    have e15 : y1 15 = p + BitVec.ofNat 64 (4 * pc) := by subst hy1; simp [updX, h.r25, shl2_nat]
    have e27 : y1 27 = BitVec.ofNat 64 (opSize op) := by rw [← e10]; subst hy1; simp [updX]
    have hd15 : (fi.fc.depthAt pc).toNat < 2 ^ 15 := by
      rw [hdep]; have := BitVec.toInt_lt (x := fi.fc.depth[pc]); omega
    have e23' : y1 23 = BitVec.ofNat 64 (fi.fc.depthAt pc).toNat := by
      rw [e23, hdep]; exact sext16_nonneg _ (by rw [← hdep]; exact hd)
    have hb8' : BitVec.setWidth 64 (fi.fc.code[pc]?.getD 0#8) = BitVec.ofNat 64 op := by simpa using hb8
    have e24 : y1 24 = BitVec.ofNat 64 op := by subst hy1; simp [updX, hb8']
    have e28 : y1 28 = BitVec.ofNat 64 op := by
      subst hy1; simp [updX, hb8']
      rw [show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 op) = BitVec.ofNat 32 op by
        apply BitVec.eq_of_toNat_eq; simp; try (unfold Op.COUNT at hop; omega)]
      exact sext_ofNat (by unfold Op.COUNT at hop; omega)
    have gB : JcB x y1 S fp pc := by
      refine (show JcH x y1 S fp pc by subst hy1; jch; exact h).toB ?_ ?_
      · subst hy1; simp [updX, h.r25, shl2_nat]
      · subst hy1; simp [updX, h.r25]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; rw [Nat.mul_comm, Nat.mul_mod]
    have hpn : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y1 27) + BitVec.extractLsb' 0 32 (y1 25)) =
        BitVec.ofNat 64 (pc + opSize op) := by
      rw [e27, e25, show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (opSize op)) +
          BitVec.extractLsb' 0 32 (BitVec.ofNat 64 pc) = BitVec.ofNat 32 (pc + opSize op) by
        apply BitVec.eq_of_toNat_eq; simp; omega]
      exact sext_ofNat (by omega)
    rw [show t.pcMap.length = (t.pcMap.set pc (-1)).length by simp]
    sl_cases c3
    · have htn : fi.tgts.getD pc 0 ≠ 0 := by
        intro hz; apply c3; rw [hz, e0]; rfl
      icases Hsp with ⟨%w, Hsp⟩
      sl_step Hc
      sl_step Hc with Hsp
      all_goals try (simp [updX, e2]; done)
      sl_step Hc
      sl_regs y2 hy2
      iapply w_forgetAll (i := i) (s := { t with pcMap := t.pcMap.set pc (-1) }) (j := S + 32) (P := 0x40006e40#64) (os := os) (dq := .own 1)
        (by subst hy2; simp [updX, e0]) (by subst hy2; simp [updX, e2]; bv_omega) (by bv_omega) (by bv_omega)
        (by subst hy2; simp [updX, e2]) (by subst hy2; simp [updX]) (by decide) hfc hT
        $$ Hc Hfn [HG]
      · subst hy2; simp [updX, e2]; iapply gbW_pm (s := t); iexact HG
      iintro %y3 %hc3 HG
      have gB3 : JcB x y3 S fp pc := by
        subst hy2; exact (((gB.upd _ (by decide)).upd _ (by decide)).upd _ (by decide)).clob hc3
      have f27 : y3 27 = y1 27 := by rw [hc3 27 (by decide)]; subst hy2; simp [updX]
      have f24 : y3 24 = y1 24 := by rw [hc3 24 (by decide)]; subst hy2; simp [updX]
      have f23 : y3 23 = y1 23 := by rw [hc3 23 (by decide)]; subst hy2; simp [updX]
      ihave ⟨Hlen, HGc⟩ := gbW_len $$ HG
      ihave Hlen := ptsN_mv (b := S + 48) (by bv_omega) $$ Hlen
      ihave ⟨%hp4', Hw, Hmk⟩ := mb32_rw p _ pc (by simp; omega) $$ Hm
      sl_step Hc with Hpp
      all_goals try (rw [gB3.r2]; done)
      all_goals try (rw [gB3.r2]; bv_omega)
      sl_step Hc with Hlen
      all_goals try (simp [updX, gB3.r2]; done)
      all_goals try (simp [updX, gB3.r2]; bv_omega)
      sl_step Hc with Hcp
      all_goals try (simp [updX, gB3.r8]; done)
      sl_step Hc
      sl_step Hc with Hw
      all_goals try (simp [updX, gB3.r9]; done)
      sl_step Hc
      ihave Hlen := ptsN_mv (b := S + 32 + 16#64) (by bv_omega) $$ Hlen
      ihave HG := HGc $$ Hlen
      ihave ⟨Hng, HGk⟩ := gbW_clrg $$ HG
      ihave Hng := ptsN_mv (b := S + 344) (by bv_omega) $$ Hng
      sl_step Hc with Hng
      all_goals try (simp [updX, gB3.r2]; done)
      all_goals try (simp [updX, gB3.r2]; bv_omega)
      sl_step Hc with Hsp
      all_goals try (simp [updX, gB3.r2]; done)
      sl_step Hc
      sl_step Hc
      sl_cases c4
      · sl_regs y4 hy4
        have hfb : (faState i { t with pcMap := t.pcMap.set pc (-1) }).buf = t.buf := rfl
        have g22 : y2 2 = S := by subst hy2; simp [updX, e2]
        rw [hfb, gB3.r0, st32_len (by omega), g22, show BitVec.extractLsb' 0 32 (0 : BitVec 64) = (0 : BitVec 32) from rfl]
        ihave Hm := Hmk $$ %(t.buf.length : Int) Hw
        ihave Hng := ptsN_mv (b := S + 32 + 312#64) (by bv_omega) $$ Hng
        ihave HG := HGk $$ Hng
        ihave Hpp := ptsN_mv (b := S + 32 + 24#64) (by bv_omega) $$ Hpp
        have gA : JcA x y4 S fp fi.codeP pc op (fi.fc.depthAt pc).toNat := by
          subst hy4
          exact { toJcB := ((((((gB3.upd _ (by decide)).upd _ (by decide)).upd _ (by decide)).upd _ (by decide)).upd _
                    (by decide)).upd _ (by decide)).upd _ (by decide)
                  r18 := by simp [updX]; rw [f27, gB3.r25, ← e25, hpn]
                  r27 := by simp [updX]; rw [f27, gB3.r25, ← e25, hpn]
                  r23 := by simp [updX, f23, e23']
                  r24 := by simp [updX, f24, e24]
                  r28 := by simp [updX, e28]
                  r11 := by simp [updX] }
        rw [preInsn_t (by rw [hti]; exact htn)]
        iapply K2 $$ %hd %_ %gA
        simp only [faState, List.length_set] at *
        isplitl [HG]; · iapply (gbW_eqpm ?_); rotate_left; iexact HG; rfl
        isplitl [Hsl]; · iexact Hsl
        isplitl [Hsp]; · iexists _; iexact Hsp
        isplitl [Hpp Hm]; · iexists p; isplitl [Hpp]; · iexact Hpp
                            · iexact Hm
        isplitl [HDE]; · iexact HDE
        iexact Hfb
      · exfalso; rw [gB3.r22, f24, e24] at c4; unfold Op.COUNT at hop
        rw [BitVec.lt_def] at c4; simp at c4; omega
    · have htz : fi.tgts.getD pc 0 = 0 := by
        rw [e0] at c3; simp only [Decidable.not_not] at c3
        apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat c3; simp at this; simp; omega
      ihave ⟨Hlen, HGc⟩ := gbW_len $$ HG
      ihave Hlen := ptsN_mv (b := S + 48) (by bv_omega) $$ Hlen
      ihave ⟨%hp4', Hw, Hmk⟩ := mb32_rw p _ pc (by simp; omega) $$ Hm
      sl_step Hc with Hlen
      all_goals try (rw [e2]; bv_omega)
      sl_step Hc
      sl_step Hc
      sl_step Hc with Hw
      all_goals try (simp [updX, e15]; done)
      ihave Hlen := ptsN_mv (b := S + 32 + 16#64) (by bv_omega) $$ Hlen
      ihave HG := HGc $$ Hlen
      ihave ⟨Hng, HGk⟩ := gbW_clrg $$ HG
      ihave Hng := ptsN_mv (b := S + 344) (by bv_omega) $$ Hng
      sl_step Hc with Hng
      all_goals try (simp [updX, e2]; done)
      all_goals try (simp [updX, e2]; bv_omega)
      sl_step Hc
      sl_cases c4
      · exfalso; rw [gB.r22, e24] at c4; unfold Op.COUNT at hop
        rw [BitVec.lt_def] at c4; simp at c4; omega
      · rw [st32_len (by omega)]
        ihave Hm := Hmk $$ %(t.buf.length : Int) Hw
        ihave Hng := ptsN_mv (b := S + 32 + 312#64) (by bv_omega) $$ Hng
        ihave HG := HGk $$ Hng
        ihave HG := gbW_pm (s := { t with guards := [] }) (P := (t.pcMap.set pc (-1)).set pc t.buf.length) $$ HG
        ihave Hpp := ptsN_mv (b := S + 32 + 24#64) (by bv_omega) $$ Hpp
        rw [hpn]
        have gA : JcA x (updX (updX (updX y1 13 (BitVec.signExtend 64 (BitVec.ofNat 32 t.buf.length))) 18
            (BitVec.ofNat 64 (pc + opSize op))) 27 (BitVec.ofNat 64 (pc + opSize op))) S fp fi.codeP pc op
            (fi.fc.depthAt pc).toNat :=
          { toJcB := ((gB.upd _ (by decide)).upd _ (by decide)).upd _ (by decide)
            r18 := by simp [updX]
            r27 := by simp [updX]
            r23 := by simp [updX, e23']
            r24 := by simp [updX, e24]
            r28 := by simp [updX, e28]
            r11 := by simp [updX, e11] }
        rw [preInsn_nt (by rw [hti]; exact htz)]
        iapply K2 $$ %hd %_ %gA
        simp only [List.length_set] at *
        isplitl [HG]; · iexact HG
        isplitl [Hsl]; · iexact Hsl
        isplitl [Hsp]; · iexact Hsp
        isplitl [Hpp Hm]; · iexists p; isplitl [Hpp]; · iexact Hpp
                            · iexact Hm
        isplitl [HDE]; · iexact HDE
        iexact Hfb

end

end JuicySteak.Jit
