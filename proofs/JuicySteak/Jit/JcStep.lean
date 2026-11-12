import JuicySteak.Jit.JcCase
import JuicySteak.Jit.JcHead

/-! `jit_compile`: one iteration of the main loop (`genStep`), from the loop head back to it. -/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem FixW.len_le {s : JS} (h : FixW s) : s.fix.length ≤ s.buf.length := by
  have hn : (s.fix.map Prod.fst).Nodup := h.2.1.imp (fun h => Nat.ne_of_lt h)
  have hs : s.fix.map Prod.fst ⊆ List.range s.buf.length := by
    intro a ha; simp only [List.mem_map] at ha; obtain ⟨f, hf, rfl⟩ := ha
    exact List.mem_range.2 (h.1 f hf)
  simpa using (List.subperm_of_subset hn hs).length_le

theorem TL.preInsn {i : JIn} {t : JS} (pc : Nat) (h : TL i t) : TL i (preInsn pc i t) := by
  unfold JuicySteak.Jit.preInsn TL at *; split <;> simp_all [faState]

theorem preInsn_keep (pc : Nat) (i : JIn) (t : JS) :
    (preInsn pc i t).pcMap.length = t.pcMap.length ∧ (preInsn pc i t).deoptExit = t.deoptExit ∧
      (preInsn pc i t).epilogue = t.epilogue ∧ (preInsn pc i t).guards = [] := by
  simp only [JuicySteak.Jit.preInsn]; split <;> simp [faState]

/-- What `genInsn` keeps of the state before it. -/
theorem genInsn_post (pc op : Nat) (d : Int) (i : JIn) (t : JS) (hw : FixW t) :
    let r := (exec (genInsn pc op d) i (preInsn pc i t)).2
    r.pcMap.length = t.pcMap.length ∧ r.deoptExit = t.deoptExit ∧ r.epilogue = t.epilogue ∧ StW r := by
  intro r
  obtain ⟨hf, hb⟩ := preInsn_fix pc i t
  have hl : (preInsn pc i t).pcMap.length = t.pcMap.length := by
    simp only [JuicySteak.Jit.preInsn]; split <;> simp [faState]
  have hd : (preInsn pc i t).deoptExit = t.deoptExit ∧ (preInsn pc i t).epilogue = t.epilogue := by
    simp only [JuicySteak.Jit.preInsn]; split <;> simp [faState]
  have h0 : Pre (snap (preInsn pc i t) (pc + 1)) (preInsn pc i t) :=
    ⟨pfx_snap _ _ (by show FixC 0 0 _ _; rw [hf, hb]; exact hw), by simp [snap],
      by simp [JuicySteak.Jit.preInsn]⟩
  have h1 := triple_exec (genInsn_spec pc op d _ (by simp [snap]; omega)) i _ h0
  obtain ⟨⟨-, -, hL, hD, hE, -, hC, -⟩, -, -, hG⟩ := h1
  simp only [snap] at hL hD hE
  exact ⟨hL.trans hl, hD.trans hd.1, hE.trans hd.2, hC.weak, hG⟩

section
variable [G : JuicyGS]

theorem gbW_failed {os : OS} {j fp sp : Addr} {dq : DFrac} {s : JS} :
    gbW os j fp dq sp s ⊢ jFailed j s.failed ∗ (jFailed j true -∗ gbW os j fp dq sp { s with failed := true }) := by
  unfold gbW jCore
  iintro ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn⟩
  iframe HF
  iintro HF
  iframe Hs Hos HS He HA HJ HF HG HT HX Hfn

set_option maxHeartbeats 8000000 in
/-- **One iteration of the main loop**: from the loop head (`4000694c`) at `pc` with state `t`, the
code that `genStep pc` emits is written, and control returns to the loop test with the new state. -/
theorem jc_step {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc : Nat} {t : JS}
    (h : JcH x y S fp pc) (hfc : i.fc = fi.fc) (hti : i.tgts = fi.tgts) (hfb : i.fb = fb)
    (hcs : i.consts = fi.consts) (hwf : fi.fc.CodeWF) (hcn : fi.consts.length = fi.fc.nconsts)
    (hpc : pc < fi.fc.len) (hwk : fi.fc.Walk pc) (hfbl : fi.fc.len ≤ fb.length)
    (hpl : t.pcMap.length = fi.fc.len) (hT : TL i t) (hw : FixW t)
    (hl : t.buf.length + 200 < 2 ^ 28) (hde : t.deoptExit < 2 ^ 28) (hep : t.epilogue < 2 ^ 28)
    (hnx : pc + (exec (genStep pc) i t).1.1 ≤ fi.fc.len)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jTbl S -∗ jS24 S -∗
      jcW os S fp fi.fbP fb t -∗
      (∀ y', ⌜JcH x y' S fp (pc + (exec (genStep pc) i t).1.1)⌝ -∗ jTbl S -∗ jS24 S -∗
        jcW os S fp fi.fbP fb (exec (genStep pc) i t).2 -∗
        WP (AExpr.run ⟨if pc + (exec (genStep pc) i t).1.1 < fi.fc.len then &jit_compile+0x288#64 else &jit_compile+0x3b0#64,
          y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x288#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HI #HΦ #Hfn HT H24 HW K
  iapply jc_head (Rf := iprop(jTbl S ∗ jS24 S ∗ (∀ y', ⌜JcH x y' S fp (pc + (exec (genStep pc) i t).1.1)⌝ -∗ jTbl S -∗ jS24 S -∗
        jcW os S fp fi.fbP fb (exec (genStep pc) i t).2 -∗
        WP (AExpr.run ⟨if pc + (exec (genStep pc) i t).1.1 < fi.fc.len then &jit_compile+0x288#64 else &jit_compile+0x3b0#64,
          y', f⟩) {{ Φ }}))) h hfc hti (by omega) hpc hwk hpl hT hS hpm hfp $$ Hc HI Hfn HW [HT H24 K]
  · iframe HT H24 K
  · iintro %hd %y' %hH ⟨HT, H24, K⟩ HW
    have e : (exec (genStep pc) i t).1.1 = opSize (fi.fc.byte pc) ∧
        (exec (genStep pc) i t).2 = (exec (clearPcMap (pc + 1) (opSize (fi.fc.byte pc) - 1)) i
          { t with pcMap := t.pcMap.set pc (-1) }).2 := by
      rw [genStep_exec, if_pos (by rw [hfc]; exact hd)]; simp [hfc]
    rw [e.1, e.2]
    iapply K $$ %y' %hH HT H24 HW
  · iintro %hd %y' %hA ⟨HT, H24, K⟩ HW
    have hdd : i.fc.depthAt pc = (((fi.fc.depthAt pc).toNat : Nat) : Int) := by
      rw [hfc]; exact (Int.toNat_of_nonneg hd).symm
    have hi := hwf.2.2.2.2.2 pc hd
    unfold FnCode.InstWF at hi
    obtain ⟨hop45, -, -, hdm, -⟩ := hi
    have hop45' : fi.fc.byte pc < 45 := hop45
    obtain ⟨k1, k2, k3, k4⟩ := preInsn_keep pc i t
    obtain ⟨f1, f2⟩ := preInsn_fix pc i t
    obtain ⟨r, hr⟩ : ∃ r, r = exec (genInsn pc (fi.fc.byte pc) (((fi.fc.depthAt pc).toNat : Nat) : Int)) i
        (preInsn pc i t) := ⟨_, rfl⟩
    have e : pc + (exec (genStep pc) i t).1.1 = pc + opSize (fi.fc.byte pc) + r.1 ∧
        (exec (genStep pc) i t).2 =
          (exec (clearPcMap (pc + 1) (opSize (fi.fc.byte pc) + r.1 - 1)) i (exec (genStub pc) i r.2).2).2 := by
      rw [genStep_exec, if_neg (by rw [hfc]; omega)]; simp only [postStub]; rw [hdd]; simp only [hfc, ← hr]
      constructor <;> first | exact (Nat.add_assoc _ _ _).symm | trivial | rfl
    have hnx' := e.1 ▸ hnx
    obtain ⟨g1, g2, g3, g4⟩ := genInsn_post pc (fi.fc.byte pc) (((fi.fc.depthAt pc).toNat : Nat) : Int) i t hw
    rw [← hr] at g1 g2 g3 g4
    have hms := hwf.2.2.2.1
    have hgr := (genInsn_grows pc (fi.fc.byte pc) (((fi.fc.depthAt pc).toNat : Nat) : Int) (by omega)
      (by simp; omega)).le i (preInsn pc i t) (by rw [hfc]; exact hwf.2.2.1)
    rw [← hr] at hgr
    have hT' := TL.preInsn pc hT
    unfold TL at hT'; rw [hfc] at hT'
    have hfl := FixW.len_le hw
    rw [e.1, e.2]
    by_cases hop42' : ¬ fi.fc.byte pc < 42
    · -- the property instructions: the compiler gives up
      have hr' : r = (0, { preInsn pc i t with failed := true }) := by
        rw [hr, exec_genInsn_prop (by omega) (by omega)]
      have c : y' 22 < y' 24 := by rw [hA.r22, hA.r24, BitVec.lt_def]; simp; omega
      rw [if_neg (not_not_intro c)]
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_cases c2
      · exfalso
        rw [hA.r24, hA.r0, addiw_sub _ 42 (by omega) (by omega) _ (by decide)] at c2
        have : fi.fc.byte pc - 42 < 3 := by omega
        revert c2; generalize fi.fc.byte pc - 42 = m at this
        rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> decide
      sl_step Hc
      unfold jcW
      icases HW with ⟨HG, HX⟩
      ihave ⟨HF, HGk⟩ := gbW_failed $$ HG
      unfold jFailed
      ihave HF := ptsN_mv (b := S + 376#64) (by bv_omega) $$ HF
      sl_step Hc with HF
      all_goals try (simp [updX, hA.r2]; done)
      all_goals try (simp [updX, hA.r2]; bv_omega)
      sl_step Hc
      sl_regs y2 hy2
      ihave HF := ptsN_mv (b := S + 32#64 + 344#64) (by bv_omega) $$ HF
      have hv : BitVec.extractLsb' 0 8 (y' 0 + 1#64) = (if True then (1 : BitVec (8 * 1)) else 0) := by
        rw [hA.r0]; decide
      rw [hv]
      ihave HG := HGk $$ HF
      have hP : JcP x y2 S fp pc (pc + opSize (fi.fc.byte pc) + r.1) :=
        { toJcB := hA.toJcB.clob (by subst hy2; eclobu (fun _ _ => rfl : Clobbers y' y' callerSaved))
          r18 := by subst hy2; simp [updX, hA.r18, hr'] }
      have hif : (if r.2.guards.length = 0 then (&jit_compile+0x364#64 : BitVec 64) else &jit_compile+0x85c#64) =
          &jit_compile+0x364#64 := by rw [hr']; simp [k4]
      rw [← hif]
      iapply jc_post (t := r.2) (nx := pc + opSize (fi.fc.byte pc) + r.1) hP hfc
        (by unfold opSize; omega) hnx' (by rw [g1, hpl]) g4 hd (by rw [f2] at hgr; omega)
        (by rw [g2]; exact hde) hS hpm hfp $$ Hc HR HΦ Hfn [HG HX]
      · rw [hr']; unfold jcW; iframe HG; iapply jcX_of (s := preInsn pc i t) (s' := { preInsn pc i t with failed := true }) rfl rfl rfl; iexact HX
      iintro %y3 %hH HW
      rw [show pc + opSize (fi.fc.byte pc) + r.1 - pc - 1 = opSize (fi.fc.byte pc) + r.1 - 1 by omega]
      unfold jcW
      iapply K $$ %y3 %hH HT H24 HW
    simp only [Decidable.not_not] at hop42'
    have c : ¬ y' 22 < y' 24 := by rw [hA.r22, hA.r24, BitVec.lt_def]; simp; omega
    rw [if_pos c]
    iapply jc_disp (s := preInsn pc i t) (Rf := jS24 S) hA hfc hfb rfl hop42' (by omega) k4
      (by rw [f2]; omega) hS hpm hfp $$ Hc HR HI HΦ Hfn HT H24 HW [K]
    · rw [← hr]
      iintro HT H24 %y2 %hP HW
      iapply jc_post (t := r.2) (nx := pc + opSize (fi.fc.byte pc) + r.1) hP hfc
        (by unfold opSize; omega) hnx' (by rw [g1, hpl]) g4 hd (by rw [f2] at hgr; omega)
        (by rw [g2]; exact hde) hS hpm hfp $$ Hc HR HΦ Hfn HW
      iintro %y3 %hH HW
      rw [show pc + opSize (fi.fc.byte pc) + r.1 - pc - 1 = opSize (fi.fc.byte pc) + r.1 - 1 by omega]
      iapply K $$ %y3 %hH HT H24 HW
    · rw [← hr]
      iintro %hfz %y2 %hR HT H24 HW Kk
      iapply jc_case hR hfc hti hfb hcs hwf hcn (Int.toNat_of_nonneg hd).symm hwk hpc (by omega) rfl hop42' hfz
        hT'.1 hT'.2.2 (by rw [f2]; omega) (by rw [f1]; omega) (by show FixC 0 0 _ _; rw [f1, f2]; exact hw)
        k4 (by rw [k1, hpl]) (by rw [k3]; exact hep) hS hpm hfp $$ Hc HR HI HΦ Hfn HW H24
      iintro H24
      rw [← hr]
      iapply Kk $$ HT H24
end

end JuicySteak.Jit
