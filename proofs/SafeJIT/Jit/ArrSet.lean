import SafeJIT.Jit.ArrElem

/-!
# JIT code for `SET_ELEM`
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def seG (k : Int) (t : Nat) : JM Unit := callHelper H_SET_ELEM >>= fun _ => storeStack A0 k t
def seL (k : Int) (t : Nat) : JM Unit := SD A2 T0 0 >>= fun _ => storeStack A2 k t
def seT (k : Int) (t : Nat) : JM Unit := arrIdx >>= fun _ => seL k t
def seI (ka ki : Int) (t : Nat) : JM Unit := guardInt A1 ki >>= fun _ => seT ka t
def seA (ka ki : Int) (t : Nat) : JM Unit := guardArray A0 ka >>= fun _ => seI ka ki t

theorem exec_SE {pc : Nat} {d : Int} {i : JIn} {s : JS} (hfb : fbAt i pc ≠ 0) :
    exec (genInsn pc Sep.Op.SET_ELEM d) i s = (0, (exec (genSetElem pc d) i s).2) := by
  simp_all +decide [genInsn, exec_bind, exec_read, exec_map]

theorem exec_genSetElem {pc k : Nat} {d : Int} {i : JIn} {s : JS} (hd : d = (k : Int) + 3)
    (hn : i.fc.nlocals + k + 3 < 2 ^ 59) :
    exec (genSetElem pc d) i s = exec (if strategy i pc = S_ARRAY
        then seA k ((k : Int) + 1) (s.stype.getD (k + 2) 0) else seG k (s.stype.getD (k + 2) 0)) i
      { s with buf := s.buf ++ ldxCode A0 S1 (((i.fc.nlocals : Int) + k) * 8) ++
          ldxCode A1 S1 (((i.fc.nlocals : Int) + ((k : Int) + 1)) * 8) ++
          ldxCode A2 S1 (((i.fc.nlocals : Int) + ((k : Int) + 2)) * 8) } := by
  subst hd
  have e1 : (k : Int) + 3 - 3 = k := by omega
  have e2 : (k : Int) + 3 - 2 = (k : Int) + 1 := by omega
  have e3 : (k : Int) + 3 - 1 = (k : Int) + 2 := by omega
  have e4 : ((k : Int) + 2).toNat = k + 2 := by omega
  simp only [genSetElem, exec_bind, exec_read, e1, e2, e3, loadStack_exec, stypeAt, exec_get, e4,
    exec_LDX (show A0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + k) * 8) (by omega) (by omega),
    exec_LDX (show A1 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + ((k : Int) + 1)) * 8)
      (by omega) (by omega),
    exec_LDX (show A2 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + ((k : Int) + 2)) * 8)
      (by omega) (by omega)]
  by_cases h : strategy i pc = S_ARRAY
  · simp [h, seA, seI, seT, seL, arrIdx, aiD, exec_bind, exec_pure]
  · simp [h, seG, exec_bind, exec_pure]

section
open Std.Do
theorem seG_spec (k : Int) (t : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ seG k t ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold seG; mvcgen
theorem seL_spec (k : Int) (t : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ seL k t ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold seL; mvcgen
theorem seT_spec (k : Int) (t : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ seT k t ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ :=
  @jm_bind_spec _ _ arrIdx (seL k t) arrIdx_spec (seL_spec k t) σ
theorem seI_spec (ka ki : Int) (t : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ seI ka ki t ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ :=
  @jm_bind_spec _ _ (guardInt A1 ki) (seT ka t) (fun σ => guardInt_spec A1 ki σ) (seT_spec ka t) σ
theorem seA_spec (ka ki : Int) (t : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ seA ka ki t ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ :=
  @jm_bind_spec _ _ (guardArray A0 ka) (seI ka ki t) (fun σ => guardArray_spec A0 ka σ) (seI_spec ka ki t) σ
theorem sd_spec (rs b : Nat) (o : Int) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ SD rs b o ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen
end

theorem seI_ext (ka ki : Int) (t : Nat) (i : JIn) {s : JS} (h : StW s) : Ext s (exec (seI ka ki t) i s).2 :=
  ext_exec (seI_spec ka ki t) i h
theorem seT_ext (k : Int) (t : Nat) (i : JIn) {s : JS} (h : StW s) : Ext s (exec (seT k t) i s).2 :=
  ext_exec (seT_spec k t) i h
theorem seL_ext (k : Int) (t : Nat) (i : JIn) {s : JS} (h : StW s) : Ext s (exec (seL k t) i s).2 :=
  ext_exec (seL_spec k t) i h
theorem sd_ext (rs b : Nat) (o : Int) (i : JIn) {s : JS} (h : StW s) : Ext s (exec (SD rs b o) i s).2 :=
  ext_exec (sd_spec rs b o) i h
theorem seA_ext (ka ki : Int) (t : Nat) (i : JIn) {s : JS} (h : StW s) : Ext s (exec (seA ka ki t) i s).2 :=
  ext_exec (seA_spec ka ki t) i h
theorem seG_ext (k : Int) (t : Nat) (i : JIn) {s : JS} (h : StW s) : Ext s (exec (seG k t) i s).2 :=
  ext_exec (seG_spec k t) i h
theorem seL_cf {k : Int} {t : Nat} {i : JIn} {q : Nat} {s : JS} (hs : StW s) (hc : CF i q s (exec (seL k t) i s).2) :
    CF i q s (exec (SD A2 T0 0) i s).2 ∧
      CF i q (exec (SD A2 T0 0) i s).2 (exec (storeStack A2 k t) i (exec (SD A2 T0 0) i s).2).2 := by
  unfold seL at hc
  exact CF.bindK (sd_spec A2 T0 0) (fun σ => storeStack_spec A2 k t σ) hs hc

theorem ty_SD (a b : Nat) (c : Int) (i : JIn) (s : JS) :
    (exec (SD a b c) i s).2.stype = s.stype ∧
    (exec (SD a b c) i s).2.ssrc = s.ssrc ∧ (exec (SD a b c) i s).2.ltype = s.ltype := by
  simp [SD, exec_put]

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

/-- Load the operands `a`, `b`, `c` (stack slots `k`, `k + 1`, `k + 2`) into `A0`, `A1`, `A2`. -/
theorem wp_ld3 {n : Nat} {a b c : BitVec 64} (hr : RegsOk ε x ls)
    (hls : ls.length = ε.i.fc.nlocals) (hN : ls.length + st.length + 3 < 2 ^ 59)
    (hC : Seg (compile ε.i).buf n (ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) ++
      ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + (st.length + 1)) * 8) ++
      ldxCode A2 S1 (((ε.i.fc.nlocals : Int) + (st.length + 2)) * 8))) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls (st ++ [a, b, c]) -∗
      ▷ (∀ x', ⌜RegsOk ε x' ls ∧ x' A0 = a ∧ x' A1 = b ∧ x' A2 = c⌝ -∗
        jRes ε Φ ls (st ++ [a, b, c]) -∗ □ valOk a -∗ □ valOk b -∗ □ valOk c -∗
        WP (AExpr.run ⟨ipc ε.B (n + (ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)).length +
          (ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + (st.length + 1)) * 8)).length +
          (ldxCode A2 S1 (((ε.i.fc.nlocals : Int) + (st.length + 2)) * 8)).length), x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B n, x, f⟩) {{ Φ }} := by
  iintro #Hj R K
  obtain ⟨c12, c3⟩ := Seg.append.1 hC
  obtain ⟨c1, c2⟩ := Seg.append.1 c12
  rw [List.length_append, ← Nat.add_assoc] at c3
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨-, -, haE, -⟩ := hp
  have hja : ε.i.fc.nlocals + st.length < (ls ++ (st ++ [a, b, c])).length := by simp; omega
  have hjb : ε.i.fc.nlocals + (st.length + 1) < (ls ++ (st ++ [a, b, c])).length := by simp; omega
  have hjc : ε.i.fc.nlocals + (st.length + 2) < (ls ++ (st ++ [a, b, c])).length := by simp; omega
  have hva : (ls ++ (st ++ [a, b, c]))[ε.i.fc.nlocals + st.length] = a := by
    rw [List.getElem_append_right (by omega)]; simp [hls]
  have hvb : (ls ++ (st ++ [a, b, c]))[ε.i.fc.nlocals + (st.length + 1)] = b := by
    rw [List.getElem_append_right (by omega)]; simp [hls]
  have hvc : (ls ++ (st ++ [a, b, c]))[ε.i.fc.nlocals + (st.length + 2)] = c := by
    rw [List.getElem_append_right (by omega)]; simp [hls]
  iapply (wp_ldF (ls := ls) (st := st ++ [a, b, c]) (j := ε.i.fc.nlocals + st.length) (show A0 < 32 by decide)
    c1 hr (by push_cast; rfl) hja (by omega)) $$ Hj R
  rw [hva]
  iintro !> R #Ha
  have hr2 := (hr.scr S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)).upd (j := A0) (by decide) a
  iapply (wp_ldF (ls := ls) (st := st ++ [a, b, c]) (j := ε.i.fc.nlocals + (st.length + 1)) (show A1 < 32 by decide)
    c2 hr2 (by push_cast; rfl) hjb (by omega)) $$ Hj R
  rw [hvb]
  iintro !> R #Hb
  have hr3 := (hr2.scr S1 (((ε.i.fc.nlocals : Int) + (st.length + 1)) * 8)).upd (j := A1) (by decide) b
  iapply (wp_ldF (ls := ls) (st := st ++ [a, b, c]) (j := ε.i.fc.nlocals + (st.length + 2)) (show A2 < 32 by decide)
    c3 hr3 (by push_cast; rfl) hjc (by omega)) $$ Hj R
  rw [hvc]
  iintro !> R #Hc
  iapply K $$ %_ %⟨(hr3.scr _ _).upd (by decide) _, ?_, ?_, ?_⟩ R Ha Hb Hc
  all_goals (simp only [updX, scr, A0, A1, A2, S1, T6]; repeat' split) <;> simp_all

omit G HG in
theorem seW_le : seW ε.nj ≤ jeW - 14 + vcW ε.nj (ε.d + 1) := by
  unfold vcW vcR; omega

/-- `rt_set_elem(a0, a1, a2)`, which returns `a2`. -/
theorem wp_setElemH (hr : RegsOk ε x ls) (hls : ls.length = ε.i.fc.nlocals) (hs : StW s) (hc : CF ε.i q s (exec (callHelper H_SET_ELEM) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ □ valOk (x A0) -∗ □ valOk (x A1) -∗ □ valOk (x A2) -∗ jRes ε Φ ls st -∗
      ▷ (∀ x' f', ⌜RegsOk ε x' ls ∧ FKeep f f' ∧ x' A0 = x A2⌝ -∗ □ valOk (x' A0) -∗ jRes ε Φ ls st -∗
        WP (AExpr.run ⟨ipc ε.B (exec (callHelper H_SET_ELEM) ε.i s).2.buf.length, x', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj #Ha #Hb #Hc R K
  iapply (wp_rtCall (Q := iprop(□ valOk (x A0) ∗ □ valOk (x A1) ∗ □ valOk (x A2))) (P := fun r => r = x A2)
    (show H_SET_ELEM < 11 by decide) seW_le
    (fun y g h0 h3 h16 hsl h10 h11 h12 hnj => by
      iintro #HC #HΦ ⟨#Ha, #Hb, #Hc⟩ Hl HW HJ K
      rw [show helperFn H_SET_ELEM = &rt_set_elem#64 by decide]
      iapply (rt_set_elem_spec (pm := ε.pm) (f := g) h0 h3 h16 hsl hnj) $$ HC HΦ [] [] [] Hl HW HJ
      · rw [h10, show x 10 = x A0 from rfl]; imodintro; iexact Ha
      · rw [h11, show x 11 = x A1 from rfl]; imodintro; iexact Hb
      · rw [h12, show x 12 = x A2 from rfl]; imodintro; iexact Hc
      iintro %x' %f' %⟨hcl, hfk, he⟩ Hl HW HJ
      have he' : x' 10 = x A2 := by rw [he, h12]; rfl
      iapply K $$ %x' %f' %⟨hcl, hfk⟩ [] %he' Hl HW HJ
      rw [he']; imodintro; iexact Hc)
    hr hls hs hc) $$ Hj [] R K
  isplitl []; · iexact Ha
  isplitl []; · iexact Hb
  iexact Hc

/-- The generic path of `SET_ELEM` after loading the operands into `A0`, `A1`, `A2`. -/
theorem wp_seG {a b v : BitVec 64} {t : Nat} (hr : RegsOk ε x ls) (hva : x A0 = a) (hvb : x A1 = b) (hvv : x A2 = v)
    (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals) (hms : st.length + 3 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (seG (st.length : Int) t) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (seG (st.length : Int) t) ε.i s).2 (st.length + 1) -∗ □ valOk a -∗ □ valOk b -∗
      □ valOk v -∗ □ tyV t v -∗ tyOk s ls (st ++ [a, b, v]) -∗ jRes ε Φ ls (st ++ [a, b, v]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  unfold seG at hc ⊢
  iintro #Hj K #Ha #Hb #Hv #Htv #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  obtain ⟨c2, c3⟩ := CF.bind (f := fun _ => storeStack A0 (st.length : Int) t)
    (fun σ => callHelper_spec _ σ) (fun σ => storeStack_spec _ _ _ σ) hs hc
  have s2w := (ext_exec (fun σ => callHelper_spec H_SET_ELEM σ) ε.i hs).sw
  obtain ⟨e1, e2, e3⟩ := callHelper_types H_SET_ELEM ε.i s
  simp only [exec_bind] at c3 ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (callHelper H_SET_ELEM) ε.i s).2 = s2 := ⟨_, rfl⟩
  rw [hs2] at c3 s2w e1 e2 e3
  rw [exec_storeStack (show A0 < 32 by decide) _ _ (by omega) (by omega)] at c3 ⊢
  have hC2 := CF.app' s2w (ws := sdxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) (by simp) (by rfl) (by rfl) c3
  iapply (wp_setElemH (x := x) (ls := ls) (st := st ++ [a, b, v]) hr hls hs c2) $$ Hj [] [] [] R
  · rw [hva]; iexact Ha
  · rw [hvb]; iexact Hb
  · rw [hvv]; iexact Hv
  iintro !> %x' %f' %⟨hr', hfk, hx'⟩ #Hr R
  rw [hvv] at hx'
  rw [hs2]
  rw [show st ++ [a, b, v] = ((st ++ [a]) ++ [b]) ++ [v] by simp] at *
  ihave R := jRes_pop $$ R
  ihave R := jRes_pop $$ R
  iapply (wp_stF (ls := ls) (st := st ++ [a]) (j := ε.i.fc.nlocals + st.length) (show A0 < 32 by decide)
    (by decide) hC2 hr' (by push_cast; rfl) (by simp; omega) (by omega) (ls' := ls) (st' := st ++ [x' A0])
    ⟨by rw [← hls, List.set_append_right _ _ (by omega)]; simp, rfl⟩) $$ Hj R Hr
  iintro !> R
  unfold KF
  simp only [List.length_append]
  iapply K $$ %_ %(f') %ls %(st ++ [x' A0]) %⟨hr'.scr _ _, hf.trans hfk, hls, by simp⟩ [] R HV
  iapply (tyOk_pushT (s := s2) (t := t) (by simp) (by simp) (by simp))
  isplit
  · iapply (tyOk_congr e1 e2 e3)
    iapply tyOk_pop
    iapply tyOk_pop
    iapply tyOk_pop $$ Ht
  · rw [hx']; iexact Htv

/-- The `S_ARRAY` path of `SET_ELEM` after loading the operands into `A0`, `A1`, `A2`. -/
theorem wp_seA {a b v : BitVec 64} {t : Nat} (hr : RegsOk ε x ls) (hva : x A0 = a) (hvv : x A2 = v)
    (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals) (hms : st.length + 3 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (seA (st.length : Int) ((st.length : Int) + 1) t) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KD ε Φ q (exec (seA (st.length : Int) ((st.length : Int) + 1) t) ε.i s).2 ls (st ++ [a, b, v]) -∗
      KF ε Φ (exec (seA (st.length : Int) ((st.length : Int) + 1) t) ε.i s).2 (st.length + 1) -∗ □ valOk a -∗
      □ valOk v -∗ □ tyV t v -∗ tyOk s ls (st ++ [a, b, v]) -∗ jRes ε Φ ls (st ++ [a, b, v]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  unfold seA at hc ⊢
  rw [show st ++ [a, b, v] = ((st ++ [a]) ++ [b]) ++ [v] by simp]
  iintro #Hj D K #Ha #Hv #Htv #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  ihave #Hc := jCtx_code $$ Hj
  obtain ⟨c0, c1⟩ := CF.bindK (fun σ => guardArray_spec A0 (st.length : Int) σ) (seI_spec _ _ t) hs hc
  have s1 := (gA_ext (st.length : Int) ε.i hs).sw
  have hg1 := seI_ext (st.length : Int) ((st.length : Int) + 1) t ε.i s1
  simp only [exec_bind] at hg1 ⊢
  generalize hS1 : (exec (guardArray A0 (st.length : Int)) ε.i s).2 = SA at s1 c1 hg1 ⊢
  unfold seI at c1 hg1 ⊢
  obtain ⟨c1, c2⟩ := CF.bindK (fun σ => guardInt_spec A1 ((st.length : Int) + 1) σ) (seT_spec _ t) s1 c1
  have s2 := (gI_ext ((st.length : Int) + 1) ε.i s1).sw
  have hg2 := seT_ext (st.length : Int) t ε.i s2
  have ir := guardInt_int A1 (st.length + 1) ε.i SA
  push_cast at ir
  simp only [exec_bind] at hg1 ⊢
  generalize hS2 : (exec (guardInt A1 ((st.length : Int) + 1)) ε.i SA).2 = SB at s2 c2 hg1 hg2 ir ⊢
  unfold seT at c2 hg1 hg2 ⊢
  obtain ⟨c2, c3⟩ := CF.bindK arrIdx_spec (seL_spec _ t) s2 c2
  have s3 := (arrIdx_ext ε.i s2).sw
  have hg3 := seL_ext (st.length : Int) t ε.i s3
  obtain ⟨t1, t2, t3⟩ := arrIdx_types ε.i SB
  simp only [exec_bind] at hg1 hg2 ⊢
  generalize hS3 : (exec arrIdx ε.i SB).2 = SC at s3 c3 hg1 hg2 hg3 t1 t2 t3 ⊢
  obtain ⟨c3, c4⟩ := seL_cf s3 c3
  unfold seL at hg1 hg2 hg3 ⊢
  have s4 := (sd_ext A2 T0 0 ε.i s3).sw
  obtain ⟨u1, u2, u3⟩ := ty_SD A2 T0 0 ε.i SC
  simp only [exec_bind] at hg1 hg2 hg3 ⊢
  generalize hS4 : (exec (SD A2 T0 0) ε.i SC).2 = SD at s4 c4 hg1 hg2 hg3 u1 u2 u3 ⊢
  rw [exec_storeStack (show A2 < 32 by decide) _ _ (by omega) (by omega)] at c4 hg1 hg2 hg3 ⊢
  -- guardArray
  ihave #Hty : □ tyV (s.stype.getD ((st.length : Int)).toNat 0) (x A0) $$ [Ht]
  · rw [Int.toNat_natCast, hva]; imodintro; iapply (tyOk_getS (by simp)) $$ Ht
  ihave ⟨HW, HclW⟩ := jRes_world $$ R
  iapply (wp_guardArray (x := x) (f := f) (r := A0) (k := st.length) (by decide) (by decide) (by decide)
    (by decide) (by decide) hr hs c0) $$ Hc [] Hty HW
  · rw [hva]; iexact Ha
  rw [hS1]
  isplit
  · iintro %x' %⟨hr', hg⟩ HW
    ihave R := HclW $$ HW
    unfold KD
    iapply D $$ %(hg1.guards_ne hg) %x' %f %⟨hr', hf⟩ R
  iintro %x1 %⟨hr1, hx1, hx1o⟩ #Hav HW
  ihave R := HclW $$ HW
  ihave #Ht1 : tyOk SA ls st $$ [Ht Hav]
  · rw [← hS1]; iapply tyOk_guardArray; isplitl []
    · iapply tyOk_pop; iapply tyOk_pop $$ Ht
    rw [hva]; iexact Hav
  -- guardInt
  iapply (wp_guardInt (x := x1) (f := f) (r := A1) (k := (st.length : Int) + 1) (by decide) (by decide) s1 c1) $$ Hc
  rw [hS2]
  iintro !>
  isplit
  · iintro %hg
    unfold KD
    iapply D $$ %(hg2.guards_ne hg) %_ %f %⟨hr1.upd (by decide) _, hf⟩ R
  generalize hx2 : updX (if SA.stype.getD ((st.length : Int) + 1).toNat 0 = AT_INT then x1
    else updX x1 T0 (x1 A1 >>> BitVec.ofInt 6 (48 : Int))) A1
      ((x1 A1).extractLsb' 0 32 |>.signExtend 64) = x2
  have hx2 : ∀ j, j ≠ T0 → j ≠ A1 → x2 j = x1 j := fun j h1 h2 => by
    rw [← hx2, updX_ne _ _ _ _ h2]; split
    · rfl
    · rw [updX_ne _ _ _ _ h1]
  have hr2 : RegsOk ε x2 ls := hr1.agree (fun j hj => hx2 j (ne_T0A1 hj).1 (ne_T0A1 hj).2)
  have hx2A0 : x2 A0 = x A0 &&& ptrMask := by rw [hx2 A0 (by decide) (by decide), hx1]
  have hx2A2 : x2 A2 = v := by
    rw [hx2 A2 (by decide) (by decide), hx1o A2 (by decide) (by decide) (by decide), hvv]
  -- the array
  unfold arrV
  icases Hav with ⟨%htg, #Hob⟩
  ihave %hal := objAt_pure $$ Hob
  ihave ⟨HW, Hcl⟩ := jRes_world $$ R
  ihave ⟨%vs, Hraw, Hvs, Hcl2⟩ := rtWorld_arr $$ Hob HW
  unfold arrRaw
  icases Hraw with ⟨%acap, %dd, %rest, %hac, Hl, Hacap, Hpad, Hd, Hdm⟩
  iapply (wp_arrIdx (x := x2) (p := x A0 &&& ptrMask) (dd := dd) (n := vs.length) (by omega) hx2A0 hal s2 c2)
    $$ Hc Hl Hd
  rw [hS3]
  iintro Hl Hd
  isplit
  · iintro %y %⟨hg, hy⟩
    ihave HW := Hcl2 $$ [Hl Hacap Hpad Hd Hdm Hvs]
    · unfold arrBody arrRaw; iexists vs; iframe Hvs; iexists acap, dd, rest; iframe; ipureintro; exact hac
    ihave R := Hcl $$ HW
    unfold KD
    iapply D $$ %(hg3.guards_ne hg) %y %f %⟨hr2.agree (fun j hj => hy j (ne_T0A1 hj).1 (ne_T0A1 hj).2), hf⟩ R
  iintro %y %j %⟨hj, hyT, hy⟩
  have hry : RegsOk ε y ls := hr2.agree (fun j hj => hy j (ne_T0A1 hj).1 (ne_T0A1 hj).2)
  have hyA2 : y A2 = v := by rw [hy A2 (by decide) (by decide), hx2A2]
  ihave ⟨%hdm, Hdh, Hdp, Hdb⟩ := (show mblock dd (8 * acap) (wordsBytes vs ++ rest) ⊢
    iprop(⌜dd.toNat % 16 = 0 ∧ 16 ≤ dd.toNat ∧ dd.toNat + 8 * acap < 2 ^ 64 ∧
      (wordsBytes vs ++ rest).length = 8 * acap⌝ ∗
      ptsN (dd - 16) (.own 1) rwPerm 8 (BitVec.ofNat 64 (8 * acap)) ∗
      mpad dd (8 * acap) ∗ bytesAt dd rwPerm (wordsBytes vs ++ rest)) from .rfl) $$ Hdm
  have hl' : (wordsBytes (vs.set j v) ++ rest).length = 8 * acap := by
    have := hdm.2.2.2
    simp only [List.length_append, wordsBytes_length, List.length_set] at this ⊢; exact this
  ihave ⟨Hel, Hset⟩ := arr_set vs rest j dd hj $$ Hdb
  have hadd : (dd + BitVec.ofNat 64 (8 * j)).toNat = dd.toNat + 8 * j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  iapply (wp_SD (x := y) (rd := A2) (base := T0) (off := 0) (ad := dd + BitVec.ofNat 64 (8 * j))
    (by decide) (by decide) s3 c3 (by rw [hyT]; simp) (by rw [hadd]; omega) rfl rfl) $$ Hc Hel
  rw [hS4]
  iintro !> Hel
  rw [hyA2]
  ihave Hdb := Hset $$ %v Hel
  ihave HW := Hcl2 $$ [Hl Hacap Hpad Hd Hdh Hdp Hdb Hvs]
  · unfold arrBody arrRaw; iexists vs.set j v
    isplitl [Hl Hacap Hpad Hd Hdh Hdp Hdb]
    · iexists acap, dd, rest
      rw [List.length_set]
      isplitr; · ipureintro; exact hac
      iframe; unfold mblock; iframe; ipureintro; exact ⟨hdm.1, hdm.2.1, hdm.2.2.1, hl'⟩
    iapply valOks_set vs j v hj
    isplitl [Hvs]; · iexact Hvs
    iexact Hv
  ihave R := Hcl $$ HW
  ihave R := jRes_pop $$ R
  ihave R := jRes_pop $$ R
  have hC := CF.app' s4 (ws := sdxCode A2 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) (by simp) (by rfl) (by rfl) c4
  iapply (wp_stF (ls := ls) (st := st ++ [a]) (j := ε.i.fc.nlocals + st.length) (show A2 < 32 by decide)
    (by decide) hC hry (by push_cast; rfl) (by simp; omega) (by omega) (ls' := ls)
    (st' := st ++ [y A2])
    ⟨by rw [← hls, List.set_append_right _ _ (by omega)]; simp, rfl⟩) $$ Hj R []
  · imodintro; rw [hyA2]; iexact Hv
  iintro !> R
  unfold KF
  simp only [List.length_append]
  iapply K $$ %_ %f %ls %(st ++ [_]) %⟨hry.scr _ _, hf, hls, by simp⟩ [] R HV
  iapply (tyOk_pushT (s := SD) (t := t) (by simp) (by simp) (by simp))
  isplit
  · iapply (tyOk_congr u1 u2 u3)
    iapply (tyOk_congr t1 t2 t3)
    iapply (tyOk_int ir) $$ Ht1
  · rw [hyA2]; iexact Htv

/-- `SET_ELEM`, whatever the strategy. -/
theorem wp_SE {pc : Nat} {a b v : BitVec 64} (hfb : fbAt ε.i pc ≠ 0)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 3 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc Sep.Op.SET_ELEM (st ++ [a, b, v]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KD ε Φ q (exec (genInsn pc Sep.Op.SET_ELEM (st ++ [a, b, v]).length) ε.i s).2 ls (st ++ [a, b, v]) -∗
      KF ε Φ (exec (genInsn pc Sep.Op.SET_ELEM (st ++ [a, b, v]).length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls (st ++ [a, b, v]) -∗ jRes ε Φ ls (st ++ [a, b, v]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj D K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  ihave #Htv : □ tyV (s.stype.getD (st.length + 2) 0) v $$ [Ht]
  · imodintro; iapply (tyOk_getS (by simp)) $$ Ht
  have e := exec_genSetElem (i := ε.i) (s := s) (k := st.length) (d := (st ++ [a, b, v]).length) (pc := pc)
    (by simp) (by omega)
  rw [exec_SE hfb, e] at hc ⊢
  simp only [List.append_assoc] at hc ⊢
  generalize hP : ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) ++
    (ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + ((st.length : Int) + 1)) * 8) ++
    ldxCode A2 S1 (((ε.i.fc.nlocals : Int) + ((st.length : Int) + 2)) * 8)) = P at hc ⊢
  have hs1 : StW { s with buf := s.buf ++ P } := StW.app hs (by simp) rfl rfl
  have hl : ({ s with buf := s.buf ++ P } : JS).buf.length =
      s.buf.length + (ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)).length +
        (ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + (st.length + 1)) * 8)).length +
        (ldxCode A2 S1 (((ε.i.fc.nlocals : Int) + (st.length + 2)) * 8)).length := by
    subst hP; simp; omega
  by_cases hA : strategy ε.i pc = S_ARRAY
  · simp only [if_pos hA] at hc ⊢
    obtain ⟨c0, c1⟩ := CF.split (by simp) (seA_ext _ _ _ ε.i hs1) hc
    have hC := CF.app hs rfl c0
    subst hP
    iapply (wp_ld3 (a := a) (b := b) (c := v) hr hls (by omega) (by simpa [List.append_assoc] using hC)) $$ Hj R
    iintro !> %x' %⟨hr', hxa, -, hxv⟩ R #Ha #Hb #Hv
    rw [← hl]
    iapply (wp_seA hr' hxa hxv hf hls hms hs1 c1) $$ Hj D K Ha Hv Htv [] R HV
    iapply (tyOk_congr (s := s) (by rfl) (by rfl) (by rfl))
    iexact Ht
  · simp only [if_neg hA] at hc ⊢
    obtain ⟨c0, c1⟩ := CF.split (by simp) (seG_ext _ _ ε.i hs1) hc
    have hC := CF.app hs rfl c0
    subst hP
    iapply (wp_ld3 (a := a) (b := b) (c := v) hr hls (by omega) (by simpa [List.append_assoc] using hC)) $$ Hj R
    iintro !> %x' %⟨hr', hxa, hxb, hxv⟩ R #Ha #Hb #Hv
    rw [← hl]
    iapply (wp_seG hr' hxa hxb hxv hf hls hms hs1 c1) $$ Hj K Ha Hb Hv Htv [] R HV
    iapply (tyOk_congr (s := s) (by rfl) (by rfl) (by rfl))
    iexact Ht

end

end SafeJIT.Jit
