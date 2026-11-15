import SafeJIT.Jit.Inv

/-!
# The code of a step of the main loop

What the final code holds in the region compiled by one step of the main loop: the code of
`genInsn` (with guards pointing to the deopt stub and jumps to bytecode pcs patched), followed by
the deopt stub if there are guards.
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image

theorem seg_of_getD {C ws : List W} {n : Nat} (hl : n + ws.length ≤ C.length)
    (h : ∀ k < ws.length, C.getD (n + k) 0 = ws.getD k 0) : Seg C n ws := by
  intro k hk
  have := h k hk
  simp only [List.getD_eq_getElem?_getD] at this
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hk] at this ⊢
  simpa using this

theorem getD_set_of {l : List W} {a k : Nat} {w : W} (hk : k < l.length) :
    (l.set a w).getD k 0 = if a = k then w else l.getD k 0 := by
  split
  · subst_vars; exact getD_set_eq hk
  · exact getD_set_ne ‹_›

theorem getD_app_l {a b : List W} {k : Nat} (h : k < a.length) : (a ++ b).getD k 0 = a.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_r {a b : List W} {k : Nat} (h : a.length ≤ k) :
    (a ++ b).getD k 0 = b.getD (k - a.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem patchAll_exec (gs : List Nat) (i : JIn) (s : JS) :
    let s' := (exec (patchAll gs) i s).2
    s' = { s with buf := s'.buf, failed := s'.failed } ∧ s'.buf.length = s.buf.length ∧
    (∀ k, k ∉ gs → s'.buf.getD k 0 = s.buf.getD k 0) ∧
    (s'.failed = false → s.failed = false ∧ ∀ g ∈ gs, g < s.buf.length →
      patchOk (s.buf.getD g 0) (poff g s.buf.length) = true ∧
      s'.buf.getD g 0 = patchW (s.buf.getD g 0) (poff g s.buf.length)) := by
  induction gs generalizing s with
  | nil => simp [patchAll, exec]
  | cons g gs ih =>
    simp only [patchAll, patchHere, exec_bind, exec_len, exec_patchTo]
    obtain ⟨h0, h1, h2, h3⟩ := ih { s with
      buf := s.buf.set g (patchW (s.buf.getD g 0) (poff g s.buf.length)),
      failed := s.failed || !patchOk (s.buf.getD g 0) (poff g s.buf.length) }
    simp only [List.length_set] at h1 h2 h3
    refine ⟨by rw [h0], h1, fun k hk => ?_, fun hf => ?_⟩
    · rw [h2 k (fun h => hk (List.mem_cons_of_mem _ h))]
      exact getD_set_ne (fun he => hk (he ▸ List.mem_cons_self))
    · obtain ⟨hf1, hf2⟩ := h3 hf
      simp only [Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false] at hf1
      refine ⟨hf1.1, fun k hm hk => ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · refine ⟨hf1.2, ?_⟩
        by_cases hk' : k ∈ gs
        · have := (hf2 k hk' hk).2
          rw [getD_set_eq hk, patchW_idem] at this; exact this
        · rw [h2 k hk', getD_set_eq hk]
      · by_cases he : g = k
        · subst he
          have := hf2 g hm hk
          rw [getD_set_eq hk, patchW_idem, patchOk_patchW] at this
          exact ⟨this.1, this.2⟩
        · have := hf2 k hm hk
          rw [getD_set_ne he] at this
          exact this

/-- **`genStub`** with pending guards: a jump over the stub, `LI T0 pc; LI T1 d`, a jump to the
deopt exit; the guards are patched to the stub. -/
theorem genStub_exec (pc : Nat) (i : JIn) (s : JS) (hg : s.guards ≠ [])
    (hgl : ∀ g ∈ s.guards, g < s.buf.length) (hpc : pc < 2 ^ 32)
    (hd1 : -2 ^ 63 ≤ i.fc.depthAt pc) (hd2 : i.fc.depthAt pc < 2 ^ 63) :
    let s' := (exec (genStub pc) i s).2
    let L := s.buf.length
    let l0 := liCode T0 pc
    let l1 := liCode T1 (i.fc.depthAt pc)
    let n := L + 1 + l0.length + l1.length
    s' = { s with buf := s'.buf, failed := s'.failed } ∧ s'.buf.length = n + 1 ∧
    (∀ k, k ∉ s.guards → k < L → s'.buf.getD k 0 = s.buf.getD k 0) ∧
    (s'.failed = false → s.failed = false ∧
      (∀ g ∈ s.guards, patchOk (s.buf.getD g 0) (poff g (L + 1)) = true ∧
        s'.buf.getD g 0 = patchW (s.buf.getD g 0) (poff g (L + 1))) ∧
      -(2 ^ 20) ≤ poff n s.deoptExit ∧ poff n s.deoptExit < 2 ^ 20 ∧
      Seg s'.buf L (encJ (poff L (n + 1)) ZERO :: l0 ++ l1 ++ [encJ (poff n s.deoptExit) ZERO])) := by
  intro s' L l0 l1 n
  have e : s' = (exec (genStub pc) i s).2 := rfl
  clear_value s'
  simp only [genStub, exec_bind, exec_get, exec_read, exec_ite, jumpFwd, exec_put, exec_len,
    exec_pure, jumpBack, patchHere, exec_patchTo] at e
  rw [if_pos (by simpa using hg)] at e
  simp only [exec_bind, exec_put, exec_len, exec_pure, exec_patchTo, exec_get, exec_read,
    List.length_append, List.length_singleton, Nat.add_sub_cancel] at e
  obtain ⟨h0, h1, h2, h3⟩ := patchAll_exec s.guards i { s with buf := s.buf ++ [encJ 0 ZERO] }
  generalize hP : (exec (patchAll s.guards) i { s with buf := s.buf ++ [encJ 0 ZERO] }).2 = P at e h0 h1 h2 h3
  have e0 := exec_LI (rd := T0) (by decide) pc (by omega) (by omega) i P
  generalize (exec (LI T0 ↑pc) i P) = Q at e e0
  subst e0
  rw [exec_LI (by decide) _ hd1 hd2] at e
  simp only [List.length_append, List.length_singleton] at e h1 h2 h3
  subst e
  clear hP
  generalize P.buf = PB at *
  generalize P.failed = PF at *
  subst h0
  simp only [List.length_append, List.length_singleton, List.length_set]
  simp only [n, l0, l1, L] at *
  generalize liCode T0 ↑pc = l0 at *
  generalize liCode T1 (i.fc.depthAt pc) = l1 at *
  have hLg : s.buf.length ∉ s.guards := fun h => Nat.lt_irrefl _ (hgl _ h)
  have hPL : PB.getD s.buf.length 0 = encJ 0 ZERO := by
    rw [h2 _ hLg, getD_app_r (Nat.le_refl _)]; simp
  have hPk : ∀ k < s.buf.length, k ∉ s.guards → PB.getD k 0 = s.buf.getD k 0 := fun k hk hg =>
    by rw [h2 _ hg, getD_app_l hk]
  generalize hm : PB.length + l0.length + l1.length = m
  have hXm : (PB ++ l0 ++ l1 ++ [encJ 0 ZERO]).getD m 0 = encJ 0 ZERO := by
    rw [getD_app_r (by simp; omega)]; simp only [List.length_append, hm, Nat.sub_self]; rfl
  rw [hXm, patchW_encJ _ _ (by decide)]
  generalize hY : (PB ++ l0 ++ l1 ++ [encJ 0 ZERO]).set m (encJ (poff m s.deoptExit) ZERO) = Y
  have hYl : Y.length = m + 1 := by rw [← hY]; simp; omega
  have hY' : ∀ k, k < m → Y.getD k 0 = (PB ++ l0 ++ l1).getD k 0 := fun k hk => by
    rw [← hY, getD_set_of (by simp; omega), if_neg (by omega), getD_app_l (by simp; omega)]
  have hYL : Y.getD s.buf.length 0 = encJ 0 ZERO := by
    rw [hY' _ (by omega), List.append_assoc, getD_app_l (by omega), hPL]
  rw [hYL, patchW_encJ _ _ (by decide)]
  have hYe : Y = PB ++ (l0 ++ l1 ++ [encJ (poff m s.deoptExit) ZERO]) := by
    rw [← hY, List.append_assoc, List.append_assoc, List.set_append_right _ _ (by omega),
      List.set_append_right _ _ (by omega), List.set_append_right _ _ (by omega)]
    rw [show m - PB.length - l0.length - l1.length = 0 by omega]; simp
  have hm' : m = s.buf.length + 1 + l0.length + l1.length := by omega
  subst hm'
  clear hY hY' hYL
  subst hYe
  refine ⟨trivial, by omega, fun k hg hk => ?_, fun hf => ?_⟩
  · rw [getD_set_ne (by omega), getD_app_l (by omega), hPk k hk hg]
  simp only [Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false, patchOk_encJ,
    decide_eq_true_eq] at hf
  obtain ⟨⟨hPF, ho1⟩, -⟩ := hf
  obtain ⟨hs, hgs⟩ := h3 hPF
  refine ⟨hs, fun g hg => ?_, ho1.1, ho1.2, ?_⟩
  · have hgL := hgl g hg
    obtain ⟨hg1, hg2⟩ := hgs g hg (by omega)
    rw [getD_app_l hgL] at hg1 hg2
    rw [getD_set_ne (by omega), getD_app_l (by omega)]
    exact ⟨hg1, hg2⟩
  · apply seg_of_getD (by simp; omega)
    intro k hk
    rcases k with _ | k
    · rw [show s.buf.length + 0 = s.buf.length from rfl, getD_set_eq (by simp; omega)]; rfl
    · rw [getD_set_ne (by omega), getD_app_r (by omega), show s.buf.length + (k + 1) - PB.length = k by omega]
      rfl

theorem RegsOk.upd {ε : JEnv} {x : Nat → BitVec 64} {ls : List (BitVec 64)} (h : RegsOk ε x ls) {j : Nat} (hj : j ∈ callerSaved)
    (v : BitVec 64) : RegsOk ε (updX x j v) ls := by
  have hj' : j ≠ 0 ∧ j ≠ SP ∧ j ≠ S1 ∧ j ≠ S2 ∧ j ≠ S3 ∧ j ≠ S4 ∧ j ≠ S5 ∧ j ≠ S6 ∧ j ≠ S7 := by
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false] at hj
    simp only [SP, S1, S2, S3, S4, S5, S6, S7]; omega
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hl⟩ := h
  refine ⟨by rw [updX_ne _ _ _ _ (Ne.symm hj'.1), h0], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k hk _ _ => ?_,
    hl.agree fun k hk => updX_ne _ _ _ _ (by rintro rfl; exact hk hj)⟩ <;>
    (try rw [updX_ne _ _ _ _ (by omega)]) <;> try assumption
  rw [updX_ne _ _ _ _ (by rintro rfl; exact hk hj)]; exact h9 k hk ‹_› ‹_›

theorem depthAt_lt (m : FnCode) (pc : Nat) : m.depthAt pc < 2 ^ 15 := by
  unfold FnCode.depthAt; split
  · have := BitVec.toInt_lt (x := m.depth.getD pc 0); simpa using this
  · decide

theorem extract_ofInt (n : Nat) (h : n < 2 ^ 32) :
    (BitVec.ofInt 64 (n : Int)).extractLsb' 0 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  rw [show ((n : Int) % (2 ^ 64 : Nat)).toNat = n by omega]

section
variable [G : EngineGS] [HG : HeapGS]

theorem jCtx_code {ε : JEnv} {Φ : Byte → IP} : jCtx ε Φ ⊢ codeAt ε.B (compile ε.i).buf := by
  unfold jCtx; iintro ⟨-, Hc, -⟩; iexact Hc

theorem jCtx_pure {ε : JEnv} {Φ : Byte → IP} :
    jCtx ε Φ ⊢ ⌜(compile ε.i).failed = false ∧ ε.i.fc = ε.fi.fc ∧ ε.fi.fc.CodeWF ∧
      ε.fi.fc.TgtWF ε.fi.tgts ∧ ε.i.tgts = ε.fi.tgts⌝ := by
  unfold jCtx; iintro ⟨%hc, -, Hp, -⟩
  ihave %hfn := objAt_fn $$ Hp
  ipureintro; exact ⟨hc.1, hc.2.1, hfn.1, hfn.2.2.2.2.2.2.2, hc.2.2.2.1⟩

/-- **The deopt stub** `LI T0 pc; LI T1 d; j deoptExit` deoptimizes at `pc`. -/
theorem wp_stub {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)}
    {pc q : Nat} (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hpc : pc < ε.i.fc.len)
    (hd : ε.i.fc.depthAt pc = st.length) (hls : ls.length = ε.i.fc.nlocals)
    (hC : Seg (compile ε.i).buf q (liCode T0 pc ++ liCode T1 (ε.i.fc.depthAt pc) ++
      [encJ (poff (q + (liCode T0 pc).length + (liCode T1 (ε.i.fc.depthAt pc)).length)
        (proCode ε.i).length) ZERO]))
    (ho1 : -(2 ^ 20) ≤ poff (q + (liCode T0 pc).length + (liCode T1 (ε.i.fc.depthAt pc)).length)
        (proCode ε.i).length)
    (ho2 : poff (q + (liCode T0 pc).length + (liCode T1 (ε.i.fc.depthAt pc)).length)
        (proCode ε.i).length < 2 ^ 20) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls st -∗ WP (AExpr.run ⟨ipc ε.B q, x, f⟩) {{ Φ }} := by
  iintro #Hj R
  ihave #Hc := jCtx_code $$ Hj
  ihave %hp := jCtx_pure $$ Hj
  obtain ⟨-, hfc, hwf, -⟩ := hp
  have hlen : ε.i.fc.len ≤ 65535 := hfc ▸ hwf.2.1
  have hst : (st.length : Int) < 2 ^ 15 := hd ▸ depthAt_lt _ _
  rw [Seg.append, Seg.append] at hC
  obtain ⟨⟨h0, h1⟩, h2⟩ := hC
  iapply (wp_li (show T0 < 32 by decide) (by decide) pc (by omega) (by omega) h0 hr.1) $$ Hc
  inext
  iapply (wp_li (show T1 < 32 by decide) (by decide) _ (by omega) (by omega) h1
    (by rw [updX_ne _ _ _ _ (by decide)]; exact hr.1)) $$ Hc
  inext
  have h2' : (compile ε.i).buf[q + (liCode T0 pc).length + (liCode T1 (ε.i.fc.depthAt pc)).length]? =
      some (jalInstr (rg 0) (poff (q + (liCode T0 pc).length + (liCode T1 (ε.i.fc.depthAt pc)).length)
        (proCode ε.i).length)).encode := by
    have := (Seg.cons.1 h2).1
    rw [encJ_eq _ (by decide), List.length_append, ← Nat.add_assoc] at this
    exact this
  iapply (wp_jit_j h2' ho1 ho2) $$ Hc
  inext
  iapply (wp_exit (ls := ls) (st := st) (pc := pc) ((hr.upd (by decide) _).upd (by decide) _) hf
    (hfc ▸ hpc) (hfc ▸ hd) (hfc ▸ hls) ?_ ?_) $$ Hj R
  · rw [updX_ne _ _ _ _ (by decide), updX_same _ _ _ (by decide)]; exact extract_ofInt pc (by omega)
  · rw [updX_same _ _ _ (by decide), hd]; exact extract_ofInt _ (by omega)

end

end SafeJIT.Jit