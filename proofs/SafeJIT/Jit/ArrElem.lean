import SafeJIT.Jit.ArrOps

/-!
# JIT code for `GET_ELEM` and `SET_ELEM`

With the `S_ARRAY` strategy: guards, a bounds check and an inline access; otherwise calls of the
runtime.
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## The element address -/

def aiD : JM Unit := LD T0 A0 AR_DATA >>= fun _ => SLLI A1 A1 3 >>= fun _ => ADD T0 T0 A1

/-- The bounds check and the address of element `A1` of the array `A0` (untagged), into `T0`. -/
def arrIdx : JM Unit :=
  LWU T0 A0 AR_LEN >>= fun _ => SLLI A1 A1 32 >>= fun _ => SRLI A1 A1 32 >>= fun _ =>
    deoptIf BGEU A1 T0 >>= fun _ => aiD

section
open Std.Do
theorem aiD_spec (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ aiD ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold aiD; mvcgen
theorem ai_p0 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ LWU T0 A0 AR_LEN ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by mvcgen
theorem ai_p1 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ SLLI A1 A1 32 ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by mvcgen
theorem ai_p2 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ SRLI A1 A1 32 ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by mvcgen
theorem ai_p3 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ deoptIf BGEU A1 T0 ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by mvcgen
theorem ai_p4 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ LD T0 A0 AR_DATA ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by mvcgen
theorem ai_p5 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ SLLI A1 A1 3 ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by mvcgen
theorem ai_p6 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ ADD T0 T0 A1 ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by mvcgen
theorem ai_q5 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ (SLLI A1 A1 3 >>= fun _ => ADD T0 T0 A1) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ :=
    fun σ => by mvcgen
theorem ai_q3 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ (deoptIf BGEU A1 T0 >>= fun _ => aiD) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ :=
    fun σ => by unfold aiD; mvcgen
theorem ai_q2 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ (SRLI A1 A1 32 >>= fun _ => deoptIf BGEU A1 T0 >>= fun _ => aiD)
      ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by unfold aiD; mvcgen
theorem ai_q1 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ (SLLI A1 A1 32 >>= fun _ => SRLI A1 A1 32 >>= fun _ =>
      deoptIf BGEU A1 T0 >>= fun _ => aiD) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by unfold aiD; mvcgen
theorem arrIdx_spec (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ arrIdx ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold arrIdx aiD; mvcgen
end

theorem lo32_lt (y : BitVec 64) : (y <<< BitVec.ofInt 6 (32:Int) >>> BitVec.ofInt 6 (32:Int)).toNat < 2^32 := by
  rw [show BitVec.ofInt 6 (32:Int) = 32#6 by decide]
  simp only [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]
  simp
  omega

theorem shl3_ofNat (u : BitVec 64) : u <<< BitVec.ofInt 6 (3:Int) = BitVec.ofNat 64 (8 * u.toNat) := by
  rw [show BitVec.ofInt 6 (3:Int) = 3#6 by decide]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

section
variable [G : EngineGS]
variable {i : JIn} {q : Nat} {s : JS} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP}

theorem wp_arrIdx {p dd : Addr} {n : Nat} (hn : n < 2 ^ 28) (hp : x A0 = p)
    (hal : p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat < 2 ^ 38) (hs : StW s) (hc : CF i q s (exec arrIdx i s).2) :
    ⊢ codeAt B (compile i).buf -∗ ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 dd -∗
      (ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗ ptsN (p + 16#64) (.own 1) rwPerm 8 dd -∗
        ((∀ y, ⌜(exec arrIdx i s).2.guards ≠ [] ∧ ∀ r, r ≠ T0 → r ≠ A1 → y r = x r⌝ -∗
            WP (AExpr.run ⟨ipc B q, y, f⟩) {{ Φ }}) ∧
         (∀ y (j : Nat), ⌜j < n ∧ y T0 = dd + BitVec.ofNat 64 (8 * j) ∧ ∀ r, r ≠ T0 → r ≠ A1 → y r = x r⌝ -∗
            WP (AExpr.run ⟨ipc B (exec arrIdx i s).2.buf.length, y, f⟩) {{ Φ }}))) -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) {{ Φ }} := by
  unfold arrIdx at hc ⊢
  obtain ⟨c0, c1⟩ := CF.bindK ai_p0 ai_q1 hs hc
  have s1 := (ext_exec ai_p0 i hs).sw
  obtain ⟨c1, c2⟩ := CF.bindK ai_p1 ai_q2 s1 c1
  have s2 := (ext_exec ai_p1 i s1).sw
  obtain ⟨c2, c3⟩ := CF.bindK ai_p2 ai_q3 s2 c2
  have s3 := (ext_exec ai_p2 i s2).sw
  obtain ⟨c3, c4⟩ := CF.bindK ai_p3 aiD_spec s3 c3
  have s4 := (ext_exec ai_p3 i s3).sw
  have hgd := ext_exec aiD_spec i s4
  unfold aiD at c4 hgd
  obtain ⟨c4, c5⟩ := CF.bindK ai_p4 ai_q5 s4 c4
  have s5 := (ext_exec ai_p4 i s4).sw
  obtain ⟨c5, c6⟩ := CF.bindK ai_p5 ai_p6 s5 c5
  have s6 := (ext_exec ai_p5 i s5).sw
  simp only [aiD, exec_bind] at hgd ⊢
  iintro #Hc Hl Hd K
  have h4 : (p + 4#64).toNat % 4 = 0 := by
    obtain ⟨h1, -, h3⟩ := hal; rw [show (p + 4#64).toNat = p.toNat + 4 by bv_omega]; omega
  have h16 : (p + 16#64).toNat % 8 = 0 := by
    obtain ⟨h1, -, h3⟩ := hal; rw [show (p + 16#64).toNat = p.toNat + 16 by bv_omega]; omega
  iapply (wp_LWU (x := x) (rd := T0) (base := A0) (off := AR_LEN) (ad := p + 4#64) (by decide) (by decide)
    hs c0 (by rw [hp]; rfl) h4 rfl) $$ Hc Hl
  iintro !> Hl
  iapply (wp_SLLI (by decide) (by decide) (by decide) s1 c1) $$ Hc
  iintro !>
  iapply (wp_SRLI (by decide) (by decide) (by decide) s2 c2) $$ Hc
  iintro !>
  iapply (wp_deoptIf (show A1 < 32 by decide) (show T0 < 32 by decide) (by unfold BrF3; decide) s3 c3) $$ Hc
  iintro !>
  simp (disch := decide) only [updX_same, updX_ne, updX_updX_same]
  generalize hL : (BitVec.ofNat 32 n).setWidth 64 = L
  generalize hu : x A1 <<< BitVec.ofInt 6 (32 : Int) >>> BitVec.ofInt 6 (32 : Int) = u
  have hLn : L.toNat = n := by
    rw [← hL]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hu32 : u.toNat < 2 ^ 32 := by rw [← hu]; exact lo32_lt _
  rw [show brCond BGEU u L = !decide (u < L) from rfl]
  split
  · rename_i hb
    ispecialize K $$ Hl Hd
    icases K with ⟨K, -⟩
    iapply K
    ipureintro
    refine ⟨Ext.guards_ne hgd (deoptIf_guards' c3), fun r h1 h2 => ?_⟩
    simp [updX, h1, h2]
  · rename_i hb
    have hlt : u.toNat < n := by
      rw [← hLn]; simp at hb; bv_omega
    iapply (wp_LD (x := updX (updX x T0 L) A1 u) (rd := T0) (base := A0) (off := AR_DATA) (ad := p + 16#64)
      (by decide) (by decide) s4 c4 (by simp (disch := decide) only [updX_ne]; rw [hp]; rfl) h16 rfl) $$ Hc Hd
    iintro !> Hd
    iapply (wp_SLLI (by decide) (by decide) (by decide) s5 c5) $$ Hc
    iintro !>
    iapply (wp_ADD (by decide) (by decide) (by decide) s6 c6) $$ Hc
    iintro !>
    ispecialize K $$ Hl Hd
    icases K with ⟨-, K⟩
    iapply K
    ipureintro
    refine ⟨hlt, ?_, fun r h1 h2 => ?_⟩
    · simp (disch := decide) only [updX_same, updX_ne]
      rw [shl3_ofNat]
    · simp [updX, h1, h2]

end

theorem RegsOk.agree {ε : JEnv} {x y : Nat → BitVec 64} {ls : List (BitVec 64)} (h : RegsOk ε x ls)
    (hy : ∀ j, j ∉ callerSaved → y j = x j) : RegsOk ε y ls := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hl⟩ := h
  refine ⟨by rw [hy 0 (by decide), h0], by rw [hy SP (by decide), h1], by rw [hy S1 (by decide), h2],
    by rw [hy S2 (by decide), h3], by rw [hy S3 (by decide), h4], by rw [hy S4 (by decide), h5],
    by rw [hy S5 (by decide), h6], by rw [hy S6 (by decide), h7], by rw [hy S7 (by decide), h8],
    fun k hk h2 h3 => by rw [hy k hk]; exact h9 k hk h2 h3, hl.agree hy⟩

theorem ne_T0A1 {j : Nat} (h : j ∉ callerSaved) : j ≠ T0 ∧ j ≠ A1 :=
  ⟨fun e => h (e ▸ by decide), fun e => h (e ▸ by decide)⟩

/-! ## `GET_ELEM` -/

def geG (k : Int) : JM Unit := callHelper H_GET_ELEM >>= fun _ => storeStack A0 k AT_UNKNOWN
def geL (k : Int) : JM Unit := LD A3 T0 0 >>= fun _ => storeStack A3 k AT_UNKNOWN
def geT (k : Int) : JM Unit := arrIdx >>= fun _ => geL k
def geI (ka ki : Int) : JM Unit := guardInt A1 ki >>= fun _ => geT ka
def geA (ka ki : Int) : JM Unit := guardArray A0 ka >>= fun _ => geI ka ki

theorem exec_GE {pc : Nat} {d : Int} {i : JIn} {s : JS} (hfb : fbAt i pc ≠ 0) :
    exec (genInsn pc Sep.Op.GET_ELEM d) i s = (0, (exec (genGetElem pc d) i s).2) := by
  simp_all +decide [genInsn, exec_bind, exec_read, exec_map]

theorem exec_genGetElem {pc k : Nat} {d : Int} {i : JIn} {s : JS} (hd : d = (k : Int) + 2)
    (hn : i.fc.nlocals + k + 2 < 2 ^ 59) :
    exec (genGetElem pc d) i s = exec (if strategy i pc = S_ARRAY then geA k ((k : Int) + 1) else geG k) i
      { s with buf := s.buf ++ ldxCode A0 S1 (((i.fc.nlocals : Int) + k) * 8) ++
          ldxCode A1 S1 (((i.fc.nlocals : Int) + ((k : Int) + 1)) * 8) } := by
  subst hd
  have e1 : (k : Int) + 2 - 2 = k := by omega
  have e2 : (k : Int) + 2 - 1 = (k : Int) + 1 := by omega
  simp only [genGetElem, exec_bind, exec_read, e1, e2, loadStack_exec,
    exec_LDX (show A0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + k) * 8) (by omega) (by omega),
    exec_LDX (show A1 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + ((k : Int) + 1)) * 8)
      (by omega) (by omega)]
  by_cases h : strategy i pc = S_ARRAY
  · simp [h, geA, geI, geT, geL, arrIdx, aiD, exec_bind]
  · simp [h, geG, exec_bind]

section
open Std.Do
theorem geG_spec (k : Int) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ geG k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold geG; mvcgen
theorem geL_spec (k : Int) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ geL k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold geL; mvcgen
theorem geT_spec (k : Int) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ geT k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ :=
  @jm_bind_spec _ _ arrIdx (geL k) arrIdx_spec (geL_spec k) σ
theorem geI_spec (ka ki : Int) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ geI ka ki ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ :=
  @jm_bind_spec _ _ (guardInt A1 ki) (geT ka) (fun σ => guardInt_spec A1 ki σ) (geT_spec ka) σ
theorem geA_spec (ka ki : Int) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ geA ka ki ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ :=
  @jm_bind_spec _ _ (guardArray A0 ka) (geI ka ki) (fun σ => guardArray_spec A0 ka σ) (geI_spec ka ki) σ
theorem ld_spec (rd b : Nat) (o : Int) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ LD rd b o ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen
end

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

omit G HG in
theorem geW_le : geW ε.nj ≤ jeW - 14 + vcW ε.nj (ε.d + 1) := by
  unfold vcW vcR; omega

/-- `rt_get_elem(a0, a1)`. -/
theorem wp_getElemH (hr : RegsOk ε x ls) (hls : ls.length = ε.i.fc.nlocals) (hs : StW s) (hc : CF ε.i q s (exec (callHelper H_GET_ELEM) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ □ valOk (x A0) -∗ □ valOk (x A1) -∗ jRes ε Φ ls st -∗
      ▷ (∀ x' f', ⌜RegsOk ε x' ls ∧ FKeep f f' ∧ True⌝ -∗ □ valOk (x' A0) -∗ jRes ε Φ ls st -∗
        WP (AExpr.run ⟨ipc ε.B (exec (callHelper H_GET_ELEM) ε.i s).2.buf.length, x', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj #Ha #Hb R K
  iapply (wp_rtCall (Q := iprop(□ valOk (x A0) ∗ □ valOk (x A1))) (P := fun _ => True)
    (show H_GET_ELEM < 11 by decide) geW_le
    (fun y g h0 h3 h16 hsl h10 h11 _ hnj => by
      iintro #HC #HΦ ⟨#Ha, #Hb⟩ Hl HW HJ K
      rw [show helperFn H_GET_ELEM = &rt_get_elem#64 by decide]
      iapply (rt_get_elem_spec (pm := ε.pm) (f := g) h0 h3 h16 hsl hnj) $$ HC HΦ [] [] Hl HW HJ
      · rw [h10, show x 10 = x A0 from rfl]; imodintro; iexact Ha
      · rw [h11, show x 11 = x A1 from rfl]; imodintro; iexact Hb
      iintro %x' %f' %hcl #Hv Hl HW HJ
      iapply K $$ %x' %f' %hcl Hv %trivial Hl HW HJ)
    hr hls hs hc) $$ Hj [] R K
  isplitl []
  · iexact Ha
  · iexact Hb

/-- The generic path of `GET_ELEM` after loading the operands into `A0`, `A1`. -/
theorem wp_geG {a b : BitVec 64} (hr : RegsOk ε x ls) (hva : x A0 = a) (hvb : x A1 = b) (hf : FKeep ε.f0 f)
    (hls : ls.length = ε.i.fc.nlocals) (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (geG (st.length : Int)) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (geG (st.length : Int)) ε.i s).2 (st.length + 1) -∗ □ valOk a -∗ □ valOk b -∗
      tyOk s ls (st ++ [a, b]) -∗ jRes ε Φ ls (st ++ [a, b]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  unfold geG at hc ⊢
  iintro #Hj K #Ha #Hb #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  obtain ⟨c2, c3⟩ := CF.bind (f := fun _ => storeStack A0 (st.length : Int) AT_UNKNOWN)
    (fun σ => callHelper_spec _ σ) (fun σ => storeStack_spec _ _ _ σ) hs hc
  have s2w := (ext_exec (fun σ => callHelper_spec H_GET_ELEM σ) ε.i hs).sw
  obtain ⟨e1, e2, e3⟩ := callHelper_types H_GET_ELEM ε.i s
  simp only [exec_bind] at c3 ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (callHelper H_GET_ELEM) ε.i s).2 = s2 := ⟨_, rfl⟩
  rw [hs2] at c3 s2w e1 e2 e3
  rw [exec_storeStack (show A0 < 32 by decide) _ _ (by omega) (by omega)] at c3 ⊢
  have hC2 := CF.app' s2w (ws := sdxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) (by simp) (by rfl) (by rfl) c3
  iapply (wp_getElemH (x := x) (ls := ls) (st := st ++ [a, b]) hr hls hs c2) $$ Hj [] [] R
  · rw [hva]; iexact Ha
  · rw [hvb]; iexact Hb
  iintro !> %x' %f' %⟨hr', hfk, -⟩ #Hr R
  rw [hs2]
  rw [show st ++ [a, b] = (st ++ [a]) ++ [b] by simp] at *
  ihave R := jRes_pop $$ R
  iapply (wp_stF (ls := ls) (st := st ++ [a]) (j := ε.i.fc.nlocals + st.length) (show A0 < 32 by decide)
    (by decide) hC2 hr' (by push_cast; rfl) (by simp; omega) (by omega) (ls' := ls) (st' := st ++ [x' A0])
    ⟨by rw [← hls, List.set_append_right _ _ (by omega)]; simp, rfl⟩) $$ Hj R Hr
  iintro !> R
  unfold KF
  simp only [List.length_append]
  iapply K $$ %_ %(f') %ls %(st ++ [x' A0]) %⟨hr'.scr _ _, hf.trans hfk, hls, by simp⟩ [] R HV
  iapply (tyOk_pushT (s := s2) (t := AT_UNKNOWN) (by simp) (by simp) (by simp))
  isplit
  · iapply (tyOk_congr e1 e2 e3)
    iapply tyOk_pop
    iapply tyOk_pop $$ Ht
  · iapply (tyV_triv (by decide) (fun h => absurd h (by decide)))

end

theorem geI_ext (ka ki : Int) (i : JIn) {s : JS} (h : StW s) : Ext s (exec (geI ka ki) i s).2 :=
  ext_exec (geI_spec ka ki) i h
theorem geT_ext (k : Int) (i : JIn) {s : JS} (h : StW s) : Ext s (exec (geT k) i s).2 := ext_exec (geT_spec k) i h
theorem geL_ext (k : Int) (i : JIn) {s : JS} (h : StW s) : Ext s (exec (geL k) i s).2 := ext_exec (geL_spec k) i h
theorem gA_ext (k : Int) (i : JIn) {s : JS} (h : StW s) : Ext s (exec (guardArray A0 k) i s).2 :=
  ext_exec (fun σ => guardArray_spec A0 k σ) i h
theorem gI_ext (k : Int) (i : JIn) {s : JS} (h : StW s) : Ext s (exec (guardInt A1 k) i s).2 :=
  ext_exec (fun σ => guardInt_spec A1 k σ) i h
theorem ld_ext (rd b : Nat) (o : Int) (i : JIn) {s : JS} (h : StW s) : Ext s (exec (LD rd b o) i s).2 :=
  ext_exec (ld_spec rd b o) i h
theorem arrIdx_ext (i : JIn) {s : JS} (h : StW s) : Ext s (exec arrIdx i s).2 := ext_exec arrIdx_spec i h

theorem geL_cf {k : Int} {i : JIn} {q : Nat} {s : JS} (hs : StW s) (hc : CF i q s (exec (geL k) i s).2) :
    CF i q s (exec (LD A3 T0 0) i s).2 ∧
      CF i q (exec (LD A3 T0 0) i s).2 (exec (storeStack A3 k AT_UNKNOWN) i (exec (LD A3 T0 0) i s).2).2 := by
  unfold geL at hc
  exact CF.bindK (ld_spec A3 T0 0) (fun σ => storeStack_spec A3 k AT_UNKNOWN σ) hs hc

theorem arrIdx_types (i : JIn) (s : JS) :
    (exec arrIdx i s).2.stype = s.stype ∧ (exec arrIdx i s).2.ssrc = s.ssrc ∧ (exec arrIdx i s).2.ltype = s.ltype := by
  simp [arrIdx, aiD, exec_bind, LWU, SLLI, SRLI, LD, ADD, exec_put, (deoptIf_types _ _ _ _ _).1,
    (deoptIf_types _ _ _ _ _).2.1, (deoptIf_types _ _ _ _ _).2.2]

theorem ty_LD (a b : Nat) (c : Int) (i : JIn) (s : JS) :
    (exec (LD a b c) i s).2.stype = s.stype ∧
    (exec (LD a b c) i s).2.ssrc = s.ssrc ∧ (exec (LD a b c) i s).2.ltype = s.ltype := by
  simp [LD, exec_put]

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

/-- The `S_ARRAY` path of `GET_ELEM` after loading the operands into `A0`, `A1`. -/
theorem wp_geA {a b : BitVec 64} (hr : RegsOk ε x ls) (hva : x A0 = a) (hf : FKeep ε.f0 f)
    (hls : ls.length = ε.i.fc.nlocals) (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (geA (st.length : Int) ((st.length : Int) + 1)) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KD ε Φ q (exec (geA (st.length : Int) ((st.length : Int) + 1)) ε.i s).2 ls (st ++ [a, b]) -∗
      KF ε Φ (exec (geA (st.length : Int) ((st.length : Int) + 1)) ε.i s).2 (st.length + 1) -∗ □ valOk a -∗
      tyOk s ls (st ++ [a, b]) -∗ jRes ε Φ ls (st ++ [a, b]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  unfold geA at hc ⊢
  rw [show st ++ [a, b] = (st ++ [a]) ++ [b] by simp]
  iintro #Hj D K #Ha #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  ihave #Hc := jCtx_code $$ Hj
  obtain ⟨c0, c1⟩ := CF.bindK (fun σ => guardArray_spec A0 (st.length : Int) σ) (geI_spec _ _) hs hc
  have s1 := (gA_ext (st.length : Int) ε.i hs).sw
  have hg1 := geI_ext (st.length : Int) ((st.length : Int) + 1) ε.i s1
  simp only [exec_bind] at hg1 ⊢
  generalize hS1 : (exec (guardArray A0 (st.length : Int)) ε.i s).2 = SA at s1 c1 hg1 ⊢
  unfold geI at c1 hg1 ⊢
  obtain ⟨c1, c2⟩ := CF.bindK (fun σ => guardInt_spec A1 ((st.length : Int) + 1) σ) (geT_spec _) s1 c1
  have s2 := (gI_ext ((st.length : Int) + 1) ε.i s1).sw
  have hg2 := geT_ext (st.length : Int) ε.i s2
  have ir := guardInt_int A1 (st.length + 1) ε.i SA
  push_cast at ir
  simp only [exec_bind] at hg1 ⊢
  generalize hS2 : (exec (guardInt A1 ((st.length : Int) + 1)) ε.i SA).2 = SB at s2 c2 hg1 hg2 ir ⊢
  unfold geT at c2 hg1 hg2 ⊢
  obtain ⟨c2, c3⟩ := CF.bindK arrIdx_spec (geL_spec _) s2 c2
  have s3 := (arrIdx_ext ε.i s2).sw
  have hg3 := geL_ext (st.length : Int) ε.i s3
  obtain ⟨t1, t2, t3⟩ := arrIdx_types ε.i SB
  simp only [exec_bind] at hg1 hg2 ⊢
  generalize hS3 : (exec arrIdx ε.i SB).2 = SC at s3 c3 hg1 hg2 hg3 t1 t2 t3 ⊢
  obtain ⟨c3, c4⟩ := geL_cf s3 c3
  unfold geL at hg1 hg2 hg3 ⊢
  have s4 := (ld_ext A3 T0 0 ε.i s3).sw
  obtain ⟨u1, u2, u3⟩ := ty_LD A3 T0 0 ε.i SC
  simp only [exec_bind] at hg1 hg2 hg3 ⊢
  generalize hS4 : (exec (LD A3 T0 0) ε.i SC).2 = SD at s4 c4 hg1 hg2 hg3 u1 u2 u3 ⊢
  rw [exec_storeStack (show A3 < 32 by decide) _ _ (by omega) (by omega)] at c4 hg1 hg2 hg3 ⊢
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
    · iapply tyOk_pop $$ Ht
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
  ihave ⟨%hdm, Hdh, Hdp, Hdb⟩ := (show mblock dd (8 * acap) (wordsBytes vs ++ rest) ⊢
    iprop(⌜dd.toNat % 16 = 0 ∧ 16 ≤ dd.toNat ∧ dd.toNat + 8 * acap < 2 ^ 64 ∧
      (wordsBytes vs ++ rest).length = 8 * acap⌝ ∗
      ptsN (dd - 16) (.own 1) rwPerm 8 (BitVec.ofNat 64 (8 * acap)) ∗
      mpad dd (8 * acap) ∗ bytesAt dd rwPerm (wordsBytes vs ++ rest)) from .rfl) $$ Hdm
  ihave ⟨Hv, Hdb⟩ := arr_elem vs rest j dd hj $$ Hdb
  ihave #Hvi := (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hj)) $$ Hvs
  have hadd : (dd + BitVec.ofNat 64 (8 * j)).toNat = dd.toNat + 8 * j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  iapply (wp_LD (x := y) (rd := A3) (base := T0) (off := 0) (ad := dd + BitVec.ofNat 64 (8 * j))
    (by decide) (by decide) s3 c3 (by rw [hyT]; simp) (by rw [hadd]; omega) rfl) $$ Hc Hv
  rw [hS4]
  iintro !> Hv
  ihave Hdb := Hdb $$ Hv
  ihave HW := Hcl2 $$ [Hl Hacap Hpad Hd Hdh Hdp Hdb Hvs]
  · unfold arrBody arrRaw; iexists vs; iframe Hvs; iexists acap, dd, rest
    isplitr; · ipureintro; exact hac
    iframe; unfold mblock; iframe; ipureintro; exact hdm
  ihave R := Hcl $$ HW
  ihave R := jRes_pop $$ R
  have hC := CF.app' s4 (ws := sdxCode A3 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) (by simp) (by rfl) (by rfl) c4
  have hr4 : RegsOk ε (updX y A3 vs[j]) ls := hry.upd (by decide) _
  have hv4 : updX y A3 vs[j] A3 = vs[j] := by simp [updX, A3]
  iapply (wp_stF (ls := ls) (st := st ++ [a]) (j := ε.i.fc.nlocals + st.length) (show A3 < 32 by decide)
    (by decide) hC hr4 (by push_cast; rfl) (by simp; omega) (by omega) (ls' := ls)
    (st' := st ++ [updX y A3 vs[j] A3])
    ⟨by rw [← hls, List.set_append_right _ _ (by omega)]; simp, rfl⟩) $$ Hj R []
  · imodintro; rw [hv4]; iexact Hvi
  iintro !> R
  unfold KF
  simp only [List.length_append]
  iapply K $$ %_ %f %ls %(st ++ [_]) %⟨hr4.scr _ _, hf, hls, by simp⟩ [] R HV
  iapply (tyOk_pushT (s := SD) (t := AT_UNKNOWN) (by simp) (by simp) (by simp))
  isplit
  · iapply (tyOk_congr u1 u2 u3)
    iapply (tyOk_congr t1 t2 t3)
    iapply (tyOk_int ir) $$ Ht1
  · iapply (tyV_triv (by decide) (fun h => absurd h (by decide)))

end

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

omit G HG in
theorem geA_ext (ka ki : Int) (i : JIn) {s : JS} (h : StW s) : Ext s (exec (geA ka ki) i s).2 :=
  ext_exec (geA_spec ka ki) i h

omit G HG in
theorem geG_ext (k : Int) (i : JIn) {s : JS} (h : StW s) : Ext s (exec (geG k) i s).2 :=
  ext_exec (geG_spec k) i h

/-- `GET_ELEM`, whatever the strategy. -/
theorem wp_GE {pc : Nat} {a b : BitVec 64} (hfb : fbAt ε.i pc ≠ 0)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc Sep.Op.GET_ELEM (st ++ [a, b]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KD ε Φ q (exec (genInsn pc Sep.Op.GET_ELEM (st ++ [a, b]).length) ε.i s).2 ls (st ++ [a, b]) -∗
      KF ε Φ (exec (genInsn pc Sep.Op.GET_ELEM (st ++ [a, b]).length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls (st ++ [a, b]) -∗ jRes ε Φ ls (st ++ [a, b]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj D K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have e := exec_genGetElem (i := ε.i) (s := s) (k := st.length) (d := (st ++ [a, b]).length) (pc := pc)
    (by simp) (by omega)
  rw [exec_GE hfb, e] at hc ⊢
  simp only [List.append_assoc] at hc ⊢
  generalize hP : ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) ++
    ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + ((st.length : Int) + 1)) * 8) = P at hc ⊢
  have hs1 : StW { s with buf := s.buf ++ P } := StW.app hs (by simp) rfl rfl
  have hl : ({ s with buf := s.buf ++ P } : JS).buf.length =
      s.buf.length + (ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)).length +
        (ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + (st.length + 1)) * 8)).length := by
    subst hP; simp; omega
  by_cases hA : strategy ε.i pc = S_ARRAY
  · simp only [if_pos hA] at hc ⊢
    obtain ⟨c0, c1⟩ := CF.split (by simp) (geA_ext _ _ ε.i hs1) hc
    have hC := CF.app hs rfl c0
    subst hP
    iapply (wp_ld2 (a := a) (b := b) hr hls (by omega) hC) $$ Hj R
    iintro !> %x' %⟨hr', hxa, -⟩ R #Ha #Hb
    rw [← hl]
    iapply (wp_geA hr' hxa hf hls hms hs1 c1) $$ Hj D K Ha [] R HV
    iapply (tyOk_congr (s := s) (by rfl) (by rfl) (by rfl))
    iexact Ht
  · simp only [if_neg hA] at hc ⊢
    obtain ⟨c0, c1⟩ := CF.split (by simp) (geG_ext _ ε.i hs1) hc
    have hC := CF.app hs rfl c0
    subst hP
    iapply (wp_ld2 (a := a) (b := b) hr hls (by omega) hC) $$ Hj R
    iintro !> %x' %⟨hr', hxa, hxb⟩ R #Ha #Hb
    rw [← hl]
    iapply (wp_geG hr' hxa hxb hf hls hms hs1 c1) $$ Hj K Ha Hb [] R HV
    iapply (tyOk_congr (s := s) (by rfl) (by rfl) (by rfl))
    iexact Ht

end

end SafeJIT.Jit
