import SafeJIT.RV.Jit.GInsnTop

/-! # `gen_stub`: the deopt stub shared by the guards of an instruction -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem gPatchAll_cons (g : Nat) (gs : List Nat) (i : JIn) (t : JS) :
    exec (patchAll (g :: gs)) i t = exec (patchAll gs) i (exec (patchTo g t.buf.length) i t).2 := by
  simp only [patchAll, exec_bind, exec_patchHere]

theorem gPatchTo_same (a b : Nat) (i : JIn) (t : JS) :
    let t' := (exec (patchTo a b) i t).2
    t'.buf.length = t.buf.length ∧ t'.guards = t.guards ∧ t'.pcMap = t.pcMap ∧
      t'.deoptExit = t.deoptExit ∧ t'.epilogue = t.epilogue := by
  simp [exec_patchTo]

theorem gPatchAll_same (gs : List Nat) (i : JIn) : ∀ t : JS,
    let t' := (exec (patchAll gs) i t).2
    t'.buf.length = t.buf.length ∧ t'.guards = t.guards ∧ t'.pcMap = t.pcMap ∧
      t'.deoptExit = t.deoptExit ∧ t'.epilogue = t.epilogue := by
  induction gs with
  | nil => intro t; simp [patchAll]
  | cons g gs ih =>
    intro t
    rw [gPatchAll_cons]
    obtain ⟨a1, a2, a3, a4, a5⟩ := ih (exec (patchTo g t.buf.length) i t).2
    obtain ⟨b1, b2, b3, b4, b5⟩ := gPatchTo_same g t.buf.length i t
    exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5⟩

theorem gHalfsBytes_split (hs : List (BitVec 16)) (k : Nat) (h : k < hs.length) :
    halfsBytes hs = halfsBytes (hs.take k) ++ bytesOf 2 hs[k] ++ halfsBytes (hs.drop (k + 1)) := by
  have e := List.take_append_drop k hs
  rw [List.drop_eq_getElem_cons h] at e
  conv => lhs; rw [← e]
  simp only [halfsBytes, List.flatMap_append, List.flatMap_cons, List.append_assoc]

theorem gHalfsBytes_length (hs : List (BitVec 16)) : (halfsBytes hs).length = 2 * hs.length := by
  induction hs with
  | nil => rfl
  | cons h t ih =>
    simp only [halfsBytes, List.flatMap_cons, List.length_append, bytesOf_length] at *
    rw [ih]; simp; omega

theorem sext16_ofInt (v : BitVec 16) : BitVec.signExtend 64 v = BitVec.ofInt 64 v.toInt := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt]
  have := BitVec.toInt_lt (x := v); have := BitVec.le_toInt (x := v)
  simp at *
  rw [Int.bmod_eq_of_le] <;> omega

theorem gShl1 {p : Nat} (h : p < 2 ^ 62) : BitVec.ofNat 64 p <<< 1#6 = BitVec.ofNat 64 (2 * p) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft]
  simp [Nat.shiftLeft_eq]
  rw [Nat.mul_comm]

theorem gAddiw_m1 {n : Nat} (h : n + 1 < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (n + 1) + 18446744073709551615#64)) =
      BitVec.ofNat 64 n := by
  have e : BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
    rw [show ∀ v : BitVec 64, v + 18446744073709551615#64 = v - 1#64 from fun v => by bv_decide,
      BitVec.ofNat_add, BitVec.add_sub_cancel]
  have e2 : BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e, e2, sext_ofNat (by omega)]

theorem gAddiw_p1 {n : Nat} (h : n + 1 < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n + 1#64)) = BitVec.ofNat 64 (n + 1) := by
  have e : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
    apply BitVec.eq_of_toNat_eq; simp
  have hv : BitVec.ofNat 64 (n + 1) < 2147483648#64 := by
    rw [BitVec.lt_def]; simp; omega
  rw [e]; generalize BitVec.ofNat 64 (n + 1) = v at hv ⊢; bv_decide

/-- The state of `gen_stub` after the patch loop. -/
def stS1 (i : JIn) (s : JS) : JS :=
  (exec (patchAll s.guards) i { s with buf := s.buf ++ [encJ 0 ZERO] }).2

/-- The number of slots the stub materializes. -/
def stC (pc : Nat) (i : JIn) (s : JS) : Nat := min (i.fc.depthAt pc - s.spb).toNat NPOOL

/-- The state of `gen_stub` after the materialize loop. -/
def stSm (pc : Nat) (i : JIn) (s : JS) : JS :=
  { stS1 i s with
    buf := (stS1 i s).buf ++ stubW i.fc.nlocals (stS1 i s).spb (stS1 i s).spk (stS1 i s).spa (stS1 i s).spb
      (stC pc i (stS1 i s)) }

/-- The state of `gen_stub` after the two `LI`s. -/
def stS2 (pc : Nat) (i : JIn) (s : JS) : JS :=
  (exec (LI T1 (i.fc.depthAt pc)) i (exec (LI T0 (pc : Int)) i (stSm pc i s)).2).2

/-- The state of `gen_stub` after the jump back to the deopt exit. -/
def stS3 (pc : Nat) (i : JIn) (s : JS) : JS :=
  (exec (patchTo (stS2 pc i s).buf.length (stS2 pc i s).deoptExit) i
    { stS2 pc i s with buf := (stS2 pc i s).buf ++ [encJ 0 ZERO] }).2

theorem stS1_v (i : JIn) (s : JS) :
    (stS1 i s).spb = s.spb ∧ (stS1 i s).spk = s.spk ∧ (stS1 i s).spa = s.spa := by
  have h0 := (patchAll_exec s.guards i { s with buf := s.buf ++ [encJ 0 ZERO] }).1
  unfold stS1; rw [h0]; exact ⟨rfl, rfl, rfl⟩

theorem exec_genStub (pc : Nat) (i : JIn) (s : JS) (hg : s.guards ≠ []) (hnl : i.fc.nlocals < 2 ^ 20) :
    exec (genStub pc) i s = exec (patchTo s.buf.length (stS3 pc i s).buf.length) i (stS3 pc i s) := by
  have : s.guards.length ≠ 0 := by simpa using hg
  have hv := stS1_v i s
  have hdl := depthAt_lt i.fc pc
  simp only [genStub, exec_bind, exec_get, exec_read, exec_jumpFwd, exec_jumpBack, exec_patchHere,
    ne_eq, this, not_false_eq_true, if_true, exec_put, List.length_append, List.length_cons, List.length_nil,
    Nat.add_sub_cancel]
  have e1 : (exec (patchAll s.guards) i { s with buf := s.buf ++ [encJ 0 ZERO] }).2 = stS1 i s := rfl
  rw [e1, exec_stubN i _ _ (fun h => by simp only [NPOOL] at h ⊢; rw [hv.1] at h ⊢; omega)]
  rfl

/-- The registers `gen_stub`'s patch loop may change. -/
def stubL : List Nat := [1, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 28, 29, 30, 31]


theorem stub_val (v : BitVec 16) {b : Nat} (hb : b < 2 ^ 20) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 v) - BitVec.extractLsb' 0 32 (BitVec.ofNat 64 b)) =
      BitVec.ofInt 64 (v.toInt - b) := by
  have h1 : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 v) - BitVec.extractLsb' 0 32 (BitVec.ofNat 64 b)) =
      BitVec.signExtend 64 v - BitVec.ofNat 64 b := by
    have hB : BitVec.ofNat 64 b < 1048576#64 := by rw [BitVec.lt_def]; simp; omega
    generalize BitVec.ofNat 64 b = B at *; bv_decide
  rw [h1]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sub, BitVec.toInt_ofInt, BitVec.toInt_signExtend_of_le (by decide)]
  have : (BitVec.ofNat 64 b).toInt = b := by
    rw [BitVec.toInt_eq_toNat_of_lt (x := BitVec.ofNat 64 b) (by simp; omega)]; simp; omega
  rw [this]

theorem ofInt_toInt_small {x : Int} (h1 : -2 ^ 40 < x) (h2 : x < 2 ^ 40) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem ofInt_nonneg {x : Int} (h : 0 ≤ x) : BitVec.ofInt 64 x = BitVec.ofNat 64 x.toNat := by
  conv => lhs; rw [show x = (x.toNat : Int) by omega]
  rw [BitVec.ofInt_natCast]


variable [G : EngineGS] [GDeps]

theorem gHalfs_elem {dq : DFrac} {p : Perm} (hs : List (BitVec 16)) (k : Nat) (a : Addr) (h : k < hs.length) :
    bytesQ a dq p (halfsBytes hs) ⊢ ptsN (a + BitVec.ofNat 64 (2 * k)) dq p 2 hs[k] := by
  have hl : (halfsBytes (hs.take k)).length = 2 * k := by rw [gHalfsBytes_length]; simp; omega
  rw [gHalfsBytes_split hs k h, List.append_assoc]
  iintro H
  ihave ⟨-, H2⟩ := (bytesQ_append _ _ a).1 $$ H
  ihave ⟨H2, -⟩ := (bytesQ_append _ _ _).1 $$ H2
  rw [hl, ← ptsN_eq_bytes]
  iexact H2

/-- `depth` of the function, from the read-only data. -/
theorem gRo_dep {e : GEnv} :
    gRo e ⊢ ⌜e.fi.fc.depth.length = e.fi.fc.len ∧ e.fi.depthP.toNat % 2 = 0⌝ ∗ ptsN (e.fp + 64#64) .discard rwPerm 8 e.fi.depthP ∗
      bytesQ e.fi.depthP .discard rwPerm (halfsBytes e.fi.fc.depth) := by
  unfold gRo fnRo
  iintro ⟨⟨%hwf, -, -, -, -, -, -, -, Hdp, -, -, -, -, Hdep, -⟩, -⟩
  iframe Hdp Hdep
  ipureintro; exact ⟨hwf.1.2.2.2.2.1, hwf.2.2.2.2.2.1⟩

/-- The number of guards. -/
theorem gW_ng {e : GEnv} {n : Nat} {sp : Addr} {s : JS} :
    gW e n sp s ⊢ ⌜s.guards.length ≤ 64⌝ ∗ ptsN (e.j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.guards.length) ∗
      (ptsN (e.j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.guards.length) -∗ gW e n sp s) := by
  iintro HW
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore jGuards
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, ⟨%vs, %hg, Hg, Hn, Ht⟩, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  isplitr
  · ipureintro; exact hg.1
  iframe Hn
  iintro Hn
  iapply gW_close
  unfold gR jCore jGuards
  iframe Hs Hos HS He HA HJ HFl HT HV HF HX HM HD HB
  isplitl [Hg Hn Ht]
  · iexists vs
    iframe Hg Hn Ht
    ipureintro; exact hg
  · ipureintro; exact hTL

/-- The guard `k`. -/
theorem gW_guard {e : GEnv} {n : Nat} {sp : Addr} {s : JS} (k : Nat) (hk : k < s.guards.length) :
    gW e n sp s ⊢ ptsN (e.j + 56#64 + BitVec.ofNat 64 (4 * k)) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.guards[k]) ∗
      (ptsN (e.j + 56#64 + BitVec.ofNat 64 (4 * k)) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.guards[k]) -∗
        gW e n sp s) := by
  iintro HW
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore jGuards
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, ⟨%vs, %hg, Hg, Hn, Ht⟩, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  obtain ⟨h64, hvl, htk⟩ := hg
  have hkv : k < vs.length := by omega
  have ev : vs[k] = BitVec.ofNat 32 s.guards[k] := by
    have := congrArg (fun l => l[k]?) htk
    simp only [List.getElem?_take, List.getElem?_map] at this
    rw [if_pos hk, List.getElem?_eq_getElem hkv, List.getElem?_eq_getElem hk] at this
    simpa using this
  rw [show codeBytes vs = codeBytes vs ++ [] by simp]
  ihave ⟨Hk, Hb⟩ := code_upd vs [] (e.j + 56#64) k hkv $$ Hg
  rw [ev]
  iframe Hk
  iintro Hk
  ihave Hg := Hb $$ Hk
  rw [← ev, List.set_getElem_self, List.append_nil]
  iapply gW_close
  unfold gR jCore jGuards
  iframe Hs Hos HS He HA HJ HFl HT HV HF HX HM HD HB
  isplitl [Hg Hn Ht]
  · iexists vs
    iframe Hg Hn Ht
    ipureintro; exact ⟨h64, hvl, htk⟩
  · ipureintro; exact hTL

/-- `deopt_exit`. -/
theorem gW_de {e : GEnv} {n : Nat} {sp : Addr} {s : JS} :
    gW e n sp s ⊢ ptsN (e.j + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.deoptExit) ∗
      (ptsN (e.j + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.deoptExit) -∗ gW e n sp s) := by
  iintro HW
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jDE
  icases HG with ⟨Hos, HS, He, HA, HC, HF, HX, HM, ⟨Hde, Hep⟩, HB, %hTL⟩
  iframe Hde
  iintro Hde
  iapply gW_close
  unfold gR jDE
  iframe Hs Hos HS He HA HC HF HX HM Hde Hep HB
  ipureintro; exact hTL

set_option maxHeartbeats 16000000 in
/-- The guard-patching loop of `gen_stub` (`+0x60`), from guard `k`. -/
theorem stub_loop {e : GEnv} {Φ : Byte → IP} {n : Nat} {f : Nat → BitVec 64} {gs : List Nat} {L : Nat}
    {sp : Addr} (hn' : n < 2 ^ 60) (hgs : ∀ g ∈ gs, g < L) (hL : L < 2 ^ 28) (hsp : sp.toNat % 16 = 0) :
    ∀ (m k : Nat) (x : Nat → BitVec 64) (t : JS), k + m + 1 = gs.length →
      x 0 = 0 → x 3 = gpAddr → x 2 = sp → x 8 = e.j → x 9 = BitVec.ofNat 64 k →
      x 18 = e.j + 56#64 + BitVec.ofNat 64 (4 * k) → x 12 = BitVec.ofNat 64 L → t.guards = gs →
      t.buf.length = L →
      ⊢ gP e Φ -∗ gW e n sp t -∗
        (∀ x', ⌜Clobbers x x' stubL⌝ -∗ gW e n sp (exec (patchAll (gs.drop k)) e.i t).2 -∗
          WP (AExpr.run ⟨&gen_stub+0x7c#64, x', f⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&gen_stub+0x60#64, x, f⟩) {{ Φ }} := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro k x t hk x0 x3 x2 x8 x9 x18 x12 hg hl
  subst hg
  have hk' : k < t.guards.length := by omega
  have hgk := hgs _ (List.getElem_mem hk')
  rw [List.drop_eq_getElem_cons hk', gPatchAll_cons, hl]
  iintro #HP HW K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  ihave ⟨Hg, HW⟩ := gW_guard k hk' $$ HW
  rinit x
  sl_step Hc with Hg
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  rcarry hz
  ispecialize HW $$ Hg
  rw [sext_ofNat (by omega)] at r11
  have hp := w_patch (e := e) (Φ := Φ) (n := n) (y := z) (f := f) (s := t) (at_ := t.guards[k]) (t := L)
    hn' ⟨by assumption, by assumption, by rfacts; exact hsp, by assumption⟩ r11 x12 (by omega) hL
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  clear hp
  rcarry hcl
  obtain ⟨l2, gs2, -, -, -⟩ := gPatchTo_same t.guards[k] L e.i t
  ihave ⟨%hg64, Hn, HW⟩ := gW_ng $$ HW
  sl_step Hc with Hn
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  ispecialize HW $$ Hn
  sl_step Hc
  sl_step Hc
  rw [gs2] at hg64 ⊢
  rw [sext_ofNat (by omega)]
  rw [gAddiw_p1 (by omega)] at x9
  rw [x9, slt_ofNat64 (by omega) (by omega)]
  sl_cases c
  · have hlt : k + 1 < t.guards.length := by simpa using c
    ihave ⟨Hl, HW⟩ := gW_len $$ HW
    sl_step Hc with Hl
    all_goals try ((try rfacts); have := e.hj; bv_omega)
    ispecialize HW $$ Hl
    sl_regs z3 hz3
    rcarry hz3
    rw [l2, sext_ofNat (by omega), hl] at r12
    have IH := ih (m - 1) (by omega) (k + 1) z3 (exec (patchTo t.guards[k] L) e.i t).2 (by omega)
      (by assumption) (by assumption) (by assumption) (by assumption) x9 (by rfacts; bv_omega) r12 gs2
      (by rw [l2, hl])
    iapply IH $$ [] HW
    · unfold gP; iframe Hc HR HΦ Hfi
    iintro %x' %hx' HW
    iapply K $$ %x' %((show Clobbers x z3 stubL by rret).trans hx') HW
  · have hlt : k + 1 = t.guards.length := by simp at c; omega
    sl_regs z3 hz3
    rcarry hz3
    iapply K $$ %z3 %(show Clobbers x z3 stubL by rret) [HW]
    rw [hlt, List.drop_length]
    simp only [patchAll, exec_pure]
    iexact HW

omit [GDeps] in
/-- The snapshot fields `gen_stub` reads, for slot `k`. -/
theorem jVirt_snap (j : Addr) {v : Bool} {pb spb : Nat} {pk spk : List Nat} {pa spa : List (BitVec 64)}
    (k : Nat) (hk : k < 8) :
    jVirt j v pb pk pa spb spk spa ⊢ ⌜vInv pb pk pa spb spk spa⌝ ∗
      ptsN (j + 368#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 spb) ∗
      (j + 372#64 + BitVec.ofNat 64 k) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 (spk.getD k 0)⟩ ∗
      ptsN (j + 384#64 + BitVec.ofNat 64 (8 * k)) (.own 1) rwPerm 8 (spa.getD k 0) ∗
      (ptsN (j + 368#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 spb) -∗
        (j + 372#64 + BitVec.ofNat 64 k) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 (spk.getD k 0)⟩ -∗
        ptsN (j + 384#64 + BitVec.ofNat 64 (8 * k)) (.own 1) rwPerm 8 (spa.getD k 0) -∗
        jVirt j v pb pk pa spb spk spa) := by
  unfold jVirt
  iintro ⟨%ppk, %ppa, %hv, Hvb, Hpb, Hpk, Hpa, K, A, Hsb, Kb, Ab⟩
  have hk1 : k < spk.length := by rw [hv.2.2.1]; exact hk
  have hka : k < spa.length := by rw [hv.2.2.2.1]; exact hk
  have hg : spa[k] = spa.getD k 0 := by simp [List.getD_eq_getElem?_getD, hka]
  have hg' : spk.getD k 0 = spk[k] := by simp [List.getD_eq_getElem?_getD, hk1]
  ihave ⟨Hk, Kw⟩ := bytes8_upd spk k (j + 372#64) hk1 $$ Kb
  ihave ⟨Ha, Aw⟩ := words_upd spa k (j + 384#64) hka $$ Ab
  isplitr; · ipureintro; exact hv
  rw [← hg]
  iframe Hsb Hk Ha
  iintro Hsb Hk Ha
  ihave Kb := Kw $$ %(spk.getD k 0) Hk
  ihave Ab := Aw $$ %(spa[k]) Ha
  rw [hg', List.set_getElem_self, List.set_getElem_self]
  iexists ppk; iexists ppa
  isplitr; · ipureintro; exact hv
  iframe Hvb Hpb Hpk Hpa K A Hsb Kb Ab

omit G in
theorem stubW_snoc (nl spb : Nat) (spk : List Nat) (spa : List (BitVec 64)) (k i : Nat) :
    stubW nl spb spk spa k (i + 1) =
      stubW nl spb spk spa k i ++
        matW nl ((k + i : Nat) : Int) (spk.getD (k + i - spb) 0) (spa.getD (k + i - spb) 0) := by
  induction i generalizing k with
  | zero => simp [stubW]
  | succ i ih =>
    rw [stubW, ih (k + 1), stubW]
    simp only [List.append_assoc, show k + 1 + i = k + (i + 1) by omega]

/-- The registers the materialize loop of `gen_stub` changes. -/
def matL : List Nat := [1, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 28, 29, 30, 31]

/-- The state after materializing `i` snapshot slots. -/
abbrev stM (nl : Nat) (t : JS) (i : Nat) : JS := { t with buf := t.buf ++ stubW nl t.spb t.spk t.spa t.spb i }

set_option maxHeartbeats 16000000 in
/-- The materialize loop of `gen_stub` (`+0xc4`), at iteration `i` of `c`. -/
theorem mat_loop {e : GEnv} {Φ : Byte → IP} {n : Nat} {f : Nat → BitVec 64} {sp : Addr} {t : JS} {c : Nat}
    (hn : 56 ≤ n) (hn' : n < 2 ^ 60) (hsp : sp.toNat % 16 = 0) (hc8 : c ≤ 8)
    (hk : e.i.fc.nlocals + t.spb + c < 2 ^ 20) :
    ∀ (m i : Nat) (x : Nat → BitVec 64), i + m + 1 = c →
      x 0 = 0 → x 3 = gpAddr → x 2 = sp → x 8 = e.j → x 9 = BitVec.ofNat 64 i →
      x 20 = BitVec.ofNat 64 c → x 11 = BitVec.ofNat 64 t.spb →
      x 18 = e.j + 384#64 + BitVec.ofNat 64 (8 * i) → x 19 = e.j + 372#64 + BitVec.ofNat 64 i →
      (stM e.i.fc.nlocals t i).buf.length + 15 * (c - i) + 6 < 2 ^ 28 →
      ⊢ gP e Φ -∗ gW e n sp (stM e.i.fc.nlocals t i) -∗
        (∀ x', ⌜Clobbers x x' matL⌝ -∗ gW e n sp (stM e.i.fc.nlocals t c) -∗
          WP (AExpr.run ⟨&gen_stub+0xe8#64, x', f⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&gen_stub+0xc4#64, x, f⟩) {{ Φ }} := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro i x hm x0 x3 x2 x8 x9 x20 x11 x18 x19 hl
  iintro #HP HW K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  ihave ⟨%hvi, HSb, HKb, HAw, HVc⟩ := jVirt_snap e.j i (by omega) $$ HV
  have hspb : t.spb < 2 ^ 31 := hvi.2.2.2.2.2.1
  have hkd : t.spk.getD i 0 < 256 := by
    have : i < t.spk.length := by rw [hvi.2.2.1]; omega
    exact hvi.2.2.2.2.2.2.2.1 _ (by simp [List.getD_eq_getElem?_getD, this])
  have hloc := hvi.2.2.2.2.2.2.2.2.2 i
  rinit x
  have hpmr := e.hpm
  sl_step Hc with HAw
  all_goals try (have := e.hj; (try rfacts); bv_omega)
  sl_step Hc with HKb
  all_goals try (have := e.hj; (try rfacts); bv_omega)
  sl_steps Hc
  sl_step Hc
  sl_regs z1 hz1
  rcarry hz1
  rw [addiw_succ (by omega)] at x9
  rw [zext8_ofNat hkd] at r12
  rw [addw_ofNat (show i + t.spb < 2 ^ 31 by omega), Nat.add_comm i] at x11
  ihave HV := HVc $$ HSb HKb HAw
  ihave HW : gW e n sp (stM e.i.fc.nlocals t i) $$
    [Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB]
  · iapply gW_close; unfold gR jCore
    iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB; ipureintro; exact hTL
  have hmat := w_materialize (e := e) (Φ := Φ) (n := n) (y := z1) (f := f)
    (s := stM e.i.fc.nlocals t i)
    (k := t.spb + i) (kind := t.spk.getD i 0) (a := t.spa.getD i 0)
    hn hn' ⟨x0, x3, by rw [x2]; exact hsp, r10⟩ x11 r12 r13 hkd hloc (by omega) (by omega)
  unfold GSpec gP at hmat
  iapply hmat $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  clear hmat
  rcarry hcl
  rw [exec_materialize _ (by unfold SmallS; omega)]
  have hst : { stM e.i.fc.nlocals t i with
      buf := (stM e.i.fc.nlocals t i).buf ++ matW e.i.fc.nlocals ((t.spb + i : Nat) : Int) (t.spk.getD i 0)
        (t.spa.getD i 0) } = stM e.i.fc.nlocals t (i + 1) := by
    simp only [stM, stubW_snoc, List.append_assoc, show t.spb + i - t.spb = i by omega]
  rw [hst]
  sl_steps Hc
  sl_step Hc
  rw [x9, x20, slt_ofNat64 (by omega) (by omega)]
  sl_cases hlt
  · have hlt' : i + 1 < c := by simpa using hlt
    ihave ⟨Hs, HG⟩ := gW_open $$ HW
    unfold gR jCore
    icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL'⟩
    ihave ⟨-, HSb, HKb, HAw, HVc⟩ := jVirt_snap e.j 0 (by omega) $$ HV
    sl_step Hc with HSb
    all_goals try (have := e.hj; (try rfacts); bv_omega)
    ihave HV := HVc $$ HSb HKb HAw
    ihave HW : gW e n sp (stM e.i.fc.nlocals t (i + 1)) $$
      [Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB]
    · iapply gW_close; unfold gR jCore
      iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB; ipureintro; exact hTL'
    sl_regs z3 hz3
    rcarry hz3
    have hml := matW_len (nl := e.i.fc.nlocals) (k := t.spb + i) (kind := t.spk.getD i 0)
      (a := t.spa.getD i 0) e.i t (by omega) hloc
    have IH := ih (m - 1) (by omega) (i + 1) z3 (by omega) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by rfacts; (try rw [sext_ofNat hspb]))
      (by rfacts; bv_omega) (by rfacts; bv_omega)
      (by simp only [stM, stubW_snoc, List.length_append, show t.spb + i - t.spb = i by omega] at hl hml ⊢; omega)
    iapply IH $$ [] HW
    · unfold gP; iframe Hc HR HΦ Hfi
    iintro %x' %hx' HW
    iapply K $$ %x' %((show Clobbers x z3 matL by rret).trans hx') HW
  · have hlt' : i + 1 = c := by simp at hlt; omega
    sl_regs z3 hz3
    rcarry hz3
    subst hlt'
    iapply K $$ %z3 %(by rret) HW


theorem gW_spb {e : GEnv} {n : Nat} {sp : Addr} {s : JS} :
    gW e n sp s ⊢ ⌜s.spb < 2 ^ 31⌝ ∗ ptsN (e.j + 368#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.spb) ∗
      (ptsN (e.j + 368#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.spb) -∗ gW e n sp s) := by
  iintro HW
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  ihave ⟨%hvi, HSb, HKb, HAw, HVc⟩ := jVirt_snap e.j 0 (by omega) $$ HV
  isplitr; · ipureintro; exact hvi.2.2.2.2.2.1
  iframe HSb
  iintro HSb
  ihave HV := HVc $$ HSb HKb HAw
  iapply gW_close; unfold gR jCore
  iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB; ipureintro; exact hTL

/-- The registers `gen_stub` changes from `+0x7c` to `+0xec`. -/
def stcL : List Nat := [1, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 23, 28, 29, 30, 31]

theorem stM_zero (nl : Nat) (t : JS) : stM nl t 0 = t := by
  show { t with buf := t.buf ++ stubW nl t.spb t.spk t.spa t.spb 0 } = t
  rw [show stubW nl t.spb t.spk t.spa t.spb 0 = [] from rfl, List.append_nil]

theorem slt_ofInt8 {V : Int} (h1 : -2 ^ 40 < V) (h2 : V < 2 ^ 40) :
    (8#64).slt (BitVec.ofInt 64 V) = decide (8 < V) := by
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, ofInt_toInt_small h1 h2]; simp

theorem slt_ofInt0 {V : Int} (h1 : -2 ^ 40 < V) (h2 : V < 2 ^ 40) :
    (0 : BitVec 64).slt (BitVec.ofInt 64 V) = decide (0 < V) := by
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, ofInt_toInt_small h1 h2]; simp

set_option maxHeartbeats 32000000 in
/-- `gen_stub` from `+0xa8`: the materialize loop, if any. -/
theorem stub_c2 {e : GEnv} {Φ : Byte → IP} {n : Nat} {f y x : Nat → BitVec 64} {t : JS} {pc : Nat} {sp : Addr}
    {w : BitVec 64} {V : Int} (hn : 56 ≤ n) (hn' : n < 2 ^ 60) (hsp : sp.toNat % 16 = 0) (hT : Clobbers y x stcL)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (x2 : x 2 = sp) (x8 : x 8 = e.j) (x11 : x 11 = BitVec.ofNat 64 t.spb)
    (x23 : x 23 = BitVec.ofNat 64 (2 * pc)) (x15 : x 15 = BitVec.ofInt 64 V)
    (x20 : 0 < V → x 20 = BitVec.ofNat 64 (min V.toNat 8)) (hV : V = e.i.fc.depthAt pc - t.spb)
    (hV1 : -2 ^ 40 < V) (hV2 : V < 2 ^ 40)
    (hk : e.i.fc.nlocals + t.spb + 8 < 2 ^ 20) (hl : t.buf.length + 15 * 8 + 6 < 2 ^ 28) :
    ⊢ gP e Φ -∗ gW e n sp t -∗ ptsN (sp + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w -∗
      (∀ x' w', ⌜Clobbers y x' stcL ∧ x' 23 = BitVec.ofNat 64 (2 * pc)⌝ -∗
        gW e n sp (stM e.i.fc.nlocals t (stC pc e.i t)) -∗ ptsN (sp + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w' -∗
        WP (AExpr.run ⟨&gen_stub+0xec#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_stub+0xa8#64, x, f⟩) {{ Φ }} := by
  iintro #HP HW F K
  have hsc : stC pc e.i t = min V.toNat 8 := by rw [hV]; rfl
  rw [hsc]
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  rinit x
  sl_step Hc
  rw [x15, slt_ofInt0 hV1 hV2]
  sl_cases c
  · have c' : V ≤ 0 := by simpa using c
    rw [show min V.toNat 8 = 0 by omega, stM_zero]
    sl_regs z hz
    subst hz
    iapply K $$ %_ %w %⟨hT, x23⟩ HW F
  · have c' : 0 < V := by simpa using c
    have x20' := x20 c'
    sl_step Hc with F
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs z hz
    rcarry hz
    have hml := mat_loop (e := e) (Φ := Φ) (n := n) (f := f) (sp := sp) (t := t) (c := min V.toNat 8)
      hn hn' hsp (by omega) (by omega)
      (min V.toNat 8 - 1) 0 z (by omega) (by assumption) (by assumption) (by assumption) (by assumption)
      (by rfacts; rfl) (by rfacts) (by rfacts) (by rfacts; bv_omega) (by rfacts; bv_omega)
      (by simp [stubW]; omega)
    iapply hml $$ [] [HW]
    · unfold gP; iframe Hc HR HΦ Hfi
    · rw [stM_zero]; iexact HW
    iintro %x' %hx' HW
    have hy : Clobbers y x' (19 :: stcL) :=
      ((hT.mono (fun j h => List.mem_cons_of_mem _ h)).trans (show Clobbers x z (19 :: stcL) by rret)).trans (hx'.mono (by decide))
    have x2' : x' 2 = sp := by rw [hx' 2 (by decide)]; exact x2
    have x23' : x' 23 = BitVec.ofNat 64 (2 * pc) := by rw [hx' 23 (by decide)]; exact x23
    sl_step Hc with F
    all_goals try ((try rfacts); bv_omega)
    sl_regs z2 hz2
    subst hz2
    iapply K $$ %_ %(x 19) %⟨Clobbers.restore hy (hT 19 (by decide)) (by decide)
      (fun i hi hne => by
        simp only [List.mem_cons] at hi
        rcases hi with h | h
        · exact absurd h hne
        · exact h), by simp only [updX]; simpa using x23'⟩ HW F

set_option maxHeartbeats 32000000 in
/-- `gen_stub` from `+0x7c`: the number of slots, and the materialize loop. -/
theorem stub_c {e : GEnv} {Φ : Byte → IP} {n : Nat} {f x : Nat → BitVec 64} {t : JS} {pc : Nat} {sp : Addr}
    {w : BitVec 64} (hn : 56 ≤ n) (hn' : n < 2 ^ 60) (hsp : sp.toNat % 16 = 0)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (x2 : x 2 = sp) (x8 : x 8 = e.j) (x21 : x 21 = BitVec.ofNat 64 pc)
    (hpc : pc < e.fi.fc.len) (hk : e.i.fc.nlocals + t.spb + 8 < 2 ^ 20) (hl : t.buf.length + 15 * 8 + 6 < 2 ^ 28) :
    ⊢ gP e Φ -∗ gW e n sp t -∗ ptsN (sp + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w -∗
      (∀ x' w', ⌜Clobbers x x' stcL ∧ x' 23 = BitVec.ofNat 64 (2 * pc)⌝ -∗
        gW e n sp (stM e.i.fc.nlocals t (stC pc e.i t)) -∗ ptsN (sp + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w' -∗
        WP (AExpr.run ⟨&gen_stub+0xec#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_stub+0x7c#64, x, f⟩) {{ Φ }} := by
  iintro #HP HW F K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  ihave #⟨%⟨hdl, hdal⟩, Hdp, Hdep⟩ := gRo_dep $$ Hfi
  have hfp := e.hfp
  ihave %hwf := gRo_wf $$ Hfi
  have hlen : e.fi.fc.len ≤ 65535 := hwf.1.2.1
  rinit x
  ihave ⟨Hfn, HW⟩ := gW_fn $$ HW
  sl_step Hc with Hfn
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  ispecialize HW $$ Hfn
  sl_step Hc
  ihave ⟨%hspb, Hsb, HW⟩ := gW_spb $$ HW
  sl_step Hc with Hsb
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  ispecialize HW $$ Hsb
  sl_step Hc with Hdp
  all_goals try ((try rfacts); bv_omega)
  have hpcd : pc < e.fi.fc.depth.length := by omega
  ihave Hd := gHalfs_elem e.fi.fc.depth pc e.fi.depthP hpcd $$ Hdep
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hd
  all_goals try ((try rfacts); bv_omega)
  all_goals try ((try rfacts); rw [gShl1 (by omega)])
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hdep : e.i.fc.depthAt pc = (e.fi.fc.depth[pc]).toInt := by
    rw [e.hfc]; unfold Sep.FnCode.depthAt; simp [hpc, List.getD_eq_getElem?_getD, hdl]
  have hdb := BitVec.toInt_lt (x := e.fi.fc.depth[pc])
  have hdb' := BitVec.le_toInt (x := e.fi.fc.depth[pc])
  simp only [Nat.reduceSub] at hdb hdb'
  rw [sext_ofNat hspb] at r11 r20 r15 ⊢
  rw [stub_val _ (by omega)] at r20 r15 ⊢
  rw [← hdep] at r20 r15 ⊢
  generalize hV : e.i.fc.depthAt pc - (t.spb : Int) = V at r20 r15 ⊢
  have hV1 : -2 ^ 40 < V := by omega
  have hV2 : V < 2 ^ 40 := by omega
  rw [slt_ofInt8 hV1 hV2]
  sl_cases c1
  · have c1' : V ≤ 8 := by simpa using c1
    sl_regs z1 hz1
    rcarry hz1
    iapply stub_c2 hn hn' hsp (by rret) (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (fun h => by rw [r20, ofInt_nonneg (by omega)]; congr 1; omega)
      hV.symm hV1 hV2 hk hl $$ [] HW F K
    unfold gP; iframe Hc HR HΦ Hfi
  · have c1' : 8 < V := by simpa using c1
    sl_step Hc
    sl_regs z1 hz1
    rcarry hz1
    iapply stub_c2 hn hn' hsp (by rret) (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (fun h => by rw [r20]; congr 1; omega)
      hV.symm hV1 hV2 hk hl $$ [] HW F K
    unfold gP; iframe Hc HR HΦ Hfi

theorem gW_vinv {e : GEnv} {n : Nat} {sp : Addr} {s : JS} :
    gW e n sp s ⊢ ⌜vInv s.pb s.pkind s.parg s.spb s.spk s.spa⌝ ∗ gW e n sp s := by
  iintro HW
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  ihave ⟨%hvi, HV⟩ := jVirt_inv $$ HV
  isplitr; · ipureintro; exact hvi
  iapply gW_close; unfold gR jCore
  iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB; ipureintro; exact hTL

theorem stubW_len {nl spb : Nat} {spk : List Nat} {spa : List (BitVec 64)} (i : JIn) (s : JS)
    (hv : ∀ k, spk.getD k 0 = P_LOCAL → (spa.getD k 0).toNat < 2 ^ 16) :
    ∀ c k, nl + k + c < 2 ^ 20 → (stubW nl spb spk spa k c).length ≤ 15 * c := by
  intro c
  induction c with
  | zero => intro k _; simp [stubW]
  | succ c ih =>
    intro k hk
    rw [stubW, List.length_append]
    have := matW_len (nl := nl) (k := k) (kind := spk.getD (k - spb) 0) (a := spa.getD (k - spb) 0) i s
      (by omega) (hv _)
    have := ih (k + 1) (by omega)
    omega

/-- The registers `gen_stub` has changed before its final restores. -/
def stubT : List Nat := [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 28, 29, 30, 31]

set_option maxHeartbeats 16000000 in
/-- The epilogue of `gen_stub` (`+0x13c`): restore and tail-call `patch_to`. -/
theorem stub_fin {e : GEnv} {Φ : Byte → IP} {n : Nat} {f y x : Nat → BitVec 64} {t : JS} {L0 : Nat}
    {w0 w5 : BitVec 64}
    (hn : 10 ≤ n) (hn' : n < 2 ^ 60) (hsp : (y 2).toNat % 16 = 0) (hT : Clobbers y x stubT)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (x8 : x 8 = e.j) (x2 : x 2 = y 2 - 80#64)
    (x22 : x 22 = BitVec.ofNat 64 L0) (hL0 : L0 < t.buf.length) (hl : t.buf.length < 2 ^ 28) :
    ⊢ gP e Φ -∗ gW e (n - 10) (y 2 - 80#64) t -∗
      ptsN (y 2 - 80#64) (.own 1) rwPerm 8 w0 -∗ ptsN (y 2 - 80#64 + 8) (.own 1) rwPerm 8 (y 23) -∗
      ptsN (y 2 - 80#64 + 8 + 8) (.own 1) rwPerm 8 (y 22) -∗
      ptsN (y 2 - 80#64 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 21) -∗
      ptsN (y 2 - 80#64 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 20) -∗
      ptsN (y 2 - 80#64 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w5 -∗
      ptsN (y 2 - 80#64 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 18) -∗
      ptsN (y 2 - 80#64 + 8 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 9) -∗
      ptsN (y 2 - 80#64 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 8) -∗
      ptsN (y 2 - 80#64 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 1) -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧ noRes (exec (patchTo L0 t.buf.length) e.i t).1 (y' 10)⌝ -∗
        gW e n (y 2) (exec (patchTo L0 t.buf.length) e.i t).2 -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_stub+0x13c#64, x, f⟩) {{ Φ }} := by
  iintro #HP HW F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  unfold stubT at hT
  have hclT := hT
  clear hT
  ihave ⟨Hl, HW⟩ := gW_len $$ HW
  sl_step Hc with Hl
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  ispecialize HW $$ Hl
  sl_step Hc
  sl_step Hc with F8
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F9
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F7
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F6
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F4
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F3
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F1
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc
  sl_step Hc with F2
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  rcarry hz
  rw [sext_ofNat (by omega)] at r12
  have hc2 : GC e z := ⟨x0, x3, by rw [x2]; bv_omega, r10⟩
  have hret : Clobbers y z callerSaved := by rret
  iapply gspec_tail hret r1 (by rw [x2]; bv_omega)
    (w_patch (e := e) (Φ := Φ) (n := n) (f := f) (s := t) hn' hc2 r11 r12 hL0 hl) $$ []
    [HW F0 F1 F2 F3 F4 F5 F6 F7 F8 F9] K
  · unfold gP; iframe Hc HR HΦ Hfi
  · iapply (gW_push 10 (by omega) hn').2
    rw [show BitVec.ofNat 64 (8 * 10) = 80#64 from rfl]
    isplitl [F0 F1 F2 F3 F4 F5 F6 F7 F8 F9]
    · iapply slots10_close; iframe F0 F1 F2 F3 F4 F5 F6 F7 F8 F9
    · iapply gW_congr (by bv_omega) rfl $$ HW

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 8000 in
/-- `gen_stub(j, pc)`. -/
theorem w_stub {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {pc : Nat}
    (hn : 66 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 pc)
    (hpc : pc < e.fi.fc.len) (hgs : ∀ g ∈ s.guards, g < s.buf.length) (hl : s.buf.length + 130 < 2 ^ 28)
    (hde : s.deoptExit < 2 ^ 28) (hk : e.i.fc.nlocals + s.spb + 8 < 2 ^ 20) :
    ⊢ GSpec e Φ n &gen_stub#64 y f s (genStub pc) noRes := by
  unfold GSpec
  iintro #HP HW K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  ihave #⟨%⟨hdl, hdal⟩, Hdp, Hdep⟩ := gRo_dep $$ Hfi
  have hfp := e.hfp
  ihave %hwf := gRo_wf $$ Hfi
  have hlen : e.fi.fc.len ≤ 65535 := hwf.1.2.1
  have y10 : y 10 = e.j := hc.r10
  have y0 : y 0 = 0 := hc.r0
  ihave ⟨%hvi, HW⟩ := gW_vinv $$ HW
  rinit y
  have hsp0 := hc.sp
  ihave ⟨%hg64, Hn, HW⟩ := gW_ng $$ HW
  sl_step Hc with Hn
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  ispecialize HW $$ Hn
  sl_step Hc
  rw [sext_ofNat (by omega)]
  sl_cases c
  rotate_left
  · have hg : s.guards = [] := by
      simp only [Decidable.not_not] at c
      have := congrArg BitVec.toNat c; simp at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    sl_step Hc
    sl_regs z hz
    rcarry hz
    iapply K $$ %z %⟨by rret, trivial⟩
    rw [genStub_nil pc e.i s hg]
    iexact HW
  have hg : s.guards ≠ [] := by
    intro h0; apply c; rw [h0]; rfl
  have hgl : 0 < s.guards.length := List.length_pos_iff.2 hg
  ihave ⟨Hf, HW⟩ := (gW_push 10 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 10) = 80#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, F4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, F5⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w6, F6⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w7, F7⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w8, F8⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w9, F9⟩, -⟩ := slots_succ.1 $$ Hf
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hw : (z 11).setWidth 32 = encJ 0 ZERO := by (try rfacts); exact encJ_111.symm
  have hp := w_put (e := e) (Φ := Φ) (n := n - 10) (y := z) (f := f) (s := s) (by omega) (by omega)
    ⟨by rfacts, by rfacts, by rfacts; bv_omega, by rfacts⟩ (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; bv_omega) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  clear hp
  rw [exec_put, hw]
  rcarry hcl
  ihave ⟨Hl, HW⟩ := gW_len $$ HW
  sl_step Hc with Hl
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  ispecialize HW $$ Hl
  ihave ⟨%hg64', Hn, HW⟩ := gW_ng $$ HW
  sl_step Hc with Hn
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  ispecialize HW $$ Hn
  sl_step Hc
  sl_step Hc
  try simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at hg64' ⊢
  rw [sext_ofNat (by omega), show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
    slt_ofNat64 (by omega) (by omega)]
  simp only [hgl, _root_.decide_true, Bool.not_true, Bool.false_eq_true, if_false]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z2 hz2
  rcarry hz2
  have hsp1 : (y 2 - 80#64).toNat % 16 = 0 := by bv_omega
  have hlp := stub_loop (e := e) (Φ := Φ) (n := n - 10) (f := f) (gs := s.guards) (L := s.buf.length + 1)
    (sp := y 2 - 80#64) (by omega) (fun g hg => by have := hgs g hg; omega) (by omega) hsp1
    (s.guards.length - 1) 0 z2 { s with buf := s.buf ++ [encJ 0 ZERO] } (by omega) (by rfacts)
    (by rfacts) (by rfacts; bv_omega) (by rfacts) (by rfacts; rfl) (by rfacts; bv_omega)
    (by rfacts; rw [sext_ofNat (by omega)]) rfl (by simp)
  iapply hlp $$ [] [HW]
  · unfold gP; iframe Hc HR HΦ Hfi
  · iapply gW_congr (by (try rfacts); try bv_omega) rfl $$ HW
  iintro %z3 %hz3 HW
  rcarry hz3
  rw [List.drop_zero]
  have e1 : (exec (patchAll s.guards) e.i { s with buf := s.buf ++ [encJ 0 ZERO] }).2 = stS1 e.i s := rfl
  rw [e1]
  have t1s := gPatchAll_same s.guards e.i { s with buf := s.buf ++ [encJ 0 ZERO] }
  rw [e1] at t1s
  obtain ⟨t1l, t1g, -, t1d, -⟩ := t1s
  replace t1l : (stS1 e.i s).buf.length = s.buf.length + 1 := by rw [t1l]; simp
  have hv1 := stS1_v e.i s
  have hl1 : (stS1 e.i s).buf.length + 15 * 8 + 6 < 2 ^ 28 := by rw [t1l]; omega
  have hk1 : e.i.fc.nlocals + (stS1 e.i s).spb + 8 < 2 ^ 20 := by rw [hv1.1]; exact hk
  have hc8 : stC pc e.i (stS1 e.i s) ≤ 8 := by unfold stC; simp only [NPOOL]; omega
  have hmL := stubW_len (nl := e.i.fc.nlocals) (spb := (stS1 e.i s).spb) (spk := (stS1 e.i s).spk)
    (spa := (stS1 e.i s).spa) e.i (stS1 e.i s) (by rw [hv1.2.2, hv1.2.1]; exact hvi.2.2.2.2.2.2.2.2.2)
    (stC pc e.i (stS1 e.i s)) (stS1 e.i s).spb (by omega)
  iapply stub_c (sp := y 2 - 80#64) (t := stS1 e.i s) (pc := pc) (n := n - 10) (by omega) (by omega) hsp1
    (by rfacts) (by rfacts) (by rfacts; bv_omega) (by rfacts) (by rfacts) hpc hk1 hl1 $$ [] HW F5
  · unfold gP; iframe Hc HR HΦ Hfi
  iintro %x4 %w5' %⟨hc4, h23⟩ HW F5
  rcarry hc4
  generalize htm : stM e.i.fc.nlocals (stS1 e.i s) (stC pc e.i (stS1 e.i s)) = tm
  have tml : tm.buf.length ≤ s.buf.length + 121 := by
    rw [← htm]; simp only [List.length_append]; omega
  have tmd : tm.deoptExit = s.deoptExit := by rw [← htm]; simpa using t1d
  sl_steps Hc
  sl_step Hc
  sl_regs z4 hz4
  rcarry hz4
  have hp := w_li (e := e) (Φ := Φ) (n := n - 10) (y := z4) (f := f) (s := tm) (rd := 5) (v := (pc : Int))
    (by omega) (by omega) ⟨by rfacts, by rfacts, by rfacts; bv_omega, by rfacts⟩ (by rfacts)
    (by rfacts; rw [BitVec.ofInt_natCast]) (by omega) (by omega) (by omega) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by (try rfacts); try bv_omega) rfl $$ HW
  iintro %y5 %⟨hcl5, -⟩ HW
  clear hp
  rcarry hcl5
  rw [exec_LI (by omega) _ (by omega) (by omega)]
  have hL5 := liCode_short 5 pc (by omega) (by omega)
  dsimp only
  generalize ht2 : { tm with buf := tm.buf ++ liCode 5 pc } = t2
  have t2l : t2.buf.length ≤ s.buf.length + 123 := by rw [← ht2]; simp; omega
  have t2d : t2.deoptExit = s.deoptExit := by rw [← ht2]; exact tmd
  ihave ⟨Hfn, HW⟩ := gW_fn $$ HW
  sl_step Hc with Hfn
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  ispecialize HW $$ Hfn
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hdp
  all_goals try ((try rfacts); bv_omega)
  have hpcd : pc < e.fi.fc.depth.length := by omega
  ihave Hd := gHalfs_elem e.fi.fc.depth pc e.fi.depthP hpcd $$ Hdep
  sl_step Hc
  sl_step Hc with Hd
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc
  sl_regs z6 hz6
  rcarry hz6
  have hdep : e.i.fc.depthAt pc = (e.fi.fc.depth[pc]).toInt := by
    rw [e.hfc]; unfold Sep.FnCode.depthAt; simp [hpc, List.getD_eq_getElem?_getD, hdl]
  have hdb := BitVec.toInt_lt (x := e.fi.fc.depth[pc])
  have hdb' := BitVec.le_toInt (x := e.fi.fc.depth[pc])
  have hp := w_li (e := e) (Φ := Φ) (n := n - 10) (y := z6) (f := f) (s := t2) (rd := 6)
    (v := e.i.fc.depthAt pc)
    (by omega) (by omega) ⟨by rfacts, by rfacts, by rfacts; bv_omega, by rfacts⟩ (by rfacts)
    (by rfacts; rw [sext16_ofInt, hdep]) (by omega) (by rw [hdep]; simp at hdb'; omega)
    (by rw [hdep]; simp at hdb; omega) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by (try rfacts); try bv_omega) rfl $$ HW
  iintro %y7 %⟨hcl7, -⟩ HW
  clear hp
  rcarry hcl7
  have hL6 := liCode_short 6 (e.i.fc.depthAt pc) (by rw [hdep]; simp at hdb'; omega)
    (by rw [hdep]; simp at hdb; omega)
  rw [exec_LI (by omega) _ (by rw [hdep]; simp at hdb'; omega) (by rw [hdep]; simp at hdb; omega)]
  dsimp only
  generalize ht3 : { t2 with buf := t2.buf ++ liCode 6 (e.i.fc.depthAt pc) } = t3
  have t3l : t3.buf.length ≤ s.buf.length + 125 := by rw [← ht3]; simp; omega
  have t3d : t3.deoptExit = s.deoptExit := by rw [← ht3]; exact t2d
  have t3g : s.buf.length + 1 ≤ t3.buf.length := by
    rw [← ht3, ← ht2, ← htm]; simp only [List.length_append]; omega
  sl_step Hc
  sl_step Hc
  ihave ⟨Hde, HW⟩ := gW_de $$ HW
  sl_step Hc with Hde
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  ispecialize HW $$ Hde
  sl_step Hc
  sl_regs z8 hz8
  rcarry hz8
  have hw2 : (z8 11).setWidth 32 = encJ 0 ZERO := by (try rfacts); exact encJ_111.symm
  have hp := w_put (e := e) (Φ := Φ) (n := n - 10) (y := z8) (f := f) (s := t3) (by omega) (by omega)
    ⟨by rfacts, by rfacts, by rfacts; bv_omega, by rfacts⟩ (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by (try rfacts); try bv_omega) rfl $$ HW
  iintro %y9 %⟨hcl9, -⟩ HW
  clear hp
  rw [exec_put, hw2]
  rcarry hcl9
  ihave ⟨Hl, HW⟩ := gW_len $$ HW
  sl_step Hc with Hl
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  ispecialize HW $$ Hl
  sl_steps Hc
  sl_step Hc
  sl_regs z10 hz10
  rcarry hz10
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at r11
  rw [sext_ofNat (by omega), gAddiw_m1 (by omega)] at r11
  rw [sext_ofNat (by omega)] at r12
  have hp := w_patch (e := e) (Φ := Φ) (n := n - 10) (y := z10) (f := f)
    (s := { t3 with buf := t3.buf ++ [encJ 0 ZERO] }) (at_ := t3.buf.length) (t := t3.deoptExit)
    (by omega) ⟨by rfacts, by rfacts, by rfacts; bv_omega, by rfacts⟩ r11 r12 (by simp) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by (try rfacts); try bv_omega) rfl $$ HW
  iintro %y11 %⟨hcl11, -⟩ HW
  clear hp
  rcarry hcl11
  generalize ht4 : (exec (patchTo t3.buf.length t3.deoptExit) e.i { t3 with buf := t3.buf ++ [encJ 0 ZERO] }).2 = t4
  have t4s := gPatchTo_same t3.buf.length t3.deoptExit e.i { t3 with buf := t3.buf ++ [encJ 0 ZERO] }
  rw [ht4] at t4s
  obtain ⟨t4l, -, -, -, -⟩ := t4s
  replace t4l : t4.buf.length = t3.buf.length + 1 := by rw [t4l]; simp
  have hS2 : stS2 pc e.i s = t3 := by
    subst ht3 ht2 htm
    unfold stS2
    rw [exec_LI (by decide) (pc : Int) (by omega) (by omega),
      exec_LI (by decide) (e.i.fc.depthAt pc) (by rw [hdep]; simp at hdb'; omega)
        (by rw [hdep]; simp at hdb; omega)]
    rfl
  have hS3 : stS3 pc e.i s = t4 := by unfold stS3; rw [hS2]; exact ht4
  rw [exec_genStub pc e.i s hg (by omega), hS3]
  iclear Hd Hdp
  iapply stub_fin (y := y) (x := y11) (t := t4) (L0 := s.buf.length) (by omega) hn' hsp0
    (Clobbers.mono hclT (by unfold stubT; decide))
    (by rfacts) (by rfacts) (by rfacts) (by rfacts; bv_omega)
    (by rfacts; rw [sext_ofNat (by omega), gAddiw_m1 (by omega)])
    (by omega) (by omega) $$ [] [HW] F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 K
  · unfold gP; iframe Hc HR HΦ Hfi
  · iapply gW_congr (by (try rfacts); try bv_omega) rfl $$ HW

end SafeJIT.Jit
