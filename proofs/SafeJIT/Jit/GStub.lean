import SafeJIT.Jit.GInsnTop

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

end SafeJIT.Jit
