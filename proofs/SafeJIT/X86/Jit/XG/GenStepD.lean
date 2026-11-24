import SafeJIT.X86.Jit.XG.GenStepC
import SafeJIT.X86.Jit.XG.StubE
import SafeJIT.X86.Jit.XG.FlushBelowL
import SafeJIT.X86.BridgeVsTop1
import SafeJIT.X86.BridgeVsTop2
import SafeJIT.X86.BridgeVsTop3

/-! `gen_step`, part D: the snapshot of the pending slots (`0x411478` → `0x4114cc`):
`spb = pb; for (i = 0; i < min(depth - pb, NPOOL); i++) { spk[i] = pkind[pb + i]; spa[i] = parg[pb + i]; }`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- `spk` after `i` snapshot steps. -/
def xgsSK (ks : List Nat) (pb : Nat) (s0 : List Nat) : Nat → List Nat
  | 0 => s0
  | i + 1 => (xgsSK ks pb s0 i).set i (ks.getD (pb + i) 0)

/-- `spa` after `i` snapshot steps. -/
def xgsSA (ws : List (BitVec 64)) (pb : Nat) (s0 : List (BitVec 64)) : Nat → List (BitVec 64)
  | 0 => s0
  | i + 1 => (xgsSA ws pb s0 i).set i (ws.getD (pb + i) 0)

theorem xgsSK_len (ks : List Nat) (pb : Nat) (s0 : List Nat) (i : Nat) :
    (xgsSK ks pb s0 i).length = s0.length := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [xgsSK, List.length_set, ih]

theorem xgsSA_len (ws : List (BitVec 64)) (pb : Nat) (s0 : List (BitVec 64)) (i : Nat) :
    (xgsSA ws pb s0 i).length = s0.length := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [xgsSA, List.length_set, ih]

theorem xgsSK_lt (ks : List Nat) (pb : Nat) (s0 : List Nat) (hk : ∀ x ∈ ks, x < 4) (h0 : ∀ x ∈ s0, x < 4) :
    ∀ i, ∀ x ∈ xgsSK ks pb s0 i, x < 4 := by
  intro i
  induction i with
  | zero => exact h0
  | succ i ih =>
    intro x hx
    rcases List.mem_or_eq_of_mem_set hx with h | h
    · exact ih x h
    · subst h
      rw [List.getD_eq_getElem?_getD]
      cases h' : ks[pb + i]? with
      | none => simp
      | some v => simpa using hk v (List.mem_of_getElem? h')

theorem xgs_snapN_eq (c : Nat) (i : Jit.JIn) (F : Jit.JS) :
    (Jit.jexec (Jit.snapN F.pb c) i { F with spb := F.pb }).2 =
      { F with spb := F.pb, spk := xgsSK F.pkind F.pb F.spk c, spa := xgsSA F.parg F.pb F.spa c } := by
  induction c with
  | zero => rw [Jit.snapN, Jit.xgs_jp]; rfl
  | succ c ih =>
    rw [Jit.xgs_snapN_snoc, ih]
    simp only [xgsSK, xgsSA, Nat.add_sub_cancel_left]

variable [G : EngineGS]

/-- Byte `i` of a byte list given as `Nat`s, to be overwritten. -/
theorem xgs_b8_set {a : Addr} (ks : List Nat) (i : Nat) (h : i < ks.length) :
    bytesAt a rwPerm (ks.map (BitVec.ofNat 8)) ⊢
      bytesAt (a + BitVec.ofNat 64 i) rwPerm (bytesOf 1 (BitVec.ofNat 8 ks[i])) ∗
      (∀ v : Nat, bytesAt (a + BitVec.ofNat 64 i) rwPerm (bytesOf 1 (BitVec.ofNat 8 v)) -∗
        bytesAt a rwPerm ((ks.set i v).map (BitVec.ofNat 8))) := by
  have hA : ((ks.take i).map (BitVec.ofNat 8)).length = i := by simp; omega
  have hs : ∀ v, (ks.set i v).map (BitVec.ofNat 8) =
      (ks.take i).map (BitVec.ofNat 8) ++ bytesOf 1 (BitVec.ofNat 8 v) ++ (ks.drop (i + 1)).map (BitVec.ofNat 8) := by
    intro v
    have hd : (ks.set i v).drop (i + 1) = ks.drop (i + 1) := by
      apply List.ext_getElem (by simp)
      intro k h1 h2
      simp only [List.getElem_drop, List.getElem_set]
      rw [if_neg (by omega)]
    rw [vsarith_xst_map_split (ks.set i v) i (by simpa using h), hd]
    simp only [List.getElem_set_self, List.take_set_of_le (Nat.le_refl i)]
  rw [vsarith_xst_map_split ks i h]
  iintro H
  ihave ⟨HA, HC⟩ := (bytesQ_append _ _ a).1 $$ H
  ihave ⟨HA, HB⟩ := (bytesQ_append _ _ a).1 $$ HA
  rw [hA]
  iframe HB
  iintro %v HB
  rw [hs v]
  iapply (bytesQ_append _ _ a).2
  simp only [List.length_append, hA, bytesOf_length]
  iframe HC
  iapply (bytesQ_append _ _ a).2
  rw [hA]
  iframe

/-- Word `i` of an owned word list, to be overwritten. -/
theorem xgs_w64_set {a : Addr} (vs : List (BitVec 64)) (i : Nat) (h : i < vs.length) :
    bytesAt a rwPerm (wordsBytes vs) ⊢ ptsN (a + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 vs[i] ∗
      (∀ w, ptsN (a + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 w -∗ bytesAt a rwPerm (wordsBytes (vs.set i w))) := by
  have hl : (wordsBytes (vs.take i)).length = 8 * i := by rw [wordsBytes_length]; simp; omega
  rw [wordsBytes_split vs i h, List.append_assoc]
  iintro H
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ a).1 $$ H
  ihave ⟨H2, H3⟩ := (bytesQ_append _ _ _).1 $$ H2
  rw [hl, ← ptsN_eq_bytes]
  iframe H2
  iintro %w H2
  rw [xgl_wb_set vs i h w, List.append_assoc]
  iapply (bytesQ_append _ _ a).2
  iframe H1
  rw [hl]
  iapply (bytesQ_append _ _ _).2
  rw [ptsN_eq_bytes]
  simp only [bytesOf_length]
  iframe

set_option maxHeartbeats 16000000 in
/-- The snapshot loop at `0x4114ac` from step `i` (`m ≥ 1` steps to go). -/
theorem xgs_snap_loop {E : CoPset} {Φ : Byte → IP} {j pk pa : Addr} {ks : List Nat}
    {ws : List (BitVec 64)} {sk0 : List Nat} {sa0 : List (BitVec 64)} {pb c L1 L2 : Nat}
    (hc4 : c ≤ 4) (hk0 : sk0.length = 4) (ha0 : sa0.length = 4) (hks : pb + c ≤ ks.length)
    (hws : pb + c ≤ ws.length) (hkx : ∀ x ∈ ks, x < 4) (hpb : pb < 2 ^ 31) :
    ∀ m i g, i + m = c → 0 < m → Cfg g → g .RIP = 0x4114ac#64 → (g .GPR)[0]! = BitVec.ofNat 64 i →
      (g .GPR)[2]! = pk + BitVec.ofNat 64 pb → (g .GPR)[8]! = pa + BitVec.ofNat 64 (8 * pb) →
      (g .GPR)[3]! = j → (g .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 c →
    ⊢ codeAt 0x411360#64 xgsCode -∗
      mblock pk L1 (ks.map (BitVec.ofNat 8)) -∗ mblock pa L2 (wordsBytes ws) -∗
      bytesAt (j + 404#64) rwPerm ((xgsSK ks pb sk0 i).map (BitVec.ofNat 8)) -∗
      bytesAt (j + 408#64) rwPerm (wordsBytes (xgsSA ws pb sa0 i)) -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x4114cc#64 ∧ ∀ r, r ≠ 0 → r ≠ 7 → (g' .GPR)[r]! = (g .GPR)[r]!⌝ -∗
        mblock pk L1 (ks.map (BitVec.ofNat 8)) -∗ mblock pa L2 (wordsBytes ws) -∗
        bytesAt (j + 404#64) rwPerm ((xgsSK ks pb sk0 c).map (BitVec.ofNat 8)) -∗
        bytesAt (j + 408#64) rwPerm (wordsBytes (xgsSA ws pb sa0 c)) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro m
  induction m with
  | zero => intro i g him hm; omega
  | succ m ih =>
  intro i g him _ hcfg hrip h0 h2 h8 h3 h6
  iintro #Hc Mk Ma Sk Sa K
  generalize hG : g .GPR = Gr at *
  have hik : pb + i < ks.length := by omega
  have hiw : pb + i < ws.length := by omega
  have hi4 : i < (xgsSK ks pb sk0 i).length := by rw [xgsSK_len]; omega
  have hi4' : i < (xgsSA ws pb sa0 i).length := by rw [xgsSA_len]; omega
  have hkv : ks[pb + i] < 4 := hkx _ (List.getElem_mem hik)
  -- movzbl (%rdx,%rax,1),%edi
  have hix' : pb + i < (ks.map (BitVec.ofNat 8)).length := by simpa using hik
  ihave ⟨Pk, Kk⟩ := xg_mset8 (k := pb + i) hix' $$ Mk
  rw [show pk + BitVec.ofNat 64 (pb + i) = Gr[2]! + Gr[0]! by rw [h2, h0]; bv_omega]
  rw [ptsN_eq_bytes 1 (Gr[2]! + Gr[0]!) _]
  xstep Hc with Pk (v := (ks.map (BitVec.ofNat 8))[pb + i])
  all_goals try pside
  rw [← ptsN_eq_bytes 1 (Gr[2]! + Gr[0]!) _]
  rw [show Gr[2]! + Gr[0]! = pk + BitVec.ofNat 64 (pb + i) by rw [h2, h0]; bv_omega]
  rw [List.getElem_map]
  ihave Mk := Kk $$ %(BitVec.ofNat 8 ks[pb + i]) Pk
  rw [show (ks.map (BitVec.ofNat 8)).set (pb + i) (BitVec.ofNat 8 ks[pb + i]) = ks.map (BitVec.ofNat 8) by
    rw [← List.map_set, List.set_getElem_self]]
  have g7 : (f .GPR)[7]! = BitVec.ofNat 64 ks[pb + i] := by
    xreg; apply BitVec.eq_of_toNat_eq; simp; omega
  -- mov %dil,0x194(%rbx,%rax,1)
  have hadr2 : Gr[3]! + Gr[0]! + 404#64 = j + 404#64 + BitVec.ofNat 64 i := by
    rw [h3, h0, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 i), ← BitVec.add_assoc]
  ihave ⟨Bk, Kb⟩ := xgs_b8_set (a := j + 404#64) (xgsSK ks pb sk0 i) i hi4 $$ Sk
  obtain ⟨y, hy⟩ : ∃ v : BitVec 8, v = BitVec.ofNat 8 ks[pb + i] := ⟨_, rfl⟩
  xstep Hc with Bk writes (bytesOf 1 y)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [hadr2])
  all_goals try pside
  all_goals try (rw [g7, hy]; apply BitVec.eq_of_toNat_eq; simp; omega)
  all_goals try (subst hy; rw [g7]; apply BitVec.eq_of_toNat_eq; simp; omega)
  all_goals try ((try subst hy); simp only [List.getElem_map]; exact writes_store _)
  all_goals try ((try subst hy); have e := List.getElem_map (f := BitVec.ofNat 8) (l := ks) (i := pb + i) (by simpa using hik); rw [e]; exact writes_store (n := 1) _)
  · (try subst hy); simp only [List.getElem_map]
    exact hdat.store (n := 1) (by simp [bytesOf]) (by decide) _
  subst hy
  ihave Sk := Kb $$ %(ks[pb + i]) Bk
  have hkk : ks.getD (pb + i) 0 = ks[pb + i] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hik]
  have e1 : (xgsSK ks pb sk0 i).set i ks[pb + i] = xgsSK ks pb sk0 (i + 1) := by rw [xgsSK, hkk]
  rw [e1]
  -- mov (%r8,%rax,8),%rdi
  ihave ⟨Pa, Ka⟩ := xgl_mset64 (k := pb + i) hiw $$ Ma
  have hadr3 : pa + BitVec.ofNat 64 (8 * pb) + BitVec.ofNat 64 i <<< 3#2 =
      pa + BitVec.ofNat 64 (8 * (pb + i)) := by
    rw [xfb_sh3 i (by omega)]; bv_omega
  rw [ptsN_eq_bytes 8 (pa + BitVec.ofNat 64 (8 * (pb + i))) ws[pb + i]]
  xstep Hc with Pa (v := ws[pb + i])
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h8, h0, hadr3])
  all_goals try pside
  rw [← ptsN_eq_bytes 8 (pa + BitVec.ofNat 64 (8 * (pb + i))) ws[pb + i]]
  ihave Ma := Ka $$ %(ws[pb + i]) Pa
  rw [List.set_getElem_self]
  have g7' : (f .GPR)[7]! = ws[pb + i] := by xreg
  -- mov %rdi,0x198(%rbx,%rax,8)
  have hadr4 : j + BitVec.ofNat 64 i <<< 3#2 + 408#64 = j + 408#64 + BitVec.ofNat 64 (8 * i) := by
    rw [xfb_sh3 i (by omega)]; ac_rfl
  ihave ⟨Pw, Kw⟩ := xgs_w64_set (a := j + 408#64) (xgsSA ws pb sa0 i) i hi4' $$ Sa
  rw [ptsN_eq_bytes 8 (j + 408#64 + BitVec.ofNat 64 (8 * i)) _]
  obtain ⟨w, hw⟩ : ∃ v : BitVec 64, v = ws[pb + i] := ⟨_, rfl⟩
  xstep Hc with Pw writes (bytesOf 8 w)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h3, h0, hadr4])
  all_goals try pside
  all_goals try (rw [g7', hw])
  all_goals try (subst hw; rw [g7'])
  all_goals try ((try subst hw); exact hdat.store (n := 8) (by simp [bytesOf]) (by decide) _)
  subst hw
  ihave Pw := ptsN_of_bytes $$ Pw
  ihave Sa := Kw $$ %(ws[pb + i]) Pw
  have haa : ws.getD (pb + i) 0 = ws[pb + i] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw]
  have e2 : (xgsSA ws pb sa0 i).set i ws[pb + i] = xgsSA ws pb sa0 (i + 1) := by rw [xgsSA, haa]
  rw [e2]
  -- add $1,%rax; cmp %eax,%esi; jg
  xstep Hc
  have k0 : gpr32 f 0 = BitVec.ofNat 32 (i + 1) := by
    unfold gpr32; xreg; rw [h0]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have k6 : gpr32 f 6 = BitVec.ofNat 32 c := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [k6, k0] at hzf hsf hof
  xstep Hc
  have r0 : (f .GPR)[0]! = BitVec.ofNat 64 (i + 1) := by
    xreg; rw [h0]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have hreg : ∀ r, r ≠ 0 → r ≠ 7 → (f .GPR)[r]! = Gr[r]! := by
    intro r a b; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have hj := xgs_jg c (i + 1) (by omega) (by omega)
  split at hrip
  · rename_i hc; have hc := hj.1 hc
    iapply ih (i + 1) f (by omega) (by omega) hcfg hrip r0 (by rw [hreg 2 (by decide) (by decide), h2])
      (by rw [hreg 8 (by decide) (by decide), h8]) (by rw [hreg 3 (by decide) (by decide), h3])
      (by rw [hreg 6 (by decide) (by decide), h6]) $$ Hc Mk Ma Sk Sa
    iintro %g' %⟨hc', hr', hi'⟩ Mk Ma Sk Sa
    iapply K $$ %g' %⟨hc', hr', fun r a b => by rw [hi' r a b, hreg r a b]⟩ Mk Ma Sk Sa
  · rename_i hc; have hc := mt hj.2 hc
    have hic : i + 1 = c := by omega
    rw [hic]
    iapply K $$ %f %⟨hcfg, hrip, hreg⟩ Mk Ma Sk Sa

omit G in
theorem xgsSK_getD (ks : List Nat) (pb : Nat) (s0 : List Nat) (c : Nat) (hc : c ≤ s0.length) (k : Nat) :
    (xgsSK ks pb s0 c).getD k 0 = if k < c then ks.getD (pb + k) 0 else s0.getD k 0 := by
  induction c with
  | zero => simp [xgsSK]
  | succ c ih =>
    have hl := xgsSK_len ks pb s0 c
    simp only [xgsSK, List.getD_eq_getElem?_getD, List.getElem?_set] at ih ⊢
    by_cases hk : c = k
    · subst hk; rw [if_pos rfl, if_pos (by omega), if_pos (by omega)]; simp
    · rw [if_neg hk, ih (by omega)]
      by_cases h1 : k < c
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]

omit G in
theorem xgsSA_getD (ws : List (BitVec 64)) (pb : Nat) (s0 : List (BitVec 64)) (c : Nat) (hc : c ≤ s0.length)
    (k : Nat) : (xgsSA ws pb s0 c).getD k 0 = if k < c then ws.getD (pb + k) 0 else s0.getD k 0 := by
  induction c with
  | zero => simp [xgsSA]
  | succ c ih =>
    have hl := xgsSA_len ws pb s0 c
    simp only [xgsSA, List.getD_eq_getElem?_getD, List.getElem?_set] at ih ⊢
    by_cases hk : c = k
    · subst hk; rw [if_pos rfl, if_pos (by omega), if_pos (by omega)]; simp
    · rw [if_neg hk, ih (by omega)]
      by_cases h1 : k < c
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]

omit G in
theorem xgs_vinv_snap {i : Jit.JIn} {s : Jit.JS} (hv : XVInv i s) {c : Nat} (hc : c ≤ 4) :
    XVInv i { s with spb := s.pb, spk := xgsSK s.pkind s.pb s.spk c, spa := xgsSA s.parg s.pb s.spa c } := by
  obtain ⟨h1, -, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hv
  have h5' : s.spk.length = 4 := h5
  have h6' : s.spa.length = 4 := h6
  refine ⟨h1, h1, h3, h4, ?_, ?_, h7, xgsSK_lt _ _ _ h7 h8 c, h9, ?_⟩
  · show (xgsSK s.pkind s.pb s.spk c).length = 4; rw [xgsSK_len, h5']
  · show (xgsSA s.parg s.pb s.spa c).length = 4; rw [xgsSA_len, h6']
  · intro k hk
    dsimp only at hk ⊢
    rw [xgsSK_getD _ _ _ c (by omega)] at hk
    rw [xgsSA_getD _ _ _ c (by omega)]
    split at hk
    · rw [if_pos (by assumption)]; exact h9 _ hk
    · rw [if_neg (by assumption)]; exact h10 _ hk

/-- The virtual stack fields for the snapshot: any `c ≤ NPOOL` snapshot steps close it. -/
theorem xgs_vsnap {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ⌜XVInv e.i s⌝ ∗ ∃ pk pa : Addr,
      ptsN (e.j + 380#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.pb) ∗
      ptsN (e.j + 384#64) (.own 1) rwPerm 8 pk ∗ mblock pk s.pkind.length (s.pkind.map (BitVec.ofNat 8)) ∗
      ptsN (e.j + 392#64) (.own 1) rwPerm 8 pa ∗ mblock pa (8 * s.parg.length) (wordsBytes s.parg) ∗
      ptsN (e.j + 400#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.spb) ∗
      bytesAt (e.j + 404#64) rwPerm (s.spk.map (BitVec.ofNat 8)) ∗
      bytesAt (e.j + 408#64) rwPerm (wordsBytes s.spa) ∗
      (∀ c : Nat, ⌜c ≤ 4⌝ -∗ ptsN (e.j + 380#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.pb) -∗
        ptsN (e.j + 384#64) (.own 1) rwPerm 8 pk -∗ mblock pk s.pkind.length (s.pkind.map (BitVec.ofNat 8)) -∗
        ptsN (e.j + 392#64) (.own 1) rwPerm 8 pa -∗ mblock pa (8 * s.parg.length) (wordsBytes s.parg) -∗
        ptsN (e.j + 400#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.pb) -∗
        bytesAt (e.j + 404#64) rwPerm ((xgsSK s.pkind s.pb s.spk c).map (BitVec.ofNat 8)) -∗
        bytesAt (e.j + 408#64) rwPerm (wordsBytes (xgsSA s.parg s.pb s.spa c)) -∗
        xgW e n sp { s with spb := s.pb, spk := xgsSK s.pkind s.pb s.spk c,
                            spa := xgsSA s.parg s.pb s.spa c }) := by
  iintro HW
  ihave ⟨%ht, HV, Kv⟩ := xgW_virt $$ HW
  unfold xjVirt
  icases HV with ⟨%pk, %pa, %hv, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩
  isplitr; · ipureintro; exact hv
  iexists pk, pa
  iframe H2 H3 H4 H5 H6 H7 H8 H9
  iintro %c %hc H2 H3 H4 H5 H6 H7 H8 H9
  iapply Kv $$ %s.virt %s.pb %s.pkind %s.parg %s.pb %(xgsSK s.pkind s.pb s.spk c)
    %(xgsSA s.parg s.pb s.spa c)
  iexists pk, pa
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H9
  ipureintro; exact xgs_vinv_snap hv hc

omit G in
theorem xgs_dsub (m pb : Nat) (hm : m < 2 ^ 31) (hpb : pb < 2 ^ 31) :
    (BitVec.ofNat 32 m - BitVec.ofNat 32 pb).toInt = (m : Int) - pb := by
  rw [BitVec.toInt_sub, vsarith_ofNat_toInt m hm, vsarith_ofNat_toInt pb hpb]
  rw [Int.bmod_eq_of_le] <;> omega

theorem xgs_snap_eq (i : Jit.JIn) (d : Int) (F : Jit.JS) (c : Nat) (hc : c = min (d - F.pb).toNat 4) :
    Jit.xgsSnap i d F =
      { F with spb := F.pb, spk := xgsSK F.pkind F.pb F.spk c, spa := xgsSA F.parg F.pb F.spa c } := by
  subst hc; unfold Jit.xgsSnap; exact xgs_snapN_eq _ i F

section
variable [SafeJIT.Holds gen_insn_spec.Stmt] [SafeJIT.Holds gen_stub_spec.Stmt]
  [SafeJIT.Holds flush_below_spec.Stmt]

set_option maxHeartbeats 32000000 in
/-- From `0x411478` (after `flush_below`): the snapshot, then `xgs_post`. -/
theorem xgs_snap {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {F t : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {pc : Nat} {R : Nat × Jit.JS}
    (hn : 76 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x411478#64) (h4 : (f .GPR)[4]! = sp - 88)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hpm : pm.r = true)
    (h3 : (f .GPR)[3]! = e.j) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 pc) (h15 : (f .GPR)[15]! = e.fp)
    (h14 : (f .GPR)[14]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc))
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)))
    (hw : e.fi.fc.Walk pc) (hpc : pc < e.fi.fc.len)
    (hl : F.buf.length + 8192 < 2 ^ 29) (hF : F.fix.length < 2 ^ 26)
    (ht : t = Jit.xgsSnap e.i (e.fi.fc.depthAt pc) F)
    (hR : R = (opSize (e.fi.fc.byte pc) + (Jit.xgsB3 e.i pc (e.fi.fc.byte pc) (e.fi.fc.depthAt pc) t).1,
      let U := (Jit.xgsB3 e.i pc (e.fi.fc.byte pc) (e.fi.fc.depthAt pc) t).2
      { U with pcMap := (Jit.xgsClr U.pcMap (pc + 1)
          (opSize (e.fi.fc.byte pc) + (Jit.xgsB3 e.i pc (e.fi.fc.byte pc) (e.fi.fc.depthAt pc) t).1 - 1)) })) :
    ⊢ codeAt 0x411360#64 xgsCode -∗ gP e Φ -∗ xgsSl (sp - 88) (BitVec.ofNat 32 (e.fi.fc.byte pc)) -∗
      xgW e (n - 11) (sp - 88) F -∗
      xgsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes R.1 f'⌝ ∗ xgW e n sp R.2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs HW Hfr
  ihave #Hfn := gP_fn $$ HP
  ihave #Hro := xgins_fnro $$ Hfn
  ipure Hro
  obtain ⟨hcw, hWW, -, -, -⟩ := Hro
  obtain ⟨hd0, hdM⟩ := xgs_dwalk _ hcw hWW hw hpc
  have hMS : e.fi.fc.maxStack ≤ 30001 := hcw.2.2.2.1
  rw [xgs_snap_eq _ _ _ _ rfl] at ht
  subst ht
  ihave ⟨%hv, %pk, %pa, Hpb, Hpk, Mk, Hpa, Ma, Hsb, Sk, Sa, Kv⟩ := xgs_vsnap $$ HW
  have hpb : F.pb < 2 ^ 31 := hv.1
  have hkl : F.pkind.length = max e.fi.fc.maxStack 1 := by rw [hv.2.2.1, e.hfc]
  have hal2 : F.parg.length = max e.fi.fc.maxStack 1 := by rw [hv.2.2.2.1, e.hfc]
  have hk4 : F.spk.length = 4 := hv.2.2.2.2.1
  have ha4 : F.spa.length = 4 := hv.2.2.2.2.2.1
  have hkx : ∀ x ∈ F.pkind, x < 4 := hv.2.2.2.2.2.2.1
  obtain ⟨m, hm⟩ : ∃ m : Nat, e.fi.fc.depthAt pc = m := ⟨(e.fi.fc.depthAt pc).toNat, by omega⟩
  rw [hm] at h14 hdM
  generalize hG : f .GPR = G0 at *
  -- movslq 0x17c(%rbx),%rdx
  rw [ptsN_eq_bytes 4 (e.j + 380#64) (BitVec.ofNat 32 F.pb)]
  xstep Hc with Hpb (v := BitVec.ofNat 32 F.pb)
  all_goals try (rw [h3])
  all_goals try pside
  have a2 : (f .GPR)[2]! = BitVec.ofNat 64 F.pb := by xreg; exact xfb_sext _ hpb
  have a14 : gpr32 f 14 = BitVec.ofNat 32 m := by
    unfold gpr32; xreg; rw [h14, BitVec.ofInt_natCast]
  -- mov %r14d,%eax; mov $4,%esi
  xstep Hc
  xstep Hc
  have b0 : gpr32 f 0 = BitVec.ofNat 32 m := by
    unfold gpr32; xreg; rw [a14]; apply BitVec.eq_of_toNat_eq; simp
  have b2 : gpr32 f 2 = BitVec.ofNat 32 F.pb := by
    unfold gpr32; xreg; rw [xfb_sext _ hpb]; apply BitVec.eq_of_toNat_eq; simp; try omega
  -- sub %edx,%eax
  xstep Hc
  simp only [b0, b2] at hgpr hzf hsf hpf hcf hof
  have hXt := xgs_dsub m F.pb (by omega) hpb
  generalize hX : BitVec.ofNat 32 m - BitVec.ofNat 32 F.pb = X at *
  have c0 : gpr32 f 0 = X := by
    unfold gpr32; xreg; apply BitVec.eq_of_toNat_eq; simp
  have c6 : gpr32 f 6 = 4#32 := by unfold gpr32; xreg; rfl
  have c2 : (f .GPR)[2]! = BitVec.ofNat 64 F.pb := by xreg; exact xfb_sext _ hpb
  have c3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have c2' : gpr32 f 2 = BitVec.ofNat 32 F.pb := by
    unfold gpr32; rw [c2]; apply BitVec.eq_of_toNat_eq; simp; try omega
  -- mov %edx,0x190(%rbx)
  rw [ptsN_eq_bytes 4 (e.j + 400#64) (BitVec.ofNat 32 F.spb)]
  obtain ⟨y, hy⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 F.pb := ⟨_, rfl⟩
  xstep Hc with Hsb writes (bytesOf 4 y)
  all_goals try (rw [c3])
  all_goals try (rw [h3])
  all_goals try pside
  all_goals try (rw [c2, hy]; apply BitVec.eq_of_toNat_eq; simp; try omega)
  all_goals try ((try subst hy); rw [c2']; exact hdat.store (n := 4) (by simp [bytesOf]) (by decide) _)
  subst hy
  ihave Hsb := ptsN_of_bytes $$ Hsb
  have d2 : (f .GPR)[2]! = BitVec.ofNat 64 F.pb := by xreg; exact xfb_sext _ hpb
  have d3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have d4 : (f .GPR)[4]! = sp - 88 := by xreg; exact h4
  have d5 : (f .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact h5
  have d12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact h12
  have d14 : (f .GPR)[14]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; rw [h14, hm]
  have d15 : (f .GPR)[15]! = e.fp := by xreg; exact h15
  have d0 : (f .GPR)[0]!.setWidth 32 = X := by xreg; apply BitVec.eq_of_toNat_eq; simp
  have d6 : (f .GPR)[6]!.setWidth 32 = 4#32 := by xreg; rfl
  clear hgpr
  generalize hG1 : f .GPR = G1 at d0 d2 d3 d4 d5 d6 d12 d14 d15
  have q0 : gpr32 f 0 = X := by unfold gpr32; rw [hG1]; exact d0
  have q6 : gpr32 f 6 = 4#32 := by unfold gpr32; rw [hG1]; exact d6
  -- cmp %esi,%eax
  xstep Hc
  have r0 : gpr32 f 0 = X := by unfold gpr32; rw [hgpr]; exact d0
  have r6 : gpr32 f 6 = 4#32 := by unfold gpr32; rw [hgpr]; exact d6
  -- cmovle %eax,%esi
  xstep Hc
  have e0 : gpr32 f 0 = X := by unfold gpr32; xreg; exact d0
  have e6 : 0 < X.toInt →
      (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 (min (e.fi.fc.depthAt pc - F.pb).toNat 4) := by
    intro hXp
    xreg
    rw [q0, q6, r0, r6]
    have h4t : (4#32 : BitVec 32).toInt = 4 := by decide
    by_cases h4' : X.toInt ≤ 4
    · rw [if_pos ((vsarith_le_flags X 4#32).2 (by omega)), BitVec.setWidth_setWidth_of_le _ (by decide),
        BitVec.setWidth_eq, vsarith_toInt_eq X (min (e.fi.fc.depthAt pc - F.pb).toNat 4) (by omega) (by omega)]
    · rw [if_neg (mt (vsarith_le_flags X 4#32).1 (by omega)),
        show min (e.fi.fc.depthAt pc - F.pb).toNat 4 = 4 by omega]
      rfl
  have k2 : (f .GPR)[2]! = BitVec.ofNat 64 F.pb := by xreg; exact d2
  have k3 : (f .GPR)[3]! = e.j := by xreg; exact d3
  have k4 : (f .GPR)[4]! = sp - 88 := by xreg; exact d4
  have k5 : (f .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact d5
  have k12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact d12
  have k14 : (f .GPR)[14]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; exact d14
  have k15 : (f .GPR)[15]! = e.fp := by xreg; exact d15
  clear hgpr
  generalize hG2 : f .GPR = G2 at e6 k2 k3 k4 k5 k12 k14 k15
  -- test %eax,%eax; jle 0x4114cc
  xstep Hc
  xstep Hc
  simp only [e0] at hrip
  have hc4 : min (e.fi.fc.depthAt pc - F.pb).toNat 4 ≤ 4 := by omega
  have hcl : F.pb + min (e.fi.fc.depthAt pc - F.pb).toNat 4 ≤ max e.fi.fc.maxStack 1 ∨
      min (e.fi.fc.depthAt pc - F.pb).toNat 4 = 0 := by omega
  by_cases hX0 : X.toInt ≤ 0
  · rw [if_pos ((vsarith_test_flags X).2 hX0)] at hrip
    have hc0 : min (e.fi.fc.depthAt pc - F.pb).toNat 4 = 0 := by omega
    rw [hc0] at hR
    ispecialize Kv $$ %0 %(by omega)
    simp only [xgsSK, xgsSA]
    rw [show xgsSK F.pkind F.pb F.spk 0 = F.spk from rfl,
      show xgsSA F.parg F.pb F.spa 0 = F.spa from rfl] at hR
    ihave HW := Kv $$ Hpb Hpk Mk Hpa Ma Hsb Sk Sa
    iapply (xgs_post (f := f) (t := { F with spb := F.pb }) hn hcfg hrip (by rw [hgpr]; exact k4) hsp hs8 hal hpm
      (by rw [hgpr]; exact k3) (by rw [hgpr]; exact k5) (by rw [hgpr]; exact k15) (by rw [hgpr]; exact k14)
      (by rw [hgpr]; exact k12) hw hpc
      hl hF hR) $$ Hc HP Hs HW Hfr
  · rw [if_neg (mt (vsarith_test_flags X).1 hX0)] at hrip
    have hcp : 1 ≤ min (e.fi.fc.depthAt pc - F.pb).toNat 4 := by omega
    have g6 := e6 (by omega)
    generalize hcd : min (e.fi.fc.depthAt pc - F.pb).toNat 4 = cc at hR hc4 hcl g6 hcp
    -- mov 0x188(%rbx),%rax
    rw [ptsN_eq_bytes 8 (e.j + 392#64) pa]
    xstep Hc with Hpa (v := pa)
    all_goals try (rw [k3])
    all_goals try pside
    -- lea (%rax,%rdx,8),%r8; xor %eax,%eax
    xstep Hc
    xstep Hc
    -- add 0x180(%rbx),%rdx
    rw [ptsN_eq_bytes 8 (e.j + 384#64) pk]
    xstep Hc with Hpk (v := pk)
    all_goals try (rw [k3])
    all_goals try pside
    have L := xgs_snap_loop (E := E) (Φ := Φ) (j := e.j) (pk := pk) (pa := pa) (ks := F.pkind) (ws := F.parg)
      (sk0 := F.spk) (sa0 := F.spa) (pb := F.pb) (L1 := F.pkind.length) (L2 := 8 * F.parg.length)
      hc4 hk4 ha4 (by omega) (by omega) hkx hpb cc 0 f (by omega) (by omega) hcfg hrip
      (by xreg; try rfl) (by xreg; rw [k2, BitVec.add_comm]) (by xreg; rw [k2, xfb_sh3 _ hpb]) (by xreg; exact k3)
      (by xreg; exact g6)
    rw [show xgsSK F.pkind F.pb F.spk 0 = F.spk from rfl,
      show xgsSA F.parg F.pb F.spa 0 = F.spa from rfl] at L
    iapply L $$ Hc Mk Ma Sk Sa
    iintro %g %⟨cg, pg, gk⟩ Mk Ma Sk Sa
    ihave HW := Kv $$ %_ %hc4 Hpb Hpk Mk Hpa Ma Hsb Sk Sa
    have gr : ∀ r, r ≠ 0 → r ≠ 7 → r ≠ 2 → r ≠ 8 → (g .GPR)[r]! = G2[r]! := by
      intro r h0 h7 h2 h8
      rw [gk r h0 h7, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have hP := xgs_post (E := E) (Φ := Φ) (f := g) (pc := pc) (R := R) (ra := ra) (dq := dq) (Gr := Gr)
      (t := { F with spb := F.pb, spk := xgsSK F.pkind F.pb F.spk cc, spa := xgsSA F.parg F.pb F.spa cc }) hn cg pg
      (by rw [gr 4 (by decide) (by decide) (by decide) (by decide)]; exact k4) hsp hs8 hal hpm
      (by rw [gr 3 (by decide) (by decide) (by decide) (by decide)]; exact k3)
      (by rw [gr 5 (by decide) (by decide) (by decide) (by decide)]; exact k5)
      (by rw [gr 15 (by decide) (by decide) (by decide) (by decide)]; exact k15)
      (by rw [gr 14 (by decide) (by decide) (by decide) (by decide)]; exact k14)
      (by rw [gr 12 (by decide) (by decide) (by decide) (by decide)]; exact k12) hw hpc
      hl hF hR
    iapply hP $$ Hc HP Hs HW Hfr

end
