import SafeJIT.X86.Sep.PropGetBase

set_option linter.unusedSectionVars false
/-! `rt_get_prop` (`0x4080a0`): the slow (cache miss) and error paths. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

set_option maxHeartbeats 16000000 in
/-- The slow path of `rt_get_prop` (`0x4080fd`, the object in RDI and its shape in R8): look the
property up in the shape and, when found, fill the inline cache. -/
theorem gp_slow {E : CoPset} {Φ : Byte → IP} {f : Regs} {Gr : Vector (BitVec 64) 16} {sp ra : Addr}
    {dq' : DFrac} {pm' : Perm} {ic p sh d : Addr} {n cap : Nat} {ns : List Nat}
    {vs : List (BitVec 64)} {rest : List Byte} {w0 w1 : BitVec 64} {w3 : BitVec 32}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x4080fd#64) (h4 : (f .GPR)[4]! = sp)
    (h6 : (f .GPR)[6]! = ic) (h7 : (f .GPR)[7]! = p) (h8 : (f .GPR)[8]! = sh)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) (hvs : vs.length = ns.length)
    (hns : ns.length ≤ 8192) :
    ⊢ codeAt 0x4080a0#64 gpCode -∗ □ shapeAt sh ns -∗ □ ([∗list] v ∈ vs, valOk v) -∗
      □ icOk n w0 w1 w3 -∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ mblock d (8 * cap) (wordsBytes vs ++ rest) -∗
      ptsN ic (.own 1) rwPerm 8 w0 -∗ ptsN (ic + 8#64) (.own 1) rwPerm 8 w1 -∗
      ptsN (ic + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗ ptsN (ic + 20#64) (.own 1) rwPerm 4 w3 -∗
      bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ valOk (f' .GPR)[0]! -∗ icCell ic n -∗
        ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ mblock d (8 * cap) (wordsBytes vs ++ rest) -∗
        bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Hsa #Hvs #Hok Hdp Hm Hi0 Hi1 Hi2 Hi3 Hra K
  generalize hG : f .GPR = G0 at *
  subst h4 h6 h7 h8
  rw [ptsN_eq_bytes 4 (G0[6]! + 16#64)]
  xstep Hc with Hi2 (v := BitVec.ofNat 32 n)
  gside
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have g1 : ∀ i, i ≠ 0 → i ≠ 1 → (f .GPR)[i]! = G0[i]! := by
    intro i h0 h1; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have g0 : (f .GPR)[0]! = G0[8]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  clear e1 e2 hgpr
  rw [← ptsN_eq_bytes 4 (G0[6]! + 16#64)]
  iapply (gp_loop ns f G0[8]! (by omega) hcfg hrip g0) $$ Hc Hsa
  iintro %f' %⟨hc', hk', hr'⟩
  have g' : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (f' .GPR)[i]! = G0[i]! := by
    intro i h0 h1 h2; rw [hk' i h0 h2, g1 i h0 h1]
  have hk2 : ∀ i ∈ calleeSaved, (f' .GPR)[i]! = Gr[i]! := by
    intro i hi; simp [calleeSaved] at hi
    rw [g' i (by omega) (by omega) (by omega)]; exact hk i (by simp [calleeSaved]; omega)
  have h4' : (f' .GPR)[4]! = G0[4]! := g' 4 (by decide) (by decide) (by decide)
  rcases hr' with hr' | ⟨hr', m, hm, h0'⟩
  · iapply (gp_undef hpr' hc' hr' h4' hk2) $$ Hc Hra
    iintro %f'' %hx Hv Hra
    iapply K $$ %f'' %hx Hv [Hi0 Hi1 Hi2 Hi3] Hdp Hm Hra
    unfold icCell; iexists w0, w1, w3; iframe; iexact Hok
  clear hk' g1 hrip hcfg
  generalize hG1 : f' .GPR = G1 at *
  have hmv : m < vs.length := by omega
  unfold mblock
  icases Hm with ⟨%hmb, Hbh, Hbp, Hb⟩
  ihave ⟨He, Hbc⟩ := arr_elem vs rest m d hmv $$ Hb
  rw [ptsN_eq_bytes 8 (G0[7]! + 16#64) d]
  xstep Hc with Hdp (v := d)
  all_goals pl_noniris (try (rw [g' 7 (by decide) (by decide) (by decide)]))
  all_goals pl_noniris pside
  have e3 := hgpr
  have hw32 : BitVec.setWidth 32 (BitVec.ofNat 64 m) = BitVec.ofNat 32 m := by
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  have g6 := g' 6 (by decide) (by decide) (by decide)
  rw [ptsN_eq_bytes 4 (G0[6]! + 20#64) w3]
  xstep Hc with Hi3 writes (bytesOf 4 (BitVec.ofNat 32 m))
  all_goals pl_noniris (try (simp (disch := decide) only [gpr32, e3, h0', hw32, g6,
    vector_set!_getElem!_ne] at *))
  all_goals pl_noniris pside
  have e4 := hgpr
  xstep Hc
  have hsx : BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 m)) = BitVec.ofNat 64 m := by
    have key : ∀ x : BitVec 64, x < 8192#64 → BitVec.signExtend 64 (BitVec.setWidth 32 x) = x := by
      intro x; bv_decide
    exact key _ (by rw [BitVec.lt_def]; simp; omega)
  have g5 : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (f .GPR)[i]! = G0[i]! := by
    intro i h0 h1 h2; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact g' i h0 h1 h2
  have h50 : (f .GPR)[0]! = BitVec.ofNat 64 m := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, gpr32, e4,
      vector_set!_getElem!_ne, h0', hsx]
  have h52 : (f .GPR)[2]! = d := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
  clear e3 e4 hgpr
  generalize hG5 : f .GPR = G5 at *
  rw [ptsN_eq_bytes 8 G0[6]! w0]
  xstep Hc with Hi0 writes (bytesOf 8 G0[8]!)
  all_goals pl_noniris (try (simp (disch := decide) only [g5] at *))
  all_goals pl_noniris pside
  have e6 := hgpr
  rw [ptsN_eq_bytes 8 (G0[6]! + 8#64) w1]
  xstep Hc with Hi1 writes (bytesOf 8 0#64)
  all_goals pl_noniris (try (simp (disch := decide) only [e6, g5, vector_set!_getElem!_ne] at *))
  all_goals pl_noniris pside
  have e7 := hgpr
  have hsh : BitVec.ofNat 64 m <<< 3#2 = BitVec.ofNat 64 (8 * m) := by
    have key : ∀ x : BitVec 64, x <<< 3#2 = x * 8#64 := by intro x; bv_decide
    rw [key]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega
  rw [ptsN_eq_bytes 8 (d + BitVec.ofNat 64 (8 * m)) vs[m]]
  xstep Hc with He (v := vs[m])
  all_goals pl_noniris (try (simp (disch := decide) only [e7, e6, h50, h52, vector_set!_getElem!_ne] at *))
  all_goals pl_noniris (try (rw [hsh]))
  all_goals pl_noniris pside
  have h4f : (f .GPR)[4]! = G0[4]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g5 4 (by decide) (by decide) (by decide)
  have hkf : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi; simp [calleeSaved] at hi
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (by omega), g5 i (by omega) (by omega) (by omega)]
    exact hk i (by simp [calleeSaved]; omega)
  have h0f : (f .GPR)[0]! = vs[m] := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  iapply (gp_ret hpr' hcfg (Or.inr (Or.inl hrip)) h4f hkf) $$ Hc Hra
  iintro %f'' %⟨hx, h0''⟩ Hra
  ihave Hb := Hbc $$ He
  iapply K $$ %f'' %hx [] [Hi0 Hi1 Hi2 Hi3] Hdp [Hbh Hbp Hb] Hra
  · rw [h0'', h0f]
    iapply (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hmv)) $$ Hvs
  · unfold icCell
    iexists G0[8]!, 0#64, BitVec.ofNat 32 m
    rw [ptsN_eq_bytes 8 G0[6]!, ptsN_eq_bytes 8 (G0[6]! + 8#64), ptsN_eq_bytes 4 (G0[6]! + 20#64)]
    isplitl [Hi0]; · iexact Hi0
    isplitl [Hi1]; · iexact Hi1
    isplitl [Hi2]; · iexact Hi2
    isplitl [Hi3]; · iexact Hi3
    unfold icOk
    iright; iexists ns; isplit
    · iexact Hsa
    · ileft; ipureintro; refine ⟨rfl, ?_⟩
      simp; omega
  · iframe; ipureintro; exact hmb

omit G J HG in
theorem pg_pna : (propNamesA : Addr) = 0x43d340#64 := rfl

omit G J HG in
theorem pg_shl3 (n : Nat) (h : n < 2 ^ 32) : BitVec.ofNat 64 n <<< 3#2 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  try rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

variable [SafeJIT.Holds js_error_spec.Stmt]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- The error tail of `rt_get_prop` (`0x408153`, `null`/`undefined` receiver): never returns. -/
theorem gp_err {E : CoPset} {Φ : Byte → IP} {f : Regs} {sp : Addr} {pm : Perm} {n : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x408153#64) (h4 : (f .GPR)[4]! = sp)
    (hal : sp.toNat % 16 = 8) (hsl : 1592 ≤ sp.toNat)
    (hv : (f .GPR)[7]! = 0xfffa000000000002#64 ∨ (f .GPR)[7]! = 0xfffa000000000003#64) :
    ⊢ □ rtCtx pm -∗ □ propName n -∗ ptsN ((f .GPR)[6]! + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗
      slots (sp - 1584) 198 -∗ rtWorld -∗ Φ 1 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hpn Hn Hs HW HΦ
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := gp_code $$ Ht
  ihave #Htn := type_name_code $$ Ht
  ihave %hpm := rtCtx_pm $$ HC
  generalize hG : f .GPR = G0 at *
  unfold propName
  icases Hpn with ⟨%nm, %hn, #Hpa, #Hg⟩
  unfold gName
  icases Hg with ⟨%pn, %t, %hpn, #Hts⟩
  ihave ⟨Hs, Hf⟩ := (slots_split (a := sp - 1584) (b := sp - 16) 196 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 16 + 8 = sp - 8 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 8) w1]
  xstep Hc with H1 writes (bytesOf 8 G0[0]!)
  all_goals pl_noniris (try (simp (disch := decide) only [h4] at *))
  all_goals pl_noniris (try mside)
  have e1 := hgpr
  rw [ptsN_eq_bytes 4 (G0[6]! + 16#64)]
  xstep Hc with Hn (v := BitVec.ofNat 32 n)
  gside
  have e2 := hgpr
  have hpa : BitVec.setWidth 64 (BitVec.ofNat 32 n) <<< 3#2 + 4444992#64 =
      propNamesA + BitVec.ofNat 64 (8 * n) := by
    rw [show BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n by
      apply BitVec.eq_of_toNat_eq; simp; omega]
    rw [pg_shl3 _ (by omega), BitVec.add_comm, pg_pna]
  rw [ptsN_eq_bytes 8 (propNamesA + _), bytesOf_qword]
  xstep Hc with Hpa (v := nm)
  all_goals pl_noniris (try (rw [hpa]))
  all_goals pl_noniris (try (exact hdat.load8 hfit))
  all_goals pl_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  all_goals pl_noniris (try (simpa using (huser 0 (by simp [qword])).canonical))
  have e3 := hgpr
  have hs16 : (f .GPR)[4]! - 8 = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
    bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x408164#64 := ⟨_, rfl⟩
  rw [ptsN_eq_bytes 8 (sp - 16) w0]
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals pl_noniris (try (rw [hs16]))
  all_goals pl_noniris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs16]
  have h7c : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have h1c : (f .GPR)[1]! = nm := by
    rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  clear e1 e2 e3 hs16
  iapply (tyn_nullish (pm := rwPerm) (dq := .own 1) hcfg hrip rfl h4c rfl (by rw [h7c]; exact hv)) $$ Htn H0
  iintro %f %⟨hc2, hr2, h42, h02, hk2⟩ H0
  rw [h7c] at h02
  have h12 : (f .GPR)[1]! = nm := by rw [hk2 1 (by decide) (by decide) (by decide), h1c]
  clear hrip hcfg hgpr hzf hsf hpf hcf hof hzmm h7c h1c h4c hk2
  rw [hra1] at hr2
  generalize hG2 : f .GPR = G2 at *
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  xstep Hc
  gfix
  have e4 := hgpr
  have hs16 : (f .GPR)[4]! - 8 = sp - 16 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h42]
    bv_omega
  rw [← bytesOf_qword ra1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x408176#64 := ⟨_, rfl⟩
  generalize hG3 : f .GPR = G3 at *
  xstep Hc with H0 writes (bytesOf 8 ra2)
  all_goals pl_noniris (try (rw [hs16]))
  all_goals pl_noniris (try (subst hra2; mside))
  rw [bytesOf_qword ra2]
  have h4c : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs16]
  have h7c : (f .GPR)[7]! = 0x418aa8#64 := by
    simp (disch := decide) only [hgpr, e4, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try rfl
  have h6c : (f .GPR)[6]! = tynN G0[7]! := by
    simp (disch := decide) only [hgpr, e4, vector_set!_getElem!_ne, vector_set!_getElem!_self, h02]
  have h2c : (f .GPR)[2]! = nm := by
    simp (disch := decide) only [hgpr, e4, vector_set!_getElem!_ne, vector_set!_getElem!_self, h12]
  ihave #HT := (rtCtx_ro.trans (tynN_ro G0[7]!)) $$ HC
  ihave ⟨%s, %⟨ha, h37, hsl'⟩, %h0s, HT2⟩ := (show tyName pm (tynN G0[7]!) ⊢ iprop(∃ s : List Byte, ⌜tynN G0[7]! ≠ 0 ∧ (37 : Byte) ∉ s ∧
    s.length < 2 ^ 32⌝ ∗ ⌜(0 : Byte) ∉ s⌝ ∗ bytesQ (tynN G0[7]!) .discard pm (s ++ [0])) from .rfl) $$ HT
  ihave ⟨%h0t, Htb⟩ := (show cstrQ nm .discard pn t ⊢ iprop(⌜(0 : Byte) ∉ t⌝ ∗ bytesQ nm .discard pn (t ++ [0]))
    from .rfl) $$ Hts
  iapply wp_cstr_len $$ Htb
  iintro %htl -
  ihave ⟨%ss2, %l2, %⟨hd, hl2⟩, H2s⟩ := gpName_str nm [] hpn $$ Hts
  ihave #Hm := geErr_msg $$ HC
  unfold rtWorld
  icases HW with ⟨%os, Hos, HSt, -, -, -, Hb, Hd, -⟩
  have M := js_error_spec' (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (os := os) (pf := pm) (po := pm) (dqf := .discard) (dqo := .discard) (fs := geErrF) (O := [])
    (ss := ⟨tynN G0[7]!, .discard, pm, s⟩ :: ss2) (args := [(f .GPR)[6]!, (f .GPR)[2]!]) hcfg hrip rfl
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) hpm hpm
    (by decide +kernel) (by decide +kernel)
    (fun R hR => gpErr_vaF (hR.2.1 1 (by decide) (by decide)) (hR.2.1 2 (by decide) (by decide)))
    ⟨_, by rw [h6c, h2c]; exact gpErr_fmt _ _ [] s ss2 l2 ha hpm h0s hd, by
      simp only [geErrPre, geErrMid, geErrPost, sb]; simp; omega⟩
  rw [h4c, h7c, show sp - 16 - 1568 = sp - 1584 by bv_omega] at M
  iapply M $$ HC Hs Hos HSt Hm [] [HT2 H2s] Hb Hd HΦ H0
  · simp only [argsAt]; iempintro
  · simp only [strsAt]
    isplitl [HT2]; · iexact HT2
    iexact H2s

end heap

end SafeJIT.X86.Sep
