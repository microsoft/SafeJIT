import SafeJIT.RV.Jit.GStepB

/-! # `gen_step`: one iteration of the main loop of `jit_compile` -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [GDeps]

omit G in
/-- What `checkFacts` keeps of the state before it. -/
theorem gCheckFacts_post (fv : BitVec 64) (i : JIn) (t : JS) (hw : StW t) :
    let r := (exec (checkFacts fv) i t).2
    r.pcMap.length = t.pcMap.length ∧ r.deoptExit = t.deoptExit ∧ r.epilogue = t.epilogue ∧ StW r := by
  intro r
  have h0 : Pre { snap t 0 with G := t.guards } t :=
    ⟨pfx_snap _ _ hw.1, List.prefix_refl _, by simp, hw.2⟩
  have h1 := triple_exec (checkFacts_spec fv _) i _ h0
  obtain ⟨⟨-, -, hL, hD, hE, -, hC, -⟩, -, -, hG⟩ := h1
  simp only [snap] at hL hD hE
  exact ⟨hL, hD, hE, hC.weak, hG⟩

/-- The continuation of `gen_step` in a reachable step, from the state `u` where the body starts. -/
abbrev stepK (e : GEnv) (Φ : Byte → IP) (n : Nat) (y f : Nat → BitVec 64) (pc op d : Nat) (u : JS) : IP :=
  iprop(∀ y', ⌜Clobbers y y' callerSaved ∧
      y' 10 = BitVec.ofNat 64 (opSize op + (exec (genBody pc op d) e.i u).1)⌝ -∗
    gW e n (y 2) (exec (clearPcMap (pc + 1) (opSize op + (exec (genBody pc op d) e.i u).1 - 1))
      e.i (exec (genBody pc op d) e.i u).2).2 -∗
    WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }})

omit G in
theorem gSextw_ofNat {a : Nat} (h : a < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a)) = BitVec.ofNat 64 a := by
  have : BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a) = BitVec.ofNat 32 a := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_mod_of_dvd]
  rw [this, sext_ofNat h]

set_option maxHeartbeats 32000000 in
/-- `gen_step+0xe8`: the `head` store, `virt_keep`, the `virt` flag, and the clamp of `keep`. -/
theorem step_vk {e : GEnv} {Φ : Byte → IP} {n : Nat} {f y x : Nat → BitVec 64} {v u : JS}
    {pc op d : Nat} {w0 : BitVec 64}
    (hn : 92 ≤ n) (hn' : n < 2 ^ 60) (hsp : (y 2).toNat % 16 = 0) (hT : Clobbers y x stepT)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (x2 : x 2 = y 2 - 96#64)
    (x8 : x 8 = BitVec.ofNat 64 pc) (x9 : x 9 = e.j) (x19 : x 19 = BitVec.ofNat 64 (4 * pc))
    (x23 : x 23 = BitVec.ofNat 64 d)
    (x18 : x 18 = BitVec.ofNat 64 (opSize op)) (x21 : x 21 = BitVec.ofNat 64 op)
    (x24 : x 24 = e.fp) (x22 : x 22 = BitVec.ofNat 64 d)
    (hop : e.fi.fc.byte pc = op) (hpc : pc < e.fi.fc.len) (hi : e.fi.fc.InstWF pc d)
    (hdd : e.fi.fc.depthAt pc = d) (hwf : e.fi.fc.CodeWF)
    (hnl : e.fi.fc.nlocals ≤ 65535) (hms : e.fi.fc.maxStack ≤ 30001) (hlen : e.fi.fc.len ≤ 65535)
    (hcs : e.i.consts = e.fi.consts) (hti : e.i.tgts = e.fi.tgts) (hics : e.i.ics = e.fi.icsP)
    (hu : u = { v with head := v.head.set pc v.buf.length })
    (hTL : TL e.i v) (hw : StW v) (hpl : v.pcMap.length = e.fi.fc.len)
    (hl : v.buf.length + 1300 < 2 ^ 28) (hde : v.deoptExit < 2 ^ 28) (hep : v.epilogue < 2 ^ 28)
    (hpbd : v.pb ≤ d)
    (hnx : pc + opSize op + (exec (genBody pc op d) e.i u).1 ≤ e.fi.fc.len) :
    ⊢ gP e Φ -∗ gW e (n - 12) (y 2 - 96#64) v -∗ stF y w0 -∗
      stepK e Φ n y f pc op d u -∗
      WP (AExpr.run ⟨&gen_step+0xe8#64, x, f⟩) {{ Φ }} := by
  iintro #HP HW HF K
  unfold gP stepK
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  unfold stepT at hT
  have hclT := hT
  clear hT
  have hfc := e.hfc
  have hdm : d ≤ e.fi.fc.maxStack := by
    have := depth_ms hwf (by rw [hdd]; omega); rw [hdd] at this; simpa using this
  ihave ⟨%ph, %w, %hph, Hph, Hw, Hl, HWk⟩ := gW_hdW (e := e) pc (v.buf.length : Int)
    (by rw [hfc]; exact hpc) ⟨by omega, by omega⟩ $$ HW
  sl_step Hc with Hph
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  sl_step Hc with Hl
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hw
  all_goals try ((try rfacts); bv_omega)
  ihave HW := HWk $$ Hph [Hw] Hl
  · rw [← gSw_lw]; iexact Hw
  rw [← hu]
  have hTLu : TL e.i u := by rw [hu]; exact hTL
  have hwu : StW u := by rw [hu]; exact hw
  have hplu : u.pcMap.length = e.fi.fc.len := by rw [hu]; exact hpl
  have hlu : u.buf.length + 1300 < 2 ^ 28 := by rw [hu]; exact hl
  have hdeu : u.deoptExit < 2 ^ 28 := by rw [hu]; exact hde
  have hepu : u.epilogue < 2 ^ 28 := by rw [hu]; exact hep
  have hpbu : u.pb ≤ d := by rw [hu]; exact hpbd
  clear hTL hw hpl hl hde hep hpbd
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hi0 := hi
  unfold FnCode.InstWF at hi0
  simp only [hop] at hi0
  obtain ⟨hop45, -⟩ := hi0
  obtain ⟨hjif, hbin⟩ := instWF_pops hi
  rw [hop] at hjif hbin
  have hTL' := hTLu
  unfold TL at hTL'; rw [hfc] at hTL'
  have hp := w_vkeep (e := e) (Φ := Φ) (n := n - 12) (y := z) (f := f) (s := u) (pc := pc) (op := op)
    (d := d) ⟨by rfacts, by rfacts, by rfacts; bv_omega, by rfacts⟩ (by rfacts) (by rfacts) (by rfacts)
    hop hpc (by omega) hop45 hjif (by simp only [hTL'.1]; omega) (by omega) hti
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts) rfl $$ HW
  iintro %y1 %⟨hcl, hr⟩ HW
  clear hp
  rcarry hcl
  rw [exec_virtKeep] at *
  rw [exec_virtKeep_fst] at hr
  have hk := keepC_le_d (i := e.i) (sty := u.stype) (pc := pc) hjif hbin
  have hk0 := St.keepC_nonneg (vkF e.i u.stype pc op d)
  have hk6 := keepC_le (vkF e.i u.stype pc op d)
  have hkg := vkF_ge (i := e.i) (sty := u.stype) (pc := pc) (op := op) (d := (d : Int)) (by omega)
  rw [genBody_split, bodyHd_eq pc op d e.i u hk] at hnx ⊢
  dsimp only at hnx ⊢
  have hkd := vkF_le (i := e.i) (sty := u.stype) (pc := pc) hjif hbin
  generalize vkF e.i u.stype pc op ↑d = k at *
  ihave ⟨Hv, HVk⟩ := gW_virt $$ HW
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hv
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  rw [hr, gVirtB k hkg (by omega)]
  ihave HW := HVk $$ %(decide (0 ≤ k)) Hv
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [hr, gSlt6 k hkg (by omega)]
  sl_cases c
  · sl_step Hc
    sl_step Hc
    sl_regs z2 hz2
    rcarry hz2
    iapply step_fl (y := y) (x := z2) (w := { u with virt := decide (0 ≤ k) }) (kc := (keepC k).toNat) hn hn' hsp
      (by unfold stepT; rret) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts)
      (by rfacts) (by rfacts; rw [keepC_of6 k (by simpa using c)]) (by rfacts) (by rfacts) (by rfacts) (by rfacts)
      hop hpc hi hdd hwf hnl hms hlen hcs hti hics hwu hplu hlu hdeu hepu
      hpbu (by omega) hnx $$ [] HW HF K
    unfold gP; iframe Hc HR HΦ Hfi
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs z2 hz2
    rcarry hz2
    have X11 : z2 11 = BitVec.ofNat 64 (keepC k).toNat := by
      rfacts
      exact gClampLo k hkg (by simpa using c)
    iapply step_fl (y := y) (x := z2) (w := { u with virt := decide (0 ≤ k) }) (kc := (keepC k).toNat) hn hn' hsp
      (by unfold stepT; rret) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts)
      (by rfacts) X11 (by rfacts) (by rfacts) (by rfacts) (by rfacts)
      hop hpc hi hdd hwf hnl hms hlen hcs hti hics hwu hplu hlu hdeu hepu
      hpbu (by omega) hnx $$ [] HW HF K
    unfold gP; iframe Hc HR HΦ Hfi

/-- `gW_pre`, together with `nguards` and the pending base (all kept open across the prologue). -/
theorem gW_pre3 {e : GEnv} {n : Nat} {sp : Addr} {s : JS} :
    gW e n sp s ⊢ ∃ p : Addr, ⌜p.toNat % 16 = 0 ∧ p.toNat + 4 * s.pcMap.length < 2 ^ 64 ∧ s.pb < 2 ^ 31⌝ ∗
      ptsN (e.j + 24#64) (.own 1) rwPerm 8 p ∗ bytesAt p rwPerm (codeBytes (s.pcMap.map (BitVec.ofInt 32))) ∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) ∗
      ptsN (e.j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.guards.length) ∗
      ptsN (e.j + 348#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.pb) ∗
      (∀ (g : List Nat) (pb' : Nat), ⌜(g = [] ∨ g = s.guards) ∧ pb' < 2 ^ 31⌝ -∗
        ptsN (e.j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 g.length) -∗
        ptsN (e.j + 348#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 pb') -∗
        ∀ P : List Int, ⌜P.length = s.pcMap.length⌝ -∗ ptsN (e.j + 24#64) (.own 1) rwPerm 8 p -∗
        bytesAt p rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗
        ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
        gW e n sp { s with pcMap := P, guards := g, pb := pb' }) := by
  iintro HW
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore jMaps jPcMap mblock jGuards
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, ⟨%vs, %hg, Hg, Hn, Ht⟩, HT, HV⟩, HF, HX,
    ⟨⟨%p, Hpp, ⟨%hm, M1, M2, Hb⟩⟩, HL⟩, HD, HB, %hTL⟩
  ihave ⟨Hlen, HJk⟩ := jBuf_len e.j _ $$ HJ
  ihave ⟨%hpb, Hp, HVk⟩ := jVirt_pb e.j $$ HV
  iexists p
  isplitr
  · ipureintro; exact ⟨hm.1, by have := hm.2.2.1; omega, hpb⟩
  iframe Hpp Hb Hlen Hn Hp
  iintro %g %pb' %⟨hgg, hpb'⟩ Hn Hp %P %hP Hpp Hb Hlen
  ihave HJ := HJk $$ Hlen
  ihave HV := HVk $$ %pb' %hpb' Hp
  iapply gW_close
  unfold gR jCore jMaps jPcMap mblock jGuards
  iframe Hs Hos HS He HA HJ HFl HT HV HF HX HD HB HL
  isplitl [Hg Hn Ht]
  · rcases hgg with rfl | rfl
    · iexists vs
      iframe Hg Hn Ht
      ipureintro; exact ⟨by simp, hg.2.1, by simp⟩
    · iexists vs
      iframe Hg Hn Ht
      ipureintro; exact hg
  isplitl [Hpp M1 M2 Hb]
  · iexists p
    rw [hP]
    iframe Hpp M1 M2 Hb
    ipureintro
    refine ⟨hm.1, hm.2.1, hm.2.2.1, ?_⟩
    rw [codeBytes_length]; simp [hP]
  · ipureintro; exact hTL


omit G in
theorem gPreInsn_pb (pc : Nat) (i : JIn) (s : JS) (h : 0 ≤ i.fc.depthAt pc) :
    (preInsn pc i s).pb ≤ (i.fc.depthAt pc).toNat := by
  unfold preInsn; dsimp only
  repeat' split
  all_goals simp_all [faState]
  all_goals omega

omit G in
theorem gPreInsn_fixW (pc : Nat) (i : JIn) (s : JS) (h : FixW s) : FixW (preInsn pc i s) := by
  show FixC 0 0 _ _; rw [(preInsn_fix pc i s).1, (preInsn_fix pc i s).2]; exact h

/-- The closing wand of `gW_pre3`. -/
abbrev gWk3 (e : GEnv) (n : Nat) (sp : Addr) (s : JS) (p : Addr) : IP :=
  iprop(∀ (g : List Nat) (pb' : Nat), ⌜(g = [] ∨ g = s.guards) ∧ pb' < 2 ^ 31⌝ -∗
    ptsN (e.j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 g.length) -∗
    ptsN (e.j + 348#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 pb') -∗
    ∀ P : List Int, ⌜P.length = s.pcMap.length⌝ -∗ ptsN (e.j + 24#64) (.own 1) rwPerm 8 p -∗
    bytesAt p rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗
    ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
    gW e n sp { s with pcMap := P, guards := g, pb := pb' })

set_option maxHeartbeats 32000000 in
/-- `gen_step+0xd8`: the `pc_map` entry, then (at a target) the checks of the loop facts. -/
theorem step_pm {e : GEnv} {Φ : Byte → IP} {n : Nat} {f y x : Nat → BitVec 64} {s t : JS}
    {pc op d : Nat} {p w0 : BitVec 64}
    (hn : 92 ≤ n) (hn' : n < 2 ^ 60) (hsp : (y 2).toNat % 16 = 0) (hT : Clobbers y x stepT)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (x2 : x 2 = y 2 - 96#64)
    (x8 : x 8 = BitVec.ofNat 64 pc) (x9 : x 9 = e.j) (x19 : x 19 = BitVec.ofNat 64 (4 * pc))
    (x23 : x 23 = BitVec.ofNat 64 d)
    (x18 : x 18 = BitVec.ofNat 64 (opSize op)) (x21 : x 21 = BitVec.ofNat 64 op)
    (x24 : x 24 = e.fp) (x22 : x 22 = BitVec.ofNat 64 d)
    (x15 : x 15 = p + BitVec.ofNat 64 (4 * pc)) (x14 : x 14 = e.fi.tgtP + BitVec.ofNat 64 pc)
    (hpa : p.toNat % 16 = 0) (hpp : p.toNat + 4 * t.pcMap.length < 2 ^ 64)
    (hop : e.fi.fc.byte pc = op) (hpc : pc < e.fi.fc.len) (hi : e.fi.fc.InstWF pc d)
    (hdd : e.fi.fc.depthAt pc = d) (hwf : e.fi.fc.CodeWF)
    (hnl : e.fi.fc.nlocals ≤ 65535) (hms : e.fi.fc.maxStack ≤ 30001) (hlen : e.fi.fc.len ≤ 65535)
    (hcs : e.i.consts = e.fi.consts) (hti : e.i.tgts = e.fi.tgts) (hics : e.i.ics = e.fi.icsP)
    (hu : preInsn pc e.i s = { t with pcMap := t.pcMap.set pc t.buf.length })
    (hTL : TL e.i s) (hw : FixW s) (hpl : s.pcMap.length = e.fi.fc.len)
    (hl : s.buf.length + 1800 < 2 ^ 28) (hde : s.deoptExit < 2 ^ 28) (hep : s.epilogue < 2 ^ 28)
    (hnx : pc + opSize op + (exec (genBody pc op d) e.i (preBody pc e.i s)).1 ≤ e.fi.fc.len) :
    ⊢ gP e Φ -∗
      ptsN (e.j + 24#64) (.own 1) rwPerm 8 p -∗ bytesAt p rwPerm (codeBytes (t.pcMap.map (BitVec.ofInt 32))) -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t.buf.length) -∗
      (∀ P : List Int, ⌜P.length = t.pcMap.length⌝ -∗ ptsN (e.j + 24#64) (.own 1) rwPerm 8 p -∗
        bytesAt p rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗
        ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t.buf.length) -∗
        gW e (n - 12) (y 2 - 96#64) { t with pcMap := P }) -∗
      stF y w0 -∗ stepK e Φ n y f pc op d (preBody pc e.i s) -∗
      WP (AExpr.run ⟨&gen_step+0xd8#64, x, f⟩) {{ Φ }} := by
  iintro #HP Hpp HB Hl HWk HF K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  unfold stepT at hT
  have hclT := hT
  clear hT
  have hfc := e.hfc
  have hd' : e.i.fc.depthAt pc = (d : Int) := by rw [hfc, hdd]
  have hdm : d ≤ e.fi.fc.maxStack := by
    have := depth_ms hwf (by rw [hdd]; omega); rw [hdd] at this; simpa using this
  have hpre := gPreInsn_pb pc e.i s (by omega)
  have hpfx := gPreInsn_fixW pc e.i s hw
  obtain ⟨k1, k2, k3, k4⟩ := gPreInsn_keep pc e.i s
  obtain ⟨-, f2⟩ := preInsn_fix pc e.i s
  have hT' := TL.preInsn pc hTL
  have htl : t.pcMap.length = s.pcMap.length := by
    have := congrArg (fun s => s.pcMap.length) hu
    simp only [List.length_set] at this
    rw [preInsn_len] at this; omega
  have hbl : t.buf = s.buf := by
    have := congrArg JS.buf hu; dsimp only at this; rw [f2] at this; exact this.symm
  have hpl' : pc < t.pcMap.length := by omega
  ihave ⟨Hw, HB⟩ := gCode_upd0 _ p pc (by simp; omega) $$ HB
  sl_step Hc with Hl
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  sl_step Hc with Hw
  all_goals try ((try rfacts); bv_omega)
  ihave HB : bytesAt p rwPerm (codeBytes ((t.pcMap.set pc (t.buf.length : Int)).map (BitVec.ofInt 32)))
    $$ [HB Hw]
  · rw [List.map_set, ← gSw_lw]; iapply HB $$ Hw
  ihave HW := HWk $$ %(t.pcMap.set pc (t.buf.length : Int)) %(by simp) Hpp HB Hl
  rw [← hu]
  ihave %⟨-, htl'⟩ := gRo_wf $$ Hfi
  ihave ⟨-, Hts⟩ := gRo_tgts $$ Hfi
  ihave ⟨Htb, -⟩ := bytesQ_read _ pc e.fi.tgtP (by omega) $$ Hts
  have hfp := e.hfp
  sl_step Hc with Htb
  all_goals try (rfacts <;> bv_omega)
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hwu : StW (preInsn pc e.i s) := ⟨hpfx, by simp [k4]⟩
  sl_cases c
  · have ht1 : e.i.tgts.getD pc 0 ≠ 0 := by
      rw [hti]; generalize e.fi.tgts.getD pc 0 = b at c ⊢; bv_omega
    ihave ⟨%pl, %hpl8, Hpl, Hlf, HLk⟩ := gW_lf (e := e) pc (by rw [hfc]; exact hpc) $$ HW
    sl_step Hc with Hpl
    all_goals try ((try rfacts); have := e.hj; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hlf
    all_goals try (rfacts; rw [shl3']; done)
    all_goals try (rfacts; rw [shl3']; bv_omega)
    all_goals try ((try rfacts); bv_omega)
    ihave HW := HLk $$ Hpl Hlf
    sl_step Hc
    sl_regs z2 hz2
    rcarry hz2
    have hp := w_checkFacts (e := e) (Φ := Φ) (n := n - 12) (y := z2) (f := f) (s := preInsn pc e.i s)
      (fv := e.i.lf.getD pc 0) (by omega) (by omega) ⟨by rfacts, by rfacts, by rfacts; bv_omega, by rfacts⟩
      (by rfacts) (by rw [f2]; omega)
    unfold GSpec gP at hp
    iapply hp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts) rfl $$ HW
    iintro %y1 %⟨hcl, -⟩ HW
    clear hp
    rcarry hcl
    sl_step Hc
    sl_regs z3 hz3
    rcarry hz3
    have hb : preBody pc e.i s = { (exec (checkFacts (e.i.lf.getD pc 0)) e.i (preInsn pc e.i s)).2 with
        head := (exec (checkFacts (e.i.lf.getD pc 0)) e.i (preInsn pc e.i s)).2.head.set pc
          (exec (checkFacts (e.i.lf.getD pc 0)) e.i (preInsn pc e.i s)).2.buf.length } := by
      unfold preBody; simp only [ne_eq, ht1, not_false_eq_true, if_true]
    obtain ⟨c1, c2, c3, c4⟩ := gCheckFacts_post (e.i.lf.getD pc 0) e.i (preInsn pc e.i s) hwu
    obtain ⟨-, -, cpb, -, -⟩ : _ ∧ _ ∧ (exec (checkFacts (e.i.lf.getD pc 0)) e.i (preInsn pc e.i s)).2.pb = (preInsn pc e.i s).pb ∧ _ ∧ _ :=
      triple_exec (FK.checkFacts_spec (preInsn pc e.i s).stype (preInsn pc e.i s).ssrc (preInsn pc e.i s).pb
        (preInsn pc e.i s).pkind (preInsn pc e.i s).parg (e.i.lf.getD pc 0)) e.i _ ⟨rfl, rfl, rfl, rfl, rfl⟩
    have cg := (checkFacts_grows (e.i.lf.getD pc 0)).le e.i (preInsn pc e.i s) (by rw [hfc]; exact hnl)
    have cTL := triple_execI (TL.checkFacts_spec (e.i.lf.getD pc 0)) e.i _ hT'
    iapply step_vk (y := y) (x := z3) (v := (exec (checkFacts (e.i.lf.getD pc 0)) e.i (preInsn pc e.i s)).2)
      (u := preBody pc e.i s) (op := op) (d := d)
      hn hn' hsp (by unfold stepT; rret) (by rfacts) (by rfacts) (by rfacts <;> bv_omega) (by rfacts)
      (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts)
      hop hpc hi hdd hwf hnl hms hlen hcs hti hics hb cTL c4
      (by rw [c1, k1, hpl]) (by rw [f2] at cg; omega) (by rw [c2, k2]; exact hde) (by rw [c3, k3]; exact hep)
      (by rw [cpb]; rw [hd'] at hpre; simpa using hpre) hnx $$ [] HW HF K
    unfold gP; iframe Hc HR HΦ Hfi
  · have ht0 : e.i.tgts.getD pc 0 = 0 := by
      rw [hti]; try simp only [Decidable.not_not] at c
      generalize e.fi.tgts.getD pc 0 = b at c ⊢; bv_omega
    have hb : preBody pc e.i s = { preInsn pc e.i s with
        head := (preInsn pc e.i s).head.set pc (preInsn pc e.i s).buf.length } := by
      unfold preBody; simp only [ht0, ne_eq, not_true_eq_false, if_false]
    iapply step_vk (y := y) (x := z) (v := preInsn pc e.i s) (u := preBody pc e.i s) (op := op) (d := d)
      hn hn' hsp (by unfold stepT; rret) (by rfacts) (by rfacts) (by rfacts <;> bv_omega) (by rfacts)
      (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts)
      hop hpc hi hdd hwf hnl hms hlen hcs hti hics hb hT' hwu
      (by rw [k1, hpl]) (by rw [f2]; omega) (by rw [k2]; exact hde) (by rw [k3]; exact hep)
      (by rw [hd'] at hpre; simpa using hpre) hnx $$ [] HW HF K
    unfold gP; iframe Hc HR HΦ Hfi

set_option maxHeartbeats 32000000 in
/-- `gen_step+0xbc`: at a target, `pb := d` and `forget_all`, then `+0xd8`. -/
theorem step_fa {e : GEnv} {Φ : Byte → IP} {n : Nat} {f y x : Nat → BitVec 64} {s : JS}
    {pc op d pb' : Nat} {w0 : BitVec 64}
    (hn : 92 ≤ n) (hn' : n < 2 ^ 60) (hsp : (y 2).toNat % 16 = 0) (hT : Clobbers y x stepT)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (x2 : x 2 = y 2 - 96#64)
    (x8 : x 8 = BitVec.ofNat 64 pc) (x9 : x 9 = e.j) (x19 : x 19 = BitVec.ofNat 64 (4 * pc))
    (x23 : x 23 = BitVec.ofNat 64 d)
    (x18 : x 18 = BitVec.ofNat 64 (opSize op)) (x21 : x 21 = BitVec.ofNat 64 op)
    (x24 : x 24 = e.fp) (x22 : x 22 = BitVec.ofNat 64 d)
    (hop : e.fi.fc.byte pc = op) (hpc : pc < e.fi.fc.len) (hi : e.fi.fc.InstWF pc d)
    (hdd : e.fi.fc.depthAt pc = d) (hwf : e.fi.fc.CodeWF)
    (hnl : e.fi.fc.nlocals ≤ 65535) (hms : e.fi.fc.maxStack ≤ 30001) (hlen : e.fi.fc.len ≤ 65535)
    (hcs : e.i.consts = e.fi.consts) (hti : e.i.tgts = e.fi.tgts) (hics : e.i.ics = e.fi.icsP)
    (hTL : TL e.i s) (hw : FixW s) (hpl : s.pcMap.length = e.fi.fc.len)
    (hl : s.buf.length + 1800 < 2 ^ 28) (hde : s.deoptExit < 2 ^ 28) (hep : s.epilogue < 2 ^ 28)
    (ht1 : e.i.tgts.getD pc 0 ≠ 0)
    (hnx : pc + opSize op + (exec (genBody pc op d) e.i (preBody pc e.i s)).1 ≤ e.fi.fc.len) :
    ⊢ gP e Φ -∗ gW e (n - 12) (y 2 - 96#64) { s with pcMap := s.pcMap.set pc (-1), guards := [], pb := pb' } -∗
      stF y w0 -∗ stepK e Φ n y f pc op d (preBody pc e.i s) -∗
      WP (AExpr.run ⟨&gen_step+0xbc#64, x, f⟩) {{ Φ }} := by
  iintro #HP HW HF K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  unfold stepT at hT
  have hclT := hT
  clear hT
  have hfc := e.hfc
  have hd' : e.i.fc.depthAt pc = (d : Int) := by rw [hfc, hdd]
  have hdm : d ≤ e.fi.fc.maxStack := by
    have := depth_ms hwf (by rw [hdd]; omega); rw [hdd] at this; simpa using this
  ihave ⟨%-, Hpb, HPk⟩ := gW_pb $$ HW
  sl_step Hc with Hpb
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  ihave HW := HPk $$ %d %(by omega) [Hpb]
  · rw [x23, show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 d) = BitVec.ofNat 32 d by
      apply BitVec.eq_of_toNat_eq; simp [Nat.mod_mod_of_dvd]; try omega]
    iexact Hpb
  sl_step Hc
  sl_step Hc
  sl_regs z6 hz6
  rcarry hz6
  have hp := w_forgetAll (e := e) (Φ := Φ) (n := n - 12) (y := z6) (f := f)
    (s := { s with pcMap := s.pcMap.set pc (-1), guards := [], pb := d }) (by omega) (by omega)
    ⟨by rfacts, by rfacts, by rfacts <;> bv_omega, by rfacts⟩ (by unfold TL at hTL ⊢; exact hTL)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  clear hp
  rcarry hcl
  rw [exec_forgetAll]
  ihave ⟨%p', %⟨hpa', hpp'⟩, Hpp, HB, Hl, HWk⟩ := gW_pre $$ HW
  ihave ⟨Ht, -⟩ := gRo_tgts $$ Hfi
  have hfp := e.hfp
  sl_step Hc with Hpp
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  sl_step Hc with Ht
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs z7 hz7
  rcarry hz7
  have hu : preInsn pc e.i s = { faState e.i { s with pcMap := s.pcMap.set pc (-1), guards := [], pb := d } with
      pcMap := (faState e.i { s with pcMap := s.pcMap.set pc (-1), guards := [], pb := d }).pcMap.set pc
        (faState e.i { s with pcMap := s.pcMap.set pc (-1), guards := [], pb := d }).buf.length } := by
    unfold preInsn; simp only [ne_eq, ht1, not_false_eq_true, if_true, hd']
    split <;> rfl
  iapply step_pm (y := y) (x := z7) (s := s)
    (t := faState e.i { s with pcMap := s.pcMap.set pc (-1), guards := [], pb := d }) (p := p')
    (op := op) (d := d) hn hn' hsp
    (by unfold stepT; rret) (by rfacts) (by rfacts) (by rfacts <;> bv_omega) (by rfacts) (by rfacts)
    (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) hpa'
    (by simpa [faState] using hpp') hop hpc hi hdd hwf hnl hms hlen hcs hti hics hu hTL hw hpl hl hde hep hnx
    $$ [] Hpp HB Hl [HWk] HF K
  · unfold gP; iframe Hc HR HΦ Hfi
  · iintro %P %hP Hpp HB Hl
    ihave HW := HWk $$ %P %hP Hpp HB Hl
    iapply gW_congr (by bv_omega) rfl $$ HW

set_option maxHeartbeats 32000000 in
/-- `gen_step+0xa4`: the branch target check (with `note_jump`), then `+0xbc` or `+0xd8`. -/
theorem step_tg {e : GEnv} {Φ : Byte → IP} {n : Nat} {f y x : Nat → BitVec 64} {s : JS}
    {pc op d pb' : Nat} {p w0 : BitVec 64}
    (hn : 92 ≤ n) (hn' : n < 2 ^ 60) (hsp : (y 2).toNat % 16 = 0) (hT : Clobbers y x stepT)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (x2 : x 2 = y 2 - 96#64)
    (x8 : x 8 = BitVec.ofNat 64 pc) (x9 : x 9 = e.j) (x19 : x 19 = BitVec.ofNat 64 (4 * pc))
    (x23 : x 23 = BitVec.ofNat 64 d)
    (x18 : x 18 = BitVec.ofNat 64 (opSize op)) (x21 : x 21 = BitVec.ofNat 64 op)
    (x24 : x 24 = e.fp) (x22 : x 22 = BitVec.ofNat 64 d)
    (x15 : x 15 = p + BitVec.ofNat 64 (4 * pc))
    (hpa : p.toNat % 16 = 0) (hpp : p.toNat + 4 * s.pcMap.length < 2 ^ 64)
    (hop : e.fi.fc.byte pc = op) (hpc : pc < e.fi.fc.len) (hi : e.fi.fc.InstWF pc d)
    (hdd : e.fi.fc.depthAt pc = d) (hwf : e.fi.fc.CodeWF)
    (hnl : e.fi.fc.nlocals ≤ 65535) (hms : e.fi.fc.maxStack ≤ 30001) (hlen : e.fi.fc.len ≤ 65535)
    (hcs : e.i.consts = e.fi.consts) (hti : e.i.tgts = e.fi.tgts) (hics : e.i.ics = e.fi.icsP)
    (hTL : TL e.i s) (hw : FixW s) (hpl : s.pcMap.length = e.fi.fc.len)
    (hl : s.buf.length + 1800 < 2 ^ 28) (hde : s.deoptExit < 2 ^ 28) (hep : s.epilogue < 2 ^ 28)
    (hpb : pb' = if (d : Int) < s.pb then d else s.pb)
    (hnx : pc + opSize op + (exec (genBody pc op d) e.i (preBody pc e.i s)).1 ≤ e.fi.fc.len) :
    ⊢ gP e Φ -∗
      ptsN (e.j + 24#64) (.own 1) rwPerm 8 p -∗
      bytesAt p rwPerm (codeBytes ((s.pcMap.set pc (-1)).map (BitVec.ofInt 32))) -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 312#64) (.own 1) rwPerm 4 0 -∗
      ptsN (e.j + 348#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 pb') -∗
      gWk3 e (n - 12) (y 2 - 96#64) s p -∗
      stF y w0 -∗ stepK e Φ n y f pc op d (preBody pc e.i s) -∗
      WP (AExpr.run ⟨&gen_step+0xa4#64, x, f⟩) {{ Φ }} := by
  iintro #HP Hpp HB Hl Hn Hpb HWk HF K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  unfold stepT at hT
  have hclT := hT
  clear hT
  have hfc := e.hfc
  have hd' : e.i.fc.depthAt pc = (d : Int) := by rw [hfc, hdd]
  have hdm : d ≤ e.fi.fc.maxStack := by
    have := depth_ms hwf (by rw [hdd]; omega); rw [hdd] at this; simpa using this
  have hpb31 : pb' < 2 ^ 31 := by rw [hpb]; split <;> omega
  ihave %⟨-, htl⟩ := gRo_wf $$ Hfi
  ihave ⟨Ht, Hts⟩ := gRo_tgts $$ Hfi
  ihave ⟨Htb, -⟩ := bytesQ_read _ pc e.fi.tgtP (by omega) $$ Hts
  have hfp := e.hfp
  sl_step Hc with Ht
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc
  sl_step Hc with Htb
  all_goals try (rfacts <;> bv_omega)
  sl_step Hc
  sl_regs z hz
  rcarry hz
  sl_cases c
  · have ht0 : e.i.tgts.getD pc 0 = 0 := by
      rw [hti]; try simp only [Decidable.not_not] at c
      generalize e.fi.tgts.getD pc 0 = b at c ⊢; bv_omega
    have hu : preInsn pc e.i s = { { s with pcMap := s.pcMap.set pc (-1), guards := [], pb := pb' } with
        pcMap := (s.pcMap.set pc (-1)).set pc s.buf.length } := by
      unfold preInsn; simp only [ht0, ne_eq, not_true_eq_false, if_false, hd']
      rw [hpb]; split <;> rfl
    iapply step_pm (y := y) (x := z) (s := s) (t := { s with pcMap := s.pcMap.set pc (-1), guards := [], pb := pb' })
      (p := p) (op := op) (d := d) hn hn' hsp
      (by unfold stepT; rret) (by rfacts) (by rfacts) (by rfacts <;> bv_omega) (by rfacts) (by rfacts)
      (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) hpa
      (by simpa using hpp) hop hpc hi hdd hwf hnl hms hlen hcs hti hics hu hTL hw hpl hl hde hep hnx
      $$ [] Hpp HB Hl [HWk Hn Hpb] HF K
    · unfold gP; iframe Hc HR HΦ Hfi
    · iintro %P %hP Hpp HB Hl
      iapply HWk $$ %([] : List Nat) %pb' %⟨Or.inl rfl, hpb31⟩ Hn Hpb %P %(by simpa using hP) Hpp HB Hl
  · have ht1 : e.i.tgts.getD pc 0 ≠ 0 := by
      rw [hti]; generalize e.fi.tgts.getD pc 0 = b at c ⊢; bv_omega
    ihave HW := HWk $$ %([] : List Nat) %pb' %⟨Or.inl rfl, hpb31⟩ Hn Hpb %(s.pcMap.set pc (-1)) %(by simp)
      Hpp HB Hl
    ihave ⟨%fl, Hf, HFk⟩ := gW_falls $$ HW
    sl_step Hc with Hf
    all_goals try ((try rfacts); have := e.hj; bv_omega)
    ihave HW := HFk $$ %fl Hf
    sl_step Hc
    sl_cases c2
    · sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_regs z2 hz2
      rcarry hz2
      have hp := w_noteJump (e := e) (Φ := Φ) (n := n - 12) (y := z2) (f := f)
        (s := { s with pcMap := s.pcMap.set pc (-1), guards := [], pb := pb' }) (t := pc) (by omega)
        ⟨by rfacts, by rfacts, by rfacts; bv_omega, by rfacts⟩ (by rfacts) (by rw [hfc]; exact hpc)
      unfold GSpec gP at hp
      iapply hp $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rfacts) rfl $$ HW
      iintro %y1 %⟨hcl, -⟩ HW
      clear hp
      rcarry hcl
      sl_step Hc
      sl_regs z3 hz3
      rcarry hz3
      iapply step_fa (y := y) (x := z3) (s := s) (op := op) (d := d) (pb' := pb') hn hn' hsp
        (by unfold stepT; rret) (by rfacts) (by rfacts) (by rfacts <;> bv_omega) (by rfacts) (by rfacts)
        (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts)
        hop hpc hi hdd hwf hnl hms hlen hcs hti hics hTL hw hpl hl hde hep ht1 hnx $$ [] [HW] HF K
      · unfold gP; iframe Hc HR HΦ Hfi
      · simp only [exec_pure]
        iapply gW_congr (by rfacts) rfl $$ HW
    · sl_regs z2 hz2
      rcarry hz2
      iapply step_fa (y := y) (x := z2) (s := s) (op := op) (d := d) (pb' := pb') hn hn' hsp
        (by unfold stepT; rret) (by rfacts) (by rfacts) (by rfacts <;> bv_omega) (by rfacts) (by rfacts)
        (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts) (by rfacts)
        hop hpc hi hdd hwf hnl hms hlen hcs hti hics hTL hw hpl hl hde hep ht1 hnx $$ [] HW HF K
      unfold gP; iframe Hc HR HΦ Hfi

set_option maxHeartbeats 64000000 in
/-- **`gen_step`**: one iteration of the main loop of `jit_compile`. -/
theorem w_step {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {pc : Nat}
    (hn : 92 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 pc)
    (hpc : pc < e.fi.fc.len) (hop : e.fi.fc.byte pc < Op.COUNT)
    (hnx : pc + (exec (genStep pc) e.i s).1.1 ≤ e.fi.fc.len)
    (hcs : e.i.consts = e.fi.consts) (hti : e.i.tgts = e.fi.tgts) (hics : e.i.ics = e.fi.icsP)
    (hTL : TL e.i s) (hw : FixW s) (hpl : s.pcMap.length = e.fi.fc.len)
    (hl : s.buf.length + 1800 < 2 ^ 28) (hde : s.deoptExit < 2 ^ 28) (hep : s.epilogue < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_step#64 y f s (genStep pc) stepRes := by
  have hfc := e.hfc
  unfold GSpec
  iintro #HP HW K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  ihave #⟨%⟨hdl, hdal⟩, Hdp, Hdep⟩ := gRo_dep $$ Hfi
  ihave %⟨hwf, htl⟩ := gRo_wf $$ Hfi
  have hlen : e.fi.fc.len ≤ 65535 := hwf.2.1
  ihave #⟨Hcp, Hcb⟩ := gRo_code $$ Hfi
  ihave ⟨Ha, -⟩ := bytesQ_read _ pc e.fi.codeP (by unfold FnCode.len at hpc; omega) $$ Hcb
  ihave HI := gRo_img $$ Hfi
  ihave HT := roImg_bytes (pm := e.pm) 6864 _ oabT_img (by decide) $$ HI
  ihave ⟨#Ho, -⟩ := tbl_rd _ 45 (e.fi.fc.byte pc) hop (&_etext#64 + BitVec.ofNat 64 6864)
    (&op_operand_bytes#64 + BitVec.ofNat 64 (4 * e.fi.fc.byte pc)) (by bv_omega) $$ HT
  have hpcd : pc < e.fi.fc.depth.length := by omega
  ihave Hd := gHalfs_elem e.fi.fc.depth pc e.fi.depthP hpcd $$ Hdep
  ihave ⟨Hf, HW⟩ := (gW_push 12 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 12) = 96#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, F4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, F5⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w6, F6⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w7, F7⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w8, F8⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w9, F9⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w10, F10⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w11, F11⟩, -⟩ := slots_succ.1 $$ Hf
  have hsp0 := hc.sp
  ihave F1 := ptsN_mv (b := y 2 - 96#64 + 8#64) (by bv_omega) $$ F1
  ihave F2 := ptsN_mv (b := y 2 - 96#64 + 16#64) (by bv_omega) $$ F2
  ihave F3 := ptsN_mv (b := y 2 - 96#64 + 24#64) (by bv_omega) $$ F3
  ihave F4 := ptsN_mv (b := y 2 - 96#64 + 32#64) (by bv_omega) $$ F4
  ihave F5 := ptsN_mv (b := y 2 - 96#64 + 40#64) (by bv_omega) $$ F5
  ihave F6 := ptsN_mv (b := y 2 - 96#64 + 48#64) (by bv_omega) $$ F6
  ihave F7 := ptsN_mv (b := y 2 - 96#64 + 56#64) (by bv_omega) $$ F7
  ihave F8 := ptsN_mv (b := y 2 - 96#64 + 64#64) (by bv_omega) $$ F8
  ihave F9 := ptsN_mv (b := y 2 - 96#64 + 72#64) (by bv_omega) $$ F9
  ihave F10 := ptsN_mv (b := y 2 - 96#64 + 80#64) (by bv_omega) $$ F10
  ihave F11 := ptsN_mv (b := y 2 - 96#64 + 88#64) (by bv_omega) $$ F11
  have y10 : y 10 = e.j := hc.r10
  have y0 : y 0 = 0 := hc.r0
  rinit y
  have hfp := e.hfp
  ihave ⟨Hfn, HW⟩ := gW_fn $$ HW
  sl_step Hc
  sl_step Hc with F2
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with Hfn
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  ispecialize HW $$ Hfn
  ihave ⟨%p, %⟨hpa, hpp, hpbs⟩, Hpp, HB, Hl, Hn, Hpb, HWk⟩ := gW_pre3 $$ HW
  ihave ⟨Hw, HB⟩ := gCode_upd0 _ p pc (by simp; omega) $$ HB
  sl_step Hc with F10
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F9
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with Hcp
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F7
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F4
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F1
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc
  sl_step Hc with F11
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F6
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with Ha
  all_goals try ((try rfacts); bv_omega)
  rw [byte_bv]
  sl_step Hc with Hdp
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hpp
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [shl2_nat]
  sl_step Hc
  sl_step Hc
  have hpmr := e.hpm
  sl_step Hc with Ho
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with Hd
  all_goals try ((try rfacts); bv_omega)
  all_goals try ((try rfacts); rw [gShl1 (by omega)])
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hw
  all_goals try ((try rfacts); bv_omega)
  all_goals try ((try rfacts); rw [shl2_nat])
  have hop45 : e.fi.fc.byte pc < 45 := hop
  sl_step Hc
  rw [oabT_sx _ hop45]
  sl_step Hc
  rw [gAddiw_p1 (by unfold opArgBytes; split <;> (try split) <;> omega)]
  sl_regs z hz
  rcarry hz
  ihave HB : bytesAt p rwPerm (codeBytes ((s.pcMap.set pc (-1)).map (BitVec.ofInt 32))) $$ [HB Hw]
  · rw [List.map_set, show BitVec.ofInt 32 (-1) = 4294967295#32 from rfl]; iapply HB $$ Hw
  have hdep : e.i.fc.depthAt pc = (e.fi.fc.depth[pc]).toInt := by
    rw [e.hfc]; unfold Sep.FnCode.depthAt; simp [hpc, List.getD_eq_getElem?_getD, hdl]
  have hdb := BitVec.toInt_lt (x := e.fi.fc.depth[pc])
  have hdb' := BitVec.le_toInt (x := e.fi.fc.depth[pc])
  sl_step Hc
  have hab : opArgBytes (e.fi.fc.byte pc) + 1 = opSize (e.fi.fc.byte pc) := by unfold opSize; omega
  have hab2 : opArgBytes (e.fi.fc.byte pc) ≤ 2 := by unfold opArgBytes; split <;> (try split) <;> omega
  rw [genStep_exec] at hnx ⊢
  sl_cases c
  · have hneg : e.i.fc.depthAt pc < 0 := by
      rw [hdep]; rw [r22] at c; exact (gSext16_neg _).1 c
    rw [if_pos hneg] at hnx ⊢
    simp only at hnx
    rw [hfc] at hnx
    ihave HWk := HWk $$ %s.guards %s.pb %⟨Or.inr rfl, hpbs⟩ Hn Hpb
    sl_step Hc
    sl_step Hc
    rw [r25, hab, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, slt_ofNat64 (by omega) (by omega)]
    sl_cases c2
    · have hk1 : opSize (e.fi.fc.byte pc) = 1 := by simp at c2; omega
      ihave HW := HWk $$ %(s.pcMap.set pc (-1)) %(by simp) Hpp HB Hl
      ihave ⟨%fl, Hfl, HFk⟩ := gW_falls $$ HW
      sl_step Hc with Hfl
      all_goals try ((try rfacts); have := e.hj; bv_omega)
      ihave HW := HFk $$ %_ Hfl
      sl_step Hc
      sl_regs z2 hz2
      rcarry hz2
      iapply step_ret (y := y) (x := z2) (t := { s with pcMap := s.pcMap.set pc (-1) })
        (k := opSize (e.fi.fc.byte pc)) (w18 := w8) (w21 := w5) (w23 := w3) (by omega) (by omega) hsp0
        (by unfold stepT; rret) (by rfacts) (by rfacts) (by rfacts <;> bv_omega) (by rfacts; rw [hab])
        (hclT 18 (by decide)) (hclT 21 (by decide)) (hclT 23 (by decide))
        $$ [] HW [F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11]
      · unfold gP; iframe Hc HR HΦ Hfi
      · (try unfold stF); unfold stFr; iframe F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11
      iintro %y' %⟨hy1, hy2⟩ HW
      iapply K $$ %y' %⟨hy1, by show y' 10 = BitVec.ofNat 64 (opSize (e.i.fc.byte pc)); rw [hy2, hfc]⟩
      rw [hfc, hk1, gExec_clearPcMap, Nat.sub_self, gClr_zero]
      iexact HW
    have hk2 : 2 ≤ opSize (e.fi.fc.byte pc) := by simp at c2; omega
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs z3 hz3
    rcarry hz3
    have hlp := step_loopA (f := f) (Φ := Φ) p (pc + opArgBytes (e.fi.fc.byte pc)) (by omega) hpa
      (opArgBytes (e.fi.fc.byte pc) - 1) pc z3 (s.pcMap.set pc (-1)) (by omega) (by simp; omega)
      (by rfacts) (by rfacts; rw [← BitVec.ofNat_add, shl2_nat, Nat.add_comm (opArgBytes _)]) (by rfacts)
    iapply hlp $$ Hc HB
    iintro %z4 %hz4 HB
    clear hlp
    rcarry hz4
    ihave HW := HWk $$ %(gClr (pc + 1) (opArgBytes (e.fi.fc.byte pc) - 1 + 1) (s.pcMap.set pc (-1)))
      %(by rw [gClr_length]; simp) Hpp HB Hl
    ihave ⟨%fl, Hfl, HFk⟩ := gW_falls $$ HW
    sl_step Hc with Hfl
    all_goals try ((try rfacts); have := e.hj; bv_omega)
    ihave HW := HFk $$ %_ Hfl
    sl_step Hc
    sl_regs z5 hz5
    rcarry hz5
    iapply step_ret (y := y) (x := z5) (k := opSize (e.fi.fc.byte pc)) (w18 := w8) (w21 := w5) (w23 := w3)
      (by omega) (by omega) hsp0
      (by unfold stepT; rret) (by rfacts) (by rfacts) (by rfacts <;> bv_omega) (by rfacts; rw [hab])
      (hclT 18 (by decide)) (hclT 21 (by decide)) (hclT 23 (by decide))
      $$ [] HW [F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11]
    · unfold gP; iframe Hc HR HΦ Hfi
    · (try unfold stF); unfold stFr; iframe F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11
    iintro %y' %⟨hy1, hy2⟩ HW
    iapply K $$ %y' %⟨hy1, by show y' 10 = BitVec.ofNat 64 (opSize (e.i.fc.byte pc)); rw [hy2, hfc]⟩
    rw [hfc, gExec_clearPcMap, show opSize (e.fi.fc.byte pc) - 1 = opArgBytes (e.fi.fc.byte pc) - 1 + 1 by omega]
    iexact HW
  · have hnn : 0 ≤ e.fi.fc.depthAt pc := by
      rw [← hfc, hdep]; rw [r22] at c
      have := mt (gSext16_neg e.fi.fc.depth[pc]).2 c; omega
    rw [if_neg (by rw [hfc]; omega)] at hnx ⊢
    simp only [postStub] at hnx
    have hdd : e.i.fc.depthAt pc = (((e.fi.fc.depthAt pc).toNat : Nat) : Int) := by
      rw [hfc]; exact (Int.toNat_of_nonneg hnn).symm
    rw [hdd, hfc] at hnx
    have hi := hwf.2.2.2.2.2 pc hnn
    have hnl : e.fi.fc.nlocals ≤ 65535 := hwf.2.2.1
    have hms : e.fi.fc.maxStack ≤ 30001 := hwf.2.2.2.1
    have hd22 : z 22 = BitVec.ofNat 64 (e.fi.fc.depthAt pc).toNat := by
      rw [r22, sext16_ofInt, ← hdep, hdd, BitVec.ofInt_natCast]
    have hdm : (e.fi.fc.depthAt pc).toNat ≤ e.fi.fc.maxStack := by
      have := depth_ms hwf hnn; simpa using this
    sl_step Hc with Hpb
    all_goals try ((try rfacts); have := e.hj; bv_omega)
    sl_step Hc with F8
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc with F5
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc with F3
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc with Hn
    all_goals try ((try rfacts); have := e.hj; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    rw [hd22, sext_ofNat hpbs, slt_ofNat64 (by omega) (by omega)]
    have hsx : BitVec.signExtend 64 e.fi.fc.depth[pc] = BitVec.ofNat 64 (e.fi.fc.depthAt pc).toNat := by
      rw [← r22]; exact hd22
    have ey18 : z 18 = y 18 := hclT 18 (by decide)
    have ey21 : z 21 = y 21 := hclT 21 (by decide)
    have ey23 : z 23 = y 23 := hclT 23 (by decide)
    ihave F8 : ptsN (y 2 - 96#64 + 64#64) (.own 1) rwPerm 8 (y 18) $$ [F8]
    · rw [← ey18]; iexact F8
    ihave F5 : ptsN (y 2 - 96#64 + 40#64) (.own 1) rwPerm 8 (y 21) $$ [F5]
    · rw [← ey21]; iexact F5
    ihave F3 : ptsN (y 2 - 96#64 + 24#64) (.own 1) rwPerm 8 (y 23) $$ [F3]
    · rw [← ey23]; iexact F3
    have hop31 : e.fi.fc.byte pc < 2 ^ 31 := by omega
    sl_cases c3
    · sl_regs z6 hz6
      rcarry hz6
      iapply step_tg (y := y) (x := z6) (s := s) (op := e.fi.fc.byte pc) (d := (e.fi.fc.depthAt pc).toNat)
        (pb' := s.pb) (p := p) (w0 := w0) hn hn' hsp0 (by unfold stepT; rret) (by rfacts) (by rfacts)
        (by rfacts <;> bv_omega) (by rfacts) (by rfacts) (by rfacts) (by rfacts <;> exact hsx)
        (by rfacts; rw [hab]) (by rfacts <;> exact gSextw_ofNat hop31) (by rfacts)
        (by rfacts <;> exact hsx) (by rfacts) hpa hpp rfl hpc hi
        (Int.toNat_of_nonneg hnn).symm hwf hnl hms hlen hcs hti hics hTL hw hpl hl hde hep
        (by rw [if_neg (by simp at c3; omega)]) (by omega)
        $$ [] Hpp HB Hl Hn Hpb HWk [F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11]
      · unfold gP; iframe Hc HR HΦ Hfi
      · (try unfold stF); unfold stFr; iframe F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11
      iintro %y' %⟨hy1, hy2⟩ HW
      iapply K $$ %y' %⟨hy1, by
        show y' 10 = BitVec.ofNat 64 (opSize (e.i.fc.byte pc) + (postStub pc e.i s).1)
        unfold postStub; rw [hy2, hdd, hfc]⟩
      simp only [postStub]
      rw [hdd, hfc]
      iexact HW
    · sl_step Hc with Hpb
      all_goals try ((try rfacts); have := e.hj; bv_omega)
      ihave Hpb : ptsN (e.j + 348#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (e.fi.fc.depthAt pc).toNat) $$ [Hpb]
      · rw [hd22, show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (e.fi.fc.depthAt pc).toNat) =
            BitVec.ofNat 32 (e.fi.fc.depthAt pc).toNat by apply BitVec.eq_of_toNat_eq; simp]
        iexact Hpb
      sl_regs z6 hz6
      rcarry hz6
      iapply step_tg (y := y) (x := z6) (s := s) (op := e.fi.fc.byte pc) (d := (e.fi.fc.depthAt pc).toNat)
        (pb' := (e.fi.fc.depthAt pc).toNat) (p := p) (w0 := w0) hn hn' hsp0 (by unfold stepT; rret) (by rfacts)
        (by rfacts) (by rfacts <;> bv_omega) (by rfacts) (by rfacts) (by rfacts) (by rfacts <;> exact hsx)
        (by rfacts; rw [hab]) (by rfacts <;> exact gSextw_ofNat hop31) (by rfacts)
        (by rfacts <;> exact hsx) (by rfacts) hpa hpp rfl hpc hi
        (Int.toNat_of_nonneg hnn).symm hwf hnl hms hlen hcs hti hics hTL hw hpl hl hde hep
        (by rw [if_pos (by simp at c3; omega)]) (by omega)
        $$ [] Hpp HB Hl Hn Hpb HWk [F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11]
      · unfold gP; iframe Hc HR HΦ Hfi
      · (try unfold stF); unfold stFr; iframe F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11
      iintro %y' %⟨hy1, hy2⟩ HW
      iapply K $$ %y' %⟨hy1, by
        show y' 10 = BitVec.ofNat 64 (opSize (e.i.fc.byte pc) + (postStub pc e.i s).1)
        unfold postStub; rw [hy2, hdd, hfc]⟩
      simp only [postStub]
      rw [hdd, hfc]
      iexact HW

end SafeJIT.Jit
