import SafeJITX86.Sep.ToStrNum10

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! `to_string`'s number path: the shortest round-tripping `"%.*e"` precision. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem tsn_fmt_pe (p : Nat) (x : BitVec 64) (hp : p ≤ 16) :
    ∃ mr, FmtS [37, 46, 42, 101] [BitVec.ofNat 64 p, x] [] mr ∧ mr ≤ 30 := by
  have hw : ∀ p, p < 17 → (Dir.argW [BitVec.ofNat 64 p, x] 0).slt 0#32 = false ∧
      (Dir.argW [BitVec.ofNat 64 p, x] 0).toInt.toNat = p := by
    simp only [Dir.argW, List.getD_cons_zero]; decide
  obtain ⟨hs, ht⟩ := hw p (by omega)
  have hd := FmtS.dir [46, 42, 101] [BitVec.ofNat 64 p, x] [] [] 30 0 ?_ (FmtS.nil _)
  · exact ⟨_, hd, by decide⟩
  · simp [DirS, parseDir, pw, pflags, pnum, pprec, plen, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA,
      Dir.nargs, intMax, eMax]
    rw [hs]; simp only [Bool.false_eq_true, if_false]; omega

theorem tsn_vaF_pe {R : List (BitVec 64)} {a x : BitVec 64} (ha : R.getD 3 0 = a) (hx : R.getD 6 0 = x) :
    VaF R [] [37, 46, 42, 101] ⟨24, 48, 0⟩ [a, x] := by
  refine VaF.dir _ _ ⟨32, 64, 0⟩ _ ?_ ?_ (by decide) ?_
  · simp [vaTake, vaNext, dirCls, parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
    simp only [List.getD_eq_getElem?_getD] at ha hx; exact ⟨ha, hx⟩
  · simp [parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
  · simp [parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
    exact VaF.nil _ _

theorem tsn_eoba_pe (a x : BitVec 64) (hx : x >>> 52#6 &&& 2047#64 ≠ 2047#64) :
    EObA [37, 46, 42, 101] [a, x] := by
  refine EObA.here _ _ (by simp [parseDir, pw, pflags, pnum, pprec, plen]) ?_
  simpa [parseDir, pw, pflags, pnum, pprec, plen, Dir.valSlot, Dir.hasArg, Dir.isInt, Dir.nargs] using hx

theorem tsn_buf (L ws out : List Byte) (hL : L.length = 96) (hso : SnOut 40 out ws)
    (hol : out.length ≤ 30) (he : (101#8 : Byte) ∈ out) :
    (L.take 48 ++ ws ++ L.drop 88).length = 96 ∧ ∃ Ee, Ee < out.length ∧
      (L.take 48 ++ ws ++ L.drop 88).getD (48 + Ee) 0 = 0x65#8 ∧
      (L.take 48 ++ ws ++ L.drop 88).getD (48 + out.length) 0 = 0 := by
  obtain ⟨hwl, hw, hw0⟩ := hso
  have hg : ∀ j, j < 40 → (L.take 48 ++ ws ++ L.drop 88).getD (48 + j) 0 = ws.getD j 0 := by
    intro j hj
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
    congr 2; simp; omega
  obtain ⟨Ee, hEl, hEe⟩ := List.mem_iff_getElem.1 he
  refine ⟨by simp; omega, Ee, hEl, ?_, ?_⟩
  · rw [hg _ (by omega), hw _ hEl (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hEl, hEe]
    rfl
  · rw [hg _ (by omega), ← hw0]; congr; omega

theorem tsn_xmm_lo (z : BitVec 512) (x : BitVec 64) :
    (setXmm z (BitVec.setWidth 128 x)).extractLsb' 0 64 = x := by
  ext i hi
  simp [setXmm, BitVec.getElem_cast]
  rw [BitVec.getLsbD_append]; simp [hi, show i < 128 by omega]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
  [SafeJIT.Holds strlen_spec.Stmt] [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds gc_add_spec.Stmt]
variable [SafeJIT.Holds memcpy_spec.Stmt] [SafeJIT.Holds sprintf_spec.Stmt]
  [SafeJIT.Holds atoi_spec.Stmt]

/-- The precision loop at `0x406468` with precision `ebp = p` for the double `rbx = x`. -/
abbrev tsnPrec (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' pm : Perm) (nj : Nat)
    (Gr : Vector (BitVec 64) 16) (x : BitVec 64) (p : Nat) : Prop :=
  ∀ (f : Regs) (L B : List Byte), Cfg f → f .RIP = 0x406468#64 → (f .GPR)[4]! = sp - 216 →
    (f .GPR)[3]! = x → gpr32 f 5 = BitVec.ofNat 32 p → L.length = 96 → B.length = 64 →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmS E Φ sp ra dq' pm' Gr nj L B -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

set_option maxHeartbeats 8000000 in
/-- `0x406460`: the next precision, up to 17 digits. -/
theorem tn_460 {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {L B : List Byte} (x : BitVec 64) (p Ee len : Nat)
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hcfg : Cfg f)
    (hrip : f .RIP = 0x406460#64) (h4 : (f .GPR)[4]! = sp - 216) (h3 : (f .GPR)[3]! = x)
    (h5 : gpr32 f 5 = BitVec.ofNat 32 p) (hp : p ≤ 16)
    (Hk : p + 1 ≤ 16 → tsnPrec E Φ sp ra dq' pm' pm nj Gr x (p + 1))
    (hE : Ee < len) (hlen : len ≤ 30)
    (hEe : L.getD (48 + Ee) 0 = 0x65#8) (hz : L.getD (48 + len) 0 = 0)
    (hL : L.length = 96) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmS E Φ sp ra dq' pm' Gr nj L B -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave #Hc := (show rtCtx pm ⊢ codeAt 0x406350#64 tsCode from
    (by unfold rtCtx; iintro ⟨-, #Ht, -⟩; iapply ts_code $$ Ht)) $$ HC
  simp only [gpr32, hG] at h5
  xstep Hc
  have a5 : BitVec.setWidth 32 (f .GPR)[5]! = BitVec.ofNat 32 (p + 1) := by
    tsg32n [hG, h5]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have a4 : (f .GPR)[4]! = sp - 216 := by tsrfact [h4]
  have a3 : (f .GPR)[3]! = x := by tsrfact [h3]
  clear hgpr
  generalize hGa : f .GPR = Ga at *
  xstep Hc
  xstep Hc
  simp only [gpr32, hGa, a5] at hrip
  by_cases h17 : p + 1 = 17
  · rw [if_pos (by rw [tsn_beq32 _ _ (by omega) (by omega)]; simp [h17])] at hrip
    iapply tn_4a1 (B := B) (L := L) (ra := ra) (dq' := dq') (Gr := Gr) Ee len hpr' hsl hal hcfg hrip
      (by tsrfact [a4]) hE hlen hEe hz hL hB $$ HC HΦ
    unfold nmS; iframe
  rw [if_neg (by rw [tsn_beq32 _ _ (by omega) (by omega)]; simp [h17])] at hrip
  iapply Hk (by omega) f L B hcfg hrip (by tsrfact [a4]) (by tsrfact [a3]) (by tsg32n [hGa, a5]) hL hB
    $$ HC HΦ
  unfold nmS; iframe

variable [SafeJIT.Holds snprintf_spec.Stmt] [SafeJIT.Holds strtod_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x406468`: `snprintf(tmp, 40, "%.*e", p, x)`, `strtod(tmp, 0)`, and loop unless it round-trips. -/
theorem tn_468 {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} (x : BitVec 64) (p : Nat)
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (hx : x >>> 52#6 &&& 2047#64 ≠ 2047#64) (hp : p ≤ 16)
    (Hk : p + 1 ≤ 16 → tsnPrec E Φ sp ra dq' pm' pm nj Gr x (p + 1)) :
    tsnPrec E Φ sp ra dq' pm' pm nj Gr x p := by
  intro f L B hcfg hrip h4 h3 h5 hL hB
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave ⟨%hpm, #Ht, #Hro⟩ := (show rtCtx pm ⊢ iprop(⌜pm.r = true⌝ ∗ textCode ∗ roImg pm) from
    by unfold rtCtx; exact .rfl) $$ HC
  ihave #Hc := ts_code $$ Ht
  simp only [gpr32, hG] at h5
  xstep Hc
  have z0 : ((f .ZMM)[0]!).extractLsb' 0 64 = x := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [tsn_xmm_lo, h3]
  clear hzmm
  generalize hZ : f .ZMM = Z at *
  have q4 : (f .GPR)[4]! = sp - 216 := by rw [hgpr]; exact h4
  have q3 : (f .GPR)[3]! = x := by rw [hgpr]; exact h3
  have q5 : BitVec.setWidth 32 (f .GPR)[5]! = BitVec.ofNat 32 p := by rw [hgpr]; exact h5
  clear hgpr h4 h3 h5 hG
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  have d1 : (f .GPR)[1]! = BitVec.ofNat 64 p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, gpr32, hG1, q5]
    have := congrArg BitVec.toNat q5
    apply BitVec.eq_of_toNat_eq; simp at this ⊢; omega
  have d4 : (f .GPR)[4]! = sp - 216 := by tsrfact [q4]
  have d3 : (f .GPR)[3]! = x := by tsrfact [q3]
  have d5 : BitVec.setWidth 32 (f .GPR)[5]! = BitVec.ofNat 32 p := by tsg32n [q5]
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  iterate 4 xstep Hc
  have e4 : (f .GPR)[4]! - 8 = sp - 224 := by tsrfact [d4]
  have e3 : (f .GPR)[3]! = x := by tsrfact [d3]
  have e5 : BitVec.setWidth 32 (f .GPR)[5]! = BitVec.ofNat 32 p := by tsg32n [d5]
  have e1 : (f .GPR)[1]! = BitVec.ofNat 64 p := by tsrfact [d1]
  have e7 : (f .GPR)[7]! = sp - 216 + BitVec.ofNat 64 48 := by tsrfact [d4]
  have e6 : (f .GPR)[6]! = 40#64 := by tsrfact []
  have e2 : (f .GPR)[2]! = 0x412421#64 := by tsrfact []
  have e0 : (f .GPR)[0]! = 1#64 := by tsrfact []
  have ez : ((f .ZMM)[0]!).extractLsb' 0 64 = x := by rw [hzmm]; exact z0
  clear hgpr hzmm
  generalize hG3 : f .GPR = G3 at *
  ihave ⟨⟨%w0, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (sp - 224) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x406488#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (rw [e4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have f4 : (f .GPR)[4]! = sp - 224 := by tsrfact [e4]
  have f3 : (f .GPR)[3]! = x := by tsrfact [e3]
  have f5 : BitVec.setWidth 32 (f .GPR)[5]! = BitVec.ofNat 32 p := by tsg32n [e5]
  have f1 : (f .GPR)[1]! = BitVec.ofNat 64 p := by tsrfact [e1]
  have f7 : (f .GPR)[7]! = sp - 216 + BitVec.ofNat 64 48 := by tsrfact [e7]
  have f6 : (f .GPR)[6]! = 40#64 := by tsrfact [e6]
  have f2 : (f .GPR)[2]! = 0x412421#64 := by tsrfact [e2]
  have f0 : (f .GPR)[0]! = 1#64 := by tsrfact [e0]
  have fz : ((f .ZMM)[0]!).extractLsb' 0 64 = x := by rw [hzmm]; exact ez
  clear hgpr
  have hW := tsWx_ge nj
  ihave ⟨Hd, HkL⟩ := tsn_sub L 48 40 (by omega) $$ Hl
  ihave #HF := roImg_fmt $$ Hro
  ihave #Hfs := (show roImg pm ⊢ bytesQ 0x412421#64 .discard pm ([37, 46, 42, 101] ++ [0]) from
    roImg_bytes (by decide +kernel)) $$ Hro
  ihave ⟨Hs4, Hs⟩ := (slots_split (a := sp - 1808) (b := sp - 1776) 4 194 (by bv_omega)).1 $$ Hs
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, Hbn, Hdg, Hsd⟩
  have S := snprintf_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (os := os) (m := 30)
    (dqf := .discard) (pf := pm) (fs := [37, 46, 42, 101]) (dqo := .discard) (po := pm) (O := [])
    (args := [BitVec.ofNat 64 p, x]) (ss := []) (pm := pm) (ws0 := (L.drop 48).take 40)
    hcfg hrip rfl (by rw [f4]; bv_omega) hpm hpm (by decide) (by decide) hpm
    (fun R hR => tsn_vaF_pe (by rw [hR.2.1 3 (le_refl _) (by decide)]; exact f1)
      ((hR.2.2 (by rw [f0]; decide) 0 (by decide)).trans fz))
    (tsn_fmt_pe p x hp) (by rw [f6]; decide) (by rw [f6]; simp) (by rw [f4]; bv_omega)
    (by rw [f6]; simp; omega)
  rw [f4, f7, f2, show sp - 224 - 1552 = sp - 1776 by bv_omega] at S
  iapply S $$ Ht HF Hs Hos Hd Hfs [] [] Hbn Hdg Hr
  · simp only [argsAt]; iempintro
  · simp only [strsAt]; iempintro
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%os', %out, %ws, %⟨hsd0, hol, he, hso, -⟩, Hs, Hos, Hd, -, -, -,
    Hbn, Hdg⟩ Hr
  have hso' : SnOut 40 out ws := by rw [f6] at hso; exact hso
  obtain ⟨hL', Ee, hEl, hEe, hz⟩ := tsn_buf L ws out hL hso' hol (he (tsn_eoba_pe _ _ hx))
  ihave Hl := HkL $$ %ws %hso'.1 Hd
  ihave Hs := slots_cat 4 194 (by bv_omega) $$ Hs4 Hs
  have g4 : (f2 .GPR)[4]! = sp - 216 := by rw [h42]; bv_omega
  have g3 : (f2 .GPR)[3]! = x := (hk2 3 (by decide)).trans f3
  have g5 : BitVec.setWidth 32 (f2 .GPR)[5]! = BitVec.ofNat 32 p := by rw [hk2 5 (by decide)]; exact f5
  clear S hk2 h42
  generalize hGf : f2 .GPR = G4 at *
  rw [hra1] at hrip2
  xstep Hc
  xstep Hc
  have k4 : (f2 .GPR)[4]! - 8 = sp - 224 := by tsrfact [g4]
  have k3 : (f2 .GPR)[3]! = x := by tsrfact [g3]
  have k5 : BitVec.setWidth 32 (f2 .GPR)[5]! = BitVec.ofNat 32 p := by tsg32n [g5]
  have k6 : (f2 .GPR)[6]! = 0#64 := by tsrfact []
  have k7 : (f2 .GPR)[7]! = sp - 216 + BitVec.ofNat 64 48 := by tsrfact [g4]
  clear hgpr
  generalize hG5 : f2 .GPR = G5 at *
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x406494#64 := ⟨_, rfl⟩
  rw [← bytesOf_qword ra1]
  xstep Hc with Hr writes (bytesOf 8 ra2)
  all_goals try (rw [k4])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have m4 : (f2 .GPR)[4]! = sp - 224 := by tsrfact [k4]
  have m3 : (f2 .GPR)[3]! = x := by tsrfact [k3]
  have m5 : BitVec.setWidth 32 (f2 .GPR)[5]! = BitVec.ofNat 32 p := by tsg32n [k5]
  have m6 : (f2 .GPR)[6]! = 0#64 := by tsrfact [k6]
  have m7 : (f2 .GPR)[7]! = sp - 216 + BitVec.ofNat 64 48 := by tsrfact [k7]
  clear hgpr
  obtain ⟨L', hL'e⟩ : ∃ L', List.take 48 L ++ ws ++ List.drop 88 L = L' := ⟨_, rfl⟩
  rw [hL'e] at hL' hEe hz ⊢
  ihave ⟨Hd, HkL⟩ := tsn_subr L' 48 (out.length + 1) (by omega) $$ Hl
  rw [tsn_tk0 L' 48 out.length (by omega) hz]
  ihave ⟨Hs, Hs10⟩ := (slots_split (a := sp - 1808) (b := sp - 304) 188 10 (by bv_omega)).1 $$ Hs
  ihave #Hsr := (show roImg pm ⊢ sdRo pm from by unfold sdRo; exact roImg_bytes (by decide +kernel)) $$ Hro
  icases Hsd with ⟨Hdig, Hnum, Hden⟩
  iunfold anyBytes at Hdig
  icases Hdig with ⟨%ds, %hds, Hdig⟩
  have M := strtod_spec (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm) (dq := .own 1)
    (ps := rwPerm) (pm := pm) (str := (L'.drop 48).take out.length) (ds := ds) hcfg hrip rfl rfl hpm hds
  rw [m4, m6, m7, show sp - 224 - 80 = sp - 304 by bv_omega] at M
  iapply M $$ Ht Hsr Hs10 Hd [] He Hdig Hnum Hden Hr
  · ileft; ipureintro; rfl
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Hs10, Hd, -, He, ⟨%ds', %hds', Hdig⟩, Hnum, Hden⟩ Hr
  ihave Hl := HkL $$ [Hd]
  · iexact Hd
  ihave Hr := ts_slot1 $$ Hr
  ihave Hs := slots_cat 188 10 (by bv_omega) $$ Hs Hs10
  ihave HW : rtWorld $$ [Hos HS He HA HH Hbn Hdg Hnum Hden Hdig]
  · unfold rtWorld; iexists os'; iframe
    isplitl [HS]
    · iapply ts_std_same hsd0 $$ HS
    unfold sdWorld; iframe; iunfold anyBytes; iexists ds'; iframe; ipureintro; exact hds'
  have n4 : (f3 .GPR)[4]! = sp - 216 := by rw [h43]; bv_omega
  have n3 : (f3 .GPR)[3]! = x := (hk3 3 (by decide)).trans m3
  have n5 : BitVec.setWidth 32 (f3 .GPR)[5]! = BitVec.ofNat 32 p := by rw [hk3 5 (by decide)]; exact m5
  clear M hk3 h43
  generalize hGg : f3 .GPR = G6 at *
  rw [hra2] at hrip3
  xstep Hc
  xstep Hc
  xstep Hc
  have s4 : (f3 .GPR)[4]! = sp - 216 := by rw [hgpr]; exact n4
  have s3 : (f3 .GPR)[3]! = x := by rw [hgpr]; exact n3
  have s5 : gpr32 f3 5 = BitVec.ofNat 32 p := by simp only [gpr32, hgpr]; exact n5
  clear hgpr
  split at hrip
  · iapply tn_460 (B := B) (L := L') (ra := ra) (dq' := dq') (Gr := Gr) x p Ee out.length hpr' hsl hal
      hcfg hrip s4 s3 s5 hp Hk hEl (by omega) hEe hz hL' hB $$ HC HΦ
    unfold nmS; iframe
  have s5' : BitVec.setWidth 32 (f3 .GPR)[5]! = BitVec.ofNat 32 p := s5
  generalize hG7 : f3 .GPR = G7 at *
  xstep Hc
  have t4 : (f3 .GPR)[4]! = sp - 216 := by first | tsrfact [s4] | (rw [hgpr]; exact s4) | exact s4
  have t3 : (f3 .GPR)[3]! = x := by first | tsrfact [s3] | (rw [hgpr]; exact s3) | exact s3
  have t5 : gpr32 f3 5 = BitVec.ofNat 32 p := by first | (simp only [gpr32, hgpr]; exact s5') | tsg32n [s5']
  split at hrip
  · iapply tn_460 (B := B) (L := L') (ra := ra) (dq' := dq') (Gr := Gr) x p Ee out.length hpr' hsl hal
      hcfg hrip t4 t3 t5 hp Hk hEl (by omega) hEe hz hL' hB $$ HC HΦ
    unfold nmS; iframe
  · iapply tn_4a1 (B := B) (L := L') (ra := ra) (dq' := dq') (Gr := Gr) Ee out.length hpr' hsl hal
      hcfg hrip t4 hEl (by omega) hEe hz hL' hB $$ HC HΦ
    unfold nmS; iframe

/-- The precision loop from any `p ≤ 16`. -/
theorem tn_prec {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} (x : BitVec 64)
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (hx : x >>> 52#6 &&& 2047#64 ≠ 2047#64) :
    ∀ k p, p + k = 16 → tsnPrec E Φ sp ra dq' pm' pm nj Gr x p := by
  intro k
  induction k with
  | zero => intro p hp; exact tn_468 x p hpr' hsl hal hx (by omega) (fun h => absurd h (by omega))
  | succ k ih => intro p hp; exact tn_468 x p hpr' hsl hal hx (by omega) (fun _ => ih (p + 1) (by omega))

end heap
end SafeJIT.X86.Sep
