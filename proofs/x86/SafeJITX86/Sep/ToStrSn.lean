import SafeJITX86.Sep.ToStrSimple
import SafeJITX86.Sep.Intf.Snprintf
import SafeJITX86.Sep.Intf.Strcpy

/-! `to_string`'s `snprintf` cases: integers (`"%d"`), functions and natives
(`"function %s() { … }"`) and plain objects (`"[object Object]"`), which format into the local
buffer and join the common tail. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem ts_std_same {os os' : OS} (h : SameFds os os') : stdStreams os ⊢ stdStreams os' := by
  iintro ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %⟨ho, he, hnz⟩⟩
  iexists po, pe, fo, uo, ao, fe, ue, ae, qo, qe
  iframe; ipureintro; exact ⟨ho.of_same h, he.of_same h, hnz⟩

omit G in
theorem ts_vaF_lits {R O : List (BitVec 64)} {t : List Byte} {c : VaCur} {args : List (BitVec 64)} :
    ∀ l : List Byte, 37 ∉ l → VaF R O t c args → VaF R O (l ++ t) c args
  | [], _, h => h
  | _ :: l, hl, h => VaF.lit _ _ _ _ (fun e => hl (e ▸ List.mem_cons_self ..))
      (ts_vaF_lits l (fun e => hl (List.mem_cons_of_mem _ e)) h)

omit G in
/-- `"%d"`'s argument is the fourth register argument. -/
theorem ts_vaF_d {R : List (BitVec 64)} {a : BitVec 64} (h : R.getD 3 0 = a) :
    VaF R [] [37, 100] ⟨24, 48, 0⟩ [a] := by
  refine VaF.dir _ _ ⟨32, 48, 0⟩ _ ?_ ?_ (by decide) ?_
  · simp [vaTake, vaNext, dirCls, parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
    simpa using h
  · simp [parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
  · simp [parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
    exact VaF.nil _ _

/-- `"[object Object]"`. -/
def tsObjQ : List Byte := [91, 111, 98, 106, 101, 99, 116, 32, 79, 98, 106, 101, 99, 116, 93]

/-- `"function "`. -/
def tsFnPre : List Byte := [102, 117, 110, 99, 116, 105, 111, 110, 32]

omit G in
theorem ts_named_fmt (q : List Byte) (hp : 37 ∉ q) (a : BitVec 64) (args : List (BitVec 64))
    (s : List Byte) {dq : DFrac} {pm : Perm} (ha : a ≠ 0) (hpm : pm.r = true) (h0 : 0 ∉ s) :
    FmtS (tsFnPre ++ 37 :: 115 :: 40 :: q) (a :: args) [⟨a, dq, pm, s⟩]
      (tsFnPre.length + (s.length + ((40 :: q).length + 0))) := by
  have hp' : parseDir ((115 : Byte) :: (40 : Byte) :: q) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := 40 :: q } := by rfl
  refine FmtS.lits _ (by decide) ?_
  refine (show [(⟨a, dq, pm, s⟩ : StrR)] = [⟨a, dq, pm, s⟩] ++ [] from rfl) ▸ FmtS.dir _ _ _ _ _ _ ?_ ?_
  · unfold DirS; rw [hp']
    simp [Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot, hpm]
    exact ⟨ha, fun _ => h0⟩
  · rw [hp']
    simp only [Dir.hasArg, Dir.isInt, Dir.nargs]
    have := FmtS.lits (40 :: q) (by simp; exact hp) (FmtS.nil args)
    rw [List.append_nil] at this
    exact this

omit G in
/-- `"%s"`'s argument is the fourth register argument. -/
theorem ts_vaF_named (q : List Byte) (hp : 37 ∉ q) {R : List (BitVec 64)} {a : BitVec 64}
    (h : R.getD 3 0 = a) : VaF R [] (tsFnPre ++ 37 :: 115 :: 40 :: q) ⟨24, 48, 0⟩ [a] := by
  have hp' : parseDir ((115 : Byte) :: (40 : Byte) :: q) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := 40 :: q } := by rfl
  refine ts_vaF_lits _ (by decide) (VaF.dir _ _ ⟨32, 48, 0⟩ _ ?_ ?_ (by decide) ?_)
  · rw [hp']; simp [vaTake, vaNext, dirCls, Dir.hasArg, Dir.isInt, Dir.nargs]
    simpa using h
  · rw [hp']; simp [Dir.hasArg, Dir.isInt, Dir.nargs]
  · rw [hp']; simp [Dir.hasArg, Dir.isInt, Dir.nargs]
    have := ts_vaF_lits (R := R) (O := []) (c := ⟨32, 48, 0⟩) (args := []) (40 :: q) (by simp; exact hp)
      (VaF.nil _ _)
    simpa using this

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
  [SafeJIT.Holds strlen_spec.Stmt] [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds gc_add_spec.Stmt]
  [SafeJIT.Holds snprintf_spec.Stmt] [SafeJIT.Holds strcpy_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- At `snprintf`'s entry, called from one of `to_string`'s three `snprintf(buf, 64, fmt, rcx)`
calls: format and join the tail. -/
theorem ts_sne {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {B : List Byte} {ra1 fa : Addr} {fs : List Byte}
    {args : List (BitVec 64)} {ss : List StrR} {m : Nat} {dqf : DFrac} {pf : Perm}
    (hr : ra1 = 0x4065b1#64 ∨ ra1 = 0x406424#64 ∨ ra1 = 0x406845#64)
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hcfg : Cfg f)
    (hrip : f .RIP = &snprintf#64)
    (h4 : (f .GPR)[4]! = sp - 224) (h5 : (f .GPR)[5]! = sp - 120) (h7 : (f .GPR)[7]! = sp - 120)
    (h6 : (f .GPR)[6]! = 64#64) (h2 : (f .GPR)[2]! = fa) (hB : B.length = 64)
    (hpf : pf.r = true) (h0 : 0 ∉ fs) (hfs : fs.length < 2 ^ 64)
    (hva : ∀ R, RsaOk f 3 R → VaF R [] fs ⟨24, 48, 0⟩ args)
    (hV : ∃ mr, FmtS fs args ss mr ∧ mr ≤ m) (hm : m < 2 ^ 63) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ bytesQ fa dqf pf (fs ++ [0]) -∗ strsAt ss -∗
      slots (sp - 1808) 198 -∗ bytesAt (sp - 224) rwPerm (qword ra1) -∗ slots (sp - 216) 12 -∗
      bytesAt (sp - 120) rwPerm B -∗ slots (sp - 56) 1 -∗ rtWorld -∗ joinSt nj -∗
      tsFr E Φ sp ra dq' pm' Gr nj -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ Hf Hss Hs Hr Hl Hb Hz HW HJ K
  ihave ⟨%hpm, #Ht, #Hro⟩ := (show rtCtx pm ⊢ iprop(⌜pm.r = true⌝ ∗ textCode ∗ roImg pm) from
    by unfold rtCtx; exact .rfl) $$ HC
  ihave #HF := roImg_fmt $$ Hro
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
  ihave ⟨Hs4, Hs⟩ := (slots_split (a := sp - 1808) (b := sp - 1792) 2 196 (by bv_omega)).1 $$ Hs
  have hW := tsWx_ge nj
  have S := snprintf_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (os := os) (m := m)
    (dqf := dqf) (pf := pf) (fs := fs) (dqo := .discard) (po := pm) (O := []) (args := args) (ss := ss)
    (pm := pm) (ws0 := B) hcfg hrip rfl (by rw [h4]; bv_omega) hpf hpm h0 hfs hpm hva hV
    (by rw [h6]; decide) (by rw [h6]; simp; omega) (by rw [h4]; bv_omega) (by rw [h6, hB]; rfl)
  rw [h4, h7, h2, show sp - 224 - 1568 = sp - 1792 by bv_omega] at S
  iapply S $$ Ht HF Hs Hos Hb Hf [] Hss Hbn Hd Hr
  · simp only [argsAt]; iempintro
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%os', %out, %ws, %⟨hsf, -, -, hso, -⟩, Hs, Hos, Hb, -, -, -, Hbn, Hd⟩ Hr
  rw [h6] at hso
  obtain ⟨hwl, -, hw0⟩ := hso
  have g4 : (f2 .GPR)[4]! = sp - 216 := by rw [h42]; bv_omega
  have g5 : (f2 .GPR)[5]! = sp - 120 := (hk2 5 (by decide)).trans h5
  ihave Hr := ts_slot1 $$ Hr
  ihave Hs := slots_cat 2 196 (by bv_omega) $$ Hs4 Hs
  ihave HW : rtWorld $$ [Hos HS He HA HH Hbn Hd Hsd]
  · unfold rtWorld; iexists os'; iframe; iapply ts_std_same hsf $$ HS
  have hz : ∃ i, i < 64 ∧ ws.getD i 0 = 0 := ⟨_, by simp; omega, hw0⟩
  have hws : ws.length = 64 := by simpa using hwl
  clear S hk2 h42
  rcases hr with rfl | rfl | rfl
  · iapply ts_fin hpr' hsl hcfg2 hrip2 g4 g5 hws hz $$ HC HΦ Hs Hr Hl Hb Hz HW HJ K
  all_goals
    generalize hGf : f2 .GPR = G2 at *
    ihave #Hc := ts_code $$ Ht
    xstep Hc
    iapply ts_fin hpr' hsl hcfg hrip (by tsrfact [g4]) (by tsrfact [g5]) hws hz $$ HC HΦ Hs Hr Hl Hb Hz HW HJ K

set_option maxHeartbeats 8000000 in
/-- Integers (`0x406598`): `snprintf(buf, 64, "%d", v)`. -/
theorem ts_int {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs}
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hcfg : Cfg f)
    (hrip : f .RIP = 0x406598#64) (h4 : (f .GPR)[4]! = sp - 216) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsB E Φ sp ra dq' pm' Gr nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave #Hc := (show rtCtx pm ⊢ codeAt 0x406350#64 tsCode from
    (by unfold rtCtx; iintro ⟨-, #Ht, -⟩; iapply ts_code $$ Ht)) $$ HC
  ihave #Hf := (show rtCtx pm ⊢ bytesQ 0x412361#64 .discard pm ([37, 100] ++ [0]) from
    (by unfold rtCtx; iintro ⟨-, -, #Hro⟩; iapply roImg_bytes (by decide +kernel) $$ Hro)) $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave ⟨%B, %hB, Hb⟩ := ts_buf _ $$ Hb
  ihave ⟨⟨%w0, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (sp - 224) w0]
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have e4 : (f .GPR)[4]! - 8 = sp - 224 := by tsrfact [h4]
  have e5 : (f .GPR)[5]! = sp - 120 := by tsrfact [h4]
  have e7 : (f .GPR)[7]! = sp - 120 := by tsrfact [h4]
  have e6 : (f .GPR)[6]! = 64#64 := by tsrfact []
  have e2 : (f .GPR)[2]! = 0x412361#64 := by tsrfact []
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4065b1#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (rw [e4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  iapply ts_sne (ra1 := ra1) (fa := 0x412361#64) (fs := [37, 100]) (args := [(f .GPR)[1]!]) (ss := [])
    (m := 64) (Or.inl hra1) hpr' hsl hal hcfg hrip (by tsrfact [e4]) (by tsrfact [e5]) (by tsrfact [e7])
    (by tsrfact [e6]) (by tsrfact [e2]) hB hpm (by decide) (by decide)
    (fun R hR => ts_vaF_d (hR.2.1 3 (le_refl _) (by decide))) (fmt_d _ (by simp)) (by decide) $$
    HC HΦ Hf [] Hs Hr Hl Hb Hz [HW] HJ K
  · simp only [strsAt]; iempintro
  · iexact HW

set_option maxHeartbeats 8000000 in
/-- Functions (`0x406828`): `snprintf(buf, 64, "function %s() { [bytecode] }", p->name)`. -/
theorem ts_fn {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {p : Addr}
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hcfg : Cfg f)
    (hrip : f .RIP = 0x406828#64) (h4 : (f .GPR)[4]! = sp - 216) (h1 : (f .GPR)[1]! = p) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ nameAt p -∗ tsB E Φ sp ra dq' pm' Gr nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ #HN ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave #Hc := (show rtCtx pm ⊢ codeAt 0x406350#64 tsCode from
    (by unfold rtCtx; iintro ⟨-, #Ht, -⟩; iapply ts_code $$ Ht)) $$ HC
  ihave #Hf := (show rtCtx pm ⊢ bytesQ 0x41242c#64 .discard pm ((tsFnPre ++ 37 :: 115 :: 40 :: fnQ) ++ [0]) from
    (by unfold rtCtx; iintro ⟨-, -, #Hro⟩; iapply roImg_bytes (by decide +kernel) $$ Hro)) $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  unfold nameAt cstrQ
  icases HN with ⟨%nm, %pn, %sn, %⟨hpn, hnm, hsn⟩, #Hnp, %h0s, #Hsn⟩
  rw [ptsN_eq_bytes 8 (p + 8#64) nm, bytesOf_qword nm]
  ihave ⟨%B, %hB, Hb⟩ := ts_buf _ $$ Hb
  ihave ⟨⟨%w0, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (sp - 224) w0]
  xstep Hc
  xstep Hc with Hnp (v := nm)
  all_goals try (rw [h1])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword]))
  all_goals try (simpa using (huser 0 (by simp [qword])).canonical)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have e4 : (f .GPR)[4]! - 8 = sp - 224 := by tsrfact [h4]
  have e5 : (f .GPR)[5]! = sp - 120 := by tsrfact [h4]
  have e7 : (f .GPR)[7]! = sp - 120 := by tsrfact [h4]
  have e6 : (f .GPR)[6]! = 64#64 := by tsrfact []
  have e2 : (f .GPR)[2]! = 0x41242c#64 := by tsrfact []
  have e1 : (f .GPR)[1]! = nm := by tsrfact []
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x406845#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (rw [e4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have f1 : (f .GPR)[1]! = nm := by tsrfact [e1]
  iapply ts_sne (ra1 := ra1) (fa := 0x41242c#64) (fs := tsFnPre ++ 37 :: 115 :: 40 :: fnQ) (args := [nm])
    (ss := [⟨nm, .discard, pn, sn⟩]) (Or.inr (Or.inr hra1)) hpr' hsl hal hcfg hrip (by tsrfact [e4])
    (by tsrfact [e5]) (by tsrfact [e7]) (by tsrfact [e6]) (by tsrfact [e2]) hB hpm (by decide) (by decide)
    (fun R hR => ts_vaF_named fnQ (by decide) ((hR.2.1 3 (le_refl _) (by decide)).trans f1))
    ⟨_, ts_named_fmt fnQ (by decide) nm [] sn hnm hpn h0s, le_refl _⟩ (by simp [tsFnPre, fnQ]; omega) $$
    HC HΦ Hf [] Hs Hr Hl Hb Hz [HW] HJ K
  · simp only [strsAt]; isplit
    · iexact Hsn
    · iempintro
  · iexact HW

set_option maxHeartbeats 8000000 in
/-- Natives (`0x4063fb`, type 3): `snprintf(buf, 64, "function %s() { [native code] }", p->name)`. -/
theorem ts_nat {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {p : Addr}
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hcfg : Cfg f)
    (hrip : f .RIP = 0x4063fb#64) (h4 : (f .GPR)[4]! = sp - 216) (h1 : (f .GPR)[1]! = p)
    (h0 : (f .GPR)[0]!.setWidth 32 = 3#32) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ nameAt p -∗ tsB E Φ sp ra dq' pm' Gr nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ #HN ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave #Hc := (show rtCtx pm ⊢ codeAt 0x406350#64 tsCode from
    (by unfold rtCtx; iintro ⟨-, #Ht, -⟩; iapply ts_code $$ Ht)) $$ HC
  ihave #Hf := (show rtCtx pm ⊢ bytesQ 0x412ad0#64 .discard pm ((tsFnPre ++ 37 :: 115 :: 40 :: natQ) ++ [0]) from
    (by unfold rtCtx; iintro ⟨-, -, #Hro⟩; iapply roImg_bytes (by decide +kernel) $$ Hro)) $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  unfold nameAt cstrQ
  icases HN with ⟨%nm, %pn, %sn, %⟨hpn, hnm, hsn⟩, #Hnp, %h0s, #Hsn⟩
  rw [ptsN_eq_bytes 8 (p + 8#64) nm, bytesOf_qword nm]
  ihave ⟨%B, %hB, Hb⟩ := ts_buf _ $$ Hb
  ihave ⟨⟨%w0, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (sp - 224) w0]
  have hc0 : (gpr32 f 0 - 4#32 == 0) = false := by
    simp only [gpr32, hG, h0]; decide
  xstep Hc
  xstep Hc
  xstep Hc
  have a1 : (f .GPR)[1]! = p := by tsrfact [h1]
  have a4 : (f .GPR)[4]! = sp - 216 := by tsrfact [h4]
  have a2 : (f .GPR)[2]! = 0x412ad0#64 := by tsrfact []
  clear hgpr
  generalize hGa : f .GPR = Ga at *
  xstep Hc with Hnp (v := nm)
  all_goals try (rw [a1])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword]))
  all_goals try (simpa using (huser 0 (by simp [qword])).canonical)
  xstep Hc
  simp only [hc0] at hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have e4 : (f .GPR)[4]! - 8 = sp - 224 := by tsrfact [a4]
  have e5 : (f .GPR)[5]! = sp - 120 := by tsrfact [a4]
  have e7 : (f .GPR)[7]! = sp - 120 := by tsrfact [a4]
  have e6 : (f .GPR)[6]! = 64#64 := by tsrfact []
  have e2 : (f .GPR)[2]! = 0x412ad0#64 := by tsrfact [a2]
  have e1 : (f .GPR)[1]! = nm := by tsrfact []
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x406424#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (rw [e4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have f1 : (f .GPR)[1]! = nm := by tsrfact [e1]
  iapply ts_sne (ra1 := ra1) (fa := 0x412ad0#64) (fs := tsFnPre ++ 37 :: 115 :: 40 :: natQ) (args := [nm])
    (ss := [⟨nm, .discard, pn, sn⟩]) (Or.inr (Or.inl hra1)) hpr' hsl hal hcfg hrip (by tsrfact [e4])
    (by tsrfact [e5]) (by tsrfact [e7]) (by tsrfact [e6]) (by tsrfact [e2]) hB hpm (by decide) (by decide)
    (fun R hR => ts_vaF_named natQ (by decide) ((hR.2.1 3 (le_refl _) (by decide)).trans f1))
    ⟨_, ts_named_fmt natQ (by decide) nm [] sn hnm hpn h0s, le_refl _⟩ (by simp [tsFnPre, natQ]; omega) $$
    HC HΦ Hf [] Hs Hr Hl Hb Hz [HW] HJ K
  · simp only [strsAt]; isplit
    · iexact Hsn
    · iempintro
  · iexact HW

set_option maxHeartbeats 8000000 in
/-- Plain objects (`0x4063fb`, type 4): `snprintf(buf, 64, "[object Object]", p->shape)`. -/
theorem ts_obj {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {p : Addr}
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hcfg : Cfg f)
    (hrip : f .RIP = 0x4063fb#64) (h4 : (f .GPR)[4]! = sp - 216) (h1 : (f .GPR)[1]! = p)
    (h0 : (f .GPR)[0]!.setWidth 32 = 4#32) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ tyIs p .obj -∗ tsB E Φ sp ra dq' pm' Gr nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ #Hty ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave #Hc := (show rtCtx pm ⊢ codeAt 0x406350#64 tsCode from
    (by unfold rtCtx; iintro ⟨-, #Ht, -⟩; iapply ts_code $$ Ht)) $$ HC
  ihave #Hf := (show rtCtx pm ⊢ bytesQ 0x412411#64 .discard pm (tsObjQ ++ [0]) from
    (by unfold rtCtx; iintro ⟨-, -, #Hro⟩; iapply roImg_bytes (by decide +kernel) $$ Hro)) $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
  ihave ⟨Hob, Hcl⟩ := heap_open $$ HH Hty
  ihave Hob := (show objBody p Kind.obj ⊢ objBodyO p from .rfl) $$ Hob
  unfold objBodyO objRaw
  icases Hob with ⟨%sh, %ns, %vs, ⟨%cap, %d, %rest, %hc, Hcap, Hnp, Hdp, Hm⟩, #Hsa, #Hvs⟩
  rw [ptsN_eq_bytes 8 (p + 8#64) sh, bytesOf_qword sh]
  ihave ⟨%B, %hB, Hb⟩ := ts_buf _ $$ Hb
  ihave ⟨⟨%w0, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (sp - 224) w0]
  have hc0 : (gpr32 f 0 - 4#32 == 0) = true := by
    simp only [gpr32, hG, h0]; decide
  xstep Hc
  xstep Hc
  xstep Hc
  have a1 : (f .GPR)[1]! = p := by tsrfact [h1]
  have a4 : (f .GPR)[4]! = sp - 216 := by tsrfact [h4]
  have a2 : (f .GPR)[0]! = 0x412411#64 := by tsrfact []
  clear hgpr
  generalize hGa : f .GPR = Ga at *
  xstep Hc with Hnp (v := sh)
  all_goals try (rw [a1])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword]))
  all_goals try (simpa using (huser 0 (by simp [qword])).canonical)
  xstep Hc
  simp only [hc0] at hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have e4 : (f .GPR)[4]! - 8 = sp - 224 := by tsrfact [a4]
  have e5 : (f .GPR)[5]! = sp - 120 := by tsrfact [a4]
  have e7 : (f .GPR)[7]! = sp - 120 := by tsrfact [a4]
  have e6 : (f .GPR)[6]! = 64#64 := by tsrfact []
  have e2 : (f .GPR)[2]! = 0x412411#64 := by tsrfact [a2]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x406424#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (rw [e4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  ihave HH := Hcl $$ [Hcap Hnp Hdp Hm]
  · simp only [objBody, objBodyO, objRaw]
    iexists sh, ns, vs; isplitl [Hcap Hnp Hdp Hm]
    · iexists cap, d, rest; rw [ptsN_eq_bytes 8 (p + 8#64) sh, bytesOf_qword sh]; iframe; ipureintro; exact hc
    isplit
    · iexact Hsa
    · iexact Hvs
  ihave HW : rtWorld $$ [Hos HS He HA HH Hbn Hd Hsd]
  · unfold rtWorld; iexists os; iframe
  iapply ts_sne (ra1 := ra1) (fa := 0x412411#64) (fs := tsObjQ) (args := []) (ss := [])
    (m := tsObjQ.length + 0)    (Or.inr (Or.inl hra1)) hpr' hsl hal hcfg hrip (by tsrfact [e4])
    (by tsrfact [e5]) (by tsrfact [e7]) (by tsrfact [e6]) (by tsrfact [e2]) hB hpm (by decide) (by decide)
    (fun R _ => by simpa using (ts_vaF_lits (R := R) (O := []) (c := ⟨24, 48, 0⟩) (args := []) tsObjQ
      (by decide) (VaF.nil _ _)))
    ⟨_, by simpa using FmtS.lits (args := []) tsObjQ (by decide) (FmtS.nil _), Nat.le_refl _⟩ (by decide) $$
    HC HΦ Hf [] Hs Hr Hl Hb Hz HW HJ K
  simp only [strsAt]; iempintro

set_option maxHeartbeats 8000000 in
/-- `0x4067e7`: `strcpy(buf, s)` of the read-only C string `cs` at RSI. -/
theorem ts_cpy {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {a : Addr} {cs : List Byte}
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hcfg : Cfg f)
    (hrip : f .RIP = 0x4067e7#64) (h4 : (f .GPR)[4]! = sp - 216) (h6 : (f .GPR)[6]! = a)
    (h0 : 0 ∉ cs) (hl : cs.length < 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ bytesQ a .discard pm (cs ++ [0]) -∗ tsB E Φ sp ra dq' pm' Gr nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ #Hcs ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave #Hc := (show rtCtx pm ⊢ codeAt 0x406350#64 tsCode from
    (by unfold rtCtx; iintro ⟨-, #Ht, -⟩; iapply ts_code $$ Ht)) $$ HC
  ihave ⟨%hpm, #Ht, -⟩ := (show rtCtx pm ⊢ iprop(⌜pm.r = true⌝ ∗ textCode ∗ roImg pm) from
    by unfold rtCtx; exact .rfl) $$ HC
  ihave ⟨%B, %hB, Hb⟩ := ts_buf _ $$ Hb
  ihave ⟨⟨%w0, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (sp - 224) w0]
  xstep Hc
  xstep Hc
  have e4 : (f .GPR)[4]! - 8 = sp - 224 := by tsrfact [h4]
  have e5 : (f .GPR)[5]! = sp - 120 := by tsrfact [h4]
  have e7 : (f .GPR)[7]! = sp - 120 := by tsrfact [h4]
  have e6 : (f .GPR)[6]! = a := by tsrfact [h6]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4067f4#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (rw [e4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have f4 : (f .GPR)[4]! = sp - 224 := by tsrfact [e4]
  have f5 : (f .GPR)[5]! = sp - 120 := by tsrfact [e5]
  have f7 : (f .GPR)[7]! = sp - 120 := by tsrfact [e7]
  have f6 : (f .GPR)[6]! = a := by tsrfact [e6]
  clear hgpr
  rw [← List.take_append_drop (cs.length + 1) B]
  ihave ⟨Hb, Hbr⟩ := (bytesQ_append _ _ (sp - 120)).1 $$ Hb
  have S := strcpy_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (dq := .discard)
    (ps := pm) (pd := rwPerm) (s := cs) (ds := B.take (cs.length + 1)) hcfg hrip rfl hpm rfl rfl
    (by simp [hB]; omega)
  rw [f4, f6, f7] at S
  iapply S $$ Ht [] Hb Hr
  · unfold cstrQ; isplit
    · ipureintro; exact h0
    · iexact Hcs
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨-, -, Hb⟩ Hr
  ihave Hr := ts_slot1 $$ Hr
  have hlt : (B.take (cs.length + 1)).length = (cs ++ [0]).length := by simp [hB]; omega
  rw [show (B.take (cs.length + 1)).length = (cs ++ [0]).length from hlt] at *
  ihave Hb := (bytesQ_append _ _ (sp - 120)).2 $$ [Hb Hbr]
  · iframe
  have g4 : (f2 .GPR)[4]! = sp - 216 := by rw [h42]; bv_omega
  have g5 : (f2 .GPR)[5]! = sp - 120 := (hk2 5 (by decide)).trans f5
  clear S hk2 h42
  generalize hGf : f2 .GPR = G2 at *
  rw [hra1] at hrip2
  xstep Hc
  iapply ts_tail (cs := cs) (rest := B.drop (cs.length + 1)) hpr' hsl hcfg hrip (by tsrfact [g4]) (by tsrfact [g5])
    (by simp [hB]; omega) h0 $$ HC HΦ Hs Hr Hl [Hb] Hz HW HJ K
  rw [show cs ++ 0 :: B.drop (cs.length + 1) = cs ++ [0] ++ B.drop (cs.length + 1) by simp]
  iexact Hb

set_option maxHeartbeats 8000000 in
/-- `0x4067c8`: an infinite or NaN double `v` is printed as `NaN`, `Infinity` or `-Infinity`. -/
theorem ts_inf {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs}
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hcfg : Cfg f)
    (hrip : f .RIP = 0x4067c8#64) (h4 : (f .GPR)[4]! = sp - 216) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsB E Φ sp ra dq' pm' Gr nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ HB
  ihave #Hc := (show rtCtx pm ⊢ codeAt 0x406350#64 tsCode from
    (by unfold rtCtx; iintro ⟨-, #Ht, -⟩; iapply ts_code $$ Ht)) $$ HC
  ihave #Hn := (show rtCtx pm ⊢ bytesQ 0x412403#64 .discard pm ([78, 97, 78] ++ [0]) from (by
    unfold rtCtx; iintro ⟨-, -, #Hro⟩; iapply roImg_bytes (by decide +kernel) $$ Hro)) $$ HC
  ihave #Hm := (show rtCtx pm ⊢ bytesQ 0x412407#64 .discard pm ([45, 73, 110, 102, 105, 110, 105, 116,
      121] ++ [0]) from (by
    unfold rtCtx; iintro ⟨-, -, #Hro⟩; iapply roImg_bytes (by decide +kernel) $$ Hro)) $$ HC
  ihave #Hi := (show rtCtx pm ⊢ bytesQ 0x412408#64 .discard pm ([73, 110, 102, 105, 110, 105, 116,
      121] ++ [0]) from (by
    unfold rtCtx; iintro ⟨-, -, #Hro⟩; iapply roImg_bytes (by decide +kernel) $$ Hro)) $$ HC
  xstep Hc
  xstep Hc
  xstep Hc
  obtain ⟨hzf, hsf, -⟩ := hpost4 (by decide)
  xstep Hc
  by_cases hm : G0[7]! <<< (12#8 &&& 63#8) == 0
  · rw [hm] at hrip
    rw [BitVec.ofBool_true, if_neg (by decide)] at hrip
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    by_cases hs : G0[7]!.msb
    · iapply ts_cpy (a := 0x412407#64) hpr' hsl hcfg hrip (by tsrfact [h4]) (by tsrfact [hs])
        (by decide) (by decide) $$ HC HΦ Hm HB
    · iapply ts_cpy (a := 0x412408#64) hpr' hsl hcfg hrip (by tsrfact [h4]) (by tsrfact [hs])
        (by decide) (by decide) $$ HC HΦ Hi HB
  · simp only [Bool.not_eq_true] at hm
    rw [hm] at hrip
    rw [BitVec.ofBool_false, if_pos (by decide)] at hrip
    iapply ts_cpy (a := 0x412403#64) hpr' hsl hcfg hrip (by tsrfact [h4]) (by tsrfact [])
      (by decide) (by decide) $$ HC HΦ Hn HB

end heap

end SafeJIT.X86.Sep
