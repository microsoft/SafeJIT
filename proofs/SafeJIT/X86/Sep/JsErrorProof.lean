/-
`js_error` in separation logic: `js_error_spec` and `js_error_lit`.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.VfprintfFprintf
import SafeJIT.X86.Sep.Runtime
import SafeJIT.Sep.Model.Perror

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `js_error`, `0x405ff0`–`0x4060cb`. -/
def jeCode : List Byte :=
  [0x53, 0x48, 0x89, 0xfb, 0x48, 0x81, 0xec, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x74, 0x24, 0x28,
   0x48, 0x89, 0x54, 0x24, 0x30, 0x48, 0x89, 0x4c, 0x24, 0x38, 0x4c, 0x89, 0x44, 0x24, 0x40, 0x4c,
   0x89, 0x4c, 0x24, 0x48, 0x84, 0xc0, 0x74, 0x37, 0x0f, 0x29, 0x44, 0x24, 0x50, 0x0f, 0x29, 0x4c,
   0x24, 0x60, 0x0f, 0x29, 0x54, 0x24, 0x70, 0x0f, 0x29, 0x9c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x0f,
   0x29, 0xa4, 0x24, 0x90, 0x00, 0x00, 0x00, 0x0f, 0x29, 0xac, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x0f,
   0x29, 0xb4, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x0f, 0x29, 0xbc, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48,
   0x8b, 0x3d, 0x32, 0xc1, 0x01, 0x00, 0x48, 0x8d, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0xc7, 0x44,
   0x24, 0x08, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x44, 0x24, 0x10, 0x48, 0x8d, 0x44, 0x24, 0x20,
   0xc7, 0x44, 0x24, 0x0c, 0x30, 0x00, 0x00, 0x00, 0x48, 0x89, 0x44, 0x24, 0x18, 0xe8, 0x3e, 0x44,
   0x00, 0x00, 0xba, 0x09, 0x00, 0x00, 0x00, 0xbe, 0x01, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x0d, 0xed,
   0xc0, 0x01, 0x00, 0xbf, 0xfb, 0x83, 0x41, 0x00, 0xe8, 0xe3, 0x47, 0x00, 0x00, 0x48, 0x8b, 0x3d,
   0xdc, 0xc0, 0x01, 0x00, 0x48, 0x8d, 0x54, 0x24, 0x08, 0x48, 0x89, 0xde, 0xe8, 0x4f, 0x44, 0x00,
   0x00, 0x48, 0x8b, 0x35, 0xc8, 0xc0, 0x01, 0x00, 0xbf, 0x0a, 0x00, 0x00, 0x00, 0xe8, 0xde, 0x45,
   0x00, 0x00, 0xbf, 0x01, 0x00, 0x00, 0x00, 0xe8, 0x64, 0x57, 0x00, 0x00]

variable [G : EngineGS]

theorem je_code : textCode ⊢ codeAt 0x405ff0#64 jeCode := textCode_code (by decide +kernel)

theorem argsAt5 {a : Addr} {v0 v1 v2 v3 v4 : BitVec 64} :
    ptsN a (.own 1) rwPerm 8 v0 ∗ ptsN (a + 8) (.own 1) rwPerm 8 v1 ∗ ptsN (a + 16) (.own 1) rwPerm 8 v2 ∗
      ptsN (a + 24) (.own 1) rwPerm 8 v3 ∗ ptsN (a + 32) (.own 1) rwPerm 8 v4 ⊢
      argsAt a (.own 1) rwPerm [v0, v1, v2, v3, v4] := by
  simp only [argsAt]
  rw [show a + 8 + 8 = a + 16 by bv_omega, show a + 16 + 8 = a + 24 by bv_omega,
    show a + 24 + 8 = a + 32 by bv_omega]
  iintro ⟨H0, H1, H2, H3, H4⟩; iframe H0 H1 H2 H3 H4

theorem je_vaF_lits {R O : List (BitVec 64)} {c : VaCur} {args : List (BitVec 64)} :
    ∀ l : List Byte, 37 ∉ l → VaF R O l c args
  | [], _ => VaF.nil _ _
  | _ :: l, hl => VaF.lit _ _ _ _ (fun e => hl (e ▸ List.mem_cons_self ..))
      (je_vaF_lits l (fun e => hl (List.mem_cons_of_mem _ e)))

variable [SafeJIT.Holds fflush_spec.Stmt] [SafeJIT.Holds fwrite_spec.Stmt]
  [SafeJIT.Holds vfprintf_spec.Stmt] [SafeJIT.Holds fputc_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `js_error` from `0x40609d`: `vfprintf(stderr, fmt, ap); fputc('\n', stderr); exit(1)`. -/
theorem je_vf {E : CoPset} {Φ : Byte → IP} {sp fmt pso pse : Addr} {os : OS}
    {fo uo ao fe ue ae : BitVec 32} {qo qe : Nat} {pm pf po : Perm} {dqf dqo : DFrac} {fs : List Byte}
    {R O args : List (BitVec 64)} {ss : List StrR}
    (hpf : pf.r = true) (hpo : po.r = true) (h0 : 0 ∉ fs) (hfs : fs.length < 2 ^ 64) (hpm : pm.r = true)
    (hvaR : VaF R O fs ⟨8, 48, 0⟩ args) (hV : ∃ mr, FmtS fs args ss mr ∧ mr < 2 ^ 64)
    (hsl : 1576 ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (hout : OutFd os fo ∧ OutFd os fe ∧ pso ≠ 0 ∧ pse ≠ 0)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40609d#64)
    (h4 : (f .GPR)[4]! = sp - 216) (h3 : (f .GPR)[3]! = fmt) :
    ⊢ textCode -∗ codeAt 0x405ff0#64 jeCode -∗ □ fmtRo pm -∗ slots (sp - 1568) 168 -∗ word8 (sp - 224) -∗
      vaAt (sp - 208) (sp - 184) (sp + 8) ⟨8, 48, 0⟩ (.own 1) rwPerm dqo po R O -∗ osIs os -∗
      ptsN &stdout#64 (.own 1) rwPerm 8 pso -∗ ptsN &stderr#64 .discard rwPerm 8 pse -∗
      fileAt pso fo uo ao qo -∗ fileAt pse fe ue ae qe -∗
      bytesQ fmt dqf pf (fs ++ [0]) -∗ strsAt ss -∗ bnAt eBn -∗ anyBytes eDig 780 -∗ Φ 1 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨mr, hmr, hm⟩ := hV
  generalize hG : f .GPR = G0 at *
  iintro #Ht #Hc #HF Hs Hra HA Hos Hpo Hpe HFo HFe HB HSs Hbn Hd HΦ
  rw [ptsN_eq_bytes 8 &stderr#64]
  xstep Hc with Hpe (v := pse)
  all_goals try mside
  xstep Hc
  xstep Hc
  ihave ⟨%w224, Hra⟩ := Hra
  rw [ptsN_eq_bytes 8 (sp - 224) w224]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4060b1#64 := ⟨_, rfl⟩
  xstep Hc with Hra writes (bytesOf 8 ra1)
  all_goals try rw [h4, show sp - 216 - 8 = sp - 224 by bv_omega]
  all_goals try (subst hra1; mside)
  have k4 : (f .GPR)[4]! = sp - 224 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [h4]; bv_omega
  have k2 : (f .GPR)[2]! = sp - 208 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [h4]; bv_omega
  have k7 : (f .GPR)[7]! = pse := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
  have k6 : (f .GPR)[6]! = fmt := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    exact h3
  have hal' : (f .GPR)[4]!.toNat % 16 = 8 := by rw [k4]; bv_omega
  have M := vfprintf_spec (E := E) (Φ := Φ) (os := os) (fd := fe) (u := ue) (af := ae) (pos := qe)
    (m := mr) (dqf := dqf) (pf := pf) (fs := fs) (dqr := .own 1) (pr := rwPerm) (dqa := dqo) (pa := po)
    (rsa := sp - 184) (ov := sp + 8) (c := ⟨8, 48, 0⟩) (R := R) (O := O) (args := args) (ss := ss)
    (pm := pm) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl hal' ‹pf.r = true› rfl hpo h0 hm hfs hpm
    hvaR ⟨mr, hmr, Nat.le_refl _⟩ (by rw [k7]; exact hout.2.2.2) hout.2.1 (by rw [k4]; bv_omega)
  rw [k4, k2, k7, k6, show sp - 224 - 1344 = sp - 1568 by bv_omega] at M
  rw [bytesOf_qword ra1]
  iapply M $$ Ht HF Hs Hos HFe HB HA HSs Hbn Hd Hra
  iintro %f2 %⟨hcfg2, hrip2, h42, -⟩ ⟨%os3, %c', %hs3, Hs, Hos, ⟨%fd3, %u3, %af3, %pos3, %hfd3, HFe⟩,
    -, -, -, -, -⟩ Hra
  subst hra1
  clear M k4 k2 k7 k6 hal' hgpr hrip
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc with Hpe (v := pse)
  all_goals try mside
  xstep Hc
  ihave Hra := slot_of_qword' $$ Hra
  ihave ⟨⟨%w1, Hra⟩, -⟩ := slots_succ.1 $$ Hra
  rw [ptsN_eq_bytes 8 (sp - 224) w1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x4060c2#64 := ⟨_, rfl⟩
  have hs8 : G2[4]! - 8 = sp - 224 := by rw [h42]; bv_omega
  xstep Hc with Hra writes (bytesOf 8 ra2)
  all_goals try rw [hs8]
  all_goals try (subst hra2; mside)
  have k4 : (f2 .GPR)[4]! = sp - 224 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    exact hs8
  have k6 : (f2 .GPR)[6]! = pse := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
  have M := fputc_spec (E := E) (Φ := Φ) (os := os3) (fd := fd3) (u := u3) (af := af3) (pos := pos3)
    (ra := ra2) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl (hfd3.of_same hs3)
  rw [k4, k6, show sp - 224 - 128 = sp - 352 by bv_omega] at M
  rw [bytesOf_qword ra2]
  ihave ⟨-, Hs⟩ := (slots_split (a := sp - 1568) (b := sp - 352) 152 16 (by bv_omega)).1 $$ Hs
  iapply M $$ Ht Hs Hos HFe Hra
  iintro %f3 %⟨hcfg3, hrip3, h43, -⟩ ⟨%os4, %pos4, %hs4, Hs, Hos, HFe⟩ Hra
  subst hra2
  clear M k4 k6 hs8 hgpr hrip
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc
  ihave Hra := slot_of_qword' $$ Hra
  ihave ⟨⟨%w2, Hra⟩, -⟩ := slots_succ.1 $$ Hra
  rw [ptsN_eq_bytes 8 (sp - 224) w2]
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x4060cc#64 := ⟨_, rfl⟩
  have hs8 : G3[4]! - 8 = sp - 224 := by rw [h43]; bv_omega
  xstep Hc with Hra writes (bytesOf 8 ra3)
  all_goals try rw [hs8]
  all_goals try (subst hra3; mside)
  have k4 : (f3 .GPR)[4]! = sp - 224 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    exact hs8
  have k7 : (f3 .GPR)[7]!.setWidth 8 = 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    decide
  ihave ⟨-, Hs⟩ := (slots_split (a := sp - 352) (b := sp - 304) 6 10 (by bv_omega)).1 $$ Hs
  have X := libc_exit_spec (E := E) (Φ := Φ) (os := os4) hcfg hrip
  rw [k4, k7, show sp - 224 - 80 = sp - 304 by bv_omega] at X
  ihave Hpe := (show bytesQ &stderr#64 .discard rwPerm (bytesOf 8 pse) ⊢ ptsN &stderr#64 .discard rwPerm 8 pse by
    rw [ptsN_eq_bytes]) $$ Hpe
  iapply X $$ Ht Hs Hos [Hpo Hpe HFo HFe] HΦ
  iexists pso, pse, fo, uo, ao, fd3, u3, af3, qo, pos4
  iframe Hpo Hpe HFo HFe
  ipureintro
  exact ⟨hout.1.of_same (hs3.trans hs4), (hfd3.of_same hs3).of_same hs4, hout.2.2.1, hout.2.2.2⟩

set_option maxHeartbeats 8000000 in
/-- `js_error` from `0x40604f`: build the `va_list`, `fflush(stdout)`,
`fwrite("Uncaught ", 1, 9, stderr)` and continue with `je_vf`. -/
theorem je_tail {E : CoPset} {Φ : Byte → IP} {sp fmt : Addr} {os : OS}
    {pm pf po : Perm} {dqf dqo : DFrac} {fs : List Byte}
    {R O args : List (BitVec 64)} {ss : List StrR}
    (hpf : pf.r = true) (hpo : po.r = true) (h0 : 0 ∉ fs) (hfs : fs.length < 2 ^ 64) (hpm : pm.r = true)
    (hvaR : VaF R O fs ⟨8, 48, 0⟩ args) (hV : ∃ mr, FmtS fs args ss mr ∧ mr < 2 ^ 64)
    (hsl : 1576 ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hR : R.length = 22)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40604f#64)
    (h4 : (f .GPR)[4]! = sp - 216) (h3 : (f .GPR)[3]! = fmt) :
    ⊢ textCode -∗ codeAt 0x405ff0#64 jeCode -∗ □ fmtRo pm -∗ □ rtRo pm -∗ slots (sp - 1568) 168 -∗
      word8 (sp - 224) -∗ word8 (sp - 208) -∗ word8 (sp - 200) -∗ word8 (sp - 192) -∗
      argsAt (sp - 184) (.own 1) rwPerm R -∗ osIs os -∗ stdStreams os -∗
      bytesQ fmt dqf pf (fs ++ [0]) -∗ argsAt (sp + 8) dqo po O -∗ strsAt ss -∗ bnAt eBn -∗
      anyBytes eDig 780 -∗ Φ 1 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Ht #Hc #HF #HR Hs Hra H208 H200 H192 HA Hos
    ⟨%pso, %pse, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hout⟩ HB HO HSs Hbn Hd HΦ
  icases HR with ⟨-, #Hu⟩
  rw [ptsN_eq_bytes 8 &stdout#64]
  xstep Hc with Hpo (v := pso)
  all_goals try mside
  xstep Hc
  ihave H208 := slots_any 1 _ $$ [H208]
  · iapply slots_of_word $$ H208
  ihave ⟨%bs, %hbl, H208⟩ := fp_any_open $$ H208
  obtain ⟨b1, b2, rfl, hb1, hb2⟩ : ∃ b1 b2 : List Byte, bs = b1 ++ b2 ∧ b1.length = 4 ∧ b2.length = 4 :=
    ⟨bs.take 4, bs.drop 4, (List.take_append_drop _ _).symm, by simp; omega, by simp; omega⟩
  ihave ⟨H208, H204⟩ := (bytesQ_append _ _ _).1 $$ H208
  rw [hb1, show sp - 208 + BitVec.ofNat 64 4 = sp - 204 by bv_omega]
  xstep Hc with H208 writes (bytesOf 4 (8#32))
  all_goals try (rw [h4, show sp - 216 + 8#64 = sp - 208 by bv_omega])
  · simpa using (huser 0 (by simp [hb1])).canonical
  · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [hb1])
  · simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp [hb1])
  · simpa [hb1] using writes_store (μ := μ) (a := sp - 208) (n := 4) 8#32
  · exact hdat.store hb1 (by decide) _
  · simp [hb1]
  ihave ⟨%w200, H200⟩ := H200
  rw [ptsN_eq_bytes 8 (sp - 200) w200]
  xstep Hc with H200 writes (bytesOf 8 (sp + 8))
  all_goals try (rw [h4, show sp - 216 + 16#64 = sp - 200 by bv_omega])
  all_goals try (rw [show sp - 216 + 224#64 = sp + 8 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc with H204 writes (bytesOf 4 (48#32))
  all_goals try (rw [h4, show sp - 216 + 12#64 = sp - 204 by bv_omega])
  · simpa using (huser 0 (by simp [hb2])).canonical
  · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [hb2])
  · simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp [hb2])
  · simpa [hb2] using writes_store (μ := μ) (a := sp - 204) (n := 4) 48#32
  · exact hdat.store hb2 (by decide) _
  · simp [hb2]
  ihave ⟨%w192, H192⟩ := H192
  rw [ptsN_eq_bytes 8 (sp - 192) w192]
  xstep Hc with H192 writes (bytesOf 8 (sp - 184))
  all_goals try (rw [h4, show sp - 216 + 24#64 = sp - 192 by bv_omega])
  all_goals try (rw [show sp - 216 + 32#64 = sp - 184 by bv_omega])
  all_goals try mside
  ihave ⟨%w224, Hra⟩ := Hra
  rw [ptsN_eq_bytes 8 (sp - 224) w224]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x406082#64 := ⟨_, rfl⟩
  xstep Hc with Hra writes (bytesOf 8 ra1)
  all_goals try rw [h4, show sp - 216 - 8 = sp - 224 by bv_omega]
  all_goals try (subst hra1; mside)
  have k4 : (f .GPR)[4]! = sp - 224 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [h4]; bv_omega
  have k7 : (f .GPR)[7]! = pso := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
  have k3 : (f .GPR)[3]! = fmt := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    exact h3
  have M := fflush_spec (E := E) (Φ := Φ) (os := os) (fd := fo) (u := uo) (af := ao) (pos := qo)
    (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl (by rw [k7]; exact hout.2.2.1)
    (fun _ => hout.1)
  rw [k4, k7, show sp - 224 - 64 = sp - 288 by bv_omega] at M
  rw [bytesOf_qword ra1]
  ihave ⟨Hs, Hs8⟩ := (slots_split (a := sp - 1568) (b := sp - 288) 160 8 (by bv_omega)).1 $$ Hs
  iapply M $$ Ht Hs8 Hos HFo Hra
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%os1, %hs1, Hs8, Hos, HFo⟩ Hra
  subst hra1
  have e3 : (f2 .GPR)[3]! = fmt := (hk2 3 (by decide)).trans k3
  ihave Hs := slots_cat 160 8 (by bv_omega) $$ Hs Hs8
  clear M k4 k7 k3 hk2 hgpr hrip
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 &stderr#64]
  xstep Hc with Hpe (v := pse)
  all_goals try mside
  xstep Hc
  ihave Hra := slot_of_qword' $$ Hra
  ihave ⟨⟨%w1, Hra⟩, -⟩ := slots_succ.1 $$ Hra
  rw [ptsN_eq_bytes 8 (sp - 224) w1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40609d#64 := ⟨_, rfl⟩
  have hs8 : G2[4]! - 8 = sp - 224 := by rw [h42]; bv_omega
  xstep Hc with Hra writes (bytesOf 8 ra2)
  all_goals try rw [hs8]
  all_goals try (subst hra2; mside)
  have k4 : (f2 .GPR)[4]! = sp - 224 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    exact hs8
  have k1 : (f2 .GPR)[1]! = pse := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
  have k7 : (f2 .GPR)[7]! = &"Uncaught "#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
  have k3 : (f2 .GPR)[3]! = fmt := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    exact e3
  have hlen : uncMsg.length = (f2 .GPR)[6]!.toNat * (f2 .GPR)[2]!.toNat := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    decide
  have M := fwrite_spec (E := E) (Φ := Φ) (os := os1) (fd := fe) (u := ue) (af := ae) (pos := qe)
    (dq := .discard) (p := pm) (bs := uncMsg) (ra := ra2) (dq' := .own 1) (pm' := rwPerm)
    hcfg hrip rfl (hout.2.1.of_same hs1) hlen hpm
  rw [k4, k1, k7, show sp - 224 - 112 = sp - 336 by bv_omega] at M
  rw [bytesOf_qword ra2]
  ihave ⟨Hs, Hs14⟩ := (slots_split (a := sp - 1568) (b := sp - 336) 154 14 (by bv_omega)).1 $$ Hs
  iapply M $$ Ht Hs14 Hos HFe Hu Hra
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨%os2, %pos2, %hs2, Hs14, Hos, HFe, -⟩ Hra
  subst hra2
  have e3 : (f3 .GPR)[3]! = fmt := (hk3 3 (by decide)).trans k3
  have e4 : (f3 .GPR)[4]! = sp - 216 := by rw [h43]; bv_omega
  ihave Hs := slots_cat 154 14 (by bv_omega) $$ Hs Hs14
  ihave Hra := slot_of_qword' $$ Hra
  ihave ⟨Hra, -⟩ := slots_succ.1 $$ Hra
  ihave Hpo := ptsN_of_bytes $$ Hpo
  ihave Hpe := (show bytesQ &stderr#64 .discard rwPerm (bytesOf 8 pse) ⊢ ptsN &stderr#64 .discard rwPerm 8 pse by
    rw [ptsN_eq_bytes]) $$ Hpe
  have hs12 := hs1.trans hs2
  iapply (je_vf ‹pf.r = true› hpo h0 hfs hpm hvaR hV hsl hal
    ⟨hout.1.of_same hs12, hout.2.1.of_same hs12, hout.2.2.1, hout.2.2.2⟩ hcfg3 hrip3 e4 e3) $$
    Ht Hc HF Hs Hra [H208 H204 H200 H192 HA HO] Hos Hpo Hpe HFo HFe HB HSs Hbn Hd HΦ
  unfold vaAt
  dsimp only
  isplitr; · ipureintro; simp [hR]
  rw [ptsN_eq_bytes, ptsN_eq_bytes, ptsN_eq_bytes, ptsN_eq_bytes,
    show sp - 208 + 4 = sp - 204 by bv_omega, show sp - 208 + 8 + 8 = sp - 192 by bv_omega,
    show sp - 208 + 8 = sp - 200 by bv_omega, show sp + 8 + BitVec.ofNat 64 (8 * 0) = sp + 8 by bv_omega]
  iframe

set_option maxHeartbeats 16000000 in
spec_holds js_error_spec := by
  replace hrip : f .RIP = 0x405ff0#64 := hrip
  have hva' : ∀ R : List (BitVec 64), R.length = 22 →
      (∀ i, 1 ≤ i → i < 6 → R.getD i 0 = (f .GPR)[[7, 6, 2, 1, 8, 9].getD i 0]!) →
      ((f .GPR)[0]!.setWidth 8 ≠ 0 → ∀ j, j < 8 → R.getD (6 + 2 * j) 0 = (f .ZMM)[j]!.extractLsb' 0 64) →
      VaF R O fs ⟨8, 48, 0⟩ args := fun R a b c => hva R ⟨a, b, c⟩
  clear hva
  generalize hZ : f .ZMM = Z at *
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #Ht #HF #HR Hs Hos HS HB HO HSs Hbn Hd HΦ
  ihave #Hc := je_code $$ Ht
  ihave ⟨Hs, H8, -⟩ := slots_pick (b := sp - 8) 195 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, HX⟩ := (slots_split (a := sp - 1568) (b := sp - 136) 179 16 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, H144, -⟩ := slots_pick (b := sp - 144) 178 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H152, -⟩ := slots_pick (b := sp - 152) 177 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H160, -⟩ := slots_pick (b := sp - 160) 176 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H168, -⟩ := slots_pick (b := sp - 168) 175 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H176, -⟩ := slots_pick (b := sp - 176) 174 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H01⟩ := (slots_split (a := sp - 1568) (b := sp - 184) 173 1 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, H192, -⟩ := slots_pick (b := sp - 192) 172 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H200, -⟩ := slots_pick (b := sp - 200) 171 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H208, -⟩ := slots_pick (b := sp - 208) 170 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, -, -⟩ := slots_pick (b := sp - 216) 169 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, Hra, -⟩ := slots_pick (b := sp - 224) 168 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨%w8, H8⟩ := H8
  rw [ptsN_eq_bytes 8 (sp - 8) w8]
  xstep Hc with H8 writes (bytesOf 8 Gr[3]!)
  all_goals try rw [hsp]
  all_goals try mside
  xstep Hc
  xstep Hc
  have g4 : (f .GPR)[4]! = sp - 216 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [hsp]; bv_omega
  have g3 : (f .GPR)[3]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
  have g : ∀ j, j ≠ 3 → j ≠ 4 → (f .GPR)[j]! = Gr[j]! := by
    intro j j3 j4; rw [hgpr]
    simp only [vector_set!_getElem!_ne _ _ _ _ j4.symm, vector_set!_getElem!_ne _ _ _ _ j3.symm]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨%w, H176⟩ := H176
  rw [ptsN_eq_bytes 8 (sp - 176) w]
  xstep Hc with H176 writes (bytesOf 8 G1[6]!)
  all_goals try rw [g4, show sp - 216 + 40#64 = sp - 176 by bv_omega]
  all_goals try mside
  ihave ⟨%w, H168⟩ := H168
  rw [ptsN_eq_bytes 8 (sp - 168) w]
  xstep Hc with H168 writes (bytesOf 8 G1[2]!)
  all_goals try rw [g4, show sp - 216 + 48#64 = sp - 168 by bv_omega]
  all_goals try mside
  ihave ⟨%w, H160⟩ := H160
  rw [ptsN_eq_bytes 8 (sp - 160) w]
  xstep Hc with H160 writes (bytesOf 8 G1[1]!)
  all_goals try rw [g4, show sp - 216 + 56#64 = sp - 160 by bv_omega]
  all_goals try mside
  ihave ⟨%w, H152⟩ := H152
  rw [ptsN_eq_bytes 8 (sp - 152) w]
  xstep Hc with H152 writes (bytesOf 8 G1[8]!)
  all_goals try rw [g4, show sp - 216 + 64#64 = sp - 152 by bv_omega]
  all_goals try mside
  ihave ⟨%w, H144⟩ := H144
  rw [ptsN_eq_bytes 8 (sp - 144) w]
  xstep Hc with H144 writes (bytesOf 8 G1[9]!)
  all_goals try rw [g4, show sp - 216 + 72#64 = sp - 144 by bv_omega]
  all_goals try mside
  xstep Hc
  xstep Hc
  ihave ⟨%W, %hW, H01⟩ := slots_argsAt 1 _ $$ H01
  ihave H176 := ptsN_of_bytes $$ H176
  ihave H168 := ptsN_of_bytes $$ H168
  ihave H160 := ptsN_of_bytes $$ H160
  ihave H152 := ptsN_of_bytes $$ H152
  ihave H144 := ptsN_of_bytes $$ H144
  ihave HGW := argsAt5 $$ [H176 H168 H160 H152 H144]
  · rw [show sp - 176 + 8 = sp - 168 by bv_omega, show sp - 176 + 16 = sp - 160 by bv_omega,
      show sp - 176 + 24 = sp - 152 by bv_omega, show sp - 176 + 32 = sp - 144 by bv_omega]
    iframe H176 H168 H160 H152 H144
  ihave HW := (argsAt_append _ _ _).2 $$ [H01 HGW]
  · rw [hW, show sp - 184 + BitVec.ofNat 64 (8 * 1) = sp - 176 by bv_omega]; iframe H01 HGW
  have h3 : (f .GPR)[3]! = Gr[7]! := by rw [hgpr, g3]
  have h4 : (f .GPR)[4]! = sp - 216 := by rw [hgpr, g4]
  obtain ⟨w0, rfl⟩ : ∃ w0, W = [w0] := by
    rcases W with _ | ⟨w0, _ | _⟩ <;> simp at hW; exact ⟨w0, rfl⟩
  have hgw : ∀ (X : List (BitVec 64)), ∀ i, 1 ≤ i → i < 6 →
      (([w0] ++ [G1[6]!, G1[2]!, G1[1]!, G1[8]!, G1[9]!]) ++ X).getD i 0 = Gr[[7, 6, 2, 1, 8, 9].getD i 0]! := by
    intro X i h1 h6
    rw [g 6 (by decide) (by decide), g 2 (by decide) (by decide), g 1 (by decide) (by decide),
      g 8 (by decide) (by decide), g 9 (by decide) (by decide)]
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl <;> rfl
  have g0 := g 0 (by decide) (by decide)
  by_cases hz : G1[0]!.setWidth 8 = 0
  · rw [if_pos (by rw [hz]; decide)] at hrip
    ihave ⟨%X, %hX, HX⟩ := slots_argsAt 16 _ $$ HX
    ihave HA := (argsAt_append _ _ _).2 $$ [HW HX]
    · rw [show sp - 184 + BitVec.ofNat 64 (8 * ([w0] ++ [G1[6]!, G1[2]!, G1[1]!, G1[8]!, G1[9]!]).length) =
        sp - 136 by simp; bv_omega]; iframe HW HX
    have hvaR := hva' _ (by simp [hX]) (hgw X) (fun h => absurd (by rw [← g0]; exact hz) h)
    iapply (je_tail ‹pf.r = true› hpo h0 hfs hpm hvaR hV hsl hal (by simp [hX]) hcfg hrip h4 h3) $$
      Ht Hc HF HR Hs Hra H208 H200 H192 HA Hos HS HB HO HSs Hbn Hd HΦ
  · rw [if_neg (by revert hz; bv_decide)] at hrip
    ihave ⟨HX0, HX⟩ := (slots_split (a := sp - 136) (b := sp - 120) 2 14 (by bv_omega)).1 $$ HX
    ihave ⟨HX1, HX⟩ := (slots_split (a := sp - 120) (b := sp - 104) 2 12 (by bv_omega)).1 $$ HX
    ihave ⟨HX2, HX⟩ := (slots_split (a := sp - 104) (b := sp - 88) 2 10 (by bv_omega)).1 $$ HX
    ihave ⟨HX3, HX⟩ := (slots_split (a := sp - 88) (b := sp - 72) 2 8 (by bv_omega)).1 $$ HX
    ihave ⟨HX4, HX⟩ := (slots_split (a := sp - 72) (b := sp - 56) 2 6 (by bv_omega)).1 $$ HX
    ihave ⟨HX5, HX⟩ := (slots_split (a := sp - 56) (b := sp - 40) 2 4 (by bv_omega)).1 $$ HX
    ihave ⟨HX6, HX7⟩ := (slots_split (a := sp - 40) (b := sp - 24) 2 2 (by bv_omega)).1 $$ HX
    ihave ⟨%b0, %hb0, HX0⟩ := fp_any_open $$ [HX0]
    · iapply slots_any $$ HX0
    xstep Hc with HX0 writes (bytesOf 16 (Z[0]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 216 + 80#64 = sp - 136 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 136).toNat = sp.toNat - 136 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb0])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb0])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb0])
    · simpa [hb0] using writes_store (μ := μ) (a := sp - 136) (n := 16) (Z[0]!.extractLsb' 0 128)
    · exact hdat.store hb0 (by decide) _
    · simp [hb0]
    ihave ⟨%b1, %hb1, HX1⟩ := fp_any_open $$ [HX1]
    · iapply slots_any $$ HX1
    xstep Hc with HX1 writes (bytesOf 16 (Z[1]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 216 + 96#64 = sp - 120 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 120).toNat = sp.toNat - 120 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb1])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb1])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb1])
    · simpa [hb1] using writes_store (μ := μ) (a := sp - 120) (n := 16) (Z[1]!.extractLsb' 0 128)
    · exact hdat.store hb1 (by decide) _
    · simp [hb1]
    ihave ⟨%b2, %hb2, HX2⟩ := fp_any_open $$ [HX2]
    · iapply slots_any $$ HX2
    xstep Hc with HX2 writes (bytesOf 16 (Z[2]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 216 + 112#64 = sp - 104 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 104).toNat = sp.toNat - 104 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb2])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb2])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb2])
    · simpa [hb2] using writes_store (μ := μ) (a := sp - 104) (n := 16) (Z[2]!.extractLsb' 0 128)
    · exact hdat.store hb2 (by decide) _
    · simp [hb2]
    ihave ⟨%b3, %hb3, HX3⟩ := fp_any_open $$ [HX3]
    · iapply slots_any $$ HX3
    xstep Hc with HX3 writes (bytesOf 16 (Z[3]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 216 + 128#64 = sp - 88 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 88).toNat = sp.toNat - 88 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb3])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb3])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb3])
    · simpa [hb3] using writes_store (μ := μ) (a := sp - 88) (n := 16) (Z[3]!.extractLsb' 0 128)
    · exact hdat.store hb3 (by decide) _
    · simp [hb3]
    ihave ⟨%b4, %hb4, HX4⟩ := fp_any_open $$ [HX4]
    · iapply slots_any $$ HX4
    xstep Hc with HX4 writes (bytesOf 16 (Z[4]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 216 + 144#64 = sp - 72 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 72).toNat = sp.toNat - 72 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb4])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb4])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb4])
    · simpa [hb4] using writes_store (μ := μ) (a := sp - 72) (n := 16) (Z[4]!.extractLsb' 0 128)
    · exact hdat.store hb4 (by decide) _
    · simp [hb4]
    ihave ⟨%b5, %hb5, HX5⟩ := fp_any_open $$ [HX5]
    · iapply slots_any $$ HX5
    xstep Hc with HX5 writes (bytesOf 16 (Z[5]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 216 + 160#64 = sp - 56 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 56).toNat = sp.toNat - 56 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb5])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb5])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb5])
    · simpa [hb5] using writes_store (μ := μ) (a := sp - 56) (n := 16) (Z[5]!.extractLsb' 0 128)
    · exact hdat.store hb5 (by decide) _
    · simp [hb5]
    ihave ⟨%b6, %hb6, HX6⟩ := fp_any_open $$ [HX6]
    · iapply slots_any $$ HX6
    xstep Hc with HX6 writes (bytesOf 16 (Z[6]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 216 + 176#64 = sp - 40 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 40).toNat = sp.toNat - 40 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb6])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb6])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb6])
    · simpa [hb6] using writes_store (μ := μ) (a := sp - 40) (n := 16) (Z[6]!.extractLsb' 0 128)
    · exact hdat.store hb6 (by decide) _
    · simp [hb6]
    ihave ⟨%b7, %hb7, HX7⟩ := fp_any_open $$ [HX7]
    · iapply slots_any $$ HX7
    xstep Hc with HX7 writes (bytesOf 16 (Z[7]!.extractLsb' 0 128))
    all_goals try rw [g4, show sp - 216 + 192#64 = sp - 24 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat]
      have : (sp - 24).toNat = sp.toNat - 24 := by bv_omega
      rw [this]; simp; omega
    · simpa using (huser 0 (by simp [hb7])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb7])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb7])
    · simpa [hb7] using writes_store (μ := μ) (a := sp - 24) (n := 16) (Z[7]!.extractLsb' 0 128)
    · exact hdat.store hb7 (by decide) _
    · simp [hb7]
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 0 (sp - 136) (sp - 136) (by simp) $$ [HX0]
    · isplitr; · simp only [xw, argsAt]; iempintro
      iexact HX0
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 1 (sp - 136) (sp - 120) (by bv_omega) $$ [HX HX1]
    · iframe HX; iexact HX1
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 2 (sp - 136) (sp - 104) (by bv_omega) $$ [HX HX2]
    · iframe HX; iexact HX2
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 3 (sp - 136) (sp - 88) (by bv_omega) $$ [HX HX3]
    · iframe HX; iexact HX3
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 4 (sp - 136) (sp - 72) (by bv_omega) $$ [HX HX4]
    · iframe HX; iexact HX4
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 5 (sp - 136) (sp - 56) (by bv_omega) $$ [HX HX5]
    · iframe HX; iexact HX5
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 6 (sp - 136) (sp - 40) (by bv_omega) $$ [HX HX6]
    · iframe HX; iexact HX6
    ihave HX := argsAt_xw (fun j => Z[j]!.extractLsb' 0 128) 7 (sp - 136) (sp - 24) (by bv_omega) $$ [HX HX7]
    · iframe HX; iexact HX7
    ihave HA := (argsAt_append _ _ _).2 $$ [HW HX]
    · rw [show sp - 184 + BitVec.ofNat 64 (8 * ([w0] ++ [G1[6]!, G1[2]!, G1[1]!, G1[8]!, G1[9]!]).length) =
        sp - 136 by simp; bv_omega]; iframe HW HX
    have hvaR := hva' ([w0] ++ [G1[6]!, G1[2]!, G1[1]!, G1[8]!, G1[9]!] ++ xw (fun j => Z[j]!.extractLsb' 0 128) 8)
      (by simp [xw_length]) (hgw _) (fun _ j hj => by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [xw, ext_lo])
    iapply (je_tail ‹pf.r = true› hpo h0 hfs hpm hvaR hV hsl hal (by simp [xw_length]) hcfg hrip
      (by rw [hgpr, g4]) (by rw [hgpr, g3])) $$
      Ht Hc HF HR Hs Hra H208 H200 H192 HA Hos HS HB HO HSs Hbn Hd HΦ

spec_holds js_error_lit := by
  iintro #Ht #HF #HR Hs Hos HS HB Hbn Hd HΦ
  iapply (js_error_spec_pf (O := []) (args := []) (ss := []) (dqo := .own 1) (po := rwPerm) hcfg hrip hal
    hsl hpm hpf rfl h0 hfs (fun _ _ => je_vaF_lits fs hp)
    ⟨fs.length, by simpa using FmtS.lits fs hp (FmtS.nil []), hfs⟩) $$
    Ht HF HR Hs Hos HS HB [] [] Hbn Hd HΦ
  · simp only [argsAt]; iempintro
  · simp only [strsAt]; iempintro

end SafeJIT.X86.Sep
