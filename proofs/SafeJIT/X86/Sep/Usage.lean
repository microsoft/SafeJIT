/-
`usage(argv0)` (`0x405dd0`): print the usage text to `stderr` with `fprintf` and `exit(2)`.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.Main
import SafeJIT.X86.Sep.CompErrTail

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `usage`, `0x405dd0`–`0x405e03`. -/
def usCode : List Byte :=
  [0x50, 0x58, 0xbe, 0x40, 0x88, 0x41, 0x00, 0x31, 0xc0, 0x48, 0x83, 0xec, 0x08, 0x48, 0x89, 0xfa,
   0x8b, 0x0d, 0x8e, 0xc3, 0x01, 0x00, 0x48, 0x8b, 0x3d, 0x93, 0xc3, 0x01, 0x00, 0x44, 0x8b, 0x05,
   0x84, 0xc3, 0x01, 0x00, 0xe8, 0x77, 0x47, 0x00, 0x00, 0xbf, 0x02, 0x00, 0x00, 0x00, 0xe8, 0x2d,
   0x5a, 0x00, 0x00]

/-- `"usage: "` -/
def xusPre : List Byte := sb "usage: "
/-- The usage text between `%s` and the first `%d`. -/
def xusA : List Byte := sb " [options] file.js\n  --no-jit            interpret only\n  --jit-threshold=N   calls/loop iterations before JIT compiling (default "
/-- The usage text between the two `%d`s. -/
def xusB : List Byte := sb ")\n  --max-deopts=N      deopts per function before giving up on it (default "
/-- The usage text after the second `%d`. -/
def xusC : List Byte := sb ")\n  --trace-jit         log compilations, OSR entries and deopts\n  --dump-jit          print generated RV64 code with feedback per bytecode\n  --dump-bytecode     print bytecode of every function\n"
/-- The format string at `0x418840`. -/
def xusF : List Byte := xusPre ++ 37 :: 115 :: xusA ++ 37 :: 100 :: xusB ++ 37 :: 100 :: xusC

set_option maxRecDepth 100000 in
theorem xus_F_ro : RoHas 0x418840#64 (xusF ++ [0]) := by decide +kernel

/-- The string `usage` prints for `argv[0]`: none for `NULL`. -/
def xusStr (a : Addr) (pa : Perm) (s : List Byte) : List StrR :=
  if a = 0 then [] else [⟨a, .discard, pa, s⟩]

set_option maxRecDepth 100000 in
theorem xus_lens : xusPre.length = 7 ∧ xusA.length = 130 ∧ xusB.length = 76 ∧ xusC.length = 195 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem xus_hs : parseDir (115#8 :: (xusA ++ 37#8 :: 100#8 :: (xusB ++ 37#8 :: 100#8 :: xusC))) =
    { wstar := false, wlit := 0, prec := none, len := 0, conv := 115,
      rest := xusA ++ 37#8 :: 100#8 :: (xusB ++ 37#8 :: 100#8 :: xusC) } := by rfl
set_option maxRecDepth 100000 in
theorem xus_hd1 : parseDir (100#8 :: (xusB ++ 37#8 :: 100#8 :: xusC)) =
    { wstar := false, wlit := 0, prec := none, len := 0, conv := 100,
      rest := xusB ++ 37#8 :: 100#8 :: xusC } := by rfl
set_option maxRecDepth 100000 in
theorem xus_hd2 : parseDir (100#8 :: xusC) =
    { wstar := false, wlit := 0, prec := none, len := 0, conv := 100, rest := xusC } := by rfl

set_option maxRecDepth 100000 in
theorem xus_fmt (a b c : BitVec 64) (s : List Byte) {pa : Perm} (hpa : pa.r = true) (h0 : 0 ∉ s)
    (hl : s.length < 2 ^ 47) :
    ∃ mr, FmtS xusF [a, b, c] (xusStr a pa s) mr ∧ mr < 2 ^ 64 := by
  have H : FmtS xusF [a, b, c] (xusStr a pa s)
      (xusPre.length + (max s.length 6 + (xusA.length + (26 + (xusB.length + (26 + (xusC.length + 0))))))) := by
    unfold xusF
    refine xse_lits xusPre (by decide +kernel) ?_
    refine (show xusStr a pa s = xusStr a pa s ++ [] from (List.append_nil _).symm) ▸
      FmtS.dir (115#8 :: (xusA ++ 37#8 :: 100#8 :: (xusB ++ 37#8 :: 100#8 :: xusC))) _ _ _ _ _ ?_ ?_
    · by_cases ha : a = 0
      · simp [DirS, xus_hs, xusStr, ha, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot]
        exact Nat.le_max_right _ _
      · simp [DirS, xus_hs, xusStr, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot]
        exact ⟨fun h => absurd h ha, fun _ => ⟨_, if_neg ha, rfl, hpa, h0, Nat.le_max_left _ _⟩⟩
    simp only [xus_hs, Dir.hasArg, Dir.isInt, Dir.nargs]
    refine xse_lits xusA (by decide +kernel) ?_
    exact xse_dD xus_hd1 (xse_lits xusB (by decide +kernel) (xse_dD xus_hd2
      (by simpa using xse_lits (t := []) (args := []) (ss := []) xusC (by decide +kernel) (FmtS.nil _))))
  exact ⟨_, H, by rw [xus_lens.1, xus_lens.2.1, xus_lens.2.2.1, xus_lens.2.2.2]; omega⟩

theorem xus_vaD {t r : List Byte} {cv : Byte} {R : List (BitVec 64)} {c : VaCur} {v : BitVec 64}
    {args : List (BitVec 64)} (h : parseDir t = ⟨false, 0, none, 0, cv, r⟩) (hcv : cv = 115 ∨ cv = 100)
    (hc : c.gp < 48) (hv : R.getD (c.gp / 8) 0 = v) (hr : VaF R [] r ⟨c.gp + 8, c.fp, c.k⟩ args)
    (hk : c.k = 0) : VaF R [] (37 :: t) c (v :: args) := by
  rw [List.getD_eq_getElem?_getD] at hv
  refine VaF.dir _ _ ⟨c.gp + 8, c.fp, c.k⟩ _ ?_ ?_ (by simp [hk]) ?_
  · rcases hcv with rfl | rfl <;>
      simp [h, vaTake, vaNext, dirCls, Dir.hasArg, Dir.isInt, Dir.nargs, hc] <;> exact hv
  · rcases hcv with rfl | rfl <;> simp [h, Dir.hasArg, Dir.isInt, Dir.nargs]
  · rcases hcv with rfl | rfl <;> simpa [h, Dir.hasArg, Dir.isInt, Dir.nargs] using hr

set_option maxRecDepth 100000 in
theorem xus_va {R : List (BitVec 64)} {a b c : BitVec 64} (h2 : R.getD 2 0 = a)
    (h3 : R.getD 3 0 = b) (h4 : R.getD 4 0 = c) : VaF R [] xusF ⟨16, 48, 0⟩ [a, b, c] := by
  unfold xusF
  refine xse_vaLits xusPre (by decide +kernel) ?_
  refine xus_vaD xus_hs (Or.inl rfl) (by decide) h2 ?_ rfl
  refine xse_vaLits xusA (by decide +kernel) ?_
  refine xus_vaD xus_hd1 (Or.inr rfl) (by decide) h3 ?_ rfl
  refine xse_vaLits xusB (by decide +kernel) ?_
  refine xus_vaD xus_hd2 (Or.inr rfl) (by decide) h4 ?_ rfl
  simpa using xse_vaLits (t := []) (c := ⟨40, 48, 0⟩) (args := []) (R := R) (O := []) xusC
    (by decide +kernel) (VaF.nil _ _)

variable [G : EngineGS]

theorem xus_code : textCode ⊢ codeAt 0x405dd0#64 usCode := textCode_code (by decide +kernel)

theorem xus_argv0 {a : Addr} {pa : Perm} {s : List Byte} :
    argv0 a pa s ⊢ strsAt (xusStr a pa s) ∗ ⌜0 ∉ s⌝ ∗ ⌜s.length < 2 ^ 47⌝ := by
  unfold argv0 xusStr cstrQ
  iintro (%⟨h, hs⟩ | ⟨%⟨h, hl⟩, ⟨%h0, H⟩⟩)
  · rw [if_pos h]; simp only [strsAt]; isplitl []; · iempintro
    subst hs; ipureintro; simp
  · rw [if_neg h]; simp only [strsAt]
    isplitl [H]; · isplitl [H]; · iexact H
                   iempintro
    ipureintro; exact ⟨h0, hl⟩

variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.fprintf_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.libc_exit_spec.Stmt]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
spec_holds usage_spec := by
  replace hrip : f .RIP = 0x405dd0#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #Ht #HF #HI #HA Hs Hthr Hmd HW HΦ
  ihave #Hc := xus_code $$ Ht
  unfold rtWorld
  icases HW with ⟨%os, Hos, ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hout⟩,
    -, -, -, Hbn, Hd, -⟩
  obtain ⟨ho, he, hpo0, hpe0⟩ := hout
  ihave ⟨HSs, %h0s, %hls⟩ := xus_argv0 $$ HA
  ihave HM := roImg_bytes xus_F_ro $$ HI
  ihave ⟨HL, Hs⟩ := (slots_split (a := sp - 1584) (b := sp - 16) 196 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ Hs
  rw [show sp - 16 + 8 = sp - 8 by bv_omega]
  simp only [ptsN_eq_bytes]
  obtain ⟨v0, hv0⟩ : ∃ v : BitVec 64, v = Gr[0]! := ⟨_, rfl⟩
  have hs8 : Gr[4]! - 8 = sp - 8 := by rw [hsp]
  xstep Hc with H1 writes (bytesOf 8 v0)
  all_goals (try (rw [hs8]))
  all_goals (try (subst hv0; mside))
  rw [bytesOf_qword v0]
  have e1 := hgpr
  xstep Hc with H1 (v := v0)
  all_goals (try (rw [hs8]))
  all_goals (try (exact hdat.load8 hfit))
  all_goals (try (simp [qword]; done))
  all_goals (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  have e2 := hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have e3 := hgpr
  xstep Hc with Hthr (v := thr)
  all_goals (try pside)
  have e4 := hgpr
  xstep Hc with Hpe (v := pe)
  all_goals (try mside)
  have e5 := hgpr
  xstep Hc with Hmd (v := md)
  all_goals (try pside)
  have e6 := hgpr
  have a5 : (f .GPR)[4]! - 8 = sp - 16 := by
    rw [e6]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x405df9#64 := ⟨_, rfl⟩
  clear_stale
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals (try (rw [a5]))
  all_goals (try (subst hra1; mside))
  have k4 : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a5]
  have k7 : (f .GPR)[7]! = pe := by
    rw [hgpr, e6]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k6 : (f .GPR)[6]! = 0x418840#64 := by
    rw [hgpr, e6]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k2 : (f .GPR)[2]! = Gr[7]! := by
    rw [hgpr, e6]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have M := fprintf_spec (E := E) (Φ := Φ) (os := os) (fd := fe) (u := ue) (af := ae) (pos := qe)
    (m := 2 ^ 64 - 1) (dqf := .discard) (pf := pm) (fs := xusF) (dqo := .own 1) (po := rwPerm)
    (O := []) (args := [Gr[7]!, (f .GPR)[1]!, (f .GPR)[8]!]) (ss := xusStr Gr[7]! pa s) (pm := pm)
    (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    hcfg hrip rfl (by rw [k4]; bv_omega) hpm rfl (by decide +kernel) (by omega) (by decide +kernel) hpm
    (fun R hR => xus_va (by rw [hR.2.1 2 (by decide) (by decide)]; exact k2)
      (hR.2.1 3 (by decide) (by decide)) (hR.2.1 4 (by decide) (by decide)))
    (let ⟨m, h1, h2⟩ := xus_fmt Gr[7]! (f .GPR)[1]! (f .GPR)[8]! s hpa h0s hls; ⟨m, h1, by omega⟩)
    (by rw [k7]; exact hpe0) he (by rw [k4]; bv_omega)
  rw [k4, k7, k6, show sp - 16 - 1568 = sp - 1584 by bv_omega] at M
  clear hgpr
  ihave H0 : bytesQ (sp - 16) (.own 1) rwPerm (qword ra1) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  ihave HFe := HFe
  iapply M $$ Ht HF HL Hos HFe HM [] [HSs] Hbn Hd H0
  · simp only [argsAt]; iempintro
  · iexact HSs
  iintro %f %hx ⟨%os1, %hs1, HL, Hos, ⟨%fd1, %u1, %af1, %pos1, %hout1, HFe⟩, -, -, -, Hbn, Hd⟩ H0
  obtain ⟨hcfg, hrip, h41, -⟩ := hx
  rw [hra1] at hrip
  clear M k2 k4 k6 k7
  generalize hG2 : f .GPR = G2 at *
  rw [← bytesOf_qword ra1]
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x405e03#64 := ⟨_, rfl⟩
  have a8 : G2[4]! - 8 = sp - 16 := by rw [h41]; bv_omega
  xstep Hc with H0 writes (bytesOf 8 ra2)
  all_goals (try (rw [a8]))
  all_goals (try (subst hra2; mside))
  have k4 : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a8]
  have k7 : (f .GPR)[7]!.setWidth 8 = 2#8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rfl
  have M := libc_exit_spec (E := E) (Φ := Φ) (os := os1) hcfg hrip
  rw [k4, k7, show sp - 16 - 80 = sp - 96 by bv_omega] at M
  ihave ⟨-, HL⟩ := (slots_split (a := sp - 1584) (b := sp - 96) 186 10 (by bv_omega)).1 $$ HL
  iapply M $$ Ht HL Hos [Hpo Hpe HFo HFe] HΦ
  iexists po, pe, fo, uo, ao, fd1, u1, af1, qo, pos1
  simp only [ptsN_eq_bytes]
  iframe Hpo Hpe HFo HFe
  ipureintro
  exact ⟨let ⟨c, h⟩ := ho; ⟨c, by rw [hs1.1]; exact h⟩, let ⟨c, h⟩ := hout1; ⟨c, by rw [hs1.1]; exact h⟩,
    hpo0, hpe0⟩

end SafeJIT.X86.Sep
