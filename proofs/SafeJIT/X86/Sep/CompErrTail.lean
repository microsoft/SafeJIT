/-
`syntax_error`'s code and its tail from `0x4013af` (after the register save area is filled):
print `file:line: SyntaxError: ` with `fprintf`, the message with `vfprintf` and a newline
with `fputc`, and `exit(1)`.
-/
import SafeJIT.X86.Sep.Intf.CompErr
import SafeJIT.X86.Sep.Intf.Stdio
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Bridges

set_option linter.unusedSectionVars false


/-- Clear the inaccessible hypotheses (the stale states left behind by `xstep`). -/
elab "clear_stale" : tactic => Lean.Elab.Tactic.withMainContext do
  let mut g ← Lean.Elab.Tactic.getMainGoal
  let lctx ← Lean.getLCtx
  let fvs := lctx.foldr (init := #[]) fun d acc =>
    if !d.isImplementationDetail && !d.binderInfo.isInstImplicit && d.userName.hasMacroScopes then acc.push d.fvarId else acc
  for fv in fvs do
    try g ← g.clear fv catch _ => pure ()
  Lean.Elab.Tactic.replaceMainGoal [g]

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `syntax_error`, `0x401350`–`0x401425`. -/
def seCode : List Byte :=
  [0x53, 0x48, 0x89, 0xfb, 0x48, 0x81, 0xec, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x74, 0x24, 0x28,
   0x48, 0x89, 0x54, 0x24, 0x30, 0x48, 0x89, 0x4c, 0x24, 0x38, 0x4c, 0x89, 0x44, 0x24, 0x40, 0x4c,
   0x89, 0x4c, 0x24, 0x48, 0x84, 0xc0, 0x74, 0x37, 0x0f, 0x29, 0x44, 0x24, 0x50, 0x0f, 0x29, 0x4c,
   0x24, 0x60, 0x0f, 0x29, 0x54, 0x24, 0x70, 0x0f, 0x29, 0x9c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x0f,
   0x29, 0xa4, 0x24, 0x90, 0x00, 0x00, 0x00, 0x0f, 0x29, 0xac, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x0f,
   0x29, 0xb4, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x0f, 0x29, 0xbc, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48,
   0x8d, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x8b, 0x0d, 0x03, 0xbf, 0x02, 0x00, 0x48, 0x8b, 0x15,
   0x04, 0xbf, 0x02, 0x00, 0xbe, 0x00, 0x80, 0x41, 0x00, 0x48, 0x89, 0x44, 0x24, 0x10, 0x48, 0x8b,
   0x3d, 0xab, 0x0d, 0x02, 0x00, 0x48, 0x8d, 0x44, 0x24, 0x20, 0x48, 0x89, 0x44, 0x24, 0x18, 0x31,
   0xc0, 0xc7, 0x44, 0x24, 0x08, 0x08, 0x00, 0x00, 0x00, 0xc7, 0x44, 0x24, 0x0c, 0x30, 0x00, 0x00,
   0x00, 0xe8, 0x7a, 0x91, 0x00, 0x00, 0x48, 0x8b, 0x3d, 0x83, 0x0d, 0x02, 0x00, 0x48, 0x8d, 0x54,
   0x24, 0x08, 0x48, 0x89, 0xde, 0xe8, 0xf6, 0x90, 0x00, 0x00, 0x48, 0x8b, 0x35, 0x6f, 0x0d, 0x02,
   0x00, 0xbf, 0x0a, 0x00, 0x00, 0x00, 0xe8, 0x85, 0x92, 0x00, 0x00, 0xbf, 0x01, 0x00, 0x00, 0x00,
   0xe8, 0x0b, 0xa4, 0x00, 0x00]

/-- `" SyntaxError: "` -/
def xseB : List Byte := sb " SyntaxError: "
def xseT2 : List Byte := 58 :: xseB
def xseT1 : List Byte := 58 :: 37 :: 100 :: xseT2
/-- The format string at `0x418000`: `"%s:%d: SyntaxError: "`. -/
def xseF : List Byte := 37 :: 115 :: xseT1

theorem xse_F_ro : RoHas 0x418000#64 (xseF ++ [0]) := by decide +kernel

theorem xse_dD {t r : List Byte} {v : BitVec 64} {args : List (BitVec 64)} {ss : List StrR}
    {m : Nat} (h : parseDir t = ⟨false, 0, none, 0, 100, r⟩) (hr : FmtS r args ss m) :
    FmtS (37 :: t) (v :: args) ss (26 + m) := by
  refine (show ss = [] ++ ss from rfl) ▸ FmtS.dir _ _ _ _ _ _ ?_ ?_
  · simp [DirS, h, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot, intMax]
  simpa [h, Dir.hasArg, Dir.isInt, Dir.nargs] using hr

theorem xse_lits {t : List Byte} {args : List (BitVec 64)} {ss : List StrR} {m : Nat} :
    ∀ l : List Byte, 37 ∉ l → FmtS t args ss m → FmtS (l ++ t) args ss (l.length + m)
  | [], _, h => by simpa using h
  | c :: l, hl, h => by
    rw [List.cons_append, List.length_cons, Nat.add_right_comm]
    exact FmtS.lit _ _ _ _ _ (fun e => hl (e ▸ List.mem_cons_self ..))
      (xse_lits l (fun e => hl (List.mem_cons_of_mem _ e)) h)

theorem xse_F_fmt (a l : BitVec 64) (s : List Byte) (pq : Perm) (hpq : pq.r = true) (ha : a ≠ 0) (h0 : 0 ∉ s) :
    ∃ m, FmtS xseF [a, l] [⟨a, .discard, pq, s⟩] m ∧ m ≤ s.length + 100 :=
  ⟨_, FmtS.dS (r := xseT1) rfl ha rfl hpq h0 <| FmtS.lit _ _ _ _ _ (by decide) <|
    xse_dD (r := xseT2) rfl <| by
      simpa using xse_lits (t := []) (args := []) (ss := []) xseT2 (by decide +kernel) (FmtS.nil _),
    by dsimp only; rw [show xseT2.length = 15 by decide +kernel]; omega⟩

theorem xse_vaLits {R O : List (BitVec 64)} {t : List Byte} {c : VaCur} {args : List (BitVec 64)} :
    ∀ l : List Byte, 37 ∉ l → VaF R O t c args → VaF R O (l ++ t) c args
  | [], _, h => h
  | _ :: l, hl, h => VaF.lit _ _ _ _ (fun e => hl (e ▸ List.mem_cons_self ..))
      (xse_vaLits l (fun e => hl (List.mem_cons_of_mem _ e)) h)

theorem xse_F_va {R : List (BitVec 64)} {a l : BitVec 64} (h2 : R.getD 2 0 = a) (h3 : R.getD 3 0 = l) :
    VaF R [] xseF ⟨16, 48, 0⟩ [a, l] := by
  refine VaF.dir _ _ ⟨24, 48, 0⟩ _ ?_ ?_ (by decide) ?_
  · simp [xseT1, xseT2, vaTake, vaNext, dirCls, parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
    simpa using h2
  · simp [xseT1, xseT2, parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
  refine VaF.lit _ _ _ _ (by decide) (VaF.dir _ _ ⟨32, 48, 0⟩ _ ?_ ?_ (by decide) ?_)
  · simp [xseT1, xseT2, vaTake, vaNext, dirCls, parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
    simpa using h3
  · simp [xseT1, xseT2, parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
  simpa [xseT1, xseT2, parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs] using
    xse_vaLits (t := []) (c := ⟨32, 48, 0⟩) (args := []) (R := R) (O := []) xseT2 (by decide +kernel)
      (VaF.nil _ _)

variable [G : EngineGS]

theorem se_code : textCode ⊢ codeAt 0x401350#64 seCode := textCode_code (by decide +kernel)

theorem xse_slots_args : ∀ (n : Nat) (a : Addr),
    slots a n ⊢ ∃ X : List (BitVec 64), ⌜X.length = n⌝ ∗ argsAt a (.own 1) rwPerm X
  | 0, a => by iintro -; iexists []; isplitr; · ipureintro; rfl
               simp only [argsAt]; iempintro
  | n + 1, a => by
    iintro H
    ihave ⟨⟨%w, Hw⟩, Hs⟩ := slots_succ.1 $$ H
    ihave ⟨%X, %hX, HX⟩ := xse_slots_args n (a + 8) $$ Hs
    iexists w :: X
    isplitr; · ipureintro; simp [hX]
    simp only [argsAt]; iframe

theorem xse_args_slots : ∀ (X : List (BitVec 64)) (a : Addr),
    argsAt a (.own 1) rwPerm X ⊢ slots a X.length
  | [], a => by iintro -; simp only [List.length_nil]; iapply slots_zero
  | w :: X, a => by
    simp only [argsAt, List.length_cons]
    iintro ⟨Hw, HX⟩
    iapply slots_succ.2
    isplitl [Hw]; · iexists w; iexact Hw
    iapply xse_args_slots X (a + 8) $$ HX

theorem xse_args_app : ∀ (X Y : List (BitVec 64)) (a : Addr),
    argsAt a (.own 1) rwPerm X ∗ argsAt (a + BitVec.ofNat 64 (8 * X.length)) (.own 1) rwPerm Y ⊢
      argsAt a (.own 1) rwPerm (X ++ Y)
  | [], Y, a => by
    simp only [argsAt, List.length_nil, Nat.mul_zero, BitVec.add_zero, List.nil_append]
    iintro ⟨-, H⟩; iexact H
  | w :: X, Y, a => by
    simp only [argsAt, List.cons_append, List.length_cons]
    iintro ⟨⟨Hw, HX⟩, HY⟩
    iframe Hw
    iapply xse_args_app X Y (a + 8)
    iframe HX
    rw [show a + 8 + BitVec.ofNat 64 (8 * X.length) = a + BitVec.ofNat 64 (8 * (X.length + 1)) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
    iexact HY

theorem xse_fmtRo {pm : Perm} : roImg pm ⊢ fmtRo pm := by
  iintro #H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  isplitl
  · iexists sb "0123456789ABCDEF", sb "0123456789abcdef"
    isplitr; · ipureintro; decide +kernel
    isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
    iapply roImg_bytes (by decide +kernel) $$ H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  isplitl
  · isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
    isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
    isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
    iapply roImg_bytes (by decide +kernel) $$ H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  iapply roImg_bytes (by decide +kernel) $$ H

theorem xse_vaAt (sp : Addr) (R : List (BitVec 64)) (hR : R.length = 22) :
    bytesQ (sp - 208) (.own 1) rwPerm (bytesOf 4 8#32) ∗ bytesQ (sp - 204) (.own 1) rwPerm (bytesOf 4 48#32) ∗
      bytesQ (sp - 200) (.own 1) rwPerm (bytesOf 8 (sp + 8)) ∗
      bytesQ (sp - 192) (.own 1) rwPerm (bytesOf 8 (sp - 184)) ∗ argsAt (sp - 184) (.own 1) rwPerm R ⊢
    vaAt (sp - 208) (sp - 184) (sp + 8) ⟨8, 48, 0⟩ (.own 1) rwPerm (.own 1) rwPerm R [] := by
  unfold vaAt
  iintro ⟨H1, H2, H3, H4, HR⟩
  isplitr; · ipureintro; simp [hR]
  rw [show sp - 208 + 4 = sp - 204 by bv_omega, show sp - 208 + 8 = sp - 200 by bv_omega,
    show sp - 200 + 8 = sp - 192 by bv_omega, show sp + 8 + BitVec.ofNat 64 (8 * 0) = sp + 8 by bv_omega]
  simp only [ptsN_eq_bytes, argsAt]
  iframe H1 H2 H3 H4 HR

variable [SafeJIT.Holds SafeJIT.X86.Sep.fprintf_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.vfprintf_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.fputc_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.libc_exit_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- From `0x4013af`, with the register save area `R` filled in: the three calls and `exit`. -/
theorem serr_tail {E : CoPset} {Φ : Byte → IP} {sp : Addr} {f : Regs} {os : OS} {pm pf : Perm}
    {dqf : DFrac} {fs : List Byte} {args R : List (BitVec 64)} {ss : List StrR} {fa : Addr}
    {fn : List Byte} {pq : Perm} (hpq : pq.r = true)
    (hcfg : Cfg f) (hrip : f .RIP = 0x4013af#64) (h4 : (f .GPR)[4]! = sp - 216)
    (hal : sp.toNat % 16 = 8) (hsl : 1800 ≤ sp.toNat) (hpm : pm.r = true) (hpfr : pf.r = true)
    (h0 : 0 ∉ fs) (hfs : fs.length < 2 ^ 64) (hR : R.length = 22)
    (hva : VaF R [] fs ⟨8, 48, 0⟩ args) (hV : ∃ mr, FmtS fs args ss mr ∧ mr < 2 ^ 64)
    (hfa : fa ≠ 0) (hfn0 : 0 ∉ fn) (hfn : fn.length < 2 ^ 47) :
    ⊢ codeAt 0x401350#64 seCode -∗ textCode -∗ □ fmtRo pm -∗
      □ bytesQ 0x418000#64 .discard pm (xseF ++ [0]) -∗ □ bytesQ fa .discard pq (fn ++ [0]) -∗
      cpVarsF fa -∗ slots (sp - 1792) 196 -∗ slots (sp - 224) 5 -∗
      argsAt (sp - 184) (.own 1) rwPerm R -∗ osIs os -∗ stdStreams os -∗ bnAt eBn -∗
      anyBytes eDig 780 -∗ bytesQ (f .GPR)[3]! dqf pf (fs ++ [0]) -∗ strsAt ss -∗ Φ 1 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  unfold cpVarsF
  iintro #Hc #Ht #HF #HM #HN ⟨Hfa, ⟨%wl, Hl⟩, -⟩ HL Hs HR Hos
    ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hout⟩ Hbn Hd HB HSs HΦ
  obtain ⟨ho, he, hpo0, hpe0⟩ := hout
  ihave ⟨⟨%w0, H0⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, -⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w2, H2⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w4, H4⟩, -⟩ := slots_succ.1 $$ Hs
  rw [show sp - 224 + 8 + 8 = sp - 208 by bv_omega, show sp - 208 + 8 = sp - 200 by bv_omega,
    show sp - 200 + 8 = sp - 192 by bv_omega]
  simp only [ptsN_eq_bytes]
  xstep Hc
  have e1 := hgpr
  xstep Hc with Hl (v := wl)
  all_goals try pside
  have e2 := hgpr
  xstep Hc with Hfa (v := fa)
  all_goals try pside
  have e3 := hgpr
  xstep Hc
  have a1 : Gr[4]! + 16#64 = sp - 200 := by rw [h4]; bv_omega
  obtain ⟨v1, hv1⟩ : ∃ v : BitVec 64, v = Gr[4]! + 224#64 := ⟨_, rfl⟩
  have hv1' : v1 = sp + 8 := by rw [hv1, h4]; bv_omega
  xstep Hc with H3 writes (bytesOf 8 v1)
  all_goals try (rw [a1])
  all_goals try (subst hv1; mside)
  xstep Hc with Hpe (v := pe)
  all_goals try mside
  xstep Hc
  have a2 : Gr[4]! + 24#64 = sp - 192 := by rw [h4]; bv_omega
  obtain ⟨v2, hv2⟩ : ∃ v : BitVec 64, v = Gr[4]! + 32#64 := ⟨_, rfl⟩
  have hv2' : v2 = sp - 184 := by rw [hv2, h4]; bv_omega
  xstep Hc with H4 writes (bytesOf 8 v2)
  all_goals try (rw [a2])
  all_goals try (subst hv2; mside)
  xstep Hc
  ihave ⟨H2, H2b⟩ := (bytesQ_split (bytesOf 8 w2) 4 (sp - 208)).1 $$ H2
  rw [show sp - 208 + BitVec.ofNat 64 (min 4 (bytesOf 8 w2).length) = sp - 204 by
    simp only [bytesOf_length]; bv_omega]
  have a3 : Gr[4]! + 8#64 = sp - 208 := by rw [h4]; bv_omega
  have a4 : Gr[4]! + 12#64 = sp - 204 := by rw [h4]; bv_omega
  obtain ⟨v3, hv3⟩ : ∃ v : BitVec 32, v = 8#32 := ⟨_, rfl⟩
  xstep Hc with H2 writes (bytesOf 4 v3)
  all_goals try (rw [a3])
  all_goals try (subst hv3; pside)
  obtain ⟨v4, hv4⟩ : ∃ v : BitVec 32, v = 0x30#32 := ⟨_, rfl⟩
  xstep Hc with H2b writes (bytesOf 4 v4)
  all_goals try (rw [a4])
  all_goals try (subst hv4; pside)
  have a5 : Gr[4]! - 8 = sp - 224 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4013f6#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [a5])
  all_goals try (subst hra1; mside)
  have k4 : (f .GPR)[4]! = sp - 224 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a5]
  have k7 : (f .GPR)[7]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k6 : (f .GPR)[6]! = 0x418000#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k2 : (f .GPR)[2]! = fa := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k1 : (f .GPR)[1]! = wl.setWidth 64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k3 : (f .GPR)[3]! = Gr[3]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have M := fprintf_spec (E := E) (Φ := Φ) (os := os) (fd := fe) (u := ue) (af := ae) (pos := qe)
    (m := fn.length + 100) (dqf := .discard) (pf := pm) (fs := xseF) (dqo := .own 1) (po := rwPerm)
    (O := []) (args := [fa, wl.setWidth 64]) (ss := [⟨fa, .discard, pq, fn⟩]) (pm := pm)
    (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    hcfg hrip rfl (by rw [k4]; bv_omega) hpm rfl (by decide +kernel) (by omega) (by decide +kernel) hpm
    (fun R hR => xse_F_va (by rw [hR.2.1 2 (by decide) (by decide)]; exact k2)
      (by rw [hR.2.1 3 (by decide) (by decide)]; exact k1))
    (let ⟨m, h1, h2⟩ := xse_F_fmt fa (wl.setWidth 64) fn pq hpq hfa hfn0; ⟨m, h1, h2⟩)
    (by rw [k7]; exact hpe0) he (by rw [k4]; bv_omega)
  rw [k4, k7, k6, show sp - 224 - 1568 = sp - 1792 by bv_omega] at M
  clear hgpr
  ihave H0 : bytesQ (sp - 224) (.own 1) rwPerm (qword ra1) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  ihave HFe := HFe
  iapply M $$ Ht HF HL Hos HFe HM [] [HN] Hbn Hd H0
  · simp only [argsAt]; iempintro
  · simp only [strsAt]; iframe HN
  iintro %f %hx ⟨%os1, %hs1, HL, Hos, ⟨%fd1, %u1, %af1, %pos1, %hout1, HFe⟩, -, -, -, Hbn, Hd⟩ H0
  obtain ⟨hcfg, hrip, h41, hcs1⟩ := hx
  rw [hra1] at hrip
  have h31 : (f .GPR)[3]! = Gr[3]! := by rw [hcs1 3 (by decide), k3]
  clear hcs1 M k1 k2 k3 k4 k6 k7
  generalize hG1 : f .GPR = G1 at *
  rw [← bytesOf_qword ra1]
  xstep Hc with Hpe (v := pe)
  all_goals try mside
  xstep Hc
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40140a#64 := ⟨_, rfl⟩
  have a6 : G1[4]! - 8 = sp - 224 := by rw [h41]; bv_omega
  xstep Hc with H0 writes (bytesOf 8 ra2)
  all_goals try (rw [a6])
  all_goals try (subst hra2; mside)
  have k4 : (f .GPR)[4]! = sp - 224 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a6]
  have k7 : (f .GPR)[7]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k6 : (f .GPR)[6]! = Gr[3]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h31]
  have k2 : (f .GPR)[2]! = sp - 208 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h41]
    bv_omega
  obtain ⟨mr, hF, hmr⟩ := hV
  have M := vfprintf_spec (E := E) (Φ := Φ) (os := os1) (fd := fd1) (u := u1) (af := af1) (pos := pos1)
    (m := mr) (dqf := dqf) (pf := pf) (fs := fs) (dqr := .own 1) (pr := rwPerm) (dqa := .own 1) (pa := rwPerm) (rsa := sp - 184)
    (ov := sp + 8) (c := ⟨8, 48, 0⟩) (R := R) (O := []) (args := args) (ss := ss) (pm := pm)
    (ra := ra2) (dq' := .own 1) (pm' := rwPerm)
    hcfg hrip rfl (by rw [k4]; bv_omega) hpfr rfl rfl h0 hmr hfs hpm hva ⟨mr, hF, Nat.le_refl _⟩
    (by rw [k7]; exact hpe0) (let ⟨c, h⟩ := hout1; ⟨c, by rw [hs1.1]; exact h⟩) (by rw [k4]; bv_omega)
  rw [k4, k7, k6, k2, show sp - 224 - 1344 = sp - 1568 by bv_omega] at M
  clear hgpr
  ihave ⟨HL0, HL⟩ := (slots_split (a := sp - 1792) (b := sp - 1568) 28 168 (by bv_omega)).1 $$ HL
  subst hv1' hv2' hv3 hv4
  ihave HV := xse_vaAt sp R hR $$ [H2 H2b H3 H4 HR]
  · iframe H2 H2b H3 H4 HR
  ihave H0 : bytesQ (sp - 224) (.own 1) rwPerm (qword ra2) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  iapply M $$ Ht HF HL Hos HFe HB HV HSs Hbn Hd H0
  iintro %f %hx ⟨%os2, %c2, %hs2, HL, Hos, ⟨%fd2, %u2, %af2, %pos2, %hout2, HFe⟩, -, -, -, -, -⟩ H0
  obtain ⟨hcfg, hrip, h42, -⟩ := hx
  rw [hra2] at hrip
  clear M k2 k4 k6 k7 hG1 h41 h31 a6
  generalize hG2 : f .GPR = G2 at *
  rw [← bytesOf_qword ra2]
  xstep Hc with Hpe (v := pe)
  all_goals try mside
  xstep Hc
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40141b#64 := ⟨_, rfl⟩
  have a7 : G2[4]! - 8 = sp - 224 := by rw [h42]; bv_omega
  xstep Hc with H0 writes (bytesOf 8 ra3)
  all_goals try (rw [a7])
  all_goals try (subst hra3; mside)
  have k4 : (f .GPR)[4]! = sp - 224 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a7]
  have k6 : (f .GPR)[6]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hos12 := hs1.trans hs2
  have hout2' : OutFd os2 fd2 := let ⟨c, h⟩ := hout2; ⟨c, by rw [hs2.1]; exact h⟩
  have M := fputc_spec (E := E) (Φ := Φ) (os := os2) (fd := fd2) (u := u2) (af := af2) (pos := pos2)
    (ra := ra3) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl hout2'
  rw [k4, k6, show sp - 224 - 128 = sp - 352 by bv_omega] at M
  clear hgpr
  ihave ⟨HL0, HL⟩ := (slots_split (a := sp - 1568) (b := sp - 352) 152 16 (by bv_omega)).1 $$ HL
  ihave H0 : bytesQ (sp - 224) (.own 1) rwPerm (qword ra3) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  iapply M $$ Ht HL Hos HFe H0
  iintro %f %hx ⟨%os3, %pos3, %hs3, HL, Hos, HFe⟩ H0
  obtain ⟨hcfg, hrip, h43, -⟩ := hx
  rw [hra3] at hrip
  clear M k4 k6 a7 hG2 h42
  generalize hG3 : f .GPR = G3 at *
  rw [← bytesOf_qword ra3]
  xstep Hc
  obtain ⟨ra4, hra4⟩ : ∃ v : BitVec 64, v = 0x401425#64 := ⟨_, rfl⟩
  have a8 : G3[4]! - 8 = sp - 224 := by rw [h43]; bv_omega
  xstep Hc with H0 writes (bytesOf 8 ra4)
  all_goals try (rw [a8])
  all_goals try (subst hra4; mside)
  have k4 : (f .GPR)[4]! = sp - 224 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a8]
  have k7 : (f .GPR)[7]!.setWidth 8 = 1#8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rfl
  have M := libc_exit_spec (E := E) (Φ := Φ) (os := os3) hcfg hrip
  rw [k4, k7, show sp - 224 - 80 = sp - 304 by bv_omega] at M
  ihave ⟨-, HL⟩ := (slots_split (a := sp - 352) (b := sp - 304) 6 10 (by bv_omega)).1 $$ HL
  have hos3 := hos12.trans hs3
  iapply M $$ Ht HL Hos [Hpo Hpe HFo HFe] HΦ
  iexists po, pe, fo, uo, ao, fd2, u2, af2, qo, pos3
  simp only [ptsN_eq_bytes]
  iframe Hpo Hpe HFo HFe
  ipureintro
  refine ⟨let ⟨c, h⟩ := ho; ⟨c, by rw [hos3.1]; exact h⟩, let ⟨c, h⟩ := hout2; ⟨c, ?_⟩, hpo0, hpe0⟩
  rw [(hs2.trans hs3).1]; exact h

end SafeJIT.X86.Sep
