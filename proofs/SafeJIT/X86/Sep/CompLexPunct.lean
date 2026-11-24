/-
`lex`'s punctuators (`0x401659`): the table `puncts` (`0x418f00`, 48 strings and a `NULL`) is
searched with `strlen` / `strncmp`; no match is `syntax_error("unexpected character '%c'")`
(`0x401894`).
-/
import SafeJIT.X86.Sep.CompLexBase
import SafeJIT.Sep.Model.LexTbl

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The table's words. -/
def pxL : List (BitVec 64) :=
  [0x418015, 0x418214, 0x418218, 0x41821f, 0x418205, 0x418016, 0x418219, 0x418211, 0x418206,
   0x418017, 0x41820c, 0x418209, 0x418229, 0x41822c, 0x4181ed, 0x4181f0, 0x4181f3, 0x4181f6,
   0x4181f9, 0x4181fc, 0x4181ff, 0x418202, 0x41821c, 0x418220, 0x41811b, 0x418449, 0x418104,
   0x418529, 0x418117, 0x418421, 0x41817c, 0x418119, 0x41822f, 0x41822a, 0x41822d, 0x418223,
   0x418225, 0x418227, 0x41821d, 0x418221, 0x418212, 0x41814d, 0x41820d, 0x41820a, 0x41820f,
   0x41814f, 0x41814b, 0x418151, 0]

def pxW (i : Nat) : BitVec 64 := pxL.getD i 0

/-- Entry `i`'s string (at most four characters). -/
def pxS (i : Nat) : List Byte :=
  ((List.range 5).map fun j => roByte ((pxW i).toNat - 0x418000 + j)).takeWhile (· ≠ 0)

theorem px_words : ∀ i < 49, RoHas (0x418f00#64 + BitVec.ofNat 64 (8 * i)) (bytesOf 8 (pxW i)) := by
  decide +kernel

theorem px_strs : ∀ i < 48, pxW i ≠ 0 ∧ RoHas (pxW i) (pxS i ++ [0]) ∧ 0 ∉ pxS i := by
  decide +kernel

theorem px_end : pxW 48 = 0 := by decide

theorem px_w0 : pxW 0 = 0x418015#64 := rfl

theorem px_len0 : (pxS 0).length = 4 := by decide +kernel

theorem uc_ro : RoHas 0x41802e#64 ((ucA ++ 37 :: [99, 39]) ++ [0]) := by decide +kernel

theorem lx_vaF_lits {R O : List (BitVec 64)} {t : List Byte} {c : VaCur} {args : List (BitVec 64)} :
    ∀ l : List Byte, 37 ∉ l → VaF R O t c args → VaF R O (l ++ t) c args
  | [], _, h => h
  | _ :: l, hl, h => VaF.lit _ _ _ _ (fun e => hl (e ▸ List.mem_cons_self ..))
      (lx_vaF_lits l (fun e => hl (List.mem_cons_of_mem _ e)) h)

theorem uc_vaF {R : List (BitVec 64)} {a : BitVec 64} (h : R.getD 1 0 = a) :
    VaF R [] (ucA ++ 37 :: [99, 39]) ⟨8, 48, 0⟩ [a] := by
  refine lx_vaF_lits _ (by decide) (VaF.dir _ _ ⟨16, 48, 0⟩ _ ?_ ?_ (by decide) ?_)
  · simp [vaTake, vaNext, dirCls, parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
    simpa using h
  · simp [parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
  · exact VaF.lit _ _ _ _ (by decide) (VaF.nil _ _)

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte}
  {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

set_option maxRecDepth 100000 in
theorem lx_ro {pm : Perm} {fa : Addr} {fn : List Byte} {a : Addr} {l : List Byte} (h : RoHas a l) :
    cCtx pm fa fn ⊢ bytesQ a .discard pm l :=
  (SafeJIT.X86.Sep.cCtx_rt.trans SafeJIT.X86.Sep.rtCtx_ro).trans (roImg_bytes h)

set_option maxRecDepth 100000 in
theorem lx_text' {pm : Perm} {fa : Addr} {fn : List Byte} : cCtx pm fa fn ⊢ textCode :=
  SafeJIT.X86.Sep.cCtx_rt.trans SafeJIT.X86.Sep.rtCtx_text

set_option maxRecDepth 100000 in
theorem lx_pm' {pm : Perm} {fa : Addr} {fn : List Byte} : cCtx pm fa fn ⊢ ⌜pm.r = true⌝ :=
  SafeJIT.X86.Sep.cCtx_rt.trans SafeJIT.X86.Sep.rtCtx_pm

variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x401894`: `syntax_error("unexpected character '%c'", c)`. -/
theorem lx_uc {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x401894#64) (hP : LInv G0 (f .GPR))
    (hal : G0[4]!.toNat % 16 = 8) (hsl : 1896 ≤ G0[4]!.toNat) :
    ⊢ codeAt 0x401430#64 lexCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ lxFr E Φ ra dq' pm' fa src bs G0 -∗
      cpVarsF fa -∗ rtWorld -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ HF HV HW
  ihave Hpm := lx_pm' $$ HC
  icases Hpm with %hpm
  ihave #Hu := lx_ro uc_ro $$ HC
  have h4 := hP.h4
  generalize hG : f .GPR = Gr at *
  ihave ⟨Hs, -, -⟩ := lx_fr_open $$ HF
  ihave ⟨Hs, Hr⟩ := (slots_split (b := G0[4]! - 96) 224 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w3, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w3]
  xstep Hc
  xstep Hc
  xstep Hc
  have hs : (f .GPR)[4]! = G0[4]! - 88 := by kept h4
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4018a3#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (subst hra1; pside hs)
  have c4 : (f .GPR)[4]! = G0[4]! - 96 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self] <;> rw [h4] <;> bv_omega
  have c7 : (f .GPR)[7]! = 0x41802e#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have M := syntax_error_spec (E := E) (Φ := Φ) (pm := pm) (pf := pm) (dqf := .discard)
    (fs := ucA ++ 37 :: [99, 39]) (args := [(f .GPR)[6]!]) (ss := []) (fa := fa) (fn := fn) hcfg hrip
    (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) hpm (by decide) (by decide)
    (fun R hR => uc_vaF (by have := hR.2.1 1 (by decide) (by decide); simpa using this))
    (uc_fmt _ (by simp))
  rw [c4, c7] at M
  ihave Hs := slots_mv (b := G0[4]! - 96 - 1792) (by bv_omega) $$ Hs
  iapply M $$ HC HV Hs HW Hu [] HΦ
  simp only [strsAt]; iempintro

theorem lx_s5b (S : Addr) : ⊢ slots (S - 88) 5 -∗ slots (S - 88) 1 ∗
    (∃ w : BitVec (8 * 8), ptsN (S - 80) (.own 1) rwPerm 8 w) ∗ slots (S - 72) 3 :=
  slots_pick 1 3 rfl (by simp only [Nat.reduceMul]; bv_omega) (by bv_omega)

theorem px_take {s p : List Byte} {o : Nat} (ho : o ≤ s.length) (h : (s.drop o).take p.length = p.take p.length) :
    o + p.length ≤ s.length := by
  have := congrArg List.length h
  simp at this; omega

variable [SafeJIT.Holds SafeJIT.X86.Sep.strncmp_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt]

/-- The comparison with entry `i` at `0x401690`: RSI = the entry, RDX its length, R15 the next
table word. -/
def lxPcAt (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (pm : Perm)
    (fa : Addr) (fn : List Byte) (src : Addr) (bs : List Byte) (G0 : Vector (BitVec 64) 16)
    (o i : Nat) : Prop :=
  ∀ (f : Regs) (ln : BitVec 32), Cfg f → f .RIP = 0x401690#64 → LInv G0 (f .GPR) →
    (f .GPR)[5]! = src + BitVec.ofNat 64 o → gpr32 f 13 = ln → (f .GPR)[6]! = pxW i →
    (f .GPR)[2]! = BitVec.ofNat 64 (pxS i).length →
    (f .GPR)[15]! = 0x418f00#64 + BitVec.ofNat 64 (8 * (i + 1)) →
    ⊢ lxBody E Φ ra dq' pm' pm fa fn src bs G0 f o ln

/-- The next table word, at `0x40166b` with R15 = `&puncts[j]`. -/
def lxPnAt (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (pm : Perm)
    (fa : Addr) (fn : List Byte) (src : Addr) (bs : List Byte) (G0 : Vector (BitVec 64) 16)
    (o j : Nat) : Prop :=
  ∀ (f : Regs) (ln : BitVec 32), Cfg f → f .RIP = 0x40166b#64 → LInv G0 (f .GPR) →
    (f .GPR)[5]! = src + BitVec.ofNat 64 o → gpr32 f 13 = ln →
    (f .GPR)[15]! = 0x418f00#64 + BitVec.ofNat 64 (8 * j) →
    ⊢ lxBody E Φ ra dq' pm' pm fa fn src bs G0 f o ln

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem lx_pc_cmp' (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) {o i : Nat} {pw : Addr}
    {ps : List Byte} (hro : RoHas pw (ps ++ [0])) (hp0 : 0 ∉ ps) {f : Regs} {ln : BitVec 32}
    (hnext : lxPnAt E Φ ra dq' pm' pm fa fn src bs G0 o (i + 1))
    (hcfg : Cfg f) (hrip : f .RIP = 0x401690#64) (hP : LInv G0 (f .GPR))
    (h5 : (f .GPR)[5]! = src + BitVec.ofNat 64 o) (h13 : gpr32 f 13 = ln) (h6 : (f .GPR)[6]! = pw)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 ps.length)
    (h15 : (f .GPR)[15]! = 0x418f00#64 + BitVec.ofNat 64 (8 * (i + 1))) :
    ⊢ lxBody E Φ ra dq' pm' pm fa fn src bs G0 f o ln := by
  iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL
  ihave #Hpx := lx_ro (pm := pm) (fa := fa) (fn := fn) hro $$ HC
  ihave Hpm := lx_pm' $$ HC
  icases Hpm with %hpm
  ihave #Ht := lx_text' $$ HC
  have h4 := hP.h4
  have h12 := hP.h12
  have h14 := hP.h14
  generalize hG : f .GPR = Gr at *
  simp only [gpr32, hG] at h13
  iunfold lxAt at HL
  icases HL with ⟨%hol, Hpos, Hln⟩
  ihave #Hd := cstr_dropQ o hol $$ Hsrc
  iunfold cstrQ at Hd
  icases Hd with ⟨%h0a, #Hd⟩
  ihave ⟨Hs, H5, HF⟩ := lx_fr_open $$ HF
  ihave ⟨Ha, ⟨%we, He⟩, Hb⟩ := lx_s5b G0[4]! $$ H5
  ihave ⟨Hs, Hr⟩ := (slots_split (b := G0[4]! - 96) 224 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w3, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w3, ptsN_eq_bytes 8 (G0[4]! - 80) we]
  have hpl : ps.length < 0x4c6c := by have := hro.2.1; simp at this; omega
  xstep Hc
  xstep Hc with He writes (bytesOf 8 Gr[2]!)
  all_goals try pside h4
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40169d#64 := ⟨_, rfl⟩
  have hs : (f .GPR)[4]! = G0[4]! - 88 := by kept h4
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (subst hra1; pside hs)
  rw [bytesOf_qword ra1, bytesOf_qword Gr[2]!]
  have c4 : (f .GPR)[4]! = G0[4]! - 96 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self] <;> rw [h4] <;> bv_omega
  have c7 : (f .GPR)[7]! = src + BitVec.ofNat 64 o := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h5
  have c6 : (f .GPR)[6]! = pw := by kept h6
  have c2 : (f .GPR)[2]! = BitVec.ofNat 64 ps.length := by kept h2
  have c5 : (f .GPR)[5]! = src + BitVec.ofNat 64 o := by kept h5
  have c12 : (f .GPR)[12]! = G0[6]! := by kept h12
  have c13 : (f .GPR)[13]! = Gr[13]! := by kept rfl
  have c14 : (f .GPR)[14]! = G0[7]! := by kept h14
  have c15 : (f .GPR)[15]! = 0x418f00#64 + BitVec.ofNat 64 (8 * (i + 1)) := by kept h15
  have M := strncmp_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (dqa := .discard) (dqb := .discard) (pa := rwPerm) (pb := pm) (sa := bs.drop o) (sb := ps)
    (n := ps.length) hcfg hrip h0a hp0 (by rw [c2]; simp; omega) rfl hpm rfl
  rw [c4, c6, c7] at M
  iapply M $$ Ht Hd Hpx Hr
  iintro %f2 %⟨hcfg2, hrip2, r0, r1, r8, hg2, hz⟩ - - Hr
  subst hra1
  clear M
  have g4 : (f2 .GPR)[4]! = G0[4]! - 88 := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  have gk : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 8 → j ≠ 4 → j < 16 → (f2 .GPR)[j]! = (f .GPR)[j]! := by
    intro j a b c d e; rw [hg2]
    simp (disch := omega) only [vector_set!_getElem!_ne]
  have g0 : (f2 .GPR)[0]! = r0 := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g5 : (f2 .GPR)[5]! = src + BitVec.ofNat 64 o := by rw [gk 5 (by decide) (by decide) (by decide) (by decide) (by decide), c5]
  have g12 : (f2 .GPR)[12]! = G0[6]! := by rw [gk 12 (by decide) (by decide) (by decide) (by decide) (by decide), c12]
  have g13 : (f2 .GPR)[13]! = Gr[13]! := by rw [gk 13 (by decide) (by decide) (by decide) (by decide) (by decide), c13]
  have g14 : (f2 .GPR)[14]! = G0[7]! := by rw [gk 14 (by decide) (by decide) (by decide) (by decide) (by decide), c14]
  have g15 : (f2 .GPR)[15]! = 0x418f00#64 + BitVec.ofNat 64 (8 * (i + 1)) := by
    rw [gk 15 (by decide) (by decide) (by decide) (by decide) (by decide), c15]
  clear gk hg2
  generalize hG2 : f2 .GPR = G2 at *
  have g13' : BitVec.setWidth 32 G2[13]! = ln := by rw [g13]; exact h13
  generalize hw2 : Gr[2]! = w2 at *
  xstep Hc with He (v := w2)
  all_goals try sload g4
  all_goals try pside g4
  all_goals try exact canonical_at (user_canonical0 (by simp [qword]) huser) (by rw [g4] <;> bv_omega)
  have e1 := hgpr
  xstep Hc
  have ez := hzf
  have e2 := hgpr
  xstep Hc
  have ez2 := hzf
  xstep Hc
  split at hrip
  · ihave Hr := p_slot_of_qword $$ Hr
    ihave He := p_slot_of_qword $$ He
    ihave Hs := slots_cat 224 1 (by bv_omega) $$ Hs Hr
    ihave H5 := slots_cat 1 1 (by bv_omega) $$ Ha He
    ihave H5 := slots_cat 2 3 (by bv_omega) $$ H5 Hb
    ihave HF := HF $$ Hs H5
    iapply (hnext f2 ln hcfg hrip ⟨by kept g4, by kept g12, by kept g14⟩ (by kept g5)
      (by simp only [gpr32]; kept g13') (by kept g15)) $$ Hc HC HΦ Hsrc HF HT HV HW [Hpos Hln]
    iunfold lxAt; isplitr [Hpos Hln]
    · ipureintro; exact hol
    isplitl [Hpos]
    · iexact Hpos
    · iexact Hln
  rename_i hc
  simp (disch := decide) only [gpr32, e1, vector_set!_getElem!_ne, g0] at hc
  have hr0 : r0.setWidth 32 = 0 := by revert hc; generalize r0.setWidth 32 = x; bv_decide
  have hm := hz hr0
  rw [List.take_length] at hm
  have hk : o + ps.length ≤ bs.length := px_take hol (by rw [hm, List.take_length])
  have e3 := hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (G0[6]! + 8#64)]
  xstep Hc with Hpos writes (bytesOf 8 (G2[5]! + w2 + 0#64))
  all_goals try wside8 g12
  have e4 := hgpr
  xstep Hc
  have e5 := hgpr
  xstep Hc
  have hv : G2[5]! + w2 + 0#64 = src + BitVec.ofNat 64 (o + ps.length) := by
    rw [g5, h2, BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hv]
  ihave Hpos := ptsN_of_bytes $$ Hpos
  ihave Hr := p_slot_of_qword $$ Hr
  ihave He := p_slot_of_qword $$ He
  ihave Hs := slots_cat 224 1 (by bv_omega) $$ Hs Hr
  ihave H5 := slots_cat 1 1 (by bv_omega) $$ Ha He
  ihave H5 := slots_cat 2 3 (by bv_omega) $$ H5 Hb
  ihave HF := HF $$ Hs H5
  iapply (lx_fin (tk := ⟨4#32, o, ps.length, ln, 0#64, 0#64, []⟩) (o := o + ps.length) (ln := ln)
    hpr' hcfg hrip ⟨by kept g4, by kept g12, by kept g14⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ⟨(by simp; omega), (by simp)⟩) $$ Hc HF HT HV HW [Hpos Hln]
  · simp (disch := decide) only [gpr32, hgpr, e4, vector_set!_getElem!_ne, vector_set!_getElem!_self,
      lx_sw32]
    rw [hv, g5, lx_sub32 (Nat.le_add_right o ps.length), Nat.add_sub_cancel_left]
  · simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rfl
  · simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, g5]
  · simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, g13']
  · simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  · simp (disch := decide) only [gpr32, hgpr, e1, e2, vector_set!_getElem!_ne, vector_set!_getElem!_self,
      lx_sw32, g0, hr0]
    rfl
  · rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_self, lx_zmm0]
  iunfold lxAt; isplitr [Hpos Hln]
  · ipureintro; exact hk
  isplitl [Hpos]
  · iexact Hpos
  · iexact Hln
  ileft; ipureintro; simp

theorem lx_pc_cmp (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) {o i : Nat} (hi : i < 48)
    (hnext : lxPnAt E Φ ra dq' pm' pm fa fn src bs G0 o (i + 1)) :
    lxPcAt E Φ ra dq' pm' pm fa fn src bs G0 o i := by
  intro f ln hcfg hrip hP h5 h13 h6 h2 h15
  exact lx_pc_cmp' hpr' hal (px_strs i hi).2.1 (px_strs i hi).2.2 hnext hcfg hrip hP h5 h13 h6 h2 h15


set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem lx_pn' (hal : G0[4]!.toNat % 16 = 8) (hsl : 1896 ≤ G0[4]!.toNat)
    {o j : Nat} {pw : Addr} {ps : List Byte}
    (hw : RoHas (0x418f00#64 + BitVec.ofNat 64 (8 * j)) (bytesOf 8 pw))
    (hcase : pw ≠ 0 → RoHas pw (ps ++ [0]) ∧ 0 ∉ ps ∧
      ∀ (f : Regs) (ln : BitVec 32), Cfg f → f .RIP = 0x401690#64 → LInv G0 (f .GPR) →
        (f .GPR)[5]! = src + BitVec.ofNat 64 o → gpr32 f 13 = ln → (f .GPR)[6]! = pw →
        (f .GPR)[2]! = BitVec.ofNat 64 ps.length →
        (f .GPR)[15]! = 0x418f00#64 + BitVec.ofNat 64 (8 * (j + 1)) →
        ⊢ lxBody E Φ ra dq' pm' pm fa fn src bs G0 f o ln) :
    lxPnAt E Φ ra dq' pm' pm fa fn src bs G0 o j := by
  intro f ln hcfg hrip hP h5 h13 h15
  iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL
  ihave #Hw := lx_ro (pm := pm) (fa := fa) (fn := fn) hw $$ HC
  ihave Hpm := lx_pm' $$ HC
  icases Hpm with %hpm
  ihave #Ht := lx_text' $$ HC
  have h4 := hP.h4
  have h12 := hP.h12
  have h14 := hP.h14
  generalize hG : f .GPR = Gr at *
  simp only [gpr32, hG] at h13
  rw [bytesOf_qword pw]
  xstep Hc with Hw (v := pw)
  all_goals try exact canonical_at (user_canonical0 (by simp [qword]) huser) h15
  all_goals try exact load_at h15 (hdat.load8 hfit)
  all_goals try exact readable_at (hdat.readable8 hfit hpm) h15
  xstep Hc
  have e1 := hgpr
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (lx_uc (G0 := G0) hcfg hrip (by linv hP) hal hsl) $$ Hc HC HΦ HF HV HW
  rename_i hc
  obtain ⟨hro, hp0, hcmp⟩ := hcase (by intro h; subst h; exact hc rfl)
  ihave #Hps := lx_ro (pm := pm) (fa := fa) (fn := fn) hro $$ HC
  ihave ⟨Hs, H5, HF⟩ := lx_fr_open $$ HF
  ihave ⟨Ha, ⟨%we, He⟩, Hb⟩ := lx_s5b G0[4]! $$ H5
  ihave ⟨Hs, Hr⟩ := (slots_split (b := G0[4]! - 96) 224 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w3, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w3, ptsN_eq_bytes 8 (G0[4]! - 80) we]
  xstep Hc
  xstep Hc with He writes (bytesOf 8 pw)
  all_goals try pside h4
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x401688#64 := ⟨_, rfl⟩
  have hs : (f .GPR)[4]! = G0[4]! - 88 := by kept h4
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (subst hra1; pside hs)
  rw [bytesOf_qword ra1, bytesOf_qword pw]
  have c4 : (f .GPR)[4]! = G0[4]! - 96 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self] <;> rw [h4] <;> bv_omega
  have c7 : (f .GPR)[7]! = pw := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have c5 : (f .GPR)[5]! = src + BitVec.ofNat 64 o := by kept h5
  have c12 : (f .GPR)[12]! = G0[6]! := by kept h12
  have c13 : (f .GPR)[13]! = Gr[13]! := by kept rfl
  have c14 : (f .GPR)[14]! = G0[7]! := by kept h14
  have c15 : (f .GPR)[15]! = 0x418f00#64 + BitVec.ofNat 64 (8 * (j + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h15, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
  have M := strlen_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (dq := .discard) (pm := pm) (s := ps) hcfg hrip hp0 hpm rfl
  rw [c4, c7] at M
  iapply M $$ Ht Hps Hr
  iintro %f2 %⟨hcfg2, hrip2, hg2⟩ - Hr
  subst hra1
  clear M
  have g4 : (f2 .GPR)[4]! = G0[4]! - 88 := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  have gk : ∀ k, k ≠ 0 → k ≠ 4 → k < 16 → (f2 .GPR)[k]! = (f .GPR)[k]! := by
    intro k a d e; rw [hg2]
    simp (disch := omega) only [vector_set!_getElem!_ne]
  have g0 : (f2 .GPR)[0]! = BitVec.ofNat 64 ps.length := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g5 : (f2 .GPR)[5]! = src + BitVec.ofNat 64 o := by rw [gk 5 (by decide) (by decide) (by decide), c5]
  have g12 : (f2 .GPR)[12]! = G0[6]! := by rw [gk 12 (by decide) (by decide) (by decide), c12]
  have g13 : (f2 .GPR)[13]! = Gr[13]! := by rw [gk 13 (by decide) (by decide) (by decide), c13]
  have g14 : (f2 .GPR)[14]! = G0[7]! := by rw [gk 14 (by decide) (by decide) (by decide), c14]
  have g15 : (f2 .GPR)[15]! = 0x418f00#64 + BitVec.ofNat 64 (8 * (j + 1)) := by
    rw [gk 15 (by decide) (by decide) (by decide), c15]
  clear gk hg2
  generalize hG2 : f2 .GPR = G2 at *
  have g13' : BitVec.setWidth 32 G2[13]! = ln := by rw [g13]; exact h13
  xstep Hc with He (v := pw)
  all_goals try sload g4
  all_goals try pside g4
  all_goals try exact canonical_at (user_canonical0 (by simp [qword]) huser) (by rw [g4] <;> bv_omega)
  xstep Hc
  ihave Hr := p_slot_of_qword $$ Hr
  ihave He := p_slot_of_qword $$ He
  ihave Hs := slots_cat 224 1 (by bv_omega) $$ Hs Hr
  ihave H5 := slots_cat 1 1 (by bv_omega) $$ Ha He
  ihave H5 := slots_cat 2 3 (by bv_omega) $$ H5 Hb
  ihave HF := HF $$ Hs H5
  iapply (hcmp f2 ln hcfg hrip ⟨by kept g4, by kept g12, by kept g14⟩ (by kept g5)
    (by simp only [gpr32]; kept g13') ?_ ?_ (by kept g15)) $$ Hc HC HΦ Hsrc HF HT HV HW HL
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact g0

theorem lx_pn (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hsl : 1896 ≤ G0[4]!.toNat)
    {o : Nat} : ∀ k j, j + k = 48 → lxPnAt E Φ ra dq' pm' pm fa fn src bs G0 o j := by
  intro k
  induction k with
  | zero =>
    intro j hj
    refine lx_pn' (ps := []) hal hsl (px_words j (by omega)) (fun h => absurd ?_ h)
    obtain rfl : j = 48 := by omega
    exact px_end
  | succ k ih =>
    intro j hj
    have hs := px_strs j (by omega)
    exact lx_pn' hal hsl (px_words j (by omega))
      (fun _ => ⟨hs.2.1, hs.2.2, lx_pc_cmp hpr' hal (by omega) (ih (j + 1) (by omega))⟩)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x401659`: punctuation, by trying the entries of `puncts` with `strncmp` in turn. -/
theorem lx_punct (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x401659#64)
    (hP : LInv G0 (f .GPR)) {o : Nat} {ln : BitVec 32}
    (hal : G0[4]!.toNat % 16 = 8) (hsl : 1896 ≤ G0[4]!.toNat)
    (h5 : (f .GPR)[5]! = src + BitVec.ofNat 64 o) (h13 : gpr32 f 13 = ln) :
    ⊢ lxBody E Φ ra dq' pm' pm fa fn src bs G0 f o ln := by
  iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL
  generalize hG : f .GPR = Gr at *
  simp only [gpr32, hG] at h13
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  iapply (lx_pc_cmp hpr' hal (i := 0) (by decide) (lx_pn hpr' hal hsl 47 1 rfl) f ln hcfg hrip
    (by linv hP) (by kept h5) (by simp only [gpr32]; kept h13) ?_ ?_ ?_) $$ Hc HC HΦ Hsrc HF HT HV HW HL
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact px_w0.symm
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [px_len0]
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rfl

end

end SafeJIT.X86.Sep
