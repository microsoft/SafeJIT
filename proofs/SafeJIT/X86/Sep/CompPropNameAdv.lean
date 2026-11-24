/-
`prop_name` (`0x401d70`): `cur` must be an identifier, else `syntax_error`; then intern a fresh
`xmalloc` copy of its name with `prop_index` and advance (inlined, as in `accept`).  This file has
the error path and the advance; `CompPropName` the copy and the entry.
-/
import SafeJIT.X86.Sep.CompIdentKw
import SafeJIT.X86.Sep.Intf.CompPropName

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def pnCode : List Byte :=
[0x55, 0x53, 0x48, 0x89, 0xfb, 0x48, 0x83, 0xec, 0x38, 0x83, 0x7f, 0x20, 0x03, 0x0f, 0x85, 0x85,
   0x00, 0x00, 0x00, 0x8b, 0x47, 0x30, 0x8d, 0x78, 0x01, 0x48, 0x63, 0xff, 0xe8, 0xcf, 0x43, 0x00,
   0x00, 0x48, 0x63, 0x53, 0x30, 0x48, 0x8b, 0x73, 0x28, 0x48, 0x89, 0xc7, 0xe8, 0x1f, 0x8f, 0x00,
   0x00, 0x48, 0x89, 0xc7, 0x48, 0x63, 0x43, 0x30, 0xc6, 0x04, 0x07, 0x00, 0xe8, 0xdf, 0x61, 0x00,
   0x00, 0xf3, 0x0f, 0x6f, 0x43, 0x50, 0x48, 0x89, 0xde, 0x48, 0x89, 0xe7, 0xf3, 0x0f, 0x6f, 0x4b,
   0x60, 0xf3, 0x0f, 0x6f, 0x53, 0x70, 0x89, 0xc5, 0x0f, 0x11, 0x43, 0x20, 0x0f, 0x11, 0x4b, 0x30,
   0x0f, 0x11, 0x53, 0x40, 0xe8, 0x57, 0xf6, 0xff, 0xff, 0xf3, 0x0f, 0x6f, 0x1c, 0x24, 0x8b, 0x43,
   0x34, 0x0f, 0x11, 0x5b, 0x50, 0xf3, 0x0f, 0x6f, 0x64, 0x24, 0x10, 0x89, 0x05, 0xcf, 0xb4, 0x02,
   0x00, 0x89, 0xe8, 0x0f, 0x11, 0x63, 0x60, 0xf3, 0x0f, 0x6f, 0x6c, 0x24, 0x20, 0x0f, 0x11, 0x6b,
   0x70, 0x48, 0x83, 0xc4, 0x38, 0x5b, 0x5d, 0xc3, 0x48, 0x8b, 0x57, 0x28, 0x8b, 0x77, 0x30, 0x31,
   0xc0, 0xbf, 0x88, 0x86, 0x41, 0x00, 0xe8, 0x35, 0xf5, 0xff, 0xff]

def pnAx : List Byte := cMsg "expected property name but got '"

def pnFx : List Byte := pnAx ++ 37 :: 46 :: 42 :: 115 :: [39]

theorem pnFx_ro : RoHas 0x418688#64 (pnFx ++ [0]) := by decide +kernel

theorem pnFx_fmt (n b : BitVec 64) (args : List (BitVec 64)) (t : List Byte) (hb : b ≠ 0)
    (h0' : 0 ∉ t) (ht : t.length < 2 ^ 32) :
    ∃ mr, FmtS pnFx (n :: b :: args) [StrR.mk b .discard rwPerm t] mr ∧ mr < 2 ^ 64 := by
  have h := FmtS.lits pnAx (by decide) <|
    FmtS.dPS (t := 46 :: 42 :: 115 :: [39]) (n := n) (args := args) (s := StrR.mk b .discard rwPerm t)
      (r := [39]) rfl hb rfl rfl h0' <| FmtS.lit _ _ _ _ _ (by decide) (FmtS.nil _)
  refine ⟨_, h, ?_⟩
  simp [pnAx, cMsg]; omega

/-- The `va_list` view of `prop_name`'s two arguments (RSI, RDX). -/
theorem pn_vaF {R : List (BitVec 64)} {n b : BitVec 64} (h1 : R.getD 1 0 = n)
    (h2 : R.getD 2 0 = b) : VaF R [] pnFx ⟨8, 48, 0⟩ [n, b] := by
  rw [show pnFx = pnAx ++ 37 :: [46, 42, 115, 39] by simp [pnFx]]
  refine lx_vaF_lits _ (by decide) (VaF.dir _ _ ⟨24, 48, 0⟩ _ ?_ ?_ (by decide) ?_)
  · simp [vaTake, vaNext, dirCls, parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt,
      Dir.nargs]
    exact ⟨by simpa using h1, by simpa using h2⟩
  · simp [parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
  · exact VaF.lit _ _ _ _ (by decide) (VaF.nil _ _)

variable [G : EngineGS]

theorem pn_code : textCode ⊢ codeAt 0x401d70#64 pnCode := textCode_code (by decide +kernel)

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte}
  {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- What `prop_name` gives back on return. -/
abbrev pnQ (fa src : Addr) (bs : List Byte) (G0 : Vector (BitVec 64) 16) (f' : Regs) : IP :=
  iprop(∃ i : Nat, ⌜(f' .GPR)[0]! = BitVec.ofNat 64 i⌝ ∗ □ propName i ∗
    slots (G0[4]! - 1968) 246 ∗ rtWorld ∗ propsInv ∗ cpVarsF fa ∗ cTkX G0[7]! src bs)

/-- `prop_name`'s frame: the two saved registers, the scratch token (and a pad slot), the
callees' stack, the return address and the continuation. -/
abbrev pnFr (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (fa src : Addr)
    (bs : List Byte) (G0 : Vector (BitVec 64) 16) : IP :=
  iprop(bytesAt (G0[4]! - 16) rwPerm (bytesOf 8 G0[3]!) ∗ bytesAt (G0[4]! - 8) rwPerm (bytesOf 8 G0[5]!) ∗
    slots (G0[4]! - 72) 7 ∗ slots (G0[4]! - 1968) 237 ∗ bytesQ G0[4]! dq' pm' (qword ra) ∗
    retK E Φ G0[4]! ra dq' pm' G0 (pnQ fa src bs G0))

variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x401e08`: `syntax_error(pnFx, cur.len, cur.start)`. -/
theorem pn_err (hal : G0[4]!.toNat % 16 = 8) (hsl : 1976 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {t : Tok} {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x401e08#64) (h4 : (f .GPR)[4]! = G0[4]! - 72) (h7 : (f .GPR)[7]! = G0[7]!) :
    ⊢ codeAt 0x401d70#64 pnCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ slots (G0[4]! - 1968) 237 -∗ rtWorld -∗ cpVarsF fa -∗
      tokAtX (G0[7]! + 32#64) src bs t -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hsrc Hs HW HV T
  ihave #HR := cCtx_rt $$ HC
  unfold rtCtx
  icases HR with ⟨%hpm, #Ht, #Hro, -⟩
  ihave #Hfm := lx_ro pnFx_ro $$ HC
  generalize hG : f .GPR = Gr at *
  ihave ⟨%hb, X1, N1, -⟩ := tk_sl $$ T
  have q40 : G0[7]! + 32#64 + 8#64 = G0[7]! + 40#64 := by bv_omega
  have q48 : G0[7]! + 32#64 + 16#64 = G0[7]! + 48#64 := by bv_omega
  rw [q40, ptsN_eq_bytes 8 (G0[7]! + 40#64), q48, ptsN_eq_bytes 4 (G0[7]! + 48#64)]
  xstep Hc with X1 (v := src + BitVec.ofNat 64 t.off)
  all_goals try rw [h7]
  all_goals try (pside)
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp))
  xstep Hc with N1 (v := BitVec.ofNat 32 t.len)
  all_goals try (first | rw [h7] | kept h7)
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  xstep Hc
  xstep Hc
  ihave ⟨Hs, Hr⟩ := (slots_split (b := G0[4]! - 80) 236 1 (by bv_omega)).1 $$ Hs
  ihave ⟨-, Hs⟩ := (slots_split (b := G0[4]! - 1872) 12 224 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w3, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (G0[4]! - 80) w3]
  have hs : (f .GPR)[4]! = G0[4]! - 72 := by kept h4
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x401e1b#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (subst hra1; pside hs)
  have c4 : (f .GPR)[4]! = G0[4]! - 80 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
  have c7 : (f .GPR)[7]! = 0x418688#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have c2 : (f .GPR)[2]! = src + BitVec.ofNat 64 t.off := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  ihave #Hd := cstr_dropQ t.off (by omega) $$ Hsrc
  iunfold cstrQ at Hd
  icases Hd with ⟨%h0d, #Hd⟩
  have M := syntax_error_spec (E := E) (Φ := Φ) (pm := pm) (pf := pm) (dqf := .discard)
    (fs := pnFx) (args := [(f .GPR)[6]!, (f .GPR)[2]!])
    (ss := [StrR.mk (f .GPR)[2]! .discard rwPerm (bs.drop t.off)])
    (fa := fa) (fn := fn) hcfg hrip (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) hpm
    (by decide +kernel) (by decide)
    (fun R hR => pn_vaF (hR.2.1 1 (by decide) (by decide)) (hR.2.1 2 (by decide) (by decide)))
    (pnFx_fmt _ _ [] _ (by rw [c2]; exact src_off_ne hsrc (by omega)) h0d (by simp; omega))
  rw [c4, c7, c2] at M
  ihave Hs := slots_mv (b := G0[4]! - 80 - 1792) (by bv_omega) $$ Hs
  iapply M $$ HC HV Hs HW Hfm [] HΦ
  simp only [strsAt]
  isplitl []; · iexact Hd
  iempintro

variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x401db1`: with the property index `i` in EAX, advance (`cur = next; next = lex(c)`), then
return `i`. -/
theorem pn_adv (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hsl : 1976 ≤ G0[4]!.toNat)
    (hbs : bs.length ≤ 2 ^ 30) {t1 : Tok} {i : Nat} (hi : i < 4096) {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x401db1#64) (h4 : (f .GPR)[4]! = G0[4]! - 72) (h3 : (f .GPR)[3]! = G0[7]!)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 i) (h12 : (f .GPR)[12]! = G0[12]!)
    (h13 : (f .GPR)[13]! = G0[13]!) (h14 : (f .GPR)[14]! = G0[14]!) (h15 : (f .GPR)[15]! = G0[15]!) :
    ⊢ codeAt 0x401d70#64 pnCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      □ propName i -∗ pnFr E Φ ra dq' pm' fa src bs G0 -∗ rtWorld -∗ propsInv -∗ cpVarsF fa -∗
      eiRest G0[7]! src bs -∗ tokAtX (G0[7]! + 32#64) src bs t1 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hsrc #Hpn HF HW HP HV HR T1
  icases HF with ⟨H3, H5, Htmp, Hs, Hra, K⟩
  icases HR with ⟨%o, %ln, %t2, HL, T2⟩
  generalize hG : f .GPR = Gr at *
  ihave ⟨%L2, %hL2, B2, W2⟩ := tkX_open $$ T2
  ihave ⟨%v0, %v1, %v2, %hv, C0, C1, C2⟩ := blk_open hL2 $$ B2
  ihave ⟨%L1, %hL1, B1, -⟩ := tkX_open $$ T1
  ihave ⟨%u0, %u1, %u2, -, D0, D1, D2⟩ := blk_open hL1 $$ B1
  xstep Hc with C0 (v := v0)
  all_goals try qside h3
  xstep Hc
  xstep Hc
  have c3 : (f .GPR)[3]! = G0[7]! := by kept h3
  xstep Hc with C1 (v := v1)
  all_goals try qside c3
  xstep Hc with C2 (v := v2)
  all_goals try qside c3
  have e5 := hgpr
  xstep Hc
  have hw : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 i)) = BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have c5 : (f .GPR)[5]! = BitVec.ofNat 64 i := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; simp only [gpr32]; try rw [e5]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h0, hw]
  have hz : ∀ i, i < 3 → (f .ZMM)[i]!.extractLsb' 0 128 = [v0, v1, v2][i]! := by
    intro i hi; rw [hzmm]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, tk_setXmm_lo] <;> rfl
  have hz0 := hz 0 (by decide); have hz1 := hz 1 (by decide); have hz2 := hz 2 (by decide)
  clear hz hzmm
  have c3 : (f .GPR)[3]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h3
  xstep Hc with D0 writes (bytesOf 16 v0)
  all_goals try (erw [hz0])
  all_goals try qside c3
  xstep Hc with D1 writes (bytesOf 16 v1)
  all_goals try (erw [hz1])
  all_goals try qside c3
  xstep Hc with D2 writes (bytesOf 16 v2)
  all_goals try (erw [hz2])
  all_goals try qside c3
  ihave B := blk_close $$ [D0 D1 D2]
  · isplitl [D0]; iexact D0; isplitl [D1]; iexact D1; iexact D2
  rw [← hv]
  ispecialize W2 $$ %(G0[7]! + 32#64) B
  ihave ⟨Hs, Hr⟩ := (slots_split (b := G0[4]! - 80) 236 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w3, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  ihave ⟨Htmp, Hpad⟩ := (slots_split (b := G0[4]! - 24) 6 1 (by bv_omega)).1 $$ Htmp
  ihave Htw := (slots_tokW _).1 $$ Htmp
  rw [ptsN_eq_bytes 8 (G0[4]! - 80) w3]
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x401dd9#64 := ⟨_, rfl⟩
  have hs : (f .GPR)[4]! = G0[4]! - 72 := by kept h4
  xstep Hc with Hr writes (bytesOf 8 ra3)
  all_goals try (subst hra3; pside hs)
  rw [bytesOf_qword ra3]
  have c4 : (f .GPR)[4]! = G0[4]! - 80 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
  have c7 : (f .GPR)[7]! = G0[4]! - 72 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; try rw [e5]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have c6 : (f .GPR)[6]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; try rw [e5]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3]
  have hk : (f .GPR)[3]! = G0[7]! ∧ (f .GPR)[5]! = BitVec.ofNat 64 i ∧ (f .GPR)[12]! = G0[12]! ∧
      (f .GPR)[13]! = G0[13]! ∧ (f .GPR)[14]! = G0[14]! ∧ (f .GPR)[15]! = G0[15]! := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3, h12, h13,
        h14, h15]
    simp only [gpr32]; try rw [e5]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h0, hw]
  have M := lex_spec (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (src := src) (bs := bs) (o := o) (ln := ln) hcfg hrip rfl
    (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) hbs
  rw [c4, c7, c6] at M
  ihave Hs := slots_mv (b := G0[4]! - 80 - 1888) (by bv_omega) $$ Hs
  iapply M $$ HC HΦ Hsrc Hs Htw HV HW HL Hr
  iintro %f2 %⟨hcfg2, hrip2, hsp2, hcs2⟩ ⟨%h0', Hs, HV, HW, %o', %ln', %tk, HL, HT⟩ Hr
  rw [hra3] at hrip2
  clear M hra3
  have g4 : (f2 .GPR)[4]! = G0[4]! - 72 := by rw [hsp2]; bv_omega
  have gk : (f2 .GPR)[3]! = G0[7]! ∧ (f2 .GPR)[5]! = BitVec.ofNat 64 i ∧ (f2 .GPR)[12]! = G0[12]! ∧
      (f2 .GPR)[13]! = G0[13]! ∧ (f2 .GPR)[14]! = G0[14]! ∧ (f2 .GPR)[15]! = G0[15]! := by
    obtain ⟨k3, k5, k12, k13, k14, k15⟩ := hk
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hcs2 _ (by decide)] <;> assumption
  clear hcs2 hgpr hsp2 hk
  generalize hG2 : f2 .GPR = G2 at *
  have g3 : G2[3]! = G0[7]! := gk.1
  ihave ⟨%L3, %hL3, B3, W3⟩ := tkX_open $$ HT
  ihave ⟨%u0, %u1, %u2, %hu, E0, E1, E2⟩ := blk_open hL3 $$ B3
  ihave ⟨%hb2, K2, P2, X2, N2, L2, M2, S2, Q2, P22, #D2⟩ := tokAtX_eq.1 $$ W2
  have q52 : G0[7]! + 32#64 + 20#64 = G0[7]! + 52#64 := by bv_omega
  rw [q52, ptsN_eq_bytes 4 (G0[7]! + 52#64)]
  xstep Hc with E0 (v := u0)
  all_goals try qside g4
  xstep Hc with L2 (v := t2.line)
  all_goals try rw [g3]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  have hz3 : (f2 .ZMM)[3]!.extractLsb' 0 128 = u0 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, tk_setXmm_lo]
  xstep Hc with C0 writes (bytesOf 16 u0)
  all_goals try (erw [hz3])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g3
  xstep Hc with E1 (v := u1)
  all_goals try qside g4
  iunfold cpVarsF at HV
  icases HV with ⟨Hfn, ⟨%w, Hcl⟩, HJ0⟩
  rw [ptsN_eq_bytes 4 (&cur_line#64)]
  have e0 : gpr32 f2 0 = t2.line := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne,
      vector_set!_getElem!_self]
    bv_decide
  xstep Hc with Hcl writes (bytesOf 4 t2.line)
  all_goals try (simp only [e0])
  all_goals try (simp only [lx_curl] at *)
  all_goals first
    | (simpa using (huser 0 (by simp [bytesOf])).canonical)
    | (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
    | (simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
    | (simp only [bytesOf_length]; exact writes_store _)
    | exact hdat.store (n := 4) (by simp [bytesOf]) (by decide) _
    | skip
  ihave Hcl := ptsN_of_bytes $$ Hcl
  ihave HV : cpVarsF fa $$ [Hfn Hcl HJ0]
  · iunfold cpVarsF; iframe Hfn HJ0; iexists _; iexact Hcl
  have g5e : (f2 .GPR)[5]! = BitVec.ofNat 64 i := by
    first | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact gk.2.1) | exact gk.2.1
  xstep Hc
  have hz4 : (f2 .ZMM)[4]!.extractLsb' 0 128 = u1 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, tk_setXmm_lo]
  have g3' : (f2 .GPR)[3]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g3]
  xstep Hc with C1 writes (bytesOf 16 u1)
  all_goals try (erw [hz4])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g3'
  xstep Hc with E2 (v := u2)
  all_goals try qside g4
  xstep Hc with C2 writes (bytesOf 16 u2)
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g3'
  have r0 : (f2 .GPR)[0]! = BitVec.ofNat 64 i := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; simp only [gpr32]
    rw [g5e, hw]
  ihave B := blk_close $$ [C0 C1 C2]
  · isplitl [C0]; iexact C0; isplitl [C1]; iexact C1; iexact C2
  rw [← hu]
  ispecialize W3 $$ %(G0[7]! + 80#64) B
  ihave B := blk_close $$ [E0 E1 E2]
  · isplitl [E0]; iexact E0; isplitl [E1]; iexact E1; iexact E2
  rw [← hu]
  ihave Htw := tokW_close hL3 $$ B
  ihave Hs6 := (slots_tokW _).2 $$ Htw
  ihave L2 := ptsN_of_bytes $$ L2
  rw [← q52]
  ihave T1 := tkX_close hb2 $$ K2 P2 X2 N2 L2 M2 S2 Q2 P22 D2
  ihave HT := cTkX_intro $$ HL T1 W3
  ihave Hr := p_slot_of_qword $$ Hr
  ihave Hs := slots_mv (b := G0[4]! - 1968) (by bv_omega) $$ Hs
  ihave Hs := slots_cat 236 1 (by bv_omega) $$ Hs Hr
  ihave Hs := slots_cat 237 6 (by bv_omega) $$ Hs Hs6
  ihave Hs := slots_cat 243 1 (by bv_omega) $$ Hs Hpad
  have g4' : (f2 .GPR)[4]! = G0[4]! - 72 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g4
  have g5 : (f2 .GPR)[5]! = BitVec.ofNat 64 i := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact gk.2.1
  obtain ⟨-, -, k12, k13, k14, k15⟩ := gk
  have gk : (f2 .GPR)[12]! = G0[12]! ∧ (f2 .GPR)[13]! = G0[13]! ∧ (f2 .GPR)[14]! = G0[14]! ∧
      (f2 .GPR)[15]! = G0[15]! := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, k12, k13, k14, k15]
  clear hgpr
  generalize hG3 : f2 .GPR = G3 at *
  xstep Hc
  xstep Hc with H3 (v := G0[3]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4')
  xstep Hc with H5 (v := G0[5]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4')
  xstep Hc with Hra (v := ra)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4')
  rw [bytesOf_qword G0[3]!, bytesOf_qword G0[5]!]
  ihave H3 := p_slot_of_qword $$ H3
  ihave H5 := p_slot_of_qword $$ H5
  ihave Hs := slots_cat 244 1 (by bv_omega) $$ Hs H3
  ihave Hs := slots_cat 245 1 (by bv_omega) $$ Hs H5
  iapply K $$ %f2 %⟨hcfg, hrip, ?_, ?_⟩ [Hs HW HV HT HP] Hra
  · rw [hgpr, vector_set!_getElem!_self _ _ _ (by decide), g4']; bv_omega
  · simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]
    rintro j (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, gk.1, gk.2.1,
        gk.2.2.1, gk.2.2.2]
  · iexists i
    isplitr
    · ipureintro; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact r0
    rw [show (245 + 1 : Nat) = 246 from rfl]
    iframe Hpn Hs HW HP HV; iexact HT

end

end SafeJIT.X86.Sep
