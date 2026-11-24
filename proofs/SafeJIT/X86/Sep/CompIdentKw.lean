/-
`expect_ident` (`0x401e20`): `cur` must be an identifier that is not a keyword (the table
`keywords` at `0x418e80`, searched with `strlen` / `strncmp`), else `syntax_error`; then copy its
name to a fresh `xmalloc` block and advance (inlined, as in `accept`).
-/
import SafeJIT.X86.Sep.CompTok
import SafeJIT.X86.Sep.Intf.CompIdent

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def eiCode : List Byte :=
[0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x55, 0x48, 0x89, 0xfd, 0x53, 0x48, 0x83, 0xec, 0x30, 0x83,
   0x7f, 0x20, 0x03, 0x75, 0x47, 0x4c, 0x63, 0x6f, 0x30, 0x41, 0xbe, 0x88, 0x8e, 0x41, 0x00, 0xb8,
   0x03, 0x00, 0x00, 0x00, 0xbb, 0x82, 0x80, 0x41, 0x00, 0x4d, 0x89, 0xec, 0xeb, 0x16, 0x66, 0x90,
   0x49, 0x8b, 0x1e, 0x49, 0x83, 0xc6, 0x08, 0x48, 0x85, 0xdb, 0x74, 0x34, 0x48, 0x89, 0xdf, 0xe8,
   0x5c, 0x8f, 0x00, 0x00, 0x41, 0x39, 0xc4, 0x75, 0xe7, 0x48, 0x8b, 0x7d, 0x28, 0x4c, 0x89, 0xea,
   0x48, 0x89, 0xde, 0xe8, 0xb8, 0x8f, 0x00, 0x00, 0x85, 0xc0, 0x75, 0xd4, 0x48, 0x8b, 0x55, 0x28,
   0x8b, 0x75, 0x30, 0xbf, 0xb0, 0x86, 0x41, 0x00, 0x31, 0xc0, 0xe8, 0xc1, 0xf4, 0xff, 0xff, 0x90,
   0x41, 0x8d, 0x7c, 0x24, 0x01, 0x48, 0x63, 0xff, 0xe8, 0xc3, 0x42, 0x00, 0x00, 0x48, 0x63, 0x55,
   0x30, 0x48, 0x8b, 0x75, 0x28, 0x48, 0x89, 0xc7, 0x48, 0x89, 0xc3, 0xe8, 0x10, 0x8e, 0x00, 0x00,
   0x48, 0x63, 0x45, 0x30, 0x48, 0x89, 0xee, 0x48, 0x89, 0xe7, 0xc6, 0x04, 0x03, 0x00, 0xf3, 0x0f,
   0x6f, 0x45, 0x50, 0xf3, 0x0f, 0x6f, 0x4d, 0x60, 0xf3, 0x0f, 0x6f, 0x55, 0x70, 0x0f, 0x11, 0x45,
   0x20, 0x0f, 0x11, 0x4d, 0x30, 0x0f, 0x11, 0x55, 0x40, 0xe8, 0x52, 0xf5, 0xff, 0xff, 0xf3, 0x0f,
   0x6f, 0x1c, 0x24, 0x8b, 0x45, 0x34, 0x0f, 0x11, 0x5d, 0x50, 0xf3, 0x0f, 0x6f, 0x64, 0x24, 0x10,
   0x89, 0x05, 0xca, 0xb3, 0x02, 0x00, 0x48, 0x89, 0xd8, 0x0f, 0x11, 0x65, 0x60, 0xf3, 0x0f, 0x6f,
   0x6c, 0x24, 0x20, 0x0f, 0x11, 0x6d, 0x70, 0x48, 0x83, 0xc4, 0x30, 0x5b, 0x5d, 0x41, 0x5c, 0x41,
   0x5d, 0x41, 0x5e, 0xc3]

/-- The keyword table's words (`keywords`, `0x418e80`). -/
def kwL : List (BitVec 64) :=
  [0x418082, 0x41817e, 0x418182, 0x41811d, 0x418188, 0x41818f, 0x418192, 0x418197, 0x4181aa,
   0x4181ae, 0x4181c7, 0x4180ea, 0x4180ef, 0x4180f5, 0x4180fa, 0]

def kwW (i : Nat) : BitVec 64 := kwL.getD i 0

theorem kw_words : ∀ i < 16, RoHas (0x418e80#64 + BitVec.ofNat 64 (8 * i)) (bytesOf 8 (kwW i)) := by
  decide +kernel

theorem kw_strs : ∀ i < 15, kwW i ≠ 0 ∧ RoHas (kwW i) (kw i ++ [0]) ∧ 0 ∉ kw i := by
  decide +kernel

theorem kw_end : kwW 15 = 0 := by decide

theorem kw_len : ∀ i < 15, (kw i).length < 16 := by decide

def eiAx : List Byte := cMsg "expected identifier but got '"
/-- The format at `0x4186b0`: `"expected identifier but got '%.*s'"`. -/
def eiFx : List Byte := eiAx ++ 37 :: 46 :: 42 :: 115 :: [39]

theorem eiFx_ro : RoHas 0x4186b0#64 (eiFx ++ [0]) := by decide +kernel

theorem eiFx_fmt (n b : BitVec 64) (args : List (BitVec 64)) (t : List Byte) (hb : b ≠ 0)
    (h0' : 0 ∉ t) (ht : t.length < 2 ^ 32) :
    ∃ mr, FmtS eiFx (n :: b :: args) [StrR.mk b .discard rwPerm t] mr ∧ mr < 2 ^ 64 := by
  have h := FmtS.lits eiAx (by decide) <|
    FmtS.dPS (t := 46 :: 42 :: 115 :: [39]) (n := n) (args := args) (s := StrR.mk b .discard rwPerm t)
      (r := [39]) rfl hb rfl rfl h0' <| FmtS.lit _ _ _ _ _ (by decide) (FmtS.nil _)
  refine ⟨_, h, ?_⟩
  simp [eiAx, cMsg]; omega

/-- The `va_list` view of `expect_ident`'s two arguments (RSI, RDX). -/
theorem ei_vaF {R : List (BitVec 64)} {n b : BitVec 64} (h1 : R.getD 1 0 = n)
    (h2 : R.getD 2 0 = b) : VaF R [] eiFx ⟨8, 48, 0⟩ [n, b] := by
  rw [show eiFx = eiAx ++ 37 :: [46, 42, 115, 39] by simp [eiFx]]
  refine lx_vaF_lits _ (by decide) (VaF.dir _ _ ⟨24, 48, 0⟩ _ ?_ ?_ (by decide) ?_)
  · simp [vaTake, vaNext, dirCls, parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt,
      Dir.nargs]
    exact ⟨by simpa using h1, by simpa using h2⟩
  · simp [parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
  · exact VaF.lit _ _ _ _ (by decide) (VaF.nil _ _)

variable [G : EngineGS]

theorem ei_code : textCode ⊢ codeAt 0x401e20#64 eiCode := textCode_code (by decide +kernel)

omit G in
theorem ei_sx64 {L : Nat} (h : L + 1 < 2 ^ 31) :
    BitVec.signExtend 64 ((BitVec.ofNat 64 L + 1#64).setWidth 32) = BitVec.ofNat 64 (L + 1) := by
  rw [show (BitVec.ofNat 64 L + 1#64).setWidth 32 = BitVec.ofNat 32 (L + 1) by
    apply BitVec.eq_of_toNat_eq; simp]
  exact ei_sx (by omega)

/-- The registers `expect_ident` keeps after its prologue, relative to the entry registers `G0`:
RSP lowered by 88, RBP = `c`, R12 = R13 = the length `L` of `cur`, R15 untouched. -/
structure EI (G0 : Vector (BitVec 64) 16) (L : Nat) (G : Vector (BitVec 64) 16) : Prop where
  h4 : G[4]! = G0[4]! - 88
  h5 : G[5]! = G0[7]!
  h12 : G[12]! = BitVec.ofNat 64 L
  h13 : G[13]! = BitVec.ofNat 64 L
  h15 : G[15]! = G0[15]!

theorem EI.set {G0 G : Vector (BitVec 64) 16} {L i : Nat} {v : BitVec 64} (h : EI G0 L G)
    (hi : i ∈ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 14] := by decide) : EI G0 L (G.set! i v) := by
  simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
  constructor <;>
  · rw [vector_set!_getElem!_ne _ _ _ _ (by omega)]
    first | exact h.h4 | exact h.h5 | exact h.h12 | exact h.h13 | exact h.h15

set_option hygiene false in
/-- Prove `EI G0 L (f .GPR)` from `hgpr` and `hP` after steps writing other registers. -/
macro "einv" hP:term : tactic => `(tactic| (
  rw [hgpr]; repeat (first | refine EI.set ?_ | exact $hP)))

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte}
  {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- A token's start and length words. -/
theorem tk_sl {a : Addr} {t : Tok} : tokAtX a src bs t ⊢
    ⌜t.off + t.len ≤ bs.length⌝ ∗ ptsN (a + 8#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 t.off) ∗
      ptsN (a + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t.len) ∗
      (ptsN (a + 8#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 t.off) -∗
        ptsN (a + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t.len) -∗ tokAtX a src bs t) := by
  iintro H
  ihave ⟨%hb, K, P1, X, N, L, M, S, Q, P2, #D⟩ := tokAtX_eq.1 $$ H
  isplitr; · ipureintro; exact hb.1
  isplitl [X]; · iexact X
  isplitl [N]; · iexact N
  iintro X N
  iapply tokAtX_eq.2
  isplitr; · ipureintro; exact hb
  iframe K P1 X N L M S Q P2
  iexact D

/-- The rest of the token state: the lexer and `next`. -/
abbrev eiRest (c src : Addr) (bs : List Byte) : IP :=
  iprop(∃ o ln t2, lxAt c src bs o ln ∗ tokAtX (c + 80#64) src bs t2)

/-- What `expect_ident` gives back on return. -/
abbrev eiQ (fa src : Addr) (bs : List Byte) (G0 : Vector (BitVec 64) 16) (f' : Regs) : IP :=
  iprop(∃ nm : List Byte, ⌜nm.length ≤ bs.length ∧ (f' .GPR)[0]! ≠ 0⌝ ∗
    cstrQ (f' .GPR)[0]! .discard rwPerm nm ∗ slots (G0[4]! - 1984) 248 ∗ rtWorld ∗ cpVarsF fa ∗
    cTkX G0[7]! src bs)

/-- `expect_ident`'s frame: the five saved registers, the scratch token, the callees' stack, the
return address and the continuation. -/
abbrev eiFr (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (fa src : Addr)
    (bs : List Byte) (G0 : Vector (BitVec 64) 16) : IP :=
  iprop(bytesAt (G0[4]! - 40) rwPerm (bytesOf 8 G0[3]!) ∗ bytesAt (G0[4]! - 32) rwPerm (bytesOf 8 G0[5]!) ∗
    bytesAt (G0[4]! - 24) rwPerm (bytesOf 8 G0[12]!) ∗ bytesAt (G0[4]! - 16) rwPerm (bytesOf 8 G0[13]!) ∗
    bytesAt (G0[4]! - 8) rwPerm (bytesOf 8 G0[14]!) ∗ slots (G0[4]! - 88) 6 ∗
    slots (G0[4]! - 1984) 237 ∗ bytesQ G0[4]! dq' pm' (qword ra) ∗
    retK E Φ G0[4]! ra dq' pm' G0 (eiQ fa src bs G0))

/-- `expect_ident`'s body from the registers `f`, with `cur = t`. -/
abbrev eiBody (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (pm : Perm)
    (fa : Addr) (fn : List Byte) (src : Addr) (bs : List Byte) (G0 : Vector (BitVec 64) 16)
    (f : Regs) (t : Tok) : IP :=
  iprop(codeAt 0x401e20#64 eiCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
    eiFr E Φ ra dq' pm' fa src bs G0 -∗ rtWorld -∗ cpVarsF fa -∗ eiRest G0[7]! src bs -∗
    tokAtX (G0[7]! + 32#64) src bs t -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

theorem ei_fr_open : eiFr E Φ ra dq' pm' fa src bs G0 ⊢ slots (G0[4]! - 1984) 237 ∗
    (slots (G0[4]! - 1984) 237 -∗ eiFr E Φ ra dq' pm' fa src bs G0) := by
  iintro ⟨H3, H5, H12, H13, H14, H6, Hs, Hr, K⟩
  iframe Hs
  iintro Hs
  unfold eiFr
  iframe H3 H5 H12 H13 H14 H6 Hs Hr K

variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x401e7c`: `syntax_error(eiFx, cur.len, cur.start)`. -/
theorem ei_err (hal : G0[4]!.toNat % 16 = 8) (hsl : 1992 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {t : Tok} {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x401e7c#64) (h4 : (f .GPR)[4]! = G0[4]! - 88) (h5 : (f .GPR)[5]! = G0[7]!) :
    ⊢ codeAt 0x401e20#64 eiCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ slots (G0[4]! - 1984) 237 -∗ rtWorld -∗ cpVarsF fa -∗
      tokAtX (G0[7]! + 32#64) src bs t -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hsrc Hs HW HV T
  ihave #HR := cCtx_rt $$ HC
  unfold rtCtx
  icases HR with ⟨%hpm, #Ht, #Hro, -⟩
  ihave #Hfm := lx_ro eiFx_ro $$ HC
  generalize hG : f .GPR = Gr at *
  ihave ⟨%hb, X1, N1, -⟩ := tk_sl $$ T
  have q40 : G0[7]! + 32#64 + 8#64 = G0[7]! + 40#64 := by bv_omega
  have q48 : G0[7]! + 32#64 + 16#64 = G0[7]! + 48#64 := by bv_omega
  rw [q40, ptsN_eq_bytes 8 (G0[7]! + 40#64), q48, ptsN_eq_bytes 4 (G0[7]! + 48#64)]
  xstep Hc with X1 (v := src + BitVec.ofNat 64 t.off)
  all_goals try rw [h5]
  all_goals try (pside)
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp))
  xstep Hc with N1 (v := BitVec.ofNat 32 t.len)
  all_goals try rw [h5]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  xstep Hc
  xstep Hc
  ihave ⟨Hs, Hr⟩ := (slots_split (b := G0[4]! - 96) 236 1 (by bv_omega)).1 $$ Hs
  ihave ⟨-, Hs⟩ := (slots_split (b := G0[4]! - 1888) 12 224 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w3, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w3]
  have hs : (f .GPR)[4]! = G0[4]! - 88 := by kept h4
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x401e8f#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (subst hra1; pside hs)
  have c4 : (f .GPR)[4]! = G0[4]! - 96 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
  have c7 : (f .GPR)[7]! = 0x4186b0#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have c2 : (f .GPR)[2]! = src + BitVec.ofNat 64 t.off := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  ihave #Hd := cstr_dropQ t.off (by omega) $$ Hsrc
  iunfold cstrQ at Hd
  icases Hd with ⟨%h0d, #Hd⟩
  have M := syntax_error_spec (E := E) (Φ := Φ) (pm := pm) (pf := pm) (dqf := .discard)
    (fs := eiFx) (args := [(f .GPR)[6]!, (f .GPR)[2]!])
    (ss := [StrR.mk (f .GPR)[2]! .discard rwPerm (bs.drop t.off)])
    (fa := fa) (fn := fn) hcfg hrip (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) hpm
    (by decide +kernel) (by decide)
    (fun R hR => ei_vaF (hR.2.1 1 (by decide) (by decide)) (hR.2.1 2 (by decide) (by decide)))
    (eiFx_fmt _ _ [] _ (by rw [c2]; exact src_off_ne hsrc (by omega)) h0d (by simp; omega))
  rw [c4, c7, c2] at M
  ihave Hs := slots_mv (b := G0[4]! - 96 - 1792) (by bv_omega) $$ Hs
  iapply M $$ HC HV Hs HW Hfm [] HΦ
  simp only [strsAt]
  isplitl []; · iexact Hd
  iempintro

variable [SafeJIT.Holds SafeJIT.X86.Sep.strncmp_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt]

/-- The next table word, at `0x401e50` with R14 = `&keywords[j]`. -/
def eiNxAt (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (pm : Perm)
    (fa : Addr) (fn : List Byte) (src : Addr) (bs : List Byte) (G0 : Vector (BitVec 64) 16)
    (t : Tok) (j : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x401e50#64 → EI G0 t.len (f .GPR) →
    (f .GPR)[14]! = 0x418e80#64 + BitVec.ofNat 64 (8 * j) →
    ⊢ eiBody E Φ ra dq' pm' pm fa fn src bs G0 f t

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x401e64`: compare `cur` with the keyword `ps` at RBX (length in RAX); a match is a syntax
error, anything else goes on with the next word. -/
theorem ei_hd (hal : G0[4]!.toNat % 16 = 8) (hsl : 1992 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {t : Tok} {i : Nat} {pw : Addr}
    {ps : List Byte} (hro : RoHas pw (ps ++ [0])) (hp0 : 0 ∉ ps)
    (hnext : eiNxAt E Φ ra dq' pm' pm fa fn src bs G0 t (i + 1)) {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x401e64#64) (hP : EI G0 t.len (f .GPR)) (h3 : (f .GPR)[3]! = pw)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 ps.length)
    (h14 : (f .GPR)[14]! = 0x418e80#64 + BitVec.ofNat 64 (8 * (i + 1))) :
    ⊢ eiBody E Φ ra dq' pm' pm fa fn src bs G0 f t := by
  iintro #Hc #HC #HΦ #Hsrc HF HW HV HR T
  ihave #Hps := lx_ro (pm := pm) (fa := fa) (fn := fn) hro $$ HC
  ihave Hpm := lx_pm' $$ HC
  icases Hpm with %hpm
  ihave #Ht := lx_text' $$ HC
  have h4 := hP.h4
  have h5 := hP.h5
  have h12 := hP.h12
  have h13 := hP.h13
  have h15 := hP.h15
  generalize hG : f .GPR = Gr at *
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (hnext f hcfg hrip (by einv hP) (by kept h14)) $$ Hc HC HΦ Hsrc HF HW HV HR T
  ihave ⟨%hb, X1, N1, T⟩ := tk_sl $$ T
  have q40 : G0[7]! + 32#64 + 8#64 = G0[7]! + 40#64 := by bv_omega
  rw [q40, ptsN_eq_bytes 8 (G0[7]! + 40#64)]
  have c5 : (f .GPR)[5]! = G0[7]! := by kept h5
  xstep Hc with X1 (v := src + BitVec.ofNat 64 t.off)
  all_goals try (first | rw [h5] | rw [c5])
  all_goals try (pside)
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp))
  xstep Hc
  xstep Hc
  ihave ⟨Hs, HF⟩ := ei_fr_open $$ HF
  ihave ⟨Hs, Hr⟩ := (slots_split (b := G0[4]! - 96) 236 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w3, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w3]
  have hs : (f .GPR)[4]! = G0[4]! - 88 := by kept h4
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x401e78#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (subst hra1; pside hs)
  rw [bytesOf_qword ra1]
  have c4 : (f .GPR)[4]! = G0[4]! - 96 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
  have c7 : (f .GPR)[7]! = src + BitVec.ofNat 64 t.off := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have c6 : (f .GPR)[6]! = pw := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3]
  have c2 : (f .GPR)[2]!.toNat = t.len := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h13]
    simp; omega
  ihave #Hd := cstr_dropQ t.off (by omega) $$ Hsrc
  iunfold cstrQ at Hd
  icases Hd with ⟨%h0a, #Hd⟩
  have M := strncmp_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (dqa := .discard) (dqb := .discard) (pa := rwPerm) (pb := pm) (sa := bs.drop t.off) (sb := ps)
    (n := t.len) hcfg hrip h0a hp0 c2 rfl hpm rfl
  rw [c4, c6, c7] at M
  iapply M $$ Ht Hd Hps Hr
  iintro %f2 %⟨hcfg2, hrip2, r0, r1, r8, hg2, -⟩ - - Hr
  rw [hra1] at hrip2
  clear M hra1
  have hk : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 8 → j ≠ 4 → j < 16 → (f2 .GPR)[j]! = (f .GPR)[j]! := by
    intro j a b c d e; rw [hg2]
    simp (disch := omega) only [vector_set!_getElem!_ne]
  have g4 : (f2 .GPR)[4]! = G0[4]! - 88 := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  have hP2 : EI G0 t.len (f2 .GPR) := by
    refine ⟨g4, ?_, ?_, ?_, ?_⟩ <;>
      rw [hk _ (by decide) (by decide) (by decide) (by decide) (by decide)] <;> kept (by assumption)
  have g14 : (f2 .GPR)[14]! = 0x418e80#64 + BitVec.ofNat 64 (8 * (i + 1)) := by
    rw [hk _ (by decide) (by decide) (by decide) (by decide) (by decide)]; kept h14
  clear hk hg2
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  rw [← q40]
  ihave T := T $$ X1 N1
  ihave Hr := p_slot_of_qword $$ Hr
  ihave Hs := slots_cat 236 1 (by bv_omega) $$ Hs Hr
  split at hrip
  · ihave HF := HF $$ Hs
    iapply (hnext f2 hcfg hrip (by einv hP2) (by kept g14)) $$ Hc HC HΦ Hsrc HF HW HV HR T
  iapply (ei_err hal hsl hbs hsrc hcfg hrip (by kept hP2.h4) (by kept hP2.h5)) $$ Hc HC HΦ Hsrc Hs HW HV T

/-- The copy-and-advance tail at `0x401e90`. -/
def eiOkAt (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (pm : Perm)
    (fa : Addr) (fn : List Byte) (src : Addr) (bs : List Byte) (G0 : Vector (BitVec 64) 16)
    (t : Tok) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x401e90#64 → EI G0 t.len (f .GPR) →
    ⊢ eiBody E Φ ra dq' pm' pm fa fn src bs G0 f t

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem ei_nx' {t : Tok} {j : Nat} {pw : Addr} {ps : List Byte}
    (hw : RoHas (0x418e80#64 + BitVec.ofNat 64 (8 * j)) (bytesOf 8 pw))
    (hok : pw = 0 → eiOkAt E Φ ra dq' pm' pm fa fn src bs G0 t)
    (hcase : pw ≠ 0 → RoHas pw (ps ++ [0]) ∧ 0 ∉ ps ∧
      ∀ f : Regs, Cfg f → f .RIP = 0x401e64#64 → EI G0 t.len (f .GPR) → (f .GPR)[3]! = pw →
        (f .GPR)[0]! = BitVec.ofNat 64 ps.length →
        (f .GPR)[14]! = 0x418e80#64 + BitVec.ofNat 64 (8 * (j + 1)) →
        ⊢ eiBody E Φ ra dq' pm' pm fa fn src bs G0 f t) :
    eiNxAt E Φ ra dq' pm' pm fa fn src bs G0 t j := by
  intro f hcfg hrip hP h14
  iintro #Hc #HC #HΦ #Hsrc HF HW HV HR T
  ihave #Hw := lx_ro (pm := pm) (fa := fa) (fn := fn) hw $$ HC
  ihave Hpm := lx_pm' $$ HC
  icases Hpm with %hpm
  ihave #Ht := lx_text' $$ HC
  have h4 := hP.h4
  generalize hG : f .GPR = Gr at *
  rw [bytesOf_qword pw]
  xstep Hc with Hw (v := pw)
  all_goals try exact canonical_at (user_canonical0 (by simp [qword]) huser) h14
  all_goals try exact load_at h14 (hdat.load8 hfit)
  all_goals try exact readable_at (hdat.readable8 hfit hpm) h14
  xstep Hc
  have e1 := hgpr
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hc
    have hz : pw = 0 := by
      revert hc; bv_decide
    iapply (hok hz f hcfg hrip (by einv hP)) $$ Hc HC HΦ Hsrc HF HW HV HR T
  rename_i hc
  obtain ⟨hro, hp0, hcmp⟩ := hcase (by
    intro h; subst h; exact hc rfl)
  ihave #Hps := lx_ro (pm := pm) (fa := fa) (fn := fn) hro $$ HC
  ihave ⟨Hs, HF⟩ := ei_fr_open $$ HF
  ihave ⟨Hs, Hr⟩ := (slots_split (b := G0[4]! - 96) 236 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w3, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w3]
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x401e64#64 := ⟨_, rfl⟩
  have hs : (f .GPR)[4]! = G0[4]! - 88 := by kept h4
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (subst hra1; pside hs)
  rw [bytesOf_qword ra1]
  have c4 : (f .GPR)[4]! = G0[4]! - 96 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
  have c7 : (f .GPR)[7]! = pw := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have c5 : (f .GPR)[5]! = G0[7]! := by kept hP.h5
  have c12 : (f .GPR)[12]! = BitVec.ofNat 64 t.len := by kept hP.h12
  have c13 : (f .GPR)[13]! = BitVec.ofNat 64 t.len := by kept hP.h13
  have c15 : (f .GPR)[15]! = G0[15]! := by kept hP.h15
  have c3 : (f .GPR)[3]! = pw := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have c14 : (f .GPR)[14]! = 0x418e80#64 + BitVec.ofNat 64 (8 * (j + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h14, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
  have M := strlen_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (dq := .discard) (pm := pm) (s := ps) hcfg hrip hp0 hpm rfl
  rw [c4, c7] at M
  iapply M $$ Ht Hps Hr
  iintro %f2 %⟨hcfg2, hrip2, hg2⟩ - Hr
  rw [hra1] at hrip2
  clear M hra1
  ihave Hr := p_slot_of_qword $$ Hr
  ihave Hs := slots_cat 236 1 (by bv_omega) $$ Hs Hr
  ihave HF := HF $$ Hs
  iapply (hcmp f2 hcfg2 hrip2 ?_ ?_ ?_ ?_) $$ Hc HC HΦ Hsrc HF HW HV HR T
  · rw [hg2]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    · bv_omega
    all_goals first | exact c5 | exact c12 | exact c13 | exact c15
  · rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, c3]
  · rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  · rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, c14]

theorem ei_nx (hal : G0[4]!.toNat % 16 = 8) (hsl : 1992 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {t : Tok}
    (hok : eiOkAt E Φ ra dq' pm' pm fa fn src bs G0 t) :
    ∀ k j, j + k = 15 → 1 ≤ j → eiNxAt E Φ ra dq' pm' pm fa fn src bs G0 t j := by
  intro k
  induction k with
  | zero =>
    intro j hj _
    obtain rfl : j = 15 := by omega
    exact ei_nx' (ps := []) (kw_words 15 (by decide)) (fun _ => hok)
      (fun h => absurd kw_end h)
  | succ k ih =>
    intro j hj h1
    obtain ⟨hn, hro, hp0⟩ := kw_strs j (by omega)
    exact ei_nx' (ps := kw j) (kw_words j (by omega)) (fun h => absurd h hn)
      (fun _ => ⟨hro, hp0, fun f hcfg hrip hP h3 h0 h14 =>
        ei_hd hal hsl hbs hsrc hro hp0 (ih (j + 1) (by omega) (by omega)) hcfg hrip hP h3 h0 h14⟩)

variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
/-- `0x401ebe`: `expect_ident`'s advance (`cur = next; next = lex(c)`) and return the name. -/
theorem ei_adv (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hsl : 1992 ≤ G0[4]!.toNat)
    (hbs : bs.length ≤ 2 ^ 30) {t1 : Tok} {buf : Addr} {nm : List Byte} (hnm : nm.length ≤ bs.length)
    (hbuf : buf ≠ 0) {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x401ebe#64) (h4 : (f .GPR)[4]! = G0[4]! - 88) (h3 : (f .GPR)[3]! = buf)
    (h5 : (f .GPR)[5]! = G0[7]!) (h6 : (f .GPR)[6]! = G0[7]!) (h7 : (f .GPR)[7]! = G0[4]! - 88)
    (h15 : (f .GPR)[15]! = G0[15]!) :
    ⊢ codeAt 0x401e20#64 eiCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      □ cstrQ buf .discard rwPerm nm -∗
      eiFr E Φ ra dq' pm' fa src bs G0 -∗ rtWorld -∗ cpVarsF fa -∗ eiRest G0[7]! src bs -∗
      tokAtX (G0[7]! + 32#64) src bs t1 -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hsrc #Hnm HF HW HV HR T1
  icases HF with ⟨H3, H5, H12, H13, H14, Htmp, Hs, Hra, K⟩
  icases HR with ⟨%o, %ln, %t2, HL, T2⟩
  generalize hG : f .GPR = Gr at *
  ihave ⟨%L2, %hL2, B2, W2⟩ := tkX_open $$ T2
  ihave ⟨%v0, %v1, %v2, %hv, C0, C1, C2⟩ := blk_open hL2 $$ B2
  ihave ⟨%L1, %hL1, B1, -⟩ := tkX_open $$ T1
  ihave ⟨%u0, %u1, %u2, -, D0, D1, D2⟩ := blk_open hL1 $$ B1
  xstep Hc with C0 (v := v0)
  all_goals try qside h5
  xstep Hc with C1 (v := v1)
  all_goals try qside h5
  xstep Hc with C2 (v := v2)
  all_goals try qside h5
  have hz : ∀ i, i < 3 → (f .ZMM)[i]!.extractLsb' 0 128 = [v0, v1, v2][i]! := by
    intro i hi; rw [hzmm]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, tk_setXmm_lo] <;> rfl
  have hz0 := hz 0 (by decide); have hz1 := hz 1 (by decide); have hz2 := hz 2 (by decide)
  clear hz hzmm
  xstep Hc with D0 writes (bytesOf 16 v0)
  all_goals try (erw [hz0])
  all_goals try qside h5
  xstep Hc with D1 writes (bytesOf 16 v1)
  all_goals try (erw [hz1])
  all_goals try qside h5
  xstep Hc with D2 writes (bytesOf 16 v2)
  all_goals try (erw [hz2])
  all_goals try qside h5
  ihave B := blk_close $$ [D0 D1 D2]
  · isplitl [D0]; iexact D0; isplitl [D1]; iexact D1; iexact D2
  rw [← hv]
  ispecialize W2 $$ %(G0[7]! + 32#64) B
  ihave ⟨Hs, Hr⟩ := (slots_split (b := G0[4]! - 96) 236 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w3, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  ihave Htw := (slots_tokW _).1 $$ Htmp
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w3]
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x401ede#64 := ⟨_, rfl⟩
  have hs : (f .GPR)[4]! = G0[4]! - 88 := by kept h4
  xstep Hc with Hr writes (bytesOf 8 ra3)
  all_goals try (subst hra3; pside hs)
  rw [bytesOf_qword ra3]
  have c4 : (f .GPR)[4]! = G0[4]! - 96 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
  have c7 : (f .GPR)[7]! = G0[4]! - 88 := by kept h7
  have c6 : (f .GPR)[6]! = G0[7]! := by kept h6
  have M := lex_spec (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (src := src) (bs := bs) (o := o) (ln := ln) hcfg hrip rfl
    (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) hbs
  rw [c4, c7, c6] at M
  ihave Hs := slots_mv (b := G0[4]! - 96 - 1888) (by bv_omega) $$ Hs
  iapply M $$ HC HΦ Hsrc Hs Htw HV HW HL Hr
  iintro %f2 %⟨hcfg2, hrip2, hsp2, hcs2⟩ ⟨%h0, Hs, HV, HW, %o', %ln', %tk, HL, HT⟩ Hr
  rw [hra3] at hrip2
  clear M hra3
  have g4 : (f2 .GPR)[4]! = G0[4]! - 88 := by rw [hsp2]; bv_omega
  have gk : (f2 .GPR)[3]! = buf ∧ (f2 .GPR)[5]! = G0[7]! ∧ (f2 .GPR)[15]! = G0[15]! := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [hcs2 _ (by decide)] <;> kept (by assumption)
  clear hcs2 hgpr hsp2
  generalize hG2 : f2 .GPR = G2 at *
  ihave ⟨%L3, %hL3, B3, W3⟩ := tkX_open $$ HT
  ihave ⟨%u0, %u1, %u2, %hu, E0, E1, E2⟩ := blk_open hL3 $$ B3
  ihave ⟨%hb2, K2, P2, X2, N2, L2, M2, S2, Q2, P22, #D2⟩ := tokAtX_eq.1 $$ W2
  have q52 : G0[7]! + 32#64 + 20#64 = G0[7]! + 52#64 := by bv_omega
  rw [q52, ptsN_eq_bytes 4 (G0[7]! + 52#64)]
  have g5 := gk.2.1
  xstep Hc with E0 (v := u0)
  all_goals try qside g4
  xstep Hc with L2 (v := t2.line)
  all_goals try rw [g5]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  have hz3 : (f2 .ZMM)[3]!.extractLsb' 0 128 = u0 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, tk_setXmm_lo]
  xstep Hc with C0 writes (bytesOf 16 u0)
  all_goals try (erw [hz3])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g5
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
  xstep Hc
  have hz4 : (f2 .ZMM)[4]!.extractLsb' 0 128 = u1 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, tk_setXmm_lo]
  xstep Hc with C1 writes (bytesOf 16 u1)
  all_goals try (erw [hz4])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g5
  xstep Hc with E2 (v := u2)
  all_goals try qside g4
  xstep Hc with C2 writes (bytesOf 16 u2)
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g5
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
  ihave Hs := slots_mv (b := G0[4]! - 1984) (by bv_omega) $$ Hs
  ihave Hs := slots_cat 236 1 (by bv_omega) $$ Hs Hr
  ihave Hs := slots_cat 237 6 (by bv_omega) $$ Hs Hs6
  have g4' : G2[4]! = G0[4]! - 88 := g4
  xstep Hc
  xstep Hc with H3 (v := G0[3]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4')
  xstep Hc with H5 (v := G0[5]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4')
  xstep Hc with H12 (v := G0[12]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4')
  xstep Hc with H13 (v := G0[13]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4')
  xstep Hc with H14 (v := G0[14]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4')
  xstep Hc with Hra (v := ra)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4')
  rw [bytesOf_qword G0[3]!, bytesOf_qword G0[5]!, bytesOf_qword G0[12]!, bytesOf_qword G0[13]!,
    bytesOf_qword G0[14]!]
  ihave H3 := p_slot_of_qword $$ H3
  ihave H5 := p_slot_of_qword $$ H5
  ihave H12 := p_slot_of_qword $$ H12
  ihave H13 := p_slot_of_qword $$ H13
  ihave H14 := p_slot_of_qword $$ H14
  ihave Hs := slots_cat 243 1 (by bv_omega) $$ Hs H3
  ihave Hs := slots_cat 244 1 (by bv_omega) $$ Hs H5
  ihave Hs := slots_cat 245 1 (by bv_omega) $$ Hs H12
  ihave Hs := slots_cat 246 1 (by bv_omega) $$ Hs H13
  ihave Hs := slots_cat 247 1 (by bv_omega) $$ Hs H14
  have r0 : (f2 .GPR)[0]! = buf := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, gk.1]
  iapply K $$ %f2 %⟨hcfg, hrip, ?_, ?_⟩ [Hs HW HV HT] Hra
  · rw [hgpr, vector_set!_getElem!_self _ _ _ (by decide), g4']; bv_omega
  · simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]
    rintro i (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, gk.2.2]
  · iexists nm
    rw [r0]
    isplitr; · ipureintro; exact ⟨hnm, hbuf⟩
    iframe Hnm Hs HW HV; iexact HT

end

end SafeJIT.X86.Sep
