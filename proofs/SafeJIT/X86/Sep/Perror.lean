/-
`perror` in separation logic.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.Perror
import SafeJIT.X86.Sep.Intf.Stdio
import SafeJIT.X86.Sep.Lemmas
import SafeJIT.X86.Bridges

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `perror`, `0x40abd0`–`0x40acb2`. -/
def perrCode : List Byte :=
  [0x55, 0x53, 0x48, 0x83, 0xec, 0x08, 0x8b, 0x2d, 0xa8, 0xd6, 0x03, 0x00, 0x48, 0x85, 0xff, 0x74,
   0x0c, 0x80, 0x3f, 0x00, 0x48, 0x89, 0xfb, 0x0f, 0x85, 0x93, 0x00, 0x00, 0x00, 0x8d, 0x45, 0xfe,
   0x83, 0xf8, 0x26, 0x77, 0x5b, 0x48, 0x8b, 0x1c, 0xc5, 0x60, 0x96, 0x41, 0x00, 0x48, 0x85, 0xdb,
   0x74, 0x4e, 0x48, 0x89, 0xdf, 0xe8, 0xb6, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x3d, 0x6f, 0x75, 0x01,
   0x00, 0x48, 0x89, 0xde, 0x48, 0x89, 0xc2, 0xe8, 0x34, 0xf8, 0xff, 0xff, 0xba, 0x01, 0x00, 0x00,
   0x00, 0xbe, 0x98, 0x83, 0x41, 0x00, 0x48, 0x8b, 0x3d, 0x53, 0x75, 0x01, 0x00, 0xe8, 0x1e, 0xf8,
   0xff, 0xff, 0x48, 0x8b, 0x3d, 0x47, 0x75, 0x01, 0x00, 0x8b, 0x47, 0x08, 0x85, 0xc0, 0x74, 0x33,
   0x48, 0x83, 0xc4, 0x08, 0x5b, 0x5d, 0xe9, 0x85, 0xf7, 0xff, 0xff, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x48, 0x8b, 0x3d, 0x29, 0x75, 0x01, 0x00, 0x89, 0xea, 0xbe, 0x2b, 0x85, 0x41, 0x00, 0x31, 0xc0,
   0xe8, 0x0b, 0xf9, 0xff, 0xff, 0x48, 0x8b, 0x3d, 0x14, 0x75, 0x01, 0x00, 0x8b, 0x47, 0x08, 0x85,
   0xc0, 0x75, 0xcd, 0x48, 0x83, 0xc4, 0x08, 0x5b, 0x5d, 0xc3, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0xe8, 0x3b, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x3d, 0xf4, 0x74, 0x01, 0x00, 0x48, 0x89, 0xde, 0x48,
   0x89, 0xc2, 0xe8, 0xb9, 0xf7, 0xff, 0xff, 0xba, 0x02, 0x00, 0x00, 0x00, 0xbe, 0x12, 0x80, 0x41,
   0x00, 0x48, 0x8b, 0x3d, 0xd8, 0x74, 0x01, 0x00, 0xe8, 0xa3, 0xf7, 0xff, 0xff, 0xe9, 0x3b, 0xff,
   0xff, 0xff]

theorem perr_load4 {μ : Mem} {a : Addr} {p : Perm} {w : BitVec 32} (h : Holds μ a p (bytesOf 4 w))
    (hw : a.toNat + (bytesOf 4 w).length < 2 ^ 64) : μ.load a 4 = some w := by
  have := h.load hw (n := 4) (off := 0) (by simp [bytesOf])
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.zero_add] at this
  refine this.trans (congrArg some ?_)
  simp [bytesOf, leBytes]
  bv_decide

/-- `"Unknown error %d\n"`. -/
abbrev unkFs : List Byte :=
  [85, 110, 107, 110, 111, 119, 110, 32, 101, 114, 114, 111, 114, 32, 37, 100, 10]

theorem perr_fmtS_lits {t : List Byte} {args : List (BitVec 64)} {ss : List StrR} {m : Nat} :
    ∀ l : List Byte, 37 ∉ l → FmtS t args ss m → FmtS (l ++ t) args ss (l.length + m)
  | [], _, h => by simpa using h
  | c :: l, hl, h => by
    rw [List.cons_append, List.length_cons, Nat.add_right_comm]
    exact FmtS.lit _ _ _ _ _ (fun e => hl (e ▸ List.mem_cons_self ..))
      (perr_fmtS_lits l (fun e => hl (List.mem_cons_of_mem _ e)) h)

theorem unk_fmtS (a : List (BitVec 64)) (h : 1 ≤ a.length) :
    ∃ mr, FmtS unkFs a [] mr ∧ mr ≤ 41 := by
  rw [show unkFs =
      [85, 110, 107, 110, 111, 119, 110, 32, 101, 114, 114, 111, 114, 32] ++ 37 :: [100, 10] from rfl,
    show ([] : List StrR) = [] ++ [] from rfl]
  have hd := FmtS.dir [100, 10] a [] [] 26 _ ?_ (FmtS.lit 10 [] _ [] 0 (by decide) (FmtS.nil _))
  · exact ⟨_, perr_fmtS_lits _ (by decide) hd, by decide⟩
  · simp [DirS, parseDir, pw, pflags, pnum, pprec, plen, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA,
      Dir.nargs, intMax, h]

theorem VaF.lits {R O : List (BitVec 64)} {t : List Byte} {c : VaCur} {args : List (BitVec 64)} :
    ∀ l : List Byte, 37 ∉ l → VaF R O t c args → VaF R O (l ++ t) c args
  | [], _, h => h
  | _ :: l, hl, h => VaF.lit _ _ _ _ (fun e => hl (e ▸ List.mem_cons_self ..))
      (VaF.lits l (fun e => hl (List.mem_cons_of_mem _ e)) h)

theorem unk_vaF {R : List (BitVec 64)} {a : BitVec 64} (h : R.getD 2 0 = a) :
    VaF R [] unkFs ⟨16, 48, 0⟩ [a] := by
  rw [show unkFs =
      [85, 110, 107, 110, 111, 119, 110, 32, 101, 114, 114, 111, 114, 32] ++ 37 :: [100, 10] from rfl]
  refine VaF.lits _ (by decide) (VaF.dir _ _ ⟨24, 48, 0⟩ _ ?_ ?_ (by decide) ?_)
  · simp [vaTake, vaNext, dirCls, parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
    simpa using h
  · simp [parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
  · exact VaF.lit _ _ _ _ (by decide) (VaF.nil _ _)

/-- The NUL-terminated string at offset `i` of `L`. -/
def pStr (L : List Byte) (i : Nat) : List Byte := (L.drop i).takeWhile (· ≠ 0)

/-- `L` holds a C string at offset `i`. -/
def PStrOk (L : List Byte) (i : Nat) : Prop :=
  i + (pStr L i).length + 1 ≤ L.length ∧ (L.drop i).take ((pStr L i).length + 1) = pStr L i ++ [0] ∧
    0 ∉ pStr L i

instance (L : List Byte) (i : Nat) : Decidable (PStrOk L i) := by unfold PStrOk; infer_instance

/-- The `i`-th word of `CSWTCH.26`, as a number. -/
def tblN (i : Nat) : Nat := (wordOf ((perrTbl.drop (8 * i)).take 8)).toNat

set_option maxRecDepth 100000 in
/-- `CSWTCH.26`, indexed by `errno - 2`: `NULL` or a string of `perrA` or `perrB`. -/
theorem perr_tbl : ∀ i < 39, tblN i = 0 ∨
    (0x41852b ≤ tblN i ∧ PStrOk perrA (tblN i - 0x41852b) ∧ (pStr perrA (tblN i - 0x41852b)).length < 300) ∨
    (0x418bd0 ≤ tblN i ∧ PStrOk perrB (tblN i - 0x418bd0) ∧ (pStr perrB (tblN i - 0x418bd0)).length < 300) := by
  decide +kernel

theorem perr_ea (x : BitVec 32) :
    x.setWidth 64 <<< 3#2 + 4298336#64 = 0x419660#64 + BitVec.ofNat 64 (8 * x.toNat) := by
  have : BitVec.ofNat 64 (8 * x.toNat) = x.setWidth 64 * 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_setWidth]
    omega
  rw [this]; bv_decide

theorem perr_ea_can (x : BitVec 32) (hx : x ≤ 38#32) : Canonical (x.setWidth 64 <<< 3#2 + 4298336#64) := by
  unfold Canonical; bv_decide

variable [G : EngineGS]

set_option maxRecDepth 100000 in
theorem perr_cstr {L : List Byte} {a : Addr} {pm : Perm} {i : Nat} (h : PStrOk L i) :
    bytesQ a .discard pm L ⊢ cstrQ (a + BitVec.ofNat 64 i) .discard pm (pStr L i) := by
  obtain ⟨hl, he, h0⟩ := h
  iintro H
  ihave ⟨-, H⟩ := (bytesQ_split L i _).1 $$ H
  ihave ⟨H, -⟩ := (bytesQ_split (L.drop i) ((pStr L i).length + 1) _).1 $$ H
  rw [he, Nat.min_eq_left (by omega)]
  unfold cstrQ; isplitr; · ipureintro; exact h0
  iexact H

set_option maxRecDepth 100000 in
theorem perr_tblw {pm : Perm} (i : Nat) (hi : i < 39) :
    bytesQ 0x419660#64 .discard pm perrTbl ⊢ ∃ w : BitVec (8 * 8), ⌜w.toNat = tblN i⌝ ∗
      ptsN (0x419660#64 + BitVec.ofNat 64 (8 * i)) .discard pm 8 w := by
  have hB : perrTbl.length = 312 := rfl
  iintro H
  ihave ⟨-, Hw, -⟩ := (bytes_word perrTbl (8 * i) 8 _ (by omega)).1 $$ H
  iexists ((wordOf ((perrTbl.drop (8 * i)).take 8)).cast (by simp; omega))
  isplitr
  · ipureintro; simp [tblN]
  iexact Hw

theorem perr_addr {w : BitVec 64} {n b : Nat} (hw : w.toNat = n) (hb : b ≤ n) :
    w = BitVec.ofNat 64 b + BitVec.ofNat 64 (n - b) := by
  subst hw
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have := w.isLt
  omega

theorem perr_str_gen {pm : Perm} {L : List Byte} {a w : Addr} {k : Nat} (hok : PStrOk L k)
    (hl : (pStr L k).length < 300) (hwa : w = a + BitVec.ofNat 64 k) :
    bytesQ a .discard pm L ⊢ ∃ str, ⌜0 ∉ str ∧ str.length < 300⌝ ∗ bytesQ w .discard pm (str ++ [0]) := by
  subst hwa
  iintro HA
  ihave H := perr_cstr hok $$ HA
  iexists pStr L k
  unfold cstrQ; icases H with ⟨%h0, H⟩
  isplitr; · ipureintro; exact ⟨h0, hl⟩
  iexact H

/-- The message for a non-null `CSWTCH.26` entry. -/
theorem perr_str {pm : Perm} {i : Nat} (hi : i < 39) {w : BitVec 64} (hw : w.toNat = tblN i)
    (h0 : w ≠ 0) : perrRo pm ⊢ ∃ str, ⌜0 ∉ str ∧ str.length < 300⌝ ∗ bytesQ w .discard pm (str ++ [0]) := by
  rcases perr_tbl i hi with h | ⟨hb, hok, hl⟩ | ⟨hb, hok, hl⟩
  · exact absurd (BitVec.eq_of_toNat_eq (by rw [hw, h]; rfl)) h0
  · iintro ⟨HA, -, -, -, -⟩
    iapply (perr_str_gen hok hl (perr_addr hw hb)); iexact HA
  · iintro ⟨-, HB, -, -, -⟩
    iapply (perr_str_gen hok hl (perr_addr hw hb)); iexact HB

theorem perr_code : textCode ⊢ codeAt 0x40abd0#64 perrCode := textCode_code (by decide +kernel)

variable [SafeJIT.Holds SafeJIT.X86.Sep.flush_buf_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.fprintf_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.stdio_write_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt]

/-- `perror`'s continuation. -/
abbrev peK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (os : OS) (pe : Addr) (dqe dqs : DFrac) (ps : Perm) (s : List Byte) : IP :=
  retK E Φ sp ra dq' pm' Gr (fun _ => iprop(∃ os', ⌜SameFds os os'⌝ ∗
    slots (sp - 1600) 200 ∗ osIs os' ∗ (∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt pe fd u af pos) ∗
    pRest Gr[7]! pe dqe dqs ps s))

/-- `perror`'s stack (RSP = `sp - 24`): the free slots, its padding and the saved RBX, RBP. -/
abbrev peFr (sp : Addr) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(slots (sp - 1600) 196 ∗ word8 (sp - 32) ∗ word8 (sp - 24) ∗
    ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! ∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]!)

/-- `perror`'s registers between prologue and epilogue. -/
def PR (sp : Addr) (Gr : Vector (BitVec 64) 16) (G : Vector (BitVec 64) 16) : Prop :=
  G[4]! = sp - 24 ∧ ∀ i ∈ [12, 13, 14, 15], G[i]! = Gr[i]!

theorem peFr_close {sp : Addr} {Gr : Vector (BitVec 64) 16} (_hsl : 1608 ≤ sp.toNat) :
    peFr sp Gr ⊢ slots (sp - 1600) 200 := by
  iintro ⟨Hs, H0, H1, H2, H3⟩
  ihave H0 := slots_of_word $$ H0
  ihave H1 := slots_of_word $$ H1
  ihave H2 := slots_of_ptsN $$ H2
  ihave H3 := slots_of_ptsN $$ H3
  ihave Hs := slots_cat 196 1 (by bv_omega) $$ Hs H0
  ihave Hs := slots_cat 197 1 (by bv_omega) $$ Hs H1
  ihave Hs := slots_cat 198 1 (by bv_omega) $$ Hs H2
  ihave Hs := slots_cat 199 1 (by bv_omega) $$ Hs H3
  iexact Hs

/-- Unfold `fileAt` in a hypothesis. -/
theorem pe_fileAt_open {fp : Addr} {fd u af : BitVec 32} {pos : Nat} :
    fileAt fp fd u af pos ⊢ iprop(⌜fp.toNat % 8 = 0 ∧ fp.toNat + 4120 < 2 ^ 64 ∧ pos ≤ 4096⌝ ∗
      ptsN fp (.own 1) rwPerm 4 fd ∗ ptsN (fp + 4) (.own 1) rwPerm 4 u ∗
      ptsN (fp + 8) (.own 1) rwPerm 4 af ∗ word4 (fp + 12) ∗
      ptsN (fp + 16) (.own 1) rwPerm 8 (BitVec.ofNat 64 pos) ∗ anyBytes (fp + 24) 4096) := .rfl

/-- Fold `fileAt`. -/
theorem pe_fileAt_close {fp : Addr} {fd u af : BitVec 32} {pos : Nat} :
    iprop(⌜fp.toNat % 8 = 0 ∧ fp.toNat + 4120 < 2 ^ 64 ∧ pos ≤ 4096⌝ ∗
      ptsN fp (.own 1) rwPerm 4 fd ∗ ptsN (fp + 4) (.own 1) rwPerm 4 u ∗
      ptsN (fp + 8) (.own 1) rwPerm 4 af ∗ word4 (fp + 12) ∗
      ptsN (fp + 16) (.own 1) rwPerm 8 (BitVec.ofNat 64 pos) ∗ anyBytes (fp + 24) 4096) ⊢
    fileAt fp fd u af pos := .rfl

section pe
variable {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}
  {Gr : Vector (BitVec 64) 16} {os : OS} {pe : Addr} {dqe dqs : DFrac} {ps : Perm} {s : List Byte}

set_option maxHeartbeats 4000000 in
/-- `perror`'s epilogue and return (`0x40ac73`). -/
theorem perr_ret (hpr' : pm'.r = true) (hsl : 1608 ≤ sp.toNat) {os' : OS} (hs : SameFds os os')
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40ac73#64) (hp : PR sp Gr (f .GPR)) :
    ⊢ codeAt 0x40abd0#64 perrCode -∗ peFr sp Gr -∗ osIs os' -∗
      (∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt pe fd u af pos) -∗ pRest Gr[7]! pe dqe dqs ps s -∗
      bytesQ sp dq' pm' (qword ra) -∗ peK E Φ sp ra dq' pm' Gr os pe dqe dqs ps s -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨h4, hcs⟩ := hp
  generalize hG : f .GPR = G0 at *
  iintro #Hc ⟨Hs, H0, H1, H2, H3⟩ Hos HF HR Hr K
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 16) Gr[3]!]
  xstep Hc with H2 (v := Gr[3]!)
  all_goals try (rw [h4, show (sp - 24 + 8#64 : BitVec 64) = sp - 16 by bv_omega])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 8) Gr[5]!]
  xstep Hc with H3 (v := Gr[5]!)
  all_goals try (rw [h4, show (sp - 24 + 8#64 + 8 : BitVec 64) = sp - 8 by bv_omega])
  all_goals try mside
  xstep Hc with Hr (v := ra)
  all_goals try (rw [h4, show (sp - 24 + 8#64 + 8 + 8 : BitVec 64) = sp by bv_omega])
  all_goals try exact hdat.load8 hfit
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  ihave H2 := ptsN_of_bytes $$ H2
  ihave H3 := ptsN_of_bytes $$ H3
  ihave Hs := peFr_close (Gr := Gr) hsl $$ [Hs H0 H1 H2 H3]
  · isplitl [Hs]; · iexact Hs
    isplitl [H0]; · iexact H0
    isplitl [H1]; · iexact H1
    isplitl [H2]; · iexact H2
    iexact H3
  have hx : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, fun i hi => ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; bv_omega
    · rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        exact hcs _ (by simp)
  iapply K $$ %f %hx [Hs Hos HF HR] Hr
  iexists os'
  isplitr; · ipureintro; exact hs
  iframe

set_option maxHeartbeats 4000000 in
/-- `perror`'s epilogue and tail call of `flush_buf(stderr)` (`0x40ac40`). -/
theorem perr_fl (hpr' : pm'.r = true) (hsl : 1608 ≤ sp.toNat) {os' : OS} (hs : SameFds os os')
    {fd u af : BitVec 32} {pos : Nat} (hout : OutFd os fd)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40ac40#64) (hp : PR sp Gr (f .GPR))
    (h7 : (f .GPR)[7]! = pe) :
    ⊢ codeAt 0x40abd0#64 perrCode -∗ textCode -∗ peFr sp Gr -∗ osIs os' -∗ fileAt pe fd u af pos -∗
      pRest Gr[7]! pe dqe dqs ps s -∗
      bytesQ sp dq' pm' (qword ra) -∗ peK E Φ sp ra dq' pm' Gr os pe dqe dqs ps s -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨h4, hcs⟩ := hp
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht ⟨Hs, H0, H1, H2, H3⟩ Hos HF HR Hr K
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 16) Gr[3]!]
  xstep Hc with H2 (v := Gr[3]!)
  all_goals try (rw [h4, show (sp - 24 + 8#64 : BitVec 64) = sp - 16 by bv_omega])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 8) Gr[5]!]
  xstep Hc with H3 (v := Gr[5]!)
  all_goals try (rw [h4, show (sp - 24 + 8#64 + 8 : BitVec 64) = sp - 8 by bv_omega])
  all_goals try mside
  ihave H2 := ptsN_of_bytes $$ H2
  ihave H3 := ptsN_of_bytes $$ H3
  xstep Hc
  have k4 : (f .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h4]; bv_omega
  have k7 : (f .GPR)[7]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h7
  have kcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      exact hcs _ (by simp)
  have hout' : OutFd os' fd := by obtain ⟨c, h⟩ := hout; exact ⟨c, by rw [hs.1]; exact h⟩
  have M := flush_buf_spec (E := E) (Φ := Φ) (os := os') (fd := fd) (u := u) (af := af) (pos := pos)
    (ra := ra) (dq' := dq') (pm' := pm') hcfg hrip hpr' (fun _ => hout')
  rw [k4, k7] at M
  ihave ⟨Hs, Hs2⟩ := (slots_split (a := sp - 1600) (b := sp - 48) 194 2 (by bv_omega)).1 $$ Hs
  ihave H0 := slots_of_word $$ H0
  ihave H1 := slots_of_word $$ H1
  ihave H2 := slots_of_ptsN $$ H2
  ihave H3 := slots_of_ptsN $$ H3
  ihave Hs2 := slots_cat 2 1 (by bv_omega) $$ Hs2 H0
  ihave Hs2 := slots_cat 3 1 (by bv_omega) $$ Hs2 H1
  ihave Hs2 := slots_cat 4 1 (by bv_omega) $$ Hs2 H2
  ihave Hs2 := slots_cat 5 1 (by bv_omega) $$ Hs2 H3
  iapply M $$ Ht Hs2 Hos HF Hr
  iintro %f' %hx ⟨%os'', %hs2, Hs2, Hos, HF⟩ Hr
  ihave Hs := slots_cat 194 6 (by bv_omega) $$ Hs Hs2
  iapply K $$ %f' %(hx.mono kcs) [Hs Hos HF HR] Hr
  iexists os''
  isplitr; · ipureintro; exact hs.trans hs2
  isplitl [Hs]; · iexact Hs
  isplitl [Hos]; · iexact Hos
  isplitl [HF]
  · iexists fd, u, af, 0
    isplitr; · ipureintro; exact hout
    iexact HF
  iexact HR

set_option maxHeartbeats 4000000 in
/-- `perror`'s final check (`0x40ac32`): flush `stderr` if it is unbuffered. -/
theorem perr_chk1 (hpr' : pm'.r = true) (hsl : 1608 ≤ sp.toNat) {os' : OS} (hs : SameFds os os')
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40ac32#64) (hp : PR sp Gr (f .GPR)) :
    ⊢ codeAt 0x40abd0#64 perrCode -∗ textCode -∗ peFr sp Gr -∗ osIs os' -∗
      (∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt pe fd u af pos) -∗ pRest Gr[7]! pe dqe dqs ps s -∗
      bytesQ sp dq' pm' (qword ra) -∗ peK E Φ sp ra dq' pm' Gr os pe dqe dqs ps s -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨h4, hcs⟩ := hp
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht Hfr Hos ⟨%fd, %u, %af, %pos, %hout, HF⟩ ⟨He, Herr, Hstr, Hbn, Hd⟩ Hr K
  rw [ptsN_eq_bytes 8 _ pe]
  xstep Hc with He (v := pe)
  all_goals try (rw [bytesOf_qword] at hdat; exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf]))
  rw [← ptsN_eq_bytes 8 _ pe]
  have g7 : (f .GPR)[7]! = pe := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have g : ∀ j, j ≠ 7 → (f .GPR)[j]! = G0[j]! := by
    intro j j7; rw [hgpr]; simp only [vector_set!_getElem!_ne _ _ _ _ j7.symm]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨%hfa, Hfd, Hu, Haf, Hw4, Hpos, Hbuf⟩ := pe_fileAt_open $$ HF
  rw [ptsN_eq_bytes 4 (pe + 8) af]
  xstep Hc with Haf (v := af)
  all_goals try rw [g7, show pe + 8#64 = pe + 8 by rfl]
  · simpa using (huser 0 (by simp [bytesOf])).canonical
  · exact perr_load4 hdat hfit
  · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])
  rw [← ptsN_eq_bytes 4 _ af]
  have q0 : (f .GPR)[0]! = af.setWidth 64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have q : ∀ j, j ≠ 0 → (f .GPR)[j]! = G1[j]! := by
    intro j j0; rw [hgpr]; simp only [vector_set!_getElem!_ne _ _ _ _ j0.symm]
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  have hw32 : gpr32 f 0 = af := by simp only [gpr32, hG2, q0]; simp
  ihave HF := pe_fileAt_close $$ [Hfd Hu Haf Hw4 Hpos Hbuf]
  · isplitr; · ipureintro; exact hfa
    iframe Hfd Hu Haf Hw4 Hpos Hbuf
  ihave HR : pRest Gr[7]! pe dqe dqs ps s $$ [He Herr Hstr Hbn Hd]
  · isplitl [He]; · iexact He
    isplitl [Herr]; · iexact Herr
    isplitl [Hstr]; · iexact Hstr
    isplitl [Hbn]; · iexact Hbn
    iexact Hd
  have hp' : PR sp Gr G2 := by
    refine ⟨by rw [q 4 (by decide), g 4 (by decide), h4], fun i hi => ?_⟩
    have hi' := hi
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi'
    rw [q i (by omega), g i (by omega), hcs i hi]
  have h7' : G2[7]! = pe := by rw [q 7 (by decide), g7]
  xstep Hc; xstep Hc
  rw [hw32] at hrip
  by_cases haf : af = 0
  · rw [if_pos (by rw [haf]; decide)] at hrip
    iapply (perr_ret hpr' hsl hs hcfg hrip (by rw [hgpr]; exact hp')) $$ Hc Hfr Hos [HF] HR Hr K
    iexists fd, u, af, pos; isplitr; · ipureintro; exact hout
    iexact HF
  · rw [if_neg (by revert haf; bv_decide)] at hrip
    iapply (perr_fl hpr' hsl hs hout hcfg hrip (by rw [hgpr]; exact hp') (by rw [hgpr]; exact h7'))
      $$ Hc Ht Hfr Hos HF HR Hr K

set_option maxHeartbeats 4000000 in
/-- `perror`'s check after `fprintf` (`0x40ac65`): flush `stderr` if it is unbuffered. -/
theorem perr_chk2 (hpr' : pm'.r = true) (hsl : 1608 ≤ sp.toNat) {os' : OS} (hs : SameFds os os')
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40ac65#64) (hp : PR sp Gr (f .GPR)) :
    ⊢ codeAt 0x40abd0#64 perrCode -∗ textCode -∗ peFr sp Gr -∗ osIs os' -∗
      (∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt pe fd u af pos) -∗ pRest Gr[7]! pe dqe dqs ps s -∗
      bytesQ sp dq' pm' (qword ra) -∗ peK E Φ sp ra dq' pm' Gr os pe dqe dqs ps s -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨h4, hcs⟩ := hp
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht Hfr Hos ⟨%fd, %u, %af, %pos, %hout, HF⟩ ⟨He, Herr, Hstr, Hbn, Hd⟩ Hr K
  rw [ptsN_eq_bytes 8 _ pe]
  xstep Hc with He (v := pe)
  all_goals try (rw [bytesOf_qword] at hdat; exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf]))
  rw [← ptsN_eq_bytes 8 _ pe]
  have g7 : (f .GPR)[7]! = pe := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have g : ∀ j, j ≠ 7 → (f .GPR)[j]! = G0[j]! := by
    intro j j7; rw [hgpr]; simp only [vector_set!_getElem!_ne _ _ _ _ j7.symm]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨%hfa, Hfd, Hu, Haf, Hw4, Hpos, Hbuf⟩ := pe_fileAt_open $$ HF
  rw [ptsN_eq_bytes 4 (pe + 8) af]
  xstep Hc with Haf (v := af)
  all_goals try rw [g7, show pe + 8#64 = pe + 8 by rfl]
  · simpa using (huser 0 (by simp [bytesOf])).canonical
  · exact perr_load4 hdat hfit
  · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])
  rw [← ptsN_eq_bytes 4 _ af]
  have q0 : (f .GPR)[0]! = af.setWidth 64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have q : ∀ j, j ≠ 0 → (f .GPR)[j]! = G1[j]! := by
    intro j j0; rw [hgpr]; simp only [vector_set!_getElem!_ne _ _ _ _ j0.symm]
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  have hw32 : gpr32 f 0 = af := by simp only [gpr32, hG2, q0]; simp
  ihave HF := pe_fileAt_close $$ [Hfd Hu Haf Hw4 Hpos Hbuf]
  · isplitr; · ipureintro; exact hfa
    iframe Hfd Hu Haf Hw4 Hpos Hbuf
  ihave HR : pRest Gr[7]! pe dqe dqs ps s $$ [He Herr Hstr Hbn Hd]
  · isplitl [He]; · iexact He
    isplitl [Herr]; · iexact Herr
    isplitl [Hstr]; · iexact Hstr
    isplitl [Hbn]; · iexact Hbn
    iexact Hd
  have hp' : PR sp Gr G2 := by
    refine ⟨by rw [q 4 (by decide), g 4 (by decide), h4], fun i hi => ?_⟩
    have hi' := hi
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi'
    rw [q i (by omega), g i (by omega), hcs i hi]
  have h7' : G2[7]! = pe := by rw [q 7 (by decide), g7]
  xstep Hc; xstep Hc
  rw [hw32] at hrip
  by_cases haf : af = 0
  · rw [if_neg (by rw [haf]; decide)] at hrip
    iapply (perr_ret hpr' hsl hs hcfg hrip (by rw [hgpr]; exact hp')) $$ Hc Hfr Hos [HF] HR Hr K
    iexists fd, u, af, pos; isplitr; · ipureintro; exact hout
    iexact HF
  · rw [if_pos (by revert haf; bv_decide)] at hrip
    iapply (perr_fl hpr' hsl hs hout hcfg hrip (by rw [hgpr]; exact hp') (by rw [hgpr]; exact h7'))
      $$ Hc Ht Hfr Hos HF HR Hr K

/-- A call to `__stdio_write(stderr, p, n)` from `perror` (RSP = `sp - 32` after the push). -/
theorem perr_sw (_hsl : 1608 ≤ sp.toNat) {os' : OS} (hs : SameFds os os') {fd u af : BitVec 32}
    {pos : Nat} (hout : OutFd os fd) {dq : DFrac} {p : Perm} {bs : List Byte} {ra1 : Addr}
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40a450#64) (h4 : (f .GPR)[4]! = sp - 32)
    (h7 : (f .GPR)[7]! = pe) (hlen : bs.length = (f .GPR)[2]!.toNat) (hpr : p.r = true) :
    ⊢ textCode -∗ slots (sp - 1600) 196 -∗ bytesQ (sp - 32) (.own 1) rwPerm (qword ra1) -∗
      osIs os' -∗ fileAt pe fd u af pos -∗ bytesQ (f .GPR)[6]! dq p bs -∗
      (∀ f' os'' pos', ⌜XRet (f .GPR) (sp - 32) ra1 f'⌝ -∗ ⌜SameFds os os''⌝ -∗
        slots (sp - 1600) 196 -∗ word8 (sp - 32) -∗ osIs os'' -∗ fileAt pe fd u af pos' -∗
        bytesQ (f .GPR)[6]! dq p bs -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro Ht Hs H0 Hos HF Hb K
  have hout' : OutFd os' fd := by obtain ⟨c, h⟩ := hout; exact ⟨c, by rw [hs.1]; exact h⟩
  have M := stdio_write_spec (E := E) (Φ := Φ) (os := os') (fd := fd) (u := u) (af := af) (pos := pos)
    (dq := dq) (p := p) (bs := bs) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl hout' hlen hpr
  rw [h4, h7, show sp - 32 - 80 = sp - 112 by bv_omega] at M
  ihave ⟨Hs, Hs2⟩ := (slots_split (a := sp - 1600) (b := sp - 112) 186 10 (by bv_omega)).1 $$ Hs
  iapply M $$ Ht Hs2 Hos HF Hb H0
  iintro %f' %hx ⟨%os'', %pos', %hs2, Hs2, Hos, HF, Hb⟩ H0
  ihave Hs := slots_cat 186 10 (by bv_omega) $$ Hs Hs2
  iapply K $$ %f' %os'' %pos' %hx %(hs.trans hs2) Hs [H0] Hos HF Hb
  iexists ra1; rw [ptsN_eq_bytes, bytesOf_qword]; iexact H0

set_option maxHeartbeats 4000000 in
/-- `perror` writes the final newline (`0x40ac1c`). -/
theorem perr_nl (hpr' : pm'.r = true) (hsl : 1608 ≤ sp.toNat) {os' : OS} (hs : SameFds os os') {pm : Perm} (hpm : pm.r = true)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40ac1c#64) (hp : PR sp Gr (f .GPR)) :
    ⊢ codeAt 0x40abd0#64 perrCode -∗ textCode -∗ □ perrRo pm -∗ peFr sp Gr -∗ osIs os' -∗
      (∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt pe fd u af pos) -∗ pRest Gr[7]! pe dqe dqs ps s -∗
      bytesQ sp dq' pm' (qword ra) -∗ peK E Φ sp ra dq' pm' Gr os pe dqe dqs ps s -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨h4, hcs⟩ := hp
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht #Hro ⟨Hs, H0, H1, H2, H3⟩ Hos ⟨%fd, %u, %af, %pos, %hout, HF⟩ ⟨He, Herr, Hstr, Hbn, Hd⟩ Hr K
  xstep Hc; xstep Hc
  rw [ptsN_eq_bytes 8 _ pe]
  xstep Hc with He (v := pe)
  all_goals try (rw [bytesOf_qword] at hdat; exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf]))
  rw [← ptsN_eq_bytes 8 _ pe]
  ihave ⟨%w0, H0⟩ := H0
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ac32#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try rw [h4, show sp - 24 - 8 = sp - 32 by bv_omega]
  all_goals try (subst hra1; mside)
  have k4 : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; bv_omega
  have k7 : (f .GPR)[7]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k2 : (f .GPR)[2]! = 1#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k6 : (f .GPR)[6]! = 0x418398#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have kcs : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;>
      exact hcs _ (by simp)
  ihave H0 : bytesQ (sp - 32) (.own 1) rwPerm (qword ra1) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  iapply (perr_sw (bs := [10]) (dq := .discard) (p := pm) hsl hs hout hcfg hrip k4 k7 (by rw [k2]; rfl) hpm)
    $$ Ht Hs H0 Hos HF []
  · rw [k6]; icases Hro with ⟨-, -, -, -, Hnl⟩; iexact Hnl
  iintro %f' %os'' %pos' %hx %hs2 Hs H0 Hos HF -
  obtain ⟨hc', hr', h4', hcs'⟩ := hx
  rw [hra1] at hr'
  have hp' : PR sp Gr (f' .GPR) := by
    refine ⟨by rw [h4']; bv_omega, fun i hi => ?_⟩
    have hi' := hi
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi'
    rw [hcs' i (by rcases hi' with rfl | rfl | rfl | rfl <;> decide), kcs i hi]
  iapply (perr_chk1 hpr' hsl hs2 hc' hr' hp') $$ Hc Ht [Hs H0 H1 H2 H3] Hos [HF] [He Herr Hstr Hbn Hd] Hr K
  · isplitl [Hs]; · iexact Hs
    isplitl [H0]; · iexact H0
    isplitl [H1]; · iexact H1
    isplitl [H2]; · iexact H2
    iexact H3
  · iexists fd, u, af, pos'; isplitr; · ipureintro; exact hout
    iexact HF
  · isplitl [He]; · iexact He
    isplitl [Herr]; · iexact Herr
    isplitl [Hstr]; · iexact Hstr
    isplitl [Hbn]; · iexact Hbn
    iexact Hd

set_option maxHeartbeats 4000000 in
/-- `perror`'s `fprintf(stderr, "Unknown error %d\n", errno)` (`0x40ac50`). -/
theorem perr_unk (hpr' : pm'.r = true) (hsl : 1608 ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (hpe : pe ≠ 0) {pm : Perm} (hpm : pm.r = true) {os' : OS} (hs : SameFds os os')
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40ac50#64) (hp : PR sp Gr (f .GPR)) :
    ⊢ codeAt 0x40abd0#64 perrCode -∗ textCode -∗ □ fmtRo pm -∗ □ perrRo pm -∗ peFr sp Gr -∗ osIs os' -∗
      (∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt pe fd u af pos) -∗ pRest Gr[7]! pe dqe dqs ps s -∗
      bytesQ sp dq' pm' (qword ra) -∗ peK E Φ sp ra dq' pm' Gr os pe dqe dqs ps s -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨h4, hcs⟩ := hp
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht #Hfm #Hro ⟨Hs, H0, H1, H2, H3⟩ Hos ⟨%fd, %u, %af, %pos, %hout, HF⟩ ⟨He, Herr, Hstr, Hbn, Hd⟩ Hr K
  rw [ptsN_eq_bytes 8 _ pe]
  xstep Hc with He (v := pe)
  all_goals try (rw [bytesOf_qword] at hdat; exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf]))
  rw [← ptsN_eq_bytes 8 _ pe]
  xstep Hc; xstep Hc; xstep Hc
  ihave ⟨%w0, H0⟩ := H0
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ac65#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try rw [h4, show sp - 24 - 8 = sp - 32 by bv_omega]
  all_goals try (subst hra1; mside)
  have k4 : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; bv_omega
  have k7 : (f .GPR)[7]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k6 : (f .GPR)[6]! = 0x41852b#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have kcs : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;>
      exact hcs _ (by simp)
  have hout' : OutFd os' fd := by obtain ⟨c, h⟩ := hout; exact ⟨c, by rw [hs.1]; exact h⟩
  have M := fprintf_spec (E := E) (Φ := Φ) (os := os') (fd := fd) (u := u) (af := af) (pos := pos)
    (m := 41) (dqf := .discard) (pf := pm) (fs := unkFs) (dqo := .own 1) (po := rwPerm) (O := [])
    (args := [(f .GPR)[2]!]) (ss := []) (pm := pm) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    hcfg hrip rfl (by rw [k4]; bv_omega) hpm rfl (by decide) (by decide) (by decide) hpm
    (fun R hR => unk_vaF (by simpa using hR.2.1 2 (Nat.le_refl 2) (by decide))) (unk_fmtS _ (by simp))
    (by rw [k7]; exact hpe) hout' (by rw [k4]; bv_omega)
  rw [k4, k7, k6, show sp - 32 - 1568 = sp - 1600 by bv_omega] at M
  ihave H0 : bytesQ (sp - 32) (.own 1) rwPerm (qword ra1) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  iapply M $$ Ht Hfm Hs Hos HF [] [] [] Hbn Hd H0
  · icases Hro with ⟨HA, -, -, -, -⟩
    ihave ⟨HA, -⟩ := (bytesQ_split perrA 18 _).1 $$ HA
    rw [show List.take 18 perrA = unkFs ++ [0] by decide]
    iexact HA
  · simp only [argsAt]; iempintro
  · simp only [strsAt]; iempintro
  iintro %f' %hx ⟨%os'', %hs2, Hs, Hos, ⟨%fd', %u', %af', %pos', %hout2, HF⟩, -, -, -, Hbn, Hd⟩ H0
  obtain ⟨hc', hr', h4', hcs'⟩ := hx
  rw [hra1] at hr'
  have hp' : PR sp Gr (f' .GPR) := by
    refine ⟨by rw [h4']; bv_omega, fun i hi => ?_⟩
    have hi' := hi
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi'
    rw [hcs' i (by rcases hi' with rfl | rfl | rfl | rfl <;> decide), kcs i hi]
  have hout3 : OutFd os fd' := by obtain ⟨c, h⟩ := hout2; exact ⟨c, by rw [← hs.1]; exact h⟩
  iapply (perr_chk2 hpr' hsl (hs.trans hs2) hc' hr' hp') $$ Hc Ht [Hs H0 H1 H2 H3] Hos [HF] [He Herr Hstr Hbn Hd] Hr K
  · isplitl [Hs]; · iexact Hs
    isplitl [H0]; · iexists ra1; rw [ptsN_eq_bytes, bytesOf_qword]; iexact H0
    isplitl [H1]; · iexact H1
    isplitl [H2]; · iexact H2
    iexact H3
  · iexists fd', u', af', pos'; isplitr; · ipureintro; exact hout3
    iexact HF
  · isplitl [He]; · iexact He
    isplitl [Herr]; · iexact Herr
    isplitl [Hstr]; · iexact Hstr
    isplitl [Hbn]; · iexact Hbn
    iexact Hd

set_option maxHeartbeats 4000000 in
/-- `perror` writes the message `str` (after `strlen`, `0x40ac0a`). -/
theorem perr_msg2 (hpr' : pm'.r = true) (hsl : 1608 ≤ sp.toNat) {os' : OS} (hs : SameFds os os')
    {pm : Perm} {str : List Byte} {w : Addr} (hpm : pm.r = true)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40ac0a#64) (hp : PR sp Gr (f .GPR))
    (h3 : (f .GPR)[3]! = w) (h0 : (f .GPR)[0]! = BitVec.ofNat 64 str.length) (hls : str.length < 300) :
    ⊢ codeAt 0x40abd0#64 perrCode -∗ textCode -∗ □ perrRo pm -∗ peFr sp Gr -∗ osIs os' -∗
      (∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt pe fd u af pos) -∗ pRest Gr[7]! pe dqe dqs ps s -∗
      bytesQ sp dq' pm' (qword ra) -∗ peK E Φ sp ra dq' pm' Gr os pe dqe dqs ps s -∗
      bytesQ w .discard pm str -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨h4, hcs⟩ := hp
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht #Hro ⟨Hs, H0, H1, H2, H3⟩ Hos ⟨%fd, %u, %af, %pos, %hout, HF⟩ ⟨He, Herr, Hstr, Hbn, Hd⟩ Hr K Hb
  rw [ptsN_eq_bytes 8 _ pe]
  xstep Hc with He (v := pe)
  all_goals try (rw [bytesOf_qword] at hdat; exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf]))
  rw [← ptsN_eq_bytes 8 _ pe]
  xstep Hc; xstep Hc
  ihave ⟨%w0, H0⟩ := H0
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ac1c#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try rw [h4, show sp - 24 - 8 = sp - 32 by bv_omega]
  all_goals try (subst hra1; mside)
  have k4 : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; bv_omega
  have k7 : (f .GPR)[7]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k2 : (f .GPR)[2]! = BitVec.ofNat 64 str.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h0
  have k6 : (f .GPR)[6]! = w := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h3
  have kcs : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;>
      exact hcs _ (by simp)
  ihave H0 : bytesQ (sp - 32) (.own 1) rwPerm (qword ra1) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  iapply (perr_sw (bs := str) (dq := .discard) (p := pm) hsl hs hout hcfg hrip k4 k7
    (by rw [k2, BitVec.toNat_ofNat]; omega) hpm) $$ Ht Hs H0 Hos HF [Hb]
  · rw [k6]; iexact Hb
  iintro %f' %os'' %pos' %hx %hs2 Hs H0 Hos HF -
  obtain ⟨hc', hr', h4', hcs'⟩ := hx
  rw [hra1] at hr'
  have hp' : PR sp Gr (f' .GPR) := by
    refine ⟨by rw [h4']; bv_omega, fun i hi => ?_⟩
    have hi' := hi
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi'
    rw [hcs' i (by rcases hi' with rfl | rfl | rfl | rfl <;> decide), kcs i hi]
  iapply (perr_nl hpr' hsl hs2 hpm hc' hr' hp') $$ Hc Ht Hro [Hs H0 H1 H2 H3] Hos [HF] [He Herr Hstr Hbn Hd] Hr K
  · isplitl [Hs]; · iexact Hs
    isplitl [H0]; · iexact H0
    isplitl [H1]; · iexact H1
    isplitl [H2]; · iexact H2
    iexact H3
  · iexists fd, u, af, pos'; isplitr; · ipureintro; exact hout
    iexact HF
  · isplitl [He]; · iexact He
    isplitl [Herr]; · iexact Herr
    isplitl [Hstr]; · iexact Hstr
    isplitl [Hbn]; · iexact Hbn
    iexact Hd

set_option maxHeartbeats 4000000 in
/-- `perror`'s message for `errno` (`0x40abed`). -/
theorem perr_msg (hpr' : pm'.r = true) (hsl : 1608 ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (hpe : pe ≠ 0) {pm : Perm} (hpm : pm.r = true) {os' : OS} (hs : SameFds os os')
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40abed#64) (hp : PR sp Gr (f .GPR)) :
    ⊢ codeAt 0x40abd0#64 perrCode -∗ textCode -∗ □ fmtRo pm -∗ □ perrRo pm -∗ peFr sp Gr -∗ osIs os' -∗
      (∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt pe fd u af pos) -∗ pRest Gr[7]! pe dqe dqs ps s -∗
      bytesQ sp dq' pm' (qword ra) -∗ peK E Φ sp ra dq' pm' Gr os pe dqe dqs ps s -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨h4, hcs⟩ := hp
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht #Hfm #Hro Hfr Hos HF HR Hr K
  xstep Hc
  generalize hxd : BitVec.setWidth 32 (G0[5]! + 18446744073709551614#64) = x at hgpr
  have q0 : (f .GPR)[0]! = x.setWidth 64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have q : ∀ j, j ≠ 0 → (f .GPR)[j]! = G0[j]! := by
    intro j j0; rw [hgpr]; simp only [vector_set!_getElem!_ne _ _ _ _ j0.symm]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  have hw32 : gpr32 f 0 = x := by simp only [gpr32, hG1, q0]; simp
  have hp' : PR sp Gr G1 := by
    refine ⟨by rw [q 4 (by decide), h4], fun i hi => ?_⟩
    have hi' := hi
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi'
    rw [q i (by omega), hcs i hi]
  xstep Hc; xstep Hc
  rw [hw32] at hrip
  by_cases hx : 38 < x.toNat
  · have hx' : (38#32 : BitVec 32) < x := by rw [BitVec.lt_def]; simpa using hx
    rw [if_pos (by revert hx'; bv_decide)] at hrip
    iapply (perr_unk hpr' hsl hal hpe hpm hs hcfg hrip (by rw [hgpr]; exact hp')) $$ Hc Ht Hfm Hro Hfr Hos HF HR Hr K
  have hx' : x ≤ (38#32 : BitVec 32) := by rw [BitVec.le_def]; simp; omega
  rw [if_neg (by revert hx'; bv_decide)] at hrip
  replace hx : x.toNat < 39 := by omega
  ihave HT : (∃ w : BitVec (8 * 8), ⌜w.toNat = tblN x.toNat⌝ ∗
      ptsN (0x419660#64 + BitVec.ofNat 64 (8 * x.toNat)) .discard pm 8 w) $$ []
  · icases Hro with ⟨-, -, HT, -, -⟩; iapply (perr_tblw x.toNat hx); iexact HT
  icases HT with ⟨%w, %hw, HT⟩
  have hea := perr_ea x
  rw [← q0] at hea
  rw [ptsN_eq_bytes 8 _ w]
  xstep Hc with HT (v := w)
  · rw [q0]; exact perr_ea_can x hx'
  all_goals try rw [hea]
  · rw [bytesOf_qword] at hdat; exact hdat.load8 hfit
  · simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [bytesOf])
  have r3 : (f .GPR)[3]! = w := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have r : ∀ j, j ≠ 3 → (f .GPR)[j]! = G1[j]! := by
    intro j j3; rw [hgpr]; simp only [vector_set!_getElem!_ne _ _ _ _ j3.symm]
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  have hp2 : PR sp Gr G2 := by
    refine ⟨by rw [r 4 (by decide), hp'.1], fun i hi => ?_⟩
    have hi' := hi
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi'
    rw [r i (by omega), hp'.2 i hi]
  xstep Hc; xstep Hc
  by_cases hw0 : w = 0
  · rw [if_pos (by rw [r3, hw0]; decide)] at hrip
    iclear HT
    iapply (perr_unk hpr' hsl hal hpe hpm hs hcfg hrip (by rw [hgpr]; exact hp2)) $$ Hc Ht Hfm Hro Hfr Hos HF HR Hr K
  rw [if_neg (by rw [r3]; revert hw0; bv_decide)] at hrip
  iclear HT
  ihave ⟨%str, %⟨h0s, hls⟩, Hm⟩ := perr_str (w := w) hx hw hw0 $$ Hro
  icases Hfr with ⟨Hs, H0, H1, H2, H3⟩
  have h4 := hp2.1
  xstep Hc
  ihave ⟨%w0, H0⟩ := H0
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ac0a#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try rw [h4, show sp - 24 - 8 = sp - 32 by bv_omega]
  all_goals try (subst hra1; mside)
  have k4 : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; bv_omega
  have k7 : (f .GPR)[7]! = w := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact r3
  have k3 : (f .GPR)[3]! = w := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact r3
  have kcs : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;>
      exact hp2.2 _ (by simp)
  ihave H0 : bytesQ (sp - 32) (.own 1) rwPerm (qword ra1) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  have M := strlen_spec (E := E) (Φ := Φ) (s := str) (ra := ra1) (dq := .discard) (dq' := .own 1)
    (pm := pm) (pm' := rwPerm) hcfg (by rw [hrip]; try rfl) h0s hpm rfl
  rw [k4, k7] at M
  iapply M $$ Ht Hm H0
  iintro %f' %⟨hc', hr', hg'⟩ Hm H0
  rw [hra1] at hr'
  have hp' : PR sp Gr (f' .GPR) := by
    refine ⟨by rw [hg']; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega, fun i hi => ?_⟩
    rw [← kcs i hi, hg']
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have g3 : (f' .GPR)[3]! = w := by
    rw [hg']; simp (disch := decide) only [vector_set!_getElem!_ne]; exact k3
  have g0 : (f' .GPR)[0]! = BitVec.ofNat 64 str.length := by
    rw [hg']; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  ihave ⟨Hm, -⟩ := (bytesQ_append str [0] w).1 $$ Hm
  iapply (perr_msg2 (str := str) hpr' hsl hs hpm hc' hr' hp' g3 g0 hls) $$ Hc Ht Hro [Hs H0 H1 H2 H3] Hos HF HR Hr K Hm
  isplitl [Hs]; · iexact Hs
  isplitl [H0]; · iexists ra1; rw [ptsN_eq_bytes, bytesOf_qword]; iexact H0
  isplitl [H1]; · iexact H1
  isplitl [H2]; · iexact H2
  iexact H3
set_option maxHeartbeats 4000000 in
/-- `perror` writes `": "` after the prefix (`0x40ac97`), then the message. -/
theorem perr_colon (hpr' : pm'.r = true) (hsl : 1608 ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (hpe : pe ≠ 0) {pm : Perm} (hpm : pm.r = true) {os' : OS} (hs : SameFds os os')
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40ac97#64) (hp : PR sp Gr (f .GPR)) :
    ⊢ codeAt 0x40abd0#64 perrCode -∗ textCode -∗ □ fmtRo pm -∗ □ perrRo pm -∗ peFr sp Gr -∗ osIs os' -∗
      (∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt pe fd u af pos) -∗ pRest Gr[7]! pe dqe dqs ps s -∗
      bytesQ sp dq' pm' (qword ra) -∗ peK E Φ sp ra dq' pm' Gr os pe dqe dqs ps s -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨h4, hcs⟩ := hp
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht #Hfm #Hro ⟨Hs, H0, H1, H2, H3⟩ Hos ⟨%fd, %u, %af, %pos, %hout, HF⟩ ⟨He, Herr, Hstr, Hbn, Hd⟩ Hr K
  xstep Hc; xstep Hc
  rw [ptsN_eq_bytes 8 _ pe]
  xstep Hc with He (v := pe)
  all_goals try (rw [bytesOf_qword] at hdat; exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf]))
  rw [← ptsN_eq_bytes 8 _ pe]
  ihave ⟨%w0, H0⟩ := H0
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40acad#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try rw [h4, show sp - 24 - 8 = sp - 32 by bv_omega]
  all_goals try (subst hra1; mside)
  have k4 : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; bv_omega
  have k7 : (f .GPR)[7]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k2 : (f .GPR)[2]! = 2#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k6 : (f .GPR)[6]! = 0x418012#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have kcs : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;>
      exact hcs _ (by simp)
  ihave H0 : bytesQ (sp - 32) (.own 1) rwPerm (qword ra1) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  iapply (perr_sw (bs := [58, 32]) (dq := .discard) (p := pm) hsl hs hout hcfg hrip k4 k7 (by rw [k2]; rfl) hpm)
    $$ Ht Hs H0 Hos HF []
  · rw [k6]; icases Hro with ⟨-, -, -, Hcl, -⟩; iexact Hcl
  iintro %f' %os'' %pos' %hx %hs2 Hs H0 Hos HF -
  clear hcfg hrip
  obtain ⟨hcfg, hrip, h4', hcs'⟩ := hx
  rw [hra1] at hrip
  have hp' : PR sp Gr (f' .GPR) := by
    refine ⟨by rw [h4']; bv_omega, fun i hi => ?_⟩
    have hi' := hi
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi'
    rw [hcs' i (by rcases hi' with rfl | rfl | rfl | rfl <;> decide), kcs i hi]
  xstep Hc
  iapply (perr_msg hpr' hsl hal hpe hpm hs2 hcfg hrip (by rw [hgpr]; exact hp'))
    $$ Hc Ht Hfm Hro [Hs H0 H1 H2 H3] Hos [HF] [He Herr Hstr Hbn Hd] Hr K
  · isplitl [Hs]; · iexact Hs
    isplitl [H0]; · iexact H0
    isplitl [H1]; · iexact H1
    isplitl [H2]; · iexact H2
    iexact H3
  · iexists fd, u, af, pos'; isplitr; · ipureintro; exact hout
    iexact HF
  · isplitl [He]; · iexact He
    isplitl [Herr]; · iexact Herr
    isplitl [Hstr]; · iexact Hstr
    isplitl [Hbn]; · iexact Hbn
    iexact Hd

set_option maxHeartbeats 4000000 in
/-- `perror` writes the prefix `s` (after `strlen`, `0x40ac85`). -/
theorem perr_pre (hpr' : pm'.r = true) (hsl : 1608 ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (hpe : pe ≠ 0) {pm : Perm} (hpm : pm.r = true) (hps : ps.r = true) (hsn : s.length < 2 ^ 64) {os' : OS} (hs : SameFds os os')
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40ac85#64) (hp : PR sp Gr (f .GPR))
    (h3 : (f .GPR)[3]! = Gr[7]!) (h0 : (f .GPR)[0]! = BitVec.ofNat 64 s.length) :
    ⊢ codeAt 0x40abd0#64 perrCode -∗ textCode -∗ □ fmtRo pm -∗ □ perrRo pm -∗ peFr sp Gr -∗ osIs os' -∗
      (∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt pe fd u af pos) -∗ pRest Gr[7]! pe dqe dqs ps s -∗
      bytesQ sp dq' pm' (qword ra) -∗ peK E Φ sp ra dq' pm' Gr os pe dqe dqs ps s -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨h4, hcs⟩ := hp
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht #Hfm #Hro ⟨Hs, H0, H1, H2, H3⟩ Hos ⟨%fd, %u, %af, %pos, %hout, HF⟩
    ⟨He, Herr, Hstr, Hbn, Hd⟩ Hr K
  unfold cstrQ
  icases Hstr with ⟨%h0s, Hstr⟩
  ihave ⟨Hstr, Hz⟩ := (bytesQ_append s [0] _).1 $$ Hstr
  rw [ptsN_eq_bytes 8 _ pe]
  xstep Hc with He (v := pe)
  all_goals try (rw [bytesOf_qword] at hdat; exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf]))
  rw [← ptsN_eq_bytes 8 _ pe]
  xstep Hc; xstep Hc
  ihave ⟨%w0, H0⟩ := H0
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ac97#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try rw [h4, show sp - 24 - 8 = sp - 32 by bv_omega]
  all_goals try (subst hra1; mside)
  have k4 : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; bv_omega
  have k7 : (f .GPR)[7]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k2 : (f .GPR)[2]! = BitVec.ofNat 64 s.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h0
  have k6 : (f .GPR)[6]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h3
  have kcs : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;>
      exact hcs _ (by simp)
  ihave H0 : bytesQ (sp - 32) (.own 1) rwPerm (qword ra1) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  iapply (perr_sw (bs := s) (dq := dqs) (p := ps) hsl hs hout hcfg hrip k4 k7
    (by rw [k2, BitVec.toNat_ofNat]; omega) hps) $$ Ht Hs H0 Hos HF [Hstr]
  · rw [k6]; iexact Hstr
  iintro %f' %os'' %pos' %hx %hs2 Hs H0 Hos HF Hstr
  obtain ⟨hc', hr', h4', hcs'⟩ := hx
  rw [hra1] at hr'
  have hp' : PR sp Gr (f' .GPR) := by
    refine ⟨by rw [h4']; bv_omega, fun i hi => ?_⟩
    have hi' := hi
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi'
    rw [hcs' i (by rcases hi' with rfl | rfl | rfl | rfl <;> decide), kcs i hi]
  iapply (perr_colon hpr' hsl hal hpe hpm hs2 hc' hr' hp')
    $$ Hc Ht Hfm Hro [Hs H0 H1 H2 H3] Hos [HF] [He Herr Hstr Hz Hbn Hd] Hr K
  · isplitl [Hs]; · iexact Hs
    isplitl [H0]; · iexact H0
    isplitl [H1]; · iexact H1
    isplitl [H2]; · iexact H2
    iexact H3
  · iexists fd, u, af, pos'; isplitr; · ipureintro; exact hout
    iexact HF
  · isplitl [He]; · iexact He
    isplitl [Herr]; · iexact Herr
    isplitl [Hstr Hz]
    · unfold cstrQ
      isplitr; · ipureintro; exact h0s
      iapply (bytesQ_append s [0] _).2
      isplitl [Hstr]; · rw [← k6]; iexact Hstr
      iexact Hz
    isplitl [Hbn]; · iexact Hbn
    iexact Hd

end pe

theorem pe_slots4 {sp : Addr} :
    slots (sp - 32) 4 ⊢ word8 (sp - 32) ∗ word8 (sp - 24) ∗ word8 (sp - 16) ∗ word8 (sp - 8) := by
  simp only [slots]
  rw [show sp - 32 + 8 = sp - 24 by bv_omega, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega]
  iintro ⟨H0, H1, H2, H3, -⟩
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexact H1
  isplitl [H2]; · iexact H2
  iexact H3

theorem pe_errno_open : errno ⊢ ∃ w : BitVec (8 * 4), bytesAt 0x448284#64 rwPerm (bytesOf 4 w) := by
  unfold errno; iintro ⟨%w, H⟩; iexists w; rw [ptsN_eq_bytes]; iexact H

theorem pe_errno_intro {w : BitVec (8 * 4)} : bytesAt 0x448284#64 rwPerm (bytesOf 4 w) ⊢ errno := by
  unfold errno; iintro H; iexists w; rw [ptsN_eq_bytes]; iexact H

set_option maxHeartbeats 4000000 in
spec_holds perror_spec := by
  replace hrip : f .RIP = 0x40abd0#64 := hrip
  generalize hGr : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #Ht #Hfm #Hro Hs Hos HF HR Hr K
  ihave #Hc := perr_code $$ Ht
  ihave ⟨Hs, H4⟩ := (slots_split (a := sp - 1600) (b := sp - 32) 196 4 (by bv_omega)).1 $$ Hs
  ihave ⟨H0, H1, H2, H3⟩ := pe_slots4 $$ H4
  ihave ⟨%w3, H3⟩ := H3
  rw [ptsN_eq_bytes 8 (sp - 8) w3]
  xstep Hc with H3 writes (bytesOf 8 Gr[5]!)
  all_goals try rw [hsp]
  all_goals try mside
  ihave H3 := ptsN_of_bytes $$ H3
  ihave ⟨%w2, H2⟩ := H2
  rw [ptsN_eq_bytes 8 (sp - 16) w2]
  xstep Hc with H2 writes (bytesOf 8 Gr[3]!)
  all_goals try rw [hsp, show sp - 8 - 8 = sp - 16 by bv_omega]
  all_goals try mside
  ihave H2 := ptsN_of_bytes $$ H2
  xstep Hc
  icases HR with ⟨He, Herr, Hstr, Hbn, Hd⟩
  ihave Herr := pe_errno_open $$ Herr
  icases Herr with ⟨%we, Herr⟩
  xstep Hc with Herr (v := we)
  all_goals try exact perr_load4 hdat hfit
  all_goals try (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  ihave Herr := pe_errno_intro $$ Herr
  xstep Hc; xstep Hc
  have hpr : PR sp Gr (f .GPR) := by
    refine ⟨?_, fun i hi => ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rw [hsp]; bv_omega
    · rw [hgpr]; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  have h7 : (f .GPR)[7]! = Gr[7]! := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  ihave Hfr : peFr sp Gr $$ [Hs H0 H1 H2 H3]
  · isplitl [Hs]; · iexact Hs
    isplitl [H0]; · iexact H0
    isplitl [H1]; · iexact H1
    isplitl [H2]; · iexact H2
    iexact H3
  by_cases hs0 : Gr[7]! = 0
  · rw [if_pos (by rw [hs0]; decide)] at hrip
    iapply (perr_msg hpr' hsl hal hpe hpm (SameFds.refl os) hcfg hrip hpr)
      $$ Hc Ht Hfm Hro Hfr Hos HF [He Herr Hstr Hbn Hd] Hr K
    isplitl [He]; · iexact He
    isplitl [Herr]; · iexact Herr
    isplitl [Hstr]; · iexact Hstr
    isplitl [Hbn]; · iexact Hbn
    iexact Hd
  rw [if_neg (by revert hs0; bv_decide)] at hrip
  unfold cstrQ
  icases Hstr with ⟨%h0s, Hstr⟩
  xstep Hc with Hstr (v := (s ++ [0]).getD 0 0)
  all_goals try rw [h7]
  all_goals try (simpa using (huser 0 (by simp)).canonical)
  all_goals try (simpa using hdat.load1 (i := 0) (by simp))
  all_goals try (simpa using hdat.readable hfit hps (n := 1) (off := 0) (by simp))
  xstep Hc; xstep Hc
  have hz := cstr_getD_eq_zero h0s (j := 0) (by omega)
  have hpr2 : PR sp Gr (f .GPR) := by
    refine ⟨?_, fun i hi => ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rw [hsp]; bv_omega
    · rw [hgpr]; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  by_cases hl : 0 = s.length
  · rw [hz.2 hl, if_neg (by decide)] at hrip
    iapply (perr_msg hpr' hsl hal hpe hpm (SameFds.refl os) hcfg hrip hpr2)
      $$ Hc Ht Hfm Hro Hfr Hos HF [He Herr Hstr Hbn Hd] Hr K
    isplitl [He]; · iexact He
    isplitl [Herr]; · iexact Herr
    isplitl [Hstr]
    · unfold cstrQ; isplitr; · ipureintro; exact h0s
      iexact Hstr
    isplitl [Hbn]; · iexact Hbn
    iexact Hd
  rw [if_pos (by rw [beq_eq_false_iff_ne.2 (mt hz.1 hl)]; decide)] at hrip
  icases Hfr with ⟨Hs, H0, H1, H2, H3⟩
  have h4 := hpr2.1
  ihave ⟨%w0, H0⟩ := H0
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ac85#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try rw [hsp, show sp - 8 - 8 - 8#64 - 8 = sp - 32 by bv_omega]
  all_goals try (subst hra1; mside)
  have k4 : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [hsp]; bv_omega
  have k7 : (f .GPR)[7]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have k3 : (f .GPR)[3]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have kcs : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  ihave H0 : bytesQ (sp - 32) (.own 1) rwPerm (qword ra1) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  have M := strlen_spec (E := E) (Φ := Φ) (s := s) (ra := ra1) (dq := dqs) (dq' := .own 1)
    (pm := ps) (pm' := rwPerm) hcfg (by rw [hrip]; try rfl) h0s hps rfl
  rw [k4, k7] at M
  iapply M $$ Ht Hstr H0
  iintro %f' %⟨hc', hr', hg'⟩ Hstr H0
  rw [hra1] at hr'
  have hp' : PR sp Gr (f' .GPR) := by
    refine ⟨by rw [hg']; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega, fun i hi => ?_⟩
    rw [← kcs i hi, hg']
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have g3 : (f' .GPR)[3]! = Gr[7]! := by
    rw [hg']; simp (disch := decide) only [vector_set!_getElem!_ne]; exact k3
  have g0 : (f' .GPR)[0]! = BitVec.ofNat 64 s.length := by
    rw [hg']; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  iapply (perr_pre hpr' hsl hal hpe hpm hps hsn (SameFds.refl os) hc' hr' hp' g3 g0)
    $$ Hc Ht Hfm Hro [Hs H0 H1 H2 H3] Hos HF [He Herr Hstr Hbn Hd] Hr K
  · isplitl [Hs]; · iexact Hs
    isplitl [H0]; · iexists ra1; rw [ptsN_eq_bytes, bytesOf_qword]; iexact H0
    isplitl [H1]; · iexact H1
    isplitl [H2]; · iexact H2
    iexact H3
  isplitl [He]; · iexact He
  isplitl [Herr]; · iexact Herr
  isplitl [Hstr]
  · unfold cstrQ; isplitr; · ipureintro; exact h0s
    iexact Hstr
  isplitl [Hbn]; · iexact Hbn
  iexact Hd

