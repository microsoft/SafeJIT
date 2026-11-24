/-
`lex`'s main loop: skip blanks (`0x401450`) and comments (`0x4014e0`), then at the end of the
source store an EOF token (`0x40149e`), and otherwise dispatch on the token's first byte
(`0x40162c`) to the number, identifier, string and punctuation scanners.
-/
import SafeJIT.X86.Sep.CompLexStr
import SafeJIT.X86.Sep.CompLexNum
import SafeJIT.X86.Sep.CompLexId

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte}
  {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xmalloc_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.strtod_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strtoull_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.strncmp_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x4016ef`: `_` and `$` start identifiers, quotes strings, anything else is punctuation. -/
theorem lx_chain (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4016ef#64)
    (hP : LInv G0 (f .GPR)) {o : Nat} {ln : BitVec 32}
    (hal : G0[4]!.toNat % 16 = 8) (hsl : 1896 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hc0 : (bs ++ [0]).getD o 0 ≠ 0)
    (h5 : (f .GPR)[5]! = src + BitVec.ofNat 64 o) (h13 : gpr32 f 13 = ln) :
    ⊢ lxBody E Φ ra dq' pm' pm fa fn src bs G0 f o ln := by
  iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL
  generalize hG : f .GPR = Gr at *
  simp only [gpr32, hG] at h13
  xstep Hc
  xstep Hc
  split at hrip
  · iapply lx_id hpr' hcfg hrip (by linv hP) (by kept h5) (by simp only [gpr32]; kept h13)
      $$ Hc HC HΦ Hsrc HF HT HV HW HL
  xstep Hc
  xstep Hc
  split at hrip
  · iapply lx_id hpr' hcfg hrip (by linv hP) (by kept h5) (by simp only [gpr32]; kept h13)
      $$ Hc HC HΦ Hsrc HF HT HV HW HL
  xstep Hc
  xstep Hc
  split at hrip
  · iapply lx_str hpr' hcfg hrip (by linv hP) hal hsl hbs hc0 (by kept h5)
      (by simp only [gpr32]; kept h13) $$ Hc HC HΦ Hsrc HF HT HV HW HL
  xstep Hc
  xstep Hc
  split at hrip
  · iapply lx_punct hpr' hcfg hrip (by linv hP) hal hsl (by kept h5)
      (by simp only [gpr32]; kept h13) $$ Hc HC HΦ Hsrc HF HT HV HW HL
  · iapply lx_str hpr' hcfg hrip (by linv hP) hal hsl hbs hc0 (by kept h5)
      (by simp only [gpr32]; kept h13) $$ Hc HC HΦ Hsrc HF HT HV HW HL

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x4015b4`: a letter starts an identifier, anything else goes on to `0x4016ef`. -/
theorem lx_tail (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4015b4#64)
    (hP : LInv G0 (f .GPR)) {o : Nat} {ln : BitVec 32}
    (hal : G0[4]!.toNat % 16 = 8) (hsl : 1896 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hc0 : (bs ++ [0]).getD o 0 ≠ 0)
    (h5 : (f .GPR)[5]! = src + BitVec.ofNat 64 o) (h13 : gpr32 f 13 = ln) :
    ⊢ lxBody E Φ ra dq' pm' pm fa fn src bs G0 f o ln := by
  iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL
  generalize hG : f .GPR = Gr at *
  simp only [gpr32, hG] at h13
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  split at hrip
  · iapply lx_chain hpr' hcfg hrip (by linv hP) hal hsl hbs hc0 (by kept h5)
      (by simp only [gpr32]; kept h13) $$ Hc HC HΦ Hsrc HF HT HV HW HL
  · iapply lx_id hpr' hcfg hrip (by linv hP) (by kept h5) (by simp only [gpr32]; kept h13)
      $$ Hc HC HΦ Hsrc HF HT HV HW HL

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x40162c`: dispatch on the token's first byte (in BL), not NUL. -/
theorem lx_disp (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40162c#64)
    (hP : LInv G0 (f .GPR)) {o : Nat} {ln : BitVec 32}
    (hal : G0[4]!.toNat % 16 = 8) (hsl : 1896 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hol : o ≤ bs.length) (hc0 : (bs ++ [0]).getD o 0 ≠ 0)
    (h3 : BitVec.setWidth 8 (f .GPR)[3]! = (bs ++ [0]).getD o 0)
    (h5 : (f .GPR)[5]! = src + BitVec.ofNat 64 o) (h13 : gpr32 f 13 = ln) :
    ⊢ lxBody E Φ ra dq' pm' pm fa fn src bs G0 f o ln := by
  iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL
  generalize hG : f .GPR = Gr at *
  simp only [gpr32, hG] at h13
  have ho : o < bs.length := lb_lt hol hc0
  xstep Hc
  xstep Hc
  xstep Hc
  split at hrip
  · iapply lx_hex hpr' hcfg hrip (by linv hP) hal (by kept h3) (by kept h5)
      (by simp only [gpr32]; kept h13) $$ Hc HC HΦ Hsrc HF HT HV HW HL
  xstep Hc
  xstep Hc
  split at hrip
  · iapply lx_tail hpr' hcfg hrip (by linv hP) hal hsl hbs hc0 (by kept h5)
      (by simp only [gpr32]; kept h13) $$ Hc HC HΦ Hsrc HF HT HV HW HL
  ihave Hs := lx_cstr $$ Hsrc
  have ha : Gr[5]! + 1#64 = src + BitVec.ofNat 64 (o + 1) := by rw [h5, lx_addN]
  xstep Hc with Hs (v := (bs ++ [0]).getD (o + 1) 0)
  all_goals try rw [ha]
  all_goals try exact (huser (o + 1) (by simp; omega)).canonical
  all_goals try exact hdat.load1 (by simp; omega)
  all_goals try exact hdat.readable hfit rfl (by simp; omega)
  xstep Hc
  xstep Hc
  xstep Hc
  split at hrip
  · iapply lx_dec hpr' hcfg hrip (by linv hP) hal (by kept h5)
      (by simp only [gpr32]; kept h13) $$ Hc HC HΦ Hsrc HF HT HV HW HL
  xstep Hc
  xstep Hc
  xstep Hc
  split at hrip
  · iapply lx_id hpr' hcfg hrip (by linv hP) (by kept h5) (by simp only [gpr32]; kept h13)
      $$ Hc HC HΦ Hsrc HF HT HV HW HL
  · iapply lx_punct hpr' hcfg hrip (by linv hP) hal hsl (by kept h5)
      (by simp only [gpr32]; kept h13) $$ Hc HC HΦ Hsrc HF HT HV HW HL

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x40149e`: the end of the source, an EOF token. -/
theorem lx_eof (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40149e#64)
    (hP : LInv G0 (f .GPR)) {o : Nat} {ln : BitVec 32} (hol : o ≤ bs.length)
    (h5 : (f .GPR)[5]! = src + BitVec.ofNat 64 o) (h13 : gpr32 f 13 = ln) :
    ⊢ lxBody E Φ ra dq' pm' pm fa fn src bs G0 f o ln := by
  iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL
  generalize hG : f .GPR = Gr at *
  simp only [gpr32, hG] at h13
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  iapply (lx_fin (tk := ⟨0#32, o, 0, ln, 0#64, 0#64, []⟩) hpr' hcfg hrip (by linv hP) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ⟨(by simp; omega), (by simp)⟩) $$ Hc HF HT HV HW HL
  all_goals try (ileft; ipureintro; decide)
  all_goals simp (disch := decide) only [gpr32, hgpr, hzmm, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, lx_zmm0, h5, h13, lx_sw32]
  all_goals try rfl
  all_goals try bv_decide
  all_goals try (ileft; ipureintro; decide)
  all_goals done

set_option hygiene false in
/-- Side goals of a 4-byte access to a global after `simp only [lx_curl]`. -/
macro "cside" : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp [bytesOf])).canonical)
  | (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  | (simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  | exact hdat.writable4 hfit rfl
  | exact writes_store _
  | (simp only [bytesOf_length]; exact writes_store _)
  | exact hdat.store (by simp) (by decide) _
  | exact hdat.store (n := 4) (by simp [bytesOf]) (by decide) _)

theorem lx_curl : (&cur_line#64 : Addr) = 0x42d2c0#64 := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x40148f`: publish the line in `cur_line`, then EOF or a token. -/
theorem lx_pe (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40148f#64)
    (hP : LInv G0 (f .GPR)) {o : Nat} {ln : BitVec 32}
    (hal : G0[4]!.toNat % 16 = 8) (hsl : 1896 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hol : o ≤ bs.length)
    (h3 : BitVec.setWidth 8 (f .GPR)[3]! = (bs ++ [0]).getD o 0)
    (h5 : (f .GPR)[5]! = src + BitVec.ofNat 64 o) (h13 : gpr32 f 13 = ln) :
    ⊢ lxBody E Φ ra dq' pm' pm fa fn src bs G0 f o ln := by
  iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL
  generalize hG : f .GPR = Gr at *
  simp only [gpr32, hG] at h13
  iunfold cpVarsF at HV
  icases HV with ⟨Hfn, ⟨%w, Hcl⟩, HJ0⟩
  rw [ptsN_eq_bytes 4 (&cur_line#64)]
  xstep Hc with Hcl writes (bytesOf 4 ln)
  all_goals try cside
  all_goals try (simp only [gpr32, hG, h13]; cside)
  ihave Hcl := ptsN_of_bytes $$ Hcl
  ihave HV : cpVarsF fa $$ [Hfn Hcl HJ0]
  · iunfold cpVarsF; iframe Hfn HJ0; iexists _; iexact Hcl
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hb
    iapply lx_disp hpr' hcfg hrip (by linv hP) hal hsl hbs hol ?_ (by kept h3) (by kept h5)
      (by simp only [gpr32]; kept h13) $$ Hc HC HΦ Hsrc HF HT HV HW HL
    rw [← h3]; revert hb; bv_decide
  · iapply lx_eof hpr' hcfg hrip (by linv hP) hol (by kept h5)
      (by simp only [gpr32]; kept h13) $$ Hc HC HΦ Hsrc HF HT HV HW HL

/-- `lex` at `a` with the lexer at `src + o` (in RBP) and the byte there in BL. -/
def LxSt (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (pm : Perm)
    (fa : Addr) (fn : List Byte) (src : Addr) (bs : List Byte) (G0 : Vector (BitVec 64) 16)
    (a : BitVec 64) (o : Nat) : Prop :=
  ∀ f ln, Cfg f → f .RIP = a → LInv G0 (f .GPR) → o ≤ bs.length →
    BitVec.setWidth 8 (f .GPR)[3]! = (bs ++ [0]).getD o 0 →
    (f .GPR)[5]! = src + BitVec.ofNat 64 o → gpr32 f 13 = ln →
    ⊢ lxBody E Φ ra dq' pm' pm fa fn src bs G0 f o ln

/-- The line-comment loop at `0x401589`, about to move from `src + k` to `src + (k + 1)`. -/
def LxLl (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (pm : Perm)
    (fa : Addr) (fn : List Byte) (src : Addr) (bs : List Byte) (G0 : Vector (BitVec 64) 16)
    (k : Nat) : Prop :=
  ∀ f ln, Cfg f → f .RIP = 0x401589#64 → LInv G0 (f .GPR) → k < bs.length →
    (f .GPR)[0]! = src + BitVec.ofNat 64 (k + 1) → gpr32 f 13 = ln →
    ⊢ lxBody E Φ ra dq' pm' pm fa fn src bs G0 f k ln

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x401598`: the line comment stops at NUL or a newline. -/
theorem lx_ll_tst (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x401598#64)
    (hP : LInv G0 (f .GPR)) {k : Nat} {ln : BitVec 32} (hk : k + 1 ≤ bs.length)
    (h0 : (f .GPR)[0]! = src + BitVec.ofNat 64 (k + 1 + 1))
    (h3 : BitVec.setWidth 8 (f .GPR)[3]! = (bs ++ [0]).getD (k + 1) 0)
    (h5 : (f .GPR)[5]! = src + BitVec.ofNat 64 (k + 1)) (h13 : gpr32 f 13 = ln)
    (hT : LxSt E Φ ra dq' pm' pm fa fn src bs G0 0x401450#64 (k + 1))
    (hnext : k + 1 < bs.length → LxLl E Φ ra dq' pm' pm fa fn src bs G0 (k + 1)) :
    ⊢ lxBody E Φ ra dq' pm' pm fa fn src bs G0 f (k + 1) ln := by
  iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL
  generalize hG : f .GPR = Gr at *
  simp only [gpr32, hG] at h13
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hb
    have hlt : k + 1 < bs.length := lb_lt hk (by rw [← h3]; revert hb; bv_decide)
    xstep Hc
    xstep Hc
    split at hrip
    all_goals first
      | iapply hT f ln hcfg hrip (by linv hP) hk (by kept h3) (by kept h5)
          (by simp only [gpr32]; kept h13) $$ Hc HC HΦ Hsrc HF HT HV HW HL
      | iapply hnext hlt f ln hcfg hrip (by linv hP) hlt (by kept h0)
          (by simp only [gpr32]; kept h13) $$ Hc HC HΦ Hsrc HF HT HV HW HL
  xstep Hc
  all_goals first
    | iapply hT f ln hcfg hrip (by linv hP) hk (by kept h3) (by kept h5)
        (by simp only [gpr32]; kept h13) $$ Hc HC HΦ Hsrc HF HT HV HW HL
    | iapply hnext hlt f ln hcfg hrip (by linv hP) hlt (by kept h0)
        (by simp only [gpr32]; kept h13) $$ Hc HC HΦ Hsrc HF HT HV HW HL

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x401589`: one step of the line comment. -/
theorem lx_ll_step (hpr' : pm'.r = true) {k : Nat}
    (hT : LxSt E Φ ra dq' pm' pm fa fn src bs G0 0x401450#64 (k + 1))
    (hnext : k + 1 < bs.length → LxLl E Φ ra dq' pm' pm fa fn src bs G0 (k + 1)) :
    LxLl E Φ ra dq' pm' pm fa fn src bs G0 k := by
  intro f ln hcfg hrip hP hk h0 h13
  iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL
  generalize hG : f .GPR = Gr at *
  simp only [gpr32, hG] at h13
  have h12 := hP.h12
  iunfold lxAt at HL
  icases HL with ⟨%hkl, Hpos, Hln⟩
  rw [ptsN_eq_bytes 8 (G0[6]! + 8#64)]
  xstep Hc with Hpos writes (bytesOf 8 (src + BitVec.ofNat 64 (k + 1)))
  all_goals try (rw [h0]; wside8 h12)
  all_goals try wside8 h12
  ihave Hpos := ptsN_of_bytes $$ Hpos
  ihave Hs := lx_cstr $$ Hsrc
  xstep Hc with Hs (v := (bs ++ [0]).getD (k + 1) 0)
  all_goals try rw [h0]
  all_goals try rw [BitVec.add_zero, h0]
  all_goals try exact (huser (k + 1) (by simp; omega)).canonical
  all_goals try exact hdat.load1 (by simp; omega)
  all_goals try exact hdat.readable hfit rfl (by simp; omega)
  xstep Hc
  xstep Hc
  iapply lx_ll_tst (ln := ln) (k := k) hpr' hcfg hrip (by linv hP) (by omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        rw [h0, lx_addN])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        bv_decide)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact h0)
    (by simp only [gpr32]; kept h13) hT hnext $$ Hc HC HΦ Hsrc HF HT HV HW
  iunfold lxAt; isplitr [Hpos Hln]
  · ipureintro; omega
  isplitl [Hpos]
  · iexact Hpos
  · iexact Hln

theorem lx_ll (hpr' : pm'.r = true) {o : Nat}
    (hT : ∀ k, o < k → LxSt E Φ ra dq' pm' pm fa fn src bs G0 0x401450#64 k) :
    ∀ n k, k + n = bs.length → o ≤ k → LxLl E Φ ra dq' pm' pm fa fn src bs G0 k := by
  intro n
  induction n with
  | zero => intro k hk _ f ln _ _ _ hk'; omega
  | succ n ih =>
    intro k hk hok
    exact lx_ll_step hpr' (hT _ (by omega)) (fun _ => ih (k + 1) (by omega) (by omega))

/-- The block comment at `a` (`0x40152e` or `0x40151e`), at `src + j` (in RAX), BL its byte. -/
def LxBl (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (pm : Perm)
    (fa : Addr) (fn : List Byte) (src : Addr) (bs : List Byte) (G0 : Vector (BitVec 64) 16)
    (a : BitVec 64) (j : Nat) : Prop :=
  ∀ f ln, Cfg f → f .RIP = a → LInv G0 (f .GPR) → j < bs.length →
    (f .GPR)[0]! = src + BitVec.ofNat 64 j →
    BitVec.setWidth 8 (f .GPR)[3]! = (bs ++ [0]).getD j 0 → gpr32 f 13 = ln →
    ⊢ lxBody E Φ ra dq' pm' pm fa fn src bs G0 f j ln

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x40151e`: step over the comment byte at `src + j`. -/
theorem lx_binc (hpr' : pm'.r = true) {j : Nat}
    (hT : LxSt E Φ ra dq' pm' pm fa fn src bs G0 0x401450#64 (j + 1))
    (hnext : j + 1 < bs.length → LxBl E Φ ra dq' pm' pm fa fn src bs G0 0x40152e#64 (j + 1)) :
    LxBl E Φ ra dq' pm' pm fa fn src bs G0 0x40151e#64 j := by
  intro f ln hcfg hrip hP hj h0 h3 h13
  iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL
  generalize hG : f .GPR = Gr at *
  simp only [gpr32, hG] at h13
  have h12 := hP.h12
  xstep Hc
  have e1 := hgpr
  iunfold lxAt at HL
  icases HL with ⟨%hkl, Hpos, Hln⟩
  rw [ptsN_eq_bytes 8 (G0[6]! + 8#64)]
  xstep Hc with Hpos writes (bytesOf 8 (src + BitVec.ofNat 64 (j + 1)))
  all_goals try (rw [h0, lx_addN]; wside8 h12)
  all_goals try wside8 h12
  ihave Hpos := ptsN_of_bytes $$ Hpos
  ihave Hs := lx_cstr $$ Hsrc
  have ha : Gr[0]! + 1#64 = src + BitVec.ofNat 64 (j + 1) := by rw [h0, lx_addN]
  xstep Hc with Hs (v := (bs ++ [0]).getD (j + 1) 0)
  all_goals try rw [ha]
  all_goals try rw [BitVec.add_zero, ha]
  all_goals try exact (huser (j + 1) (by simp; omega)).canonical
  all_goals try exact hdat.load1 (by simp; omega)
  all_goals try exact hdat.readable hfit rfl (by simp; omega)
  xstep Hc
  xstep Hc
  have g3 : BitVec.setWidth 8 (f .GPR)[3]! = (bs ++ [0]).getD (j + 1) 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_decide
  have g0 : (f .GPR)[0]! = src + BitVec.ofNat 64 (j + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact ha
  have g13 : BitVec.setWidth 32 (f .GPR)[13]! = ln := by kept h13
  have gP : LInv G0 (f .GPR) := by linv hP
  clear e1 hgpr
  generalize hF : f .GPR = Fr at *
  split at hrip
  · iclear Hs
    xstep Hc
    xstep Hc
    iapply hT f ln hcfg hrip (by linv gP) (by omega) (by kept g3)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact g0)
      (by simp only [gpr32]; kept g13)
      $$ Hc HC HΦ Hsrc HF HT HV HW
    iunfold lxAt; isplitr [Hpos Hln]
    · ipureintro; omega
    isplitl [Hpos]
    · iexact Hpos
    · iexact Hln
  · rename_i hb
    have hlt : j + 1 < bs.length := lb_lt (by omega) (by rw [← g3]; revert hb; bv_decide)
    iclear Hs
    iapply hnext hlt f ln hcfg hrip (by rw [hF]; exact gP) hlt (by rw [hF]; exact g0)
      (by rw [hF]; exact g3) (by simp only [gpr32, hF]; exact g13) $$ Hc HC HΦ Hsrc HF HT HV HW
    iunfold lxAt; isplitr [Hpos Hln]
    · ipureintro; omega
    isplitl [Hpos]
    · iexact Hpos
    · iexact Hln

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x40152e`: the block comment at `src + j`, ending on `*` `/`. -/
theorem lx_bl_step (hpr' : pm'.r = true) {j : Nat}
    (hT : j + 2 ≤ bs.length → LxSt E Φ ra dq' pm' pm fa fn src bs G0 0x401450#64 (j + 2))
    (hinc : LxBl E Φ ra dq' pm' pm fa fn src bs G0 0x40151e#64 j) :
    LxBl E Φ ra dq' pm' pm fa fn src bs G0 0x40152e#64 j := by
  intro f ln hcfg hrip hP hj h0 h3 h13
  iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL
  generalize hG : f .GPR = Gr at *
  simp only [gpr32, hG] at h13
  have h12 := hP.h12
  xstep Hc
  xstep Hc
  split at hrip
  · xstep Hc
    xstep Hc
    split at hrip
    · iapply hinc f ln hcfg hrip (by linv hP) hj (by kept h0) (by kept h3)
        (by simp only [gpr32]; kept h13) $$ Hc HC HΦ Hsrc HF HT HV HW HL
    · have g13 : gpr32 f 13 = ln := by simp only [gpr32]; kept h13
      xstep Hc
      have e1 := hgpr
      rw [g13] at e1
      iunfold lxAt at HL
      icases HL with ⟨%hkl, Hpos, Hln⟩
      rw [ptsN_eq_bytes 4 (G0[6]! + 24#64)]
      xstep Hc with Hln writes (bytesOf 4 (ln + 1))
      all_goals try (simp (disch := decide) only [gpr32, e1, vector_set!_getElem!_self]
                     rw [h12, lx_sw32]; exact hdat.store (by simp) (by decide) _)
      all_goals try wside h12
      ihave Hln := ptsN_of_bytes $$ Hln
      iapply hinc f (ln + 1) hcfg hrip (by linv hP) hj (by kept h0) (by kept h3)
        (by simp (disch := decide) only [gpr32, hgpr, e1, vector_set!_getElem!_self, lx_sw32]
            simp only [gpr32] at g13; rw [g13]; rfl)
        $$ Hc HC HΦ Hsrc HF HT HV HW
      iunfold lxAt; isplitr [Hpos Hln]
      · ipureintro; omega
      isplitl [Hpos]
      · iexact Hpos
      · iexact Hln
  · ihave Hs := lx_cstr $$ Hsrc
    have ha : Gr[0]! + 1#64 = src + BitVec.ofNat 64 (j + 1) := by rw [h0, lx_addN]
    xstep Hc with Hs (v := (bs ++ [0]).getD (j + 1) 0)
    all_goals try rw [ha]
    all_goals try exact (huser (j + 1) (by simp; omega)).canonical
    all_goals try exact hdat.load1 (by simp; omega)
    all_goals try exact hdat.readable hfit rfl (by simp; omega)
    xstep Hc
    split at hrip
    · iclear Hs
      iapply hinc f ln hcfg hrip (by linv hP) hj (by kept h0) (by kept h3)
        (by simp only [gpr32]; kept h13) $$ Hc HC HΦ Hsrc HF HT HV HW HL
    rename_i hb
    have hlt : j + 1 < bs.length := lb_lt (by omega) (by revert hb; bv_decide)
    xstep Hc
    iunfold lxAt at HL
    icases HL with ⟨%hkl, Hpos, Hln⟩
    rw [ptsN_eq_bytes 8 (G0[6]! + 8#64)]
    have hb2 : Gr[0]! + 2#64 = src + BitVec.ofNat 64 (j + 2) := by rw [h0, lx_addN]
    xstep Hc with Hpos writes (bytesOf 8 (src + BitVec.ofNat 64 (j + 2)))
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_self]; rw [hb2]; wside8 h12)
    all_goals try (rw [hb2]; wside8 h12)
    all_goals try wside8 h12
    ihave Hpos := ptsN_of_bytes $$ Hpos
    xstep Hc with Hs (v := (bs ++ [0]).getD (j + 2) 0)
    all_goals try rw [hb2]
    all_goals try exact (huser (j + 2) (by simp; omega)).canonical
    all_goals try exact hdat.load1 (by simp; omega)
    all_goals try exact hdat.readable hfit rfl (by simp; omega)
    xstep Hc
    iclear Hs
    iapply hT (by omega) f ln hcfg hrip (by linv hP) (by omega)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
          bv_decide)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
          exact hb2)
      (by simp only [gpr32]; kept h13) $$ Hc HC HΦ Hsrc HF HT HV HW
    iunfold lxAt; isplitr [Hpos Hln]
    · ipureintro; omega
    isplitl [Hpos]
    · iexact Hpos
    · iexact Hln

theorem lx_bl (hpr' : pm'.r = true) {o : Nat}
    (hT : ∀ k, o < k → LxSt E Φ ra dq' pm' pm fa fn src bs G0 0x401450#64 k) :
    ∀ n j, j + n = bs.length → o ≤ j → LxBl E Φ ra dq' pm' pm fa fn src bs G0 0x40152e#64 j := by
  intro n
  induction n with
  | zero => intro j hj _ f ln _ _ _ hj'; omega
  | succ n ih =>
    intro j hj hoj
    exact lx_bl_step hpr' (fun _ => hT _ (by omega))
      (lx_binc hpr' (hT _ (by omega)) (fun _ => ih (j + 1) (by omega) (by omega)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x4014e0`: a `/` at `src + o`, maybe starting a comment. -/
theorem lx_cmt (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4014e0#64)
    (hP : LInv G0 (f .GPR)) {o : Nat} {ln : BitVec 32}
    (hal : G0[4]!.toNat % 16 = 8) (hsl : 1896 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hol : o < bs.length) (hs : (bs ++ [0]).getD o 0 = 0x2f#8)
    (h5 : (f .GPR)[5]! = src + BitVec.ofNat 64 o) (h13 : gpr32 f 13 = ln)
    (hT : ∀ k, o < k → LxSt E Φ ra dq' pm' pm fa fn src bs G0 0x401450#64 k) :
    ⊢ lxBody E Φ ra dq' pm' pm fa fn src bs G0 f o ln := by
  iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL
  generalize hG : f .GPR = Gr at *
  simp only [gpr32, hG] at h13
  have h12 := hP.h12
  ihave Hs := lx_cstr $$ Hsrc
  have ha : Gr[5]! + 1#64 = src + BitVec.ofNat 64 (o + 1) := by rw [h5, lx_addN]
  xstep Hc with Hs (v := (bs ++ [0]).getD (o + 1) 0)
  all_goals try rw [ha]
  all_goals try exact (huser (o + 1) (by simp; omega)).canonical
  all_goals try exact hdat.load1 (by simp; omega)
  all_goals try exact hdat.readable hfit rfl (by simp; omega)
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hb1
    have hlt : o + 1 < bs.length := lb_lt (by omega) (by revert hb1; bv_decide)
    iclear Hs
    iunfold lxAt at HL
    icases HL with ⟨%hkl, Hpos, Hln⟩
    rw [ptsN_eq_bytes 8 (G0[6]! + 8#64)]
    xstep Hc with Hpos (v := src + BitVec.ofNat 64 o)
    all_goals try rw [h12]
    all_goals try (exact (user_canonical0 (by simp) huser))
    all_goals try (exact hdat.lxLoad8 hfit)
    all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp))
    ihave Hpos := ptsN_of_bytes $$ Hpos
    ihave Hs := lx_cstr $$ Hsrc
    xstep Hc with Hs (v := (bs ++ [0]).getD o 0)
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_self, BitVec.add_zero])
    all_goals try exact (huser o (by simp; omega)).canonical
    all_goals try exact hdat.load1 (by simp; omega)
    all_goals try exact hdat.readable hfit rfl (by simp; omega)
    iclear Hs
    have e1 := hgpr
    xstep Hc
    xstep Hc
    split at hrip
    · rename_i hb; exfalso; revert hb
      simp (disch := decide) only [e1, vector_set!_getElem!_ne, vector_set!_getElem!_self, hs]
      decide
    xstep Hc
    xstep Hc
    split at hrip
    · rename_i hb; exfalso; revert hb
      simp (disch := decide) only [e1, vector_set!_getElem!_ne, vector_set!_getElem!_self, hs]
      decide
    xstep Hc
    xstep Hc
    iapply lx_ll hpr' hT (bs.length - o) o (by omega) (Nat.le_refl o) f ln hcfg hrip (by linv hP) hol
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
          rw [lx_addN])
      (by simp only [gpr32]; kept h13) $$ Hc HC HΦ Hsrc HF HT HV HW
    iunfold lxAt; isplitr [Hpos Hln]
    · ipureintro; omega
    isplitl [Hpos]
    · iexact Hpos
    · iexact Hln
  iclear Hs
  xstep Hc
  xstep Hc
  split at hrip
  · xstep Hc
    have g13 : gpr32 f 13 = ln := by simp only [gpr32]; kept h13
    iunfold cpVarsF at HV
    icases HV with ⟨Hfn, ⟨%w, Hcl⟩, HJ0⟩
    rw [ptsN_eq_bytes 4 (&cur_line#64)]
    xstep Hc with Hcl writes (bytesOf 4 ln)
    all_goals try cside
    all_goals try (rw [g13]; cside)
    ihave Hcl := ptsN_of_bytes $$ Hcl
    ihave HV : cpVarsF fa $$ [Hfn Hcl HJ0]
    · iunfold cpVarsF; iframe Hfn HJ0; iexists _; iexact Hcl
    xstep Hc
    xstep Hc
    split at hrip
    · iapply lx_dec hpr' hcfg hrip (by linv hP) hal (by kept h5)
        (by simp only [gpr32]; kept h13) $$ Hc HC HΦ Hsrc HF HT HV HW HL
    · iapply lx_tail hpr' hcfg hrip (by linv hP) hal hsl hbs (by rw [hs]; decide) (by kept h5)
        (by simp only [gpr32]; kept h13) $$ Hc HC HΦ Hsrc HF HT HV HW HL
  rename_i hb2
  have hlt : o + 1 < bs.length := lb_lt (by omega) (by revert hb2; bv_decide)
  have hb2' : Gr[5]! + 2#64 = src + BitVec.ofNat 64 (o + 2) := by rw [h5, lx_addN]
  xstep Hc
  iunfold lxAt at HL
  icases HL with ⟨%hkl, Hpos, Hln⟩
  rw [ptsN_eq_bytes 8 (G0[6]! + 8#64)]
  xstep Hc with Hpos writes (bytesOf 8 (src + BitVec.ofNat 64 (o + 2)))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_self]; rw [hb2']; wside8 h12)
  all_goals try (rw [hb2']; wside8 h12)
  all_goals try wside8 h12
  ihave Hpos := ptsN_of_bytes $$ Hpos
  ihave Hs := lx_cstr $$ Hsrc
  xstep Hc with Hs (v := (bs ++ [0]).getD (o + 2) 0)
  all_goals try rw [hb2']
  all_goals try exact (huser (o + 2) (by simp; omega)).canonical
  all_goals try exact hdat.load1 (by simp; omega)
  all_goals try exact hdat.readable hfit rfl (by simp; omega)
  iclear Hs
  have g3 : BitVec.setWidth 8 (f .GPR)[3]! = (bs ++ [0]).getD (o + 2) 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_decide
  have g0 : (f .GPR)[0]! = src + BitVec.ofNat 64 (o + 2) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact hb2'
  have g5 : (f .GPR)[5]! = src + BitVec.ofNat 64 o := by kept h5
  have g13 : BitVec.setWidth 32 (f .GPR)[13]! = ln := by kept h13
  have gP : LInv G0 (f .GPR) := by linv hP
  clear hgpr
  generalize hF : f .GPR = Fr at *
  ihave HL : lxAt G0[6]! src bs (o + 2) ln $$ [Hpos Hln]
  · iunfold lxAt; isplitr [Hpos Hln]
    · ipureintro; omega
    isplitl [Hpos]
    · iexact Hpos
    · iexact Hln
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hb3
    have hlt3 : o + 2 < bs.length := lb_lt (by omega) (by rw [← g3]; revert hb3; bv_decide)
    iapply lx_bl hpr' hT (bs.length - (o + 2)) (o + 2) (by omega) (by omega) f ln hcfg hrip
      (by linv gP) hlt3 (by kept g0) (by kept g3) (by simp only [gpr32]; kept g13)
      $$ Hc HC HΦ Hsrc HF HT HV HW HL
  xstep Hc
  xstep Hc
  have c13 : gpr32 f 13 = ln := by simp only [gpr32]; kept g13
  iunfold cpVarsF at HV
  icases HV with ⟨Hfn, ⟨%w, Hcl⟩, HJ0⟩
  rw [ptsN_eq_bytes 4 (&cur_line#64)]
  xstep Hc with Hcl writes (bytesOf 4 ln)
  all_goals try cside
  all_goals try (rw [c13]; cside)
  ihave Hcl := ptsN_of_bytes $$ Hcl
  ihave HV : cpVarsF fa $$ [Hfn Hcl HJ0]
  · iunfold cpVarsF; iframe Hfn HJ0; iexists _; iexact Hcl
  xstep Hc
  xstep Hc
  xstep Hc
  split at hrip
  · iapply lx_eof hpr' hcfg hrip (by linv gP) (by omega)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
          exact g0)
      (by simp only [gpr32]; kept g13) $$ Hc HC HΦ Hsrc HF HT HV HW HL
  · rename_i hb4
    iapply lx_disp hpr' hcfg hrip (by linv gP) hal hsl hbs (by omega) ?_ (by kept g3)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
          exact g0)
      (by simp only [gpr32]; kept g13) $$ Hc HC HΦ Hsrc HF HT HV HW HL
    rw [← g3]; revert hb4
    try simp (disch := decide) only [hgpr, Functions.RAX, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x40146e`: step over the blank at `src + o`. -/
theorem lx_ws_adv (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40146e#64)
    (hP : LInv G0 (f .GPR)) {o : Nat} {ln : BitVec 32} (hol : o < bs.length)
    (h5 : (f .GPR)[5]! = src + BitVec.ofNat 64 o) (h13 : gpr32 f 13 = ln)
    (hW : (bs ++ [0]).getD (o + 1) 0 ≠ 0 → LxSt E Φ ra dq' pm' pm fa fn src bs G0 0x401460#64 (o + 1))
    (hQ : LxSt E Φ ra dq' pm' pm fa fn src bs G0 0x401485#64 (o + 1)) :
    ⊢ lxBody E Φ ra dq' pm' pm fa fn src bs G0 f o ln := by
  iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL
  generalize hG : f .GPR = Gr at *
  simp only [gpr32, hG] at h13
  have h12 := hP.h12
  have ha : Gr[5]! + 1#64 = src + BitVec.ofNat 64 (o + 1) := by rw [h5, lx_addN]
  xstep Hc
  iunfold lxAt at HL
  icases HL with ⟨%hkl, Hpos, Hln⟩
  rw [ptsN_eq_bytes 8 (G0[6]! + 8#64)]
  xstep Hc with Hpos writes (bytesOf 8 (src + BitVec.ofNat 64 (o + 1)))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_self]; rw [ha]; wside8 h12)
  all_goals try (rw [ha]; wside8 h12)
  all_goals try wside8 h12
  ihave Hpos := ptsN_of_bytes $$ Hpos
  ihave Hs := lx_cstr $$ Hsrc
  xstep Hc with Hs (v := (bs ++ [0]).getD (o + 1) 0)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_self, BitVec.add_zero]; rw [ha])
  all_goals try rw [BitVec.add_zero, ha]
  all_goals try rw [ha]
  all_goals try exact (huser (o + 1) (by simp; omega)).canonical
  all_goals try exact hdat.load1 (by simp; omega)
  all_goals try exact hdat.readable hfit rfl (by simp; omega)
  iclear Hs
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have g3 : BitVec.setWidth 8 (f .GPR)[3]! = (bs ++ [0]).getD (o + 1) 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e1, e2, gpr32]
    bv_decide
  have g5 : (f .GPR)[5]! = src + BitVec.ofNat 64 (o + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e1, e2, gpr32]
    exact ha
  have g13 : BitVec.setWidth 32 (f .GPR)[13]! = ln := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e1, e2, gpr32]
    exact h13
  have g2 : (f .GPR)[2]! = BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 ((bs ++ [0]).getD (o + 1) 0)) - 9#32) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e1, e2, gpr32]
    bv_decide
  have gP : LInv G0 (f .GPR) := by linv hP
  clear hgpr e1 e2
  generalize hF : f .GPR = Fr at *
  ihave HL : lxAt G0[6]! src bs (o + 1) ln $$ [Hpos Hln]
  · iunfold lxAt; isplitr [Hpos Hln]
    · ipureintro; omega
    isplitl [Hpos]
    · iexact Hpos
    · iexact Hln
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hb
    iapply hW ?_ f ln hcfg hrip (by linv gP) (by omega) (by kept g3) (by kept g5)
      (by simp only [gpr32]; kept g13) $$ Hc HC HΦ Hsrc HF HT HV HW HL
    revert hb
    simp (disch := decide) only [gpr32, hF, g2]
    bv_decide
  · iapply hQ f ln hcfg hrip (by linv gP) (by omega) (by kept g3) (by kept g5)
      (by simp only [gpr32]; kept g13) $$ Hc HC HΦ Hsrc HF HT HV HW HL

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x401460`: the blank at `src + o`, counting newlines. -/
theorem lx_ws (hpr' : pm'.r = true) {o : Nat} (hc0 : (bs ++ [0]).getD o 0 ≠ 0)
    (hW : (bs ++ [0]).getD (o + 1) 0 ≠ 0 → LxSt E Φ ra dq' pm' pm fa fn src bs G0 0x401460#64 (o + 1))
    (hQ : LxSt E Φ ra dq' pm' pm fa fn src bs G0 0x401485#64 (o + 1)) :
    LxSt E Φ ra dq' pm' pm fa fn src bs G0 0x401460#64 o := by
  intro f ln hcfg hrip hP hol h3 h5 h13
  have hlt : o < bs.length := lb_lt hol hc0
  iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL
  generalize hG : f .GPR = Gr at *
  simp only [gpr32, hG] at h13
  have h12 := hP.h12
  xstep Hc
  xstep Hc
  split at hrip
  · iapply lx_ws_adv hpr' hcfg hrip (by linv hP) hlt (by kept h5) (by simp only [gpr32]; kept h13)
      hW hQ $$ Hc HC HΦ Hsrc HF HT HV HW HL
  have g13 : gpr32 f 13 = ln := by simp only [gpr32]; kept h13
  xstep Hc
  have e1 := hgpr
  rw [g13] at e1
  iunfold lxAt at HL
  icases HL with ⟨%hkl, Hpos, Hln⟩
  rw [ptsN_eq_bytes 4 (G0[6]! + 24#64)]
  xstep Hc with Hln writes (bytesOf 4 (ln + 1))
  all_goals try (simp (disch := decide) only [gpr32, e1, vector_set!_getElem!_self]; rw [lx_sw32, h13]; wside h12)
  all_goals try wside h12
  all_goals try (simp (disch := decide) only [gpr32, e1, vector_set!_getElem!_self]
                 rw [h12, lx_sw32]; exact hdat.store (by simp) (by decide) _)
  ihave Hln := ptsN_of_bytes $$ Hln
  iapply lx_ws_adv (ln := ln + 1) hpr' hcfg hrip (by linv hP) hlt (by kept h5)
    (by simp (disch := decide) only [gpr32, hgpr, e1, vector_set!_getElem!_self, lx_sw32]
        simp only [gpr32] at g13; rw [g13]; rfl)
    hW hQ $$ Hc HC HΦ Hsrc HF HT HV HW
  iunfold lxAt; isplitr [Hpos Hln]
  · ipureintro; omega
  isplitl [Hpos]
  · iexact Hpos
  · iexact Hln

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x401485`: more blanks, a comment, or the start of a token. -/
theorem lx_p (hpr' : pm'.r = true) {o : Nat}
    (hal : G0[4]!.toNat % 16 = 8) (hsl : 1896 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hW : (bs ++ [0]).getD o 0 ≠ 0 → LxSt E Φ ra dq' pm' pm fa fn src bs G0 0x401460#64 o)
    (hT : ∀ k, o < k → LxSt E Φ ra dq' pm' pm fa fn src bs G0 0x401450#64 k) :
    LxSt E Φ ra dq' pm' pm fa fn src bs G0 0x401485#64 o := by
  intro f ln hcfg hrip hP hol h3 h5 h13
  iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL
  generalize hG : f .GPR = Gr at *
  simp only [gpr32, hG] at h13
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hb
    iapply hW ?_ f ln hcfg hrip (by linv hP) hol (by kept h3) (by kept h5)
      (by simp only [gpr32]; kept h13) $$ Hc HC HΦ Hsrc HF HT HV HW HL
    rw [← h3]; revert hb; bv_decide
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hb
    have hs : (bs ++ [0]).getD o 0 = 0x2f#8 := by rw [← h3]; revert hb; bv_decide
    iapply lx_cmt hpr' hcfg hrip (by linv hP) hal hsl hbs (lb_lt hol (by rw [hs]; decide)) hs
      (by kept h5) (by simp only [gpr32]; kept h13) hT $$ Hc HC HΦ Hsrc HF HT HV HW HL
  · iapply lx_pe hpr' hcfg hrip (by linv hP) hal hsl hbs hol (by kept h3) (by kept h5)
      (by simp only [gpr32]; kept h13) $$ Hc HC HΦ Hsrc HF HT HV HW HL

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x401450`: blank or not. -/
theorem lx_top (hpr' : pm'.r = true) {o : Nat}
    (hW : (bs ++ [0]).getD o 0 ≠ 0 → LxSt E Φ ra dq' pm' pm fa fn src bs G0 0x401460#64 o)
    (hQ : LxSt E Φ ra dq' pm' pm fa fn src bs G0 0x401485#64 o) :
    LxSt E Φ ra dq' pm' pm fa fn src bs G0 0x401450#64 o := by
  intro f ln hcfg hrip hP hol h3 h5 h13
  iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL
  generalize hG : f .GPR = Gr at *
  simp only [gpr32, hG] at h13
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  xstep Hc
  split at hrip
  · iapply hQ f ln hcfg hrip (by linv hP) hol (by kept h3) (by kept h5)
      (by simp only [gpr32]; kept h13) $$ Hc HC HΦ Hsrc HF HT HV HW HL
  · rename_i hb
    xstep Hc
    iapply hW ?_ f ln hcfg hrip (by linv hP) hol (by kept h3) (by kept h5)
      (by simp only [gpr32]; kept h13) $$ Hc HC HΦ Hsrc HF HT HV HW HL
    rw [← h3]; revert hb
    simp (disch := decide) only [gpr32, hgpr, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_decide

/-- Every state of the blank and comment skipping, by induction on the bytes left. -/
theorem lx_all (hpr' : pm'.r = true)
    (hal : G0[4]!.toNat % 16 = 8) (hsl : 1896 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30) :
    ∀ d o, bs.length + 1 ≤ o + d →
      ((bs ++ [0]).getD o 0 ≠ 0 → LxSt E Φ ra dq' pm' pm fa fn src bs G0 0x401460#64 o) ∧
      LxSt E Φ ra dq' pm' pm fa fn src bs G0 0x401485#64 o ∧
      LxSt E Φ ra dq' pm' pm fa fn src bs G0 0x401450#64 o := by
  intro d
  induction d with
  | zero =>
    intro o ho
    refine ⟨fun _ f _ _ _ _ hol => ?_, fun f _ _ _ _ hol => ?_, fun f _ _ _ _ hol => ?_⟩ <;> omega
  | succ d ih =>
    intro o ho
    have hT : ∀ k, o < k → LxSt E Φ ra dq' pm' pm fa fn src bs G0 0x401450#64 k :=
      fun k hk => (ih k (by omega)).2.2
    have hW : (bs ++ [0]).getD o 0 ≠ 0 → LxSt E Φ ra dq' pm' pm fa fn src bs G0 0x401460#64 o :=
      fun hc0 => lx_ws hpr' hc0 (ih (o + 1) (by omega)).1 (ih (o + 1) (by omega)).2.1
    have hQ := lx_p hpr' hal hsl hbs hW hT
    exact ⟨hW, hQ, lx_top hpr' hW hQ⟩

end

end SafeJIT.X86.Sep

