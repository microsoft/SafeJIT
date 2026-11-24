/-
`lex`'s identifier scan (`0x4015c3`): advance over `[A-Za-z0-9_$]`, storing the position, then
store a kind-3 token.
-/
import SafeJIT.X86.Sep.CompLexBase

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

/-- The identifier loop at `0x4015ea`, at `src + j`, from `src + o`. -/
def lxIdAt (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (pm : Perm)
    (fa : Addr) (fn : List Byte) (src : Addr) (bs : List Byte) (G0 : Vector (BitVec 64) 16)
    (o j : Nat) : Prop :=
  ∀ f ln, Cfg f → f .RIP = 0x4015ea#64 → LInv G0 (f .GPR) → (f .GPR)[0]! = src + BitVec.ofNat 64 j →
    (f .GPR)[5]! = src + BitVec.ofNat 64 o → gpr32 f 13 = ln → (f .GPR)[1]! = 0x3ffffff43ffffff#64 →
    o ≤ j → j ≤ bs.length → ⊢ lxBody E Φ ra dq' pm' pm fa fn src bs G0 f j ln

set_option maxHeartbeats 8000000 in
/-- `0x401604`: the identifier `src + o … src + j`. -/
theorem lx_id_done (hpr' : pm'.r = true) {f : Regs} {o j : Nat} {ln : BitVec 32} (hcfg : Cfg f)
    (hrip : f .RIP = 0x401604#64) (hP : LInv G0 (f .GPR)) (h0 : (f .GPR)[0]! = src + BitVec.ofNat 64 j)
    (h5 : (f .GPR)[5]! = src + BitVec.ofNat 64 o) (h13 : gpr32 f 13 = ln) (hoj : o ≤ j)
    (hj : j ≤ bs.length) : ⊢ lxBody E Φ ra dq' pm' pm fa fn src bs G0 f j ln := by
  iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL
  generalize hG : f .GPR = Gr at *
  simp only [gpr32, hG] at h13
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have e3 := hgpr
  xstep Hc
  xstep Hc
  iapply (lx_fin (tk := ⟨3#32, o, j - o, ln, 0#64, 0#64, []⟩) hpr' hcfg hrip (by linv hP) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ⟨(by simp; omega), (by simp)⟩) $$ Hc HF HT HV HW HL
  all_goals try (ileft; ipureintro; decide)
  all_goals simp (disch := decide) only [gpr32, hgpr, e3, hzmm, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, lx_zmm0, h0, h5, h13, lx_sub32 hoj, lx_sw32]
  all_goals try rfl
  ileft; ipureintro; decide
  all_goals done

set_option maxHeartbeats 8000000 in
/-- `0x4015e1`: advance past the identifier character at `src + j`. -/
theorem lx_id_adv (hpr' : pm'.r = true) {f : Regs} {o j : Nat} {ln : BitVec 32} (hcfg : Cfg f)
    (hrip : f .RIP = 0x4015e1#64) (hP : LInv G0 (f .GPR)) (h0 : (f .GPR)[0]! = src + BitVec.ofNat 64 j)
    (h5 : (f .GPR)[5]! = src + BitVec.ofNat 64 o) (h13 : gpr32 f 13 = ln)
    (h1 : (f .GPR)[1]! = 0x3ffffff43ffffff#64) (hoj : o ≤ j) (hj : j < bs.length)
    (hnext : lxIdAt E Φ ra dq' pm' pm fa fn src bs G0 o (j + 1)) :
    ⊢ lxBody E Φ ra dq' pm' pm fa fn src bs G0 f j ln := by
  iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL
  generalize hG : f .GPR = Gr at *
  simp only [gpr32, hG] at h13
  have h12 := hP.h12
  xstep Hc
  have e1 := hgpr
  iunfold lxAt at HL
  icases HL with ⟨%hjl, Hpos, Hln⟩
  rw [ptsN_eq_bytes 8 (G0[6]! + 8#64)]
  xstep Hc with Hpos writes (bytesOf 8 (src + BitVec.ofNat 64 (j + 1)))
  all_goals try (rw [h0, lx_addN]; wside8 h12)
  all_goals try wside8 h12
  ihave Hpos := ptsN_of_bytes $$ Hpos
  iapply (hnext f ln hcfg hrip (by linv hP)
    (by simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_self]; rw [h0, lx_addN])
    (by kept h5) (by simp only [gpr32]; kept h13)
    (by kept h1) (by omega) hj) $$ Hc HC HΦ Hsrc HF HT HV HW
  · iunfold lxAt; isplitr [Hpos Hln]
    · ipureintro; omega
    isplitl [Hpos]
    · iexact Hpos
    · iexact Hln

set_option maxHeartbeats 8000000 in
/-- `0x4015ea`: one iteration of the identifier loop. -/
theorem lx_id_step (hpr' : pm'.r = true) (o j : Nat)
    (hnext : j < bs.length → lxIdAt E Φ ra dq' pm' pm fa fn src bs G0 o (j + 1)) :
    lxIdAt E Φ ra dq' pm' pm fa fn src bs G0 o j := by
  intro f ln hcfg hrip hP h0 h5 h13 h1 hoj hj
  iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL
  ihave Hs := lx_cstr $$ Hsrc
  generalize hG : f .GPR = Gr at *
  simp only [gpr32, hG] at h13
  xstep Hc with Hs (v := (bs ++ [0]).getD j 0)
  all_goals try rw [h0]
  · exact (huser j (by simp; omega)).canonical
  · exact hdat.load1 (by simp; omega)
  · exact hdat.readable hfit rfl (by simp; omega)
  generalize hv : (bs ++ [0]).getD j 0 = c at *
  xstep Hc
  have e1 := hgpr
  xstep Hc
  split at hrip
  · iapply lx_id_done (G0 := G0) hpr' hcfg hrip (by linv hP) (by kept h0) (by kept h5)
      (by simp only [gpr32]; kept h13) hoj hj
      $$ Hc HC HΦ Hsrc HF HT HV HW HL
  rename_i hc1
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hc2
    xstep Hc
    have e2 := hgpr
    xstep Hc
    xstep Hc
    split at hrip
    · iapply lx_id_done (G0 := G0) hpr' hcfg hrip (by linv hP) (by kept h0) (by kept h5)
        (by simp only [gpr32]; kept h13) hoj hj
        $$ Hc HC HΦ Hsrc HF HT HV HW HL
    · have hlt : j < bs.length := lb_lt hj (by rw [hv]; intro h; subst h; revert hc2; decide)
      iapply lx_id_adv (G0 := G0) hpr' hcfg hrip (by linv hP) (by kept h0) (by kept h5)
        (by simp only [gpr32]; kept h13) (by kept h1) hoj hlt (hnext hlt)
        $$ Hc HC HΦ Hsrc HF HT HV HW HL
  rename_i hc2
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hc3
    have hlt : j < bs.length := lb_lt hj (by rw [hv]; intro h; subst h; revert hc3; decide)
    iapply lx_id_adv (G0 := G0) hpr' hcfg hrip (by linv hP) (by kept h0) (by kept h5)
      (by simp only [gpr32]; kept h13) (by kept h1) hoj hlt (hnext hlt)
      $$ Hc HC HΦ Hsrc HF HT HV HW HL
  rename_i hc3
  have e2 := hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hc4
    simp (disch := decide) only [gpr32, e2, vector_set!_getElem!_self] at hc4
    have hlt : j < bs.length := lb_lt hj (by rw [hv]; intro h; subst h; revert hc4; decide)
    iapply lx_id_adv (G0 := G0) hpr' hcfg hrip (by linv hP) (by kept h0) (by kept h5)
      (by simp only [gpr32]; kept h13) (by kept h1) hoj hlt (hnext hlt)
      $$ Hc HC HΦ Hsrc HF HT HV HW HL
  · iapply lx_id_done (G0 := G0) hpr' hcfg hrip (by linv hP) (by kept h0) (by kept h5)
      (by simp only [gpr32]; kept h13) hoj hj
      $$ Hc HC HΦ Hsrc HF HT HV HW HL

theorem lx_id_loop (hpr' : pm'.r = true) (o : Nat) :
    ∀ n j, j + n = bs.length → lxIdAt E Φ ra dq' pm' pm fa fn src bs G0 o j := by
  intro n
  induction n with
  | zero => intro j hj; exact lx_id_step hpr' o j (fun h => by omega)
  | succ n ih => intro j hj; exact lx_id_step hpr' o j (fun _ => ih (j + 1) (by omega))

set_option maxHeartbeats 8000000 in
/-- `0x4015c3`: the identifier scan, starting at the token start `src + o`. -/
theorem lx_id (hpr' : pm'.r = true) {f : Regs} {o : Nat} {ln : BitVec 32} (hcfg : Cfg f)
    (hrip : f .RIP = 0x4015c3#64) (hP : LInv G0 (f .GPR))
    (h5 : (f .GPR)[5]! = src + BitVec.ofNat 64 o) (h13 : gpr32 f 13 = ln) :
    ⊢ lxBody E Φ ra dq' pm' pm fa fn src bs G0 f o ln := by
  iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL
  generalize hG : f .GPR = Gr at *
  simp only [gpr32, hG] at h13
  have h12 := hP.h12
  iunfold lxAt at HL
  icases HL with ⟨%hol, Hpos, Hln⟩
  rw [ptsN_eq_bytes 8 (G0[6]! + 8#64)]
  xstep Hc
  xstep Hc with Hpos (v := src + BitVec.ofNat 64 o)
  all_goals try rw [h12]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.lxLoad8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp))
  xstep Hc
  ihave Hpos := ptsN_of_bytes $$ Hpos
  iapply (lx_id_loop hpr' o (bs.length - o) o (by omega) f ln hcfg hrip (by linv hP)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self])
    (by kept h5) (by simp only [gpr32]; kept h13)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]) (Nat.le_refl o) hol)
    $$ Hc HC HΦ Hsrc HF HT HV HW
  iunfold lxAt; isplitr [Hpos Hln]
  · ipureintro; exact hol
  isplitl [Hpos]
  · iexact Hpos
  · iexact Hln

end

end SafeJIT.X86.Sep
