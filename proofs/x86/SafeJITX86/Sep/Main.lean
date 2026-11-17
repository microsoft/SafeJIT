/-
**`main`** (`0x401030`): the prologue (saving RBX, RBP, R12–R14), `argc ≤ 1` (`usage`), and the
option loop from its first argument (`SafeJITX86.Sep.MainHead`), proving `main_spec`.
-/
import SafeJITX86.SpecParam
import SafeJITX86.Sep.MainHead

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `main`'s frame: the loop's stack, then the five saved-register slots. -/
theorem mn_unstack {S : Addr} (hsl : 8 * (mW + 6) ≤ S.toNat) :
    slots (mnLo S) (mW + 6) ⊢ slots (mnLo S) (mW + 1) ∗ slots (S - 40) 1 ∗ slots (S - 32) 1 ∗
      slots (S - 24) 1 ∗ slots (S - 16) 1 ∗ slots (S - 8) 1 := by
  have hm := mn_mW
  iintro Hs
  ihave ⟨Hs, H14⟩ := (slots_split (b := S - 8) (mW + 5) 1 (by rw [mn_hi 4 (by omega) hsl]; rfl)).1 $$ Hs
  ihave ⟨Hs, H13⟩ := (slots_split (b := S - 16) (mW + 4) 1 (by rw [mn_hi 3 (by omega) hsl]; rfl)).1 $$ Hs
  ihave ⟨Hs, H12⟩ := (slots_split (b := S - 24) (mW + 3) 1 (by rw [mn_hi 2 (by omega) hsl]; rfl)).1 $$ Hs
  ihave ⟨Hs, H5⟩ := (slots_split (b := S - 32) (mW + 2) 1 (by rw [mn_hi 1 (by omega) hsl]; rfl)).1 $$ Hs
  ihave ⟨Hs, H3⟩ := (slots_split (b := S - 40) (mW + 1) 1 (by rw [mn_hi 0 (by omega) hsl]; rfl)).1 $$ Hs
  iframe

theorem mn_bq {a : Addr} {p : Perm} {w : BitVec 64} :
    bytesAt a p (bytesOf 8 w) ⊢ bytesAt a p (qword w) := by rw [bytesOf_qword]

theorem mn_jle_t {x : BitVec 32} (h : x ≤ 1#32) :
    BitVec.ofBool (x - 1#32 == 0) = 1#1 ∨
      BitVec.ofBool (x - 1#32).msb ≠ BitVec.ofBool (x.ssubOverflow 1#32) := by bv_decide

theorem mn_jle_f {x : BitVec 32} (h1 : 1#32 < x) (h2 : x < 0x80000000#32) :
    ¬ (BitVec.ofBool (x - 1#32 == 0) = 1#1 ∨
      BitVec.ofBool (x - 1#32).msb ≠ BitVec.ofBool (x.ssubOverflow 1#32)) := by bv_decide

theorem mn_r12 (a x : BitVec 64) (n : Nat) (hx : x.setWidth 32 = BitVec.ofNat 32 (n + 2))
    (hn : n + 2 < 2 ^ 31) :
    a + BitVec.setWidth 64 (BitVec.setWidth 32 (x + 18446744073709551614#64)) <<< 3#2 + 16#64 =
      a + 8 + BitVec.ofNat 64 (8 * (n + 1)) := by
  have e : BitVec.setWidth 32 (x + 18446744073709551614#64) = BitVec.ofNat 32 n := by
    have : BitVec.setWidth 32 (x + 18446744073709551614#64) = x.setWidth 32 - 2#32 := by
      bv_decide
    rw [this, hx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.shiftLeft_eq', BitVec.toNat_add, BitVec.toNat_shiftLeft,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have : n < 2 ^ 32 := by omega
  simp only [Nat.mod_eq_of_lt this, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]
  rw [show (8 : BitVec 64).toNat = 8 from rfl]
  omega

theorem mn_argv_tl {pa : Perm} {a : Addr} {x : Addr × List Byte} {l : List (Addr × List Byte)} :
    mnArgv (G := G) pa a (x :: l) ⊢ mnArgv pa (a + 8) l := by
  simp only [mnArgv]; iintro ⟨-, -, -, H⟩; iexact H

theorem mn_fa0 {pa : Perm} : ⊢ mnFA (G := G) pa 0 := by
  unfold mnFA; ileft; ipureintro; rfl

section mn
variable [SafeJIT.Holds usage_spec.Stmt] [SafeJIT.Holds fprintf_spec.Stmt]
  [SafeJIT.Holds perror_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
  [SafeJIT.Holds fflush_spec.Stmt] [SafeJIT.Holds xmalloc_spec.Stmt]
  [SafeJIT.Holds fread_spec.Stmt] [SafeJIT.Holds fclose_spec.Stmt]
  [SafeJIT.Holds vm_init_spec.Stmt] [SafeJIT.Holds fopen_spec.Stmt]
  [SafeJIT.Holds fseek_spec.Stmt] [SafeJIT.Holds ftell_spec.Stmt]
  [SafeJIT.Holds strcmp_spec.Stmt] [SafeJIT.Holds strncmp_spec.Stmt] [SafeJIT.Holds atoi_spec.Stmt]

set_option hygiene false in
/-- Push a callee-saved register into its slot. -/
macro "mnpush " H:ident v:term:max : tactic => `(tactic| (
  xstep Hc with $H writes (bytesOf 8 $v)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [hS])
  all_goals try (rw [show S - 8 - 8 - 8 - 8 - 8 = S - 40 by bv_omega])
  all_goals try (rw [show S - 8 - 8 - 8 - 8 = S - 32 by bv_omega])
  all_goals try (rw [show S - 8 - 8 - 8 = S - 24 by bv_omega])
  all_goals try (rw [show S - 8 - 8 = S - 16 by bv_omega])
  all_goals try mside))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
spec_holds main_spec := by
  replace hrip : f .RIP = 0x401030#64 := hrip
  have hm := mn_mW
  generalize hG : f .GPR = Gr at *
  generalize hS : Gr[4]! = S at *
  iintro #HV #HP #HC #HΦ #HA HO HR Hvv HFo HW HGl Hcv HJ HD Hs Hra K
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := mn_code $$ Ht
  ihave ⟨Hs, H3, H5, H12, H13, H14⟩ := mn_unstack hsl $$ Hs
  ihave ⟨%w, H14⟩ := mn_unslot $$ H14
  ihave ⟨%w, H13⟩ := mn_unslot $$ H13
  ihave ⟨%w, H12⟩ := mn_unslot $$ H12
  ihave ⟨%w, H5⟩ := mn_unslot $$ H5
  ihave ⟨%w, H3⟩ := mn_unslot $$ H3
  mnpush H14 Gr[14]!
  xstep Hc
  mnpush H13 Gr[13]!
  mnpush H12 Gr[12]!
  mnpush H5 Gr[5]!
  mnpush H3 Gr[3]!
  ihave H14 := mn_bq $$ H14
  ihave H13 := mn_bq $$ H13
  ihave H12 := mn_bq $$ H12
  ihave H5 := mn_bq $$ H5
  ihave H3 := mn_bq $$ H3
  ihave HS : mnSaved S Gr $$ [H14 H13 H12 H5 H3]
  · isplitl [H14]; · iexact H14
    isplitl [H13]; · iexact H13
    isplitl [H12]; · iexact H12
    isplitl [H5]; · iexact H5
    iexact H3
  ihave K : mnK E Φ S ra dq' pm' Gr $$ [Hra K]
  · isplitl [Hra]; · iexact Hra
    iexact K
  have h4 : (f .GPR)[4]! = S - 40 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hS]; bv_omega
  have h14 : (f .GPR)[14]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have l7 : (f .GPR)[7]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have h6 : (f .GPR)[6]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have h15 : (f .GPR)[15]! = Gr[15]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have e7 : gpr32 f 7 = BitVec.ofNat 32 args.length := by simp only [gpr32, l7, h7]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  xstep Hc
  rw [e7] at hrip
  by_cases hL : args.length ≤ 1
  · rw [if_pos (mn_jle_t (by
      rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega))] at hrip
    unfold optSt
    icases HO with ⟨%b, %thr, %md, -, Ht, Hm⟩
    ihave #HΦ2 := HΦ $$ %(2 : Byte)
    subst hgpr
    iapply mn_usage hcfg hrip h4 h14 hal hsl hpa $$ Hc HC HA Hs Ht Hm HW HΦ2
  rw [if_neg (mn_jle_f (by rw [BitVec.lt_def]; simp only [BitVec.toNat_ofNat]; omega)
    (by rw [BitVec.lt_def]; simp only [BitVec.toNat_ofNat]; omega))] at hrip
  obtain ⟨a0, ⟨e1, s⟩, t', rfl⟩ : ∃ a0 p t', args = a0 :: p :: t' := by
    match args, hL with
    | a0 :: p :: t', _ => exact ⟨a0, p, t', rfl⟩
    | [], h | [_], h => exact absurd (by simp) h
  simp only [List.length_cons] at h7 hab hlen
  clear_stale
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have hg : mnRg (f .GPR) S (f .GPR)[3]! (Gr[6]! + 8) (mnHi (Gr[6]! + 8) t'.length) 0 Gr[6]!
      Gr[15]! := by
    rw [hgpr]
    refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4, h6,
        h14, h15]
    · rfl
    · exact mn_r12 _ _ _ (by rw [l7, h7]) hlen
    · rfl
  have hc : (Gr[6]! + 8).toNat + 8 * (t'.length + 1) < 2 ^ 64 := by bv_omega
  have hnd' : ∀ x ∈ (e1, s) :: t', ¬ Dbg x.2 := by simpa using hnd
  ihave #HA2 := mn_argv_tl $$ HA
  ihave #HFA := mn_fa0 (pa := pa)
  iapply mn_it hpr' hcfg hrip hg hal hsl hpa hc hnd' (mn_lat hpr' hal hsl hpa t') $$
    Hc HV HP HC HΦ HA HA2 HFA HO HR HW Hs
  isplitl [HFo]; · iexact HFo
  isplitl [Hvv]; · iexact Hvv
  isplitl [HGl]; · iexact HGl
  isplitl [Hcv]; · iexact Hcv
  isplitl [HJ]; · iexact HJ
  isplitl [HD]; · iexact HD
  isplitl [HS]; · iexact HS
  iexact K

end mn

end SafeJIT.X86.Sep
