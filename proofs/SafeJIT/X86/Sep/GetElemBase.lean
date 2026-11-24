import SafeJIT.X86.Sep.Intf.GetElem
import SafeJIT.X86.Sep.Intf.ToStr
import SafeJIT.X86.Sep.PropGetBase
import SafeJIT.X86.Bridges

set_option linter.unusedSectionVars false
/-! `rt_get_elem` (at `0x407ac0`, `src/runtime.c`) in the separation logic, on top of
`to_number_spec`, `to_string_spec`, `str_new_specL` and `js_error_spec`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `rt_get_elem`, `0x407ac0`–`0x407c4d`. -/
def geCode : List Byte :=
  [0x48, 0x89, 0xf8, 0x53, 0x48, 0x89, 0xfb, 0x48, 0xc1, 0xe8, 0x30, 0x48, 0x3d, 0xfc, 0xff, 0x00,
   0x00, 0x74, 0x2d, 0x48, 0xb8, 0xfe, 0xff, 0xff, 0xff, 0xff, 0xff, 0x05, 0x00, 0x48, 0x01, 0xf8,
   0x48, 0x83, 0xf8, 0x01, 0x0f, 0x86, 0x3d, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x03, 0x00, 0x00, 0x00,
   0x00, 0x00, 0xfa, 0xff, 0x5b, 0xc3, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x48, 0x21, 0xc3, 0x8b, 0x03, 0x83,
   0xf8, 0x01, 0x74, 0x7c, 0x85, 0xc0, 0x75, 0xd2, 0x48, 0x89, 0xf0, 0x48, 0xc1, 0xe8, 0x30, 0x48,
   0x3d, 0xf9, 0xff, 0x00, 0x00, 0x0f, 0x84, 0xed, 0x00, 0x00, 0x00, 0x48, 0x89, 0xf7, 0xe8, 0x4d,
   0xf2, 0xff, 0xff, 0x66, 0x0f, 0xef, 0xc9, 0x66, 0x0f, 0x2f, 0xc1, 0x72, 0xad, 0xf2, 0x0f, 0x10,
   0x0d, 0xfb, 0x19, 0x01, 0x00, 0x66, 0x0f, 0x2f, 0xc8, 0x76, 0x9f, 0xf2, 0x48, 0x0f, 0x2c, 0xd0,
   0x66, 0x0f, 0xef, 0xc9, 0x89, 0xd0, 0x89, 0xd2, 0xf2, 0x48, 0x0f, 0x2a, 0xca, 0x66, 0x0f, 0x2e,
   0xc1, 0x7a, 0x87, 0x75, 0x85, 0x0f, 0x1f, 0x00, 0x3b, 0x43, 0x04, 0x0f, 0x83, 0x79, 0xff, 0xff,
   0xff, 0x48, 0x8d, 0x7c, 0x03, 0x08, 0xbe, 0x01, 0x00, 0x00, 0x00, 0xe8, 0x50, 0xe5, 0xff, 0xff,
   0x5b, 0x48, 0xba, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xfc, 0xff, 0x48, 0x09, 0xd0, 0xc3, 0x90,
   0x48, 0x89, 0xf0, 0x48, 0xc1, 0xe8, 0x30, 0x48, 0x3d, 0xf9, 0xff, 0x00, 0x00, 0x74, 0x69, 0x48,
   0x89, 0xf7, 0xe8, 0xd9, 0xf1, 0xff, 0xff, 0x66, 0x0f, 0xef, 0xc9, 0x66, 0x0f, 0x2f, 0xc1, 0x0f,
   0x82, 0x35, 0xff, 0xff, 0xff, 0xf2, 0x0f, 0x10, 0x0d, 0x83, 0x19, 0x01, 0x00, 0x66, 0x0f, 0x2f,
   0xc8, 0x0f, 0x86, 0x23, 0xff, 0xff, 0xff, 0xf2, 0x48, 0x0f, 0x2c, 0xd0, 0x66, 0x0f, 0xef, 0xc9,
   0x89, 0xd0, 0x89, 0xd2, 0xf2, 0x48, 0x0f, 0x2a, 0xca, 0x66, 0x0f, 0x2e, 0xc1, 0x0f, 0x8a, 0x07,
   0xff, 0xff, 0xff, 0x0f, 0x85, 0x01, 0xff, 0xff, 0xff, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x3b, 0x43, 0x04, 0x0f, 0x83, 0xf1, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x53, 0x10, 0x5b, 0x48, 0x8b,
   0x04, 0xc2, 0xc3, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x89, 0xf0, 0x85, 0xf6, 0x79, 0xe2, 0xe9, 0xd7,
   0xfe, 0xff, 0xff, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x89, 0xf0, 0x85, 0xf6, 0x0f, 0x89, 0x46, 0xff,
   0xff, 0xff, 0xe9, 0xc3, 0xfe, 0xff, 0xff, 0x48, 0x89, 0xf7, 0xe8, 0x21, 0xe7, 0xff, 0xff, 0x48,
   0x89, 0xdf, 0x48, 0x89, 0xc1, 0xe8, 0xb6, 0xf0, 0xff, 0xff, 0x48, 0x8d, 0x51, 0x08, 0xbf, 0xa8,
   0x8a, 0x41, 0x00, 0x48, 0x89, 0xc6, 0x31, 0xc0, 0xe8, 0xa3, 0xe3, 0xff, 0xff]

variable [G : EngineGS]

theorem ge_code : textCode ⊢ codeAt 0x407ac0#64 geCode := textCode_code (by decide +kernel)

theorem ge_slot {a : Addr} {w : BitVec 64} : bytesAt a rwPerm (qword w) ⊢ slots a 1 := by
  iintro H
  rw [← bytesOf_qword]
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

theorem ge_b16 {sp : Addr} {nj : Nat} (hsl : 8 * geWx nj ≤ sp.toNat) :
    sp - BitVec.ofNat 64 (8 * geWx nj) = sp - 16 - BitVec.ofNat 64 (8 * tnWx nj) := by
  unfold geWx at hsl ⊢; bv_omega

/-- `rt_get_elem`'s frame below its saved RBX: its callees' words and their return-address slot. -/
theorem ge_split {sp : Addr} {nj : Nat} (hsl : 8 * geWx nj ≤ sp.toNat) :
    slots (sp - BitVec.ofNat 64 (8 * geWx nj)) (tnWx nj + 1) ⊣⊢
      slots (sp - 16 - BitVec.ofNat 64 (8 * tnWx nj)) (tnWx nj) ∗ slots (sp - 16) 1 := by
  rw [ge_b16 hsl]
  exact slots_split _ _ (by unfold geWx at hsl; bv_omega)

theorem ge_close {sp : Addr} {nj : Nat} {w : BitVec 64} (hsl : 8 * geWx nj ≤ sp.toNat) :
    ⊢ slots (sp - BitVec.ofNat 64 (8 * geWx nj)) (tnWx nj + 1) -∗ bytesAt (sp - 8) rwPerm (qword w) -∗
      slots (sp - BitVec.ofNat 64 (8 * geWx nj)) (geWx nj) := by
  iintro Hs H3
  ihave H3 := ge_slot $$ H3
  rw [show geWx nj = tnWx nj + 1 + 1 from rfl]
  iapply (slots_cat (tnWx nj + 1) 1 ?_) $$ Hs H3
  unfold geWx at hsl; bv_omega

/-- The 200 words below `sp - 16` that `str_new` needs, out of `to_number`'s block. -/
theorem ge_sn {sp : Addr} {nj : Nat} (hsl : 8 * geWx nj ≤ sp.toNat) :
    slots (sp - 16 - BitVec.ofNat 64 (8 * tnWx nj)) (tnWx nj) ⊣⊢
      slots (sp - 16 - BitVec.ofNat 64 (8 * tnWx nj)) (tnWx nj - 200) ∗ slots (sp - 16 - 1600) 200 := by
  have h := slots_split (a := sp - 16 - BitVec.ofNat 64 (8 * tnWx nj)) (b := sp - 16 - 1600)
    (tnWx nj - 200) 200 (by unfold geWx at hsl; unfold tnWx tsWx at hsl ⊢; bv_omega)
  rwa [Nat.sub_add_cancel (by unfold tnWx tsWx; omega)] at h

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The continuation of `rt_get_elem_spec`. -/
abbrev geK (E : CoPset) (Φ : Byte → IP) (Gr : Vector (BitVec 64) 16) (sp ra : Addr) (dq' : DFrac)
    (pm' : Perm) (nj : Nat) : IP :=
  retK E Φ sp ra dq' pm' Gr (fun f' => iprop(□ valOk (f' .GPR)[0]! ∗
    slots (sp - BitVec.ofNat 64 (8 * geWx nj)) (geWx nj) ∗ rtWorld ∗ joinSt nj))

set_option maxHeartbeats 4000000 in
/-- `0x407aea`: return `undefined` (`movabs; pop %rbx; ret`). -/
theorem ge_undef {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} (hpr' : pm'.r = true) (hcfg : Cfg f)
    (hsl : 8 * geWx nj ≤ sp.toNat) (hrip : f .RIP = 0x407aea#64) (h4 : (f .GPR)[4]! = sp - 8)
    (hk : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]!) :
    ⊢ codeAt 0x407ac0#64 geCode -∗ bytesAt (sp - 8) rwPerm (qword Gr[3]!) -∗
      slots (sp - BitVec.ofNat 64 (8 * geWx nj)) (tnWx nj + 1) -∗ rtWorld -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ geK E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc H3 Hs HW HJ Hra K
  generalize hF : f .GPR = F0 at *
  xstep Hc
  xstep Hc with H3 (v := Gr[3]!)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h4])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword]))
  xstep Hc with Hra (v := ra)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [show F0[4]! + 8 = sp by rw [h4]; bv_omega])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]
      bv_omega
    · intro j hj
      have := hk j hj
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj this
      rw [hgpr]
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        exact this (by decide)
  have h0 : (f .GPR)[0]! = 0xfffa000000000003#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  iapply K $$ %f %hret [Hs H3 HW HJ] Hra
  dsimp only
  isplitl []
  · rw [h0]; iintro !>; iapply gp_valOk_undef
  iframe HW HJ
  iapply (ge_close hsl) $$ Hs H3

/-- Open an array in the runtime's world. -/
theorem rtWorld_arrX {a : Addr} :
    ⊢ objAt a .arr -∗ rtWorld -∗ ∃ vs, arrRaw a vs ∗ ([∗list] v ∈ vs, valOk v) ∗ (arrBody a -∗ rtWorld) := by
  iintro #Ho HW
  unfold objAt
  icases Ho with ⟨-, #Hty, -⟩
  ihave ⟨HH, Hwc⟩ := rtWorld_heap $$ HW
  ihave ⟨Hb, Hcl⟩ := heap_open $$ HH Hty
  ihave ⟨%vs, Hr, Hvs⟩ := (show objBody a .arr ⊢ iprop(∃ vs, arrRaw a vs ∗ [∗list] v ∈ vs, valOk v)
    from .rfl) $$ Hb
  iexists vs; iframe Hr Hvs
  iintro Hb
  ihave Hb := (show arrBody a ⊢ objBody a .arr from .rfl) $$ Hb
  iapply Hwc; iapply Hcl $$ Hb

set_option maxHeartbeats 8000000 in
/-- `0x407bf0`: bounds-check the index EAX against the array RBX and load the element. -/
theorem ge_arrI {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {p : Addr} (hpr' : pm'.r = true) (hcfg : Cfg f)
    (hsl : 8 * geWx nj ≤ sp.toNat) (hrip : f .RIP = 0x407bf0#64) (h4 : (f .GPR)[4]! = sp - 8)
    (h3 : (f .GPR)[3]! = p) (h0 : (f .GPR)[0]!.toNat < 2 ^ 32)
    (hk : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]!) :
    ⊢ codeAt 0x407ac0#64 geCode -∗ □ objAt p .arr -∗ bytesAt (sp - 8) rwPerm (qword Gr[3]!) -∗
      slots (sp - BitVec.ofNat 64 (8 * geWx nj)) (tnWx nj + 1) -∗ rtWorld -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ geK E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Ha H3 Hs HW HJ Hra K
  ihave ⟨%vs, Hraw, #Hvs, Hcl⟩ := rtWorld_arrX $$ Ha HW
  unfold arrRaw
  icases Hraw with ⟨%acap, %d, %rest, %hac, Hal, Hacap, Hpad, Hd, Hdm⟩
  generalize hF : f .GPR = F0 at *
  rw [ptsN_eq_bytes 4 (p + 4#64)]
  xstep Hc with Hal (v := BitVec.ofNat 32 vs.length)
  all_goals pl_noniris (try (rw [h3]))
  all_goals pl_noniris pside
  xstep Hc
  split at hrip
  · rename_i hb
    rw [← ptsN_eq_bytes 4 (p + 4#64)]
    ihave HW := Hcl $$ [Hal Hacap Hpad Hd Hdm]
    · unfold arrBody arrRaw; iexists vs; iframe Hvs; iexists acap, d, rest
      isplitr; · ipureintro; exact hac
      iframe
    iapply (ge_undef hpr' hcfg hsl hrip ?_ ?_) $$ Hc H3 Hs HW HJ Hra K
    · first | exact h4 | (rw [hgpr]; exact h4)
    · first | exact hk | (rw [hgpr]; exact hk)
  · rename_i hb
    simp only [gpr32, hF] at hb
    have hlen : vs.length < 2 ^ 28 := by omega
    have hi : F0[0]!.toNat < vs.length := by
      have h1 : BitVec.setWidth 32 F0[0]! < BitVec.ofNat 32 vs.length := by
        revert hb; generalize BitVec.setWidth 32 F0[0]! = a; generalize BitVec.ofNat 32 vs.length = b
        intro hb; bv_decide
      have := BitVec.lt_def.1 h1
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt (by omega)] at this; exact this
    have hsh : ∀ x : BitVec 64, x.toNat < 2 ^ 32 → x <<< 3#2 = BitVec.ofNat 64 (8 * x.toNat) := by
      intro x hx
      have key : ∀ x : BitVec 64, x <<< 3#2 = x * 8#64 := by intro x; bv_decide
      rw [key]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega
    unfold mblock
    icases Hdm with ⟨%hdm, Hdh, Hdp, Hdb⟩
    ihave ⟨He, Hbc⟩ := arr_elem vs rest F0[0]!.toNat d hi $$ Hdb
    rw [ptsN_eq_bytes 8 (p + 16#64) d]
    xstep Hc with Hd (v := d)
    all_goals pl_noniris (try (simp (disch := decide) only [hgpr, h3, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]))
    all_goals pl_noniris pside
    xstep Hc with H3 (v := Gr[3]!)
    all_goals pl_noniris (try (simp (disch := decide) only [hgpr, h4, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]))
    all_goals pl_noniris (try (exact hdat.load8 hfit))
    all_goals pl_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
    rw [ptsN_eq_bytes 8 (d + BitVec.ofNat 64 (8 * F0[0]!.toNat))]
    xstep Hc with He (v := vs[F0[0]!.toNat])
    all_goals pl_noniris (try (simp (disch := decide) only [hgpr, h4, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]))
    all_goals pl_noniris (first
      | (simp only [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit)
      | (have hr := hdat.readable hfit rfl (n := 8) (off := 0) (by simp)
         simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at hr; exact hr)
      | (have hr := (huser 0 (by simp)).canonical
         simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at hr; exact hr)
      | (simp only [bytesOf_qword] at hdat hfit; have h := hdat.load8 hfit
         rw [← hsh _ h0] at h; exact h)
      | (have hr := hdat.readable hfit rfl (n := 8) (off := 0) (by simp)
         simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at hr; rw [← hsh _ h0] at hr; exact hr)
      | (have hr := (huser 0 (by simp)).canonical
         simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at hr; rw [← hsh _ h0] at hr; exact hr))
    xstep Hc with Hra (v := ra)
    all_goals pl_noniris (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]))
    all_goals pl_noniris (try (rw [show F0[4]! + 8 = sp by rw [h4]; bv_omega]))
    all_goals pl_noniris (try (exact hdat.load8 hfit))
    all_goals pl_noniris (try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])))
    have hret : XRet Gr sp ra f := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]
        bv_omega
      · intro j hj
        have := hk j hj
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj this
        rw [hgpr]
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
          exact this (by decide)
    have hr0 : (f .GPR)[0]! = vs[F0[0]!.toNat] := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [← ptsN_eq_bytes 8 (d + BitVec.ofNat 64 (8 * F0[0]!.toNat)), ← ptsN_eq_bytes 8 (p + 16#64) d,
      ← ptsN_eq_bytes 4 (p + 4#64)]
    ihave Hdb := Hbc $$ He
    ihave HW := Hcl $$ [Hal Hacap Hpad Hd Hdh Hdp Hdb]
    · unfold arrBody arrRaw; iexists vs; iframe Hvs; iexists acap, d, rest
      isplitr; · ipureintro; exact hac
      iframe; unfold mblock; iframe; ipureintro; exact hdm
    iapply K $$ %f %hret [Hs H3 HW HJ] Hra
    dsimp only
    isplitl []
    · rw [hr0]; iintro !>
      iapply (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hi)) $$ Hvs
    iframe HW HJ
    iapply (ge_close hsl) $$ Hs H3

/-- What `rt_get_elem`'s index paths hand on: the resources of `ge_undef` (and a persistent `R`). -/
abbrev geNext (E : CoPset) (Φ : Byte → IP) (Gr : Vector (BitVec 64) 16) (sp ra : Addr) (dq' : DFrac)
    (pm' : Perm) (nj : Nat) (p q : Addr) (R : IP) : Prop :=
  ∀ f' : Regs, Cfg f' → f' .RIP = q → (f' .GPR)[4]! = sp - 8 → (f' .GPR)[3]! = p →
    (f' .GPR)[0]!.toNat < 2 ^ 32 → (∀ i ∈ calleeSaved, i ≠ 3 → (f' .GPR)[i]! = Gr[i]!) →
    ⊢ □ R -∗ bytesAt (sp - 8) rwPerm (qword Gr[3]!) -∗
      slots (sp - BitVec.ofNat 64 (8 * geWx nj)) (tnWx nj + 1) -∗ rtWorld -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ geK E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}

set_option maxHeartbeats 4000000 in
/-- `0x407c08`/`0x407c18`: an `int32` index: negative is `undefined`, otherwise go on to `q`. -/
theorem ge_int {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {p pc q : Addr} {R : IP}
    (hpc : (pc = 0x407c08#64 ∧ q = 0x407bf0#64) ∨ (pc = 0x407c18#64 ∧ q = 0x407b68#64))
    (hpr' : pm'.r = true) (hcfg : Cfg f)
    (hsl : 8 * geWx nj ≤ sp.toNat) (hrip : f .RIP = pc) (h4 : (f .GPR)[4]! = sp - 8)
    (h3 : (f .GPR)[3]! = p) (hk : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]!)
    (NEXT : geNext E Φ Gr sp ra dq' pm' nj p q R) :
    ⊢ codeAt 0x407ac0#64 geCode -∗ □ R -∗ bytesAt (sp - 8) rwPerm (qword Gr[3]!) -∗
      slots (sp - BitVec.ofNat 64 (8 * geWx nj)) (tnWx nj + 1) -∗ rtWorld -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ geK E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR H3 Hs HW HJ Hra K
  generalize hF : f .GPR = F0 at *
  rcases hpc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    xstep Hc
    have e1 := hgpr
    xstep Hc
    have e2 := hgpr
    xstep Hc
    have h4c : (f .GPR)[4]! = sp - 8 := by
      simp (disch := decide) only [hgpr, e1, e2, vector_set!_getElem!_ne, h4]
    have h3c : (f .GPR)[3]! = p := by
      simp (disch := decide) only [hgpr, e1, e2, vector_set!_getElem!_ne, h3]
    have hkc : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]! := by
      intro j hj h
      have := hk j hj h
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj this
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [hgpr, e1, e2, vector_set!_getElem!_ne] <;>
        first | exact absurd rfl h | exact this
    split at hrip
    · have h0c : (f .GPR)[0]!.toNat < 2 ^ 32 := by
        simp (disch := decide) only [hgpr, e1, e2, vector_set!_getElem!_ne, vector_set!_getElem!_self]
        simp [BitVec.toNat_setWidth]; omega
      iapply (NEXT f hcfg hrip h4c h3c h0c hkc) $$ HR H3 Hs HW HJ Hra K
    · xstep Hc
      iapply (ge_undef hpr' hcfg hsl hrip ?_ ?_) $$ Hc H3 Hs HW HJ Hra K
      · simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]
      · intro j hj h
        have := hk j hj h
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj this
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [hgpr, vector_set!_getElem!_ne] <;>
          first | exact absurd rfl h | exact this

/-- `ge_undef` with the frame split as around a call. -/
theorem ge_undef2 {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {w : BitVec 64} (hpr' : pm'.r = true) (hcfg : Cfg f)
    (hsl : 8 * geWx nj ≤ sp.toNat) (hrip : f .RIP = 0x407aea#64) (h4 : (f .GPR)[4]! = sp - 8)
    (hk : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]!) :
    ⊢ codeAt 0x407ac0#64 geCode -∗ bytesAt (sp - 8) rwPerm (qword Gr[3]!) -∗
      slots (sp - 16 - BitVec.ofNat 64 (8 * tnWx nj)) (tnWx nj) -∗ bytesAt (sp - 16) rwPerm (qword w) -∗
      rtWorld -∗ joinSt nj -∗ bytesQ sp dq' pm' (qword ra) -∗ geK E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc H3 A B HW HJ Hra K
  ihave B := ge_slot $$ B
  ihave Hs := (ge_split hsl).2 $$ [A B]
  · iframe
  iapply (ge_undef hpr' hcfg hsl hrip h4 hk) $$ Hc H3 Hs HW HJ Hra K

theorem ge_lim {pm : Perm} :
    rtCtx pm ⊢ bytesQ 0x419540#64 .discard pm (qword 0x41efffffffe00000#64) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

variable [SafeJIT.Holds to_number_spec.Stmt]

set_option hygiene false in
/-- A register fact `h : F3[i]! = v` carried across steps that only set other registers. -/
local macro "ge_keep" h:ident : tactic => `(tactic|
  first | (rw [hgpr]; exact $h) | (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, $h:ident]))

set_option hygiene false in
local macro "ge_keepk" : tactic => `(tactic|
  first
  | (rw [hgpr]; exact hkF)
  | (intro j hj h
     have hh := hkF j hj h
     simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj hh
     rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
       simp (disch := decide) only [hgpr, vector_set!_getElem!_ne] <;>
       first | exact absurd rfl h | exact hh))

set_option hygiene false in
local macro "ge_un" : tactic => `(tactic|
  (iapply (ge_undef2 hpr' hcfg hsl hrip (by ge_keep h4F) (by ge_keepk)) $$ Hc H3 A B HW HJ Hra K))

set_option maxHeartbeats 16000000 in
/-- `0x407b2b`/`0x407b9f`: a non-`int32` index: `to_number`, then the range and integrality checks. -/
theorem ge_num {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {p pc q : Addr} {R : IP} {x : BitVec 64}
    (hpc : (pc = 0x407b2b#64 ∧ q = 0x407b68#64) ∨ (pc = 0x407b9f#64 ∧ q = 0x407bf0#64))
    (hpr' : pm'.r = true) (hcfg : Cfg f)
    (hsl : 8 * geWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hrip : f .RIP = pc)
    (h4 : (f .GPR)[4]! = sp - 8) (h3 : (f .GPR)[3]! = p) (h6 : (f .GPR)[6]! = x)
    (hk : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]!)
    (NEXT : geNext E Φ Gr sp ra dq' pm' nj p q R) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x407ac0#64 geCode -∗ □ valOk x -∗ □ R -∗
      bytesAt (sp - 8) rwPerm (qword Gr[3]!) -∗
      slots (sp - BitVec.ofNat 64 (8 * geWx nj)) (tnWx nj + 1) -∗ rtWorld -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ geK E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Hx #HR H3 Hs HW HJ Hra K
  ihave #Hl := ge_lim $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave ⟨A, B⟩ := (ge_split hsl).1 $$ Hs
  ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 16) w0]
  generalize hF : f .GPR = F0 at *
  have hs8 : F0[4]! - 8 = sp - 16 := by rw [h4]; bv_omega
  have hs8' : F0[4]! - 8#64 = sp - 16 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = pc + 8 := ⟨_, rfl⟩
  rcases hpc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    xstep Hc
    have e1 := hgpr
    xstep Hc with B writes (bytesOf 8 ra1)
    all_goals pl_noniris (try (rw [hs8]))
    all_goals pl_noniris (try (rw [hs8']))
    all_goals pl_noniris (try (subst hra1; mside))
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = sp - 16 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
    have g : ∀ i, i ≠ 4 → i ≠ 7 → (f .GPR)[i]! = F0[i]! := by
      intro i h0 h1; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have h7c : (f .GPR)[7]! = x := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h6]
    have hk' : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]! := by
      intro i hi h; rw [g i (by simp [calleeSaved] at hi; omega) (by simp [calleeSaved] at hi; omega)]
      exact hk i hi h
    have h3c := (g 3 (by decide) (by decide)).trans h3
    have M := to_number_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
      (nj := nj) hcfg hrip rfl (by rw [h4c]; bv_omega) (by rw [h4c]; unfold geWx at hsl; bv_omega)
    rw [h4c, h7c] at M
    iapply M $$ HC HΦ Hx A HW HJ B
    iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨A, HW, HJ⟩ B
    subst hra1
    simp only [BitVec.reduceAdd] at hrip3
    have hkF : ∀ i ∈ calleeSaved, i ≠ 3 → (f3 .GPR)[i]! = Gr[i]! :=
      fun i hi h => (hk3 i hi).trans (hk' i hi h)
    have h33 : (f3 .GPR)[3]! = p := (hk3 3 (by decide)).trans h3c
    have h4F : (f3 .GPR)[4]! = sp - 8 := by rw [h43]; bv_omega
    clear M hk hk' hk3 g hgpr h4c h7c h3c hs8 hs8' e1 hrip h43
    generalize hF3 : f3 .GPR = F3 at *
    xstep Hc
    xstep Hc
    xstep Hc
    split at hrip
    · ge_un
    xstep Hc with Hl (v := 0x41efffffffe00000#64)
    all_goals pl_noniris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
    all_goals pl_noniris (try (exact hdat.load8 hfit))
    xstep Hc
    xstep Hc
    split at hrip
    · ge_un
    xstep Hc
    xstep Hc
    xstep Hc
    have e0 := hgpr
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    split at hrip
    · ge_un
    xstep Hc
    split at hrip
    · ge_un
    xstep Hc
    have h0c : (f3 .GPR)[0]!.toNat < 2 ^ 32 := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      simp [BitVec.toNat_setWidth]; omega
    iapply (NEXT f3 hcfg hrip (by ge_keep h4F) (by ge_keep h33) h0c (by ge_keepk)) $$
      HR H3 [A B] HW HJ Hra K
    ihave B := ge_slot $$ B
    iapply (ge_split hsl).2; iframe

variable [SafeJIT.Holds str_new_specL.Stmt]

set_option maxHeartbeats 16000000 in
/-- `0x407b68`: bounds-check the index EAX against the string RBX and make a one-character string. -/
theorem ge_strI {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {p : Addr} {cs : List Byte}
    (hpr' : pm'.r = true) (hcfg : Cfg f)
    (hsl : 8 * geWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hrip : f .RIP = 0x407b68#64)
    (h4 : (f .GPR)[4]! = sp - 8) (h3 : (f .GPR)[3]! = p) (h0 : (f .GPR)[0]!.toNat < 2 ^ 32)
    (hk : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]!) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x407ac0#64 geCode -∗ □ objAt p (.str cs) -∗
      bytesAt (sp - 8) rwPerm (qword Gr[3]!) -∗
      slots (sp - BitVec.ofNat 64 (8 * geWx nj)) (tnWx nj + 1) -∗ rtWorld -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ geK E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Ha H3 Hs HW HJ Hra K
  ihave %hcs := objAt_str_len $$ Ha
  ihave ⟨%dq, HW, Ht0, Hn, Hb, Hret⟩ := rtWorld_borrow_str $$ HW Ha
  generalize hF : f .GPR = F0 at *
  rw [ptsN_eq_bytes 4 (p + 4#64)]
  xstep Hc with Hn (v := BitVec.ofNat 32 cs.length)
  all_goals pl_noniris (try (rw [h3]))
  all_goals pl_noniris pside
  xstep Hc
  split at hrip
  · rename_i hb
    rw [← ptsN_eq_bytes 4 (p + 4#64)]
    ihave HW := Hret $$ Ht0 Hn Hb HW
    iapply (ge_undef hpr' hcfg hsl hrip ?_ ?_) $$ Hc H3 Hs HW HJ Hra K
    · first | exact h4 | (rw [hgpr]; exact h4)
    · first | exact hk | (rw [hgpr]; exact hk)
  rename_i hb
  simp only [gpr32, hF] at hb
  have hi : F0[0]!.toNat < cs.length := by
    have hlen : cs.length < 2 ^ 31 := by unfold maxStrLen at hcs; omega
    have h1 : BitVec.setWidth 32 F0[0]! < BitVec.ofNat 32 cs.length := by
      revert hb; generalize BitVec.setWidth 32 F0[0]! = a; generalize BitVec.ofNat 32 cs.length = b
      intro hb; bv_decide
    have := BitVec.lt_def.1 h1
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt (by omega)] at this; exact this
  have hmin : min F0[0]!.toNat (cs ++ [0]).length = F0[0]!.toNat :=
    Nat.min_eq_left (by simp only [List.length_append, List.length_singleton]; exact Nat.le_succ_of_le (Nat.le_of_lt hi))
  ihave ⟨Hb1, Hb2⟩ := (bytesQ_split (cs ++ [0]) F0[0]!.toNat (p + 8#64)).1 $$ Hb
  ihave ⟨Hb3, Hb4⟩ := (bytesQ_split _ 1 _).1 $$ Hb2
  rw [hmin]
  ihave ⟨Hs, H0⟩ := (ge_split hsl).1 $$ Hs
  ihave ⟨Hl, Hs⟩ := (ge_sn hsl).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ H0
  rw [ptsN_eq_bytes 8 (sp - 16) w0]
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  have hs16 : (f .GPR)[4]! - 8 = sp - 16 := by
    simp (disch := decide) only [hgpr, e1, e2, hF, vector_set!_getElem!_ne, h4]; bv_omega
  have hs16' : F0[4]! - 8#64 = sp - 16 := by rw [h4]; bv_omega
  have hs16'' : F0[4]! - 8 = sp - 16 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x407b80#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals pl_noniris (try (rw [hs16]))
  all_goals pl_noniris (try (rw [hs16']))
  all_goals pl_noniris (try (rw [hs16'']))
  all_goals pl_noniris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs16'']
  have h7c : (f .GPR)[7]! = p + 8#64 + BitVec.ofNat 64 F0[0]!.toNat := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3]
    bv_omega
  have h6c : (f .GPR)[6]! = 1#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hkc : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]! := by
    intro j hj h
    have := hk j hj h
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj this
    rw [hgpr]
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      first | exact absurd rfl h | exact this
  have M := str_new_specL (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (LS := [p]) (ps := rwPerm) (dq := dq) (bs := List.take 1 (List.drop F0[0]!.toNat (cs ++ [0])))
    hcfg hrip rfl (by rw [h4c]; bv_omega) (by rw [h4c]; unfold geWx tnWx tsWx at hsl; bv_omega) rfl
    (by rw [h6c, List.length_take, List.length_drop, List.length_append, List.length_singleton,
      BitVec.toNat_ofNat]; omega)
  rw [h4c, h7c] at M
  iapply M $$ HC HΦ Hs HW Hb3 H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨#Ho, Hb3, Hs, HW⟩ H0
  subst hra1
  have hk' : ∀ i ∈ calleeSaved, i ≠ 3 → (f2 .GPR)[i]! = Gr[i]! := fun i hi h => (hk2 i hi).trans (hkc i hi h)
  clear M hkc hk2 hgpr h4c h7c h6c e1 e2 hs16 hs16' hs16'' hrip
  generalize hF2 : f2 .GPR = F2 at *
  have h4' : F2[4]! = sp - 8 := by rw [h42]; bv_omega
  xstep Hc with H3 (v := Gr[3]!)
  all_goals pl_noniris (try (rw [h4']))
  all_goals pl_noniris (try (exact hdat.load8 hfit))
  all_goals pl_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  xstep Hc
  xstep Hc
  have hsp : F2[4]! + 8 = sp := by rw [h4']; bv_omega
  xstep Hc with Hra (v := ra)
  all_goals pl_noniris (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
    vector_set!_getElem!_self]))
  all_goals pl_noniris (try (rw [hsp]))
  all_goals pl_noniris (try (exact hdat.load8 hfit))
  all_goals pl_noniris (try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])))
  have hret : XRet Gr sp ra f2 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4']
      bv_omega
    · intro j hj
      have := hk' j hj
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj this
      rw [hgpr]
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        first | rfl | exact this (by decide)
  have hr0 : (f2 .GPR)[0]! = objTag ||| F2[0]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    unfold objTag; exact BitVec.or_comm _ _
  ihave Hb2 := (bytesQ_split (List.drop F0[0]!.toNat (cs ++ [0])) 1
    (p + 8#64 + BitVec.ofNat 64 F0[0]!.toNat)).2 $$ [Hb3 Hb4]
  · iframe
  ihave Hb := (bytesQ_split (dq := dq) (p := rwPerm) (cs ++ [0]) F0[0]!.toNat (p + 8#64)).2 $$ [Hb1 Hb2]
  · simp only [hmin]; iframe
  ihave HW := Hret $$ Ht0 Hn Hb HW
  ihave Hs := (ge_sn hsl).2 $$ [Hl Hs]
  · iframe
  ihave H0 := ge_slot $$ H0
  ihave Hs := (ge_split hsl).2 $$ [Hs H0]
  · iframe
  iapply K $$ %f2 %hret [Hs H3 HW HJ] Hra
  dsimp only
  isplitl []
  · rw [hr0]; iintro !>; iapply objAt_valOk $$ Ho
  iframe HW HJ
  iapply (ge_close hsl) $$ Hs H3

end heap
end SafeJIT.X86.Sep
