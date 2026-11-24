import SafeJIT.X86.Sep.Intf.PropSet
import SafeJIT.X86.Sep.GetElemBase

set_option linter.unusedSectionVars false
/-! Pieces of the `rt_set_prop` (`0x408180`) proof: its code, frame and return path, the
shape lemmas, and the walks over a shape's properties and over its transitions. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `rt_set_prop`, `0x408180`–`0x4083aa`. -/
def spCode : List Byte :=
  [0x41, 0x57, 0x48, 0x89, 0xf8, 0x41, 0x56, 0x48, 0xc1, 0xe8, 0x30, 0x49, 0x89, 0xd6, 0x41, 0x55,
   0x49, 0x89, 0xf5, 0x41, 0x54, 0x55, 0x53, 0x48, 0x83, 0xec, 0x08, 0x48, 0x3d, 0xfc, 0xff, 0x00,
   0x00, 0x74, 0x2d, 0x48, 0xb8, 0xfe, 0xff, 0xff, 0xff, 0xff, 0xff, 0x05, 0x00, 0x48, 0x01, 0xf8,
   0x48, 0x83, 0xf8, 0x01, 0x0f, 0x86, 0xa4, 0x01, 0x00, 0x00, 0x48, 0x83, 0xc4, 0x08, 0x4c, 0x89,
   0xf0, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0x41, 0x5e, 0x41, 0x5f, 0xc3, 0x0f, 0x1f, 0x40, 0x00,
   0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x48, 0x21, 0xc7, 0x83, 0x3f, 0x04,
   0x49, 0x89, 0xfc, 0x75, 0xd5, 0x4c, 0x8b, 0x7f, 0x08, 0x4c, 0x39, 0x3e, 0x0f, 0x84, 0xbe, 0x00,
   0x00, 0x00, 0x8b, 0x6e, 0x10, 0x4c, 0x89, 0xf8, 0xeb, 0x0b, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x3b, 0x6a, 0x08, 0x74, 0x7b, 0x48, 0x89, 0xc2, 0x48, 0x8b, 0x00, 0x48, 0x85, 0xc0, 0x75, 0xf0,
   0x49, 0x8b, 0x5f, 0x10, 0x48, 0x85, 0xdb, 0x75, 0x14, 0xe9, 0xba, 0x00, 0x00, 0x00, 0x66, 0x90,
   0x48, 0x8b, 0x5b, 0x18, 0x48, 0x85, 0xdb, 0x0f, 0x84, 0xab, 0x00, 0x00, 0x00, 0x3b, 0x6b, 0x08,
   0x75, 0xee, 0x41, 0x8b, 0x47, 0x0c, 0x41, 0x8b, 0x54, 0x24, 0x04, 0x49, 0x8b, 0x7c, 0x24, 0x10,
   0x39, 0xd0, 0x0f, 0x83, 0xe0, 0x00, 0x00, 0x00, 0x89, 0xc2, 0x83, 0x7b, 0x0c, 0x04, 0x4c, 0x89,
   0x34, 0xd7, 0x49, 0x89, 0x5c, 0x24, 0x08, 0x0f, 0x87, 0x5d, 0xff, 0xff, 0xff, 0x66, 0x49, 0x0f,
   0x6e, 0xc7, 0x66, 0x48, 0x0f, 0x6e, 0xd3, 0x41, 0x89, 0x45, 0x14, 0x66, 0x0f, 0x6c, 0xc2, 0x41,
   0x0f, 0x11, 0x45, 0x00, 0xe9, 0x41, 0xff, 0xff, 0xff, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x8b, 0x42, 0x0c, 0x83, 0xe8, 0x01, 0x78, 0x88, 0x49, 0x8b, 0x54, 0x24, 0x10, 0x48, 0x63, 0xc8,
   0x4c, 0x89, 0x34, 0xca, 0x4d, 0x89, 0x7d, 0x00, 0x41, 0x89, 0x45, 0x14, 0x49, 0xc7, 0x45, 0x08,
   0x00, 0x00, 0x00, 0x00, 0xe9, 0x11, 0xff, 0xff, 0xff, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x8b, 0x47, 0x10, 0x8b, 0x56, 0x14, 0x4c, 0x89, 0x34, 0xd0, 0x48, 0x8b, 0x46, 0x08, 0x48,
   0x85, 0xc0, 0x0f, 0x84, 0xf2, 0xfe, 0xff, 0xff, 0x48, 0x89, 0x47, 0x08, 0xe9, 0xe9, 0xfe, 0xff,
   0xff, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0xbf, 0x20, 0x00, 0x00, 0x00, 0xe8, 0x6e, 0x1b,
   0x00, 0x00, 0x48, 0x89, 0xc3, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x97, 0x00, 0x00, 0x00, 0x4c, 0x89,
   0x38, 0x41, 0x8b, 0x47, 0x0c, 0x66, 0x0f, 0x6e, 0xc5, 0x48, 0xc7, 0x43, 0x10, 0x00, 0x00, 0x00,
   0x00, 0x83, 0xc0, 0x01, 0x66, 0x0f, 0x6e, 0xc8, 0x49, 0x8b, 0x47, 0x10, 0x66, 0x0f, 0x62, 0xc1,
   0x48, 0x89, 0x43, 0x18, 0x66, 0x0f, 0xd6, 0x43, 0x08, 0x49, 0x89, 0x5f, 0x10, 0xe9, 0x10, 0xff,
   0xff, 0xff, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x01, 0xd2, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48,
   0x8d, 0x34, 0xd5, 0x00, 0x00, 0x00, 0x00, 0x41, 0x89, 0x54, 0x24, 0x04, 0x48, 0x85, 0xf6, 0x48,
   0x0f, 0x44, 0xf0, 0xe8, 0x48, 0x1d, 0x00, 0x00, 0x48, 0x89, 0xc7, 0x48, 0x85, 0xc0, 0x74, 0x30,
   0x49, 0x89, 0x44, 0x24, 0x10, 0x41, 0x8b, 0x47, 0x0c, 0xe9, 0xea, 0xfe, 0xff, 0xff, 0x8b, 0x46,
   0x10, 0x48, 0x8b, 0x0c, 0xc5, 0x40, 0xd3, 0x43, 0x00, 0xe8, 0x82, 0xe9, 0xff, 0xff, 0xbf, 0x98,
   0x8b, 0x41, 0x00, 0x48, 0x89, 0xc6, 0x48, 0x89, 0xca, 0x31, 0xc0, 0xe8, 0x70, 0xdc, 0xff, 0xff,
   0xe8, 0x6b, 0xdb, 0xff, 0xff, 0xbf, 0xec, 0x83, 0x41, 0x00, 0xba, 0x0e, 0x00, 0x00, 0x00, 0xbe,
   0x01, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x0d, 0xe5, 0x9d, 0x01, 0x00, 0xe8, 0xe0, 0x24, 0x00, 0x00,
   0xbf, 0x01, 0x00, 0x00, 0x00, 0xe8, 0x86, 0x34, 0x00, 0x00]

variable [G : EngineGS]

theorem sp_code : textCode ⊢ codeAt 0x408180#64 spCode := textCode_code (by decide +kernel)

/-- `rt_set_prop`'s saved registers: RBX, RBP, R12–R15 below the return address. -/
abbrev spFr (S : Addr) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(bytesAt (S - 48) rwPerm (qword Gr[3]!) ∗ bytesAt (S - 40) rwPerm (qword Gr[5]!) ∗
    bytesAt (S - 32) rwPerm (qword Gr[12]!) ∗ bytesAt (S - 24) rwPerm (qword Gr[13]!) ∗
    bytesAt (S - 16) rwPerm (qword Gr[14]!) ∗ bytesAt (S - 8) rwPerm (qword Gr[15]!))

theorem sp_close {S : Addr} {Gr : Vector (BitVec 64) 16} (hsl : 1640 ≤ S.toNat) :
    ⊢ spFr S Gr -∗ slots (S - 1632) 198 -∗ slots (S - 1632) 204 := by
  iintro ⟨H3, H5, H12, H13, H14, H15⟩ Hs
  ihave H3 := ge_slot $$ H3
  ihave H5 := ge_slot $$ H5
  ihave H12 := ge_slot $$ H12
  ihave H13 := ge_slot $$ H13
  ihave H14 := ge_slot $$ H14
  ihave H15 := ge_slot $$ H15
  ihave Hs := slots_cat 198 1 (by bv_omega) $$ Hs H3
  ihave Hs := slots_cat 199 1 (by bv_omega) $$ Hs H5
  ihave Hs := slots_cat 200 1 (by bv_omega) $$ Hs H12
  ihave Hs := slots_cat 201 1 (by bv_omega) $$ Hs H13
  ihave Hs := slots_cat 202 1 (by bv_omega) $$ Hs H14
  iapply (slots_cat 203 1 (by bv_omega)) $$ Hs H15

set_option hygiene false in
local macro "sp_ld" : tactic => `(tactic| (
  all_goals pl_noniris (try (rw [h4]))
  all_goals pl_noniris (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h4]))
  all_goals pl_noniris (try (rw [show S - 48 + 8 = S - 40 by bv_omega]))
  all_goals pl_noniris (try (rw [show S - 48 + 8 + 8 = S - 32 by bv_omega]))
  all_goals pl_noniris (try (rw [show S - 48 + 8 + 8 + 8 = S - 24 by bv_omega]))
  all_goals pl_noniris (try (rw [show S - 48 + 8 + 8 + 8 + 8 = S - 16 by bv_omega]))
  all_goals pl_noniris (try (rw [show S - 48 + 8 + 8 + 8 + 8 + 8 = S - 8 by bv_omega]))
  all_goals pl_noniris (try (rw [show S - 48 + 8 + 8 + 8 + 8 + 8 + 8 = S by bv_omega]))
  all_goals pl_noniris (try (rw [show S - 40 + 8 = S - 32 by bv_omega]))
  all_goals pl_noniris (try (rw [show S - 32 + 8 = S - 24 by bv_omega]))
  all_goals pl_noniris (try (rw [show S - 24 + 8 = S - 16 by bv_omega]))
  all_goals pl_noniris (try (rw [show S - 16 + 8 = S - 8 by bv_omega]))
  all_goals pl_noniris (try (rw [show S - 8 + 8 = S by bv_omega]))
  all_goals pl_noniris (try (rw [bytesOf_qword] at hdat hfit))
  all_goals pl_noniris (try (exact hdat.load8 hfit))
  all_goals pl_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  all_goals pl_noniris (try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])))
  all_goals pl_noniris (try (exact hdat.load8' hfit))
  all_goals pl_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp)))))

set_option maxHeartbeats 8000000 in
/-- `0x4081c1`: restore RBX, RBP, R12–R15 and return. -/
theorem sp_pops {E : CoPset} {Φ : Byte → IP} {S ra w : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {f : Regs}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hsl : 1640 ≤ S.toNat) (hrip : f .RIP = 0x4081c1#64)
    (h4 : (f .GPR)[4]! = S - 48) (h0 : (f .GPR)[0]! = w) :
    ⊢ codeAt 0x408180#64 spCode -∗ spFr S Gr -∗ slots (S - 1632) 198 -∗ bytesQ S dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr S ra f' ∧ (f' .GPR)[0]! = w⌝ -∗ slots (S - 1632) 204 -∗
        bytesQ S dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc ⟨H3, H5, H12, H13, H14, H15⟩ Hs Hra K
  generalize hF : f .GPR = F0 at *
  xstep Hc with H3 (v := Gr[3]!)
  sp_ld
  xstep Hc with H5 (v := Gr[5]!)
  sp_ld
  xstep Hc with H12 (v := Gr[12]!)
  sp_ld
  xstep Hc with H13 (v := Gr[13]!)
  sp_ld
  xstep Hc with H14 (v := Gr[14]!)
  sp_ld
  xstep Hc with H15 (v := Gr[15]!)
  sp_ld
  xstep Hc with Hra (v := ra)
  sp_ld
  have hret : XRet Gr S ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]
      bv_omega
    · intro j hj
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
      rw [hgpr]
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hr0 : (f .GPR)[0]! = w := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h0]
  iapply K $$ %f %⟨hret, hr0⟩ [Hs H3 H5 H12 H13 H14 H15] Hra
  iapply (sp_close (Gr := Gr) hsl) $$ [H3 H5 H12 H13 H14 H15] Hs
  · unfold spFr; iframe

set_option maxHeartbeats 4000000 in
/-- `0x4081ba`: drop the padding and return R14 (`add $8,%rsp; mov %r14,%rax`, then the pops). -/
theorem sp_ret {E : CoPset} {Φ : Byte → IP} {S ra w : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {f : Regs}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hsl : 1640 ≤ S.toNat) (hrip : f .RIP = 0x4081ba#64)
    (h4 : (f .GPR)[4]! = S - 56) (h14 : (f .GPR)[14]! = w) :
    ⊢ codeAt 0x408180#64 spCode -∗ spFr S Gr -∗ slots (S - 1632) 198 -∗ bytesQ S dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr S ra f' ∧ (f' .GPR)[0]! = w⌝ -∗ slots (S - 1632) 204 -∗
        bytesQ S dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Fr Hs Hra K
  generalize hF : f .GPR = F0 at *
  xstep Hc; xstep Hc
  iapply (sp_pops hpr' hcfg hsl hrip ?_ ?_) $$ Hc Fr Hs Hra K
  all_goals rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4, h14]
  bv_omega

set_option maxHeartbeats 8000000 in
/-- The walk of `rt_set_prop` over the properties of a shape (`0x408205`, the shape in RAX, the
name in RBP): it ends at `0x408210` (not found) or at `0x408288` with a slot in RAX. -/
theorem sp_walk {E : CoPset} {Φ : Byte → IP} {n : Nat} (hn : n < 4096) : ∀ (ms : List Nat) (f : Regs) (s : Addr),
    ms.length < 2 ^ 31 → Cfg f → f .RIP = 0x408205#64 → (f .GPR)[0]! = s →
    (f .GPR)[5]! = BitVec.ofNat 64 n →
    ⊢ codeAt 0x408180#64 spCode -∗ shapeAt s ms -∗
      (∀ f', ⌜Cfg f' ∧ (∀ i, i ≠ 0 → i ≠ 2 → (f' .GPR)[i]! = (f .GPR)[i]!) ∧
          (f' .RIP = 0x408210#64 ∧ n ∉ ms ∨ f' .RIP = 0x408288#64 ∧
            ∃ m, m < ms.length ∧ (f' .GPR)[0]! = BitVec.ofNat 64 m)⌝ -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro ms
  induction ms with
  | nil =>
    intro f s hl hcfg hrip h0 h5
    iintro #Hc #Hs K
    simp only [shapeAt]
    icases Hs with ⟨%hs, -, H0, -⟩
    generalize hG : f .GPR = Gr at *
    rw [ptsN_eq_bytes]
    xstep Hc
    xstep Hc with H0 (v := 0#64)
    gside
    xstep Hc; xstep Hc
    split at hrip
    · exfalso; simp_all
    · have hk : Cfg f ∧ (∀ i, i ≠ 0 → i ≠ 2 → (f .GPR)[i]! = Gr[i]!) ∧ (f .RIP = 0x408210#64 ∧ n ∉ []
          ∨ f .RIP = 0x408288#64 ∧ ∃ m', m' < ([] : List Nat).length ∧ (f .GPR)[0]! = BitVec.ofNat 64 m') := by
        refine ⟨hcfg, fun i h0 h2 => ?_, Or.inl ⟨hrip, by simp⟩⟩
        rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
      iapply K $$ %f %hk
  | cons m ms ih =>
    intro f s hl hcfg hrip h0 h5
    iintro #Hc #Hs K
    simp only [shapeAt]
    icases Hs with ⟨%par, %⟨hs0, hsa, -⟩, -, #Hpn, H0, H1, H2, #Hp⟩
    ihave %hp0 := gp_shapeAt_ne0 $$ Hp
    ihave %hm4 := (show propName m ⊢ ⌜m < 4096⌝ by
      unfold propName; iintro ⟨%a, %ha, -⟩; ipureintro; exact ha) $$ Hpn
    generalize hG : f .GPR = Gr at *
    rw [ptsN_eq_bytes 8 s, ptsN_eq_bytes 4 (s + 8#64), ptsN_eq_bytes 4 (s + 12#64)]
    xstep Hc
    xstep Hc with H0 (v := par)
    gside
    xstep Hc; xstep Hc
    split at hrip
    rotate_left
    · rename_i hb; exfalso
      apply hb; clear hb; revert hp0; bv_decide
    have g1 : ∀ i, i ≠ 0 → i ≠ 2 → (f .GPR)[i]! = Gr[i]! := by
      intro i h0 h2; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have h2s : (f .GPR)[2]! = s := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h0]
    have h0p : (f .GPR)[0]! = par := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    have h5' : (f .GPR)[5]! = BitVec.ofNat 64 n := by rw [g1 5 (by decide) (by decide), h5]
    clear hgpr hzf hsf hpf hcf hof
    generalize hG1 : f .GPR = G1 at *
    xstep Hc with H1 (v := BitVec.ofNat 32 m)
    gside
    simp only [gpr32, hG1, h5'] at hzf
    xstep Hc
    split at hrip
    · clear hzf hsf hpf hcf hof
      xstep Hc with H2 (v := BitVec.ofNat 32 (ms.length + 1))
      gside
      xstep Hc
      gfix
      simp (disch := decide) only [gpr32, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hsf
      have hax : (f .GPR)[0]! = BitVec.ofNat 64 ms.length := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
        simp at hl
        generalize ms.length = L at *
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_sub]
        omega
      have g2 : ∀ i, i ≠ 0 → i ≠ 2 → (f .GPR)[i]! = Gr[i]! := by
        intro i h0 h2; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
        exact g1 i h0 h2
      clear hgpr
      generalize hG2 : f .GPR = G2 at *
      xstep Hc
      split at hrip
      · exfalso; rename_i hb
        simp at hl
        revert hb; generalize ms.length = L at *
        intro hb
        have e : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 (L + 1))) - 1#32 =
            BitVec.ofNat 32 L := by
          have e1 : BitVec.ofNat 32 (L + 1) = BitVec.ofNat 32 L + 1#32 := by
            apply BitVec.eq_of_toNat_eq; simp
          rw [e1]; generalize BitVec.ofNat 32 L = y; bv_decide
        have hm : (BitVec.ofNat 32 L).msb = false := by
          simp only [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; simp; omega
        rw [e, hm] at hb; exact absurd hb (by decide)
      · have hk : Cfg f ∧ (∀ i, i ≠ 0 → i ≠ 2 → (f .GPR)[i]! = Gr[i]!) ∧ (f .RIP = 0x408210#64 ∧ n ∉ m :: ms ∨
            f .RIP = 0x408288#64 ∧ ∃ m', m' < (m :: ms).length ∧ (f .GPR)[0]! = BitVec.ofNat 64 m') := by
          refine ⟨hcfg, fun i h0 h2 => ?_, Or.inr ⟨hrip, ms.length, by simp, ?_⟩⟩
          · rw [hgpr]; exact g2 i h0 h2
          · rw [hgpr]; exact hax
        iapply K $$ %f %hk
    · rename_i hb
      have hmn : m ≠ n := by
        rintro rfl; apply hb; simp
      iapply (ih f par (by simp at hl; omega) hcfg hrip (by rw [hgpr]; exact h0p)
        (by rw [hgpr]; exact h5')) $$ Hc Hp
      iintro %f' %⟨hc', hk', hr'⟩
      have hk : Cfg f' ∧ (∀ i, i ≠ 0 → i ≠ 2 → (f' .GPR)[i]! = Gr[i]!) ∧ (f' .RIP = 0x408210#64 ∧ n ∉ m :: ms ∨
          f' .RIP = 0x408288#64 ∧ ∃ m', m' < (m :: ms).length ∧ (f' .GPR)[0]! = BitVec.ofNat 64 m') := by
        refine ⟨hc', fun i h0 h2 => ?_, ?_⟩
        · rw [hk' i h0 h2, hgpr, g1 i h0 h2]
        · rcases hr' with ⟨h, hn'⟩ | ⟨h, m', hm', h'⟩
          · exact Or.inl ⟨h, by simp [hn']; exact fun h => hmn h.symm⟩
          · exact Or.inr ⟨h, m', by simp; omega, h'⟩
      iapply K $$ %f' %hk

theorem sp_shapeAt_al {s : Addr} {ns : List Nat} : shapeAt s ns ⊢ ⌜s.toNat % 8 = 0⌝ := by
  cases ns with
  | nil => simp only [shapeAt]; iintro ⟨%h, -⟩; ipureintro; subst h; decide
  | cons m ns => simp only [shapeAt]; iintro ⟨%par, %h, -⟩; ipureintro; exact h.2.1

/-- The properties of a shape are distinct interned names. -/
theorem sp_shapeAt_nodup {s : Addr} : ∀ {ns : List Nat}, shapeAt s ns ⊢ ⌜ns.Nodup ∧ ∀ m ∈ ns, m < 4096⌝
  | [] => by iintro -; ipureintro; simp
  | n :: ns => by
    simp only [shapeAt]
    iintro ⟨%par, %⟨-, -, hn⟩, -, #Hpn, -, -, -, #Hr⟩
    ihave %h := sp_shapeAt_nodup $$ Hr
    ihave ⟨%a, %ha, -⟩ := (show propName n ⊢ iprop(∃ a : Addr, ⌜n < 4096⌝ ∗
      ptsN (propNamesA + BitVec.ofNat 64 (8 * n)) .discard rwPerm 8 a ∗ gName a) from .rfl) $$ Hpn
    ipureintro
    refine ⟨List.nodup_cons.2 ⟨hn, h.1⟩, ?_⟩
    intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ha
    · exact h.2 m hm

theorem sp_propName_lt {n : Nat} : propName n ⊢ ⌜n < 4096⌝ := by
  unfold propName
  iintro ⟨%a, %ha, -⟩; ipureintro; exact ha

/-- A cell owned outside the shapes is no shape's `kids` field. -/
theorem sp_shapes_fresh {t : Addr} {w : BitVec (8 * 8)} : ∀ {SM : MemF (List Nat)},
    ⊢ ptsN (t + 16#64) (.own 1) rwPerm 8 w -∗
      ([∗map] s ↦ ns ∈ SM, ∃ (k : Addr) (m : Nat), ptsN (s + 16#64) (.own 1) rwPerm 8 k ∗ kidChain m k ns) -∗
      ⌜get? SM t = none⌝ := by
  intro SM
  iintro H Hm
  cases hk : get? SM t with
  | none => ipureintro; rfl
  | some ns =>
    icases (BigSepM.bigSepM_lookup_acc hk).1 $$ Hm with ⟨⟨%k, %m, Hk, -⟩, -⟩
    ihave %h := ptsN8_ne $$ H Hk
    exact absurd rfl h

/-- Read the `kids` field of a shape. -/
theorem sp_shapes_kids {s : Addr} {ns : List Nat} :
    ⊢ □ shapeAt s ns -∗ shapesInv -∗ ∃ (k : Addr) (m : Nat), ptsN (s + 16#64) (.own 1) rwPerm 8 k ∗
      □ kidChain m k ns ∗ (ptsN (s + 16#64) (.own 1) rwPerm 8 k -∗ shapesInv) := by
  iintro #Hs HI
  icases (show shapesInv ⊢ iprop(shapeAt rootShapeA [] ∗ ∃ SM : MemF (List Nat), (G.γs ↪●MAP SM) ∗
    [∗map] s ↦ ns ∈ SM, ∃ (k : Addr) (m : Nat), ptsN (s + 16#64) (.own 1) rwPerm 8 k ∗ kidChain m k ns)
    from .rfl) $$ HI with ⟨#Hr, %SM, Ha, Hm⟩
  ihave Hf := shapeAt_frag $$ Hs
  ihave %hl := ghost_map_lookup $$ Ha Hf
  icases (BigSepM.bigSepM_lookup_acc hl).1 $$ Hm with ⟨⟨%k, %m, Hk, #Hc⟩, Hcl⟩
  iexists k, m
  iframe Hk
  isplitr; · iexact Hc
  iintro Hk
  unfold shapesInv
  iframe Hr
  iexists SM
  iframe Ha
  iapply Hcl
  iexists k, m
  iframe Hk
  iexact Hc

/-- Add the shape `t`, `s` plus the property `n`, as the first child of `s`. -/
theorem sp_shapes_add {s t : Addr} {ns : List Nat} {n : Nat} (hn : n ∉ ns) (ht : t ≠ 0 ∧ t.toNat % 8 = 0) :
    ⊢ □ shapeAt s ns -∗ □ propName n -∗ shapesInv -∗ ∃ k : Addr, ptsN (s + 16#64) (.own 1) rwPerm 8 k ∗
      (ptsN (s + 16#64) (.own 1) rwPerm 8 t -∗ ptsN t (.own 1) rwPerm 8 s -∗
        ptsN (t + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗
        ptsN (t + 12#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (ns.length + 1)) -∗
        ptsN (t + 16#64) (.own 1) rwPerm 8 0 -∗ ptsN (t + 24#64) (.own 1) rwPerm 8 k ==∗
        shapesInv ∗ shapeAt t (n :: ns)) := by
  iintro #Hs #Hpn HI
  icases (show shapesInv ⊢ iprop(shapeAt rootShapeA [] ∗ ∃ SM : MemF (List Nat), (G.γs ↪●MAP SM) ∗
    [∗map] s ↦ ns ∈ SM, ∃ (k : Addr) (m : Nat), ptsN (s + 16#64) (.own 1) rwPerm 8 k ∗ kidChain m k ns)
    from .rfl) $$ HI with ⟨#Hr, %SM, Ha, Hm⟩
  ihave Hf := shapeAt_frag $$ Hs
  ihave %hl := ghost_map_lookup $$ Ha Hf
  icases (BigSepM.bigSepM_delete hl).1 $$ Hm with ⟨⟨%k, %m, Hk, #Hc⟩, Hm⟩
  iexists k
  iframe Hk
  iintro Hk H0 H8 H12 H16 H24
  ihave %hd := sp_shapes_fresh $$ H16 Hm
  ihave %hne := ptsN8_ne $$ H16 Hk
  have hts : s ≠ t := by intro h; subst h; exact hne rfl
  have hfr : get? SM t = none := by rw [LawfulPartialMap.get?_delete] at hd; simpa [hts] using hd
  imod ghost_map_insert_persist t (n :: ns) hfr $$ Ha with ⟨Ha, #Hft⟩
  imod ptsN_persist 8 _ _ _ $$ H0 with #H0
  imod ptsN_persist 4 _ _ _ $$ H8 with #H8
  imod ptsN_persist 4 _ _ _ $$ H12 with #H12
  imod ptsN_persist 8 _ _ _ $$ H24 with #H24
  ihave #Hst : shapeAt t (n :: ns) $$ []
  · simp only [shapeAt]
    iexists s
    isplitr; · ipureintro; exact ⟨ht.1, ht.2, hn⟩
    iframe Hft Hpn H0 H8 H12 Hs
  imodintro
  iframe Hst
  unfold shapesInv
  iframe Hr
  iexists insert SM t (n :: ns)
  iframe Ha
  iapply (BigSepM.bigSepM_insert hfr).2
  isplitl [H16]
  · iexists 0, 0
    iframe H16
    simp only [kidChain]
    ipureintro; trivial
  iapply (BigSepM.bigSepM_delete hl).2
  iframe Hm
  iexists t, m + 1
  iframe Hk
  simp only [kidChain]
  iright
  iexists n, k
  iframe Hst H24 Hc

theorem sp_ic_close {a : Addr} {n : Nat} {sh nx : BitVec 64} {sl : BitVec 32} :
    ⊢ ptsN a (.own 1) rwPerm 8 sh -∗ ptsN (a + 8#64) (.own 1) rwPerm 8 nx -∗
      ptsN (a + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗ ptsN (a + 20#64) (.own 1) rwPerm 4 sl -∗
      icOk n sh nx sl -∗ icCell a n := by
  iintro H0 H1 H2 H3 Hok
  unfold icCell; iexists sh, nx, sl
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexact H1
  isplitl [H2]; · iexact H2
  isplitl [H3]; · iexact H3
  iexact Hok

theorem sp_shape_blk {p : Addr} :
    bytesAt p rwPerm (List.replicate 32 0) ⊢
      ptsN p (.own 1) rwPerm 8 0 ∗ ptsN (p + 8#64) (.own 1) rwPerm 8 0 ∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 0 ∗ ptsN (p + 24#64) (.own 1) rwPerm 8 0 := by
  have hr : List.replicate 32 (0 : Byte) = bytesOf 8 0 ++ (bytesOf 8 0 ++ (bytesOf 8 0 ++ bytesOf 8 0)) := rfl
  rw [hr]
  refine (bytesQ_append _ _ _).1.trans (sep_mono ?_ ?_)
  · rw [ptsN_eq_bytes]
  refine (bytesQ_append _ _ _).1.trans (sep_mono ?_ ?_)
  · rw [ptsN_eq_bytes]; simp [bytesOf_length]
  refine (bytesQ_append _ _ _).1.trans (sep_mono ?_ ?_)
  · rw [ptsN_eq_bytes]; simp only [bytesOf_length]
    rw [show p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = p + 16#64 by bv_omega]
  · rw [ptsN_eq_bytes]; simp only [bytesOf_length]
    rw [show p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = p + 24#64 by bv_omega]


set_option maxHeartbeats 8000000 in
/-- The walk of `rt_set_prop` over the transitions of a shape with properties `ns` (`0x40822d`,
the kid in RBX, the name in RBP): it ends at `0x408232` with the kid adding `n` in RBX, or at
`0x4082d8`. -/
theorem sp_kloop {E : CoPset} {Φ : Byte → IP} {n : Nat} {ns : List Nat} (hn : n < 4096) :
    ∀ (m : Nat) (f : Regs), Cfg f → f .RIP = 0x40822d#64 → (f .GPR)[3]! ≠ 0 →
    (f .GPR)[5]! = BitVec.ofNat 64 n →
    ⊢ codeAt 0x408180#64 spCode -∗ □ kidChain m ((f .GPR)[3]!) ns -∗
      ((∀ f', ⌜Cfg f' ∧ f' .RIP = 0x408232#64 ∧ (∀ i, i ≠ 3 → (f' .GPR)[i]! = (f .GPR)[i]!)⌝ -∗
          □ shapeAt ((f' .GPR)[3]!) (n :: ns) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) ∧
       (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x4082d8#64 ∧ (∀ i, i ≠ 3 → (f' .GPR)[i]! = (f .GPR)[i]!)⌝ -∗
          WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro m
  induction m with
  | zero =>
    intro f _ _ hk _
    iintro #Hc #Hch K
    simp only [kidChain]
    icases Hch with %h
    exact absurd h hk
  | succ m ih =>
    intro f hcfg hrip hk h5
    iintro #Hc #Hch K
    simp only [kidChain]
    icases Hch with (%h | ⟨%n', %sb, #Hs, #Hsb, #Hr⟩)
    · exact absurd h hk
    ihave %hns := sp_shapeAt_nodup $$ Hs
    ihave %hsa := sp_shapeAt_al $$ Hs
    have hn' : n' < 4096 := hns.2 n' (List.mem_cons_self ..)
    clear hns
    generalize hG : f .GPR = Gr at *
    ihave ⟨%par, -, -, -, -, H8, -, -⟩ := (show shapeAt Gr[3]! (n' :: ns) ⊢ iprop(∃ par : Addr,
      ⌜Gr[3]! ≠ 0 ∧ Gr[3]!.toNat % 8 = 0 ∧ n' ∉ ns⌝ ∗ (G.γs ↪◯MAP[Gr[3]!]{.discard} (n' :: ns)) ∗
      propName n' ∗ ptsN Gr[3]! .discard rwPerm 8 par ∗
      ptsN (Gr[3]! + 8#64) .discard rwPerm 4 (BitVec.ofNat 32 n') ∗
      ptsN (Gr[3]! + 12#64) .discard rwPerm 4 (BitVec.ofNat 32 (ns.length + 1)) ∗ shapeAt par ns)
      from .rfl) $$ Hs
    rw [ptsN_eq_bytes 4 (Gr[3]! + 8#64)]
    xstep Hc with H8 (v := BitVec.ofNat 32 n')
    gside
    simp only [gpr32, hG, h5] at hzf
    xstep Hc
    split at hrip
    · rename_i hb
      clear hzf hsf hpf hcf hof
      rw [ptsN_eq_bytes 8 (Gr[3]! + 24#64)] at *
      icases Hsb with Hsb
      xstep Hc with Hsb (v := sb)
      gside
      have g1 : ∀ i, i ≠ 3 → (f .GPR)[i]! = Gr[i]! := by
        intro i h3; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
      have h3 : (f .GPR)[3]! = sb := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      clear hgpr
      generalize hG1 : f .GPR = G1 at *
      xstep Hc; xstep Hc
      split at hrip
      · icases K with ⟨-, K⟩
        iapply K $$ %f
        ipureintro
        refine ⟨hcfg, hrip, fun i h => ?_⟩
        rw [hgpr]; exact g1 i h
      · rename_i hb0
        have hsb : sb ≠ 0 := by
          intro h; apply hb0; simp only [hzf, hgpr, h3, h]; rfl
        iapply (ih f hcfg hrip (by rw [hgpr, h3]; exact hsb)
          (by rw [hgpr, g1 5 (by decide), h5])) $$ Hc [] [K]
        · rw [hgpr, h3]; iexact Hr
        isplit
        · icases K with ⟨K, -⟩
          iintro %f' %⟨hc', hr', hk'⟩; iapply K; ipureintro
          refine ⟨hc', hr', fun i h => ?_⟩
          rw [hk' i h, hgpr, g1 i h]
        · icases K with ⟨-, K⟩
          iintro %f' %⟨hc', hr', hk'⟩; iapply K; ipureintro
          refine ⟨hc', hr', fun i h => ?_⟩
          rw [hk' i h, hgpr, g1 i h]
    · rename_i hb
      have e : n' = n := by
        generalize hz : BitVec.setWidth 32 (BitVec.ofNat 64 n) - BitVec.ofNat 32 n' = z at hb
        have hz0 : z = 0 := by revert hb; bv_decide
        rw [hz0] at hz
        have := congrArg BitVec.toNat hz
        simp [BitVec.toNat_sub] at this
        omega
      subst e
      icases K with ⟨K, -⟩
      iapply K $$ %f [] []
      · ipureintro
        refine ⟨hcfg, hrip, fun i _ => by rw [hgpr]⟩
      · rw [hgpr]; iexact Hs
