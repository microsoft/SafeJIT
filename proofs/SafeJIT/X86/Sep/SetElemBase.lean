import SafeJIT.X86.Sep.Intf.SetElem
import SafeJIT.X86.Sep.GetElemBase

set_option linter.unusedSectionVars false
/-! `rt_set_elem` (at `0x407c50`, `src/runtime.c`): its frame, return paths and store. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `rt_set_elem`, `0x407c50`–`0x407e19`. -/
def seElCode : List Byte :=
  [0x41, 0x55, 0x48, 0x89, 0xf8, 0x41, 0x54, 0x48, 0xc1, 0xe8, 0x30, 0x55, 0x48, 0x89, 0xd5, 0x53,
   0x48, 0x83, 0xec, 0x08, 0x48, 0x3d, 0xfc, 0xff, 0x00, 0x00, 0x74, 0x2c, 0x48, 0xb8, 0xfe, 0xff,
   0xff, 0xff, 0xff, 0xff, 0x05, 0x00, 0x48, 0x01, 0xf8, 0x48, 0x83, 0xf8, 0x01, 0x0f, 0x86, 0x72,
   0x01, 0x00, 0x00, 0x48, 0x83, 0xc4, 0x08, 0x48, 0x89, 0xe8, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d,
   0xc3, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
   0x00, 0x00, 0x48, 0x89, 0xfb, 0x48, 0x21, 0xc3, 0x83, 0x3b, 0x01, 0x75, 0xd6, 0x48, 0x89, 0xf0,
   0x48, 0xc1, 0xe8, 0x30, 0x48, 0x3d, 0xf9, 0xff, 0x00, 0x00, 0x74, 0x4c, 0x48, 0x89, 0xf7, 0xe8,
   0xbc, 0xf0, 0xff, 0xff, 0x66, 0x0f, 0xef, 0xc9, 0x66, 0x0f, 0x2f, 0xc1, 0x72, 0x29, 0xf2, 0x0f,
   0x10, 0x0d, 0x6a, 0x18, 0x01, 0x00, 0x66, 0x0f, 0x2f, 0xc8, 0x76, 0x1b, 0xf2, 0x48, 0x0f, 0x2c,
   0xc0, 0x66, 0x0f, 0xef, 0xc9, 0x41, 0x89, 0xc4, 0x89, 0xc0, 0xf2, 0x48, 0x0f, 0x2a, 0xc8, 0x66,
   0x0f, 0x2e, 0xc1, 0x7a, 0x02, 0x74, 0x18, 0xbf, 0x08, 0x8b, 0x41, 0x00, 0x31, 0xc0, 0xe8, 0xed,
   0xe2, 0xff, 0xff, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x41, 0x89, 0xf4, 0x85, 0xf6, 0x78, 0xe8, 0x8b,
   0x53, 0x04, 0x41, 0x39, 0xd4, 0x73, 0x19, 0x48, 0x8b, 0x7b, 0x10, 0x45, 0x89, 0xe4, 0x48, 0x89,
   0xe8, 0x4a, 0x89, 0x2c, 0xe7, 0x48, 0x83, 0xc4, 0x08, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0xc3,
   0x41, 0x81, 0xfc, 0xff, 0xe0, 0xf5, 0x05, 0x0f, 0x87, 0xcc, 0x00, 0x00, 0x00, 0x44, 0x8b, 0x6b,
   0x08, 0x48, 0x8b, 0x7b, 0x10, 0x45, 0x39, 0xec, 0x72, 0x39, 0x45, 0x85, 0xed, 0x0f, 0x84, 0x8d,
   0x00, 0x00, 0x00, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x45, 0x01, 0xed, 0x45, 0x39, 0xec, 0x73, 0xf8,
   0x44, 0x89, 0xee, 0x48, 0xc1, 0xe6, 0x03, 0xe8, 0x24, 0x23, 0x00, 0x00, 0x48, 0x89, 0xc7, 0x48,
   0x85, 0xc0, 0x0f, 0x84, 0x9d, 0x00, 0x00, 0x00, 0x48, 0x89, 0x43, 0x10, 0x8b, 0x53, 0x04, 0x44,
   0x89, 0x6b, 0x08, 0x44, 0x39, 0xe2, 0x73, 0x48, 0x41, 0x8d, 0x4c, 0x24, 0xff, 0x89, 0xd6, 0x29,
   0xd1, 0x48, 0x8d, 0x04, 0xf7, 0x48, 0x8d, 0x14, 0x31, 0x48, 0x8d, 0x4c, 0xd7, 0x08, 0x48, 0xba,
   0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0xfa, 0xff, 0x48, 0x89, 0xce, 0x48, 0x29, 0xc6, 0x83, 0xe6,
   0x08, 0x74, 0x0d, 0x48, 0x89, 0x10, 0x48, 0x83, 0xc0, 0x08, 0x48, 0x39, 0xc1, 0x74, 0x11, 0x90,
   0x48, 0x89, 0x10, 0x48, 0x83, 0xc0, 0x10, 0x48, 0x89, 0x50, 0xf8, 0x48, 0x39, 0xc1, 0x75, 0xf0,
   0x41, 0x8d, 0x44, 0x24, 0x01, 0x89, 0x43, 0x04, 0xe9, 0x3e, 0xff, 0xff, 0xff, 0x0f, 0x1f, 0x00,
   0x41, 0xbd, 0x04, 0x00, 0x00, 0x00, 0x41, 0x83, 0xfc, 0x03, 0x0f, 0x87, 0x68, 0xff, 0xff, 0xff,
   0xe9, 0x6b, 0xff, 0xff, 0xff, 0xe8, 0xf6, 0xee, 0xff, 0xff, 0xbf, 0xe0, 0x8a, 0x41, 0x00, 0x48,
   0x89, 0xc6, 0x31, 0xc0, 0xe8, 0xe7, 0xe1, 0xff, 0xff, 0xbf, 0x30, 0x8b, 0x41, 0x00, 0x31, 0xc0,
   0xe8, 0xdb, 0xe1, 0xff, 0xff, 0xe8, 0xd6, 0xe0, 0xff, 0xff]

variable [G : EngineGS]

theorem seEl_code : textCode ⊢ codeAt 0x407c50#64 seElCode := textCode_code (by decide +kernel)

/-- `rt_set_elem`'s saved registers: RBX, RBP, R12 and R13 below the return address. -/
abbrev seFr (sp : Addr) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(bytesAt (sp - 32) rwPerm (qword Gr[3]!) ∗ bytesAt (sp - 24) rwPerm (qword Gr[5]!) ∗
    bytesAt (sp - 16) rwPerm (qword Gr[12]!) ∗ bytesAt (sp - 8) rwPerm (qword Gr[13]!))

theorem se_close {sp : Addr} {nj : Nat} {Gr : Vector (BitVec 64) 16} (hsl : 8 * seWx nj ≤ sp.toNat) :
    ⊢ seFr sp Gr -∗ slots (sp - BitVec.ofNat 64 (8 * seWx nj)) (tnWx nj + 2) -∗
      slots (sp - BitVec.ofNat 64 (8 * seWx nj)) (seWx nj) := by
  iintro ⟨H3, H5, H12, H13⟩ Hs
  ihave H3 := ge_slot $$ H3
  ihave H5 := ge_slot $$ H5
  ihave H12 := ge_slot $$ H12
  ihave H13 := ge_slot $$ H13
  ihave Hs := slots_cat (tnWx nj + 2) 1 (by unfold seWx at hsl ⊢; bv_omega) $$ Hs H3
  ihave Hs := slots_cat (tnWx nj + 2 + 1) 1 (by unfold seWx at hsl ⊢; bv_omega) $$ Hs H5
  ihave Hs := slots_cat (tnWx nj + 2 + 1 + 1) 1 (by unfold seWx at hsl ⊢; bv_omega) $$ Hs H12
  rw [show seWx nj = tnWx nj + 2 + 1 + 1 + 1 + 1 from rfl]
  iapply (slots_cat (tnWx nj + 2 + 1 + 1 + 1) 1 (by unfold seWx at hsl; bv_omega)) $$ Hs H13

/-- The call frame below `rt_set_elem`'s: the callee's words, the return-address slot and padding. -/
theorem se_split {sp : Addr} {nj : Nat} (hsl : 8 * seWx nj ≤ sp.toNat) :
    slots (sp - BitVec.ofNat 64 (8 * seWx nj)) (tnWx nj + 2) ⊣⊢
      slots (sp - 48 - BitVec.ofNat 64 (8 * tnWx nj)) (tnWx nj) ∗ slots (sp - 48) 2 := by
  rw [show sp - BitVec.ofNat 64 (8 * seWx nj) = sp - 48 - BitVec.ofNat 64 (8 * tnWx nj) by
    unfold seWx at hsl ⊢; bv_omega]
  exact slots_split _ _ (by unfold seWx at hsl; bv_omega)

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The continuation of `rt_set_elem_spec`. -/
abbrev seElK (E : CoPset) (Φ : Byte → IP) (Gr : Vector (BitVec 64) 16) (sp ra : Addr) (dq' : DFrac)
    (pm' : Perm) (nj : Nat) : IP :=
  retK E Φ sp ra dq' pm' Gr (fun f' => iprop(⌜(f' .GPR)[0]! = Gr[2]!⌝ ∗
    slots (sp - BitVec.ofNat 64 (8 * seWx nj)) (seWx nj) ∗ rtWorld ∗ joinSt nj))

set_option hygiene false in
local macro "se_ld" : tactic => `(tactic| (
  all_goals pl_noniris (try (rw [h4]))
  all_goals pl_noniris (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h4]))
  all_goals pl_noniris (try (rw [show sp - 32 + 8 = sp - 24 by bv_omega]))
  all_goals pl_noniris (try (rw [show sp - 32 + 8 + 8 = sp - 16 by bv_omega]))
  all_goals pl_noniris (try (rw [show sp - 32 + 8 + 8 + 8 = sp - 8 by bv_omega]))
  all_goals pl_noniris (try (rw [show sp - 32 + 8 + 8 + 8 + 8 = sp by bv_omega]))
  all_goals pl_noniris (try (rw [show sp - 24 + 8 = sp - 16 by bv_omega]))
  all_goals pl_noniris (try (rw [show sp - 16 + 8 = sp - 8 by bv_omega]))
  all_goals pl_noniris (try (rw [show sp - 8 + 8 = sp by bv_omega]))
  all_goals pl_noniris (try (rw [bytesOf_qword] at hdat hfit))
  all_goals pl_noniris (try (exact hdat.load8 hfit))
  all_goals pl_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  all_goals pl_noniris (try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])))
  all_goals pl_noniris (try (exact hdat.load8' hfit))
  all_goals pl_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp)))))

set_option maxHeartbeats 8000000 in
/-- `0x407c8a`/`0x407d29`: restore RBX, RBP, R12, R13 and return RAX. -/
theorem se_pops {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {pc : Addr} (hpc : pc = 0x407c8a#64 ∨ pc = 0x407d29#64)
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hsl : 8 * seWx nj ≤ sp.toNat) (hrip : f .RIP = pc)
    (h4 : (f .GPR)[4]! = sp - 32) (h0 : (f .GPR)[0]! = Gr[2]!) (h14 : (f .GPR)[14]! = Gr[14]!)
    (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x407c50#64 seElCode -∗ seFr sp Gr -∗
      slots (sp - BitVec.ofNat 64 (8 * seWx nj)) (tnWx nj + 2) -∗ rtWorld -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ seElK E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc ⟨H3, H5, H12, H13⟩ Hs HW HJ Hra K
  generalize hF : f .GPR = F0 at *
  rcases hpc with rfl | rfl
  all_goals
    xstep Hc with H3 (v := Gr[3]!)
    se_ld
    xstep Hc with H5 (v := Gr[5]!)
    se_ld
    rw [← bytesOf_qword Gr[12]!, ← bytesOf_qword Gr[13]!]
    xstep Hc with H12 (v := Gr[12]!)
    se_ld
    xstep Hc with H13 (v := Gr[13]!)
    se_ld
    xstep Hc with Hra (v := ra)
    se_ld
    have hret : XRet Gr sp ra f := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]
        bv_omega
      · intro j hj
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
        rw [hgpr]
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h14, h15]
    have hr0 : (f .GPR)[0]! = Gr[2]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h0]
    iapply K $$ %f %hret [Hs H3 H5 H12 H13 HW HJ] Hra
    dsimp only
    isplitl []
    · ipureintro; exact hr0
    iframe HW HJ
    rw [bytesOf_qword Gr[12]!, bytesOf_qword Gr[13]!]
    iapply (se_close (Gr := Gr) hsl) $$ [H3 H5 H12 H13] Hs
    · unfold seFr; iframe
    all_goals iframe

set_option maxHeartbeats 4000000 in
/-- `0x407c83`: return the stored value (`add $8,%rsp; mov %rbp,%rax`, then the pops). -/
theorem se_ret {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hsl : 8 * seWx nj ≤ sp.toNat) (hrip : f .RIP = 0x407c83#64)
    (h4 : (f .GPR)[4]! = sp - 40) (h5 : (f .GPR)[5]! = Gr[2]!) (h14 : (f .GPR)[14]! = Gr[14]!)
    (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x407c50#64 seElCode -∗ seFr sp Gr -∗
      slots (sp - BitVec.ofNat 64 (8 * seWx nj)) (tnWx nj + 2) -∗ rtWorld -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ seElK E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Fr Hs HW HJ Hra K
  generalize hF : f .GPR = F0 at *
  xstep Hc; xstep Hc
  iapply (se_pops (Or.inl rfl) hpr' hcfg hsl hrip ?_ ?_ ?_ ?_) $$ Hc Fr Hs HW HJ Hra K
  all_goals (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
    h4, h5, h14, h15])
  bv_omega

set_option maxHeartbeats 8000000 in
/-- `0x407d1b`: store RBP into the slot `d + 8 i` and return it. -/
theorem se_store {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {d : Addr} {i : Nat} {w : BitVec 64}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hsl : 8 * seWx nj ≤ sp.toNat) (hrip : f .RIP = 0x407d1b#64)
    (hi : i < 2 ^ 32) (h4 : (f .GPR)[4]! = sp - 40) (h5 : (f .GPR)[5]! = Gr[2]!)
    (h7 : (f .GPR)[7]! = d) (h12 : (f .GPR)[12]! = BitVec.ofNat 64 i)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x407c50#64 seElCode -∗ ptsN (d + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 w -∗
      (ptsN (d + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 Gr[2]! -∗ rtWorld) -∗ seFr sp Gr -∗
      slots (sp - BitVec.ofNat 64 (8 * seWx nj)) (tnWx nj + 2) -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ seElK E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc He Hcl Fr Hs HJ Hra K
  generalize hF : f .GPR = F0 at *
  have hz : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 i)) = BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hsh : BitVec.ofNat 64 i <<< 3#2 = BitVec.ofNat 64 (8 * i) := by
    have key : ∀ x : BitVec 64, x <<< 3#2 = x * 8#64 := by intro x; bv_decide
    rw [key]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega
  rw [ptsN_eq_bytes 8 (d + BitVec.ofNat 64 (8 * i))]
  xstep Hc
  xstep Hc
  xstep Hc with He writes (bytesOf 8 Gr[2]!)
  all_goals pl_noniris (try (simp (disch := decide) only [vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h7, h12, h5, gpr32, hF, hz, hsh]))
  all_goals pl_noniris (try mside)
  all_goals pl_noniris (try (simpa using hdat.writable hfit rfl (n := 8) (off := 0) (by simp)))
  all_goals pl_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp)))
  all_goals pl_noniris (try (simpa using (huser 0 (by simp)).canonical))
  have e1 := hgpr
  xstep Hc
  ihave HW := Hcl $$ [He]
  · rw [ptsN_eq_bytes]; iexact He
  iapply (se_pops (Or.inr rfl) hpr' hcfg hsl hrip ?_ ?_ ?_ ?_) $$ Hc Fr Hs HW HJ Hra K
  all_goals (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
    e1, h4, h5, h14, h15])
  bv_omega

end heap
end SafeJIT.X86.Sep
