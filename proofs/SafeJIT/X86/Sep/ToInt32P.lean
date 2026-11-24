/-
`to_int32.part.0` (`0x406f50`): `to_number`, then the reduction modulo `2^32` (x87 `fprem`, and
`fmod` when the remainder is a NaN), proving `to_int32_spec`.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.BinopMod
import SafeJIT.X86.Sep.Intf.ToInt32
import SafeJIT.X86.BridgeX87Rip

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The code of `to_int32.part.0` (`0x406f50`). -/
def t32Code : List Byte :=
  [0x48, 0x83, 0xec, 0x18, 0xe8, 0x27, 0xfe, 0xff, 0xff, 0x31, 0xc0, 0x66, 0x0f, 0x2e, 0xc0, 0x7a,
   0x1a, 0xf3, 0x0f, 0x7e, 0x0d, 0x07, 0x22, 0x01, 0x00, 0x66, 0x0f, 0x28, 0xd0, 0x66, 0x0f, 0x54,
   0xd1, 0x66, 0x0f, 0x2e, 0x15, 0xa7, 0x25, 0x01, 0x00, 0x76, 0x05, 0x48, 0x83, 0xc4, 0x18, 0xc3,
   0xf2, 0x0f, 0x10, 0x1d, 0xa0, 0x25, 0x01, 0x00, 0x66, 0x0f, 0x28, 0xd0, 0x66, 0x0f, 0x54, 0xd1,
   0x66, 0x0f, 0x2e, 0xda, 0x77, 0x42, 0xdd, 0x05, 0x94, 0x25, 0x01, 0x00, 0xf2, 0x0f, 0x11, 0x44,
   0x24, 0x08, 0xdd, 0x44, 0x24, 0x08, 0xd9, 0xf8, 0xdf, 0xe0, 0xf6, 0xc4, 0x04, 0x75, 0xf7, 0xdd,
   0xd9, 0xdd, 0x5c, 0x24, 0x08, 0xf2, 0x0f, 0x10, 0x54, 0x24, 0x08, 0x66, 0x0f, 0x2e, 0xd2, 0x7a,
   0x46, 0x66, 0x0f, 0xef, 0xc0, 0x66, 0x0f, 0x2f, 0xc2, 0x77, 0x2d, 0xf2, 0x48, 0x0f, 0x2c, 0xc2,
   0x48, 0x83, 0xc4, 0x18, 0xc3, 0x0f, 0x1f, 0x00, 0xf2, 0x48, 0x0f, 0x2c, 0xc0, 0x66, 0x0f, 0xef,
   0xd2, 0x66, 0x0f, 0x55, 0xc8, 0xf2, 0x48, 0x0f, 0x2a, 0xd0, 0x66, 0x0f, 0x56, 0xd1, 0x66, 0x0f,
   0x28, 0xc2, 0xeb, 0xa2, 0x0f, 0x1f, 0x40, 0x00, 0xf2, 0x0f, 0x58, 0x15, 0x30, 0x25, 0x01, 0x00,
   0xf2, 0x48, 0x0f, 0x2c, 0xc2, 0xeb, 0xc9, 0xf2, 0x0f, 0x10, 0x0d, 0x21, 0x25, 0x01, 0x00, 0xe8,
   0xdc, 0x31, 0x00, 0x00, 0xf2, 0x0f, 0x10, 0x54, 0x24, 0x08, 0xeb, 0xaf]

set_option maxRecDepth 100000 in
theorem t32_code : textCode ⊢ codeAt 0x406f50#64 t32Code := textCode_code (by decide +kernel)

theorem t32_c_abs {pm : Perm} : rtCtx pm ⊢ bytesQ 0x419170#64 .discard pm (qword 0x7fffffffffffffff#64) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))
theorem t32_c_max {pm : Perm} : rtCtx pm ⊢ bytesQ 0x419520#64 .discard pm (qword 0x7fefffffffffffff#64) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))
theorem t32_c_big {pm : Perm} : rtCtx pm ⊢ bytesQ 0x419528#64 .discard pm (qword 0x4330000000000000#64) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))
theorem t32_c_2p32 {pm : Perm} : rtCtx pm ⊢ bytesQ 0x419530#64 .discard pm (qword 0x41f0000000000000#64) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

/-- The frame of `to_int32.part.0` below the entry stack pointer `S`: `to_number`'s words, the
return-address slot of its calls, and its own three words (`[rsp+8]` is `S - 16`). -/
def t32Fr (S : Addr) (nj : Nat) : IP :=
  iprop(slots (S - 32 - BitVec.ofNat 64 (8 * tnWx nj)) (tnWx nj) ∗ slots (S - 32) 1 ∗
    slots (S - 24) 1 ∗ slots (S - 16) 1 ∗ slots (S - 8) 1)

theorem t32_fr {S : Addr} {nj : Nat} :
    slots (S - BitVec.ofNat 64 (8 * t32Wx nj)) (t32Wx nj) ⊣⊢ t32Fr S nj := by
  have e : S - BitVec.ofNat 64 (8 * t32Wx nj) = S - 32 - BitVec.ofNat 64 (8 * tnWx nj) := by
    unfold t32Wx; bv_omega
  rw [e, show t32Wx nj = tnWx nj + (1 + (1 + (1 + 1))) by unfold t32Wx; omega]
  have s1 := slots_split (a := S - 32 - BitVec.ofNat 64 (8 * tnWx nj)) (b := S - 32) (tnWx nj)
    (1 + (1 + (1 + 1))) (by bv_omega)
  have s2 := slots_split (a := S - 32) (b := S - 24) 1 (1 + (1 + 1)) (by bv_omega)
  have s3 := slots_split (a := S - 24) (b := S - 16) 1 (1 + 1) (by bv_omega)
  have s4 := slots_split (a := S - 16) (b := S - 8) 1 1 (by bv_omega)
  unfold t32Fr
  refine ⟨?_, ?_⟩
  · iintro H
    ihave ⟨T, H⟩ := s1.1 $$ H
    ihave ⟨B, H⟩ := s2.1 $$ H
    ihave ⟨R, H⟩ := s3.1 $$ H
    ihave ⟨M, H⟩ := s4.1 $$ H
    iframe
  · iintro ⟨T, B, R, M, H⟩
    iapply s1.2
    iframe T
    iapply s2.2
    iframe B
    iapply s3.2
    iframe R
    iapply s4.2
    iframe

theorem t32_word {a : Addr} : slots a 1 ⊢ ∃ w : BitVec 64, bytesAt a rwPerm (bytesOf 8 w) := by
  iintro L
  ihave ⟨⟨%w, L⟩, -⟩ := slots_succ.1 $$ L
  iexists w
  rw [ptsN_eq_bytes]
  iexact L

theorem t32_slot {a : Addr} {w : BitVec 64} : bytesAt a rwPerm (qword w) ⊢ slots a 1 := by
  iintro H
  rw [← bytesOf_qword]
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds to_number_spec.Stmt]

/-- The continuation of `to_int32_spec`. -/
abbrev t32K (E : CoPset) (Φ : Byte → IP) (S ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (nj : Nat) : IP :=
  retK E Φ S ra dq' pm' Gr (fun _ => iprop(
    slots (S - BitVec.ofNat 64 (8 * t32Wx nj)) (t32Wx nj) ∗ rtWorld ∗ joinSt nj))

set_option hygiene false in
/-- The callee-saved registers carried over the last steps (`hgpr`, `hk`). -/
macro "t32_hk" : tactic => `(tactic| (
  intro i hi
  refine Eq.trans ?_ (hk i hi)
  simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    | (rw [show f .GPR = _ by assumption])))

set_option hygiene false in
/-- `RSP` carried over the last steps. -/
macro "t32_r4 " h:term : tactic => `(tactic| first
  | bm_reg $h
  | (rw [show f .GPR = _ by assumption]; exact $h))

section body
set_option maxRecDepth 100000
variable {E : CoPset} {Φ : Byte → IP} {S ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
  {pm : Perm} {Gr : Vector (BitVec 64) 16}

set_option maxHeartbeats 8000000 in
/-- The epilogue (`0x406f7b` or `0x406fd0`). -/
theorem t32_epi {f : Regs} {pc : Addr} (hpc : pc = 0x406f7b#64 ∨ pc = 0x406fd0#64)
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = pc) (h4 : (f .GPR)[4]! = S - 24)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) :
    ⊢ codeAt 0x406f50#64 t32Code -∗ t32Fr S nj -∗ rtWorld -∗ joinSt nj -∗
      bytesQ S dq' pm' (qword ra) -∗ t32K E Φ S ra dq' pm' Gr nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Fr HW HJ Hra K
  generalize hF : f .GPR = F0 at *
  rcases hpc with rfl | rfl
  all_goals
    xstep Hc
    xstep Hc with Hra (v := ra)
    all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
    all_goals try rw [show S - 24 + 24#64 = S by bv_omega]
    · exact hdat.load8 hfit
    · simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    iapply K $$ %f %⟨hcfg, hrip, ?_, ?_⟩ [-Hra] Hra
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
      bv_omega
    · intro i hi
      have hi' := hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rw [hgpr, ← hk i hi']
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    isplitl [Fr]
    · iapply t32_fr.2 $$ Fr
    iframe

set_option maxHeartbeats 8000000 in
/-- `0x406fcb`: `cvttsd2si`, then the epilogue. -/
theorem t32_cvt {f : Regs} (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x406fcb#64)
    (h4 : (f .GPR)[4]! = S - 24) (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) :
    ⊢ codeAt 0x406f50#64 t32Code -∗ t32Fr S nj -∗ rtWorld -∗ joinSt nj -∗
      bytesQ S dq' pm' (qword ra) -∗ t32K E Φ S ra dq' pm' Gr nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Fr HW HJ Hra K
  generalize hF : f .GPR = F0 at *
  xstep Hc
  have s4 : (f .GPR)[4]! = S - 24 := by bm_reg h4
  have sk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by t32_hk
  iapply (t32_epi (Or.inr rfl) hpr' hcfg hrip s4 sk) $$ Hc Fr HW HJ Hra K

set_option maxHeartbeats 32000000 in
/-- `0x406fb5`: the remainder reloaded; `fmod` if it is a NaN; the conversion. -/
theorem t32_fin {f : Regs} (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x406fb5#64)
    (h4 : (f .GPR)[4]! = S - 24) (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) :
    ⊢ □ rtCtx pm -∗ codeAt 0x406f50#64 t32Code -∗ t32Fr S nj -∗ rtWorld -∗ joinSt nj -∗
      bytesQ S dq' pm' (qword ra) -∗ t32K E Φ S ra dq' pm' Gr nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  unfold t32Fr
  iintro #HC #Hc ⟨T, B, R1, M, R2⟩ HW HJ Hra K
  ihave %hpm := rtCtx_pm $$ HC
  ihave ⟨%w, M⟩ := t32_word $$ M
  generalize hF : f .GPR = F0 at *
  xstep Hc with M (v := w)
  all_goals bo_noniris (try (rw [show F0[4]! + 8#64 = S - 16 by rw [h4]; bv_omega]))
  all_goals bo_noniris (try mside)
  xstep Hc
  xstep Hc
  have s4 : (f .GPR)[4]! = S - 24 := by bm_reg h4
  have sk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by t32_hk
  clear hk h4
  split at hrip
  · clear hgpr
    generalize hF1 : f .GPR = F1 at *
    ihave #HN := t32_c_2p32 $$ HC
    xstep Hc with HN (v := 0x41f0000000000000#64)
    all_goals bo_noniris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
    all_goals bo_noniris (try (exact hdat.load8 hfit))
    have t4 : (f .GPR)[4]! = S - 24 := by bm_reg s4
    have tk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
      intro i hi; rw [← sk i hi]; first | rfl | (rw [hgpr])
    clear hgpr
    generalize hF2 : f .GPR = F2 at *
    ihave ⟨%w0, B⟩ := t32_word $$ B
    have hs8 : F2[4]! - 8 = S - 32 := by rw [t4]; bv_omega
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x407014#64 := ⟨_, rfl⟩
    xstep Hc with B writes (bytesOf 8 ra1)
    all_goals bo_noniris (try (rw [hs8]))
    all_goals bo_noniris (try (subst hra1; mside))
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = S - 32 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
    have g : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
      intro i hi; refine Eq.trans ?_ (tk i hi); rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
    ihave #Ht := rtCtx_text $$ HC
    have Hn0 : rtCtx pm ⊢ bytesQ 0x419510#64 .discard pm (qword 0x7ff8000000000000#64) :=
      rtCtx_ro.trans (roImg_bytes (by decide +kernel))
    rw [← bytesOf_qword] at Hn0
    ihave #Hn := Hn0 $$ HC
    have Mf := bo_fmod (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hpm hcfg hrip rfl
    rw [h4c] at Mf
    iapply Mf $$ Ht Hn B
    iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ - B
    subst hra1
    replace h43 : (f3 .GPR)[4]! = S - 24 := by rw [h43]; bv_omega
    have k3 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = Gr[i]! := fun i hi => (hk3 i hi).trans (g i hi)
    clear hk3 g tk sk
    ihave B := t32_slot $$ B
    generalize hF3 : f3 .GPR = F3 at *
    xstep Hc with M (v := w)
    all_goals bo_noniris (try (rw [show F3[4]! + 8#64 = S - 16 by rw [h43]; bv_omega]))
    all_goals bo_noniris (try mside)
    xstep Hc
    have u4 : (f3 .GPR)[4]! = S - 24 := by bm_reg h43
    have uk : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = Gr[i]! := by
      intro i hi; rw [← k3 i hi]; first | rfl | (rw [hgpr])
    rw [bytesOf_qword w]
    ihave M := t32_slot $$ M
    iapply (t32_cvt hpr' hcfg hrip u4 uk) $$ Hc [T B R1 M R2] HW HJ Hra K
    unfold t32Fr; iframe
  · clear hgpr
    generalize hF1 : f .GPR = F1 at *
    xstep Hc
    xstep Hc
    xstep Hc
    have t4 : (f .GPR)[4]! = S - 24 := by bm_reg s4
    have tk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
      intro i hi; rw [← sk i hi]; first | rfl | (rw [hgpr])
    rw [bytesOf_qword w]
    ihave M := t32_slot $$ M
    split at hrip
    · clear hgpr
      generalize hF2 : f .GPR = F2 at *
      ihave #HN := t32_c_2p32 $$ HC
      xstep Hc with HN (v := 0x41f0000000000000#64)
      all_goals bo_noniris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
      all_goals bo_noniris (try (exact hdat.load8 hfit))
      xstep Hc
      xstep Hc
      have u4 : (f .GPR)[4]! = S - 24 := by bm_reg t4
      have uk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
        clear sk; have hk := tk; t32_hk
      iapply (t32_epi (Or.inr rfl) hpr' hcfg hrip u4 uk) $$ Hc [T B R1 M R2] HW HJ Hra K
      unfold t32Fr; iframe
    · iapply (t32_cvt hpr' hcfg hrip t4 tk) $$ Hc [T B R1 M R2] HW HJ Hra K
      unfold t32Fr; iframe

set_option maxHeartbeats 32000000 in
/-- `0x406faf`: the remainder popped and stored to `[rsp+8]`. -/
theorem t32_tail {f : Regs} (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x406faf#64)
    (h4 : (f .GPR)[4]! = S - 24) (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) :
    ⊢ □ rtCtx pm -∗ codeAt 0x406f50#64 t32Code -∗ t32Fr S nj -∗ rtWorld -∗ joinSt nj -∗
      bytesQ S dq' pm' (qword ra) -∗ t32K E Φ S ra dq' pm' Gr nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  unfold t32Fr
  iintro #HC #Hc ⟨T, B, R1, M, R2⟩ HW HJ Hra K
  ihave ⟨%w, M⟩ := t32_word $$ M
  generalize hF : f .GPR = F0 at *
  xstep Hc
  have s4 : (f .GPR)[4]! = S - 24 := by bm_reg h4
  have sk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [← hk i hi]; first | rfl | (rw [hgpr])
  clear hgpr hk h4
  generalize hF1 : f .GPR = F1 at *
  obtain ⟨X, hX⟩ : ∃ X : BitVec 64, X = x87Out f := ⟨_, rfl⟩
  by_cases hw : x87Tag f (x87Phys f 0) ≠ 3#2 ∨ (f .x87_cw).extractLsb' 0 1 = 1#1
  · xstep Hc with M writes (bytesOf 8 X) (hw := hw)
    all_goals try (rw [← hX])
    all_goals bo_noniris (try (rw [show F1[4]! + 8#64 = S - 16 by rw [s4]; bv_omega]))
    all_goals bo_noniris (try mside)
    have t4 : (f .GPR)[4]! = S - 24 := by bm_reg s4
    have tk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
      intro i hi; rw [← sk i hi]; first | rfl | (rw [hgpr])
    rw [bytesOf_qword X]
    ihave M := t32_slot $$ M
    iapply (t32_fin hpr' hcfg hrip t4 tk) $$ HC Hc [T B R1 M R2] HW HJ Hra K
    unfold t32Fr; iframe
  · have hnw : x87Tag f (x87Phys f 0) = 3#2 ∧ (f .x87_cw).extractLsb' 0 1 = 0#1 :=
      ⟨Classical.not_not.1 (not_or.1 hw).1,
        (by decide : ∀ z : BitVec 1, ¬z = 1#1 → z = 0#1) _ (not_or.1 hw).2⟩
    xstep Hc with M (hnw := hnw)
    all_goals bo_noniris (try (rw [show F1[4]! + 8#64 = S - 16 by rw [s4]; bv_omega]))
    all_goals bo_noniris (try mside)
    have t4 : (f .GPR)[4]! = S - 24 := by bm_reg s4
    have tk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
      intro i hi; rw [← sk i hi]; first | rfl | (rw [hgpr])
    rw [bytesOf_qword w]
    ihave M := t32_slot $$ M
    iapply (t32_fin hpr' hcfg hrip t4 tk) $$ HC Hc [T B R1 M R2] HW HJ Hra K
    unfold t32Fr; iframe

set_option maxHeartbeats 32000000 in
/-- The `fprem` loop at `0x406fa6`. -/
theorem t32_loop (hpr' : pm'.r = true) :
    ⊢ □ rtCtx pm -∗ codeAt 0x406f50#64 t32Code -∗
      ∀ f, ⌜Cfg f ∧ f .RIP = 0x406fa6#64 ∧ (f .GPR)[4]! = S - 24 ∧
        ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!⌝ -∗ t32Fr S nj -∗ rtWorld -∗ joinSt nj -∗
      bytesQ S dq' pm' (qword ra) -∗ t32K E Φ S ra dq' pm' Gr nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hc
  iloeb as IH
  iintro %f %⟨hcfg, hrip, h4, hk⟩ Fr HW HJ Hra K
  generalize hF : f .GPR = F0 at *
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  have s4 : (f .GPR)[4]! = S - 24 := by bm_reg h4
  have sk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by t32_hk
  split at hrip
  · iapply IH $$ %f %⟨hcfg, hrip, s4, sk⟩ Fr HW HJ Hra K
  · iapply (t32_tail hpr' hcfg hrip s4 sk) $$ HC Hc Fr HW HJ Hra K

set_option maxHeartbeats 32000000 in
/-- `0x406f96`: `2^32` and the value pushed on the x87 stack. -/
theorem t32_fld {f : Regs} (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x406f96#64)
    (h4 : (f .GPR)[4]! = S - 24) (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) :
    ⊢ □ rtCtx pm -∗ codeAt 0x406f50#64 t32Code -∗ t32Fr S nj -∗ rtWorld -∗ joinSt nj -∗
      bytesQ S dq' pm' (qword ra) -∗ t32K E Φ S ra dq' pm' Gr nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  unfold t32Fr
  iintro #HC #Hc ⟨T, B, R1, M, R2⟩ HW HJ Hra K
  ihave %hpm := rtCtx_pm $$ HC
  ihave ⟨%w, M⟩ := t32_word $$ M
  generalize hF : f .GPR = F0 at *
  obtain ⟨V, hV⟩ : ∃ V : BitVec 64, V = ((f .ZMM)[0]!).extractLsb' 0 64 := ⟨_, rfl⟩
  ihave #HN := t32_c_2p32 $$ HC
  xstep Hc with HN (v := 0x41f0000000000000#64)
  all_goals bo_noniris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
  all_goals bo_noniris (try (exact hdat.load8 hfit))
  have eG : f .GPR = F0 := by assumption
  rw [← eG] at h4 hk
  have s4 := h4
  have sk := hk
  clear hk h4
  generalize hF1 : f .GPR = F1 at *
  xstep Hc with M writes (bytesOf 8 V)
  all_goals try (rw [← hV])
  all_goals bo_noniris (try (rw [show F1[4]! + 8#64 = S - 16 by rw [s4]; bv_omega]))
  all_goals bo_noniris (try (rw [hgpr]; rw [s4, show S - 24 + 8#64 = S - 16 by bv_omega]))
  all_goals bo_noniris (try mside)
  xstep Hc with M (v := V)
  all_goals bo_noniris (try (rw [show F1[4]! + 8#64 = S - 16 by rw [s4]; bv_omega]))
  all_goals bo_noniris (try (rw [hgpr]; rw [s4, show S - 24 + 8#64 = S - 16 by bv_omega]))
  all_goals bo_noniris (try mside)
  have t4 : (f .GPR)[4]! = S - 24 := by bm_reg s4
  have tk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [← sk i hi]; first | rfl | (rw [hgpr])
  rw [bytesOf_qword V]
  ihave M := t32_slot $$ M
  iapply (t32_loop (E := E) (Φ := Φ) (S := S) (ra := ra) (Gr := Gr) hpr') $$ HC Hc %f
    %⟨hcfg, hrip, t4, tk⟩ [T B R1 M R2] HW HJ Hra K
  unfold t32Fr; iframe

set_option maxHeartbeats 32000000 in
/-- `0x406fd8`: a value of magnitude below `2^52` truncated towards zero first. -/
theorem t32_trunc {f : Regs} (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x406fd8#64)
    (h4 : (f .GPR)[4]! = S - 24) (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) :
    ⊢ □ rtCtx pm -∗ codeAt 0x406f50#64 t32Code -∗ t32Fr S nj -∗ rtWorld -∗ joinSt nj -∗
      bytesQ S dq' pm' (qword ra) -∗ t32K E Φ S ra dq' pm' Gr nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hc Fr HW HJ Hra K
  generalize hF : f .GPR = F0 at *
  xstep Hc
  have s4 : (f .GPR)[4]! = S - 24 := by bm_reg h4
  have sk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by t32_hk
  clear hgpr hk h4
  generalize hF1 : f .GPR = F1 at *
  xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
  have eG : f .GPR = F1 := by assumption
  rw [← eG] at s4 sk
  iapply (t32_fld hpr' hcfg hrip s4 sk) $$ HC Hc Fr HW HJ Hra K

set_option maxHeartbeats 32000000 in
/-- `to_int32.part.0` from its entry. -/
theorem t32_main {f : Regs} (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x406f50#64)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 8 * t32Wx nj ≤ (f .GPR)[4]!.toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (f .GPR)[7]! -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * t32Wx nj)) (t32Wx nj) -∗ rtWorld -∗ joinSt nj -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗ t32K E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  obtain ⟨S, hS⟩ : ∃ S : Addr, Gr[4]! = S := ⟨_, rfl⟩
  rw [hS] at hal hsl ⊢
  have hk : ∀ i ∈ calleeSaved, Gr[i]! = Gr[i]! := fun _ _ => rfl
  have e := @t32_fr
  unfold t32Fr at e
  iintro #HC #HΦ #Hx Fr HW HJ Hra K
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := t32_code $$ Ht
  ihave ⟨T, B, R1, M, R2⟩ := e.1 $$ Fr
  xstep Hc
  have s4 : (f .GPR)[4]! = S - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [hS]; bv_omega
  have s7 : (f .GPR)[7]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have sk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by t32_hk
  clear hgpr hk
  generalize hF1 : f .GPR = F1 at *
  ihave ⟨%w0, B⟩ := t32_word $$ B
  have hs8 : F1[4]! - 8 = S - 32 := by rw [s4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x406f59#64 := ⟨_, rfl⟩
  xstep Hc with B writes (bytesOf 8 ra1)
  all_goals bo_noniris (try (rw [hs8]))
  all_goals bo_noniris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = S - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have g : ∀ i, i ≠ 4 → (f .GPR)[i]! = F1[i]! := by
    intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have h7c := (g 7 (by decide)).trans s7
  have Mt := to_number_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (nj := nj) hcfg hrip rfl (by rw [h4c]; unfold t32Wx at hsl; bv_omega)
    (by rw [h4c]; unfold t32Wx at hsl; bv_omega)
  rw [h4c, h7c] at Mt
  iapply Mt $$ HC HΦ Hx T HW HJ B
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨T, HW, HJ⟩ B
  ihave B := t32_slot $$ B
  subst hra1
  replace h43 : (f3 .GPR)[4]! = S - 24 := by rw [h43]; bv_omega
  have k3 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = Gr[i]! := fun i hi =>
    (hk3 i hi).trans ((g i (by simp [calleeSaved] at hi; omega)).trans (sk i hi))
  clear hk3 g sk s4 h4c h7c s7 Mt
  generalize hF3 : f3 .GPR = F3 at *
  xstep Hc
  xstep Hc
  xstep Hc
  have t4 : (f3 .GPR)[4]! = S - 24 := by t32_r4 h43
  have tk : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = Gr[i]! := by
    have hk := k3
    t32_hk
  clear k3 h43
  split at hrip
  · iapply (t32_epi (Or.inl rfl) hpr' hcfg hrip t4 tk) $$ Hc [T B R1 M R2] HW HJ Hra K
    unfold t32Fr; iframe
  ihave %hpm := rtCtx_pm $$ HC
  clear hgpr
  generalize hF4 : f3 .GPR = F4 at *
  ihave #HA := t32_c_abs $$ HC
  xstep Hc with HA (v := 0x7fffffffffffffff#64)
  all_goals bo_noniris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
  all_goals bo_noniris (try (exact hdat.load8 hfit))
  xstep Hc
  xstep Hc
  ihave #HX := t32_c_max $$ HC
  xstep Hc with HX (v := 0x7fefffffffffffff#64)
  all_goals bo_noniris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
  all_goals bo_noniris (try (exact hdat.load8 hfit))
  xstep Hc
  have u4 : (f3 .GPR)[4]! = S - 24 := by t32_r4 t4
  have uk : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = Gr[i]! := by
    have hk := tk
    t32_hk
  clear t4 tk
  split at hrip
  · clear hgpr
    generalize hF5 : f3 .GPR = F5 at *
    ihave #HB := t32_c_big $$ HC
    xstep Hc with HB (v := 0x4330000000000000#64)
    all_goals bo_noniris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
    all_goals bo_noniris (try (exact hdat.load8 hfit))
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    have v4 : (f3 .GPR)[4]! = S - 24 := by t32_r4 u4
    have vk : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = Gr[i]! := by
      have hk := uk
      t32_hk
    split at hrip
    · iapply (t32_trunc hpr' hcfg hrip v4 vk) $$ HC Hc [T B R1 M R2] HW HJ Hra K
      unfold t32Fr; iframe
    · iapply (t32_fld hpr' hcfg hrip v4 vk) $$ HC Hc [T B R1 M R2] HW HJ Hra K
      unfold t32Fr; iframe
  · iapply (t32_epi (Or.inl rfl) hpr' hcfg hrip u4 uk) $$ Hc [T B R1 M R2] HW HJ Hra K
    unfold t32Fr; iframe

end body

spec_holds to_int32_spec := by
  replace hrip : f .RIP = 0x406f50#64 := hrip
  exact t32_main hpr' hcfg hrip hal hsl

end SafeJIT.X86.Sep
