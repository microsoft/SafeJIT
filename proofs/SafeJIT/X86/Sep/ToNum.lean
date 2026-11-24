/-
`to_number` (at `0x406d80`, `src/runtime.c`) in the separation logic, on top of `to_string_spec`,
`strncmpz_spec` and `strtod_spec`.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.ToNum
import SafeJIT.X86.Sep.Intf.StrncmpZ
import SafeJIT.X86.Sep.HeapLemmas
import SafeJIT.X86.Sep.Lemmas
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Bridges

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `to_number`, `0x406d80`–`0x406f44`. -/
def tnCode : List Byte :=
  [0x48, 0x89, 0xf8, 0x48, 0xc1, 0xe8, 0x30, 0x48, 0x3d, 0xf9, 0xff, 0x00, 0x00, 0x0f, 0x86, 0x2b,
   0x01, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0xfa, 0xff, 0x48, 0x39, 0xc7,
   0x0f, 0x84, 0x50, 0x01, 0x00, 0x00, 0x48, 0x89, 0xfa, 0x48, 0x83, 0xe8, 0x01, 0x48, 0x83, 0xe2,
   0xfd, 0x48, 0x39, 0xc2, 0x0f, 0x84, 0x85, 0x01, 0x00, 0x00, 0x48, 0xb8, 0x03, 0x00, 0x00, 0x00,
   0x00, 0x00, 0xfa, 0xff, 0x48, 0x39, 0xc7, 0x0f, 0x84, 0x69, 0x01, 0x00, 0x00, 0x55, 0x48, 0x89,
   0xf8, 0x53, 0x48, 0xbb, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x48, 0x21, 0xd8, 0x48,
   0x83, 0xec, 0x18, 0x8b, 0x10, 0x83, 0xfa, 0x01, 0x75, 0x23, 0x48, 0xbd, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0xfc, 0xff, 0x0f, 0x1f, 0x40, 0x00, 0xe8, 0x53, 0xf5, 0xff, 0xff, 0x48, 0x89, 0xc7,
   0x48, 0x21, 0xd8, 0x8b, 0x10, 0x48, 0x09, 0xef, 0x83, 0xfa, 0x01, 0x74, 0xeb, 0x48, 0x8d, 0x58,
   0x08, 0x48, 0xb8, 0x00, 0x26, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x85, 0xd2, 0x74, 0x17, 0xe9,
   0x8b, 0x00, 0x00, 0x00, 0x0f, 0x1f, 0x40, 0x00, 0x48, 0x0f, 0xa3, 0xe8, 0x0f, 0x83, 0x9d, 0x00,
   0x00, 0x00, 0x48, 0x83, 0xc3, 0x01, 0x0f, 0xb6, 0x2b, 0x40, 0x80, 0xfd, 0x20, 0x76, 0xe9, 0xba,
   0x08, 0x00, 0x00, 0x00, 0xbe, 0x0a, 0x84, 0x41, 0x00, 0x48, 0x89, 0xdf, 0xe8, 0xdf, 0x3f, 0x00,
   0x00, 0x85, 0xc0, 0x0f, 0x84, 0x84, 0x00, 0x00, 0x00, 0xba, 0x09, 0x00, 0x00, 0x00, 0xbe, 0x09,
   0x84, 0x41, 0x00, 0x48, 0x89, 0xdf, 0xe8, 0xc5, 0x3f, 0x00, 0x00, 0x85, 0xc0, 0x0f, 0x85, 0x8c,
   0x00, 0x00, 0x00, 0x48, 0x8d, 0x43, 0x09, 0xf2, 0x0f, 0x10, 0x05, 0x89, 0x26, 0x01, 0x00, 0x48,
   0x89, 0x44, 0x24, 0x08, 0x48, 0xb9, 0x00, 0x26, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x48, 0x39,
   0xc3, 0x75, 0x14, 0xeb, 0x1a, 0x0f, 0x1f, 0x00, 0x48, 0x0f, 0xa3, 0xd1, 0x73, 0x52, 0x48, 0x83,
   0xc0, 0x01, 0x48, 0x89, 0x44, 0x24, 0x08, 0x0f, 0xb6, 0x10, 0x80, 0xfa, 0x20, 0x76, 0xe9, 0xf2,
   0x0f, 0x10, 0x05, 0x59, 0x26, 0x01, 0x00, 0x48, 0x83, 0xc4, 0x18, 0x5b, 0x5d, 0xc3, 0x74, 0x06,
   0x66, 0x48, 0x0f, 0x6e, 0xc7, 0xc3, 0x66, 0x0f, 0xef, 0xc0, 0xf2, 0x0f, 0x2a, 0xc7, 0xc3, 0x66,
   0x0f, 0xef, 0xc0, 0x40, 0x84, 0xed, 0x74, 0xdf, 0xe9, 0x62, 0xff, 0xff, 0xff, 0x48, 0x8d, 0x43,
   0x08, 0xf2, 0x0f, 0x10, 0x05, 0x17, 0x26, 0x01, 0x00, 0x48, 0x89, 0x44, 0x24, 0x08, 0xeb, 0x94,
   0x84, 0xd2, 0x74, 0xc3, 0xeb, 0xb9, 0xf2, 0x0f, 0x10, 0x05, 0x1a, 0x26, 0x01, 0x00, 0xc3, 0x89,
   0xe8, 0x83, 0xe0, 0xdf, 0x83, 0xe8, 0x41, 0x3c, 0x19, 0x76, 0xa4, 0x40, 0x80, 0xfd, 0x2d, 0x75,
   0x0e, 0x0f, 0xb6, 0x43, 0x01, 0x83, 0xe0, 0xdf, 0x83, 0xe8, 0x41, 0x3c, 0x19, 0x76, 0x90, 0x48,
   0x8d, 0x74, 0x24, 0x08, 0x48, 0x89, 0xdf, 0xe8, 0x14, 0x41, 0x00, 0x00, 0x48, 0x8b, 0x44, 0x24,
   0x08, 0xe9, 0x4e, 0xff, 0xff, 0xff, 0xf2, 0x0f, 0x10, 0x05, 0xd2, 0x25, 0x01, 0x00, 0xc3, 0x66,
   0x0f, 0xef, 0xc0, 0xc3]

variable [G : EngineGS] [HG : HeapGS] [J : SafeJIT.Sep.JitModel]
variable [SafeJIT.Holds to_string_spec.Stmt] [SafeJIT.Holds strncmpz_spec.Stmt]
variable [SafeJIT.Holds strtod_spec.Stmt]

open Lean Elab Tactic in
/-- Run `t` unless the goal is an Iris entailment (the continuation of `xstep`). -/
elab "tn_noniris " t:tactic : tactic => do
  let g ← getMainGoal
  if (← instantiateMVars (← g.getType)).consumeMData.isAppOfArity ``Iris.ProofMode.Entails' 4 then
    pure ()
  else evalTactic t

set_option maxRecDepth 100000 in
theorem to_number_code : textCode ⊢ codeAt 0x406d80#64 tnCode := textCode_code (by decide +kernel)

theorem tn_inf_c {pm : Perm} : rtCtx pm ⊢ bytesQ 0x419500#64 .discard pm (qword 0x7ff0000000000000#64) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))
theorem tn_ninf_c {pm : Perm} : rtCtx pm ⊢ bytesQ 0x419508#64 .discard pm (qword 0xfff0000000000000#64) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))
theorem tn_nan_c {pm : Perm} : rtCtx pm ⊢ bytesQ 0x419510#64 .discard pm (qword 0x7ff8000000000000#64) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))
theorem tn_one_c {pm : Perm} : rtCtx pm ⊢ bytesQ 0x419518#64 .discard pm (qword 0x3ff0000000000000#64) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

/-- `"Infinity"`. -/
def infB : List Byte := [73, 110, 102, 105, 110, 105, 116, 121]

theorem tn_infS {pm : Perm} : rtCtx pm ⊢ bytesQ 0x41840a#64 .discard pm (infB ++ [0]) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))
theorem tn_ninfS {pm : Perm} : rtCtx pm ⊢ bytesQ 0x418409#64 .discard pm ((45 :: infB) ++ [0]) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))
theorem tn_sdRo {pm : Perm} : rtCtx pm ⊢ sdRo pm :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

section heap
set_option maxRecDepth 100000

variable {E : CoPset} {Φ : Byte → IP} {S ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
  {Gr : Vector (BitVec 64) 16}

/-- `to_number`'s frame below the return address at `S`: the return-address slot of its calls,
three scratch words (`end` at `S - 32`), and the saved RBX and RBP. -/
abbrev tnF (S : Addr) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(slots (S - 48) 1 ∗ slots (S - 40) 1 ∗ slots (S - 32) 1 ∗ slots (S - 24) 1 ∗
    bytesAt (S - 16) rwPerm (qword Gr[3]!) ∗ bytesAt (S - 8) rwPerm (qword Gr[5]!))

/-- The continuation of `to_number_spec`. -/
abbrev tnK (E : CoPset) (Φ : Byte → IP) (S ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (nj : Nat) : IP :=
  retK E Φ S ra dq' pm' Gr (fun _ => iprop(
    slots (S - BitVec.ofNat 64 (8 * tnWx nj)) (tnWx nj) ∗ rtWorld ∗ joinSt nj))

/-- The runtime's world with the heap replaced by `H`. -/
def tnWorld (H : IP) : IP := iprop(∃ os, osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗ H ∗
  bnAt &x#64 ∗ anyBytes &edig#64 780 ∗ sdWorld)

/-- The state inside `to_number`'s frame, with the world `W`. -/
abbrev tnM (E : CoPset) (Φ : Byte → IP) (S ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (nj : Nat) (W : IP) : IP :=
  iprop(tnF S Gr ∗ slots (S - BitVec.ofNat 64 (8 * tnWx nj)) (tsWx nj) ∗ W ∗ joinSt nj ∗
    bytesQ S dq' pm' (qword ra) ∗ tnK E Φ S ra dq' pm' Gr nj)

/-- `tnM` while the bytes `B` of a string are borrowed from the heap. -/
abbrev tnMS (E : CoPset) (Φ : Byte → IP) (S ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (nj : Nat) (B : IP) : IP :=
  tnM E Φ S ra dq' pm' Gr nj (tnWorld iprop(B -∗ heapInv))

theorem tn_slot {a : Addr} {w : BitVec 64} : bytesAt a rwPerm (qword w) ⊢ slots a 1 := by
  iintro H
  rw [← bytesOf_qword]
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

theorem tn_close (hsl : 8 * tnWx nj ≤ S.toNat) :
    tnF S Gr ∗ slots (S - BitVec.ofNat 64 (8 * tnWx nj)) (tsWx nj) ⊢
      slots (S - BitVec.ofNat 64 (8 * tnWx nj)) (tnWx nj) := by
  iintro ⟨⟨H0, H1, H2, H3, H4, H5⟩, Hl⟩
  ihave H4 := tn_slot $$ H4
  ihave H5 := tn_slot $$ H5
  unfold tnWx at hsl ⊢
  ihave Hl := slots_cat (tsWx nj) 1 (by bv_omega) $$ Hl H0
  ihave Hl := slots_cat (tsWx nj + 1) 1 (by bv_omega) $$ Hl H1
  ihave Hl := slots_cat (tsWx nj + 1 + 1) 1 (by bv_omega) $$ Hl H2
  ihave Hl := slots_cat (tsWx nj + 1 + 1 + 1) 1 (by bv_omega) $$ Hl H3
  ihave Hl := slots_cat (tsWx nj + 1 + 1 + 1 + 1) 1 (by bv_omega) $$ Hl H4
  iapply slots_cat (tsWx nj + 1 + 1 + 1 + 1 + 1) 1 (by bv_omega) $$ Hl H5

/-- Return the borrowed bytes. -/
theorem tnMS_close {B : IP} :
    ⊢ B -∗ tnMS E Φ S ra dq' pm' Gr nj B -∗ tnM E Φ S ra dq' pm' Gr nj rtWorld := by
  iintro Hb ⟨HF, Hl, HW, HJ, HR, K⟩
  unfold tnWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, HR2⟩
  ihave HH := HH $$ Hb
  isplitl [HF]; · iexact HF
  isplitl [Hl]; · iexact Hl
  isplitl [Hos HS He HA HH HR2]
  · unfold rtWorld; iexists os; iframe
  iframe HJ HR K

/-- Borrow a string's bytes from the heap. -/
theorem tnM_borrow_str {q : Addr} {cs : List Byte} :
    ⊢ tnM E Φ S ra dq' pm' Gr nj rtWorld -∗ objAt q (.str cs) -∗ ∃ dq,
      bytesQ (q + 8#64) dq rwPerm (cs ++ [0]) ∗
      tnMS E Φ S ra dq' pm' Gr nj (bytesQ (q + 8#64) dq rwPerm (cs ++ [0])) := by
  iintro ⟨HF, Hl, HW, HJ, HR, K⟩ #Ho
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, HR2⟩
  icases heap_borrow_str (LS := []) $$ HH Ho with ⟨%dq, HH, Ht0, Hln, Hb, Hret⟩
  iexists dq
  iframe Hb
  isplitl [HF]; · iexact HF
  isplitl [Hl]; · iexact Hl
  isplitl [Hos HS He HA HH HR2 Ht0 Hln Hret]
  · unfold tnWorld; iexists os; iframe Hos HS He HA HR2
    iintro Hb; iapply Hret $$ Ht0 Hln Hb HH
  iframe HJ HR K

/-- Borrow fewer bytes. -/
theorem tnMS_mono {B B' : IP} :
    ⊢ (B' -∗ B) -∗ tnMS E Φ S ra dq' pm' Gr nj B -∗ tnMS E Φ S ra dq' pm' Gr nj B' := by
  iintro Hw ⟨HF, Hl, HW, HJ, HR, K⟩
  unfold tnWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, HR2⟩
  isplitl [HF]; · iexact HF
  isplitl [Hl]; · iexact Hl
  isplitl [Hos HS He HA HH HR2 Hw]
  · unfold tnWorld; iexists os; iframe Hos HS He HA HR2
    iintro Hb; iapply HH; iapply Hw $$ Hb
  iframe HJ HR K

/-- Registers 12–15 of `f` are those of `Gr`. -/
abbrev TK (Gr : Vector (BitVec 64) 16) (f : Regs) : Prop := ∀ i, 12 ≤ i → i < 16 → (f .GPR)[i]! = Gr[i]!

set_option hygiene false in
/-- `TK` after a step that only writes registers below 12 (from `hk` about `F0`). -/
macro "tnk" : tactic => `(tactic| (
  intro i a b; rw [hgpr]; (try simp (disch := omega) only [vector_set!_getElem!_ne]); exact hk i a b))

omit G in
theorem tn_load8_at {μ : Mem} {a b : Addr} {p : Perm} {w : BitVec 64} (h : Holds μ b p (qword w))
    (hw : b.toNat + (qword w).length < 2 ^ 64) (e : a = b) : μ.load a 8 = some w :=
  e ▸ h.load8 hw

omit G in
theorem tn_read8_at {μ : Mem} {a b : Addr} {p : Perm} {w : BitVec 64}
    (h : Holds μ b p (qword w)) (hw : b.toNat + (qword w).length < 2 ^ 64) (hq : p.r = true)
    (e : a = b) : μ.readable a 8 := by
  subst e; simpa using h.readable hw hq (n := 8) (off := 0) (by simp [qword])

set_option hygiene false in
/-- Pop a saved register of the frame. -/
macro "tnpop " H:ident v:term:max : tactic => `(tactic| (
  xstep Hc with $H (v := $v)
  all_goals tn_noniris (try (exact tn_load8_at hdat hfit (by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega)))
  all_goals tn_noniris (try (exact tn_read8_at hdat hfit (by first | rfl | exact hpr') (by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega)))))

set_option maxHeartbeats 8000000 in
/-- The epilogue at `0x406eb7`. -/
theorem tn_ret {f : Regs} (hpr' : pm'.r = true) (hsl : 8 * tnWx nj ≤ S.toNat)
    (hcfg : Cfg f) (hrip : f .RIP = 0x406eb7#64) (h4 : (f .GPR)[4]! = S - 40) (hk : TK Gr f) :
    ⊢ codeAt 0x406d80#64 tnCode -∗ tnM E Φ S ra dq' pm' Gr nj rtWorld -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc ⟨⟨H0, H1, H2, H3, H4, H5⟩, Hl, HW, HJ, Hra, K⟩
  unfold TK at hk
  generalize hF : f .GPR = F0 at *
  xstep Hc
  tnpop H4 Gr[3]!
  tnpop H5 Gr[5]!
  tnpop Hra ra
  have hret : XRet Gr S ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]
      bv_omega
    · intro j hj
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
      rw [hgpr]
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        refine hk _ ?_ ?_ <;> decide
  iapply K $$ %f %hret [H0 H1 H2 H3 H4 H5 Hl HW HJ] Hra
  isplitl [H0 H1 H2 H3 H4 H5 Hl]
  · iapply tn_close (Gr := Gr) hsl $$ [H0 H1 H2 H3 H4 H5 Hl]
    isplitl [H0 H1 H2 H3 H4 H5]
    · unfold tnF; iframe
    iexact Hl
  iframe HW HJ

set_option maxHeartbeats 8000000 in
/-- `0x406eaf`: NaN, then the epilogue. -/
theorem tn_nan {f : Regs} {pm : Perm} (hpr' : pm'.r = true) (hsl : 8 * tnWx nj ≤ S.toNat)
    (hcfg : Cfg f) (hrip : f .RIP = 0x406eaf#64) (h4 : (f .GPR)[4]! = S - 40) (hk : TK Gr f) :
    ⊢ □ rtCtx pm -∗ codeAt 0x406d80#64 tnCode -∗ tnM E Φ S ra dq' pm' Gr nj rtWorld -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hc HM
  ihave #HN := tn_nan_c $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  xstep Hc with HN (v := 0x7ff8000000000000#64)
  all_goals tn_noniris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
  all_goals tn_noniris (try (exact hdat.load8 hfit))
  rw [← hgpr] at h4
  iapply (tn_ret hpr' hsl hcfg hrip h4 (fun i a b => by rw [hgpr]; exact hk i a b)) $$ Hc HM

/-- Take `end`'s slot (at `S - 32`) out of the state. -/
theorem tnM_end {W : IP} :
    tnM E Φ S ra dq' pm' Gr nj W ⊢ (∃ w : BitVec 64, bytesAt (S - 32) rwPerm (qword w)) ∗
      ((∃ w : BitVec 64, bytesAt (S - 32) rwPerm (qword w)) -∗ tnM E Φ S ra dq' pm' Gr nj W) := by
  iintro ⟨⟨H0, H1, H2, H3, H4, H5⟩, Hl, HW, HJ, Hra, K⟩
  ihave ⟨⟨%w, H2⟩, -⟩ := slots_succ.1 $$ H2
  rw [ptsN_eq_bytes, bytesOf_qword]
  isplitl [H2]; · iexists w; iexact H2
  iintro ⟨%w', H2⟩
  ihave H2 := tn_slot $$ H2
  isplitl [H0 H1 H2 H3 H4 H5]; · unfold tnF; iframe
  iframe

/-- The trail loop at `0x406ea7`, at byte `k` of the C string `u` at `s`. -/
abbrev tnTrail (E : CoPset) (Φ : Byte → IP) (S ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (nj : Nat) (pm : Perm) (s : Addr) (u : List Byte) (dq : DFrac)
    (k : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x406ea7#64 → (f .GPR)[4]! = S - 40 → TK Gr f →
    (f .GPR)[0]! = s + BitVec.ofNat 64 k → (f .GPR)[1]! = 0x100002600#64 →
    ⊢ □ rtCtx pm -∗ codeAt 0x406d80#64 tnCode -∗ bytesQ s dq rwPerm (u ++ [0]) -∗
      tnMS E Φ S ra dq' pm' Gr nj (bytesQ s dq rwPerm (u ++ [0])) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

omit G in
theorem tn_bit_nz {c : BitVec 8}
    (h : ¬ BitVec.setWidth 1 (0x100002600#64 >>> (BitVec.setWidth 64 c &&& 63#64)) = 0#1) : c ≠ 0 := by
  intro e; subst e; exact h (by decide)

set_option hygiene false in
/-- RSP and `TK` of `f` after steps writing registers 0–3 (from `h4`, `hk` about `F0`). -/
macro "tnregs" : tactic => `(tactic| (
  have h4' : (f .GPR)[4]! = S - 40 := by
    rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]); exact h4
  have hk' : TK Gr f := by tnk))

set_option maxHeartbeats 8000000 in
theorem tn_trail_iter {pm : Perm} {s : Addr} {u : List Byte} {dq : DFrac} {k : Nat}
    (hpr' : pm'.r = true) (hsl : 8 * tnWx nj ≤ S.toNat) (h0 : (0 : Byte) ∉ u) (hku : k ≤ u.length)
    (hnext : k < u.length → tnTrail E Φ S ra dq' pm' Gr nj pm s u dq (k + 1)) :
    tnTrail E Φ S ra dq' pm' Gr nj pm s u dq k := by
  intro f hcfg hrip h4 hk h0r h1r
  iintro #HC #Hc Hb HM
  unfold TK at hk
  generalize hF : f .GPR = F0 at *
  xstep Hc with Hb (v := (u ++ [0]).getD k 0)
  all_goals tn_noniris (try (rw [h0r]))
  all_goals tn_noniris (try (exact (huser k (by simp; omega)).canonical))
  all_goals tn_noniris (try (exact hdat.load1 (by simp; omega)))
  all_goals tn_noniris (try (exact hdat.readable hfit rfl (by simp; omega)))
  xstep Hc
  xstep Hc
  have hz := cstr_getD_eq_zero h0 hku
  generalize hc : (u ++ [0]).getD k 0 = c at *
  split at hrip
  · xstep Hc
    xstep Hc
    rw [h1r] at hrip
    split at hrip
    · xstep Hc
      xstep Hc
      split at hrip
      · tnregs
        ihave HM := tnMS_close $$ Hb HM
        iapply (tn_ret hpr' hsl hcfg hrip h4' hk') $$ Hc HM
      · xstep Hc
        tnregs
        ihave HM := tnMS_close $$ Hb HM
        iapply (tn_nan hpr' hsl hcfg hrip h4' hk') $$ HC Hc HM
    · rename_i hbit
      have hck : k < u.length := by
        rcases Nat.lt_or_eq_of_le hku with h | h
        · exact h
        · exact absurd (hz.2 h) (tn_bit_nz hbit)
      xstep Hc
      ihave ⟨⟨%w, H2⟩, Hcl⟩ := tnM_end $$ HM
      rw [← bytesOf_qword]
      obtain ⟨v, hv⟩ : ∃ v : BitVec 64, v = F0[0]! + 1#64 := ⟨_, rfl⟩
      have hs32 : F0[4]! + 8#64 = S - 32 := by rw [h4]; bv_omega
      xstep Hc with H2 writes (bytesOf 8 v)
      all_goals tn_noniris (try (rw [hs32]))
      all_goals tn_noniris (try (subst hv; mside))
      rw [bytesOf_qword]
      ihave HM := Hcl $$ [H2]
      · iexists v; iexact H2
      tnregs
      iapply (hnext hck f hcfg hrip h4' hk' (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h0r]; bv_omega)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h1r]))
        $$ HC Hc Hb HM
  · tnregs
    ihave HM := tnMS_close $$ Hb HM
    iapply (tn_nan hpr' hsl hcfg hrip h4' hk') $$ HC Hc HM

theorem tn_trail {pm : Perm} {s : Addr} {u : List Byte} {dq : DFrac} {k : Nat}
    (hpr' : pm'.r = true) (hsl : 8 * tnWx nj ≤ S.toNat) (h0 : (0 : Byte) ∉ u) (hku : k ≤ u.length) :
    tnTrail E Φ S ra dq' pm' Gr nj pm s u dq k := by
  obtain ⟨n, hn⟩ : ∃ n, u.length - k = n := ⟨_, rfl⟩
  induction n generalizing k with
  | zero => exact tn_trail_iter hpr' hsl h0 hku (fun h => by omega)
  | succ n ih => exact tn_trail_iter hpr' hsl h0 hku (fun h => ih (by omega) (by omega))

set_option maxHeartbeats 8000000 in
/-- `0x406e84`: NaN if nothing was parsed, else check the rest is whitespace. -/
theorem tn_tail {f : Regs} {pm : Perm} {s : Addr} {u : List Byte} {dq : DFrac} {k : Nat}
    (hpr' : pm'.r = true) (hsl : 8 * tnWx nj ≤ S.toNat) (h0 : (0 : Byte) ∉ u) (hku : k ≤ u.length)
    (hcfg : Cfg f) (hrip : f .RIP = 0x406e84#64) (h4 : (f .GPR)[4]! = S - 40) (hk : TK Gr f)
    (h0r : (f .GPR)[0]! = s + BitVec.ofNat 64 k) (h3r : (f .GPR)[3]! = s) :
    ⊢ □ rtCtx pm -∗ codeAt 0x406d80#64 tnCode -∗ bytesQ s dq rwPerm (u ++ [0]) -∗
      tnMS E Φ S ra dq' pm' Gr nj (bytesQ s dq rwPerm (u ++ [0])) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hc Hb HM
  unfold TK at hk
  generalize hF : f .GPR = F0 at *
  xstep Hc
  xstep Hc
  xstep Hc
  split at hrip
  · tnregs
    iapply (tn_trail hpr' hsl h0 hku f hcfg hrip h4' hk'
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h0r])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]))
      $$ HC Hc Hb HM
  · xstep Hc
    tnregs
    ihave HM := tnMS_close $$ Hb HM
    iapply (tn_nan hpr' hsl hcfg hrip h4' hk') $$ HC Hc HM

set_option maxHeartbeats 16000000 in
/-- `0x406f1f`: `d = strtod(s, &end)`, then the tail. -/
theorem tn_sd {f : Regs} {pm : Perm} {s : Addr} {u : List Byte} {dq : DFrac}
    (hpr' : pm'.r = true) (hsl : 8 * tnWx nj ≤ S.toNat) (hal : S.toNat % 16 = 8) (h0 : (0 : Byte) ∉ u)
    (hcfg : Cfg f) (hrip : f .RIP = 0x406f1f#64) (h4 : (f .GPR)[4]! = S - 40) (hk : TK Gr f)
    (h3r : (f .GPR)[3]! = s) :
    ⊢ □ rtCtx pm -∗ codeAt 0x406d80#64 tnCode -∗ bytesQ s dq rwPerm (u ++ [0]) -∗
      tnMS E Φ S ra dq' pm' Gr nj (bytesQ s dq rwPerm (u ++ [0])) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hc Hb ⟨⟨H0, H1, H2, H3, H4, H5⟩, Hl, HW, HJ, Hra, K⟩
  ihave #HT := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HR := tn_sdRo $$ HC
  have hW : 10 ≤ tsWx nj := by unfold tsWx; omega
  ihave ⟨Hl, Hs⟩ := (slots_split (a := S - BitVec.ofNat 64 (8 * tnWx nj)) (b := S - 128)
    (tsWx nj - 10) 10 (by unfold tnWx at hsl ⊢; bv_omega)).1 $$ [Hl]
  · rw [show tsWx nj - 10 + 10 = tsWx nj by omega]; iexact Hl
  unfold tnWorld sdWorld anyBytes
  icases HW with ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, ⟨%ds, %hds, Hdig⟩, Hnum, Hden⟩
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ H0
  ihave ⟨H2, -⟩ := slots_succ.1 $$ H2
  rw [ptsN_eq_bytes 8 (S - 48) w0]
  unfold TK at hk
  generalize hF : f .GPR = F0 at *
  xstep Hc
  xstep Hc
  have e1 := hgpr
  generalize hF1 : f .GPR = F1 at *
  have hs8 : F1[4]! - 8 = S - 48 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x406f2c#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals tn_noniris (try (rw [hs8]))
  all_goals tn_noniris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = S - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = s := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3r]
  have h6c : (f .GPR)[6]! = S - 32 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
    bv_omega
  have h3c : (f .GPR)[3]! = s := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h3r]
  have hkc : ∀ i, 12 ≤ i → i < 16 → (f .GPR)[i]! = Gr[i]! := by
    intro i a b; rw [hgpr, e1]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hk i a b
  have M := strtod_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (dq := dq)
    (ps := rwPerm) (pm := pm) (str := u) (ds := ds) hcfg hrip rfl rfl hpm hds
  rw [h4c, h7c, h6c] at M
  ihave Hs := slots_mv (b := S - 48 - 80) (by bv_omega) $$ Hs
  ihave Hend : endOut (S - 32) $$ [H2]
  · iright; isplitr
    · ipureintro; bv_omega
    · iexact H2
  iapply M $$ HT HR Hs Hb Hend He Hdig Hnum Hden H0
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Hs, Hb, HE, He, ⟨%ds', %hds', Hdig⟩, Hnum, Hden⟩ H0
  icases HE with (%hn | ⟨-, %k, %hku, HE⟩)
  · exfalso; unfold tnWx at hsl; bv_omega
  rw [ptsN_eq_bytes 8 (S - 32), bytesOf_qword]
  have h3d : (f3 .GPR)[3]! = s := (hk3 3 (by decide)).trans h3c
  have hkd : ∀ i, 12 ≤ i → i < 16 → (f3 .GPR)[i]! = Gr[i]! := by
    intro i a b
    have : i ∈ calleeSaved := by
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]; omega
    exact (hk3 i this).trans (hkc i a b)
  have h4d : (f3 .GPR)[4]! = S - 40 := by rw [h43]; bv_omega
  rw [hra1] at hrip3
  clear hrip hgpr e1 hF hF1 hk hkc h4c h7c h6c h3c M
  generalize hF3 : f3 .GPR = F3 at *
  xstep Hc with HE (v := s + BitVec.ofNat 64 k)
  all_goals tn_noniris (try (exact tn_load8_at hdat hfit (by rw [h4d]; bv_omega)))
  all_goals tn_noniris (try (exact tn_read8_at hdat hfit rfl (by rw [h4d]; bv_omega)))
  have hcan : S - 40 + 8#64 = S - 32 + BitVec.ofNat 64 0 := by bv_omega
  all_goals tn_noniris (try (rw [h4d, hcan]; exact (huser 0 (by simp [qword])).canonical))
  xstep Hc
  have h4' : (f3 .GPR)[4]! = S - 40 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4d]
  have hk' : TK Gr f3 := by
    intro i a b; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hkd i a b
  ihave H0 := tn_slot $$ H0
  ihave HE := tn_slot $$ HE
  ihave Hl := (slots_split (a := S - BitVec.ofNat 64 (8 * tnWx nj)) (b := S - 128)
    (tsWx nj - 10) 10 (by unfold tnWx at hsl ⊢; bv_omega)).2 $$ [Hl Hs]
  · iframe Hl; iapply slots_mv (by bv_omega) $$ Hs
  rw [show tsWx nj - 10 + 10 = tsWx nj by omega]
  iapply (tn_tail hpr' hsl h0 hku hcfg hrip h4' hk'
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3d])) $$ HC Hc Hb [-]
  isplitl [H0 H1 HE H3 H4 H5]
  · unfold tnF; iframe
  isplitl [Hl]; · iexact Hl
  isplitl [Hos HS He HA HH Hbn Hd Hdig Hnum Hden]
  · unfold tnWorld sdWorld anyBytes; iexists os; iframe; ipureintro; exact hds'
  iframe

omit G in
theorem tn_pos {u : List Byte} (h : (u ++ [0]).getD 0 0 ≠ 0) : 0 < u.length := by
  cases u with
  | nil => exact absurd rfl h
  | cons => simp

set_option hygiene false in
/-- The registers 3 and 4 and `TK` of `f` (from `h3r`, `h4`, `hk` about `F0`). -/
macro "tnregs3" : tactic => `(tactic| (
  have h3' : (f .GPR)[3]! = s := by
    rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]); exact h3r
  tnregs))

set_option maxHeartbeats 16000000 in
/-- `0x406eff`: reject `isalpha(s[0]) || (s[0] == '-' && isalpha(s[1]))`, else `strtod`. -/
theorem tn_alpha {f : Regs} {pm : Perm} {s : Addr} {u : List Byte} {dq : DFrac}
    (hpr' : pm'.r = true) (hsl : 8 * tnWx nj ≤ S.toNat) (hal : S.toNat % 16 = 8) (h0 : (0 : Byte) ∉ u)
    (hc0 : (u ++ [0]).getD 0 0 ≠ 0)
    (hcfg : Cfg f) (hrip : f .RIP = 0x406eff#64) (h4 : (f .GPR)[4]! = S - 40) (hk : TK Gr f)
    (h3r : (f .GPR)[3]! = s) :
    ⊢ □ rtCtx pm -∗ codeAt 0x406d80#64 tnCode -∗ bytesQ s dq rwPerm (u ++ [0]) -∗
      tnMS E Φ S ra dq' pm' Gr nj (bytesQ s dq rwPerm (u ++ [0])) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hl := tn_pos hc0
  iintro #HC #Hc Hb HM
  unfold TK at hk
  generalize hF : f .GPR = F0 at *
  iterate 5 xstep Hc
  split at hrip
  · tnregs
    ihave HM := tnMS_close $$ Hb HM
    iapply (tn_nan hpr' hsl hcfg hrip h4' hk') $$ HC Hc HM
  · xstep Hc
    xstep Hc
    split at hrip
    · tnregs3
      iapply (tn_sd hpr' hsl hal h0 hcfg hrip h4' hk' h3') $$ HC Hc Hb HM
    · xstep Hc with Hb (v := (u ++ [0]).getD 1 0)
      all_goals tn_noniris (try (rw [h3r]))
      all_goals tn_noniris (try (exact (huser 1 (by simp; omega)).canonical))
      all_goals tn_noniris (try (exact hdat.load1 (by simp; omega)))
      all_goals tn_noniris (try (exact hdat.readable hfit rfl (by simp; omega)))
      iterate 4 xstep Hc
      split at hrip
      · tnregs
        ihave HM := tnMS_close $$ Hb HM
        iapply (tn_nan hpr' hsl hcfg hrip h4' hk') $$ HC Hc HM
      · tnregs3
        iapply (tn_sd hpr' hsl hal h0 hcfg hrip h4' hk' h3') $$ HC Hc Hb HM

set_option maxHeartbeats 16000000 in
/-- `0x406e3f` and `0x406e59`: `strncmp(s, sb, n)` for `sb` = `"Infinity"` or `"-Infinity"`. -/
theorem tn_strn {f : Regs} {pm : Perm} {s : Addr} {u : List Byte} {dq : DFrac}
    {pc rb a : Addr} {n : Nat} {sb : List Byte}
    (hpc : (pc = 0x406e3f#64 ∧ rb = 0x406e51#64 ∧ a = 0x41840a#64 ∧ n = 8) ∨
      (pc = 0x406e59#64 ∧ rb = 0x406e6b#64 ∧ a = 0x418409#64 ∧ n = 9))
    (h0 : (0 : Byte) ∉ u) (h0b : (0 : Byte) ∉ sb)
    (hcfg : Cfg f) (hrip : f .RIP = pc) (h4 : (f .GPR)[4]! = S - 40) (hk : TK Gr f)
    (h3r : (f .GPR)[3]! = s) :
    ⊢ □ rtCtx pm -∗ codeAt 0x406d80#64 tnCode -∗ □ bytesQ a .discard pm (sb ++ [0]) -∗
      bytesQ s dq rwPerm (u ++ [0]) -∗ tnMS E Φ S ra dq' pm' Gr nj (bytesQ s dq rwPerm (u ++ [0])) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = rb ∧ (f' .GPR)[4]! = S - 40 ∧ TK Gr f' ∧ (f' .GPR)[3]! = s ∧
          ((f' .GPR)[0]!.setWidth 32 = 0 → u.take n = sb.take n)⌝ -∗
        bytesQ s dq rwPerm (u ++ [0]) -∗ tnMS E Φ S ra dq' pm' Gr nj (bytesQ s dq rwPerm (u ++ [0])) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hc #Hsb Hb ⟨⟨H0, H1, H2, H3, H4, H5⟩, Hl, HW, HJ, Hra, K⟩ Kc
  ihave #HT := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ H0
  rw [ptsN_eq_bytes 8 (S - 48) w0]
  unfold TK at hk
  generalize hF : f .GPR = F0 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = rb := ⟨_, rfl⟩
  rcases hpc with ⟨rfl, rfl, ha, hn⟩ | ⟨rfl, rfl, ha, hn⟩
  all_goals
    xstep Hc
    xstep Hc
    xstep Hc
    have e1 := hgpr
    generalize hF1 : f .GPR = F1 at *
    have hs8 : F1[4]! - 8 = S - 48 := by
      rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
    xstep Hc with H0 writes (bytesOf 8 ra1)
    all_goals tn_noniris (try (rw [hs8]))
    all_goals tn_noniris (try (subst hra1; mside))
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = S - 48 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
    have h7c : (f .GPR)[7]! = s := by
      rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3r]
    have h6c : (f .GPR)[6]! = a := by
      rw [ha, hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have h2c : (f .GPR)[2]!.toNat = n := by
      rw [hn, hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
    have h3c : (f .GPR)[3]! = s := by
      rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h3r]
    have hkc : ∀ i, 12 ≤ i → i < 16 → (f .GPR)[i]! = Gr[i]! := by
      intro i a b; rw [hgpr, e1]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hk i a b
    have M := strncmpz_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
      (dqa := dq) (dqb := .discard) (pa := rwPerm) (pb := pm) (sa := u) (sb := sb)
      hcfg hrip h0 h0b h2c rfl hpm rfl
    rw [h4c, h7c, h6c] at M
    iapply M $$ HT Hb Hsb H0
    iintro %f3 %⟨hcfg3, hrip3, r0, r1, r8, hg3, hz⟩ Hb - H0
    rw [h7c]
    ihave H0 := tn_slot $$ H0
    iapply Kc $$ %f3 [] Hb [H0 H1 H2 H3 H4 H5 Hl HW HJ Hra K]
    · ipureintro
      refine ⟨hcfg3, by rw [hrip3, hra1], ?_, ?_, ?_, ?_⟩
      · rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_self, h4c]; bv_omega
      · intro i a b; rw [hg3]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hkc i a b
      · rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_ne, h3c]
      · rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact hz
    · isplitl [H0 H1 H2 H3 H4 H5]; · unfold tnF; iframe
      iframe

omit G in
theorem tn_zf {t : BitVec 32} (h : BitVec.ofBool (t == 0) = 1#1) : t = 0 := by
  revert h; bv_decide

omit G in
theorem tn_zf' {t : BitVec 32} (h : ¬ BitVec.ofBool (t == 0) = 0#1) : t = 0 := by
  revert h; bv_decide

set_option maxHeartbeats 16000000 in
/-- `0x406e3f`: `"Infinity"` (`k = 8`) or `"-Infinity"` (`k = 9`), else `tn_alpha`. -/
theorem tn_inf {f : Regs} {pm : Perm} {s : Addr} {u : List Byte} {dq : DFrac}
    (hpr' : pm'.r = true) (hsl : 8 * tnWx nj ≤ S.toNat) (hal : S.toNat % 16 = 8) (h0 : (0 : Byte) ∉ u)
    (hc0 : (u ++ [0]).getD 0 0 ≠ 0)
    (hcfg : Cfg f) (hrip : f .RIP = 0x406e3f#64) (h4 : (f .GPR)[4]! = S - 40) (hk : TK Gr f)
    (h3r : (f .GPR)[3]! = s) :
    ⊢ □ rtCtx pm -∗ codeAt 0x406d80#64 tnCode -∗ bytesQ s dq rwPerm (u ++ [0]) -∗
      tnMS E Φ S ra dq' pm' Gr nj (bytesQ s dq rwPerm (u ++ [0])) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hc Hb HM
  ihave #Hi := tn_infS $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  iapply (tn_strn (Or.inl ⟨rfl, rfl, rfl, rfl⟩) h0 (by decide) hcfg hrip h4 hk h3r) $$ HC Hc Hi Hb HM
  clear hcfg hrip h4 hk h3r
  iintro %f %⟨hcfg, hrip, h4, hk, h3r, hz⟩ Hb HM
  unfold TK at hk
  generalize hF : f .GPR = F0 at *
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hb
    have hz0 : BitVec.setWidth 32 F0[0]! = 0 := by
      unfold gpr32 at hb; rw [hF] at hb; exact tn_zf hb
    have h8 : 8 ≤ u.length := by
      have := congrArg List.length (hz hz0); simp [infB] at this; omega
    xstep Hc
    ihave #HN := tn_inf_c $$ HC
    xstep Hc with HN (v := 0x7ff0000000000000#64)
    all_goals tn_noniris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
    all_goals tn_noniris (try (exact hdat.load8 hfit))
    ihave ⟨⟨%w, H2⟩, Hcl⟩ := tnM_end $$ HM
    rw [← bytesOf_qword w]
    have hs32 : F0[4]! + 8#64 = S - 32 := by rw [h4]; bv_omega
    obtain ⟨v, hv⟩ : ∃ v : BitVec 64, v = F0[3]! + 8#64 := ⟨_, rfl⟩
    xstep Hc with H2 writes (bytesOf 8 v)
    all_goals tn_noniris (try (rw [hs32]))
    all_goals tn_noniris (try (subst hv; mside))
    rw [bytesOf_qword]
    ihave HM := Hcl $$ [H2]
    · iexists v; iexact H2
    xstep Hc
    tnregs3
    iapply (tn_tail hpr' hsl h0 h8 hcfg hrip h4' hk'
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h3r]) h3')
      $$ HC Hc Hb HM
  · ihave #Hn := tn_ninfS $$ HC
    iapply (tn_strn (Or.inr ⟨rfl, rfl, rfl, rfl⟩) h0 (by decide) hcfg hrip (by rw [hgpr]; exact h4)
      (fun i a b => by rw [hgpr]; exact hk i a b) (by rw [hgpr]; exact h3r)) $$ HC Hc Hn Hb HM
    clear hcfg hrip h4 hk h3r hgpr hF
    iintro %f %⟨hcfg, hrip, h4, hk, h3r, hz⟩ Hb HM
    unfold TK at hk
    generalize hF : f .GPR = F0 at *
    xstep Hc
    xstep Hc
    split at hrip
    · tnregs3
      iapply (tn_alpha hpr' hsl hal h0 hc0 hcfg hrip h4' hk' h3') $$ HC Hc Hb HM
    · rename_i hb
      have hz0 : BitVec.setWidth 32 F0[0]! = 0 := by
        unfold gpr32 at hb; rw [hF] at hb; exact tn_zf' hb
      have h9 : 9 ≤ u.length := by
        have := congrArg List.length (hz hz0); simp [infB] at this; omega
      xstep Hc
      ihave #HN := tn_ninf_c $$ HC
      xstep Hc with HN (v := 0xfff0000000000000#64)
      all_goals tn_noniris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
      all_goals tn_noniris (try (exact hdat.load8 hfit))
      ihave ⟨⟨%w, H2⟩, Hcl⟩ := tnM_end $$ HM
      rw [← bytesOf_qword w]
      have hs32 : F0[4]! + 8#64 = S - 32 := by rw [h4]; bv_omega
      obtain ⟨v, hv⟩ : ∃ v : BitVec 64, v = F0[3]! + 9#64 := ⟨_, rfl⟩
      xstep Hc with H2 writes (bytesOf 8 v)
      all_goals tn_noniris (try (rw [hs32]))
      all_goals tn_noniris (try (subst hv; mside))
      rw [bytesOf_qword]
      ihave HM := Hcl $$ [H2]
      · iexists v; iexact H2
      tnregs3
      iapply (tn_tail hpr' hsl h0 h9 hcfg hrip h4' hk'
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h3r]) h3')
        $$ HC Hc Hb HM

omit G in
theorem tn_cstr_split : ∀ (l : List Byte), (0 : Byte) ∈ l → ∃ u rest, (0 : Byte) ∉ u ∧ l = u ++ 0 :: rest
  | [], h => absurd h (List.not_mem_nil)
  | b :: t, h => by
    by_cases hb : b = 0
    · exact ⟨[], t, List.not_mem_nil, by simp [hb]⟩
    · have ht : (0 : Byte) ∈ t := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hb
        · exact h
      obtain ⟨u, r, hu, e⟩ := tn_cstr_split t ht
      refine ⟨b :: u, r, ?_, by simp [e]⟩
      simp only [List.mem_cons, not_or]; exact ⟨fun h => hb h.symm, hu⟩

omit G in
theorem tn_cstr_head {L u rest : List Byte} {i : Nat} (h : L.drop i = u ++ 0 :: rest) :
    L.getD i 0 = (u ++ [0]).getD 0 0 := by
  have : L.getD i 0 = (L.drop i).getD 0 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [this, h]; cases u <;> simp

/-- The C string at `a + i` inside the bytes `L` at `a`. -/
theorem tn_bytesQ_cstr {a : Addr} {dq : DFrac} {p : Perm} {L u rest : List Byte} {i : Nat}
    (hi : i ≤ L.length) (h : L.drop i = u ++ 0 :: rest) :
    bytesQ a dq p L ⊢ bytesQ (a + BitVec.ofNat 64 i) dq p (u ++ [0]) ∗
      (bytesQ (a + BitVec.ofNat 64 i) dq p (u ++ [0]) -∗ bytesQ a dq p L) := by
  have e1 := bytesQ_split (dq := dq) (p := p) L i a
  rw [Nat.min_eq_left hi, h] at e1
  have e2 := bytesQ_split (dq := dq) (p := p) (u ++ 0 :: rest) (u.length + 1) (a + BitVec.ofNat 64 i)
  rw [show (u ++ 0 :: rest).take (u.length + 1) = u ++ [0] by
    simp [List.take_append, List.take_of_length_le]] at e2
  iintro H
  ihave ⟨H1, H2⟩ := e1.1 $$ H
  ihave ⟨H3, H4⟩ := e2.1 $$ H2
  iframe H3
  iintro H3
  iapply e1.2
  iframe H1
  iapply e2.2
  iframe H3 H4

/-- `0x406e3f` reached from the whitespace loop at byte `i` of `cs`. -/
theorem tn_ws_inf {f : Regs} {pm : Perm} {q : Addr} {cs : List Byte} {dq : DFrac} {i : Nat}
    (hpr' : pm'.r = true) (hsl : 8 * tnWx nj ≤ S.toNat) (hal : S.toNat % 16 = 8)
    (hi : i ≤ cs.length) (hc : (cs ++ [0]).getD i 0 ≠ 0)
    (hcfg : Cfg f) (hrip : f .RIP = 0x406e3f#64) (h4 : (f .GPR)[4]! = S - 40) (hk : TK Gr f)
    (h3r : (f .GPR)[3]! = q + BitVec.ofNat 64 i) :
    ⊢ □ rtCtx pm -∗ codeAt 0x406d80#64 tnCode -∗ bytesQ q dq rwPerm (cs ++ [0]) -∗
      tnMS E Φ S ra dq' pm' Gr nj (bytesQ q dq rwPerm (cs ++ [0])) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hz : (0 : Byte) ∈ (cs ++ [0]).drop i := by rw [List.drop_append_of_le_length hi]; simp
  obtain ⟨u, rest, h0u, hd⟩ := tn_cstr_split _ hz
  have hh := tn_cstr_head hd
  iintro #HC #Hc Hb HM
  ihave ⟨Hb, Hw⟩ := tn_bytesQ_cstr (by simp; omega) hd $$ Hb
  ihave HM := tnMS_mono $$ Hw HM
  iapply (tn_inf hpr' hsl hal h0u (hh ▸ hc) hcfg hrip h4 hk h3r) $$ HC Hc Hb HM

/-- The whitespace loop at `0x406e36`, at byte `i` of the string `cs` at `q`. -/
abbrev tnWs (E : CoPset) (Φ : Byte → IP) (S ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (nj : Nat) (pm : Perm) (q : Addr) (cs : List Byte) (dq : DFrac)
    (i : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x406e36#64 → (f .GPR)[4]! = S - 40 → TK Gr f →
    (f .GPR)[3]! = q + BitVec.ofNat 64 i → (f .GPR)[0]! = 0x100002600#64 →
    ⊢ □ rtCtx pm -∗ codeAt 0x406d80#64 tnCode -∗ bytesQ q dq rwPerm (cs ++ [0]) -∗
      tnMS E Φ S ra dq' pm' Gr nj (bytesQ q dq rwPerm (cs ++ [0])) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

set_option maxHeartbeats 16000000 in
theorem tn_ws_iter {pm : Perm} {q : Addr} {cs : List Byte} {dq : DFrac} {i : Nat}
    (hpr' : pm'.r = true) (hsl : 8 * tnWx nj ≤ S.toNat) (hal : S.toNat % 16 = 8)
    (hi : i ≤ cs.length)
    (hnext : i < cs.length → tnWs E Φ S ra dq' pm' Gr nj pm q cs dq (i + 1)) :
    tnWs E Φ S ra dq' pm' Gr nj pm q cs dq i := by
  intro f hcfg hrip h4 hk h3r h0r
  iintro #HC #Hc Hb HM
  unfold TK at hk
  generalize hF : f .GPR = F0 at *
  xstep Hc with Hb (v := (cs ++ [0]).getD i 0)
  all_goals tn_noniris (try (rw [h3r]))
  all_goals tn_noniris (try (exact (huser i (by simp; omega)).canonical))
  all_goals tn_noniris (try (exact hdat.load1 (by simp; omega)))
  all_goals tn_noniris (try (exact hdat.readable hfit rfl (by simp; omega)))
  xstep Hc
  xstep Hc
  have hz : i = cs.length → (cs ++ [0]).getD i 0 = 0 := by rintro rfl; simp
  generalize hc : (cs ++ [0]).getD i 0 = c at *
  split at hrip
  · xstep Hc
    xstep Hc
    rw [h0r] at hrip
    split at hrip
    · xstep Hc
      xstep Hc
      xstep Hc
      split at hrip
      · tnregs
        ihave HM := tnMS_close $$ Hb HM
        iapply (tn_ret hpr' hsl hcfg hrip h4' hk') $$ Hc HM
      · rename_i hb
        xstep Hc
        tnregs
        have h3' : (f .GPR)[3]! = q + BitVec.ofNat 64 i := by
          rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne]); exact h3r
        have hne : c ≠ 0 := by intro e; subst e; exact hb (by decide)
        iapply (tn_ws_inf hpr' hsl hal hi (by rw [hc]; exact hne) hcfg hrip h4' hk' h3')
          $$ HC Hc Hb HM
    · rename_i hbit
      have hci : i < cs.length := by
        rcases Nat.lt_or_eq_of_le hi with h | h
        · exact h
        · exact absurd (hz h) (tn_bit_nz hbit)
      xstep Hc
      tnregs
      iapply (hnext hci f hcfg hrip h4' hk'
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3r]; bv_omega)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h0r]))
        $$ HC Hc Hb HM
  · rename_i hb
    tnregs
    have h3' : (f .GPR)[3]! = q + BitVec.ofNat 64 i := by
      rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne]); exact h3r
    have hne : c ≠ 0 := by intro e; subst e; exact hb (Or.inl (by decide))
    iapply (tn_ws_inf hpr' hsl hal hi (by rw [hc]; exact hne) hcfg hrip h4' hk' h3')
      $$ HC Hc Hb HM

theorem tn_ws {pm : Perm} {q : Addr} {cs : List Byte} {dq : DFrac} {i : Nat}
    (hpr' : pm'.r = true) (hsl : 8 * tnWx nj ≤ S.toNat) (hal : S.toNat % 16 = 8)
    (hi : i ≤ cs.length) :
    tnWs E Φ S ra dq' pm' Gr nj pm q cs dq i := by
  obtain ⟨n, hn⟩ : ∃ n, cs.length - i = n := ⟨_, rfl⟩
  induction n generalizing i with
  | zero => exact tn_ws_iter hpr' hsl hal hi (fun h => by omega)
  | succ n ih => exact tn_ws_iter hpr' hsl hal hi (fun h => ih (by omega) (by omega))

set_option maxHeartbeats 16000000 in
/-- `0x406e0d`: a string is parsed, any other object is NaN. -/
theorem tn_f2c {f : Regs} {pm : Perm} {q : Addr} {k : Kind}
    (hpr' : pm'.r = true) (hsl : 8 * tnWx nj ≤ S.toNat) (hal : S.toNat % 16 = 8)
    (hcfg : Cfg f) (hrip : f .RIP = 0x406e0d#64) (h4 : (f .GPR)[4]! = S - 40) (hk : TK Gr f)
    (h0r : (f .GPR)[0]! = q) (h2r : (f .GPR)[2]!.setWidth 32 = k.code) :
    ⊢ □ rtCtx pm -∗ codeAt 0x406d80#64 tnCode -∗ □ objAt q k -∗ tnM E Φ S ra dq' pm' Gr nj rtWorld -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hc #Ho HM
  unfold TK at hk
  generalize hF : f .GPR = F0 at *
  iterate 2 xstep Hc
  have h2c : (f .GPR)[2]!.setWidth 32 = k.code := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h2r
  iterate 2 xstep Hc
  split at hrip
  · rename_i hb
    have hk0 : k.code = 0 := by
      unfold gpr32 at hb; rw [h2c] at hb; exact tn_zf hb
    cases k with
    | str cs =>
      icases tnM_borrow_str $$ HM Ho with ⟨%dq, Hb, HM⟩
      tnregs
      iapply (tn_ws hpr' hsl hal (Nat.zero_le _) f hcfg hrip h4' hk'
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h0r]; bv_omega)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]))
        $$ HC Hc Hb HM
    | _ => simp [Kind.code] at hk0
  · xstep Hc
    tnregs
    iapply (tn_nan hpr' hsl hcfg hrip h4' hk') $$ HC Hc HM

omit G HG J in
theorem tn_mask_id {q : BitVec 64} (h : q.toNat < 2 ^ 47) : q &&& 0xffffffffffff#64 = q := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xffffffffffff#64).toNat = 2 ^ 48 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem tn_open (hsl : 8 * tnWx nj ≤ S.toNat) :
    slots (S - BitVec.ofNat 64 (8 * tnWx nj)) (tnWx nj) ⊢
      slots (S - BitVec.ofNat 64 (8 * tnWx nj)) (tsWx nj) ∗ slots (S - 48) 1 ∗ slots (S - 40) 1 ∗
        slots (S - 32) 1 ∗ slots (S - 24) 1 ∗ slots (S - 16) 1 ∗ slots (S - 8) 1 := by
  iintro Hl
  unfold tnWx at hsl ⊢
  ihave ⟨Hl, H5⟩ := (slots_split (tsWx nj + 5) 1 (b := S - 8) (by bv_omega)).1 $$ Hl
  ihave ⟨Hl, H4⟩ := (slots_split (tsWx nj + 4) 1 (b := S - 16) (by bv_omega)).1 $$ Hl
  ihave ⟨Hl, H3⟩ := (slots_split (tsWx nj + 3) 1 (b := S - 24) (by bv_omega)).1 $$ Hl
  ihave ⟨Hl, H2⟩ := (slots_split (tsWx nj + 2) 1 (b := S - 32) (by bv_omega)).1 $$ Hl
  ihave ⟨Hl, H1⟩ := (slots_split (tsWx nj + 1) 1 (b := S - 40) (by bv_omega)).1 $$ Hl
  ihave ⟨Hl, H0⟩ := (slots_split (tsWx nj) 1 (b := S - 48) (by bv_omega)).1 $$ Hl
  iframe

set_option maxHeartbeats 8000000 in
/-- The `ret`s of the fast paths. -/
theorem tn_fret {f : Regs} {pc : Addr}
    (hpc : pc = 0x406ec5#64 ∨ pc = 0x406ece#64 ∨ pc = 0x406efe#64 ∨ pc = 0x406f3e#64 ∨ pc = 0x406f43#64)
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = pc) (h4 : (f .GPR)[4]! = S)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) :
    ⊢ codeAt 0x406d80#64 tnCode -∗ slots (S - BitVec.ofNat 64 (8 * tnWx nj)) (tnWx nj) -∗ rtWorld -∗
      joinSt nj -∗ bytesQ S dq' pm' (qword ra) -∗ tnK E Φ S ra dq' pm' Gr nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs HW HJ Hra K
  generalize hF : f .GPR = F0 at *
  rcases hpc with rfl | rfl | rfl | rfl | rfl
  all_goals
    xstep Hc with Hra (v := ra)
    all_goals try (rw [h4])
    all_goals try (exact hdat.load8 hfit)
    all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
    have hret : XRet Gr S ra f := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]
      · intro j hj
        have := hk j hj
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
        rw [hgpr]
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, this]
    iapply K $$ %f %hret [Hs HW HJ] Hra
    simp only []
    iframe

set_option maxHeartbeats 16000000 in
/-- `0x406dea`: an array is converted with `to_string`, then parsed as a string. -/
theorem tn_arr {f : Regs} {pm : Perm} {x : BitVec 64}
    (hpr' : pm'.r = true) (hsl : 8 * tnWx nj ≤ S.toNat) (hal : S.toNat % 16 = 8)
    (hcfg : Cfg f) (hrip : f .RIP = 0x406dea#64) (h4 : (f .GPR)[4]! = S - 40) (hk : TK Gr f)
    (h7r : (f .GPR)[7]! = x) (h3r : (f .GPR)[3]! = 0xffffffffffff#64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x406d80#64 tnCode -∗ □ valOk x -∗
      tnM E Φ S ra dq' pm' Gr nj rtWorld -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Hx ⟨⟨H0, H1, H2, H3, H4, H5⟩, Hl, HW, HJ, Hra, K⟩
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ H0
  rw [ptsN_eq_bytes 8 (S - 48) w0]
  unfold TK at hk
  generalize hF : f .GPR = F0 at *
  xstep Hc
  xstep Hc
  have e1 := hgpr
  generalize hF1 : f .GPR = F1 at *
  have hs8 : F1[4]! - 8 = S - 48 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x406dfd#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals tn_noniris (try (rw [hs8]))
  all_goals tn_noniris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = S - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = x := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h7r]
  have h3c : (f .GPR)[3]! = 0xffffffffffff#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h3r]
  have hkc : ∀ i, 12 ≤ i → i < 16 → (f .GPR)[i]! = Gr[i]! := by
    intro i a b; rw [hgpr, e1]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hk i a b
  have hS : S - BitVec.ofNat 64 (8 * tnWx nj) = S - 48 - BitVec.ofNat 64 (8 * tsWx nj) := by
    unfold tnWx at hsl ⊢; bv_omega
  have M := to_string_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (nj := nj) hcfg hrip rfl (by rw [h4c]; unfold tnWx at hsl; bv_omega)
    (by rw [h4c]; unfold tnWx at hsl; bv_omega)
  rw [h4c, h7c, ← hS] at M
  iapply M $$ HC HΦ Hx Hl HW HJ H0
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨%cs, #Ho, Hl, HW, HJ⟩ H0
  rw [hra1] at hrip3
  have h4d : (f3 .GPR)[4]! = S - 40 := by rw [h43]; bv_omega
  have h3d : (f3 .GPR)[3]! = 0xffffffffffff#64 := (hk3 3 (by decide)).trans h3c
  have hkd : ∀ i, 12 ≤ i → i < 16 → (f3 .GPR)[i]! = Gr[i]! := by
    intro i a b
    have : i ∈ calleeSaved := by
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]; omega
    exact (hk3 i this).trans (hkc i a b)
  ihave H0 := tn_slot $$ H0
  ihave %hq := objAt_pure $$ Ho
  clear hrip hgpr e1 hF hF1 hk hkc h4c h7c h3c M
  generalize hq0 : (f3 .GPR)[0]! = q at *
  generalize hF3 : f3 .GPR = F3 at *
  xstep Hc; xstep Hc
  have m0 : (f3 .GPR)[0]! = q := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hq0, h3d]
    first | exact tn_mask_id hq.2.2 | (rw [BitVec.and_comm]; exact tn_mask_id hq.2.2)
  have g : ∀ i, i ≠ 0 → i ≠ 7 → (f3 .GPR)[i]! = F3[i]! := by
    intro i a b; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have h4e := (g 4 (by decide) (by decide)).trans h4d
  have hke : ∀ i, 12 ≤ i → i < 16 → (f3 .GPR)[i]! = Gr[i]! :=
    fun i a b => (g i (by omega) (by omega)).trans (hkd i a b)
  clear g hgpr h4d hkd hq0 h3d
  generalize hF4 : f3 .GPR = F4 at *
  ihave ⟨%dq, T, Tr⟩ := rtWorld_ty $$ HW Ho
  simp only [ptsN_eq_bytes]
  xstep Hc with T (v := (Kind.str cs).code)
  all_goals try (rw [m0])
  all_goals try pside
  xstep Hc
  have h2d : (f3 .GPR)[2]!.setWidth 32 = 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; simp [Kind.code]
  xstep Hc; xstep Hc
  ihave HW := Tr $$ T
  split at hrip
  · rename_i hb
    unfold gpr32 at hb; rw [h2d] at hb; exact absurd hb (by decide)
  have h4' : (f3 .GPR)[4]! = S - 40 := by
    rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]); exact h4e
  have hk' : TK Gr f3 := by
    intro i a b; rw [hgpr]; (try simp (disch := omega) only [vector_set!_getElem!_ne]); exact hke i a b
  have h0' : (f3 .GPR)[0]! = q := by
    rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]); exact m0
  have h2' : (f3 .GPR)[2]!.setWidth 32 = (Kind.str cs).code := by
    rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]); simp
  iapply (tn_f2c hpr' hsl hal hcfg hrip h4' hk' h0' h2') $$ HC Hc Ho [H0 H1 H2 H3 H4 H5 Hl HW HJ Hra K]
  isplitl [H0 H1 H2 H3 H4 H5]; · unfold tnF; iframe
  iframe

set_option maxHeartbeats 16000000 in
/-- `0x406dcd`: an object. -/
theorem tn_obj {f : Regs} {pm : Perm} {x : BitVec 64} {k : Kind}
    (hpr' : pm'.r = true) (hsl : 8 * tnWx nj ≤ S.toNat) (hal : S.toNat % 16 = 8)
    (hcfg : Cfg f) (hrip : f .RIP = 0x406dcd#64) (h4 : (f .GPR)[4]! = S)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) (h7 : (f .GPR)[7]! = x)
    (ht : x >>> 48 = 0xFFFC#64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x406d80#64 tnCode -∗ □ objAt (x &&& ptrMask) k -∗
      slots (S - BitVec.ofNat 64 (8 * tnWx nj)) (tnWx nj) -∗ rtWorld -∗ joinSt nj -∗
      bytesQ S dq' pm' (qword ra) -∗ tnK E Φ S ra dq' pm' Gr nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Ho Hs HW HJ Hra K
  ihave #Hx : valOk x $$ []
  · unfold valOk; iright; iright; iexists k; iframe Ho; ipureintro; exact ht
  ihave ⟨Hl, H0, H1, H2, H3, H4, H5⟩ := tn_open hsl $$ Hs
  ihave ⟨⟨%w5, H5⟩, -⟩ := slots_succ.1 $$ H5
  ihave ⟨⟨%w4, H4⟩, -⟩ := slots_succ.1 $$ H4
  rw [ptsN_eq_bytes 8 (S - 8) w5, ptsN_eq_bytes 8 (S - 16) w4]
  generalize hF : f .GPR = F0 at *
  have hs8 : F0[4]! - 8 = S - 8 := by rw [h4]
  obtain ⟨b5, hb5⟩ : ∃ v : BitVec 64, v = F0[5]! := ⟨_, rfl⟩
  xstep Hc with H5 writes (bytesOf 8 b5)
  all_goals tn_noniris (try (rw [hs8]))
  all_goals tn_noniris (try (subst hb5; mside))
  rw [bytesOf_qword b5, show b5 = Gr[5]! from hb5.trans (hk 5 (by decide))]
  clear hb5 b5
  xstep Hc
  have e1 := hgpr
  generalize hF1 : f .GPR = F1 at *
  have hs16 : F1[4]! - 8 = S - 16 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega
  obtain ⟨b3, hb3⟩ : ∃ v : BitVec 64, v = F1[3]! := ⟨_, rfl⟩
  xstep Hc with H4 writes (bytesOf 8 b3)
  all_goals tn_noniris (try (rw [hs16]))
  all_goals tn_noniris (try (subst hb3; mside))
  have hb3' : b3 = Gr[3]! := by
    rw [hb3, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hk 3 (by decide)
  rw [bytesOf_qword b3, hb3']
  clear hb3 hb3' b3
  iterate 3 xstep Hc
  have h4c : (f .GPR)[4]! = S - 40 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
    bv_omega
  have h0c : (f .GPR)[0]! = x &&& ptrMask := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h7]; rfl
  have h3c : (f .GPR)[3]! = 0xffffffffffff#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h7c : (f .GPR)[7]! = x := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h7]
  have hkc : ∀ i, 12 ≤ i → i < 16 → (f .GPR)[i]! = Gr[i]! := by
    intro i a b; rw [hgpr, e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
    exact hk i (by simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]; omega)
  clear hgpr e1 hF1 hF h4 h7 hk hs8 hs16
  generalize hF2 : f .GPR = F2 at *
  ihave ⟨%dq, T, Tr⟩ := rtWorld_ty $$ HW Ho
  simp only [ptsN_eq_bytes]
  xstep Hc with T (v := k.code)
  all_goals try (rw [h0c])
  all_goals try pside
  xstep Hc; xstep Hc
  ihave HW := Tr $$ T
  ihave HM : tnM E Φ S ra dq' pm' Gr nj rtWorld $$ [H0 H1 H2 H3 H4 H5 Hl HW HJ Hra K]
  · isplitl [H0 H1 H2 H3 H4 H5]
    · unfold tnF; iframe
    iframe
  have h4' : (f .GPR)[4]! = S - 40 := by
    rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne]); exact h4c
  have hk' : TK Gr f := by
    intro i a b; rw [hgpr]; (try simp (disch := omega) only [vector_set!_getElem!_ne]); exact hkc i a b
  split at hrip
  · have h0' : (f .GPR)[0]! = x &&& ptrMask := by
      rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne]); exact h0c
    have h2' : (f .GPR)[2]!.setWidth 32 = k.code := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; simp
    iapply (tn_f2c hpr' hsl hal hcfg hrip h4' hk' h0' h2') $$ HC Hc Ho HM
  · have h7' : (f .GPR)[7]! = x := by
      rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne]); exact h7c
    have h3' : (f .GPR)[3]! = 0xffffffffffff#64 := by
      rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne]); exact h3c
    iapply (tn_arr hpr' hsl hal hcfg hrip h4' hk' h7' h3') $$ HC HΦ Hc Hx HM

end heap

set_option hygiene false in
macro "tnf4" : tactic => `(tactic| (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hsp))

set_option hygiene false in
macro "tnfk" : tactic => `(tactic| (
  intro i hi; simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
  rw [hgpr]; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [vector_set!_getElem!_ne]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
spec_holds to_number_spec := by
  replace hrip : f .RIP = 0x406d80#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = S at *
  generalize hx : Gr[7]! = x at *
  iintro #HC #HΦ #Hx Hs HW HJ Hra K
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := to_number_code $$ Ht
  ihave %hpm := rtCtx_pm $$ HC
  ihave #H1 := tn_one_c $$ HC
  ihave #HN := tn_nan_c $$ HC
  iterate 4 xstep Hc
  split at hrip
  · xstep Hc
    split at hrip
    · xstep Hc; xstep Hc
      iapply (tn_fret (Or.inr (Or.inl rfl)) hpr' hcfg hrip (by tnf4) (by tnfk)) $$ Hc Hs HW HJ Hra K
    · xstep Hc
      iapply (tn_fret (Or.inl rfl) hpr' hcfg hrip (by tnf4) (by tnfk)) $$ Hc Hs HW HJ Hra K
  rename_i hb1
  have hx1 : ¬ x >>> 48 ≤ 0xfff9#64 := by
    revert hb1; simp only [Functions.RAX]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [hx]; bv_decide
  xstep Hc; xstep Hc; xstep Hc
  split at hrip
  · xstep Hc with H1 (v := 0x3ff0000000000000#64)
    all_goals tn_noniris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
    all_goals tn_noniris (try (exact hdat.load8 hfit))
    iapply (tn_fret (Or.inr (Or.inr (Or.inl rfl))) hpr' hcfg hrip (by tnf4) (by tnfk)) $$ Hc Hs HW HJ Hra K
  rename_i hb2
  have hx2 : x ≠ 0xfffa000000000001#64 := by revert hb2; rw [hx]; bv_decide
  iterate 5 xstep Hc
  split at hrip
  · xstep Hc
    iapply (tn_fret (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hpr' hcfg hrip (by tnf4) (by tnfk)) $$ Hc Hs HW HJ Hra K
  rename_i hb3
  iterate 3 xstep Hc
  split at hrip
  · xstep Hc with HN (v := 0x7ff8000000000000#64)
    all_goals tn_noniris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
    all_goals tn_noniris (try (exact hdat.load8 hfit))
    iapply (tn_fret (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hpr' hcfg hrip (by tnf4) (by tnfk)) $$ Hc Hs HW HJ Hra K
  rename_i hb4
  have hx3 : x &&& 0xfffffffffffffffd#64 ≠ 0xfffa000000000000#64 := by revert hb3; rw [hx]; bv_decide
  have hx4 : x ≠ 0xfffa000000000003#64 := by revert hb4; rw [hx]; bv_decide
  unfold valOk
  icases Hx with (%hn | %hs | ⟨%k, %ht, #Ho⟩)
  · exfalso; unfold IsNum at hn; rcases hn with hn | hn <;> bv_decide
  · exfalso; obtain ⟨hs1, hs2⟩ := hs
    have hs3 : x &&& ptrMask ≤ 3#64 := by bv_omega
    unfold ptrMask at hs3; bv_decide
  iapply (tn_obj hpr' hsl hal hcfg hrip (by tnf4) (by tnfk)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hx) ht)
    $$ HC HΦ Hc Ho Hs HW HJ Hra K

end SafeJIT.X86.Sep
