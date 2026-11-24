/-
`rt_unop` (at `0x4079c0`, `src/runtime.c`) in the separation logic, on top of `to_number_spec`,
`to_int32_spec`, `rt_truthy_spec`, `mk_number_spec` and `js_error_spec`.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.UnOp
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.JsError
import SafeJIT.X86.Bridges
import SafeJIT.Sep.Model.BinopE
import SafeJIT.Sep.Model.Perror

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `rt_unop`, `0x4079c0`–`0x407ab2`. -/
def uoCode : List Byte :=
  [0x8d, 0x47, 0xe5, 0x48, 0x83, 0xec, 0x08, 0x83, 0xf8, 0x05, 0x0f, 0x87, 0xd4, 0x00, 0x00, 0x00,
   0x48, 0x89, 0xf7, 0xff, 0x24, 0xc5, 0x38, 0x94, 0x41, 0x00, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0xe8, 0x9b, 0xf3, 0xff, 0xff, 0xf2, 0x0f, 0x58, 0x05, 0x2b, 0x1b, 0x01, 0x00, 0x48, 0x83, 0xc4,
   0x08, 0xe9, 0xea, 0xe7, 0xff, 0xff, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xe8, 0x7b, 0xf3, 0xff, 0xff, 0xf2, 0x0f, 0x5c, 0x05, 0x0b, 0x1b, 0x01, 0x00, 0x48, 0x83, 0xc4,
   0x08, 0xe9, 0xca, 0xe7, 0xff, 0xff, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xe8, 0x5b, 0xf3, 0xff, 0xff, 0x66, 0x0f, 0x57, 0x05, 0x33, 0x17, 0x01, 0x00, 0x48, 0x83, 0xc4,
   0x08, 0xe9, 0xaa, 0xe7, 0xff, 0xff, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xe8, 0x0b, 0xf8, 0xff, 0xff, 0x48, 0x83, 0xc4, 0x08, 0x0f, 0xb6, 0xd0, 0x48, 0xb8, 0x01, 0x00,
   0x00, 0x00, 0x00, 0x00, 0xfa, 0xff, 0x48, 0x29, 0xd0, 0xc3, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x48, 0x89, 0xf0, 0x48, 0xc1, 0xe8, 0x30, 0x48, 0x3d, 0xf9, 0xff, 0x00, 0x00, 0x74, 0x31, 0xe8,
   0xdc, 0xf4, 0xff, 0xff, 0x48, 0xba, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xf9, 0xff, 0xf7, 0xd0,
   0x48, 0x83, 0xc4, 0x08, 0x48, 0x09, 0xd0, 0xc3, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xe8, 0xeb, 0xf2, 0xff, 0xff, 0x48, 0x83, 0xc4, 0x08, 0xe9, 0x42, 0xe7, 0xff, 0xff, 0x66, 0x90,
   0x89, 0xf0, 0xeb, 0xd0, 0x89, 0xfe, 0x31, 0xc0, 0xbf, 0x7e, 0x84, 0x41, 0x00, 0xe8, 0x3e, 0xe5,
   0xff, 0xff]

variable [G : EngineGS] [HG : HeapGS] [J : SafeJIT.Sep.JitModel]
variable [SafeJIT.Holds to_number_spec.Stmt] [SafeJIT.Holds to_int32_spec.Stmt]
variable [SafeJIT.Holds rt_truthy_spec.Stmt] [SafeJIT.Holds mk_number_spec.Stmt]
variable [SafeJIT.Holds js_error_spec.Stmt]

open Lean Elab Tactic in
/-- Run `t` unless the goal is an Iris entailment (the continuation of `xstep`). -/
elab "uo_noniris " t:tactic : tactic => do
  let g ← getMainGoal
  if (← instantiateMVars (← g.getType)).consumeMData.isAppOfArity ``Iris.ProofMode.Entails' 4 then
    pure ()
  else evalTactic t

theorem rt_unop_code : textCode ⊢ codeAt 0x4079c0#64 uoCode := textCode_code (by decide +kernel)

theorem uo_slot {a : Addr} {w : BitVec 64} : bytesAt a rwPerm (qword w) ⊢ slots a 1 := by
  iintro H
  rw [← bytesOf_qword]
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

/-- The continuation of `rt_unop_spec`. -/
abbrev uoK (E : CoPset) (Φ : Byte → IP) (Gr : Vector (BitVec 64) 16) (sp ra : Addr) (dq' : DFrac)
    (pm' : Perm) (nj : Nat) (op : BitVec 64) : IP :=
  retK E Φ sp ra dq' pm' Gr (fun f' => iprop(□ valOk (f' .GPR)[0]! ∗ ⌜uoP op (f' .GPR)[0]!⌝ ∗
    slots (sp - BitVec.ofNat 64 (8 * uoWx nj)) (uoWx nj) ∗ rtWorld ∗ joinSt nj))

/-- `rt_unop`'s frame: the callees' words, the return-address slot of its calls, and a pad. -/
abbrev uoFr (sp : Addr) (nj : Nat) : IP :=
  iprop(slots (sp - BitVec.ofNat 64 (8 * uoWx nj)) (t32Wx nj) ∗ slots (sp - 16) 1 ∗ slots (sp - 8) 1)

theorem uo_open {sp : Addr} {nj : Nat} (hsl : 8 * uoWx nj ≤ sp.toNat) :
    slots (sp - BitVec.ofNat 64 (8 * uoWx nj)) (uoWx nj) ⊢ uoFr sp nj := by
  unfold uoFr
  iintro Hs
  rw [show uoWx nj = t32Wx nj + 1 + 1 from rfl]
  ihave ⟨Hs, C⟩ := (slots_split (a := sp - BitVec.ofNat 64 (8 * (t32Wx nj + 1 + 1))) (b := sp - 8)
    (t32Wx nj + 1) 1 (by unfold uoWx at hsl; bv_omega)).1 $$ Hs
  ihave ⟨A, B⟩ := (slots_split (a := sp - BitVec.ofNat 64 (8 * (t32Wx nj + 1 + 1))) (b := sp - 16)
    (t32Wx nj) 1 (by unfold uoWx at hsl; bv_omega)).1 $$ Hs
  iframe A B C

theorem uo_close {sp : Addr} {nj : Nat} (hsl : 8 * uoWx nj ≤ sp.toNat) :
    uoFr sp nj ⊢ slots (sp - BitVec.ofNat 64 (8 * uoWx nj)) (uoWx nj) := by
  unfold uoFr
  iintro ⟨A, B, C⟩
  rw [show uoWx nj = t32Wx nj + 1 + 1 from rfl]
  iapply (slots_cat (a := sp - BitVec.ofNat 64 (8 * (t32Wx nj + 1 + 1))) (b := sp - 8) (t32Wx nj + 1) 1
    (by unfold uoWx at hsl; bv_omega)) $$ [A B] C
  iapply (slots_cat (a := sp - BitVec.ofNat 64 (8 * (t32Wx nj + 1 + 1))) (b := sp - 16) (t32Wx nj) 1
    (by unfold uoWx at hsl; bv_omega)) $$ A B

section heap
set_option maxRecDepth 100000

set_option maxHeartbeats 8000000 in
/-- `add $0x8,%rsp; jmp mk_number` (at `pc`): box the `double` in XMM0. -/
theorem uo_mk {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {op : BitVec 64} {pc : Addr}
    (hpc : pc = 0x4079ed#64 ∨ pc = 0x407a0d#64 ∨ pc = 0x407a2d#64 ∨ pc = 0x407a95#64)
    (hpr' : pm'.r = true) (hop : op.toNat ≠ 28) (hsl : 8 * uoWx nj ≤ sp.toNat)
    (hcfg : Cfg f) (hrip : f .RIP = pc) (h4 : (f .GPR)[4]! = sp - 8)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) :
    ⊢ □ rtCtx pm -∗ codeAt 0x4079c0#64 uoCode -∗ uoFr sp nj -∗ rtWorld -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ uoK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hc Fr HW HJ Hra K
  ihave #Ht := rtCtx_text $$ HC
  ihave #HM := rtCtx_mk $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  generalize hF : f .GPR = F0 at *
  rcases hpc with rfl | rfl | rfl | rfl
  all_goals
    xstep Hc; xstep Hc
    have q4 : (f .GPR)[4]! = sp := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
    have g : ∀ i, i ≠ 4 → (f .GPR)[i]! = F0[i]! := by
      intro i h; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have hk' : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
      intro i hi; rw [g i (by simp [calleeSaved] at hi; omega)]; exact hk i hi
    have M := mk_number_spec (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm)
      hcfg hrip hpr' hpm
    rw [q4] at M
    iapply M $$ Ht HM Hra
    iintro %f' %hr %hn Hra
    iapply K $$ %f' %(hr.mono hk') [Fr HW HJ] Hra
    isplitr
    · imodintro; iapply isNum_valOk hn
    isplitr
    · ipureintro; intro h; exact absurd h hop
    iframe HW HJ
    iapply uo_close hsl $$ Fr

theorem uo_b16 {sp : Addr} {nj : Nat} (hsl : 8 * uoWx nj ≤ sp.toNat) :
    sp - 16 - BitVec.ofNat 64 (8 * tnWx nj) =
      sp - BitVec.ofNat 64 (8 * uoWx nj) + BitVec.ofNat 64 (8 * 4) := by
  unfold uoWx t32Wx at hsl ⊢; bv_omega

theorem uo_split_tn {sp : Addr} {nj : Nat} (hsl : 8 * uoWx nj ≤ sp.toNat) :
    slots (sp - BitVec.ofNat 64 (8 * uoWx nj)) (t32Wx nj) ⊣⊢
      slots (sp - BitVec.ofNat 64 (8 * uoWx nj)) 4 ∗ slots (sp - 16 - BitVec.ofNat 64 (8 * tnWx nj)) (tnWx nj) := by
  rw [show t32Wx nj = 4 + tnWx nj by unfold t32Wx; omega]
  exact slots_split 4 (tnWx nj) (uo_b16 hsl)

set_option maxHeartbeats 8000000 in
/-- `call to_number` (at `pc`) with the operand in RDI. -/
theorem uo_tn {E : CoPset} {Φ : Byte → IP} {sp : Addr} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {x : BitVec 64} {pc : Addr}
    (hpc : pc = 0x4079e0#64 ∨ pc = 0x407a00#64 ∨ pc = 0x407a20#64 ∨ pc = 0x407a90#64)
    (hsl : 8 * uoWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (hcfg : Cfg f) (hrip : f .RIP = pc) (h4 : (f .GPR)[4]! = sp - 8) (h7 : (f .GPR)[7]! = x)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x4079c0#64 uoCode -∗ □ valOk x -∗ uoFr sp nj -∗ rtWorld -∗
      joinSt nj -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = pc + 5 ∧ (f' .GPR)[4]! = sp - 8 ∧
          ∀ i ∈ calleeSaved, (f' .GPR)[i]! = Gr[i]!⌝ -∗
        uoFr sp nj -∗ rtWorld -∗ joinSt nj -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Hx ⟨A, B, C⟩ HW HJ K
  ihave ⟨L, A⟩ := (uo_split_tn hsl).1 $$ A
  ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 16) w0]
  generalize hF : f .GPR = F0 at *
  have hs8 : F0[4]! - 8 = sp - 16 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = pc + 5 := ⟨_, rfl⟩
  rcases hpc with rfl | rfl | rfl | rfl
  all_goals
    xstep Hc with B writes (bytesOf 8 ra1)
    all_goals uo_noniris (try (rw [hs8]))
    all_goals uo_noniris (try (subst hra1; mside))
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = sp - 16 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
    have g : ∀ i, i ≠ 4 → (f .GPR)[i]! = F0[i]! := by
      intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have h7c := (g 7 (by decide)).trans h7
    have hk' : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
      intro i hi; rw [g i (by simp [calleeSaved] at hi; omega)]; exact hk i hi
    have M := to_number_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
      (nj := nj) hcfg hrip rfl (by rw [h4c]; bv_omega) (by rw [h4c]; unfold uoWx t32Wx at hsl; bv_omega)
    rw [h4c, h7c] at M
    iapply M $$ HC HΦ Hx A HW HJ B
    iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨A, HW, HJ⟩ B
    ihave B := uo_slot $$ B
    ihave A : slots (sp - BitVec.ofNat 64 (8 * uoWx nj)) (t32Wx nj) $$ [L A]
    · iapply (uo_split_tn hsl).2; iframe L A
    iapply K $$ %f3 [] [A B C] HW HJ
    · ipureintro
      refine ⟨hcfg3, by rw [hrip3, hra1], by rw [h43]; bv_omega, fun i hi => (hk3 i hi).trans (hk' i hi)⟩
    · unfold uoFr; iframe A B C

theorem uo_one {pm : Perm} :
    rtCtx pm ⊢ bytesQ 0x419518#64 .discard pm (qword 0x3ff0000000000000#64) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

theorem uo_sign {pm : Perm} :
    rtCtx pm ⊢ bytesQ 0x419160#64 .discard pm (bytesOf 16 0x8000000000000000#128) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

set_option maxHeartbeats 16000000 in
/-- The numeric operators: `to_number`, then `+ 1.0`, `- 1.0`, negation or nothing, then
`mk_number`. -/
theorem uo_num {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {x op : BitVec 64} {pc : Addr}
    (hpc : pc = 0x4079e0#64 ∨ pc = 0x407a00#64 ∨ pc = 0x407a20#64 ∨ pc = 0x407a90#64)
    (hpr' : pm'.r = true) (hop : op.toNat ≠ 28) (hsl : 8 * uoWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (hcfg : Cfg f) (hrip : f .RIP = pc) (h4 : (f .GPR)[4]! = sp - 8) (h7 : (f .GPR)[7]! = x)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x4079c0#64 uoCode -∗ □ valOk x -∗ uoFr sp nj -∗ rtWorld -∗
      joinSt nj -∗ bytesQ sp dq' pm' (qword ra) -∗ uoK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Hx Fr HW HJ Hra K
  ihave #H1 := uo_one $$ HC
  ihave #Hm := uo_sign $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  iapply (uo_tn (E := E) hpc hsl hal hcfg hrip h4 h7 hk) $$ HC HΦ Hc Hx Fr HW HJ
  iintro %f %⟨hcfg, hrip, h4, hk⟩ Fr HW HJ
  generalize hF : f .GPR = F0 at *
  rcases hpc with rfl | rfl | rfl | rfl
  · simp only [BitVec.reduceAdd] at hrip
    xstep Hc with H1 (v := 0x3ff0000000000000#64)
    all_goals uo_noniris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
    all_goals uo_noniris (try (exact hdat.load8 hfit))
    rw [← hgpr] at h4 hk
    iapply (uo_mk (Or.inl rfl) hpr' hop hsl hcfg hrip h4 hk) $$ HC Hc Fr HW HJ Hra K
  · simp only [BitVec.reduceAdd] at hrip
    xstep Hc with H1 (v := 0x3ff0000000000000#64)
    all_goals uo_noniris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
    all_goals uo_noniris (try (exact hdat.load8 hfit))
    rw [← hgpr] at h4 hk
    iapply (uo_mk (Or.inr (Or.inl rfl)) hpr' hop hsl hcfg hrip h4 hk) $$ HC Hc Fr HW HJ Hra K
  · simp only [BitVec.reduceAdd] at hrip
    xstep Hc with Hm (v := 0x8000000000000000#128)
    all_goals uo_noniris (try (simpa using hdat.readable hfit hpm (n := 16) (off := 0) (by simp)))
    all_goals uo_noniris (try (exact hdat.loadW hfit))
    rw [← hgpr] at h4 hk
    iapply (uo_mk (Or.inr (Or.inr (Or.inl rfl))) hpr' hop hsl hcfg hrip h4 hk) $$ HC Hc Fr HW HJ Hra K
  · simp only [BitVec.reduceAdd] at hrip
    rw [← hF] at h4 hk
    iapply (uo_mk (Or.inr (Or.inr (Or.inr rfl))) hpr' hop hsl hcfg hrip h4 hk) $$ HC Hc Fr HW HJ Hra K

set_option maxHeartbeats 8000000 in
/-- `ret` with RSP at `sp`, RAX `r`. -/
theorem uo_ret {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {op : BitVec 64} {pc : Addr}
    (hpc : pc = 0x407a59#64 ∨ pc = 0x407a87#64)
    (hpr' : pm'.r = true) (hsl : 8 * uoWx nj ≤ sp.toNat)
    (hcfg : Cfg f) (hrip : f .RIP = pc) (h4 : (f .GPR)[4]! = sp)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) (hr : uoP op (f .GPR)[0]!) :
    ⊢ codeAt 0x4079c0#64 uoCode -∗ □ valOk (f .GPR)[0]! -∗ uoFr sp nj -∗ rtWorld -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ uoK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Hv Fr HW HJ Hra K
  generalize hF : f .GPR = F0 at *
  rcases hpc with rfl | rfl
  all_goals
    xstep Hc with Hra (v := ra)
    all_goals try (rw [h4])
    all_goals try (exact hdat.load8 hfit)
    all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
    have g : ∀ i, i ≠ 4 → (f .GPR)[i]! = F0[i]! := by
      intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have hret : XRet Gr sp ra f := by
      refine ⟨hcfg, hrip, ?_, fun i hi => (g i (by simp [calleeSaved] at hi; omega)).trans (hk i hi)⟩
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]
    rw [← g 0 (by decide)] at hr
    iapply K $$ %f %hret [Fr HW HJ] Hra
    isplitr
    · rw [g 0 (by decide)]; iexact Hv
    isplitr
    · ipureintro; exact hr
    iframe HW HJ
    iapply uo_close hsl $$ Fr

set_option maxHeartbeats 8000000 in
/-- `!` (at `0x407a40`): `rt_truthy`, then the negated boolean. -/
theorem uo_not {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {x op : BitVec 64}
    (hpr' : pm'.r = true) (hsl : 8 * uoWx nj ≤ sp.toNat)
    (hcfg : Cfg f) (hrip : f .RIP = 0x407a40#64) (h4 : (f .GPR)[4]! = sp - 8) (h7 : (f .GPR)[7]! = x)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) :
    ⊢ □ rtCtx pm -∗ codeAt 0x4079c0#64 uoCode -∗ □ valOk x -∗ uoFr sp nj -∗ rtWorld -∗
      joinSt nj -∗ bytesQ sp dq' pm' (qword ra) -∗ uoK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hc #Hx ⟨A, B, C⟩ HW HJ Hra K
  ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 16) w0]
  generalize hF : f .GPR = F0 at *
  have hs8 : F0[4]! - 8 = sp - 16 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x407a45#64 := ⟨_, rfl⟩
  xstep Hc with B writes (bytesOf 8 ra1)
  all_goals uo_noniris (try (rw [hs8]))
  all_goals uo_noniris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have g : ∀ i, i ≠ 4 → (f .GPR)[i]! = F0[i]! := by
    intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have h7c := (g 7 (by decide)).trans h7
  have hk' : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [g i (by simp [calleeSaved] at hi; omega)]; exact hk i hi
  have M := rt_truthy_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    hcfg hrip rfl
  rw [h4c, h7c] at M
  iapply M $$ HC Hx HW B
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨%hb, HW⟩ B
  subst hra1
  ihave B := uo_slot $$ B
  have hk4 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = Gr[i]! := fun i hi => (hk3 i hi).trans (hk' i hi)
  clear M hk hk3 hk' g hgpr h4c h7c hs8 hrip h7
  generalize hF3 : f3 .GPR = F3 at *
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  have g : ∀ i, i ≠ 0 → i ≠ 2 → i ≠ 4 → (f3 .GPR)[i]! = F3[i]! := by
    intro i h0 h2 h4; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have q4 : (f3 .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h43]
    bv_omega
  have q0 : isBoolV (f3 .GPR)[0]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, gpr32]
    unfold isBoolV
    rcases hb with hb | hb <;> rw [hb]
    · left; decide
    · right; decide
  have hk5 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [g i (by simp [calleeSaved] at hi; omega) (by simp [calleeSaved] at hi; omega)
      (by simp [calleeSaved] at hi; omega)]
    exact hk4 i hi
  iapply (uo_ret (op := op) (Or.inl rfl) hpr' hsl hcfg hrip q4 hk5 (fun _ => q0)) $$ Hc [] [A B C] HW HJ Hra K
  · iapply special_valOk
    rcases q0 with h | h <;> (rw [h]; unfold IsSpecial ptrMask; decide)
  · unfold uoFr; iframe A B C

set_option maxHeartbeats 8000000 in
/-- `0x407a74`: box `~EAX` as an `int32`. -/
theorem uo_bfin {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {op : BitVec 64}
    (hpr' : pm'.r = true) (hop : op.toNat ≠ 28) (hsl : 8 * uoWx nj ≤ sp.toNat)
    (hcfg : Cfg f) (hrip : f .RIP = 0x407a74#64) (h4 : (f .GPR)[4]! = sp - 8)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) :
    ⊢ codeAt 0x4079c0#64 uoCode -∗ uoFr sp nj -∗ rtWorld -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ uoK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Fr HW HJ Hra K
  generalize hF : f .GPR = F0 at *
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  have g : ∀ i, i ≠ 0 → i ≠ 2 → i ≠ 4 → (f .GPR)[i]! = F0[i]! := by
    intro i h0 h2 h4; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have q4 : (f .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]
    bv_omega
  have q0 : IsNum (f .GPR)[0]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, gpr32]
    unfold IsNum; right
    generalize F0[0]! = z; bv_decide
  have hk5 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [g i (by simp [calleeSaved] at hi; omega) (by simp [calleeSaved] at hi; omega)
      (by simp [calleeSaved] at hi; omega)]
    exact hk i hi
  iapply (uo_ret (op := op) (Or.inr rfl) hpr' hsl hcfg hrip q4 hk5 (fun h => absurd h hop)) $$
    Hc [] Fr HW HJ Hra K
  iapply isNum_valOk q0

set_option maxHeartbeats 16000000 in
/-- `~` (at `0x407a60`): an `int32` directly, anything else through `to_int32`. -/
theorem uo_bnot {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {x op : BitVec 64}
    (hpr' : pm'.r = true) (hop : op.toNat ≠ 28) (hsl : 8 * uoWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (hcfg : Cfg f) (hrip : f .RIP = 0x407a60#64) (h4 : (f .GPR)[4]! = sp - 8) (h7 : (f .GPR)[7]! = x)
    (h6 : (f .GPR)[6]! = x) (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x4079c0#64 uoCode -∗ □ valOk x -∗ uoFr sp nj -∗ rtWorld -∗
      joinSt nj -∗ bytesQ sp dq' pm' (qword ra) -∗ uoK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Hx ⟨A, B, C⟩ HW HJ Hra K
  generalize hF : f .GPR = F0 at *
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  have g : ∀ i, i ≠ 0 → (f .GPR)[i]! = F0[i]! := by
    intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have h4' := (g 4 (by decide)).trans h4
  have h7' := (g 7 (by decide)).trans h7
  have hk' : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [g i (by simp [calleeSaved] at hi; omega)]; exact hk i hi
  clear g hgpr h4 h7 h6 hk
  split at hrip
  · generalize hF1 : f .GPR = F1 at *
    xstep Hc; xstep Hc
    have g : ∀ i, i ≠ 0 → (f .GPR)[i]! = F1[i]! := by
      intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    iapply (uo_bfin hpr' hop hsl hcfg hrip ((g 4 (by decide)).trans h4')
      (fun i hi => (g i (by simp [calleeSaved] at hi; omega)).trans (hk' i hi))) $$ Hc [A B C] HW HJ Hra K
    unfold uoFr; iframe A B C
  ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 16) w0]
  generalize hF1 : f .GPR = F1 at *
  have hs8 : F1[4]! - 8 = sp - 16 := by rw [h4']; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x407a74#64 := ⟨_, rfl⟩
  xstep Hc with B writes (bytesOf 8 ra1)
  all_goals uo_noniris (try (rw [hs8]))
  all_goals uo_noniris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have g : ∀ i, i ≠ 4 → (f .GPR)[i]! = F1[i]! := by
    intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have h7c := (g 7 (by decide)).trans h7'
  have hk2 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [g i (by simp [calleeSaved] at hi; omega)]; exact hk' i hi
  have M := to_int32_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (nj := nj) hcfg hrip rfl (by rw [h4c]; bv_omega) (by rw [h4c]; unfold uoWx at hsl; bv_omega)
  rw [h4c, h7c, show sp - 16 - BitVec.ofNat 64 (8 * t32Wx nj) = sp - BitVec.ofNat 64 (8 * uoWx nj) by
    unfold uoWx at hsl ⊢; bv_omega] at M
  iapply M $$ HC HΦ Hx A HW HJ B
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨A, HW, HJ⟩ B
  subst hra1
  ihave B := uo_slot $$ B
  iapply (uo_bfin hpr' hop hsl hcfg3 hrip3 (by rw [h43]; bv_omega)
    (fun i hi => (hk3 i hi).trans (hk2 i hi))) $$ Hc [A B C] HW HJ Hra K
  unfold uoFr; iframe A B C

/-- `"internal error: bad unop %d"`. -/
def badUnFs : List Byte := sb "internal error: bad unop " ++ [37, 100]

theorem uo_badMsg {pm : Perm} : rtCtx pm ⊢ bytesQ 0x41847e#64 .discard pm (badUnFs ++ [0]) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

theorem uo_vaF_lits {R O : List (BitVec 64)} {t : List Byte} {c : VaCur} {args : List (BitVec 64)} :
    ∀ l : List Byte, 37 ∉ l → VaF R O t c args → VaF R O (l ++ t) c args
  | [], _, h => h
  | _ :: l, hl, h => VaF.lit _ _ _ _ (fun e => hl (e ▸ List.mem_cons_self ..))
      (uo_vaF_lits l (fun e => hl (List.mem_cons_of_mem _ e)) h)

theorem uo_vaF {R : List (BitVec 64)} {a : BitVec 64} (h : R.getD 1 0 = a) :
    VaF R [] badUnFs ⟨8, 48, 0⟩ [a] := by
  unfold badUnFs
  refine uo_vaF_lits _ (by decide) (VaF.dir _ _ ⟨16, 48, 0⟩ _ ?_ ?_ (by decide) ?_)
  · simp [vaTake, vaNext, dirCls, parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
    simpa using h
  · simp [parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
  · simp [parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
    exact VaF.nil _ _

theorem uo_fmt (a : List (BitVec 64)) (h : 1 ≤ a.length) :
    ∃ mr, FmtS badUnFs a [] mr ∧ mr < 2 ^ 64 := by
  obtain ⟨mr, hf, hmr⟩ := fmt_d a h
  exact ⟨_, FmtS.lits _ (by decide) hf, by simp [sb]; omega⟩

theorem uo_split_err {sp : Addr} {nj : Nat} (hsl : 8 * uoWx nj ≤ sp.toNat) :
    slots (sp - BitVec.ofNat 64 (8 * uoWx nj)) (t32Wx nj) ⊣⊢
      slots (sp - BitVec.ofNat 64 (8 * uoWx nj)) (t32Wx nj - 196) ∗ slots (sp - 16 - 1568) 196 := by
  have e : t32Wx nj = t32Wx nj - 196 + 196 := by unfold t32Wx tnWx tsWx; omega
  conv => lhs; rw [e]
  exact slots_split _ 196 (by unfold uoWx t32Wx tnWx tsWx at hsl ⊢; bv_omega)

theorem uo_tab0 {pm : Perm} :
    rtCtx pm ⊢ bytesQ 0x419438#64 .discard pm (qword 0x407a20#64) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

theorem uo_tab1 {pm : Perm} :
    rtCtx pm ⊢ bytesQ 0x419440#64 .discard pm (qword 0x407a40#64) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

theorem uo_tab2 {pm : Perm} :
    rtCtx pm ⊢ bytesQ 0x419448#64 .discard pm (qword 0x407a60#64) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

theorem uo_tab3 {pm : Perm} :
    rtCtx pm ⊢ bytesQ 0x419450#64 .discard pm (qword 0x407a90#64) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

theorem uo_tab4 {pm : Perm} :
    rtCtx pm ⊢ bytesQ 0x419458#64 .discard pm (qword 0x4079e0#64) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

theorem uo_tab5 {pm : Perm} :
    rtCtx pm ⊢ bytesQ 0x419460#64 .discard pm (qword 0x407a00#64) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

theorem uo_case (t : BitVec 32)
    (h : ¬(BitVec.ofBool (t.usubOverflow 5#32) = 0#1 ∧ BitVec.ofBool (t - 5#32 == 0) = 0#1)) :
    t = 0#32 ∨ t = 1#32 ∨ t = 2#32 ∨ t = 3#32 ∨ t = 4#32 ∨ t = 5#32 := by
  bv_decide

theorem uo_op28 {op : BitVec 64} {k : BitVec 32} (h : BitVec.setWidth 32 (op + 18446744073709551589#64) = k)
    (hk : k ≠ 1#32) : op.toNat ≠ 28 := by
  intro e
  have : op = 28#64 := by bv_omega
  subst this; exact hk (by rw [← h]; decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
spec_holds rt_unop_spec := by
  replace hrip : f .RIP = 0x4079c0#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #HC #HΦ #Hx Hs HW HJ Hra K
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := rt_unop_code $$ Ht
  ihave Fr := uo_open hsl $$ Hs
  xstep Hc; xstep Hc
  have hA : gpr32 f 0 = BitVec.setWidth 32 (Gr[7]! + 18446744073709551589#64) := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_self, vector_set!_getElem!_ne]
    bv_omega
  xstep Hc; xstep Hc
  split at hrip
  · clear hzf hsf hpf hcf hof
    unfold uoFr
    icases Fr with ⟨A, B, -⟩
    ihave ⟨-, A⟩ := (uo_split_err hsl).1 $$ A
    ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
    rw [ptsN_eq_bytes 8 (sp - 16) w0]
    xstep Hc; xstep Hc; xstep Hc
    have hs16 : (f .GPR)[4]! - 8 = sp - 16 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hG, hsp]
      bv_omega
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x407ab2#64 := ⟨_, rfl⟩
    have e1 := hgpr
    generalize hG1 : f .GPR = G1 at *
    xstep Hc with B writes (bytesOf 8 ra1)
    all_goals uo_noniris (try (rw [hs16]))
    all_goals uo_noniris (try (subst hra1; mside))
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = sp - 16 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs16]
    have h7c : (f .GPR)[7]! = 0x41847e#64 := by
      rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    ihave #Hm := uo_badMsg $$ HC
    unfold rtWorld
    icases HW with ⟨%os, Hos, HSt, -, -, -, Hb, Hd, -⟩
    ihave %hpm := rtCtx_pm $$ HC
    have M := js_error_spec' (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
      (os := os) (pf := pm) (po := pm) (dqf := .discard) (dqo := .discard) (fs := badUnFs) (O := [])
      (ss := []) (args := [(f .GPR)[6]!]) hcfg hrip rfl
      (by rw [h4c]; bv_omega) (by rw [h4c]; unfold uoWx t32Wx tnWx tsWx at hsl; bv_omega) hpm hpm
      (by decide) (by decide) (fun R hR => uo_vaF (hR.2.1 1 (le_refl _) (by decide)))
      (uo_fmt _ (by simp))
    rw [h4c, h7c] at M
    iapply M $$ HC A Hos HSt Hm [] [] Hb Hd HΦ B
    · simp only [argsAt]; iempintro
    · simp only [strsAt]; iempintro
  · rename_i hc
    rw [hA] at hc
    clear hzf hsf hpf hcf hof
    xstep Hc
    ihave %hpm := rtCtx_pm $$ HC
    generalize ht : BitVec.setWidth 32 (Gr[7]! + 18446744073709551589#64) = t at *
    rcases uo_case t hc with rfl | rfl | rfl | rfl | rfl | rfl
    · ihave #T := uo_tab0 $$ HC
      xstep Hc with T (v := 0x407a20#64)
      all_goals uo_noniris (try (rw [show (0#64 <<< 3#2 + 4297784#64) = 4297784#64 by decide]))
      all_goals uo_noniris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
      all_goals uo_noniris (try (exact hdat.load8 hfit))
      all_goals uo_noniris (try decide)
      have h7 : (f .GPR)[7]! = Gr[6]! := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hG]
      have h6 : (f .GPR)[6]! = Gr[6]! := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hG]
      have h4 : (f .GPR)[4]! = sp - 8 := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hG, hsp]
        rfl
      have hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
        intro j hj
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
        rw [hgpr]
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne]
      iapply (uo_num (Or.inr (Or.inr (Or.inl rfl))) hpr' (uo_op28 ht (by decide)) hsl hal hcfg hrip h4 h7 hk) $$ HC HΦ Hc Hx Fr HW HJ Hra K
    · ihave #T := uo_tab1 $$ HC
      xstep Hc with T (v := 0x407a40#64)
      all_goals uo_noniris (try (rw [show (1#64 <<< 3#2 + 4297784#64) = 4297792#64 by decide]))
      all_goals uo_noniris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
      all_goals uo_noniris (try (exact hdat.load8 hfit))
      all_goals uo_noniris (try decide)
      have h7 : (f .GPR)[7]! = Gr[6]! := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hG]
      have h6 : (f .GPR)[6]! = Gr[6]! := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hG]
      have h4 : (f .GPR)[4]! = sp - 8 := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hG, hsp]
        rfl
      have hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
        intro j hj
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
        rw [hgpr]
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne]
      iapply (uo_not hpr' hsl hcfg hrip h4 h7 hk) $$ HC Hc Hx Fr HW HJ Hra K
    · ihave #T := uo_tab2 $$ HC
      xstep Hc with T (v := 0x407a60#64)
      all_goals uo_noniris (try (rw [show (2#64 <<< 3#2 + 4297784#64) = 4297800#64 by decide]))
      all_goals uo_noniris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
      all_goals uo_noniris (try (exact hdat.load8 hfit))
      all_goals uo_noniris (try decide)
      have h7 : (f .GPR)[7]! = Gr[6]! := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hG]
      have h6 : (f .GPR)[6]! = Gr[6]! := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hG]
      have h4 : (f .GPR)[4]! = sp - 8 := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hG, hsp]
        rfl
      have hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
        intro j hj
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
        rw [hgpr]
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne]
      iapply (uo_bnot hpr' (uo_op28 ht (by decide)) hsl hal hcfg hrip h4 h7 h6 hk) $$ HC HΦ Hc Hx Fr HW HJ Hra K
    · ihave #T := uo_tab3 $$ HC
      xstep Hc with T (v := 0x407a90#64)
      all_goals uo_noniris (try (rw [show (3#64 <<< 3#2 + 4297784#64) = 4297808#64 by decide]))
      all_goals uo_noniris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
      all_goals uo_noniris (try (exact hdat.load8 hfit))
      all_goals uo_noniris (try decide)
      have h7 : (f .GPR)[7]! = Gr[6]! := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hG]
      have h6 : (f .GPR)[6]! = Gr[6]! := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hG]
      have h4 : (f .GPR)[4]! = sp - 8 := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hG, hsp]
        rfl
      have hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
        intro j hj
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
        rw [hgpr]
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne]
      iapply (uo_num (Or.inr (Or.inr (Or.inr rfl))) hpr' (uo_op28 ht (by decide)) hsl hal hcfg hrip h4 h7 hk) $$ HC HΦ Hc Hx Fr HW HJ Hra K
    · ihave #T := uo_tab4 $$ HC
      xstep Hc with T (v := 0x4079e0#64)
      all_goals uo_noniris (try (rw [show (4#64 <<< 3#2 + 4297784#64) = 4297816#64 by decide]))
      all_goals uo_noniris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
      all_goals uo_noniris (try (exact hdat.load8 hfit))
      all_goals uo_noniris (try decide)
      have h7 : (f .GPR)[7]! = Gr[6]! := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hG]
      have h6 : (f .GPR)[6]! = Gr[6]! := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hG]
      have h4 : (f .GPR)[4]! = sp - 8 := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hG, hsp]
        rfl
      have hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
        intro j hj
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
        rw [hgpr]
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne]
      iapply (uo_num (Or.inl rfl) hpr' (uo_op28 ht (by decide)) hsl hal hcfg hrip h4 h7 hk) $$ HC HΦ Hc Hx Fr HW HJ Hra K
    · ihave #T := uo_tab5 $$ HC
      xstep Hc with T (v := 0x407a00#64)
      all_goals uo_noniris (try (rw [show (5#64 <<< 3#2 + 4297784#64) = 4297824#64 by decide]))
      all_goals uo_noniris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
      all_goals uo_noniris (try (exact hdat.load8 hfit))
      all_goals uo_noniris (try decide)
      have h7 : (f .GPR)[7]! = Gr[6]! := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hG]
      have h6 : (f .GPR)[6]! = Gr[6]! := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hG]
      have h4 : (f .GPR)[4]! = sp - 8 := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hG, hsp]
        rfl
      have hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
        intro j hj
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
        rw [hgpr]
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne]
      iapply (uo_num (Or.inr (Or.inl rfl)) hpr' (uo_op28 ht (by decide)) hsl hal hcfg hrip h4 h7 hk) $$ HC HΦ Hc Hx Fr HW HJ Hra K

end heap

end SafeJIT.X86.Sep
