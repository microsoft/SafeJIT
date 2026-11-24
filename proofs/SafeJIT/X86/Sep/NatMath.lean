/-
`nat_sqrt` (at `0x407210`) and `nat_floor` (at `0x407190`) in the separation logic, on top of
`to_number_spec`, `sqrt_spec` and `mk_number_spec`.
-/
import SafeJIT.X86.Sep.NatBase

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `nat_sqrt`, `0x407210`–`0x40724b`. -/
def sqCode : List Byte :=
  [0x48, 0xb8, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0xfa, 0xff, 0x48, 0x83, 0xec, 0x08, 0x85, 0xf6,
   0x7e, 0x03, 0x48, 0x8b, 0x07, 0x48, 0x89, 0xc7, 0xe8, 0x53, 0xfb, 0xff, 0xff, 0x66, 0x0f, 0xef,
   0xc9, 0x66, 0x0f, 0x2e, 0xc8, 0x77, 0x0d, 0xf2, 0x0f, 0x51, 0xc0, 0x48, 0x83, 0xc4, 0x08, 0xe9,
   0x9c, 0xef, 0xff, 0xff, 0xe8, 0xa7, 0x2e, 0x00, 0x00, 0xeb, 0xf0]

/-- The bytes of `nat_floor`, `0x407190`–`0x407207`. -/
def flCode : List Byte :=
  [0x48, 0xb8, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0xfa, 0xff, 0x48, 0x83, 0xec, 0x08, 0x85, 0xf6,
   0x7e, 0x03, 0x48, 0x8b, 0x07, 0x48, 0x89, 0xc7, 0xe8, 0xd3, 0xfb, 0xff, 0xff, 0xf2, 0x0f, 0x10,
   0x15, 0xbb, 0x1f, 0x01, 0x00, 0xf2, 0x0f, 0x10, 0x1d, 0x6b, 0x23, 0x01, 0x00, 0x66, 0x0f, 0x28,
   0xc8, 0x66, 0x0f, 0x54, 0xca, 0x66, 0x0f, 0x2e, 0xd9, 0x76, 0x33, 0xf2, 0x48, 0x0f, 0x2c, 0xc0,
   0x66, 0x0f, 0xef, 0xc9, 0xf2, 0x0f, 0x10, 0x25, 0x3c, 0x23, 0x01, 0x00, 0x66, 0x0f, 0x55, 0xd0,
   0xf2, 0x48, 0x0f, 0x2a, 0xc8, 0x66, 0x0f, 0x28, 0xd9, 0xf2, 0x0f, 0xc2, 0xd8, 0x06, 0x66, 0x0f,
   0x54, 0xdc, 0xf2, 0x0f, 0x5c, 0xcb, 0x66, 0x0f, 0x56, 0xca, 0x66, 0x0f, 0x28, 0xc1, 0x48, 0x83,
   0xc4, 0x08, 0xe9, 0xd9, 0xef, 0xff, 0xff]

variable [G : EngineGS] [HG : HeapGS] [J : SafeJIT.Sep.JitModel]
variable [SafeJIT.Holds to_number_spec.Stmt] [SafeJIT.Holds mk_number_spec.Stmt]
variable [SafeJIT.Holds sqrt_spec.Stmt]

theorem nat_sqrt_code : textCode ⊢ codeAt 0x407210#64 sqCode := textCode_code (by decide +kernel)
theorem nat_floor_code : textCode ⊢ codeAt 0x407190#64 flCode := textCode_code (by decide +kernel)

/-- `nf_pro`'s continuation (after `to_number` returns to `b + 0x1d`). -/
abbrev nfK (E : CoPset) (Φ : Byte → IP) (Gr : Vector (BitVec 64) 16) (sp b : Addr) (nj : Nat) : IP :=
  iprop(∀ f', ⌜Cfg f' ∧ f' .RIP = b + 0x1d ∧ (f' .GPR)[4]! = sp - 8 ∧
      ∀ i ∈ calleeSaved, (f' .GPR)[i]! = Gr[i]!⌝ -∗
    slots (sp - 16 - BitVec.ofNat 64 (8 * tnWx nj)) (tnWx nj) -∗ slots (sp - 16) 1 -∗ rtWorld -∗
    joinSt nj -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `mov %rax,%rdi; call to_number` (at `b + 0x15`). -/
theorem nf_call {E : CoPset} {Φ : Byte → IP} {f : Regs} {nj : Nat} {pm : Perm} {b sp x : Addr}
    {c : List Byte} {Gr : Vector (BitVec 64) 16}
    (hb : (b = 0x407210#64 ∧ c = sqCode) ∨ (b = 0x407190#64 ∧ c = flCode))
    (hcfg : Cfg f) (hrip : f .RIP = b + 0x15) (h4 : (f .GPR)[4]! = sp - 8) (h0 : (f .GPR)[0]! = x)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) (hal : sp.toNat % 16 = 8)
    (hsl : 8 * tnWx nj + 16 ≤ sp.toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt b c -∗ □ valOk x -∗
      slots (sp - 16 - BitVec.ofNat 64 (8 * tnWx nj)) (tnWx nj) -∗
      slots (sp - 16) 1 -∗ rtWorld -∗ joinSt nj -∗ nfK E Φ Gr sp b nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Hx A B HW HJ K
  ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 16) w0]
  generalize hF : f .GPR = F0 at *
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp only [BitVec.reduceAdd] at hrip
    xstep Hc
    have e1 := hgpr
    have hs8 : (f .GPR)[4]! - 8 = sp - 16 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
    have h7 : (f .GPR)[7]! = x := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h0]
    have g0 : ∀ i, i ≠ 7 → (f .GPR)[i]! = F0[i]! := by
      intro i h; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have hk0 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
      intro i hi; rw [g0 i (by simp [calleeSaved] at hi; omega)]; exact hk i hi
    clear g0 e1
    generalize hF1 : f .GPR = F1 at *
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = (f .RIP) + 5 := ⟨_, rfl⟩
    rw [hrip] at hra1; simp only [BitVec.reduceAdd] at hra1
    xstep Hc with B writes (bytesOf 8 ra1)
    all_goals nat_noniris (try (rw [hs8]))
    all_goals nat_noniris (try (subst hra1; mside))
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = sp - 16 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
    have g : ∀ i, i ≠ 4 → (f .GPR)[i]! = F1[i]! := by
      intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have h7c := (g 7 (by decide)).trans h7
    have hk' : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
      intro i hi; rw [g i (by simp [calleeSaved] at hi; omega)]; exact hk0 i hi
    have M := to_number_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
      (nj := nj) hcfg hrip rfl (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega)
    rw [h4c, h7c] at M
    iapply M $$ HC HΦ Hx A HW HJ B
    iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨A, HW, HJ⟩ B
    ihave B := nat_slot $$ B
    iapply K $$ %f3 [] A B HW HJ
    ipureintro
    refine ⟨hcfg3, by rw [hrip3, hra1]; rfl, by rw [h43]; bv_omega, fun i hi => (hk3 i hi).trans (hk' i hi)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- The common prologue of `nat_sqrt` and `nat_floor` (at `b`): `to_number` of the first
argument (or `undefined`). -/
theorem nf_pro {E : CoPset} {Φ : Byte → IP} {f : Regs} {nj : Nat} {pm ps : Perm} {dq : DFrac}
    {vs : List (BitVec 64)} {b : Addr} {c : List Byte}
    (hb : (b = 0x407210#64 ∧ c = sqCode) ∨ (b = 0x407190#64 ∧ c = flCode))
    (hcfg : Cfg f) (hrip : f .RIP = b) (hal : (f .GPR)[4]!.toNat % 16 = 8)
    (hsl : 8 * tnWx nj + 16 ≤ (f .GPR)[4]!.toNat) (hlen : vs.length < 2 ^ 31)
    (h6 : (f .GPR)[6]! = BitVec.ofNat 64 vs.length) (hps : ps.r = true) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt b c -∗ □ ([∗list] v ∈ vs, valOk v) -∗
      bytesQ (f .GPR)[7]! dq ps (wordsBytes vs) -∗
      slots ((f .GPR)[4]! - 16 - BitVec.ofNat 64 (8 * tnWx nj)) (tnWx nj) -∗
      slots ((f .GPR)[4]! - 16) 1 -∗ rtWorld -∗ joinSt nj -∗
      (bytesQ (f .GPR)[7]! dq ps (wordsBytes vs) -∗ nfK E Φ (f .GPR) (f .GPR)[4]! b nj) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Hvs Ha A B HW HJ K
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  have hb' := hb
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    xstep Hc; xstep Hc
    have hT : gpr32 f 6 = BitVec.ofNat 32 vs.length := by
      simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_ne, h6]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have e2 := hgpr
    xstep Hc; xstep Hc
    rw [hT] at hrip
    have hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
      intro i hi; rw [hgpr]
      simp [calleeSaved] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
    have h4 : (f .GPR)[4]! = sp - 8 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; rfl
    have h0 : (f .GPR)[0]! = 0xfffa000000000003#64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have h7 : (f .GPR)[7]! = Gr[7]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    clear hT e2 hgpr
    split at hrip
    · ihave #Hu := nat_undef
      ispecialize K $$ Ha
      iapply (nf_call hb' hcfg (by rw [hrip]; rfl) h4 h0 hk hal hsl) $$ HC HΦ Hc Hu A B HW HJ K
    rename_i hne
    have hl : 0 < vs.length := by
      rcases Nat.eq_zero_or_pos vs.length with h | h
      · exfalso; apply hne; left; simp [h]
      · exact h
    ihave ⟨#Hx, Hp, Hcl⟩ := nat_arg0 vs Gr[7]! hl $$ [Ha]
    · iframe Ha; iexact Hvs
    rw [ptsN_eq_bytes 8 Gr[7]!, bytesOf_qword]
    generalize hF : f .GPR = F0 at *
    xstep Hc with Hp (v := vs[0])
    all_goals nat_noniris (try (rw [h7]))
    all_goals nat_noniris (try (exact hdat.load8 hfit))
    all_goals nat_noniris (try (simpa using hdat.readable hfit hps (n := 8) (off := 0) (by simp [qword])))
    all_goals nat_noniris (try (simpa using (huser 0 (by simp [qword])).canonical))
    rw [← bytesOf_qword, ← ptsN_eq_bytes 8 Gr[7]!]
    ihave Ha := Hcl $$ Hp
    ispecialize K $$ Ha
    have g : ∀ i, i ≠ 0 → (f .GPR)[i]! = F0[i]! := by
      intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have h0' : (f .GPR)[0]! = vs[0] := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    iapply (nf_call hb' hcfg (by rw [hrip]; rfl) ((g 4 (by decide)).trans h4) h0'
      (fun i hi => (g i (by simp [calleeSaved] at hi; omega)).trans (hk i hi)) hal hsl)
      $$ HC HΦ Hc Hx A B HW HJ K

/-- The final continuation of `nat_sqrt` and `nat_floor` (with their frame). -/
abbrev nfF (E : CoPset) (Φ : Byte → IP) (Gr : Vector (BitVec 64) 16) (sp ra : Addr) (dq' : DFrac)
    (pm' : Perm) (nj : Nat) : IP :=
  iprop(∀ f', ⌜XRet Gr sp ra f'⌝ -∗ □ valOk (f' .GPR)[0]! -∗
    slots (sp - 16 - BitVec.ofNat 64 (8 * tnWx nj)) (tnWx nj) -∗ slots (sp - 16) 1 -∗ rtWorld -∗
    joinSt nj -∗ bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `add $0x8,%rsp; jmp mk_number` (at `pc`): box the `double` in XMM0. -/
theorem nf_mk {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {b pc : Addr} {c : List Byte}
    (hb : (b = 0x407210#64 ∧ c = sqCode ∧ pc = 0x40723b#64) ∨
      (b = 0x407190#64 ∧ c = flCode ∧ pc = 0x4071fe#64))
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = pc) (h4 : (f .GPR)[4]! = sp - 8)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) :
    ⊢ □ rtCtx pm -∗ codeAt b c -∗ slots (sp - 16 - BitVec.ofNat 64 (8 * tnWx nj)) (tnWx nj) -∗
      slots (sp - 16) 1 -∗ rtWorld -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ nfF E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hc A B HW HJ Hra K
  ihave #Ht := rtCtx_text $$ HC
  ihave #HM := rtCtx_mk $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  generalize hF : f .GPR = F0 at *
  rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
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
    ihave #Hv := isNum_valOk hn
    iapply K $$ %f' %(hr.mono hk') Hv A B HW HJ Hra

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `nat_sqrt` after `to_number` (`0x40722d`): `sqrtsd`, or `sqrt` for negative inputs. -/
theorem sq_tail {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x40722d#64) (h4 : (f .GPR)[4]! = sp - 8)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) :
    ⊢ □ rtCtx pm -∗ codeAt 0x407210#64 sqCode -∗
      slots (sp - 16 - BitVec.ofNat 64 (8 * tnWx nj)) (tnWx nj) -∗
      slots (sp - 16) 1 -∗ rtWorld -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ nfF E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hc A B HW HJ Hra K
  ihave #Ht := rtCtx_text $$ HC
  generalize hF : f .GPR = F0 at *
  xstep Hc; xstep Hc; xstep Hc
  have hF' : f .GPR = F0 := hgpr
  clear hgpr
  split at hrip
  · ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
    rw [ptsN_eq_bytes 8 (sp - 16) w0]
    have hs8 : F0[4]! - 8 = sp - 16 := by rw [h4]; bv_omega
    obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x407249#64 := ⟨_, rfl⟩
    rw [← hF'] at hs8
    generalize hF1 : f .GPR = F1 at *
    xstep Hc with B writes (bytesOf 8 ra2)
    all_goals nat_noniris (try (rw [hs8]))
    all_goals nat_noniris (try (subst hra2; mside))
    rw [bytesOf_qword ra2]
    have h4c : (f .GPR)[4]! = sp - 16 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
    have g : ∀ i, i ≠ 4 → (f .GPR)[i]! = F0[i]! := by
      intro i h0; rw [hgpr, hF']; simp (disch := omega) only [vector_set!_getElem!_ne]
    have M := sqrt_spec (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl
    rw [h4c] at M
    iapply M $$ Ht B
    iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ - B
    ihave B := nat_slot $$ B
    subst hra2
    generalize hF3 : f3 .GPR = F3 at *
    xstep Hc
    rw [← hgpr] at h43 hk3
    iapply (nf_mk (Or.inl ⟨rfl, rfl, rfl⟩) hpr' hcfg hrip (by rw [h43]; bv_omega)
      (fun i hi => (hk3 i hi).trans ((g i (by simp [calleeSaved] at hi; omega)).trans (hk i hi))))
      $$ HC Hc A B HW HJ Hra K
  · xstep Hc
    rw [← hgpr] at h4 hk
    iapply (nf_mk (Or.inl ⟨rfl, rfl, rfl⟩) hpr' hcfg hrip h4 hk) $$ HC Hc A B HW HJ Hra K

theorem fl_abs {pm : Perm} :
    rtCtx pm ⊢ bytesQ 0x419170#64 .discard pm (qword 0x7fffffffffffffff#64) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

theorem fl_big {pm : Perm} :
    rtCtx pm ⊢ bytesQ 0x419528#64 .discard pm (qword 0x4330000000000000#64) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

theorem fl_one {pm : Perm} :
    rtCtx pm ⊢ bytesQ 0x419518#64 .discard pm (qword 0x3ff0000000000000#64) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `nat_floor` after `to_number` (`0x4071ad`): the inline `floor`. -/
theorem fl_tail {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x4071ad#64) (h4 : (f .GPR)[4]! = sp - 8)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) :
    ⊢ □ rtCtx pm -∗ codeAt 0x407190#64 flCode -∗
      slots (sp - 16 - BitVec.ofNat 64 (8 * tnWx nj)) (tnWx nj) -∗
      slots (sp - 16) 1 -∗ rtWorld -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ nfF E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hc A B HW HJ Hra K
  ihave #H1 := fl_abs $$ HC
  ihave #H2 := fl_big $$ HC
  ihave #H3 := fl_one $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  generalize hF : f .GPR = F0 at *
  xstep Hc with H1 (v := 0x7fffffffffffffff#64)
  all_goals nat_noniris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  xstep Hc with H2 (v := 0x4330000000000000#64)
  all_goals nat_noniris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  split at hrip
  · rw [← hgpr] at h4 hk
    iapply (nf_mk (Or.inr ⟨rfl, rfl, rfl⟩) hpr' hcfg hrip h4 hk) $$ HC Hc A B HW HJ Hra K
  xstep Hc
  have g : ∀ i, i ≠ 0 → (f .GPR)[i]! = F0[i]! := by
    intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  xstep Hc
  xstep Hc with H3 (v := 0x3ff0000000000000#64)
  all_goals nat_noniris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
  rw [← hgpr] at g
  iapply (nf_mk (Or.inr ⟨rfl, rfl, rfl⟩) hpr' hcfg hrip ((g 4 (by decide)).trans h4)
    (fun i hi => (g i (by simp [calleeSaved] at hi; omega)).trans (hk i hi))) $$ HC Hc A B HW HJ Hra K

theorem nf_tail {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {b : Addr} {c : List Byte}
    (hb : (b = 0x407210#64 ∧ c = sqCode) ∨ (b = 0x407190#64 ∧ c = flCode))
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = b + 0x1d) (h4 : (f .GPR)[4]! = sp - 8)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) :
    ⊢ □ rtCtx pm -∗ codeAt b c -∗
      slots (sp - 16 - BitVec.ofNat 64 (8 * tnWx nj)) (tnWx nj) -∗
      slots (sp - 16) 1 -∗ rtWorld -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ nfF E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact sq_tail hpr' hcfg (by rw [hrip]; rfl) h4 hk
  · exact fl_tail hpr' hcfg (by rw [hrip]; rfl) h4 hk

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem nf_main {fp b : Addr} {c : List Byte} (hb : (fp = Layout.natSqrt ∧ b = 0x407210#64 ∧ c = sqCode) ∨
      (fp = Layout.natFloor ∧ b = 0x407190#64 ∧ c = flCode))
    (hcode : textCode ⊢ codeAt b c) : NatSpec fp := by
  intro HG E Φ ra dq' pm' f nj pm ps dq vs hcfg hrip hpr' hal hsl hnj hlen h6 h7 hps
  have hb' : (b = 0x407210#64 ∧ c = sqCode) ∨ (b = 0x407190#64 ∧ c = flCode) := by
    rcases hb with ⟨-, h⟩ | ⟨-, h⟩
    · exact .inl h
    · exact .inr h
  have hrb : f .RIP = b := by
    rcases hb with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> exact hrip
  have hsl' : 8 * tnWx nj + 16 ≤ (f .GPR)[4]!.toNat := by unfold natWx at hsl; omega
  iintro #HC #HΦ #Hvs Ha Hs HW HJ Hra K
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := hcode $$ Ht
  generalize hsp : (f .GPR)[4]! = sp at *
  ihave ⟨R, A, B⟩ := (nat_split (sp := sp) (b := sp - 16) (tnWx nj) 2 (by rfl)
    (by unfold natWx; omega)).1 $$ Hs
  ihave ⟨B, C⟩ := (slots_split (a := sp - 16) (b := sp - 8) 1 1 (by bv_omega)).1 $$ B
  have M := nf_pro (E := E) (Φ := Φ) (pm := pm) (dq := dq) (nj := nj) hb' hcfg hrb (by rw [hsp]; exact hal)
    (by rw [hsp]; exact hsl') hlen h6 hps
  rw [hsp] at M
  iapply M $$ HC HΦ Hc Hvs Ha A B HW HJ
  iintro Ha %f1 %⟨hcfg1, hrip1, h41, hk1⟩ A B HW HJ
  iapply (nf_tail (sp := sp) (ra := ra) (dq' := dq') (nj := nj) hb' hpr' hcfg1 hrip1 h41 hk1) $$ HC Hc A B HW HJ Hra
  iintro %f' %hr #Hv A B HW HJ Hra
  iapply K $$ %f' %hr [Ha A B C R HW HJ] Hra
  isplitr
  · iexact Hv
  iframe Ha HW HJ
  ihave B := slots_cat (a := sp - 16) (b := sp - 8) 1 1 (by bv_omega) $$ B C
  iapply (nat_split (sp := sp) (b := sp - 16) (tnWx nj) 2 (by rfl) (by unfold natWx; omega)).2
  iframe R A B

theorem nat_sqrt_ns : NatSpec Layout.natSqrt := nf_main (.inl ⟨rfl, rfl, rfl⟩) nat_sqrt_code
theorem nat_floor_ns : NatSpec Layout.natFloor := nf_main (.inr ⟨rfl, rfl, rfl⟩) nat_floor_code
