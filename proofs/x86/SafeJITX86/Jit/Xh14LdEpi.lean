import SafeJITX86.Jit.Xh14LdBase

/-! `load_double` (`0x40d490`): the three copies of the epilogue
`pop rbx; pop rbp; pop r12; pop r13; pop r14; ret`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
/-- The epilogue at `0x40d63d`. -/
theorem xld_epiA {Gr : Vector (BitVec 64) 16} {f : Regs} {pm' : Perm} {dq' : DFrac} {sp ra : Addr}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d63d#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h15 : (f .GPR)[15]! = Gr[15]!) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x40d490#64 xldCode -∗ slots (sp - 336) 37 -∗
      bytesAt (sp - 40) rwPerm (bytesOf 8 Gr[3]!) -∗ bytesAt (sp - 32) rwPerm (bytesOf 8 Gr[5]!) -∗
      bytesAt (sp - 24) rwPerm (bytesOf 8 Gr[12]!) -∗ bytesAt (sp - 16) rwPerm (bytesOf 8 Gr[13]!) -∗
      bytesAt (sp - 8) rwPerm (bytesOf 8 Gr[14]!) -∗ bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ slots (sp - 336) 42 -∗
        bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs S3 S5 S12 S13 S14 Hra K
  generalize hG9 : f .GPR = G9 at *
  xstep Hc with S3 (v := Gr[3]!)
  all_goals try (rw [h4])
  all_goals try xq
  xstep Hc with S5 (v := Gr[5]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try xq
  xstep Hc with S12 (v := Gr[12]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try xq
  xstep Hc with S13 (v := Gr[13]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try xq
  xstep Hc with S14 (v := Gr[14]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try xq
  have h4r : (f .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega
  have hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h15
  clear hgpr
  xstep Hc with Hra (v := ra)
  all_goals try (rw [h4r])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4r]
    · intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hcs _ (by decide)
  ihave Hs := x14_untop 37 (b := sp - 40) (by bv_omega) $$ Hs S3
  ihave Hs := x14_untop 38 (b := sp - 32) (by bv_omega) $$ Hs S5
  ihave Hs := x14_untop 39 (b := sp - 24) (by bv_omega) $$ Hs S12
  ihave Hs := x14_untop 40 (b := sp - 16) (by bv_omega) $$ Hs S13
  ihave Hs := x14_untop 41 (b := sp - 8) (by bv_omega) $$ Hs S14
  iapply K $$ %f %hret Hs Hra

set_option maxHeartbeats 8000000 in
/-- The epilogue at `0x40d6f1`. -/
theorem xld_epiB {Gr : Vector (BitVec 64) 16} {f : Regs} {pm' : Perm} {dq' : DFrac} {sp ra : Addr}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d6f1#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h15 : (f .GPR)[15]! = Gr[15]!) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x40d490#64 xldCode -∗ slots (sp - 336) 37 -∗
      bytesAt (sp - 40) rwPerm (bytesOf 8 Gr[3]!) -∗ bytesAt (sp - 32) rwPerm (bytesOf 8 Gr[5]!) -∗
      bytesAt (sp - 24) rwPerm (bytesOf 8 Gr[12]!) -∗ bytesAt (sp - 16) rwPerm (bytesOf 8 Gr[13]!) -∗
      bytesAt (sp - 8) rwPerm (bytesOf 8 Gr[14]!) -∗ bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ slots (sp - 336) 42 -∗
        bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs S3 S5 S12 S13 S14 Hra K
  generalize hG9 : f .GPR = G9 at *
  xstep Hc with S3 (v := Gr[3]!)
  all_goals try (rw [h4])
  all_goals try xq
  xstep Hc with S5 (v := Gr[5]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try xq
  xstep Hc with S12 (v := Gr[12]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try xq
  xstep Hc with S13 (v := Gr[13]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try xq
  xstep Hc with S14 (v := Gr[14]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try xq
  have h4r : (f .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega
  have hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h15
  clear hgpr
  xstep Hc with Hra (v := ra)
  all_goals try (rw [h4r])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4r]
    · intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hcs _ (by decide)
  ihave Hs := x14_untop 37 (b := sp - 40) (by bv_omega) $$ Hs S3
  ihave Hs := x14_untop 38 (b := sp - 32) (by bv_omega) $$ Hs S5
  ihave Hs := x14_untop 39 (b := sp - 24) (by bv_omega) $$ Hs S12
  ihave Hs := x14_untop 40 (b := sp - 16) (by bv_omega) $$ Hs S13
  ihave Hs := x14_untop 41 (b := sp - 8) (by bv_omega) $$ Hs S14
  iapply K $$ %f %hret Hs Hra

set_option maxHeartbeats 8000000 in
/-- The epilogue at `0x40d6c4`. -/
theorem xld_epiC {Gr : Vector (BitVec 64) 16} {f : Regs} {pm' : Perm} {dq' : DFrac} {sp ra : Addr}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d6c4#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h15 : (f .GPR)[15]! = Gr[15]!) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x40d490#64 xldCode -∗ slots (sp - 336) 37 -∗
      bytesAt (sp - 40) rwPerm (bytesOf 8 Gr[3]!) -∗ bytesAt (sp - 32) rwPerm (bytesOf 8 Gr[5]!) -∗
      bytesAt (sp - 24) rwPerm (bytesOf 8 Gr[12]!) -∗ bytesAt (sp - 16) rwPerm (bytesOf 8 Gr[13]!) -∗
      bytesAt (sp - 8) rwPerm (bytesOf 8 Gr[14]!) -∗ bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ slots (sp - 336) 42 -∗
        bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs S3 S5 S12 S13 S14 Hra K
  generalize hG9 : f .GPR = G9 at *
  xstep Hc with S3 (v := Gr[3]!)
  all_goals try (rw [h4])
  all_goals try xq
  xstep Hc with S5 (v := Gr[5]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try xq
  xstep Hc with S12 (v := Gr[12]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try xq
  xstep Hc with S13 (v := Gr[13]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try xq
  xstep Hc with S14 (v := Gr[14]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try xq
  have h4r : (f .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega
  have hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h15
  clear hgpr
  xstep Hc with Hra (v := ra)
  all_goals try (rw [h4r])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4r]
    · intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hcs _ (by decide)
  ihave Hs := x14_untop 37 (b := sp - 40) (by bv_omega) $$ Hs S3
  ihave Hs := x14_untop 38 (b := sp - 32) (by bv_omega) $$ Hs S5
  ihave Hs := x14_untop 39 (b := sp - 24) (by bv_omega) $$ Hs S12
  ihave Hs := x14_untop 40 (b := sp - 16) (by bv_omega) $$ Hs S13
  ihave Hs := x14_untop 41 (b := sp - 8) (by bv_omega) $$ Hs S14
  iapply K $$ %f %hret Hs Hra

section emit
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] {os : OS} {pm : Perm}

set_option maxHeartbeats 8000000 in
/-- The `AT_INT` path at `0x40d6d0`: `CVTSI2SD32 x T1`, then the epilogue. -/
theorem xld_ie {Gr : Vector (BitVec 64) 16} {f : Regs} {pm' : Perm} {dq' : DFrac} {sp ra j : Addr} {x : Nat}
    {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d6d0#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h3 : (f .GPR)[3]! = j) (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 x)
    (h15 : (f .GPR)[15]! = Gr[15]!) (hpr' : pm'.r = true) (hx : x < 16)
    (hal : sp.toNat % 16 = 8) (hsl : 344 ≤ sp.toNat) (hl : bs.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d490#64 xldCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 336) 37 -∗
      bytesAt (sp - 40) rwPerm (bytesOf 8 Gr[3]!) -∗ bytesAt (sp - 32) rwPerm (bytesOf 8 Gr[5]!) -∗
      bytesAt (sp - 24) rwPerm (bytesOf 8 Gr[12]!) -∗ bytesAt (sp - 16) rwPerm (bytesOf 8 Gr[13]!) -∗
      bytesAt (sp - 8) rwPerm (bytesOf 8 Gr[14]!) -∗ bytesQ sp dq' pm' (qword ra) -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ slots (sp - 336) 42 -∗ bytesQ sp dq' pm' (qword ra) -∗ xjOs os -∗
        xjBuf j (bs ++ Jit.emitB 0xf2 0 0xf2a x false 10 0) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs S3 S5 S12 S13 S14 Hra HW HB K
  generalize hG0 : f .GPR = G0 at *
  ihave ⟨Hs, %qb, Sb⟩ := x14_top 36 (b := sp - 48) (by bv_omega) $$ Hs
  obtain ⟨z0, hz0⟩ : ∃ v : BitVec 64, v = 0#64 := ⟨_, rfl⟩
  xstep Hc with Sb writes (bytesOf 8 z0)
  all_goals try (rw [h4])
  all_goals try (subst hz0; xq)
  have hx5 : gpr32 f 5 = BitVec.ofNat 32 x := by simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5
  xstep Hc
  rw [hx5] at hgpr
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %qc, Sc⟩ := x14_top 35 (b := sp - 56) (by bv_omega) $$ Hs
  obtain ⟨za, hza⟩ : ∃ v : BitVec 64, v = 0xa#64 := ⟨_, rfl⟩
  xstep Hc with Sc writes (bytesOf 8 za)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (subst hza; xq)
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %qd, Sd⟩ := x14_top 34 (b := sp - 64) (by bv_omega) $$ Hs
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40d6ee#64 := ⟨_, rfl⟩
  xstep Hc with Sd writes (bytesOf 8 ra2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (subst hra2; xq)
  have M := x14_emit (E := E) (Φ := Φ) (V := G0) (os := os) (pm := pm) (a := sp - 336) (n := 34) (s := sp - 56)
    (ra := ra2) (wa := za) (wd := z0) (j := j) (bs := bs) (pfx := 0xf2) (w := 0)
    (opc := 0xf2a) (reg := x) (mem := false) (rm := 10) (disp := 0) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega)
    (fun i hi => by
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne])
    (by bv_omega) (by omega) (by omega) (by bv_omega) (by bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3])
    (by xrg) (by xrg) (by xrg) (by xrg) (by xrg) (by rw [hza]; decide) (by rw [hz0]; decide)
    (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide) hl
  rw [show sp - 56 - 8 = sp - 64 by bv_omega, show sp - 56 + 8 = sp - 48 by bv_omega] at M
  iapply M $$ HR HΦ Hs Sd Sc Sb HW HB
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs Sc Sb HW HB
  subst hra2
  clear hgpr hcfg hrip M
  unfold xpK at hk3
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc with Sc (v := za)
  all_goals try (rw [h43])
  all_goals try xq
  xstep Hc with Sb (v := z0)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h43])
  all_goals try xq
  ihave Hs := x14_untop 35 (b := sp - 56) (by bv_omega) $$ Hs Sc
  ihave Hs := x14_untop 36 (b := sp - 48) (by bv_omega) $$ Hs Sb
  iapply xld_epiB (E := E) (Φ := Φ) (Gr := Gr) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h43]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hk3 15 (by decide)]; first | exact h15 | (rw [hG0]; exact h15))
    hpr' $$ Hc Hs S3 S5 S12 S13 S14 Hra
  iintro %f' %hret Hs Hra
  iapply K $$ %f' %hret Hs Hra HW HB

set_option maxHeartbeats 8000000 in
/-- The `AT_INT` path at `0x40d6a0`: `CVTSI2SD32 x T1`, then the epilogue. -/
theorem xld_de {Gr : Vector (BitVec 64) 16} {f : Regs} {pm' : Perm} {dq' : DFrac} {sp ra j : Addr} {x : Nat}
    {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d6a0#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h3 : (f .GPR)[3]! = j) (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 x)
    (h15 : (f .GPR)[15]! = Gr[15]!) (hpr' : pm'.r = true) (hx : x < 16)
    (hal : sp.toNat % 16 = 8) (hsl : 344 ≤ sp.toNat) (hl : bs.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d490#64 xldCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 336) 37 -∗
      bytesAt (sp - 40) rwPerm (bytesOf 8 Gr[3]!) -∗ bytesAt (sp - 32) rwPerm (bytesOf 8 Gr[5]!) -∗
      bytesAt (sp - 24) rwPerm (bytesOf 8 Gr[12]!) -∗ bytesAt (sp - 16) rwPerm (bytesOf 8 Gr[13]!) -∗
      bytesAt (sp - 8) rwPerm (bytesOf 8 Gr[14]!) -∗ bytesQ sp dq' pm' (qword ra) -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ slots (sp - 336) 42 -∗ bytesQ sp dq' pm' (qword ra) -∗ xjOs os -∗
        xjBuf j (bs ++ Jit.emitB 0x66 1 0xf6e x false 10 0) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs S3 S5 S12 S13 S14 Hra HW HB K
  generalize hG0 : f .GPR = G0 at *
  ihave ⟨Hs, %qb, Sb⟩ := x14_top 36 (b := sp - 48) (by bv_omega) $$ Hs
  obtain ⟨z0, hz0⟩ : ∃ v : BitVec 64, v = 0#64 := ⟨_, rfl⟩
  xstep Hc with Sb writes (bytesOf 8 z0)
  all_goals try (rw [h4])
  all_goals try (subst hz0; xq)
  have hx5 : gpr32 f 5 = BitVec.ofNat 32 x := by simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5
  xstep Hc
  rw [hx5] at hgpr
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %qc, Sc⟩ := x14_top 35 (b := sp - 56) (by bv_omega) $$ Hs
  obtain ⟨za, hza⟩ : ∃ v : BitVec 64, v = 0xa#64 := ⟨_, rfl⟩
  xstep Hc with Sc writes (bytesOf 8 za)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (subst hza; xq)
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %qd, Sd⟩ := x14_top 34 (b := sp - 64) (by bv_omega) $$ Hs
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40d6c1#64 := ⟨_, rfl⟩
  xstep Hc with Sd writes (bytesOf 8 ra2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (subst hra2; xq)
  have M := x14_emit (E := E) (Φ := Φ) (V := G0) (os := os) (pm := pm) (a := sp - 336) (n := 34) (s := sp - 56)
    (ra := ra2) (wa := za) (wd := z0) (j := j) (bs := bs) (pfx := 0x66) (w := 1)
    (opc := 0xf6e) (reg := x) (mem := false) (rm := 10) (disp := 0) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega)
    (fun i hi => by
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne])
    (by bv_omega) (by omega) (by omega) (by bv_omega) (by bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3])
    (by xrg) (by xrg) (by xrg) (by xrg) (by xrg) (by rw [hza]; decide) (by rw [hz0]; decide)
    (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide) hl
  rw [show sp - 56 - 8 = sp - 64 by bv_omega, show sp - 56 + 8 = sp - 48 by bv_omega] at M
  iapply M $$ HR HΦ Hs Sd Sc Sb HW HB
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs Sc Sb HW HB
  subst hra2
  clear hgpr hcfg hrip M
  unfold xpK at hk3
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc with Sc (v := za)
  all_goals try (rw [h43])
  all_goals try xq
  xstep Hc with Sb (v := z0)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h43])
  all_goals try xq
  ihave Hs := x14_untop 35 (b := sp - 56) (by bv_omega) $$ Hs Sc
  ihave Hs := x14_untop 36 (b := sp - 48) (by bv_omega) $$ Hs Sb
  iapply xld_epiC (E := E) (Φ := Φ) (Gr := Gr) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h43]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hk3 15 (by decide)]; first | exact h15 | (rw [hG0]; exact h15))
    hpr' $$ Hc Hs S3 S5 S12 S13 S14 Hra
  iintro %f' %hret Hs Hra
  iapply K $$ %f' %hret Hs Hra HW HB

end emit

end SafeJIT.X86.Sep
