/-
`gen_binop`: the epilogue (`0x40da0f`, `0x40daff`), the tail call of `jump_to_pc_if`
(`0x40dc2a`), and generic `call` sites of the body.
-/
import SafeJITX86.Jit.XhGenBinopP

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

/-- The final continuation of a body path, with the compiler state `s`. -/
abbrev xgboK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (j p : Addr) (dq : DFrac) (os : OS) (pmp : Addr) (s : Jit.JS) : IP :=
  retK E Φ sp ra dq' pm' Gr (fun _ => iprop(slots (sp - 432) 54 ∗ ptsN j dq rwPerm 8 p ∗ xjOs os ∗
    xjSt j pmp s))

/-- The frame of the body: the saved registers, the pad slot and the return address. -/
def xgboFr (sp : Addr) (Gr : Vector (BitVec 64) 16) (ra : Addr) (dq' : DFrac) (pm' : Perm) : IP :=
  iprop(xgboSv sp Gr ∗ slots (sp - 56) 1 ∗ bytesQ sp dq' pm' (qword ra))

set_option maxHeartbeats 8000000 in
/-- The epilogues: `add rsp, 8; pop rbx; pop rbp; pop r12; pop r13; pop r14; pop r15; ret`. -/
theorem xgbo_end {Gr : Vector (BitVec 64) 16} {f : Regs} {sp ra j p pmp : Addr} {dq dq' : DFrac} {pm' : Perm}
    {os : OS} {s : Jit.JS}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40da0f#64 ∨ f .RIP = 0x40daff#64) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ xgboF sp j p pmp dq os [] s -∗ xgboFr sp Gr ra dq' pm' -∗
      xgboK E Φ sp ra dq' pm' Gr j p dq os pmp s -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, -⟩ := hR
  simp only [List.length_nil, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.sub_zero] at h4
  generalize hG : f .GPR = G0 at *
  unfold xgboF xgboFr xgboSv
  iintro #Hc ⟨Hp, Pj, Hos, HS⟩ ⟨⟨S0, S1, S2, S3, S4, S5⟩, Pd, Hra⟩ K
  rcases hrip with hrip | hrip <;> (
  xstep Hc
  have e0 := hgpr
  generalize hGa : f .GPR = Ga at *
  have g0 : Ga[4]! = sp - 48 := by
    rw [e0]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
  xstep Hc with S5 (v := Gr[3]!)
  all_goals try (rw [g0])
  all_goals try mside
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have g1 : G1[4]! = sp - 40 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g0]; bv_omega
  xstep Hc with S4 (v := Gr[5]!)
  all_goals try (rw [g1])
  all_goals try mside
  have e2 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have g2 : G2[4]! = sp - 32 := by
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g1]; bv_omega
  xstep Hc with S3 (v := Gr[12]!)
  all_goals try (rw [g2])
  all_goals try mside
  have e3 := hgpr
  generalize hG3 : f .GPR = G3 at *
  have g3 : G3[4]! = sp - 24 := by
    rw [e3]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g2]; bv_omega
  xstep Hc with S2 (v := Gr[13]!)
  all_goals try (rw [g3])
  all_goals try mside
  have e4 := hgpr
  generalize hG4 : f .GPR = G4 at *
  have g4 : G4[4]! = sp - 16 := by
    rw [e4]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g3]; bv_omega
  xstep Hc with S1 (v := Gr[14]!)
  all_goals try (rw [g4])
  all_goals try mside
  have e5 := hgpr
  generalize hG5 : f .GPR = G5 at *
  have g5 : G5[4]! = sp - 8 := by
    rw [e5]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g4]; bv_omega
  xstep Hc with S0 (v := Gr[15]!)
  all_goals try (rw [g5])
  all_goals try mside
  have e6 := hgpr
  generalize hG6 : f .GPR = G6 at *
  have g6 : G6[4]! = sp := by
    rw [e6]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g5]; bv_omega
  xstep Hc with Hra (v := ra)
  all_goals try (rw [g6])
  all_goals try exact hdat.load8 hfit
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g6]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rw [hgpr]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e6, e5, e4, e3, e2, e1, e0]
  ihave S0 := ptsN_of_bytes $$ S0
  ihave S0 := slots_of_ptsN $$ S0
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S1 := slots_of_ptsN $$ S1
  ihave S2 := ptsN_of_bytes $$ S2
  ihave S2 := slots_of_ptsN $$ S2
  ihave S3 := ptsN_of_bytes $$ S3
  ihave S3 := slots_of_ptsN $$ S3
  ihave S4 := ptsN_of_bytes $$ S4
  ihave S4 := slots_of_ptsN $$ S4
  ihave S5 := ptsN_of_bytes $$ S5
  ihave S5 := slots_of_ptsN $$ S5
  ihave Hp := (xgbo_pool_nil sp).1 $$ Hp
  ihave S := slots_cat 47 1 (b := sp - 56) (by bv_omega) $$ Hp Pd
  ihave S := slots_cat 48 1 (b := sp - 48) (by bv_omega) $$ S S5
  ihave S := slots_cat 49 1 (b := sp - 40) (by bv_omega) $$ S S4
  ihave S := slots_cat 50 1 (b := sp - 32) (by bv_omega) $$ S S3
  ihave S := slots_cat 51 1 (b := sp - 24) (by bv_omega) $$ S S2
  ihave S := slots_cat 52 1 (b := sp - 16) (by bv_omega) $$ S S1
  ihave S := slots_cat 53 1 (b := sp - 8) (by bv_omega) $$ S S0
  iapply K $$ %f %hret [S Pj Hos HS] Hra
  simp only []
  iframe)

/-- The `call` sites of the body other than `emit`'s, with their targets. -/
def xgboCS : List (BitVec 64 × BitVec 64) :=
  [(0x40d920, 0x40c2d0), (0x40da28, 0x40d490), (0x40da38, 0x40d490), (0x40daaa, 0x40c5f0),
   (0x40db77, 0x40ca50), (0x40db87, 0x40ca50), (0x40dc94, 0x40d700), (0x40e385, 0x40c770),
   (0x40e5ab, 0x40c250),
   (0x40ddb8, 0x40ba50), (0x40de6c, 0x40ba50), (0x40deb9, 0x40ba50), (0x40df5e, 0x40ba50),
   (0x40df94, 0x40ba50), (0x40dfe3, 0x40ba50), (0x40e0d5, 0x40ba50), (0x40e149, 0x40ba50),
   (0x40e1bc, 0x40ba50), (0x40e20f, 0x40ba50), (0x40e282, 0x40ba50), (0x40e2b8, 0x40ba50),
   (0x40e326, 0x40ba50),
   (0x40e039, 0x4061b0), (0x40e6fc, 0x4061b0), (0x40e728, 0x4061b0), (0x40e754, 0x4061b0)]

set_option maxHeartbeats 8000000 in
/-- A `call` from the body: the callee gets `k` slots below the return address. -/
theorem xgbo_cl {f : Regs} {sp j : Addr} {l : List (BitVec 64)} {a t : BitVec 64} (k : Nat)
    (ha : (a, t) ∈ xgboCS) (hR : xgboR sp j l.length f) (hrip : f .RIP = a) (hk : l.length + k + 1 ≤ 47) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ xgboPool sp l -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = t ∧ (f' .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * (l.length + 1)) ∧
          ∀ i, i ≠ 4 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        slots ((f' .GPR)[4]! - BitVec.ofNat 64 (8 * k)) k -∗ bytesQ (f' .GPR)[4]! (.own 1) rwPerm (qword (a + 5#64)) -∗
        (slots ((f' .GPR)[4]! - BitVec.ofNat 64 (8 * k)) k -∗ slots (f' .GPR)[4]! 1 -∗ xgboPool sp l) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hp K
  ihave ⟨Hs, ⟨%w0, H0⟩, Kp⟩ := xgbo_call k hk $$ Hp
  have e1 : sp - 56 - BitVec.ofNat 64 (8 * (l.length + 1 + k)) =
      sp - 56 - BitVec.ofNat 64 (8 * (l.length + 1)) - BitVec.ofNat 64 (8 * k) := by
    apply BitVec.eq_of_toNat_eq; simp; bv_omega
  rw [e1]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = a + 5#64 := ⟨_, rfl⟩
  generalize hR1 : sp - 56 - BitVec.ofNat 64 (8 * (l.length + 1)) = R1
  have e2 : R1 = G0[4]! - 8 := by
    rw [h4, ← hR1]; apply BitVec.eq_of_toNat_eq; simp; bv_omega
  subst e2
  simp only [xgboCS, List.mem_cons, List.mem_nil_iff, _root_.or_false, Prod.mk.injEq] at ha
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
  simp only [BitVec.reduceAdd] at hra1
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = G0[4]! - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  rw [← h4c]
  subst hra1
  simp only [BitVec.reduceAdd]
  iapply K $$ %f %⟨hcfg, hrip, by rw [h4c], fun i hi => by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi)]⟩ Hs H0
  iintro Hs H0
  iapply Kp $$ Hs H0)

set_option maxHeartbeats 8000000 in
/-- The tail call `0x40dc2a`: `pop rbx; …; pop r15; jmp jump_to_pc_if` (`esi = cc`, `edx = t`). -/
theorem xgbo_jt [SafeJIT.Holds xh_jump_to_pc_if_spec.Stmt] {Gr : Vector (BitVec 64) 16} {f : Regs}
    {pm : Perm} {sp ra j p pmp : Addr} {dq dq' : DFrac} {pm' : Perm} {os : OS} {i : Jit.JIn} {s : Jit.JS}
    {c t : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40dc2a#64) (h4 : (f .GPR)[4]! = sp - 48) (h7 : (f .GPR)[7]! = j)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 c) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 t)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hpr' : pm'.r = true)
    (hc : c < 16) (ht : t < s.pcMap.length) (ht' : t < 2 ^ 31)
    (hF : s.fix.length + 1 < 2 ^ 27) (hl : s.buf.length + 1024 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      xgboFr sp Gr ra dq' pm' -∗
      xgboK E Φ sp ra dq' pm' Gr j p dq os pmp (Jit.jexec (Jit.jumpToPcIf (some c) t) i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG0 : f .GPR = G0 at *
  unfold xgboF xgboFr xgboSv
  iintro #Hc #HR #HΦ ⟨Hp, Pj, Hos, HS⟩ ⟨⟨S0, S1, S2, S3, S4, S5⟩, Pd, Hra⟩ K
  xstep Hc with S5 (v := Gr[3]!)
  all_goals try (rw [h4])
  all_goals try mside
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have g1 : G1[4]! = sp - 40 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]; bv_omega
  xstep Hc with S4 (v := Gr[5]!)
  all_goals try (rw [g1])
  all_goals try mside
  have e2 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have g2 : G2[4]! = sp - 32 := by
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g1]; bv_omega
  xstep Hc with S3 (v := Gr[12]!)
  all_goals try (rw [g2])
  all_goals try mside
  have e3 := hgpr
  generalize hG3 : f .GPR = G3 at *
  have g3 : G3[4]! = sp - 24 := by
    rw [e3]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g2]; bv_omega
  xstep Hc with S2 (v := Gr[13]!)
  all_goals try (rw [g3])
  all_goals try mside
  have e4 := hgpr
  generalize hG4 : f .GPR = G4 at *
  have g4 : G4[4]! = sp - 16 := by
    rw [e4]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g3]; bv_omega
  xstep Hc with S1 (v := Gr[14]!)
  all_goals try (rw [g4])
  all_goals try mside
  have e5 := hgpr
  generalize hG5 : f .GPR = G5 at *
  have g5 : G5[4]! = sp - 8 := by
    rw [e5]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g4]; bv_omega
  xstep Hc with S0 (v := Gr[15]!)
  all_goals try (rw [g5])
  all_goals try mside
  have e6 := hgpr
  generalize hG6 : f .GPR = G6 at *
  have g6 : G6[4]! = sp := by
    rw [e6]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g5]; bv_omega
  xstep Hc
  have hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e6, e5, e4, e3, e2, e1]
  have q4 : (f .GPR)[4]! = sp := by rw [hgpr, g6]
  have q7 : (f .GPR)[7]! = j := by
    rw [hgpr, e6, e5, e4, e3, e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  have q6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 c := by
    rw [hgpr, e6, e5, e4, e3, e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
  have q2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 t := by
    rw [hgpr, e6, e5, e4, e3, e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h2]
  ihave S0 := ptsN_of_bytes $$ S0
  ihave S0 := slots_of_ptsN $$ S0
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S1 := slots_of_ptsN $$ S1
  ihave S2 := ptsN_of_bytes $$ S2
  ihave S2 := slots_of_ptsN $$ S2
  ihave S3 := ptsN_of_bytes $$ S3
  ihave S3 := slots_of_ptsN $$ S3
  ihave S4 := ptsN_of_bytes $$ S4
  ihave S4 := slots_of_ptsN $$ S4
  ihave S5 := ptsN_of_bytes $$ S5
  ihave S5 := slots_of_ptsN $$ S5
  ihave Hp := (xgbo_pool_nil sp).1 $$ Hp
  ihave S := slots_cat 47 1 (b := sp - 56) (by bv_omega) $$ Hp Pd
  ihave S := slots_cat 48 1 (b := sp - 48) (by bv_omega) $$ S S5
  ihave S := slots_cat 49 1 (b := sp - 40) (by bv_omega) $$ S S4
  ihave S := slots_cat 50 1 (b := sp - 32) (by bv_omega) $$ S S3
  ihave S := slots_cat 51 1 (b := sp - 24) (by bv_omega) $$ S S2
  ihave S := slots_cat 52 1 (b := sp - 16) (by bv_omega) $$ S S1
  ihave S := slots_cat 53 1 (b := sp - 8) (by bv_omega) $$ S S0
  ihave ⟨Sa, Sb⟩ := (slots_split (b := sp - 256) 22 32 (by bv_omega)).1 $$ S
  have M := xh_jump_to_pc_if_spec (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (f := f) (os := os)
    (pm := pm) (j := j) (pmp := pmp) (i := i) (s := s) (cc := some c) (t := t)
    hcfg hrip hpr' (by rw [q4]; exact hal) (by rw [q4]; omega) q7 q6 q2 (by intro c' h; cases h; exact hc) ht ht' hF hl
  rw [q4] at M
  iapply M $$ HR HΦ Sb Hos HS Hra
  iintro %f' %hret ⟨Sb, Hos, HS⟩ Hra
  ihave S := slots_cat 22 32 (b := sp - 256) (by bv_omega) $$ Sa Sb
  iapply K $$ %f' %(hret.mono hcs) [S Pj Hos HS] Hra
  simp only []
  iframe

end SafeJIT.X86.Sep
