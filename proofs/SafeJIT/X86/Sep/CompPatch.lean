/-
`add_patch(&v, &n, &cap, at)` (`0x4018c0`) in the separation logic: append a jump site to a
loop's `breaks`/`continues` list, growing it with `xrealloc` when full.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.CompPatch
import SafeJIT.X86.Sep.CompOpEffect

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `add_patch`, `0x4018c0`–`0x40192b`. -/
def apCode : List Byte :=
  [0x41, 0x54, 0x41, 0x89, 0xcc, 0x55, 0x48, 0x89, 0xfd, 0x53, 0x48, 0x89, 0xf3, 0x48, 0x8b, 0x3f,
   0x48, 0x63, 0x36, 0x3b, 0x32, 0x74, 0x11, 0x8d, 0x46, 0x01, 0x89, 0x03, 0x44, 0x89, 0x24, 0xb7,
   0x5b, 0x5d, 0x41, 0x5c, 0xc3, 0x0f, 0x1f, 0x00, 0x85, 0xf6, 0x75, 0x34, 0xb8, 0x20, 0x00, 0x00,
   0x00, 0xbe, 0x08, 0x00, 0x00, 0x00, 0x89, 0x32, 0x48, 0x89, 0xc6, 0xe8, 0xb0, 0x48, 0x00, 0x00,
   0x48, 0x63, 0x33, 0x48, 0x89, 0x45, 0x00, 0x48, 0x89, 0xc7, 0x8d, 0x46, 0x01, 0x89, 0x03, 0x44,
   0x89, 0x24, 0xb7, 0x5b, 0x5d, 0x41, 0x5c, 0xc3, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x01, 0xf6, 0x48, 0x63, 0xc6, 0x48, 0xc1, 0xe0, 0x02, 0xeb, 0xcb]

variable [G : EngineGS]

theorem ap_code : textCode ⊢ codeAt 0x4018c0#64 apCode := textCode_code (by decide +kernel)

theorem xap_snoc (ps : List (BitVec 32)) (v : BitVec 32) :
    intsBytes (ps ++ [v]) = intsBytes ps ++ bytesOf 4 v := by
  simp [intsBytes, List.flatMap_append]

theorem xap_eq {a : Addr} {ps : List (BitVec 32)} : plAt a ps ⊣⊢
    ∃ (p : Addr) (cap : Nat), ⌜ps.length ≤ cap ∧ cap < 2 ^ 30⌝ ∗
      ptsN a (.own 1) rwPerm 8 p ∗ ptsN (a + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ps.length) ∗
      ptsN (a + 12#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ gbuf p (4 * cap) (intsBytes ps) := .rfl

theorem xap_je {x k : Nat} (hx : x < 2 ^ 31) (hk : k < 2 ^ 31) :
    BitVec.ofBool (BitVec.ofNat 32 x - BitVec.ofNat 32 k == 0) = 1#1 ↔ x = k := by
  have h1 : (BitVec.ofNat 32 x).toNat = x := by simp; omega
  have h2 : (BitVec.ofNat 32 k).toNat = k := by simp; omega
  generalize BitVec.ofNat 32 x = a at h1 ⊢
  generalize BitVec.ofNat 32 k = b at h2 ⊢
  subst h1 h2
  rw [show (a.toNat = b.toNat) ↔ a = b from ⟨BitVec.eq_of_toNat_eq, congrArg _⟩]
  bv_decide

section tail
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}

set_option maxHeartbeats 8000000 in
/-- `0x4018d7` / `0x40190a` (`rdi = v`, `rsi = n`, `rbx = &n`): `v[n] = at`, `n++`, restore and return. -/
theorem ap_tail {Gr : Vector (BitVec 64) 16} {f : Regs} {sp q p : Addr} {ps : List (BitVec 32)} {cap : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x4018d7#64 ∨ f .RIP = 0x40190a#64)
    (h4 : (f .GPR)[4]! = sp - 24) (h7 : (f .GPR)[7]! = p)
    (h6 : (f .GPR)[6]! = BitVec.signExtend 64 (BitVec.ofNat 32 ps.length)) (h3 : (f .GPR)[3]! = q + 8#64)
    (h12 : (f .GPR)[12]!.setWidth 32 = Gr[1]!.setWidth 32)
    (hr : ∀ i ∈ [13, 14, 15], (f .GPR)[i]! = Gr[i]!) (hc : ps.length < cap ∧ cap < 2 ^ 30) :
    ⊢ codeAt 0x4018c0#64 apCode -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗
      bytesQ sp dq' pm' (qword ra) -∗ ptsN (q + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ps.length) -∗
      gbuf p (4 * cap) (intsBytes ps) -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ slots (sp - 24) 3 -∗ bytesQ sp dq' pm' (qword ra) -∗
        ptsN (q + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (ps ++ [Gr[1]!.setWidth 32]).length) -∗
        gbuf p (4 * cap) (intsBytes (ps ++ [Gr[1]!.setWidth 32])) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  rw [cs_sext_ofNat (by omega)] at h6
  iintro #Hc S1 S2 S3 Hra HN HB K
  ihave ⟨%w, %⟨ha, hp16⟩, Hw, KB⟩ := gbuf_push 4 (by rw [intsBytes_length]; omega) (by omega) $$ HB
  rw [ptsN_eq_bytes 4 (q + 8#64), ptsN_eq_bytes 4 (p + _)]
  have hpa : p + BitVec.ofNat 64 (intsBytes ps).length = G0[7]! + G0[6]! <<< 2#2 := by
    rw [h7, h6, intsBytes_length]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [hpa, ptsN_eq_bytes 8 (sp - 16), ptsN_eq_bytes 8 (sp - 8), ptsN_eq_bytes 8 (sp - 24)]
  rcases hrip with hrip | hrip
  all_goals
    xstep Hc
    have hx : gpr32 f 0 = BitVec.ofNat 32 (ps.length + 1) := by
      simp only [gpr32, hgpr, h6]; apply BitVec.eq_of_toNat_eq; simp
    obtain ⟨v, hv⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (ps.length + 1) := ⟨_, rfl⟩
    xstep Hc with HN writes (bytesOf 4 v)
    all_goals try (rw [h3])
    all_goals try (rw [hx, hv])
    all_goals try pside
    subst hv
    have e1 := hgpr
    obtain ⟨v, hv⟩ : ∃ v : BitVec 32, v = Gr[1]!.setWidth 32 := ⟨_, rfl⟩
    xstep Hc with Hw writes (bytesOf 4 v)
    all_goals try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne])
    all_goals try (simp only [gpr32, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h12, hv])
    all_goals try pside
    subst hv
    have e2 := hgpr
    xstep Hc with S1 (v := Gr[3]!)
    all_goals try (rw [h4])
    all_goals try mside
    xstep Hc with S2 (v := Gr[5]!)
    all_goals try (rw [h4, show sp - 24 + 8 = sp - 16 by bv_omega])
    all_goals try mside
    xstep Hc with S3 (v := Gr[12]!)
    all_goals try (rw [h4, show sp - 24 + 8 + 8 = sp - 8 by bv_omega])
    all_goals try mside
    xstep Hc with Hra (v := ra)
    all_goals try (rw [h4, show sp - 24 + 8 + 8 + 8 = sp by bv_omega])
    all_goals try (exact hdat.load8 hfit)
    all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
    have hret : XRet Gr sp ra f := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
      · intro i hi
        rw [hgpr]
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
          exact hr _ (by decide)
    ihave S1 := ptsN_of_bytes $$ S1
    ihave S1 := slots_of_ptsN $$ S1
    ihave S2 := ptsN_of_bytes $$ S2
    ihave S2 := slots_of_ptsN $$ S2
    ihave S3 := ptsN_of_bytes $$ S3
    ihave S3 := slots_of_ptsN $$ S3
    ihave S1 := slots_cat 1 1 (by bv_omega) $$ S1 S2
    ihave S1 := slots_cat 2 1 (by bv_omega) $$ S1 S3
    ihave Hw := ptsN_of_bytes $$ Hw
    ihave HB := KB $$ Hw
    ihave HN := ptsN_of_bytes $$ HN
    rw [xap_snoc]
    iapply K $$ %f %hret S1 Hra [HN] HB
    simp only [List.length_append, List.length_cons, List.length_nil]
    iexact HN

end tail

section grow
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_gbuf.Stmt]
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}

set_option maxHeartbeats 8000000 in
/-- `0x4018f6` (`esi = c'`, `rax = 4 c'`): store the new capacity, `xrealloc` the list, store the
new pointer and continue with `ap_tail`. -/
theorem ap_grow {Gr : Vector (BitVec 64) 16} {f : Regs} {sp a p : Addr} {pm : Perm} {ps : List (BitVec 32)}
    {cap c' : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x4018f6#64)
    (h4 : (f .GPR)[4]! = sp - 24) (h7 : (f .GPR)[7]! = p) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 c')
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 (4 * c')) (h2 : (f .GPR)[2]! = a + 12#64)
    (h3 : (f .GPR)[3]! = a + 8#64) (h5 : (f .GPR)[5]! = a)
    (h12 : (f .GPR)[12]!.setWidth 32 = Gr[1]!.setWidth 32)
    (hr : ∀ i ∈ [13, 14, 15], (f .GPR)[i]! = Gr[i]!) (hc : ps.length = cap ∧ ps.length < c' ∧ c' < 2 ^ 30) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x4018c0#64 apCode -∗ slots (sp - 176) 19 -∗ rtWorld -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗
      bytesQ sp dq' pm' (qword ra) -∗ ptsN a (.own 1) rwPerm 8 p -∗
      ptsN (a + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ps.length) -∗
      ptsN (a + 12#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf p (4 * cap) (intsBytes ps) -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ slots (sp - 176) 22 -∗ rtWorld -∗
        plAt a (ps ++ [Gr[1]!.setWidth 32]) -∗ bytesQ sp dq' pm' (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HR #HΦ #Hc Hs HW S1 S2 S3 Hra HV HN HC HB K
  ihave ⟨Hs, Hs2⟩ := (slots_split (b := sp - 32) 18 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 (sp - 32) w0, ptsN_eq_bytes 4 (a + 12#64)]
  obtain ⟨v, hv⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 c' := ⟨_, rfl⟩
  have hx : gpr32 f 6 = v := by simp only [gpr32, hG, h6, hv]
  xstep Hc with HC writes (bytesOf 4 v)
  all_goals try (rw [h2])
  all_goals try (rw [hx])
  all_goals try pside
  subst hv
  xstep Hc
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x401900#64 := ⟨_, rfl⟩
  have hs32 : G1[4]! - 8 = sp - 32 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs32])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
  have h7c : (f .GPR)[7]! = p := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 (4 * c') := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h0]
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xrealloc_gbuf (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (cap := 4 * cap) (n := 4 * c') (bs := intsBytes ps) hcfg hrip rfl h6c
    (by rw [intsBytes_length]; omega) (by omega) (by omega)
  rw [h4c, h7c, show sp - 32 - 144 = sp - 176 by bv_omega] at M
  iapply M $$ HR HΦ Hs HW HB S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, HW, HB⟩ H0
  subst hra1
  ihave H0 := xoe_slot $$ H0
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have h3' : (f2 .GPR)[3]! = a + 8#64 := by rw [hk2' 3 (by decide), h3]
  have h5' : (f2 .GPR)[5]! = a := by rw [hk2' 5 (by decide), h5]
  have h4' : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; bv_omega
  clear hk2 hk1 h6c h7c h4c hs32 e1 hcfg hrip h42 M
  generalize hp' : (f2 .GPR)[0]! = p' at *
  generalize hG2 : f2 .GPR = G2 at *
  rw [ptsN_eq_bytes 4 (a + 8#64), ptsN_eq_bytes 8 a]
  xstep Hc with HN (v := BitVec.ofNat 32 ps.length)
  all_goals try (rw [h3'])
  all_goals try pside
  have e3 := hgpr
  obtain ⟨v, hv⟩ : ∃ v : BitVec 64, v = p' := ⟨_, rfl⟩
  xstep Hc with HV writes (bytesOf 8 v)
  all_goals try (simp only [h5', BitVec.add_zero])
  all_goals try (simp only [hp', hv])
  all_goals try mside
  subst hv
  have e4 := hgpr
  xstep Hc
  ihave HN := ptsN_of_bytes $$ HN
  iapply ap_tail (q := a) (p := v) (cap := c') hpr' hcfg (.inr hrip) ?_ ?_ ?_ ?_ ?_ ?_ ⟨by omega, hc.2.2⟩ $$
    Hc S1 S2 S3 Hra HN HB
  rotate_left 1
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
    h4', hp', h3'])
  · rw [hk2' 12 (by decide)]; exact h12
  · intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne] <;>
      rw [hk2' _ (by decide)] <;> exact hr _ (by decide)
  iintro %f' %hret S HRa HN HB
  ihave Hs := slots_cat 18 1 (by bv_omega) $$ Hs H0
  ihave Hs := slots_cat 19 3 (by bv_omega) $$ Hs S
  ihave HV := ptsN_of_bytes $$ HV
  ihave HC := ptsN_of_bytes $$ HC
  iapply K $$ %f' %hret Hs HW [HV HN HC HB] HRa
  iapply xap_eq.2
  iexists v, c'
  isplitr; · ipureintro; simp; omega
  iframe


set_option maxHeartbeats 8000000 in
spec_holds add_patch_spec := by
  replace hrip : f .RIP = 0x4018c0#64 := hrip
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, Gr[7]! = a := ⟨_, rfl⟩
  rw [hsp, ha]
  rw [ha] at h6 h2
  iintro #HR #HΦ Hs HW HP Hra K
  ihave #Hc := (rtCtx_text.trans ap_code) $$ HR
  ihave ⟨%p, %cap, %hc, HV, HN, HC, HB⟩ := xap_eq.1 $$ HP
  ihave ⟨Hs, Hs2⟩ := (slots_split (b := sp - 24) 19 3 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, S1⟩, Hs2⟩ := slots_succ.1 $$ Hs2
  ihave Hs2 := slots_mv (b := sp - 16) (by bv_omega) $$ Hs2
  ihave ⟨⟨%w2, S2⟩, Hs2⟩ := slots_succ.1 $$ Hs2
  ihave Hs2 := slots_mv (b := sp - 8) (by bv_omega) $$ Hs2
  ihave ⟨⟨%w3, S3⟩, -⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 (sp - 24) w1, ptsN_eq_bytes 8 (sp - 16) w2, ptsN_eq_bytes 8 (sp - 8) w3]
  rw [ptsN_eq_bytes 8 a p, ptsN_eq_bytes 4 (a + 8#64), ptsN_eq_bytes 4 (a + 12#64)]
  xstep Hc with S3 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [hsp])
  all_goals try mside
  have e0 := hgpr
  xstep Hc
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have h1a : G1[4]! - 8 = sp - 16 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have g5 : G1[5]! = Gr[5]! := by rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]
  xstep Hc with S2 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [h1a])
  all_goals try (rw [g5])
  all_goals try mside
  xstep Hc
  have e2 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have h2a : G2[4]! - 8 = sp - 24 := by
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h1a]; bv_omega
  have g3 : G2[3]! = Gr[3]! := by rw [e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]
  xstep Hc with S1 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [h2a])
  all_goals try (rw [g3])
  all_goals try mside
  xstep Hc
  have e3 := hgpr
  generalize hG3 : f .GPR = G3 at *
  have h37 : G3[7]! = a := by
    rw [e3]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, ha]
  xstep Hc with HV (v := p)
  all_goals try (rw [h37])
  all_goals try mside
  have e4 := hgpr
  generalize hG4 : f .GPR = G4 at *
  have k4 : G4[4]! = sp - 24 := by
    rw [e4, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h2a]
  have k7 : G4[7]! = p := by rw [e4]; simp (disch := decide) only [vector_set!_getElem!_self]
  have k3 : G4[3]! = a + 8#64 := by
    rw [e4, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
  have k5 : G4[5]! = a := by
    rw [e4, e3, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, ha]
  have k2 : G4[2]! = a + 12#64 := by
    rw [e4, e3, e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h2]
  have k12 : G4[12]!.setWidth 32 = Gr[1]!.setWidth 32 := by
    rw [e4, e3, e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, gpr32, e0]
    apply BitVec.eq_of_toNat_eq; simp
  have kr : ∀ i ∈ [13, 14, 15], G4[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [e4, e3, e2, e1]
    rcases hi with rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  have k6 : G4[6]! = a + 8#64 := by
    rw [e4, e3, e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
  clear e0 e1 e2 e3 e4 h1a h2a g5 g3 h37
  xstep Hc with HN (v := BitVec.ofNat 32 ps.length)
  all_goals try (rw [k6])
  all_goals try pside
  have e5 := hgpr
  have hx6 : gpr32 f 6 = BitVec.ofNat 32 ps.length := by
    simp only [gpr32, e5]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with HC (v := BitVec.ofNat 32 cap)
  all_goals try (rw [k2])
  all_goals try pside
  simp only [hx6] at hzf
  xstep Hc
  have Kg : ∀ c' : Nat, ps.length = cap → ps.length < c' → c' < 2 ^ 30 → ∀ f' : Regs, Cfg f' →
      f' .RIP = 0x4018f6#64 → (f' .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 c' →
      (f' .GPR)[0]! = BitVec.ofNat 64 (4 * c') → (∀ i ∈ [2, 3, 4, 5, 7, 12, 13, 14, 15], (f' .GPR)[i]! = G4[i]!) →
      ⊢ (□ rtCtx pm -∗ □ Φ 1 -∗ rtWorld -∗ slots (sp - 176) 19 -∗
        ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗
        ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗
        bytesQ sp dq' pm' (qword ra) -∗ ptsN a (.own 1) rwPerm 8 p -∗
        ptsN (a + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ps.length) -∗
        ptsN (a + 12#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf p (4 * cap) (intsBytes ps) -∗
        retK E Φ sp ra dq' pm' Gr (fun _ => iprop(
          slots (sp - 176) 22 ∗ rtWorld ∗ plAt a (ps ++ [Gr[1]!.setWidth 32]))) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) := by
    intro c' hl hl' hc' f' hcfg' hrip' h6' h0' hk'
    iintro #HR #HΦ HW Hs S1 S2 S3 Hra HV HN HC HB K
    ihave #Hc := (rtCtx_text.trans ap_code) $$ HR
    iapply ap_grow (a := a) (p := p) (pm := pm) (cap := cap) (c' := c') hpr' hcfg' hrip'
      (by rw [hk' 4 (by decide), k4]) (by rw [hk' 7 (by decide), k7]) h6' h0'
      (by rw [hk' 2 (by decide), k2]) (by rw [hk' 3 (by decide), k3]) (by rw [hk' 5 (by decide), k5])
      (by rw [hk' 12 (by decide), k12])
      (by intro i hi; rw [hk' i (by simp at hi ⊢; omega), kr i hi]) ⟨hl, hl', hc'⟩ $$
      HR HΦ Hc Hs HW S1 S2 S3 Hra HV HN HC HB
    iintro %f2 %hret Hs HW HP Hra
    iapply K $$ %f2 %hret [Hs HW HP] Hra
    simp only []
    iframe
  have hzf' := xap_je (x := ps.length) (k := cap) (by omega) (by omega)
  by_cases hlc : ps.length = cap
  · rw [if_pos (hzf'.2 hlc)] at hrip
    have hz6 : gpr32 f 6 = BitVec.ofNat 32 ps.length := by
      simp only [gpr32, hgpr]
      rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
    have e6 := hgpr
    xstep Hc
    xstep Hc
    simp only [hz6] at hrip
    ihave S1 := ptsN_of_bytes $$ S1
    ihave S2 := ptsN_of_bytes $$ S2
    ihave S3 := ptsN_of_bytes $$ S3
    ihave HN := ptsN_of_bytes $$ HN
    ihave HV := ptsN_of_bytes $$ HV
    ihave HC := ptsN_of_bytes $$ HC
    have hz0 : (BitVec.ofBool (BitVec.ofNat 32 ps.length == 0) = 0#1) ↔ ps.length ≠ 0 := by
      constructor
      · intro h e; rw [e] at h; exact absurd h (by decide)
      · intro h; have : BitVec.ofNat 32 ps.length ≠ 0#32 := by
          intro e; apply h; have := congrArg BitVec.toNat e; simp at this; omega
        have e : (BitVec.ofNat 32 ps.length == 0) = false := by simpa using this
        rw [e]; rfl
    have a6 : gpr32 f 6 = BitVec.ofNat 32 ps.length := by
      simp only [gpr32, hgpr]
      rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
    by_cases h0 : ps.length = 0
    · rw [if_neg (by rw [hz0]; exact fun h => h h0)] at hrip
      xstep Hc
      xstep Hc
      iapply Kg 8 hlc (by omega) (by omega) f hcfg hrip
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_self]; rfl)
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_self, vector_set!_getElem!_ne])
        (by
          intro i hi
          simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
          rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
            simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]) $$
        HR HΦ HW Hs S1 S2 S3 Hra HV HN HC HB K
    · rw [if_pos (hz0.2 h0)] at hrip
      xstep Hc
      rw [a6] at hgpr
      have b6 : gpr32 f 6 = BitVec.ofNat 32 (2*ps.length) := by
        simp only [gpr32, hgpr]
        apply BitVec.eq_of_toNat_eq; simp; omega
      xstep Hc
      rw [b6] at hgpr
      xstep Hc
      xstep Hc
      iapply Kg (2 * ps.length) hlc (by omega) (by omega) f hcfg hrip
        (by
          simp (disch := decide) only [hgpr, vector_set!_getElem!_self, vector_set!_getElem!_ne]
          apply BitVec.eq_of_toNat_eq; simp; omega)
        (by
          simp (disch := decide) only [hgpr, vector_set!_getElem!_self]
          rw [cs_sext_ofNat (by omega)]
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
        (by
          intro i hi
          simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
          rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
            simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]) $$
        HR HΦ HW Hs S1 S2 S3 Hra HV HN HC HB K
  · rw [if_neg (fun h => hlc (hzf'.1 h))] at hrip
    ihave S1 := ptsN_of_bytes $$ S1
    ihave S2 := ptsN_of_bytes $$ S2
    ihave S3 := ptsN_of_bytes $$ S3
    ihave HN := ptsN_of_bytes $$ HN
    ihave HV := ptsN_of_bytes $$ HV
    ihave HC := ptsN_of_bytes $$ HC
    have kr' : ∀ i ∈ [13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
      intro i hi
      rw [hgpr]
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne] <;>
        exact kr _ (by decide)
    iapply ap_tail (q := a) (p := p) (ps := ps) (cap := cap) hpr' hcfg (.inl hrip)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, k4])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, k7])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, k3])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, k12]) kr'
      ⟨by omega, hc.2⟩ $$ Hc S1 S2 S3 Hra HN HB
    iintro %f' %hret S HRa HN HB
    ihave Hs := slots_cat 19 3 (by bv_omega) $$ Hs S
    iapply K $$ %f' %hret [Hs HW HV HN HC HB] HRa
    simp only []
    iframe
    iapply xap_eq.2
    iexists p, cap
    isplitr; · ipureintro; simp; omega
    iframe

end grow

end SafeJIT.X86.Sep
