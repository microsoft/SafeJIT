/-
`declare_local.isra.0(fs, name)` (`0x401930`) in the separation logic: append a local to the
locals table of a `FnState`.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.CompLocals
import SafeJIT.X86.Sep.Intf.CompErr
import SafeJIT.X86.Sep.Intf.Strlen
import SafeJIT.X86.Sep.CompOpEffect

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `declare_local.isra.0`, `0x401930`–`0x4019b8`. -/
def dlCode : List Byte :=
  [0x41, 0x55, 0x41, 0x54, 0x55, 0x53, 0x48, 0x89, 0xfb, 0x48, 0x83, 0xec, 0x08, 0x48, 0x63, 0x87,
   0x50, 0x60, 0x00, 0x00, 0x3d, 0x00, 0x04, 0x00, 0x00, 0x74, 0x62, 0x8b, 0xaf, 0x54, 0x60, 0x00,
   0x00, 0x81, 0xfd, 0xff, 0xff, 0x00, 0x00, 0x74, 0x54, 0x4c, 0x8d, 0x24, 0x40, 0x8d, 0x50, 0x01,
   0x48, 0x89, 0xf7, 0x49, 0xc1, 0xe4, 0x03, 0x89, 0x93, 0x50, 0x60, 0x00, 0x00, 0x4e, 0x8d, 0x2c,
   0x23, 0x49, 0x89, 0x75, 0x50, 0xe8, 0x46, 0x94, 0x00, 0x00, 0x8b, 0x93, 0x58, 0x60, 0x00, 0x00,
   0x66, 0x0f, 0x6e, 0xcd, 0x66, 0x0f, 0x6e, 0xc0, 0x89, 0xe8, 0x41, 0x89, 0x55, 0x60, 0x66, 0x0f,
   0x62, 0xc1, 0x8d, 0x55, 0x01, 0x89, 0x93, 0x54, 0x60, 0x00, 0x00, 0x66, 0x42, 0x0f, 0xd6, 0x44,
   0x23, 0x58, 0x48, 0x83, 0xc4, 0x08, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0xc3, 0xbf, 0x48, 0x80,
   0x41, 0x00, 0x31, 0xc0, 0xe8, 0x97, 0xf9, 0xff, 0xff]

variable [G : EngineGS]

theorem dl_code : textCode ⊢ codeAt 0x401930#64 dlCode := textCode_code (by decide +kernel)

theorem xdl_msg : RoHas 0x418048#64 (cMsg "too many locals" ++ [0]) := by decide +kernel

theorem xdl_je {x k : Nat} (hx : x < 2 ^ 31) (hk : k < 2 ^ 31) :
    BitVec.ofBool (BitVec.ofNat 32 x - BitVec.ofNat 32 k == 0) = 1#1 ↔ x = k := by
  have h1 : (BitVec.ofNat 32 x).toNat = x := by simp; omega
  have h2 : (BitVec.ofNat 32 k).toNat = k := by simp; omega
  generalize BitVec.ofNat 32 x = a at h1 ⊢
  generalize BitVec.ofNat 32 k = b at h2 ⊢
  subst h1 h2
  rw [show (a.toNat = b.toNat) ↔ a = b from ⟨BitVec.eq_of_toNat_eq, congrArg _⟩]
  bv_decide

theorem xdl_pack (z0 z1 : BitVec 512) (a b : BitVec 64) :
    BitVec.extractLsb' 0 64 (setXmm (setXmm z0 (BitVec.setWidth 128 (BitVec.setWidth 32 a)))
      (BitVec.extractLsb' 32 32 (BitVec.extractLsb' 0 128 (setXmm z1 (BitVec.setWidth 128 (BitVec.setWidth 32 b)))) ++
        BitVec.extractLsb' 32 32 (BitVec.extractLsb' 0 128 (setXmm z0 (BitVec.setWidth 128 (BitVec.setWidth 32 a)))) ++
        BitVec.extractLsb' 0 32 (BitVec.extractLsb' 0 128 (setXmm z1 (BitVec.setWidth 128 (BitVec.setWidth 32 b)))) ++
        BitVec.extractLsb' 0 32 (BitVec.extractLsb' 0 128 (setXmm z0 (BitVec.setWidth 128 (BitVec.setWidth 32 a)))))) =
      BitVec.setWidth 32 b ++ BitVec.setWidth 32 a := by
  unfold setXmm; bv_decide

theorem xdl_lo (a b : BitVec 32) : BitVec.extractLsb' 0 32 (a ++ b) = b := by bv_decide

theorem xdl_hi (a b : BitVec 32) : BitVec.extractLsb' 32 32 (a ++ b) = a := by bv_decide

theorem xdl_cstr {a : Addr} {p : Perm} {s : List Byte} :
    cstrQ a .discard p s ⊢ ⌜0 ∉ s⌝ ∗ bytesQ a .discard p (s ++ [0]) := .rfl

section main
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
variable {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
/-- `0x4019ad`: "too many locals". -/
theorem xdl_err {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte} {sp : Addr}
    (hcfg : Cfg f) (hrip : f .RIP = 0x4019ad#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hal : sp.toNat % 16 = 8) (hsl : 1848 ≤ sp.toNat) :
    ⊢ codeAt 0x401930#64 dlCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (sp - 1840) 224 -∗
      slots (sp - 48) 1 -∗ rtWorld -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HC #HΦ HV Hs Hs2 HW
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 (sp - 48) w0]
  xstep Hc
  xstep Hc
  have hs48 : (f .GPR)[4]! - 8 = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4019b9#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs48])
  all_goals try (subst hra1; mside)
  have h4c : (f .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs48]
  have h7c : (f .GPR)[7]! = 0x418048#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have M := syntax_error_lit (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hcfg hrip
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) (by rw [h7c]; exact xdl_msg) (by decide) (by decide)
  rw [h4c, show sp - 48 - 1792 = sp - 1840 by bv_omega] at M
  iapply M $$ HC HV Hs HW HΦ

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
spec_holds declare_local_spec := by
  replace hrip : f .RIP = 0x401930#64 := hrip
  have hTC : cCtx pm fa fn ⊢ codeAt 0x401930#64 dlCode := cCtx_rt.trans (rtCtx_text.trans dl_code)
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, Gr[7]! = s := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Gr[6]! = q := ⟨_, rfl⟩
  rw [hsp] at hal hsl ⊢
  rw [hs, hq]
  iintro #HC #HΦ #Hn HV Hs HW Hl Hra K
  ihave #Hc := hTC $$ HC
  unfold lcAt
  icases Hl with ⟨%hok, HA, HF, Hnn, Hns, ⟨%sd, Hsd⟩, #Hnm⟩
  obtain ⟨hlen, hnl, hls⟩ := hok
  ihave ⟨Hs, Hs6⟩ := (slots_split (b := sp - 48) 224 6 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs0, Hs6⟩ := (slots_split (b := sp - 40) 1 5 (by bv_omega)).1 $$ Hs6
  ihave ⟨⟨%w5, S5⟩, Hs6⟩ := slots_succ.1 $$ Hs6
  ihave Hs6 := slots_mv (b := sp - 32) (by bv_omega) $$ Hs6
  ihave ⟨⟨%w4, S4⟩, Hs6⟩ := slots_succ.1 $$ Hs6
  ihave Hs6 := slots_mv (b := sp - 24) (by bv_omega) $$ Hs6
  ihave ⟨⟨%w3, S3⟩, Hs6⟩ := slots_succ.1 $$ Hs6
  ihave Hs6 := slots_mv (b := sp - 16) (by bv_omega) $$ Hs6
  ihave ⟨⟨%w2, S2⟩, Hs6⟩ := slots_succ.1 $$ Hs6
  ihave Hs6 := slots_mv (b := sp - 8) (by bv_omega) $$ Hs6
  ihave ⟨⟨%w1, S1⟩, -⟩ := slots_succ.1 $$ Hs6
  rw [ptsN_eq_bytes 8 (sp - 32) w4, ptsN_eq_bytes 8 (sp - 24) w3, ptsN_eq_bytes 8 (sp - 16) w2,
    ptsN_eq_bytes 8 (sp - 8) w1]
  xstep Hc with S1 writes (bytesOf 8 Gr[13]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  xstep Hc with S2 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 = sp - 16 by bv_omega])
  all_goals try mside
  xstep Hc with S3 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega])
  all_goals try mside
  xstep Hc with S4 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  have g4 : (f .GPR)[4]! = sp - 40 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  have g3 : (f .GPR)[3]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hs]
  have g7 : (f .GPR)[7]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hs]
  have g6 : (f .GPR)[6]! = q := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hq]
  have gr : ∀ i ∈ [14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl <;> simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  rw [ptsN_eq_bytes 4 (s + 24656#64) (BitVec.ofNat 32 ls.length)]
  xstep Hc with Hnn (v := BitVec.ofNat 32 ls.length)
  all_goals try (rw [g7])
  all_goals try pside
  rw [cs_sext_ofNat (by omega)] at hgpr
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 ls.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have hx0' : gpr32 f Functions.RAX = BitVec.ofNat 32 ls.length := hx0
  xstep Hc
  simp only [hx0'] at hzf
  xstep Hc
  have hje := xdl_je (x := ls.length) (k := 1024) (by omega) (by omega)
  by_cases hf1 : ls.length = 1024
  · rw [if_pos (hje.2 hf1)] at hrip
    iapply xdl_err hcfg hrip (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g4]) hal hsl
      $$ Hc HC HΦ HV Hs Hs0 HW
  rw [if_neg (fun h => hf1 (hje.1 h))] at hrip
  rw [ptsN_eq_bytes 4 (s + 24660#64) (BitVec.ofNat 32 nl)]
  xstep Hc with Hns (v := BitVec.ofNat 32 nl)
  all_goals try (rw [g7])
  all_goals try pside
  have hx5 : gpr32 f 5 = BitVec.ofNat 32 nl := by
    simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  simp only [hx5] at hzf
  xstep Hc
  have hje2 := xdl_je (x := nl) (k := 65535) (by omega) (by omega)
  by_cases hf2 : nl = 65535
  · rw [if_pos (hje2.2 hf2)] at hrip
    iapply xdl_err hcfg hrip (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g4]) hal hsl
      $$ Hc HC HΦ HV Hs Hs0 HW
  rw [if_neg (fun h => hf2 (hje2.1 h))] at hrip
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have h3 : (f .GPR)[3]! = s := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g3]
  have h4 : (f .GPR)[4]! = sp - 40 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g4]
  have h7 : (f .GPR)[7]! = q := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, g6]
  have h6 : (f .GPR)[6]! = q := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g6]
  have h5 : (f .GPR)[5]! = BitVec.ofNat 64 nl := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have h12 : (f .GPR)[12]! = BitVec.ofNat 64 (24 * ls.length) := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_self]
    rw [show (3#8 &&& 63#8) = 3#8 from rfl]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]; omega
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 (ls.length + 1) := by
    simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have hr : ∀ i ∈ [14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl <;> simp (disch := decide) only [hgpr, vector_set!_getElem!_ne] <;>
      exact gr _ (by decide)
  clear hgpr gr g3 g4 g6 g7 hx0 hx0' hx5
  generalize hG2 : f .GPR = G2 at *
  obtain ⟨v, hv⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (ls.length + 1) := ⟨_, rfl⟩
  xstep Hc with Hnn writes (bytesOf 4 v)
  all_goals try (rw [h3])
  all_goals try (rw [hx2, hv])
  all_goals try pside
  subst hv
  xstep Hc
  have hlc : G2[3]! + G2[12]! + 80#64 = lcE s ls.length := by
    rw [h3, h12, lcE, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  have h13 : (f .GPR)[13]! = s + BitVec.ofNat 64 (24 * ls.length) := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_self, h3, h12]
  ihave ⟨HE, HF⟩ := (slots_split (a := lcE s ls.length) (b := lcE s (ls.length + 1)) 3 (3 * (1024 - (ls.length + 1)))
    (lcE_succ s _ (by omega))).1 $$ [HF]
  · iapply slots_mvk (k' := 3 + 3 * (1024 - (ls.length + 1))) rfl (by omega) $$ HF
  ihave ⟨⟨%e0, E0⟩, HE⟩ := slots_succ.1 $$ HE
  ihave ⟨⟨%e1, E1⟩, HE⟩ := slots_succ.1 $$ HE
  ihave ⟨⟨%e2, E2⟩, -⟩ := slots_succ.1 $$ HE
  rw [ptsN_eq_bytes 8 (lcE s ls.length) e0]
  xstep Hc with E0 writes (bytesOf 8 q)
  all_goals try (rw [hlc])
  all_goals try (rw [h6])
  all_goals try mside
  have e3 := hgpr
  generalize hG3 : f .GPR = G3 at *
  have k4 : G3[4]! = sp - 40 := by rw [e3]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ Hs0
  rw [ptsN_eq_bytes 8 (sp - 48) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40197a#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [k4, show sp - 40 - 8 = sp - 48 by bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  ihave ⟨%h0n, #Hnb⟩ := xdl_cstr $$ Hn
  ihave #HT := (cCtx_rt.trans rtCtx_text) $$ HC
  have h4c : (f .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, k4]; bv_omega
  have h7c : (f .GPR)[7]! = q := by
    rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  have M := strlen_spec (E := E) (Φ := Φ) (s := name) (ra := ra1) (dq := .discard) (dq' := .own 1)
    (pm := rwPerm) (pm' := rwPerm) hcfg hrip h0n rfl rfl
  rw [h4c, h7c] at M
  iapply M $$ HT Hnb S0
  iintro %f2 %⟨hcfg2, hrip2, hg2⟩ - H0
  subst hra1
  ihave H0 := xoe_slot $$ H0
  have k3 : (f2 .GPR)[3]! = s := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne, hgpr, e3, h3]
  have k4 : (f2 .GPR)[4]! = sp - 40 := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  have k5 : (f2 .GPR)[5]! = BitVec.ofNat 64 nl := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne, hgpr, e3, h5]
  have k12 : (f2 .GPR)[12]! = BitVec.ofNat 64 (24 * ls.length) := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne, hgpr, e3, h12]
  have k13 : (f2 .GPR)[13]! = s + BitVec.ofNat 64 (24 * ls.length) := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne, hgpr, e3, vector_set!_getElem!_self, h3, h12]
  have k0 : (f2 .GPR)[0]! = BitVec.ofNat 64 name.length := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have kr : ∀ i ∈ [14, 15], (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl <;> simp (disch := decide) only [hg2, hgpr, e3, vector_set!_getElem!_ne] <;>
      exact hr _ (by decide)
  clear hg2 hgpr e3 h3 h4 h5 h6 h7 h12 h13 hr h4c h7c M hx2
  generalize hG4 : f2 .GPR = G4 at *
  clear hcfg hrip
  rename_i f0
  rw [ptsN_eq_bytes 4 (s + 24664#64) sd]
  xstep Hc with Hsd (v := sd)
  all_goals try (rw [k3])
  all_goals try pside
  xstep Hc
  xstep Hc
  have hx5' : gpr32 f2 5 = BitVec.ofNat 32 nl := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, k5]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  have hx2 : gpr32 f2 2 = sd := by
    simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have ha2 : G4[13]! + 96#64 = lcE s ls.length + 8 + 8 := by
    rw [k13, lcE]; simp only [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  ihave ⟨E2, E3⟩ := cs_split8 _ _ $$ E2
  rw [ptsN_eq_bytes 4 (lcE s ls.length + 8 + 8) (e2.extractLsb' 0 32)]
  xstep Hc with E2 writes (bytesOf 4 sd)
  all_goals try (rw [ha2])
  all_goals try (rw [hx2])
  all_goals try pside
  xstep Hc
  xstep Hc
  have hx2b : gpr32 f2 2 = BitVec.ofNat 32 (nl + 1) := by
    simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_self, k5]
    apply BitVec.eq_of_toNat_eq; simp
  obtain ⟨v, hv⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (nl + 1) := ⟨_, rfl⟩
  xstep Hc with Hns writes (bytesOf 4 v)
  all_goals try (rw [k3])
  all_goals try (rw [hx2b, hv])
  all_goals try pside
  subst hv
  have ha1 : G4[3]! + G4[12]! + 88#64 = lcE s ls.length + 8 := by
    rw [k3, k12, lcE]; simp only [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  rw [ptsN_eq_bytes 8 (lcE s ls.length + 8) e1]
  xstep Hc with E1 writes (bytesOf 8 (BitVec.setWidth 32 G4[5]! ++ BitVec.setWidth 32 G4[0]!))
  all_goals try (rw [ha1])
  all_goals try (rw [xdl_pack])
  all_goals try mside
  rw [hx5'] at hgpr
  xstep Hc
  xstep Hc with S4 (v := Gr[3]!)
  all_goals try (rw [k4, show sp - 40 + 8#64 = sp - 32 by bv_omega])
  all_goals try mside
  xstep Hc with S3 (v := Gr[5]!)
  all_goals try (rw [k4, show sp - 40 + 8#64 + 8 = sp - 24 by bv_omega])
  all_goals try mside
  xstep Hc with S2 (v := Gr[12]!)
  all_goals try (rw [k4, show sp - 40 + 8#64 + 8 + 8 = sp - 16 by bv_omega])
  all_goals try mside
  xstep Hc with S1 (v := Gr[13]!)
  all_goals try (rw [k4, show sp - 40 + 8#64 + 8 + 8 + 8 = sp - 8 by bv_omega])
  all_goals try mside
  xstep Hc with Hra (v := ra)
  all_goals try (rw [k4, show sp - 40 + 8#64 + 8 + 8 + 8 + 8 = sp by bv_omega])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f2 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, k4]; bv_omega
    · intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      (rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]) <;>
        exact kr _ (by decide)
  have h0f : (f2 .GPR)[0]! = BitVec.ofNat 64 nl := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S1 := slots_of_ptsN $$ S1
  ihave S2 := ptsN_of_bytes $$ S2
  ihave S2 := slots_of_ptsN $$ S2
  ihave S3 := ptsN_of_bytes $$ S3
  ihave S3 := slots_of_ptsN $$ S3
  ihave S4 := ptsN_of_bytes $$ S4
  ihave S4 := slots_of_ptsN $$ S4
  ihave S5 := slots_of_ptsN $$ S5
  ihave Hs := slots_cat 224 1 (by bv_omega) $$ Hs H0
  ihave Hs := slots_cat 225 1 (by bv_omega) $$ Hs S5
  ihave Hs := slots_cat 226 1 (by bv_omega) $$ Hs S4
  ihave Hs := slots_cat 227 1 (by bv_omega) $$ Hs S3
  ihave Hs := slots_cat 228 1 (by bv_omega) $$ Hs S2
  ihave Hs := slots_cat 229 1 (by bv_omega) $$ Hs S1
  ihave E0 := ptsN_of_bytes $$ E0
  ihave E1 := ptsN_of_bytes $$ E1
  ihave ⟨E1, E1'⟩ := cs_split8 _ _ $$ E1
  ihave E2 := ptsN_of_bytes $$ E2
  ihave Hnn := ptsN_of_bytes $$ Hnn
  ihave Hns := ptsN_of_bytes $$ Hns
  ihave Hsd := ptsN_of_bytes $$ Hsd
  iapply K $$ %f2 %hret [-Hra] Hra
  iexists sd
  isplitr
  · ipureintro; exact h0f
  iframe Hs HW HV
  isplitr
  · ipureintro
    refine ⟨by simp; omega, by omega, fun l hl => ?_⟩
    rcases List.mem_append.1 hl with hl | hl
    · have := hls l hl; omega
    · simp at hl; subst hl; exact ⟨by simp, hn⟩
  isplitl [HA E0 E1 E1' E2 E3]
  · iapply (locArr_snoc s _ ls 0).2
    iframe HA
    rw [Nat.zero_add]
    unfold entAt
    iframe E0
    isplitl [E1]
    · iapply ptsN_cong rfl ?_ $$ E1
      rw [xdl_lo, k0]; apply BitVec.eq_of_toNat_eq; simp
    isplitl [E1']
    · iapply ptsN_cong (by bv_omega) ?_ $$ E1'
      rw [xdl_hi, k5]; apply BitVec.eq_of_toNat_eq; simp
    isplitl [E2]
    · iapply ptsN_mv (by bv_omega) $$ E2
    iexists _
    iapply ptsN_mv (by bv_omega) $$ E3
  simp only [List.length_append, List.length_cons, List.length_nil]
  iframe HF Hnn Hns
  isplitl [Hsd]
  · iexists sd; iexact Hsd
  imodintro
  iapply BigSepL.bigSepL_snoc.2
  isplit
  · iexact Hnm
  · iexact Hn

end main

end SafeJIT.X86.Sep
