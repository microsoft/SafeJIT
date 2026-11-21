import SafeJITX86.Jit.XG.Arr
import SafeJITX86.Jit.XG.LeafBase
import SafeJITX86.Jit.XG.PutBuf
import SafeJITX86.Jit.Intf.XGenLeaf
import SafeJITX86.Jit.Intf.Helpers
import SafeJITX86.Sep.StepTac
import SafeJITX86.Sep.LeafPtsN
import SafeJITX86.Sep.CompState

/-! `jump_to_pc_if` (`0x40be40`, `src/x86_64/jit.c`): proof of `jump_to_pc_if_spec`. After
`note_jump`, a branch straight to the loop head (`patch_to`) if the loop's facts hold, else a
fixup. The fixup path (`0x40bef8`) is ported from the proof for the old binary. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `jump_to_pc_if`, `0x40be40`–`0x40bf6b`. -/
def xgjpCode : List Byte :=
  [0x41, 0x55, 0x41, 0x54, 0x41, 0x89, 0xf4, 0x89, 0xd6, 0x55, 0x89, 0xd5, 0x53, 0x48, 0x89, 0xfb,
   0x48, 0x83, 0xec, 0x08, 0xe8, 0xe7, 0xfa, 0xff, 0xff, 0x48, 0x8b, 0x93, 0x70, 0x01, 0x00, 0x00,
   0x48, 0x63, 0xc5, 0x44, 0x8b, 0x2c, 0x82, 0x45, 0x85, 0xed, 0x0f, 0x88, 0x88, 0x00, 0x00, 0x00,
   0x48, 0x8b, 0x93, 0x60, 0x01, 0x00, 0x00, 0xbe, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x3c, 0xc2,
   0x48, 0x8b, 0x03, 0x8b, 0x40, 0x14, 0x39, 0xf0, 0x0f, 0x4e, 0xf0, 0x85, 0xc0, 0x7e, 0x32, 0x31,
   0xd2, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0x8d, 0x0c, 0x95, 0x00, 0x00, 0x00, 0x00, 0x48,
   0x89, 0xf8, 0x48, 0xd3, 0xe8, 0x83, 0xe0, 0x0f, 0x74, 0x0f, 0x48, 0x8b, 0x8b, 0x50, 0x01, 0x00,
   0x00, 0x0f, 0xb6, 0x0c, 0x11, 0x39, 0xc8, 0x75, 0x3f, 0x48, 0x83, 0xc2, 0x01, 0x39, 0xd6, 0x7f,
   0xd7, 0x44, 0x89, 0xe6, 0x48, 0x89, 0xdf, 0xe8, 0xa4, 0xfd, 0xff, 0xff, 0x31, 0xc9, 0x8d, 0x50,
   0x04, 0x48, 0x98, 0x41, 0x29, 0xd5, 0x48, 0x8b, 0x53, 0x08, 0x44, 0x89, 0xee, 0xd3, 0xee, 0x83,
   0xc1, 0x08, 0x40, 0x88, 0x34, 0x02, 0x48, 0x83, 0xc0, 0x01, 0x83, 0xf9, 0x20, 0x75, 0xe7, 0xeb,
   0x39, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0x48, 0x63, 0x53, 0x28, 0x48, 0x8b, 0x7b, 0x20,
   0x3b, 0x53, 0x2c, 0x74, 0x33, 0x4c, 0x8d, 0x2c, 0xd7, 0x44, 0x89, 0xe6, 0x48, 0x89, 0xdf, 0xe8,
   0x5c, 0xfd, 0xff, 0xff, 0x48, 0x8b, 0x53, 0x20, 0x41, 0x89, 0x45, 0x00, 0x48, 0x63, 0x43, 0x28,
   0x8d, 0x48, 0x01, 0x89, 0x4b, 0x28, 0x89, 0x6c, 0xc2, 0x04, 0x48, 0x83, 0xc4, 0x08, 0x5b, 0x5d,
   0x41, 0x5c, 0x41, 0x5d, 0xc3, 0x0f, 0x1f, 0x00, 0x85, 0xd2, 0x75, 0x24, 0xbe, 0x00, 0x02, 0x00,
   0x00, 0xba, 0x40, 0x00, 0x00, 0x00, 0x89, 0x53, 0x2c, 0xe8, 0x62, 0xa2, 0xff, 0xff, 0x48, 0x63,
   0x53, 0x28, 0x48, 0x89, 0x43, 0x20, 0x48, 0x89, 0xc7, 0xeb, 0xaa, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x01, 0xd2, 0x48, 0x63, 0xf2, 0x48, 0xc1, 0xe6, 0x03, 0xeb, 0xdb]

variable [G : EngineGS] {E : CoPset} {Φ : Byte → IP}

theorem xgjp_code : textCode ⊢ codeAt 0x40be40#64 xgjpCode := textCode_code (by decide +kernel)

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

theorem xgjp_fixW (F : List (Nat × Nat)) (a t : Nat) :
    xjI32 (xjFixW (F ++ [(a, t)])) = xjI32 (xjFixW F) ++ bytesOf 4 (BitVec.ofNat 32 a) ++
      bytesOf 4 (BitVec.ofNat 32 t) := by
  simp [xjFixW, xjI32, List.flatMap_append]

theorem xgjp_fixW_len (F : List (Nat × Nat)) : (xjI32 (xjFixW F)).length = 8 * F.length := by
  induction F with
  | nil => rfl
  | cons x F ih => simp_all [xjFixW, xjI32]; omega



set_option maxHeartbeats 8000000 in
theorem xgjp_tail {G0 : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp j fp : Addr} {os : OS}
    {bs : List Byte} {F : List (Nat × Nat)} {cap : Nat} {cc : Option Nat} {t : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bf05#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hal : sp.toNat % 16 = 8) (hsl : 264 ≤ sp.toNat)
    (h3 : (f .GPR)[3]! = j) (h7 : (f .GPR)[7]! = fp) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 F.length)
    (h12 : (f .GPR)[12]!.setWidth 32 = match cc with | none => 0xffffffff#32 | some c => BitVec.ofNat 32 c)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 t)
    (h14 : (f .GPR)[14]! = G0[14]!) (h15 : (f .GPR)[15]! = G0[15]!)
    (hcc : ∀ c, cc = some c → c < 16) (hF : F.length < cap) (hcap : cap < 2 ^ 28)
    (hl : bs.length + 128 < 2 ^ 29) :
    ⊢ codeAt 0x40be40#64 xgjpCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 240) 24 -∗ slots (sp - 48) 1 -∗
      xjOs os -∗ xjBuf j bs -∗
      ptsN (j + 32#64) (.own 1) rwPerm 8 fp -∗ ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 F.length) -∗
      ptsN (j + 44#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf fp (8 * cap) (xjI32 (xjFixW F)) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40bf2a#64 ∧ (f' .GPR)[4]! = sp - 40 ∧ (f' .GPR)[14]! = G0[14]! ∧
          (f' .GPR)[15]! = G0[15]!⌝ -∗
        slots (sp - 240) 24 -∗ slots (sp - 48) 1 -∗ xjOs os -∗ xjBuf j (bs ++ Jit.branchFwdB cc) -∗
        ptsN (j + 32#64) (.own 1) rwPerm 8 fp -∗
        ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (F.length + 1)) -∗
        ptsN (j + 44#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗
        gbuf fp (8 * cap) (xjI32 (xjFixW (F ++ [((bs ++ Jit.branchFwdB cc).length - 4, t)]))) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Hc #HR #HΦ Hs S48 Hos HB Fp Fn Fc Fb K
  rw [ptsN_eq_bytes 8 (j + 32#64) fp, ptsN_eq_bytes 4 (j + 40#64) (BitVec.ofNat 32 F.length)]
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ S48
  rw [ptsN_eq_bytes 8 (sp - 48) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40bf14#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [show G1[4]! - 8 = sp - 48 by rw [h4]; bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]; bv_omega
  have h7c : (f .GPR)[7]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h3]
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.setWidth 32 G1[12]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, gpr32, e1]
    generalize G1[12]! = x; bv_decide
  have hk1 : ∀ i ∈ [3, 5, 14, 15], (f .GPR)[i]! = G1[i]! := fun i hi => by
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  have h13 : (f .GPR)[13]! = fp + BitVec.ofNat 64 (8 * F.length) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h7, h2]
    have : F.length < 2 ^ 28 := by omega
    congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  clear e1 e2 e3
  have M := branch_fwd_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (os := os) (pm := pm)
    (j := j) (bs := bs) (cc := cc) hcfg hrip rfl (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega)
    h7c (h6c.trans h12) hcc (by omega)
  rw [h4c, show sp - 48 - 192 = sp - 240 by bv_omega] at M
  iapply M $$ HR HΦ Hs Hos HB H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%hax, Hs, Hos, HB⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  clear M hgpr hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  have h32 : G2[3]! = j := by rw [hk2 3 (by decide), hk1 3 (by simp)]; exact h3
  have h132 : G2[13]! = fp + BitVec.ofNat 64 (8 * F.length) := by rw [hk2 13 (by decide)]; exact h13
  have h52 : G2[5]!.setWidth 32 = BitVec.ofNat 32 t := by rw [hk2 5 (by decide), hk1 5 (by simp)]; exact h5
  have h142 : G2[14]! = G0[14]! := by rw [hk2 14 (by decide), hk1 14 (by simp)]; exact h14
  have h152 : G2[15]! = G0[15]! := by rw [hk2 15 (by decide), hk1 15 (by simp)]; exact h15
  have h42' : G2[4]! = sp - 40 := by rw [h42]; bv_omega
  clear hk2 hk1 h13 h4c h7c h6c
  xstep Hc with Fp (v := fp)
  all_goals try (rw [h32])
  all_goals try pside
  have hFl := xgjp_fixW_len F
  ihave ⟨%w1, %⟨hp1, hp2⟩, Hw1, Kb1⟩ := gbuf_push (p := fp) 4 (by omega) (by omega) $$ Fb
  rw [hFl, ptsN_eq_bytes 4 (fp + BitVec.ofNat 64 (8 * F.length)) w1]
  obtain ⟨a32, ha32⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 ((bs ++ Jit.branchFwdB cc).length - 4) := ⟨_, rfl⟩
  have hx : gpr32 f 0 = a32 := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hax, ha32]
  have h13f : (f .GPR)[13]! = fp + BitVec.ofNat 64 (8 * F.length) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h132
  xstep Hc with Hw1 writes (bytesOf 4 a32)
  all_goals try (rw [h13f])
  all_goals try (rw [h132, BitVec.add_zero])
  all_goals try (rw [hx])
  all_goals try pside
  ihave Hw1 := ptsN_of_bytes $$ Hw1
  ihave Fb := Kb1 $$ Hw1
  have e5 := hgpr
  generalize hG3 : f .GPR = G3 at *
  have q3 : G3[3]! = j := by rw [e5]; simp (disch := decide) only [vector_set!_getElem!_ne, h32]
  have q2 : G3[2]! = fp := by rw [e5]; simp (disch := decide) only [vector_set!_getElem!_self]
  have q4 : G3[4]! = sp - 40 := by rw [e5]; simp (disch := decide) only [vector_set!_getElem!_ne, h42']
  have q5 : G3[5]!.setWidth 32 = BitVec.ofNat 32 t := by
    rw [e5]; simp (disch := decide) only [vector_set!_getElem!_ne, h52]
  have q14 : G3[14]! = G0[14]! := by rw [e5]; simp (disch := decide) only [vector_set!_getElem!_ne, h142]
  have q15 : G3[15]! = G0[15]! := by rw [e5]; simp (disch := decide) only [vector_set!_getElem!_ne, h152]
  clear e5
  xstep Hc with Fn (v := BitVec.ofNat 32 F.length)
  all_goals try (rw [q3])
  all_goals try pside
  xstep Hc
  have hsx := cs_sext_ofNat (a := F.length) (by omega)
  have hx2 : gpr32 f 1 = BitVec.ofNat 32 (F.length + 1) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsx]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Fn writes (bytesOf 4 (BitVec.ofNat 32 (F.length + 1)))
  all_goals try (rw [q3])
  all_goals try (rw [hx2])
  all_goals try pside
  ihave ⟨%w2, %⟨hp3, hp4⟩, Hw2, Kb2⟩ := gbuf_push (p := fp) 4 (by simp; omega) (by omega) $$ Fb
  have hl2 : (xjI32 (xjFixW F) ++ bytesOf 4 a32).length = 8 * F.length + 4 := by simp [hFl]
  rw [hl2, ptsN_eq_bytes 4 (fp + BitVec.ofNat 64 (8 * F.length + 4)) w2]
  have hadr : G3[2]! + BitVec.signExtend 64 (BitVec.ofNat 32 F.length) <<< 3#2 + 4#64 =
      fp + BitVec.ofNat 64 (8 * F.length + 4) := by
    rw [q2, hsx]
    have : F.length < 2 ^ 28 := by omega
    apply BitVec.eq_of_toNat_eq; simp [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hx3 : gpr32 f 5 = BitVec.ofNat 32 t := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q5
  xstep Hc with Hw2 writes (bytesOf 4 (BitVec.ofNat 32 t))
  all_goals try (rw [hadr])
  all_goals try (rw [hx3])
  all_goals try pside
  ihave Hw2 := ptsN_of_bytes $$ Hw2
  ihave Fb := Kb2 $$ Hw2
  ihave Fn := ptsN_of_bytes $$ Fn
  rw [xgjp_fixW]
  subst ha32
  iapply K $$ %f %⟨hcfg, hrip, by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q4],
    by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q14],
    by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q15]⟩ Hs H0 Hos HB Fp Fn Fc Fb

def xgjpCap (n : Nat) : Nat := if n = 0 then 64 else 2 * n


set_option maxHeartbeats 8000000 in
theorem xgjp_g2 {f : Regs} {pm : Perm} {sp j fp : Addr} {os : OS} {F : List (Nat × Nat)} {c cap0 : Nat}
    {wc : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bf46#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h3 : (f .GPR)[3]! = j) (h7 : (f .GPR)[7]! = fp) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 c)
    (h6 : (f .GPR)[6]! = BitVec.ofNat 64 (8 * c)) (hc : F.length ≤ c) (hc0 : 0 < c) (hc1 : c < 2 ^ 28) :
    ⊢ codeAt 0x40be40#64 xgjpCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 192) 18 -∗ slots (sp - 48) 1 -∗
      xjOs os -∗
      ptsN (j + 32#64) (.own 1) rwPerm 8 fp -∗ ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 F.length) -∗
      ptsN (j + 44#64) (.own 1) rwPerm 4 wc -∗ gbuf fp cap0 (xjI32 (xjFixW F)) -∗
      (∀ f' (fp' : Addr), ⌜Cfg f' ∧ f' .RIP = 0x40bf05#64 ∧ (f' .GPR)[4]! = sp - 40 ∧ (f' .GPR)[3]! = j ∧
          (f' .GPR)[7]! = fp' ∧ (f' .GPR)[2]! = BitVec.ofNat 64 F.length ∧
          ∀ i ∈ [5, 12, 14, 15], (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        slots (sp - 192) 18 -∗ slots (sp - 48) 1 -∗ xjOs os -∗
        ptsN (j + 32#64) (.own 1) rwPerm 8 fp' -∗
        ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 F.length) -∗
        ptsN (j + 44#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 c) -∗
        gbuf fp' (8 * c) (xjI32 (xjFixW F)) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Hc #HR #HΦ Hs S48 Hos Fp Fn Fc Fb K
  rw [ptsN_eq_bytes 8 (j + 32#64) fp, ptsN_eq_bytes 4 (j + 40#64) (BitVec.ofNat 32 F.length),
    ptsN_eq_bytes 4 (j + 44#64) wc]
  have hx : gpr32 f 2 = BitVec.ofNat 32 c := by
    simp only [gpr32, hG, h2]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Fc writes (bytesOf 4 (BitVec.ofNat 32 c))
  all_goals try (rw [h3])
  all_goals try (rw [hx])
  all_goals try pside
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ S48
  rw [ptsN_eq_bytes 8 (sp - 48) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40bf4e#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [show G1[4]! - 8 = sp - 48 by rw [h4]; bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
  have h7c : (f .GPR)[7]! = fp := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 (8 * c) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G1[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  have hFl := xgjp_fixW_len F
  have M := xgp_xrealloc_os (os := os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (cap := cap0) (n := 8 * c) (bs := xjI32 (xjFixW F)) hcfg hrip rfl h6c (by omega) (by omega) (by omega)
  rw [h4c, h7c, show sp - 48 - 144 = sp - 192 by bv_omega] at M
  iapply M $$ HR HΦ Hs Hos Fb H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, Hos, Fb⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  clear M hgpr hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  have h32 : G2[3]! = j := by rw [hk2 3 (by decide), hk1 3 (by decide), h3]
  have h42' : G2[4]! = sp - 40 := by rw [h42]; bv_omega
  xstep Hc with Fn (v := BitVec.ofNat 32 F.length)
  all_goals try (rw [h32])
  all_goals try pside
  obtain ⟨b2, hb2⟩ : ∃ v : BitVec 64, v = G2[0]! := ⟨_, rfl⟩
  xstep Hc with Fp writes (bytesOf 8 b2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h32])
  all_goals try (subst hb2; mside)
  xstep Hc
  xstep Hc
  ihave Fp := ptsN_of_bytes $$ Fp
  ihave Fc := ptsN_of_bytes $$ Fc
  subst hb2
  have hsx := cs_sext_ofNat (a := F.length) (by omega)
  have hp : Cfg f ∧ f .RIP = 0x40bf05#64 ∧ (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[3]! = j ∧
      (f .GPR)[7]! = G2[0]! ∧ (f .GPR)[2]! = BitVec.ofNat 64 F.length ∧
      ∀ i ∈ [5, 12, 14, 15], (f .GPR)[i]! = G1[i]! := by
    refine ⟨hcfg, hrip, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h42']
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h32]
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsx]
    · intro i hi
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;>
        (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne];
         rw [hk2 _ (by decide), hk1 _ (by decide)])
  iapply K $$ %f %(G2[0]!) %hp Hs H0 Hos Fp Fn Fc Fb
set_option maxHeartbeats 8000000 in
theorem xgjp_grow {f : Regs} {pm : Perm} {sp j fp : Addr} {os : OS} {F : List (Nat × Nat)}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bf38#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h3 : (f .GPR)[3]! = j) (h7 : (f .GPR)[7]! = fp) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 F.length)
    (hF : F.length < 2 ^ 27) :
    ⊢ codeAt 0x40be40#64 xgjpCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 192) 18 -∗ slots (sp - 48) 1 -∗
      xjOs os -∗
      ptsN (j + 32#64) (.own 1) rwPerm 8 fp -∗ ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 F.length) -∗
      ptsN (j + 44#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 F.length) -∗
      gbuf fp (8 * F.length) (xjI32 (xjFixW F)) -∗
      (∀ f' (fp' : Addr), ⌜Cfg f' ∧ f' .RIP = 0x40bf05#64 ∧ (f' .GPR)[4]! = sp - 40 ∧ (f' .GPR)[3]! = j ∧
          (f' .GPR)[7]! = fp' ∧ (f' .GPR)[2]! = BitVec.ofNat 64 F.length ∧
          ∀ i ∈ [5, 12, 14, 15], (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        slots (sp - 192) 18 -∗ slots (sp - 48) 1 -∗ xjOs os -∗
        ptsN (j + 32#64) (.own 1) rwPerm 8 fp' -∗
        ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 F.length) -∗
        ptsN (j + 44#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (xgjpCap F.length)) -∗
        gbuf fp' (8 * xgjpCap F.length) (xjI32 (xjFixW F)) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Hc #HR #HΦ Hs S48 Hos Fp Fn Fc Fb K
  have hx : gpr32 f 2 = BitVec.ofNat 32 F.length := by
    simp only [gpr32, hG, h2]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  xstep Hc
  rw [hx] at hrip
  by_cases hn : F.length = 0
  · rw [hn] at hrip
    simp at hrip
    xstep Hc
    xstep Hc
    have hp := xgjp_g2 (E := E) (Φ := Φ) (os := os) (pm := pm) (sp := sp) (j := j) (fp := fp) (F := F)
      (c := 64) (cap0 := 8 * F.length) (wc := BitVec.ofNat 32 F.length) hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
      (by omega) (by omega) (by omega)
    iapply hp $$ Hc HR HΦ Hs S48 Hos Fp Fn Fc Fb
    iintro %f' %fp' %⟨h1, h2', h3', h4', h5', h6', hk⟩
    have hc : xgjpCap F.length = 64 := by simp [xgjpCap, hn]
    rw [hc]
    iapply K $$ %f' %fp' %⟨h1, h2', h3', h4', h5', h6', fun i hi => by
      rw [hk i hi, hgpr]
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]⟩
  · have hnz : BitVec.ofNat 32 F.length ≠ 0#32 := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    rw [if_pos (by rw [show (BitVec.ofNat 32 F.length == 0) = false by simpa using hnz]; rfl)] at hrip
    have hx1 : gpr32 f 2 = BitVec.ofNat 32 F.length := by
      simp only [gpr32, hgpr, h2]; apply BitVec.eq_of_toNat_eq; simp; try omega
    xstep Hc
    have e1 := hgpr
    have hx2 : gpr32 f 2 = BitVec.ofNat 32 (2 * F.length) := by
      have hx1' := hx1; simp only [gpr32] at hx1'
      simp only [gpr32, e1]; simp (disch := decide) only [vector_set!_getElem!_self, hx1']
      apply BitVec.eq_of_toNat_eq; simp; omega
    xstep Hc
    xstep Hc
    xstep Hc
    have hp := xgjp_g2 (E := E) (Φ := Φ) (os := os) (pm := pm) (sp := sp) (j := j) (fp := fp) (F := F)
      (c := 2 * F.length) (cap0 := 8 * F.length) (wc := BitVec.ofNat 32 F.length) hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7])
      (by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hx1]
        apply BitVec.eq_of_toNat_eq; simp; omega)
      (by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hx2]
        rw [cs_sext_ofNat (by omega)]
        have : F.length < 2 ^ 27 := hF
        apply BitVec.eq_of_toNat_eq; simp [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
      (by omega) (by omega) (by omega)
    iapply hp $$ Hc HR HΦ Hs S48 Hos Fp Fn Fc Fb
    iintro %f' %fp' %⟨h1, h2', h3', h4', h5', h6', hk⟩
    have hc : xgjpCap F.length = 2 * F.length := by simp [xgjpCap, hn]
    rw [hc]
    iapply K $$ %f' %fp' %⟨h1, h2', h3', h4', h5', h6', fun i hi => by
      rw [hk i hi, hgpr]
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]⟩


set_option maxHeartbeats 8000000 in
theorem xgjp_end {Gr : Vector (BitVec 64) 16} {f : Regs} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bf2a#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x40be40#64 xgjpCode -∗
      bytesQ (sp - 32) (.own 1) rwPerm (bytesOf 8 Gr[3]!) -∗ bytesQ (sp - 24) (.own 1) rwPerm (bytesOf 8 Gr[5]!) -∗
      bytesQ (sp - 16) (.own 1) rwPerm (bytesOf 8 Gr[12]!) -∗ bytesQ (sp - 8) (.own 1) rwPerm (bytesOf 8 Gr[13]!) -∗
      bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ slots (sp - 32) 1 -∗ slots (sp - 24) 1 -∗ slots (sp - 16) 1 -∗
        slots (sp - 8) 1 -∗ bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Hc S3 S2 S1 S0 Hra K
  xstep Hc
  have e1 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have g2 : G2[4]! = sp - 32 := by rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
  xstep Hc with S3 (v := Gr[3]!)
  all_goals try (rw [g2])
  all_goals try mside
  have e2 := hgpr
  generalize hG3 : f .GPR = G3 at *
  have g3 : G3[4]! = sp - 24 := by
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g2]; bv_omega
  xstep Hc with S2 (v := Gr[5]!)
  all_goals try (rw [g3])
  all_goals try mside
  have e3 := hgpr
  generalize hG4 : f .GPR = G4 at *
  have g4 : G4[4]! = sp - 16 := by
    rw [e3]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g3]; bv_omega
  xstep Hc with S1 (v := Gr[12]!)
  all_goals try (rw [g4])
  all_goals try mside
  have e4 := hgpr
  generalize hG5 : f .GPR = G5 at *
  have g5 : G5[4]! = sp - 8 := by
    rw [e4]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g4]; bv_omega
  xstep Hc with S0 (v := Gr[13]!)
  all_goals try (rw [g5])
  all_goals try mside
  have e5 := hgpr
  generalize hG6 : f .GPR = G6 at *
  have g6 : G6[4]! = sp := by
    rw [e5]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g5]; bv_omega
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
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e5, e4, e3, e2, e1,
          h14, h15]
  ihave S0 := ptsN_of_bytes $$ S0
  ihave S0 := slots_of_ptsN $$ S0
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S1 := slots_of_ptsN $$ S1
  ihave S2 := ptsN_of_bytes $$ S2
  ihave S2 := slots_of_ptsN $$ S2
  ihave S3 := ptsN_of_bytes $$ S3
  ihave S3 := slots_of_ptsN $$ S3
  iapply K $$ %f %hret S3 S2 S1 S0 Hra

end SafeJIT.X86.Sep
