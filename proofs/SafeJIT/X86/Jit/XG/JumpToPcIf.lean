import SafeJIT.X86.Jit.XG.Arr
import SafeJIT.X86.Jit.XG.LeafBase
import SafeJIT.X86.Jit.XG.PutBuf
import SafeJIT.X86.Jit.Intf.XGenLeaf
import SafeJIT.X86.Jit.Intf.Helpers
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.CompState
import SafeJIT.Sep.Model.CompOps

/-! `jump_to_pc_if` (`0x40c1f0`, `src/x86_64/jit.c`): proof of `jump_to_pc_if_spec`. After
`note_jump`, a branch straight to the loop head (`patch_to`) if the loop's facts hold, else a
fixup. The fixup path (`0x40c2a8`) is ported from the proof for the old binary. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `jump_to_pc_if`, `0x40c1f0`–`0x40c31b`. -/
def xgjpCode : List Byte :=
  [0x41, 0x55, 0x41, 0x54, 0x41, 0x89, 0xf4, 0x89, 0xd6, 0x55, 0x89, 0xd5, 0x53, 0x48, 0x89, 0xfb,
   0x48, 0x83, 0xec, 0x08, 0xe8, 0x37, 0xf7, 0xff, 0xff, 0x48, 0x8b, 0x93, 0x70, 0x01, 0x00, 0x00,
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
   0x00, 0xba, 0x40, 0x00, 0x00, 0x00, 0x89, 0x53, 0x2c, 0xe8, 0xb2, 0x9e, 0xff, 0xff, 0x48, 0x63,
   0x53, 0x28, 0x48, 0x89, 0x43, 0x20, 0x48, 0x89, 0xc7, 0xeb, 0xaa, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x01, 0xd2, 0x48, 0x63, 0xf2, 0x48, 0xc1, 0xe6, 0x03, 0xeb, 0xdb]

variable [G : EngineGS] {E : CoPset} {Φ : Byte → IP}

theorem xgjp_code : textCode ⊢ codeAt 0x40c1f0#64 xgjpCode := textCode_code (by decide +kernel)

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
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c2b5#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hal : sp.toNat % 16 = 8) (hsl : 264 ≤ sp.toNat)
    (h3 : (f .GPR)[3]! = j) (h7 : (f .GPR)[7]! = fp) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 F.length)
    (h12 : (f .GPR)[12]!.setWidth 32 = match cc with | none => 0xffffffff#32 | some c => BitVec.ofNat 32 c)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 t)
    (h14 : (f .GPR)[14]! = G0[14]!) (h15 : (f .GPR)[15]! = G0[15]!)
    (hcc : ∀ c, cc = some c → c < 16) (hF : F.length < cap) (hcap : cap < 2 ^ 28)
    (hl : bs.length + 128 < 2 ^ 29) :
    ⊢ codeAt 0x40c1f0#64 xgjpCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 240) 24 -∗ slots (sp - 48) 1 -∗
      xjOs os -∗ xjBuf j bs -∗
      ptsN (j + 32#64) (.own 1) rwPerm 8 fp -∗ ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 F.length) -∗
      ptsN (j + 44#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf fp (8 * cap) (xjI32 (xjFixW F)) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40c2da#64 ∧ (f' .GPR)[4]! = sp - 40 ∧ (f' .GPR)[14]! = G0[14]! ∧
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
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40c2c4#64 := ⟨_, rfl⟩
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
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c2f6#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h3 : (f .GPR)[3]! = j) (h7 : (f .GPR)[7]! = fp) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 c)
    (h6 : (f .GPR)[6]! = BitVec.ofNat 64 (8 * c)) (hc : F.length ≤ c) (hc0 : 0 < c) (hc1 : c < 2 ^ 28) :
    ⊢ codeAt 0x40c1f0#64 xgjpCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 192) 18 -∗ slots (sp - 48) 1 -∗
      xjOs os -∗
      ptsN (j + 32#64) (.own 1) rwPerm 8 fp -∗ ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 F.length) -∗
      ptsN (j + 44#64) (.own 1) rwPerm 4 wc -∗ gbuf fp cap0 (xjI32 (xjFixW F)) -∗
      (∀ f' (fp' : Addr), ⌜Cfg f' ∧ f' .RIP = 0x40c2b5#64 ∧ (f' .GPR)[4]! = sp - 40 ∧ (f' .GPR)[3]! = j ∧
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
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40c2fe#64 := ⟨_, rfl⟩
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
  have hp : Cfg f ∧ f .RIP = 0x40c2b5#64 ∧ (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[3]! = j ∧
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
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c2e8#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h3 : (f .GPR)[3]! = j) (h7 : (f .GPR)[7]! = fp) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 F.length)
    (hF : F.length < 2 ^ 27) :
    ⊢ codeAt 0x40c1f0#64 xgjpCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 192) 18 -∗ slots (sp - 48) 1 -∗
      xjOs os -∗
      ptsN (j + 32#64) (.own 1) rwPerm 8 fp -∗ ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 F.length) -∗
      ptsN (j + 44#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 F.length) -∗
      gbuf fp (8 * F.length) (xjI32 (xjFixW F)) -∗
      (∀ f' (fp' : Addr), ⌜Cfg f' ∧ f' .RIP = 0x40c2b5#64 ∧ (f' .GPR)[4]! = sp - 40 ∧ (f' .GPR)[3]! = j ∧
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
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c2da#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x40c1f0#64 xgjpCode -∗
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

theorem xgjp_unFix {j : Addr} {F : List (Nat × Nat)} : xjFix j F ⊢ iprop(∃ (p : Addr) (cap : Nat),
  ⌜cap ≤ max 64 (2 * F.length) ∧ F.length < 2 ^ 27 ∧ ∀ f ∈ F, f.1 < 2 ^ 31 ∧ f.2 < 2 ^ 31⌝ ∗
  ptsN (j + 32#64) (.own 1) rwPerm 8 p ∗ ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 F.length) ∗
  ptsN (j + 44#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ gbuf p (8 * cap) (xjI32 (xjFixW F))) := by
  unfold xjFix; exact .rfl

/-- Close `xjFix` after the append. -/
theorem xgjp_mkFix {j fp : Addr} {F : List (Nat × Nat)} {a t cap : Nat}
    (hF : F.length + 1 < 2 ^ 27) (hf3 : ∀ f ∈ F, f.1 < 2 ^ 31 ∧ f.2 < 2 ^ 31) (ha : a < 2 ^ 31) (ht : t < 2 ^ 31)
    (hcap : cap ≤ max 64 (2 * (F.length + 1))) :
    ⊢ ptsN (j + 32#64) (.own 1) rwPerm 8 fp -∗
      ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (F.length + 1)) -∗
      ptsN (j + 44#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗
      gbuf fp (8 * cap) (xjI32 (xjFixW (F ++ [(a, t)]))) -∗ xjFix j (F ++ [(a, t)]) := by
  iintro Fp Fn Fc Fb
  unfold xjFix
  iexists fp
  iexists cap
  simp only [List.length_append, List.length_singleton]
  isplitr
  · ipureintro
    refine ⟨hcap, by omega, ?_⟩
    intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hf3 x hx
    · exact ⟨ha, ht⟩
  iframe

set_option maxHeartbeats 8000000 in
/-- The fixup path (`0x40c2a8`): grow `fix` if full, `branch_fwd`, append the fixup. -/
theorem xgjp_fix {G0 : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp j : Addr} {os : OS}
    {bs : List Byte} {F : List (Nat × Nat)} {cc : Option Nat} {t : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c2a8#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hal : sp.toNat % 16 = 8) (hsl : 264 ≤ sp.toNat) (h3 : (f .GPR)[3]! = j)
    (h12 : (f .GPR)[12]!.setWidth 32 = ccW cc) (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 t)
    (h14 : (f .GPR)[14]! = G0[14]!) (h15 : (f .GPR)[15]! = G0[15]!)
    (hcc : ∀ c, cc = some c → c < 16) (hF : F.length + 1 < 2 ^ 27) (ht : t < 2 ^ 31)
    (hl : bs.length + 128 < 2 ^ 29) :
    ⊢ codeAt 0x40c1f0#64 xgjpCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 240) 24 -∗ slots (sp - 48) 1 -∗
      xjOs os -∗ xjBuf j bs -∗ xjFix j F -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40c2da#64 ∧ (f' .GPR)[4]! = sp - 40 ∧ (f' .GPR)[14]! = G0[14]! ∧
          (f' .GPR)[15]! = G0[15]!⌝ -∗
        slots (sp - 240) 24 -∗ slots (sp - 48) 1 -∗ xjOs os -∗ xjBuf j (bs ++ Jit.branchFwdB cc) -∗
        xjFix j (F ++ [((bs ++ Jit.branchFwdB cc).length - 4, t)]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs R0 Hos HB HF K
  ihave HF := xgjp_unFix $$ HF
  icases HF with ⟨%fp, %fcap, %⟨hf1, hf2, hf3⟩, Fp, Fn, Fc, Fb⟩
  ihave ⟨%hbl, Fb⟩ := xgp_gbuf_len $$ Fb
  rw [xgjp_fixW_len] at hbl
  have hbf : (Jit.branchFwdB cc).length ≤ 6 := by cases cc <;> simp [Jit.branchFwdB, Jit.le32]
  have ha : (bs ++ Jit.branchFwdB cc).length - 4 < 2 ^ 31 := by simp only [List.length_append]; omega
  generalize hG1 : f .GPR = G1 at *
  rw [ptsN_eq_bytes 4 (j + 40#64) (BitVec.ofNat 32 F.length), ptsN_eq_bytes 8 (j + 32#64) fp,
    ptsN_eq_bytes 4 (j + 44#64) (BitVec.ofNat 32 fcap)]
  xstep Hc with Fn (v := BitVec.ofNat 32 F.length)
  all_goals try (rw [h3])
  all_goals try pside
  xstep Hc with Fp (v := fp)
  all_goals try (rw [h3])
  all_goals try pside
  have hd : gpr32 f 2 = BitVec.ofNat 32 F.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Fc (v := BitVec.ofNat 32 fcap)
  all_goals try (rw [h3])
  all_goals try pside
  xstep Hc
  rw [hd] at hrip
  have hFl : F.length < 2 ^ 27 := hf2
  have hcl : fcap < 2 ^ 28 := by have := hf1; simp only [Nat.max_def] at this; split at this <;> omega
  have q4 : (f .GPR)[4]! = sp - 40 := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have q3 : (f .GPR)[3]! = j := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  have q7 : (f .GPR)[7]! = fp := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have q2 : (f .GPR)[2]! = BitVec.ofNat 64 F.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]
  have qk : ∀ i ∈ [5, 12, 14, 15], (f .GPR)[i]! = G1[i]! := fun i hi => by
    rw [hgpr]
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hgpr hd
  ihave Fn := ptsN_of_bytes $$ Fn
  ihave Fp := ptsN_of_bytes $$ Fp
  ihave Fc := ptsN_of_bytes $$ Fc
  by_cases heq : F.length = fcap
  · subst heq
    simp at hrip
    ihave ⟨Hs8, Hs⟩ := (slots_split (b := sp - 192) 6 18 (by bv_omega)).1 $$ Hs
    have Gw := xgjp_grow (E := E) (Φ := Φ) (pm := pm) (os := os) (sp := sp) (j := j) (fp := fp) (F := F)
      hcfg hrip q4 q3 q7 q2 hFl
    iapply Gw $$ Hc HR HΦ Hs R0 Hos Fp Fn Fc Fb
    iintro %f2 %fp2 %⟨hcfg2, hrip2, h42, h32, h72, h22, hk⟩ Hs R0 Hos Fp Fn Fc Fb
    ihave Hs := slots_cat 6 18 (b := sp - 192) (by bv_omega) $$ Hs8 Hs
    have hk' : ∀ i ∈ [5, 12, 14, 15], (f2 .GPR)[i]! = G1[i]! := fun i hi => by rw [hk i hi, qk i hi]
    have T := xgjp_tail (G0 := G0) (E := E) (Φ := Φ) (pm := pm) (os := os) (bs := bs) (F := F)
      (cap := xgjpCap F.length) (cc := cc) (t := t) hcfg2 hrip2 h42 hal hsl h32 h72 h22
      (by rw [hk' 12 (by simp)]; exact h12) (by rw [hk' 5 (by simp)]; exact h5)
      (by rw [hk' 14 (by simp)]; exact h14) (by rw [hk' 15 (by simp)]; exact h15)
      hcc (by unfold xgjpCap; split <;> omega) (by unfold xgjpCap; split <;> omega) hl
    iapply T $$ Hc HR HΦ Hs R0 Hos HB Fp Fn Fc Fb
    iintro %f3 %hf3' Hs R0 Hos HB Fp Fn Fc Fb
    ihave HF := xgjp_mkFix hF hf3 ha ht
      (by unfold xgjpCap; split <;> simp only [Nat.max_def] <;> split <;> omega) $$ Fp Fn Fc Fb
    iapply K $$ %f3 %hf3' Hs R0 Hos HB HF
  · have hlt : F.length < fcap := by omega
    have hne : (BitVec.ofNat 32 F.length - BitVec.ofNat 32 fcap == 0) = false := by
      have hn : BitVec.ofNat 32 F.length ≠ BitVec.ofNat 32 fcap := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have key : ∀ a b : BitVec 32, a ≠ b → (a - b == 0) = false := by
        intro a b h; rw [beq_eq_false_iff_ne]; intro h2; apply h; bv_omega
      exact key _ _ hn
    rw [hne] at hrip
    simp at hrip
    have T := xgjp_tail (G0 := G0) (E := E) (Φ := Φ) (pm := pm) (os := os) (bs := bs) (F := F)
      (cap := fcap) (cc := cc) (t := t) hcfg hrip q4 hal hsl q3 q7 q2
      (by rw [qk 12 (by simp)]; exact h12) (by rw [qk 5 (by simp)]; exact h5)
      (by rw [qk 14 (by simp)]; exact h14) (by rw [qk 15 (by simp)]; exact h15)
      hcc hlt hcl hl
    iapply T $$ Hc HR HΦ Hs R0 Hos HB Fp Fn Fc Fb
    iintro %f3 %hf3' Hs R0 Hos HB Fp Fn Fc Fb
    ihave HF := xgjp_mkFix hF hf3 ha ht
      (by simp only [Nat.max_def] at hf1 ⊢; split at hf1 <;> split <;> omega) $$ Fp Fn Fc Fb
    iapply K $$ %f3 %hf3' Hs R0 Hos HB HF

/-- The buffer with the first `k` bytes of `rel` stored at `a`. -/
def xgjpW (B : List Byte) (a : Nat) (rel : BitVec 32) : Nat → List Byte
  | 0 => B
  | k + 1 => (xgjpW B a rel k).set (a + k) (rel.extractLsb' (8 * k) 8)

theorem xgjpW_len (B : List Byte) (a : Nat) (rel : BitVec 32) : ∀ k, (xgjpW B a rel k).length = B.length
  | 0 => rfl
  | k + 1 => by simp [xgjpW, xgjpW_len B a rel k]

theorem xgjp_sh8 (rel : BitVec 32) (k : Nat) (hk : k < 4) :
    BitVec.setWidth 64 (rel >>> (BitVec.setWidth 8 (BitVec.ofNat 64 (8 * k)) &&& 31#8)) =
      BitVec.setWidth 64 (rel >>> (8 * k)) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl

theorem xgjp_ext8 (rel : BitVec 32) (k : Nat) :
    BitVec.setWidth 8 (BitVec.setWidth 64 (rel >>> (8 * k))) = rel.extractLsb' (8 * k) 8 := by
  have h : rel.toNat < 2 ^ 64 := by have := rel.isLt; omega
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat, Nat.mod_eq_of_lt h]

theorem xgjp_cnd (k : Nat) (hk : k < 4) :
    (BitVec.ofBool (BitVec.ofNat 32 (8 * (k + 1)) - 32#32 == 0) = 0#1) ↔ k ≠ 3 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> decide

/-- The registers the patch loop clobbers: `rax rcx rdx rsi`. -/
def xgjpC (i : Nat) : Prop := i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 6

set_option maxHeartbeats 8000000 in
/-- The patch loop (`0x40c286`): byte `k` of `rel` (`r13d`) to `buf[a + k]`. -/
theorem xgjp_pl {G0 : Vector (BitVec 64) 16} {j b : Addr} {cap a : Nat} {B : List Byte} {rel : BitVec 32}
    (ha : a + 4 ≤ B.length) (hB : B.length ≤ cap)
    (h3 : G0[3]! = j) (h13 : G0[13]!.setWidth 32 = rel) :
    ∀ (d k : Nat) (f : Regs), k + d = 3 → Cfg f → f .RIP = 0x40c286#64 →
      (f .GPR)[1]! = BitVec.ofNat 64 (8 * k) → (f .GPR)[0]! = BitVec.ofNat 64 (a + k) →
      (∀ i, ¬ xgjpC i → (f .GPR)[i]! = G0[i]!) →
      ⊢ codeAt 0x40c1f0#64 xgjpCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap (xgjpW B a rel k) -∗
        (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40c2da#64 ∧ ∀ i, ¬ xgjpC i → (f' .GPR)[i]! = G0[i]!⌝ -∗
          ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap (xgjpW B a rel 4) -∗
          WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro k f hkd hcfg hrip h1 h0 hG
    iintro #Hc Pb Hb K
    generalize hG0 : f .GPR = Gr at *
    rw [ptsN_eq_bytes 8 (j + 8#64) b]
    xstep Hc with Pb (v := b)
    all_goals try (rw [hG 3 (by simp [xgjpC]), h3])
    all_goals try mside
    have g13 : gpr32 f 13 = rel := by
      simp only [gpr32]; xreg; rw [hG 13 (by simp [xgjpC])]; exact h13
    xstep Hc
    rw [g13] at hgpr
    have g6 : gpr32 f 6 = rel := by simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    rw [g6, h1, xgjp_sh8 rel k (by omega)] at hgpr
    have g1' : gpr32 f 1 = BitVec.ofNat 32 (8 * k) := by
      simp only [gpr32]; xreg; rw [h1]; apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    rw [g1'] at hgpr
    ihave ⟨%w, %hwb, Pw, Kb⟩ := gbuf_setB (a + k) (by rw [xgjpW_len]; omega) (by rw [xgjpW_len]; omega) $$ Hb
    rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 (a + k)) w]
    have hadr : (f .GPR)[2]! + (f .GPR)[0]! = b + BitVec.ofNat 64 (a + k) := by
      xreg; rw [h0]
    xstep Hc with Pw writes (bytesOf 1 ((rel.extractLsb' (8 * k) 8 : BitVec 8) : BitVec (8 * 1)))
    all_goals try (rw [h0])
    all_goals try (rw [xgjp_ext8 rel k])
    all_goals try pside
    ihave Pw := ptsN_of_bytes $$ Pw
    ihave Hb := Kb $$ %_ Pw
    rw [show (xgjpW B a rel k).set (a + k) (rel.extractLsb' (8 * k) 8) = xgjpW B a rel (k + 1) from rfl]
    xstep Hc
    have g1'' : gpr32 f 1 = BitVec.ofNat 32 (8 * (k + 1)) := by
      simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp; omega
    have hk : ∀ i, ¬ xgjpC i → (f .GPR)[i]! = G0[i]! := by
      intro i hi
      have hi' : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6 := by unfold xgjpC at hi; omega
      rw [hgpr]
      simp (disch := omega) only [vector_set!_getElem!_ne]
      exact hG i hi
    have hk0 : (f .GPR)[0]! = BitVec.ofNat 64 (a + (k + 1)) := by
      xreg; rw [h0]; apply BitVec.eq_of_toNat_eq; simp; omega
    have hk1 : (f .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) := by
      xreg; apply BitVec.eq_of_toNat_eq; simp; omega
    clear hgpr
    generalize hG1 : f .GPR = G1 at *
    xstep Hc
    rw [g1''] at *
    xstep Hc
    have hk' : ∀ i, ¬ xgjpC i → (f .GPR)[i]! = G0[i]! := by intro i hi; rw [hgpr]; exact hk i hi
    have hk0' : (f .GPR)[0]! = BitVec.ofNat 64 (a + (k + 1)) := by rw [hgpr]; exact hk0
    have hk1' : (f .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) := by rw [hgpr]; exact hk1
    split at hrip
  · exfalso; exact (xgjp_cnd k (by omega)).1 ‹_› (by omega)
  · obtain rfl : k = 3 := by omega
    xstep Hc
    iapply K $$ %f %⟨hcfg, hrip, by rw [hgpr]; exact hk⟩ Pb Hb
  · have ih' := ih (k + 1) f (by omega) hcfg hrip hk1' hk0' hk'
    rw [ptsN_eq_bytes 8 (j + 8#64) b] at ih'
    iapply ih' $$ Hc Pb Hb K
  · exfalso; exact ‹¬_› ((xgjp_cnd k (by omega)).2 (by omega))

/-! ### The facts loop (`0x40c248`) -/

/-- The registers the facts loop clobbers: `rax rcx rdx`. -/
def xgjfC (i : Nat) : Prop := i = 0 ∨ i = 1 ∨ i = 2

/-- Local `l` is fine for the facts `fct`. -/
def xgjfOk (lt : List Nat) (fct : BitVec 64) (l : Nat) : Prop :=
  Jit.factOf fct l = Jit.AT_UNKNOWN ∨ Jit.factOf fct l = lt.getD l 0

theorem xgjf_true {lt : List Nat} {M : Nat} {fct : BitVec 64} (h : ∀ l < M, xgjfOk lt fct l) :
    Jit.impliesF lt M fct = true := by
  unfold Jit.impliesF
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  exact h

theorem xgjf_false {lt : List Nat} {M l : Nat} {fct : BitVec 64} (hl : l < M) (h : ¬ xgjfOk lt fct l) :
    Jit.impliesF lt M fct = false := by
  unfold Jit.impliesF
  rw [Bool.eq_false_iff]
  intro hc
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  exact h (hc l hl)

theorem xgjf_fb (fct : BitVec 64) (l : Nat) :
    BitVec.setWidth 32 (fct >>> (4 * l)) &&& 15#32 = BitVec.ofNat 32 (Jit.factOf fct l) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Jit.factOf, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  rw [show BitVec.toNat (15 : BitVec 64) = 2 ^ 4 - 1 from rfl, show (15 : Nat) % 2 ^ 32 = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 4 ∣ 2 ^ 32)]
  exact (Nat.mod_eq_of_lt (by omega)).symm

theorem xgjf_sh (x : BitVec 64) (l : Nat) (hl : l < 16) :
    x >>> (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 l <<< 2#2 + 0#64))) &&& 63#8) =
      x >>> (4 * l) := by
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- What the facts loop leaves: `0x40c271` if the facts hold, else `0x40c2a8`. -/
def xgjfK (E : CoPset) (Φ : Byte → IP) (G0 : Vector (BitVec 64) 16) (j pl : Addr) (lt : List Nat)
    (M : Nat) (fct : BitVec 64) : IP :=
  iprop(∀ f', ⌜Cfg f' ∧ ((f' .RIP = 0x40c271#64 ∧ Jit.impliesF lt M fct = true) ∨
      (f' .RIP = 0x40c2a8#64 ∧ Jit.impliesF lt M fct = false)) ∧
      ∀ i, ¬ xgjfC i → (f' .GPR)[i]! = G0[i]!⌝ -∗
    ptsN (j + 336#64) (.own 1) rwPerm 8 pl -∗ mblock pl lt.length (lt.map (BitVec.ofNat 8)) -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

theorem xgjf_eqb {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro e
    have e' : BitVec.ofNat 32 a = BitVec.ofNat 32 b := by
      have := congrArg (· + BitVec.ofNat 32 b) e
      simpa only [BitVec.sub_add_cancel, BitVec.zero_add, BitVec.ofNat_eq_ofNat] using this
    have := congrArg BitVec.toNat e'
    simp at this; omega
theorem xgjf_z {a : Nat} (ha : a < 2 ^ 32) :
    (BitVec.ofNat 32 a == 0) = decide (a = 0) := by
  have := xgjf_eqb ha (b := 0) (by omega); simpa using this

theorem xgjf_lt16 (fct : BitVec 64) (l : Nat) : Jit.factOf fct l < 16 := by
  unfold Jit.factOf
  rw [BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

set_option maxHeartbeats 4000000 in
/-- `0x40c269`: `add $1,%rdx; cmp %edx,%esi; jg 0x40c248`. -/
theorem xgjf_tail {G0 : Vector (BitVec 64) 16} {j pl : Addr} {lt : List Nat} {M l : Nat} {fct : BitVec 64}
    {f : Regs} (hM : M ≤ 16) (hl : l < M) (h6 : G0[6]!.setWidth 32 = BitVec.ofNat 32 M)
    (hok : ∀ l' < l + 1, xgjfOk lt fct l') (hcfg : Cfg f) (hrip : f .RIP = 0x40c269#64)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 l) (hG : ∀ i, ¬ xgjfC i → (f .GPR)[i]! = G0[i]!)
    (IH : ∀ f : Regs, l + 1 < M → (∀ l' < l + 1, xgjfOk lt fct l') → Cfg f → f .RIP = 0x40c248#64 →
      (f .GPR)[2]! = BitVec.ofNat 64 (l + 1) →
      (∀ i, ¬ xgjfC i → (f .GPR)[i]! = G0[i]!) →
      ⊢ codeAt 0x40c1f0#64 xgjpCode -∗ ptsN (j + 336#64) (.own 1) rwPerm 8 pl -∗
        mblock pl lt.length (lt.map (BitVec.ofNat 8)) -∗ xgjfK E Φ G0 j pl lt M fct -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}) :
    ⊢ codeAt 0x40c1f0#64 xgjpCode -∗ ptsN (j + 336#64) (.own 1) rwPerm 8 pl -∗
      mblock pl lt.length (lt.map (BitVec.ofNat 8)) -∗ xgjfK E Φ G0 j pl lt M fct -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Pp Ml K
  generalize hG0 : f .GPR = Gr at *
  xstep Hc
  have g6 : gpr32 f 6 = BitVec.ofNat 32 M := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hG 6 (by simp [xgjfC])]; exact h6
  have g2 : gpr32 f 2 = BitVec.ofNat 32 (l + 1) := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp
  have hk : ∀ i, ¬ xgjfC i → (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have hi' : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 := by unfold xgjfC at hi; omega
    rw [hgpr]
    simp (disch := omega) only [vector_set!_getElem!_ne]
    exact hG i hi
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 (l + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  rw [g6, g2] at hzf hsf hof
  xstep Hc
  have hk' : ∀ i, ¬ xgjfC i → (f .GPR)[i]! = G0[i]! := by intro i hi; rw [hgpr]; exact hk i hi
  have hk2' : (f .GPR)[2]! = BitVec.ofNat 64 (l + 1) := by rw [hgpr]; exact hk2
  split at hrip
  · rename_i hjg
    rw [xgl_jg (by omega) (by omega)] at hjg
    iapply (IH f hjg hok hcfg hrip hk2' hk') $$ Hc Pp Ml K
  · rename_i hjg
    have hlt : ¬ l + 1 < M := fun h => hjg ((xgl_jg (by omega) (by omega)).2 h)
    unfold xgjfK
    iapply K $$ %f %⟨hcfg, .inl ⟨hrip, xgjf_true (fun l' h => hok l' (by omega))⟩, hk'⟩ Pp Ml

set_option maxHeartbeats 8000000 in
theorem xgjp_fl {G0 : Vector (BitVec 64) 16} {j pl : Addr} {lt : List Nat} {M : Nat} {fct : BitVec 64}
    (hM : M ≤ 16) (hML : M ≤ lt.length) (hlt : ∀ x ∈ lt, x < 256)
    (h3 : G0[3]! = j) (h6 : G0[6]!.setWidth 32 = BitVec.ofNat 32 M) (h7 : G0[7]! = fct) :
    ∀ (d l : Nat) (f : Regs), M = l + d + 1 → (∀ l' < l, xgjfOk lt fct l') → Cfg f →
      f .RIP = 0x40c248#64 → (f .GPR)[2]! = BitVec.ofNat 64 l → (∀ i, ¬ xgjfC i → (f .GPR)[i]! = G0[i]!) →
      ⊢ codeAt 0x40c1f0#64 xgjpCode -∗ ptsN (j + 336#64) (.own 1) rwPerm 8 pl -∗
        mblock pl lt.length (lt.map (BitVec.ofNat 8)) -∗ xgjfK E Φ G0 j pl lt M fct -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro l f hMl hok hcfg hrip h2 hG
    iintro #Hc Pp Ml K
    generalize hG0 : f .GPR = Gr at *
    xstep Hc
    xstep Hc
    xstep Hc
    rw [h2, xgjf_sh _ l (by omega), hG 7 (by simp [xgjfC]), h7] at hgpr
    have g0 : gpr32 f 0 = BitVec.setWidth 32 (fct >>> (4 * l)) := by simp only [gpr32]; xreg
    xstep Hc
    rw [g0, xgjf_fb] at hgpr hzf
    have hfl := xgjf_lt16 fct l
    rw [xgjf_z (by omega)] at hzf
    xstep Hc
    have IH : ∀ f : Regs, l + 1 < M → (∀ l' < l + 1, xgjfOk lt fct l') → Cfg f → f .RIP = 0x40c248#64 →
        (f .GPR)[2]! = BitVec.ofNat 64 (l + 1) →
        (∀ i, ¬ xgjfC i → (f .GPR)[i]! = G0[i]!) →
        ⊢ codeAt 0x40c1f0#64 xgjpCode -∗ ptsN (j + 336#64) (.own 1) rwPerm 8 pl -∗
          mblock pl lt.length (lt.map (BitVec.ofNat 8)) -∗ xgjfK E Φ G0 j pl lt M fct -∗
          WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
      first
        | (intro f h; exfalso; omega)
        | (intro f _ hok'; exact ih (l + 1) f (by omega) hok')
    have hk : ∀ i, ¬ xgjfC i → (f .GPR)[i]! = G0[i]! := by
      intro i hi
      have hi' : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 := by unfold xgjfC at hi; omega
      rw [hgpr]
      simp (disch := omega) only [vector_set!_getElem!_ne]
      exact hG i hi
    have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 l := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h2
    have hk0 : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (Jit.factOf fct l) := by
      xreg; apply BitVec.eq_of_toNat_eq; simp
    clear hgpr
    split at hrip
    · rename_i hz
      have hz' : Jit.factOf fct l = 0 := by
        by_cases hne : Jit.factOf fct l = 0
        · exact hne
        · simp [hne] at hz
      iapply (xgjf_tail hM (by omega) h6 (fun l' h => ?_) hcfg hrip hk2 hk IH) $$ Hc Pp Ml K
      by_cases e : l' = l
      · subst e; left; exact hz'
      · exact hok l' (by omega)
    rename_i hz
    generalize hG1 : f .GPR = G1 at *
    have g3 : G1[3]! = j := by rw [hk 3 (by simp [xgjfC]), h3]
    rw [ptsN_eq_bytes 8 (j + 336#64) pl]
    xstep Hc with Pp (v := pl)
    all_goals try (rw [g3])
    all_goals try mside
    have hll : l < (lt.map (BitVec.ofNat 8)).length := by simp; omega
    ihave ⟨P, Kb⟩ := xg_mset8 (k := l) hll $$ Ml
    rw [ptsN_eq_bytes 1 (pl + BitVec.ofNat 64 l)]
    have hadr : (f .GPR)[1]! + G1[2]! = pl + BitVec.ofNat 64 l := by xreg; rw [hk2]
    xstep Hc with P (v := ((lt.map (BitVec.ofNat 8))[l] : BitVec (8 * 1)))
    all_goals try (rw [hk2])
    all_goals try mside
    all_goals try pside
    ihave P := ptsN_of_bytes $$ P
    ihave Ml := Kb $$ %((lt.map (BitVec.ofNat 8))[l] : BitVec (8 * 1)) P
    rw [show (lt.map (BitVec.ofNat 8)).set l ((lt.map (BitVec.ofNat 8))[l] : BitVec (8 * 1)) =
      lt.map (BitVec.ofNat 8) from List.set_getElem_self _]
    ihave Pp := ptsN_of_bytes $$ Pp
    have hll' : l < lt.length := by omega
    have hl8 := hlt _ (List.getElem_mem hll')
    have g1 : gpr32 f 1 = BitVec.ofNat 32 lt[l] := by
      simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      rw [List.getElem_map]; apply BitVec.eq_of_toNat_eq; simp; omega
    have g0 : gpr32 f 0 = BitVec.ofNat 32 (Jit.factOf fct l) := by
      simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
      exact hk0
    have hk' : ∀ i, ¬ xgjfC i → (f .GPR)[i]! = G0[i]! := by
      intro i hi
      have hi' : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 := by unfold xgjfC at hi; omega
      rw [hgpr]
      simp (disch := omega) only [vector_set!_getElem!_ne]
      exact hk i hi
    have hk2' : (f .GPR)[2]! = BitVec.ofNat 64 l := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hk2
    clear hgpr
    generalize hG2 : f .GPR = G2 at *
    xstep Hc
    rw [g0, g1, xgjf_eqb (by omega) (by omega)] at hzf
    xstep Hc
    have hk'' : ∀ i, ¬ xgjfC i → (f .GPR)[i]! = G0[i]! := by intro i hi; rw [hgpr]; exact hk' i hi
    have hk2'' : (f .GPR)[2]! = BitVec.ofNat 64 l := by rw [hgpr]; exact hk2'
    have hgd : lt.getD l 0 = lt[l] := by simp [hll']
    split at hrip
    · rename_i hne
      have hne' : Jit.factOf fct l ≠ lt[l] := by
        intro e; simp [e] at hne
      have hz' : Jit.factOf fct l ≠ 0 := by
        intro e; simp [e] at hz
      unfold xgjfK
      iapply K $$ %f %⟨hcfg, .inr ⟨hrip, xgjf_false (l := l) (by omega)
        (by unfold xgjfOk; rw [hgd]; exact fun h => h.elim hz' hne')⟩, hk''⟩ Pp Ml
    · rename_i heq
      have heq' : Jit.factOf fct l = lt[l] := by
        by_cases e : Jit.factOf fct l = lt[l]
        · exact e
        · simp [e] at heq
      iapply (xgjf_tail hM (by omega) h6 (fun l' h => ?_) hcfg hrip hk2'' hk'' IH) $$ Hc Pp Ml K
      by_cases e : l' = l
      · subst e; right; rw [hgd]; exact heq'
      · exact hok l' (by omega)

/-! ### The patch path (`0x40c271`) -/

theorem xgjp_model (cc : Option Nat) (t : Nat) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.jumpToPcIf cc t) i s =
      if 0 ≤ s.head.getD t (-1) ∧ Jit.impliesF s.ltype (Jit.nfact i) (i.lf.getD t 0) = true then
        ((), { s with buf := (xgjpW (s.buf ++ Jit.branchFwdB cc) ((s.buf ++ Jit.branchFwdB cc).length - 4)
          (Jit.relTo ((s.buf ++ Jit.branchFwdB cc).length - 4) (s.head.getD t (-1)).toNat) 4) })
      else ((), { s with buf := (s.buf ++ Jit.branchFwdB cc),
                         «fix» := (s.fix ++ [((s.buf ++ Jit.branchFwdB cc).length - 4, t)]) }) := by
  by_cases hc : 0 ≤ s.head.getD t (-1) ∧ Jit.impliesF s.ltype (Jit.nfact i) (i.lf.getD t 0) = true
  · rw [if_pos hc]
    simp only [Jit.jumpToPcIf, Jit.jexec_bind, Jit.jexec_get, Jit.jexec_read]
    rw [if_pos hc]
    simp only [Jit.jexec_bind, Jit.jexec_branchFwdB, Jit.patchTo]
    rfl
  · rw [if_neg hc]
    simp only [Jit.jumpToPcIf, Jit.jexec_bind, Jit.jexec_get, Jit.jexec_read]
    rw [if_neg hc]
    simp only [Jit.jexec_bind, Jit.jexec_branchFwdB]
    rfl

theorem xgjp_rel (hd : Int) (a : Nat) (h : 0 ≤ hd) :
    BitVec.ofInt 32 hd - BitVec.ofNat 32 (a + 4) = Jit.relTo a hd.toNat := by
  unfold Jit.relTo
  rw [Int.toNat_of_nonneg h]
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg,
    show ((a : Int) + 4) = ((a + 4 : Nat) : Int) by omega, BitVec.ofInt_natCast]

set_option maxHeartbeats 8000000 in
/-- The patch path (`0x40c271`): `branch_fwd`, then point its `rel32` at the loop head `hd`. -/
theorem xgjp_patch {G0 : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp j : Addr} {os : OS}
    {bs : List Byte} {cc : Option Nat} {hd : Int}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c271#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hal : sp.toNat % 16 = 8) (hsl : 264 ≤ sp.toNat) (h3 : (f .GPR)[3]! = j)
    (h12 : (f .GPR)[12]!.setWidth 32 = ccW cc) (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofInt 32 hd)
    (h14 : (f .GPR)[14]! = G0[14]!) (h15 : (f .GPR)[15]! = G0[15]!)
    (hcc : ∀ c, cc = some c → c < 16) (hd0 : 0 ≤ hd) (hl : bs.length + 128 < 2 ^ 29) :
    ⊢ codeAt 0x40c1f0#64 xgjpCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 240) 24 -∗ slots (sp - 48) 1 -∗
      xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40c2da#64 ∧ (f' .GPR)[4]! = sp - 40 ∧ (f' .GPR)[14]! = G0[14]! ∧
          (f' .GPR)[15]! = G0[15]!⌝ -∗
        slots (sp - 240) 24 -∗ slots (sp - 48) 1 -∗ xjOs os -∗
        xjBuf j (xgjpW (bs ++ Jit.branchFwdB cc) ((bs ++ Jit.branchFwdB cc).length - 4)
          (Jit.relTo ((bs ++ Jit.branchFwdB cc).length - 4) hd.toNat) 4) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Hc #HR #HΦ Hs S48 Hos HB K
  xstep Hc
  have e1 := hgpr
  xstep Hc
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ S48
  rw [ptsN_eq_bytes 8 (sp - 48) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40c27c#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [show G1[4]! - 8 = sp - 48 by rw [h4]; bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]; bv_omega
  have h7c : (f .GPR)[7]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h3]
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.setWidth 32 G1[12]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, gpr32, e1, hG]
    generalize G1[12]! = x; bv_decide
  have hk1 : ∀ i ∈ [3, 13, 14, 15], (f .GPR)[i]! = G1[i]! := fun i hi => by
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  clear e1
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
  have h132 : G2[13]!.setWidth 32 = BitVec.ofInt 32 hd := by rw [hk2 13 (by decide), hk1 13 (by simp)]; exact h13
  have h142 : G2[14]! = G0[14]! := by rw [hk2 14 (by decide), hk1 14 (by simp)]; exact h14
  have h152 : G2[15]! = G0[15]! := by rw [hk2 15 (by decide), hk1 15 (by simp)]; exact h15
  have h42' : G2[4]! = sp - 40 := by rw [h42]; bv_omega
  clear hk2 hk1 h4c h7c h6c
  have hbf : (Jit.branchFwdB cc).length ≤ 6 ∧ 5 ≤ (Jit.branchFwdB cc).length := by
    cases cc <;> simp [Jit.branchFwdB, Jit.le32]
  have ha : (bs ++ Jit.branchFwdB cc).length - 4 < 2 ^ 31 := by simp only [List.length_append]; omega
  have hBl : (bs ++ Jit.branchFwdB cc).length = bs.length + (Jit.branchFwdB cc).length := by simp
  generalize hBdef : bs ++ Jit.branchFwdB cc = B at *
  generalize hadef : B.length - 4 = a at *
  generalize hrdef : Jit.relTo a hd.toNat = rel at *
  have e4 : ∀ x : BitVec 64, BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (x + 4#64))) =
      x.setWidth 32 + 4#32 := by intro x; bv_decide
  xstep Hc
  xstep Hc
  have g0 : gpr32 f 0 = BitVec.ofNat 32 a := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hax
  xstep Hc
  rw [g0, cs_sext_ofNat ha] at hgpr
  have g2 : gpr32 f 2 = BitVec.ofNat 32 (a + 4) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [e4, hax]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have g13 : gpr32 f 13 = BitVec.ofInt 32 hd := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h132
  xstep Hc
  rw [g2, g13, xgjp_rel hd a hd0, hrdef] at hgpr
  have q3 : (f .GPR)[3]! = j := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h32
  have q13 : (f .GPR)[13]!.setWidth 32 = rel := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; apply BitVec.eq_of_toNat_eq; simp
  have q1 : (f .GPR)[1]! = BitVec.ofNat 64 (8 * 0) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; try rfl
  have q0 : (f .GPR)[0]! = BitVec.ofNat 64 (a + 0) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rfl
  have q4 : (f .GPR)[4]! = sp - 40 := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h42'
  have q14 : (f .GPR)[14]! = G0[14]! := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h142
  have q15 : (f .GPR)[15]! = G0[15]! := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h152
  unfold xjBuf
  icases HB with ⟨%b, %cap, %⟨hc1, hc2⟩, Pb, Pl, Pc, Hb⟩
  ihave ⟨%hcB, Hb⟩ := xgp_gbuf_len $$ Hb
  have L := xgjp_pl (E := E) (Φ := Φ) (G0 := f .GPR) (j := j) (b := b) (cap := cap) (a := a) (B := B) (rel := rel)
    (by omega) hcB q3 q13 3 0 f (by omega) hcfg hrip q1 q0 (fun _ _ => rfl)
  rw [show xgjpW B a rel 0 = B from rfl] at L
  iapply L $$ Hc Pb Hb
  iintro %f3 %⟨hcfg3, hrip3, hk3⟩ Pb Hb
  iapply K $$ %f3 %⟨hcfg3, hrip3, by rw [hk3 4 (by simp [xgjpC]), q4], by rw [hk3 14 (by simp [xgjpC]), q14],
    by rw [hk3 15 (by simp [xgjpC]), q15]⟩ Hs H0 Hos
  iexists b
  iexists cap
  rw [xgjpW_len]
  isplitr
  · ipureintro; exact ⟨hc1, hc2⟩
  iframe

theorem xgjp_msb (v : Int) (h1 : -1 ≤ v) (h2 : v < 2 ^ 31) : (BitVec.ofInt 32 v).msb = decide (v < 0) := by
  rw [BitVec.msb_eq_toInt, BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

/-- The epilogue (`0x40c2da`) and the return to the caller with the frame closed. -/
theorem xgjp_join {e : XGEnv} {n : Nat} {f : Regs} {sp ra : Addr} {dq : DFrac} {pm : Perm}
    {Gr : Vector (BitVec 64) 16} {s' : Jit.JS}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c2da#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) (hpm : pm.r = true)
    (hn : 5 ≤ n) (hn8 : 8 * n ≤ sp.toNat) :
    ⊢ codeAt 0x40c1f0#64 xgjpCode -∗
      bytesQ (sp - 32) (.own 1) rwPerm (bytesOf 8 Gr[3]!) -∗ bytesQ (sp - 24) (.own 1) rwPerm (bytesOf 8 Gr[5]!) -∗
      bytesQ (sp - 16) (.own 1) rwPerm (bytesOf 8 Gr[12]!) -∗ bytesQ (sp - 8) (.own 1) rwPerm (bytesOf 8 Gr[13]!) -∗
      slots (sp - 40) 1 -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp s')) -∗
      xgW e (n - 5) (sp - 40) s' -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc S3 S2 S1 S0 S40 Hr Hk HW
  iapply (xgjp_end (E := E) (Φ := Φ) (Gr := Gr) hcfg hrip h4 h14 h15 hpm) $$ Hc S3 S2 S1 S0 Hr
  iintro %f' %hret T3 T2 T1 T0 Hr
  iapply Hk $$ %f' %hret [-Hr] Hr
  isplitr
  · ipureintro; trivial
  iapply (xgW_pop (e := e) (sp := sp) (n := n) (s := s') 5 hn (by omega))
  rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 from rfl]
  iframe HW
  iapply (slots_split (a := sp - 40) (b := sp - 32) 1 4 (by bv_omega)).2
  iframe S40
  iapply (slots_split (a := sp - 32) (b := sp - 24) 1 3 (by bv_omega)).2
  iframe T3
  iapply (slots_split (a := sp - 24) (b := sp - 16) 1 2 (by bv_omega)).2
  iframe T2
  iapply (slots_split (a := sp - 16) (b := sp - 8) 1 1 (by bv_omega)).2
  iframe T1 T0

theorem xgjp_xtl {i : Jit.JIn} {s : Jit.JS} (cc : Option Nat) (t : Nat) (h : XTL i s) :
    XTL i { s with buf := s.buf ++ Jit.branchFwdB cc,
                   «fix» := s.fix ++ [((s.buf ++ Jit.branchFwdB cc).length - 4, t)] } := by
  obtain ⟨t1, t2, t3, t4, t5, ⟨p1, p2, p3, p4, p5⟩⟩ := h
  have hb : 5 ≤ (Jit.branchFwdB cc).length := by cases cc <;> simp [Jit.branchFwdB, Jit.le32]
  simp only [List.length_append] at hb ⊢
  refine ⟨t1, t2, t3, t4, t5, ⟨fun g hg => ?_, fun x hx => ?_, ?_, ?_, fun x hx => ?_⟩⟩
  · have := p1 g hg; simp only [List.length_append]; omega
  · simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · have := p2 x hx; simp only [List.length_append]; omega
    · simp only [List.length_append]; omega
  · simp only [List.length_append]; omega
  · simp only [List.length_append]; omega
  · have := p5 x hx; simp only [List.length_append]; omega

variable [SafeJIT.Holds SafeJIT.X86.Sep.note_jump_spec.Stmt]

set_option maxHeartbeats 64000000 in
spec_holds jump_to_pc_if_spec := by
  unfold XGSpec XGSpecR
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40c1f0#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hlen := e.hlen
  have hnl := e.hnl
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal ⊢
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xgjp_code) $$ HP
  ihave #HR := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  ihave #Pnl := gP_nl $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  ihave ⟨Hf, HW⟩ := xgW_push 5 (by omega) $$ HW
  rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 from rfl]
  ihave ⟨S40, Hf⟩ := (slots_split (a := sp - 40) (b := sp - 32) 1 4 (by bv_omega)).1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w0, P0⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 32 + 8 = sp - 24 by bv_omega, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega]
  -- push r13; push r12
  rw [ptsN_eq_bytes 8 (sp - 8) w0]
  xstep Hc with P0 writes (bytesOf 8 Gr[13]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 16) w1, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P1 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [hsp])
  all_goals try mside
  -- mov r12d,esi; mov esi,edx
  have g6 : gpr32 f 6 = ccW cc := by simp only [gpr32]; xreg; exact h6
  xstep Hc
  rw [g6] at hgpr
  have g2 : gpr32 f 2 = BitVec.ofNat 32 t := by simp only [gpr32]; xreg; exact h2
  xstep Hc
  rw [g2] at hgpr
  -- push rbp; mov ebp,edx; push rbx; mov rbx,rdi; sub 8,rsp
  rw [ptsN_eq_bytes 8 (sp - 24) w2, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hsp])
  all_goals try mside
  have g2' : gpr32 f 2 = BitVec.ofNat 32 t := by simp only [gpr32]; xreg; exact h2
  xstep Hc
  rw [g2'] at hgpr
  rw [ptsN_eq_bytes 8 (sp - 32) w3, show sp - 32 = sp - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P3 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hsp])
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [show sp - 8 - 8 = sp - 16 by bv_omega, show sp - 16 - 8 = sp - 24 by bv_omega,
    show sp - 24 - 8 = sp - 32 by bv_omega]
  have f4 : (f .GPR)[4]! = sp - 40 := by xreg; rw [hsp]; bv_omega
  have f3 : (f .GPR)[3]! = e.j := by xreg; exact h7
  have f7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  have f5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 t := by
    xreg; apply BitVec.eq_of_toNat_eq; simp
  have f6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 t := by
    xreg; apply BitVec.eq_of_toNat_eq; simp
  have f12 : (f .GPR)[12]!.setWidth 32 = ccW cc := by
    xreg; apply BitVec.eq_of_toNat_eq; simp
  have f13 : (f .GPR)[13]! = Gr[13]! := by xreg
  have f14 : (f .GPR)[14]! = Gr[14]! := by xreg
  have f15 : (f .GPR)[15]! = Gr[15]! := by xreg
  clear hgpr g6 g2 g2'
  generalize hG1 : f .GPR = G1 at *
  -- call note_jump
  rw [show n - 5 = n - 6 + 1 by omega]
  ihave ⟨⟨%wc, Pc⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) wc]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40c209#64 := ⟨_, rfl⟩
  xstep Hc with Pc writes (bytesOf 8 ra1)
  all_goals try (rw [f4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; rw [f4]
  have hce : XGC e f &note_jump#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact f7⟩
  ihave HS := note_jump_spec (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f) (s := s) (pc := t) hce
    (by omega) (by xreg; exact f6) ht
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW Pc
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  ihave HW := (xgW_congr (e := e) (n := n - 6 + 1) (sp := sp - 40) (s := (Jit.jexec (Pure.pure ()) e.i s).snd) (s' := s) rfl rfl) $$ HW
  rw [show n - 6 + 1 = n - 5 by omega]
  subst hra1
  have q3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact f3
  have q5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 t := by rw [hk2 5 (by decide)]; xreg; exact f5
  have q12 : (f2 .GPR)[12]!.setWidth 32 = ccW cc := by rw [hk2 12 (by decide)]; xreg; exact f12
  have q13 : (f2 .GPR)[13]! = Gr[13]! := by rw [hk2 13 (by decide)]; xreg; exact f13
  have q14 : (f2 .GPR)[14]! = Gr[14]! := by rw [hk2 14 (by decide)]; xreg; exact f14
  have q15 : (f2 .GPR)[15]! = Gr[15]! := by rw [hk2 15 (by decide)]; xreg; exact f15
  have q4 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; bv_omega
  clear hgpr hk2 hcfg hrip hce h4d f3 f4 f5 f6 f7 f12 f13 f14 f15 h42
  generalize hG2 : f2 .GPR = G2 at *
  -- open the frame
  ihave ⟨Hb, HW⟩ := xgW_push 25 (by omega) $$ HW
  rw [show sp - 40 - BitVec.ofNat 64 (8 * 25) = sp - 240 by bv_omega, show n - 5 - 25 = n - 30 by omega]
  ihave ⟨Hb, H48⟩ := (slots_split (a := sp - 240) (b := sp - 48) 24 1 (by bv_omega)).1 $$ Hb
  ihave ⟨%h8, Hs0, Hos, HS, Hfn, HL, Hfb, HV, %hxt⟩ := xgl_open $$ HW
  unfold xjSt
  icases HS with ⟨%hfx, HB, HPm, HF, HDE, HGd, HT, HFl⟩
  unfold xjTypes
  icases HT with ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩
  unfold xjLoop
  icases HL with ⟨%nf, %fl, %⟨hnfl, hhd⟩, L1, L2, L3, L4, L5, L6, L7⟩
  -- mov 0x170(rbx),rdx; movslq ebp,rax; mov (rdx,rax,4),r13d
  rw [ptsN_eq_bytes 8 (e.j + 368#64)]
  xstep Hc with L5 (v := e.hdp)
  all_goals try (rw [q3])
  all_goals try mside
  have g5 : gpr32 f2 5 = BitVec.ofNat 32 t := by simp only [gpr32]; xreg; exact q5
  xstep Hc
  rw [g5, cs_sext_ofNat (by omega)] at hgpr
  have hhl : t < (s.head.map (BitVec.ofInt 32)).length := by
    rw [List.length_map, hxt.2.2.2.2.1, e.hfc]; exact ht
  ihave ⟨Phd, Khd⟩ := xg_mset32 hhl $$ L6
  have hadr : e.hdp + BitVec.ofNat 64 t <<< 2#2 = e.hdp + BitVec.ofNat 64 (4 * t) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft]; omega
  have htl : t < s.head.length := by rw [hxt.2.2.2.2.1, e.hfc]; exact ht
  have hwv : (s.head.map (BitVec.ofInt 32))[t] = BitVec.ofInt 32 s.head[t] := by simp
  generalize hw : (s.head.map (BitVec.ofInt 32))[t] = w
  rw [ptsN_eq_bytes 4 (e.hdp + BitVec.ofNat 64 (4 * t)) w]
  xstep Hc with Phd (v := w)
  all_goals try (rw [hadr])
  all_goals try pside
  ihave Phd := ptsN_of_bytes $$ Phd
  ihave L6 := Khd $$ %w Phd
  rw [← hw, List.set_getElem_self]
  rw [hwv] at hw
  subst hw
  have hv := hhd s.head[t] (List.getElem_mem htl)
  have r13 : (f2 .GPR)[13]!.setWidth 32 = BitVec.ofInt 32 s.head[t] := by
    xreg; apply BitVec.eq_of_toNat_eq; simp
  have g13 : gpr32 f2 13 = BitVec.ofInt 32 s.head[t] := by simp only [gpr32]; exact r13
  rw [show sp - 8 = sp - 8 from rfl]
  ihave L5 := ptsN_of_bytes $$ L5
  have hgd : s.head.getD t (-1) = s.head[t] := by simp [List.getD, htl]
  ihave C : ∀ (B' : List Byte) (F' : List (Nat × Nat)),
      ⌜XTL e.i { s with buf := B', «fix» := F' } ∧ ∀ x ∈ F', x.2 < s.pcMap.length⌝ -∗
      slots (sp - 240) 24 -∗ slots (sp - 48) 1 -∗ xjOs e.os -∗ xjBuf e.j B' -∗ xjFix e.j F' -∗
      ptsN (e.j + 336#64) (.own 1) rwPerm 8 pl -∗
      mblock pl s.ltype.length (List.map (BitVec.ofNat 8) s.ltype) -∗
      ptsN (e.j + 352#64) (.own 1) rwPerm 8 e.lfp -∗ mblock e.lfp (8 * e.i.lf.length) (wordsBytes e.i.lf) -∗
      ptsN e.j (.own 1) rwPerm 8 e.fp -∗
      xgW e (n - 5) (sp - 40) { s with buf := B', «fix» := F' } $$
      [Hs0 Hfb HPm HDE HGd HFl Pps Ppq Ms Mq L3 L4 L5 L6 L7 HV]
  · iintro %B' %F' %⟨hxt', hfx'⟩ H24 H1 Hos HB HF Ppl Ml L1 L2 Hfn
    ihave HL : xjLoop e s.head $$ [L1 L2 L3 L4 L5 L6 L7]
    · unfold xjLoop
      iexists nf, fl
      iframe L1 L2 L3 L4 L5 L6 L7
      ipureintro; exact ⟨hnfl, hhd⟩
    ihave HS : xjSt e.j e.pmp { s with buf := B', «fix» := F' } $$ [HB HPm HF HDE HGd HFl Pps Ppq Ppl Ms Mq Ml]
    · unfold xjSt xjTypes
      iframe HB HPm HF HDE HGd HFl
      isplitr
      · ipureintro; exact hfx'
      iexists ps, pq, pl
      iframe Pps Ppq Ppl Ms Mq Ml
      ipureintro; exact hinv
    ihave HW := xgl_close (e := e) (n := n - 30) (sp := sp - 240) (s := { s with buf := B', «fix» := F' })
      $$ [Hs0 Hos HS Hfn HL Hfb HV]
    · iframe Hs0 Hos HS Hfn HL Hfb HV
      isplitr
      · ipureintro; exact h8
      ipureintro; exact hxt'
    ihave Hb := (slots_split (a := sp - 240) (b := sp - 48) 24 1 (by bv_omega)).2 $$ [H24 H1]
    · iframe H24 H1
    iapply (xgW_pop (e := e) (sp := sp - 40) (n := n - 5) (s := { s with buf := B', «fix» := F' }) 25
      (by omega) (by bv_omega))
    rw [show sp - 40 - BitVec.ofNat 64 (8 * 25) = sp - 240 by bv_omega, show n - 5 - 25 = n - 30 by omega]
    iframe Hb HW
  have hsl : 264 ≤ sp.toNat := by omega
  ihave KK : (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40c2a8#64 ∧ (f' .GPR)[4]! = sp - 40 ∧ (f' .GPR)[3]! = e.j ∧
        (f' .GPR)[12]!.setWidth 32 = ccW cc ∧ (f' .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 t ∧
        (f' .GPR)[14]! = Gr[14]! ∧ (f' .GPR)[15]! = Gr[15]! ∧
        ¬ (0 ≤ s.head.getD t (-1) ∧ Jit.impliesF s.ltype (Jit.nfact e.i) (e.i.lf.getD t 0) = true)⌝ -∗
      ptsN (e.j + 336#64) (.own 1) rwPerm 8 pl -∗
      mblock pl s.ltype.length (List.map (BitVec.ofNat 8) s.ltype) -∗
      ptsN (e.j + 352#64) (.own 1) rwPerm 8 e.lfp -∗ mblock e.lfp (8 * e.i.lf.length) (wordsBytes e.i.lf) -∗
      ptsN e.j (.own 1) rwPerm 8 e.fp -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) ∧
    (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40c271#64 ∧ (f' .GPR)[4]! = sp - 40 ∧ (f' .GPR)[3]! = e.j ∧
        (f' .GPR)[12]!.setWidth 32 = ccW cc ∧ (f' .GPR)[13]!.setWidth 32 = BitVec.ofInt 32 s.head[t] ∧
        (f' .GPR)[14]! = Gr[14]! ∧ (f' .GPR)[15]! = Gr[15]! ∧
        (0 ≤ s.head.getD t (-1) ∧ Jit.impliesF s.ltype (Jit.nfact e.i) (e.i.lf.getD t 0) = true)⌝ -∗
      ptsN (e.j + 336#64) (.own 1) rwPerm 8 pl -∗
      mblock pl s.ltype.length (List.map (BitVec.ofNat 8) s.ltype) -∗
      ptsN (e.j + 352#64) (.own 1) rwPerm 8 e.lfp -∗ mblock e.lfp (8 * e.i.lf.length) (wordsBytes e.i.lf) -∗
      ptsN e.j (.own 1) rwPerm 8 e.fp -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) $$
    [C Hb H48 Hos HB HF P0 P1 P2 P3 S40 Hr Hk]
  · isplit
    · iintro %f' %⟨hc', hr', h4', h3', h12', h5', h14', h15', hnc⟩ Ppl Ml L1 L2 Hfn
      iapply (xgjp_fix (G0 := Gr) (bs := s.buf) (F := s.fix) hc' hr' h4' hal hsl h3' h12' h5' h14' h15'
        hcc (by omega) (by omega) hl) $$ Hc HR HΦ Hb H48 Hos HB HF
      iintro %f'' %⟨hc'', hr'', h4'', h14'', h15''⟩ Hb H48 Hos HB HF
      ihave HW := C $$ %_ %_ %⟨xgjp_xtl cc t hxt, ?_⟩ Hb H48 Hos HB HF Ppl Ml L1 L2 Hfn
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hfx x hx
        · rw [hxt.2.2.2.1, e.hfc]; exact ht
      rw [xgjp_model, if_neg hnc]
      iapply (xgjp_join (Gr := Gr) hc'' hr'' h4'' h14'' h15'' hpm (by omega) hn8) $$ Hc P3 P2 P1 P0 S40 Hr Hk HW
    · iintro %f' %⟨hc', hr', h4', h3', h12', h13', h14', h15', hcd⟩ Ppl Ml L1 L2 Hfn
      have hd0 : 0 ≤ s.head[t] := by rw [← hgd]; exact hcd.1
      iapply (xgjp_patch (G0 := Gr) (bs := s.buf) hc' hr' h4' hal hsl h3' h12' h13' h14' h15'
        hcc hd0 hl) $$ Hc HR HΦ Hb H48 Hos HB
      iintro %f'' %⟨hc'', hr'', h4'', h14'', h15''⟩ Hb H48 Hos HB
      ihave HF := HF
      ihave HW := C $$ %_ %s.fix %⟨XTL.mono hxt (by rw [xgjpW_len]; simp), hfx⟩ Hb H48 Hos HB HF Ppl Ml L1 L2 Hfn
      rw [xgjp_model, if_pos hcd, hgd]
      iapply (xgjp_join (Gr := Gr) hc'' hr'' h4'' h14'' h15'' hpm (by omega) hn8) $$ Hc P3 P2 P1 P0 S40 Hr Hk HW
  xstep Hc
  rw [g13, xgjp_msb _ hv.1 hv.2] at hsf
  xstep Hc
  have k3 : (f .GPR)[3]! = e.j := by xreg; exact q3
  have k4 : (f .GPR)[4]! = sp - 40 := by xreg; exact q4
  have k5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 t := by xreg; exact q5
  have k12 : (f .GPR)[12]!.setWidth 32 = ccW cc := by xreg; exact q12
  have k13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofInt 32 s.head[t] := by
    xreg; apply BitVec.eq_of_toNat_eq; simp
  have k14 : (f .GPR)[14]! = Gr[14]! := by xreg; exact q14
  have k15 : (f .GPR)[15]! = Gr[15]! := by xreg; exact q15
  have k0 : (f .GPR)[0]! = BitVec.ofNat 64 t := by xreg
  split at hrip
  · rename_i hneg
    have hb1 : ∀ b : Bool, BitVec.ofBool b = 1#1 → b = true := by decide
    have hn0 : s.head[t] < 0 := of_decide_eq_true (hb1 _ hneg)
    icases KK with ⟨KK, -⟩
    iapply KK $$ %f %⟨hcfg, hrip, k4, k3, k12, k5, k14, k15, fun h => by rw [hgd] at h; omega⟩ Ppl Ml L1 L2 Hfn
  rename_i hpos
  have hp0 : 0 ≤ s.head[t] := by
    refine Int.not_lt.1 fun h => hpos ?_
    rw [decide_eq_true h]; rfl
  clear hgpr g13 r13 hzf hsf hpf hcf hof
  generalize hG3 : f .GPR = G3 at *
  -- the facts of `t`
  rw [ptsN_eq_bytes 8 (e.j + 352#64)]
  xstep Hc with L1 (v := e.lfp)
  all_goals try (rw [k3])
  all_goals try mside
  xstep Hc
  have hlt : t < e.i.lf.length := by rw [e.hlfl]; exact ht
  ihave ⟨Plf, Klf⟩ := xgl_mset64 hlt $$ L2
  have hlv : e.i.lf.getD t 0 = e.i.lf[t] := by simp [List.getD, hlt]
  generalize hw2 : e.i.lf[t] = w2 at hlv ⊢
  have hadr2 : e.lfp + BitVec.ofNat 64 t <<< 3#2 = e.lfp + BitVec.ofNat 64 (8 * t) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft]; omega
  rw [ptsN_eq_bytes 8 (e.lfp + BitVec.ofNat 64 (8 * t)) w2]
  xstep Hc with Plf (v := w2)
  all_goals try (rw [k0, hadr2])
  all_goals try mside
  ihave Plf := ptsN_of_bytes $$ Plf
  ihave L2 := Klf $$ %w2 Plf
  rw [← hw2, List.set_getElem_self]
  rw [ptsN_eq_bytes 8 e.j]
  xstep Hc with Hfn (v := e.fp)
  all_goals try (rw [k3])
  all_goals try mside
  rw [ptsN_eq_bytes 4 (e.fp + 20#64)]
  xstep Hc with Pnl (v := BitVec.ofNat 32 e.fi.fc.nlocals)
  all_goals try pside
  have c0 : gpr32 f 0 = BitVec.ofNat 32 e.fi.fc.nlocals := by
    simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp
  have c6 : gpr32 f 6 = BitVec.ofNat 32 16 := by simp only [gpr32]; xreg; rfl
  xstep Hc
  have c0' : gpr32 f 0 = BitVec.ofNat 32 e.fi.fc.nlocals := by
    simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp
  have c6' : gpr32 f 6 = BitVec.ofNat 32 16 := by simp only [gpr32]; xreg; rfl
  rw [c0, c6] at hzf hsf hof
  xstep Hc
  rw [c0', c6'] at hgpr
  simp only [xgl_le_iff (show e.fi.fc.nlocals < 2 ^ 28 by omega) (show 16 < 2 ^ 28 by omega)] at hgpr
  rw [show (if e.fi.fc.nlocals ≤ 16 then BitVec.ofNat 32 e.fi.fc.nlocals else BitVec.ofNat 32 16) =
    BitVec.ofNat 32 (min e.fi.fc.nlocals 16) by split <;> (congr 1; omega)] at hgpr
  have g0 : gpr32 f 0 = BitVec.ofNat 32 e.fi.fc.nlocals := by
    simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [g0] at hzf hsf
  xstep Hc
  have m3 : (f .GPR)[3]! = e.j := by xreg; exact k3
  have m4 : (f .GPR)[4]! = sp - 40 := by xreg; exact k4
  have m5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 t := by xreg; exact k5
  have m12 : (f .GPR)[12]!.setWidth 32 = ccW cc := by xreg; exact k12
  have m13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofInt 32 s.head[t] := by xreg; exact k13
  have m14 : (f .GPR)[14]! = Gr[14]! := by xreg; exact k14
  have m15 : (f .GPR)[15]! = Gr[15]! := by xreg; exact k15
  have m6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 (min e.fi.fc.nlocals 16) := by
    xreg; apply BitVec.eq_of_toNat_eq; simp
  have m7 : (f .GPR)[7]! = w2 := by xreg
  have hnf : Jit.nfact e.i = min e.fi.fc.nlocals 16 := by simp [Jit.nfact, Jit.NFACT, e.hfc]
  clear hgpr
  generalize hG4 : f .GPR = G4 at *
  have hmsb : (BitVec.ofNat 32 e.fi.fc.nlocals).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega
  simp only [xgjf_z (show e.fi.fc.nlocals < 2 ^ 32 by omega), hmsb] at hrip
  split at hrip
  · rename_i hjle
    have hnl0 : e.fi.fc.nlocals = 0 := by
      rcases hjle with h | h
      · exact of_decide_eq_true ((by decide : ∀ b : Bool, BitVec.ofBool b = 1#1 → b = true) _ h)
      · exact absurd rfl h
    subst hG4
    icases KK with ⟨-, KK⟩
    iapply KK $$ %f %⟨hcfg, hrip, m4, m3, m12, m13, m14, m15, by rw [hgd]; exact hp0,
      by rw [hnf, hnl0]; rfl⟩ Ppl Ml L1 L2 Hfn
  rename_i hjle
  have hnl0 : e.fi.fc.nlocals ≠ 0 := by intro h0; apply hjle; left; simp [h0]
  xstep Hc
  xstep Hc
  have hM : min e.fi.fc.nlocals 16 ≤ s.ltype.length := by rw [hxt.2.2.1, e.hfc]; omega
  have hltb := hinv.2.2.2.2.2.1
  iapply (xgjp_fl (E := E) (Φ := Φ) (G0 := f .GPR) (j := e.j) (pl := pl) (lt := s.ltype)
    (M := min e.fi.fc.nlocals 16) (fct := w2) (by omega) hM hltb (by xreg; exact m3) (by xreg; exact m6)
    (by xreg; exact m7) (min e.fi.fc.nlocals 16 - 1) 0 f (by omega) (fun _ h => absurd h (Nat.not_lt_zero _))
    hcfg hrip (by xreg) (fun _ _ => rfl)) $$ Hc Ppl Ml
  unfold xgjfK
  iintro %f' %⟨hcfg', hor, hG'⟩ Ppl Ml
  have p3 : (f' .GPR)[3]! = e.j := by rw [hG' 3 (by simp [xgjfC])]; xreg; exact m3
  have p4 : (f' .GPR)[4]! = sp - 40 := by rw [hG' 4 (by simp [xgjfC])]; xreg; exact m4
  have p5 : (f' .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 t := by rw [hG' 5 (by simp [xgjfC])]; xreg; exact m5
  have p12 : (f' .GPR)[12]!.setWidth 32 = ccW cc := by rw [hG' 12 (by simp [xgjfC])]; xreg; exact m12
  have p13 : (f' .GPR)[13]!.setWidth 32 = BitVec.ofInt 32 s.head[t] := by
    rw [hG' 13 (by simp [xgjfC])]; xreg; exact m13
  have p14 : (f' .GPR)[14]! = Gr[14]! := by rw [hG' 14 (by simp [xgjfC])]; xreg; exact m14
  have p15 : (f' .GPR)[15]! = Gr[15]! := by rw [hG' 15 (by simp [xgjfC])]; xreg; exact m15
  rcases hor with ⟨hr', hT⟩ | ⟨hr', hF'⟩
  · icases KK with ⟨-, KK⟩
    iapply KK $$ %f' %⟨hcfg', hr', p4, p3, p12, p13, p14, p15, by rw [hgd]; exact hp0,
      by rw [hnf, hlv]; exact hT⟩ Ppl Ml L1 L2 Hfn
  · icases KK with ⟨KK, -⟩
    iapply KK $$ %f' %⟨hcfg', hr', p4, p3, p12, p5, p14, p15,
      fun h => by rw [hnf, hlv, hF'] at h; exact Bool.false_ne_true h.2⟩ Ppl Ml L1 L2 Hfn

end SafeJIT.X86.Sep
