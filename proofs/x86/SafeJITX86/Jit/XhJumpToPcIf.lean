import SafeJITX86.SpecParam
import SafeJITX86.Jit.PutBase
import SafeJITX86.Jit.Intf.XGen

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `jump_to_pc_if`, `0x40bbd0`–`0x40bc52`. -/
def xjpCode : List Byte :=
  [0x41, 0x55, 0x41, 0x54, 0x41, 0x89, 0xf4, 0x55, 0x89, 0xd5, 0x53, 0x48, 0x89, 0xfb, 0x48, 0x83,
   0xec, 0x08, 0x48, 0x63, 0x57, 0x28, 0x48, 0x8b, 0x7f, 0x20, 0x3b, 0x53, 0x2c, 0x74, 0x31, 0x4c,
   0x8d, 0x2c, 0xd7, 0x44, 0x89, 0xe6, 0x48, 0x89, 0xdf, 0xe8, 0x52, 0xfe, 0xff, 0xff, 0x48, 0x8b,
   0x53, 0x20, 0x41, 0x89, 0x45, 0x00, 0x48, 0x63, 0x43, 0x28, 0x8d, 0x48, 0x01, 0x89, 0x4b, 0x28,
   0x89, 0x6c, 0xc2, 0x04, 0x48, 0x83, 0xc4, 0x08, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0xc3, 0x90,
   0x85, 0xd2, 0x75, 0x24, 0xbe, 0x00, 0x02, 0x00, 0x00, 0xba, 0x40, 0x00, 0x00, 0x00, 0x89, 0x53,
   0x2c, 0xe8, 0x7a, 0xda, 0xff, 0xff, 0x48, 0x63, 0x53, 0x28, 0x48, 0x89, 0x43, 0x20, 0x48, 0x89,
   0xc7, 0xeb, 0xac, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x01, 0xd2, 0x48, 0x63, 0xf2, 0x48, 0xc1, 0xe6,
   0x03, 0xeb, 0xdb]

variable [G : EngineGS] {E : CoPset} {Φ : Byte → IP}

theorem xjp_code : textCode ⊢ codeAt 0x40bbd0#64 xjpCode := textCode_code (by decide +kernel)

theorem xjp_jexec (cc : Option Nat) (t : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.jumpToPcIf cc t) i s).2 = { s with
      buf := s.buf ++ Jit.branchFwdB cc
      fix := s.fix ++ [((s.buf ++ Jit.branchFwdB cc).length - 4, t)] } := by
  simp [Jit.jumpToPcIf, Jit.jexec_bind, Jit.jexec_branchFwdB]
  rfl

theorem xjp_open (sp : Addr) : slots (sp - 256) 32 ⊢ slots (sp - 256) 26 ∗ slots (sp - 48) 1 ∗
    slots (sp - 40) 1 ∗ slots (sp - 32) 1 ∗ slots (sp - 24) 1 ∗ slots (sp - 16) 1 ∗ slots (sp - 8) 1 := by
  iintro H
  ihave ⟨H, H1⟩ := (slots_split (b := sp - 48) 26 6 (by bv_omega)).1 $$ H
  ihave ⟨H1, H2⟩ := (slots_split (b := sp - 40) 1 5 (by bv_omega)).1 $$ H1
  ihave ⟨H2, H3⟩ := (slots_split (b := sp - 32) 1 4 (by bv_omega)).1 $$ H2
  ihave ⟨H3, H4⟩ := (slots_split (b := sp - 24) 1 3 (by bv_omega)).1 $$ H3
  ihave ⟨H4, H5⟩ := (slots_split (b := sp - 16) 1 2 (by bv_omega)).1 $$ H4
  ihave ⟨H5, H6⟩ := (slots_split (b := sp - 8) 1 1 (by bv_omega)).1 $$ H5
  iframe

theorem xjp_close (sp : Addr) : ⊢ slots (sp - 256) 26 -∗ slots (sp - 48) 1 -∗
    slots (sp - 40) 1 -∗ slots (sp - 32) 1 -∗ slots (sp - 24) 1 -∗ slots (sp - 16) 1 -∗ slots (sp - 8) 1 -∗
    slots (sp - 256) 32 := by
  iintro H H1 H2 H3 H4 H5 H6
  ihave H := slots_cat 26 1 (b := sp - 48) (by bv_omega) $$ H H1
  ihave H := slots_cat 27 1 (b := sp - 40) (by bv_omega) $$ H H2
  ihave H := slots_cat 28 1 (b := sp - 32) (by bv_omega) $$ H H3
  ihave H := slots_cat 29 1 (b := sp - 24) (by bv_omega) $$ H H4
  ihave H := slots_cat 30 1 (b := sp - 16) (by bv_omega) $$ H H5
  iapply slots_cat 31 1 (b := sp - 8) (by bv_omega) $$ H H6

theorem xjp_fixW (F : List (Nat × Nat)) (a t : Nat) :
    xjI32 (xjFixW (F ++ [(a, t)])) = xjI32 (xjFixW F) ++ bytesOf 4 (BitVec.ofNat 32 a) ++
      bytesOf 4 (BitVec.ofNat 32 t) := by
  simp [xjFixW, xjI32, List.flatMap_append]

theorem xjp_fixW_len (F : List (Nat × Nat)) : (xjI32 (xjFixW F)).length = 8 * F.length := by
  induction F with
  | nil => rfl
  | cons x F ih => simp_all [xjFixW, xjI32]; omega


section tail
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 8000000 in
theorem xjp_tail {G0 : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp j fp : Addr} {os : OS}
    {bs : List Byte} {F : List (Nat × Nat)} {cap : Nat} {cc : Option Nat} {t : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bbef#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hal : sp.toNat % 16 = 8) (hsl : 264 ≤ sp.toNat)
    (h3 : (f .GPR)[3]! = j) (h7 : (f .GPR)[7]! = fp) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 F.length)
    (h12 : (f .GPR)[12]!.setWidth 32 = match cc with | none => 0xffffffff#32 | some c => BitVec.ofNat 32 c)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 t)
    (h14 : (f .GPR)[14]! = G0[14]!) (h15 : (f .GPR)[15]! = G0[15]!)
    (hcc : ∀ c, cc = some c → c < 16) (hF : F.length < cap) (hcap : cap < 2 ^ 28)
    (hl : bs.length + 1024 < 2 ^ 29) :
    ⊢ codeAt 0x40bbd0#64 xjpCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 240) 24 -∗ slots (sp - 48) 1 -∗
      xjOs os -∗ xjBuf j bs -∗
      ptsN (j + 32#64) (.own 1) rwPerm 8 fp -∗ ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 F.length) -∗
      ptsN (j + 44#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf fp (8 * cap) (xjI32 (xjFixW F)) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40bc14#64 ∧ (f' .GPR)[4]! = sp - 40 ∧ (f' .GPR)[14]! = G0[14]! ∧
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
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40bbfe#64 := ⟨_, rfl⟩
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
  have hFl := xjp_fixW_len F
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
  rw [xjp_fixW]
  subst ha32
  iapply K $$ %f %⟨hcfg, hrip, by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q4],
    by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q14],
    by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q15]⟩ Hs H0 Hos HB Fp Fn Fc Fb
end tail

def xjpCap (n : Nat) : Nat := if n = 0 then 64 else 2 * n

section grow
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 8000000 in
theorem xjp_g2 {f : Regs} {pm : Perm} {sp j fp : Addr} {os : OS} {F : List (Nat × Nat)} {c cap0 : Nat}
    {wc : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bc2e#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h3 : (f .GPR)[3]! = j) (h7 : (f .GPR)[7]! = fp) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 c)
    (h6 : (f .GPR)[6]! = BitVec.ofNat 64 (8 * c)) (hc : F.length ≤ c) (hc0 : 0 < c) (hc1 : c < 2 ^ 28) :
    ⊢ codeAt 0x40bbd0#64 xjpCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 192) 18 -∗ slots (sp - 48) 1 -∗
      xjOs os -∗
      ptsN (j + 32#64) (.own 1) rwPerm 8 fp -∗ ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 F.length) -∗
      ptsN (j + 44#64) (.own 1) rwPerm 4 wc -∗ gbuf fp cap0 (xjI32 (xjFixW F)) -∗
      (∀ f' (fp' : Addr), ⌜Cfg f' ∧ f' .RIP = 0x40bbef#64 ∧ (f' .GPR)[4]! = sp - 40 ∧ (f' .GPR)[3]! = j ∧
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
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40bc36#64 := ⟨_, rfl⟩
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
  have hFl := xjp_fixW_len F
  have M := xp_xrealloc_os (os := os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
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
  have hp : Cfg f ∧ f .RIP = 0x40bbef#64 ∧ (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[3]! = j ∧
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
theorem xjp_grow {f : Regs} {pm : Perm} {sp j fp : Addr} {os : OS} {F : List (Nat × Nat)}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bc20#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h3 : (f .GPR)[3]! = j) (h7 : (f .GPR)[7]! = fp) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 F.length)
    (hF : F.length < 2 ^ 27) :
    ⊢ codeAt 0x40bbd0#64 xjpCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 192) 18 -∗ slots (sp - 48) 1 -∗
      xjOs os -∗
      ptsN (j + 32#64) (.own 1) rwPerm 8 fp -∗ ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 F.length) -∗
      ptsN (j + 44#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 F.length) -∗
      gbuf fp (8 * F.length) (xjI32 (xjFixW F)) -∗
      (∀ f' (fp' : Addr), ⌜Cfg f' ∧ f' .RIP = 0x40bbef#64 ∧ (f' .GPR)[4]! = sp - 40 ∧ (f' .GPR)[3]! = j ∧
          (f' .GPR)[7]! = fp' ∧ (f' .GPR)[2]! = BitVec.ofNat 64 F.length ∧
          ∀ i ∈ [5, 12, 14, 15], (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        slots (sp - 192) 18 -∗ slots (sp - 48) 1 -∗ xjOs os -∗
        ptsN (j + 32#64) (.own 1) rwPerm 8 fp' -∗
        ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 F.length) -∗
        ptsN (j + 44#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (xjpCap F.length)) -∗
        gbuf fp' (8 * xjpCap F.length) (xjI32 (xjFixW F)) -∗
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
    have hp := xjp_g2 (E := E) (Φ := Φ) (os := os) (pm := pm) (sp := sp) (j := j) (fp := fp) (F := F)
      (c := 64) (cap0 := 8 * F.length) (wc := BitVec.ofNat 32 F.length) hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
      (by omega) (by omega) (by omega)
    iapply hp $$ Hc HR HΦ Hs S48 Hos Fp Fn Fc Fb
    iintro %f' %fp' %⟨h1, h2', h3', h4', h5', h6', hk⟩
    have hc : xjpCap F.length = 64 := by simp [xjpCap, hn]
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
    have hp := xjp_g2 (E := E) (Φ := Φ) (os := os) (pm := pm) (sp := sp) (j := j) (fp := fp) (F := F)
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
    have hc : xjpCap F.length = 2 * F.length := by simp [xjpCap, hn]
    rw [hc]
    iapply K $$ %f' %fp' %⟨h1, h2', h3', h4', h5', h6', fun i hi => by
      rw [hk i hi, hgpr]
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]⟩
end grow

section epi
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

set_option maxHeartbeats 8000000 in
theorem xjp_end {Gr : Vector (BitVec 64) 16} {f : Regs} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bc14#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x40bbd0#64 xjpCode -∗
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
end epi

section post
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

theorem xjp_post {j pmp fp : Addr} {s : Jit.JS} {cc : Option Nat} {t cap : Nat}
    (hpF : ∀ x ∈ s.fix, x.2 < s.pcMap.length) (ht : t < s.pcMap.length) (ht' : t < 2 ^ 31)
    (hF : s.fix.length + 1 < 2 ^ 27) (hf3 : ∀ f ∈ s.fix, f.1 < 2 ^ 31 ∧ f.2 < 2 ^ 31)
    (hcap : cap ≤ max 64 (2 * (s.fix.length + 1))) (hl : s.buf.length + 1024 < 2 ^ 29) :
    ⊢ xjBuf j (s.buf ++ Jit.branchFwdB cc) -∗ xjPcMap j pmp s.pcMap -∗
      ptsN (j + 32#64) (.own 1) rwPerm 8 fp -∗
      ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (s.fix.length + 1)) -∗
      ptsN (j + 44#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗
      gbuf fp (8 * cap) (xjI32 (xjFixW (s.fix ++ [((s.buf ++ Jit.branchFwdB cc).length - 4, t)]))) -∗
      xjDE j s.deoptExit s.epilogue -∗ xjGuards j s.guards s.nguardsTotal -∗
      xjTypes j s.stype s.ssrc s.ltype -∗ xjFailed j s.failed -∗
      xjSt j pmp { s with
        buf := s.buf ++ Jit.branchFwdB cc
        fix := s.fix ++ [((s.buf ++ Jit.branchFwdB cc).length - 4, t)] } := by
  iintro HB HP Fp Fn Fc Fb HD HG HT HF
  unfold xjSt xjFix
  have hbf : (Jit.branchFwdB cc).length ≤ 6 := by cases cc <;> simp [Jit.branchFwdB, Jit.le32]
  isplitr
  · ipureintro
    intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hpF x hx
    · exact ht
  isplitl [HB]
  · iexact HB
  isplitl [HP]
  · iexact HP
  isplitl [Fp Fn Fc Fb]
  · iexists fp
    iexists cap
    simp only [List.length_append, List.length_singleton]
    isplitr
    · ipureintro
      refine ⟨hcap, by omega, ?_⟩
      intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hf3 x hx
      · simp; omega
    iframe
  iframe
end post

section fin
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 8000000 in
theorem xjp_fin {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp j fp pmp ra : Addr} {os : OS}
    {dq' : DFrac} {pm' : Perm} {s : Jit.JS} {cap : Nat} {cc : Option Nat} {t : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bbef#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hal : sp.toNat % 16 = 8) (hsl : 264 ≤ sp.toNat) (hpr' : pm'.r = true)
    (h3 : (f .GPR)[3]! = j) (h7 : (f .GPR)[7]! = fp) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.fix.length)
    (h12 : (f .GPR)[12]!.setWidth 32 = match cc with | none => 0xffffffff#32 | some c => BitVec.ofNat 32 c)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 t)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!)
    (hcc : ∀ c, cc = some c → c < 16) (hFc : s.fix.length < cap) (hcap : cap < 2 ^ 28)
    (hcapm : cap ≤ max 64 (2 * (s.fix.length + 1)))
    (hl : s.buf.length + 1024 < 2 ^ 29) (hpF : ∀ x ∈ s.fix, x.2 < s.pcMap.length) (ht : t < s.pcMap.length)
    (ht' : t < 2 ^ 31) (hF : s.fix.length + 1 < 2 ^ 27) (hf3 : ∀ f ∈ s.fix, f.1 < 2 ^ 31 ∧ f.2 < 2 ^ 31) :
    ⊢ codeAt 0x40bbd0#64 xjpCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 256) 26 -∗ slots (sp - 48) 1 -∗
      slots (sp - 40) 1 -∗
      bytesQ (sp - 32) (.own 1) rwPerm (bytesOf 8 Gr[3]!) -∗ bytesQ (sp - 24) (.own 1) rwPerm (bytesOf 8 Gr[5]!) -∗
      bytesQ (sp - 16) (.own 1) rwPerm (bytesOf 8 Gr[12]!) -∗ bytesQ (sp - 8) (.own 1) rwPerm (bytesOf 8 Gr[13]!) -∗
      bytesQ sp dq' pm' (qword ra) -∗ xjOs os -∗ xjBuf j s.buf -∗ xjPcMap j pmp s.pcMap -∗
      ptsN (j + 32#64) (.own 1) rwPerm 8 fp -∗ ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.fix.length) -∗
      ptsN (j + 44#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf fp (8 * cap) (xjI32 (xjFixW s.fix)) -∗
      xjDE j s.deoptExit s.epilogue -∗ xjGuards j s.guards s.nguardsTotal -∗
      xjTypes j s.stype s.ssrc s.ltype -∗ xjFailed j s.failed -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(slots (sp - 256) 32 ∗ xjOs os ∗ xjSt j pmp { s with
        buf := s.buf ++ Jit.branchFwdB cc
        fix := s.fix ++ [((s.buf ++ Jit.branchFwdB cc).length - 4, t)] })) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs R0 Pd S3 S2 S1 S0 Hra Hos HB HP Fp Fn Fc Fb HD HGd HT HFl K
  ihave ⟨Hs2, Hs⟩ := (slots_split (b := sp - 240) 2 24 (by bv_omega)).1 $$ Hs
  have T := xjp_tail (G0 := Gr) (E := E) (Φ := Φ) (pm := pm) (os := os) (bs := s.buf) (F := s.fix)
    (cap := cap) (cc := cc) (t := t) hcfg hrip h4 hal hsl h3 h7 h2 h12 h5 h14 h15 hcc hFc hcap hl
  iapply T $$ Hc HR HΦ Hs R0 Hos HB Fp Fn Fc Fb
  iintro %f2 %⟨hcfg2, hrip2, h42, h142, h152⟩ Hs R0 Hos HB Fp Fn Fc Fb
  have E2 := xjp_end (Gr := Gr) (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') hcfg2 hrip2 h42 h142 h152 hpr'
  iapply E2 $$ Hc S3 S2 S1 S0 Hra
  iintro %f3 %hret S3 S2 S1 S0 Hra
  ihave Hs := slots_cat 2 24 (b := sp - 240) (by bv_omega) $$ Hs2 Hs
  ihave Hs := xjp_close sp $$ Hs R0 Pd S3 S2 S1 S0
  ihave Hst := xjp_post (cc := cc) (cap := cap) hpF ht ht' hF hf3 hcapm hl $$ HB HP Fp Fn Fc Fb HD HGd HT HFl
  iapply K $$ %f3 %hret [Hs Hos Hst] Hra
  dsimp only
  iframe
end fin

section unf
variable [J : SafeJIT.Sep.JitModel]
theorem xjp_unSt {j pmp : Addr} {s : Jit.JS} : xjSt j pmp s ⊢ iprop(⌜∀ x ∈ s.fix, x.2 < s.pcMap.length⌝ ∗
    xjBuf j s.buf ∗ xjPcMap j pmp s.pcMap ∗ xjFix j s.fix ∗ xjDE j s.deoptExit s.epilogue ∗
    xjGuards j s.guards s.nguardsTotal ∗ xjTypes j s.stype s.ssrc s.ltype ∗ xjFailed j s.failed) := by
  unfold xjSt; exact .rfl
theorem xjp_unFix {j : Addr} {F : List (Nat × Nat)} : xjFix j F ⊢ iprop(∃ (p : Addr) (cap : Nat),
  ⌜cap ≤ max 64 (2 * F.length) ∧ F.length < 2 ^ 27 ∧ ∀ f ∈ F, f.1 < 2 ^ 31 ∧ f.2 < 2 ^ 31⌝ ∗
  ptsN (j + 32#64) (.own 1) rwPerm 8 p ∗ ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 F.length) ∗
  ptsN (j + 44#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ gbuf p (8 * cap) (xjI32 (xjFixW F))) := by
  unfold xjFix; exact .rfl
end unf

section main
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 8000000 in
spec_holds xh_jump_to_pc_if_spec := by
  replace hrip : f .RIP = 0x40bbd0#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #HR #HΦ Hs Hos HS Hra K
  ihave #Hc := (rtCtx_text.trans xjp_code) $$ HR
  rw [xjp_jexec]
  ihave HS := xjp_unSt $$ HS
  icases HS with ⟨%hpF, HB, HP, HF, HD, HGd, HT, HFl⟩
  ihave HF := xjp_unFix $$ HF
  icases HF with ⟨%fp, %fcap, %⟨hf1, hf2, hf3⟩, Fp, Fn, Fc, Fb⟩
  ihave ⟨%hbl, Fb⟩ := xp_gbuf_len $$ Fb
  rw [xjp_fixW_len] at hbl
  ihave ⟨Hs, R0, Pd, S3, S2, S1, S0⟩ := xjp_open sp $$ Hs
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S0
  ihave ⟨⟨%w1, S1⟩, -⟩ := slots_succ.1 $$ S1
  ihave ⟨⟨%w2, S2⟩, -⟩ := slots_succ.1 $$ S2
  ihave ⟨⟨%w3, S3⟩, -⟩ := slots_succ.1 $$ S3
  rw [ptsN_eq_bytes 8 (sp - 8) w0, ptsN_eq_bytes 8 (sp - 16) w1, ptsN_eq_bytes 8 (sp - 24) w2,
    ptsN_eq_bytes 8 (sp - 32) w3]
  obtain ⟨b0, hb0⟩ : ∃ v : BitVec 64, v = Gr[13]! := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ v : BitVec 64, v = Gr[12]! := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ v : BitVec 64, v = Gr[5]! := ⟨_, rfl⟩
  obtain ⟨b3, hb3⟩ : ∃ v : BitVec 64, v = Gr[3]! := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 b0)
  all_goals try (rw [show Gr[4]! - 8 = sp - 8 by rw [hsp]])
  all_goals try (subst hb0; mside)
  xstep Hc with S1 writes (bytesOf 8 b1)
  all_goals try (rw [show Gr[4]! - 8 - 8 = sp - 16 by rw [hsp]; bv_omega])
  all_goals try (subst hb1; mside)
  have hesi : gpr32 f 6 = BitVec.setWidth 32 Gr[6]! := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  xstep Hc
  xstep Hc with S2 writes (bytesOf 8 b2)
  all_goals try (rw [show Gr[4]! - 8 - 8 - 8 = sp - 24 by rw [hsp]; bv_omega])
  all_goals try (subst hb2; mside)
  have hedx : gpr32 f 2 = BitVec.setWidth 32 Gr[2]! := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  xstep Hc
  xstep Hc with S3 writes (bytesOf 8 b3)
  all_goals try (rw [show Gr[4]! - 8 - 8 - 8 - 8 = sp - 32 by rw [hsp]; bv_omega])
  all_goals try (subst hb3; mside)
  xstep Hc
  xstep Hc
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have c4 : G1[4]! = sp - 40 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have c3 : G1[3]! = j := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h7]
  have c7 : G1[7]! = j := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  have hsw : ∀ x : BitVec 64, BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 x)) =
      BitVec.setWidth 32 x := by intro x; bv_decide
  have c12 : G1[12]!.setWidth 32 = Gr[6]!.setWidth 32 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hesi]
    rw [hsw]
  have c5 : G1[5]!.setWidth 32 = BitVec.ofNat 32 t := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hedx]
    rw [hsw]; exact h2
  have c14 : G1[14]! = Gr[14]! := by rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have c15 : G1[15]! = Gr[15]! := by rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]
  clear e1 hesi hedx
  rw [ptsN_eq_bytes 4 (j + 40#64) (BitVec.ofNat 32 s.fix.length), ptsN_eq_bytes 8 (j + 32#64) fp,
    ptsN_eq_bytes 4 (j + 44#64) (BitVec.ofNat 32 fcap)]
  xstep Hc with Fn (v := BitVec.ofNat 32 s.fix.length)
  all_goals try (rw [c7])
  all_goals try pside
  xstep Hc with Fp (v := fp)
  all_goals try (rw [c7])
  all_goals try pside
  have hd : gpr32 f 2 = BitVec.ofNat 32 s.fix.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Fc (v := BitVec.ofNat 32 fcap)
  all_goals try (rw [c3])
  all_goals try pside
  xstep Hc
  rw [hd] at hrip
  have hFl : s.fix.length < 2 ^ 27 := hf2
  have hcl : fcap < 2 ^ 28 := by have := hf1; simp only [Nat.max_def] at this; split at this <;> omega
  by_cases heq : s.fix.length = fcap
  · subst heq
    simp at hrip
    subst hb0 hb1 hb2 hb3
    ihave Fn := ptsN_of_bytes $$ Fn
    ihave Fp := ptsN_of_bytes $$ Fp
    ihave Fc := ptsN_of_bytes $$ Fc
    ihave ⟨Hs8, Hs⟩ := (slots_split (b := sp - 192) 8 18 (by bv_omega)).1 $$ Hs
    have Gw := xjp_grow (E := E) (Φ := Φ) (pm := pm) (os := os) (sp := sp) (j := j) (fp := fp) (F := s.fix)
      hcfg hrip (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, c4])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, c3]; try rfl)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; try rfl)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
          rw [cs_sext_ofNat (by omega)])
      hFl
    iapply Gw $$ Hc HR HΦ Hs R0 Hos Fp Fn Fc Fb
    iintro %f2 %fp2 %⟨hcfg2, hrip2, h42, h32, h72, h22, hk⟩ Hs R0 Hos Fp Fn Fc Fb
    ihave Hs := slots_cat 8 18 (b := sp - 192) (by bv_omega) $$ Hs8 Hs
    have hk' : ∀ i ∈ [5, 12, 14, 15], (f2 .GPR)[i]! = G1[i]! := fun i hi => by
      rw [hk i hi, hgpr]
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
    have F := xjp_fin (Gr := Gr) (E := E) (Φ := Φ) (pm := pm) (os := os) (pmp := pmp) (ra := ra) (dq' := dq')
      (pm' := pm') (sp := sp) (j := j) (fp := fp2) (s := s) (cap := xjpCap s.fix.length) (cc := cc) (t := t)
      hcfg2 hrip2 h42 hal hsl hpr' h32 h72 h22
      (by rw [hk' 12 (by simp)]; exact c12.trans h6)
      (by rw [hk' 5 (by simp)]; exact c5)
      (by rw [hk' 14 (by simp)]; exact c14)
      (by rw [hk' 15 (by simp)]; exact c15)
      hcc (by unfold xjpCap; split <;> omega) (by unfold xjpCap; split <;> omega)
      (by unfold xjpCap; split <;> simp only [Nat.max_def] <;> split <;> omega)
      hl hpF ht ht' hF hf3
    iapply F $$ Hc HR HΦ Hs R0 Pd S3 S2 S1 S0 Hra Hos HB HP Fp Fn Fc Fb HD HGd HT HFl K
  · have hlt : s.fix.length < fcap := by omega
    have hne : (BitVec.ofNat 32 s.fix.length - BitVec.ofNat 32 fcap == 0) = false := by
      have hn : BitVec.ofNat 32 s.fix.length ≠ BitVec.ofNat 32 fcap := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have key : ∀ a b : BitVec 32, a ≠ b → (a - b == 0) = false := by
        intro a b h; rw [beq_eq_false_iff_ne]; intro h2; apply h; bv_omega
      exact key _ _ hn
    rw [hne] at hrip
    simp at hrip
    have F := xjp_fin (Gr := Gr) (E := E) (Φ := Φ) (pm := pm) (os := os) (pmp := pmp) (ra := ra) (dq' := dq')
      (pm' := pm') (sp := sp) (j := j) (fp := fp) (s := s) (cap := fcap) (cc := cc) (t := t) hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, c4])
      hal hsl hpr'
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, c3]; try rfl)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; try rfl)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
          rw [cs_sext_ofNat (by omega)])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact c12.trans h6)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact c5)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, c14])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, c15])
      hcc hlt hcl (by simp only [Nat.max_def] at hf1 ⊢; split at hf1 <;> split <;> omega)
      hl hpF ht ht' hF hf3
    subst hb0 hb1 hb2 hb3
    ihave Fn := ptsN_of_bytes $$ Fn
    ihave Fp := ptsN_of_bytes $$ Fp
    ihave Fc := ptsN_of_bytes $$ Fc
    iapply F $$ Hc HR HΦ Hs R0 Pd S3 S2 S1 S0 Hra Hos HB HP Fp Fn Fc Fb HD HGd HT HFl K
end main

end SafeJIT.X86.Sep
