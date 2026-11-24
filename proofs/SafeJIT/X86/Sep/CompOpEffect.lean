/-
`emit_op_effect.isra.0(c, op, pops, pushes)` (at `0x401a80`, `src/compiler.c`) in the separation
logic: record the op position, `emit_byte(op)`, store the depth and jump-target flag, update the
stack depth (a syntax error past `30000`) and its maximum.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.CompState
import SafeJIT.X86.Sep.CompErrTail

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `emit_op_effect.isra.0`, `0x401a80`–`0x401afd`. -/
def eoeCode : List Byte :=
  [0x41, 0x54, 0x41, 0x89, 0xd4, 0x55, 0x89, 0xcd, 0x53, 0x48, 0x8b, 0x9f, 0x80, 0x00, 0x00, 0x00,
   0x66, 0x0f, 0x6e, 0x8b, 0x68, 0x60, 0x00, 0x00, 0x66, 0x0f, 0x6e, 0x43, 0x18, 0x48, 0x89, 0xdf,
   0x66, 0x0f, 0x62, 0xc1, 0x66, 0x0f, 0xd6, 0x83, 0x68, 0x60, 0x00, 0x00, 0xe8, 0x0f, 0xff, 0xff,
   0xff, 0x8b, 0x4b, 0x30, 0x48, 0x63, 0x83, 0x68, 0x60, 0x00, 0x00, 0x48, 0x8b, 0x53, 0x20, 0x66,
   0x89, 0x0c, 0x42, 0x0f, 0xb6, 0x4b, 0x38, 0x48, 0x8b, 0x53, 0x28, 0x88, 0x0c, 0x02, 0x89, 0xe8,
   0x44, 0x29, 0xe0, 0x03, 0x43, 0x30, 0xc6, 0x43, 0x38, 0x00, 0x89, 0x43, 0x30, 0x3d, 0x30, 0x75,
   0x00, 0x00, 0x7f, 0x0d, 0x3b, 0x43, 0x34, 0x7e, 0x03, 0x89, 0x43, 0x34, 0x5b, 0x5d, 0x41, 0x5c,
   0xc3, 0xbf, 0x6b, 0x80, 0x41, 0x00, 0x31, 0xc0, 0xe8, 0x53, 0xf8, 0xff, 0xff]

variable [G : EngineGS]

theorem eoe_code : textCode ⊢ codeAt 0x401a80#64 eoeCode := textCode_code (by decide +kernel)

theorem xoe_punp (z0 z1 : BitVec 512) (a b : BitVec 32) :
    BitVec.extractLsb' 0 64 (setXmm (setXmm z0 (BitVec.setWidth 128 a))
      (BitVec.extractLsb' 32 32 (BitVec.extractLsb' 0 128 (setXmm z1 (BitVec.setWidth 128 b))) ++
        BitVec.extractLsb' 32 32 (BitVec.extractLsb' 0 128 (setXmm z0 (BitVec.setWidth 128 a))) ++
        BitVec.extractLsb' 0 32 (BitVec.extractLsb' 0 128 (setXmm z1 (BitVec.setWidth 128 b))) ++
        BitVec.extractLsb' 0 32 (BitVec.extractLsb' 0 128 (setXmm z0 (BitVec.setWidth 128 a))))) = b ++ a := by
  simp only [setXmm]; bv_decide

theorem xoe_msg : RoHas 0x41806b#64 (cMsg "expression too complex" ++ [0]) := by decide +kernel

theorem xoe_jg {n : Nat} (hn : n < 30005) :
    (BitVec.ofBool (BitVec.ofNat 32 n - 30000#32 == 0) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 n - 30000#32).msb =
        BitVec.ofBool ((BitVec.ofNat 32 n).ssubOverflow 30000#32)) ↔ 30000 < n := by
  have h : (BitVec.ofNat 32 n).toNat = n := by simp; omega
  generalize BitVec.ofNat 32 n = x at h ⊢
  subst h
  have : x < 30005#32 := by rw [BitVec.lt_def]; simpa using hn
  rw [show (30000 < x.toNat) ↔ 30000#32 < x by rw [BitVec.lt_def]; simp]
  bv_decide

theorem xoe_jle {a b : Nat} (ha : a < 30005) (hb : b < 30005) :
    (BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = 1#1 ∨
      BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb ≠
        BitVec.ofBool ((BitVec.ofNat 32 a).ssubOverflow (BitVec.ofNat 32 b))) ↔ a ≤ b := by
  have h1 : (BitVec.ofNat 32 a).toNat = a := by simp; omega
  have h2 : (BitVec.ofNat 32 b).toNat = b := by simp; omega
  generalize BitVec.ofNat 32 a = x at h1 ⊢
  generalize BitVec.ofNat 32 b = y at h2 ⊢
  subst h1 h2
  have : x < 30005#32 := by rw [BitVec.lt_def]; simpa using ha
  have : y < 30005#32 := by rw [BitVec.lt_def]; simpa using hb
  rw [show (x.toNat ≤ y.toNat) ↔ x ≤ y by rw [BitVec.le_def]]
  bv_decide

theorem xoe_split (a : Addr) (x y : BitVec 32) :
    bytesAt a rwPerm (bytesOf 8 (x ++ y)) ⊢ ptsN a (.own 1) rwPerm 4 y ∗ ptsN (a + 4) (.own 1) rwPerm 4 x := by
  refine .trans ?_ (spec_join a y x).2
  rw [ptsN_eq_bytes 8]
  exact .rfl

theorem xoe_slot {a : Addr} {w : BitVec 64} : ⊢ bytesAt a rwPerm (qword w) -∗ slots a 1 := by
  iintro H
  rw [← bytesOf_qword]
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

section tail
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}

set_option maxHeartbeats 4000000 in
/-- The epilogue of `emit_op_effect` at `0x401aec`: restore `rbx`, `rbp`, `r12` and return. -/
theorem xoe_ret {Gr : Vector (BitVec 64) 16} {f : Regs} {sp : Addr}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x401aec#64)
    (h4 : (f .GPR)[4]! = sp - 24) (hr : ∀ i ∈ [13, 14, 15], (f .GPR)[i]! = Gr[i]!) :
    ⊢ codeAt 0x401a80#64 eoeCode -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗
      bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ slots (sp - 24) 3 -∗ bytesQ sp dq' pm' (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc S1 S2 S3 Hra K
  simp only [ptsN_eq_bytes]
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
  iapply K $$ %f %hret S1 Hra

set_option maxHeartbeats 4000000 in
theorem xoe_err {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte} {sp : Addr}
    (hcfg : Cfg f) (hrip : f .RIP = 0x401af1#64) (h4 : (f .GPR)[4]! = sp - 24)
    (hal : sp.toNat % 16 = 8) (hsl : 1832 ≤ sp.toNat) :
    ⊢ codeAt 0x401a80#64 eoeCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (sp - 1824) 224 -∗
      slots (sp - 32) 1 -∗ rtWorld -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HC #HΦ HV Hs Hs1 HW
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  xstep Hc
  xstep Hc
  have hs32 : (f .GPR)[4]! - 8 = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x401afd#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs32])
  all_goals try (subst hra1; mside)
  have h4c : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
  have h7c : (f .GPR)[7]! = 0x41806b#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have M := syntax_error_lit (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hcfg hrip
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) (by rw [h7c]; exact xoe_msg) (by decide) (by decide)
  rw [h4c, show sp - 32 - 1792 = sp - 1824 by bv_omega] at M
  iapply M $$ HC HV Hs HW HΦ

set_option maxHeartbeats 8000000 in
/-- `emit_op_effect` from `0x401add` (`eax = n`, the new depth): a syntax error if `n > 30000`,
else update the maximum depth, restore and return. -/
theorem xoe_tail {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte}
    {sp s : Addr} {n mx : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x401add#64)
    (h4 : (f .GPR)[4]! = sp - 24) (h3 : (f .GPR)[3]! = s)
    (h0 : (f .GPR)[0]! = BitVec.setWidth 64 (BitVec.ofNat 32 n))
    (hr : ∀ i ∈ [13, 14, 15], (f .GPR)[i]! = Gr[i]!)
    (hn : n < 30005) (hmx : mx ≤ 30000) (hal : sp.toNat % 16 = 8) (hsl : 1864 ≤ sp.toNat) :
    ⊢ codeAt 0x401a80#64 eoeCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (sp - 1856) 228 -∗
      slots (sp - 32) 1 -∗ rtWorld -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗
      bytesQ sp dq' pm' (qword ra) -∗ ptsN (s + 52#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 mx) -∗
      (∀ f', ⌜XRet Gr sp ra f' ∧ n ≤ 30000⌝ -∗ slots (sp - 1856) 232 -∗ rtWorld -∗ cpVarsF fa -∗
        ptsN (s + 52#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (max mx n)) -∗ bytesQ sp dq' pm' (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HC #HΦ HV Hs Hs1 HW S1 S2 S3 Hra Hmx K
  have hx : gpr32 f 0 = BitVec.ofNat 32 n := by
    simp only [gpr32, hG, h0]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  simp only [Functions.RAX, hx] at hzf hsf hof
  xstep Hc
  by_cases hle : n ≤ 30000
  · rw [if_neg (by rw [xoe_jg hn]; omega)] at hrip
    rw [ptsN_eq_bytes 4 (s + 52#64) (BitVec.ofNat 32 mx)]
    have hx2 : gpr32 f 0 = BitVec.ofNat 32 n := by
      simp only [gpr32, hgpr, h0]; apply BitVec.eq_of_toNat_eq; simp
    xstep Hc with Hmx (v := BitVec.ofNat 32 mx)
    all_goals try (rw [h3])
    all_goals try pside
    rw [hx2] at hzf hsf hof
    xstep Hc
    by_cases hm : n ≤ mx
    · rw [if_pos ((xoe_jle (by omega) (by omega)).2 hm)] at hrip
      rw [Nat.max_eq_left hm]
      iapply xoe_ret hpr' hcfg hrip (by rw [hgpr]; exact h4) (by rw [hgpr]; exact hr) $$ Hc S1 S2 S3 Hra
      iintro %f' %hret Hs3 Hra
      ihave Hs := slots_cat 228 1 (by bv_omega) $$ Hs Hs1
      ihave Hs := slots_cat 229 3 (by bv_omega) $$ Hs Hs3
      ihave Hmx := ptsN_of_bytes $$ Hmx
      iapply K $$ %f' %⟨hret, hle⟩ Hs HW HV Hmx Hra
    · rw [if_neg (fun h => hm ((xoe_jle (by omega) (by omega)).1 h))] at hrip
      rw [Nat.max_eq_right (by omega)]
      have hx3 : gpr32 f 0 = BitVec.ofNat 32 n := by
        simp only [gpr32, hgpr, h0]; apply BitVec.eq_of_toNat_eq; simp
      obtain ⟨v, hv⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 n := ⟨_, rfl⟩
      xstep Hc with Hmx writes (bytesOf 4 v)
      all_goals try (rw [h3])
      all_goals try (rw [hx3, hv])
      all_goals try pside
      subst hv
      iapply xoe_ret hpr' hcfg hrip (by rw [hgpr]; exact h4) (by rw [hgpr]; exact hr) $$ Hc S1 S2 S3 Hra
      iintro %f' %hret Hs3 Hra
      ihave Hs := slots_cat 228 1 (by bv_omega) $$ Hs Hs1
      ihave Hs := slots_cat 229 3 (by bv_omega) $$ Hs Hs3
      ihave Hmx := ptsN_of_bytes $$ Hmx
      iapply K $$ %f' %⟨hret, hle⟩ Hs HW HV Hmx Hra
  · rw [if_pos (by rw [xoe_jg hn]; omega)] at hrip
    ihave ⟨-, Hs⟩ := (slots_split (b := sp - 1824) 4 224 (by bv_omega)).1 $$ Hs
    iapply xoe_err hcfg hrip (by rw [hgpr, h4]) hal (by omega) $$ Hc HC HΦ HV Hs Hs1 HW

end tail

section mid
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}

omit HG in
/-- The last `int16_t` of a buffer. -/
theorem xoe_lastH {p : Addr} {cap : Nat} {hs : List (BitVec 16)} {h : BitVec 16}
    (hc : 2 * (hs.length + 1) ≤ cap) :
    gbuf p cap (halfsBytes (hs ++ [h])) ⊢ ∃ w : BitVec (8 * 2),
      ⌜(p + BitVec.ofNat 64 (2 * hs.length)).toNat = p.toNat + 2 * hs.length ∧ p.toNat % 16 = 0⌝ ∗
      ptsN (p + BitVec.ofNat 64 (2 * hs.length)) (.own 1) rwPerm 2 w ∗
      ∀ w' : BitVec 16, ptsN (p + BitVec.ofNat 64 (2 * hs.length)) (.own 1) rwPerm 2 w' -∗
        gbuf p cap (halfsBytes (hs ++ [w'])) := by
  have hl : (halfsBytes (hs ++ [h])).length = 2 * hs.length + 2 := by
    rw [hB_length]; simp; omega
  iintro H
  ihave ⟨%w, %⟨h1, h2, -⟩, Hw, K⟩ := gbuf_set (2 * hs.length) 2 (by omega) (by omega) (by omega) $$ H
  iexists w
  isplitr
  · ipureintro; exact ⟨h1, h2⟩
  iframe Hw
  iintro %w' Hw'
  ihave HB := K $$ %w' Hw'
  rw [← hB_set _ _ _ (by simp)]
  simp only [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero]
  iexact HB

omit HG in
/-- The last byte of a buffer. -/
theorem xoe_lastB {p : Addr} {cap : Nat} {bs : List Byte} {b : Byte} (hc : bs.length + 1 ≤ cap) :
    gbuf p cap (bs ++ [b]) ⊢ ∃ w : BitVec (8 * 1),
      ⌜(p + BitVec.ofNat 64 bs.length).toNat = p.toNat + bs.length ∧ p.toNat % 16 = 0⌝ ∗
      ptsN (p + BitVec.ofNat 64 bs.length) (.own 1) rwPerm 1 w ∗
      ∀ w' : Byte, ptsN (p + BitVec.ofNat 64 bs.length) (.own 1) rwPerm 1 w' -∗ gbuf p cap (bs ++ [w']) := by
  iintro H
  ihave ⟨%w, %⟨h1, h2, -⟩, Hw, K⟩ := gbuf_set bs.length 1 (by simp) (by omega) (by simp; omega) $$ H
  iexists w
  isplitr
  · ipureintro; exact ⟨h1, h2⟩
  iframe Hw
  iintro %w' Hw'
  ihave HB := K $$ %w' Hw'
  rw [show (bs ++ [b]).take bs.length ++ bytesOf 1 w' ++ (bs ++ [b]).drop (bs.length + 1) = bs ++ [w'] by
    simp [bytesOf]]
  iexact HB

set_option maxHeartbeats 16000000 in
/-- `emit_op_effect` after `emit_byte` returns (`0x401ab1`). -/
theorem xoe_mid {Gr G : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte}
    {sp s c : Addr} {e : Em} {op pops pushes : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x401ab1#64) (hG : f .GPR = G)
    (h4 : G[4]! = sp - 24) (h3 : G[3]! = s) (h5 : G[5]! = BitVec.setWidth 64 (BitVec.ofNat 32 pushes))
    (h12 : G[12]! = BitVec.setWidth 64 (BitVec.ofNat 32 pops)) (hr : ∀ i ∈ [13, 14, 15], G[i]! = Gr[i]!)
    (hpo : pops ≤ e.sp) (hpu : pushes ≤ 4)
    (hb : e.sp ≤ 30000 ∧ e.maxSp ≤ 30000 ∧ -1 ≤ e.lastOp ∧ e.lastOp < 2 ^ 16 ∧ -1 ≤ e.prevOp ∧
      e.prevOp < 2 ^ 16 ∧ e.barrier < 2 ^ 16)
    (hal : sp.toNat % 16 = 8) (hsl : 1864 ≤ sp.toNat) :
    ⊢ codeAt 0x401a80#64 eoeCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (sp - 1856) 228 -∗
      slots (sp - 32) 1 -∗ rtWorld -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗
      bytesQ sp dq' pm' (qword ra) -∗ bytesQ (c + 128#64) (.own 1) rwPerm (bytesOf 8 s) -∗
      bufAt s (e.code ++ [BitVec.ofNat 8 op]) (e.depth ++ [-1]) (e.tgt ++ [0]) -∗
      ptsN (s + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.sp) -∗
      ptsN (s + 52#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.maxSp) -∗
      ptsN (s + 56#64) (.own 1) rwPerm 1 (if e.pt then 1#8 else 0#8) -∗
      bytesAt (s + 24680#64) rwPerm (bytesOf 8 (BitVec.ofInt 32 e.lastOp ++ BitVec.ofNat 32 e.code.length)) -∗
      ptsN (s + 24688#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.barrier) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(
        ⌜e.sp - pops + pushes ≤ 30000⌝ ∗ slots (sp - 1856) 232 ∗ rtWorld ∗ cpVarsF fa ∗
        bytesQ (c + 128#64) (.own 1) rwPerm (bytesOf 8 s) ∗ emAt s (e.emitOpEffect op pops pushes))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst hG
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HC #HΦ HV Hs Hs1 HW S1 S2 S3 Hra Hfs HB Hsp Hmx Hpt Hj Hbar K
  unfold bufAt
  icases HB with ⟨%pc, %pd, %pt, %cap, %hinv, Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt⟩
  ihave ⟨Hlo, Hpo⟩ := xoe_split _ _ _ $$ Hj
  rw [ptsN_eq_bytes 4 (s + 48#64) (BitVec.ofNat 32 e.sp)]
  xstep Hc with Hsp (v := BitVec.ofNat 32 e.sp)
  all_goals try (rw [h3])
  all_goals try pside
  rw [ptsN_eq_bytes 4 (s + 24680#64) (BitVec.ofNat 32 e.code.length)]
  xstep Hc with Hlo (v := BitVec.ofNat 32 e.code.length)
  all_goals try (rw [h3])
  all_goals try pside
  simp only [List.length_append, List.length_cons, List.length_nil] at hinv
  have hsx : BitVec.signExtend 64 (BitVec.ofNat 32 e.code.length) = BitVec.ofNat 64 e.code.length :=
    cs_sext_ofNat (by omega)
  rw [hsx] at hgpr
  rw [ptsN_eq_bytes 8 (s + 32#64) pd]
  xstep Hc with Hpd (v := pd)
  all_goals try (rw [h3])
  all_goals try mside
  ihave ⟨%wd, %⟨hd1, hd2⟩, Hd, Kd⟩ := xoe_lastH (hs := e.depth) (by omega) $$ Bd
  rw [show e.depth.length = e.code.length by omega] at hd1 ⊢
  obtain ⟨vd, hvd⟩ : ∃ v : BitVec 16, v = BitVec.ofNat 16 e.sp := ⟨_, rfl⟩
  rw [ptsN_eq_bytes 2 _ wd]
  have ad : BitVec.ofNat 64 e.code.length <<< 1#2 = BitVec.ofNat 64 (2 * e.code.length) := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega
  have avd : BitVec.setWidth 16 (BitVec.setWidth 64 (BitVec.ofNat 32 e.sp)) = vd := by
    rw [hvd]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hd writes (bytesOf 2 vd)
  all_goals try (rw [ad])
  all_goals try (rw [avd])
  all_goals try pside
  rw [ptsN_eq_bytes 1 (s + 56#64) (if e.pt then 1#8 else 0#8)]
  xstep Hc with Hpt (v := if e.pt then 1#8 else 0#8)
  all_goals try (rw [h3])
  all_goals try pside
  rw [ptsN_eq_bytes 8 (s + 40#64) pt]
  xstep Hc with Hptr (v := pt)
  all_goals try (rw [h3])
  all_goals try mside
  ihave ⟨%wt, %⟨ht1, ht2⟩, Ht, Kt⟩ := xoe_lastB (bs := e.tgt) (by omega) $$ Bt
  rw [show e.tgt.length = e.code.length by omega] at ht1 ⊢
  obtain ⟨vt, hvt⟩ : ∃ v : BitVec 8, v = if e.pt then 1#8 else 0#8 := ⟨_, rfl⟩
  rw [ptsN_eq_bytes 1 _ wt]
  xstep Hc with Ht writes (bytesOf 1 vt)
  all_goals try (subst hvt; pside)
  have hx5 : gpr32 f 5 = BitVec.ofNat 32 pushes := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h5]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [hx5] at hgpr
  have hx12 : gpr32 f 12 = BitVec.ofNat 32 pops := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h12]
    apply BitVec.eq_of_toNat_eq; simp
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 pushes := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [hx0, hx12] at hgpr
  have hy0 : gpr32 f 0 = BitVec.ofNat 32 pushes - BitVec.ofNat 32 pops := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hsp (v := BitVec.ofNat 32 e.sp)
  all_goals try (rw [h3])
  all_goals try pside
  have hn : BitVec.ofNat 32 pushes - BitVec.ofNat 32 pops + BitVec.ofNat 32 e.sp =
      BitVec.ofNat 32 (e.sp - pops + pushes) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [hy0, hn] at hgpr
  obtain ⟨z1, hz1⟩ : ∃ v : BitVec 8, v = 0#8 := ⟨_, rfl⟩
  xstep Hc with Hpt writes (bytesOf 1 z1)
  all_goals try (rw [h3])
  all_goals try (subst hz1; pside)
  have hz0 : gpr32 f 0 = BitVec.ofNat 32 (e.sp - pops + pushes) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  obtain ⟨vn, hvn⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (e.sp - pops + pushes) := ⟨_, rfl⟩
  xstep Hc with Hsp writes (bytesOf 4 vn)
  all_goals try (rw [h3])
  all_goals try (rw [hz0, hvn])
  all_goals try pside
  subst hvn hz1 hvd hvt
  have q4 : BitVec.ofNat 32 e.code.length = BitVec.ofInt 32 (e.code.length : Int) := by
    apply BitVec.eq_of_toInt_eq; simp
  ihave Hsp := ptsN_of_bytes $$ Hsp
  ihave Hpt := ptsN_of_bytes $$ Hpt
  ihave Hlo := ptsN_of_bytes $$ Hlo
  ihave Hd := ptsN_of_bytes $$ Hd
  ihave Ht := ptsN_of_bytes $$ Ht
  iapply xoe_tail (Gr := Gr) (n := e.sp - pops + pushes) (mx := e.maxSp) hpr' hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h3)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self])
    (by
      intro i hi
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rw [hgpr]
      rcases hi with rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hr _ (by decide))
    (by omega) hb.2.1 hal hsl $$ Hc HC HΦ HV Hs Hs1 HW S1 S2 S3 Hra Hmx
  iintro %f' %⟨hret, hle⟩ Hs HW HV Hmx Hra
  iapply K $$ %f' %hret [Hs HW HV Hfs Hpc Hlen Hcap Hpd Hptr Bc Kd Hd Kt Ht Hsp Hmx Hpt Hlo Hpo Hbar] Hra
  isplitr
  · ipureintro; exact hle
  iframe Hs HW HV Hfs
  unfold emAt bufAt
  try simp only [Em.emitOpEffect, Em.len]
  isplitr
  · ipureintro; omega
  isplitl [Hpc Hlen Hcap Hpd Hptr Bc Kd Hd Kt Ht]
  · iexists pc, pd, pt, cap
    isplitr
    · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    isplitl [Hpc]; · iexact Hpc
    isplitl [Hlen]; · iapply ptsN_cong rfl (by simp) $$ Hlen
    isplitl [Hcap]; · iexact Hcap
    isplitl [Hpd]; · iapply ptsN_of_bytes $$ Hpd
    isplitl [Hptr]; · iapply ptsN_of_bytes $$ Hptr
    isplitl [Bc]; · iexact Bc
    isplitl [Kd Hd]; · iapply Kd $$ Hd
    iapply Kt; iapply ptsN_cong rfl (by cases e.pt <;> rfl) $$ Ht
  isplitl [Hsp]; · iexact Hsp
  isplitl [Hmx]; · iexact Hmx
  isplitl [Hpt]; · iapply ptsN_cong rfl (by simp) $$ Hpt
  isplitl [Hlo]; · iapply ptsN_cong rfl q4 $$ Hlo
  isplitl [Hpo]; · iapply ptsN_mv (by bv_omega) $$ Hpo
  iexact Hbar

end mid

section main
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]

set_option maxHeartbeats 16000000 in
spec_holds emit_op_effect_spec := by
  replace hrip : f .RIP = 0x401a80#64 := hrip
  have hTC : cCtx pm fa fn ⊢ codeAt 0x401a80#64 eoeCode := cCtx_rt.trans (rtCtx_text.trans eoe_code)
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, Gr[7]! = c := ⟨_, rfl⟩
  rw [hsp] at hal hsl ⊢
  rw [hc]
  iintro #HC #HΦ HV Hs HW Hfs HE Hra K
  ihave #Hc := hTC $$ HC
  unfold emAt
  icases HE with ⟨%hb, HB, Hsp, Hmx, Hpt, Hlo, Hpo, Hbar⟩
  ihave ⟨Hs, Hs4⟩ := (slots_split (b := sp - 32) 228 4 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs1, Hs3⟩ := (slots_split (b := sp - 24) 1 3 (by bv_omega)).1 $$ Hs4
  ihave ⟨⟨%w0, S1⟩, Hs3⟩ := slots_succ.1 $$ Hs3
  ihave Hs3 := slots_mv (b := sp - 16) (by bv_omega) $$ Hs3
  ihave ⟨⟨%w1, S2⟩, Hs3⟩ := slots_succ.1 $$ Hs3
  ihave Hs3 := slots_mv (b := sp - 8) (by bv_omega) $$ Hs3
  ihave ⟨⟨%w2, S3⟩, -⟩ := slots_succ.1 $$ Hs3
  rw [ptsN_eq_bytes 8 (sp - 24) w0, ptsN_eq_bytes 8 (sp - 16) w1, ptsN_eq_bytes 8 (sp - 8) w2]
  xstep Hc with S3 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 pops := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h2
  xstep Hc
  rw [hx2] at hgpr
  xstep Hc with S2 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 = sp - 16 by bv_omega])
  all_goals try mside
  have hx1 : gpr32 f 1 = BitVec.ofNat 32 pushes := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h1
  xstep Hc
  rw [hx1] at hgpr
  xstep Hc with S1 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (c + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [hc])
  all_goals try mside
  have h3 : (f .GPR)[3]! = s := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  unfold bufAt
  icases HB with ⟨%pc, %pd, %pt, %cap, %hinv, Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt⟩
  rw [ptsN_eq_bytes 4 (s + 24680#64) (BitVec.ofInt 32 e.lastOp)]
  xstep Hc with Hlo (v := BitVec.ofInt 32 e.lastOp)
  all_goals try (rw [h3])
  all_goals try pside
  rw [ptsN_eq_bytes 4 (s + 24#64) (BitVec.ofNat 32 e.code.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 e.code.length)
  all_goals try (rw [h3])
  all_goals try pside
  xstep Hc
  xstep Hc
  ihave Hlo := ptsN_of_bytes $$ Hlo
  ihave Hpo := ptsN_mv (b := s + 24680#64 + 4) (by bv_omega) $$ Hpo
  ihave Hj := (spec_join (s + 24680#64) (BitVec.ofInt 32 e.lastOp) (BitVec.ofInt 32 e.prevOp)).1 $$ [Hlo Hpo]
  · iframe Hlo Hpo
  generalize ((BitVec.ofInt 32 e.prevOp ++ BitVec.ofInt 32 e.lastOp).cast (by decide) : BitVec (8 * 8)) = wj
  rw [ptsN_eq_bytes 8 (s + 24680#64) wj]
  xstep Hc with Hj writes (bytesOf 8 (BitVec.ofInt 32 e.lastOp ++ BitVec.ofNat 32 e.code.length))
  all_goals try (rw [h3])
  all_goals try (rw [xoe_punp])
  all_goals try mside
  have h4 : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_omega
  ihave ⟨⟨%wr, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 8 (sp - 32) wr]
  have hs32 : (f .GPR)[4]! - 8 = sp - 32 := by rw [h4]; bv_omega
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x401ab1#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs32])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
  have h7c : (f .GPR)[7]! = s := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6c : (f .GPR)[6]! = Gr[6]! := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have hk1 : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[i]! = G1[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := emit_byte_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (code := e.code) (depth := e.depth) (tgt := e.tgt) hcfg hrip rfl
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega)
  rw [h4c, h7c, h6c, show sp - 32 - 1824 = sp - 1856 by bv_omega] at M
  ihave Hlen := ptsN_of_bytes $$ Hlen
  iapply M $$ HC HΦ HV Hs HW [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt] H0
  · unfold bufAt
    iexists pc, pd, pt, cap
    iframe
    ipureintro; exact hinv
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, HW, HV, HB⟩ H0
  subst hra1
  ihave H0 := xoe_slot $$ H0
  have hk3 : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f2 .GPR)[i]! = G1[i]! := fun i hi =>
    (hk2 i (by simp [calleeSaved] at hi ⊢; omega)).trans (hk1 i hi)
  have h3' : (f2 .GPR)[3]! = s := by
    rw [hk3 3 (by decide), e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h5' : (f2 .GPR)[5]! = BitVec.setWidth 64 (BitVec.ofNat 32 pushes) := by
    rw [hk3 5 (by decide), e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h12' : (f2 .GPR)[12]! = BitVec.setWidth 64 (BitVec.ofNat 32 pops) := by
    rw [hk3 12 (by decide), e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hr' : ∀ i ∈ [13, 14, 15], (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hk3 i (by simp; omega), e1]
    rcases hi with rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  have h4' : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; bv_omega
  have hop8 : BitVec.setWidth 8 Gr[6]! = BitVec.ofNat 8 op := by
    have := congrArg BitVec.toNat h6
    apply BitVec.eq_of_toNat_eq; simp at this ⊢; omega
  rw [hop8]
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S2 := ptsN_of_bytes $$ S2
  ihave S3 := ptsN_of_bytes $$ S3
  have M := xoe_mid (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (Gr := Gr) (c := c) (pm := pm) (fa := fa) (fn := fn) (e := e)
    (op := op) hpr' hcfg2 hrip2 rfl h4' h3' h5' h12' hr' hpo hpu hb hal hsl
  unfold emAt bufAt at M
  iapply M $$ Hc HC HΦ HV Hs H0 HW S1 S2 S3 Hra Hfs [HB] Hsp Hmx Hpt Hj Hbar K
  unfold bufAt; iexact HB

end main

end SafeJIT.X86.Sep
