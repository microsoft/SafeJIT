/-
`parse_prec_inner` (`0x402e50`): the inline patch of `?:` (`0x40342d`), which also resets the
stack depth.
-/
import SafeJIT.X86.Sep.CompPKD

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {s : Addr} {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The stack depth `c->fs->sp` of an `emAt`. -/
theorem pk_emAt_sp {e : Em} :
    emAt s e ⊢ ⌜e.sp ≤ 30000⌝ ∗ ptsN (s + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.sp) ∗
      (ptsN (s + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.sp) -∗ emAt s e) := by
  unfold emAt
  iintro ⟨%hb, HB, H1, H2, H3, H4, H5, H6⟩
  isplitr; · ipureintro; exact hb.1
  isplitl [H1]; · iexact H1
  iintro H1
  isplitr; · ipureintro; exact hb
  iframe

private theorem pkf_lm2 (n : Nat) (h2 : 2 ≤ n) (h : n < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.setWidth 64 (BitVec.ofNat 32 n) + 18446744073709551614#64))) =
    BitVec.ofNat 32 (n - 2) := by
  have k : ∀ x : BitVec 32, BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.setWidth 64 x + 18446744073709551614#64))) = x - 2#32 := by intro x; bv_decide
  rw [k]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x40342d`: `c->fs->sp = r13d`, then the patch at `a'` (EBX); `r12d = len - 2`. -/
theorem pk_tpatch {e : Em} {a' sp0 : Nat} (ha' : a' + 1 < e.len) (hsp0 : sp0 ≤ 30000)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40342d#64) (h5 : (f .GPR)[5]! = G0[7]!)
    (h3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 a')
    (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 sp0) :
    ⊢ codeAt 0x402e50#64 pkCode -∗ ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      (∀ f2, ⌜Cfg f2 ∧ f2 .RIP = 0x403469#64 ∧
          (∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 12 → (f2 .GPR)[j]! = (f .GPR)[j]!) ∧
          (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (e.len - 2)⌝ -∗
        ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s ((e.setSp sp0).patch a') -∗
        WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hfs HE K
  generalize hG : f .GPR = Gr at *
  unfold emAt bufAt
  icases HE with ⟨%hb, ⟨%pc, %pd, %pt, %cap, %hinv, Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt⟩, H1, H2, H3, H4, H5, H6⟩
  unfold Em.len at ha' ⊢
  have hsx : BitVec.signExtend 64 (Gr[3]!.setWidth 32) = BitVec.ofNat 64 a' := by
    rw [h3]; exact cs_sext_ofNat (by have := hinv.2.2.1; omega)
  ihave ⟨%w, %hw, Hb, KB⟩ := gbuf_setB a' (by omega) hinv.1 $$ Bc
  rw [ptsN_eq_bytes 8 (G0[7]! + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [h5])
  all_goals try mside
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  simp (disch := decide) only [gpr32, e1, vector_set!_getElem!_ne, hsx] at e2
  have hax : (f .GPR)[0]! = BitVec.ofNat 64 a' := by
    simp (disch := decide) only [e2, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  rw [ptsN_eq_bytes 4 (s + 24#64) (BitVec.ofNat 32 e.code.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 e.code.length)
  all_goals try (simp (disch := decide) only [e2, e1, vector_set!_getElem!_ne,
    vector_set!_getElem!_self])
  all_goals try pside4
  have e3 := hgpr
  rw [ptsN_eq_bytes 4 (s + 48#64) (BitVec.ofNat 32 e.sp)]
  xstep Hc with H1 writes (bytesOf 4 (BitVec.ofNat 32 sp0))
  all_goals try (simp (disch := decide) only [e3, e2, e1, gpr32, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h13])
  all_goals try pside4
  have hdx : gpr32 f 2 = BitVec.ofNat 32 e.code.length := by
    simp (disch := decide) only [gpr32, hgpr, e3, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact pk_sw3264 _
  rw [ptsN_eq_bytes 4 (s + 24688#64) (BitVec.ofNat 32 e.barrier)]
  xstep Hc with H6 writes (bytesOf 4 (BitVec.ofNat 32 e.code.length))
  all_goals try (simp (disch := decide) only [e3, e2, e1, vector_set!_getElem!_ne,
    vector_set!_getElem!_self])
  all_goals try (rw [hdx])
  all_goals try pside4
  rw [ptsN_eq_bytes 8 (s + 16#64) pc]
  xstep Hc with Hpc (v := pc)
  all_goals try (simp (disch := decide) only [e3, e2, e1, vector_set!_getElem!_ne,
    vector_set!_getElem!_self])
  all_goals try mside
  have e4 := hgpr
  xstep Hc
  have e5 := hgpr
  have hal : BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 e.code.length)) =
      BitVec.ofNat 8 e.code.length := by
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  rw [ptsN_eq_bytes 1 (pc + BitVec.ofNat 64 a') w]
  xstep Hc with Hb writes (bytesOf 1 (BitVec.ofNat 8 e.code.length))
  all_goals try (simp (disch := decide) only [e5, e4, e3, e2, e1, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, hax, hsx, gpr32])
  all_goals try (rw [hal]; pkside)
  all_goals try pkside
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := KB $$ Hb
  ihave ⟨%w2, %hw2, Hb, KB⟩ := gbuf_setB (a' + 1) (by simp; omega) (by simp; omega) $$ Bc
  have e6 := hgpr
  xstep Hc with Hfs (v := s)
  all_goals try (simp (disch := decide) only [hgpr, e6, e5, e4, e3, e2, e1, vector_set!_getElem!_ne,
    vector_set!_getElem!_self])
  all_goals try (rw [h5])
  all_goals try mside
  have e7 := hgpr
  xstep Hc with Hpc (v := pc)
  all_goals try (simp (disch := decide) only [e7, e6, e5, e4, e3, e2, e1, vector_set!_getElem!_ne,
    vector_set!_getElem!_self])
  all_goals try mside
  have e8 := hgpr
  have hal2 : BitVec.extractLsb' 8 8 (BitVec.setWidth 64 (BitVec.ofNat 32 e.code.length)) =
      BitVec.ofNat 8 (e.code.length / 256) := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow] <;> omega
  rw [show pc + BitVec.ofNat 64 (a' + 1) = pc + BitVec.ofNat 64 a' + 1#64 by
    rw [BitVec.ofNat_add, BitVec.add_assoc]]
  rw [ptsN_eq_bytes 1 (pc + BitVec.ofNat 64 a' + 1#64) w2]
  xstep Hc with Hb writes (bytesOf 1 (BitVec.ofNat 8 (e.code.length / 256)))
  all_goals try (simp (disch := decide) only [e8, e7, e6, e5, e4, e3, e2, e1,
    vector_set!_getElem!_ne, vector_set!_getElem!_self, hax, hsx, gpr32])
  all_goals try (rw [hal2]; pkside)
  all_goals try pkside
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := KB $$ Hb
  have e9 := hgpr
  xstep Hc with Hfs (v := s)
  all_goals try (simp (disch := decide) only [e9, e8, e7, e6, e5, e4, e3, e2, e1,
    vector_set!_getElem!_ne, vector_set!_getElem!_self, hgpr])
  all_goals try (rw [h5])
  all_goals try mside
  have e10 := hgpr
  obtain ⟨one, hone⟩ : ∃ v : BitVec 8, v = 1#8 := ⟨_, rfl⟩
  rw [ptsN_eq_bytes 1 (s + 56#64) (if e.pt then 1#8 else 0#8)]
  xstep Hc with H3 writes (bytesOf 1 one)
  all_goals try (simp (disch := decide) only [e10, vector_set!_getElem!_self])
  all_goals try (subst hone; pkside)
  all_goals try pkside
  subst hone
  ihave H3 := ptsN_of_bytes $$ H3
  ihave H1 := ptsN_of_bytes $$ H1
  ihave H6 := ptsN_of_bytes $$ H6
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hfs := ptsN_of_bytes $$ Hfs
  ihave Hpc := ptsN_of_bytes $$ Hpc
  rw [← ptsN_eq_bytes 8 (G0[7]! + 128#64) s]
  iapply K $$ %f %⟨hcfg, hrip, ?_, ?_⟩ Hfs
  · intro j hj0 hj1 hj2 hj12
    rw [hgpr]
    simp (disch := omega) only [e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, vector_set!_getElem!_ne]
  · rw [hgpr]
    simp (disch := decide) only [e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, gpr32,
      vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact pkf_lm2 _ (by omega) (by have := hinv.2.2.1; omega)
  dsimp only [Em.patch, Em.setSp, Em.len]
  obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := hb
  isplitr; · ipureintro; exact ⟨hsp0, b2, b3, b4, b5, b6, by omega⟩
  isplitl [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt]
  · iexists pc, pd, pt, cap
    isplitr; · ipureintro; simp only [List.length_set]; exact hinv
    simp only [List.length_set]
    iframe
  try simp only [if_true]
  iframe

end

end SafeJIT.X86.Sep
