import SafeJITX86.Jit.XG.GenInsnTop
import SafeJITX86.Jit.XG.StepModel
import SafeJITX86.Jit.XG.StepKeep

/-! `gen_step` (`src/x86_64/jit.c`), part A: the code, accessors for the fields of the compiler
state it touches, and the epilogue `0x4111ff`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `gen_step`, `0x4110b0`–`0x4112c0`. -/
def xgsCode : List Byte :=
  [0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x4c, 0x63, 0xe6, 0x55, 0x4e, 0x8d, 0x04, 0xa5,
   0x00, 0x00, 0x00, 0x00, 0x53, 0x48, 0x89, 0xfb, 0x48, 0x83, 0xec, 0x18, 0x4c, 0x8b, 0x3f, 0x48,
   0x8b, 0x77, 0x18, 0x49, 0x8b, 0x47, 0x20, 0x49, 0x8b, 0x4f, 0x40, 0x46, 0x0f, 0xb6, 0x0c, 0x20,
   0x42, 0x0f, 0xbf, 0x0c, 0x61, 0x41, 0x0f, 0xb6, 0xc1, 0x48, 0x63, 0x14, 0x85, 0xa0, 0x90, 0x41,
   0x00, 0x4a, 0x8d, 0x04, 0x06, 0xc7, 0x00, 0xff, 0xff, 0xff, 0xff, 0x44, 0x8d, 0x6a, 0x01, 0x85,
   0xc9, 0x0f, 0x88, 0x39, 0x01, 0x00, 0x00, 0x49, 0x8b, 0x57, 0x48, 0x4c, 0x89, 0xe5, 0x45, 0x89,
   0xce, 0xc7, 0x87, 0x38, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x4c, 0x01, 0xe2, 0x80, 0x3a,
   0x00, 0x74, 0x3a, 0x80, 0xbf, 0x78, 0x01, 0x00, 0x00, 0x00, 0x0f, 0x85, 0x68, 0x01, 0x00, 0x00,
   0x48, 0x89, 0xdf, 0x89, 0x4c, 0x24, 0x0c, 0x44, 0x89, 0x4c, 0x24, 0x08, 0x4c, 0x89, 0x04, 0x24,
   0xe8, 0xbb, 0xa8, 0xff, 0xff, 0x49, 0x8b, 0x57, 0x48, 0x8b, 0x4c, 0x24, 0x0c, 0x44, 0x8b, 0x4c,
   0x24, 0x08, 0x48, 0x8b, 0x04, 0x24, 0x4c, 0x01, 0xe2, 0x48, 0x03, 0x43, 0x18, 0x8b, 0x73, 0x10,
   0x89, 0x30, 0x80, 0x3a, 0x00, 0x0f, 0x85, 0xad, 0x00, 0x00, 0x00, 0x8b, 0x53, 0x10, 0x48, 0x8b,
   0x83, 0x70, 0x01, 0x00, 0x00, 0x89, 0xee, 0x48, 0x89, 0xdf, 0x41, 0x83, 0xe6, 0xfb, 0x42, 0x89,
   0x14, 0xa0, 0x44, 0x89, 0xca, 0xe8, 0xc6, 0xfc, 0xff, 0xff, 0x89, 0xee, 0x48, 0x89, 0xdf, 0x41,
   0x01, 0xc5, 0x41, 0x80, 0xfe, 0x21, 0x0f, 0x95, 0x83, 0x78, 0x01, 0x00, 0x00, 0xe8, 0xfe, 0xb7,
   0xff, 0xff, 0x8d, 0x45, 0x01, 0x44, 0x01, 0xed, 0x41, 0x83, 0xfd, 0x01, 0x7e, 0x51, 0x48, 0x98,
   0x48, 0x8b, 0x53, 0x18, 0x48, 0x89, 0xc1, 0x48, 0xf7, 0xd1, 0xc7, 0x04, 0x82, 0xff, 0xff, 0xff,
   0xff, 0x48, 0x83, 0xc0, 0x01, 0x01, 0xe9, 0x83, 0xe1, 0x01, 0x39, 0xc5, 0x7e, 0x31, 0x85, 0xc9,
   0x74, 0x16, 0xc7, 0x04, 0x82, 0xff, 0xff, 0xff, 0xff, 0x48, 0x83, 0xc0, 0x01, 0x39, 0xc5, 0x7e,
   0x1e, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0xc7, 0x04, 0x82, 0xff, 0xff, 0xff, 0xff, 0xc7,
   0x44, 0x82, 0x04, 0xff, 0xff, 0xff, 0xff, 0x48, 0x83, 0xc0, 0x02, 0x39, 0xc5, 0x7f, 0xe9, 0x48,
   0x83, 0xc4, 0x18, 0x44, 0x89, 0xe8, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0x41, 0x5e, 0x41, 0x5f,
   0xc3, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x83, 0x60, 0x01, 0x00, 0x00, 0x48,
   0x89, 0xdf, 0x89, 0x4c, 0x24, 0x08, 0x44, 0x89, 0x0c, 0x24, 0x4a, 0x8b, 0x34, 0xe0, 0xe8, 0x3d,
   0xe8, 0xff, 0xff, 0x8b, 0x4c, 0x24, 0x08, 0x44, 0x8b, 0x0c, 0x24, 0xe9, 0x2b, 0xff, 0xff, 0xff,
   0x41, 0x83, 0xfd, 0x01, 0x7e, 0x40, 0x4c, 0x01, 0xe2, 0x48, 0x8d, 0x14, 0x96, 0x48, 0x89, 0xd1,
   0x48, 0x29, 0xc1, 0x83, 0xe1, 0x04, 0x74, 0x18, 0xc7, 0x40, 0x04, 0xff, 0xff, 0xff, 0xff, 0x48,
   0x83, 0xc0, 0x04, 0x48, 0x39, 0xd0, 0x74, 0x1e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xc7, 0x40, 0x04, 0xff, 0xff, 0xff, 0xff, 0x48, 0x83, 0xc0, 0x08, 0xc7, 0x00, 0xff, 0xff, 0xff,
   0xff, 0x48, 0x39, 0xd0, 0x75, 0xea, 0xc6, 0x83, 0x78, 0x01, 0x00, 0x00, 0x00, 0xe9, 0x6d, 0xff,
   0xff, 0xff, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x44, 0x89, 0xe6, 0x89, 0x4c, 0x24, 0x0c, 0x44,
   0x89, 0x4c, 0x24, 0x08, 0x4c, 0x89, 0x04, 0x24, 0xe8, 0x93, 0xa6, 0xff, 0xff, 0x8b, 0x4c, 0x24,
   0x0c, 0x44, 0x8b, 0x4c, 0x24, 0x08, 0x4c, 0x8b, 0x04, 0x24, 0xe9, 0x71, 0xfe, 0xff, 0xff, 0x90]

variable [G : EngineGS]

theorem xgs_code : textCode ⊢ codeAt 0x4110b0#64 xgsCode := textCode_code (by decide +kernel)

/-! ## Accessors -/

/-- `pc_map`, to be updated in place (same length). -/
theorem xgs_pm {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ⌜XTL e.i s⌝ ∗ ptsN (e.j + 24#64) (.own 1) rwPerm 8 e.pmp ∗
      mblock e.pmp (4 * s.pcMap.length) (xjI32 (s.pcMap.map (BitVec.ofInt 32))) ∗
      (∀ P : List Int, ⌜P.length = s.pcMap.length⌝ -∗ ptsN (e.j + 24#64) (.own 1) rwPerm 8 e.pmp -∗
        mblock e.pmp (4 * P.length) (xjI32 (P.map (BitVec.ofInt 32))) -∗ xgW e n sp { s with pcMap := P }) := by
  unfold xgW xgR xjSt xjPcMap
  iintro ⟨%hk, Hs, Hos, ⟨%hfx, Hb, ⟨Hp8, Hm⟩, Hfx, Hde, Hg, HT, Hf⟩, Hfn, HL, Hfb, %ht⟩
  isplitr; · ipureintro; exact ht
  iframe Hp8 Hm
  iintro %P %hP Hp8 Hm
  iframe Hs Hos Hb Hp8 Hm Hfx Hde Hg HT Hf Hfn HL Hfb
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := ht
  isplitr; · ipureintro; exact hk
  isplitr; · ipureintro; rw [hP]; exact hfx
  ipureintro; exact ⟨t1, t2, t3, hP ▸ t4, t5, t6⟩

/-- `len`, read only. -/
theorem xgs_len {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ⌜s.buf.length < 2 ^ 29⌝ ∗ ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) ∗
      (ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗ xgW e n sp s) := by
  unfold xgW xgR xjSt xjBuf
  iintro ⟨%hk, Hs, Hos, ⟨%hfx, ⟨%b, %cap, %hb, H8, H16, H20, Hg⟩, Hpm, Hfx, Hde, HG, HT, Hf⟩, Hfn, HL, Hfb, %ht⟩
  isplitr; · ipureintro; exact hb.2
  iframe H16
  iintro H16
  iframe Hs Hos Hpm Hfx Hde HG HT Hf Hfn HL Hfb
  isplitr; · ipureintro; exact hk
  isplitl [H8 H16 H20 Hg]
  · isplitr; · ipureintro; exact hfx
    iexists b, cap; iframe H8 H16 H20 Hg; ipureintro; exact hb
  ipureintro; exact ht

/-- `nguards`, reset (`guards := []`). -/
theorem xgs_ng {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ptsN (e.j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.guards.length) ∗
      (ptsN (e.j + 312#64) (.own 1) rwPerm 4 0#32 -∗ xgW e n sp { s with guards := [] }) := by
  unfold xgW xgR xjSt xjGuards
  iintro ⟨%hk, Hs, Hos, ⟨%hfx, Hb, Hpm, Hfx, Hde, ⟨%vs, %hv, Hv, H312, H316⟩, HT, Hf⟩, Hfn, HL, Hfb, %ht⟩
  iframe H312
  iintro H312
  iframe Hs Hos Hb Hpm Hfx Hde HT Hf Hfn HL Hfb
  obtain ⟨t1, t2, t3, t4, t5, ⟨p1, p2, p3, p4, p5⟩⟩ := ht
  isplitr; · ipureintro; exact hk
  isplitl [Hv H312 H316]
  · isplitr; · ipureintro; exact hfx
    iexists vs; iframe Hv H316
    isplitr; · ipureintro; exact ⟨by simp, hv.2.1, by simp⟩
    iexact H312
  ipureintro; exact ⟨t1, t2, t3, t4, t5, ⟨fun g hg => by simp at hg, p2, p3, p4, p5⟩⟩

/-- The loop-fact fields: `lf[pc]` (read only), `head` (updated) and `falls` (any value). -/
theorem xgs_loop {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ⌜XTL e.i s⌝ ∗ ∃ fl : BitVec 8,
      ptsN (e.j + 352#64) (.own 1) rwPerm 8 e.lfp ∗ mblock e.lfp (8 * e.i.lf.length) (wordsBytes e.i.lf) ∗
      ptsN (e.j + 368#64) (.own 1) rwPerm 8 e.hdp ∗
      mblock e.hdp (4 * s.head.length) (xjI32 (s.head.map (BitVec.ofInt 32))) ∗
      ptsN (e.j + 376#64) (.own 1) rwPerm 1 fl ∗
      (∀ (hd : List Int) (fl' : BitVec 8), ⌜hd.length = s.head.length ∧ (∀ v ∈ hd, -1 ≤ v ∧ v < 2 ^ 31) ∧
          ∀ v ∈ hd, v ≤ s.buf.length⌝ -∗
        ptsN (e.j + 352#64) (.own 1) rwPerm 8 e.lfp -∗ mblock e.lfp (8 * e.i.lf.length) (wordsBytes e.i.lf) -∗
        ptsN (e.j + 368#64) (.own 1) rwPerm 8 e.hdp -∗
        mblock e.hdp (4 * hd.length) (xjI32 (hd.map (BitVec.ofInt 32))) -∗
        ptsN (e.j + 376#64) (.own 1) rwPerm 1 fl' -∗ xgW e n sp { s with head := hd }) := by
  unfold xgW xgR xjLoop
  iintro ⟨%hk, Hs, Hos, HS, Hfn, ⟨%nf, %fl, %hnf, H352, Hlf, H360, Hnf, H368, Hhd, H376⟩, Hfb, %ht⟩
  isplitr; · ipureintro; exact ht
  iexists fl
  iframe H352 Hlf H368 Hhd H376
  iintro %hd %fl' %⟨h1, h2, h3⟩ H352 Hlf H368 Hhd H376
  rw [show xjSt e.j e.pmp { s with head := hd } = xjSt e.j e.pmp s from rfl]
  iframe Hs Hos HS Hfn Hfb
  obtain ⟨t1, t2, t3, t4, t5, ⟨p1, p2, p3, p4, p5⟩⟩ := ht
  isplitr; · ipureintro; exact hk
  isplitl [H352 Hlf H360 Hnf H368 Hhd H376]
  · iexists nf, fl'; iframe H352 Hlf H360 Hnf H368 Hhd H376; ipureintro; exact ⟨hnf.1, h2⟩
  ipureintro; exact ⟨t1, t2, t3, t4, h1 ▸ t5, ⟨p1, p2, p3, p4, h3⟩⟩

/-! ## The epilogue -/

/-- `gen_step`'s frame below the entry `sp` (besides the three reserved slots at `sp - 72`): the
six saved registers, the return address and the continuation. -/
def xgsFr (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq : DFrac) (pm : Perm) (Gr : Vector (BitVec 64) 16)
    (Q : Regs → IP) : IP :=
  iprop(ptsN (sp - 48) (.own 1) rwPerm 8 Gr[3]! ∗ ptsN (sp - 40) (.own 1) rwPerm 8 Gr[5]! ∗
    ptsN (sp - 32) (.own 1) rwPerm 8 Gr[12]! ∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[13]! ∗
    ptsN (sp - 16) (.own 1) rwPerm 8 Gr[14]! ∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[15]! ∗
    bytesQ sp dq pm (qword ra) ∗ retK E Φ sp ra dq pm Gr Q)

set_option maxHeartbeats 16000000 in
theorem xgs_epi {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {r : Nat}
    (hn : 9 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x4111ff#64) (h4 : (f .GPR)[4]! = sp - 72)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 r)
    (hpm : pm.r = true) :
    ⊢ codeAt 0x4110b0#64 xgsCode -∗ slots (sp - 72) 3 -∗ xgW e (n - 9) (sp - 72) s -∗
      xgsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes r f'⌝ ∗ xgW e n sp s)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  unfold xgsFr
  iintro #Hc Hs HW ⟨P3, P5, P12, P13, P14, P15, Hr, Hk⟩
  generalize hG : f .GPR = G0 at *
  -- add $0x18,%rsp
  xstep Hc
  have h4a : (f .GPR)[4]! = sp - 48 := by xreg; rw [h4]; bv_omega
  have g13 : gpr32 f 13 = BitVec.ofNat 32 r := by
    unfold gpr32; xreg; exact h13
  -- mov %r13d,%eax
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 48) Gr[3]!, ptsN_eq_bytes 8 (sp - 40) Gr[5]!, ptsN_eq_bytes 8 (sp - 32) Gr[12]!,
    ptsN_eq_bytes 8 (sp - 24) Gr[13]!, ptsN_eq_bytes 8 (sp - 16) Gr[14]!, ptsN_eq_bytes 8 (sp - 8) Gr[15]!]
  have hp0 : sp - 72 + 24#64 = sp - 48 := by bv_omega
  have hp1 : sp - 48 + 8 = sp - 40 := by bv_omega
  have hp2 : sp - 40 + 8 = sp - 32 := by bv_omega
  have hp3 : sp - 32 + 8 = sp - 24 := by bv_omega
  have hp4 : sp - 24 + 8 = sp - 16 := by bv_omega
  have hp5 : sp - 16 + 8 = sp - 8 := by bv_omega
  have hp6 : sp - 8 + 8 = sp := by bv_omega
  have h4b : (f .GPR)[4]! = sp - 48 := by xreg; rw [h4]; bv_omega
  clear h4a
  xstep Hc with P3 (v := Gr[3]!)
  all_goals try (simp only [h4, hp0])
  all_goals try mside
  xstep Hc with P5 (v := Gr[5]!)
  all_goals try (simp only [h4, hp0, hp1])
  all_goals try mside
  xstep Hc with P12 (v := Gr[12]!)
  all_goals try (simp only [h4, hp0, hp1, hp2])
  all_goals try mside
  xstep Hc with P13 (v := Gr[13]!)
  all_goals try (simp only [h4, hp0, hp1, hp2, hp3])
  all_goals try mside
  xstep Hc with P14 (v := Gr[14]!)
  all_goals try (simp only [h4, hp0, hp1, hp2, hp3, hp4])
  all_goals try mside
  xstep Hc with P15 (v := Gr[15]!)
  all_goals try (simp only [h4, hp0, hp1, hp2, hp3, hp4, hp5])
  all_goals try mside
  -- ret
  have hpr : G0[4]! + 24#64 + 8 + 8 + 8 + 8 + 8 + 8 = sp := by rw [h4]; bv_omega
  xstep Hc with Hr (v := ra)
  all_goals try (simp only [hpr])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [hpr]
    · intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hres : eaxRes r f := by
    unfold eaxRes; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g13]
    apply BitVec.eq_of_toNat_eq; simp
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P12 := ptsN_of_bytes $$ P12
  ihave P13 := ptsN_of_bytes $$ P13
  ihave P14 := ptsN_of_bytes $$ P14
  ihave P15 := ptsN_of_bytes $$ P15
  iapply Hk $$ %f %hret [HW Hs P3 P5 P12 P13 P14 P15] Hr
  isplitr
  · ipureintro; exact hres
  iapply (xgW_pop (e := e) 9 hn (by omega))
  rw [show sp - BitVec.ofNat 64 (8 * 9) = sp - 72 from rfl]
  iframe HW
  have hs := slots_split (a := sp - 72) (b := sp - 48) 3 6 (by bv_omega)
  iapply hs.2
  iframe Hs
  iapply slots_succ.2
  isplitl [P3]
  · iexists _; iexact P3
  rw [hp1]
  iapply slots_succ.2
  isplitl [P5]
  · iexists _; iexact P5
  rw [hp2]
  iapply slots_succ.2
  isplitl [P12]
  · iexists _; iexact P12
  rw [hp3]
  iapply slots_succ.2
  isplitl [P13]
  · iexists _; iexact P13
  rw [hp4]
  iapply slots_succ.2
  isplitl [P14]
  · iexists _; iexact P14
  rw [hp5]
  iapply slots_succ.2
  isplitl [P15]
  · iexists _; iexact P15
  iapply slots_zero

end SafeJIT.X86.Sep
