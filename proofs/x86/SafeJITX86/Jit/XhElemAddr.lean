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

/-- The bytes of `elem_addr`, `0x4096b0`–`0x40981f`. -/
def xeaCode : List Byte :=
  [0x55, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x41, 0xb8, 0x0b, 0x00, 0x00, 0x00, 0x31, 0xd2, 0x53,
   0xb9, 0x8b, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x48, 0x89, 0xfb, 0x48, 0x83, 0xec, 0x08, 0x6a, 0x04,
   0x6a, 0x07, 0xe8, 0xe9, 0xf1, 0xff, 0xff, 0x6a, 0x00, 0x45, 0x31, 0xc9, 0x41, 0xb8, 0x06, 0x00,
   0x00, 0x00, 0x6a, 0x06, 0xb9, 0x89, 0x00, 0x00, 0x00, 0x31, 0xd2, 0x31, 0xf6, 0x48, 0x89, 0xdf,
   0xe8, 0xcb, 0xf1, 0xff, 0xff, 0x48, 0x83, 0xc4, 0x20, 0xba, 0x01, 0x00, 0x00, 0x00, 0x31, 0xf6,
   0x6a, 0x00, 0x45, 0x31, 0xc9, 0x41, 0xb8, 0x0b, 0x00, 0x00, 0x00, 0xb9, 0x39, 0x00, 0x00, 0x00,
   0x6a, 0x06, 0x48, 0x89, 0xdf, 0xe8, 0xa6, 0xf1, 0xff, 0xff, 0x48, 0x63, 0xab, 0x38, 0x01, 0x00,
   0x00, 0x58, 0x5a, 0x83, 0xfd, 0x40, 0x0f, 0x84, 0xac, 0x00, 0x00, 0x00, 0x8d, 0x45, 0x01, 0xbe,
   0x03, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0x89, 0x83, 0x38, 0x01, 0x00, 0x00, 0xe8, 0x0e, 0xee,
   0xff, 0xff, 0x89, 0x44, 0xab, 0x38, 0x83, 0x83, 0x3c, 0x01, 0x00, 0x00, 0x01, 0x6a, 0x10, 0x41,
   0xb9, 0x01, 0x00, 0x00, 0x00, 0x41, 0xb8, 0x0b, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x6a, 0x07, 0xb9,
   0x8b, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0xe8, 0x4f, 0xf1, 0xff,
   0xff, 0x6a, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x45, 0x31, 0xc9, 0x6a, 0x06, 0x41, 0xb8, 0x04,
   0x00, 0x00, 0x00, 0xb9, 0xc1, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x48, 0x89, 0xdf, 0xe8, 0x2e, 0xf1,
   0xff, 0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x83, 0xc4, 0x20, 0x3b, 0x53, 0x14, 0x74, 0x49, 0x48,
   0x8b, 0x43, 0x08, 0x8d, 0x4a, 0x01, 0x48, 0x89, 0xdf, 0x45, 0x31, 0xc9, 0x41, 0xb8, 0x06, 0x00,
   0x00, 0x00, 0x89, 0x4b, 0x10, 0x31, 0xf6, 0xb9, 0x01, 0x00, 0x00, 0x00, 0xc6, 0x04, 0x10, 0x03,
   0xba, 0x01, 0x00, 0x00, 0x00, 0x6a, 0x00, 0x6a, 0x0b, 0xe8, 0xf2, 0xf0, 0xff, 0xff, 0x48, 0x83,
   0xc4, 0x18, 0x5b, 0x5d, 0xc3, 0x0f, 0x1f, 0x00, 0xc6, 0x83, 0x58, 0x01, 0x00, 0x00, 0x01, 0xe9,
   0x69, 0xff, 0xff, 0xff, 0x0f, 0x1f, 0x40, 0x00, 0x85, 0xd2, 0x75, 0x24, 0xbe, 0x00, 0x10, 0x00,
   0x00, 0xba, 0x00, 0x10, 0x00, 0x00, 0x89, 0x53, 0x14, 0x48, 0x8b, 0x7b, 0x08, 0xe8, 0xae, 0xc9,
   0xff, 0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x89, 0x43, 0x08, 0xeb, 0x97, 0x0f, 0x1f, 0x40, 0x00,
   0x01, 0xd2, 0x48, 0x63, 0xf2, 0xeb, 0xdf, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]

variable [G : EngineGS] {E : CoPset} {Φ : Byte → IP}

theorem xea_code : textCode ⊢ codeAt 0x4096b0#64 xeaCode := textCode_code (by decide +kernel)

/-- The model's `deoptIf (some c)`, on both paths. -/
def xeaDeopt (c : Nat) (s : Jit.JS) : Jit.JS :=
  if s.guards.length = 64 then { s with failed := true }
  else { s with
    buf := s.buf ++ Jit.branchFwdB (some c)
    guards := s.guards ++ [s.buf.length + 2]
    nguardsTotal := s.nguardsTotal + 1 }

theorem xea_deoptIf (c : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.deoptIf (some c)) i s).2 = xeaDeopt c s := by
  unfold xeaDeopt
  by_cases h : s.guards.length = 64
  · simp [Jit.deoptIf, Jit.jexec_bind, h, Jit.fail]; rfl
  · simp [Jit.deoptIf, Jit.jexec_bind, h, Jit.jexec_branchFwdB, Jit.branchFwdB, Jit.le32]
    rfl

def xeaE1 := Jit.emitB 0 0 0x8b 11 true 7 4
def xeaE2 := Jit.emitB 0 0 0x89 6 false 6 0
def xeaE3 := Jit.emitB 0 1 0x39 11 false 6 0
def xeaE4 := Jit.emitB 0 1 0x8b 11 true 7 16
def xeaE5 := Jit.emitB 0 1 0xc1 4 false 6 0
def xeaE6 := Jit.emitB 0 1 0x01 6 false 11 0

theorem xea_jexec (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec Jit.elemAddr i s).2 =
      let s4 := xeaDeopt 3 { s with buf := s.buf ++ xeaE1 ++ xeaE2 ++ xeaE3 }
      { s4 with buf := s4.buf ++ xeaE4 ++ xeaE5 ++ [3#8] ++ xeaE6 } := by
  simp only [Jit.elemAddr, Jit.jexec_bind, Jit.LOAD32, Jit.MOV32, Jit.ALU, Jit.LOAD, Jit.SHIFTI,
    Jit.jexec_emit, xea_deoptIf, Jit.jexec_put8]
  simp [xeaE1, xeaE2, xeaE3, xeaE4, xeaE5, xeaE6, Jit.T0, Jit.RDI, Jit.RSI, Jit.AR_LEN, Jit.AR_DATA,
    Jit.ALU_CMP, Jit.ALU_ADD, Jit.SH_SHL, Jit.CC_AE, Jit.R11]

theorem xea_i32_len (vs : List (BitVec 32)) : (xjI32 vs).length = 4 * vs.length := by
  induction vs <;> simp_all [xjI32]; try omega

theorem xea_i32_set (vs : List (BitVec 32)) (n : Nat) (w : BitVec 32) (h : n < vs.length) :
    xjI32 (vs.set n w) = (xjI32 vs).take (4 * n) ++ bytesOf 4 w ++ (xjI32 vs).drop (4 * n + 4) := by
  induction vs generalizing n with
  | nil => simp at h
  | cons v vs ih =>
    cases n with
    | zero => simp [xjI32]
    | succ n =>
      simp only [List.set_cons_succ, List.length_cons] at h ⊢
      have := ih n (by omega)
      simp only [xjI32, List.flatMap_cons] at this ⊢
      rw [this]
      have hv : (bytesOf 4 v).length = 4 := by simp [bytesOf]
      rw [show 4 * (n + 1) = (bytesOf 4 v).length + 4 * n by omega,
        show (bytesOf 4 v).length + 4 * n + 4 = (bytesOf 4 v).length + (4 * n + 4) by omega,
        List.take_append, List.drop_append]
      simp only [List.take_of_length_le (show (bytesOf 4 v).length ≤ (bytesOf 4 v).length + 4 * n by omega),
        List.drop_of_length_le (show (bytesOf 4 v).length ≤ (bytesOf 4 v).length + (4 * n + 4) by omega)]
      simp

set_option hygiene false in
/-- Side goals of a 4-byte access. -/
macro "xeaside4" : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp [bytesOf])).canonical)
  | (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  | (simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  | exact writes_store _
  | exact hdat.load4 hfit
  | exact hdat.store (n := 4) (by simp [bytesOf]) (by decide) _)

theorem xea_take_set {α} (vs : List α) (n : Nat) (w : α) (h : n < vs.length) :
    (vs.set n w).take (n + 1) = vs.take n ++ [w] := by
  induction vs generalizing n with
  | nil => simp at h
  | cons v vs ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.set_cons_succ, List.take_succ_cons, List.length_cons] at h ⊢
      rw [ih n (by omega)]; simp

theorem xea_G {j : Addr} {gs : List Nat} {tot : Nat} : xjGuards j gs tot ⊣⊢ iprop(∃ vs : List (BitVec 32),
    ⌜gs.length ≤ 64 ∧ vs.length = 64 ∧ vs.take gs.length = gs.map (BitVec.ofNat 32)⌝ ∗
    bytesAt (j + 56#64) rwPerm (xjI32 vs) ∗ ptsN (j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 gs.length) ∗
    ptsN (j + 316#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 tot)) := by
  unfold xjGuards; exact .rfl

theorem xea_F {j : Addr} {b : Bool} :
    xjFailed j b ⊣⊢ ptsN (j + 344#64) (.own 1) rwPerm 1 (if b then (1 : BitVec (8 * 1)) else 0) := by
  unfold xjFailed; exact .rfl

theorem xea_F1 {j : Addr} : ptsN (j + 344#64) (.own 1) rwPerm 1 (1 : BitVec (8 * 1)) ⊢ xjFailed j true := by
  unfold xjFailed; exact .rfl

theorem xea_split (vs : List (BitVec 32)) (n : Nat) (h : n < vs.length) (a : Addr) :
    bytesAt a rwPerm (xjI32 vs) ⊢ bytesAt a rwPerm ((xjI32 vs).take (4 * n)) ∗
      (∃ w : BitVec 32, ptsN (a + BitVec.ofNat 64 (4 * n)) (.own 1) rwPerm 4 w) ∗
      bytesAt (a + BitVec.ofNat 64 (4 * n + 4)) rwPerm ((xjI32 vs).drop (4 * n + 4)) := by
  iintro H
  ihave ⟨H1, H2, H3⟩ := (bytes_word (xjI32 vs) (4 * n) 4 a (by rw [xea_i32_len]; omega)).1 $$ H
  iframe H1
  iframe H3
  iexists _
  iexact H2

theorem xea_join (vs : List (BitVec 32)) (n : Nat) (h : n < vs.length) (a : Addr) (w : BitVec 32) :
    ⊢ bytesAt a rwPerm ((xjI32 vs).take (4 * n)) -∗ ptsN (a + BitVec.ofNat 64 (4 * n)) (.own 1) rwPerm 4 w -∗
      bytesAt (a + BitVec.ofNat 64 (4 * n + 4)) rwPerm ((xjI32 vs).drop (4 * n + 4)) -∗
      bytesAt a rwPerm (xjI32 (vs.set n w)) := by
  iintro H1 H2 H3
  rw [xea_i32_set vs n w h]
  iapply (bytesQ_set_word (xjI32 vs) (4 * n) 4 a w (by rw [xea_i32_len]; omega)).1
  iframe

theorem xea_closeG {j : Addr} (gs : List Nat) (tot : Nat) (vs : List (BitVec 32)) (h1 : gs.length ≤ 64)
    (h2 : vs.length = 64) (h3 : vs.take gs.length = gs.map (BitVec.ofNat 32)) :
    ⊢ bytesAt (j + 56#64) rwPerm (xjI32 vs) -∗ ptsN (j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 gs.length) -∗
      ptsN (j + 316#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 tot) -∗ xjGuards j gs tot := by
  iintro H1 H2 H3
  iapply xea_G.2
  iexists vs
  isplitr
  · ipureintro; exact ⟨h1, h2, h3⟩
  iframe

theorem xea_bf_len : (Jit.branchFwdB (some 3)).length = 6 := by simp [Jit.branchFwdB, Jit.le32]

section deopt
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 8000000 in
theorem xea_deopt {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp j : Addr} {os : OS} {s : Jit.JS}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40971a#64) (h4 : (f .GPR)[4]! = sp - 40) (h3 : (f .GPR)[3]! = j)
    (hk : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]!)
    (hal : sp.toNat % 16 = 8) (hsl : 328 ≤ sp.toNat) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x4096b0#64 xeaCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 224) 25 -∗ xjOs os -∗
      xjBuf j s.buf -∗ xjGuards j s.guards s.nguardsTotal -∗ xjFailed j s.failed -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40974d#64 ∧ (f' .GPR)[4]! = sp - 24 ∧ (f' .GPR)[3]! = j ∧
          ∀ i ∈ [12, 13, 14, 15], (f' .GPR)[i]! = Gr[i]!⌝ -∗
        slots (sp - 224) 25 -∗ xjOs os -∗ xjBuf j (xeaDeopt 3 s).buf -∗
        xjGuards j (xeaDeopt 3 s).guards (xeaDeopt 3 s).nguardsTotal -∗ xjFailed j (xeaDeopt 3 s).failed -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs Hos HB HGd HF K
  ihave ⟨%vs, %⟨hg1, hg2, hg3⟩, Hv, Hn, Ht⟩ := xea_G.1 $$ HGd
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := sp - 40) 23 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, P1⟩, Hs1⟩ := slots_succ.1 $$ Hs1
  ihave Hs1 := slots_mv (b := sp - 32) (by bv_omega) $$ Hs1
  ihave ⟨⟨%w2, P2⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 4 (j + 312#64) (BitVec.ofNat 32 s.guards.length), ptsN_eq_bytes 8 (sp - 40) w1,
    ptsN_eq_bytes 8 (sp - 32) w2]
  xstep Hc with Hn (v := BitVec.ofNat 32 s.guards.length)
  all_goals try (rw [h3])
  all_goals try pside
  xstep Hc with P1 (v := w1)
  all_goals try (rw [h4])
  all_goals try mside
  have h4v : (G0 : Vector (BitVec 64) 16)[4]! + 8 = sp - 32 := by
    show G0[4]! + 8 = _; rw [h4]; bv_omega
  xstep Hc with P2 (v := w2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (rw [h4v])
  all_goals try mside
  ihave P1 := ptsN_of_bytes $$ P1
  ihave P1 := slots_of_ptsN $$ P1
  ihave Hs := slots_cat 23 1 (b := sp - 40) (by bv_omega) $$ Hs P1
  have hsx := cs_sext_ofNat (a := s.guards.length) (by omega)
  have hebp : gpr32 f 5 = BitVec.ofNat 32 s.guards.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsx]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  have q3 : (f .GPR)[3]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  have q4 : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    show G0[4]! + 8 + 8 = _; rw [h4]; bv_omega
  have q5 : (f .GPR)[5]! = BitVec.ofNat 64 s.guards.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsx]
  have qk : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := fun i hi => by
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hk _ (by simp))
  generalize hG1 : f .GPR = G1 at *
  replace q3 : (G1 : Vector (BitVec 64) 16)[3]! = j := q3
  replace q4 : (G1 : Vector (BitVec 64) 16)[4]! = sp - 24 := q4
  replace q5 : (G1 : Vector (BitVec 64) 16)[5]! = BitVec.ofNat 64 s.guards.length := q5
  replace qk : ∀ i ∈ [12, 13, 14, 15], (G1 : Vector (BitVec 64) 16)[i]! = Gr[i]! := qk
  xstep Hc
  rw [hebp] at hrip
  clear hebp hk h4 h3
  by_cases hfull : s.guards.length = 64
  · have hz : (BitVec.ofNat 32 s.guards.length - 64#32 == 0) = true := by rw [hfull]; decide
    simp only [hz] at hrip
    simp at hrip
    ihave HF := xea_F.1 $$ HF
    rw [ptsN_eq_bytes 1 (j + 344#64) _]
    xstep Hc with HF writes (bytesOf 1 (1 : BitVec (8 * 1)))
    all_goals try (rw [hgpr])
    all_goals try (rw [q3])
    all_goals try pside
    ihave HF := ptsN_of_bytes $$ HF
    ihave HF := xea_F1 $$ HF
    xstep Hc
    have hd : xeaDeopt 3 s = { s with failed := true } := by simp [xeaDeopt, hfull]
    rw [hd]
    ihave Hn := ptsN_of_bytes $$ Hn
    ihave HGd := xea_closeG (j := j) s.guards s.nguardsTotal vs hg1 hg2 hg3 $$ Hv Hn Ht
    ihave P2 := ptsN_of_bytes $$ P2
    ihave P2 := slots_of_ptsN $$ P2
    ihave Hs := slots_cat 24 1 (b := sp - 32) (by bv_omega) $$ Hs P2
    iapply K $$ %f %⟨hcfg, hrip, by rw [hgpr]; exact q4, by rw [hgpr]; exact q3,
      fun i hi => by rw [hgpr]; exact qk i hi⟩ Hs Hos HB HGd HF
  · have hz : (BitVec.ofNat 32 s.guards.length - 64#32 == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro h; apply hfull
      have h' := congrArg BitVec.toNat h
      simp [BitVec.toNat_sub] at h'; omega
    simp only [hz] at hrip
    simp at hrip
    xstep Hc
    xstep Hc
    xstep Hc
    have hx : gpr32 f 0 = BitVec.ofNat 32 (s.guards.length + 1) := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, q5]
      apply BitVec.eq_of_toNat_eq; simp; try omega
    xstep Hc with Hn writes (bytesOf 4 (BitVec.ofNat 32 (s.guards.length + 1)))
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q3])
    all_goals try (rw [q3])
    all_goals try (rw [hx])
    all_goals try pside
    ihave Hn := ptsN_of_bytes $$ Hn
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x409742#64 := ⟨_, rfl⟩
    have h4b : (f .GPR)[4]! - 8 = sp - 32 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q4]; bv_omega
    have h4b' : (G1 : Vector (BitVec 64) 16)[4]! - 8 = sp - 32 := by rw [q4]; bv_omega
    xstep Hc with P2 writes (bytesOf 8 ra1)
    all_goals try (rw [h4b])
    all_goals try (rw [h4b'])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = sp - 32 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; exact h4b'
    have h7c : (f .GPR)[7]! = j := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, q3]
    have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 3 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; rfl
    have hkc : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[i]! = G1[i]! := fun i hi => by
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
    have M := branch_fwd_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (os := os)
      (pm := pm) (j := j) (bs := s.buf) (cc := some 3) hcfg hrip rfl (by rw [h4c]; bv_omega)
      (by rw [h4c]; bv_omega) h7c h6c (by intro c hc; cases hc; decide) (by omega)
    rw [h4c, show sp - 32 - 192 = sp - 224 by bv_omega] at M
    iapply M $$ HR HΦ Hs Hos HB P2
    iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%hax, Hs, Hos, HB⟩ P2
    subst hra1
    ihave P2 := xeb_slot $$ P2
    have g3 : (f2 .GPR)[3]! = j := by rw [hk2 3 (by decide), hkc 3 (by simp)]; exact q3
    have g5 : (f2 .GPR)[5]! = BitVec.ofNat 64 s.guards.length := by
      rw [hk2 5 (by decide), hkc 5 (by simp)]; exact q5
    have g4 : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; bv_omega
    have gk : ∀ i ∈ [12, 13, 14, 15], (f2 .GPR)[i]! = Gr[i]! := fun i hi => by
      rw [hk2 i (by simp at hi ⊢; omega), hkc i (by simp at hi ⊢; omega)]; exact qk i hi
    have hx2 : gpr32 f2 0 = BitVec.ofNat 32 (s.buf.length + 2) := by
      simp only [gpr32]; rw [hax]; simp only [List.length_append, xea_bf_len]; congr 1
    clear hk2 hkc M
    have hn : s.guards.length < vs.length := by omega
    ihave ⟨Hv1, ⟨%w3, Hw⟩, Hv3⟩ := xea_split vs s.guards.length hn (j + 56#64) $$ Hv
    rw [ptsN_eq_bytes 4 _ w3]
    have hadr : (f2 .GPR)[3]! + (f2 .GPR)[5]! <<< 2#2 + 56#64 =
        j + 56#64 + BitVec.ofNat 64 (4 * s.guards.length) := by
      rw [g3, g5]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]; omega
    xstep Hc with Hw writes (bytesOf 4 (BitVec.ofNat 32 (s.buf.length + 2)))
    all_goals try (rw [hadr])
    all_goals try (rw [hx2])
    all_goals try pside
    ihave Hw := ptsN_of_bytes $$ Hw
    ihave Hv := xea_join vs s.guards.length hn (j + 56#64) _ $$ Hv1 Hw Hv3
    rw [ptsN_eq_bytes 4 (j + 316#64) (BitVec.ofNat 32 s.nguardsTotal)]
    have g3' : (f2 .GPR)[3]! + 316#64 = j + 316#64 := by rw [g3]
    xstep Hc with Ht writes (bytesOf 4 (BitVec.ofNat 32 s.nguardsTotal + 1#32)) (v := BitVec.ofNat 32 s.nguardsTotal)
    all_goals try (rw [hgpr])
    all_goals try (rw [g3'])
    all_goals try xeaside4
    rw [show BitVec.ofNat 32 s.nguardsTotal + 1#32 = BitVec.ofNat 32 (s.nguardsTotal + 1) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
    ihave Ht := ptsN_of_bytes $$ Ht
    have hd : xeaDeopt 3 s = { s with
        buf := s.buf ++ Jit.branchFwdB (some 3)
        guards := s.guards ++ [s.buf.length + 2]
        nguardsTotal := s.nguardsTotal + 1 } := by simp [xeaDeopt, hfull]
    rw [hd]
    have C := xea_closeG (j := j) (s.guards ++ [s.buf.length + 2]) (s.nguardsTotal + 1)
      (vs.set s.guards.length (BitVec.ofNat 32 (s.buf.length + 2))) (by simp; omega) (by simp [hg2])
      (by rw [List.length_append, List.length_singleton, xea_take_set _ _ _ hn, hg3]; simp)
    simp only [List.length_append, List.length_singleton] at C
    ihave HGd := C $$ Hv Hn Ht
    ihave Hs := slots_cat 24 1 (b := sp - 32) (by bv_omega) $$ Hs P2
    iapply K $$ %f %⟨hcfg, hrip, by rw [hgpr]; exact g4, by rw [hgpr]; exact g3,
      fun i hi => by rw [hgpr]; exact gk i hi⟩ Hs Hos HB HGd HF
end deopt

/-- The state after the `put8(3)` site (registers for the following `emit`). -/
def xeaQ (Gr : Vector (BitVec 64) 16) (s : Addr) (f : Regs) : Prop :=
  xpPost Gr s (· = 0x4097c0#64) f ∧ (f .GPR)[7]! = Gr[3]! ∧ (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 ∧
    (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 1 ∧ (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 6 ∧
    (f .GPR)[9]!.setWidth 8 = 0#8

section site
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] {os : OS}

set_option maxHeartbeats 8000000 in
theorem xea_t1 {Gr : Vector (BitVec 64) 16} {f : Regs} {s j b : Addr}
    {cap : Nat} {code : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x4097a3#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h0 : (f .GPR)[0]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 code.length)
    (hr : xpK Gr f) (hlt : code.length < cap) :
    ⊢ codeAt 0x4096b0#64 xeaCode -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗ gbuf b cap code -∗
      (∀ f', ⌜xeaQ Gr s f'⌝ -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        gbuf b cap (code ++ [0x3#8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hlen Bc K
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  simp only [ptsN_eq_bytes]
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (code.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f 1 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (rw [h3])
  all_goals try (rw [hl])
  all_goals try pside
  xstep Hc
  xstep Hc
  xstep Hc with Hb writes (bytesOf 1 (0x3#8 : BitVec 8))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h0, h2])
  all_goals try (rw [hr 5 (by decide)])
  all_goals try pside
  have hpost : xeaQ Gr s f := by
    refine ⟨⟨hcfg, by rw [hrip], ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
    · exact (fun i hi => by
        rw [hgpr]
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hr _ (by decide))
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      exact hr 3 (by decide)
    all_goals (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
  subst hl1
  rw [xp_byte code]
  ihave Bc := Kc $$ Hb
  iapply K $$ %f %hpost Hlen Bc

set_option maxHeartbeats 8000000 in
theorem xea_g1 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm}
    {s j b : Addr} {nc : Nat} {code : List Byte} {wc : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x4097f6#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (hr : xpK Gr f) (hn : code.length < nc) (hn1 : nc < 2 ^ 31) :
    ⊢ codeAt 0x4096b0#64 xeaCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b code.length code -∗
      (∀ f' (b' : Addr), ⌜xeaQ Gr s f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nc) -∗ gbuf b' nc (code ++ [0x3#8]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW Hpb Hlen Hcap Bc K
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := s - 8) 18 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 4 (j + 20#64) wc, ptsN_eq_bytes 8 (j + 8#64) b,
    ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 code.length), ptsN_eq_bytes 8 (s - 8) w1]
  obtain ⟨c1, hc1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 nc := ⟨_, rfl⟩
  have hx : gpr32 f 2 = c1 := by
    simp only [gpr32, hG, h2, hc1]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hcap writes (bytesOf 4 c1)
  all_goals try (rw [h3])
  all_goals try (rw [hx])
  all_goals try pside
  xstep Hc with Hpb (v := b)
  all_goals try (rw [h3])
  all_goals try mside
  have hs8 : (f .GPR)[4]! - 8 = s - 8 := by
    first | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]) | rw [h4]
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x409802#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = s - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = b := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 nc := by
    first | (rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]) | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6])
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (first | (rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]) | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])) <;> exact hr _ (by decide)
  have M := xp_xrealloc_os (os := os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (cap := code.length) (n := nc) (bs := code) hcfg hrip rfl h6c (by omega) (by omega) (by omega)
  rw [h4c, h7c, show s - 8 - 144 = s - 152 by bv_omega] at M
  iapply M $$ HR HΦ Hs HW Bc H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, HW, Bc⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  ihave Hs := slots_cat 18 1 (by bv_omega) $$ Hs H0
  clear hgpr e1 hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  have h32 : G2[3]! = j := by rw [hk2 3 (by decide), hk1 3 (by decide), hj]
  xstep Hc with Hlen (v := BitVec.ofNat 32 code.length)
  all_goals try (rw [h32])
  all_goals try pside
  obtain ⟨b2, hb2⟩ : ∃ v : BitVec 64, v = G2[0]! := ⟨_, rfl⟩
  xstep Hc with Hpb writes (bytesOf 8 b2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h32])
  all_goals try (subst hb2; mside)
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  subst hc1 hb2
  iapply xea_t1 (Gr := Gr) (s := s) (j := j) (b := G2[0]!) (cap := nc) (code := code) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [h42]; bv_omega)
    hj
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact cs_sext_ofNat (by omega))
    (fun i hi => by
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;>
        rw [hk2 _ (by decide), hk1 _ (by decide)])
    hn $$ Hc Hlen Bc
  iintro %f' %hp Hlen Bc
  iapply K $$ %f' %(G2[0]!) %hp Hs HW Hpb Hlen Hcap Bc

set_option maxHeartbeats 8000000 in
theorem xea_s1 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x409792#64) (h4 : (f .GPR)[4]! = s - 32) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x4096b0#64 xeaCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xeaQ Gr s f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j (bs ++ [0x3#8]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW HB K
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 4 (j + 20#64) (BitVec.ofNat 32 cap),
    ptsN_eq_bytes 8 (j + 8#64) b]
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (rw [h3])
  all_goals try pside
  xstep Hc
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h3])
  all_goals try pside
  rw [hx2] at hzf
  xstep Hc
  have hk4 : (f .GPR)[4]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; try bv_omega
  have hk3 : (f .GPR)[3]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact cs_sext_ofNat (by omega)
  have hkr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := (fun i hi => by
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hr _ (by decide))
  clear hgpr
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases hc : bs.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    have hx : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
      simp only [gpr32, hk2]; apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    rw [hx] at hzf
    xstep Hc
    ihave Hpb := ptsN_of_bytes $$ Hpb
    by_cases hz : bs.length = 0
    ·
      rw [if_neg (by rw [hz]; decide)] at hrip
      xstep Hc
      xstep Hc
      ihave K := (xp_close_grow (P := xeaQ Gr s) (y := 0x3#8) (nc := 4096) (by omega) (by omega)) $$ K
      iapply xea_g1 (Gr := Gr) (j := j) (b := b) (nc := 4096) (code := bs) hcfg hrip
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4]) hj
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
        (fun i hi => by
          rw [hgpr]
          simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hkr _ (by decide))
        (by omega) (by omega) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc K
    ·
      rw [if_pos (by
        have : BitVec.ofNat 32 bs.length ≠ 0 := by
          intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have h' : (BitVec.ofNat 32 bs.length == 0) = false := beq_eq_false_iff_ne.mpr this
        rw [h']; rfl)] at hrip
      have hx2 : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
        simp only [gpr32, hgpr, hk2]; apply BitVec.eq_of_toNat_eq; simp
      xstep Hc
      rw [hx2] at hgpr
      have hy : gpr32 f 2 = BitVec.ofNat 32 (2 * bs.length) := by
        simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp; omega
      xstep Hc
      rw [hy] at hgpr
      xstep Hc
      ihave K := (xp_close_grow (P := xeaQ Gr s) (y := 0x3#8) (nc := (2 * bs.length)) (by omega) (by omega)) $$ K
      iapply xea_g1 (Gr := Gr) (j := j) (b := b) (nc := (2 * bs.length)) (code := bs) hcfg hrip
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4]) hj
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
            apply BitVec.eq_of_toNat_eq; simp; omega)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
            exact cs_sext_ofNat (by omega))
        (fun i hi => by
          rw [hgpr]
          simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hkr _ (by decide))
        (by omega) (by omega) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc K
  · have hne2 : (BitVec.ofNat 32 bs.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    xstep Hc with Hpb (v := b)
    all_goals try (rw [hk3])
    all_goals try mside
    ihave Hpb := ptsN_of_bytes $$ Hpb
    ihave K := (xp_close_room (P := xeaQ Gr s) (Ψ := fun f' => WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})
      (y := 0x3#8) (by omega) (by omega)) $$ Hs HW Hpb Hcap K
    iapply xea_t1 (Gr := Gr) (s := s) (j := j) (b := b) (cap := cap) (code := bs) hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4]) hj
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk2])
      (fun i hi => by
        rw [hgpr]
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hkr _ (by decide))
      (by omega) $$ Hc Hlen Bc K

end site

section call
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 8000000 in
theorem xea_call {f : Regs} {pm : Perm} {c j a : Addr} {os : OS} {bs : List Byte} {va vd : BitVec 64}
    {pfx w opc reg rm : Nat} {mem : Bool} {disp : Int}
    (hcfg : Cfg f) (hrip : f .RIP = a)
    (ha : a = 0x4096d2#64 ∨ a = 0x4096f0#64 ∨ a = 0x409715#64 ∨ a = 0x40976c#64 ∨ a = 0x40978d#64 ∨
      a = 0x4097c9#64)
    (h4 : (f .GPR)[4]! = c) (hal : c.toNat % 16 = 0) (hsl : 272 ≤ c.toNat)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pfx)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 w) (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 opc)
    (h8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 reg)
    (h9 : (f .GPR)[9]!.setWidth 8 = if mem then 1#8 else 0#8)
    (hva : va.setWidth 32 = BitVec.ofNat 32 rm) (hvd : vd.setWidth 32 = BitVec.ofInt 32 disp)
    (hpfx : pfx < 256) (hw : w < 2) (hopc : opc < 65536) (hreg : reg < 16) (hrm : rm < 16)
    (hd1 : -2 ^ 31 ≤ disp) (hd2 : disp < 2 ^ 31) (hl : bs.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x4096b0#64 xeaCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (c - 232) 29 -∗ xjOs os -∗ xjBuf j bs -∗
      ptsN c (.own 1) rwPerm 8 va -∗ ptsN (c + 8#64) (.own 1) rwPerm 8 vd -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = a + 5#64 ∧ (f' .GPR)[4]! = c ∧ ∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        slots (c - 232) 29 -∗ xjOs os -∗ xjBuf j (bs ++ SafeJIT.X86.Jit.emitB pfx w opc reg mem rm disp) -∗
        ptsN c (.own 1) rwPerm 8 va -∗ ptsN (c + 8#64) (.own 1) rwPerm 8 vd -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs Hos HB Pa Pd K
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := c - 8) 28 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 8 (c - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = a + 5#64 := ⟨_, rfl⟩
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    xstep Hc with H0 writes (bytesOf 8 ra1)
    all_goals try (rw [h4])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = c - 8 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]
    have hk : ∀ i ∈ [1, 2, 3, 5, 6, 7, 8, 9, 12, 13, 14, 15], (f .GPR)[i]! = G0[i]! := fun i hi => by
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
    have M := xp_emit_os (os := os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
      (dqa := .own 1) (pa := rwPerm) (va := va) (vd := vd) (j := j) (bs := bs) (pfx := pfx) (w := w)
      (opc := opc) (reg := reg) (rm := rm) (mem := mem) (disp := disp) hcfg hrip rfl rfl
      (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega)
      (by rw [hk 7 (by simp)]; exact h7) (by rw [hk 6 (by simp)]; exact h6)
      (by rw [hk 2 (by simp)]; exact h2) (by rw [hk 1 (by simp)]; exact h1)
      (by rw [hk 8 (by simp)]; exact h8) (by rw [hk 9 (by simp)]; exact h9)
      hva hvd hpfx hw hopc hreg hrm hd1 hd2 hl
    rw [h4c, show c - 8 - 224 = c - 232 by bv_omega, show c - 8 + 8#64 = c by bv_omega,
      show c - 8 + 16#64 = c + 8#64 by bv_omega] at M
    iapply M $$ HR HΦ Hs Hos HB H0 Pa Pd
    iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, Hos, HB, Pa, Pd⟩ H0
    subst hra1
    ihave H0 := xeb_slot $$ H0
    ihave Hs := slots_cat 28 1 (b := c - 8) (by bv_omega) $$ Hs H0
    iapply K $$ %f2 %⟨hcfg2, hrip2, by rw [h42]; bv_omega, fun i hi => by
      rw [hk2 i hi, hk i (by simp at hi ⊢; omega)]⟩ Hs Hos HB Pa Pd
end call

section rest
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 8000000 in
theorem xea_r1 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp j : Addr} {os : OS} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40974d#64) (h4 : (f .GPR)[4]! = sp - 24) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (hal : sp.toNat % 16 = 8) (hsl : 328 ≤ sp.toNat) (hl : bs.length + 64 < 2 ^ 29) :
    ⊢ codeAt 0x4096b0#64 xeaCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 320) 38 -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xeaQ Gr (sp - 24) f'⌝ -∗ slots (sp - 320) 38 -∗ xjOs os -∗
        xjBuf j (bs ++ xeaE4 ++ xeaE5 ++ [3#8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  have h4v : (G0 : Vector (BitVec 64) 16)[4]! = sp - 24 := h4
  iintro #Hc #HR #HΦ Hs Hos HB K
  ihave ⟨Hs, Hs3⟩ := (slots_split (b := sp - 40) 35 3 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w40, P40⟩, Hs3⟩ := slots_succ.1 $$ Hs3
  ihave Hs3 := slots_mv (b := sp - 32) (by bv_omega) $$ Hs3
  ihave ⟨⟨%w32, P32⟩, S24⟩ := slots_succ.1 $$ Hs3
  ihave S24 := slots_mv (b := sp - 24) (by bv_omega) $$ S24
  rw [ptsN_eq_bytes 8 (sp - 32) w32, ptsN_eq_bytes 8 (sp - 40) w40]
  xstep Hc with P32 writes (bytesOf 8 (0x10#64))
  all_goals try (rw [h4, show sp - 24 - 8 = sp - 32 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc with P40 writes (bytesOf 8 (7#64))
  all_goals try (rw [h4, show sp - 24 - 8 - 8 = sp - 40 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  ihave P40 := ptsN_of_bytes $$ P40
  ihave P32 := ptsN_of_bytes $$ P32
  ihave ⟨Hs6, Hs⟩ := (slots_split (b := sp - 272) 6 29 (by bv_omega)).1 $$ Hs
  have hkA : xpK Gr f := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hr _ (by decide))
  have C := xea_call (E := E) (Φ := Φ) (pm := pm) (c := sp - 40) (j := j) (os := os) (bs := bs) (va := 7#64)
    (vd := 0x10#64) (pfx := 0) (w := 1) (opc := 0x8b) (reg := 11) (rm := 7) (mem := true) (disp := 16)
    hcfg hrip (by simp) (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [h4v]; bv_omega)
    (by bv_omega) (by bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  rw [show sp - 40 - 232 = sp - 272 by bv_omega, show sp - 40 + 8#64 = sp - 32 by bv_omega] at C
  iapply C $$ Hc HR HΦ Hs Hos HB P40 P32
  iintro %f1 %⟨hc1, hr1, h41, hk1⟩ Hs Hos HB P40 P32
  have hkB : xpK Gr f1 := fun i hi => (hk1 i hi).trans (hkA i hi)
  have h31 : (f1 .GPR)[3]! = j := (hkB 3 (by decide)).trans hj
  clear hkA hk1
  clear hgpr
  replace hr1 : f1 .RIP = 0x409771#64 := hr1
  unfold xpK at hkB
  generalize hG1 : f1 .GPR = G1 at *
  have h4w : (G1 : Vector (BitVec 64) 16)[4]! = sp - 40 := h41
  ihave Hs := slots_cat (b := sp - 272) 6 29 (by bv_omega) $$ Hs6 Hs
  ihave ⟨Hs, Hs2⟩ := (slots_split (b := sp - 56) 33 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w56, P56⟩, Hs2⟩ := slots_succ.1 $$ Hs2
  ihave Hs2 := slots_mv (b := sp - 48) (by bv_omega) $$ Hs2
  ihave ⟨⟨%w48, P48⟩, -⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 (sp - 48) w48, ptsN_eq_bytes 8 (sp - 56) w56]
  xstep Hc with P48 writes (bytesOf 8 (0#64))
  all_goals try (rw [h4w, show sp - 40 - 8 = sp - 48 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc with P56 writes (bytesOf 8 (6#64))
  all_goals try (rw [h4w, show sp - 40 - 8 - 8 = sp - 56 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  ihave P56 := ptsN_of_bytes $$ P56
  ihave P48 := ptsN_of_bytes $$ P48
  ihave ⟨Hs4, Hs⟩ := (slots_split (b := sp - 288) 4 29 (by bv_omega)).1 $$ Hs
  have hkA : xpK Gr f := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hkB _ (by decide))
  have C := xea_call (E := E) (Φ := Φ) (pm := pm) (c := sp - 56) (j := j) (os := os)
    (bs := bs ++ SafeJIT.X86.Jit.emitB 0 1 0x8b 11 true 7 16) (va := 6#64)
    (vd := 0#64) (pfx := 0) (w := 1) (opc := 0xc1) (reg := 4) (rm := 6) (mem := false) (disp := 0)
    hcfg hrip (by simp) (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [h4w]; bv_omega)
    (by bv_omega) (by bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h31)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by have := xp_emitB_len 0 1 0x8b 11 true 7 16; simp only [List.length_append]; omega)
  rw [show sp - 56 - 232 = sp - 288 by bv_omega, show sp - 56 + 8#64 = sp - 48 by bv_omega] at C
  iapply C $$ Hc HR HΦ Hs Hos HB P56 P48
  iintro %f2 %⟨hc2, hr2, h42, hk2⟩ Hs Hos HB P56 P48
  have hkC : xpK Gr f2 := fun i hi => (hk2 i hi).trans (hkA i hi)
  ihave P56 := slots_of_ptsN $$ P56
  ihave P48 := slots_of_ptsN $$ P48
  ihave P40 := slots_of_ptsN $$ P40
  ihave P32 := slots_of_ptsN $$ P32
  ihave Hs := slots_cat (b := sp - 288) 4 29 (by bv_omega) $$ Hs4 Hs
  ihave Hs := slots_cat (b := sp - 56) 33 1 (by bv_omega) $$ Hs P56
  ihave Hs := slots_cat (b := sp - 48) 34 1 (by bv_omega) $$ Hs P48
  ihave Hs := slots_cat (b := sp - 40) 35 1 (by bv_omega) $$ Hs P40
  ihave Hs := slots_cat (b := sp - 32) 36 1 (by bv_omega) $$ Hs P32
  ihave ⟨Hs18, Hs⟩ := (slots_split (b := sp - 24 - 152) 18 19 (by bv_omega)).1 $$ Hs
  have hl2 : (bs ++ xeaE4 ++ xeaE5).length + 1 < 2 ^ 29 := by
    have := xp_emitB_len 0 1 0x8b 11 true 7 16; have := xp_emitB_len 0 1 0xc1 4 false 6 0
    simp only [List.length_append, xeaE4, xeaE5]; omega
  unfold xeaE4 xeaE5 at hl2 ⊢
  iapply xea_s1 (s := sp - 24) hc2 hr2 (by rw [h42]; bv_omega) hj hkC hl2 $$ Hc HR HΦ Hs Hos HB
  iintro %f3 %hq Hs Hos HB
  ihave Hs := slots_cat (b := sp - 24 - 152) 18 19 (by bv_omega) $$ Hs18 Hs
  ihave Hs := slots_cat (b := sp - 24) 37 1 (by bv_omega) $$ Hs S24
  iapply K $$ %f3 %hq Hs Hos HB
end rest

section fin
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 8000000 in
theorem xea_r2 {Gr Gr0 : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp j ra : Addr} {os : OS}
    {bs : List Byte} {dq' : DFrac} {pm' : Perm}
    (hq : xeaQ Gr (sp - 24) f) (hj : Gr[3]! = j) (hal : sp.toNat % 16 = 8) (hsl : 328 ≤ sp.toNat)
    (hl : bs.length + 64 < 2 ^ 29) (hpr' : pm'.r = true)
    (h12 : Gr[12]! = Gr0[12]!) (h13 : Gr[13]! = Gr0[13]!) (h14 : Gr[14]! = Gr0[14]!)
    (h15 : Gr[15]! = Gr0[15]!) :
    ⊢ codeAt 0x4096b0#64 xeaCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 320) 38 -∗ xjOs os -∗ xjBuf j bs -∗
      bytesQ (sp - 16) (.own 1) rwPerm (bytesOf 8 Gr0[3]!) -∗ bytesQ (sp - 8) (.own 1) rwPerm (bytesOf 8 Gr0[5]!) -∗
      bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr0 sp ra f'⌝ -∗ slots (sp - 320) 40 -∗ xjOs os -∗ xjBuf j (bs ++ xeaE6) -∗
        bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨⟨hcfg, hrip, h4, hr⟩, h7, h6, h1, h8, h9⟩ := hq
  replace hrip : f .RIP = 0x4097c0#64 := hrip
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  have h4v : (G0 : Vector (BitVec 64) 16)[4]! = sp - 24 := h4
  iintro #Hc #HR #HΦ Hs Hos HB S16 S8 Hra K
  ihave ⟨Hs, Hs3⟩ := (slots_split (b := sp - 40) 35 3 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w40, P40⟩, Hs3⟩ := slots_succ.1 $$ Hs3
  ihave Hs3 := slots_mv (b := sp - 32) (by bv_omega) $$ Hs3
  ihave ⟨⟨%w32, P32⟩, S24⟩ := slots_succ.1 $$ Hs3
  ihave S24 := slots_mv (b := sp - 24) (by bv_omega) $$ S24
  rw [ptsN_eq_bytes 8 (sp - 32) w32, ptsN_eq_bytes 8 (sp - 40) w40]
  xstep Hc
  xstep Hc with P32 writes (bytesOf 8 (0#64))
  all_goals try (rw [h4v, show sp - 24 - 8 = sp - 32 by bv_omega])
  all_goals try mside
  xstep Hc with P40 writes (bytesOf 8 (0xb#64))
  all_goals try (rw [h4v, show sp - 24 - 8 - 8 = sp - 40 by bv_omega])
  all_goals try mside
  ihave P40 := ptsN_of_bytes $$ P40
  ihave P32 := ptsN_of_bytes $$ P32
  ihave ⟨Hs6, Hs⟩ := (slots_split (b := sp - 272) 6 29 (by bv_omega)).1 $$ Hs
  have hkA : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hr _ (by decide))
  have C := xea_call (E := E) (Φ := Φ) (pm := pm) (c := sp - 40) (j := j) (os := os)
    (bs := bs) (va := 0xb#64)
    (vd := 0#64) (pfx := 0) (w := 1) (opc := 0x01) (reg := 6) (rm := 11) (mem := false) (disp := 0)
    hcfg hrip (by simp) (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [h4v]; bv_omega)
    (by bv_omega) (by bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h7.trans hj)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h6)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h1)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h8)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h9)
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  rw [show sp - 40 - 232 = sp - 272 by bv_omega, show sp - 40 + 8#64 = sp - 32 by bv_omega] at C
  iapply C $$ Hc HR HΦ Hs Hos HB P40 P32
  iintro %f1 %⟨hc1, hr1, h41, hk1⟩ Hs Hos HB P40 P32
  have hkB : ∀ i ∈ calleeSaved, (f1 .GPR)[i]! = Gr[i]! := fun i hi => (hk1 i hi).trans (hkA i hi)
  clear hkA hk1 hgpr
  replace hr1 : f1 .RIP = 0x4097ce#64 := hr1
  ihave P40 := slots_of_ptsN $$ P40
  ihave P32 := slots_of_ptsN $$ P32
  ihave Hs := slots_cat (b := sp - 272) 6 29 (by bv_omega) $$ Hs6 Hs
  ihave Hs := slots_cat (b := sp - 40) 35 1 (by bv_omega) $$ Hs P40
  ihave Hs := slots_cat (b := sp - 32) 36 1 (by bv_omega) $$ Hs P32
  ihave Hs := slots_cat (b := sp - 24) 37 1 (by bv_omega) $$ Hs S24
  generalize hG1 : f1 .GPR = G1 at *
  have g1 : (G1 : Vector (BitVec 64) 16)[4]! = sp - 40 := h41
  xstep Hc
  have e1 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have g2 : G2[4]! = sp - 16 := by rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self, g1]; bv_omega
  xstep Hc with S16 (v := Gr0[3]!)
  all_goals try (rw [g2])
  all_goals try mside
  have e2 := hgpr
  generalize hG3 : f .GPR = G3 at *
  have g3 : G3[4]! = sp - 8 := by
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g2]; bv_omega
  xstep Hc with S8 (v := Gr0[5]!)
  all_goals try (rw [g3])
  all_goals try mside
  have e3 := hgpr
  generalize hG4 : f .GPR = G4 at *
  have g4 : G4[4]! = sp := by
    rw [e3]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g3]; bv_omega
  xstep Hc with Hra (v := ra)
  all_goals try (rw [g4])
  all_goals try exact hdat.load8 hfit
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr0 sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4]
    · intro i hi
      have hb := hkB i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rw [hgpr]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e3, e2, e1] at hb ⊢ <;>
        first | rfl | (rw [hb]; assumption)
  ihave S16 := ptsN_of_bytes $$ S16
  ihave S16 := slots_of_ptsN $$ S16
  ihave S8 := ptsN_of_bytes $$ S8
  ihave S8 := slots_of_ptsN $$ S8
  ihave Hs := slots_cat (b := sp - 16) 38 1 (by bv_omega) $$ Hs S16
  ihave Hs := slots_cat (b := sp - 8) 39 1 (by bv_omega) $$ Hs S8
  unfold xeaE6
  iapply K $$ %f %hret Hs Hos HB Hra
end fin

section main
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

theorem xea_unSt {j pmp : Addr} {s : Jit.JS} : xjSt j pmp s ⊢ iprop(⌜∀ x ∈ s.fix, x.2 < s.pcMap.length⌝ ∗
    xjBuf j s.buf ∗ xjPcMap j pmp s.pcMap ∗ xjFix j s.fix ∗ xjDE j s.deoptExit s.epilogue ∗
    xjGuards j s.guards s.nguardsTotal ∗ xjTypes j s.stype s.ssrc s.ltype ∗ xjFailed j s.failed) := by
  unfold xjSt; exact .rfl

theorem xea_close {j pmp : Addr} {s t : Jit.JS} (h1 : t.fix = s.fix) (h2 : t.pcMap = s.pcMap)
    (h3 : t.deoptExit = s.deoptExit) (h4 : t.epilogue = s.epilogue) (h5 : t.stype = s.stype)
    (h6 : t.ssrc = s.ssrc) (h7 : t.ltype = s.ltype) (hpF : ∀ x ∈ s.fix, x.2 < s.pcMap.length) :
    ⊢ xjBuf j t.buf -∗ xjPcMap j pmp s.pcMap -∗ xjFix j s.fix -∗ xjDE j s.deoptExit s.epilogue -∗
      xjGuards j t.guards t.nguardsTotal -∗ xjTypes j s.stype s.ssrc s.ltype -∗ xjFailed j t.failed -∗
      xjSt j pmp t := by
  unfold xjSt; rw [h1, h2, h3, h4, h5, h6, h7]
  iintro HB HP HF HD HG HT HFl
  isplitr
  · ipureintro; exact hpF
  iframe

theorem xea_dfield (c : Nat) (s : Jit.JS) : (xeaDeopt c s).fix = s.fix ∧ (xeaDeopt c s).pcMap = s.pcMap ∧
    (xeaDeopt c s).deoptExit = s.deoptExit ∧ (xeaDeopt c s).epilogue = s.epilogue ∧
    (xeaDeopt c s).stype = s.stype ∧ (xeaDeopt c s).ssrc = s.ssrc ∧ (xeaDeopt c s).ltype = s.ltype := by
  unfold xeaDeopt; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem xea_cv {P Q : IP} (h : P = Q) : P ⊢ Q := h ▸ .rfl

theorem xea_dlen (c : Nat) (s : Jit.JS) : (xeaDeopt c s).buf.length ≤ s.buf.length + 6 := by
  unfold xeaDeopt; split
  · simp
  · simp [Jit.branchFwdB, Jit.le32]

theorem xea_jexec' (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec Jit.elemAddr i s).2 =
      { xeaDeopt 3 { s with buf := s.buf ++ xeaE1 ++ xeaE2 ++ xeaE3 } with
        buf := (xeaDeopt 3 { s with buf := s.buf ++ xeaE1 ++ xeaE2 ++ xeaE3 }).buf ++ xeaE4 ++ xeaE5 ++
          [3#8] ++ xeaE6 } := xea_jexec i s

variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 16000000 in
spec_holds xh_elem_addr_spec := by
  replace hrip : f .RIP = 0x4096b0#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #HR #HΦ Hs Hos HS Hra K
  ihave #Hc := (rtCtx_text.trans xea_code) $$ HR
  rw [xea_jexec']
  ihave HS := xea_unSt $$ HS
  icases HS with ⟨%hpF, HB, HP, HF, HD, HGd, HT, HFl⟩
  ihave ⟨Hs, Hs2⟩ := (slots_split (b := sp - 16) 38 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, S16⟩, Hs2⟩ := slots_succ.1 $$ Hs2
  ihave Hs2 := slots_mv (b := sp - 8) (by bv_omega) $$ Hs2
  ihave ⟨⟨%w0, S8⟩, -⟩ := slots_succ.1 $$ Hs2
  ihave ⟨Hs, Hs3⟩ := (slots_split (b := sp - 40) 35 3 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w40, P40⟩, Hs3⟩ := slots_succ.1 $$ Hs3
  ihave Hs3 := slots_mv (b := sp - 32) (by bv_omega) $$ Hs3
  ihave ⟨⟨%w32, P32⟩, S24⟩ := slots_succ.1 $$ Hs3
  ihave S24 := slots_mv (b := sp - 24) (by bv_omega) $$ S24
  rw [ptsN_eq_bytes 8 (sp - 8) w0, ptsN_eq_bytes 8 (sp - 16) w1, ptsN_eq_bytes 8 (sp - 32) w32,
    ptsN_eq_bytes 8 (sp - 40) w40]
  obtain ⟨b5, hb5⟩ : ∃ v : BitVec 64, v = Gr[5]! := ⟨_, rfl⟩
  obtain ⟨b3, hb3⟩ : ∃ v : BitVec 64, v = Gr[3]! := ⟨_, rfl⟩
  xstep Hc with S8 writes (bytesOf 8 b5)
  all_goals try (rw [show Gr[4]! - 8 = sp - 8 by rw [hsp]])
  all_goals try (subst hb5; mside)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc with S16 writes (bytesOf 8 b3)
  all_goals try (rw [show Gr[4]! - 8 - 8 = sp - 16 by rw [hsp]; bv_omega])
  all_goals try (subst hb3; mside)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have c4 : G1[4]! = sp - 24 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hsp]; bv_omega
  have c3 : G1[3]! = j := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h7]
  have ck : ∀ i ∈ [12, 13, 14, 15], G1[i]! = Gr[i]! := fun i hi => by
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne])
  xstep Hc with P32 writes (bytesOf 8 (4#64))
  all_goals try (rw [c4, show sp - 24 - 8 = sp - 32 by bv_omega])
  all_goals try mside
  xstep Hc with P40 writes (bytesOf 8 (7#64))
  all_goals try (rw [c4, show sp - 24 - 8 - 8 = sp - 40 by bv_omega])
  all_goals try mside
  ihave P40 := ptsN_of_bytes $$ P40
  ihave P32 := ptsN_of_bytes $$ P32
  ihave ⟨Hs6, Hs⟩ := (slots_split (b := sp - 272) 6 29 (by bv_omega)).1 $$ Hs
  have C := xea_call (E := E) (Φ := Φ) (pm := pm) (c := sp - 40) (j := j) (os := os) (bs := s.buf) (va := 7#64)
    (vd := 4#64) (pfx := 0) (w := 0) (opc := 0x8b) (reg := 11) (rm := 7) (mem := true) (disp := 4)
    hcfg hrip (by simp) (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [c4]; bv_omega)
    (by bv_omega) (by bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e1, h7])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e1]; try rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e1]; try rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e1]; try rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e1]; try rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e1]; try rfl)
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  rw [show sp - 40 - 232 = sp - 272 by bv_omega, show sp - 40 + 8#64 = sp - 32 by bv_omega] at C
  have k1 : (f .GPR)[3]! = j ∧ ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    refine ⟨?_, fun i hi => ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact c3
    · rw [← ck i hi]
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  iapply C $$ Hc HR HΦ Hs Hos HB P40 P32
  iintro %f1 %⟨hc1, hr1, h41, hk1⟩ Hs Hos HB P40 P32
  have k2 : (f1 .GPR)[3]! = j ∧ ∀ i ∈ [12, 13, 14, 15], (f1 .GPR)[i]! = Gr[i]! :=
    ⟨(hk1 3 (by decide)).trans k1.1, fun i hi => (hk1 i (by
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> decide)).trans (k1.2 i hi)⟩
  clear k1 hk1 hgpr e1 ck c3 c4
  replace hr1 : f1 .RIP = 0x4096d7#64 := hr1
  generalize hG2 : f1 .GPR = G2 at *
  have g4 : (G2 : Vector (BitVec 64) 16)[4]! = sp - 40 := h41
  ihave Hs := slots_cat (b := sp - 272) 6 29 (by bv_omega) $$ Hs6 Hs
  ihave ⟨Hs, Hs2⟩ := (slots_split (b := sp - 56) 33 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w56, P56⟩, Hs2⟩ := slots_succ.1 $$ Hs2
  ihave Hs2 := slots_mv (b := sp - 48) (by bv_omega) $$ Hs2
  ihave ⟨⟨%w48, P48⟩, -⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 (sp - 48) w48, ptsN_eq_bytes 8 (sp - 56) w56]
  xstep Hc with P48 writes (bytesOf 8 (0#64))
  all_goals try (rw [g4, show sp - 40 - 8 = sp - 48 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc with P56 writes (bytesOf 8 (6#64))
  all_goals try (rw [g4, show sp - 40 - 8 - 8 = sp - 56 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  ihave P56 := ptsN_of_bytes $$ P56
  ihave P48 := ptsN_of_bytes $$ P48
  ihave ⟨Hs4, Hs⟩ := (slots_split (b := sp - 288) 4 29 (by bv_omega)).1 $$ Hs
  have C := xea_call (E := E) (Φ := Φ) (pm := pm) (c := sp - 56) (j := j) (os := os)
    (bs := s.buf ++ SafeJIT.X86.Jit.emitB 0 0 0x8b 11 true 7 4) (va := 6#64)
    (vd := 0#64) (pfx := 0) (w := 0) (opc := 0x89) (reg := 6) (rm := 6) (mem := false) (disp := 0)
    hcfg hrip (by simp) (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [g4]; bv_omega)
    (by bv_omega) (by bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact k2.1)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by have := xp_emitB_len 0 0 0x8b 11 true 7 4; simp only [List.length_append]; omega)
  rw [show sp - 56 - 232 = sp - 288 by bv_omega, show sp - 56 + 8#64 = sp - 48 by bv_omega] at C
  have k1 : (f1 .GPR)[3]! = j ∧ ∀ i ∈ [12, 13, 14, 15], (f1 .GPR)[i]! = Gr[i]! := by
    refine ⟨?_, fun i hi => ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact k2.1
    · rw [← k2.2 i hi]
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  iapply C $$ Hc HR HΦ Hs Hos HB P56 P48
  iintro %f2 %⟨hc2, hr2, h42, hk2⟩ Hs Hos HB P56 P48
  have k3 : (f2 .GPR)[3]! = j ∧ ∀ i ∈ [12, 13, 14, 15], (f2 .GPR)[i]! = Gr[i]! :=
    ⟨(hk2 3 (by decide)).trans k1.1, fun i hi => (hk2 i (by
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> decide)).trans (k1.2 i hi)⟩
  clear k1 k2 hk2 hgpr
  replace hr2 : f2 .RIP = 0x4096f5#64 := hr2
  generalize hG3 : f2 .GPR = G3 at *
  have g4 : (G3 : Vector (BitVec 64) 16)[4]! = sp - 56 := h42
  ihave P56 := slots_of_ptsN $$ P56
  ihave P48 := slots_of_ptsN $$ P48
  ihave Hs := slots_cat (b := sp - 288) 4 29 (by bv_omega) $$ Hs4 Hs
  ihave Hs := slots_cat (b := sp - 56) 33 1 (by bv_omega) $$ Hs P56
  ihave Hs := slots_cat (b := sp - 48) 34 1 (by bv_omega) $$ Hs P48
  rw [ptsN_eq_bytes 8 (sp - 40) (7#64), ptsN_eq_bytes 8 (sp - 32) (4#64)]
  xstep Hc
  have e1 := hgpr
  generalize hG4 : f2 .GPR = G4 at *
  have g5 : G4[4]! = sp - 24 := by rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self, g4]; bv_omega
  xstep Hc
  xstep Hc
  xstep Hc with P32 writes (bytesOf 8 (0#64))
  all_goals try (rw [g5, show sp - 24 - 8 = sp - 32 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc with P40 writes (bytesOf 8 (6#64))
  all_goals try (rw [g5, show sp - 24 - 8 - 8 = sp - 40 by bv_omega])
  all_goals try mside
  xstep Hc
  ihave P40 := ptsN_of_bytes $$ P40
  ihave P32 := ptsN_of_bytes $$ P32
  ihave ⟨Hs6, Hs⟩ := (slots_split (b := sp - 272) 6 29 (by bv_omega)).1 $$ Hs
  have C := xea_call (E := E) (Φ := Φ) (pm := pm) (c := sp - 40) (j := j) (os := os)
    (bs := s.buf ++ SafeJIT.X86.Jit.emitB 0 0 0x8b 11 true 7 4 ++ SafeJIT.X86.Jit.emitB 0 0 0x89 6 false 6 0)
    (va := 6#64) (vd := 0#64) (pfx := 0) (w := 1) (opc := 0x39) (reg := 11) (rm := 6) (mem := false) (disp := 0)
    hcfg hrip (by simp) (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [g5]; bv_omega)
    (by bv_omega) (by bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact k3.1)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by have := xp_emitB_len 0 0 0x8b 11 true 7 4; have := xp_emitB_len 0 0 0x89 6 false 6 0
        simp only [List.length_append]; omega)
  rw [show sp - 40 - 232 = sp - 272 by bv_omega, show sp - 40 + 8#64 = sp - 32 by bv_omega] at C
  have k1 : (f2 .GPR)[3]! = j ∧ ∀ i ∈ [12, 13, 14, 15], (f2 .GPR)[i]! = Gr[i]! := by
    refine ⟨?_, fun i hi => ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact k3.1
    · rw [← k3.2 i hi]
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  iapply C $$ Hc HR HΦ Hs Hos HB P40 P32
  iintro %f3 %⟨hc3, hr3, h43, hk3⟩ Hs Hos HB P40 P32
  have k4 : (f3 .GPR)[3]! = j ∧ ∀ i ∈ [12, 13, 14, 15], (f3 .GPR)[i]! = Gr[i]! :=
    ⟨(hk3 3 (by decide)).trans k1.1, fun i hi => (hk3 i (by
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> decide)).trans (k1.2 i hi)⟩
  ihave P40 := slots_of_ptsN $$ P40
  ihave P32 := slots_of_ptsN $$ P32
  ihave Hs := slots_cat (b := sp - 272) 6 29 (by bv_omega) $$ Hs6 Hs
  ihave Hs := slots_cat (b := sp - 40) 35 1 (by bv_omega) $$ Hs P40
  ihave Hs := slots_cat (b := sp - 32) 36 1 (by bv_omega) $$ Hs P32
  ihave ⟨Hs12, Hs⟩ := (slots_split (b := sp - 224) 12 25 (by bv_omega)).1 $$ Hs
  have hl1 : (s.buf ++ xeaE1 ++ xeaE2 ++ xeaE3).length + 16 < 2 ^ 29 := by
    have := xp_emitB_len 0 0 0x8b 11 true 7 4; have := xp_emitB_len 0 0 0x89 6 false 6 0
    have := xp_emitB_len 0 1 0x39 11 false 6 0
    simp only [List.length_append, xeaE1, xeaE2, xeaE3]; omega
  ihave HB := xea_cv (P := xjBuf j (s.buf ++ SafeJIT.X86.Jit.emitB 0 0 0x8b 11 true 7 4 ++
    SafeJIT.X86.Jit.emitB 0 0 0x89 6 false 6 0 ++ SafeJIT.X86.Jit.emitB 0 1 0x39 11 false 6 0))
    (Q := xjBuf j (s.buf ++ xeaE1 ++ xeaE2 ++ xeaE3)) rfl $$ HB
  have D := xea_deopt (E := E) (Φ := Φ) (pm := pm) (os := os) (Gr := Gr)
    (s := { s with buf := s.buf ++ xeaE1 ++ xeaE2 ++ xeaE3 }) hc3 hr3 h43 k4.1 k4.2 hal hsl hl1
  dsimp only at D
  iapply D $$ Hc HR HΦ Hs Hos HB HGd HFl
  iintro %f4 %⟨hc4, hr4, h44, h34, hk4⟩ Hs Hos HB HGd HFl
  ihave Hs := slots_cat (b := sp - 224) 12 25 (by bv_omega) $$ Hs12 Hs
  ihave Hs := slots_cat (b := sp - 24) 37 1 (by bv_omega) $$ Hs S24
  have hl2 := xea_dlen 3 { s with buf := s.buf ++ xeaE1 ++ xeaE2 ++ xeaE3 }
  have hl3 : (xeaDeopt 3 { s with buf := s.buf ++ xeaE1 ++ xeaE2 ++ xeaE3 }).buf.length + 100 < 2 ^ 29 := by
    have := xp_emitB_len 0 0 0x8b 11 true 7 4; have := xp_emitB_len 0 0 0x89 6 false 6 0
    have := xp_emitB_len 0 1 0x39 11 false 6 0
    dsimp only at hl2 ⊢
    simp only [List.length_append, xeaE1, xeaE2, xeaE3] at hl2 ⊢; omega
  iapply xea_r1 (Gr := f4 .GPR) hc4 hr4 h44 h34 (fun _ _ => rfl) hal hsl (by omega) $$ Hc HR HΦ Hs Hos HB
  iintro %f5 %hq5 Hs Hos HB
  have hl4 : ((xeaDeopt 3 { s with buf := s.buf ++ xeaE1 ++ xeaE2 ++ xeaE3 }).buf ++ xeaE4 ++ xeaE5 ++
      [3#8]).length + 64 < 2 ^ 29 := by
    have := xp_emitB_len 0 1 0x8b 11 true 7 16; have := xp_emitB_len 0 1 0xc1 4 false 6 0
    simp only [List.length_append, xeaE4, xeaE5, List.length_singleton] at hl3 ⊢; omega
  subst hb3 hb5
  iapply xea_r2 (Gr0 := Gr) hq5 h34 hal hsl hl4 hpr' (hk4 12 (by decide)) (hk4 13 (by decide))
    (hk4 14 (by decide)) (hk4 15 (by decide)) $$ Hc HR HΦ Hs Hos HB S16 S8 Hra
  iintro %f6 %hret Hs Hos HB Hra
  have hd := xea_dfield 3 { s with buf := s.buf ++ xeaE1 ++ xeaE2 ++ xeaE3 }
  iapply K $$ %f6 %hret [Hs Hos HB HP HF HD HGd HT HFl] Hra
  isplitl [Hs]
  · iexact Hs
  isplitl [Hos]
  · iexact Hos
  have Cl := xea_close (j := j) (pmp := pmp) (s := s) (t := { xeaDeopt 3 { s with buf := s.buf ++ xeaE1 ++ xeaE2 ++ xeaE3 } with
      buf := (xeaDeopt 3 { s with buf := s.buf ++ xeaE1 ++ xeaE2 ++ xeaE3 }).buf ++ xeaE4 ++ xeaE5 ++ [3#8] ++ xeaE6 })
    hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2.1 hd.2.2.2.2.2.2 hpF
  dsimp only at Cl
  iapply Cl $$ HB HP HF HD HGd HT HFl
end main
end SafeJIT.X86.Sep
