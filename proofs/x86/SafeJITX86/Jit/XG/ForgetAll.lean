import SafeJITX86.SpecParam
import SafeJITX86.Jit.Intf.XGenLeaf
import SafeJITX86.Bridges
import SafeJITX86.Sep.CompState
import SafeJITX86.Sep.Lemmas
import SafeJITX86.BridgeMemAlu3
import SafeJITX86.Sep.Intf.Memset
import SafeJITX86.Jit.Traj

/-! `forget_all` (`0x40ba00`, `src/x86_64/jit.c`): proof of `forget_all_spec`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def xgFaCode : List Byte :=
  [0x53, 0x48, 0x8b, 0x07, 0x48, 0x89, 0xfb, 0x31, 0xf6, 0x48, 0x8b, 0xbf, 0x40, 0x01, 0x00, 0x00,
   0x48, 0x63, 0x50, 0x18, 0xe8, 0x17, 0xf3, 0xff, 0xff, 0x48, 0x8b, 0x03, 0x48, 0x8b, 0xbb, 0x50,
   0x01, 0x00, 0x00, 0x48, 0x63, 0x50, 0x14, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x85, 0xd2, 0x48, 0x0f,
   0x44, 0xd0, 0x31, 0xf6, 0xe8, 0xf7, 0xf2, 0xff, 0xff, 0x48, 0x8b, 0x13, 0x8b, 0x42, 0x18, 0x85,
   0xc0, 0x7e, 0x1d, 0x48, 0x8b, 0x8b, 0x48, 0x01, 0x00, 0x00, 0x31, 0xc0, 0x0f, 0x1f, 0x40, 0x00,
   0xc7, 0x04, 0x81, 0xff, 0xff, 0xff, 0xff, 0x48, 0x83, 0xc0, 0x01, 0x39, 0x42, 0x18, 0x7f, 0xf0,
   0x5b, 0xc3]

variable [G : EngineGS]

theorem xgfa_code : textCode ⊢ codeAt 0x40ba00#64 xgFaCode := textCode_code (by decide +kernel)

theorem xgfa_i32_rep (n : Nat) (w : BitVec 32) :
    xjI32 (List.replicate (n + 1) w) = bytesOf 4 w ++ xjI32 (List.replicate n w) := by
  simp [xjI32, List.replicate_succ]

theorem xgfa_jg {M j : Nat} (hM : M < 2 ^ 28) (hj : j < 2 ^ 28) :
    (BitVec.ofBool (BitVec.ofNat 32 M - BitVec.ofNat 32 j == 0) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 M - BitVec.ofNat 32 j).msb =
        BitVec.ofBool ((BitVec.ofNat 32 M).ssubOverflow (BitVec.ofNat 32 j))) ↔ j < M := by
  have key : ∀ x y : BitVec 32, x < 0x10000000#32 → y < 0x10000000#32 →
      ((BitVec.ofBool (x - y == 0) = 0#1 ∧ BitVec.ofBool (x - y).msb = BitVec.ofBool (x.ssubOverflow y))
        ↔ y < x) := by
    intro x y; bv_decide
  rw [key _ _ (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega),
    BitVec.lt_def]
  simp; omega

variable {E : CoPset} {Φ : Byte → IP}

set_option hygiene false in
macro "xgfa_side" : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp)).canonical)
  | (simpa using hdat.readable hfit rfl (off := 0) (by simp))
  | (simpa using hdat.writable hfit rfl (off := 0) (by simp))
  | exact writes_store _
  | exact hdat.loadW hfit
  | exact hdat.store (by simp) (by decide) _)

set_option maxHeartbeats 4000000 in
/-- The `ssrc` loop (`0x40ba50`): store `-1` into the remaining `n` words at `pq + 4 k`. -/
theorem xgfa_loop {p pq : Addr} {M : Nat} (hM : M < 2 ^ 28) :
    ∀ (n k : Nat) (f : Regs) (bs : List Byte), k + n = M → 0 < n → bs.length = 4 * n →
    Cfg f → f .RIP = 0x40ba50#64 → (f .GPR)[0]! = BitVec.ofNat 64 k → (f .GPR)[1]! = pq →
    (f .GPR)[2]! = p →
    ⊢ codeAt 0x40ba00#64 xgFaCode -∗ bytesQ (p + 24#64) .discard rwPerm (bytesOf 4 (BitVec.ofNat 32 M)) -∗
      bytesAt (pq + BitVec.ofNat 64 (4 * k)) rwPerm bs -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40ba60#64 ∧ ∃ a, f' .GPR = (f .GPR).set! 0 a⌝ -∗
        bytesAt (pq + BitVec.ofNat 64 (4 * k)) rwPerm (xjI32 (List.replicate n (0xffffffff#32))) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}
  | 0, _, _, _, _, hn, _, _, _, _, _, _ => absurd hn (by omega)
  | n + 1, k, f, bs, hk, _, hb, hcfg, hrip, h0, h1, h2 => by
    iintro #Hc HM Hb K
    obtain ⟨v, hv⟩ := bytesOf_surj (n := 4) (bs := bs.take 4) (by simp; omega)
    have e : bs = bytesOf 4 v ++ bs.drop 4 := by rw [hv, List.take_append_drop]
    rw [e]
    ihave ⟨Hv, Hr⟩ := (bytesQ_append _ _ _).1 $$ Hb
    generalize hG : f .GPR = Gr at *
    have ha : pq + BitVec.ofNat 64 (4 * k) = Gr[1]! + Gr[0]! <<< 2#2 := by
      rw [h0, h1]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft]; omega
    rw [ha]
    obtain ⟨w1, hw1⟩ : ∃ w : BitVec 32, w = 0xffffffff#32 := ⟨_, rfl⟩
    xstep Hc with Hv writes (bytesOf 4 w1)
    all_goals try (subst hw1; xgfa_side)
    xstep Hc
    have e1 := hgpr
    rw [← h2]
    xstep Hc with HM (v := BitVec.ofNat 32 M)
    all_goals try xgfa_side
    have hg32 : ((Gr[0]! + 1#64).setWidth 32 : BitVec 32) = BitVec.ofNat 32 (k+1) := by
      rw [h0]; apply BitVec.eq_of_toNat_eq; simp
    simp (disch := decide) only [gpr32, e1, vector_set!_getElem!_self, hg32] at hzf hsf hof
    xstep Hc
    split at hrip
    · rename_i hjg
      rw [xgfa_jg hM (by omega)] at hjg
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have hr : Gr[1]! + Gr[0]! <<< 2#2 + BitVec.ofNat 64 4 = pq + BitVec.ofNat 64 (4 * (k + 1)) := by
        rw [h0, h1]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft]; omega
      simp only [bytesOf_length] at *
      rw [hr, h2]
      iapply xgfa_loop hM (n' + 1) (k + 1) f (bs.drop 4) (by omega) (by omega) (by simp; omega) hcfg hrip
        (by rw [hgpr, vector_set!_getElem!_self _ _ _ (by decide), h0]; apply BitVec.eq_of_toNat_eq; simp <;> omega) (by rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (by decide)]; exact h1)
        (by rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (by decide)]; exact h2) $$ Hc HM Hr
      iintro %f' %⟨hc', hr', a, ha'⟩ Hrest
      iapply K $$ %f' %⟨hc', hr', a, by rw [ha', hgpr, vector_set!_set!]⟩
      rw [xgfa_i32_rep (n' + 1)]
      iapply (bytesQ_append (dq := .own 1) (p := rwPerm) _ _ _).2
      isplitl [Hv]
      · subst hw1; iexact Hv
      · simp only [bytesOf_length]; rw [hr]; iexact Hrest
    · rename_i hjg
      rw [xgfa_jg hM (by omega)] at hjg
      obtain rfl : n = 0 := by omega
      iclear Hr
      iapply K $$ %f %⟨hcfg, hrip, _, hgpr⟩
      subst hw1; simp [xjI32]
      iexact Hv

theorem xgfa_xjSt {j pmp : Addr} {s : Jit.JS} :
    xjSt j pmp s ⊢ xjTypes j s.stype s.ssrc s.ltype ∗
      (∀ st ss lt, xjTypes j st ss lt -∗ xjSt j pmp { s with stype := st, ssrc := ss, ltype := lt }) := by
  unfold xjSt
  iintro ⟨%h, H1, H2, H3, H4, H5, HT, H6⟩
  iframe HT
  iintro %st %ss %lt HT
  iframe
  ipureintro; exact h

section main
variable [SafeJIT.Holds SafeJIT.X86.Sep.memset_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem xgfa_raw {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} {j p pmp : Addr} {dq : DFrac} {fi : FnInfo} {i : Jit.JIn} {s : Jit.JS}
    (hcfg : Cfg f) (hrip : f .RIP = &forget_all#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 56 ≤ (f .GPR)[4]!.toNat)
    (h7 : (f .GPR)[7]! = j) (hfc : i.fc = fi.fc)
    (hst : s.stype.length = fi.fc.maxStack) (hlt : s.ltype.length = max fi.fc.nlocals 1) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ slots ((f .GPR)[4]! - 48) 6 -∗ ptsN j dq rwPerm 8 p -∗
      xjSt j pmp s -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - 48) 6 ∗ ptsN j dq rwPerm 8 p ∗ xjSt j pmp (Jit.jexec Jit.forgetAll i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  replace hrip : f .RIP = 0x40ba00#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #HR #HΦ #Hfn Hs Hj HS Hra K
  ihave #Hc := (rtCtx_text.trans xgfa_code) $$ HR
  ihave #Ht := rtCtx_text $$ HR
  ihave ⟨HT, Hback⟩ := xgfa_xjSt $$ HS
  unfold xjTypes
  icases HT with ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩
  unfold mblock
  icases Ms with ⟨%hms, Ms1, Ms2, Ms⟩
  icases Mq with ⟨%hmq, Mq1, Mq2, Mq⟩
  icases Ml with ⟨%hml, Ml1, Ml2, Ml⟩
  unfold fnRo
  icases Hfn with ⟨%hfwf, -, #Pnl, #Pms, -⟩
  ihave ⟨Hs, Hs2⟩ := (slots_split (a := sp - 48) (b := sp - 16) 4 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hs3⟩ := slots_succ.1 $$ Hs2
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ Hs3
  rw [ptsN_eq_bytes 8 (sp - 16) w0, show sp - 16 + 8 = sp - 8 by bv_omega, ptsN_eq_bytes 8 (sp - 8) w1]
  obtain ⟨b0, hb0⟩ : ∃ v : BitVec 64, v = Gr[3]! := ⟨_, rfl⟩
  have hs8 : Gr[4]! - 8 = sp - 8 := by rw [hsp]
  xstep Hc with H1 writes (bytesOf 8 b0)
  all_goals try (rw [hs8])
  all_goals try (subst hb0; mside)
  rw [bytesOf_qword b0, ptsN_eq_bytes 8 j, ← h7]
  xstep Hc with Hj (v := p)
  all_goals try mside
  xstep Hc; xstep Hc
  rw [ptsN_eq_bytes 8 (Gr[7]! + 320#64)]
  xstep Hc with Pps (v := ps)
  all_goals try mside
  rw [ptsN_eq_bytes 4 (p + 24#64)]
  xstep Hc with Pms (v := BitVec.ofNat 32 fi.fc.maxStack)
  all_goals try xgfa_side
  obtain ⟨hTsl, hTst, hTl1, hTlt, -, -, -⟩ := hinv
  have hMS : fi.fc.maxStack < 2 ^ 28 := by omega
  have hsx : ∀ n : Nat, n < 2 ^ 28 → BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
    intro n hn
    rw [BitVec.signExtend_eq_setWidth_of_msb_false]
    · apply BitVec.eq_of_toNat_eq; simp; omega
    · rw [BitVec.msb_eq_decide]; simp; omega
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ba19#64 := ⟨_, rfl⟩
  have hs16 : G1[4]! - 8 = sp - 16 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs16])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have M := memset_spec (E := E) (Φ := Φ) (bs := List.map (BitVec.ofNat 8) s.stype) (ra := ra1) (dq' := .own 1)
    (pd := rwPerm) (pm' := rwPerm) hcfg hrip (by
      rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsx _ hMS]
      simp; omega)
    ⟨rfl, rfl⟩ rfl
  have m4 : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs16]
  have m7a : (f .GPR)[7]! = ps := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have m6a : (f .GPR)[6]! = 0 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  rw [m7a, m4] at M
  iapply M $$ Ht Ms H0
  iintro %f2 %⟨hcfg2, hrip2, r1, r2, r7, r8, hg2⟩ Ms H0
  rw [hra1] at hrip2
  have n3 : (f2 .GPR)[3]! = Gr[7]! := by
    rw [hg2, hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have n4 : (f2 .GPR)[4]! = sp - 8 := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  have nk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 4 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h4; rw [hg2, hgpr, e1]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hg2 m4 M hgpr e1 hs16 hs8
  generalize hG2 : f2 .GPR = G2 at *
  rw [← n3]
  xstep Hc with Hj (v := p)
  all_goals try mside
  rw [ptsN_eq_bytes 8 (G2[3]! + 336#64)]
  xstep Hc with Ppl (v := pl)
  all_goals try mside
  rw [ptsN_eq_bytes 4 (p + 20#64)]
  xstep Hc with Pnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try xgfa_side
  have hNL : fi.fc.nlocals < 2 ^ 28 := by have := Nat.le_max_left fi.fc.nlocals 1; omega
  have hcm : (if BitVec.ofBool (BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.ofNat 32 fi.fc.nlocals)) == 0) = 1#1
      then 1#64 else BitVec.signExtend 64 (BitVec.ofNat 32 fi.fc.nlocals)) =
      BitVec.ofNat 64 (max fi.fc.nlocals 1) := by
    rw [hsx _ hNL]
    by_cases h0 : fi.fc.nlocals = 0
    · simp [h0]
    · have : BitVec.ofNat 32 fi.fc.nlocals ≠ 0#32 := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      rw [Nat.max_eq_left (by omega)]
      have hb : (BitVec.ofNat 32 fi.fc.nlocals == 0#32) = false := by simpa using this
      simp [hb]
  xstep Hc
  have e2 := hgpr
  xstep Hc; xstep Hc
  simp (disch := decide) only [gpr32, e2, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hgpr
  rw [hcm] at hgpr
  xstep Hc
  have e3 := hgpr
  generalize hG3 : f2 .GPR = G3 at *
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40ba39#64 := ⟨_, rfl⟩
  have hs16 : G3[4]! - 8 = sp - 16 := by
    rw [e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, n4]; bv_omega
  xstep Hc with H0 writes (bytesOf 8 ra2)
  all_goals try (rw [hs16])
  all_goals try (subst hra2; mside)
  all_goals try (subst hra2; exact hdat.store (n := 8) (by simp [qword]) (by decide) _)
  rw [bytesOf_qword ra2]
  have M := memset_spec (E := E) (Φ := Φ) (bs := List.map (BitVec.ofNat 8) s.ltype) (ra := ra2) (dq' := .own 1)
    (pd := rwPerm) (pm' := rwPerm) hcfg hrip (by
      rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      simp; omega)
    ⟨rfl, rfl⟩ rfl
  have m4 : (f2 .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs16]
  have m7b : (f2 .GPR)[7]! = pl := by
    rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have m6b : (f2 .GPR)[6]! = 0 := by
    rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  rw [m7b, m4] at M
  iapply M $$ Ht Ml H0
  iintro %f3 %⟨hcfg3, hrip3, r1', r2', r7', r8', hg3⟩ Ml H0
  rw [hra2] at hrip3
  have o3 : (f3 .GPR)[3]! = G2[3]! := by
    rw [hg3, hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have o4 : (f3 .GPR)[4]! = sp - 8 := by
    rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  have ok : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 4 → (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h4; rw [← nk i hi h3 h4, hg3, hgpr, e3]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hg3 m4 M hgpr e3 hs16 e2 hcm nk
  generalize hG4 : f3 .GPR = G4 at *
  rw [← o3]
  xstep Hc with Hj (v := p)
  all_goals try mside
  xstep Hc with Pms (v := BitVec.ofNat 32 fi.fc.maxStack)
  all_goals try xgfa_side
  have e5 := hgpr
  xstep Hc
  xstep Hc
  have hM1 : 1 ≤ fi.fc.maxStack := hfwf.2.2.2.2.2.2.2.2.1
  split at hrip
  · rename_i hjle
    exfalso
    simp (disch := decide) only [gpr32, e5, vector_set!_getElem!_self] at hjle
    have key : ∀ x : BitVec 32, 0#32 < x → x < 0x10000000#32 →
        ¬(BitVec.ofBool (BitVec.setWidth 32 (BitVec.setWidth 64 x) == 0) = 1#1 ∨
          BitVec.ofBool (BitVec.setWidth 32 (BitVec.setWidth 64 x)).msb ≠ 0) := by
      intro x; bv_decide
    exact key _ (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega) hjle
  rw [ptsN_eq_bytes 8 (G4[3]! + 328#64)]
  xstep Hc with Ppq (v := pq)
  all_goals try mside
  xstep Hc
  xstep Hc
  have hq0 : pq + BitVec.ofNat 64 (4 * 0) = pq := by simp
  have hlq : (xjI32 (List.map (BitVec.ofInt 32) s.ssrc)).length = 4 * fi.fc.maxStack := by
    rw [hmq.2.2.2, hTsl, hst]
  have L := xgfa_loop (p := p) (pq := pq) (E := E) (Φ := Φ) hMS fi.fc.maxStack 0 f3 _ (by omega) (by omega)
    hlq hcfg hrip (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  rw [hq0] at L
  iapply L $$ Hc Pms Mq
  iintro %f4 %⟨hcfg4, hrip4, a4, hg4⟩ Mq
  clear hcfg hrip L
  have q4 : (f4 .GPR)[4]! = sp - 8 := by
    rw [hg4, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, o4]
  have q3 : (f4 .GPR)[3]! = G4[3]! := by
    rw [hg4, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have qk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 4 → (f4 .GPR)[i]! = Gr[i]! := by
    intro i hi h3 h4; rw [← ok i hi h3 h4, hg4, hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hg4 hgpr e5
  generalize hG5 : f4 .GPR = G5 at *
  rw [← q4]
  xstep Hc with H1 (v := b0)
  all_goals try mside
  all_goals try exact hdat.load8 hfit
  xstep Hc with Hra (v := ra)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, q4]; first | (rw [show sp - 8 + 8 = sp by bv_omega]; exact hdat.load8 hfit) | (rw [show sp - 8 + 8 = sp by bv_omega]; simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])))
  have hret : XRet Gr sp ra f4 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, q4]; bv_omega
    · intro i hi
      rw [hgpr]
      by_cases h3 : i = 3
      · subst h3; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hb0]
      by_cases h4 : i = 4
      · subst h4; simp only [calleeSaved] at hi; simp at hi
      simp (disch := decide) only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h3)]
      exact qk i hi h3 h4
  iapply K $$ %f4 %hret [Hs H0 H1 Hj Hback Pps Ppq Ppl Ms1 Ms2 Ms Mq1 Mq2 Mq Ml1 Ml2 Ml] Hra
  rw [← bytesOf_qword ra2, ← bytesOf_qword b0, m6a, m7a, m6b, m7b]
  ihave H0 := ptsN_of_bytes $$ H0
  ihave H0 := slots_of_ptsN $$ H0
  ihave H1 := ptsN_of_bytes $$ H1
  ihave H1 := slots_of_ptsN $$ H1
  isplitl [Hs H0 H1]
  · ihave Hs := slots_cat 4 1 (by bv_omega) $$ Hs H0
    iapply (slots_cat 5 1 (by bv_omega)) $$ Hs H1
  iframe Hj
  simp only [Jit.jexec_forgetAll, Jit.xjFaState, hfc]
  iapply Hback
  iexists ps, pq, pl
  have c8 : BitVec.ofNat 8 Jit.AT_UNKNOWN = BitVec.extractLsb' 0 8 (0#64) := by decide
  have c32 : BitVec.ofInt 32 (-1) = 4294967295#32 := by decide
  have hNL1 : max fi.fc.nlocals 1 < 2 ^ 28 := by omega
  simp only [List.length_map, hTsl, hst, hlt, List.length_replicate, List.map_replicate, c8, c32]
  ihave Pps := ptsN_of_bytes $$ Pps
  ihave Ppq := ptsN_of_bytes $$ Ppq
  ihave Ppl := ptsN_of_bytes $$ Ppl
  iframe Pps Ppq Ppl Ms1 Ms2 Ms Mq1 Mq2 Mq Ml1 Ml2 Ml
  obtain ⟨a1, a2, a3, -⟩ := hms
  obtain ⟨b1, b2, b3, -⟩ := hmq
  obtain ⟨c1, c2, c3, -⟩ := hml
  simp only [List.length_map, hst, hTsl, hlt] at a3 b3 c3
  isplitr
  · ipureintro
    refine ⟨by simp, by simp; omega, by simp; omega, by simp; omega, ?_, ?_, ?_⟩
    · intro x hx; rw [List.eq_of_mem_replicate hx]; decide
    · intro x hx; rw [List.eq_of_mem_replicate hx]; decide
    · intro x hx; rw [List.eq_of_mem_replicate hx]; simp; omega
  isplitr
  · ipureintro; exact ⟨a1, a2, by omega, trivial⟩
  isplitr
  · ipureintro; exact ⟨b1, b2, by omega, by
    have hl : ∀ l : List (BitVec 32), (xjI32 l).length = 4 * l.length := by
      intro l; induction l <;> simp_all [xjI32]; try omega
    rw [hl]; simp⟩
  ipureintro; exact ⟨c1, c2, by omega, trivial⟩

theorem xgfa_open {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ⌜8 * n ≤ sp.toNat⌝ ∗ slots (sp - BitVec.ofNat 64 (8 * n)) n ∗ xjOs e.os ∗
      xjSt e.j e.pmp s ∗ ptsN e.j (.own 1) rwPerm 8 e.fp ∗ xjLoop e s.head ∗
      bytesQ e.fi.fbP (.own 1) rwPerm e.i.fb ∗ ⌜XTL e.i s⌝ := by
  unfold xgW xgR; exact .rfl

theorem xgfa_close {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    ⌜8 * n ≤ sp.toNat⌝ ∗ slots (sp - BitVec.ofNat 64 (8 * n)) n ∗ xjOs e.os ∗
      xjSt e.j e.pmp s ∗ ptsN e.j (.own 1) rwPerm 8 e.fp ∗ xjLoop e s.head ∗
      bytesQ e.fi.fbP (.own 1) rwPerm e.i.fb ∗ ⌜XTL e.i s⌝ ⊢ xgW e n sp s := by
  unfold xgW xgR; exact .rfl

set_option maxHeartbeats 1000000 in
spec_holds forget_all_spec := by
  obtain ⟨hcfg, hrip, hal, h7⟩ := hc
  unfold XGSpec XGSpecR
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave ⟨%hsp, HW⟩ := xgW_sp $$ HW
  ihave ⟨HW, Hx⟩ := xgW_mono (k := 6) hn $$ HW
  icases xgfa_open $$ HW with ⟨%h6, Hs, Hos, HS, Hfn, HL, Hfb, %ht⟩
  ihave #HR := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  ihave #Hf := gP_fn $$ HP
  have e48 : (f .GPR)[4]! - BitVec.ofNat 64 (8 * 6) = (f .GPR)[4]! - 48 := rfl
  rw [e48]
  have t1 : s.stype.length = e.fi.fc.maxStack := e.hfc ▸ ht.1
  have t3 : s.ltype.length = max e.fi.fc.nlocals 1 := e.hfc ▸ ht.2.2.1
  iapply (xgfa_raw (E := E) (Φ := Φ) (ra := ra) (dq' := dq) (pm' := pm) (pm := e.pm) (j := e.j)
    (p := e.fp) (pmp := e.pmp) (dq := .own 1) (fi := e.fi) (i := e.i) (s := s) hcfg hrip hpm hal
    (by omega) h7 e.hfc t1 t3) $$ HR HΦ Hf Hs Hfn HS Hr
  iintro %f' %hr ⟨Hs, Hfn, HS⟩ Hr
  iapply Hk $$ %f' %hr [-Hr] Hr
  isplitr; · ipureintro; trivial
  iapply xgW_unmono (k := 6) hn hsp
  iframe Hx
  iapply xgfa_close
  simp only [Jit.jexec_forgetAll, Jit.xjFaState]
  iframe Hs Hos HS Hfn HL Hfb
  isplitr; · ipureintro; exact h6
  ipureintro
  obtain ⟨-, -, -, t4, t5, t6⟩ := ht
  exact ⟨by simp [Jit.xjFaState], by simp [Jit.xjFaState], by simp [Jit.xjFaState], t4, t5, t6⟩
end main

end SafeJIT.X86.Sep
