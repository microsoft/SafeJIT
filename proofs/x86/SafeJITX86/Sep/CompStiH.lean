/-
`statement_inner` (`0x404080`): `while`: the `break` patching loop (`0x4044bb`) and the tail.
-/
import SafeJITX86.Sep.CompStiG
import SafeJITX86.Sep.CompStiWS
import SafeJITX86.Sep.Intf.Heap

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

theorem xwh_jg (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb =
        BitVec.ofBool ((BitVec.ofNat 32 a).ssubOverflow (BitVec.ofNat 32 b))) ↔ b < a := by
  have hov : (BitVec.ofNat 32 a).ssubOverflow (BitVec.ofNat 32 b) = false := by
    simp only [BitVec.ssubOverflow]
    rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega), BitVec.toInt_eq_toNat_of_lt (by simp; omega)]
    simp; omega
  rw [hov, BitVec.msb_eq_toNat]
  have hs : (BitVec.ofNat 32 a - BitVec.ofNat 32 b).toNat = (2 ^ 32 - b + a) % 2 ^ 32 := by
    simp [BitVec.toNat_sub]; omega
  have hz : (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = decide (a = b) := by
    by_cases h : a = b
    · subst h; simp
    · have : BitVec.ofNat 32 a - BitVec.ofNat 32 b ≠ 0 := by
        intro h0; have := congrArg BitVec.toNat h0; rw [hs] at this; simp at this; omega
      simp [h]; exact this
  rw [hz, hs]
  rcases Nat.lt_or_ge b a with h | h
  · simp only [h, iff_true]
    refine ⟨by simp only [show a ≠ b by omega, decide_false]; rfl, ?_⟩
    congr 1; simp only [decide_eq_false_iff_not]; omega
  · simp only [show ¬ b < a by omega, iff_false]
    intro ⟨h1, h2⟩
    by_cases he : a = b
    · simp [he] at h1
    · have := congrArg BitVec.toNat h2; simp at this; omega

theorem xwh_shl2 {i : Nat} (h : i < 2 ^ 60) : BitVec.ofNat 64 i <<< 2#2 = BitVec.ofNat 64 (4 * i) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

set_option hygiene false in
/-- `pside` for a one-byte access. -/
macro "xwh_side1" : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp [bytesOf])).canonical)
  | (simpa using hdat.readable hfit rfl (off := 0) (n := 1) (by simp [bytesOf]))
  | (simpa using hdat.writable hfit rfl (off := 0) (n := 1) (by simp [bytesOf]))
  | exact writes_store _
  | exact hdat.store (n := 1) (by simp [bytesOf]) (by decide) _)

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {e : Em} {B : List (Nat × Nat)} {L : List Lp} {ls : List Loc} {n : Nat} {tb : BitVec 8}
  {G0 : Vector (BitVec 64) 16} {f : Regs} {ra1 : Addr}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4044bb`: patch the `break` jumps `br[i..]` to the next instruction. -/
theorem xst_wh_brk {pb : Addr} {cap : Nat} {br : List Nat} {R : List (Nat × Nat)}
    (hcap : br.length ≤ cap) (hcap' : cap < 2 ^ 30) :
    ∀ (k i : Nat) (f : Regs) (e : Em), i + k = br.length → i < br.length → Cfg f →
    f .RIP = 0x4044bb#64 → XsG G0 (f .GPR) → (f .GPR)[0]! = s → (f .GPR)[2]! = BitVec.ofNat 64 i →
    e.Inv ((br.drop i).map (·, e.sp) ++ R) →
    ⊢ □ cCtx pm fa fn -∗ ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      ptsN (G0[4]! - 360 + 272#64) (.own 1) rwPerm 8 pb -∗
      ptsN (G0[4]! - 360 + 280#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 br.length) -∗
      gbuf pb (4 * cap) (intsBytes (pl32 br)) -∗
      (∀ f' e', ⌜Cfg f' ∧ f' .RIP = 0x4044fe#64 ∧ XsG G0 (f' .GPR) ∧ e.Ext e' ∧ e'.sp = e.sp ∧
          e'.Inv R ∧ e'.nconsts = e.nconsts ∧ e'.nlocals = e.nlocals ∧ e'.nics = e.nics⌝ -∗
        ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e' -∗
        ptsN (G0[4]! - 360 + 272#64) (.own 1) rwPerm 8 pb -∗
        ptsN (G0[4]! - 360 + 280#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 br.length) -∗
        gbuf pb (4 * cap) (intsBytes (pl32 br)) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro k
  induction k with
  | zero => intro i f e h1 h2; omega
  | succ k ih =>
  intro i f e hik hi hcfg hrip hG h0 h2 hI
  have hpl : (pl32 br).length = br.length := by simp [pl32]
  have hgi : (pl32 br)[i]'(by rw [hpl]; exact hi) = BitVec.ofNat 32 br[i] := by simp [pl32]
  have hd : br.drop i = br[i] :: br.drop (i + 1) := List.drop_eq_getElem_cons hi
  rw [hd, List.map_cons, List.cons_append] at hI
  have hkey := hI.key_lt (List.mem_cons_self ..)
  have hlen := hI.2.2.1
  iintro #HC Hfs HE Hpb Hn HB K
  ihave #Hc := xst_c3 $$ HC
  ihave ⟨%⟨hpi, hp16⟩, Hw, KW⟩ := gbuf_getI (p := pb) i (by rw [hpl]; exact hi) (by rw [hpl]; omega) $$ HB
  rw [hgi]
  unfold emAt bufAt
  icases HE with ⟨%hb, ⟨%pc, %pd, %pt, %cp, %hinv, Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt⟩, H1, H2, H3, H4, H5, H6⟩
  unfold Em.len at hkey hlen
  ihave ⟨%w, %hw, Hb, KB⟩ := gbuf_setB br[i] (by omega) hinv.1 $$ Bc
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  simp only [ptsN_eq_bytes]
  xstep Hc with Hpb (v := pb)
  all_goals try (rw [h4])
  all_goals try (first | pside | mside)
  have s1 := hgpr
  xstep Hc with Hlen (v := BitVec.ofNat 32 e.code.length)
  all_goals try (rw [h0]; pside)
  have s2 := hgpr
  xstep Hc with Hw (v := BitVec.ofNat 32 br[i])
  all_goals try (rw [h2, xwh_shl2 (by omega)]; pside)
  have s3 := hgpr
  have hax : gpr32 f 3 = BitVec.ofNat 32 e.code.length := by
    simp (disch := decide) only [gpr32, s3, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with H6 writes (bytesOf 4 (BitVec.ofNat 32 e.code.length))
  all_goals try (rw [h0]; first | pside | (rw [hax]; pside))
  xstep Hc
  have s5 := hgpr
  xstep Hc with Hpc (v := pc)
  all_goals try (rw [h0]; pside)
  have hb16 : br[i] < 2 ^ 16 := by omega
  rw [cs_sext_ofNat (a := br[i]) (by omega)] at hgpr
  generalize hbi : br[i] = bi at *
  have hal : BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 e.code.length)) =
      BitVec.ofNat 8 e.code.length := by
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  have s6 := hgpr
  xstep Hc with Hb writes (bytesOf 1 (BitVec.ofNat 8 e.code.length))
  all_goals try (rw [hal]; pside)
  all_goals try xwh_side1
  ihave Bc := KB $$ Hb
  ihave ⟨%w2, %hw2, Hb, KB⟩ := gbuf_setB (bi + 1) (by simp; omega) (by simp; omega) $$ Bc
  simp only [ptsN_eq_bytes]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [h13]; first | pside | mside)
  xstep Hc with Hpc (v := pc)
  all_goals try (first | pside | mside)
  have hal2 : BitVec.extractLsb' 8 8 (BitVec.setWidth 64 (BitVec.ofNat 32 e.code.length)) =
      BitVec.ofNat 8 (e.code.length / 256) := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow] <;> omega
  rw [show pc + BitVec.ofNat 64 (bi + 1) = pc + BitVec.ofNat 64 bi + 1#64 by
    rw [BitVec.ofNat_add, BitVec.add_assoc]]
  xstep Hc with Hb writes (bytesOf 1 (BitVec.ofNat 8 (e.code.length / 256)))
  all_goals try (rw [hal2]; pside)
  all_goals try xwh_side1
  ihave Bc := KB $$ Hb
  xstep Hc with Hfs (v := s)
  all_goals try (rw [h13]; first | pside | mside)
  obtain ⟨one, hone⟩ : ∃ v : BitVec 8, v = 1#8 := ⟨_, rfl⟩
  xstep Hc with H3 writes (bytesOf 1 one)
  all_goals try (subst hone; xwh_side1)
  all_goals try xwh_side1
  ihave HB := KW $$ Hw
  subst hone
  ihave HE : emAt s (e.patch bi) $$ [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt H1 H2 H3 H4 H5 H6]
  · unfold emAt bufAt
    dsimp only [Em.patch, Em.len]
    simp only [if_true, ptsN_eq_bytes]
    obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := hb
    isplitr; · ipureintro; exact ⟨b1, b2, b3, b4, b5, b6, by omega⟩
    isplitl [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt]
    · iexists pc, pd, pt, cp
      isplitr; · ipureintro; simp only [List.length_set]; exact hinv
      simp only [List.length_set]
      iframe
    iframe
  obtain ⟨hI', hX⟩ := Em.patch_inv' hI rfl
  have hdx : gpr32 f 2 = BitVec.ofNat 32 (i + 1) := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h2]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hn (v := BitVec.ofNat 32 br.length)
  all_goals try (rw [h4]; pside)
  rw [hdx] at hzf hsf hof
  xstep Hc
  have hG2 : XsG G0 (f .GPR) := by
    rw [hgpr]; refine ⟨?_, ?_⟩ <;> simp (disch := decide) only [vector_set!_getElem!_ne] <;> try assumption
  have hf0 : (f .GPR)[0]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
  have hf2 : (f .GPR)[2]! = BitVec.ofNat 64 (i + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h2]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  simp only [ptsN_eq_bytes] at ih
  split at hrip <;> rename_i hz
  · rw [xwh_jg _ _ (by omega) (by omega)] at hz
    iapply ih (i + 1) f (e.patch bi) (by omega) hz hcfg hrip hG2 hf0 hf2 (by simpa using hI') $$ HC Hfs HE Hpb Hn HB
    iintro %f' %e' %⟨hc', hr', hx', hext, hsp', hI'', hnc, hnl, hni⟩ Hfs HE Hpb Hn HB
    iapply K $$ %f' %e' %⟨hc', hr', hx', hX.trans hext, by simpa using hsp', hI'', by simpa using hnc,
      by simpa using hnl, by simpa using hni⟩ Hfs [HE] Hpb Hn HB
    unfold emAt bufAt; simp only [ptsN_eq_bytes]; iexact HE
  · rw [xwh_jg _ _ (by omega) (by omega)] at hz
    have hdr : br.drop (i + 1) = [] := List.drop_of_length_le (by omega)
    rw [hdr] at hI'
    iapply K $$ %f %(e.patch bi) %⟨hcfg, hrip, hG2, hX, rfl, by simpa using hI', rfl, rfl, rfl⟩ Hfs [HE] Hpb Hn HB
    unfold emAt bufAt; simp only [ptsN_eq_bytes]; iexact HE
