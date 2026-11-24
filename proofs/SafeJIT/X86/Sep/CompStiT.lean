/-
`statement_inner` (`0x404080`): `for`: the `continue` patching loop (`0x40476c`).
-/
import SafeJIT.X86.Sep.CompStiS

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
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {e : Em} {B : List (Nat × Nat)} {L : List Lp} {ls : List Loc} {n : Nat} {tb : BitVec 8}
  {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.accept_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_jump_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_const_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_pop_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.parse_prec_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.vd_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.free_rt.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.patch_jump_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_jump_back_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.lb_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strncmp_spec.Stmt]


set_option maxHeartbeats 64000000 in
/-- `0x40476c`: patch the `continue` jumps `co[i..]` to the update clause. -/
theorem xfor_co {pb : Addr} {cap : Nat} {br : List Nat} {R : List (Nat × Nat)}
    (hcap : br.length ≤ cap) (hcap' : cap < 2 ^ 30) :
    ∀ (k i : Nat) (f : Regs) (e : Em), i + k = br.length → i < br.length → Cfg f →
    f .RIP = 0x40476c#64 → XsG G0 (f .GPR) → (f .GPR)[0]! = s → (f .GPR)[2]! = BitVec.ofNat 64 i →
    e.Inv ((br.drop i).map (·, e.sp) ++ R) →
    ⊢ □ cCtx pm fa fn -∗ ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      ptsN (G0[4]! - 360 + 288#64) (.own 1) rwPerm 8 pb -∗
      ptsN (G0[4]! - 360 + 296#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 br.length) -∗
      gbuf pb (4 * cap) (intsBytes (pl32 br)) -∗
      (∀ f' e', ⌜Cfg f' ∧ f' .RIP = 0x4047b5#64 ∧ XsG G0 (f' .GPR) ∧ (f' .GPR)[1]! = s ∧
          (∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 3 → j ≠ 6 → (f' .GPR)[j]! = (f .GPR)[j]!) ∧
          e.Ext e' ∧ e'.sp = e.sp ∧
          e'.Inv R ∧ e'.nconsts = e.nconsts ∧ e'.nlocals = e.nlocals ∧ e'.nics = e.nics⌝ -∗
        ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e' -∗
        ptsN (G0[4]! - 360 + 288#64) (.own 1) rwPerm 8 pb -∗
        ptsN (G0[4]! - 360 + 296#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 br.length) -∗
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
  ihave #Hc := xst_c5 $$ HC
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
  have hax : gpr32 f 6 = BitVec.ofNat 32 e.code.length := by
    simp (disch := decide) only [gpr32, s3, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with H6 writes (bytesOf 4 (BitVec.ofNat 32 e.code.length))
  all_goals try (rw [h0]; first | pside | (rw [hax]; pside))
  have hax6 : gpr32 f 6 = BitVec.ofNat 32 e.code.length := by
    rw [← hax]; simp only [gpr32, hgpr, s3]
  xstep Hc
  rw [hax6] at hgpr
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
  have hal2b : BitVec.extractLsb' 8 8 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.setWidth 64 (BitVec.ofNat 32 e.code.length)))) =
      BitVec.ofNat 8 (e.code.length / 256) := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow] <;> omega
  rw [show pc + BitVec.ofNat 64 (bi + 1) = pc + BitVec.ofNat 64 bi + 1#64 by
    rw [BitVec.ofNat_add, BitVec.add_assoc]]
  xstep Hc with Hb writes (bytesOf 1 (BitVec.ofNat 8 (e.code.length / 256)))
  all_goals try ((first | rw [hal2] | rw [hal2b] | rw [hax, hal2]); pside)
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
  xstep Hc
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
  have hkp : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 3 → j ≠ 6 → (f .GPR)[j]! = Gr[j]! := by
    intro j j0 j1 j2 j3 j6
    rw [hgpr]; simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm j0),
      vector_set!_getElem!_ne _ _ _ _ (Ne.symm j1), vector_set!_getElem!_ne _ _ _ _ (Ne.symm j2),
      vector_set!_getElem!_ne _ _ _ _ (Ne.symm j3), vector_set!_getElem!_ne _ _ _ _ (Ne.symm j6)]
  have hf1 : (f .GPR)[1]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
  have hf0 : (f .GPR)[0]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
  have hf2 : (f .GPR)[2]! = BitVec.ofNat 64 (i + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h2]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  simp only [ptsN_eq_bytes] at ih
  split at hrip <;> rename_i hz
  · rw [xwh_jg _ _ (by omega) (by omega)] at hz
    iapply ih (i + 1) f (e.patch bi) (by omega) hz hcfg hrip hG2 hf0 hf2 (by simpa using hI') $$ HC Hfs HE Hpb Hn HB
    iintro %f' %e' %⟨hc', hr', hx', h1', hk', hext, hsp', hI'', hnc, hnl, hni⟩ Hfs HE Hpb Hn HB
    iapply K $$ %f' %e' %⟨hc', hr', hx', h1', fun j j0 j1 j2 j3 j6 =>
      (hk' j j0 j1 j2 j3 j6).trans (hkp j j0 j1 j2 j3 j6), hX.trans hext, by simpa using hsp', hI'', by simpa using hnc,
      by simpa using hnl, by simpa using hni⟩ Hfs [HE] Hpb Hn HB
    unfold emAt bufAt; simp only [ptsN_eq_bytes]; iexact HE
  · rw [xwh_jg _ _ (by omega) (by omega)] at hz
    have hdr : br.drop (i + 1) = [] := List.drop_of_length_le (by omega)
    rw [hdr] at hI'
    iapply K $$ %f %(e.patch bi) %⟨hcfg, hrip, hG2, hf1, hkp, hX, rfl, by simpa using hI', rfl, rfl, rfl⟩ Hfs [HE] Hpb Hn HB
    unfold emAt bufAt; simp only [ptsN_eq_bytes]; iexact HE

end

end SafeJIT.X86.Sep
