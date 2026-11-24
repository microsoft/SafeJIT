/-
`statement_inner` (`0x404080`): `for`: `end_scope` (`0x404a15`), the `break` patching loop
(`0x4049b8`) and the frees (`0x4049fb`).
-/
import SafeJIT.X86.Sep.CompStiI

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
variable [SafeJIT.Holds SafeJIT.X86.Sep.free_rt.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.patch_jump_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404a59`: `end_scope`'s loop in the `for` statement: drop trailing locals deeper than the
scope. -/
theorem xfor_es_loop {nl : Nat} :
    ∀ (k : Nat) (ls : List Loc) (f : Regs), ls.length = k + 1 → Cfg f → f .RIP = 0x404a59#64 →
    XsG G0 (f .GPR) → (f .GPR)[0]! = BitVec.ofNat 64 (k + 1) → (f .GPR)[6]! = lcE s k + 16#64 →
    (f .GPR)[2]! = s →
    ⊢ □ cCtx pm fa fn -∗ lcAt s ls nl -∗
      (∀ f' ls', ⌜Cfg f' ∧ f' .RIP = 0x404165#64 ∧ XsG G0 (f' .GPR)⌝ -∗ lcAt s ls' nl -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}
  | k, ls, f, hl, hcfg, hrip, hG, h0, h6, h2 => by
    obtain ⟨ls0, l, rfl⟩ : ∃ ls0 l, ls = ls0 ++ [l] := by
      have h : ls ≠ [] := by rintro rfl; simp at hl
      exact ⟨ls.dropLast, ls.getLast h, (List.dropLast_concat_getLast h).symm⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hl
    have hl0 : ls0.length = k := by omega
    iintro #HC Hl K
    ihave #Hc := xst_c6 $$ HC
    ihave ⟨%hok, HA, HF, Hnn, Hns, Hsd, #Hnm⟩ := lcAt_eq.1 $$ Hl
    obtain ⟨hlen, hnl, hls⟩ := hok
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    ihave ⟨HA, HE⟩ := (locArr_snoc s l ls0 0).1 $$ HA
    rw [Nat.zero_add, hl0]
    unfold entAt
    ihave ⟨E0, E1, E2, E3, E4⟩ := HE
    have g0 : gpr32 f 0 - 1#32 = BitVec.ofNat 32 k := by
      simp only [gpr32, h0]; apply BitVec.eq_of_toNat_eq; simp; omega
    have h4 := hG.1
    have h13 := hG.2
    generalize hG' : f .GPR = Gr at *
    xstep Hc
    rw [g0] at hgpr
    have s1 := hgpr
    simp only [ptsN_eq_bytes]
    xstep Hc with E3 (v := l.dep)
    all_goals try (rw [h6]; pside)
    xstep Hc
    split at hrip
    · have q0 : gpr32 f 0 = BitVec.ofNat 32 k := by
        simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp
      xstep Hc with Hnn writes (bytesOf 4 (BitVec.ofNat 32 k))
      all_goals try (rw [q0])
      all_goals try (rw [h2]; pside)
      have s2 := hgpr
      xstep Hc
      have s3 := hgpr
      have q1 : gpr32 f 0 = BitVec.ofNat 32 k := by
        simp only [gpr32, hgpr]
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp
      xstep Hc
      have s4 := hgpr
      have hz0 := hzf
      xstep Hc
      ihave Hnn := ptsN_of_bytes $$ Hnn
      ihave E0 := ptsN_of_bytes $$ E0
      ihave E1 := ptsN_of_bytes $$ E1
      ihave E2 := ptsN_of_bytes $$ E2
      ihave E3 := ptsN_of_bytes $$ E3
      ihave Hns := ptsN_of_bytes $$ Hns
      have hLo : LocOk ls0 nl := ⟨by omega, hnl, fun l' hl' => hls l' (by simp [hl'])⟩
      icases E4 with ⟨%w4, E4⟩
      ihave E4 := ptsN_of_bytes $$ E4
      ihave HS := entAt_slots _ l $$ [E0 E1 E2 E3 E4]
      · unfold entAt; iframe
      ihave HF := (slots_split (a := lcE s k) (b := lcE s (k + 1)) 3 (3 * (1024 - (k + 1)))
        (lcE_succ s _ (by omega))).2 $$ [HS HF]
      · iframe HS
        rw [List.length_append, List.length_singleton, hl0]; iexact HF
      ihave #Hnm' : [∗list] l' ∈ ls0, cstrQ l'.p .discard rwPerm l'.name $$ [Hnm]
      · ihave ⟨H, -⟩ := BigSepL.bigSepL_snoc.1 $$ Hnm; iexact H
      ihave Hsd : ∃ sd : BitVec 32, ptsN (s + 24664#64) (.own 1) rwPerm 4 sd $$ [Hsd]
      · icases Hsd with ⟨%sd, Hsd⟩; iexists sd; rw [ptsN_eq_bytes]; iexact Hsd
      ihave Hl : lcAt s ls0 nl $$ [HA HF Hnn Hns Hsd]
      · iapply lcAt_eq.2
        isplitr; · ipureintro; exact hLo
        iframe HA
        rw [hl0]
        isplitl [HF]
        · iapply slots_mvk rfl (by omega) $$ HF
        iframe
        imodintro; iexact Hnm'
      have hG2 : XsG G0 (f .GPR) := by xsg
      split at hrip <;> rename_i hz
      · iapply K $$ %f %ls0 %⟨hcfg, hrip, hG2⟩ Hl
      · rcases k with _ | k
        · simp [q1] at hz
        iapply xfor_es_loop k ls0 f hl0 hcfg hrip hG2 ?_ ?_ ?_ $$ HC Hl K
        · xsreg; apply BitVec.eq_of_toNat_eq; simp; omega
        · xsreg; rw [h6, lcE_succ s _ (by omega)]; bv_omega
        · xsreg; exact h2
    · xstep Hc
      have hG2 : XsG G0 (f .GPR) := by xsg
      iapply K $$ %f %(ls0 ++ [l]) %⟨hcfg, hrip, hG2⟩
      iapply lcAt_eq.2
      isplitr; · ipureintro; exact ⟨by simp; omega, hnl, hls⟩
      ihave Hnn := ptsN_of_bytes $$ Hnn
      ihave E0 := ptsN_of_bytes $$ E0
      ihave E1 := ptsN_of_bytes $$ E1
      ihave E2 := ptsN_of_bytes $$ E2
      ihave E3 := ptsN_of_bytes $$ E3
      ihave Hns := ptsN_of_bytes $$ Hns
      icases E4 with ⟨%w4, E4⟩
      ihave E4 := ptsN_of_bytes $$ E4
      isplitl [HA E0 E1 E2 E3 E4]
      · iapply (locArr_snoc s l ls0 0).2; iframe HA; rw [Nat.zero_add, hl0]; unfold entAt; iframe
      simp only [List.length_append, List.length_cons, List.length_nil]
      iframe
      isplitl [Hsd]
      · icases Hsd with ⟨%sd, Hsd⟩; iexists sd; rw [ptsN_eq_bytes]; iexact Hsd
      imodintro; iexact Hnm


set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404a15`: the `for` statement's `end_scope`. -/
theorem xfor_es {nl : Nat} (ls : List Loc) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x404a15#64)
    (hG : XsG G0 (f .GPR)) :
    ⊢ □ cCtx pm fa fn -∗ ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗ lcAt s ls nl -∗
      (∀ f' ls', ⌜Cfg f' ∧ f' .RIP = 0x404165#64 ∧ XsG G0 (f' .GPR)⌝ -∗
        ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗ lcAt s ls' nl -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC Hfs Hl K
  ihave #Hc := xst_c6 $$ HC
  ihave ⟨%hok, HA, HF, Hnn, Hns, Hsd, #Hnm⟩ := lcAt_eq.1 $$ Hl
  icases Hsd with ⟨%sd, Hsd⟩
  obtain ⟨hlen, hnl, hls⟩ := hok
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  simp only [ptsN_eq_bytes]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [h13]; first | pside | mside)
  have s1 := hgpr
  have r2 : (f .GPR)[2]! = s := by xsreg
  xstep Hc with Hsd (v := sd)
  all_goals try (first | pside | (rw [r2]; pside))
  have s2 := hgpr
  xstep Hc
  have s3 := hgpr
  xstep Hc with Hnn (v := BitVec.ofNat 32 ls.length)
  all_goals try (first | pside | (rw [r2]; pside))
  have s4 := hgpr
  have q1 : gpr32 f 1 = sd - 1#32 := by
    simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_omega
  have q0 : gpr32 f 0 = BitVec.ofNat 32 ls.length := by
    simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have r2' : (f .GPR)[2]! = s := by xsreg
  xstep Hc with Hsd writes (bytesOf 4 (sd - 1#32))
  all_goals try (first | pside | (rw [r2']; pside) | (rw [q1]; pside) | (rw [r2', q1]; pside))
  have s5 := hgpr
  have q0' : gpr32 f 0 = BitVec.ofNat 32 ls.length := by
    simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  ihave Hl : lcAt s ls nl $$ [HA HF Hnn Hns Hsd]
  · iapply lcAt_eq.2
    isplitr; · ipureintro; exact ⟨hlen, hnl, hls⟩
    iframe HA HF
    ihave Hnn := ptsN_of_bytes $$ Hnn
    ihave Hns := ptsN_of_bytes $$ Hns
    ihave Hsd := ptsN_of_bytes $$ Hsd
    iframe
    imodintro; iexact Hnm
  xstep Hc
  xstep Hc
  rw [q0'] at hrip
  have hG2 : XsG G0 (f .GPR) := by xsg
  split at hrip <;> rename_i hz
  · iapply K $$ %f %ls %⟨hcfg, hrip, hG2⟩ Hfs Hl
  · have hl1 : ls.length ≠ 0 := by rintro h; simp [h] at hz
    obtain ⟨k, hk⟩ : ∃ k, ls.length = k + 1 := ⟨ls.length - 1, by omega⟩
    have q0'' : gpr32 f 0 = BitVec.ofNat 32 ls.length := by
      simp only [gpr32, hgpr]
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp
    clear hG2
    xstep Hc
    rw [q0''] at hgpr
    xstep Hc
    xstep Hc
    xstep Hc
    have hG2 : XsG G0 (f .GPR) := by xsg
    iapply xfor_es_loop k ls f hk hcfg hrip hG2 ?_ ?_ ?_ $$ HC Hl
    · xsreg; apply BitVec.eq_of_toNat_eq; simp; omega
    · xsreg; rw [hk, cs_sext_ofNat (by omega)]; simp only [lcE]; bv_omega
    · xsreg
    · iintro %f' %ls' %h Hl
      iapply K $$ %f' %ls' %h Hfs Hl


set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4049b8`: patch the `break` jumps `br[i..]` to the next instruction. -/
theorem xfor_brk {pb : Addr} {cap : Nat} {br : List Nat} {R : List (Nat × Nat)}
    (hcap : br.length ≤ cap) (hcap' : cap < 2 ^ 30) :
    ∀ (k i : Nat) (f : Regs) (e : Em), i + k = br.length → i < br.length → Cfg f →
    f .RIP = 0x4049b8#64 → XsG G0 (f .GPR) → (f .GPR)[0]! = s → (f .GPR)[2]! = BitVec.ofNat 64 i →
    e.Inv ((br.drop i).map (·, e.sp) ++ R) →
    ⊢ □ cCtx pm fa fn -∗ ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      ptsN (G0[4]! - 360 + 272#64) (.own 1) rwPerm 8 pb -∗
      ptsN (G0[4]! - 360 + 280#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 br.length) -∗
      gbuf pb (4 * cap) (intsBytes (pl32 br)) -∗
      (∀ f' e', ⌜Cfg f' ∧ f' .RIP = 0x4049fb#64 ∧ XsG G0 (f' .GPR) ∧ e.Ext e' ∧ e'.sp = e.sp ∧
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
  ihave #Hc := xst_c6 $$ HC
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4049fb`: free the loop's patch lists and return. -/
theorem xfor_fin (hx : XsE pm' G0 src bs n tb) {e6 : Em} {l : Lp} {L' : List Lp}
    (hE : StE e e6 B L L') {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4049fb#64)
    (hG : XsG G0 (f .GPR)) :
    ⊢ □ cCtx pm fa fn -∗ xstF E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗ xstLo G0 n tb -∗
      slots (G0[4]! - 368) 1 -∗ slots (G0[4]! - 360) 32 -∗ lpS (G0[4]! - 104) l -∗
      slots (G0[4]! - 56) 1 -∗ xstSt fa G0[7]! src bs s e6 ls L' n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hsl := hx.2.2.1
  have := stS_ge n tb
  iintro #HC HF Lo H1 H32 Hl H56 ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c6 $$ HC
  unfold lpS
  icases Hl with ⟨Hnx, Hct, Hw, Hbr, Hco⟩
  unfold plAt
  icases Hbr with ⟨%pb, %cap, %hc, D1, D2, D3, D4⟩
  icases Hco with ⟨%pc, %cap', %hc', E1, E2, E3, E4⟩
  ihave D4 := gbuf_old $$ D4
  ihave E4 := gbuf_old $$ E4
  ihave D1 := ptsN_cong (b := G0[4]! - 360 + 272#64) (by bv_omega) rfl $$ D1
  ihave E1 := ptsN_cong (b := G0[4]! - 360 + 288#64) (by bv_omega) rfl $$ E1
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
  ihave D1 : bytesAt (G0[4]! - 360 + 272#64) rwPerm (bytesOf 8 pb) $$ [D1]
  · rw [ptsN_eq_bytes]; iexact D1
  ihave E1 : bytesAt (G0[4]! - 360 + 288#64) rwPerm (bytesOf 8 pc) $$ [E1]
  · rw [ptsN_eq_bytes]; iexact E1
  xstep Hc with D1 (v := pb)
  all_goals try (rw [h4]; first | pside | mside)
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404a08#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  have c4 : (f .GPR)[4]! = G0[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
    exact hs8
  have c7 : (f .GPR)[7]! = pb := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
  have r13 : (f .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h13
  rw [bytesOf_qword ra1]
  iapply xsc_free hcfg hrip c4 $$ HC S0 HW [D4]
  · rw [c7]; iexact D4
  iintro %f2 %hX S0 HW
  subst hra1
  have hG2 := XsG.of_ret r13 hX
  clear hgpr s6 hG' c4 c7 r13
  ihave ⟨%w1, S0⟩ := xst_slot _ $$ S0
  have hcfg2 := hX.1
  have hrip2 := hX.2.1
  have g4 := hG2.1
  have g13 := hG2.2
  generalize hG3 : f2 .GPR = G3 at *
  have hs8' : G3[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [g4]; bv_omega
  xstep Hc with E1 (v := pc)
  all_goals try (rw [g4]; first | pside | mside)
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404a15#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hs8'])
  all_goals try (subst hra1; mside)
  have c4 : (f2 .GPR)[4]! = G0[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
    exact hs8'
  have c7 : (f2 .GPR)[7]! = pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
  have r13 : (f2 .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact g13
  rw [bytesOf_qword ra1]
  iapply xsc_free hcfg hrip c4 $$ HC S0 HW [E4]
  · rw [c7]; iexact E4
  iintro %f3 %hX3 S0 HW
  subst hra1
  have hG4 := XsG.of_ret r13 hX3
  clear hgpr s6 hG3 c4 c7 r13
  have hcfg3 := hX3.1
  have hrip3 := hX3.2.1
  ihave D1 := ptsN_of_bytes $$ D1
  ihave E1 := ptsN_of_bytes $$ E1
  ihave D1 := ptsN_cong (b := G0[4]! - 104 + 16#64) (by bv_omega) rfl $$ D1
  ihave E1 := ptsN_cong (b := G0[4]! - 104 + 32#64) (by bv_omega) rfl $$ E1
  ihave H6 := lpRaw_slots (G0[4]! - 104) l pb pc _ _ _ _ $$ [Hnx Hct Hw D1 D2 D3 E1 E2 E3]
  · isplitl [Hnx]; · iexact Hnx
    iframe Hct; isplitl [Hw]; · iexact Hw
    iframe D1 D2 D3 E1 E2 E3
  ihave H38 := slots_cat 32 6 (a := G0[4]! - 360) (by bv_omega) $$ H32 H6
  ihave H39 := slots_cat 38 1 (a := G0[4]! - 360) (by bv_omega) $$ H38 H56
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  iapply xfor_es ls hcfg3 hrip3 hG4 $$ HC Hfs Hlc
  iintro %f4 %ls4 %⟨hc4, hr4, hg4⟩ Hfs Hlc
  iapply xst_done (ls1 := ls4) hx hE hc4 hr4 hg4 $$ HC [HF Lo S0 H39]
    [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
  · isplitl [HF]; · iexact HF
    isplitl [Lo]; · iexact Lo
    isplitl [S0]; · iexact S0
    iexact H39
  · simp only [xstSt, pStX]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4049a5`: patch the `break`s of the loop at `rsp + 0x100`, free its lists, and return. -/
theorem xfor_chk (hx : XsE pm' G0 src bs n tb) {e6 : Em} {l : Lp} {L' : List Lp}
    (hX : e.Ext e6) (hsp6 : e6.sp = e.sp)
    (hI : e6.Inv (l.br.map (·, e.sp) ++ (B ++ chOpn L' e.sp))) (hL : L'.map Lp.hd = L.map Lp.hd)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4049a5#64) (hG : XsG G0 (f .GPR)) :
    ⊢ □ cCtx pm fa fn -∗ xstF E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗ xstLo G0 n tb -∗
      slots (G0[4]! - 368) 1 -∗ slots (G0[4]! - 360) 32 -∗ lpS (G0[4]! - 104) l -∗
      slots (G0[4]! - 56) 1 -∗ xstSt fa G0[7]! src bs s e6 ls L' n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hsl := hx.2.2.1
  have := stS_ge n tb
  iintro #HC HF Lo H1 H32 Hl H56 ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c6 $$ HC
  unfold lpS
  icases Hl with ⟨Hnx, Hct, Hw, Hbr, Hco⟩
  unfold plAt
  icases Hbr with ⟨%pb, %cap, %⟨hc1, hc2⟩, D1, D2, D3, D4⟩
  have hpl : (pl32 l.br).length = l.br.length := by simp [pl32]
  rw [hpl] at hc1 ⊢
  ihave D1 := ptsN_cong (b := G0[4]! - 360 + 272#64) (by bv_omega) rfl $$ D1
  ihave D2 := ptsN_cong (b := G0[4]! - 360 + 280#64) (by bv_omega) rfl $$ D2
  ihave D2 : bytesAt (G0[4]! - 360 + 280#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 l.br.length)) $$ [D2]
  · rw [ptsN_eq_bytes]; iexact D2
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  xstep Hc with D2 (v := BitVec.ofNat 32 l.br.length)
  all_goals try (rw [h4]; pside)
  xstep Hc
  ihave D2 := ptsN_of_bytes $$ D2
  have hG2 : XsG G0 (f .GPR) := by rw [hgpr]; exact hG
  split at hrip <;> rename_i hz
  · rw [xwh_jle _ (by omega), List.length_eq_zero_iff] at hz
    have hI0 := hI
    rw [hz, List.map_nil, List.nil_append] at hI0
    iapply xfor_fin (ls := ls) (l := l) hx ⟨hX, hsp6, hI0, hL⟩ hcfg hrip hG2 $$ HC HF Lo H1 H32
      [Hnx Hct Hw Hco D1 D2 D3 D4] H56 [HW HGl HV HP HN HTl HLp HX]
    · unfold lpS plAt; iframe Hnx Hct Hw Hco
      iexists pb, cap; isplitr; · ipureintro; rw [hpl]; exact ⟨hc1, hc2⟩
      rw [hpl]; iframe D3 D4
      isplitl [D1]; · iapply ptsN_cong (by bv_omega) rfl $$ D1
      iapply ptsN_cong (by bv_omega) rfl $$ D2
    · simp only [xstSt]; iframe
  · rw [xwh_jle _ (by omega)] at hz
    unfold pStX
    icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
    clear hgpr hG'
    generalize hG3 : f .GPR = G3 at *
    have g4 := hG2.1
    have g13 := hG2.2
    ihave Hfs : bytesAt (G0[7]! + 128#64) rwPerm (bytesOf 8 s) $$ [Hfs]
    · rw [ptsN_eq_bytes]; iexact Hfs
    xstep Hc with Hfs (v := s)
    all_goals try (rw [g13]; first | pside | mside)
    xstep Hc
    have k0 : (f .GPR)[0]! = s := by xsreg
    have k2 : (f .GPR)[2]! = BitVec.ofNat 64 0 := by xsreg; done
    have hG4 : XsG G0 (f .GPR) := by xsg
    ihave Hfs := ptsN_of_bytes $$ Hfs
    iapply xfor_brk (pb := pb) (cap := cap) (br := l.br) (R := B ++ chOpn L' e.sp) hc1 hc2
      l.br.length 0 f e6 (by omega) (by omega) hcfg hrip hG4 k0 k2 (by rw [List.drop_zero, hsp6]; exact hI)
      $$ HC Hfs HE D1 D2 D4
    iintro %f' %e' %⟨hc', hr', hx', hext, hsp', hI', hnc, hnl, hni⟩ Hfs HE D1 D2 D4
    iapply xfor_fin (ls := ls) (l := l) hx ⟨hX.trans hext, hsp'.trans hsp6, hI', hL⟩ hc' hr' hx'
      $$ HC HF Lo H1 H32 [Hnx Hct Hw Hco D1 D2 D3 D4] H56 [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    · unfold lpS plAt; iframe Hnx Hct Hw Hco
      iexists pb, cap; isplitr; · ipureintro; rw [hpl]; exact ⟨hc1, hc2⟩
      rw [hpl]; iframe D3 D4
      isplitl [D1]; · iapply ptsN_cong (by bv_omega) rfl $$ D1
      iapply ptsN_cong (by bv_omega) rfl $$ D2
    · ihave Hcs := lvCs_mono hnc hni $$ Hcs
      simp only [xstSt, pStX]
      rw [hnl]
      iframe

end

end SafeJIT.X86.Sep
