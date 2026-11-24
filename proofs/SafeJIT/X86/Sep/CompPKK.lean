/-
`parse_prec_inner` (`0x402e50`): the frame with the lvalue at `RSP` (and its kind at `RSP + 12`),
and the assignment's tail `0x403022`: pop the frame and tail-call `store_lv(c, lv)`.
-/
import SafeJIT.X86.Sep.CompPKI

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
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `pkFr` with the lvalue `w` saved at `RSP`. -/
abbrev pkFL (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (fa src : Addr)
    (bs : List Byte) (s : Addr) (e0 : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat)
    (G0 : Vector (BitVec 64) 16) (w : BitVec 64) : IP :=
  iprop(bytesAt (G0[4]! - 8) rwPerm (bytesOf 8 G0[15]!) ∗
    bytesAt (G0[4]! - 16) rwPerm (bytesOf 8 G0[14]!) ∗
    bytesAt (G0[4]! - 24) rwPerm (bytesOf 8 G0[13]!) ∗
    bytesAt (G0[4]! - 32) rwPerm (bytesOf 8 G0[12]!) ∗
    bytesAt (G0[4]! - 40) rwPerm (bytesOf 8 G0[5]!) ∗
    bytesAt (G0[4]! - 48) rwPerm (bytesOf 8 G0[3]!) ∗
    ptsN (G0[4]! - 120) (.own 1) rwPerm 8 w ∗ slots (G0[4]! - 112) 8 ∗
    bytesQ G0[4]! dq' pm' (qword ra) ∗
    retK E Φ G0[4]! ra dq' pm' G0 (fun _ => iprop(
      slots (G0[4]! - BitVec.ofNat 64 (8 * ppS n)) (ppS n) ∗
      ppiPost fa G0[7]! src bs s e0 opn ls n)))

/-- `pkFL` with the lvalue's kind also at `RSP + 12`. -/
abbrev pkFA (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (fa src : Addr)
    (bs : List Byte) (s : Addr) (e0 : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat)
    (G0 : Vector (BitVec 64) 16) (w : BitVec 64) : IP :=
  iprop(bytesAt (G0[4]! - 8) rwPerm (bytesOf 8 G0[15]!) ∗
    bytesAt (G0[4]! - 16) rwPerm (bytesOf 8 G0[14]!) ∗
    bytesAt (G0[4]! - 24) rwPerm (bytesOf 8 G0[13]!) ∗
    bytesAt (G0[4]! - 32) rwPerm (bytesOf 8 G0[12]!) ∗
    bytesAt (G0[4]! - 40) rwPerm (bytesOf 8 G0[5]!) ∗
    bytesAt (G0[4]! - 48) rwPerm (bytesOf 8 G0[3]!) ∗
    ptsN (G0[4]! - 120) (.own 1) rwPerm 8 w ∗
    (∃ u : BitVec 32, ptsN (G0[4]! - 112) (.own 1) rwPerm 4 u) ∗
    ptsN (G0[4]! - 108) (.own 1) rwPerm 4 (w.extractLsb' 0 32) ∗ slots (G0[4]! - 104) 7 ∗
    bytesQ G0[4]! dq' pm' (qword ra) ∗
    retK E Φ G0[4]! ra dq' pm' G0 (fun _ => iprop(
      slots (G0[4]! - BitVec.ofNat 64 (8 * ppS n)) (ppS n) ∗
      ppiPost fa G0[7]! src bs s e0 opn ls n)))

theorem pkk_48 {a : Addr} (u v : BitVec 32) :
    ptsN a (.own 1) rwPerm 4 u ∗ ptsN (a + 4) (.own 1) rwPerm 4 v ⊢ ptsN a (.own 1) rwPerm 8 (v ++ u) := by
  have : bytesOf 8 (v ++ u) = bytesOf 4 u ++ bytesOf 4 v := by
    simp only [bytesOf, Nat.reduceMul, List.cons_append, List.nil_append, List.cons.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> bv_decide
  rw [ptsN_eq_bytes, ptsN_eq_bytes, ptsN_eq_bytes, this]
  exact ((bytesQ_append _ _ _).trans (by simp only [bytesOf_length]; exact .rfl)).2

theorem pkk_44 {a : Addr} (u v : BitVec 32) :
    ⊢ ptsN a (.own 1) rwPerm 4 u -∗ ptsN (a + 4) (.own 1) rwPerm 4 v -∗ slots a 1 := by
  iintro H1 H2
  iapply slots_of_ptsN (w := v ++ u)
  iapply pkk_48
  iframe

theorem pkk_fl {w : BitVec 64} : pkFL E Φ ra dq' pm' fa src bs s e0 opn ls n G0 w ⊢
    pkFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 := by
  iintro ⟨F15, F14, F13, F12, F5, F3, Sw, Sl, Fra, Fk⟩
  ihave Sw := slots_of_ptsN $$ Sw
  ihave Sl := slots_cat (b := G0[4]! - 112) 1 8 (by bv_omega) $$ Sw Sl
  unfold pkFr
  iframe

theorem pkk_fa {w : BitVec 64} : pkFA E Φ ra dq' pm' fa src bs s e0 opn ls n G0 w ⊢
    pkFL E Φ ra dq' pm' fa src bs s e0 opn ls n G0 w := by
  iintro ⟨F15, F14, F13, F12, F5, F3, Sw, ⟨%u, Su⟩, Sk, Sl, Fra, Fk⟩
  rw [show G0[4]! - (108 : BitVec 64) = G0[4]! - (112 : BitVec 64) + (4 : BitVec 64) by bv_omega]
  ihave Su := pkk_44 u _ $$ Su Sk
  ihave Sl := slots_cat (b := G0[4]! - 104) 1 7 (by bv_omega) $$ Su Sl
  rw [show (1 + 7 : Nat) = 8 from rfl]
  unfold pkFL
  iframe

variable [SafeJIT.Holds SafeJIT.X86.Sep.store_lv_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `0x403022`: pop the frame and tail-call `store_lv(c, lv)`; the expression's value stays. -/
theorem pkk_tail (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) {e : Em} {kd : BitVec 32} {i : Nat} {w : BitVec 64}
    (hok : ExprOk e0 e opn (lvW kd + 1)) (hlv : LvC e kd i) (k0 : kd ≠ 0#32)
    (hw : w.extractLsb' 0 32 = kd ∧ w.extractLsb' 32 32 = BitVec.ofNat 32 i)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x403022#64) (h4 : (f .GPR)[4]! = G0[4]! - 120)
    (h5 : (f .GPR)[5]! = G0[7]!) :
    ⊢ codeAt 0x402e50#64 pkCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ lvPN kd i -∗
      pkFL E Φ ra dq' pm' fa src bs s e0 opn ls n G0 w -∗ pkLo G0 n -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hpn HF Lo HW HGl HV HP HN
  icases HF with ⟨H15, H14, H13, H12, H5, H3, Sw, Hl, Hra, K⟩
  have hp1 := ppS_le n
  have hp0 := ppS_ge n
  have hG := pk_G hn hsl
  generalize hG0 : f .GPR = Gr at *
  rw [ptsN_eq_bytes 8 (G0[4]! - 120) w]
  xstep Hc with Sw (v := w)
  all_goals try (exact canonical_at (user_canonical0 (by simp) huser) (by rw [h4] <;> bv_omega))
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload h4)
  have s1 := hgpr
  xstep Hc
  have s2 := hgpr
  xstep Hc
  have g4 : (f .GPR)[4]! = G0[4]! - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s2,
      s1, h4]
    bv_omega
  have g6 : (f .GPR)[6]! = w := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s2,
      s1]
  have g7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s2,
      s1]
    exact h5
  clear hgpr s1 s2
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with H3 (v := G0[3]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
  xstep Hc with H5 (v := G0[5]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
  xstep Hc with H12 (v := G0[12]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
  xstep Hc with H13 (v := G0[13]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
  xstep Hc with H14 (v := G0[14]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
  xstep Hc with H15 (v := G0[15]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
  xstep Hc
  rw [bytesOf_qword G0[3]!, bytesOf_qword G0[5]!, bytesOf_qword G0[12]!, bytesOf_qword G0[13]!,
    bytesOf_qword G0[14]!, bytesOf_qword G0[15]!]
  ihave H3 := p_slot_of_qword $$ H3
  ihave H5 := p_slot_of_qword $$ H5
  ihave H12 := p_slot_of_qword $$ H12
  ihave H13 := p_slot_of_qword $$ H13
  ihave H14 := p_slot_of_qword $$ H14
  ihave H15 := p_slot_of_qword $$ H15
  ihave Sw := ptsN_of_bytes $$ Sw
  ihave Sw := slots_of_ptsN $$ Sw
  ihave Hl := slots_cat (b := G0[4]! - 112) 1 8 (by bv_omega) $$ Sw Hl
  rw [pkLo_eq]
  ihave Hs := slots_cat (ppS n - 16 + 1) 9 (by unfold ppS at *; bv_omega) $$ Lo Hl
  ihave Hs := slots_cat (ppS n - 16 + 1 + 9) 1 (by unfold ppS at *; bv_omega) $$ Hs H3
  ihave Hs := slots_cat (ppS n - 16 + 1 + 9 + 1) 1 (by unfold ppS at *; bv_omega) $$ Hs H5
  ihave Hs := slots_cat (ppS n - 16 + 1 + 9 + 1 + 1) 1 (by unfold ppS at *; bv_omega) $$ Hs H12
  ihave Hs := slots_cat (ppS n - 16 + 1 + 9 + 1 + 1 + 1) 1 (by unfold ppS at *; bv_omega) $$ Hs H13
  ihave Hs := slots_cat (ppS n - 16 + 1 + 9 + 1 + 1 + 1 + 1) 1 (by unfold ppS at *; bv_omega) $$ Hs H14
  ihave Hs := slots_cat (ppS n - 16 + 1 + 9 + 1 + 1 + 1 + 1 + 1) 1 (by unfold ppS at *; bv_omega) $$ Hs H15
  ihave Hs := slots_mvk (k' := (ppS n - 241) + 241) rfl (by unfold ppS at *; omega) $$ Hs
  ihave ⟨Hs, Hst⟩ := (slots_split (b := G0[4]! - 1928) (ppS n - 241) 241
    (by unfold ppS at *; bv_omega)).1 $$ Hs
  have r4 : (f .GPR)[4]! = G0[4]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [g4]; bv_omega
  have r6 : (f .GPR)[6]! = w := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact g6
  have r7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact g7
  have rcs : ∀ j ∈ calleeSaved, (f .GPR)[j]! = G0[j]! := by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]
    rintro j (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hsp := hok.2.2.1
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  have M := store_lv_spec (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm)
    (fa := fa) (fn := fn) (s := s) (e := e) (kd := kd) (i := i) hcfg hrip hpr'
    (by rw [r4]; exact hal) (by rw [r4]; omega) (by rw [r6]; exact hw.1) (by rw [r6]; exact hw.2)
    hlv.1 (by omega)
    (fun h => by subst h; simp [lvW] at hsp; omega) (fun h => by subst h; simp [lvW] at hsp; omega)
  rw [r4, r7] at M
  iapply M $$ HC HΦ Hpn Hcs HV Hst HW Hfs HE Hra
  iintro %f' %hx ⟨Hst, HW, HV, Hfs, HE, Hcs⟩ Hra
  ihave ⟨%hb1, HE⟩ := emAt_ok $$ HE
  have ok1 := pk_lvStore_ok hok hlv k0 (by omega)
    (fun h => by subst h; decide) (fun h => by subst h; decide) hb1.2 hb1.1
  rw [Nat.add_sub_cancel_left] at ok1
  ihave Hs := slots_cat (b := G0[4]! - 1928) (ppS n - 241) 241 (by unfold ppS at *; bv_omega)
    $$ Hs Hst
  ihave Hs := slots_mvk (k' := ppS n) rfl (by unfold ppS at *; omega) $$ Hs
  have hx' := XRet.mono hx rcs
  iapply K $$ %f' %hx' [Hs HW HGl HV HT Hfs HE Hcs Hlc HN] Hra
  isplitl [Hs]; · iexact Hs
  unfold ppiPost
  iexists (lvStore e kd i)
  isplitr; · ipureintro; exact ok1
  unfold pStX
  rw [ok1.2.2.2.1, ← hok.2.2.2.1]
  iframe

end

end SafeJIT.X86.Sep
