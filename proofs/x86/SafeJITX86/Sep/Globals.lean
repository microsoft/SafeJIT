import SafeJITX86.SpecParam
import SafeJITX86.Sep.Intf.Globals
import SafeJITX86.Sep.HeapLemmas
import SafeJITX86.Sep.JsError
import SafeJITX86.Sep.Lemmas
import SafeJITX86.Bridges

set_option linter.unusedSectionVars false
/-! `global_index` and `install_natives` in separation logic. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def giCode : List Byte :=
  [0x41, 0x55, 0x41, 0x54, 0x55, 0x48, 0x89, 0xfd, 0x53, 0x31, 0xdb, 0x48, 0x83, 0xec, 0x08, 0x44,
   0x8b, 0x2d, 0x6a, 0xd0, 0x01, 0x00, 0x4d, 0x63, 0xe5, 0x45, 0x85, 0xed, 0x7f, 0x0b, 0xeb, 0x39,
   0x48, 0x83, 0xc3, 0x01, 0x4c, 0x39, 0xe3, 0x74, 0x27, 0x48, 0x8b, 0x3c, 0xdd, 0x20, 0x23, 0x42,
   0x00, 0x48, 0x89, 0xee, 0xe8, 0xc7, 0xb4, 0x00, 0x00, 0x85, 0xc0, 0x75, 0xe3, 0x48, 0x83, 0xc4,
   0x08, 0x41, 0x89, 0xdd, 0x44, 0x89, 0xe8, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0xc3, 0x66, 0x90,
   0x41, 0x81, 0xfd, 0x00, 0x10, 0x00, 0x00, 0x74, 0x32, 0x48, 0xb8, 0x03, 0x00, 0x00, 0x00, 0x00,
   0x00, 0xfa, 0xff, 0x4a, 0x89, 0x2c, 0xe5, 0x20, 0x23, 0x42, 0x00, 0x4a, 0x89, 0x04, 0xe5, 0x20,
   0xa3, 0x42, 0x00, 0x41, 0x8d, 0x45, 0x01, 0x89, 0x05, 0x03, 0xd0, 0x01, 0x00, 0x48, 0x83, 0xc4,
   0x08, 0x44, 0x89, 0xe8, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0xc3, 0xbf, 0x64, 0x23, 0x41, 0x00,
   0x31, 0xc0, 0xe8, 0xc9, 0x0c, 0x00, 0x00]

variable [G : EngineGS]

open Lean Elab Tactic in
/-- Run `t` unless the goal is an Iris entailment (the continuation of `xstep`). -/
elab "unless_iris " t:tactic : tactic => do
  let g ← getMainGoal
  if (← instantiateMVars (← g.getType)).consumeMData.isAppOfArity ``Iris.ProofMode.Entails' 4 then
    pure ()
  else evalTactic t

theorem leBytes_bytesOf4' (w : BitVec 32) : leBytes 4 (fun j => (bytesOf 4 w).getD j 0) = w := by
  simp [bytesOf, leBytes]
  bv_decide

theorem gCount_x86 : (gCount : Addr) = 0x422310#64 := rfl
theorem gNames_x86 : (gNames : Addr) = 0x422320#64 := rfl
theorem gVals_x86 : (gVals : Addr) = 0x42a320#64 := rfl

theorem gi_code : textCode ⊢ codeAt 0x405290#64 giCode := textCode_code (by decide +kernel)

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds strcmp_spec.Stmt] [SafeJIT.Holds js_error_lit.Stmt]

theorem gi_slot {a : Addr} {w : BitVec 64} : bytesAt a rwPerm (qword w) ⊢ slots a 1 := by
  iintro H
  rw [← bytesOf_qword]
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

/-- `global_index`'s four spills: R13, R12, RBP and RBX below the return address. -/
abbrev giSaved (sp : Addr) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(bytesAt (sp - 8) rwPerm (qword Gr[13]!) ∗ bytesAt (sp - 16) rwPerm (qword Gr[12]!) ∗
    bytesAt (sp - 24) rwPerm (qword Gr[5]!) ∗ bytesAt (sp - 32) rwPerm (qword Gr[3]!))

/-- `global_index`'s continuation. -/
abbrev giK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) : IP :=
  retK E Φ sp ra dq' pm' Gr (fun f' => iprop(∃ i : Nat,
    ⌜(f' .GPR)[0]! = BitVec.ofNat 64 i ∧ i < 4096⌝ ∗ slots (sp - 1616) 202 ∗ globalsInv ∗ rtWorld))

set_option hygiene false in
/-- Pop a spill at `sp - k`. -/
macro "gpop " H:ident v:term:max : tactic => `(tactic| (
  xstep Hc with $H (v := $v)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h4])
  all_goals try (rw [show sp - 32 + 8 + 8 + 8 + 8 = sp by bv_omega])
  all_goals try (rw [show sp - 32 + 8 + 8 + 8 = sp - 8 by bv_omega])
  all_goals try (rw [show sp - 32 + 8 + 8 = sp - 16 by bv_omega])
  all_goals try (rw [show sp - 32 + 8 = sp - 24 by bv_omega])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword]))
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))))

set_option maxHeartbeats 8000000 in
/-- The epilogues at `0x4052d7` and `0x405314`: return global `i` in RAX. -/
theorem gi_exit {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {i : Nat} (hpr' : pm'.r = true) (hcfg : Cfg f)
    (hrip : f .RIP = 0x4052d7#64 ∨ f .RIP = 0x405314#64) (h4 : (f .GPR)[4]! = sp - 32)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 i) (hi : i < 4096) :
    ⊢ codeAt 0x405290#64 giCode -∗ slots (sp - 1616) 198 -∗ giSaved sp Gr -∗ globalsInv -∗ rtWorld -∗
      bytesQ sp dq' pm' (qword ra) -∗ giK E Φ sp ra dq' pm' Gr -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs ⟨H3, H2, H1, H0⟩ HG HW Hra K
  have e0 := h0
  have e14 := h14
  have e15 := h15
  generalize hF : f .GPR = F0 at *
  rcases hrip with hrip | hrip
  all_goals
    gpop H0 Gr[3]!
    gpop H1 Gr[5]!
    gpop H2 Gr[12]!
    gpop H3 Gr[13]!
    gpop Hra ra
    have hret : XRet Gr sp ra f := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]
        bv_omega
      · intro j hj
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
        rw [hgpr]
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e14, e15]
    have hr0 : (f .GPR)[0]! = BitVec.ofNat 64 i := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e0]
    iapply K $$ %f %hret [Hs H0 H1 H2 H3 HG HW] Hra
    iexists i
    isplitr; · ipureintro; exact ⟨hr0, hi⟩
    iframe HG HW
    ihave H0 := gi_slot $$ H0
    ihave H1 := gi_slot $$ H1
    ihave H2 := gi_slot $$ H2
    ihave H3 := gi_slot $$ H3
    ihave Hs := slots_cat 198 1 (by bv_omega) $$ Hs H0
    ihave Hs := slots_cat 199 1 (by bv_omega) $$ Hs H1
    ihave Hs := slots_cat 200 1 (by bv_omega) $$ Hs H2
    iapply (slots_cat 201 1 (by bv_omega)) $$ Hs H3

theorem gi_list_set_mid {α} : ∀ (ns : List α) (r : α) (rt : List α) (a : α),
    (ns ++ r :: rt).set ns.length a = (ns ++ [a]) ++ rt
  | [], _, _, _ => rfl
  | n :: ns, r, rt, a => by simp [gi_list_set_mid ns r rt a]

set_option hygiene false in
/-- The side conditions of a 4-byte store to owned bytes. -/
macro "gside4" : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp [bytesOf])).canonical)
  | (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  | (simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  | exact writes_store _
  | exact hdat.store (n := 4) (by simp [bytesOf]) (by decide) _)

theorem gi_shl3 (n : Nat) (h : n < 2 ^ 32) : BitVec.ofNat 64 n <<< 3#2 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  try rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

set_option maxHeartbeats 8000000 in
/-- `0x4052e9`: append the name as global number `N = ns.length`. -/
theorem gi_add {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {ns rest vals : List (BitVec 64)} (hpr' : pm'.r = true)
    (hcfg : Cfg f) (hrip : f .RIP = 0x4052e9#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h5 : (f .GPR)[5]! = Gr[7]!) (h12 : (f .GPR)[12]! = BitVec.ofNat 64 ns.length)
    (h13 : (f .GPR)[13]! = BitVec.ofNat 64 ns.length)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) (hn : ns.length < 4096) :
    ⊢ codeAt 0x405290#64 giCode -∗ □ gName Gr[7]! -∗ slots (sp - 1616) 198 -∗ giSaved sp Gr -∗
      globalsAt ns rest vals -∗ rtWorld -∗
      bytesQ sp dq' pm' (qword ra) -∗ giK E Φ sp ra dq' pm' Gr -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Hn Hs HS HG HW Hra K
  unfold globalsAt
  icases HG with ⟨%hlen, Hcnt, Hnm, Hvl, #Hns, #Hvs, HPo⟩
  obtain ⟨hl1, hl2⟩ := hlen
  obtain ⟨r, rt, rfl⟩ : ∃ r rt, rest = r :: rt := by
    cases rest with
    | nil => simp at hl1; omega
    | cons r rt => exact ⟨r, rt, rfl⟩
  have hin : ns.length < (ns ++ 0 :: rt.map fun _ => 0).length := by simp
  have hiv : ns.length < vals.length := by omega
  ihave Hnm := (show bytesQ gNames (.own 1) rwPerm (wordsBytes (ns ++ (r :: rt).map fun _ => 0)) ⊢
    bytesQ gNames (.own 1) rwPerm (wordsBytes (ns ++ 0 :: rt.map fun _ => 0) ++ []) by
      rw [List.map_cons, List.append_nil]) $$ Hnm
  ihave ⟨Hn1, Hncl⟩ := arr_set (ns ++ 0 :: rt.map fun _ => 0) [] ns.length gNames hin $$ Hnm
  ihave Hvl := (show bytesQ gVals (.own 1) rwPerm (wordsBytes vals) ⊢
    bytesQ gVals (.own 1) rwPerm (wordsBytes vals ++ []) by rw [List.append_nil]) $$ Hvl
  ihave ⟨Hv1, Hvcl⟩ := arr_set vals [] ns.length gVals hiv $$ Hvl
  rw [ptsN_eq_bytes 8 (gNames + _), ptsN_eq_bytes 8 (gVals + _), ptsN_eq_bytes 4 gCount]
  generalize hF : f .GPR = F0 at *
  xstep Hc
  have hsh : ∀ c : BitVec 64, F0[12]! <<< 3#2 + c = c + BitVec.ofNat 64 (8 * ns.length) := by
    intro c; rw [h12, gi_shl3 _ (by omega), BitVec.add_comm]
  xstep Hc with Hn1 writes (bytesOf 8 Gr[7]!)
  all_goals try (rw [hsh]; rw [← gNames_x86])
  all_goals try (rw [h5])
  all_goals try mside
  obtain ⟨u, hu⟩ : ∃ v : BitVec 64, v = undefV := ⟨_, rfl⟩
  xstep Hc with Hv1 writes (bytesOf 8 u)
  all_goals unless_iris (try (rw [hsh]; rw [← gVals_x86]))
  all_goals unless_iris (try (rw [show (18445055223849287683#64 : BitVec 64) = u by rw [hu]; rfl]))
  all_goals unless_iris (try mside)
  xstep Hc
  obtain ⟨c1, hc1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (ns ++ [Gr[7]!]).length := ⟨_, rfl⟩
  have hg0 : gpr32 f 0 = c1 := by
    subst hc1
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_self, vector_set!_getElem!_ne, h13]
    apply BitVec.eq_of_toNat_eq
    simp
  xstep Hc with Hcnt writes (bytesOf 4 c1)
  all_goals unless_iris (try (simp only [gCount_x86, hg0] at hdat hfit huser ⊢))
  all_goals unless_iris gside4
  xstep Hc
  xstep Hc
  simp (disch := decide) only [gpr32, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hgpr
  have e4 : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]; bv_omega
  have e14 : (f .GPR)[14]! = Gr[14]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h14]
  have e15 : (f .GPR)[15]! = Gr[15]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h15]
  have e0 : (f .GPR)[0]! = BitVec.ofNat 64 ns.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h13]
    apply BitVec.eq_of_toNat_eq; simp; omega
  ihave Hn1 := ptsN_of_bytes $$ Hn1
  ihave Hv1 := ptsN_of_bytes $$ Hv1
  ihave Hcnt := ptsN_of_bytes $$ Hcnt
  ihave Hn1 := Hncl $$ Hn1
  ihave Hv1 := Hvcl $$ Hv1
  iapply gi_exit hpr' hcfg (.inr hrip) e4 e14 e15 e0 hn $$ Hc Hs HS [Hcnt Hn1 Hv1 HPo] HW Hra K
  unfold globalsInv globalsAt
  iexists ns ++ [Gr[7]!], rt, vals.set ns.length u
  isplitl []
  · ipureintro; simp at hl1 ⊢; omega
  subst hc1
  iframe Hcnt
  isplitl [Hn1]
  · rw [gi_list_set_mid, List.append_nil]; iexact Hn1
  isplitl [Hv1]
  · rw [List.append_nil]; iexact Hv1
  iframe HPo
  isplit
  · imodintro
    iapply BigSepL.bigSepL_snoc.2
    isplit
    · iexact Hns
    · iexact Hn
  · imodintro
    iapply valOks_set vals ns.length u hiv
    isplit
    · iexact Hvs
    · imodintro; iapply special_valOk; subst hu; unfold IsSpecial undefV ptrMask; decide

theorem gi_msg {pm : Perm} :
    rtCtx pm ⊢ bytesQ 0x412364#64 .discard pm (sb "too many globals" ++ [0]) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

set_option maxHeartbeats 8000000 in
/-- `0x4052e0`: the name is new; fail if the table is full. -/
theorem gi_miss {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {ns rest vals : List (BitVec 64)} (hpr' : pm'.r = true)
    (hal : sp.toNat % 16 = 8) (hsl : 1616 ≤ sp.toNat)
    (hcfg : Cfg f) (hrip : f .RIP = 0x4052e0#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h5 : (f .GPR)[5]! = Gr[7]!) (h12 : (f .GPR)[12]! = BitVec.ofNat 64 ns.length)
    (h13 : (f .GPR)[13]! = BitVec.ofNat 64 ns.length)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x405290#64 giCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ □ gName Gr[7]! -∗ slots (sp - 1616) 198 -∗
      giSaved sp Gr -∗ globalsAt ns rest vals -∗ rtWorld -∗
      bytesQ sp dq' pm' (qword ra) -∗ giK E Φ sp ra dq' pm' Gr -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hn Hs HS HG HW Hra K
  unfold globalsAt
  icases HG with ⟨%hlen, HG⟩
  have hle : ns.length ≤ 4096 := by omega
  generalize hF : f .GPR = F0 at *
  xstep Hc
  simp (disch := decide) only [gpr32, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hzf
  xstep Hc
  by_cases hN : ns.length = 4096
  · have hz : BitVec.ofBool (BitVec.setWidth 32 (BitVec.ofNat 64 ns.length) - 4096#32 == 0) = 1#1 := by
      rw [hN]; decide
    rw [hz, if_pos rfl] at hrip
    clear hzf hsf hpf hcf hof
    ihave ⟨Hs, Hs2⟩ := (slots_split (a := sp - 1616) (b := sp - 48) 196 2 (by bv_omega)).1 $$ Hs
    ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs2
    rw [ptsN_eq_bytes 8 (sp - 48) w0]
    xstep Hc; xstep Hc
    have hs48 : (f .GPR)[4]! - 8 = sp - 48 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x405327#64 := ⟨_, rfl⟩
    have e1 := hgpr
    generalize hG1 : f .GPR = G1 at *
    xstep Hc with H0 writes (bytesOf 8 ra1)
    all_goals unless_iris (try (rw [hs48]))
    all_goals unless_iris (try (subst hra1; mside))
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = sp - 48 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs48]
    have h7c : (f .GPR)[7]! = 0x412364#64 := by
      rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    ihave #Hm := gi_msg $$ HC
    unfold rtWorld
    icases HW with ⟨%os, Hos, HSt, -, -, -, Hb, Hd, -⟩
    have M := js_error_lit' (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
      (os := os) (pf := pm) (dqf := .discard) (fs := sb "too many globals") hcfg hrip rfl
    rw [h4c, h7c, show sp - 48 - 1568 = sp - 1616 by bv_omega] at M
    ihave %hpm := rtCtx_pm $$ HC
    iapply M (by bv_omega) (by bv_omega) hpm (by decide) (by decide) (by decide)
      $$ HC Hs Hos HSt Hm Hb Hd HΦ H0
  · have hz : BitVec.ofBool (BitVec.setWidth 32 (BitVec.ofNat 64 ns.length) - 4096#32 == 0) = 0#1 := by
      have hne : (BitVec.setWidth 32 (BitVec.ofNat 64 ns.length) - 4096#32 == 0) = false := by
        rw [beq_eq_false_iff_ne]; intro h; apply hN
        have := congrArg BitVec.toNat h
        simp at this; omega
      rw [hne]; rfl
    rw [hz, if_neg (by decide)] at hrip
    rw [← hgpr] at h4 h5 h12 h13 h14 h15
    iapply gi_add hpr' hcfg hrip h4 h5 h12 h13 h14 h15 (by omega) $$ Hc Hn Hs HS [HG] HW Hra K
    unfold globalsAt
    isplitr
    · ipureintro; exact hlen
    · iexact HG

theorem gi_read {ns rest vals : List (BitVec 64)} (i : Nat) (h : i < ns.length) :
    globalsAt ns rest vals ⊢ ⌜ns.length + rest.length = 4096⌝ ∗
      ptsN (gNames + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 ns[i] ∗ □ gName ns[i] ∗
      (ptsN (gNames + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 ns[i] -∗ globalsAt ns rest vals) := by
  have h' : i < (ns ++ rest.map fun _ => 0).length := by simp; omega
  have e := args_elem (dq := .own 1) (p := rwPerm) (ns ++ rest.map fun _ => 0) i gNames h'
  rw [List.getElem_append_left h] at e
  unfold globalsAt
  iintro ⟨%hl, Hc, Hn, Hv, #Hns, #Hvs, HPo⟩
  ihave ⟨Hp, Hcl⟩ := e $$ Hn
  ihave #Hg := BigSepL.bigSepL_lookup (Φ := fun _ a => gName a) (List.getElem?_eq_getElem h) $$ Hns
  isplitl []; · ipureintro; exact hl.1
  iframe Hp
  isplitr; · imodintro; iexact Hg
  iintro Hp
  ihave Hn := Hcl $$ Hp
  isplitl []; · ipureintro; exact hl
  iframe Hc Hn Hv HPo
  isplit <;> imodintro <;> iassumption

theorem gi_reslot {sp : Addr} {w0 : BitVec 64} :
    ⊢ slots (sp - 1616) 196 -∗ bytesAt (sp - 48) rwPerm (qword w0) -∗ slots (sp - 48 + 8) 1 -∗
      slots (sp - 1616) 198 := by
  iintro Hs H0 H1
  ihave H0 := gi_slot $$ H0
  ihave Hs := slots_cat 196 1 (by bv_omega) $$ Hs H0
  iapply (slots_cat 197 1 (by bv_omega)) $$ Hs H1

/-- The search loop at `0x4052b9`, at name `i`. -/
abbrev giLoop (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' pm : Perm)
    (Gr : Vector (BitVec 64) 16) (ns rest vals : List (BitVec 64)) (i : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x4052b9#64 → (f .GPR)[4]! = sp - 40 →
    (f .GPR)[3]! = BitVec.ofNat 64 i → (f .GPR)[5]! = Gr[7]! →
    (f .GPR)[12]! = BitVec.ofNat 64 ns.length → (f .GPR)[13]! = BitVec.ofNat 64 ns.length →
    (f .GPR)[14]! = Gr[14]! → (f .GPR)[15]! = Gr[15]! →
    ⊢ codeAt 0x405290#64 giCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ □ gName Gr[7]! -∗ slots (sp - 1616) 198 -∗
      giSaved sp Gr -∗ globalsAt ns rest vals -∗ rtWorld -∗
      bytesQ sp dq' pm' (qword ra) -∗ giK E Φ sp ra dq' pm' Gr -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

set_option maxHeartbeats 8000000 in
theorem gi_iter {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm}
    {Gr : Vector (BitVec 64) 16} {ns rest vals : List (BitVec 64)} (hpr' : pm'.r = true)
    (hal : sp.toNat % 16 = 8) (hsl : 1616 ≤ sp.toNat) (i : Nat) (hi : i < ns.length)
    (hnext : i + 1 < ns.length → giLoop E Φ sp ra dq' pm' pm Gr ns rest vals (i + 1)) :
    giLoop E Φ sp ra dq' pm' pm Gr ns rest vals i := by
  intro f hcfg hrip h4 h3 h5 h12 h13 h14 h15
  iintro #Hc #HC #HΦ #Hn Hs HS HG HW Hra K
  ihave ⟨%hlen, Hp, #Hg, Hgcl⟩ := gi_read i hi $$ HG
  rw [ptsN_eq_bytes 8 (gNames + _), bytesOf_qword]
  generalize hF : f .GPR = F0 at *
  have hsh : ∀ c : BitVec 64, F0[3]! <<< 3#2 + c = c + BitVec.ofNat 64 (8 * i) := by
    intro c; rw [h3, gi_shl3 _ (by omega), BitVec.add_comm]
  xstep Hc with Hp (v := ns[i])
  all_goals unless_iris (try (rw [hsh]; rw [← gNames_x86]))
  all_goals unless_iris (try (exact hdat.load8 hfit))
  all_goals unless_iris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  all_goals unless_iris (try (simpa using (huser 0 (by simp [qword])).canonical))
  ihave HG := Hgcl $$ Hp
  xstep Hc
  ihave ⟨Hs, Hs2⟩ := (slots_split (a := sp - 1616) (b := sp - 48) 196 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hs3⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 (sp - 48) w0]
  have hs48 : (f .GPR)[4]! - 8 = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4052c9#64 := ⟨_, rfl⟩
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals unless_iris (try (rw [hs48]))
  all_goals unless_iris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs48]
  have h7c : (f .GPR)[7]! = ns[i] := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6c : (f .GPR)[6]! = Gr[7]! := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h5]
  have hk : ∀ j ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[j]! = F0[j]! := by
    intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
    rw [hgpr, e1]
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  unfold gName cstrQ
  icases Hn with ⟨%pn, %sn, %hpn, %h0n, #Hsn⟩
  icases Hg with ⟨%pg, %sg, %hpg, %h0g, #Hsg⟩
  have M := strcmp_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (dqa := .discard) (dqb := .discard) (sa := sg) (sb := sn) hcfg hrip h0g h0n hpg hpn rfl
  rw [h4c, h7c, h6c] at M
  iapply M $$ [] Hsg Hsn H0
  · unfold rtCtx; icases HC with ⟨-, #Ht, -⟩; iexact Ht
  iintro %f2 %⟨hcfg2, hrip2, r0, r1, r2, hgpr2, -⟩ - - H0
  have h42 : (f2 .GPR)[4]! = sp - 40 := by
    rw [hgpr2]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  have hk2 : ∀ j ∈ [3, 5, 12, 13, 14, 15], (f2 .GPR)[j]! = F0[j]! := by
    intro j hj
    rw [hgpr2, ← hk j hj]
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  subst hra1
  clear M hk h4c h7c h6c hs48 hgpr e1 hrip hG1
  generalize hF2 : f2 .GPR = F2 at *
  have g3 : F2[3]! = BitVec.ofNat 64 i := (hk2 3 (by decide)).trans h3
  have g5 : F2[5]! = Gr[7]! := (hk2 5 (by decide)).trans h5
  have g12 : F2[12]! = BitVec.ofNat 64 ns.length := (hk2 12 (by decide)).trans h12
  have g13 : F2[13]! = BitVec.ofNat 64 ns.length := (hk2 13 (by decide)).trans h13
  have g14 : F2[14]! = Gr[14]! := (hk2 14 (by decide)).trans h14
  have g15 : F2[15]! = Gr[15]! := (hk2 15 (by decide)).trans h15
  clear hk2 h3 h5 h12 h13 h14 h15 h4 hgpr2
  ihave Hs := gi_reslot $$ Hs H0 Hs3
  xstep Hc
  xstep Hc
  split at hrip
  · xstep Hc
    xstep Hc
    xstep Hc
    have e3 : (f2 .GPR)[3]! = BitVec.ofNat 64 (i + 1) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g3]
      rw [BitVec.ofNat_add]
    have ek : ∀ j ∈ [4, 5, 12, 13, 14, 15], (f2 .GPR)[j]! = F2[j]! := by
      intro j hj
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
      rw [hgpr]
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [g3, g12, ← BitVec.ofNat_add] at hrip
    by_cases hl : i + 1 = ns.length
    · rw [hl] at hrip
      rw [if_pos (by simp)] at hrip
      iapply gi_miss hpr' hal hsl hcfg hrip ((ek 4 (by decide)).trans h42) ((ek 5 (by decide)).trans g5)
        ((ek 12 (by decide)).trans g12) ((ek 13 (by decide)).trans g13)
        ((ek 14 (by decide)).trans g14) ((ek 15 (by decide)).trans g15)
        $$ Hc HC HΦ [] Hs HS HG HW Hra K
      unfold gName cstrQ
      iexists pn, sn
      isplitr; · ipureintro; exact hpn
      isplitr; · ipureintro; exact h0n
      iexact Hsn
    · have hne : (BitVec.ofNat 64 (i + 1) - BitVec.ofNat 64 ns.length == 0) = false := by
        rw [beq_eq_false_iff_ne]; intro h; apply hl
        have := congrArg BitVec.toNat h
        simp [BitVec.toNat_sub] at this; omega
      rw [hne, if_neg (by decide)] at hrip
      iapply hnext (by omega) f2 hcfg hrip ((ek 4 (by decide)).trans h42) e3 ((ek 5 (by decide)).trans g5)
        ((ek 12 (by decide)).trans g12) ((ek 13 (by decide)).trans g13)
        ((ek 14 (by decide)).trans g14) ((ek 15 (by decide)).trans g15)
        $$ Hc HC HΦ [] Hs HS HG HW Hra K
      unfold gName cstrQ
      iexists pn, sn
      isplitr; · ipureintro; exact hpn
      isplitr; · ipureintro; exact h0n
      iexact Hsn
  · xstep Hc
    xstep Hc
    xstep Hc
    simp (disch := decide) only [gpr32, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hgpr
    have e4 : (f2 .GPR)[4]! = sp - 32 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h42]
      bv_omega
    have e14 : (f2 .GPR)[14]! = Gr[14]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g14]
    have e15 : (f2 .GPR)[15]! = Gr[15]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g15]
    have e0 : (f2 .GPR)[0]! = BitVec.ofNat 64 i := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp; omega
    iapply gi_exit hpr' hcfg (.inl hrip) e4 e14 e15 e0 (by omega) $$ Hc Hs HS [HG] HW Hra K
    unfold globalsInv; iexists ns, rest, vals; iexact HG

theorem gi_loop {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm}
    {Gr : Vector (BitVec 64) 16} {ns rest vals : List (BitVec 64)} (hpr' : pm'.r = true)
    (hal : sp.toNat % 16 = 8) (hsl : 1616 ≤ sp.toNat) :
    ∀ k i, i + k + 1 = ns.length → giLoop E Φ sp ra dq' pm' pm Gr ns rest vals i := by
  intro k
  induction k with
  | zero => intro i hi; exact gi_iter hpr' hal hsl i (by omega) fun h => absurd h (by omega)
  | succ k ih => intro i hi; exact gi_iter hpr' hal hsl i (by omega) fun _ => ih (i + 1) (by omega)

theorem gi_inv_open : globalsInv ⊢ ∃ ns rest vals, globalsAt ns rest vals := by
  unfold globalsInv; exact .rfl

theorem gi_cnt {ns rest vals : List (BitVec 64)} :
    globalsAt ns rest vals ⊢ ⌜ns.length + rest.length = 4096 ∧ vals.length = 4096⌝ ∗
      ptsN gCount (.own 1) rwPerm 4 (BitVec.ofNat 32 ns.length) ∗
      (ptsN gCount (.own 1) rwPerm 4 (BitVec.ofNat 32 ns.length) -∗ globalsAt ns rest vals) := by
  unfold globalsAt
  iintro ⟨%hl, Hc, H⟩
  isplitr; · ipureintro; exact hl
  iframe Hc
  iintro Hc
  isplitr; · ipureintro; exact hl
  iframe

set_option hygiene false in
macro "gfact" : tactic => `(tactic| (
  rw [hgpr]
  simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]
  try first | rfl | decide | bv_omega))

set_option maxHeartbeats 8000000 in
spec_holds global_index_spec := by
  replace hrip : f .RIP = 0x405290#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #HC #HΦ #Hn Hs HG HW Hra K
  unfold rtCtx
  icases HC with ⟨%hpm, #Ht, #Hro, #Hdb⟩
  ihave #Hc := gi_code $$ Ht
  ihave ⟨Hs, Hs2⟩ := (slots_split (a := sp - 1616) (b := sp - 32) 198 4 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hs2⟩ := slots_succ.1 $$ Hs2
  ihave ⟨⟨%w1, H1⟩, Hs2⟩ := slots_succ.1 $$ Hs2
  ihave ⟨⟨%w2, H2⟩, Hs2⟩ := slots_succ.1 $$ Hs2
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 (sp - 32) w0, show sp - 32 + 8 = sp - 24 by bv_omega, ptsN_eq_bytes 8 (sp - 24) w1,
    show sp - 24 + 8 = sp - 16 by bv_omega, ptsN_eq_bytes 8 (sp - 16) w2,
    show sp - 16 + 8 = sp - 8 by bv_omega, ptsN_eq_bytes 8 (sp - 8) w3]
  obtain ⟨b13, hb13⟩ : ∃ v : BitVec 64, v = Gr[13]! := ⟨_, rfl⟩
  have hs8 : Gr[4]! - 8 = sp - 8 := by rw [hsp]
  xstep Hc with H3 writes (bytesOf 8 b13)
  all_goals try (rw [hs8])
  all_goals try (subst hb13; mside)
  rw [bytesOf_qword b13]
  obtain ⟨b12, hb12⟩ : ∃ v : BitVec 64, v = Gr[12]! := ⟨_, rfl⟩
  xstep Hc with H2 writes (bytesOf 8 b12)
  all_goals try (rw [show Gr[4]! - 8 - 8 = sp - 16 by rw [hsp]; bv_omega])
  all_goals try (subst hb12; mside)
  rw [bytesOf_qword b12]
  obtain ⟨b5, hb5⟩ : ∃ v : BitVec 64, v = Gr[5]! := ⟨_, rfl⟩
  xstep Hc with H1 writes (bytesOf 8 b5)
  all_goals try (rw [show Gr[4]! - 8 - 8 - 8 = sp - 24 by rw [hsp]; bv_omega])
  all_goals try (subst hb5; mside)
  rw [bytesOf_qword b5]
  xstep Hc
  obtain ⟨b3, hb3⟩ : ∃ v : BitVec 64, v = Gr[3]! := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 b3)
  all_goals try (rw [show Gr[4]! - 8 - 8 - 8 - 8 = sp - 32 by rw [hsp]; bv_omega])
  all_goals try (subst hb3; mside)
  rw [bytesOf_qword b3]
  xstep Hc
  xstep Hc
  ihave ⟨%ns, %rest, %vals, HG⟩ := gi_inv_open $$ HG
  ihave ⟨%hlen, Hcnt, HG⟩ := gi_cnt $$ HG
  rw [ptsN_eq_bytes 4 gCount]
  xstep Hc with Hcnt (v := BitVec.ofNat 32 ns.length)
  · rw [gCount_x86] at hdat hfit
    have := hdat.load hfit (n := 4) (off := 0) (by simp [bytesOf])
    simp only [Nat.zero_add] at this
    rw [leBytes_bytesOf4'] at this
    simpa using this
  · rw [gCount_x86] at hdat hfit
    simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])
  xstep Hc
  xstep Hc
  xstep Hc
  simp (disch := decide) only [gpr32, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hrip hgpr
  have hN : ns.length ≤ 4096 := by omega
  have e4 : (f .GPR)[4]! = sp - 40 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_omega
  have e3 : (f .GPR)[3]! = BitVec.ofNat 64 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hm : (BitVec.ofNat 32 ns.length).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; try omega
  have hx : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 ns.length)) = BitVec.ofNat 32 ns.length := by
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have e5 : (f .GPR)[5]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have e12 : (f .GPR)[12]! = BitVec.ofNat 64 ns.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hx, BitVec.signExtend_eq_setWidth_of_msb_false hm]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have e13 : (f .GPR)[13]! = BitVec.ofNat 64 ns.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have e14 : (f .GPR)[14]! = Gr[14]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have e15 : (f .GPR)[15]! = Gr[15]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hgpr
  subst hb13 hb12 hb5 hb3
  ihave HG := HG $$ Hcnt
  have hal' : sp.toNat % 16 = 8 := hal
  have hsl' : 1616 ≤ sp.toNat := hsl
  ihave #HC : □ rtCtx pm $$ []
  · imodintro; unfold rtCtx; isplitr
    · ipureintro; exact hpm
    isplit
    · iexact Ht
    · isplit
      · iexact Hro
      · iexact Hdb
  have hne : ns.length ≠ 0 → (BitVec.ofNat 32 ns.length == 0) = false := by
    intro h0; rw [beq_eq_false_iff_ne]; intro h; apply h0
    have := congrArg BitVec.toNat h; simp at this; omega
  rw [hx] at hrip
  by_cases h0 : ns.length = 0
  · rw [if_neg (by rw [h0]; decide)] at hrip
    xstep Hc
    rw [← hgpr] at e4 e5 e12 e13 e14 e15
    iapply gi_add hpr' hcfg hrip e4 e5 e12 e13 e14 e15 (by omega) $$ Hc Hn Hs [H0 H1 H2 H3] HG HW Hra K
    unfold giSaved
    iframe
  · rw [if_pos (by rw [hne h0, hm]; decide)] at hrip
    iapply gi_loop hpr' hal' hsl' (ns.length - 1) 0 (by omega) f hcfg hrip e4 e3 e5 e12 e13 e14 e15
      $$ Hc HC HΦ Hn Hs [H0 H1 H2 H3] HG HW Hra K
    unfold giSaved
    iframe
end heap
end SafeJIT.X86.Sep
