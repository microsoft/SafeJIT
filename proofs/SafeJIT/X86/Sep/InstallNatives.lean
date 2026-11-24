import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Globals
import SafeJIT.X86.Sep.Intf.Runtime

set_option linter.unusedSectionVars false
/-! `install_natives` in separation logic. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- `install_natives` (`0x4083b0`). -/
def inCode : List Byte :=
  [0x41, 0x54, 0x49, 0xbc, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xfc, 0xff, 0x55, 0xbd, 0x80, 0x94,
   0x41, 0x00, 0x53, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0xbf, 0x18, 0x00, 0x00, 0x00, 0xe8, 0x7e, 0x1a,
   0x00, 0x00, 0x48, 0x89, 0xc3, 0x48, 0x85, 0xc0, 0x74, 0x3a, 0x48, 0x8b, 0x7d, 0x00, 0xc7, 0x00,
   0x03, 0x00, 0x00, 0x00, 0x48, 0x83, 0xc5, 0x10, 0x48, 0x89, 0x78, 0x08, 0x48, 0x8b, 0x45, 0xf8,
   0x48, 0x89, 0x43, 0x10, 0x4c, 0x09, 0xe3, 0xe8, 0x94, 0xce, 0xff, 0xff, 0x48, 0x98, 0x48, 0x89,
   0x1c, 0xc5, 0x20, 0x53, 0x43, 0x00, 0x48, 0x81, 0xfd, 0xe0, 0x94, 0x41, 0x00, 0x75, 0xb9, 0x5b,
   0x5d, 0x41, 0x5c, 0xc3, 0xbf, 0xec, 0x83, 0x41, 0x00, 0xba, 0x0e, 0x00, 0x00, 0x00, 0xbe, 0x01,
   0x00, 0x00, 0x00, 0x48, 0x8b, 0x0d, 0x56, 0x9d, 0x01, 0x00, 0xe8, 0x51, 0x24, 0x00, 0x00, 0xbf,
   0x01, 0x00, 0x00, 0x00, 0xe8, 0xf7, 0x33, 0x00, 0x00]

variable [G : EngineGS]

theorem in_code : textCode ⊢ codeAt 0x4083b0#64 inCode := textCode_code (by decide +kernel)

/-- The names of the natives in the table `natives.0` at `0x419480`. -/
def inNames : List Addr := [0x4184d0#64, 0x4184d6#64, 0x4184db#64, 0x4184e1#64, 0x4184e7#64, 0x4184ec#64]
def inStrs : List (List Byte) := [sb "print", sb "sqrt", sb "floor", sb "Array", sb "push", sb "clock"]

set_option maxRecDepth 100000 in
theorem in_tbl_name : ∀ j < 6,
    RoHas (0x419480#64 + BitVec.ofNat 64 (16 * j)) (qword (inNames.getD j 0)) := by decide +kernel
set_option maxRecDepth 100000 in
theorem in_tbl_fn : ∀ j < 6,
    RoHas (0x419480#64 + BitVec.ofNat 64 (16 * j) + 8#64) (qword (nativeFns.getD j 0)) := by decide +kernel
set_option maxRecDepth 100000 in
theorem in_tbl_str : ∀ j < 6, RoHas (inNames.getD j 0) (inStrs.getD j [] ++ [0]) := by decide +kernel
set_option maxRecDepth 100000 in
theorem in_strs_ok : ∀ j < 6, 0 ∉ inStrs.getD j [] ∧ (inStrs.getD j []).length < 2 ^ 32 ∧
    inNames.getD j 0 ≠ 0 := by decide
theorem in_fn_mem (j : Nat) (hj : j < 6) : nativeFns.getD j 0 ∈ nativeFns := by
  have h : j < nativeFns.length := by simp [nativeFns]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h

set_option maxRecDepth 100000 in
/-- Native `j`'s table entry and name. -/
theorem in_ent {pm : Perm} (j : Nat) (hj : j < 6) :
    rtCtx pm ⊢ bytesQ (0x419480#64 + BitVec.ofNat 64 (16 * j)) .discard pm (qword (inNames.getD j 0)) ∗
      bytesQ (0x419480#64 + BitVec.ofNat 64 (16 * j) + 8#64) .discard pm (qword (nativeFns.getD j 0)) ∗
      cstrQ (inNames.getD j 0) .discard pm (inStrs.getD j []) := by
  have L1 := (rtCtx_ro (pm := pm)).trans (roImg_bytes (in_tbl_name j hj))
  have L2 := (rtCtx_ro (pm := pm)).trans (roImg_bytes (in_tbl_fn j hj))
  have L3 := (rtCtx_ro (pm := pm)).trans (roImg_bytes (in_tbl_str j hj))
  iintro #HC
  ihave H1 := L1 $$ HC
  ihave H2 := L2 $$ HC
  ihave H3 := L3 $$ HC
  iframe H1 H2
  unfold cstrQ
  isplitr
  · ipureintro; exact (in_strs_ok j hj).1
  · iexact H3

theorem in_blk {p : Addr} :
    bytesAt p rwPerm (List.replicate 24 0) ⊢
      ptsN p (.own 1) rwPerm 4 0 ∗ anyBytes (p + 4#64) 4 ∗
      ptsN (p + 8#64) (.own 1) rwPerm 8 0 ∗ ptsN (p + 16#64) (.own 1) rwPerm 8 0 := by
  have hr : List.replicate 24 (0 : Byte) =
      bytesOf 4 0 ++ (List.replicate 4 0 ++ (bytesOf 8 0 ++ bytesOf 8 0)) := rfl
  rw [hr]
  refine (bytesQ_append _ _ _).1.trans (sep_mono ?_ ?_)
  · rw [ptsN_eq_bytes]
  refine (bytesQ_append _ _ _).1.trans (sep_mono ?_ ?_)
  · simp only [bytesOf_length, BitVec.ofNat_eq_ofNat]
    unfold anyBytes; iintro H; iexists _; iframe; ipureintro; rfl
  refine (bytesQ_append _ _ _).1.trans (sep_mono ?_ ?_)
  · rw [ptsN_eq_bytes]; simp only [bytesOf_length, List.length_replicate]
    rw [show p + 4#64 + BitVec.ofNat 64 4 = p + 8#64 by bv_omega]
  · rw [ptsN_eq_bytes]; simp only [bytesOf_length, List.length_replicate]
    rw [show p + 4#64 + BitVec.ofNat 64 4 + BitVec.ofNat 64 8 = p + 16#64 by bv_omega]

theorem in_si_eq {m : AMem} {ns obs nt} :
    stateInterp (GF := EngineS) m ns obs nt = memInterp m := rfl

/-- Owning bytes at `a` shows `a` is a user address. -/
theorem in_bytes_user {E : CoPset} {f : Regs} {Φ : Byte → IP} {a : Addr} {dq : DFrac} {p : Perm}
    {bs : List Byte} (hbs : 0 < bs.length) :
    ⊢ bytesQ a dq p bs -∗ (⌜UserAddr a⌝ -∗ bytesQ a dq p bs -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro Hb H
  rw [wp_unfold.to_eq]
  simp only [wp.pre, ToVal.toVal, in_si_eq]
  iintro %σ %ns %obs %obs' %nt Hσ
  unfold memInterp
  icases Hσ with ⟨%h, Hauth, %hok, Hos⟩
  ihave %hh := bytesQ_lookup bs a $$ Hauth Hb
  have hu : UserAddr a := by simpa using hok.user _ _ (hh 0 hbs)
  ispecialize H $$ %hu Hb %σ %ns %obs %obs' %nt
  iapply H
  iexists h
  iframe Hauth Hos
  ipureintro; exact hok

set_option hygiene false in
/-- `fwrite("out of memory\n", 1, 14, stderr); exit(1)` from the `stderr` load on
(copied from `Sep/Runtime.lean`'s `oomtail`). -/
macro "inoomtail " r1:term:max r2:term:max : tactic => `(tactic| (
  xstep Hc with Hpe (v := pe)
  all_goals try mside
  have hs16 : (f .GPR)[4]! - 8 = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = $r1 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs16])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs16]
  have h1c : (f .GPR)[1]! = pe := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h7c : (f .GPR)[7]! = &"out of memory\n"#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  have hlen : oomMsg.length = (f .GPR)[6]!.toNat * (f .GPR)[2]!.toNat := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h6, h2]; decide
  have M := fwrite_spec (E := E) (Φ := Φ) (os := os) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (bs := oomMsg) (fd := fe) (u := ue) (af := ae) (pos := qe) (dq := .discard) (p := pm)
    hcfg hrip rfl hout.2.1 hlen hpm
  rw [h4c, h1c, h7c, show sp - 16 - 112 = sp - 128 by bv_omega] at M
  iapply M $$ Ht Hs Hos HFe Hm H0
  iintro %f2 %⟨hcfg2, hrip2, h42, -⟩ ⟨%os', %pos', %hsame, Hs, Hos, HFe, -⟩ H0
  subst hra1
  clear M h4c h1c h7c hlen hs16 hgpr e1 hrip
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  ihave H0 := in_slot $$ H0
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ H0
  rw [ptsN_eq_bytes 8 (sp - 16) w1]
  have hs16 : (f2 .GPR)[4]! - 8 = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h42]; bv_omega
  have e2 := hgpr
  generalize hG3 : f2 .GPR = G3 at *
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = $r2 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra2)
  all_goals try (rw [hs16])
  all_goals try (subst hra2; mside)
  have h4c : (f2 .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs16]
  have h7c : (f2 .GPR)[7]!.setWidth 8 = 1 := by
    rw [hgpr, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    decide
  ihave ⟨-, Hs⟩ := (slots_split (a := sp - 128) (b := sp - 96) 4 10 (by bv_omega)).1 $$ Hs
  have X := libc_exit_spec (E := E) (Φ := Φ) (os := os') hcfg hrip
  rw [h4c, h7c, show sp - 16 - 80 = sp - 96 by bv_omega] at X
  ihave Hpe := (show bytesQ &stderr#64 .discard rwPerm (bytesOf 8 pe) ⊢ ptsN &stderr#64 .discard rwPerm 8 pe by
    rw [ptsN_eq_bytes]) $$ Hpe
  iapply X $$ Ht Hs Hos [Hpo Hpe HFo HFe] HΦ
  iexists po, pe, fo, uo, ao, fe, ue, ae, qo, pos'
  iframe Hpo Hpe HFo HFe
  ipureintro; exact ⟨hout.1.of_same hsame, hout.2.1.of_same hsame, hout.2.2⟩))

theorem in_slot {a : Addr} {w : BitVec 64} : bytesAt a rwPerm (qword w) ⊢ slots a 1 := by
  iintro H
  rw [← bytesOf_qword]
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

section oom
variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]

set_option maxHeartbeats 4000000 in
/-- `0x408414`: malloc failed; print "out of memory" and exit(1), with RSP 8 below `sp`. -/
theorem in_oom {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm} {sp : Addr}
    (hcfg : Cfg f) (hrip : f .RIP = 0x408414#64) (h40 : (f .GPR)[4]! = sp - 8) (hpm : pm.r = true) :
    ⊢ codeAt 0x4083b0#64 inCode -∗ textCode -∗ □ rtRo pm -∗ slots (sp - 128) 16 -∗ osIs os -∗
      stdStreams os -∗ Φ 1 -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG0 : f .GPR = G0 at *
  iintro #Hc #Ht #HR Hs Hos ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, #Hpe, HFo, HFe, %hout⟩ HΦ
  icases HR with ⟨#Hm, -⟩
  ihave ⟨Hs, Hs2⟩ := (slots_split (a := sp - 128) (b := sp - 16) 14 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 &stderr#64, ptsN_eq_bytes 8 (sp - 16) w0]
  xstep Hc
  xstep Hc
  xstep Hc
  have h7 : (f .GPR)[7]! = 0x4183ec#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h2 : (f .GPR)[2]! = 14#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6 : (f .GPR)[6]! = 1#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h4 : (f .GPR)[4]! = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h40]
  clear hgpr
  generalize hGr : f .GPR = Gr at *
  inoomtail 0x40842f#64 0x408439#64

end oom

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds global_index_spec.Stmt]
  [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]



/-- `install_natives`'s three spills: R12, RBP and RBX below the return address. -/
abbrev inSaved (sp : Addr) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(bytesAt (sp - 8) rwPerm (qword Gr[12]!) ∗ bytesAt (sp - 16) rwPerm (qword Gr[5]!) ∗
    bytesAt (sp - 24) rwPerm (qword Gr[3]!))

/-- `install_natives`'s continuation. -/
abbrev inK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) : IP :=
  retK E Φ sp ra dq' pm' Gr (fun _ => iprop(slots (sp - 1648) 206 ∗ globalsInv ∗ rtWorld))

set_option hygiene false in
/-- Pop a spill. -/
macro "ipop " H:ident v:term:max : tactic => `(tactic| (
  xstep Hc with $H (v := $v)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h4])
  all_goals try (rw [show sp - 24 + 8 + 8 + 8 = sp by bv_omega])
  all_goals try (rw [show sp - 24 + 8 + 8 = sp - 8 by bv_omega])
  all_goals try (rw [show sp - 24 + 8 = sp - 16 by bv_omega])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword]))
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))))

set_option maxHeartbeats 8000000 in
/-- `0x40840f`: restore the spills and return. -/
theorem in_exit {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {f : Regs} (hpr' : pm'.r = true) (hcfg : Cfg f)
    (hrip : f .RIP = 0x40840f#64) (h4 : (f .GPR)[4]! = sp - 24)
    (h13 : (f .GPR)[13]! = Gr[13]!) (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x4083b0#64 inCode -∗ slots (sp - 1648) 203 -∗ inSaved sp Gr -∗ globalsInv -∗ rtWorld -∗
      bytesQ sp dq' pm' (qword ra) -∗ inK E Φ sp ra dq' pm' Gr -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs ⟨H2, H1, H0⟩ HG HW Hra K
  have e13 := h13
  have e14 := h14
  have e15 := h15
  generalize hF : f .GPR = F0 at *
  ipop H0 Gr[3]!
  ipop H1 Gr[5]!
  ipop H2 Gr[12]!
  ipop Hra ra
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]
      bv_omega
    · intro j hj
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
      rw [hgpr]
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e13, e14, e15]
  iapply K $$ %f %hret [Hs H0 H1 H2 HG HW] Hra
  dsimp only
  iframe HG HW
  ihave H0 := in_slot $$ H0
  ihave H1 := in_slot $$ H1
  ihave H2 := in_slot $$ H2
  ihave Hs := slots_cat 203 1 (by bv_omega) $$ Hs H0
  ihave Hs := slots_cat 204 1 (by bv_omega) $$ Hs H1
  iapply (slots_cat 205 1 (by bv_omega)) $$ Hs H2

/-- The loop head `0x4083c8` for native `j`. -/
abbrev inLoop (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' pm : Perm)
    (Gr : Vector (BitVec 64) 16) (j : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x4083c8#64 → (f .GPR)[4]! = sp - 24 →
    (f .GPR)[5]! = 0x419480#64 + BitVec.ofNat 64 (16 * j) → (f .GPR)[12]! = objTag →
    (f .GPR)[13]! = Gr[13]! → (f .GPR)[14]! = Gr[14]! → (f .GPR)[15]! = Gr[15]! →
    ⊢ codeAt 0x4083b0#64 inCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 1648) 203 -∗ inSaved sp Gr -∗
      globalsInv -∗ rtWorld -∗ bytesQ sp dq' pm' (qword ra) -∗ inK E Φ sp ra dq' pm' Gr -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

theorem in_shl3 (n : Nat) (h : n < 2 ^ 32) : BitVec.ofNat 64 n <<< 3#2 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  try rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem in_sx (i : Nat) (hi : i < 4096) :
    BitVec.signExtend 64 (BitVec.ofNat 32 i) = BitVec.ofNat 64 i := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by rw [BitVec.msb_eq_decide]; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem in_sh (i : Nat) (hi : i < 4096) :
    BitVec.signExtend 64 (BitVec.ofNat 32 i) <<< 3#2 + 4412192#64 = gVals + BitVec.ofNat 64 (8 * i) := by
  rw [in_sx i hi, in_shl3 i (by omega), BitVec.add_comm, gVals_x86]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem in_tail {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm}
    {Gr : Vector (BitVec 64) 16} (hpr' : pm'.r = true)
    (hal : sp.toNat % 16 = 8) (hsl : 1648 ≤ sp.toNat) (j : Nat) (hj : j < 6)
    (hnext : j + 1 < 6 → inLoop E Φ sp ra dq' pm' pm Gr (j + 1)) {v : Addr}
    (f2 : Regs) (hcfg : Cfg f2) (hrip : f2 .RIP = 0x4083f7#64) (e4 : (f2 .GPR)[4]! = sp - 24)
    (e3 : (f2 .GPR)[3]! = v ||| objTag)
    (e5 : (f2 .GPR)[5]! = 0x419480#64 + BitVec.ofNat 64 (16 * (j + 1)))
    (e7 : (f2 .GPR)[7]! = inNames.getD j 0) (e12 : (f2 .GPR)[12]! = objTag)
    (e13 : (f2 .GPR)[13]! = Gr[13]!) (e14 : (f2 .GPR)[14]! = Gr[14]!) (e15 : (f2 .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x4083b0#64 inCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ □ objAt v .nat -∗
      □ cstrQ (inNames.getD j 0) .discard pm (inStrs.getD j []) -∗
      slots (sp - 1648) 202 -∗ slots (sp - 32) 1 -∗ inSaved sp Gr -∗
      globalsInv -∗ rtWorld -∗ bytesQ sp dq' pm' (qword ra) -∗ inK E Φ sp ra dq' pm' Gr -∗
      WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Ho #Hstr Hs H0 HS HG HW Hra K
  ihave %hpm := rtCtx_pm $$ HC
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ H0
  rw [ptsN_eq_bytes 8 (sp - 32) w1]
  have hs32 : (f2 .GPR)[4]! - 8 = sp - 32 := by rw [e4]; bv_omega
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x4083fc#64 := ⟨_, rfl⟩
  generalize hG3 : f2 .GPR = G3 at *
  xstep Hc with H0 writes (bytesOf 8 ra2)
  all_goals unless_iris (try (rw [hs32]))
  all_goals unless_iris (try (subst hra2; mside))
  rw [bytesOf_qword ra2]
  have h4c : (f2 .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
  have h7c : (f2 .GPR)[7]! = inNames.getD j 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e7]
  have hk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G3[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := global_index_spec (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    hcfg hrip rfl (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega)
  rw [h4c, h7c, show sp - 32 - 1616 = sp - 1648 by bv_omega] at M
  iapply M $$ HC HΦ [] Hs HG HW H0
  · imodintro; unfold gName; iexists pm, inStrs.getD j []
    isplitr; · ipureintro; exact hpm
    iexact Hstr
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨%i, %⟨hi0, hi⟩, Hs, HG, HW⟩ H0
  subst hra2
  have g : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G3[i]! := fun i hi => (hk3 i hi).trans (hk i hi)
  clear hk3 hk M hgpr hrip h4c h7c hs32
  generalize hF3 : f3 .GPR = F3 at *
  have g3 : F3[3]! = v ||| objTag := (g 3 (by decide)).trans e3
  have g5 : F3[5]! = 0x419480#64 + BitVec.ofNat 64 (16 * (j + 1)) := (g 5 (by decide)).trans e5
  have g12 : F3[12]! = objTag := (g 12 (by decide)).trans e12
  have g13 : F3[13]! = Gr[13]! := (g 13 (by decide)).trans e13
  have g14 : F3[14]! = Gr[14]! := (g 14 (by decide)).trans e14
  have g15 : F3[15]! = Gr[15]! := (g 15 (by decide)).trans e15
  clear g e3 e5 e12 e13 e14 e15 e7
  ihave H0 := in_slot $$ H0
  ihave ⟨%w2, Hg, HGc⟩ := globalsInv_set i hi $$ HG
  rw [ptsN_eq_bytes 8 (gVals + _)]
  have hg0 : gpr32 f3 0 = BitVec.ofNat 32 i := by
    simp only [gpr32, hF3, hi0]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have hsh := in_sh i hi
  xstep Hc
  xstep Hc with Hg writes (bytesOf 8 (v ||| objTag))
  all_goals unless_iris (try (simp only [hg0, hsh, g3] at hdat hfit huser ⊢))
  all_goals unless_iris (try mside)
  ihave Hg := ptsN_of_bytes $$ Hg
  ihave HG := HGc $$ %(v ||| objTag) [] Hg
  · imodintro; rw [BitVec.or_comm]; iapply objAt_valOk; iexact Ho
  xstep Hc
  xstep Hc
  ihave Hs := slots_cat 202 1 (by bv_omega) $$ Hs H0
  have ek : ∀ k, k ≠ 0 → (f3 .GPR)[k]! = F3[k]! := fun k hk => by
    rw [hgpr]; exact vector_set!_getElem!_ne _ _ _ _ (Ne.symm hk)
  have e4 : (f3 .GPR)[4]! = sp - 24 := by rw [ek 4 (by decide), h43]; bv_omega
  rw [g5] at hrip
  by_cases hjn : j + 1 < 6
  · have hb : BitVec.ofBool (4297856#64 + BitVec.ofNat 64 (16 * (j + 1)) - 4297952#64 == 0) = 0#1 := by
      obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      all_goals decide
    rw [if_pos hb] at hrip
    iapply hnext hjn f3 hcfg hrip e4 ((ek 5 (by decide)).trans g5)
      ((ek 12 (by decide)).trans g12) ((ek 13 (by decide)).trans g13)
      ((ek 14 (by decide)).trans g14) ((ek 15 (by decide)).trans g15)
      $$ Hc HC HΦ Hs HS HG HW Hra K
  · have hj5 : j = 5 := by omega
    subst hj5
    rw [if_neg (by decide)] at hrip
    iapply in_exit hpr' hcfg hrip e4 ((ek 13 (by decide)).trans g13)
      ((ek 14 (by decide)).trans g14) ((ek 15 (by decide)).trans g15)
      $$ Hc Hs HS HG HW Hra K

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem in_iter {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm}
    {Gr : Vector (BitVec 64) 16} (hpr' : pm'.r = true)
    (hal : sp.toNat % 16 = 8) (hsl : 1648 ≤ sp.toNat) (j : Nat) (hj : j < 6)
    (hnext : j + 1 < 6 → inLoop E Φ sp ra dq' pm' pm Gr (j + 1)) :
    inLoop E Φ sp ra dq' pm' pm Gr j := by
  intro f hcfg hrip h4 h5 h12 h13 h14 h15
  iintro #Hc #HC #HΦ Hs HS HG HW Hra K
  ihave #Ht := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  unfold rtWorld
  icases HW with ⟨%os, Hos, HSt, He, HA, HH, Hb, Hd, Hsd⟩
  ihave ⟨Hs, Hs2⟩ := (slots_split (a := sp - 1648) (b := sp - 64) 198 5 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs4, Hs2⟩ := (slots_split (a := sp - 64) (b := sp - 32) 4 1 (by bv_omega)).1 $$ Hs2
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  generalize hF : f .GPR = F0 at *
  xstep Hc
  have hs32 : (f .GPR)[4]! - 8 = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4083d2#64 := ⟨_, rfl⟩
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals unless_iris (try (rw [hs32]))
  all_goals unless_iris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
  have h7c : (f .GPR)[7]!.toNat = 24 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try rfl
  have hk : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[i]! = F0[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := malloc_spec (E := E) (Φ := Φ) (os := os) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    hcfg hrip rfl
  rw [h4c, h7c, show sp - 32 - 32 = sp - 64 by bv_omega] at M
  iapply M $$ Ht HA Hos He Hs4 H0
  iintro %f2 %v %⟨hcfg2, hrip2, h02, h42, hk2⟩ Hv HA Hs4 Hos He H0
  subst hra1
  have g : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f2 .GPR)[i]! = F0[i]! := fun i hi => (hk2 i hi).trans (hk i hi)
  clear hk2 hk hgpr e1 hrip M h4c h7c hs32 hG1
  generalize hF2 : f2 .GPR = F2 at *
  have g5 : F2[5]! = 0x419480#64 + BitVec.ofNat 64 (16 * j) := (g 5 (by decide)).trans h5
  have g12 : F2[12]! = objTag := (g 12 (by decide)).trans h12
  have g13 : F2[13]! = Gr[13]! := (g 13 (by decide)).trans h13
  have g14 : F2[14]! = Gr[14]! := (g 14 (by decide)).trans h14
  have g15 : F2[15]! = Gr[15]! := (g 15 (by decide)).trans h15
  clear g h5 h12 h13 h14 h15 h4
  ihave H0 := in_slot $$ H0
  xstep Hc
  xstep Hc
  xstep Hc
  rw [h02] at hrip hgpr
  rw [show sp - 32 - 32 = sp - 64 by bv_omega]
  by_cases hv : v = 0
  · subst hv
    rw [if_pos (by decide)] at hrip
    ihave ⟨Hs, Hs10⟩ := (slots_split (a := sp - 1648) (b := sp - 144) 188 10 (by bv_omega)).1 $$ Hs
    ihave Hx := slots_cat 10 4 (by bv_omega) $$ Hs10 Hs4
    ihave Hx := slots_cat 14 1 (by bv_omega) $$ Hx H0
    icases HS with ⟨-, -, H3⟩
    ihave H3 := in_slot $$ H3
    ihave Hx := slots_cat 15 1 (by bv_omega) $$ Hx H3
    have hR := rtCtx_rt (pm := pm)
    ihave #HR := hR $$ HC
    iapply (in_oom (sp := sp - 16) hcfg hrip (by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h42]; bv_omega) hpm) $$
      Hc Ht HR [Hx] Hos HSt HΦ
    rw [show sp - 16 - 128 = sp - 144 by bv_omega]; iexact Hx
  have hvb : (v == 0) = false := by simpa using hv
  rw [hvb, if_neg (by decide)] at hrip
  icases Hv with (%h0 | Hm)
  · exact absurd h0 hv
  ihave ⟨%hb, -, -, Hm⟩ := mblock_eq.1 $$ Hm
  ihave ⟨Ht4, -, Hn8, Hf16⟩ := in_blk $$ Hm
  ihave ⟨HT0, HT1, #Hstr⟩ := in_ent j hj $$ HC
  rw [ptsN_eq_bytes 4 v, ptsN_eq_bytes 8 (v + 8#64), ptsN_eq_bytes 8 (v + 16#64)]
  xstep Hc with HT0 (v := inNames.getD j 0)
  all_goals unless_iris (try (rw [g5, BitVec.add_zero]))
  all_goals unless_iris (try (exact hdat.load8 hfit))
  all_goals unless_iris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
  all_goals unless_iris (try (simpa using (huser 0 (by simp [qword])).canonical))
  xstep Hc with Ht4 writes (bytesOf 4 3#32)
  all_goals unless_iris (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, BitVec.add_zero, h02] at hdat hfit huser ⊢))
  all_goals unless_iris (try gside4)
  xstep Hc
  xstep Hc with Hn8 writes (bytesOf 8 (inNames.getD j 0))
  all_goals unless_iris (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h02] at hdat hfit huser ⊢))
  all_goals unless_iris (try mside)
  have ha8 : (4297856#64 : BitVec 64) + BitVec.ofNat 64 (16 * j) + 16#64 + 18446744073709551608#64 =
      0x419480#64 + BitVec.ofNat 64 (16 * j) + 8#64 := by bv_omega
  xstep Hc with HT1 (v := nativeFns.getD j 0)
  all_goals unless_iris (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h02, g5] at hdat hfit huser ⊢))
  all_goals unless_iris (try (rw [ha8]))
  all_goals unless_iris (try (exact hdat.load8 hfit))
  all_goals unless_iris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
  all_goals unless_iris (try (simpa using (huser 0 (by simp [qword])).canonical))
  xstep Hc with Hf16 writes (bytesOf 8 (nativeFns.getD j 0))
  all_goals unless_iris (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h02] at hdat hfit huser ⊢))
  all_goals unless_iris (try mside)
  xstep Hc
  iapply in_bytes_user (bs := bytesOf 4 3#32) (by simp [bytesOf]) $$ Ht4
  iintro %hu Ht4
  have hp : v.toNat % 16 = 0 ∧ 16 ≤ v.toNat ∧ v.toNat < 2 ^ 47 :=
    ⟨hb.1, hb.2.1, by simpa [UserAddr, SafeJIT.Proc.Sys.userTop] using hu⟩
  ihave Ht4 := ptsN_of_bytes $$ Ht4
  ihave Ht4 := (show ptsN v (.own 1) rwPerm 4 3#32 ⊢ ptsN v (.own 1) rwPerm 4 Kind.nat.code from .rfl) $$ Ht4
  ihave Hn8 := ptsN_of_bytes $$ Hn8
  ihave Hf16 := ptsN_of_bytes $$ Hf16
  imod ptsN_persist 8 _ _ _ $$ Hn8 with #Hn8
  imod ptsN_persist 8 _ _ _ $$ Hf16 with #Hf16
  obtain ⟨hs0, hsl32, hn0⟩ := in_strs_ok j hj
  imod heap_alloc_nat hp $$ HH Ht4 [] with ⟨HH, #Ho⟩
  · simp only [objRest]
    isplitl
    · unfold nameAt
      iexists inNames.getD j 0, pm, inStrs.getD j []
      isplitr; · ipureintro; exact ⟨hpm, hn0, hsl32⟩
      iframe Hn8 Hstr
    · iexists nativeFns.getD j 0; iframe Hf16; ipureintro; exact in_fn_mem j hj
  ihave HW : rtWorld $$ [Hos HSt He HA HH Hb Hd Hsd]
  · unfold rtWorld; iexists os; iframe
  ihave Hs := slots_cat 198 4 (by bv_omega) $$ Hs Hs4
  have e4 : (f2 .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h42]; bv_omega
  have e3 : (f2 .GPR)[3]! = v ||| objTag := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g12]
  have e5 : (f2 .GPR)[5]! = 0x419480#64 + BitVec.ofNat 64 (16 * (j + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g5]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have e12 : (f2 .GPR)[12]! = objTag := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g12]
  have e13 : (f2 .GPR)[13]! = Gr[13]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g13]
  have e14 : (f2 .GPR)[14]! = Gr[14]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g14]
  have e15 : (f2 .GPR)[15]! = Gr[15]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g15]
  have e7 : (f2 .GPR)[7]! = inNames.getD j 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  iapply in_tail hpr' hal hsl j hj hnext f2 hcfg hrip e4 e3 e5 e7 e12 e13 e14 e15 $$
    Hc HC HΦ Ho Hstr Hs H0 HS HG HW Hra K


theorem in_loop {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm}
    {Gr : Vector (BitVec 64) 16} (hpr' : pm'.r = true)
    (hal : sp.toNat % 16 = 8) (hsl : 1648 ≤ sp.toNat) :
    ∀ k j, j + k + 1 = 6 → inLoop E Φ sp ra dq' pm' pm Gr j := by
  intro k
  induction k with
  | zero => intro j hj; exact in_iter hpr' hal hsl j (by omega) fun h => absurd h (by omega)
  | succ k ih => intro j hj; exact in_iter hpr' hal hsl j (by omega) fun _ => ih (j + 1) (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
spec_holds install_natives_spec := by
  replace hrip : f .RIP = 0x4083b0#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #HC #HΦ Hs HG HW Hra K
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := in_code $$ Ht
  ihave ⟨Hs, Hs2⟩ := (slots_split (a := sp - 1648) (b := sp - 24) 203 3 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, Hs2⟩ := slots_succ.1 $$ Hs2
  ihave ⟨⟨%w2, H2⟩, Hs2⟩ := slots_succ.1 $$ Hs2
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 (sp - 24) w1, show sp - 24 + 8 = sp - 16 by bv_omega, ptsN_eq_bytes 8 (sp - 16) w2,
    show sp - 16 + 8 = sp - 8 by bv_omega, ptsN_eq_bytes 8 (sp - 8) w3]
  obtain ⟨b12, hb12⟩ : ∃ v : BitVec 64, v = Gr[12]! := ⟨_, rfl⟩
  have hs8 : Gr[4]! - 8 = sp - 8 := by rw [hsp]
  xstep Hc with H3 writes (bytesOf 8 b12)
  all_goals try (rw [hs8])
  all_goals try (subst hb12; mside)
  rw [bytesOf_qword b12]
  xstep Hc
  obtain ⟨b5, hb5⟩ : ∃ v : BitVec 64, v = Gr[5]! := ⟨_, rfl⟩
  xstep Hc with H2 writes (bytesOf 8 b5)
  all_goals try (rw [show Gr[4]! - 8 - 8 = sp - 16 by rw [hsp]; bv_omega])
  all_goals try (subst hb5; mside)
  rw [bytesOf_qword b5]
  xstep Hc
  obtain ⟨b3, hb3⟩ : ∃ v : BitVec 64, v = Gr[3]! := ⟨_, rfl⟩
  xstep Hc with H1 writes (bytesOf 8 b3)
  all_goals try (rw [show Gr[4]! - 8 - 8 - 8 = sp - 24 by rw [hsp]; bv_omega])
  all_goals try (subst hb3; mside)
  rw [bytesOf_qword b3]
  xstep Hc
  have e4 : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]
    bv_omega
  have e5 : (f .GPR)[5]! = 0x419480#64 + BitVec.ofNat 64 (16 * 0) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try rfl
  have e12 : (f .GPR)[12]! = objTag := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try rfl
  have e13 : (f .GPR)[13]! = Gr[13]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have e14 : (f .GPR)[14]! = Gr[14]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have e15 : (f .GPR)[15]! = Gr[15]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  subst hb12 hb5 hb3
  iapply in_loop hpr' hal hsl 5 0 rfl f hcfg hrip e4 e5 e12 e13 e14 e15 $$ Hc HC HΦ Hs [H1 H2 H3] HG HW Hra K
  isplitl [H3]; · iexact H3
  isplitl [H2]; · iexact H2
  iexact H1

end heap
end SafeJIT.X86.Sep
