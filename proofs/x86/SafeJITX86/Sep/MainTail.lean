/-
The tail of `main` (`0x401030`): from `vm_init` to the return, as on RV64
(`SafeJIT.Sep.MainTail`).
-/
import SafeJITX86.Sep.MainBase
import SafeJITX86.Sep.Intf.CompProg
import SafeJITX86.Sep.Intf.VmCall
import SafeJITX86.Sep.Intf.PropIndex

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]

/-- `main`'s five spills: R14, R13, R12, RBP and RBX below the return address. -/
abbrev mnSaved (S : Addr) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(bytesAt (S - 8) rwPerm (qword Gr[14]!) ∗ bytesAt (S - 16) rwPerm (qword Gr[13]!) ∗
    bytesAt (S - 24) rwPerm (qword Gr[12]!) ∗ bytesAt (S - 32) rwPerm (qword Gr[5]!) ∗
    bytesAt (S - 40) rwPerm (qword Gr[3]!))

/-- `main`'s return address and continuation. -/
abbrev mnK (E : CoPset) (Φ : Byte → IP) (S ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(bytesQ S dq' pm' (qword ra) ∗ retK E Φ S ra dq' pm' Gr (mainPost S))

theorem mn_hi {S : Addr} (k : Nat) (hk : k ≤ 5) (hsl : 8 * (mW + 6) ≤ S.toNat) :
    mnLo S + BitVec.ofNat 64 (8 * (mW + 1 + k)) = S - BitVec.ofNat 64 (40 - 8 * k) := by
  have h1 : 8 * (mW + 6) < 2 ^ 64 := by have := S.isLt; omega
  apply BitVec.eq_of_toNat_eq
  simp only [mnLo, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := 8 * (mW + 6)) (by omega), Nat.mod_eq_of_lt (a := 8 * (mW + 1 + k)) (by omega),
    Nat.mod_eq_of_lt (a := 40 - 8 * k) (by omega)]
  have := S.isLt
  omega

/-- Give back the stack: the free words, the callee's return-address slot and the spills. -/
theorem mn_restack {S : Addr} {Gr : Vector (BitVec 64) 16} (hsl : 8 * (mW + 6) ≤ S.toNat) :
    slots (mnLo S) (mW + 1) ∗ mnSaved S Gr ⊢ slots (mnLo S) (mW + 6) := by
  iintro ⟨Hs, H14, H13, H12, H5, H3⟩
  ihave H3 := mn_slot $$ H3
  ihave H5 := mn_slot $$ H5
  ihave H12 := mn_slot $$ H12
  ihave H13 := mn_slot $$ H13
  ihave H14 := mn_slot $$ H14
  ihave Hs := slots_cat (mW + 1) 1 (by rw [mn_hi 0 (by omega) hsl]; rfl) $$ Hs H3
  ihave Hs := slots_cat (mW + 1 + 1) 1 (by rw [mn_hi 1 (by omega) hsl]; rfl) $$ Hs H5
  ihave Hs := slots_cat (mW + 1 + 1 + 1) 1 (by rw [mn_hi 2 (by omega) hsl]; rfl) $$ Hs H12
  ihave Hs := slots_cat (mW + 1 + 1 + 1 + 1) 1 (by rw [mn_hi 3 (by omega) hsl]; rfl) $$ Hs H13
  iapply slots_cat (mW + 1 + 1 + 1 + 1 + 1) 1 (by rw [mn_hi 4 (by omega) hsl]; rfl) $$ Hs H14

section tail
variable [HG : HeapGS]
variable [SafeJIT.Holds fflush_spec.Stmt]

set_option hygiene false in
/-- Pop a spill. -/
macro "mnpop " H:ident v:term:max : tactic => `(tactic| (
  xstep Hc with $H (v := $v)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h4])
  all_goals try (rw [show S - 40 + 8 + 8 + 8 + 8 + 8 = S by bv_omega])
  all_goals try (rw [show S - 40 + 8 + 8 + 8 + 8 = S - 8 by bv_omega])
  all_goals try (rw [show S - 40 + 8 + 8 + 8 = S - 16 by bv_omega])
  all_goals try (rw [show S - 40 + 8 + 8 = S - 24 by bv_omega])
  all_goals try (rw [show S - 40 + 8 = S - 32 by bv_omega])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword]))
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x4011b4`: `fflush(stdout)`, restore the spills and return 0. -/
theorem mn_fin {E : CoPset} {Φ : Byte → IP} {f : Regs} {S ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x4011b4#64)
    (h4 : (f .GPR)[4]! = S - 40) (h15 : (f .GPR)[15]! = Gr[15]!) (hsl : 8 * (mW + 6) ≤ S.toNat) :
    ⊢ codeAt 0x401030#64 mnCode -∗ textCode -∗ slots (mnLo S) (mW + 1) -∗ mnSaved S Gr -∗ rtWorld -∗
      mnK E Φ S ra dq' pm' Gr -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Ht Hs HS HW ⟨Hra, K⟩
  unfold rtWorld
  icases HW with ⟨%os, Hos, ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hout⟩,
    He, HA, HH, Hbn, Hd, Hsd⟩
  obtain ⟨ho, he, hpo0, hpe0⟩ := hout
  have hm := mn_mW
  ihave ⟨HL, H8, Hr⟩ := (mn_take 8 (by omega) hsl).1 $$ Hs
  ihave ⟨%w, Hr⟩ := mn_unslot $$ Hr
  rw [show S - 48 - BitVec.ofNat 64 (8 * 8) = S - 48 - 64 from rfl, ptsN_eq_bytes 8 &stdout#64 po]
  generalize hG : f .GPR = Gr0 at *
  xstep Hc with Hpo (v := po)
  all_goals (try mside)
  have e1 := hgpr
  have a5 : (f .GPR)[4]! - 8 = S - 48 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4011c0#64 := ⟨_, rfl⟩
  clear_stale
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals (try (rw [a5]))
  all_goals (try (subst hra1; mside))
  have k4 : (f .GPR)[4]! = S - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a5]
  have k7 : (f .GPR)[7]! = po := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k15 : (f .GPR)[15]! = Gr[15]! := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h15]
  have M := fflush_spec (E := E) (Φ := Φ) (os := os) (fd := fo) (u := uo) (af := ao) (pos := qo)
    (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl (by rw [k7]; exact hpo0) (fun _ => ho)
  rw [k4, k7] at M
  ihave H0 : bytesQ (S - 48) (.own 1) rwPerm (qword ra1) $$ [Hr]
  · rw [← bytesOf_qword]; iexact Hr
  iapply M $$ Ht H8 Hos HFo H0
  iintro %f %hx ⟨%os1, %hs1, H8, Hos, HFo⟩ H0
  obtain ⟨hcfg, hrip, h41, hcs⟩ := hx
  rw [hra1] at hrip
  have j15 : (f .GPR)[15]! = Gr[15]! :=
    (hcs 15 (by simp [calleeSaved])).trans k15
  have j4 : (f .GPR)[4]! = S - 40 := by rw [h41]; bv_omega
  clear M k4 k7 k15 hcs h41
  icases HS with ⟨H14, H13, H12, H5, H3⟩
  generalize hF : f .GPR = F0 at *
  clear h4
  have h4 := j4
  mnpop H3 Gr[3]!
  xstep Hc
  mnpop H5 Gr[5]!
  mnpop H12 Gr[12]!
  mnpop H13 Gr[13]!
  mnpop H14 Gr[14]!
  mnpop Hra ra
  have hret : XRet Gr S ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]
      bv_omega
    · intro j hj
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
      rw [hgpr]
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, j15]
  have h0 : (f .GPR)[0]! = 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rfl
  iapply K $$ %f %hret [HL H8 H0 H14 H13 H12 H5 H3 Hos HFo HFe Hpo Hpe He HA HH Hbn Hd Hsd] Hra
  isplitl []; · ipureintro; exact h0
  isplitr [Hos HFo HFe Hpo Hpe He HA HH Hbn Hd Hsd]
  · ihave H0 := mn_slot $$ H0
    ihave Hs := (mn_take 8 (by omega) hsl).2 $$ [HL H8 H0]
    · iframe HL; rw [show S - 48 - BitVec.ofNat 64 (8 * 8) = S - 48 - 64 from rfl]; iframe H8; iexact H0
    iapply (mn_restack (Gr := Gr) hsl)
    iframe Hs
    isplitl [H14]; · iexact H14
    isplitl [H13]; · iexact H13
    isplitl [H12]; · iexact H12
    isplitl [H5]; · iexact H5
    iexact H3
  iexists HG
  unfold rtWorld
  iexists os1; iframe Hos He HA HH Hbn Hd Hsd
  iexists po, pe, fo, uo, ao, fe, ue, ae, 0, qe
  rw [ptsN_eq_bytes 8 &stdout#64 po]
  iframe Hpo HFo HFe Hpe
  ipureintro; exact ⟨ho.of_same hs1, he.of_same hs1, hpo0, hpe0⟩

theorem mn_vmRo {Ee : Addr} {ob : List Byte} : vmRo Ee ob ⊢
    ⌜ob.length = 16 ∧ ob.getD 12 0 = 0 ∧ Ee.toNat % 8 = 0 ∧ Ee.toNat ≤ 2 ^ 47 ∧ ob.getD 13 0 = 0⌝ ∗
      ptsN &vm_stack#64 .discard rwPerm 8 (Ee - 0x800000#64) := by
  unfold vmRo; iintro ⟨%h, -, -, H⟩; iframe H; ipureintro; exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x401196`: `vm_call(script | objTag, vm_stack, 0)`, then `mn_fin`. -/
theorem mn_vmc {E : CoPset} {Φ : Byte → IP} {f : Regs} {S ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {pm : Perm} {Ee B p : Addr} {ob : List Byte}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x401196#64)
    (h4 : (f .GPR)[4]! = S - 40) (h15 : (f .GPR)[15]! = Gr[15]!) (h0 : (f .GPR)[0]! = p)
    (hal : S.toNat % 16 = 8) (hsl : 8 * (mW + 6) ≤ S.toNat)
    (hBE : Ee - 0x800000#64 = B) (hB : B.toNat % 8 = 0) (hE : B.toNat + 0x800000 = Ee.toNat) :
    ⊢ codeAt 0x401030#64 mnCode -∗ □ VC -∗ □ rtCtx pm -∗ □ (∀ b, Φ b) -∗ □ vmRo Ee ob -∗
      □ valOk (objTag ||| p) -∗ slots B 0x100000 -∗ slots (mnLo S) (mW + 1) -∗ vmWorld 0 0 -∗
      mnSaved S Gr -∗ mnK E Φ S ra dq' pm' Gr -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HV #HC #HΦ #HR #Hv Hk Hs HW HS K
  ihave #Ht := rtCtx_text $$ HC
  ihave #HΦ1 := HΦ $$ %(1 : Byte)
  ihave ⟨%hro, Hvs⟩ := mn_vmRo $$ HR
  rw [hBE]
  have hm := mn_mW
  ihave ⟨HL, Hv8, Hr⟩ := (mn_take (vcW 0 0) (by omega) hsl).1 $$ Hs
  ihave ⟨%w, Hr⟩ := mn_unslot $$ Hr
  rw [ptsN_eq_bytes 8 &vm_stack#64 B]
  generalize hG : f .GPR = Gr0 at *
  xstep Hc with Hvs (v := B)
  all_goals (try mside)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have e1 := hgpr
  have a5 : (f .GPR)[4]! - 8 = S - 48 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4011b4#64 := ⟨_, rfl⟩
  clear_stale
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals (try (rw [a5]))
  all_goals (try (subst hra1; mside))
  have k4 : (f .GPR)[4]! = S - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a5]
  have k7 : (f .GPR)[7]! = objTag ||| p := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h0]
    unfold objTag; rw [BitVec.or_comm]
  have k6 : (f .GPR)[6]! = B := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k2 : (f .GPR)[2]! = 0#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k15 : (f .GPR)[15]! = Gr[15]! := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h15]
  have hpre : VcPre f 0 0 0x100000 Ee B [] [] :=
    { cfg := hcfg, al := by rw [k4]; bv_omega, sl := by rw [k4]; bv_omega, nj := by omega,
      d := by omega, argc := by rw [k2]; rfl, vl := by simp, aal := by rw [k6]; exact hB,
      top := by rw [k6]; simp; omega, bal := hB, blo := by rw [k6]; simp, bsz := by simp }
  ihave H0 : bytesQ (S - 48) (.own 1) rwPerm (qword ra1) $$ [Hr]
  · rw [← bytesOf_qword]; iexact Hr
  unfold VC VCAt
  iapply HV $$ %HG %E %Φ %ra1 %(.own 1) %rwPerm %f %0 %0 %0x100000 %pm %Ee %ob %([] : List (BitVec 64))
    %([] : List (BitVec 64)) %B %⟨hpre, hrip, rfl⟩ HC HΦ1 [] [] [] [] [Hk] [Hv8] HW [H0]
  · iexact HR
  · rw [k7]; iexact Hv
  · simp only [vstk]; iempintro
  · simp only [vstk]; iempintro
  · rw [k6]; simp only [List.length_nil, Nat.mul_zero]
    rw [show B + BitVec.ofNat 64 0 = B by simp]; iexact Hk
  · rw [k4]; iexact Hv8
  · rw [k4]; iexact H0
  rw [k4]
  iintro %f %hx Hq H0
  unfold vcQ
  icases Hq with ⟨%HG', -, -, -, -, Hv8, HW, -⟩
  obtain ⟨hcfg, hrip, h41, hcs⟩ := hx
  rw [hra1] at hrip
  have j15 : (f .GPR)[15]! = Gr[15]! := (hcs 15 (by simp [calleeSaved])).trans k15
  have j4 : (f .GPR)[4]! = S - 40 := by rw [h41]; bv_omega
  ihave H0 := mn_slot $$ H0
  iapply mn_fin (HG := HG') hpr' hcfg hrip j4 j15 hsl $$ Hc Ht [HL Hv8 H0] HS HW K
  iapply (mn_take (vcW 0 0) (by omega) hsl).2
  iframe HL Hv8 H0

theorem mn_vmRo_opt {Ee : Addr} {ob : List Byte} : vmRo Ee ob ⊢ bytesQ &opt#64 .discard rwPerm ob := by
  unfold vmRo; iintro ⟨-, -, H, -⟩; iexact H

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x40118b`: `compile_program(buf, fname)`, then `mn_vmc`. -/
theorem mn_cp {E : CoPset} {Φ : Byte → IP} {f : Regs} {S ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {pm pf : Perm} {Ee B a buf : Addr} {ob bs fname : List Byte}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x40118b#64)
    (h4 : (f .GPR)[4]! = S - 40) (h15 : (f .GPR)[15]! = Gr[15]!)
    (h13 : (f .GPR)[13]! = a) (h12 : (f .GPR)[12]! = buf)
    (hal : S.toNat % 16 = 8) (hsl : 8 * (mW + 6) ≤ S.toNat)
    (hBE : Ee - 0x800000#64 = B) (hB : B.toNat % 8 = 0) (hE : B.toNat + 0x800000 = Ee.toNat)
    (hob : ob.getD 14 0 = 0) (hfp : pf.r = true) (hfn : fname.length < 2 ^ 47) (ha : a ≠ 0)
    (hbs : bs.length ≤ 2 ^ 30) (hb0 : 0 < buf.toNat) (hbe : buf.toNat + bs.length < 2 ^ 64) :
    ⊢ codeAt 0x401030#64 mnCode -∗ □ VC -∗ □ CP -∗ □ rtCtx pm -∗ □ (∀ b, Φ b) -∗ □ vmRo Ee ob -∗
      □ cstrQ a .discard pf fname -∗ bytesAt buf rwPerm (bs ++ [0]) -∗ cpVars -∗
      slots B 0x100000 -∗ slots (mnLo S) (mW + 1) -∗ rtWorld -∗ globalsInv -∗ joinSt 0 -∗ cdIs 0 -∗
      mnSaved S Gr -∗ mnK E Φ S ra dq' pm' Gr -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HV #HP #HC #HΦ #HR #Hn Hb Hcv Hk Hs HW HGl HJ HD HS K
  ihave #HΦ1 := HΦ $$ %(1 : Byte)
  ihave #Ho := mn_vmRo_opt $$ HR
  ihave ⟨%hro, -⟩ := mn_vmRo $$ HR
  have hm := mn_mW
  ihave ⟨HL, Hv8, Hr⟩ := (mn_take cpW (by omega) hsl).1 $$ Hs
  ihave ⟨%w, Hr⟩ := mn_unslot $$ Hr
  generalize hG : f .GPR = Gr0 at *
  xstep Hc
  xstep Hc
  have e1 := hgpr
  have a5 : (f .GPR)[4]! - 8 = S - 48 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x401196#64 := ⟨_, rfl⟩
  clear_stale
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals (try (rw [a5]))
  all_goals (try (subst hra1; mside))
  have k4 : (f .GPR)[4]! = S - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a5]
  have k6 : (f .GPR)[6]! = a := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h13]
  have k7 : (f .GPR)[7]! = buf := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h12]
  have k15 : (f .GPR)[15]! = Gr[15]! := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h15]
  ihave H0 : bytesQ (S - 48) (.own 1) rwPerm (qword ra1) $$ [Hr]
  · rw [← bytesOf_qword]; iexact Hr
  unfold CP
  iapply HP $$ %E %Φ %ra1 %(.own 1) %rwPerm %f %pm %pf %ob %bs %fname
    %⟨hcfg, hrip, rfl, by rw [k4]; bv_omega, by rw [k4]; bv_omega, hro.1, hob, hbs, hfp, hfn,
      by rw [k6]; exact ha, by rw [k7]; exact hb0, by rw [k7]; exact hbe⟩ HC HΦ1 Ho [] [Hb] Hcv [Hv8] HW HGl [H0]
  · rw [k6]; iexact Hn
  · rw [k7]; iexact Hb
  · rw [k4]; iexact Hv8
  · rw [k4]; iexact H0
  rw [k4]
  iintro %f %hx ⟨#Hv, Hv8, HW, HGl⟩ H0
  obtain ⟨hcfg, hrip, h41, hcs⟩ := hx
  rw [hra1] at hrip
  have j15 : (f .GPR)[15]! = Gr[15]! := (hcs 15 (by simp [calleeSaved])).trans k15
  have j4 : (f .GPR)[4]! = S - 40 := by rw [h41]; bv_omega
  ihave H0 := mn_slot $$ H0
  ihave Hs := (mn_take cpW (by omega) hsl).2 $$ [HL Hv8 H0]
  · iframe HL Hv8 H0
  iapply mn_vmc hpr' hcfg hrip j4 j15 rfl hal hsl hBE hB hE $$ Hc HV HC HΦ HR Hv Hk Hs [HW HGl HJ HD] HS K
  isplitl [HW]; · iexact HW
  isplitl [HGl]; · iexact HGl
  isplitl [HJ]; · iexact HJ
  iexact HD

end tail

end SafeJIT.X86.Sep
