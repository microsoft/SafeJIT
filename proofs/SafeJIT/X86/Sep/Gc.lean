import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.GcSweep
import SafeJIT.X86.Sep.Intf.Runtime

/-! **The collector** `gc` (`0x404f60`) on x86: allocate the mark stack, mark from the roots,
drain, sweep, and end the heap epoch, on top of `gc_mark_spec`, `xmalloc_spec` and `free_spec`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

theorem gcLimitA_x86 : (gcLimitA : Addr) = 0x422168#64 := rfl

section
variable {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}

set_option maxHeartbeats 4000000 in
/-- `gc`'s epilogue from `0x405121`: restore the saved registers, clear `gc_count`, set
`gc_limit`, and return. -/
theorem gc_epi (hpr' : pm'.r = true) {Gr : Vector (BitVec 64) 16} {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x405121#64) (h4 : (f .GPR)[4]! = sp - 40) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x404f60#64 gcCode -∗
      bytesQ (sp - 40) (.own 1) rwPerm (qword Gr[3]!) -∗ bytesQ (sp - 32) (.own 1) rwPerm (qword Gr[5]!) -∗
      bytesQ (sp - 24) (.own 1) rwPerm (qword Gr[12]!) -∗ bytesQ (sp - 16) (.own 1) rwPerm (qword Gr[13]!) -∗
      bytesQ (sp - 8) (.own 1) rwPerm (qword Gr[14]!) -∗ word8 gcCountA -∗ word8 gcLimitA -∗
      bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗
        bytesQ (sp - 40) (.own 1) rwPerm (qword Gr[3]!) -∗ bytesQ (sp - 32) (.own 1) rwPerm (qword Gr[5]!) -∗
        bytesQ (sp - 24) (.own 1) rwPerm (qword Gr[12]!) -∗ bytesQ (sp - 16) (.own 1) rwPerm (qword Gr[13]!) -∗
        bytesQ (sp - 8) (.own 1) rwPerm (qword Gr[14]!) -∗ word8 gcCountA -∗ word8 gcLimitA -∗
        bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc H3 H5 H12 H13 H14 ⟨%wc, Hcnt⟩ ⟨%wl, Hlim⟩ Hr K
  xstep Hc with H3 (v := Gr[3]!)
  · rw [h4]; exact hdat.load8 hfit
  · rw [h4]; simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])
  rw [ptsN_eq_bytes 8 gcCountA]
  xstep Hc with Hcnt writes (bytesOf 8 (0#64 : BitVec 64))
  all_goals try rw [show (4379344#64 : BitVec 64) = gcCountA from rfl]
  all_goals try mside
  xstep Hc with H5 (v := Gr[5]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  all_goals try rw [show sp - 40 + 8 = sp - 32 by bv_omega]
  · exact hdat.load8 hfit
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])
  rw [ptsN_eq_bytes 8 gcLimitA]
  xstep Hc with Hlim writes (bytesOf 8 G0[0]!)
  all_goals try rw [show (4333928#64 : BitVec 64) = gcLimitA from rfl]
  all_goals try mside
  xstep Hc with H12 (v := Gr[12]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  all_goals try rw [show sp - 40 + 8 + 8 = sp - 24 by bv_omega]
  · exact hdat.load8 hfit
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])
  xstep Hc with H13 (v := Gr[13]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  all_goals try rw [show sp - 40 + 8 + 8 + 8 = sp - 16 by bv_omega]
  · exact hdat.load8 hfit
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])
  xstep Hc with H14 (v := Gr[14]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  all_goals try rw [show sp - 40 + 8 + 8 + 8 + 8 = sp - 8 by bv_omega]
  · exact hdat.load8 hfit
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])
  xstep Hc with Hr (v := ra)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  all_goals try rw [show sp - 40 + 8 + 8 + 8 + 8 + 8 = sp by bv_omega]
  · exact hdat.load8 hfit
  · simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  ihave Hcnt := ptsN_of_bytes $$ Hcnt
  ihave Hlim := ptsN_of_bytes $$ Hlim
  iapply K $$ %f %⟨hcfg, hrip, ?_, ?_⟩ H3 H5 H12 H13 H14 [Hcnt] [Hlim] Hr
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
    bv_omega
  · intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h15]
  · iexists _; iexact Hcnt
  · iexists _; iexact Hlim

end

theorem gc_slot1 {a : Addr} {w : BitVec 64} : ⊢ bytesAt a rwPerm (qword w) -∗ slots a 1 := by
  iintro H
  rw [← bytesOf_qword]
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

theorem gc_slots {sp : Addr} {a b c d e : BitVec 64} :
    ⊢ slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ bytesAt (sp - 40) rwPerm (qword a) -∗
      bytesAt (sp - 32) rwPerm (qword b) -∗ bytesAt (sp - 24) rwPerm (qword c) -∗
      bytesAt (sp - 16) rwPerm (qword d) -∗ bytesAt (sp - 8) rwPerm (qword e) -∗
      slots (sp - 208) 26 := by
  iintro Hs ⟨%w, Hw⟩ H1 H2 H3 H4 H5
  ihave Hw := slots_of_ptsN $$ Hw
  ihave H1 := gc_slot1 $$ H1
  ihave H2 := gc_slot1 $$ H2
  ihave H3 := gc_slot1 $$ H3
  ihave H4 := gc_slot1 $$ H4
  ihave H5 := gc_slot1 $$ H5
  ihave H5 := (slots_split (a := sp - 16) (b := sp - 8) 1 1 (by bv_omega)).2 $$ [H4 H5]
  · iframe
  ihave H5 := (slots_split (a := sp - 24) (b := sp - 16) 1 2 (by bv_omega)).2 $$ [H3 H5]
  · iframe
  ihave H5 := (slots_split (a := sp - 32) (b := sp - 24) 1 3 (by bv_omega)).2 $$ [H2 H5]
  · iframe
  ihave H5 := (slots_split (a := sp - 40) (b := sp - 32) 1 4 (by bv_omega)).2 $$ [H1 H5]
  · iframe
  ihave H5 := (slots_split (a := sp - 48) (b := sp - 40) 1 5 (by bv_omega)).2 $$ [Hw H5]
  · iframe
  iapply (slots_split (a := sp - 208) (b := sp - 48) 20 6 (by bv_omega)).2
  iframe

section
variable [SafeJIT.Holds gc_mark_spec.Stmt] [SafeJIT.Holds free_spec.Stmt]
  [SafeJIT.Holds xmalloc_spec.Stmt]

set_option hygiene false in
local macro "gcfact" : tactic => `(tactic| (
  rw [hgpr]
  try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  try first | rfl | decide | bv_omega | assumption))

set_option maxHeartbeats 16000000 in
spec_holds gc_spec := by
  replace hrip : f .RIP = 0x404f60#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #HC #HΦ #Hvs #Hv HR Hgv Hsl HW Hra K
  unfold rtCtx
  icases HC with ⟨%hpm, #Ht, #Hro, #Hdb⟩
  ihave #Hrt := roImg_rt $$ Hro
  ihave #Hc := gc_code $$ Ht
  unfold rtWorld heapInv heapL gcSt
  icases HW with ⟨%os, Hos, HSt, He, HA, ⟨%M, %L, %FS, Hauth, Hm, %hok, Hg, ⟨%c, Hfa, #Hr⟩,
    Hcnt, Hlim, ⟨%ws, Hstk⟩, ⟨%wn, Hn⟩, ⟨%wc, Hcap⟩⟩, Hbn, Hdig, Hsd⟩
  ihave ⟨Hs20, Hs6⟩ := (slots_split (a := sp - 208) (b := sp - 48) 20 6 (by bv_omega)).1 $$ Hsl
  ihave ⟨⟨%w0, S0⟩, Hs6⟩ := slots_succ.1 $$ Hs6
  ihave ⟨⟨%w1, S1⟩, Hs6⟩ := slots_succ.1 $$ Hs6
  ihave ⟨⟨%w2, S2⟩, Hs6⟩ := slots_succ.1 $$ Hs6
  ihave ⟨⟨%w3, S3⟩, Hs6⟩ := slots_succ.1 $$ Hs6
  ihave ⟨⟨%w4, S4⟩, Hs6⟩ := slots_succ.1 $$ Hs6
  ihave ⟨⟨%w5, S5⟩, -⟩ := slots_succ.1 $$ Hs6
  rw [show sp - 48 + 8 = sp - 40 by bv_omega, show sp - 40 + 8 = sp - 32 by bv_omega,
    show sp - 32 + 8 = sp - 24 by bv_omega, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 8), ptsN_eq_bytes 8 (sp - 16), ptsN_eq_bytes 8 (sp - 24),
    ptsN_eq_bytes 8 (sp - 32), ptsN_eq_bytes 8 (sp - 40)]
  xstep Hc with S5 writes (bytesOf 8 Gr[14]!)
  all_goals try rw [hsp]
  all_goals try mside
  xstep Hc with S4 writes (bytesOf 8 Gr[13]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hsp]
  all_goals try rw [show sp - 8 - 8 = sp - 16 by bv_omega]
  all_goals try mside
  xstep Hc with S3 writes (bytesOf 8 Gr[12]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hsp]
  all_goals try rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega]
  all_goals try mside
  xstep Hc with S2 writes (bytesOf 8 Gr[5]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hsp]
  all_goals try rw [show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega]
  all_goals try mside
  xstep Hc
  xstep Hc with S1 writes (bytesOf 8 Gr[3]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hsp]
  all_goals try rw [show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega]
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 gcCapA]
  xstep Hc with Hcap writes (bytesOf 8 (256#64 : BitVec 64))
  all_goals try rw [show (4379352#64 : BitVec 64) = gcCapA from rfl]
  all_goals try mside
  rw [ptsN_eq_bytes 8 gcNA]
  xstep Hc with Hn writes (bytesOf 8 (0#64 : BitVec 64))
  all_goals try rw [show (4379360#64 : BitVec 64) = gcNA from rfl]
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 48) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404f8e#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hsp]
  all_goals try rw [show sp - 8 - 8 - 8 - 8 - 8 - 8 = sp - 48 by bv_omega]
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hsp]
    bv_omega
  have h7c : xmSize (f .GPR)[7]! = 2048 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    decide
  have hk1 : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[i]! =
      (Gr.set! 3 Gr[7]! |>.set! 5 Gr[6]!)[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  unfold allocW at *
  ihave ⟨Hs4, Hs16⟩ := (slots_split (a := sp - 208) (b := sp - 176) 4 16 (by bv_omega)).1 $$ Hs20
  have Mx := xmalloc_spec (E := E) (Φ := Φ) (os := os) (pm := pm) (ra := ra1) (dq' := .own 1)
    (pm' := rwPerm) hcfg hrip rfl hpm
  rw [h4c, h7c, show sp - 48 - 128 = sp - 176 by bv_omega] at Mx
  iapply Mx $$ Ht Hrt HΦ Hs16 Hos HSt He HA S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hmb, HA, Hs16, Hos, HSt, He⟩ S0
  subst hra1
  have hk3 : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f2 .GPR)[i]! =
      (Gr.set! 3 Gr[7]! |>.set! 5 Gr[6]!)[i]! :=
    fun i hi => (hk2 i (by simpa [calleeSaved] using hi)).trans (hk1 i hi)
  clear hk1 hk2 hgpr Mx h4c h7c
  generalize hG2 : f2 .GPR = G2 at *
  have g3 : G2[3]! = Gr[7]! := by
    have := hk3 3 (by decide); simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] at this; exact this
  have g5 : G2[5]! = Gr[6]! := by
    have := hk3 5 (by decide); simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] at this; exact this
  have gk : ∀ i ∈ [12, 13, 14, 15], G2[i]! = Gr[i]! := by
    intro i hi
    have := hk3 i (by simp at hi ⊢; omega)
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] at this <;> exact this
  clear hk3
  have g4 : G2[4]! = sp - 40 := by rw [h42]; bv_omega
  generalize hd : G2[0]! = d at *
  xstep Hc
  rw [ptsN_eq_bytes 8 gcStkA]
  xstep Hc with Hstk writes (bytesOf 8 d)
  all_goals try rw [show (4379368#64 : BitVec 64) = gcStkA from rfl]
  all_goals try simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hd]
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp)
  · simpa using hdat.writable hfit rfl (n := 8) (off := 0) (by simp)
  · exact writes_store _
  · exact hdat.store (n := 8) (by simp) (by decide) _
  ihave S0 : word8 (sp - 48) $$ [S0]
  · rw [← bytesOf_qword]; ihave S0 := ptsN_of_bytes $$ S0; iexists _; iexact S0
  icases S0 with ⟨%w6, S0⟩
  rw [ptsN_eq_bytes 8 (sp - 48) w6]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x404f9d#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra2)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g4]
  all_goals try rw [show sp - 40 - 8 = sp - 48 by bv_omega]
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp)
  · simpa using hdat.writable hfit rfl (n := 8) (off := 0) (by simp)
  · subst hra2; exact writes_store _
  · subst hra2; exact hdat.store (n := 8) (by simp) (by decide) _
  rw [bytesOf_qword ra2]
  subst hra2
  ihave #HC : rtCtx pm $$ []
  · unfold rtCtx; iframe Ht Hro Hdb; ipureintro; exact hpm
  ihave HM : markSt M L [] [] none $$ [Hauth Hm Hcap Hn Hstk Hmb]
  · unfold markSt mstk; iframe Hauth
    isplitl [Hm]
    · iapply BigSepM.bigSepM_impl $$ Hm
      iintro !> %p %k %- H; iapply gcx_heapEnt_mEnt (M := M) $$ H
    isplitr; · ipureintro; simp
    iexists 256, d, List.replicate 2048 0
    isplitr; · ipureintro; decide
    ihave Hcap := ptsN_of_bytes $$ Hcap
    ihave Hn := ptsN_of_bytes $$ Hn
    ihave Hstk := ptsN_of_bytes $$ Hstk
    iframe Hcap Hstk
    isplitl [Hn]; · iexact Hn
    rw [show wordsBytes ([] : List Addr) ++ List.replicate 2048 (0 : Byte) = List.replicate 2048 0
      from rfl]
    iexact Hmb
  ihave Hs20 := (slots_split (a := sp - 208) (b := sp - 176) 4 16 (by bv_omega)).2 $$ [Hs4 Hs16]
  · iframe
  ihave HA : allocW $$ [HA Hos HSt He]
  · unfold allocW; iexists os; iframe
  have h4m : (f2 .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g4]
    bv_omega
  have h7m : (f2 .GPR)[7]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g3]
  iapply gc_mark_call (pm := pm) (sp := sp) (S := []) (T := []) (C := none) hok hcfg hrip h4m
    $$ HC HΦ [] Hs20 HA HM S0
  · rw [h7m]; iexact Hv
  iintro %f3 %Sa %Ta %⟨hcfg3, hrip3, h43, hk3, -, hm1⟩ Hs20 HA HM Hw
  have h15' : (f3 .GPR)[15]! = Gr[15]! := by
    rw [hk3 15 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    exact gk 15 (by decide)
  have h5' : ((f3 .GPR)[5]!).toNat = B.toNat + 8 * R.length := by
    rw [hk3 5 (by decide), hgpr, hR]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g5]
  rw [h7m] at hm1
  iapply gc_roots (pm := pm) (sp := sp) (g15 := Gr[15]!) (B := B) (c := c) (R := R) (vals := vals)
    hok hvl $$ Hc HC HΦ Hr Hvs %f3 %Sa %Ta %⟨hcfg3, hrip3, h43, h15', h5'⟩ HR Hgv Hfa Hs20 Hw HA HM
  iintro %f4 %Sb %Tb %⟨hcfg4, hrip4, h44, h154, hSb, hRm, hvm, hfm⟩ HR Hgv Hfa Hs20 Hw HA HM
  ihave Ksw : swK E Φ sp Gr[15]! M L Sb $$ [Hra K HR Hgv Hfa Hcnt Hlim Hbn Hdig Hsd S1 S2 S3 S4 S5]
  · iintro %f5 %Sc %⟨hcfg5, hrip5, h45, h155, hSc⟩ Hs20 Hw HA Hauth Hsw Hcap Hn Hstk
    rw [bytesOf_qword Gr[3]!, bytesOf_qword Gr[5]!, bytesOf_qword Gr[12]!, bytesOf_qword Gr[13]!,
      bytesOf_qword Gr[14]!]
    iapply gc_epi (E := E) (Φ := Φ) (sp := sp) (ra := ra) (dq' := dq') (pm' := pm') hpr' (Gr := Gr)
      hcfg5 hrip5 h45 h155 $$ Hc S1 S2 S3 S4 S5 Hcnt Hlim Hra
    iintro %f6 %hret S1 S2 S3 S4 S5 Hcnt Hlim Hra
    have hfs : ∀ g ∈ FS, ∀ fi, get? M g = some (.fn fi) → ∀ v ∈ fi.consts, MarkedV M Sc v :=
      fun g hg fi hfi v hv => (hfm g hg fi hfi v hv).mono hSc
    ihave Hep := gcx_gc_epoch (HG := HG) hok hfs $$ Hauth Hsw [Hfa Hcnt Hlim Hstk Hn Hcap]
    · unfold gcRest; isplitl [Hfa]; · iexists c; iframe; iexact Hr
      iframe
    imod Hep with ⟨%HG', Hheap, #T, #Hold⟩
    have hR7 : ∀ v ∈ Gr[7]! :: R, MarkedV M Sc v := by
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hm1.mono (fun p h => hSc p (hSb p h))
      · exact (hRm v hv).mono hSc
    iapply K $$ %f6 %hret [-Hra] Hra
    iexists HG'
    isplitr
    · iapply epK_epT (R := Gr[7]! :: R) hok hfs hR7 $$ Hold T
    isplitl [HR]; · iapply vstk_epK R B (fun v hv => (hRm v hv).mono hSc) $$ T HR
    isplitl [Hgv]; · iapply vstk_epK vals _ (fun v hv => (hvm v hv).mono hSc) $$ T Hgv
    isplitl [Hs20 Hw S1 S2 S3 S4 S5]; · iapply gc_slots $$ Hs20 Hw S1 S2 S3 S4 S5
    unfold allocW
    icases HA with ⟨%os', Hos, HSt, He, HA⟩
    iexists os'
    unfold heapInv heapL gcSt
    iframe
  ihave Kd := gc_sweep (E := E) (Φ := Φ) (sp := sp) (g15 := Gr[15]!) (S0 := Sb) hok $$ Hc HC Hg Ksw
  iapply gc_drain (S0 := Sb) hok $$ Hc HC HΦ Kd %f4 %Sb %Tb %⟨hcfg4, hrip4, h44, h154, fun p h => h⟩
    Hs20 Hw HA HM

end

end SafeJIT.X86.Sep
