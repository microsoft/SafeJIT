/-
`main` opening the script (`0x4010f6`): `vm_init`, `fopen`, `fseek`/`ftell`/`fseek`, then
`mn_rd`, as on RV64 (`SafeJIT.Sep.MainTail`).
-/
import SafeJITX86.Sep.MainRd

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

omit HG in
/-- Zeroed bytes as free words, the last one split off. -/
theorem mn_zeros_last (p : Addr) {n : Nat} (k : Nat) (h : n = 8 * k + 8) :
    bytesAt p rwPerm (List.replicate n 0) ⊢
      slots p k ∗ ∃ w : BitVec (8 * 8), ptsN (p + BitVec.ofNat 64 (8 * k)) (.own 1) rwPerm 8 w := by
  subst h
  iintro HB
  ihave ⟨HB, HL⟩ := (bytesAt_replicate_add p (8 * k) 8).1 $$ HB
  ihave HB := bytes_slots k _ _ (by simp) $$ HB
  ihave HL := bytes_slots 1 _ _ (by simp) $$ HL
  ihave ⟨HL, -⟩ := slots_succ.1 $$ HL
  iframe

omit HG in
/-- Turn the fresh VM stack into what `vm_call` needs: `vm_stack`/`vm_stack_end` read-only,
the stack as free words, and `vm_stack_end ≤ 2^47`. -/
theorem mn_stack {E : CoPset} {f : Regs} {Φ : Byte → IP} {p : Addr} {ob : List Byte}
    (hob : ob.length = 16 ∧ ob.getD 12 0 = 0 ∧ ob.getD 13 0 = 0) :
    ⊢ vmStackIs p -∗ □ bytesQ &opt#64 .discard rwPerm ob -∗
      (∀ Ee : Addr, ⌜p.toNat % 8 = 0 ∧ p.toNat + 0x800000 = Ee.toNat ∧ Ee - 0x800000#64 = p⌝ -∗
        □ vmRo Ee ob -∗ slots p 0x100000 -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  unfold vmStackIs mblock
  iintro ⟨Hp, HE, ⟨%hm, -, -, HB⟩⟩ #HO K
  obtain ⟨hal, h16, hlt, -⟩ := hm
  ihave ⟨HB, ⟨%w, HL⟩⟩ := mn_zeros_last p 0xfffff (by omega) $$ HB
  rw [ptsN_eq_bytes 8 (p + BitVec.ofNat 64 (8 * 0xfffff)) w]
  iapply mn_bytes_user (by simp) $$ HL
  iintro %hu HL
  have hu' : (p + BitVec.ofNat 64 (8 * 0xfffff)).toNat < 2 ^ 47 := hu
  imod ptsN_persist 8 _ _ _ $$ HE with #HE
  imod ptsN_persist 8 _ _ _ $$ Hp with #Hp
  have hpe : (p + 0x800000#64).toNat = p.toNat + 0x800000 := by
    rw [BitVec.toNat_add] at hu' ⊢; simp at hu' ⊢; omega
  iapply K $$ %(p + 0x800000#64) %⟨by omega, hpe.symm, by bv_omega⟩ [] [HB HL]
  · unfold vmRo; isplitr
    · ipureintro; refine ⟨hob.1, hob.2.1, ?_, ?_, hob.2.2⟩ <;> rw [hpe] <;>
        rw [BitVec.toNat_add] at hu' <;> simp at hu' <;> omega
    isplitl; · iexact HE
    isplitl; · iexact HO
    rw [show p + 0x800000#64 - 0x800000#64 = p by bv_omega]; iexact Hp
  · iapply (slots_split (a := p) (b := p + BitVec.ofNat 64 (8 * 0xfffff)) 0xfffff 1 rfl).2
    iframe HB
    iapply slots_succ.2; isplitl [HL]
    · iexists w; rw [ptsN_eq_bytes 8 _ w]; iexact HL
    iempintro

theorem mn_cstr_r {pm : Perm} : roImg pm ⊢ cstrQ &"var"+0x2#64 .discard pm (sb "r") := by
  iintro #H; unfold cstrQ; isplitl []; · ipureintro; decide
  iapply roImg_bytes mn_ro_r $$ H

theorem mn_cstr_rb {pm : Perm} : roImg pm ⊢ cstrQ &"rb"#64 .discard pm (sb "rb") := by
  iintro #H; unfold cstrQ; isplitl []; · ipureintro; decide
  iapply roImg_bytes mn_ro_rb $$ H

theorem mn_mkW {os : OS} : ⊢ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ heapInv -∗
    bnAt &x#64 -∗ anyBytes &edig#64 780 -∗ sdWorld -∗ mnW os := by
  iintro H1 H2 H3 H4 H5 H6 H7 H8
  isplitl [H1]; iexact H1; isplitl [H2]; iexact H2; isplitl [H3]; iexact H3
  isplitl [H4]; iexact H4; isplitl [H5]; iexact H5; isplitl [H6]; iexact H6
  isplitl [H7]; iexact H7; iexact H8

theorem mn_ja_le (x : BitVec 64)
    (h : ¬(BitVec.ofBool (x.usubOverflow 1073741824#64) = 0#1 ∧
      BitVec.ofBool (x - 1073741824#64 == 0) = 0#1)) : x.toNat ≤ 2 ^ 30 := by
  have : x ≤ 1073741824#64 := by bv_decide
  bv_omega

section op
variable [SafeJIT.Holds usage_spec.Stmt] [SafeJIT.Holds fprintf_spec.Stmt]
  [SafeJIT.Holds perror_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
  [SafeJIT.Holds fflush_spec.Stmt] [SafeJIT.Holds xmalloc_spec.Stmt]
  [SafeJIT.Holds fread_spec.Stmt] [SafeJIT.Holds fclose_spec.Stmt]
  [SafeJIT.Holds vm_init_spec.Stmt] [SafeJIT.Holds fopen_spec.Stmt]
  [SafeJIT.Holds fseek_spec.Stmt] [SafeJIT.Holds ftell_spec.Stmt]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
/-- `0x401133`: check the `ftell` size, rewind the script, then `mn_rd`. -/
theorem mn_sz {E : CoPset} {Φ : Byte → IP} {f : Regs} {S ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {pm pf : Perm} {Ee B a : Addr} {ob fname : List Byte}
    {os : OS} {fd : BitVec 32}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x401133#64)
    (j4 : (f .GPR)[4]! = S - 40) (j15 : (f .GPR)[15]! = Gr[15]!)
    (j13 : (f .GPR)[13]! = a) (j3 : (f .GPR)[3]! = fopenSlot)
    (hal : S.toNat % 16 = 8) (hsl : 8 * (mW + 6) ≤ S.toNat)
    (hBE : Ee - 0x800000#64 = B) (hB : B.toNat % 8 = 0) (hE : B.toNat + 0x800000 = Ee.toNat)
    (hob : ob.getD 14 0 = 0) (hfp : pf.r = true) (hfn : fname.length < 2 ^ 47) (ha : a ≠ 0)
    (hfd : FileFd os fd) :
    ⊢ codeAt 0x401030#64 mnCode -∗ □ VC -∗ □ CP -∗ □ rtCtx pm -∗ □ (∀ b, Φ b) -∗ □ vmRo Ee ob -∗
      □ cstrQ a .discard pf fname -∗ fileAt fopenSlot fd 1 0 0 -∗ mnW os -∗ globalsInv -∗ cpVars -∗
      joinSt 0 -∗ cdIs 0 -∗ slots B 0x100000 -∗ slots (mnLo S) (mW + 1) -∗
      mnSaved S Gr -∗ mnK E Φ S ra dq' pm' Gr -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HV #HP #HC #HΦ #HR #Hn HF ⟨Hos, HSt, He, HA, HH, Hbn, Hd, Hsd⟩ HGl Hcv HJ HD Hk Hs HS K
  ihave #Ht := rtCtx_text $$ HC
  ihave #HΦ1 := HΦ $$ %(1 : Byte)
  have hm := mn_mW
  generalize hG : f .GPR = Gr0 at *
  xstep Hc
  xstep Hc
  xstep Hc
  have l4 : (f .GPR)[4]! = S - 40 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact j4
  have l13 : (f .GPR)[13]! = a := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact j13
  have l3 : (f .GPR)[3]! = fopenSlot := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact j3
  have l15 : (f .GPR)[15]! = Gr[15]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact j15
  have l5 : (f .GPR)[5]! = Gr0[0]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  split at hrip
  · ihave HW := mnW_mk $$ Hos HSt He HA HH Hbn Hd Hsd
    iapply mn_big (pa := pf) (s := fname) hcfg hrip l4 l13 hal hsl hfp ha hfn $$ Hc HC Hn Hs HW HΦ1
  rename_i hja
  have hn : Gr0[0]!.toNat ≤ 2 ^ 30 := mn_ja_le _ hja
  generalize Gr0[0]! = n at hn l5
  clear hzf hsf hpf hcf hof hja
  -- fseek(fp, 0, SEEK_SET)
  ihave ⟨HL, H12, Hr⟩ := (mn_take 12 (by omega) hsl).1 $$ Hs
  ihave ⟨%w, Hr⟩ := mn_unslot $$ Hr
  rw [show S - 48 - BitVec.ofNat 64 (8 * 12) = S - 48 - 96 from rfl]
  clear_stale
  generalize hG : f .GPR = Gr1 at *
  xstep Hc
  xstep Hc
  xstep Hc
  have e1 := hgpr
  have a5 : (f .GPR)[4]! - 8 = S - 48 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, l4]; bv_omega
  obtain ⟨ra5, hra5⟩ : ∃ v : BitVec 64, v = 0x40114e#64 := ⟨_, rfl⟩
  clear_stale
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hr writes (bytesOf 8 ra5)
  all_goals (try (rw [a5]))
  all_goals (try (subst hra5; mside))
  have k4 : (f .GPR)[4]! = S - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a5]
  have k7 : (f .GPR)[7]! = fopenSlot := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, l3]
  have k3 : (f .GPR)[3]! = fopenSlot := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, l3]
  have k5 : (f .GPR)[5]! = n := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, l5]
  have k13 : (f .GPR)[13]! = a := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, l13]
  have k15 : (f .GPR)[15]! = Gr[15]! := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, l15]
  ihave H0 : bytesQ (S - 48) (.own 1) rwPerm (qword ra5) $$ [Hr]
  · rw [← bytesOf_qword]; iexact Hr
  have M := fseek_spec (E := E) (Φ := Φ) (os := os) (fd := fd) (u := 1) (af := 0)
    (ra := ra5) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl hfd
  rw [k4, k7] at M
  iapply M $$ Ht H12 Hos He HF H0
  iintro %f %hx ⟨%os4, %hs4, H12, Hos, He, HF⟩ H0
  obtain ⟨hcfg, hrip, h41, hcs⟩ := hx
  rw [hra5] at hrip
  ihave HSt := mn_streams hs4.1 (mn_notOut hfd) $$ HSt
  have j3 : (f .GPR)[3]! = fopenSlot := (hcs 3 (by simp [calleeSaved])).trans k3
  have j5 : (f .GPR)[5]! = n := (hcs 5 (by simp [calleeSaved])).trans k5
  have j13 : (f .GPR)[13]! = a := (hcs 13 (by simp [calleeSaved])).trans k13
  have j15 : (f .GPR)[15]! = Gr[15]! := (hcs 15 (by simp [calleeSaved])).trans k15
  have j4 : (f .GPR)[4]! = S - 40 := by rw [h41]; bv_omega
  ihave H0 := mn_slot $$ H0
  ihave Hs := (mn_take 12 (by omega) hsl).2 $$ [HL H12 H0]
  · iframe HL H12 H0
  clear hcs h41 M hgpr e1 hG1 hG
  generalize hG : f .GPR = Gr0 at *
  xstep Hc
  xstep Hc
  have l4 : (f .GPR)[4]! = S - 40 := by rw [hgpr]; exact j4
  have l13 : (f .GPR)[13]! = a := by rw [hgpr]; exact j13
  have l3 : (f .GPR)[3]! = fopenSlot := by rw [hgpr]; exact j3
  have l5 : (f .GPR)[5]! = n := by rw [hgpr]; exact j5
  have l15 : (f .GPR)[15]! = Gr[15]! := by rw [hgpr]; exact j15
  split at hrip
  · ihave HW := mnW_mk $$ Hos HSt He HA HH Hbn Hd Hsd
    iapply mn_big (pa := pf) (s := fname) hcfg hrip l4 l13 hal hsl hfp ha hfn $$ Hc HC Hn Hs HW HΦ1
  ihave HW := mn_mkW $$ Hos HSt He HA HH Hbn Hd Hsd
  iapply mn_rd hpr' hcfg hrip l4 l15 l13 l3 l5 hn hal hsl hBE hB hE hob hfp hfn ha hs4.2 $$
    Hc HV HP HC HΦ HR Hn HF HW HGl Hcv HJ HD Hk Hs HS K

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
/-- `0x4010f6`: `vm_init()`, open the script, find its size, then `mn_rd`. -/
theorem mn_open {E : CoPset} {Φ : Byte → IP} {f : Regs} {S ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {pm pf : Perm} {a : Addr} {ob fname : List Byte}
    {fd0 af0 : BitVec 32} {pos0 : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x4010f6#64)
    (h4 : (f .GPR)[4]! = S - 40) (h15 : (f .GPR)[15]! = Gr[15]!) (h13 : (f .GPR)[13]! = a)
    (hal : S.toNat % 16 = 8) (hsl : 8 * (mW + 6) ≤ S.toNat)
    (hob : ob.length = 16 ∧ ob.getD 12 0 = 0 ∧ ob.getD 13 0 = 0 ∧ ob.getD 14 0 = 0)
    (hfp : pf.r = true) (hfn : fname.length < 2 ^ 47) (ha : a ≠ 0) :
    ⊢ codeAt 0x401030#64 mnCode -∗ □ VC -∗ □ CP -∗ □ rtCtx pm -∗ □ (∀ b, Φ b) -∗
      □ bytesQ &opt#64 .discard rwPerm ob -∗ □ cstrQ a .discard pf fname -∗
      fileAt fopenSlot fd0 0 af0 pos0 -∗ vmVars -∗ rtWorld -∗ globalsInv -∗ cpVars -∗
      joinSt 0 -∗ cdIs 0 -∗ slots (mnLo S) (mW + 1) -∗
      mnSaved S Gr -∗ mnK E Φ S ra dq' pm' Gr -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HV #HP #HC #HΦ #HO #Hn HF Hvv HW HGl Hcv HJ HD Hs HS K
  ihave #Ht := rtCtx_text $$ HC
  ihave #HI := rtCtx_ro $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HΦ1 := HΦ $$ %(1 : Byte)
  have hm := mn_mW
  -- vm_init()
  ihave ⟨HL, H206, Hr⟩ := (mn_take 208 (by omega) hsl).1 $$ Hs
  ihave ⟨%w, Hr⟩ := mn_unslot $$ Hr
  rw [show S - 48 - BitVec.ofNat 64 (8 * 208) = S - 48 - 1664 from rfl]
  have a5 : (f .GPR)[4]! - 8 = S - 48 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4010fb#64 := ⟨_, rfl⟩
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals (try (rw [a5]))
  all_goals (try (subst hra1; mside))
  have k4 : (f .GPR)[4]! = S - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a5]
  have k13 : (f .GPR)[13]! = a := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h13]
  have k15 : (f .GPR)[15]! = Gr[15]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h15]
  ihave H0 : bytesQ (S - 48) (.own 1) rwPerm (qword ra1) $$ [Hr]
  · rw [← bytesOf_qword]; iexact Hr
  have M := vm_init_spec (E := E) (Φ := Φ) (pm := pm) (ra := ra1) (dq' := .own 1)
    (pm' := rwPerm) hcfg hrip rfl (by rw [k4]; bv_omega) (by rw [k4]; bv_omega)
  rw [k4] at M
  iapply M $$ HC HΦ1 H206 Hvv HGl HW H0
  iintro %f %hx ⟨%p, H206, Hvs, HGl, HW⟩ H0
  obtain ⟨hcfg, hrip, h41, hcs⟩ := hx
  rw [hra1] at hrip
  have j13 : (f .GPR)[13]! = a := (hcs 13 (by simp [calleeSaved])).trans k13
  have j15 : (f .GPR)[15]! = Gr[15]! := (hcs 15 (by simp [calleeSaved])).trans k15
  have j4 : (f .GPR)[4]! = S - 40 := by rw [h41]; bv_omega
  ihave H0 := mn_slot $$ H0
  ihave Hs := (mn_take 208 (by omega) hsl).2 $$ [HL H206 H0]
  · iframe HL H206 H0
  clear hcs h41 M hgpr hG1
  iapply mn_stack ⟨hob.1, hob.2.1, hob.2.2.1⟩ $$ Hvs HO
  iintro %Ee %⟨hp8, hpE, hBE⟩ #HR Hk
  unfold rtWorld
  icases HW with ⟨%os, Hos, HSt, He, HA, HH, Hbn, Hd, Hsd⟩
  -- fopen(fname, "rb")
  ihave #Hr1 := mn_cstr_r $$ HI
  ihave #Hr2 := mn_cstr_rb $$ HI
  ihave ⟨HL, H6, Hr⟩ := (mn_take 6 (by omega) hsl).1 $$ Hs
  ihave ⟨%w, Hr⟩ := mn_unslot $$ Hr
  rw [show S - 48 - BitVec.ofNat 64 (8 * 6) = S - 48 - 48 from rfl]
  generalize hG : f .GPR = Gr0 at *
  xstep Hc
  xstep Hc
  have e1 := hgpr
  have a5 : (f .GPR)[4]! - 8 = S - 48 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, j4]; bv_omega
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x401108#64 := ⟨_, rfl⟩
  clear_stale
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hr writes (bytesOf 8 ra2)
  all_goals (try (rw [a5]))
  all_goals (try (subst hra2; mside))
  have k4 : (f .GPR)[4]! = S - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a5]
  have k6 : (f .GPR)[6]! = &"rb"#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k7 : (f .GPR)[7]! = a := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, j13]
  have k13 : (f .GPR)[13]! = a := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, j13]
  have k15 : (f .GPR)[15]! = Gr[15]! := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, j15]
  ihave H0 : bytesQ (S - 48) (.own 1) rwPerm (qword ra2) $$ [Hr]
  · rw [← bytesOf_qword]; iexact Hr
  have M := fopen_spec (E := E) (Φ := Φ) (os := os) (fd0 := fd0) (af0 := af0) (pos0 := pos0)
    (p1 := pm) (p2 := pm) (pp := pf) (pm := pm) (r1 := sb "r") (r2 := sb "rb") (sp := fname)
    (sm := sb "rb") (dqp := .discard) (dqm := .discard) (ra := ra2) (dq' := .own 1)
    (pm' := rwPerm) hcfg hrip rfl hpm hpm hfp hpm
  rw [k4, k6, k7] at M
  iapply M $$ Ht Hr1 Hr2 H6 Hos He Hn Hr2 HF H0
  iintro %f %hx ⟨%os1, H6, Hos, He, -, -, Hfo⟩ H0
  obtain ⟨hcfg, hrip, h41, hcs⟩ := hx
  rw [hra2] at hrip
  have j13 : (f .GPR)[13]! = a := (hcs 13 (by simp [calleeSaved])).trans k13
  have j15 : (f .GPR)[15]! = Gr[15]! := (hcs 15 (by simp [calleeSaved])).trans k15
  have j4 : (f .GPR)[4]! = S - 40 := by rw [h41]; bv_omega
  ihave H0 := mn_slot $$ H0
  ihave Hs := (mn_take 6 (by omega) hsl).2 $$ [HL H6 H0]
  · iframe HL H6 H0
  clear hcs h41 M hgpr e1 hG1 hG
  generalize hG : f .GPR = Gr0 at *
  xstep Hc
  xstep Hc
  xstep Hc
  have l3 : (f .GPR)[3]! = Gr0[0]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have l4 : (f .GPR)[4]! = S - 40 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, j4]
  have l13 : (f .GPR)[13]! = a := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, j13]
  have l15 : (f .GPR)[15]! = Gr[15]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, j15]
  icases Hfo with ⟨⟨%hv, HF⟩ | ⟨%fd, %hv, HF⟩⟩
  · obtain ⟨hv0, rfl⟩ := hv
    rw [hv0, if_pos (by decide)] at hrip
    ihave HW := mnW_mk $$ Hos HSt He HA HH Hbn Hd Hsd
    iapply mn_perr (pa := pf) (s := fname) hcfg hrip l4 l13 hal hsl hfp hfn $$ Hc HC Hn Hs HW
    iapply HΦ
  obtain ⟨hv1, hop⟩ := hv
  rw [hv1, if_neg (by decide)] at hrip
  rw [hv1] at l3
  have l0 : (f .GPR)[0]! = fopenSlot := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hv1
  ihave HSt := mn_streams hop.1.1 (mn_notOut_none hop.2) $$ HSt
  clear hzf hsf hpf hcf hof
  -- fseek(fp, 0, SEEK_END)
  ihave ⟨HL, H12, Hr⟩ := (mn_take 12 (by omega) hsl).1 $$ Hs
  ihave ⟨%w, Hr⟩ := mn_unslot $$ Hr
  rw [show S - 48 - BitVec.ofNat 64 (8 * 12) = S - 48 - 96 from rfl]
  clear_stale
  generalize hG : f .GPR = Gr1 at *
  xstep Hc
  xstep Hc
  xstep Hc
  have e1 := hgpr
  have a5 : (f .GPR)[4]! - 8 = S - 48 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, l4]; bv_omega
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x401123#64 := ⟨_, rfl⟩
  clear_stale
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hr writes (bytesOf 8 ra3)
  all_goals (try (rw [a5]))
  all_goals (try (subst hra3; mside))
  have k4 : (f .GPR)[4]! = S - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a5]
  have k7 : (f .GPR)[7]! = fopenSlot := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, l0]
  have k3 : (f .GPR)[3]! = fopenSlot := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, l3]
  have k13 : (f .GPR)[13]! = a := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, l13]
  have k15 : (f .GPR)[15]! = Gr[15]! := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, l15]
  ihave H0 : bytesQ (S - 48) (.own 1) rwPerm (qword ra3) $$ [Hr]
  · rw [← bytesOf_qword]; iexact Hr
  have M := fseek_spec (E := E) (Φ := Φ) (os := os1) (fd := fd) (u := 1) (af := 0)
    (ra := ra3) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl hop.1.2
  rw [k4, k7] at M
  iapply M $$ Ht H12 Hos He HF H0
  iintro %f %hx ⟨%os2, %hs2, H12, Hos, He, HF⟩ H0
  obtain ⟨hcfg, hrip, h41, hcs⟩ := hx
  rw [hra3] at hrip
  ihave HSt := mn_streams hs2.1 (mn_notOut hop.1.2) $$ HSt
  have j3 : (f .GPR)[3]! = fopenSlot := (hcs 3 (by simp [calleeSaved])).trans k3
  have j13 : (f .GPR)[13]! = a := (hcs 13 (by simp [calleeSaved])).trans k13
  have j15 : (f .GPR)[15]! = Gr[15]! := (hcs 15 (by simp [calleeSaved])).trans k15
  have j4 : (f .GPR)[4]! = S - 40 := by rw [h41]; bv_omega
  ihave H0 := mn_slot $$ H0
  ihave Hs := (mn_take 12 (by omega) hsl).2 $$ [HL H12 H0]
  · iframe HL H12 H0
  clear hcs h41 M hgpr e1 hG1 hG
  generalize hG : f .GPR = Gr0 at *
  xstep Hc
  xstep Hc
  have l4 : (f .GPR)[4]! = S - 40 := by rw [hgpr]; exact j4
  have l13 : (f .GPR)[13]! = a := by rw [hgpr]; exact j13
  have l3 : (f .GPR)[3]! = fopenSlot := by rw [hgpr]; exact j3
  have l15 : (f .GPR)[15]! = Gr[15]! := by rw [hgpr]; exact j15
  split at hrip
  · ihave HW := mnW_mk $$ Hos HSt He HA HH Hbn Hd Hsd
    iapply mn_big (pa := pf) (s := fname) hcfg hrip l4 l13 hal hsl hfp ha hfn $$ Hc HC Hn Hs HW HΦ1
  clear hzf hsf hpf hcf hof
  -- ftell(fp)
  ihave ⟨HL, H4, Hr⟩ := (mn_take 4 (by omega) hsl).1 $$ Hs
  ihave ⟨%w, Hr⟩ := mn_unslot $$ Hr
  rw [show S - 48 - BitVec.ofNat 64 (8 * 4) = S - 48 - 32 from rfl]
  clear_stale
  generalize hG : f .GPR = Gr1 at *
  xstep Hc
  have e1 := hgpr
  have a5 : (f .GPR)[4]! - 8 = S - 48 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, l4]; bv_omega
  obtain ⟨ra4, hra4⟩ : ∃ v : BitVec 64, v = 0x401133#64 := ⟨_, rfl⟩
  clear_stale
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hr writes (bytesOf 8 ra4)
  all_goals (try (rw [a5]))
  all_goals (try (subst hra4; mside))
  have k4 : (f .GPR)[4]! = S - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a5]
  have k7 : (f .GPR)[7]! = fopenSlot := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, l3]
  have k3 : (f .GPR)[3]! = fopenSlot := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, l3]
  have k13 : (f .GPR)[13]! = a := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, l13]
  have k15 : (f .GPR)[15]! = Gr[15]! := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, l15]
  ihave H0 : bytesQ (S - 48) (.own 1) rwPerm (qword ra4) $$ [Hr]
  · rw [← bytesOf_qword]; iexact Hr
  have M := ftell_spec (E := E) (Φ := Φ) (os := os2) (fd := fd) (u := 1) (af := 0)
    (ra := ra4) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl hs2.2
  rw [k4, k7] at M
  iapply M $$ Ht H4 Hos He HF H0
  iintro %f %hx ⟨%os3, %hs3, H4, Hos, He, HF⟩ H0
  obtain ⟨hcfg, hrip, h41, hcs⟩ := hx
  rw [hra4] at hrip
  ihave HSt := mn_streams hs3.1 (mn_notOut hs2.2) $$ HSt
  have j3 : (f .GPR)[3]! = fopenSlot := (hcs 3 (by simp [calleeSaved])).trans k3
  have j13 : (f .GPR)[13]! = a := (hcs 13 (by simp [calleeSaved])).trans k13
  have j15 : (f .GPR)[15]! = Gr[15]! := (hcs 15 (by simp [calleeSaved])).trans k15
  have j4 : (f .GPR)[4]! = S - 40 := by rw [h41]; bv_omega
  ihave H0 := mn_slot $$ H0
  ihave Hs := (mn_take 4 (by omega) hsl).2 $$ [HL H4 H0]
  · iframe HL H4 H0
  ihave HW := mn_mkW $$ Hos HSt He HA HH Hbn Hd Hsd
  iapply mn_sz hpr' hcfg hrip j4 j15 j13 j3 hal hsl hBE hp8 hpE hob.2.2.2 hfp hfn ha hs3.2 $$
    Hc HV HP HC HΦ HR Hn HF HW HGl Hcv HJ HD Hk Hs HS K

end op

end SafeJIT.X86.Sep
