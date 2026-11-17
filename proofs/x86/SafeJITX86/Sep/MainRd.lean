/-
`main` reading the script (`0x401156`): `xmalloc`, `fread`, NUL-terminate, `fclose`, as on
RV64 (`SafeJIT.Sep.MainTail`).
-/
import SafeJITX86.Sep.MainTail
import SafeJITX86.Sep.LeafPtsN

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `rtWorld` at a given OS state. -/
abbrev mnW (os : OS) : IP := iprop(osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗ heapInv ∗
  bnAt &x#64 ∗ anyBytes &edig#64 780 ∗ sdWorld)

theorem mnW_close {os : OS} : mnW os ⊢ rtWorld := by
  unfold rtWorld; iintro H; iexists os; iexact H

theorem mnW_mk {os : OS} : ⊢ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ heapInv -∗
    bnAt &x#64 -∗ anyBytes &edig#64 780 -∗ sdWorld -∗ rtWorld := by
  unfold rtWorld; iintro H1 H2 H3 H4 H5 H6 H7 H8; iexists os; iframe

theorem mn_sub0 {a b : BitVec 64} (h : a - b = 0) : b = a := by bv_omega

section rd
variable [SafeJIT.Holds usage_spec.Stmt] [SafeJIT.Holds fprintf_spec.Stmt]
  [SafeJIT.Holds perror_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
  [SafeJIT.Holds fflush_spec.Stmt] [SafeJIT.Holds xmalloc_spec.Stmt]
  [SafeJIT.Holds fread_spec.Stmt] [SafeJIT.Holds fclose_spec.Stmt]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
/-- `0x401156`: read the `n`-byte script from the stream `fp` into a fresh block, NUL-terminate
it, close the stream, then `mn_cp`. -/
theorem mn_rd {E : CoPset} {Φ : Byte → IP} {f : Regs} {S ra : Addr} {dq' : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {pm pf : Perm} {Ee B a fp n : Addr} {ob fname : List Byte}
    {os : OS} {fd u af : BitVec 32}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x401156#64)
    (h4 : (f .GPR)[4]! = S - 40) (h15 : (f .GPR)[15]! = Gr[15]!)
    (h13 : (f .GPR)[13]! = a) (h3 : (f .GPR)[3]! = fp) (h5 : (f .GPR)[5]! = n)
    (hn : n.toNat ≤ 2 ^ 30)
    (hal : S.toNat % 16 = 8) (hsl : 8 * (mW + 6) ≤ S.toNat)
    (hBE : Ee - 0x800000#64 = B) (hB : B.toNat % 8 = 0) (hE : B.toNat + 0x800000 = Ee.toNat)
    (hob : ob.getD 14 0 = 0) (hfp : pf.r = true) (hfn : fname.length < 2 ^ 47) (ha : a ≠ 0)
    (hfd : FileFd os fd) :
    ⊢ codeAt 0x401030#64 mnCode -∗ □ VC -∗ □ CP -∗ □ rtCtx pm -∗ □ (∀ b, Φ b) -∗ □ vmRo Ee ob -∗
      □ cstrQ a .discard pf fname -∗ fileAt fp fd u af 0 -∗ mnW os -∗ globalsInv -∗ cpVars -∗
      joinSt 0 -∗ cdIs 0 -∗ slots B 0x100000 -∗ slots (mnLo S) (mW + 1) -∗
      mnSaved S Gr -∗ mnK E Φ S ra dq' pm' Gr -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HV #HP #HC #HΦ #HR #Hn HF ⟨Hos, HSt, He, HA, HH, Hbn, Hd, Hsd⟩ HGl Hcv HJ HD Hk Hs HS K
  ihave #Ht := rtCtx_text $$ HC
  ihave #HRt := rtCtx_rt $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HΦ1 := HΦ $$ %(1 : Byte)
  have hm := mn_mW
  -- xmalloc(n + 1)
  ihave ⟨HL, H16, Hr⟩ := (mn_take 16 (by omega) hsl).1 $$ Hs
  ihave ⟨%w, Hr⟩ := mn_unslot $$ Hr
  rw [show S - 48 - BitVec.ofNat 64 (8 * 16) = S - 48 - 128 from rfl]
  generalize hG : f .GPR = Gr0 at *
  xstep Hc
  have e1 := hgpr
  have a5 : (f .GPR)[4]! - 8 = S - 48 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40115f#64 := ⟨_, rfl⟩
  clear_stale
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals (try (rw [a5]))
  all_goals (try (subst hra1; mside))
  have k4 : (f .GPR)[4]! = S - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a5]
  have k7 : (f .GPR)[7]! = n + 1#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h5]
  have k3 : (f .GPR)[3]! = fp := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  have k5 : (f .GPR)[5]! = n := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h5]
  have k13 : (f .GPR)[13]! = a := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h13]
  have k15 : (f .GPR)[15]! = Gr[15]! := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h15]
  ihave H0 : bytesQ (S - 48) (.own 1) rwPerm (qword ra1) $$ [Hr]
  · rw [← bytesOf_qword]; iexact Hr
  have M := xmalloc_spec (E := E) (Φ := Φ) (os := os) (pm := pm) (ra := ra1) (dq' := .own 1)
    (pm' := rwPerm) hcfg hrip rfl hpm
  rw [k4, k7] at M
  iapply M $$ Ht HRt HΦ1 H16 Hos HSt He HA H0
  iintro %f %hx ⟨Hm, HA, H16, Hos, HSt, He⟩ H0
  obtain ⟨hcfg, hrip, h41, hcs⟩ := hx
  rw [hra1] at hrip
  have j3 : (f .GPR)[3]! = fp := (hcs 3 (by simp [calleeSaved])).trans k3
  have j5 : (f .GPR)[5]! = n := (hcs 5 (by simp [calleeSaved])).trans k5
  have j13 : (f .GPR)[13]! = a := (hcs 13 (by simp [calleeSaved])).trans k13
  have j15 : (f .GPR)[15]! = Gr[15]! := (hcs 15 (by simp [calleeSaved])).trans k15
  have j4 : (f .GPR)[4]! = S - 40 := by rw [h41]; bv_omega
  have hxs : xmSize (n + 1#64) = n.toNat + 1 := by
    unfold xmSize; rw [if_neg (by bv_omega)]; bv_omega
  rw [hxs]
  ihave H0 := mn_slot $$ H0
  ihave Hs := (mn_take 16 (by omega) hsl).2 $$ [HL H16 H0]
  · iframe HL H16 H0
  clear hcs h41 M hgpr e1 hG1 hG
  generalize hp : (f .GPR)[0]! = p at *
  unfold mblock
  icases Hm with ⟨%hmb, -, -, HB⟩
  ihave ⟨HB, H1⟩ := (bytesAt_replicate_add p n.toNat 1).1 $$ HB
  -- fread(p, 1, n, fp)
  ihave ⟨HL, H8, Hr⟩ := (mn_take 8 (by omega) hsl).1 $$ Hs
  ihave ⟨%w, Hr⟩ := mn_unslot $$ Hr
  rw [show S - 48 - BitVec.ofNat 64 (8 * 8) = S - 48 - 64 from rfl]
  generalize hG : f .GPR = Gr0 at *
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have e1 := hgpr
  have a5 : (f .GPR)[4]! - 8 = S - 48 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, j4]; bv_omega
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x401175#64 := ⟨_, rfl⟩
  clear_stale
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hr writes (bytesOf 8 ra2)
  all_goals (try (rw [a5]))
  all_goals (try (subst hra2; mside))
  have k4 : (f .GPR)[4]! = S - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a5]
  have k1 : (f .GPR)[1]! = fp := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, j3]
  have k2 : (f .GPR)[2]! = n := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, j5]
  have k6 : (f .GPR)[6]! = 1#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k7 : (f .GPR)[7]! = p := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hp]
  have k12 : (f .GPR)[12]! = p := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hp]
  have k3 : (f .GPR)[3]! = fp := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, j3]
  have k5 : (f .GPR)[5]! = n := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, j5]
  have k13 : (f .GPR)[13]! = a := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, j13]
  have k15 : (f .GPR)[15]! = Gr[15]! := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, j15]
  ihave H0 : bytesQ (S - 48) (.own 1) rwPerm (qword ra2) $$ [Hr]
  · rw [← bytesOf_qword]; iexact Hr
  have M := fread_spec (E := E) (Φ := Φ) (os := os) (fd := fd) (u := u) (af := af) (p := rwPerm)
    (bs := List.replicate n.toNat 0) (ra := ra2) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl hfd rfl
    (by rw [k6, k2]; simp) (by rw [k6, k2]; simp; omega)
  rw [k4, k1, k7] at M
  iapply M $$ Ht H8 Hos He HF HB H0
  iintro %f %hx ⟨%os1, %bs', %⟨hsk, hbl⟩, H8, Hos, He, HF, HB⟩ H0
  obtain ⟨hcfg, hrip, h41, hcs⟩ := hx
  rw [hra2] at hrip
  ihave HSt := mn_streams hsk.1 (mn_notOut hfd) $$ HSt
  have j3 : (f .GPR)[3]! = fp := (hcs 3 (by simp [calleeSaved])).trans k3
  have j5 : (f .GPR)[5]! = n := (hcs 5 (by simp [calleeSaved])).trans k5
  have j12 : (f .GPR)[12]! = p := (hcs 12 (by simp [calleeSaved])).trans k12
  have j13 : (f .GPR)[13]! = a := (hcs 13 (by simp [calleeSaved])).trans k13
  have j15 : (f .GPR)[15]! = Gr[15]! := (hcs 15 (by simp [calleeSaved])).trans k15
  have j4 : (f .GPR)[4]! = S - 40 := by rw [h41]; bv_omega
  ihave H0 := mn_slot $$ H0
  ihave Hs := (mn_take 8 (by omega) hsl).2 $$ [HL H8 H0]
  · iframe HL H8 H0
  clear hcs h41 M hgpr e1 hG1 hG
  generalize hG : f .GPR = Gr0 at *
  xstep Hc
  xstep Hc
  have hbn : bs'.length = n.toNat := by simpa using hbl
  by_cases hr : Gr0[0]! ≠ n
  · have hne : (n - Gr0[0]! == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro h; exact hr (mn_sub0 h)
    rw [if_pos (by rw [j5, hne]; rfl)] at hrip
    ihave HW := mnW_mk $$ Hos HSt He HA HH Hbn Hd Hsd
    iapply mn_perr (pa := pf) (s := fname) hcfg hrip (by rw [hgpr]; exact j4)
      (by rw [hgpr]; exact j13) hal hsl hfp hfn $$ Hc HC Hn Hs HW
    iapply HΦ
  simp only [ne_eq, Decidable.not_not] at hr
  rw [if_neg (by rw [j5, hr, show (n - n == 0) = true by simp]; decide)] at hrip
  -- buf[n] = 0
  rw [show List.replicate 1 (0 : Byte) = bytesOf 1 (0 : BitVec (8 * 1)) from rfl,
    show BitVec.ofNat 64 n.toNat = n by simp]
  xstep Hc with H1 writes (bytesOf 1 (0 : BitVec (8 * 1)))
  all_goals try (rw [j12, j5])
  all_goals try pside
  ihave HB : bytesAt p rwPerm (bs' ++ [0]) $$ [HB H1]
  · iapply (bytesQ_append _ _ _).2; iframe HB
    rw [show p + BitVec.ofNat 64 bs'.length = p + n by rw [hbn]; simp]
    rw [show ([0] : List Byte) = bytesOf 1 (0 : BitVec (8 * 1)) from rfl]; iexact H1
  have hxp := hmb
  clear hzf hsf hpf hcf hof
  -- fclose(fp)
  ihave ⟨HL, H10, Hr⟩ := (mn_take 10 (by omega) hsl).1 $$ Hs
  ihave ⟨%w, Hr⟩ := mn_unslot $$ Hr
  rw [show S - 48 - BitVec.ofNat 64 (8 * 10) = S - 48 - 80 from rfl]
  xstep Hc
  have e1 := hgpr
  have a5 : (f .GPR)[4]! - 8 = S - 48 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, j4]; bv_omega
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40118b#64 := ⟨_, rfl⟩
  clear_stale
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hr writes (bytesOf 8 ra3)
  all_goals (try (rw [a5]))
  all_goals (try (subst hra3; mside))
  have k4 : (f .GPR)[4]! = S - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a5]
  have k7 : (f .GPR)[7]! = fp := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, j3]
  have k12 : (f .GPR)[12]! = p := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, j12]
  have k13 : (f .GPR)[13]! = a := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, j13]
  have k15 : (f .GPR)[15]! = Gr[15]! := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, j15]
  ihave H0 : bytesQ (S - 48) (.own 1) rwPerm (qword ra3) $$ [Hr]
  · rw [← bytesOf_qword]; iexact Hr
  have M := fclose_spec (E := E) (Φ := Φ) (os := os1) (fd := fd) (u := u) (af := af)
    (ra := ra3) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl
  rw [k4, k7] at M
  iapply M $$ Ht H10 Hos He HF H0
  iintro %f %hx ⟨%os2, %u2, %hon, H10, Hos, He, -⟩ H0
  obtain ⟨hcfg, hrip, h41, hcs⟩ := hx
  rw [hra3] at hrip
  ihave HSt := mn_streams hon (mn_notOut hsk.2) $$ HSt
  have j12 : (f .GPR)[12]! = p := (hcs 12 (by simp [calleeSaved])).trans k12
  have j13 : (f .GPR)[13]! = a := (hcs 13 (by simp [calleeSaved])).trans k13
  have j15 : (f .GPR)[15]! = Gr[15]! := (hcs 15 (by simp [calleeSaved])).trans k15
  have j4 : (f .GPR)[4]! = S - 40 := by rw [h41]; bv_omega
  ihave H0 := mn_slot $$ H0
  ihave Hs := (mn_take 10 (by omega) hsl).2 $$ [HL H10 H0]
  · iframe HL H10 H0
  ihave HW := mnW_mk $$ Hos HSt He HA HH Hbn Hd Hsd
  iapply mn_cp hpr' hcfg hrip j4 j15 j13 j12 hal hsl hBE hB hE hob hfp hfn ha (by omega) (by omega)
    (by omega) $$ Hc HV HP HC HΦ HR Hn HB Hcv Hk Hs HW HGl HJ HD HS K

end rd

end SafeJIT.X86.Sep
