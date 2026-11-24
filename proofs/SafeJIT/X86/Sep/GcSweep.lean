import SafeJIT.X86.Sep.GcDrain
import SafeJIT.X86.Sep.Intf.Free

/-! `gc`'s sweep on x86 (`0x4050a8`–`0x405119`): free the mark stack, then walk `gc_objs`,
relinking the marked objects (clearing their mark bits) and freeing the others, counting the
kept ones. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds free_spec.Stmt]

section
variable {E : CoPset} {Φ : Byte → IP} {pm : Perm} {sp g15 : Addr} {M : MemF Kind} {L FS S : List Addr}

set_option hygiene false in
/-- A register fact from the `set!` chain in `hgpr`. -/
local macro "gcfact" : tactic => `(tactic| (
  rw [hgpr]
  try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  try first | rfl | decide | bv_omega | assumption))

theorem gcx_test1 (h : BitVec 64) : (BitVec.setWidth 8 h &&& 1#8 == 0) = (h &&& 1#64 == 0) := by
  bv_decide

theorem gcx_ja (h : BitVec 64) : (BitVec.ofBool (h.usubOverflow 1#64) = 0#1 ∧
    BitVec.ofBool (h - 1#64 == 0) = 0#1) ↔ 1#64 < h := by
  bv_decide

theorem gcx_jbe (h : BitVec 64) : (BitVec.ofBool (h.usubOverflow 1#64) = 1#1 ∨
    BitVec.ofBool (h - 1#64 == 0) = 1#1) ↔ ¬ 1#64 < h := by
  bv_decide

/-- After `call free` from `gc` (whose `RSP` is `sp - 40`). -/
theorem gc_free_call {f : Regs} {ra : Addr} (hcfg : Cfg f) (hrip : f .RIP = 0x40a030#64)
    (h4 : (f .GPR)[4]! = sp - 48) :
    ⊢ □ rtCtx pm -∗ allocW -∗ freeable (f .GPR)[7]! -∗ bytesAt (sp - 48) rwPerm (qword ra) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = ra ∧ (f' .GPR)[4]! = sp - 40 ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        allocW -∗ word8 (sp - 48) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC HA ⟨%n, %bs, Hb⟩ Hr K
  unfold rtCtx
  icases HC with ⟨-, #Ht, -⟩
  unfold allocW
  icases HA with ⟨%os, Hos, HS, He, HA⟩
  have Fx := free_spec (E := E) (Φ := Φ) (n := n) (bs := bs) (ra := ra) (dq' := .own 1)
    (pm' := rwPerm) rfl hcfg (by rw [hrip]; try rfl)
  rw [h4] at Fx
  iapply Fx $$ Ht HA Hb Hr
  iintro %f' %⟨hc, hr, h4', hk⟩ HA Hr
  iapply K $$ %f' %⟨hc, hr, by rw [h4', h4]; bv_omega, hk⟩ [Hos HS He HA]
  · iexists os; iframe
  rw [← bytesOf_qword]
  ihave Hr := ptsN_of_bytes $$ Hr
  iexists ra; iexact Hr


set_option maxHeartbeats 4000000 in
/-- `0x405103`: free the dead object `o` (at RBP), then go on to the next object (if RBX, its
GC header `h`, is above `1`). -/
theorem gc_sw_free {o h : BitVec 64} {Lr : List Addr} (hlt : 1#64 < h ↔ Lr ≠ []) :
    ⊢ codeAt 0x404f60#64 gcCode -∗ □ rtCtx pm -∗
      ∀ f, ⌜Cfg f ∧ f .RIP = 0x405103#64 ∧ (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[5]! = o ∧
          (f .GPR)[3]! = h⌝ -∗
      allocW -∗ word8 (sp - 48) -∗ freeable o -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = (if Lr = [] then 0x405111#64 else 0x4050e2#64) ∧
          (f' .GPR)[4]! = sp - 40 ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 7 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        allocW -∗ word8 (sp - 48) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC %f %⟨hcfg, hrip, h4, h5, h3⟩ HA Hw Ho K
  generalize hG : f .GPR = G0 at *
  xstep Hc
  have hs48 : (f .GPR)[4]! - 8 = sp - 48 := by gcfact
  icases Hw with ⟨%w, Hw⟩
  rw [ptsN_eq_bytes 8 (sp - 48) w]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40510b#64 := ⟨_, rfl⟩
  xstep Hc with Hw writes (bytesOf 8 ra1)
  all_goals try (rw [hs48])
  all_goals try (rw [show G0[4]! - 8 = sp - 48 by rw [h4]; bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  iapply gc_free_call hcfg hrip (by gcfact) $$ HC HA [Ho] Hw
  · rw [show (f .GPR)[7]! = o by gcfact]; iexact Ho
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ HA Hw
  subst hra1
  have g3 : (f2 .GPR)[3]! = h := by rw [hk2 3 (by decide) (by decide) (by decide) (by decide)]; gcfact
  have hk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 7 → (f2 .GPR)[i]! = G0[i]! := by
    intro i h0 h1 h2 h4 h7
    rw [hk2 i h0 h1 h2 h4, hgpr]
    simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr hrip hk2
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  simp only [hG2, g3] at hrip
  iapply K $$ %f %⟨hcfg, ?_, by rw [hgpr]; exact h42, fun i h0 h1 h2 h4 h7 => by
    rw [hgpr]; exact hk i h0 h1 h2 h4 h7⟩ HA Hw
  rw [hrip]
  by_cases hL : Lr = []
  · rw [if_pos hL, if_neg (by rw [gcx_ja, hlt]; simpa using hL)]
  · rw [if_neg hL, if_pos (by rw [gcx_ja, hlt]; exact hL)]


set_option maxHeartbeats 8000000 in
/-- One step of the sweep loop at `0x4050e2`, at the object `o` of `L = Ld ++ o :: Lr`: on to
the next object, or out of the loop. -/
theorem gc_sw_step {Lr Ld : List Addr} {o : Addr} (hok : GcOk M L FS) (hL : L = Ld ++ o :: Lr) :
    ⊢ codeAt 0x404f60#64 gcCode -∗ □ rtCtx pm -∗
      ∀ f, ⌜Cfg f ∧ f .RIP = 0x4050e2#64 ∧ (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[15]! = g15 ∧
          (f .GPR)[12]! = o ∧ (f .GPR)[13]! = gcx_linkA (keptL Ld S) ∧
          (f .GPR)[14]! = BitVec.ofNat 64 (keptL Ld S).length⌝ -∗
      allocW -∗ word8 (sp - 48) -∗ gcx_keptSeg M S (keptL Ld S) -∗ collE M (mhdr L S) S o -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = (if Lr = [] then 0x405111#64 else 0x4050e2#64) ∧
          (f' .GPR)[4]! = sp - 40 ∧ (f' .GPR)[15]! = g15 ∧ (f' .GPR)[12]! = gcHead Lr ∧
          (f' .GPR)[13]! = gcx_linkA (keptL (Ld ++ [o]) S) ∧
          (f' .GPR)[14]! = BitVec.ofNat 64 (keptL (Ld ++ [o]) S).length⌝ -∗
        allocW -∗ word8 (sp - 48) -∗ gcx_keptSeg M S (keptL (Ld ++ [o]) S) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC %f %⟨hcfg, hrip, h4, h15, h12, h13, h14⟩ HA Hw HK ⟨%k, %⟨hk, hc⟩, Ho⟩ K
  have hn := hok.1
  rw [hL] at hn
  have hoL : o ∈ L := by rw [hL]; simp
  have hal := hok.2.2.2.2 o hoL
  have hg : gcNext L o = gcHead Lr := by rw [hL]; exact gcx_gcNext_mid hn
  have hLr : gcHead Lr = 0#64 ↔ Lr = [] := by
    cases Lr with
    | nil => simp [gcHead]
    | cons q r =>
      have := (hok.2.2.2.2 q (by rw [hL]; simp)).2.1
      simp only [gcHead, List.head?_cons, Option.getD_some, reduceCtorEq, iff_false]
      intro h; rw [h] at this; simp at this
  have hlt : 1#64 < mhdr L S o ↔ Lr ≠ [] := by
    rw [ne_eq, ← hLr, mhdr, hg]
    apply gcx_hdr_lt
    · rcases gcNext_mem L o with h | h
      · rw [← hg, h]; rfl
      · rw [← hg]; have := (hok.2.2.2.2 _ h).1
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and]
        rw [show (15#64).toNat = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; simpa using this
    · rcases gcNext_mem L o with h | h
      · left; rw [← hg, h]; rfl
      · right; rw [← hg]; have := (hok.2.2.2.2 _ h).2.1; bv_omega
    · split <;> simp
  ihave ⟨H8, Ho⟩ := gcx_mEnt_hdr hc $$ Ho
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 8 (o - 8) (mhdr L S o)]
  xstep Hc with H8 (v := mhdr L S o)
  all_goals try rw [h12, show o + 18446744073709551608#64 = o - 8 by bv_omega]
  · simpa using (huser 0 (by simp [bytesOf])).canonical
  · rw [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf])
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [gcx_test1, mhdr_bit0 hok.2.2.2.2] at hrip
  have g3 : (f .GPR)[3]! = mhdr L S o := by gcfact
  have g5 : (f .GPR)[5]! = o := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h12]
  have g12 : (f .GPR)[12]! = gcHead Lr := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [mhdr_clear hok.2.2.2.2, hg]
  have g13 : (f .GPR)[13]! = gcx_linkA (keptL Ld S) := by gcfact
  have g14 : (f .GPR)[14]! = BitVec.ofNat 64 (keptL Ld S).length := by gcfact
  have g4 : (f .GPR)[4]! = sp - 40 := by gcfact
  have g15' : (f .GPR)[15]! = g15 := by gcfact
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  ihave Ho := Ho $$ %(mhdr L S) [H8]
  · rw [ptsN_eq_bytes]; iexact H8
  by_cases hs : o ∈ S
  · rw [if_pos hs, if_pos (by decide)] at hrip
    have hkk : keptL (Ld ++ [o]) S = keptL Ld S ++ [o] := by simp [keptL, List.filter_append, hs]
    have hnk : (keptL Ld S ++ [o]).Nodup := by
      rw [← hkk]; exact (List.Nodup.sublist (by simp) hn).filter _
    ihave ⟨%v, Hlk, Hks⟩ := gcx_kept_snoc hnk hk hc $$ [HK Ho]
    · iframe HK Ho
    have hKL : ∀ q ∈ keptL Ld S, q.toNat % 16 = 0 ∧ 16 ≤ q.toNat := fun q hq => by
      have := hok.2.2.2.2 q (by rw [hL]; simp [keptL] at hq ⊢; exact .inl hq.1)
      exact ⟨this.1, this.2.1⟩
    have hal8 := gcx_linkA_al hKL
    rw [ptsN_eq_bytes 8 (gcx_linkA (keptL Ld S)) v]
    xstep Hc with Hlk writes (bytesOf 8 o)
    all_goals try (simp only [g13, g5] at hdat hfit huser ⊢)
    all_goals try rw [BitVec.add_zero]
    · simpa using (huser 0 (by simp [bytesOf])).canonical
    · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp)
    · simpa using hdat.writable hfit rfl (n := 8) (off := 0) (by simp)
    · exact writes_store _
    · exact hdat.store (n := 8) (by simp) (by decide) _
    ihave HK := Hks $$ [Hlk]
    · rw [ptsN_eq_bytes]; iexact Hlk
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    rw [hkk]
    iapply K $$ %f %⟨hcfg, ?_, ?_, ?_, ?_, ?_, ?_⟩ HA Hw HK
    · rw [hrip, g3]
      by_cases hL : Lr = []
      · rw [if_pos hL, if_pos (by rw [gcx_jbe, hlt]; simpa using hL)]
      · rw [if_neg hL, if_neg (by rw [gcx_jbe, hlt]; simpa using hL)]
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g4
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g15'
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g12
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      rw [g5]; simp [gcx_linkA]; bv_omega
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rw [g14]; simp
  · rw [if_neg hs, if_neg (by decide)] at hrip
    have hkk : keptL (Ld ++ [o]) S = keptL Ld S := by simp [keptL, List.filter_append, hs]
    rw [hkk]
    unfold mEnt
    icases Ho with ⟨-, Hm, Hb, Hk⟩
    have hal' : o.toNat % 16 = 0 ∧ 16 ≤ o.toNat := ⟨hal.1, hal.2.1⟩
    cases k with
    | arr =>
      simp only [objMem, mBody, gcBlk]
      rw [ptsN_eq_bytes 4 o 1]
      xstep Hc with Hm (v := 1)
      all_goals try rw [g5, BitVec.add_zero]
      · simpa using (huser 0 (by simp [bytesOf])).canonical
      · exact hdat.load4 hfit
      · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])
      have hg0 : gpr32 f 0 = 1#32 := by rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rfl
      xstep Hc
      rw [hg0] at hzf
      xstep Hc
      rw [if_pos (by decide)] at hrip
      icases Hb with (%h | ⟨%vs, Hraw, -, -⟩)
      · cases h
      ihave ⟨%d, H16, Hd, Hrest⟩ := gcx_arr_any (p := o) (vs := vs) $$ Hraw
      rw [ptsN_eq_bytes 8 (o + 16#64) d]
      xstep Hc with H16 (v := d)
      all_goals try rw [hgpr]
      all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      all_goals try rw [g5]
      · simpa using (huser 0 (by simp [bytesOf])).canonical
      · rw [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit
      · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf])
      have hs48 : (f .GPR)[4]! - 8 = sp - 48 := by gcfact
      icases Hw with ⟨%w, Hw⟩
      rw [ptsN_eq_bytes 8 (sp - 48) w]
      obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x405150#64 := ⟨_, rfl⟩
      xstep Hc with Hw writes (bytesOf 8 ra1)
      all_goals try (rw [hs48])
      all_goals try (rw [show G1[4]! - 8 = sp - 48 by rw [g4]; bv_omega])
      all_goals try (subst hra1; mside)
      rw [bytesOf_qword ra1]
      iapply gc_free_call hcfg hrip (by gcfact) $$ HC HA [Hd] Hw
      · rw [show (f .GPR)[7]! = d by gcfact]; iexact Hd
      iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ HA Hw
      subst hra1
      have hk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 7 → (f2 .GPR)[i]! = G1[i]! := by
        intro i h0 h1 h2 h4 h7; rw [hk2 i h0 h1 h2 h4, hgpr]
        simp (disch := omega) only [vector_set!_getElem!_ne]
      have g23 : (f2 .GPR)[3]! = mhdr L S o := by rw [hk 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g3
      have g25 : (f2 .GPR)[5]! = o := by rw [hk 5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g5
      clear hgpr hrip hk2
      generalize hG2 : f2 .GPR = G2 at *
      xstep Hc with Hm (v := 1)
      all_goals try rw [g25, BitVec.add_zero]
      · simpa using (huser 0 (by simp [bytesOf])).canonical
      · exact hdat.load4 hfit
      · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])
      xstep Hc
      have hg0 : gpr32 f 0 = 1#32 := by rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rfl
      xstep Hc
      rw [hg0] at hzf
      xstep Hc
      try rw [if_neg (by decide)] at hrip
      ihave Hany := Hrest $$ [H16] [Hm]
      · iexact H16
      · simp only [objMem]; try rw [ptsN_eq_bytes]
        iexact Hm
      ihave Ho := gcx_blk_freeable hal' $$ [Hk Hany]
      · iframe Hk Hany
      iapply gc_sw_free hlt $$ Hc HC %f %⟨hcfg, hrip, by gcfact, by gcfact, by gcfact⟩ HA Hw Ho
      iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ HA Hw
      have hk' : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 7 → (f3 .GPR)[i]! = G1[i]! := by
        intro i h0 h1 h2 h4 h7; rw [hk3 i h0 h1 h2 h4 h7, hgpr]
        simp (disch := omega) only [vector_set!_getElem!_ne]; exact hk i h0 h1 h2 h4 h7
      iapply K $$ %f3 %⟨hcfg3, hrip3, h43, by rw [hk' 15 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g15',
        by rw [hk' 12 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g12,
        by rw [hk' 13 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g13,
        by rw [hk' 14 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g14⟩ HA Hw HK
    | str cs =>
      simp only [objMem, gcBlk]
      icases Hm with ⟨H0, H4, Hbs⟩
      rw [ptsN_eq_bytes 4 o 0]
      xstep Hc with H0 (v := 0)
      all_goals try rw [g5, BitVec.add_zero]
      · simpa using (huser 0 (by simp [bytesOf])).canonical
      · exact hdat.load4 hfit
      · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])
      have hg0 : gpr32 f 0 = 0#32 := by rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rfl
      xstep Hc
      rw [hg0] at hzf
      xstep Hc
      try rw [if_neg (by decide)] at hrip
      have hg0 : gpr32 f 0 = 0#32 := by rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rfl
      xstep Hc
      rw [hg0] at hzf
      xstep Hc
      try rw [if_neg (by decide)] at hrip
      ihave Hany := gcx_str_any (p := o) (cs := cs) $$ [H0 H4 Hbs]
      · simp only [objMem]; iframe H4 Hbs
        try rw [ptsN_eq_bytes]
        iexact H0
      ihave Ho := gcx_blk_freeable hal' $$ [Hk Hany]
      · iframe Hk Hany
      iapply gc_sw_free hlt $$ Hc HC %f %⟨hcfg, hrip, by gcfact, by gcfact, by gcfact⟩ HA Hw Ho
      iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ HA Hw
      have hk' : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 7 → (f3 .GPR)[i]! = G1[i]! := by
        intro i h0 h1 h2 h4 h7; rw [hk3 i h0 h1 h2 h4 h7, hgpr]
        simp (disch := omega) only [vector_set!_getElem!_ne]
      iapply K $$ %f3 %⟨hcfg3, hrip3, h43, by rw [hk' 15 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g15',
        by rw [hk' 12 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g12,
        by rw [hk' 13 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g13,
        by rw [hk' 14 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g14⟩ HA Hw HK
    | obj =>
      simp only [objMem, mBody, gcBlk]
      rw [ptsN_eq_bytes 4 o 4]
      xstep Hc with Hm (v := 4)
      all_goals try rw [g5, BitVec.add_zero]
      · simpa using (huser 0 (by simp [bytesOf])).canonical
      · exact hdat.load4 hfit
      · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])
      have hg0 : gpr32 f 0 = 4#32 := by rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rfl
      xstep Hc
      rw [hg0] at hzf
      xstep Hc
      try rw [if_neg (by decide)] at hrip
      have hg0 : gpr32 f 0 = 4#32 := by rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rfl
      xstep Hc
      rw [hg0] at hzf
      xstep Hc
      try rw [if_pos (by decide)] at hrip
      icases Hb with (%h | ⟨%sh, %ns, %vs, Hraw, -, -, -⟩)
      · cases h
      ihave ⟨%d, H16, Hd, Hrest⟩ := gcx_obj_any (p := o) (vs := vs) $$ Hraw
      rw [ptsN_eq_bytes 8 (o + 16#64) d]
      xstep Hc with H16 (v := d)
      all_goals try rw [hgpr]
      all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      all_goals try rw [g5]
      · simpa using (huser 0 (by simp [bytesOf])).canonical
      · rw [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit
      · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf])
      have hs48 : (f .GPR)[4]! - 8 = sp - 48 := by gcfact
      icases Hw with ⟨%w, Hw⟩
      rw [ptsN_eq_bytes 8 (sp - 48) w]
      obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x405145#64 := ⟨_, rfl⟩
      xstep Hc with Hw writes (bytesOf 8 ra1)
      all_goals try (rw [hs48])
      all_goals try (rw [show G1[4]! - 8 = sp - 48 by rw [g4]; bv_omega])
      all_goals try (subst hra1; mside)
      rw [bytesOf_qword ra1]
      iapply gc_free_call hcfg hrip (by gcfact) $$ HC HA [Hd] Hw
      · rw [show (f .GPR)[7]! = d by gcfact]; iexact Hd
      iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ HA Hw
      subst hra1
      have hk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 7 → (f2 .GPR)[i]! = G1[i]! := by
        intro i h0 h1 h2 h4 h7; rw [hk2 i h0 h1 h2 h4, hgpr]
        simp (disch := omega) only [vector_set!_getElem!_ne]
      have g23 : (f2 .GPR)[3]! = mhdr L S o := by rw [hk 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g3
      have g25 : (f2 .GPR)[5]! = o := by rw [hk 5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g5
      clear hgpr hrip hk2
      generalize hG2 : f2 .GPR = G2 at *
      xstep Hc
      ihave Hany := Hrest $$ [H16] [Hm]
      · iexact H16
      · simp only [objMem]; try rw [ptsN_eq_bytes]
        iexact Hm
      ihave Ho := gcx_blk_freeable hal' $$ [Hk Hany]
      · iframe Hk Hany
      iapply gc_sw_free hlt $$ Hc HC %f %⟨hcfg, hrip, by gcfact, by gcfact, by gcfact⟩ HA Hw Ho
      iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ HA Hw
      have hk' : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 7 → (f3 .GPR)[i]! = G1[i]! := by
        intro i h0 h1 h2 h4 h7; rw [hk3 i h0 h1 h2 h4 h7, hgpr]; exact hk i h0 h1 h2 h4 h7
      iapply K $$ %f3 %⟨hcfg3, hrip3, h43, by rw [hk' 15 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g15',
        by rw [hk' 12 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g12,
        by rw [hk' 13 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g13,
        by rw [hk' 14 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g14⟩ HA Hw HK
    | _ => cases hc



/-- The sweep loop from the object `o` of `L = Ld ++ o :: Lr` to its exit `0x405111`. -/
theorem gc_sw_loop (hok : GcOk M L FS) : ∀ (Lr Ld : List Addr) (o : Addr), L = Ld ++ o :: Lr →
    ⊢ codeAt 0x404f60#64 gcCode -∗ □ rtCtx pm -∗
      ∀ f, ⌜Cfg f ∧ f .RIP = 0x4050e2#64 ∧ (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[15]! = g15 ∧
          (f .GPR)[12]! = o ∧ (f .GPR)[13]! = gcx_linkA (keptL Ld S) ∧
          (f .GPR)[14]! = BitVec.ofNat 64 (keptL Ld S).length⌝ -∗
      allocW -∗ word8 (sp - 48) -∗ gcx_keptSeg M S (keptL Ld S) -∗
      ([∗list] q ∈ o :: Lr, collE M (mhdr L S) S q) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x405111#64 ∧ (f' .GPR)[4]! = sp - 40 ∧ (f' .GPR)[15]! = g15 ∧
          (f' .GPR)[13]! = gcx_linkA (keptL L S) ∧
          (f' .GPR)[14]! = BitVec.ofNat 64 (keptL L S).length⌝ -∗
        allocW -∗ word8 (sp - 48) -∗ gcx_keptSeg M S (keptL L S) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro Lr
  induction Lr with
  | nil =>
    intro Ld o hL
    iintro #Hc #HC %f %hf HA Hw HK Hl K
    ihave ⟨Ho, -⟩ := BigSepL.bigSepL_cons.1 $$ Hl
    iapply gc_sw_step (Lr := []) (Ld := Ld) (o := o) (sp := sp) (g15 := g15) hok hL $$ Hc HC %f %hf HA Hw HK Ho
    iintro %f' %⟨hc, hr, h4, h15, -, h13, h14⟩ HA Hw HK
    have e : keptL L S = keptL (Ld ++ [o]) S := by rw [hL]
    rw [e]
    iapply K $$ %f' %⟨hc, by rw [hr, if_pos rfl], h4, h15, h13, h14⟩ HA Hw HK
  | cons o' Lr ih =>
    intro Ld o hL
    iintro #Hc #HC %f %hf HA Hw HK Hl K
    ihave ⟨Ho, Hl⟩ := BigSepL.bigSepL_cons.1 $$ Hl
    iapply gc_sw_step (Lr := o' :: Lr) (Ld := Ld) (o := o) (sp := sp) (g15 := g15) hok hL $$ Hc HC %f %hf HA Hw HK Ho
    iintro %f' %⟨hc, hr, h4, h15, h12, h13, h14⟩ HA Hw HK
    iapply ih (Ld ++ [o]) o' (by rw [hL]; simp) $$ Hc HC %f'
      %⟨hc, by rw [hr, if_neg (List.cons_ne_nil _ _)], h4, h15, by rw [h12]; rfl, h13, h14⟩ HA Hw HK Hl K


end

variable (E Φ sp g15 M L) in
/-- The sweep's exit `0x405121` (after clearing the last kept object's link), with the
sweep's result `swDone` and the mark stack's globals. -/
abbrev swK (S0 : List Addr) : IP := iprop(∀ (f : Regs) (S : List Addr),
  ⌜Cfg f ∧ f .RIP = 0x405121#64 ∧ (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[15]! = g15 ∧
    (∀ p ∈ S0, p ∈ S)⌝ -∗
  slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗ (HG.γh ↪●MAP M) -∗ swDone M L S -∗
  word8 gcCapA -∗ word8 gcNA -∗ word8 gcStkA -∗
  WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

section
variable {E : CoPset} {Φ : Byte → IP} {pm : Perm} {sp g15 : Addr} {M : MemF Kind} {L FS : List Addr}

set_option hygiene false in
local macro "gcfact" : tactic => `(tactic| (
  rw [hgpr]
  try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  try first | rfl | decide | bv_omega | assumption))

set_option maxHeartbeats 8000000 in
/-- **The sweep** from the drain loop's exit `0x4050a8`. -/
theorem gc_sweep {S0 : List Addr} (hok : GcOk M L FS) :
    ⊢ codeAt 0x404f60#64 gcCode -∗ □ rtCtx pm -∗ ptsN gcObjsA (.own 1) rwPerm 8 (gcHead L) -∗
      swK E Φ sp g15 M L S0 -∗ drK E Φ sp g15 M L S0 := by
  iintro #Hc #HC Hg K %f %S %d %⟨hcfg, hrip, h4, h15, h7, hS0⟩ Hs Hw HA Hγ Hm Hstk
  ihave ⟨Hl, Hrest⟩ := gcx_heap_split hok $$ Hm
  unfold mstkD
  icases Hstk with ⟨%cap, %rest, %-, Hcap, Hn, Hsk, Hb⟩
  ihave Hb := mblock_freeable $$ Hb
  generalize hG : f .GPR = G0 at *
  have hs48 : G0[4]! - 8 = sp - 48 := by rw [h4]; bv_omega
  icases Hw with ⟨%w, Hw⟩
  rw [ptsN_eq_bytes 8 (sp - 48) w]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4050ad#64 := ⟨_, rfl⟩
  xstep Hc with Hw writes (bytesOf 8 ra1)
  all_goals try (rw [hs48])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  iapply gc_free_call hcfg hrip (by gcfact) $$ HC HA [Hb] Hw
  · rw [show (f .GPR)[7]! = d by gcfact]; iexact Hb
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ HA Hw
  subst hra1
  have g15' : (f2 .GPR)[15]! = g15 := by rw [hk2 15 (by decide) (by decide) (by decide) (by decide)]; gcfact
  clear hgpr hrip hk2
  generalize hG2 : f2 .GPR = G2 at *
  rw [ptsN_eq_bytes 8 gcObjsA (gcHead L)]
  xstep Hc with Hg (v := gcHead L)
  · rw [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit
  · have h := hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf]); simp at h; exact h
  xstep Hc
  xstep Hc
  rcases L with _ | ⟨o, Lr⟩
  · rw [if_pos (by decide)] at hrip
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc with Hg writes (bytesOf 8 (0#64 : BitVec 64))
    all_goals try rw [show (4379384#64 : BitVec 64) = gcObjsA from rfl]
    · simpa using (huser 0 (by simp [bytesOf])).canonical
    · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp)
    · simpa using hdat.writable hfit rfl (n := 8) (off := 0) (by simp)
    · exact writes_store _
    · exact hdat.store (n := 8) (by simp) (by decide) _
    iapply K $$ %f2 %S %⟨hcfg, hrip, by gcfact, by gcfact, hS0⟩ Hs Hw HA Hγ [Hg Hrest] [Hcap] [Hn] [Hsk]
    · iapply gcx_swDone_nil; iframe Hrest; rw [ptsN_eq_bytes]; iexact Hg
    · iexists _; iexact Hcap
    · iexists _; iexact Hn
    · iexists _; iexact Hsk
  · have ho0 : gcHead (o :: Lr) ≠ 0 := by
      have := (hok.2.2.2.2 o (by simp)).2.1
      show o ≠ 0; intro h; rw [h] at this; simp at this
    rw [if_neg (by rw [beq_eq_false_iff_ne.2 ho0]; decide)] at hrip
    xstep Hc
    xstep Hc
    xstep Hc
    have hga : gcx_linkA (keptL [] S) = 4379384#64 := rfl
    iapply gc_sw_loop (L := o :: Lr) (S := S) (sp := sp) (g15 := g15) hok Lr [] o rfl $$ Hc HC %f2
      %⟨hcfg, hrip, by gcfact, by gcfact, by gcfact, by rw [hga]; gcfact, by gcfact⟩ HA Hw [Hg] Hl
    · iapply gcx_keptSeg_nil; rw [ptsN_eq_bytes]; iexact Hg
    iintro %f3 %⟨hcfg3, hrip3, h43, h153, h133, h143⟩ HA Hw HK
    have hnK : (keptL (o :: Lr) S).Nodup := hok.1.filter _
    ihave ⟨%v, Hlk, Hk⟩ := gcx_kept_final hnK $$ HK
    have hKL : ∀ q ∈ keptL (o :: Lr) S, q.toNat % 16 = 0 ∧ 16 ≤ q.toNat := fun q hq =>
      let h := hok.2.2.2.2 q (List.mem_filter.1 hq).1; ⟨h.1, h.2.1⟩
    have hal8 := gcx_linkA_al hKL
    clear hgpr
    generalize hG3 : f3 .GPR = G3 at *
    xstep Hc
    rw [ptsN_eq_bytes 8 (gcx_linkA (keptL (o :: Lr) S)) v]
    xstep Hc with Hlk writes (bytesOf 8 (0#64 : BitVec 64))
    all_goals try (simp only [hgpr] at hdat hfit huser ⊢)
    all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h133] at hdat hfit huser ⊢
    all_goals try rw [BitVec.add_zero]
    · simpa using (huser 0 (by simp [bytesOf])).canonical
    · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp)
    · simpa using hdat.writable hfit rfl (n := 8) (off := 0) (by simp)
    · exact writes_store _
    · exact hdat.store (n := 8) (by simp) (by decide) _
    ihave ⟨Hg, Hk⟩ := Hk $$ [Hlk]
    · rw [ptsN_eq_bytes]; iexact Hlk
    iapply K $$ %f3 %S %⟨hcfg, hrip, by gcfact, by gcfact, hS0⟩ Hs Hw HA Hγ [Hg Hk Hrest] [Hcap] [Hn] [Hsk]
    · unfold swDone; iframe Hg Hk Hrest
    · iexists _; iexact Hcap
    · iexists _; iexact Hn
    · iexists _; iexact Hsk

end

end SafeJIT.X86.Sep
