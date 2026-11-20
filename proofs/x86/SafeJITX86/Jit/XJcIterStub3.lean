import SafeJITX86.Jit.XJcIterStub2

/-! # One iteration of `jit_compile`'s main loop: the deopt stub, part 3

`0x40f26e` → `0x40ec2d`: `jump_back(j, deopt_exit)` and `patch_here(j, over)`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

omit G in
theorem xji_set4_eq (l : List Byte) (a : Nat) (v : BitVec 32) : xjSet4 l a v = Jit.xjSet4 l a v := rfl

omit G in
theorem xji_sw4 (x : BitVec 64) (y : BitVec 32) (h : x.setWidth 32 = y) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (x + 4#64))).setWidth 32 = y + 4#32 := by
  subst h; bv_decide

section
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 4000000 in
/-- The `branch_fwd` call at `0x40f280`. -/
theorem xji_bfcall {E : CoPset} {Φ : Byte → IP} {g : Regs} {os : OS} {pm : Perm} {S : Addr}
    {bs : List Byte} {w0 : BitVec (8 * 8)}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40f280#64) (h4 : (g .GPR)[4]! = S) (hS : S.toNat % 16 = 0)
    (hsl : 2056 ≤ S.toNat) (h7 : (g .GPR)[7]! = S + 0x60#64)
    (h6 : (g .GPR)[6]!.setWidth 32 = 0xffffffff#32) (hl : bs.length + 16 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x40f1e0#64 xjiStCode -∗ slots (S - 312#64) 38 -∗
      bytesQ (S - 8#64) (.own 1) rwPerm (bytesOf 8 w0) -∗ xjOs os -∗ xjBuf (S + 0x60#64) bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40f285#64 ∧ (g' .GPR)[4]! = S ∧
          (g' .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (bs.length + 1) ∧
          ∀ i ∈ calleeSaved, (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        slots (S - 312#64) 39 -∗ xjOs os -∗ xjBuf (S + 0x60#64) (bs ++ Jit.branchFwdB none) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ #Hc Hs38 H0 Hos Hbuf K
  ihave ⟨Hs14, Hs24⟩ := (slots_split (b := S - 200#64) 14 24 (by bv_omega)).1 $$ Hs38
  generalize hG : g .GPR = G0 at *
  have hs8 : G0[4]! - 8 = S - 8#64 := by rw [h4]; rfl
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40f285#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra2)
  all_goals try (rw [hs8])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have M := branch_fwd_spec (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm) (os := os)
    (pm := pm) (j := S + 0x60#64) (bs := bs) (cc := none) hcfg hrip rfl
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]) (by simp) (by omega)
  rw [h4c, show S - 8#64 - 192 = S - 200#64 by bv_omega] at M
  have hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  iapply M $$ HR HΦ Hs24 Hos Hbuf H0
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3'⟩ ⟨%hax, Hs24, Hos, Hbuf⟩ H0
  subst hra2
  ihave H0 := xji_slot $$ H0
  rw [List.length_append, xji_bfB_length, show bs.length + 5 - 4 = bs.length + 1 by omega] at hax
  iapply K $$ %f3 %⟨hcfg3, hrip3, by rw [h43]; bv_omega, hax, fun i hi => (hk3' i hi).trans (hk i hi)⟩
    [Hs14 Hs24 H0] Hos Hbuf
  iapply (slots_split (b := S - 8#64) 38 1 (by bv_omega)).2
  isplitl [Hs14 Hs24]
  · iapply (slots_split (b := S - 200#64) 14 24 (by bv_omega)).2
    iframe
  · iexact H0

set_option maxHeartbeats 8000000 in
/-- The rest of the stub (`0x40f26e` → `0x40ec2d`). -/
theorem xji_st3 {E : CoPset} {Φ : Byte → IP} {g : Regs} {os : OS} {pm : Perm} {S pmp : Addr}
    {bs : List Byte} {P : List Int} {L de ep : Nat}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40f26e#64) (h4 : (g .GPR)[4]! = S) (hS : S.toNat % 16 = 0)
    (hsl : 2056 ≤ S.toNat) (h5 : (g .GPR)[5]! = BitVec.ofNat 64 (L + 1)) (hL : L + 5 ≤ bs.length)
    (hl : bs.length + 64 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x40f1e0#64 xjiStCode -∗ slots (S - 312#64) 39 -∗ xjOs os -∗
      xjBuf (S + 0x60#64) bs -∗ xjDE (S + 0x60#64) de ep -∗ xjPcMap (S + 0x60#64) pmp P -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40ec2d#64 ∧ (g' .GPR)[4]! = S ∧ (g' .GPR)[1]! = pmp ∧
          ∀ i ∈ calleeSaved, i ≠ 5 → i ≠ 13 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        slots (S - 312#64) 39 -∗ xjOs os -∗
        xjBuf (S + 0x60#64) (Jit.xjSet4 (Jit.xjSet4 (bs ++ Jit.branchFwdB none) (bs.length + 1)
          (Jit.relTo (bs.length + 1) de)) (L + 1) (Jit.relTo (L + 1) (bs.length + 5))) -∗
        xjDE (S + 0x60#64) de ep -∗ xjPcMap (S + 0x60#64) pmp P -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ #Hc Hs Hos Hbuf Hde Hpm K
  ihave ⟨Hs38, Hs1⟩ := (slots_split (b := S - 8#64) 38 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 8 (S - 8#64) w0]
  unfold xjDE
  icases Hde with ⟨Hd, He⟩
  rw [show S + 0x60#64 + 48#64 = S + 144#64 by bv_omega, ptsN_eq_bytes 4 (S + 144#64) (BitVec.ofNat 32 de)]
  generalize hG : g .GPR = G0 at *
  xstep Hc
  xstep Hc
  have e1 := hgpr
  have q4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hd (v := BitVec.ofNat 32 de)
  all_goals try rw [q4]
  all_goals try pside
  have hk1 : ∀ i ∈ calleeSaved, i ≠ 13 → (f .GPR)[i]! = G0[i]! := by
    intro i hi h13
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega |
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have r13 : gpr32 f 13 = BitVec.ofNat 32 de := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  iapply xji_bfcall (bs := bs) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q4]) hS hsl
    (by rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
    (by rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by omega) $$ HR HΦ Hc Hs38 H0 Hos Hbuf
  iintro %f3 %⟨hcfg3, hrip3, h43, hax, hk3⟩ Hs Hos Hbuf
  have h13a : (f3 .GPR)[13]! = BitVec.setWidth 64 (BitVec.ofNat 32 de) := by
    rw [hk3 13 (by simp [calleeSaved]), hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have h5a : (f3 .GPR)[5]! = BitVec.ofNat 64 (L + 1) := by
    rw [hk3 5 (by simp [calleeSaved]), hk1 5 (by simp [calleeSaved]) (by decide), h5]
  have hkk : ∀ i ∈ calleeSaved, i ≠ 13 → (f3 .GPR)[i]! = G0[i]! := fun i hi h => (hk3 i hi).trans (hk1 i hi h)
  clear hk1 hk3 r13 hgpr e1 q4 hrip hcfg hG1
  unfold xjBuf
  icases Hbuf with ⟨%b, %cap, %⟨hcap, hbl⟩, Hb8, Hl, Hcp, Hg⟩
  ihave ⟨%hbc, Hg⟩ := xjf_gbuf_len $$ Hg
  rw [show S + 96#64 + 8#64 = S + 104#64 by bv_omega, ptsN_eq_bytes 8 (S + 104#64) b,
    show S + 96#64 + 16#64 = S + 112#64 by bv_omega,
    ptsN_eq_bytes 4 (S + 112#64) (BitVec.ofNat 32 (bs ++ Jit.branchFwdB none).length)]
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc
  xstep Hc
  have t0 : gpr32 f 0 = BitVec.ofNat 32 (bs.length + 1) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hax
  have t2 : gpr32 f 2 = BitVec.ofNat 32 (bs.length + 5) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [xji_sw4 _ _ hax]; all_goals (apply BitVec.eq_of_toNat_eq; simp <;> omega)
  have t13 : gpr32 f 13 = BitVec.ofNat 32 de := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h13a]
    apply BitVec.eq_of_toNat_eq; simp
  have e2 := hgpr
  xstep Hc
  have t2' : gpr32 f 2 = BitVec.ofNat 32 (bs.length + 5) := by
    rw [← t2]; simp only [gpr32]; rw [hgpr, e2]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have t13' : gpr32 f 13 = BitVec.ofNat 32 de := by
    rw [← t13]; simp only [gpr32]; rw [hgpr, e2]; simp (disch := decide) only [vector_set!_getElem!_ne]
  xstep Hc
  have q4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h43
  generalize hG4 : f .GPR = G4 at *
  have e4 := hgpr
  xstep Hc with Hb8 (v := b)
  all_goals try rw [q4]
  all_goals try pside
  xstep Hc
  have r0 : (f .GPR)[0]! = b + BitVec.ofNat 64 (bs.length + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [e4]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [t0, cs_sext_ofNat (by omega), BitVec.add_comm]
  have r1 : (f .GPR)[1]! = 0#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [e4]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
  have r13 : gpr32 f 13 = Jit.relTo (bs.length + 1) de := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [e4]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [t13', t2', ← xji_relTo]; apply BitVec.eq_of_toNat_eq; simp
  have f2 : (f .GPR)[2]! = b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have f4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q4
  have f5 : (f .GPR)[5]! = BitVec.ofNat 64 (L + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [e4]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5a
  have fk : ∀ i ∈ calleeSaved, i ≠ 13 → (f .GPR)[i]! = G0[i]! := by
    intro i hi h13
    have := hkk i hi h13
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e4]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega |
      (simp (disch := decide) only [vector_set!_getElem!_ne]; exact this)
  have hbl' : (bs ++ Jit.branchFwdB none).length = bs.length + 5 := by simp [xji_bfB_length]
  iapply xji_p4B (a := bs.length + 1) (bs := bs ++ Jit.branchFwdB none) (cap := cap) hcfg hrip r0 r1 r13
    (by omega) hbc $$ Hc Hg
  iintro %g1 %⟨hc1, hr1, -, hk1⟩ Hg
  have u2 : (g1 .GPR)[2]! = b := (hk1 2 (by decide) (by decide) (by decide)).trans f2
  have u4 : (g1 .GPR)[4]! = S := (hk1 4 (by decide) (by decide) (by decide)).trans f4
  have u5 : (g1 .GPR)[5]! = BitVec.ofNat 64 (L + 1) := (hk1 5 (by decide) (by decide) (by decide)).trans f5
  have uk : ∀ i ∈ calleeSaved, i ≠ 13 → (g1 .GPR)[i]! = G0[i]! := fun i hi h =>
    (hk1 i (by simp [calleeSaved] at hi; omega) (by simp [calleeSaved] at hi; omega)
      (by simp [calleeSaved] at hi; omega)).trans (fk i hi h)
  clear fk f2 f4 f5 hk1 r0 r1 r13 e4 e2 hgpr t0 t2 t13 t2' t13' hkk h13a hax
  rw [xji_set4_eq]
  generalize hG5 : g1 .GPR = G5 at *
  xstep Hc with Hl (v := BitVec.ofNat 32 (bs ++ Jit.branchFwdB none).length)
  all_goals try rw [u4]
  all_goals try pside
  have t6 : gpr32 f 6 = BitVec.ofNat 32 (bs.length + 5) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [hbl']; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  have t0 : gpr32 f 0 = BitVec.ofNat 32 (L + 5) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [xji_sw4 _ (BitVec.ofNat 32 (L + 1))]
    all_goals first | (apply BitVec.eq_of_toNat_eq; simp <;> omega) | (rw [u5]; apply BitVec.eq_of_toNat_eq; simp <;> omega)
  xstep Hc
  xstep Hc
  have t6' : gpr32 f 6 = BitVec.ofNat 32 (bs.length + 5) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hbl']; apply BitVec.eq_of_toNat_eq; simp
  have t0' : gpr32 f 0 = BitVec.ofNat 32 (L + 5) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [xji_sw4 _ (BitVec.ofNat 32 (L + 1))]
    all_goals first | (apply BitVec.eq_of_toNat_eq; simp <;> omega) | (rw [u5]; apply BitVec.eq_of_toNat_eq; simp <;> omega)
  xstep Hc
  have r5 : (f .GPR)[5]! = b + BitVec.ofNat 64 (L + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [u5, u2, BitVec.add_comm]
  have r1 : (f .GPR)[1]! = 0#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have r6 : gpr32 f 6 = Jit.relTo (L + 1) (bs.length + 5) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [t6', t0', ← xji_relTo]; apply BitVec.eq_of_toNat_eq; simp
  have f4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact u4
  have fk : ∀ i ∈ calleeSaved, i ≠ 5 → i ≠ 13 → (f .GPR)[i]! = G0[i]! := by
    intro i hi h5 h13
    have := uk i hi h13
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega |
      (simp (disch := decide) only [vector_set!_getElem!_ne]; exact this)
  iapply xji_p4C (a := L + 1) (cap := cap)
    (bs := Jit.xjSet4 (bs ++ Jit.branchFwdB none) (bs.length + 1) (Jit.relTo (bs.length + 1) de))
    hcfg hrip r5 r1 r6 (by simp only [Jit.xjSet4_length]; omega) (by simp only [Jit.xjSet4_length]; omega) $$ Hc Hg
  iintro %g2 %⟨hc2, hr2, -, hk2⟩ Hg
  have v4 : (g2 .GPR)[4]! = S := (hk2 4 (by decide) (by decide) (by decide)).trans f4
  have vk : ∀ i ∈ calleeSaved, i ≠ 5 → i ≠ 13 → (g2 .GPR)[i]! = G0[i]! := fun i hi h5 h13 =>
    (hk2 i h5 (by simp [calleeSaved] at hi; omega) (by simp [calleeSaved] at hi; omega)).trans (fk i hi h5 h13)
  clear fk f4 r5 r1 r6 t6 t0 t6' t0' hgpr hk2 uk u2 u4 u5
  unfold xjPcMap
  icases Hpm with ⟨Hp8, Hm⟩
  rw [show S + 96#64 + 24#64 = S + 120#64 by bv_omega, ptsN_eq_bytes 8 (S + 120#64) pmp, xji_set4_eq]
  generalize hG6 : g2 .GPR = G6 at *
  xstep Hc with Hp8 (v := pmp)
  all_goals try rw [v4]
  all_goals try pside
  xstep Hc
  iapply K $$ %f %⟨hcfg, hrip, by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact v4,
      by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self],
      fun i hi h5 h13 => by
        have := vk i hi h5 h13
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rw [hgpr]
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega |
          (simp (disch := decide) only [vector_set!_getElem!_ne]; exact this)⟩
    [Hs] [Hos] [Hb8 Hl Hcp Hg] [Hd He] [Hp8 Hm]
  · iexact Hs
  · iexact Hos
  · iexists b, cap
    simp only [Jit.xjSet4_length, List.length_append, xji_bfB_length]
    simp only [List.length_append, xji_bfB_length] at hcap hbl
    isplitr
    · ipureintro; exact ⟨hcap, hbl⟩
    rw [ptsN_eq_bytes 8 (S + 104#64) b, ptsN_eq_bytes 4 (S + 112#64) (BitVec.ofNat 32 (bs.length + 5))]
    iframe
  · iframe
  · iframe

end

end SafeJIT.X86.Sep
