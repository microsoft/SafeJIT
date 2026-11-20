import SafeJITX86.Jit.Xh14IcSites

/-! `gen_ic_check.constprop.0` (`0x40ce50`): the inlined `put32` loop appending the type tag. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] {os : OS}
variable {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
/-- The join point `0x40ceaa` of the `put32` loop: append the byte of `r13`, step `ebp`. -/
theorem xic_lj {Gr : Vector (BitVec 64) 16} {f : Regs} {s j b : Addr} {cap k : Nat} {bs : List Byte}
    {v13 : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40ceaa#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (h5 : Gr[5]! = BitVec.ofNat 64 (8 * k)) (h13 : Gr[13]! = v13) (hk : k < 4)
    (h7 : (f .GPR)[7]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length) (hlt : bs.length < cap)
    (hc : cap ≤ max 4096 (2 * (bs.length + 1))) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40ce50#64 xicCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f', ⌜xpPost (Gr.set! 5 (BitVec.ofNat 64 (8 * (k + 1)))) s (fun r => r = 0x40ceb7#64) f'⌝ -∗
        xjBuf j (bs ++ [v13.setWidth 8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  have h5f : (f .GPR)[5]! = BitVec.ofNat 64 (8 * k) := (hr 5 (by decide)).trans h5
  have h13f : (f .GPR)[13]! = v13 := (hr 13 (by decide)).trans h13
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hpb Hlen Hcap Bc K
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 1 (b + BitVec.ofNat 64 bs.length) vc]
  xstep Hc
  have hx5 : gpr32 f 5 = BitVec.ofNat 32 (8 * k) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h5f]
    all_goals (apply BitVec.eq_of_toNat_eq; simp; try omega)
  xstep Hc
  rw [hx5] at hgpr
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (bs.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f 0 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (rw [h3])
  all_goals try (rw [hl])
  all_goals try pside
  xstep Hc with Hb writes (bytesOf 1 (v13.setWidth 8))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h7, h2, h13f])
  all_goals try pside
  have hpost : xpPost (Gr.set! 5 (BitVec.ofNat 64 (8 * (k + 1)))) s (fun r => r = 0x40ceb7#64) f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      all_goals try exact hr _ (by decide)
      apply BitVec.eq_of_toNat_eq; simp; omega
  subst hl1
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ Hb
  rw [← xp_byte bs]
  iapply K $$ %f %hpost
  unfold xjBuf
  iexists b, cap
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [show (bs ++ [v13.setWidth 8]).length = bs.length + 1 by simp]
  iframe Hpb Hlen Hcap Bc




set_option maxHeartbeats 8000000 in
/-- One iteration of the `put32` loop (`0x40ce91`–`0x40ceb7`) appending byte `k` of `0xfffc`. -/
theorem xic_l {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {k : Nat} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40ce91#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (h5 : Gr[5]! = BitVec.ofNat 64 (8 * k)) (h14 : Gr[14]! = 0xfffc#64) (hk : k < 4)
    (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40ce50#64 xicCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xpPost ((Gr.set! 13 (xicV k)).set! 5 (BitVec.ofNat 64 (8 * (k + 1)))) s
          (fun r => r = 0x40ceb7#64) f'⌝ -∗
        slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j (bs ++ [(xicV k).setWidth 8]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  have h5f : (f .GPR)[5]! = BitVec.ofNat 64 (8 * k) := (hr 5 (by decide)).trans h5
  have h14f : (f .GPR)[14]! = 0xfffc#64 := (hr 14 (by decide)).trans h14
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW HB K
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 4 (j + 20#64) (BitVec.ofNat 32 cap),
    ptsN_eq_bytes 8 (j + 8#64) b]
  have hx14 : gpr32 f 14 = 0xfffc#32 := by simp only [gpr32, hG, h14f]; decide
  have hx5 : gpr32 f 5 = BitVec.ofNat 32 (8 * k) := by
    simp only [gpr32, hG, h5f]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [hx14] at hgpr
  have hx5' : gpr32 f 5 = BitVec.ofNat 32 (8 * k) := by
    rw [← hx5]; simp only [gpr32, hgpr, hG]; try simp (disch := decide) only [vector_set!_getElem!_ne]
  xstep Hc
  rw [hx5'] at hgpr
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3])
  all_goals try pside
  xstep Hc with Hpb (v := b)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3])
  all_goals try mside
  have hx13 : gpr32 f 13 = 0xfffc#32 := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; decide
  xstep Hc
  rw [hx13] at hgpr
  have hv : BitVec.setWidth 64 (0xfffc#32 >>> (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 (8 * k))) &&& 31#8)) = xicV k := by
    unfold xicV
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  rw [hv] at hgpr
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3])
  all_goals try pside
  rw [hx2] at hzf
  xstep Hc
  have hk4 : (f .GPR)[4]! = s := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact cs_sext_ofNat (by omega)
  have hk7 : (f .GPR)[7]! = b := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hG3 : (Gr.set! 13 (xicV k))[3]! = j := by
    simp (disch := decide) only [vector_set!_getElem!_ne, hj]
  have hG5 : (Gr.set! 13 (xicV k))[5]! = BitVec.ofNat 64 (8 * k) := by
    simp (disch := decide) only [vector_set!_getElem!_ne, h5]
  have hkr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = (Gr.set! 13 (xicV k))[i]! := (fun i hi => by
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        exact hr _ (by decide))
  clear hgpr
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases hc : bs.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    have hx : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
      simp only [gpr32, hk2]; apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    rw [hx] at hzf
    xstep Hc
    by_cases hz : bs.length = 0
    · rw [if_pos (by rw [hz]; decide)] at hrip
      xstep Hc
      xstep Hc
      xstep Hc
      iapply xic_lg1 (E := E) (Φ := Φ) (os := os) (Gr := Gr.set! 13 (xicV k)) (j := j) (b := b) (nc := 4096)
        (code := bs) hcfg hrip
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk4]) hG3
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk7])
        (fun i hi => by
          rw [← hkr i hi]
          simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp (disch := decide) only [hgpr, vector_set!_getElem!_ne])
        (by omega) (by omega) (by omega) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
      unfold xicJ
      iintro %f1 %b1 %cap1 %⟨⟨hc1, hr1, h41, hk1⟩, h71, h21, hlt1, hcap1⟩ Hs HW Hpb Hlen Hcap Bc
      iapply xic_lj (E := E) (Φ := Φ) (Gr := Gr.set! 13 (xicV k)) (k := k) (v13 := xicV k) hc1 hr1 h41 hG3 hk1
        hG5 (by simp (disch := decide) only [vector_set!_getElem!_self]) hk h71 h21 hlt1 hcap1 (by omega)
        $$ Hc Hpb Hlen Hcap Bc
      iintro %f2 %hp HB
      iapply K $$ %f2 %hp Hs HW HB
    · rw [if_neg (by
        have : BitVec.ofNat 32 bs.length ≠ 0 := by
          intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have h' : (BitVec.ofNat 32 bs.length == 0) = false := beq_eq_false_iff_ne.mpr this
        rw [h']; decide)] at hrip
      have hx2 : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
        simp only [gpr32, hgpr, hk2]; apply BitVec.eq_of_toNat_eq; simp
      xstep Hc
      rw [hx2] at hgpr
      have hy : gpr32 f 2 = BitVec.ofNat 32 (2 * bs.length) := by
        simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp; omega
      xstep Hc
      rw [hy] at hgpr
      iapply xic_lg1 (E := E) (Φ := Φ) (os := os) (Gr := Gr.set! 13 (xicV k)) (j := j) (b := b)
        (nc := 2 * bs.length) (code := bs) hcfg hrip
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk4]) hG3
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
            apply BitVec.eq_of_toNat_eq; simp; omega)
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
            exact cs_sext_ofNat (by omega))
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk7])
        (fun i hi => by
          rw [← hkr i hi]
          simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp (disch := decide) only [hgpr, vector_set!_getElem!_ne])
        (by omega) (by omega) (by omega) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
      unfold xicJ
      iintro %f1 %b1 %cap1 %⟨⟨hc1, hr1, h41, hk1⟩, h71, h21, hlt1, hcap1⟩ Hs HW Hpb Hlen Hcap Bc
      iapply xic_lj (E := E) (Φ := Φ) (Gr := Gr.set! 13 (xicV k)) (k := k) (v13 := xicV k) hc1 hr1 h41 hG3 hk1
        hG5 (by simp (disch := decide) only [vector_set!_getElem!_self]) hk h71 h21 hlt1 hcap1 (by omega)
        $$ Hc Hpb Hlen Hcap Bc
      iintro %f2 %hp HB
      iapply K $$ %f2 %hp Hs HW HB
  · have hne2 : (BitVec.ofNat 32 bs.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    iapply xic_lj (E := E) (Φ := Φ) (Gr := Gr.set! 13 (xicV k)) (k := k) (v13 := xicV k) hcfg hrip hk4 hG3 hkr
      hG5 (by simp (disch := decide) only [vector_set!_getElem!_self]) hk hk7 hk2 (by omega) (by omega) (by omega)
      $$ Hc Hpb Hlen Hcap Bc
    iintro %f2 %hp HB
    iapply K $$ %f2 %hp Hs HW HB

end SafeJIT.X86.Sep
