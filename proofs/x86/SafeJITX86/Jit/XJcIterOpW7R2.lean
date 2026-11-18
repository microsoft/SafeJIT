import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpW7B
import SafeJITX86.Jit.XJcIterStub1

/-! # `xji_case` for `RETURN`, part 2 (`0x40c0a5` → `0x40b720`)

`patch_to(j, branch_fwd(j, CC_ALWAYS), j.epilogue)`. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

omit G in
theorem xjo7_set4_eq (l : List Byte) (a : Nat) (v : BitVec 32) : xjSet4 l a v = Jit.xjSet4 l a v := rfl

/-- The buffer pointer and the bytes of `xjBuf`. -/
theorem xjo7_buf {j : Addr} {bs : List Byte} :
    xjBuf j bs ⊢ ∃ (b : Addr) (cap : Nat), ⌜bs.length ≤ cap⌝ ∗ bytesAt (j + 8#64) rwPerm (bytesOf 8 b) ∗
      gbuf b cap bs ∗ (∀ bs', ⌜bs'.length = bs.length⌝ -∗ bytesAt (j + 8#64) rwPerm (bytesOf 8 b) -∗
        gbuf b cap bs' -∗ xjBuf j bs') := by
  unfold xjBuf
  iintro ⟨%b, %cap, %hc, Hp, Hl, Hcp, Hg⟩
  ihave ⟨%hl, Hg⟩ := xp_gbuf_len $$ Hg
  rw [ptsN_eq_bytes 8 (j + 8#64) b]
  iexists b, cap
  isplitr
  · ipureintro; exact hl
  iframe Hp Hg
  iintro %bs' %he Hp Hg
  iexists b, cap
  rw [he]
  isplitr
  · ipureintro; exact hc
  ihave Hp := ptsN_of_bytes $$ Hp
  iframe

section
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 8000000 in
theorem xjo7_ret2 {E : CoPset} {Φ : Byte → IP} {g : Regs} {os : OS} {pm : Perm}
    {S pmp : Addr} {R : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x40c0a5#64) (h4 : (g .GPR)[4]! = S - 16#64)
    (hl : R.buf.length + 5 < 2 ^ 27) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 264#64) 33 -∗ xjOs os -∗ xjSt (S + 0x60#64) pmp R -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40b720#64 ∧ (f' .GPR)[4]! = S ∧
          gpr32 f' 0 = BitVec.ofNat 32 R.guards.length ∧
          ∀ i ∈ [3, 12, 13, 14], (f' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        slots (S - 264#64) 33 -∗ xjOs os -∗
        xjSt (S + 0x60#64) pmp { R with buf := (Jit.xjSet4 (R.buf ++ Jit.branchFwdB none) (R.buf.length + 1)
          (Jit.relTo (R.buf.length + 1) R.epilogue)) } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ Hs Hos Hst K
  ihave #Hc := (rtCtx_text.trans xjo7_ret_code) $$ HR
  ihave ⟨He, Kep⟩ := xjo7_epi $$ Hst
  have L := xjo7_layc (S := S) 33 3 24 (by decide) (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs24, ⟨%wa, Ha⟩, Hz⟩ := L $$ Hs
  generalize hG : g .GPR = G0 at *
  xstep Hc
  xstep Hc
  xstep Hc with He (v := BitVec.ofNat 32 R.epilogue)
  all_goals try (rw [h4, show S - 16#64 + 164#64 = S + 0x60#64 + 52#64 by bv_omega])
  all_goals try pside
  ihave Hst := Kep $$ He
  ihave ⟨HB, Kst⟩ := xjo5_st_buf $$ Hst
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40c0bb#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra1)
  all_goals try (rw [h4, show S - 16#64 - 8 = S - 24#64 by bv_omega]; subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = match (none : Option Nat) with
      | none => 0xffffffff#32 | some c => BitVec.ofNat 32 c := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; rfl
  have h5c : gpr32 f 5 = BitVec.ofNat 32 R.epilogue := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have hk1 : ∀ i ∈ [3, 12, 13, 14], (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := branch_fwd_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (os := os) (pm := pm)
    (j := S + 0x60#64) (bs := R.buf) (cc := none) hcfg hrip rfl (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega)
    h7c h6c (by simp) (by omega)
  rw [h4c, show S - 24#64 - 192 = S - 216#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs24 Hos HB Ha
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%hax, Hs24, Hos, HB⟩ Ha
  subst hra1
  ihave Ha := xji_slot $$ Ha
  ihave Hs25 := (slots_split (a := S - 216#64) (b := S - 24#64) 24 1 (by bv_omega)).2 $$ [Hs24 Ha]
  · iframe
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega]
  ihave ⟨Hc1, Hc2⟩ := (slots_split (a := S - 16#64) (b := S - 8#64) 1 1 (by bv_omega)).1 $$ Hz
  ihave ⟨%w1, Hc1⟩ := xjo5_cell $$ Hc1
  ihave ⟨%w2, Hc2⟩ := xjo5_cell $$ Hc2
  ihave ⟨%b, %cap, %hcap, Hpb, Hg, Kb⟩ := xjo7_buf $$ HB
  clear M hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  have h42' : G2[4]! = S - 16#64 := by rw [h42]; bv_omega
  have h52 : gpr32 f2 5 = BitVec.ofNat 32 R.epilogue := by
    simp only [gpr32] at h5c ⊢; rw [hG2, hk2 5 (by decide)]; exact h5c
  have hk2' : ∀ i ∈ [3, 12, 13, 14], G2[i]! = G0[i]! := by
    intro i hi
    have hi' : i ∈ calleeSaved := by
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> decide
    rw [hk2 i hi', hk1 i hi]
  simp only [gpr32] at h52
  rw [hG2] at h52
  clear hk2 hk1 h5c h7c h6c h4c
  have hbl : (R.buf ++ Jit.branchFwdB none).length = R.buf.length + 5 := by simp [Jit.branchFwdB]; rfl
  rw [hbl] at hax hcap
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  xstep Hc with Hpb (v := b)
  all_goals try (rw [h42', show S - 16#64 + 120#64 = S + 0x60#64 + 8#64 by bv_omega])
  all_goals try pside
  have e4 := hgpr
  xstep Hc with Hc1 (v := w1)
  all_goals try (rw [h42'])
  all_goals try pside
  have e5 := hgpr
  xstep Hc
  have e6 := hgpr
  xstep Hc with Hc2 (v := w2)
  all_goals try (rw [h42', show S - 16#64 + 8 = S - 8#64 by bv_omega])
  all_goals try pside
  have hsx := cs_sext_ofNat (a := R.buf.length + 5 - 4) (by omega)
  have q0 : (f .GPR)[0]! = b + BitVec.ofNat 64 (R.buf.length + 1) := by
    simp only [gpr32, hgpr, e6, e5, e4, e3, e2, e1]
    simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [hax, hsx, show R.buf.length + 5 - 4 = R.buf.length + 1 by omega]; bv_omega
  have q1 : (f .GPR)[1]! = 0#64 := by
    simp only [gpr32, hgpr, e6, e5, e4, e3, e2, e1]
    simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; try rfl
  have q5 : gpr32 f 5 = Jit.relTo (R.buf.length + 1) R.epilogue := by
    rw [← xji_relTo]
    simp only [gpr32, hgpr, e6, e5, e4, e3, e2, e1]
    simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [h52]
    generalize G2[0]! = x at hax ⊢
    have hx := congrArg BitVec.toNat hax
    have hxl := x.isLt
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub, BitVec.toNat_add] at hx ⊢
    omega
  have q4 : (f .GPR)[4]! = S := by
    simp only [hgpr, e6, e5, e4, e3, e2, e1]
    simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h42']; bv_omega
  have qk : ∀ i ∈ [3, 12, 13, 14], (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk2' i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    simp only [hgpr, e6, e5, e4, e3, e2, e1, ← this]
    rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  have rk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 5 → i ≠ 15 → (f .GPR)[i]! = G2[i]! := by
    intro i _ _ _ _ _ _
    simp only [hgpr, e6, e5, e4, e3, e2, e1]
    simp (disch := omega) only [vector_set!_getElem!_ne]
  clear e1 e2 e3 e4 e5 e6
  iapply (xjo7_p4 (a := R.buf.length + 1) (bs := R.buf ++ Jit.branchFwdB none) hcfg hrip q0 q1 q5
    (by rw [hbl]; omega) (by rw [hbl]; exact hcap)) $$ Hc Hg
  iintro %g4 %⟨c4, p4, -, e4⟩ Hg
  rw [xjo7_set4_eq]
  ihave HB := Kb $$ %(Jit.xjSet4 (R.buf ++ Jit.branchFwdB none) (R.buf.length + 1)
    (Jit.relTo (R.buf.length + 1) R.epilogue)) %(by simp) Hpb Hg
  ihave Hst := Kst $$ HB
  ihave ⟨Hn, Hst⟩ := xjo5_ng $$ Hst
  rw [show S + 0x60#64 + 312#64 = S + 0x198#64 by bv_omega]
  have q4' : (g4 .GPR)[4]! = S := by rw [e4 4 (by decide) (by decide) (by decide)]; exact q4
  have qk' : ∀ i ∈ [3, 12, 13, 14], (g4 .GPR)[i]! = G0[i]! := by
    intro i hi
    have h0 : i ≠ 0 := by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; omega
    have h1 : i ≠ 1 := by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; omega
    have h2 : i ≠ 2 := by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; omega
    rw [e4 i h0 h1 h2]; exact qk i hi
  clear e4 qk rk q0 q1 q5 hgpr
  generalize hG4 : g4 .GPR = G4 at *
  xstep Hc with Hn (v := BitVec.ofNat 32 R.guards.length)
  all_goals try (rw [q4'])
  all_goals try pside
  have e7 := hgpr
  xstep Hc
  have r4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q4']
  have r0 : gpr32 f 0 = BitVec.ofNat 32 R.guards.length := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have rk : ∀ i ∈ [3, 12, 13, 14], (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := qk' i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, ← this]
    rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  ihave Hst := Hst $$ Hn
  ihave Hc1 := xjo5_uncell $$ Hc1
  ihave Hc2 := xjo5_uncell $$ Hc2
  ihave Hz := (slots_split (a := S - 16#64) (b := S - 8#64) 1 1 (by bv_omega)).2 $$ [Hc1 Hc2]
  · iframe
  have U := xjo7_unlayc (S := S) 33 3 24 (by decide) (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega] at U
  ihave Hs := U $$ [Hs0 Hs25 Hz]
  · iframe
  iapply K $$ %f %⟨hcfg, hrip, r4, r0, rk⟩ Hs Hos Hst

end

end SafeJIT.X86.Sep
