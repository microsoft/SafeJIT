import SafeJITX86.Jit.XG.StubA

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xst_rel (a M : Nat) : BitVec.ofNat 32 M - BitVec.ofNat 32 (a + 4) = Jit.relTo a M := by
  rw [Jit.relTo, ← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast]
  apply BitVec.eq_of_toInt_eq
  simp only [BitVec.toInt_sub, BitVec.toInt_ofInt]
  push_cast
  rw [Int.bmod_sub_bmod, Int.sub_bmod_bmod]
  congr 1

theorem xst_vk {gs : List Nat} {vs : List (BitVec 32)} {k : Nat} (hk : k < gs.length)
    (hvl : vs.length = 64) (hN : gs.length ≤ 64) (hvs : vs.take gs.length = gs.map (BitVec.ofNat 32)) :
    vs[k]'(by omega) = BitVec.ofNat 32 gs[k] := by
  have := List.getElem_of_eq hvs (i := k) (by simp; omega)
  simpa [List.getElem_take] using this

variable [G : EngineGS]

set_option maxHeartbeats 4000000 in
/-- One guard at `0x40c9d8`: patch guard `k` to `M`. -/
theorem xst_giter {E : CoPset} {Φ : Byte → IP} {g : Regs} {gs : List Nat} {vs : List (BitVec 32)} {k M : Nat}
    {bs : List Byte} {cap : Nat} {b j : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40c9d8#64) (h3 : (g .GPR)[3]! = j)
    (h8 : (g .GPR)[8]! = BitVec.ofNat 64 k) (hk : k < gs.length) (hN : gs.length ≤ 64)
    (hvl : vs.length = 64) (hvs : vs.take gs.length = gs.map (BitVec.ofNat 32))
    (hgk : gs[k] + 4 ≤ bs.length) (hM : M < 2 ^ 31) (hbl : bs.length < 2 ^ 31) (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x40c9a0#64 xstCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 M) -∗ bytesAt (j + 56#64) rwPerm (xjI32 vs) -∗
      ptsN (j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 gs.length) -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = (if k + 1 = gs.length then 0x40ca0c#64 else 0x40c9d8#64) ∧
          (g' .GPR)[3]! = j ∧ (g' .GPR)[8]! = BitVec.ofNat 64 (k + 1) ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → i ≠ 7 → i ≠ 8 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 M) -∗ bytesAt (j + 56#64) rwPerm (xjI32 vs) -∗
        ptsN (j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 gs.length) -∗
        gbuf b cap (xafSet4 bs gs[k] (Jit.relTo gs[k] M)) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hb8 Hl Hv Hng Hb K
  generalize hG : g .GPR = G0 at *
  have hkv : k < vs.length := by omega
  have hgk31 : gs[k] < 2 ^ 31 := by omega
  ihave ⟨Hg, Kv⟩ := xaf_ints_get k hkv $$ Hv
  rw [xst_vk hk hvl hN hvs, ptsN_eq_bytes 4 (j + 56#64 + _)]
  have hadr : G0[3]! + G0[8]! <<< 2#2 + 56#64 = j + 56#64 + BitVec.ofNat 64 (4 * k) := by
    rw [h3, h8]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  xstep Hc with Hg (v := BitVec.ofNat 32 gs[k])
  all_goals try rw [hadr]
  all_goals try pside
  have r0 : (f .GPR)[0]! = BitVec.ofNat 64 gs[k] := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact cs_sext_ofNat hgk31
  ihave Hv := Kv $$ Hg
  rw [ptsN_eq_bytes 4 (j + 16#64)]
  xstep Hc with Hl (v := BitVec.ofNat 32 M)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [h3])
  all_goals try rw [h3]
  all_goals try pside
  have t7 : gpr32 f 7 = BitVec.ofNat 32 M := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; simp
  xstep Hc
  xstep Hc
  have t2 : gpr32 f 2 = BitVec.ofNat 32 (gs[k] + 4) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat hgk31]; apply BitVec.eq_of_toNat_eq; simp
  have t7' : gpr32 f 7 = BitVec.ofNat 32 M := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    simp
  simp only [gpr32] at t2 t7'
  xstep Hc
  have q0 : (f .GPR)[0]! = BitVec.ofNat 64 gs[k] := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [cs_sext_ofNat hgk31]
  have q1 : (f .GPR)[1]! = 0#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; done
  have q7 : gpr32 f 7 = Jit.relTo gs[k] M := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [t7', t2]; first | exact xst_rel _ _ | (simp; exact xst_rel _ _)
  have q3 : (f .GPR)[3]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h3
  have qk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 7 → (f .GPR)[i]! = G0[i]! := by
    intro i _ _ _ _; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  iapply (xst_p4A hcfg hrip q3 q0 q1 q7 hgk hc) $$ Hc Hb8 Hb
  iintro %g1 %⟨c1, p1, a1, e1⟩ Hb8 Hb
  have s3 : (g1 .GPR)[3]! = j := by rw [e1 3 (by decide) (by decide) (by decide) (by decide), q3]
  have s8 : (g1 .GPR)[8]! = BitVec.ofNat 64 k := by
    rw [e1 8 (by decide) (by decide) (by decide) (by decide), qk 8 (by decide) (by decide) (by decide) (by decide), h8]
  have sk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → i ≠ 7 → (g1 .GPR)[i]! = G0[i]! := by
    intro i h0 h1 h2 h6 h7; rw [e1 i h0 h1 h2 h6, qk i h0 h1 h2 h7]
  clear e1 qk
  generalize hG1 : g1 .GPR = G1 at *
  xstep Hc
  have c8 : gpr32 f 8 = BitVec.ofNat 32 (k + 1) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [s8]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have r8 : (f .GPR)[8]! = BitVec.ofNat 64 (k + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [s8]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have r3 : (f .GPR)[3]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact s3
  have rk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → i ≠ 7 → i ≠ 8 → (f .GPR)[i]! = G0[i]! := by
    intro i _ _ _ _ _ _; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact sk i ‹_› ‹_› ‹_› ‹_› ‹_›
  simp only [gpr32] at c8
  clear hgpr
  generalize hF : f .GPR = F1 at *
  rw [ptsN_eq_bytes 4 (j + 312#64)]
  xstep Hc with Hng (v := BitVec.ofNat 32 gs.length)
  all_goals try rw [r3]
  all_goals try pside
  xstep Hc
  simp only [gpr32, hF, c8] at hrip
  have hr' : f .RIP = if k + 1 = gs.length then 0x40ca0c#64 else 0x40c9d8#64 := by
    rw [hrip]; by_cases hR : k + 1 = gs.length
    · rw [if_neg (mt (xaf_gt (by omega) (by omega)).1 (by omega)), if_pos hR]
    · rw [if_neg hR, if_pos ((xaf_gt (by omega) (by omega)).2 (by omega))]
  iapply K $$ %f %⟨hcfg, hr', by rw [hgpr]; exact r3, by rw [hgpr]; exact r8,
    fun i a0 a1 a2 a6 a7 a8 => by rw [hgpr]; exact rk i a0 a1 a2 a6 a7 a8⟩ Hb8 Hl Hv Hng Hb

theorem xstPA_drop (bs : List Byte) (M : Nat) (gs : List Nat) (k : Nat) (hk : k < gs.length) :
    xstPA bs M (gs.drop k) = xstPA (xafSet4 bs gs[k] (Jit.relTo gs[k] M)) M (gs.drop (k + 1)) := by
  rw [List.drop_eq_getElem_cons hk]; rfl

/-- The guard loop from guard `k` to its exit `0x40ca0c`. -/
theorem xst_gloop {E : CoPset} {Φ : Byte → IP} {gs : List Nat} {vs : List (BitVec 32)} {M L cap : Nat}
    {b j : Addr} (hN : gs.length ≤ 64) (hvl : vs.length = 64)
    (hvs : vs.take gs.length = gs.map (BitVec.ofNat 32)) (hgs : ∀ x ∈ gs, x + 4 ≤ L)
    (hM : M < 2 ^ 31) (hL : L < 2 ^ 31) (hc : L ≤ cap) :
    ∀ (m k : Nat) (bs : List Byte) (g : Regs), k + m + 1 = gs.length → bs.length = L →
    Cfg g → g .RIP = 0x40c9d8#64 → (g .GPR)[3]! = j → (g .GPR)[8]! = BitVec.ofNat 64 k →
    ⊢ codeAt 0x40c9a0#64 xstCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 M) -∗ bytesAt (j + 56#64) rwPerm (xjI32 vs) -∗
      ptsN (j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 gs.length) -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40ca0c#64 ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → i ≠ 7 → i ≠ 8 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 M) -∗ bytesAt (j + 56#64) rwPerm (xjI32 vs) -∗
        ptsN (j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 gs.length) -∗
        gbuf b cap (xstPA bs M (gs.drop k)) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro m
  induction m with
  | zero =>
    intro k bs g hk hbl hcfg hrip h3 h8
    iintro #Hc Hb8 Hl Hv Hng Hb K
    have hgk := hgs gs[k] (List.getElem_mem (by omega))
    iapply (xst_giter (k := k) hcfg hrip h3 h8 (by omega) hN hvl hvs (by omega) hM (by omega) (by omega)) $$
      Hc Hb8 Hl Hv Hng Hb
    iintro %g1 %⟨c1, p1, -, -, e1⟩ Hb8 Hl Hv Hng Hb
    rw [if_pos (by omega)] at p1
    rw [xstPA_drop _ _ _ k (by omega), List.drop_eq_nil_of_le (by omega), xstPA]
    iapply K $$ %g1 %⟨c1, p1, e1⟩ Hb8 Hl Hv Hng Hb
  | succ m ih =>
    intro k bs g hk hbl hcfg hrip h3 h8
    iintro #Hc Hb8 Hl Hv Hng Hb K
    have hgk := hgs gs[k] (List.getElem_mem (by omega))
    iapply (xst_giter (k := k) hcfg hrip h3 h8 (by omega) hN hvl hvs (by omega) hM (by omega) (by omega)) $$
      Hc Hb8 Hl Hv Hng Hb
    iintro %g1 %⟨c1, p1, q3, q8, e1⟩ Hb8 Hl Hv Hng Hb
    rw [if_neg (by omega)] at p1
    rw [xstPA_drop _ _ _ k (by omega)]
    iapply (ih (k + 1) _ g1 (by omega) (by rw [xaf_set4_length]; exact hbl) c1 p1 q3 q8) $$
      Hc Hb8 Hl Hv Hng Hb
    iintro %g2 %⟨c2, p2, e2⟩ Hb8 Hl Hv Hng Hb
    iapply K $$ %g2 %⟨c2, p2, fun i a0 a1 a2 a6 a7 a8 => by
      rw [e2 i a0 a1 a2 a6 a7 a8, e1 i a0 a1 a2 a6 a7 a8]⟩ Hb8 Hl Hv Hng Hb

omit G in
theorem xst_bfl : (Jit.branchFwdB none).length = 5 := rfl

/-- The code after the deopt jump and the two patches. -/
def xstFin (B : List Byte) (de o : Nat) : List Byte :=
  let L3 := B ++ Jit.branchFwdB none
  xafSet4 (xafSet4 L3 (L3.length - 4) (Jit.relTo (L3.length - 4) de)) o (Jit.relTo o L3.length)

section
variable [SafeJIT.Holds branch_fwd_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- From `0x40ca32` (after the second `LI`): the jump to the deopt exit, the patches and the
epilogue. -/
theorem xst_tail {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s4 : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {o : Nat}
    (hn : 44 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40ca32#64) (h4 : (f .GPR)[4]! = sp - 24)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 o) (ho : o + 4 ≤ s4.buf.length) (hl : s4.buf.length + 16 < 2 ^ 29)
    (hk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true) :
    ⊢ codeAt 0x40c9a0#64 xstCode -∗ gP e Φ -∗ xgW e (n - 3) (sp - 24) s4 -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        { s4 with buf := xstFin s4.buf s4.deoptExit o })) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW P1 P2 P3 Hr Hk
  generalize hG : f .GPR = G0 at *
  ihave ⟨%b, %cap, %vs, %⟨hc1, hc2, hg1, hv1, hv2, ht⟩, Hb8, Hl, Hb, Hv, Hng, Hde, Kc⟩ := xst_open $$ HW
  rw [ptsN_eq_bytes 4 (e.j + 48#64)]
  xstep Hc with Hde (v := BitVec.ofNat 32 s4.deoptExit)
  all_goals try rw [h3]
  all_goals try pside
  ihave HW := Kc $$ %s4.buf %rfl Hb8 Hl Hb Hv Hng Hde
  have e12 : gpr32 f 12 = BitVec.ofNat 32 s4.deoptExit := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; simp
  xstep Hc
  xstep Hc
  -- call branch_fwd
  rw [show n - 3 = n - 4 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 24 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ca43#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 24 - 8 := by xreg; rw [h4]
  have hce : XGC e f &branch_fwd#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3⟩
  ihave HS := branch_fwd_g (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f) (s := s4) (cc := none)
    hce (by omega) (by xreg; rfl) (by simp) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, hx⟩ HW
  rw [Jit.jexec_branchFwdB] at hx ⊢
  dsimp only at hx ⊢
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact h3
  have g5 : (f2 .GPR)[5]! = BitVec.ofNat 64 o := by rw [hk2 5 (by decide)]; xreg; exact h5
  have g12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 s4.deoptExit := by
    rw [hk2 12 (by decide)]; xreg; simp
  have gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5' h12'
    have hx : i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 12 := by simp [calleeSaved] at hi; omega
    rw [hk2 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hk i hi h3' h5' h12'
  replace h42 : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; bv_omega
  clear hgpr hk2 hcfg hrip hce h4d
  subst hra1
  generalize hL3 : s4.buf ++ Jit.branchFwdB none = L3 at *
  have hL3l : L3.length = s4.buf.length + 5 := by rw [← hL3, List.length_append, xst_bfl]
  have t0 : gpr32 f2 0 = BitVec.ofNat 32 (L3.length - 4) := by unfold gpr32; exact hx
  generalize hG2 : f2 .GPR = G2 at *
  unfold gpr32 at t0; rw [hG2] at t0
  -- xor %ecx,%ecx; lea 0x4(%rax),%edx; mov %r12d,%edi; cltq; sub %edx,%edi
  xstep Hc
  xstep Hc
  have e12 : gpr32 f2 12 = BitVec.ofNat 32 s4.deoptExit := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g12
  xstep Hc
  rw [e12] at hgpr
  have t0' : gpr32 f2 0 = BitVec.ofNat 32 (L3.length - 4) := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact t0
  xstep Hc
  rw [t0'] at hgpr
  have v7 : gpr32 f2 7 = BitVec.ofNat 32 s4.deoptExit := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; simp
  have v2 : gpr32 f2 2 = BitVec.ofNat 32 (L3.length - 4 + 4) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have hb : L3.length - 4 + 4 < 2^32 := by omega
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat t0
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat] at this ⊢
    omega
  xstep Hc
  rw [v7, v2, xst_rel] at hgpr
  have w7 : gpr32 f2 7 = Jit.relTo (L3.length - 4) s4.deoptExit := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; simp
  have w0 : (f2 .GPR)[0]! = BitVec.ofNat 64 (L3.length - 4) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact cs_sext_ofNat (by omega)
  have w1 : (f2 .GPR)[1]! = 0#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have w3 : (f2 .GPR)[3]! = e.j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g3
  have w5 : (f2 .GPR)[5]! = BitVec.ofNat 64 o := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g5
  have w4 : (f2 .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h42
  have wk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi a b c
    have : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi a b c
  clear hgpr
  generalize hG3 : f2 .GPR = G3 at *
  ihave ⟨%b, %cap, %vs, %⟨hbc, hb29, -, -, -, -⟩, Hb8, Hl, Hb, Hv, Hng, Hde, Kc⟩ := xst_open $$ HW
  dsimp only at hbc hb29
  iapply (xst_p4B (a := L3.length - 4) (bs := L3) hcfg hrip (by rw [hG3]; exact w3) (by rw [hG3]; exact w0) (by rw [hG3]; exact w1) w7 (by omega) hbc) $$ Hc Hb8 Hb
  iintro %g %⟨gc, gr, g0, gk'⟩ Hb8 Hb
  have q3 : (g .GPR)[3]! = e.j := by rw [gk' 3 (by decide) (by decide) (by decide) (by decide), hG3, w3]
  have q5 : (g .GPR)[5]! = BitVec.ofNat 64 o := by rw [gk' 5 (by decide) (by decide) (by decide) (by decide), hG3, w5]
  have q4 : (g .GPR)[4]! = sp - 24 := by rw [gk' 4 (by decide) (by decide) (by decide) (by decide), hG3, w4]
  have qk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (g .GPR)[i]! = Gr[i]! := by
    intro i hi a b c
    have : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6 := by simp [calleeSaved] at hi; omega
    rw [gk' i this.1 this.2.1 this.2.2.1 this.2.2.2, hG3]; exact wk i hi a b c
  clear gk' hG3 w0 w1 w3 w4 w5 wk w7 t0' v2 v7 e12
  generalize hG4 : g .GPR = G4 at *
  rw [ptsN_eq_bytes 4 (e.j + 16#64)]
  xstep Hc with Hl (v := BitVec.ofNat 32 L3.length)
  all_goals try rw [q3]
  all_goals try pside
  xstep Hc
  xstep Hc
  have p6 : gpr32 g 6 = BitVec.ofNat 32 L3.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; simp
  have p0 : gpr32 g 0 = BitVec.ofNat 32 (o + 4) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [q5]
    have hb : o + 4 < 2^32 := by omega
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  xstep Hc
  rw [p6, p0, xst_rel] at hgpr
  have r6 : gpr32 g 6 = Jit.relTo o L3.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; simp
  have r1 : (g .GPR)[1]! = 0#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have r3 : (g .GPR)[3]! = e.j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q3
  have r5 : (g .GPR)[5]! = BitVec.ofNat 64 o := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q5
  have r4 : (g .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q4
  have rk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (g .GPR)[i]! = Gr[i]! := by
    intro i hi a b c
    have : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 6 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact qk i hi a b c
  clear hgpr
  generalize hG5 : g .GPR = G5 at *
  iapply (xst_p4C (a := o) (bs := xafSet4 L3 (L3.length - 4) (Jit.relTo (L3.length - 4) s4.deoptExit))
    hcfg hrip (by rw [hG5]; exact r3) (by rw [hG5]; exact r5) (by rw [hG5]; exact r1) r6 (by rw [xaf_set4_length]; omega) (by rw [xaf_set4_length]; exact hbc)) $$ Hc Hb8 Hb
  iintro %g %⟨gc, gr, -, gk'⟩ Hb8 Hb
  have hfin : xafSet4 (xafSet4 L3 (L3.length - 4) (Jit.relTo (L3.length - 4) s4.deoptExit)) o
      (Jit.relTo o L3.length) = xstFin s4.buf s4.deoptExit o := by
    simp only [xstFin, hL3]
  rw [hfin]
  ihave HW := Kc $$ %(xstFin s4.buf s4.deoptExit o) %(by rw [← hfin, xaf_set4_length, xaf_set4_length]) Hb8 Hl Hb Hv Hng Hde
  have a4 : (g .GPR)[4]! = sp - 24 := by rw [gk' 4 (by decide) (by decide) (by decide) (by decide), hG5, r4]
  have ak : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (g .GPR)[i]! = Gr[i]! := by
    intro i hi a b c
    have : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 := by simp [calleeSaved] at hi; omega
    rw [gk' i this.1 this.2.1 this.2.2 b, hG5]; exact rk i hi a b c
  clear gk' hG5 r1 r3 r4 r5 r6 rk
  generalize hG6 : g .GPR = G6 at *
  rw [ptsN_eq_bytes 8 (sp - 24) Gr[3]!]
  xstep Hc with P1 (v := Gr[3]!)
  all_goals try (rw [a4])
  all_goals try mside
  have a4 : (g .GPR)[4]! = sp - 16 := by xreg; rw [a4]; bv_omega
  have ak : ∀ i ∈ calleeSaved, i ≠ 5 → i ≠ 12 → (g .GPR)[i]! = Gr[i]! := by
    intro i hi i5 i12
    by_cases i3 : i = 3
    · subst i3; xreg
    have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact ak i hi i3 i5 i12
  clear hgpr
  generalize hG7 : g .GPR = G7 at *
  rw [ptsN_eq_bytes 8 (sp - 16) Gr[5]!]
  xstep Hc with P2 (v := Gr[5]!)
  all_goals try (rw [a4])
  all_goals try mside
  have a4 : (g .GPR)[4]! = sp - 8 := by xreg; rw [a4]; bv_omega
  have ak : ∀ i ∈ calleeSaved, i ≠ 12 → (g .GPR)[i]! = Gr[i]! := by
    intro i hi i12
    by_cases i5 : i = 5
    · subst i5; xreg
    have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact ak i hi i5 i12
  clear hgpr
  generalize hG8 : g .GPR = G8 at *
  rw [ptsN_eq_bytes 8 (sp - 8) Gr[12]!]
  xstep Hc with P3 (v := Gr[12]!)
  all_goals try (rw [a4])
  all_goals try mside
  have a4 : (g .GPR)[4]! = sp := by xreg; rw [a4]; bv_omega
  have ak : ∀ i ∈ calleeSaved, (g .GPR)[i]! = Gr[i]! := by
    intro i hi
    by_cases i12 : i = 12
    · subst i12; xreg
    have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact ak i hi i12
  clear hgpr
  generalize hG9 : g .GPR = G9 at *
  xstep Hc with Hr (v := ra)
  all_goals try (rw [a4])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra g := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a4]
    · intro i hi
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), ak i hi]
  iapply Hk $$ %g %hret [HW P1 P2 P3] Hr
  isplitr
  · ipureintro; trivial
  iapply (xgW_pop (e := e) 3 (by omega) (by omega))
  rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 from rfl]
  isplitl [P1 P2 P3]
  · ihave P1 := ptsN_of_bytes $$ P1
    ihave P2 := ptsN_of_bytes $$ P2
    ihave P3 := ptsN_of_bytes $$ P3
    iapply slots_succ.2
    isplitl [P1]
    · iexists _; iexact P1
    rw [show sp - 24 + 8 = sp - 16 by bv_omega]
    iapply slots_succ.2
    isplitl [P2]
    · iexists _; iexact P2
    rw [show sp - 16 + 8 = sp - 8 by bv_omega]
    iapply slots_succ.2
    isplitl [P3]
    · iexists _; iexact P3
    iapply slots_zero
  rw [show n - 3 = n - 4 + 1 by omega]
  iexact HW
end

end SafeJIT.X86.Sep
