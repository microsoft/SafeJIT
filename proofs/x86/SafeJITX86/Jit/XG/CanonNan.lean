import SafeJITX86.Jit.XG.CanonNanZero
import SafeJITX86.Jit.XG.CanonNanPatch

/-! `canon_nan` (`src/x86_64/jit.c`): proof of `canon_nan_spec`. The `emit` of the `cmp`, the
inlined `branch_fwd` (`CanonNanPut`, `CanonNanZero`), `LI` and the inlined `patch_here`
(`CanonNanPatch`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The four callee-saved registers `canon_nan` saves (`rbx` lowest). -/
abbrev xcnFr (Gr : Vector (BitVec 64) 16) (sp : Addr) : IP := iprop(
  ptsN (sp - 32) (.own 1) rwPerm 8 Gr[3]! ∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[5]! ∗
  ptsN (sp - 16) (.own 1) rwPerm 8 Gr[12]! ∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[13]!)

set_option maxHeartbeats 32000000 in
/-- From `0x40cb55`: restore and return. -/
theorem xcn_epi {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {sF : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w : BitVec 64}
    (hn : 5 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40cb55#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) (hpm : pm.r = true) :
    ⊢ codeAt 0x40ca90#64 xcnCode -∗ xgW e (n - 5) (sp - 40) sF -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 w -∗ xcnFr Gr sp -∗
      bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp sF)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HW Pd ⟨P3, P5, P12, P13⟩ Hr Hk
  generalize hG : f .GPR = G0 at *
  -- add $0x8,%rsp
  xstep Hc
  have hq0 : (f .GPR)[4]! = sp - 32 := by xreg; rw [h4]; bv_omega
  have e1 := hgpr
  generalize hG3 : f .GPR = G3 at *
  have a1 : sp - 32 + 8 = sp - 24 := by bv_omega
  have a2 : sp - 24 + 8 = sp - 16 := by bv_omega
  have a3 : sp - 16 + 8 = sp - 8 := by bv_omega
  have a4 : sp - 8 + 8 = sp := by bv_omega
  have a1' : sp - 32 + 8#64 = sp - 24 := a1
  have a2' : sp - 24 + 8#64 = sp - 16 := a2
  have a3' : sp - 16 + 8#64 = sp - 8 := a3
  have a4' : sp - 8 + 8#64 = sp := a4
  rw [ptsN_eq_bytes 8 (sp - 32) Gr[3]!]
  xstep Hc with P3 (v := Gr[3]!)
  all_goals try (rw [hq0])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 24) Gr[5]!]
  xstep Hc with P5 (v := Gr[5]!)
  all_goals try (first | simp only [hq0, a1, a1'] | (xreg; simp only [hq0, a1, a1']))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 16) Gr[12]!]
  xstep Hc with P12 (v := Gr[12]!)
  all_goals try (first | simp only [hq0, a1, a1', a2, a2'] | (xreg; simp only [hq0, a1, a1', a2, a2']))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 8) Gr[13]!]
  xstep Hc with P13 (v := Gr[13]!)
  all_goals try (first | simp only [hq0, a1, a1', a2, a2', a3, a3'] | (xreg; simp only [hq0, a1, a1', a2, a2', a3, a3']))
  all_goals try mside
  have h4e : (f .GPR)[4]! = sp := by xreg; simp only [hq0, a1, a1', a2, a2', a3, a3', a4, a4']
  have hke : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    · rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h14
    · rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h15
  generalize hG4 : f .GPR = G4 at *
  xstep Hc with Hr (v := ra)
  all_goals try (rw [h4e])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4e]
    · intro i hi
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), hke i hi]
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P12 := ptsN_of_bytes $$ P12
  ihave P13 := ptsN_of_bytes $$ P13
  iapply Hk $$ %f %hret [HW Pd P3 P5 P12 P13] Hr
  isplitr
  · ipureintro; trivial
  iapply (xgW_pop (e := e) 5 (by omega) (by omega))
  rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 from rfl]
  iframe HW
  iapply slots_succ.2
  isplitl [Pd]
  · iexists _; iexact Pd
  rw [show sp - 40 + 8 = sp - 32 by bv_omega]
  iapply slots_succ.2
  isplitl [P3]
  · iexists _; iexact P3
  rw [a1]
  iapply slots_succ.2
  isplitl [P5]
  · iexists _; iexact P5
  rw [a2]
  iapply slots_succ.2
  isplitl [P12]
  · iexists _; iexact P12
  rw [a3]
  iapply slots_succ.2
  isplitl [P13]
  · iexists _; iexact P13
  iapply slots_zero

/-- The state after `LI` and `patch_here` from `s2` (after `branch_fwd`). -/
def xcnF (s2 : Jit.JS) (r : Nat) : Jit.JS :=
  { s2 with buf := (xcnPB (s2.buf ++ Jit.liB r Jit.CANON_NAN.toInt) (s2.buf.length - 4)
    (Jit.relTo (s2.buf.length - 4) (s2.buf ++ Jit.liB r Jit.CANON_NAN.toInt).length) 4) }

variable [SafeJIT.Holds li_spec.Stmt]

theorem xcn_a1 (L : Nat) (h1 : 4 ≤ L) : BitVec.setWidth 32
      (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 L + 18446744073709551612#64))) =
    BitVec.ofNat 32 (L - 4) := by
  have : BitVec.ofNat 64 L + 18446744073709551612#64 = BitVec.ofNat 64 (L - 4) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  rw [this]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem xcn_a2 (L L3 : Nat) (h1 : 4 ≤ L) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 L3 - BitVec.ofNat 32 L)) =
    Jit.relTo (L - 4) L3 := by
  unfold Jit.relTo
  have : ((L3 : Int) - (((L - 4 : Nat) : Int) + 4)) = (L3 : Int) - (L : Int) := by omega
  rw [this]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega

theorem xcn_a3 (L : Nat) (h1 : 4 ≤ L) (h2 : L < 2 ^ 29) :
    BitVec.signExtend 64 (BitVec.ofNat 32 (L - 4)) = BitVec.ofNat 64 (L - 4 + 0) := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by simp [BitVec.msb_eq_decide]; omega)]
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem xcn_liLen (r : Nat) : (Jit.liB r Jit.CANON_NAN.toInt).length = 10 := by
  unfold Jit.liB; rw [if_neg (by decide), if_neg (by decide)]; simp [Jit.le32]

set_option maxHeartbeats 32000000 in
/-- From `0x40cb16`: `LI(j, r, CANON_NAN)`, the patch loop and the return. -/
theorem xcn_tail {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s2 : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w : BitVec 64} {r : Nat}
    (hn : 44 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40cb16#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 r) (hr : r < 16)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 (4 - 4))
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) (hpm : pm.r = true)
    (h4l : 4 ≤ s2.buf.length) (hl : s2.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40ca90#64 xcnCode -∗ gP e Φ -∗ xgW e (n - 5) (sp - 40) s2 -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 w -∗ xcnFr Gr sp -∗
      bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (xcnF s2 r))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Pd Fr Hr Hk
  generalize hG : f .GPR = G0 at *
  -- mov 0x10(%rbx),%r13d
  ihave ⟨Hs, Hos, HB, Cl⟩ := xg8_open (n := n - 5) (by omega) $$ HW
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xg8_open_buf $$ HB
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s2.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s2.buf.length)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave HB := xg8_close_buf hc1 hc2 $$ Hpb Hlen Hcap Bc
  ihave HW := Cl $$ %s2.buf %(Nat.le_refl _) Hs Hos HB
  -- mov %r12d,%esi; mov %rbx,%rdi; movabs $0x7ff8000000000000,%rdx
  have e12 : gpr32 f 12 = BitVec.ofNat 32 r := by simp only [gpr32]; xreg; exact h12
  xstep Hc
  rw [e12] at hgpr
  xstep Hc
  xstep Hc
  -- call LI
  rw [show n - 5 = n - 6 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40cb2f#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h4]
  have hce : XGC e f &LI#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3⟩
  ihave HS := li_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f) (s := s2) (d := r)
    (v := Jit.CANON_NAN.toInt) hce (by omega) (by xreg; simp) (by xreg; rw [BitVec.ofInt_toInt]; rfl)
    hr (by decide) (by decide) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact h3
  have g5 : (f2 .GPR)[5]! = 0#64 := by rw [hk2 5 (by decide)]; xreg; exact h5
  have g12 : (f2 .GPR)[12]! = G0[12]! := by rw [hk2 12 (by decide)]; xreg
  have g13 : (f2 .GPR)[13]! = BitVec.ofNat 64 s2.buf.length := by
    rw [hk2 13 (by decide)]; xreg; apply BitVec.eq_of_toNat_eq; simp; omega
  have g14 : (f2 .GPR)[14]! = Gr[14]! := by rw [hk2 14 (by decide)]; xreg; exact h14
  have g15 : (f2 .GPR)[15]! = Gr[15]! := by rw [hk2 15 (by decide)]; xreg; exact h15
  replace h42 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; bv_omega
  subst hra1
  clear hgpr hk2 hcfg hrip hce h4d
  rw [Jit.jexec_LI]
  dsimp only
  generalize hb3 : s2.buf ++ Jit.liB r Jit.CANON_NAN.toInt = b3
  have hb3l : b3.length < 2 ^ 29 := by
    subst hb3; simp only [List.length_append, xcn_liLen]; omega
  generalize hG2 : f2 .GPR = G2 at *
  -- mov 0x10(%rbx),%esi
  ihave ⟨Hs, Hos, HB, Cl⟩ := xg8_open (n := n - 6 + 1) (by omega) $$ HW
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xg8_open_buf $$ HB
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 b3.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 b3.length)
  all_goals try (first | rw [g3] | (xreg; rw [g3]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  -- lea -0x4(%r13),%eax; sub %r13d,%esi; cltq
  have hL : s2.buf.length < 2 ^ 32 := by omega
  have hL3 : b3.length < 2 ^ 32 := by omega
  xstep Hc
  have e6 : gpr32 f2 6 = BitVec.ofNat 32 b3.length := by simp only [gpr32]; xreg; simp
  have e13 : gpr32 f2 13 = BitVec.ofNat 32 s2.buf.length := by
    simp only [gpr32]; xreg; rw [g13]; simp
  xstep Hc
  rw [e6, e13] at hgpr
  have e0 : gpr32 f2 0 = BitVec.ofNat 32 (s2.buf.length - 4) := by
    simp only [gpr32]; xreg; rw [g13]; exact xcn_a1 _ h4l
  xstep Hc
  rw [e0] at hgpr
  have q6 : gpr32 f2 6 = Jit.relTo (s2.buf.length - 4) b3.length := by
    simp only [gpr32]; xreg; exact xcn_a2 _ _ h4l
  have q0 : (f2 .GPR)[0]! = BitVec.ofNat 64 (s2.buf.length - 4 + 0) := by
    xreg; exact xcn_a3 _ h4l (by omega)
  have q5 : (f2 .GPR)[5]! = BitVec.ofNat 64 (8 * 0) := by xreg; exact g5
  have q3 : (f2 .GPR)[3]! = e.j := by xreg; exact g3
  have q4 : (f2 .GPR)[4]! = sp - 40 := by xreg; exact h42
  have q14 : (f2 .GPR)[14]! = Gr[14]! := by xreg; exact g14
  have q15 : (f2 .GPR)[15]! = Gr[15]! := by xreg; exact g15
  have hPL : xcnPL (f2 .GPR) (Jit.relTo (s2.buf.length - 4) b3.length) (s2.buf.length - 4) 0 f2 :=
    ⟨hcfg, by simpa using hrip, q5, q0, q6, fun _ _ => rfl⟩
  have hb3L : s2.buf.length - 4 + 4 ≤ b3.length := by subst hb3; simp; omega
  dsimp only at hc1 hc2 ⊢
  ihave ⟨%hle, Bc⟩ := xg8_gbuf_len $$ Bc
  have hP := xcn_ploop (E := E) (Φ := Φ) (b := b) hb3L hle q3 4 0 f2 rfl hPL
  rw [show xcnPB b3 (s2.buf.length - 4) (Jit.relTo (s2.buf.length - 4) b3.length) 0 = b3 from rfl] at hP
  iapply hP $$ Hc Hpb Bc
  iintro %f3 %⟨hcfg3, hrip3, -, -, -, hk3⟩ Hpb Bc
  have hLe : BitVec.ofNat 32 b3.length = BitVec.ofNat 32
      (xcnPB b3 (s2.buf.length - 4) (Jit.relTo (s2.buf.length - 4) b3.length) 4).length := by
    rw [xcnPB_length]
  rw [hLe]
  ihave HB := xg8_close_buf (by rw [xcnPB_length]; exact hc1) (by rw [xcnPB_length]; exact hc2) $$
    Hpb Hlen Hcap Bc
  ihave HW := Cl $$ %_ %(by rw [xcnPB_length]; exact Nat.le_refl _) Hs Hos HB
  subst hb3
  rw [show n - 6 + 1 = n - 5 by omega]
  unfold xcnF
  iapply (xcn_epi (by omega) hcfg3 (by simpa using hrip3) (by rw [hk3 4 (by decide)]; exact q4) hsp hs8
    (by rw [hk3 14 (by decide)]; exact q14) (by rw [hk3 15 (by decide)]; exact q15) hpm) $$ Hc HW Pd Fr Hr Hk
end SafeJIT.X86.Sep
