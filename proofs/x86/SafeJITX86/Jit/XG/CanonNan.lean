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
/-- The state after the `0x0f 0x82 00 00 00 00` of `branch_fwd(j, CC_B)`. -/
abbrev xcnS2 (s1 : Jit.JS) : Jit.JS :=
  { { { s1 with buf := s1.buf ++ [0x0f#8] } with buf := s1.buf ++ [0x0f#8] ++ [0x82#8] } with
    buf := s1.buf ++ [0x0f#8] ++ [0x82#8] ++ List.replicate 4 0#8 }

theorem xcn_jexec_modify (g : Jit.JS → Jit.JS) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (modify g : Jit.JM Unit) i s = ((), g s) := rfl

theorem xcn_jexec (r : Nat) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.canonNan r) i s =
      ((), xcnF (xcnS2 (Jit.jexec (Jit.emit 0 1 0x39 14 false r 0) i s).2) r) := by
  simp only [Jit.canonNan, Jit.ALU, Jit.ALU_CMP, Jit.R_INTBOX, Jit.R14, Jit.jexec_bind]
  rw [show (7 <<< 3 ||| 1 : Nat) = 57 from rfl]
  generalize (Jit.jexec (Jit.emit 0 1 57 14 false r 0) i s).snd = s1
  rw [Jit.jexec_branchFwdB]
  simp only [Jit.jexec_LI, Jit.patchHere, Jit.patchTo, Jit.len, Jit.jexec_bind, Jit.jexec_map_get,
    xcn_jexec_modify, Jit.jexec_get, Jit.jexec_pure]
  have hB : Jit.branchFwdB (some Jit.CC_B) = [0x0f#8] ++ [0x82#8] ++ List.replicate 4 0#8 := by decide
  simp only [hB, xcnF, xcnS2, xcnPB, List.append_assoc, List.length_append, List.length_cons,
    List.length_nil, List.length_replicate]
  rfl

variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds xrealloc_spec.Stmt]

set_option maxHeartbeats 32000000 in
spec_holds canon_nan_spec := by
  unfold XGSpec XGSpecR
  rw [xcn_jexec]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40ca90#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xcnCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  rw [hsp]
  rw [hsp] at hn8
  have hs8 : 8 * n ≤ sp.toNat := hn8
  ihave ⟨Hf, HW⟩ := xgW_push 5 (by omega) $$ HW
  rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 from rfl]
  ihave ⟨⟨%a1, S1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a2, S2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a3, S3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a4, S4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a5, S5⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 40 + 8 = sp - 8 - 8 - 8 - 8 by bv_omega,
    show sp - 8 - 8 - 8 - 8 + 8 = sp - 8 - 8 - 8 by bv_omega,
    show sp - 8 - 8 - 8 + 8 = sp - 8 - 8 by bv_omega,
    show sp - 8 - 8 + 8 = sp - 8 by bv_omega]
  -- push %r13
  rw [ptsN_eq_bytes 8 (sp - 8) a5]
  xstep Hc with S5 writes (bytesOf 8 Gr[13]!)
  all_goals try (simp only [hsp])
  all_goals try mside
  -- mov $0x39,%ecx; mov $1,%edx; xor %r9d,%r9d
  xstep Hc
  xstep Hc
  xstep Hc
  -- push %r12
  rw [ptsN_eq_bytes 8 (sp - 8 - 8) a4]
  xstep Hc with S4 writes (bytesOf 8 Gr[12]!)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try mside
  -- mov $0xe,%r8d; mov %esi,%r12d
  xstep Hc
  have e6 : gpr32 f 6 = BitVec.ofNat 32 r := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6] at hgpr
  -- push %rbp; push %rbx
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8) a3]
  xstep Hc with S3 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8 - 8) a2]
  xstep Hc with S2 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try mside
  -- mov %rdi,%rbx; sub $8,%rsp
  xstep Hc
  xstep Hc
  have c4 : (f .GPR)[4]! = sp - 40 := by xreg; rw [hsp]; bv_omega
  have c3 : (f .GPR)[3]! = e.j := by xreg; exact h7
  have c7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  have c12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 r := by xreg; simp
  have c6 : (f .GPR)[6]! = Gr[6]! := by xreg
  have c14 : (f .GPR)[14]! = Gr[14]! := by xreg
  have c15 : (f .GPR)[15]! = Gr[15]! := by xreg
  have c1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x39 := by xreg <;> rfl
  have c2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by xreg <;> rfl
  have c8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 14 := by xreg <;> rfl
  have c9 : (f .GPR)[9]!.setWidth 8 = 0#8 := by xreg <;> rfl
  generalize hG1 : f .GPR = G1 at *
  have hl1 : s.buf.length + 16 < 2 ^ 29 := by omega
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 5 - 2 = n - 8 + 1 by omega]
  ihave ⟨⟨%w0, Q0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%b1, T1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%b2, T2⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 40 - 8 - 8 by bv_omega,
    show sp - 40 - 8 - 8 + 8 = sp - 40 - 8 by bv_omega]
  -- push $0; push %rsi; xor %esi,%esi; call emit
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) b2]
  xstep Hc with T2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (simp only [c4])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 40 - 8 - 8) b1]
  xstep Hc with T1 writes (bytesOf 8 Gr[6]!)
  all_goals try (xreg; simp only [c4, c6]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [c4, c6])
  all_goals try mside
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 40 - 8 - 8 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40cabd#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra1)
  all_goals try (xreg; simp only [c4]; done)
  all_goals try (simp only [c4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 - 8 - 8 := by xreg; rw [c4]
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact c7⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 8) (s := s) (va := Gr[6]!) (vd := 0#64)
    (pfx := 0) (w := 1) (opc := 0x39) (reg := 14) (rm := r) (mem := false) (disp := 0) hce (by omega)
    (by xreg <;> rfl) (by xreg; exact c2) (by xreg; exact c1) (by xreg; exact c8) (by xreg; exact c9)
    h6 (by decide) (by decide) (by decide) (by decide) (by decide) hr (by decide) (by decide) hl1)
  ihave HM := M
  iapply (xgspecR_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW [T1 T2] Q0
  · unfold emitArgs
    try rw [h4d]
    rw [show sp - 40 - 8 - 8 - 8 + 8#64 = sp - 40 - 8 - 8 by bv_omega,
      show sp - 40 - 8 - 8 - 8 + 16#64 = sp - 40 - 8 by bv_omega]
    ihave T1 := ptsN_of_bytes $$ T1
    ihave T2 := ptsN_of_bytes $$ T2
    iframe T1 T2
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨T1, T2⟩ HW
  try rw [h4d]
  rw [show sp - 40 - 8 - 8 - 8 + 8#64 = sp - 56 by bv_omega,
    show sp - 40 - 8 - 8 - 8 + 16#64 = sp - 48 by bv_omega, show sp - 40 - 8 - 8 = sp - 56 by bv_omega,
    show n - 8 + 1 = n - 7 by omega]
  replace h42 : (f2 .GPR)[4]! = sp - 56 := by rw [h42]; (try rw [h4d]); bv_omega
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact c3
  have g12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 r := by rw [hk2 12 (by decide)]; xreg; exact c12
  have g14 : (f2 .GPR)[14]! = Gr[14]! := by rw [hk2 14 (by decide)]; xreg; exact c14
  have g15 : (f2 .GPR)[15]! = Gr[15]! := by rw [hk2 15 (by decide)]; xreg; exact c15
  clear hgpr hk2 hcfg hrip hce h4d M
  subst hra1
  generalize hs1 : (Jit.jexec (Jit.emit 0 1 57 14 false r 0) e.i s).2 = s1 at *
  have hs1l : s1.buf.length + 32 < 2 ^ 29 := by
    rw [← hs1, Jit.jexec_emit]; have := xg_emitB_len 0 1 57 14 false r 0; simp only [List.length_append]; omega
  generalize hG2 : f2 .GPR = G2 at *
  -- pop %rax
  rw [ptsN_eq_bytes 8 (sp - 56) Gr[6]!]
  xstep Hc with T1 (v := Gr[6]!)
  all_goals try (rw [h42])
  all_goals try mside
  have q4 : (f2 .GPR)[4]! = sp - 48 := by xreg; rw [h42]; bv_omega
  have q3 : (f2 .GPR)[3]! = e.j := by xreg; exact g3
  have q12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 r := by xreg; exact g12
  have q14 : (f2 .GPR)[14]! = Gr[14]! := by xreg; exact g14
  have q15 : (f2 .GPR)[15]! = Gr[15]! := by xreg; exact g15
  clear g3 g12 g14 g15 h42
  generalize hG3 : f2 .GPR = G3 at *
  -- movslq 0x10(%rbx),%rdx
  ihave ⟨Hs, Hos, HB, Cl⟩ := xg8_open (n := n - 7) (by omega) $$ HW
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xg8_open_buf $$ HB
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s1.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s1.buf.length)
  all_goals try (first | rw [q3] | (xreg; rw [q3]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave HB := xg8_close_buf hc1 hc2 $$ Hpb Hlen Hcap Bc
  ihave HW := Cl $$ %s1.buf %(Nat.le_refl _) Hs Hos HB
  have r2 : (f2 .GPR)[2]! = BitVec.ofNat 64 s1.buf.length := by xreg; exact cs_sext_ofNat (by omega)
  -- pop %rcx
  rw [ptsN_eq_bytes 8 (sp - 48) 0#64]
  xstep Hc with T2 (v := 0#64)
  all_goals try (first | rw [q4] | (xreg; rw [q4]))
  all_goals try mside
  have d4 : (f2 .GPR)[4]! = sp - 40 := by xreg; rw [q4]; bv_omega
  ihave T1 := ptsN_of_bytes $$ T1
  ihave T2 := ptsN_of_bytes $$ T2
  ihave HW := (xgW_pop (e := e) (n := n - 5) (sp := sp - 40) (s := s1) 2 (by omega) (by bv_omega)) $$ [T1 T2 HW]
  · rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show n - 5 - 2 = n - 7 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [T1]
    · iexists _; iexact T1
    rw [show sp - 56 + 8 = sp - 48 by bv_omega]
    iapply slots_succ.2
    isplitl [T2]
    · iexists _; iexact T2
    iapply slots_zero
  have e2 : (f2 .GPR)[2]! = BitVec.ofNat 64 s1.buf.length := by xreg; first | exact r2 | exact cs_sext_ofNat (by omega)
  have e3 : (f2 .GPR)[3]! = e.j := by xreg; first | exact q3 | (xreg; exact q3)
  have e12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 r := by xreg; first | exact q12 | (xreg; exact q12)
  have e14 : (f2 .GPR)[14]! = Gr[14]! := by xreg; first | exact q14 | (xreg; exact q14)
  have e15 : (f2 .GPR)[15]! = Gr[15]! := by xreg; first | exact q15 | (xreg; exact q15)
  have hR : xcnR (sp - 40) e.j (f2 .GPR) f2 := ⟨hcfg, d4, e3, rfl, rfl, rfl⟩
  ihave P2 := ptsN_of_bytes $$ S2
  ihave P3 := ptsN_of_bytes $$ S3
  ihave P4 := ptsN_of_bytes $$ S4
  ihave P5 := ptsN_of_bytes $$ S5
  rw [show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega, show sp - 8 - 8 - 8 = sp - 24 by bv_omega,
    show sp - 8 - 8 = sp - 16 by bv_omega]
  iapply (xcn_siteA (m := n - 5) (by omega) hR hrip e2 (by omega)) $$ Hc HP HW
  iintro %f3 %⟨hR3, hrip3⟩ HW
  iapply (xcn_siteB (m := n - 5) (by omega) hR3 hrip3 (by simp <;> omega)) $$ Hc HP HW
  iintro %f4 %⟨hR4, hrip4, h54⟩ HW
  iapply (xcn_loopZ (m := n - 5) (by omega) 4 0 _ f4 rfl ⟨hR4, by simpa using hrip4, by rw [h54]; try rfl⟩
    (by simp <;> omega)) $$ Hc HP HW
  iintro %f5 %⟨⟨hcfg5, h45, h35, h125, h145, h155⟩, hrip5, h55⟩ HW
  iapply (xcn_tail (s2 := xcnS2 s1) (by omega) hcfg5 (by simpa using hrip5) h45 hsp hal hs8 h35
    (by rw [h125]; exact e12) hr h55 (by rw [h145]; exact e14) (by rw [h155]; exact e15) hpm
    (by simp) (by simp <;> omega)) $$ Hc HP HW S1 [P2 P3 P4 P5] Hr Hk
  isplitl [P2]
  · iexact P2
  isplitl [P3]
  · iexact P3
  isplitl [P4]
  · iexact P4
  iexact P5

end SafeJIT.X86.Sep
