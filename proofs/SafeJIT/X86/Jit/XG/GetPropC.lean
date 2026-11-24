import SafeJIT.X86.Jit.XG.GetPropA
import SafeJIT.X86.Jit.XG.PropPatch
import SafeJIT.X86.Jit.XG.PropModel

/-! `gen_get_prop` (`src/x86_64/jit.c`), part C: the `jumpFwd` and the patch loop over the miss
branches. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem xp_rel (g L : Nat) (h : g + 4 ≤ L) (hL : L < 2 ^ 31) :
    BitVec.ofNat 32 L - BitVec.ofNat 32 (g + 4) = Jit.relTo g L := by
  unfold Jit.relTo
  rw [show ((L : Int) - ((g : Int) + 4)) = ((L - (g + 4) : Nat) : Int) by omega, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

section
variable [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 32000000 in
/-- `0x40fb29`–`0x40fb3e`: `done = branch_fwd(-1)` (to `r12`), `test %r14d,%r14d; js`. -/
theorem xgp_j {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {G0 : Vector (BitVec 64) 16} (hm : 25 ≤ m)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40fb29#64) (h4 : (f .GPR)[4]! = c) (hal : c.toNat % 16 = 0)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j) (h14 : G0[14]! = 3#64)
    (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40f9a0#64 xgpCode -∗ gP e Φ -∗ xgW e m c s -∗
      xiccKP e Φ E m c (G0.set! 12 (BitVec.ofNat 64 (Jit.jexec (Jit.branchFwd none) e.i s).1)) c 0x40fb3e#64
        (Jit.jexec (Jit.branchFwd none) e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  have h3' : (f .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  generalize hG : f .GPR = Gi at *
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  -- mov $-1,%esi; mov %rbx,%rdi; call branch_fwd
  xstep Hc
  xstep Hc
  rw [show m = m - 1 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (c - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fb36#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = c - 8 := by xreg; rw [h4]
  have hce : XGC e f &branch_fwd#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3'⟩
  have hkc : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by xq6_ck
  ihave HS := branch_fwd_g (e := e) (Φ := Φ) (E := E) (n := m - 1) (f := f) (s := s) (cc := none)
    hce (by omega) (by xreg; rfl) (by intro c hc; cases hc) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f4 %⟨⟨hcfg4, hrip4, h44, hk4⟩, hr4⟩ HW
  clear hk
  have hk : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = G0[i]! := fun i hi => (hk4 i hi).trans (hkc i hi)
  clear hgpr hcfg hrip hce hkc hk4 h4d
  subst hra1
  have hpos := Jit.xbf_pos none e.i s
  obtain ⟨r1, hr1⟩ : ∃ r, (Jit.jexec (Jit.branchFwd none) e.i s).1 = r := ⟨_, rfl⟩
  have hlb := Jit.xgrow_branchFwd none e.i s
  generalize hs1 : (Jit.jexec (Jit.branchFwd none) e.i s).2 = s1 at *
  rw [hr1] at hr4 hpos ⊢
  replace h44 : (f4 .GPR)[4]! = c := by rw [h44]; bv_omega
  rw [show m - 1 + 1 = m by omega]
  have g14 : (f4 .GPR)[14]! = 3#64 := by rw [hk 14 (by decide), h14]
  have g0 : gpr32 f4 0 = BitVec.ofNat 32 r1 := by unfold gpr32; exact hr4
  generalize hG4 : f4 .GPR = G4 at *
  -- mov %eax,%r12d
  xstep Hc
  rw [g0] at hgpr
  -- test %r14d,%r14d; js
  have e14 : gpr32 f4 14 = 3#32 := by unfold gpr32; xreg; rw [g14]; rfl
  xstep Hc
  rw [e14] at hsf
  xstep Hc
  iapply K $$ %f4 %⟨hcfg, ?_, by xreg; exact h44, ?_⟩ HW
  · rw [hrip, if_neg (by decide)]
  · intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals first | exact hk _ (by decide) | skip
    apply BitVec.eq_of_toNat_eq; simp; omega

end

theorem xgW_len {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ⌜s.buf.length < 2 ^ 29⌝ ∗ ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) ∗
      (ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗ xgW e n sp s) := by
  iintro HW
  ihave ⟨Hs, Hos, HB, Cl⟩ := xgW_buf0 $$ HW
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xq6p_open_buf $$ HB
  isplitr; · ipureintro; exact hc2
  iframe Hlen
  iintro Hlen
  iapply Cl $$ %s.buf %(Nat.le_refl _) Hs Hos
  iapply xq6p_close_buf hc1 hc2 $$ Hpb Hlen Hcap Bc

set_option maxHeartbeats 32000000 in
/-- `0x40fb46`–`0x40fb72`: one iteration of the loop patching the miss branches. -/
theorem xgp_oit {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {g k : Nat} (hk4 : k < 4)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40fb46#64) (h3 : (f .GPR)[3]! = e.j)
    (h8 : (f .GPR)[8]! = c + BitVec.ofNat 64 (4 * k)) (h9 : (f .GPR)[9]! = c + 16#64)
    (hg : g + 4 ≤ s.buf.length) :
    ⊢ codeAt 0x40f9a0#64 xgpCode -∗ ptsN (c + BitVec.ofNat 64 (4 * k)) (.own 1) rwPerm 4 (BitVec.ofNat 32 g) -∗
      xgW e m c s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = (if k + 1 < 4 then 0x40fb46#64 else 0x40fb74#64) ∧
          (f' .GPR)[8]! = c + BitVec.ofNat 64 (4 * (k + 1)) ∧ ∀ i ∈ xpKeep, i ≠ 8 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        ptsN (c + BitVec.ofNat 64 (4 * k)) (.own 1) rwPerm 4 (BitVec.ofNat 32 g) -∗
        xgW e m c (Jit.jexec (Jit.patchHere g) e.i s).2 -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hm HW K
  ihave ⟨%hL, Hlen, Cl⟩ := xgW_len $$ HW
  generalize hG : f .GPR = G0 at *
  -- movslq (%r8),%rax
  rw [ptsN_eq_bytes 4 (c + BitVec.ofNat 64 (4 * k)) (BitVec.ofNat 32 g)]
  xstep Hc with Hm (v := BitVec.ofNat 32 g)
  all_goals try (first | rw [h8] | (xreg; rw [h8]))
  all_goals try pside
  rw [cs_sext_ofNat (by omega)] at hgpr
  -- mov 0x10(%rbx),%edi
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try pside
  -- xor %ecx,%ecx; lea 0x4(%rax),%edx; sub %edx,%edi
  xstep Hc
  xstep Hc
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 (g + 4) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  have hx7 : gpr32 f 7 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [hx2, hx7] at hgpr
  ihave HW := Cl $$ Hlen
  iapply xp_patch (ca := 0x40f9a0#64) (C := xgpCode) (h := 0x40fb53#64) (nz := g) (by simp [xpPH]) hcfg hrip
    (by xreg; exact h3) (by xreg) (by xreg; rfl) ?_ hg $$ Hc HW
  · simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [← xp_rel g s.buf.length hg (by omega)]
    apply BitVec.eq_of_toNat_eq; simp
  iintro %f' %⟨hcfg', hrip', hk'⟩ HW
  have h8' : (f' .GPR)[8]! = c + BitVec.ofNat 64 (4 * k) := by
    rw [hk' 8 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h8
  have h9' : (f' .GPR)[9]! = c + 16#64 := by
    rw [hk' 9 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h9
  have hkk : ∀ i ∈ xpKeep, i ≠ 8 → (f' .GPR)[i]! = G0[i]! := by
    intro i hi hi8
    rw [hk' i hi, hgpr]
    simp only [xpKeep, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hi8 | simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hk' hgpr
  rw [show (0x40fb53#64 : BitVec 64) + 24#64 = 0x40fb6b#64 by rfl] at hrip'
  clear hcfg hrip
  generalize hG' : f' .GPR = G1 at *
  -- add $0x4,%r8; cmp %r8,%r9; jne
  xstep Hc
  xstep Hc
  xstep Hc
  rw [h8', h9'] at hrip
  iapply K $$ %f %⟨hcfg, ?_, ?_, ?_⟩ Hm HW
  · have hd : c + 16#64 - (c + BitVec.ofNat 64 (4 * k) + 4#64) = BitVec.ofNat 64 (12 - 4 * k) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hrip, hd]
    obtain _ | _ | _ | _ | k := k
    all_goals first | omega | decide
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h8']
    apply BitVec.eq_of_toNat_eq; simp; omega
  · intro i hi hi8
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi8)]; exact hkk i hi hi8

theorem xp_all_cons (g : Nat) (gs : List Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.patchAll (g :: gs)) i s).2 =
      (Jit.jexec (Jit.patchAll gs) i (Jit.jexec (Jit.patchHere g) i s).2).2 := rfl

theorem xp_here_len (g : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.patchHere g) i s).2.buf.length = s.buf.length := by
  rw [show (Jit.jexec (Jit.patchHere g) i s).2 =
    { s with buf := xpPB s.buf g (Jit.relTo g s.buf.length) 4 } from rfl, xpPB_length]

/-- The registers the miss-patching loop keeps. -/
def xgpKeep : List Nat := [3, 4, 5, 12, 13, 14, 15]

set_option maxHeartbeats 32000000 in
/-- `0x40fb3e`–`0x40fb74`: the loop patching the four miss branches. -/
theorem xgp_loop {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {g0 g1 g2 g3 : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40fb3e#64) (h3 : (f .GPR)[3]! = e.j) (h4 : (f .GPR)[4]! = c)
    (h13 : (f .GPR)[13]! = 3#64)
    (hg : ∀ g ∈ [g0, g1, g2, g3], g + 4 ≤ s.buf.length) :
    ⊢ codeAt 0x40f9a0#64 xgpCode -∗
      ptsN (c + BitVec.ofNat 64 (4 * 0)) (.own 1) rwPerm 4 (BitVec.ofNat 32 g0) -∗
      ptsN (c + BitVec.ofNat 64 (4 * 1)) (.own 1) rwPerm 4 (BitVec.ofNat 32 g1) -∗
      ptsN (c + BitVec.ofNat 64 (4 * 2)) (.own 1) rwPerm 4 (BitVec.ofNat 32 g2) -∗
      ptsN (c + BitVec.ofNat 64 (4 * 3)) (.own 1) rwPerm 4 (BitVec.ofNat 32 g3) -∗
      xgW e m c s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40fb74#64 ∧ ∀ i ∈ xgpKeep, (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        ptsN (c + BitVec.ofNat 64 (4 * 0)) (.own 1) rwPerm 4 (BitVec.ofNat 32 g0) -∗
        ptsN (c + BitVec.ofNat 64 (4 * 1)) (.own 1) rwPerm 4 (BitVec.ofNat 32 g1) -∗
        ptsN (c + BitVec.ofNat 64 (4 * 2)) (.own 1) rwPerm 4 (BitVec.ofNat 32 g2) -∗
        ptsN (c + BitVec.ofNat 64 (4 * 3)) (.own 1) rwPerm 4 (BitVec.ofNat 32 g3) -∗
        xgW e m c (Jit.jexec (Jit.patchAll [g0, g1, g2, g3]) e.i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc C0 C1 C2 C3 HW K
  simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false, forall_eq_or_imp, forall_eq] at hg
  obtain ⟨hg0, hg1, hg2, hg3⟩ := hg
  generalize hG : f .GPR = G0 at *
  -- mov %rsp,%r8; lea 0x4(%rsp,%r13,4),%r9
  xstep Hc
  xstep Hc
  have hK : ∀ i ∈ xpKeep, i ≠ 8 → i ≠ 9 → (f .GPR)[i]! = G0[i]! := by
    intro i hi h8 h9
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h9), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h8)]
  have h3f : (f .GPR)[3]! = e.j := by xreg; exact h3
  have h9f : (f .GPR)[9]! = c + 16#64 := by xreg; rw [h4, h13, show (3#64 <<< 2#2 : BitVec 64) = 12#64 by decide]; bv_omega
  iapply xgp_oit (k := 0) (by omega) hcfg hrip h3f (by xreg; rw [h4]; simp) h9f hg0 $$ Hc C0 HW
  clear hgpr
  iintro %f1 %⟨hcfg1, hrip1, h81, hk1⟩ C0 HW
  have hl1 := xp_here_len g0 e.i s
  iapply xgp_oit (k := 1) (by omega) hcfg1 hrip1 (by rw [hk1 3 (by decide) (by decide)];  exact h3f) h81
    (by rw [hk1 9 (by decide) (by decide)]; exact h9f) (by omega) $$ Hc C1 HW
  iintro %f2 %⟨hcfg2, hrip2, h82, hk2⟩ C1 HW
  have hl2 := xp_here_len g1 e.i (Jit.jexec (Jit.patchHere g0) e.i s).2
  iapply xgp_oit (k := 2) (by omega) hcfg2 hrip2
    (by rw [hk2 3 (by decide) (by decide), hk1 3 (by decide) (by decide)];  exact h3f) h82
    (by rw [hk2 9 (by decide) (by decide), hk1 9 (by decide) (by decide)]; exact h9f)
    (by omega) $$ Hc C2 HW
  iintro %f3 %⟨hcfg3, hrip3, h83, hk3⟩ C2 HW
  have hl3 := xp_here_len g2 e.i (Jit.jexec (Jit.patchHere g1) e.i (Jit.jexec (Jit.patchHere g0) e.i s).2).2
  iapply xgp_oit (k := 3) (by omega) hcfg3 hrip3
    (by rw [hk3 3 (by decide) (by decide), hk2 3 (by decide) (by decide), hk1 3 (by decide) (by decide)];
        exact h3f) h83
    (by rw [hk3 9 (by decide) (by decide), hk2 9 (by decide) (by decide), hk1 9 (by decide) (by decide)];
        exact h9f)
    (by omega) $$ Hc C3 HW
  iintro %f4 %⟨hcfg4, hrip4, h84, hk4⟩ C3 HW
  rw [xp_all_cons, xp_all_cons, xp_all_cons, xp_all_cons,
    show ∀ s', (Jit.jexec (Jit.patchAll []) e.i s').2 = s' from fun _ => rfl]
  iapply K $$ %f4 %⟨hcfg4, by rw [hrip4]; rfl, ?_⟩ C0 C1 C2 C3 HW
  intro i hi
  have hi' : i ∈ xpKeep ∧ i ≠ 8 ∧ i ≠ 9 := by
    simp only [xgpKeep, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨hi', h8, h9⟩ := hi'
  rw [hk4 i hi' h8, hk3 i hi' h8, hk2 i hi' h8, hk1 i hi' h8]
  exact hK i hi' h8 h9

end SafeJIT.X86.Sep
