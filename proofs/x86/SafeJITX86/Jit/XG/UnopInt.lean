import SafeJITX86.Jit.XG.UnopIntPut
import SafeJITX86.Jit.XG.Q5Len
import SafeJITX86.Jit.Intf.XGenOps

/-! `gen_unop_int` (`src/x86_64/jit.c`): proof of `gen_unop_int_spec`: calls to `load_stack` and
`guard_int`, a dispatch on `op` (`NOT`, `BNOT`, `NEG`, `INC`/`DEC`, others), then `box_int` (or
`box_bool`) and a tail call to `store_stack`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

variable [SafeJIT.Holds load_stack_spec.Stmt] [SafeJIT.Holds guard_int_spec.Stmt]
  [SafeJIT.Holds store_stack_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]
  [SafeJIT.Holds box_int_spec.Stmt] [SafeJIT.Holds box_bool_spec.Stmt] [SafeJIT.Holds deopt_if_spec.Stmt]

/-- The registers inside `gen_unop_int` (after the prologue). -/
def xuiJ (e : XGEnv) (Gr : Vector (BitVec 64) 16) (sp : Addr) (k : Int) (rip : Addr) (f : Regs) : Prop :=
  Cfg f ∧ f .RIP = rip ∧ (f .GPR)[4]! = sp - 24 ∧ (f .GPR)[3]! = e.j ∧
    (f .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k ∧
    ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f .GPR)[i]! = Gr[i]!

set_option maxHeartbeats 4000000 in
/-- From `0x4100d6` (`ecx` = `AT_INT`): the tail call to `store_stack`. -/
theorem xui_fin {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {k : Int}
    (hJ : xuiJ e Gr sp k 0x4100d6#64 f) (h1 : (f .GPR)[1]!.setWidth 32 = 1#32)
    (hn : 44 ≤ n) (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack) (hl : s.buf.length + 128 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x40ffb0#64 xuiCode -∗ gP e Φ -∗ xgW e (n - 3) (sp - 24) s -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.storeStack Jit.RAX k Jit.AT_INT) e.i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h42, g3, g5, gk⟩ := hJ
  iintro #Hc #HP HW P1 P2 P3 Hr Hk
  generalize hG2 : f .GPR = G2 at *
  have e5 : gpr32 f 5 = BitVec.ofInt 32 k := by unfold gpr32; rw [hG2]; exact g5
  -- mov %ebp,%edx; mov %rbx,%rdi; xor %esi,%esi
  xstep Hc
  rw [e5] at hgpr
  xstep Hc
  xstep Hc
  -- pop rbx; pop rbp; pop r12
  rw [ptsN_eq_bytes 8 (sp - 24) Gr[3]!, ptsN_eq_bytes 8 (sp - 16) Gr[5]!, ptsN_eq_bytes 8 (sp - 8) Gr[12]!]
  xstep Hc with P1 (v := Gr[3]!)
  all_goals try (rw [h42])
  all_goals try mside
  have hpa : sp - 24 + 8 = sp - 16 := by bv_omega
  have hpb : sp - 16 + 8 = sp - 8 := by bv_omega
  xstep Hc with P2 (v := Gr[5]!)
  all_goals try (simp only [h42, hpa])
  all_goals try mside
  xstep Hc with P3 (v := Gr[12]!)
  all_goals try (simp only [h42, hpa, hpb])
  all_goals try mside
  -- jmp store_stack
  xstep Hc
  have hsp4 : (f .GPR)[4]! = Gr[4]! := by xreg; rw [h42, hsp]; bv_omega
  have hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      first | rfl | exact gk _ (by decide) (by decide) (by decide) (by decide)
  have hcs' : XGC e f &store_stack#64 := ⟨hcfg, hrip, by rw [hsp4, hsp]; exact hal, by xreg; exact g3⟩
  ihave P1 := ptsN_of_bytes $$ P1
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P3 := ptsN_of_bytes $$ P3
  ihave HW := xgW_pop (e := e) (sp := sp) (n := n) (s := s) 3 (by omega) (by omega) $$ [HW P1 P2 P3]
  · rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 from rfl]
    iframe HW
    iapply slots_succ.2
    isplitl [P1]
    · iexists _; iexact P1
    rw [hpa]
    iapply slots_succ.2
    isplitl [P2]
    · iexists _; iexact P2
    rw [hpb]
    iapply slots_succ.2
    isplitl [P3]
    · iexists _; iexact P3
    iapply slots_zero
  have T := xgspec_tail (e := e) (Φ := Φ) (E := E) (n := n) (s := s) (G0 := Gr)
    (m := Jit.storeStack Jit.RAX k Jit.AT_INT) (r := noRes) (ra := ra) (dq' := dq) (pm' := pm)
    (R := fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (Jit.jexec (Jit.storeStack Jit.RAX k Jit.AT_INT) e.i s).2))
    hsp4 hcs hpm
  rw [hsp] at T
  ihave HS := store_stack_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f) (s := s) (rs := Jit.RAX) (k := k)
    (t := Jit.AT_INT)
    hcs' (by omega) (by xreg; rfl) (by xreg; generalize BitVec.ofInt 32 k = x; bv_omega)
    (by xreg; exact h1) (by decide) hk0 hk (by decide) hl
  iapply T $$ HS HP HW Hr Hk
  iintro %f' %_ HW
  isplitr
  · ipureintro; trivial
  iexact HW

set_option maxHeartbeats 4000000 in
/-- At one of the three calls of `box_int(j, RAX)` (`A`, returning to `R`): the call, `mov $1,%ecx`,
then `xui_fin`. -/
theorem xui_cb {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {k : Int} {A R : Addr}
    (hA : (A = 0x4100cc#64 ∧ R = 0x4100d1#64) ∨ (A = 0x410115#64 ∧ R = 0x41011a#64) ∨
      (A = 0x410181#64 ∧ R = 0x410186#64))
    (hJ : xuiJ e Gr sp k A f) (h7 : (f .GPR)[7]! = e.j) (h6 : (f .GPR)[6]!.setWidth 32 = 0#32)
    (hn : 44 ≤ n) (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack) (hl : s.buf.length + 256 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x40ffb0#64 xuiCode -∗ gP e Φ -∗ xgW e (n - 3) (sp - 24) s -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.storeStack Jit.RAX k Jit.AT_INT) e.i (Jit.jexec (Jit.boxInt Jit.RAX) e.i s).2).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h42, g3, g5, gk⟩ := hJ
  iintro #Hc #HP HW P1 P2 P3 Hr Hk
  generalize hG : f .GPR = G0 at *
  -- call box_int
  rw [show n - 3 = n - 4 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 24 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = R := ⟨_, rfl⟩
  rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    xstep Hc with P0 writes (bytesOf 8 ra1)
    all_goals try (first | (xreg; rw [h42]; done) | rw [h42])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f .GPR)[4]! = sp - 24 - 8 := by xreg; rw [h42]
    have hce : XGC e f &box_int#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h7⟩
    ihave HS := box_int_spec (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f) (s := s) (r := Jit.RAX)
      hce (by omega) (by xreg; exact h6) (by decide) (by omega)
    iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
    iintro %f2 %⟨⟨hcfg2, hrip2, h42', hk2⟩, -⟩ HW
    have q3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact g3
    have q5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k := by rw [hk2 5 (by decide)]; xreg; exact g5
    have qk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f2 .GPR)[i]! = Gr[i]! := by
      intro i hi h3' h5' h12'
      have hx : i ≠ 4 := by simp [calleeSaved] at hi; omega
      rw [hk2 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi h3' h5' h12'
    replace h42' : (f2 .GPR)[4]! = sp - 24 := by rw [h42']; bv_omega
    clear hgpr hk2 hcfg hrip hce h4d
    subst hra1
    rw [show n - 4 + 1 = n - 3 by omega]
    generalize hG2 : f2 .GPR = G2 at *
    -- mov $0x1,%ecx (; jmp)
    xstep Hc
    first | guard_hyp hrip : f2 .RIP = 0x4100d6#64 | xstep Hc
    iapply (xui_fin (f := f2) (Gr := Gr) (k := k) ⟨hcfg, hrip, by xreg; exact h42', by xreg; exact q3,
      by xreg; exact q5, fun i hi h3' h5' h12' => by
        have hx : i ≠ 1 := by simp [calleeSaved] at hi; omega
        rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact qk i hi h3' h5' h12'⟩
      (by xreg; rfl) hn hsp hal hs8 hk0 hk
      (by have := ((Jit.qgr_boxInt Jit.RAX).h e.i s).1; omega) hpm) $$ Hc HP HW P1 P2 P3 Hr Hk

set_option maxHeartbeats 4000000 in
/-- From `0x4100c7`: `box_int(j, RAX)`, then `xui_fin`. -/
theorem xui_box {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {k : Int}
    (hJ : xuiJ e Gr sp k 0x4100c7#64 f)
    (hn : 44 ≤ n) (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack) (hl : s.buf.length + 256 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x40ffb0#64 xuiCode -∗ gP e Φ -∗ xgW e (n - 3) (sp - 24) s -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.storeStack Jit.RAX k Jit.AT_INT) e.i (Jit.jexec (Jit.boxInt Jit.RAX) e.i s).2).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h42, g3, g5, gk⟩ := hJ
  iintro #Hc #HP HW P1 P2 P3 Hr Hk
  generalize hG : f .GPR = G0 at *
  -- xor %esi,%esi; mov %rbx,%rdi
  xstep Hc
  xstep Hc
  iapply (xui_cb (f := f) (Gr := Gr) (k := k) (Or.inl ⟨rfl, rfl⟩) ⟨hcfg, hrip, by xreg; exact h42,
    by xreg; exact g3, by xreg; exact g5, fun i hi h3' h5' h12' => by
      have hx : i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi h3' h5' h12'⟩
    (by xreg; exact g3) (by xreg; rfl) hn hsp hal hs8 hk0 hk hl hpm) $$ Hc HP HW P1 P2 P3 Hr Hk

end SafeJIT.X86.Sep
