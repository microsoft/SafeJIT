import SafeJIT.X86.Jit.XG.UnopIntPut
import SafeJIT.X86.Jit.XG.Q5Len
import SafeJIT.X86.Jit.Intf.XGenOps

/-! `gen_unop_int` (`src/x86_64/jit.c`), the branches of `gen_unop_int_spec`: calls to `load_stack` and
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
  [SafeJIT.Holds emit_os_spec.Stmt]

/-- The registers inside `gen_unop_int` (after the prologue). -/
def xuiJ (e : XGEnv) (Gr : Vector (BitVec 64) 16) (sp : Addr) (k : Int) (rip : Addr) (f : Regs) : Prop :=
  Cfg f ∧ f .RIP = rip ∧ (f .GPR)[4]! = sp - 24 ∧ (f .GPR)[3]! = e.j ∧
    (f .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k ∧
    ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f .GPR)[i]! = Gr[i]!

set_option maxHeartbeats 4000000 in
/-- From `0x40f096` (`ecx` = `AT_INT`): the tail call to `store_stack`. -/
theorem xui_fin {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {k : Int}
    (hJ : xuiJ e Gr sp k 0x40f096#64 f) (h1 : (f .GPR)[1]!.setWidth 32 = 1#32)
    (hn : 50 ≤ n) (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack) (hl : s.buf.length + 128 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x40ef70#64 xuiCode -∗ gP e Φ -∗ xgW e (n - 3) (sp - 24) s -∗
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
    (hA : (A = 0x40f08c#64 ∧ R = 0x40f091#64) ∨ (A = 0x40f0d5#64 ∧ R = 0x40f0da#64) ∨
      (A = 0x40f141#64 ∧ R = 0x40f146#64))
    (hJ : xuiJ e Gr sp k A f) (h7 : (f .GPR)[7]! = e.j) (h6 : (f .GPR)[6]!.setWidth 32 = 0#32)
    (hn : 50 ≤ n) (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack) (hl : s.buf.length + 256 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x40ef70#64 xuiCode -∗ gP e Φ -∗ xgW e (n - 3) (sp - 24) s -∗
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
    first | guard_hyp hrip : f2 .RIP = 0x40f096#64 | xstep Hc
    iapply (xui_fin (f := f2) (Gr := Gr) (k := k) ⟨hcfg, hrip, by xreg; exact h42', by xreg; exact q3,
      by xreg; exact q5, fun i hi h3' h5' h12' => by
        have hx : i ≠ 1 := by simp [calleeSaved] at hi; omega
        rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact qk i hi h3' h5' h12'⟩
      (by xreg; rfl) hn hsp hal hs8 hk0 hk
      (by have := ((Jit.qgr_boxInt Jit.RAX).h e.i s).1; omega) hpm) $$ Hc HP HW P1 P2 P3 Hr Hk

set_option maxHeartbeats 4000000 in
/-- From `0x40f087`: `box_int(j, RAX)`, then `xui_fin`. -/
theorem xui_box {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {k : Int}
    (hJ : xuiJ e Gr sp k 0x40f087#64 f)
    (hn : 50 ≤ n) (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack) (hl : s.buf.length + 256 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x40ef70#64 xuiCode -∗ gP e Φ -∗ xgW e (n - 3) (sp - 24) s -∗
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

set_option maxHeartbeats 8000000 in
/-- `BNOT` (`0x40f0b0`): `emit` of `not %eax`, then `xui_cb`. -/
theorem xui_bnot {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {k : Int}
    (hJ : xuiJ e Gr sp k 0x40f0b0#64 f)
    (hn : 50 ≤ n) (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack) (hl : s.buf.length + 512 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x40ef70#64 xuiCode -∗ gP e Φ -∗ xgW e (n - 3) (sp - 24) s -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.storeStack Jit.RAX k Jit.AT_INT) e.i (Jit.jexec (Jit.boxInt Jit.RAX) e.i
          (Jit.jexec (Jit.emit 0 0 0xf7 2 false 0 0) e.i s).2).2).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h42, g3, g5, gk⟩ := hJ
  iintro #Hc #HP HW P1 P2 P3 Hr Hk
  generalize hG : f .GPR = G0 at *
  rw [show n - 3 = n - 5 + 2 by omega]
  ihave ⟨Hg, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 5 + 2 - 2 = n - 6 + 1 by omega]
  ihave ⟨⟨%v0, Q0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%v1, Q1⟩, Hg⟩ := slots_succ.1 $$ Hg
  ihave ⟨⟨%v2, Q2⟩, -⟩ := slots_succ.1 $$ Hg
  rw [show sp - 24 - BitVec.ofNat 64 (8 * 2) = sp - 40 by bv_omega, show sp - 40 - 8 = sp - 48 by bv_omega,
    show sp - 40 + 8 = sp - 32 by bv_omega]
  -- push $0
  rw [ptsN_eq_bytes 8 (sp - 32) v2, show sp - 32 = sp - 24 - 8 by bv_omega]
  xstep Hc with Q2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  rw [h42] at hgpr
  -- xor %r9d,%r9d; mov $2,%r8d; mov $0xf7,%ecx
  xstep Hc
  xstep Hc
  xstep Hc
  -- push $0
  rw [ptsN_eq_bytes 8 (sp - 40) v1, show sp - 40 = sp - 24 - 8 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try mside
  -- xor %edx,%edx; xor %esi,%esi; mov %rbx,%rdi; call emit
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 48) v0, show sp - 48 = sp - 24 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40f0ce#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra2)
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; bv_omega
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (s := s) (va := 0) (vd := 0)
    (pfx := 0) (w := 0) (opc := 0xf7) (reg := 2) (rm := 0) (mem := false) (disp := 0) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega))
  ihave HM := M
  rw [show sp - 24 - 8 - 8 - 8 = sp - 40 - 8 by bv_omega,
    show sp - 24 - 8 - 8 = sp - 40 by bv_omega, show sp - 24 - 8 = sp - 32 by bv_omega]
  iapply (xgspecR_call (ra := ra2) h4d (by bv_omega)) $$ HM HP HW [Q1 Q2] Q0
  · unfold emitArgs
    rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
    ihave Q1 := ptsN_of_bytes $$ Q1
    ihave Q2 := ptsN_of_bytes $$ Q2
    iframe Q1 Q2
  iintro %f2 %⟨hcfg2, hrip2, h42', hk2⟩ ⟨Q1, Q2⟩ HW
  rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
  replace h42' : (f2 .GPR)[4]! = sp - 40 := by rw [h42']; bv_omega
  have q3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact g3
  have q5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k := by rw [hk2 5 (by decide)]; xreg; exact g5
  have qk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5' h12'
    have hx : i ≠ 4 ∧ i ≠ 9 ∧ i ≠ 8 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hk2 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi h3' h5' h12'
  clear hgpr hk2 hcfg hrip hce h4d M
  subst hra2
  generalize hs1 : (Jit.jexec (Jit.emit 0 0 0xf7 2 false 0 0) e.i s).2 = s1 at *
  have hl1 : s1.buf.length ≤ s.buf.length + 10 := by
    have := xg_emit_len 0 0 0xf7 2 false 0 0 e.i s; rw [← hs1]; exact this
  clear hs1
  generalize hG2 : f2 .GPR = G2 at *
  -- pop %rcx; mov %rbx,%rdi; pop %rsi; xor %esi,%esi
  rw [ptsN_eq_bytes 8 (sp - 40) 0, ptsN_eq_bytes 8 (sp - 32) 0]
  xstep Hc with Q1 (v := (0 : BitVec 64))
  all_goals try (rw [h42'])
  all_goals try mside
  xstep Hc
  xstep Hc with Q2 (v := (0 : BitVec 64))
  all_goals try (simp only [h42', show sp - 40 + 8 = sp - 32 by bv_omega])
  all_goals try mside
  xstep Hc
  ihave Q1 := ptsN_of_bytes $$ Q1
  ihave Q2 := ptsN_of_bytes $$ Q2
  rw [show n - 6 + 1 = n - 5 by omega]
  ihave HW := xgW_pop (e := e) (sp := sp - 24) (n := n - 3) (s := s1) 2 (by omega) (by bv_omega) $$ [HW Q1 Q2]
  · rw [show sp - 24 - BitVec.ofNat 64 (8 * 2) = sp - 40 by bv_omega, show n - 3 - 2 = n - 5 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [Q1]
    · iexists _; iexact Q1
    rw [show sp - 40 + 8 = sp - 32 by bv_omega]
    iapply slots_succ.2
    isplitl [Q2]
    · iexists _; iexact Q2
    iapply slots_zero
  iapply (xui_cb (f := f2) (Gr := Gr) (k := k) (Or.inr (Or.inl ⟨rfl, rfl⟩)) ⟨hcfg, hrip,
    by xreg; rw [h42']; bv_omega, by xreg; exact q3, by xreg; exact q5, fun i hi h3' h5' h12' => by
      have hx : i ≠ 1 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact qk i hi h3' h5' h12'⟩
    (by xreg; exact q3) (by xreg; rfl) hn hsp hal hs8 hk0 hk (by omega) hpm) $$ Hc HP HW P1 P2 P3 Hr Hk

set_option maxHeartbeats 16000000 in
/-- `NEG` (`0x40f0e8`): `test %eax,%eax`, `deopt_if(j, CC_E)`, `neg %eax`, `deopt_if(j, CC_O)`, then
`xui_cb`. -/
theorem xui_neg {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {k : Int}
    (hJ : xuiJ e Gr sp k 0x40f0e8#64 f)
    (hn : 50 ≤ n) (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack) (hl : s.buf.length + 512 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x40ef70#64 xuiCode -∗ gP e Φ -∗ xgW e (n - 3) (sp - 24) s -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.storeStack Jit.RAX k Jit.AT_INT) e.i (Jit.jexec (Jit.boxInt Jit.RAX) e.i
          (Jit.jexec (Jit.deoptIf (some 0)) e.i (Jit.jexec (Jit.emit 0 0 0xf7 3 false 0 0) e.i
            (Jit.jexec (Jit.deoptIf (some 4)) e.i
              (Jit.jexec (Jit.emit 0 0 0x85 0 false 0 0) e.i s).2).2).2).2).2).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h42, g3, g5, gk⟩ := hJ
  iintro #Hc #HP HW P1 P2 P3 Hr Hk
  generalize hG : f .GPR = G0 at *
  rw [show n - 3 = n - 5 + 2 by omega]
  ihave ⟨Hg, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 5 + 2 - 2 = n - 6 + 1 by omega]
  ihave ⟨⟨%v0, Q0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%v1, Q1⟩, Hg⟩ := slots_succ.1 $$ Hg
  ihave ⟨⟨%v2, Q2⟩, -⟩ := slots_succ.1 $$ Hg
  rw [show sp - 24 - BitVec.ofNat 64 (8 * 2) = sp - 40 by bv_omega, show sp - 40 - 8 = sp - 48 by bv_omega,
    show sp - 40 + 8 = sp - 32 by bv_omega]
  -- push $0
  rw [ptsN_eq_bytes 8 (sp - 32) v2, show sp - 32 = sp - 24 - 8 by bv_omega]
  xstep Hc with Q2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  rw [h42] at hgpr
  -- xor %r9d,%r9d; xor %r8d,%r8d; mov $0x85,%ecx
  xstep Hc
  xstep Hc
  xstep Hc
  -- push $0
  rw [ptsN_eq_bytes 8 (sp - 40) v1, show sp - 40 = sp - 24 - 8 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try mside
  -- xor %edx,%edx; xor %esi,%esi; mov %rbx,%rdi; call emit
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 48) v0, show sp - 48 = sp - 24 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40f103#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra2)
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; bv_omega
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (s := s) (va := 0) (vd := 0)
    (pfx := 0) (w := 0) (opc := 0x85) (reg := 0) (rm := 0) (mem := false) (disp := 0) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega))
  ihave HM := M
  rw [show sp - 24 - 8 - 8 - 8 = sp - 40 - 8 by bv_omega,
    show sp - 24 - 8 - 8 = sp - 40 by bv_omega, show sp - 24 - 8 = sp - 32 by bv_omega]
  iapply (xgspecR_call (ra := ra2) h4d (by bv_omega)) $$ HM HP HW [Q1 Q2] Q0
  · unfold emitArgs
    rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
    ihave Q1 := ptsN_of_bytes $$ Q1
    ihave Q2 := ptsN_of_bytes $$ Q2
    iframe Q1 Q2
  iintro %f2 %⟨hcfg2, hrip2, h42', hk2⟩ ⟨Q1, Q2⟩ HW
  rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
  replace h42' : (f2 .GPR)[4]! = sp - 40 := by rw [h42']; bv_omega
  have q3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact g3
  have q5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k := by rw [hk2 5 (by decide)]; xreg; exact g5
  have qk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5' h12'
    have hx : i ≠ 4 ∧ i ≠ 9 ∧ i ≠ 8 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hk2 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi h3' h5' h12'
  clear hgpr hk2 hcfg hrip hce h4d M gk g3 g5 h42
  subst hra2
  generalize hs1 : (Jit.jexec (Jit.emit 0 0 0x85 0 false 0 0) e.i s).2 = s1 at *
  have hl1 : s1.buf.length ≤ s.buf.length + 10 := by
    have := xg_emit_len 0 0 0x85 0 false 0 0 e.i s; rw [← hs1]; exact this
  clear hs1
  generalize hG2 : f2 .GPR = G2 at *
  -- mov $4,%esi; mov %rbx,%rdi; call deopt_if
  xstep Hc
  xstep Hc
  ihave ⟨⟨%w0, R0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) w0]
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40f110#64 := ⟨_, rfl⟩
  xstep Hc with R0 writes (bytesOf 8 ra3)
  all_goals try (first | (xreg; rw [h42']; done) | rw [h42'])
  all_goals try (subst hra3; mside)
  rw [bytesOf_qword ra3]
  have h4d : (f2 .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h42']
  have hce : XGC e f2 &deopt_if#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact q3⟩
  ihave HS := deopt_if_spec (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f2) (s := s1)
    (cc := some 4) hce (by omega) (by xreg; rfl) (by intro c hc; cases hc; omega) (by omega)
  iapply (xgspec_call (ra := ra3) h4d (by bv_omega)) $$ HS HP HW R0
  iintro %f3 %⟨⟨hcfg3, hrip3, h43, hk3⟩, -⟩ HW
  have r3 : (f3 .GPR)[3]! = e.j := by rw [hk3 3 (by decide)]; xreg; exact q3
  have r5 : (f3 .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k := by rw [hk3 5 (by decide)]; xreg; exact q5
  have rk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5' h12'
    have hx : i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hk3 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact qk i hi h3' h5' h12'
  replace h43 : (f3 .GPR)[4]! = sp - 40 := by rw [h43]; bv_omega
  clear hgpr hk3 hcfg hrip hce h4d qk q3 q5 h42'
  subst hra3
  generalize hs2 : (Jit.jexec (Jit.deoptIf (some 4)) e.i s1).2 = s2 at *
  have hl2 : s2.buf.length ≤ s1.buf.length + 6 := by
    have := ((Jit.qgr_deoptIf (some 4)).h e.i s1).1; rw [← hs2]; exact this
  clear hs2
  generalize hG3 : f3 .GPR = G3 at *
  -- second emit: push $0; mov $0xf7,%ecx; xor %r9d,%r9d; push $0; mov $3,%r8d; xor %edx,%edx;
  -- xor %esi,%esi; mov %rbx,%rdi; call emit
  rw [show n - 6 + 1 = n - 7 + 2 by omega]
  ihave ⟨Hg, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 7 + 2 - 2 = n - 8 + 1 by omega]
  ihave ⟨⟨%u0, S0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%u1, S1⟩, Hg⟩ := slots_succ.1 $$ Hg
  ihave ⟨⟨%u2, S2⟩, -⟩ := slots_succ.1 $$ Hg
  rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show sp - 56 - 8 = sp - 64 by bv_omega,
    show sp - 56 + 8 = sp - 48 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 48) u2, show sp - 48 = sp - 40 - 8 by bv_omega]
  xstep Hc with S2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h43])
  all_goals try mside
  rw [h43] at hgpr
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 56) u1, show sp - 56 = sp - 40 - 8 - 8 by bv_omega]
  xstep Hc with S1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 64) u0, show sp - 64 = sp - 40 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra4, hra4⟩ : ∃ v : BitVec 64, v = 0x40f12e#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra4)
  all_goals try (subst hra4; mside)
  rw [bytesOf_qword ra4]
  have h4d : (f3 .GPR)[4]! = sp - 56 - 8 := by xreg; bv_omega
  have hce : XGC e f3 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact r3⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 8) (s := s2) (va := 0) (vd := 0)
    (pfx := 0) (w := 0) (opc := 0xf7) (reg := 3) (rm := 0) (mem := false) (disp := 0) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega))
  ihave HM := M
  rw [show sp - 40 - 8 - 8 - 8 = sp - 56 - 8 by bv_omega,
    show sp - 40 - 8 - 8 = sp - 56 by bv_omega, show sp - 40 - 8 = sp - 48 by bv_omega]
  iapply (xgspecR_call (ra := ra4) h4d (by bv_omega)) $$ HM HP HW [S1 S2] S0
  · unfold emitArgs
    rw [h4d, show sp - 56 - 8 + 8#64 = sp - 56 by bv_omega, show sp - 56 - 8 + 16#64 = sp - 48 by bv_omega]
    ihave S1 := ptsN_of_bytes $$ S1
    ihave S2 := ptsN_of_bytes $$ S2
    iframe S1 S2
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ ⟨S1, S2⟩ HW
  rw [h4d, show sp - 56 - 8 + 8#64 = sp - 56 by bv_omega, show sp - 56 - 8 + 16#64 = sp - 48 by bv_omega]
  replace h44 : (f4 .GPR)[4]! = sp - 56 := by rw [h44]; bv_omega
  have t3 : (f4 .GPR)[3]! = e.j := by rw [hk4 3 (by decide)]; xreg; exact r3
  have t5 : (f4 .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k := by rw [hk4 5 (by decide)]; xreg; exact r5
  have tk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f4 .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5' h12'
    have hx : i ≠ 4 ∧ i ≠ 9 ∧ i ≠ 8 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hk4 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact rk i hi h3' h5' h12'
  clear hgpr hk4 hcfg hrip hce h4d M rk r3 r5 h43
  subst hra4
  generalize hs3 : (Jit.jexec (Jit.emit 0 0 0xf7 3 false 0 0) e.i s2).2 = s3 at *
  have hl3 : s3.buf.length ≤ s2.buf.length + 10 := by
    have := xg_emit_len 0 0 0xf7 3 false 0 0 e.i s2; rw [← hs3]; exact this
  clear hs3
  generalize hG4 : f4 .GPR = G4 at *
  -- add $0x20,%rsp
  xstep Hc
  rw [h44, show sp - 56 + 32#64 = sp - 24 by bv_omega] at hgpr
  rw [show n - 8 + 1 = n - 7 by omega]
  ihave HW := xgW_pop (e := e) (sp := sp - 40) (n := n - 5) (s := s3) 2 (by omega) (by bv_omega) $$ [HW S1 S2]
  · rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show n - 5 - 2 = n - 7 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [S1]
    · iexists _; iexact S1
    rw [show sp - 56 + 8 = sp - 48 by bv_omega]
    iapply slots_succ.2
    isplitl [S2]
    · iexists _; iexact S2
    iapply slots_zero
  ihave HW := xgW_pop (e := e) (sp := sp - 24) (n := n - 3) (s := s3) 2 (by omega) (by bv_omega) $$ [HW Q1 Q2]
  · rw [show sp - 24 - BitVec.ofNat 64 (8 * 2) = sp - 40 by bv_omega, show n - 3 - 2 = n - 5 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [Q1]
    · iexists _; iexact Q1
    rw [show sp - 40 + 8 = sp - 32 by bv_omega]
    iapply slots_succ.2
    isplitl [Q2]
    · iexists _; iexact Q2
    iapply slots_zero
  -- xor %esi,%esi; mov %rbx,%rdi; call deopt_if
  xstep Hc
  xstep Hc
  have h4x : (f4 .GPR)[4]! = sp - 24 := by xreg
  rw [show n - 3 = n - 4 + 1 by omega]
  ihave ⟨⟨%w1, R1⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 24 - 8) w1]
  obtain ⟨ra5, hra5⟩ : ∃ v : BitVec 64, v = 0x40f13c#64 := ⟨_, rfl⟩
  xstep Hc with R1 writes (bytesOf 8 ra5)
  all_goals try (subst hra5; mside)
  rw [bytesOf_qword ra5]
  have h4d : (f4 .GPR)[4]! = sp - 24 - 8 := by xreg
  have hce : XGC e f4 &deopt_if#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact t3⟩
  ihave HS := deopt_if_spec (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f4) (s := s3)
    (cc := some 0) hce (by omega) (by xreg; rfl) (by intro c hc; cases hc; omega) (by omega)
  iapply (xgspec_call (ra := ra5) h4d (by bv_omega)) $$ HS HP HW R1
  iintro %f5 %⟨⟨hcfg5, hrip5, h45, hk5⟩, -⟩ HW
  have u3 : (f5 .GPR)[3]! = e.j := by rw [hk5 3 (by decide)]; xreg; exact t3
  have u5 : (f5 .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k := by rw [hk5 5 (by decide)]; xreg; exact t5
  have uk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f5 .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5' h12'
    have hx : i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hk5 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact tk i hi h3' h5' h12'
  replace h45 : (f5 .GPR)[4]! = sp - 24 := by rw [h45]; bv_omega
  clear hgpr hk5 hcfg hrip hce h4d tk t3 t5 h44 h4x
  subst hra5
  generalize hs4 : (Jit.jexec (Jit.deoptIf (some 0)) e.i s3).2 = s4 at *
  have hl4 : s4.buf.length ≤ s3.buf.length + 6 := by
    have := ((Jit.qgr_deoptIf (some 0)).h e.i s3).1; rw [← hs4]; exact this
  clear hs4
  rw [show n - 4 + 1 = n - 3 by omega]
  generalize hG5 : f5 .GPR = G5 at *
  -- xor %esi,%esi; mov %rbx,%rdi
  xstep Hc
  xstep Hc
  iapply (xui_cb (f := f5) (Gr := Gr) (k := k) (Or.inr (Or.inr ⟨rfl, rfl⟩)) ⟨hcfg, hrip,
    by xreg; exact h45, by xreg; exact u3, by xreg; exact u5, fun i hi h3' h5' h12' => by
      have hx : i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact uk i hi h3' h5' h12'⟩
    (by xreg; exact u3) (by xreg; rfl) hn hsp hal hs8 hk0 hk (by omega) hpm) $$ Hc HP HW P1 P2 P3 Hr Hk

set_option maxHeartbeats 16000000 in
/-- `NOT` (`0x40efb6`): `test %eax,%eax`, `sete %al`, `movzbl %al,%eax`, `box_bool(j, RAX)`, then the
tail call `store_stack(j, RAX, k, AT_BOOL)`. -/
theorem xui_not {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {k : Int}
    (hJ : xuiJ e Gr sp k 0x40efb6#64 f)
    (hn : 50 ≤ n) (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack) (hl : s.buf.length + 512 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x40ef70#64 xuiCode -∗ gP e Φ -∗ xgW e (n - 3) (sp - 24) s -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.storeStack Jit.RAX k Jit.AT_BOOL) e.i (Jit.jexec (Jit.boxBool Jit.RAX) e.i
          (Jit.jexec (Jit.emit 0 0 0xfb6 0 false 0 0) e.i (Jit.jexec (Jit.emit 0 0 0xf94 0 false 0 0) e.i
            (Jit.jexec (Jit.emit 0 0 0x85 0 false 0 0) e.i s).2).2).2).2).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h42, g3, g5, gk⟩ := hJ
  iintro #Hc #HP HW P1 P2 P3 Hr Hk
  generalize hG : f .GPR = G0 at *
  rw [show n - 3 = n - 5 + 2 by omega]
  ihave ⟨Hg, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 5 + 2 - 2 = n - 6 + 1 by omega]
  ihave ⟨⟨%v0, Q0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%v1, Q1⟩, Hg⟩ := slots_succ.1 $$ Hg
  ihave ⟨⟨%v2, Q2⟩, -⟩ := slots_succ.1 $$ Hg
  rw [show sp - 24 - BitVec.ofNat 64 (8 * 2) = sp - 40 by bv_omega, show sp - 40 - 8 = sp - 48 by bv_omega,
    show sp - 40 + 8 = sp - 32 by bv_omega]
  -- push $0
  rw [ptsN_eq_bytes 8 (sp - 32) v2, show sp - 32 = sp - 24 - 8 by bv_omega]
  xstep Hc with Q2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  rw [h42] at hgpr
  -- mov %rbx,%rdi; xor %r9d,%r9d; xor %r8d,%r8d
  xstep Hc
  xstep Hc
  xstep Hc
  -- push $0
  rw [ptsN_eq_bytes 8 (sp - 40) v1, show sp - 40 = sp - 24 - 8 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try mside
  -- mov $0x85,%ecx; xor %edx,%edx; xor %esi,%esi; call emit
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 48) v0, show sp - 48 = sp - 24 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40efd1#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra2)
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; bv_omega
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (s := s) (va := 0) (vd := 0)
    (pfx := 0) (w := 0) (opc := 0x85) (reg := 0) (rm := 0) (mem := false) (disp := 0) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega))
  ihave HM := M
  rw [show sp - 24 - 8 - 8 - 8 = sp - 40 - 8 by bv_omega,
    show sp - 24 - 8 - 8 = sp - 40 by bv_omega, show sp - 24 - 8 = sp - 32 by bv_omega]
  iapply (xgspecR_call (ra := ra2) h4d (by bv_omega)) $$ HM HP HW [Q1 Q2] Q0
  · unfold emitArgs
    rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
    ihave Q1 := ptsN_of_bytes $$ Q1
    ihave Q2 := ptsN_of_bytes $$ Q2
    iframe Q1 Q2
  iintro %f2 %⟨hcfg2, hrip2, h42', hk2⟩ ⟨Q1, Q2⟩ HW
  rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
  replace h42' : (f2 .GPR)[4]! = sp - 40 := by rw [h42']; bv_omega
  have q3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact g3
  have q5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k := by rw [hk2 5 (by decide)]; xreg; exact g5
  have qk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5' h12'
    have hx : i ≠ 4 ∧ i ≠ 9 ∧ i ≠ 8 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hk2 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi h3' h5' h12'
  clear hgpr hk2 hcfg hrip hce h4d M gk g3 g5 h42
  subst hra2
  generalize hs1 : (Jit.jexec (Jit.emit 0 0 0x85 0 false 0 0) e.i s).2 = s1 at *
  have hl1 : s1.buf.length ≤ s.buf.length + 10 := by
    have := xg_emit_len 0 0 0x85 0 false 0 0 e.i s; rw [← hs1]; exact this
  clear hs1
  generalize hG3 : f2 .GPR = G3 at *
  -- second emit: push $0; mov %rbx,%rdi; xor %r9d,%r9d; push $0; xor %r8d,%r8d; mov $0xf94,%ecx;
  -- xor %edx,%edx; xor %esi,%esi; call emit
  rw [show n - 6 + 1 = n - 7 + 2 by omega]
  ihave ⟨Hg, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 7 + 2 - 2 = n - 8 + 1 by omega]
  ihave ⟨⟨%u0, S0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%u1, S1⟩, Hg⟩ := slots_succ.1 $$ Hg
  ihave ⟨⟨%u2, S2⟩, -⟩ := slots_succ.1 $$ Hg
  rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show sp - 56 - 8 = sp - 64 by bv_omega,
    show sp - 56 + 8 = sp - 48 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 48) u2, show sp - 48 = sp - 40 - 8 by bv_omega]
  xstep Hc with S2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h42'])
  all_goals try mside
  rw [h42'] at hgpr
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 56) u1, show sp - 56 = sp - 40 - 8 - 8 by bv_omega]
  xstep Hc with S1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 64) u0, show sp - 64 = sp - 40 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra4, hra4⟩ : ∃ v : BitVec 64, v = 0x40efec#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra4)
  all_goals try (subst hra4; mside)
  rw [bytesOf_qword ra4]
  have h4d : (f2 .GPR)[4]! = sp - 56 - 8 := by xreg; bv_omega
  have hce : XGC e f2 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact q3⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 8) (s := s1) (va := 0) (vd := 0)
    (pfx := 0) (w := 0) (opc := 0xf94) (reg := 0) (rm := 0) (mem := false) (disp := 0) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega))
  ihave HM := M
  rw [show sp - 40 - 8 - 8 - 8 = sp - 56 - 8 by bv_omega,
    show sp - 40 - 8 - 8 = sp - 56 by bv_omega, show sp - 40 - 8 = sp - 48 by bv_omega]
  iapply (xgspecR_call (ra := ra4) h4d (by bv_omega)) $$ HM HP HW [S1 S2] S0
  · unfold emitArgs
    rw [h4d, show sp - 56 - 8 + 8#64 = sp - 56 by bv_omega, show sp - 56 - 8 + 16#64 = sp - 48 by bv_omega]
    ihave S1 := ptsN_of_bytes $$ S1
    ihave S2 := ptsN_of_bytes $$ S2
    iframe S1 S2
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ ⟨S1, S2⟩ HW
  rw [h4d, show sp - 56 - 8 + 8#64 = sp - 56 by bv_omega, show sp - 56 - 8 + 16#64 = sp - 48 by bv_omega]
  replace h44 : (f4 .GPR)[4]! = sp - 56 := by rw [h44]; bv_omega
  have t3 : (f4 .GPR)[3]! = e.j := by rw [hk4 3 (by decide)]; xreg; exact q3
  have t5 : (f4 .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k := by rw [hk4 5 (by decide)]; xreg; exact q5
  have tk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f4 .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5' h12'
    have hx : i ≠ 4 ∧ i ≠ 9 ∧ i ≠ 8 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hk4 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact qk i hi h3' h5' h12'
  clear hgpr hk4 hcfg hrip hce h4d M qk q3 q5 h42'
  subst hra4
  generalize hs3 : (Jit.jexec (Jit.emit 0 0 0xf94 0 false 0 0) e.i s1).2 = s3 at *
  have hl3 : s3.buf.length ≤ s1.buf.length + 10 := by
    have := xg_emit_len 0 0 0xf94 0 false 0 0 e.i s1; rw [← hs3]; exact this
  clear hs3
  generalize hG4 : f4 .GPR = G4 at *
  -- add $0x20,%rsp
  xstep Hc
  rw [h44, show sp - 56 + 32#64 = sp - 24 by bv_omega] at hgpr
  rw [show n - 8 + 1 = n - 7 by omega]
  ihave HW := xgW_pop (e := e) (sp := sp - 40) (n := n - 5) (s := s3) 2 (by omega) (by bv_omega) $$ [HW S1 S2]
  · rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show n - 5 - 2 = n - 7 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [S1]
    · iexists _; iexact S1
    rw [show sp - 56 + 8 = sp - 48 by bv_omega]
    iapply slots_succ.2
    isplitl [S2]
    · iexists _; iexact S2
    iapply slots_zero
  ihave HW := xgW_pop (e := e) (sp := sp - 24) (n := n - 3) (s := s3) 2 (by omega) (by bv_omega) $$ [HW Q1 Q2]
  · rw [show sp - 24 - BitVec.ofNat 64 (8 * 2) = sp - 40 by bv_omega, show n - 3 - 2 = n - 5 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [Q1]
    · iexists _; iexact Q1
    rw [show sp - 40 + 8 = sp - 32 by bv_omega]
    iapply slots_succ.2
    isplitl [Q2]
    · iexists _; iexact Q2
    iapply slots_zero
  -- third emit: mov $0xfb6,%ecx; xor %edx,%edx; push $0; mov %rbx,%rdi; xor %r9d,%r9d;
  -- xor %r8d,%r8d; push $0; xor %esi,%esi; call emit
  xstep Hc
  xstep Hc
  rw [show n - 3 = n - 5 + 2 by omega]
  ihave ⟨Hg, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 5 + 2 - 2 = n - 6 + 1 by omega]
  ihave ⟨⟨%x0, T0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%x1, T1⟩, Hg⟩ := slots_succ.1 $$ Hg
  ihave ⟨⟨%x2, T2⟩, -⟩ := slots_succ.1 $$ Hg
  rw [show sp - 24 - BitVec.ofNat 64 (8 * 2) = sp - 40 by bv_omega, show sp - 40 - 8 = sp - 48 by bv_omega,
    show sp - 40 + 8 = sp - 32 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 32) x2, show sp - 32 = sp - 24 - 8 by bv_omega]
  xstep Hc with T2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 40) x1, show sp - 40 = sp - 24 - 8 - 8 by bv_omega]
  xstep Hc with T1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try mside
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 48) x0, show sp - 48 = sp - 24 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra5, hra5⟩ : ∃ v : BitVec 64, v = 0x40f00b#64 := ⟨_, rfl⟩
  xstep Hc with T0 writes (bytesOf 8 ra5)
  all_goals try (subst hra5; mside)
  rw [bytesOf_qword ra5]
  have h4d : (f4 .GPR)[4]! = sp - 40 - 8 := by xreg; bv_omega
  have hce : XGC e f4 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact t3⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (s := s3) (va := 0) (vd := 0)
    (pfx := 0) (w := 0) (opc := 0xfb6) (reg := 0) (rm := 0) (mem := false) (disp := 0) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega))
  ihave HM := M
  rw [show sp - 24 - 8 - 8 - 8 = sp - 40 - 8 by bv_omega,
    show sp - 24 - 8 - 8 = sp - 40 by bv_omega, show sp - 24 - 8 = sp - 32 by bv_omega]
  iapply (xgspecR_call (ra := ra5) h4d (by bv_omega)) $$ HM HP HW [T1 T2] T0
  · unfold emitArgs
    rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
    ihave T1 := ptsN_of_bytes $$ T1
    ihave T2 := ptsN_of_bytes $$ T2
    iframe T1 T2
  iintro %f5 %⟨hcfg5, hrip5, h45, hk5⟩ ⟨T1, T2⟩ HW
  rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
  replace h45 : (f5 .GPR)[4]! = sp - 40 := by rw [h45]; bv_omega
  have u3 : (f5 .GPR)[3]! = e.j := by rw [hk5 3 (by decide)]; xreg; exact t3
  have u5 : (f5 .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k := by rw [hk5 5 (by decide)]; xreg; exact t5
  have uk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f5 .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5' h12'
    have hx : i ≠ 4 ∧ i ≠ 9 ∧ i ≠ 8 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hk5 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact tk i hi h3' h5' h12'
  clear hgpr hk5 hcfg hrip hce h4d M tk t3 t5 h44
  subst hra5
  generalize hs4 : (Jit.jexec (Jit.emit 0 0 0xfb6 0 false 0 0) e.i s3).2 = s4 at *
  have hl4 : s4.buf.length ≤ s3.buf.length + 10 := by
    have := xg_emit_len 0 0 0xfb6 0 false 0 0 e.i s3; rw [← hs4]; exact this
  clear hs4
  generalize hG5 : f5 .GPR = G5 at *
  -- mov %rbx,%rdi; xor %esi,%esi; call box_bool
  xstep Hc
  xstep Hc
  ihave ⟨⟨%w1, R1⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) w1]
  obtain ⟨ra6, hra6⟩ : ∃ v : BitVec 64, v = 0x40f015#64 := ⟨_, rfl⟩
  xstep Hc with R1 writes (bytesOf 8 ra6)
  all_goals try (first | (xreg; rw [h45]; done) | rw [h45])
  all_goals try (subst hra6; mside)
  rw [bytesOf_qword ra6]
  have h4d : (f5 .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h45]
  have hce : XGC e f5 &box_bool#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact u3⟩
  ihave HS := box_bool_spec (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f5) (s := s4) (r := Jit.RAX)
    hce (by omega) (by xreg; rfl) (by decide) (by omega)
  iapply (xgspec_call (ra := ra6) h4d (by bv_omega)) $$ HS HP HW R1
  iintro %f6 %⟨⟨hcfg6, hrip6, h46, hk6⟩, -⟩ HW
  have v3 : (f6 .GPR)[3]! = e.j := by rw [hk6 3 (by decide)]; xreg; exact u3
  have v5 : (f6 .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k := by rw [hk6 5 (by decide)]; xreg; exact u5
  have vk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f6 .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5' h12'
    have hx : i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hk6 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact uk i hi h3' h5' h12'
  have v12 : (f6 .GPR)[12]! = (f5 .GPR)[12]! := hk6 12 (by decide)
  replace h46 : (f6 .GPR)[4]! = sp - 40 := by rw [h46]; bv_omega
  clear hk6 hce h4d
  subst hra6
  generalize hs5 : (Jit.jexec (Jit.boxBool Jit.RAX) e.i s4).2 = s5 at *
  have hl5 : s5.buf.length ≤ s4.buf.length + 24 := by
    have := ((Jit.qgr_boxBool Jit.RAX).h e.i s4).1; rw [← hs5]; exact this
  clear hs5
  rw [show n - 6 + 1 = n - 5 by omega]
  generalize hG6 : f6 .GPR = G6 at *
  -- pop %rax; mov %rbx,%rdi; pop %rdx; mov $3,%ecx; pop %rbx; mov %ebp,%edx; xor %esi,%esi;
  -- pop %rbp; pop %r12; jmp store_stack
  rw [ptsN_eq_bytes 8 (sp - 40) 0, ptsN_eq_bytes 8 (sp - 32) 0]
  xstep Hc with T1 (v := (0 : BitVec 64))
  all_goals try (rw [h46])
  all_goals try mside
  xstep Hc
  xstep Hc with T2 (v := (0 : BitVec 64))
  all_goals try (simp only [h46, show sp - 40 + 8 = sp - 32 by bv_omega])
  all_goals try mside
  xstep Hc
  rw [h46, show sp - 40 + 8 + 8 = sp - 24 by bv_omega] at hgpr
  rw [ptsN_eq_bytes 8 (sp - 24) Gr[3]!, ptsN_eq_bytes 8 (sp - 16) Gr[5]!, ptsN_eq_bytes 8 (sp - 8) Gr[12]!]
  xstep Hc with P1 (v := Gr[3]!)
  all_goals try mside
  have e5 : gpr32 f6 5 = BitVec.ofInt 32 k := by unfold gpr32; xreg; exact v5
  xstep Hc
  rw [e5] at hgpr
  xstep Hc
  have hpa : sp - 24 + 8 = sp - 16 := by bv_omega
  have hpb : sp - 16 + 8 = sp - 8 := by bv_omega
  xstep Hc with P2 (v := Gr[5]!)
  all_goals try (simp only [hpa])
  all_goals try mside
  xstep Hc with P3 (v := Gr[12]!)
  all_goals try (simp only [hpa, hpb])
  all_goals try mside
  xstep Hc
  have hsp4 : (f6 .GPR)[4]! = Gr[4]! := by xreg; rw [hsp]; bv_omega
  have hcs : ∀ i ∈ calleeSaved, (f6 .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      first | rfl | exact vk _ (by decide) (by decide) (by decide) (by decide)
  have hcs' : XGC e f6 &store_stack#64 := ⟨hcfg, hrip, by rw [hsp4, hsp]; exact hal, by xreg; exact v3⟩
  ihave T1 := ptsN_of_bytes $$ T1
  ihave T2 := ptsN_of_bytes $$ T2
  ihave P1 := ptsN_of_bytes $$ P1
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P3 := ptsN_of_bytes $$ P3
  ihave HW := xgW_pop (e := e) (sp := sp - 24) (n := n - 3) (s := s5) 2 (by omega) (by bv_omega) $$ [HW T1 T2]
  · rw [show sp - 24 - BitVec.ofNat 64 (8 * 2) = sp - 40 by bv_omega, show n - 3 - 2 = n - 5 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [T1]
    · iexists _; iexact T1
    rw [show sp - 40 + 8 = sp - 32 by bv_omega]
    iapply slots_succ.2
    isplitl [T2]
    · iexists _; iexact T2
    iapply slots_zero
  ihave HW := xgW_pop (e := e) (sp := sp) (n := n) (s := s5) 3 (by omega) (by omega) $$ [HW P1 P2 P3]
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
  have T := xgspec_tail (e := e) (Φ := Φ) (E := E) (n := n) (s := s5) (G0 := Gr)
    (m := Jit.storeStack Jit.RAX k Jit.AT_BOOL) (r := noRes) (ra := ra) (dq' := dq) (pm' := pm)
    (R := fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (Jit.jexec (Jit.storeStack Jit.RAX k Jit.AT_BOOL) e.i s5).2))
    hsp4 hcs hpm
  rw [hsp] at T
  ihave HS := store_stack_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f6) (s := s5) (rs := Jit.RAX) (k := k)
    (t := Jit.AT_BOOL)
    hcs' (by omega) (by xreg; rfl) (by xreg; generalize BitVec.ofInt 32 k = x; bv_omega)
    (by xreg; rfl) (by decide) hk0 hk (by decide) (by omega)
  iapply T $$ HS HP HW Hr Hk
  iintro %f' %_ HW
  isplitr
  · ipureintro; trivial
  iexact HW

end SafeJIT.X86.Sep
