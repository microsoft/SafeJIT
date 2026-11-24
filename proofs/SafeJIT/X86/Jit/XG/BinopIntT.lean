import SafeJIT.X86.Jit.XG.BinopIntBase

/-! `gen_binop_int`: the continuation of the code segments (`xbiK`), and the tails (the store of
the result at `0x410a17`, `box_int` and the store at `0x410a08`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [SafeJIT.Holds emit_os_spec.Stmt]

/-- The continuation of a code segment of `gen_binop_int` ending at `rip` with `rsp = c`, `N`
slots below it, the generator state `s`, and the body registers kept. -/
abbrev xbiK (E : CoPset) (Φ : Byte → IP) (e : XGEnv) (N : Nat) (c : Addr) (d : Int) (rip : Addr)
    (s : Jit.JS) : IP :=
  iprop(∀ f', ⌜Cfg f' ∧ f' .RIP = rip ∧ (f' .GPR)[4]! = c ∧ XbiR e d (f' .GPR)⌝ -∗ xgW e N c s -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

/-- The saved registers of `gen_binop_int` (and the pad at `sp - 56`). -/
abbrev xbiFr (Gr : Vector (BitVec 64) 16) (sp : Addr) (w7 : BitVec 64) : IP :=
  iprop(ptsN (sp - 56) (.own 1) rwPerm 8 w7 ∗ ptsN (sp - 48) (.own 1) rwPerm 8 Gr[3]! ∗
      ptsN (sp - 40) (.own 1) rwPerm 8 Gr[5]! ∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[12]! ∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[13]! ∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[14]! ∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[15]!)

/-- The return of `gen_binop_int` with the final state `s`. -/
abbrev xbiRet (E : CoPset) (Φ : Byte → IP) (e : XGEnv) (n : Nat) (sp ra : Addr) (dq : DFrac) (pm : Perm)
    (Gr : Vector (BitVec 64) 16) (s : Jit.JS) : IP :=
  iprop(bytesQ sp dq pm (qword ra) ∗ retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp s)))

variable [SafeJIT.Holds store_stack_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- From `0x410a17` (`ecx = t`): pop the frame and tail-call `store_stack(j, 0, d - 2, t)`. -/
theorem xbi_st {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w7 : BitVec 64}
    {d : Int} {t : Nat}
    (hn : 52 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x410a17#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hR : XbiR e d (f .GPR)) (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 t) (ht : t < 256)
    (hd0 : 2 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 128 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗ xbiFr Gr sp w7 -∗
      xbiRet E Φ e n sp ra dq pm Gr (Jit.jexec (Jit.storeStack 0 (d - 2) t) e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW ⟨P7, P6, P5, P4, P3, P2, P1⟩ ⟨Hr, Hk⟩
  have g13 := hR.r13
  have g3 := hR.r3
  clear hR
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 8 (sp - 48) Gr[3]!, ptsN_eq_bytes 8 (sp - 40) Gr[5]!, ptsN_eq_bytes 8 (sp - 32) Gr[12]!,
    ptsN_eq_bytes 8 (sp - 24) Gr[13]!, ptsN_eq_bytes 8 (sp - 16) Gr[14]!, ptsN_eq_bytes 8 (sp - 8) Gr[15]!]
  -- add $8,%rsp; mov %r13d,%edx; mov %rbx,%rdi; xor %esi,%esi
  xstep Hc
  clear hzf hsf hpf hcf hof
  have e13 : gpr32 f 13 = BitVec.ofInt 32 (d - 2) := by unfold gpr32; xreg; exact g13
  xstep Hc
  rw [e13] at hgpr
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  have q4 : (f .GPR)[4]! = sp - 48 := by xreg; rw [h4]; bv_omega
  have g3' : (f .GPR)[7]! = e.j := by xreg; exact g3
  have g1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 t := by xreg; exact h1
  have g6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by xreg; rfl
  have g2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 (d - 2) := by
    xreg; generalize BitVec.ofInt 32 (d - 2) = x; bv_omega
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with P6 (v := Gr[3]!)
  all_goals try (rw [q4])
  all_goals try mside
  xstep Hc with P5 (v := Gr[5]!)
  all_goals try (rw [show G1[4]! + 8 = sp - 40 by rw [q4]; bv_omega])
  all_goals try mside
  xstep Hc with P4 (v := Gr[12]!)
  all_goals try (rw [show G1[4]! + 8 + 8 = sp - 32 by rw [q4]; bv_omega])
  all_goals try mside
  xstep Hc with P3 (v := Gr[13]!)
  all_goals try (rw [show G1[4]! + 8 + 8 + 8 = sp - 24 by rw [q4]; bv_omega])
  all_goals try mside
  xstep Hc with P2 (v := Gr[14]!)
  all_goals try (rw [show G1[4]! + 8 + 8 + 8 + 8 = sp - 16 by rw [q4]; bv_omega])
  all_goals try mside
  xstep Hc with P1 (v := Gr[15]!)
  all_goals try (rw [show G1[4]! + 8 + 8 + 8 + 8 + 8 = sp - 8 by rw [q4]; bv_omega])
  all_goals try mside
  xstep Hc
  have hsp4 : (f .GPR)[4]! = Gr[4]! := by xreg; rw [q4, hsp]; bv_omega
  have hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hcs' : XGC e f &store_stack#64 := ⟨hcfg, hrip, by rw [hsp4, hsp]; exact hal, by xreg; exact g3'⟩
  ihave P6 := ptsN_of_bytes $$ P6
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P4 := ptsN_of_bytes $$ P4
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P1 := ptsN_of_bytes $$ P1
  ihave HW := xbg_unframe (e := e) (n := n) (sp := sp) (s := s) (by omega) (by omega) $$ HW P7 P6 P5 P4 P3 P2 P1
  have T := xgspec_tail (e := e) (Φ := Φ) (E := E) (n := n) (s := s) (G0 := Gr)
    (m := Jit.storeStack 0 (d - 2) t) (r := noRes) (ra := ra) (dq' := dq) (pm' := pm)
    (R := fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (Jit.jexec (Jit.storeStack 0 (d - 2) t) e.i s).2))
    hsp4 hcs hpm
  rw [hsp] at T
  ihave HS := store_stack_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f) (s := s) (rs := 0) (k := d - 2)
    hcs' (by omega) (by xreg; exact g6) (by xreg; exact g2)
    (by xreg; exact g1) (by decide) (by omega) (by omega) ht (by omega)
  iapply T $$ HS HP HW Hr Hk
  iintro %f' %_ HW
  isplitr
  · ipureintro; trivial
  iexact HW

variable [SafeJIT.Holds box_int_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- From `0x410a08`: `box_int(j, 0)`, then the store tail (`t = AT_INT`). -/
theorem xbi_bi {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w7 : BitVec 64}
    {d : Int}
    (hn : 54 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x410a08#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hR : XbiR e d (f .GPR)) (hd0 : 2 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 256 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗ xbiFr Gr sp w7 -∗
      xbiRet E Φ e n sp ra dq pm Gr
        (Jit.jexec (do Jit.boxInt Jit.RAX; Jit.storeStack Jit.RAX (d - 2) Jit.AT_INT) e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Fr Ret
  have g3 := hR.r3
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  rw [show n - 7 = (n - 8) + 1 by omega]
  have hS : ∀ f', Cfg f' → f' .RIP = 0x40cbe0#64 → f' .GPR = (f .GPR).set! 4 (sp - 56 - 8) →
      ⊢ XGSpec e Φ E (n - 8) f' s (Jit.boxInt 0) noRes := fun f' hc' hr' hg' =>
    box_int_spec ⟨hc', hr', by
        rw [hg']; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega,
      by rw [hg', hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact g3⟩
      (by omega) (by rw [hg', hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
      (by decide) (by omega)
  iapply (xbi_cs (e := e) (Φ := Φ) (E := E) (k := n - 8) (s := s) (by decide) hcfg hrip
    (by xreg; exact h4) (by bv_omega) hS) $$ Hc HP HW
  iintro %f1 %⟨hc1, hr1, h41, hk1⟩ HW
  have hR1 : XbiR e d (f1 .GPR) := by
    refine xbiR_ret hk1 ?_
    rw [hgpr]
    repeat' apply xbiR_set
    all_goals first | decide | exact hR
  have hm : Jit.jexec (do Jit.boxInt Jit.RAX; Jit.storeStack Jit.RAX (d - 2) Jit.AT_INT) e.i s =
      Jit.jexec (Jit.storeStack 0 (d - 2) 1) e.i (Jit.jexec (Jit.boxInt 0) e.i s).2 := rfl
  rw [hm]
  have hlen := (Jit.jgr_boxInt 0).h e.i s
  generalize (Jit.jexec (Jit.boxInt 0) e.i s).2 = s1 at *
  clear hgpr hrip hcfg hR hm hk1
  have hrip : f1 .RIP = 0x410a12#64 := by rw [hr1]; decide
  have hcfg := hc1
  clear hr1 hc1
  generalize hG1 : f1 .GPR = G1 at *
  xstep Hc
  rw [show n - 8 + 1 = n - 7 by omega]
  iapply (xbi_st (e := e) (t := 1) (by omega) hcfg hrip (by xreg; exact h41) hsp hal hs8
    (by rw [hgpr]; exact xbiR_set (by decide) (by decide) hR1) (by xreg; rfl) (by decide) hd0 hd
    (by omega) hpm) $$ Hc HP HW Fr Ret

end SafeJIT.X86.Sep
