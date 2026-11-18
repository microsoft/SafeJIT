import SafeJITX86.Jit.XJcIterOpCond2

/-! # `xji_case` for `JMP_IF_FALSE`/`JMP_IF_TRUE`: the boolean and int paths -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `xjoGoal` with the spill at `S + 8` holding `v`. -/
def xjoGoal8 (E : CoPset) (Φ : Byte → IP) (f g : Regs) (os : OS) (pm : Perm) (S p pmp : Addr)
    (fi : FnInfo) (fb : List Byte) (pc op : Nat) (v : BitVec 32) (s : Jit.JS) (rs : Nat × Jit.JS) : IP :=
  iprop(□ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗
      xjcPc S pc -∗ xjo14Fr8 S f p v -∗ xjOs os -∗ bytesQ fi.fbP (.own 1) rwPerm fb -∗
      xjSt (S + 0x60#64) pmp s -∗
      (∀ g', ⌜XJiT g' S p pmp pc (pc + opSize op + rs.1) rs.2⌝ -∗
        xjcPc S pc -∗ xjcFr0 S f p -∗ xjOs os -∗ bytesQ fi.fbP (.own 1) rwPerm fb -∗
        xjSt (S + 0x60#64) pmp rs.2 -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }})

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xh_jump_to_pc_if_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x40d283`: `emit(j, 0, 1, 0x39, 15, 0, 7, 0)` (`cmp rdi, r15`), then the jump. -/
theorem xjo14_cjB {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc op t : Nat} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x40d283#64) (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op))
    (h10 : (g .GPR)[10]!.setWidth 32 = BitVec.ofNat 32 op) (h15 : (g .GPR)[15]! = BitVec.ofNat 64 t)
    (hop : op = 34 ∨ op = 35) (ht : t < s.pcMap.length) (ht' : t < 2 ^ 31)
    (hF : s.fix.length + 1 < 2 ^ 27) (hl : s.buf.length + 1040 < 2 ^ 29) :
    ⊢ xjoGoal E Φ fr g os pm S p pmp fi fb pc op s
      (0, (Jit.jexec (Jit.jumpToPcIf (some (if op = 35 then 5 else 4)) t) (xjcIn fi fb)
        (Jit.jexec (Jit.emit 0 1 0x39 15 false 7 0) (xjcIn fi fb) s).2).2) := by
  unfold xjoGoal
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave #Hc := (rtCtx_text.trans xjo14_cjb_code) $$ HR
  ihave ⟨Hp, Hs8, Hs16, Hs, Kfr⟩ := xjo14_fr_open2 33 (by decide) $$ Hfr
  rw [show BitVec.ofNat 64 (8 * 33) = 264#64 from rfl]
  ihave ⟨%x8, %y8, Hx8, Hy8⟩ := xji_sl4 $$ Hs8
  have L := xjo5_lay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, Ha, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, -⟩ := L $$ Hs
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega]
  generalize hG : g .GPR = G0 at *
  have g10 : gpr32 g 10 = BitVec.ofNat 32 op := by simp only [gpr32]; rw [hG]; exact h10
  xstep Hc with Hx8 writes (bytesOf 4 (BitVec.ofNat 32 op))
  all_goals try rw [h4]
  all_goals try rw [g10]
  all_goals try xji_side
  xstep Hc
  xstep Hc
  xstep Hc
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  generalize hF1 : f .GPR = F1 at *
  xstep Hc with Hcc writes (bytesOf 8 (0#64))
  all_goals try (rw [hsp]; mside)
  xstep Hc
  xstep Hc with Hb writes (bytesOf 8 (7#64))
  all_goals try (rw [hsp, show S - 8 - 8 = S - 16#64 by bv_omega]; mside)
  have q4 : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have q1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x39 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have q2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have q8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 15 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have q9 : (f .GPR)[9]!.setWidth 8 = 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  ihave R : (bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗
      bytesAt (S + 8#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 op)) -∗
      slots (S - 264#64) 33 -∗ xjo14Fr8 S fr p (BitVec.ofNat 32 op)) $$ [Kfr Hy8 Hs16]
  · iintro Hp Hx8 Hz
    iapply Kfr $$ %(BitVec.ofNat 32 op) Hp Hx8 [Hy8] Hs16 Hz
    iexists y8; iexact Hy8
  iapply xjo14_cjE (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fi := fi) (fb := fb)
    (s := s) hS hsl hcfg hrip q4 ((hcs 14 (by simp [calleeSaved])).trans h14)
    ((hcs 13 (by simp [calleeSaved])).trans h13) ((hcs 3 (by simp [calleeSaved])).trans h3)
    ((hcs 12 (by simp [calleeSaved])).trans h12) ((hcs 15 (by simp [calleeSaved])).trans h15)
    q1 q2 q8 q9 (by decide) (by decide) (by decide) hop ht ht' hF hl
    $$ HR HΦ Hfn Hpc Hos Hfb Hst Hp Hx8 Hs0 Hs28 Ha Hb Hcc R K

end

end SafeJIT.X86.Sep
