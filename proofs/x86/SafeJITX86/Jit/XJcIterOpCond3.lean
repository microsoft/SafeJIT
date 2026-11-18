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

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xh_jump_to_pc_if_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xh_guard_int_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x40d60d`: `guard_int(j, RDI, k)`, `emit(j, 0, 0, 0x85, 7, 0, 7, 0)` (`test edi, edi`), then
the jump. -/
theorem xjo14_cjI {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc op t k : Nat} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x40d60d#64) (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op))
    (h5 : (g .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 k) (h15 : (g .GPR)[15]! = BitVec.ofNat 64 t)
    (hop : op = 34 ∨ op = 35) (hk : k < s.stype.length) (hl0 : s.buf.length + 1024 < 2 ^ 29)
    (ht : t < (Jit.jexec (Jit.guardInt 7 (k : Int)) (xjcIn fi fb) s).2.pcMap.length) (ht' : t < 2 ^ 31)
    (hF : (Jit.jexec (Jit.guardInt 7 (k : Int)) (xjcIn fi fb) s).2.fix.length + 1 < 2 ^ 27)
    (hl : (Jit.jexec (Jit.guardInt 7 (k : Int)) (xjcIn fi fb) s).2.buf.length + 1040 < 2 ^ 29) :
    ⊢ xjoGoal8 E Φ fr g os pm S p pmp fi fb pc op (BitVec.ofNat 32 op) s
      (0, (Jit.jexec (Jit.jumpToPcIf (some (if op = 35 then 5 else 4)) t) (xjcIn fi fb)
        (Jit.jexec (Jit.emit 0 0 0x85 7 false 7 0) (xjcIn fi fb)
          (Jit.jexec (Jit.guardInt 7 (k : Int)) (xjcIn fi fb) s).2).2).2) := by
  unfold xjoGoal8
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave #Hc := (rtCtx_text.trans xjo14_cji_code) $$ HR
  ihave ⟨Hp, H8, Hs, Kfr⟩ := xjo14_fr8_open 45 (by decide) $$ Hfr
  rw [show BitVec.ofNat 64 (8 * 45) = 360#64 from rfl]
  ihave ⟨Hs44, Hs1⟩ := (slots_split (a := S - 360#64) (b := S - 8#64) 44 1 (by bv_omega)).1 $$ Hs
  ihave ⟨%w0, H0⟩ := xjo5_cell $$ Hs1
  generalize hG : g .GPR = G0 at *
  xstep Hc
  have g5 : gpr32 f 5 = BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h5]
  xstep Hc
  rw [g5] at hgpr
  xstep Hc
  have e1 := hgpr
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; rfl
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d61e#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 7 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 k := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xh_guard_int_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (os := os)
    (pm := pm) (j := S + 0x60#64) (pmp := pmp) (i := xjcIn fi fb) (s := s) (r := 7) (k := k)
    hcfg hrip rfl (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c (by decide) hk hl0
  rw [h4c, show S - 8#64 - 352 = S - 360#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs44 Hos Hst H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs44, Hos, Hst⟩ H0
  subst hra1
  ihave H0 := xji_slot $$ H0
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have h4' : (f2 .GPR)[4]! = S := by rw [h42]; bv_omega
  clear hk2 hk1 h6c h7c h4c h2c hs8 e1 hcfg hrip h42 M
  ihave Hs := (slots_split (a := S - 360#64) (b := S - 8#64) 44 1 (by bv_omega)).2 $$ [Hs44 H0]
  · iframe
  ihave Hfr := Kfr $$ Hp H8 Hs
  ihave ⟨Hp, H8, Hs, Kfr⟩ := xjo14_fr8_open 33 (by decide) $$ Hfr
  rw [show BitVec.ofNat 64 (8 * 33) = 264#64 from rfl]
  have L := xjo5_lay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, Ha, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, -⟩ := L $$ Hs
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega]
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc with Hcc writes (bytesOf 8 (0#64))
  all_goals try (rw [h4']; mside)
  xstep Hc
  xstep Hc
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4']; bv_omega
  generalize hF1 : f .GPR = F1 at *
  xstep Hc with Hb writes (bytesOf 8 (7#64))
  all_goals try (rw [hsp, show S - 8#64 - 8 = S - 16#64 by bv_omega]; mside)
  xstep Hc
  xstep Hc
  xstep Hc
  have q4 : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk2' i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have q1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x85 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have q2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have q8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 7 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have q9 : (f .GPR)[9]!.setWidth 8 = 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  iapply xjo14_cjE (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fi := fi) (fb := fb)
    (s := (Jit.jexec (Jit.guardInt 7 (k : Int)) (xjcIn fi fb) s).2) hS hsl hcfg hrip q4
    ((hcs 14 (by simp [calleeSaved])).trans h14)
    ((hcs 13 (by simp [calleeSaved])).trans h13) ((hcs 3 (by simp [calleeSaved])).trans h3)
    ((hcs 12 (by simp [calleeSaved])).trans h12) ((hcs 15 (by simp [calleeSaved])).trans h15)
    q1 q2 q8 q9 (by decide) (by decide) (by decide) hop ht ht' hF hl
    $$ HR HΦ Hfn Hpc Hos Hfb Hst Hp H8 Hs0 Hs28 Ha Hb Hcc Kfr K

end

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xh_jump_to_pc_if_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xh_guard_bool_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x40d25a`: `guard_bool(j, RDI, k)` unless `stype[k]` is `AT_BOOL`, then `0x40d283`. -/
theorem xjo14_cjBo {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc op t k : Nat} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x40d25a#64) (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op))
    (h10 : (g .GPR)[10]!.setWidth 32 = BitVec.ofNat 32 op) (h15 : (g .GPR)[15]! = BitVec.ofNat 64 t)
    (h5 : (g .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 k) (h2 : (g .GPR)[2]! = BitVec.ofNat 64 k)
    (hop : op = 34 ∨ op = 35) (hk : k < s.stype.length) (hk' : k < 2 ^ 31) (hl0 : s.buf.length + 1024 < 2 ^ 29)
    (ht : t < (Jit.jexec (Jit.guardBool 7 (k : Int)) (xjcIn fi fb) s).2.pcMap.length) (ht' : t < 2 ^ 31)
    (hF : (Jit.jexec (Jit.guardBool 7 (k : Int)) (xjcIn fi fb) s).2.fix.length + 1 < 2 ^ 27)
    (hl : (Jit.jexec (Jit.guardBool 7 (k : Int)) (xjcIn fi fb) s).2.buf.length + 1040 < 2 ^ 29) :
    ⊢ xjoGoal E Φ fr g os pm S p pmp fi fb pc op s
      (0, (Jit.jexec (Jit.jumpToPcIf (some (if op = 35 then 5 else 4)) t) (xjcIn fi fb)
        (Jit.jexec (Jit.emit 0 1 0x39 15 false 7 0) (xjcIn fi fb)
          (Jit.jexec (Jit.guardBool 7 (k : Int)) (xjcIn fi fb) s).2).2).2) := by
  unfold xjoGoal
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave #Hc := (rtCtx_text.trans xjo14_cjb_code) $$ HR
  ihave ⟨%ps, %hT, Pps, Bk, Kst⟩ := xjo14_sty (pmp := pmp) hk $$ Hst
  rw [show S + 0x60#64 + 320#64 = S + 0x1a0#64 by bv_omega]
  generalize hG : g .GPR = G0 at *
  xstep Hc with Pps (v := ps)
  all_goals try (rw [h4])
  all_goals try mside
  all_goals try pside
  xstep Hc with Bk (v := (BitVec.ofNat 8 (s.stype.getD k 0) : BitVec (8 * 1)))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h2])
  all_goals try mside
  all_goals try pside
  have hq : (BitVec.ofNat 8 (s.stype.getD k 0) - 3#8 == 0) = decide (s.stype.getD k 0 = 3) := by
    by_cases h : s.stype.getD k 0 = 3
    · rw [h]; decide
    · rw [decide_eq_false h, beq_eq_false_iff_ne]; intro he
      have h2 : BitVec.ofNat 8 (s.stype.getD k 0) = 3#8 := by bv_omega
      have := congrArg BitVec.toNat h2; simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt hT] at this; exact h this
  rw [hq] at hzf
  xstep Hc
  ihave Hst := Kst $$ Pps Bk
  have hcs0 : ∀ i, i ≠ 0 → (f .GPR)[i]! = G0[i]! := by
    intro i h0
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0)]
  by_cases h3s : s.stype.getD k 0 = 3
  · simp only [h3s, decide_true, ↓reduceIte] at hrip
    have e := Jit.xjo14_gb_id 7 (k : Int) (xjcIn fi fb) s (by simpa using h3s)
    rw [e] at ht hF hl
    rw [e]
    have T := xjo14_cjB (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fi := fi) (fb := fb)
      (s := s) hS hsl hcfg hrip (by rw [hcs0 4 (by decide), h4]) (by rw [hcs0 14 (by decide), h14])
      (by rw [hcs0 13 (by decide), h13]) (by rw [hcs0 3 (by decide), h3]) (by rw [hcs0 12 (by decide), h12])
      (by rw [hcs0 10 (by decide), h10]) (by rw [hcs0 15 (by decide), h15]) hop ht ht' hF hl
    unfold xjoGoal at T
    iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K
  simp only [h3s, decide_false, Bool.false_eq_true, ↓reduceIte] at hrip
  rw [if_neg (by decide)] at hrip
  ihave ⟨Hp, Hs8, Hs16, Hs, Kfr⟩ := xjo14_fr_open2 41 (by decide) $$ Hfr
  rw [show BitVec.ofNat 64 (8 * 41) = 328#64 from rfl]
  ihave ⟨%x8, %y8, Hx8, Hy8⟩ := xji_sl4 $$ Hs8
  ihave ⟨Hs40, Hs1⟩ := (slots_split (a := S - 328#64) (b := S - 8#64) 40 1 (by bv_omega)).1 $$ Hs
  ihave ⟨%w0, H0⟩ := xjo5_cell $$ Hs1
  generalize hG1 : f .GPR = G1 at *
  have g5 : gpr32 f 5 = BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hG1, hcs0 5 (by decide)]; exact h5
  xstep Hc
  rw [g5] at hgpr
  xstep Hc
  xstep Hc
  have g10 : gpr32 f 10 = BitVec.ofNat 32 op := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hcs0 10 (by decide)]; exact h10
  have hs4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hcs0 4 (by decide), h4]
  have hG14 : G1[4]! = S := by rw [hcs0 4 (by decide), h4]
  xstep Hc with Hx8 writes (bytesOf 4 (BitVec.ofNat 32 op))
  all_goals try rw [hG14]
  all_goals try rw [hs4]
  all_goals try rw [g10]
  all_goals try xji_side
  have e1 := hgpr
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hG14]; rfl
  generalize hG2 : f .GPR = G2 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d27e#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hcs0 4 (by decide), h4]
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 7 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 k := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hcs0 i (by rintro rfl; simp [calleeSaved] at hi)
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hb3 : s.stype.getD k 0 ≠ Jit.AT_BOOL := h3s
  have M := xh_guard_bool_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (os := os)
    (pm := pm) (j := S + 0x60#64) (pmp := pmp) (i := xjcIn fi fb) (s := s) (r := 7) (k := k)
    hcfg hrip rfl (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c (by decide) hk hb3 hl0
  rw [h4c, show S - 8#64 - 320 = S - 328#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs40 Hos Hst H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs40, Hos, Hst⟩ H0
  subst hra1
  ihave H0 := xji_slot $$ H0
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have h4' : (f2 .GPR)[4]! = S := by rw [h42]; bv_omega
  clear hk2 hk1 h6c h7c h4c h2c hs8 e1 hcfg hrip h42 M
  ihave Hs := (slots_split (a := S - 328#64) (b := S - 8#64) 40 1 (by bv_omega)).2 $$ [Hs40 H0]
  · iframe
  generalize hG3 : f2 .GPR = G3 at *
  xstep Hc with Hx8 (v := BitVec.ofNat 32 op)
  all_goals try (rw [h4'])
  all_goals try pside
  have hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk2' i hi
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (by rintro rfl; simp [calleeSaved] at hi), this]
  have q4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']
  have q10 : (f .GPR)[10]!.setWidth 32 = BitVec.ofNat 32 op := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  ihave Hfr := Kfr $$ %(BitVec.ofNat 32 op) Hp Hx8 [Hy8] Hs16 Hs
  · iexists y8; iexact Hy8
  ihave Hfr := xjo14_fr8_close $$ Hfr
  have T := xjo14_cjB (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fi := fi) (fb := fb)
    (s := (Jit.jexec (Jit.guardBool 7 (k : Int)) (xjcIn fi fb) s).2) hS hsl hcfg hrip q4
    ((hcs 14 (by simp [calleeSaved])).trans h14)
    ((hcs 13 (by simp [calleeSaved])).trans h13) ((hcs 3 (by simp [calleeSaved])).trans h3)
    ((hcs 12 (by simp [calleeSaved])).trans h12) q10 ((hcs 15 (by simp [calleeSaved])).trans h15)
    hop ht ht' hF hl
  unfold xjoGoal at T
  iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K

end

end SafeJIT.X86.Sep
