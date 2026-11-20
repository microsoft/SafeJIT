import SafeJITX86.Jit.XJcIterOpCond

/-! # `xji_case` for `JMP_IF_FALSE`/`JMP_IF_TRUE`: the compare emits -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xh_jump_to_pc_if_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- The shared `emit(j, 0, w, opc, reg, 0, 7, 0)` with pushed arguments at `0x41079f`, then the
final jump. -/
theorem xjo14_cjE {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc op t w opc reg : Nat} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x41079f#64) (h4 : (g .GPR)[4]! = S - 16#64) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op)) (h15 : (g .GPR)[15]! = BitVec.ofNat 64 t)
    (h1 : (g .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 opc) (h2 : (g .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 w)
    (h8 : (g .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 reg) (h9 : (g .GPR)[9]!.setWidth 8 = 0#8)
    (hw : w < 2) (hopc : opc < 65536) (hreg : reg < 16)
    (hop : op = 34 ∨ op = 35) (ht : t < s.pcMap.length) (ht' : t < 2 ^ 31)
    (hF : s.fix.length + 1 < 2 ^ 27) (hl : s.buf.length + 1040 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ xjcPc S pc -∗ xjOs os -∗ bytesQ fi.fbP (.own 1) rwPerm fb -∗
      xjSt (S + 0x60#64) pmp s -∗
      bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗ bytesAt (S + 8#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 op)) -∗
      slots (S - 264#64) 2 -∗ slots (S - 248#64) 28 -∗ (∃ w : BitVec 64, bytesAt (S - 24#64) rwPerm (bytesOf 8 w)) -∗
      bytesAt (S - 16#64) rwPerm (bytesOf 8 (7#64)) -∗ bytesAt (S - 8#64) rwPerm (bytesOf 8 (0#64)) -∗
      (bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗ bytesAt (S + 8#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 op)) -∗
        slots (S - 264#64) 33 -∗ xjo14Fr8 S fr p (BitVec.ofNat 32 op)) -∗
      (∀ g', ⌜XJiT g' S p pmp pc (pc + opSize op + 0)
          (Jit.jexec (Jit.jumpToPcIf (some (if op = 35 then 5 else 4)) t) (xjcIn fi fb)
            (Jit.jexec (Jit.emit 0 w opc reg false 7 0) (xjcIn fi fb) s).2).2⌝ -∗
        xjcPc S pc -∗ xjcFr0 S fr p -∗ xjOs os -∗ bytesQ fi.fbP (.own 1) rwPerm fb -∗
        xjSt (S + 0x60#64) pmp (Jit.jexec (Jit.jumpToPcIf (some (if op = 35 then 5 else 4)) t) (xjcIn fi fb)
            (Jit.jexec (Jit.emit 0 w opc reg false 7 0) (xjcIn fi fb) s).2).2 -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ #Hfn Hpc Hos Hfb Hst Hp H8 Hs0 Hs28 ⟨%wa, Ha⟩ Hb Hcc R K
  ihave #Hc := (rtCtx_text.trans xjo14_cjb_code) $$ HR
  generalize hG : g .GPR = G0 at *
  xstep Hc
  xstep Hc
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  generalize hF1 : f .GPR = F1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4107ab#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra1)
  all_goals try (rw [hsp, show S - 16#64 - 8 = S - 24#64 by bv_omega]; subst hra1; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 w := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h2
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 opc := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h1
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 reg := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h8
  have h9c : (f .GPR)[9]!.setWidth 8 = if false then 1#8 else 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h9
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hel := xp_emitB_len 0 w opc reg false 7 0
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := s)
    (ra := ra1) (va := 7#64) (vd := 0#64) (rm := 7) (disp := 0)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) (by decide) (by decide) hw hopc hreg (by decide) (by decide) (by decide) (by omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega,
    show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs31 Hos Hst
  subst hra1
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have h4' : (f2 .GPR)[4]! = S - 16#64 := by rw [h42]; bv_omega
  clear hk2 hk1 h6c h7c h4c h2c h1c h8c h9c eF hcfg hrip h42 M hsp
  ihave ⟨Hs29, Hs2⟩ := (slots_split (a := S - 248#64) (b := S - 16#64) 29 2 (by bv_omega)).1 $$ Hs31
  ihave ⟨Hd, He⟩ := (slots_split (a := S - 16#64) (b := S - 8#64) 1 1 (by bv_omega)).1 $$ Hs2
  ihave ⟨%wd, Hd⟩ := xjo5_cell $$ Hd
  ihave ⟨%we, He⟩ := xjo5_cell $$ He
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc with Hd (v := wd)
  all_goals try rw [h4']
  all_goals try pside
  have e1 := hgpr
  have h4'' : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4']; bv_omega
  generalize hG3 : f .GPR = G3 at *
  xstep Hc with He (v := we)
  all_goals try rw [h4'']
  all_goals try pside
  have e2 := hgpr
  have q4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4'']; bv_omega
  generalize hG4 : f .GPR = G4 at *
  xstep Hc with H8 (v := BitVec.ofNat 32 op)
  all_goals try (rw [q4])
  all_goals try pside
  have e3 := hgpr
  xstep Hc
  have hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk2' i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e2, e1, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have q4' : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q4]
  have q10 : (f .GPR)[10]!.setWidth 32 = BitVec.ofNat 32 op := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  ihave Hd := xjo5_uncell $$ Hd
  ihave He := xjo5_uncell $$ He
  ihave Hz := (slots_split (a := S - 16#64) (b := S - 8#64) 1 1 (by bv_omega)).2 $$ [Hd He]
  · iframe
  ihave Hz := (slots_split (a := S - 248#64) (b := S - 16#64) 29 2 (by bv_omega)).2 $$ [Hs29 Hz]
  · iframe
  ihave Hz := (slots_split (a := S - 264#64) (b := S - 248#64) 2 31 (by bv_omega)).2 $$ [Hs0 Hz]
  · iframe
  ihave Hfr := R $$ Hp H8 Hz
  ihave Hfr := xjo14_fr8_close $$ Hfr
  have T := xjo14_cjT (E := E) (Φ := Φ) (fr := fr) (g := f) (os := os) (pm := pm) (pmp := pmp) (fi := fi) (fb := fb)
    (s := (Jit.jexec (Jit.emit 0 w opc reg false 7 0) (xjcIn fi fb) s).2)
    hS hsl hcfg hrip q4' ((hcs 14 (by simp [calleeSaved])).trans h14)
    ((hcs 13 (by simp [calleeSaved])).trans h13) ((hcs 3 (by simp [calleeSaved])).trans h3)
    ((hcs 12 (by simp [calleeSaved])).trans h12) q10 ((hcs 15 (by simp [calleeSaved])).trans h15) hop
    (by simp only [Jit.jexec_emit]; exact ht) ht' (by simp only [Jit.jexec_emit]; exact hF)
    (by simp only [Jit.jexec_emit, List.length_append]; omega)
  unfold xjoGoal at T
  iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K

end

end SafeJIT.X86.Sep
