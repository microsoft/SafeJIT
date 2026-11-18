import SafeJITX86.Jit.XJcIterOpUnDblT

/-! # `xji_case`, unary operators with double feedback: `ADDSD`/`SUBSD` and `MOVQ` (`0x40da6f`) -/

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
variable [SafeJIT.Holds SafeJIT.X86.Sep.canon_nan_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x40da6f` (arguments `1, 0` pushed): `emit(j, 0xf2, 0, opc, 0, 0, 1, 0)` (`ADDSD`/`SUBSD`),
`emit(j, 0x66, 1, 0xf7e, 0, 0, 0, 0)` (`MOVQ rax, xmm0`), then the shared tail. -/
theorem xjo15_A2 {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc op k opc : Nat} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x40da6f#64) (h4 : (g .GPR)[4]! = S - 16#64) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op))
    (h5 : (g .GPR)[5]! = BitVec.ofNat 64 k) (h1 : (g .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 opc)
    (h8 : (g .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0) (h9 : (g .GPR)[9]!.setWidth 8 = 0#8)
    (hopc : opc < 65536) (hk : k < s.stype.length) (hkn : fi.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 256 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ xjcPc S pc -∗ xjOs os -∗ bytesQ fi.fbP (.own 1) rwPerm fb -∗
      xjSt (S + 0x60#64) pmp s -∗
      bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗ bytesAt (S + 8#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 k)) -∗
      slots (S - 360#64) 14 -∗ slots (S - 248#64) 28 -∗ (∃ w : BitVec 64, bytesAt (S - 24#64) rwPerm (bytesOf 8 w)) -∗
      bytesAt (S - 16#64) rwPerm (bytesOf 8 (1#64)) -∗ bytesAt (S - 8#64) rwPerm (bytesOf 8 (0#64)) -∗
      (bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗ bytesAt (S + 8#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 k)) -∗
        slots (S - 360#64) 45 -∗ xjo14Fr8 S fr p (BitVec.ofNat 32 k)) -∗
      (∀ g', ⌜XJiT g' S p pmp pc (pc + opSize op + 0)
          (Jit.jexec (Jit.storeStack Jit.RAX (k : Int) 2) (xjcIn fi fb)
            (Jit.jexec (Jit.canonNan Jit.RAX) (xjcIn fi fb)
              (Jit.jexec (Jit.emit 0x66 1 0xf7e 0 false 0 0) (xjcIn fi fb)
                (Jit.jexec (Jit.emit 0xf2 0 opc 0 false 1 0) (xjcIn fi fb) s).2).2).2).2⌝ -∗
        xjcPc S pc -∗ xjcFr0 S fr p -∗ xjOs os -∗ bytesQ fi.fbP (.own 1) rwPerm fb -∗
        xjSt (S + 0x60#64) pmp (Jit.jexec (Jit.storeStack Jit.RAX (k : Int) 2) (xjcIn fi fb)
            (Jit.jexec (Jit.canonNan Jit.RAX) (xjcIn fi fb)
              (Jit.jexec (Jit.emit 0x66 1 0xf7e 0 false 0 0) (xjcIn fi fb)
                (Jit.jexec (Jit.emit 0xf2 0 opc 0 false 1 0) (xjcIn fi fb) s).2).2).2).2 -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ #Hfn Hpc Hos Hfb Hst Hp H8 Hs0 Hs28 ⟨%wa, Ha⟩ Hb Hcc R K
  ihave #Hc := (rtCtx_text.trans xjo15_db_code) $$ HR
  generalize hG : g .GPR = G0 at *
  -- first emit: ADDSD/SUBSD
  xstep Hc
  xstep Hc
  xstep Hc
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  generalize hF1 : f .GPR = F1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40da80#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra1)
  all_goals try (rw [hsp, show S - 16#64 - 8 = S - 24#64 by bv_omega]; subst hra1; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0xf2 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 opc := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h1
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h8
  have h9c : (f .GPR)[9]!.setWidth 8 = if false then 1#8 else 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h9
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := s)
    (ra := ra1) (va := 1#64) (vd := 0#64) (rm := 1) (disp := 0)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) (by decide) (by decide) (by decide) hopc (by decide) (by decide) (by decide) (by decide) (by omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega,
    show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs31 Hos Hst
  subst hra1
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have h4' : (f2 .GPR)[4]! = S - 16#64 := by rw [h42]; bv_omega
  clear hk2 hk1 h6c h7c h4c h2c h1c h8c h9c eF hcfg hrip h42 M hsp
  ihave ⟨Hs29, Hs2⟩ := (slots_split (a := S - 248#64) (b := S - 16#64) 29 2 (by bv_omega)).1 $$ Hs31
  ihave ⟨Hs28, Ha⟩ := (slots_split (a := S - 248#64) (b := S - 24#64) 28 1 (by bv_omega)).1 $$ Hs29
  ihave ⟨Hd, He⟩ := (slots_split (a := S - 16#64) (b := S - 8#64) 1 1 (by bv_omega)).1 $$ Hs2
  ihave ⟨%wa, Ha⟩ := xjo5_cell $$ Ha
  ihave ⟨%wd, Hd⟩ := xjo5_cell $$ Hd
  ihave ⟨%we, He⟩ := xjo5_cell $$ He
  generalize hG2 : f2 .GPR = G2 at *
  -- pop r10; pop r11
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
  have hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk2' i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  clear e1 e2 hk2' h4' h4''
  generalize hG4 : f .GPR = G4 at *
  -- second emit: MOVQ rax, xmm0
  xstep Hc with He writes (bytesOf 8 (0#64))
  all_goals try (rw [q4]; mside)
  have hsp : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, q4]; bv_omega
  have e1 := hgpr
  generalize hG5 : f .GPR = G5 at *
  xstep Hc with Hd writes (bytesOf 8 (0#64))
  all_goals try (rw [hsp, show S - 8#64 - 8 = S - 16#64 by bv_omega]; mside)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have eF := hgpr
  have hsp3 : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  generalize hF2 : f .GPR = F2 at *
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40daa7#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra2)
  all_goals try (rw [hsp3, show S - 16#64 - 8 = S - 24#64 by bv_omega]; subst hra2; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp3]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0x66 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0xf7e := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if false then 1#8 else 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hcs i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF, e1, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hl1 : (Jit.jexec (Jit.emit 0xf2 0 opc 0 false 1 0) (xjcIn fi fb) s).2.buf.length + 16 < 2 ^ 29 := by
    rw [Jit.jexec_emit]; simp only [List.length_append]
    have := xp_emitB_len 0xf2 0 opc 0 false 1 0; omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb)
    (s := (Jit.jexec (Jit.emit 0xf2 0 opc 0 false 1 0) (xjcIn fi fb) s).2)
    (ra := ra2) (va := 0#64) (vd := 0#64) (rm := 0) (disp := 0)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hl1
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega,
    show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hd He
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs31 Hos Hst
  subst hra2
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have h4' : (f2 .GPR)[4]! = S - 16#64 := by rw [h42]; bv_omega
  clear hk2 hk1 h6c h7c h4c h2c h1c h8c h9c eF hcfg hrip h42 M hsp hsp3 hcs e1
  ihave ⟨Hs29, Hs2⟩ := (slots_split (a := S - 248#64) (b := S - 16#64) 29 2 (by bv_omega)).1 $$ Hs31
  ihave ⟨Hd, He⟩ := (slots_split (a := S - 16#64) (b := S - 8#64) 1 1 (by bv_omega)).1 $$ Hs2
  ihave ⟨%wd, Hd⟩ := xjo5_cell $$ Hd
  ihave ⟨%we, He⟩ := xjo5_cell $$ He
  generalize hG6 : f2 .GPR = G6 at *
  -- pop r15; pop rax
  xstep Hc with Hd (v := wd)
  all_goals try rw [h4']
  all_goals try pside
  have e1 := hgpr
  have h4'' : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4']; bv_omega
  generalize hG7 : f .GPR = G7 at *
  xstep Hc with He (v := we)
  all_goals try rw [h4'']
  all_goals try pside
  have q4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4'']; bv_omega
  have hc : ∀ i, i = 3 ∨ i = 5 ∨ i = 12 ∨ i = 13 ∨ i = 14 → (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk2' i (by simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]; omega)
    rw [hgpr, e1, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  ihave Hd := xjo5_uncell $$ Hd
  ihave He := xjo5_uncell $$ He
  ihave Hz := (slots_split (a := S - 16#64) (b := S - 8#64) 1 1 (by bv_omega)).2 $$ [Hd He]
  · iframe
  ihave Hz := (slots_split (a := S - 248#64) (b := S - 16#64) 29 2 (by bv_omega)).2 $$ [Hs29 Hz]
  · iframe
  ihave Hz := (slots_split (a := S - 360#64) (b := S - 248#64) 14 31 (by bv_omega)).2 $$ [Hs0 Hz]
  · iframe
  ihave Hfr := R $$ Hp H8 Hz
  have hl2 : (Jit.jexec (Jit.emit 0x66 1 0xf7e 0 false 0 0) (xjcIn fi fb)
      (Jit.jexec (Jit.emit 0xf2 0 opc 0 false 1 0) (xjcIn fi fb) s).2).2.buf.length + 128 < 2 ^ 29 := by
    rw [Jit.jexec_emit, Jit.jexec_emit]; simp only [List.length_append]
    have := xp_emitB_len 0xf2 0 opc 0 false 1 0
    have := xp_emitB_len 0x66 1 0xf7e 0 false 0 0; omega
  have hk2 : k < (Jit.jexec (Jit.emit 0x66 1 0xf7e 0 false 0 0) (xjcIn fi fb)
      (Jit.jexec (Jit.emit 0xf2 0 opc 0 false 1 0) (xjcIn fi fb) s).2).2.stype.length := by
    rw [Jit.jexec_emit, Jit.jexec_emit]; exact hk
  have T := xjo15_T (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fi := fi) (fb := fb)
    (op := op) hS hsl hcfg hrip q4 ((hc 14 (by omega)).trans h14) ((hc 13 (by omega)).trans h13)
    ((hc 3 (by omega)).trans h3) ((hc 12 (by omega)).trans h12) ((hc 5 (by omega)).trans h5) hk2 hkn hl2
  unfold xjoGoal8 at T
  iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K

end

end SafeJIT.X86.Sep
