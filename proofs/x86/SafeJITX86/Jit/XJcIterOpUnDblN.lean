import SafeJITX86.Jit.XJcIterOpUnDblA1
import SafeJITX86.Jit.XJcIterOpUnDblP

/-! # `xji_case`, unary operators with double feedback: `NEG` (`0x41105d`): `MOVQ rax, xmm0`,
`BTC rax, 63`, then the shared tail -/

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
variable [SafeJIT.Holds SafeJIT.X86.Sep.canon_nan_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x41105d`: `emit(j, 0x66, 1, 0xf7e, 0, 0, 0, 0)` (`MOVQ rax, xmm0`),
`emit(j, 0, 1, 0xfba, 7, 0, 0, 0)` and `put8(j, 63)` (`BTC rax, 63`), then the shared tail. -/
theorem xjo15_N {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc op k : Nat} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x41105d#64) (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op))
    (h5 : (g .GPR)[5]! = BitVec.ofNat 64 k)
    (hk : k < s.stype.length) (hkn : fi.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 256 < 2 ^ 29) :
    ⊢ xjoGoal8 E Φ fr g os pm S p pmp fi fb pc op (BitVec.ofNat 32 k) s
      (0, (Jit.jexec (Jit.storeStack Jit.RAX (k : Int) 2) (xjcIn fi fb)
            (Jit.jexec (Jit.canonNan Jit.RAX) (xjcIn fi fb)
              (Jit.jexec (Jit.put8 63) (xjcIn fi fb)
                (Jit.jexec (Jit.emit 0 1 0xfba 7 false 0 0) (xjcIn fi fb)
                  (Jit.jexec (Jit.emit 0x66 1 0xf7e 0 false 0 0) (xjcIn fi fb) s).2).2).2).2).2) := by
  unfold xjoGoal8
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave #Hc := (rtCtx_text.trans xjo15_db_code) $$ HR
  ihave ⟨Hp, H8, H16, Hs, Kfr⟩ := xjo15_fr8_open16 257 (by decide) $$ Hfr
  rw [show BitVec.ofNat 64 (8 * 257) = 2056#64 from rfl]
  have L := xjo5_lay (S := S) 257 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz0⟩ := L $$ Hs
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega]
  generalize hG : g .GPR = G0 at *
  -- first emit: MOVQ rax, xmm0
  xstep Hc with Hcc writes (bytesOf 8 (0#64))
  all_goals try (rw [h4]; mside)
  have hsp : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  xstep Hc
  xstep Hc
  have e2 := hgpr
  have hsp' : (f .GPR)[4]! - 8 = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  generalize hG2 : f .GPR = G2 at *
  xstep Hc with Hb writes (bytesOf 8 (0#64))
  all_goals try (rw [hsp']; mside)
  xstep Hc
  xstep Hc
  xstep Hc
  have eF := hgpr
  have hsp3 : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp']
  generalize hF1 : f .GPR = F1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x411080#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra1)
  all_goals try (rw [hsp3, show S - 16#64 - 8 = S - 24#64 by bv_omega]; subst hra1; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp3]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp']; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0x66 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0xf7e := by
    rw [hgpr, eF, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if false then 1#8 else 0#8 := by
    rw [hgpr, eF, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF, e2, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := s)
    (ra := ra1) (va := 0#64) (vd := 0#64) (rm := 0) (disp := 0)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega,
    show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs31 Hos Hst
  subst hra1
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have q4 : (f2 .GPR)[4]! = S - 16#64 := by rw [h42]; bv_omega
  clear hk2 hk1 h6c h7c h4c h2c h1c h8c h9c eF e1 e2 hcfg hrip h42 M hsp hsp' hsp3
  have U := xjo5_unlay (S := S) 257 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz0]
  · iframe
  have L := xjo5_lay (S := S) 257 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz0⟩ := L $$ Hs
  rw [show S - 40#64 + 8#64 = S - 32#64 by bv_omega, show S - 40#64 + 16#64 = S - 24#64 by bv_omega]
  generalize hG3 : f2 .GPR = G3 at *
  -- second emit: BTC rax, 63 (the opcode and ModRM)
  xstep Hc with Hcc writes (bytesOf 8 (0#64))
  all_goals try (rw [q4, show S - 16#64 - 8 = S - 24#64 by bv_omega]; mside)
  have hsp : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, q4]; bv_omega
  have e1 := hgpr
  generalize hG4 : f .GPR = G4 at *
  xstep Hc
  xstep Hc
  have e2 := hgpr
  have hsp' : (f .GPR)[4]! - 8 = S - 32#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  generalize hG5 : f .GPR = G5 at *
  xstep Hc with Hb writes (bytesOf 8 (0#64))
  all_goals try (rw [hsp']; mside)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have eF := hgpr
  have hsp3 : (f .GPR)[4]! = S - 32#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp']
  generalize hF2 : f .GPR = F2 at *
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x4110a6#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra2)
  all_goals try (rw [hsp3, show S - 32#64 - 8 = S - 40#64 by bv_omega]; subst hra2; mside)
  have h4c : (f .GPR)[4]! = S - 40#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp3]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp']; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0xfba := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 7 := by
    rw [hgpr, eF, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if false then 1#8 else 0#8 := by
    rw [hgpr, eF, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk2' i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF, e2, e1, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hl1 : (Jit.jexec (Jit.emit 0x66 1 0xf7e 0 false 0 0) (xjcIn fi fb) s).2.buf.length + 16 < 2 ^ 29 := by
    rw [Jit.jexec_emit]; simp only [List.length_append]
    have := xp_emitB_len 0x66 1 0xf7e 0 false 0 0; omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb)
    (s := (Jit.jexec (Jit.emit 0x66 1 0xf7e 0 false 0 0) (xjcIn fi fb) s).2)
    (ra := ra2) (va := 0#64) (vd := 0#64) (rm := 0) (disp := 0)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hl1
  rw [h4c, show S - 40#64 - 224#64 = S - 264#64 by bv_omega,
    show S - 40#64 + 8#64 = S - 32#64 by bv_omega, show S - 40#64 + 16#64 = S - 24#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs31 Hos Hst
  subst hra2
  have hk2'' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have q4 : (f2 .GPR)[4]! = S - 32#64 := by rw [h42]; bv_omega
  clear hk2 hk1 hk2' h6c h7c h4c h2c h1c h8c h9c eF e1 e2 hcfg hrip h42 M hsp hsp' hsp3
  have U := xjo5_unlay (S := S) 257 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz0]
  · iframe
  ihave ⟨Hs0, Hs19⟩ := (slots_split (a := S - 2056#64) (b := S - 152#64) 238 19 (by bv_omega)).1 $$ Hs
  -- put8(j, 63)
  have hn0 : 0 < (Jit.jexec (Jit.emit 0 1 0xfba 7 false 0 0) (xjcIn fi fb)
      (Jit.jexec (Jit.emit 0x66 1 0xf7e 0 false 0 0) (xjcIn fi fb) s).2).2.buf.length := by
    rw [Jit.jexec_emit]; simp only [List.length_append]
    have : 0 < (Jit.emitB 0 1 0xfba 7 false 0 0).length := by decide
    omega
  have hl2 : (Jit.jexec (Jit.emit 0 1 0xfba 7 false 0 0) (xjcIn fi fb)
      (Jit.jexec (Jit.emit 0x66 1 0xf7e 0 false 0 0) (xjcIn fi fb) s).2).2.buf.length + 129 < 2 ^ 29 := by
    rw [Jit.jexec_emit, Jit.jexec_emit]; simp only [List.length_append]
    have := xp_emitB_len 0x66 1 0xf7e 0 false 0 0
    have := xp_emitB_len 0 1 0xfba 7 false 0 0; omega
  have hk2 : k < (Jit.jexec (Jit.emit 0 1 0xfba 7 false 0 0) (xjcIn fi fb)
      (Jit.jexec (Jit.emit 0x66 1 0xf7e 0 false 0 0) (xjcIn fi fb) s).2).2.stype.length := by
    rw [Jit.jexec_emit, Jit.jexec_emit]; exact hk
  rw [Jit.jexec_put8]
  iapply xjo15_pP (E := E) (Φ := Φ) (pm := pm) (os := os) (S := S) (pmp := pmp) hcfg2 hrip2 q4 hn0 (by omega)
    $$ Hc HR HΦ Hs19 Hos Hst
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs19 Hos Hst
  have hc : ∀ i, (i = 3 ∨ i = 5 ∨ i = 12 ∨ i = 13 ∨ i = 14) → (f3 .GPR)[i]! = G0[i]! := fun i hi =>
    (hk3 i hi).trans (hk2'' i (by simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]; omega))
  ihave Hs := (slots_split (a := S - 2056#64) (b := S - 152#64) 238 19 (by bv_omega)).2 $$ [Hs0 Hs19]
  · iframe
  ihave Hfr := Kfr $$ Hp H8 H16 Hs
  have T := xjo15_T (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fi := fi) (fb := fb)
    (op := op) (k := k)
    (s := { (Jit.jexec (Jit.emit 0 1 0xfba 7 false 0 0) (xjcIn fi fb)
      (Jit.jexec (Jit.emit 0x66 1 0xf7e 0 false 0 0) (xjcIn fi fb) s).2).2 with
        buf := (Jit.jexec (Jit.emit 0 1 0xfba 7 false 0 0) (xjcIn fi fb)
          (Jit.jexec (Jit.emit 0x66 1 0xf7e 0 false 0 0) (xjcIn fi fb) s).2).2.buf ++ [63#8] }) hS hsl hcfg3 hrip3 h43 ((hc 14 (by omega)).trans h14) ((hc 13 (by omega)).trans h13)
    ((hc 3 (by omega)).trans h3) ((hc 12 (by omega)).trans h12) ((hc 5 (by omega)).trans h5) hk2 hkn
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  unfold xjoGoal8 at T
  iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K

end

end SafeJIT.X86.Sep
