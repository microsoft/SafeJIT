import SafeJITX86.Jit.XJcIterOpArr5U
import SafeJITX86.Jit.XJcIterOpArr5H
import SafeJITX86.Jit.XJcIterOpUnGen
import SafeJITX86.Jit.XhGuardIntBase
import SafeJITX86.Jit.XhElemAddr
import SafeJITX86.Jit.XJcIterOpCond3

/-! # `xji_case` for `SET_ELEM` (40) with the array strategy (`0x40cf77`):
`guardArray(RDI, k)`, `guardInt(RSI, k + 1)`, `elemAddr`, `STORE(R11, 0, RDX)`,
`storeStack(RDX, k, stype[d-1])` -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

theorem xjo5a_gi_len (r k : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.guardInt r (k : Int)) i s).2.stype.length = s.stype.length := by
  rw [xgi_jexec]
  split
  · rfl
  · unfold xgiRf
    split <;> simp [(xgi_de_ty _).1, xgiApp]

theorem xjo5a_ea_len (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec Jit.elemAddr i s).2.stype.length = s.stype.length := by
  rw [xea_jexec]; unfold xeaDeopt; split <;> rfl

section
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xh_guard_array_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xh_guard_int_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xh_elem_addr_spec.Stmt]

set_option maxHeartbeats 16000000 in
theorem xjo5a_a40 {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc k k2 t : Nat} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x40cf77#64) (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + 1))
    (h0 : (g .GPR)[0]! = BitVec.ofNat 64 k) (h15 : (g .GPR)[15]! = BitVec.ofNat 64 k)
    (h5 : (g .GPR)[5]! = BitVec.ofNat 64 t) (ht : t < 256)
    (hk : k < s.stype.length) (hk2 : k2 < s.stype.length) (hkn : fi.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 2048 < 2 ^ 29) :
    ⊢ xjoGoal8 E Φ fr g os pm S p pmp fi fb pc 40 (BitVec.ofNat 32 k2) s
      (0, Jit.xjo5aSst (Jit.jexec (Jit.emit 0 1 0x89 2 true 3 (((fi.fc.nlocals + k : Nat) : Int) * 8)) (xjcIn fi fb)
          (Jit.jexec (Jit.emit 0 1 0x89 2 true 11 0) (xjcIn fi fb) (Jit.jexec Jit.elemAddr (xjcIn fi fb)
            (Jit.jexec (Jit.guardInt 6 (k2 : Int)) (xjcIn fi fb)
              (Jit.jexec (Jit.guardArray 7 (k : Int)) (xjcIn fi fb) s).2).2).2).2).2 k t) := by
  unfold xjoGoal8
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave #Hc := (rtCtx_text.trans xjo5a_a40_code) $$ HR
  ihave #Hnl := xjo5_nlocals $$ Hfn
  ihave ⟨Hp, H8, H16, Hs, Kfr⟩ := xjo5u_fr8_open 45 (by decide) $$ Hfr
  rw [show BitVec.ofNat 64 (8 * 45) = 360#64 from rfl]
  ihave ⟨%w16, H16⟩ := xjo5_cell $$ H16
  ihave ⟨Hs2, Hs43⟩ := (slots_split (a := S - 360#64) (b := S - 344#64) 2 43 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs42, Hs1⟩ := (slots_split (a := S - 344#64) (b := S - 8#64) 42 1 (by bv_omega)).1 $$ Hs43
  ihave ⟨%w0, H0⟩ := xjo5_cell $$ Hs1
  generalize hG : g .GPR = G0 at *
  -- lea 0x60(%rsp),%rdi; mov %r15d,%esi; mov %rax,0x10(%rsp); call guard_array
  xstep Hc
  have g15 : gpr32 f 15 = BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]
    all_goals try simp (disch := decide) only [vector_set!_getElem!_ne]
    all_goals try rw [h15]
    all_goals try (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
  xstep Hc
  rw [g15] at hgpr
  xstep Hc with H16 writes (bytesOf 8 (BitVec.ofNat 64 k))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4, h0])
  all_goals try (rw [h4])
  all_goals try (rw [h0])
  all_goals try mside
  have e1 := hgpr
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
    all_goals rfl
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40cf89#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
    all_goals bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 k := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo5a_garr (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (ra := ra1) (s := s)
    (i := xjcIn fi fb) (k := k)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c hk (by omega)
  rw [h4c, show S - 8#64 - BitVec.ofNat 64 (8 * 42) = S - 344#64 by bv_omega,
    show (42 + 1 : Nat) = 43 from rfl] at M
  iapply M $$ HR HΦ Hs42 Hos Hst H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2'⟩ Hs43 Hos Hst
  subst hra1
  have hk2 : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2' i hi).trans (hk1 i hi)
  have h4' : (f2 .GPR)[4]! = S := by rw [h42]; bv_omega
  clear hk2' hk1 h6c h7c h4c hs8 e1 hcfg hrip h42 M
  ihave Hs := (slots_split (a := S - 360#64) (b := S - 344#64) 2 43 (by bv_omega)).2 $$ [Hs2 Hs43]
  · iframe
  have hga := (Jit.xg_guardArray 7 (k : Int)).le (xjcIn fi fb) s
  have hga' := xjo5a_ga_len k (xjcIn fi fb) s
  generalize hs1 : (Jit.jexec (Jit.guardArray 7 (k : Int)) (xjcIn fi fb) s).2 = s1 at *
  -- mov 0x8(%rsp),%edx; lea 0x60(%rsp),%rdi; mov $6,%esi; call guard_int
  ihave ⟨Hs44, Hs1⟩ := (slots_split (a := S - 360#64) (b := S - 8#64) 44 1 (by bv_omega)).1 $$ Hs
  ihave ⟨%w0, H0⟩ := xjo5_cell $$ Hs1
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc with H8 (v := BitVec.ofNat 32 k2)
  all_goals try (rw [h4'])
  all_goals try pside
  xstep Hc
  xstep Hc
  have e1 := hgpr
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']
    all_goals rfl
  generalize hG3 : f .GPR = G3 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40cf9c#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4']
    all_goals bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 6 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 k2 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk2 i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, this]
  have M := xjo5a_gint (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (ra := ra1) (s := s1)
    (i := xjcIn fi fb) (r := 6) (k := k2)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c (by decide) (by omega) (by omega)
  rw [h4c, show S - 8#64 - BitVec.ofNat 64 (8 * 44) = S - 360#64 by bv_omega,
    show (44 + 1 : Nat) = 45 from rfl] at M
  iapply M $$ HR HΦ Hs44 Hos Hst H0
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3'⟩ Hs Hos Hst
  subst hra1
  have hk3 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G0[i]! := fun i hi => (hk3' i hi).trans (hk1 i hi)
  have h4' : (f3 .GPR)[4]! = S := by rw [h43]; bv_omega
  clear hk3' hk1 hk2 h6c h7c h2c h4c hs8 e1 hcfg hrip h43 M
  have hgi := (Jit.xg_guardInt 6 (k2 : Int)).le (xjcIn fi fb) s1
  have hgi' := xjo5a_gi_len 6 k2 (xjcIn fi fb) s1
  generalize hs2 : (Jit.jexec (Jit.guardInt 6 (k2 : Int)) (xjcIn fi fb) s1).2 = s2 at *
  -- lea 0x60(%rsp),%rdi; call elem_addr
  ihave ⟨Hs4, Hs41⟩ := (slots_split (a := S - 360#64) (b := S - 328#64) 4 41 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs40, Hs1⟩ := (slots_split (a := S - 328#64) (b := S - 8#64) 40 1 (by bv_omega)).1 $$ Hs41
  ihave ⟨%w0, H0⟩ := xjo5_cell $$ Hs1
  generalize hG4 : f3 .GPR = G4 at *
  xstep Hc
  have e1 := hgpr
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']
    all_goals rfl
  generalize hG5 : f .GPR = G5 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40cfa6#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4']
    all_goals bv_omega
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk3 i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, this]
  have M := xjo5a_eaddr (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (ra := ra1) (s := s2)
    (i := xjcIn fi fb)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c (by omega)
  rw [h4c, show S - 8#64 - BitVec.ofNat 64 (8 * 40) = S - 328#64 by bv_omega,
    show (40 + 1 : Nat) = 41 from rfl] at M
  iapply M $$ HR HΦ Hs40 Hos Hst H0
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3'⟩ Hs41 Hos Hst
  subst hra1
  have hk4 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G0[i]! := fun i hi => (hk3' i hi).trans (hk1 i hi)
  have h4' : (f3 .GPR)[4]! = S := by rw [h43]; bv_omega
  clear hk3' hk1 hk3 h7c h4c hs8 e1 hcfg hrip h43 M
  ihave Hs := (slots_split (a := S - 360#64) (b := S - 328#64) 4 41 (by bv_omega)).2 $$ [Hs4 Hs41]
  · iframe
  have hea := Jit.xg_elemAddr.le (xjcIn fi fb) s2
  have hea' := xjo5a_ea_len (xjcIn fi fb) s2
  generalize hs3 : (Jit.jexec Jit.elemAddr (xjcIn fi fb) s2).2 = s3 at *
  -- emit(j, 0, 1, 0x89, RDX, 1, R11, 0)
  have L := xjo5_lay (S := S) 45 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega]
  generalize hG6 : f3 .GPR = G6 at *
  xstep Hc with Hcc writes (bytesOf 8 (0#64))
  all_goals try (rw [h4']; mside)
  have hsp1 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4']
    all_goals bv_omega
  have e2 := hgpr
  generalize hF1 : f .GPR = F1 at *
  xstep Hc
  xstep Hc
  have hsp1' : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hsp1]
  have e3 := hgpr
  generalize hF2 : f .GPR = F2 at *
  xstep Hc with Hb writes (bytesOf 8 (11#64))
  all_goals try (rw [hsp1', show S - 8#64 - 8 = S - 16#64 by bv_omega]; mside)
  have hsp2 : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp1']
    all_goals bv_omega
  have e4 := hgpr
  generalize hF3 : f .GPR = F3 at *
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have hsp3 : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hsp2]
  have e5 := hgpr
  generalize hF4 : f .GPR = F4 at *
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40cfcc#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra2)
  all_goals try (rw [hsp3, show S - 16#64 - 8 = S - 24#64 by bv_omega]; subst hra2; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp3]
    all_goals bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    simp (disch := decide) only [hgpr, e5, vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp2]
    all_goals bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    simp (disch := decide) only [hgpr, e5, e4, e3, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    simp (disch := decide) only [hgpr, e5, e4, e3, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x89 := by
    simp (disch := decide) only [hgpr, e5, e4, e3, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 2 := by
    simp (disch := decide) only [hgpr, e5, e4, e3, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    simp (disch := decide) only [hgpr, e5, e4, e3, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk4 i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [hgpr, e5, e4, e3, e2, vector_set!_getElem!_ne, this]
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := s3)
    (ra := ra2) (va := 11#64) (vd := 0#64) (rm := 11) (disp := 0)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
    (by omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega, show S - 24#64 + 8#64 = S - 16#64 by bv_omega,
    show S - 24#64 + 16#64 = S - 8#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4'⟩ Hs31 Hos Hst
  subst hra2
  have hk5 : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = G0[i]! := fun i hi => (hk4' i hi).trans (hk1 i hi)
  have h4' : (f4 .GPR)[4]! = S - 16#64 := by rw [h44]; bv_omega
  clear hk4' hk1 hk4 h6c h7c h4c h2c h1c h8c h9c e2 e3 e4 e5 hsp1 hsp1' hsp2 hsp3 hcfg hrip h44 M
  have hem := (Jit.xg_emit 0 1 0x89 2 true 11 0).le (xjcIn fi fb) s3
  have hem' : (Jit.jexec (Jit.emit 0 1 0x89 2 true 11 0) (xjcIn fi fb) s3).2.stype = s3.stype := by
    rw [Jit.jexec_emit]
  generalize hs4 : (Jit.jexec (Jit.emit 0 1 0x89 2 true 11 0) (xjcIn fi fb) s3).2 = s4 at *
  have U := xjo5_unlay (S := S) 45 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  -- emit(j, 0, 1, 0x89, RDX, 1, RBX, stackOff(k))
  have L := xjo5_lay (S := S) 45 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  rw [show S - 40#64 + 8#64 = S - 32#64 by bv_omega, show S - 40#64 + 16#64 = S - 24#64 by bv_omega]
  generalize hG7 : f4 .GPR = G7 at *
  xstep Hc with Hp (v := p)
  all_goals try (rw [h4', show S - 16#64 + 112#64 = S + 0x60#64 by bv_omega])
  all_goals try pside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have r2 : (f .GPR)[2]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g15 : gpr32 f 15 = BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]
    all_goals try simp (disch := decide) only [vector_set!_getElem!_ne]
    all_goals try rw [hk5 15 (by decide), h15]
    all_goals try (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
  -- add 0x14(%rdx),%r15d
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try rw [r2]
  all_goals try (rw [hk5 15 (by decide)])
  all_goals try pside
  rw [g15] at hgpr
  have g15' : gpr32 f 15 = BitVec.ofNat 32 (fi.fc.nlocals + k) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    all_goals (apply BitVec.eq_of_toNat_eq; simp <;> omega)
  -- mov %r15d,%edx; shl $3,%edx
  xstep Hc
  have g2 : gpr32 f 2 = BitVec.ofNat 32 (fi.fc.nlocals + k) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g15']
    all_goals (apply BitVec.eq_of_toNat_eq; simp <;> omega)
  xstep Hc
  have hrdx : (f .GPR)[2]! = BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g2]
    exact xjo14_shl3 _ (by omega)
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']
  generalize hF : f .GPR = F1 at *
  -- push %rdx; mov $1,%edx; push $3; lea 0x80(%rsp),%rdi; call emit
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8)))
  all_goals try (rw [hsp, show S - 16#64 - 8 = S - 24#64 by bv_omega]; (try rw [hrdx]); mside)
  xstep Hc
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp])
  all_goals try (rw [hsp])
  all_goals try (rw [show S - 16#64 - 8 - 8 = S - 32#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40d003#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra3)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp])
  all_goals try (rw [hsp])
  all_goals try (rw [show S - 16#64 - 8 - 8 - 8 = S - 40#64 by bv_omega]; subst hra3; mside)
  have h4c : (f .GPR)[4]! = S - 40#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]
    all_goals bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]
    all_goals bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x89 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 2 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have hk1 : ∀ i ∈ calleeSaved, i ≠ 15 → (f .GPR)[i]! = G0[i]! := by
    intro i hi h15'
    have := hk5 i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (exfalso; exact h15' rfl) | simp (disch := decide) only [vector_set!_getElem!_ne, this]
  have hvd : (BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8)).setWidth 32 =
      BitVec.ofInt 32 (((fi.fc.nlocals + k : Nat) : Int) * 8) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := s4)
    (ra := ra3) (va := 3#64) (vd := BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8)) (rm := 3)
    (disp := (((fi.fc.nlocals + k : Nat) : Int) * 8))
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  rw [h4c, show S - 40#64 - 224#64 = S - 264#64 by bv_omega, show S - 40#64 + 8#64 = S - 32#64 by bv_omega,
    show S - 40#64 + 16#64 = S - 24#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f5 %⟨hcfg5, hrip5, h45, hk5'⟩ Hs31 Hos Hst
  subst hra3
  have hk6 : ∀ i ∈ calleeSaved, i ≠ 15 → (f5 .GPR)[i]! = G0[i]! := fun i hi h =>
    (hk5' i hi).trans (hk1 i hi h)
  have h4'' : (f5 .GPR)[4]! = S - 32#64 := by rw [h45]; bv_omega
  clear hk5' hk1 h6c h7c h4c h2c h1c h8c h9c eF hcfg hrip h45 M
  have U := xjo5_unlay (S := S) 45 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  have t5 : (f5 .GPR)[5]! = BitVec.ofNat 64 t := by
    rw [hk6 5 (by simp [calleeSaved]) (by decide)]; exact h5
  have hkS : k < (Jit.jexec (Jit.emit 0 1 0x89 2 true 3 (((fi.fc.nlocals + k : Nat) : Int) * 8))
      (xjcIn fi fb) s4).2.stype.length := by
    rw [Jit.jexec_emit]; simp only; rw [hem', hea', hgi', hga']; exact hk
  have T := xjo5a_t40A (E := E) (Φ := Φ) (pm := pm) (pmp := pmp)
    (s := (Jit.jexec (Jit.emit 0 1 0x89 2 true 3 (((fi.fc.nlocals + k : Nat) : Int) * 8)) (xjcIn fi fb) s4).2)
    hcfg5 hrip5 h4'' t5 ht hkS
  iapply T $$ HR Hst H16
  iintro %f6 %⟨hcfg6, hrip6, h46, h06, hk6'⟩ Hst H16
  ihave H16 := xjo5_uncell $$ H16
  rw [show (360#64 : BitVec 64) = BitVec.ofNat 64 (8 * 45) from rfl]
  ihave Hfr := Kfr $$ Hp H8 H16 Hs
  ihave Hfr := xjo14_fr8_close $$ Hfr
  have hc : ∀ i, i ∈ calleeSaved → i ≠ 15 → (f6 .GPR)[i]! = G0[i]! := by
    intro i hi h15'
    have : i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 4 := by
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; omega
    rw [hk6' i this.1 this.2.1 this.2.2, hk6 i hi h15']
  have hos : opSize 40 = 1 := by decide
  simp only [Nat.add_zero, hos]
  iapply K $$ %f6 %⟨hcfg6, h46, (hc 14 (by simp [calleeSaved]) (by decide)).trans h14,
    (hc 13 (by simp [calleeSaved]) (by decide)).trans h13, (hc 3 (by simp [calleeSaved]) (by decide)).trans h3,
    (hc 12 (by simp [calleeSaved]) (by decide)).trans h12, .inr (.inl ⟨hrip6, h06⟩)⟩ Hpc Hfr Hos Hfb
  iexact Hst

end

end SafeJIT.X86.Sep
