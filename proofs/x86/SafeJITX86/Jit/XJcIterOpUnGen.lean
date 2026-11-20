import SafeJITX86.Jit.XJcIterOpUnGenB
import SafeJITX86.Jit.XJcIterOpUn

/-! # `xji_case`, unary operators without typed feedback (`0x410b6a`)

`LI(RDI, op)`, `loadStack(RSI, k)`, `call [r13 + H_UNOP * 8]`, then `xjo5u_genB`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem xjo5u_liB_len {d : Nat} {v : Int} : (Jit.liB d v).length ≤ 14 := by
  unfold Jit.liB; split
  · split <;> simp [Jit.le32]
  · split
    · have := xp_emitB_len 0 1 0xc7 0 false d 0; simp [Jit.le32]; omega
    · simp [Jit.le32]

/-- Opening `xjo14Fr8` with the spill slot at `S + 16` as well. -/
theorem xjo5u_fr8_open {S : Addr} {f : Regs} {p : Addr} {v : BitVec 32} (m : Nat) (hm : m ≤ 257) :
    xjo14Fr8 S f p v ⊢ bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) ∗ bytesAt (S + 8#64) rwPerm (bytesOf 4 v) ∗
      slots (S + 16#64) 1 ∗ slots (S - BitVec.ofNat 64 (8 * m)) m ∗
      (bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗ bytesAt (S + 8#64) rwPerm (bytesOf 4 v) -∗
        slots (S + 16#64) 1 -∗ slots (S - BitVec.ofNat 64 (8 * m)) m -∗ xjo14Fr8 S f p v) := by
  have e := slots_split_top (a := S - 2056#64) (b := S - BitVec.ofNat 64 (8 * m)) (k := 257) m hm
    (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub]; omega)
  have e3 := slots_split (a := S + 16#64) (b := S + 24#64) 1 9 (by bv_omega)
  unfold xjo14Fr8 xjcFr1
  iintro ⟨H8, Hy, H16, Hs, Hp, Hr⟩
  ihave ⟨Hs1, Hs2⟩ := e.1 $$ Hs
  ihave ⟨Ha1, Ha2⟩ := e3.1 $$ H16
  rw [ptsN_eq_bytes]
  iframe Hs2 Hp H8 Ha1
  iintro Hp H8 Ha1 Hs2
  iframe H8 Hy
  isplitl [Ha1 Ha2]
  · iapply e3.2; iframe
  isplitl [Hs1 Hs2]
  · iapply e.2; iframe
  iframe

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.li_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x410b6a`: `LI(j, RDI, op)`, `emit(load RSI ← slot k)`, `emit(call [r13 + 8])`, then `xjo5u_genB`. -/
theorem xjo5u_genA {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc op k : Nat} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x410b6a#64) (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op))
    (h5 : (g .GPR)[5]! = BitVec.ofNat 64 k) (h15 : (g .GPR)[15]! = BitVec.ofNat 64 op)
    (h10 : (g .GPR)[10]! = BitVec.ofNat 64 op)
    (hop : op < 256) (hk : k < s.stype.length) (hkn : fi.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 200 < 2 ^ 29) :
    ⊢ xjoGoal8 E Φ fr g os pm S p pmp fi fb pc op (BitVec.ofNat 32 k) s
      (0, (Jit.jexec (Jit.storeStack 0 (k : Int) (if op = 28 then 3 else 0)) (xjcIn fi fb)
        (Jit.jexec (Jit.emit 0 0 0xff 2 true 13 8) (xjcIn fi fb)
          (Jit.jexec (Jit.emit 0 1 0x8b 6 true 3 ((((xjcIn fi fb).fc.nlocals + k : Nat) : Int) * 8)) (xjcIn fi fb)
            (Jit.jexec (Jit.LI 7 op) (xjcIn fi fb) s).2).2).2).2) := by
  unfold xjoGoal8
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave #Hc := (rtCtx_text.trans xjo5u_gen_code) $$ HR
  ihave #Hnl := xjo5_nlocals $$ Hfn
  ihave ⟨Hp, H8, H16, Hs, Kfr⟩ := xjo5u_fr8_open 39 (by decide) $$ Hfr
  ihave ⟨%x16, %y16, Hx16, Hy16⟩ := xji_sl4 $$ H16
  generalize hG : g .GPR = G0 at *
  xstep Hc
  xstep Hc
  xstep Hc
  have g10 : gpr32 f 10 = BitVec.ofNat 32 op := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h10]
    apply BitVec.eq_of_toNat_eq; simp
  have hsp0 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  obtain ⟨w1, hw1⟩ : ∃ w : BitVec 32, w = BitVec.ofNat 32 op := ⟨_, rfl⟩
  xstep Hc with Hx16 writes (bytesOf 4 w1)
  all_goals try (first | rw [hsp0] | rw [h4])
  all_goals try (rw [g10]; subst hw1; xjo5_wside)
  all_goals try xjo5_wside
  subst hw1
  ihave ⟨Hs38, H1⟩ := (slots_split (a := S - BitVec.ofNat 64 (8 * 39)) (b := S - 8#64) 38 1 (by bv_omega)).1 $$ Hs
  ihave ⟨%wr, Hr⟩ := xjo5_cell $$ H1
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  generalize hF : f .GPR = F1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x410b82#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (rw [hsp]; subst hra1; mside)
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; try bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 7 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]! = BitVec.ofInt 64 (op : Int) := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h15]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hkL : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo5_li (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := s)
    (ra := ra1) (d := 7) (v := (op : Int))
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c (by decide)
    (by omega) (by omega) (by omega)
  rw [h4c, show S - 8#64 - 304#64 = S - 312#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs38 Hos Hst Hr
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs Hos Hst
  subst hra1
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (hkL i hi)
  have h4' : (f2 .GPR)[4]! = S := by first | (rw [h42]; bv_omega) | (rw [h42, h4c]; bv_omega)
  clear hk2 hkL h6c h7c h4c h2c eF hcfg hrip h42 M
  have L := xjo5_lay (S := S) 39 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega]
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc with Hp (v := p)
  all_goals try (rw [h4'])
  all_goals try pside
  xstep Hc with H8 (v := BitVec.ofNat 32 k)
  all_goals try (rw [h4'])
  all_goals try pside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have r0 : (f .GPR)[0]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g1 : gpr32 f 1 = BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try rw [r0]
  all_goals try pside
  rw [g1] at hgpr
  have g1' : gpr32 f 1 = BitVec.ofNat 32 (fi.fc.nlocals + k) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  xstep Hc
  rw [g1'] at hgpr
  xstep Hc
  have g0 : gpr32 f 0 = BitVec.ofNat 32 (fi.fc.nlocals + k) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [g0] at hgpr
  have hrax : (f .GPR)[0]! = BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    exact xjo14_shl3 _ (by omega)
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']
  generalize hF : f .GPR = F1 at *
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8)))
  all_goals try (rw [hsp]; (try rw [hrax]); mside)
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hsp, show S - 8 - 8 = S - 16#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x410bb8#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra2)
  all_goals try (rw [hsp, show S - 8 - 8 - 8 = S - 24#64 by bv_omega]; subst hra2; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x8b := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 6 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G2[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hvd : (BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8)).setWidth 32 =
      BitVec.ofInt 32 (((fi.fc.nlocals + k : Nat) : Int) * 8) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb)
    (s := (Jit.jexec (Jit.LI 7 op) (xjcIn fi fb) s).2)
    (ra := ra2) (va := 3#64) (vd := BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8)) (rm := 3)
    (disp := (((fi.fc.nlocals + k : Nat) : Int) * 8))
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
    (by have := xjo5u_liB_len (d := 7) (v := (op : Int)); simp only [Jit.jexec_LI, List.length_append]; omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega, show S - 24#64 + 8#64 = S - 16#64 by bv_omega,
    show S - 24#64 + 16#64 = S - 8#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs31 Hos Hst
  subst hra2
  have hk3' : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G0[i]! := fun i hi => (hk3 i hi).trans ((hk1 i hi).trans (hG2 ▸ hk2' i hi))
  have h4'' : (f3 .GPR)[4]! = S - 16#64 := by rw [h43]; bv_omega
  clear hk3 hk1 h6c h7c h4c h2c h1c h8c h9c eF hcfg hrip h43 M
  have U := xjo5_unlay (S := S) 39 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  have L2 := xjo5_lay (S := S) 39 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L2
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L2 $$ Hs
  rw [show S - 40#64 + 8#64 = S - 32#64 by bv_omega, show S - 40#64 + 16#64 = S - 24#64 by bv_omega]
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc with Hcc writes (bytesOf 8 (8#64))
  all_goals try (rw [h4'', show S - 16#64 - 8 = S - 24#64 by bv_omega]; mside)
  xstep Hc
  xstep Hc
  have hsp : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4'']; bv_omega
  xstep Hc with Hb writes (bytesOf 8 (13#64))
  all_goals try (rw [h4'', show S - 16#64 - 8 - 8 = S - 32#64 by bv_omega]; mside)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have eF := hgpr
  have hsp2 : (f .GPR)[4]! = S - 32#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  generalize hF : f .GPR = F1 at *
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x410bde#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra3)
  all_goals try (rw [hsp2, show S - 32#64 - 8 = S - 40#64 by bv_omega]; subst hra3; mside)
  have h4c : (f .GPR)[4]! = S - 40#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp2]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0xff := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 2 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G3[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb)
    (s := (Jit.jexec (Jit.emit 0 1 0x8b 6 true 3 (((fi.fc.nlocals + k : Nat) : Int) * 8)) (xjcIn fi fb)
      (Jit.jexec (Jit.LI 7 op) (xjcIn fi fb) s).2).2)
    (ra := ra3) (va := 13#64) (vd := 8#64) (rm := 13) (disp := 8)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
    (by have := xjo5u_liB_len (d := 7) (v := (op : Int))
        have := xp_emitB_len 0 1 0x8b 6 true 3 (((fi.fc.nlocals + k : Nat) : Int) * 8)
        simp only [Jit.jexec_emit, Jit.jexec_LI, List.length_append]; omega)
  rw [h4c, show S - 40#64 - 224#64 = S - 264#64 by bv_omega, show S - 40#64 + 8#64 = S - 32#64 by bv_omega,
    show S - 40#64 + 16#64 = S - 24#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ Hs31 Hos Hst
  subst hra3
  have hk4' : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = G0[i]! := fun i hi =>
    (hk4 i hi).trans ((hk1 i hi).trans (hG3 ▸ hk3' i hi))
  have h4d : (f4 .GPR)[4]! = S - 32#64 := by rw [h44]; bv_omega
  clear hk4 hk1 h6c h7c h4c h2c h1c h8c h9c eF hcfg hrip h44 M
  generalize hG4 : f4 .GPR = G4 at *
  xstep Hc with Hx16 (v := BitVec.ofNat 32 op)
  all_goals try (rw [h4d, show S - 32#64 + 48#64 = S + 16#64 by bv_omega])
  all_goals try pside
  xstep Hc
  have h4e : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4d]; bv_omega
  have hR : ∀ i, i ≠ 4 → i ≠ 10 → (f .GPR)[i]! = G4[i]! := by
    intro i h1 h2; rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h1),
      vector_set!_getElem!_ne _ _ _ _ (Ne.symm h2)]
  have U := xjo5_unlay (S := S) 39 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  ihave H16 := xji_sl4c $$ [Hx16 Hy16]
  · iframe
  ihave Hfr := Kfr $$ Hp H8 H16 Hs
  have B := xjo5u_genB (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fb := fb)
    (s := (Jit.jexec (Jit.emit 0 0 255 2 true 13 8) (xjcIn fi fb)
        (Jit.jexec (Jit.emit 0 1 139 6 true 3 (((fi.fc.nlocals + k : Nat) : Int) * 8)) (xjcIn fi fb)
            (Jit.jexec (Jit.LI 7 op) (xjcIn fi fb) s).2).2).2)
    hS hsl hcfg hrip h4e
    (by rw [hR 14 (by decide) (by decide), hk4' 14 (by decide), h14])
    (by rw [hR 13 (by decide) (by decide), hk4' 13 (by decide), h13])
    (by rw [hR 3 (by decide) (by decide), hk4' 3 (by decide), h3])
    (by rw [hR 12 (by decide) (by decide), hk4' 12 (by decide), h12])
    (by rw [hR 5 (by decide) (by decide), hk4' 5 (by decide), h5])
    (by rw [hR 15 (by decide) (by decide), hk4' 15 (by decide), h15])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp)
    hop (by simp only [Jit.jexec_emit, Jit.jexec_LI]; exact hk) hkn
    (by have := xjo5u_liB_len (d := 7) (v := (op : Int))
        have := xp_emitB_len 0 1 0x8b 6 true 3 (((fi.fc.nlocals + k : Nat) : Int) * 8)
        have := xp_emitB_len 0 0 0xff 2 true 13 8
        simp only [Jit.jexec_emit, Jit.jexec_LI, List.length_append]; omega)
  unfold xjoGoal8 at B
  rw [show Jit.RAX = 0 from rfl] at B
  rw [show (xjcIn fi fb).fc.nlocals = fi.fc.nlocals from rfl]
  iapply B $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K

set_option maxHeartbeats 8000000 in
/-- **Unary operators, generic strategy** (`0x410b6a`): `genUnop`'s `H_UNOP` helper call. -/
theorem xjo14_un_gen : xjo14UnGen := by
  unfold xjo14UnGen xjo14UnBr
  intro E Φ fr g os pm S p pmp fi fb n pc op d hS hsl hfb hn hop hb hd hfk hbuf hP hcfg hrip h4 h14 h13 h3
    h12 h5 h11 h1 h8 h6 h10 h15 h0
  obtain ⟨hP1, hP3, hP2⟩ := hP
  have hTL := Jit.xji_TL_preInsn pc (xjcIn fi fb) _ (Jit.xji_traj_TL (xjcIn fi fb) n)
  have hs1 : opSize op = 1 := by
    simp only [opSize, opArgBytes]; rw [if_neg (by omega), if_neg (by omega)]
  rw [← hs1] at h12
  have hop8 : op < 256 := by omega
  unfold xjoGoal8
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave %⟨hwf, -, -, -, -, -⟩ := xjo5_fnro $$ Hfn
  have hi := (hwf.2.2.2.2.2 pc (by omega))
  rw [hd] at hi
  obtain ⟨-, -, hpop, hdm, -, -, -, -, -, -, -, -⟩ := hi
  simp only [Int.toNat_natCast, FnCode.effect, hop] at hpop hdm
  simp only [Op.CONST, Op.GET_LOCAL, Op.GET_GLOBAL, Op.POP, Op.SET_LOCAL, Op.SET_GLOBAL, Op.JMP_IF_FALSE,
    Op.JMP_IF_TRUE, Op.RETURN, Op.DUP, Op.DUP2, Op.ADD, Op.SNE, Op.JMP, Op.CALL, Op.NEW_ARRAY, Op.GET_ELEM,
    Op.SET_ELEM] at hpop
  have hd1 : 1 ≤ d := by
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)] at hpop
    simpa using hpop
  have hnl := hwf.2.2.1
  have hms := hwf.2.2.2.1
  rw [Jit.xjo5u_genUnop_gen pc op d _ _ hd1 hP1 hP3 hP2] at hbuf ⊢
  generalize Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2 = s at *
  have A := xjo5u_genA (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fb := fb)
    (fi := fi) (s := s) (k := d - 1) hS hsl hcfg hrip h4 h14 h13 h3 h12 h5 h15 h10 hop8
    (by rw [hTL.1, show (xjcIn fi fb).fc = fi.fc from rfl]; omega) (by omega)
    (by rw [show Jit.storeStack 0 = Jit.storeStack Jit.RAX from rfl, Jit.xjo14_ui_stEq] at hbuf
        simp only [Jit.jexec_emit, Jit.jexec_LI, List.length_append] at hbuf; omega)
  unfold xjoGoal8 at A
  iapply A $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K

end


end SafeJIT.X86.Sep
