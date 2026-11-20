import SafeJITX86.Jit.XJcIterOpUnDblA

/-! # `xji_case`, unary operators with double feedback: `LI`, `CVTSI2SD` and the `INC`/`DEC`
dispatch (`0x410f13`) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- Opening `xjo14Fr8` with the second spill slot at `S + 16`. -/
theorem xjo15_fr8_open16 {S : Addr} {f : Regs} {p : Addr} {v : BitVec 32} (m : Nat) (hm : m ≤ 257) :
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
  ihave ⟨Ha2, Ha3⟩ := e3.1 $$ H16
  rw [ptsN_eq_bytes]
  iframe Hs2 Hp H8 Ha2
  iintro Hp H8 Ha2 Hs2
  iframe H8 Hy
  isplitl [Ha2 Ha3]
  · iapply e3.2; iframe
  isplitl [Hs1 Hs2]
  · iapply e.2; iframe
  iframe

theorem xjo15_jeq (op c : Nat) (ho : op < 2 ^ 32) (hc : c < 2 ^ 32) :
    BitVec.ofBool (BitVec.ofNat 32 op - BitVec.ofNat 32 c == 0) = 1#1 ↔ op = c := by
  constructor
  · intro h
    by_cases h' : BitVec.ofNat 32 op - BitVec.ofNat 32 c = 0
    · have := congrArg BitVec.toNat h'
      simp [BitVec.toNat_sub] at this; omega
    · rw [beq_eq_false_iff_ne.mpr h'] at h; exact absurd h (by decide)
  · rintro rfl; simp

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.canon_nan_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.li_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x410f13`: `LI(j, 11, 1)`, `emit(j, 0xf2, 0, 0xf2a, 1, 0, 11, 0)` (`CVTSI2SD xmm1, r11d`), then
`ADDSD`/`SUBSD` by the opcode. -/
theorem xjo15_A1 {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc op k : Nat} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x410f13#64) (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op))
    (h5 : (g .GPR)[5]! = BitVec.ofNat 64 k) (h10 : (g .GPR)[10]!.setWidth 32 = BitVec.ofNat 32 op)
    (hop : op < 256) (hk : k < s.stype.length) (hkn : fi.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 512 < 2 ^ 29) :
    ⊢ xjoGoal8 E Φ fr g os pm S p pmp fi fb pc op (BitVec.ofNat 32 k) s
      (0, (Jit.jexec (Jit.storeStack Jit.RAX (k : Int) 2) (xjcIn fi fb)
            (Jit.jexec (Jit.canonNan Jit.RAX) (xjcIn fi fb)
              (Jit.jexec (Jit.emit 0x66 1 0xf7e 0 false 0 0) (xjcIn fi fb)
                (Jit.jexec (Jit.emit 0xf2 0 (if op = 31 then 0xf58 else 0xf5c) 0 false 1 0) (xjcIn fi fb)
                  (Jit.jexec (Jit.emit 0xf2 0 0xf2a 1 false 11 0) (xjcIn fi fb)
                    (Jit.jexec (Jit.LI 11 1) (xjcIn fi fb) s).2).2).2).2).2).2) := by
  unfold xjoGoal8
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave #Hc := (rtCtx_text.trans xjo15_db_code) $$ HR
  ihave ⟨Hp, H8, H16, Hs, Kfr⟩ := xjo15_fr8_open16 45 (by decide) $$ Hfr
  rw [show BitVec.ofNat 64 (8 * 45) = 360#64 from rfl]
  ihave ⟨%x16, %y16, Hx16, Hy16⟩ := xji_sl4 $$ H16
  generalize hG : g .GPR = G0 at *
  have g10 : gpr32 g 10 = BitVec.ofNat 32 op := by simp only [gpr32]; rw [hG]; exact h10
  xstep Hc
  xstep Hc
  xstep Hc
  have e1 := hgpr
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have g10' : gpr32 f 10 = BitVec.ofNat 32 op := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h10]
  xstep Hc with Hx16 writes (bytesOf 4 (BitVec.ofNat 32 op))
  all_goals try rw [h4]
  all_goals try rw [g10']
  all_goals try xji_side
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 11 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]! = BitVec.ofInt 64 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; rfl
  have e2 := hgpr
  generalize hF : f .GPR = F0 at *
  ihave ⟨Hs44, %w1, H0⟩ := x14_top 44 (a := S - 360#64) (b := S - 8#64) (by bv_omega) $$ Hs
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x410f2c#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have hk1' : xpK G0 f := by
    intro i hi
    have := hk1 i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have h7c' : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7c]
  have h6c' : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 11 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6c]
  have h2c' : (f .GPR)[2]! = BitVec.ofInt 64 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h2c]
  have M := xjo15_li (E := E) (Φ := Φ) (V := G0) (os := os) (pm := pm) (a := S - 360#64) (s := S)
    (ra := ra1) (n := 44) (pmp := pmp) (i := xjcIn fi fb) (st := s) (d := 11) (v := 1) hcfg hrip
    (by rw [h4c]; rfl) hk1' (by bv_omega) (by decide) (by decide) hS (by omega) h7c' h6c' h2c'
    (by decide) (by decide) (by decide) (by omega)
  iapply M $$ HR HΦ Hs44 H0 Hos Hst
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs Hos Hst
  subst hra1
  clear M hk1 hk1' h7c h7c' h4c hs8 e1 e2 hcfg hrip h6c h6c' h2c h2c'
  have L := xjo5_lay (S := S) 45 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, -⟩ := L $$ Hs
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega]
  have q4 : (f2 .GPR)[4]! = S := h42
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := hk2
  clear hk2 h42
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc with Hcc writes (bytesOf 8 (0#64))
  all_goals try (rw [q4]; mside)
  have hsp : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, q4]; bv_omega
  have e1 := hgpr
  xstep Hc
  xstep Hc
  have e2 := hgpr
  have hsp' : (f .GPR)[4]! - 8 = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, q4]; bv_omega
  generalize hG3 : f .GPR = G3 at *
  xstep Hc with Hb writes (bytesOf 8 (11#64))
  all_goals try (rw [hsp']; mside)
  have hsp2 : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp']
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have eF := hgpr
  have hsp3 : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp']
  generalize hF1 : f .GPR = F1 at *
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x410f4f#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra2)
  all_goals try (rw [hsp3, show S - 16#64 - 8 = S - 24#64 by bv_omega]; subst hra2; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp3]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp']; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0xf2 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0xf2a := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if false then 1#8 else 0#8 := by
    rw [hgpr, eF, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk2' i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF, e2, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hl1 : (Jit.jexec (Jit.LI 11 1) (xjcIn fi fb) s).2.buf.length + 16 < 2 ^ 29 := by
    rw [Jit.jexec_LI]; simp only [List.length_append]
    have : (Jit.liB 11 1).length ≤ 16 := by decide
    omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb)
    (s := (Jit.jexec (Jit.LI 11 1) (xjcIn fi fb) s).2)
    (ra := ra2) (va := 11#64) (vd := 0#64) (rm := 11) (disp := 0)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hl1
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega,
    show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs31 Hos Hst
  subst hra2
  have hk2'' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have h4' : (f2 .GPR)[4]! = S - 16#64 := by rw [h42]; bv_omega
  clear hk2 hk1 hk2' h6c h7c h4c h2c h1c h8c h9c eF e1 e2 hcfg hrip h42 M hsp hsp' hsp2 hsp3
  ihave ⟨Hs29, Hs2⟩ := (slots_split (a := S - 248#64) (b := S - 16#64) 29 2 (by bv_omega)).1 $$ Hs31
  ihave ⟨Hs28, Ha⟩ := (slots_split (a := S - 248#64) (b := S - 24#64) 28 1 (by bv_omega)).1 $$ Hs29
  ihave ⟨Hd, He⟩ := (slots_split (a := S - 16#64) (b := S - 8#64) 1 1 (by bv_omega)).1 $$ Hs2
  ihave Ha := xjo5_cell $$ Ha
  ihave ⟨%wd, Hd⟩ := xjo5_cell $$ Hd
  ihave ⟨%we, He⟩ := xjo5_cell $$ He
  generalize hG4 : f2 .GPR = G4 at *
  xstep Hc with Hd (v := wd)
  all_goals try rw [h4']
  all_goals try pside
  have e1 := hgpr
  have h4'' : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4']; bv_omega
  generalize hG5 : f .GPR = G5 at *
  xstep Hc with He (v := we)
  all_goals try rw [h4'']
  all_goals try pside
  have e2 := hgpr
  have q4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4'']; bv_omega
  generalize hG6 : f .GPR = G6 at *
  xstep Hc with Hx16 (v := BitVec.ofNat 32 op)
  all_goals try rw [q4]
  all_goals try xji_side
  have g10 : gpr32 f 10 = BitVec.ofNat 32 op := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  xstep Hc
  have hc4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q4]
  have hc0 : ∀ i, i = 3 ∨ i = 5 ∨ i = 12 ∨ i = 13 ∨ i = 14 → (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk2'' i (by simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]; omega)
    rw [hgpr, e2, e1, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hl2 : (Jit.jexec (Jit.emit 0xf2 0 0xf2a 1 false 11 0) (xjcIn fi fb)
      (Jit.jexec (Jit.LI 11 1) (xjcIn fi fb) s).2).2.buf.length + 256 < 2 ^ 29 := by
    rw [Jit.jexec_emit, Jit.jexec_LI]; simp only [List.length_append]
    have : (Jit.liB 11 1).length ≤ 16 := by decide
    have := xp_emitB_len 0xf2 0 0xf2a 1 false 11 0
    omega
  have hk2 : k < (Jit.jexec (Jit.emit 0xf2 0 0xf2a 1 false 11 0) (xjcIn fi fb)
      (Jit.jexec (Jit.LI 11 1) (xjcIn fi fb) s).2).2.stype.length := by
    rw [Jit.jexec_emit, Jit.jexec_LI]; exact hk
  ihave R : (bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗
      bytesAt (S + 8#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 k)) -∗
      slots (S - 360#64) 45 -∗ xjo14Fr8 S fr p (BitVec.ofNat 32 k)) $$ [Kfr Hx16 Hy16]
  · iintro Hp H8 Hz
    ihave H16 := xji_sl4c (a := S + 16#64) (x := BitVec.ofNat 32 op) (y := y16) $$ [Hx16 Hy16]
    · iframe Hx16; iexact Hy16
    iapply Kfr $$ Hp H8 H16 Hz
  clear hk2'' h4' h4''
  by_cases h31 : op = 31
  · have hr : f .RIP = 0x411049#64 := by rw [hrip, g10, if_pos ((xjo15_jeq op 31 (by omega) (by decide)).2 h31)]
    generalize hG7 : f .GPR = G7 at *
    xstep Hc with He writes (bytesOf 8 (0#64))
    all_goals try (rw [hc4]; mside)
    have hs1 : (f .GPR)[4]! = S - 8#64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hc4]; bv_omega
    xstep Hc
    xstep Hc
    xstep Hc
    have e3 := hgpr
    have hs1' : (f .GPR)[4]! - 8 = S - 16#64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hc4]; bv_omega
    generalize hG8 : f .GPR = G8 at *
    xstep Hc with Hd writes (bytesOf 8 (1#64))
    all_goals try (rw [hs1']; mside)
    xstep Hc
    have hc : ∀ i, i = 3 ∨ i = 5 ∨ i = 12 ∨ i = 13 ∨ i = 14 → (f .GPR)[i]! = G0[i]! := by
      intro i hi
      have := hc0 i hi
      rw [hgpr, e3, ← this]
      rcases hi with rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
    have N := xjo15_A2 (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fi := fi) (fb := fb)
      (op := op) (k := k) (opc := if op = 31 then 0xf58 else 0xf5c)
      (s := (Jit.jexec (Jit.emit 0xf2 0 0xf2a 1 false 11 0) (xjcIn fi fb) (Jit.jexec (Jit.LI 11 1) (xjcIn fi fb) s).2).2)
      hS hsl hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hs1']; try bv_omega)
      ((hc 14 (by omega)).trans h14) ((hc 13 (by omega)).trans h13) ((hc 3 (by omega)).trans h3)
      ((hc 12 (by omega)).trans h12) ((hc 5 (by omega)).trans h5)
      (by rw [if_pos h31, hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
      (by rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
      (by rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
      (by split <;> decide) hk2 hkn hl2
    iapply N $$ HR HΦ Hfn Hpc Hos Hfb Hst Hp H8 Hs0 Hs28 Ha Hd He R K
  · have hr : f .RIP = 0x410f60#64 := by rw [hrip, g10, if_neg (fun h => h31 ((xjo15_jeq op 31 (by omega) (by decide)).1 h))]
    generalize hG7 : f .GPR = G7 at *
    xstep Hc with He writes (bytesOf 8 (0#64))
    all_goals try (rw [hc4]; mside)
    have hs1 : (f .GPR)[4]! = S - 8#64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hc4]; bv_omega
    xstep Hc
    xstep Hc
    xstep Hc
    have e3 := hgpr
    have hs1' : (f .GPR)[4]! - 8 = S - 16#64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hc4]; bv_omega
    generalize hG8 : f .GPR = G8 at *
    xstep Hc with Hd writes (bytesOf 8 (1#64))
    all_goals try (rw [hs1']; mside)
    
    have hc : ∀ i, i = 3 ∨ i = 5 ∨ i = 12 ∨ i = 13 ∨ i = 14 → (f .GPR)[i]! = G0[i]! := by
      intro i hi
      have := hc0 i hi
      rw [hgpr, e3, ← this]
      rcases hi with rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
    have N := xjo15_A2 (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fi := fi) (fb := fb)
      (op := op) (k := k) (opc := if op = 31 then 0xf58 else 0xf5c)
      (s := (Jit.jexec (Jit.emit 0xf2 0 0xf2a 1 false 11 0) (xjcIn fi fb) (Jit.jexec (Jit.LI 11 1) (xjcIn fi fb) s).2).2)
      hS hsl hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hs1']; try bv_omega)
      ((hc 14 (by omega)).trans h14) ((hc 13 (by omega)).trans h13) ((hc 3 (by omega)).trans h3)
      ((hc 12 (by omega)).trans h12) ((hc 5 (by omega)).trans h5)
      (by rw [if_neg h31, hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
      (by rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
      (by rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
      (by split <;> decide) hk2 hkn hl2
    iapply N $$ HR HΦ Hfn Hpc Hos Hfb Hst Hp H8 Hs0 Hs28 Ha Hd He R K

end

end SafeJIT.X86.Sep
