import SafeJITX86.Jit.XJcIterOpUnDblN
import SafeJITX86.Jit.XSize

/-! # `xji_case`, unary operators with double feedback: `load_double` and the `NEG` dispatch
(`0x410610` with `op ≠ TONUM`, `0x410eef`) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The code generated after `load_double` for `NEG` (`op = 27`) and the other operators. -/
def xjo15UnRes (op k : Nat) (i : Jit.JIn) (s : Jit.JS) : Jit.JS :=
  if op = 27 then
    (Jit.jexec (Jit.storeStack Jit.RAX (k : Int) 2) i
      (Jit.jexec (Jit.canonNan Jit.RAX) i
        (Jit.jexec (Jit.put8 63) i
          (Jit.jexec (Jit.emit 0 1 0xfba 7 false 0 0) i
            (Jit.jexec (Jit.emit 0x66 1 0xf7e 0 false 0 0) i s).2).2).2).2).2
  else
    (Jit.jexec (Jit.storeStack Jit.RAX (k : Int) 2) i
      (Jit.jexec (Jit.canonNan Jit.RAX) i
        (Jit.jexec (Jit.emit 0x66 1 0xf7e 0 false 0 0) i
          (Jit.jexec (Jit.emit 0xf2 0 (if op = 31 then 0xf58 else 0xf5c) 0 false 1 0) i
            (Jit.jexec (Jit.emit 0xf2 0 0xf2a 1 false 11 0) i
              (Jit.jexec (Jit.LI 11 1) i s).2).2).2).2).2).2

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.canon_nan_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.li_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xh_load_double_spec.Stmt] [SafeJIT.Holds xrealloc_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x410610` for `op ≠ TONUM`: `load_double(j, 0, k)`, then `NEG` or the others. -/
theorem xjo15_L {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc op k : Nat} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x410610#64) (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op))
    (h5 : (g .GPR)[5]! = BitVec.ofNat 64 k) (h10 : (g .GPR)[10]! = BitVec.ofNat 64 op)
    (hop : op < 256) (h30 : op ≠ 30) (hk : k < s.stype.length) (hkn : fi.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 2048 < 2 ^ 29) :
    ⊢ xjoGoal8 E Φ fr g os pm S p pmp fi fb pc op (BitVec.ofNat 32 k) s
      (0, xjo15UnRes op k (xjcIn fi fb) (Jit.jexec (Jit.loadDouble 0 (k : Int)) (xjcIn fi fb) s).2) := by
  unfold xjoGoal8
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave #Hc1 := (rtCtx_text.trans xjo15_tn_code) $$ HR
  ihave #Hc := (rtCtx_text.trans xjo15_db_code) $$ HR
  ihave ⟨Hp, H8, H16, Hs, Kfr⟩ := xjo15_fr8_open16 45 (by decide) $$ Hfr
  rw [show BitVec.ofNat 64 (8 * 45) = 360#64 from rfl]
  ihave ⟨%x16, %y16, Hx16, Hy16⟩ := xji_sl4 $$ H16
  generalize hG : g .GPR = G0 at *
  have g10 : gpr32 g 10 = BitVec.ofNat 32 op := by
    simp only [gpr32]; rw [hG, h10]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc1
  xstep Hc1
  have hne : BitVec.ofNat 32 op - 30#32 ≠ 0 := by
    intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
  rw [g10, beq_eq_false_iff_ne.mpr hne, if_pos (by decide)] at hrip
  xstep Hc with H8 (v := BitVec.ofNat 32 k)
  all_goals try rw [h4]
  all_goals try xji_side
  xstep Hc
  xstep Hc
  have e1 := hgpr
  have g10' : gpr32 f 10 = BitVec.ofNat 32 op := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [h10]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hx16 writes (bytesOf 4 (BitVec.ofNat 32 op))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4])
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
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 k := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; rfl
  generalize hF : f .GPR = F0 at *
  ihave ⟨Hs44, %w1, H0⟩ := x14_top 44 (a := S - 360#64) (b := S - 8#64) (by bv_omega) $$ Hs
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x410f04#64 := ⟨_, rfl⟩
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
  have h6c' : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6c]
  have h2c' : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 k := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h2c]
  have M := xjo15_ld (E := E) (Φ := Φ) (V := G0) (os := os) (pm := pm) (a := S - 360#64) (s := S)
    (ra := ra1) (n := 44) (j := S + 0x60#64) (p := p) (pmp := pmp) (fi := fi) (i := xjcIn fi fb) (st := s)
    (x := 0) (k := k) hcfg hrip (by rw [h4c]; rfl) hk1' (by bv_omega) (by decide) (by decide) hS (by omega)
    h7c' h6c' h2c' rfl (by decide) hk hkn (by omega)
  iapply M $$ HR HΦ Hfn Hs44 H0 Hp Hos Hst
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs Hp Hos Hst
  subst hra1
  clear M hk1 hk1' h7c h7c' h4c hs8 e1 hcfg hrip h6c h6c' h2c h2c'
  have q4 : (f2 .GPR)[4]! = S := h42
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := hk2
  clear hk2 h42
  generalize hG2 : f2 .GPR = G2 at *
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
  have hc : ∀ i, i = 3 ∨ i = 5 ∨ i = 12 ∨ i = 13 ∨ i = 14 → (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk2' i (by simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]; omega)
    rw [hgpr, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have h10c : (f .GPR)[10]!.setWidth 32 = BitVec.ofNat 32 op := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  ihave H16 := xji_sl4c (a := S + 16#64) (x := BitVec.ofNat 32 op) (y := y16) $$ [Hx16 Hy16]
  · iframe Hx16; iexact Hy16
  ihave Hfr := Kfr $$ Hp H8 H16 Hs
  have hld := (Jit.xg_loadDouble 0 (k : Int)).le (xjcIn fi fb) s
  have hldk : (Jit.jexec (Jit.loadDouble 0 (k : Int)) (xjcIn fi fb) s).2.stype = s.stype :=
    congrArg Prod.fst (Jit.xtk_loadDouble 0 (k : Int) (xjcIn fi fb) s)
  unfold xjo15UnRes
  by_cases h27 : op = 27
  · rw [if_pos h27]
    rw [g10, if_pos ((xjo15_jeq op 27 (by omega) (by decide)).2 h27)] at hrip
    have N := xjo15_N (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fi := fi) (fb := fb)
      (op := op) (k := k) (s := (Jit.jexec (Jit.loadDouble 0 (k : Int)) (xjcIn fi fb) s).2)
      hS hsl hcfg hrip hc4 ((hc 14 (by omega)).trans h14) ((hc 13 (by omega)).trans h13)
      ((hc 3 (by omega)).trans h3) ((hc 12 (by omega)).trans h12) ((hc 5 (by omega)).trans h5)
      (by rw [hldk]; exact hk) hkn (by omega)
    unfold xjoGoal8 at N
    iapply N $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K
  · rw [if_neg h27]
    rw [g10, if_neg (fun h => h27 ((xjo15_jeq op 27 (by omega) (by decide)).1 h))] at hrip
    have N := xjo15_A1 (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fi := fi) (fb := fb)
      (op := op) (k := k) (s := (Jit.jexec (Jit.loadDouble 0 (k : Int)) (xjcIn fi fb) s).2)
      hS hsl hcfg hrip hc4 ((hc 14 (by omega)).trans h14) ((hc 13 (by omega)).trans h13)
      ((hc 3 (by omega)).trans h3) ((hc 12 (by omega)).trans h12) ((hc 5 (by omega)).trans h5)
      h10c hop (by rw [hldk]; exact hk) hkn (by omega)
    unfold xjoGoal8 at N
    iapply N $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K

end

end SafeJIT.X86.Sep
