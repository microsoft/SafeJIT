import SafeJITX86.Jit.XJcIterOpArr5Y
import SafeJITX86.Jit.XJcIterOpUn
import SafeJITX86.Jit.XJcIterOpCase

/-! # `xji_case` for `SET_ELEM` (40), from `0x40c2c1` (after the first `loadStack`): the second
`loadStack` (`RSI`), then `xjo5x_C`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

section
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.call_m_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xh_guard_array_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xh_guard_int_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xh_elem_addr_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xh_strategy_spec.Stmt]

set_option maxHeartbeats 8000000 in
theorem xjo5x_B {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc d : Nat} {s st : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x40c2c1#64) (h4 : (g .GPR)[4]! = S - 16#64)
    (h5 : (g .GPR)[5]! = BitVec.ofNat 64 (d - 1)) (h15 : (g .GPR)[15]! = BitVec.ofNat 64 (d - 3))
    (h14 : (g .GPR)[14]! = p) (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc)
    (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1)) (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + 1))
    (hd3 : 3 ≤ d) (hdm : d ≤ fi.fc.maxStack) (hms : fi.fc.maxStack ≤ 30001) (hnl : fi.fc.nlocals ≤ 65535)
    (hn : pc < fi.fc.len) (hfb : fb.length = fi.fc.len) (hlen : fi.fc.len ≤ 65535)
    (hT : st.stype = s.stype) (hsty : s.stype.length = fi.fc.maxStack) (hB : st.buf.length < 2 ^ 27 + 16) :
    ⊢ xjoGoal8 E Φ fr g os pm S p pmp fi fb pc 40 (BitVec.ofNat 32 (d - 2)) st
      (0, if Jit.strategy (xjcIn fi fb) pc = 4 then
        Jit.xjo5aSst (Jit.jexec (Jit.emit 0 1 0x89 2 true 3 (((fi.fc.nlocals + (d - 3) : Nat) : Int) * 8)) (xjcIn fi fb)
          (Jit.jexec (Jit.emit 0 1 0x89 2 true 11 0) (xjcIn fi fb) (Jit.jexec Jit.elemAddr (xjcIn fi fb)
            (Jit.jexec (Jit.guardInt 6 ((d - 2 : Nat) : Int)) (xjcIn fi fb)
              (Jit.jexec (Jit.guardArray 7 ((d - 3 : Nat) : Int)) (xjcIn fi fb)
                (Jit.jexec (Jit.emit 0 1 0x8b 2 true 3 (((fi.fc.nlocals + (d - 1) : Nat) : Int) * 8))
                  (xjcIn fi fb) (Jit.jexec (Jit.emit 0 1 0x8b 6 true 3 (((fi.fc.nlocals + (d - 2) : Nat) : Int) * 8)) (xjcIn fi fb) st).2).2).2).2).2).2).2
          (d - 3) (s.stype.getD (d - 1) 0)
      else
        Jit.xjo5aSst (Jit.jexec (Jit.emit 0 1 0x89 0 true 3 (((fi.fc.nlocals + (d - 3) : Nat) : Int) * 8)) (xjcIn fi fb)
          (Jit.jexec (Jit.CALL_M 13 32) (xjcIn fi fb)
            (Jit.jexec (Jit.emit 0 1 0x8b 2 true 3 (((fi.fc.nlocals + (d - 1) : Nat) : Int) * 8))
              (xjcIn fi fb) (Jit.jexec (Jit.emit 0 1 0x8b 6 true 3 (((fi.fc.nlocals + (d - 2) : Nat) : Int) * 8)) (xjcIn fi fb) st).2).2).2).2
          (d - 3) (s.stype.getD (d - 1) 0)) := by
  have hT2 : (Jit.jexec (Jit.emit 0 1 0x8b 6 true 3 (((fi.fc.nlocals + (d - 2) : Nat) : Int) * 8))
      (xjcIn fi fb) st).2.stype = s.stype := by simp only [Jit.jexec_emit]; exact hT
  have hB2 : (Jit.jexec (Jit.emit 0 1 0x8b 6 true 3 (((fi.fc.nlocals + (d - 2) : Nat) : Int) * 8))
      (xjcIn fi fb) st).2.buf.length ≤ st.buf.length + 10 := by
    have := xp_emitB_len 0 1 0x8b 6 true 3 (((fi.fc.nlocals + (d - 2) : Nat) : Int) * 8)
    simp only [Jit.jexec_emit, List.length_append]; omega
  unfold xjoGoal8
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave #Hc := (rtCtx_text.trans xjo5a_l40_code) $$ HR
  ihave #Hnl := xjo5_nlocals $$ Hfn
  ihave ⟨Hp, Hx8, Hs16, Hs, Kfr⟩ := xjo5u_fr8_open 33 (by decide) $$ Hfr
  rw [show BitVec.ofNat 64 (8 * 33) = 264#64 from rfl]
  have L2 := xjo5_lay (S := S) 33 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L2
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L2 $$ Hs
  rw [show S - 40#64 + 8#64 = S - 32#64 by bv_omega, show S - 40#64 + 16#64 = S - 24#64 by bv_omega]
  generalize hG3 : g .GPR = G3 at *
  -- mov 0x70(%rsp),%rax; mov 0x18(%rsp),%ecx
  xstep Hc with Hp (v := p)
  all_goals try (rw [h4, show S - 16#64 + 112#64 = S + 96#64 by bv_omega])
  all_goals try pside
  xstep Hc with Hx8 (v := BitVec.ofNat 32 (d - 2))
  all_goals try (rw [h4, show S - 16#64 + 24#64 = S + 8#64 by bv_omega])
  all_goals try pside
  -- xor %esi,%esi; mov $1,%r9d; mov $6,%r8d; mov $1,%edx
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  -- add 0x14(%rax),%ecx
  have a0' : (f .GPR)[0]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have c1 : gpr32 f 1 = BitVec.ofNat 32 (d - 2) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals (apply BitVec.eq_of_toNat_eq; simp)
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try rw [a0']
  all_goals try pside
  have c1' : gpr32 f 1 = BitVec.ofNat 32 (fi.fc.nlocals + (d - 2)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, c1]
    all_goals (apply BitVec.eq_of_toNat_eq; simp <;> omega)
  -- mov %ecx,%eax; mov $0x8b,%ecx; shl $3,%eax
  xstep Hc
  xstep Hc
  have c0 : gpr32 f 0 = BitVec.ofNat 32 (fi.fc.nlocals + (d - 2)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, c1']
    all_goals (apply BitVec.eq_of_toNat_eq; simp <;> omega)
  xstep Hc
  have hrax2 : (f .GPR)[0]! = BitVec.ofNat 64 ((fi.fc.nlocals + (d - 2)) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, c0]
    exact xjo14_shl3 _ (by omega)
  have v4 : (f .GPR)[4]! = S - 16#64 := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have v6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals first | rfl | (apply BitVec.eq_of_toNat_eq; simp)
  have v2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have v1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x8b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have v8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 6 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have v9 : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have v5 : (f .GPR)[5]! = BitVec.ofNat 64 (d - 1) := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h5]
  have v15 : (f .GPR)[15]! = BitVec.ofNat 64 (d - 3) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h15]
  have v14 : (f .GPR)[14]! = p := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h14]
  have v13 : (f .GPR)[13]! = BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h13]
  have v3 : (f .GPR)[3]! = BitVec.ofNat 64 (pc + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  have v12 : (f .GPR)[12]! = BitVec.ofNat 64 (pc + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h12]
  clear hgpr
  generalize hF2 : f .GPR = F2 at *
  -- push %rax; push $3; lea 0x80(%rsp),%rdi; call emit
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + (d - 2)) * 8)))
  all_goals try (rw [v4, show S - 16#64 - 8 = S - 24#64 by bv_omega]; (try rw [hrax2]); mside)
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [v4, show S - 16#64 - 8 - 8 = S - 32#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40c2fa#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra3)
  all_goals try (rw [v4, show S - 16#64 - 8 - 8 - 8 = S - 40#64 by bv_omega]; subst hra3; mside)
  have h4c : (f .GPR)[4]! = S - 40#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, v4]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, v4]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, v6]
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, v2]
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x8b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, v1]
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 6 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, v8]
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, v9]
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = F2[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hvd : (BitVec.ofNat 64 ((fi.fc.nlocals + (d - 2)) * 8)).setWidth 32 =
      BitVec.ofInt 32 (((fi.fc.nlocals + (d - 2) : Nat) : Int) * 8) := by
    rw [show (((fi.fc.nlocals + (d - 2) : Nat) : Int) * 8) = (((fi.fc.nlocals + (d - 2)) * 8 : Nat) : Int) by
      omega]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := st)
    (ra := ra3) (va := 3#64) (vd := BitVec.ofNat 64 ((fi.fc.nlocals + (d - 2)) * 8)) (rm := 3)
    (disp := (((fi.fc.nlocals + (d - 2) : Nat) : Int) * 8))
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
  rw [h4c, show S - 40#64 - 224#64 = S - 264#64 by bv_omega, show S - 40#64 + 8#64 = S - 32#64 by bv_omega,
    show S - 40#64 + 16#64 = S - 24#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ Hs31 Hos Hst
  subst hra3
  have hk4' : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = F2[i]! := fun i hi => (hk4 i hi).trans (hk1 i hi)
  have h4'' : (f4 .GPR)[4]! = S - 32#64 := by rw [h44]; bv_omega
  have w5 : (f4 .GPR)[5]! = BitVec.ofNat 64 (d - 1) := by rw [hk4' 5 (by simp [calleeSaved]), v5]
  have w15 : (f4 .GPR)[15]! = BitVec.ofNat 64 (d - 3) := by rw [hk4' 15 (by simp [calleeSaved]), v15]
  have w14 : (f4 .GPR)[14]! = p := by rw [hk4' 14 (by simp [calleeSaved]), v14]
  have w13 : (f4 .GPR)[13]! = BitVec.ofNat 64 pc := by rw [hk4' 13 (by simp [calleeSaved]), v13]
  have w3 : (f4 .GPR)[3]! = BitVec.ofNat 64 (pc + 1) := by rw [hk4' 3 (by simp [calleeSaved]), v3]
  have w12 : (f4 .GPR)[12]! = BitVec.ofNat 64 (pc + 1) := by rw [hk4' 12 (by simp [calleeSaved]), v12]
  clear hk4 hk1 hk4' h6c h7c h4c h2c h1c h8c h9c hcfg hrip h44 M
  have U5 := xjo5_unlay (S := S) 33 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U5
  ihave Hs := U5 $$ [Hs0 Hs31 Hz]
  · iframe
  ihave Hfr := Kfr $$ Hp Hx8 Hs16 Hs
  have T := xjo5x_C (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fi := fi) (fb := fb)
    (pc := pc) (d := d) (s := s) (S := S) (p := p) hS hsl hcfg4 hrip4 h4'' w5 w15 w14 w13 w3 w12
    hd3 hdm hms hnl hn hfb hlen hT2 hsty (by omega)
  unfold xjoGoal8 at T
  iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K

end

end SafeJIT.X86.Sep
