import SafeJITX86.Jit.XJcIterOpArr5V
import SafeJITX86.Jit.XJcIterOpArr5W
import SafeJITX86.Jit.XJcIterOpUn
import SafeJITX86.Jit.XJcIterOpCase

/-! # `xji_case` for `SET_ELEM` (40), from `0x40f7fa` (after the second `loadStack`): the third
`loadStack` (`RDX`), the strategy test, then the array branch (`xjo5a_a40`) or the helper call
(`xjo5a_g40`). -/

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
theorem xjo5x_C {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc d : Nat} {s st : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x40f7fa#64) (h4 : (g .GPR)[4]! = S - 32#64)
    (h5 : (g .GPR)[5]! = BitVec.ofNat 64 (d - 1)) (h15 : (g .GPR)[15]! = BitVec.ofNat 64 (d - 3))
    (h14 : (g .GPR)[14]! = p) (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc)
    (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1)) (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + 1))
    (hd3 : 3 ≤ d) (hdm : d ≤ fi.fc.maxStack) (hms : fi.fc.maxStack ≤ 30001) (hnl : fi.fc.nlocals ≤ 65535)
    (hn : pc < fi.fc.len) (hfb : fb.length = fi.fc.len) (hlen : fi.fc.len ≤ 65535)
    (hT : st.stype = s.stype) (hsty : s.stype.length = fi.fc.maxStack) (hB : st.buf.length < 2 ^ 27 + 32) :
    ⊢ xjoGoal8 E Φ fr g os pm S p pmp fi fb pc 40 (BitVec.ofNat 32 (d - 2)) st
      (0, if Jit.strategy (xjcIn fi fb) pc = 4 then
        Jit.xjo5aSst (Jit.jexec (Jit.emit 0 1 0x89 2 true 3 (((fi.fc.nlocals + (d - 3) : Nat) : Int) * 8)) (xjcIn fi fb)
          (Jit.jexec (Jit.emit 0 1 0x89 2 true 11 0) (xjcIn fi fb) (Jit.jexec Jit.elemAddr (xjcIn fi fb)
            (Jit.jexec (Jit.guardInt 6 ((d - 2 : Nat) : Int)) (xjcIn fi fb)
              (Jit.jexec (Jit.guardArray 7 ((d - 3 : Nat) : Int)) (xjcIn fi fb)
                (Jit.jexec (Jit.emit 0 1 0x8b 2 true 3 (((fi.fc.nlocals + (d - 1) : Nat) : Int) * 8))
                  (xjcIn fi fb) st).2).2).2).2).2).2
          (d - 3) (s.stype.getD (d - 1) 0)
      else
        Jit.xjo5aSst (Jit.jexec (Jit.emit 0 1 0x89 0 true 3 (((fi.fc.nlocals + (d - 3) : Nat) : Int) * 8)) (xjcIn fi fb)
          (Jit.jexec (Jit.CALL_M 13 32) (xjcIn fi fb)
            (Jit.jexec (Jit.emit 0 1 0x8b 2 true 3 (((fi.fc.nlocals + (d - 1) : Nat) : Int) * 8))
              (xjcIn fi fb) st).2).2).2
          (d - 3) (s.stype.getD (d - 1) 0)) := by
  have hT3 : (Jit.jexec (Jit.emit 0 1 0x8b 2 true 3 (((fi.fc.nlocals + (d - 1) : Nat) : Int) * 8))
      (xjcIn fi fb) st).2.stype = s.stype := by simp only [Jit.jexec_emit]; exact hT
  have hB3 : (Jit.jexec (Jit.emit 0 1 0x8b 2 true 3 (((fi.fc.nlocals + (d - 1) : Nat) : Int) * 8))
      (xjcIn fi fb) st).2.buf.length ≤ st.buf.length + 10 := by
    have := xp_emitB_len 0 1 0x8b 2 true 3 (((fi.fc.nlocals + (d - 1) : Nat) : Int) * 8)
    simp only [Jit.jexec_emit, List.length_append]; omega
  unfold xjoGoal8
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave #Hc := (rtCtx_text.trans xjo5a_l40_code) $$ HR
  ihave ⟨#Hcp, #Hfp, #Hcode⟩ := xjo14_fn_cf $$ Hfn
  ihave #Hnl := xjo5_nlocals $$ Hfn
  ihave ⟨Hp, Hx8, Hs16, Hs, Kfr⟩ := xjo5u_fr8_open 33 (by decide) $$ Hfr
  rw [show BitVec.ofNat 64 (8 * 33) = 264#64 from rfl]
  have L := xjo5_lay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega]
  unfold xjcPc
  icases Hpc with ⟨Hpc, Hpa⟩
  rw [ptsN_eq_bytes 4 S]
  generalize hG : g .GPR = G0 at *
  -- add $0x20,%rsp
  xstep Hc
  have x4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
  have x5 : (f .GPR)[5]! = BitVec.ofNat 64 (d - 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h5]
  have x15 : (f .GPR)[15]! = BitVec.ofNat 64 (d - 3) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h15]
  have x14 : (f .GPR)[14]! = p := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h14]
  have x13 : (f .GPR)[13]! = BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h13]
  have x3 : (f .GPR)[3]! = BitVec.ofNat 64 (pc + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  have x12 : (f .GPR)[12]! = BitVec.ofNat 64 (pc + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h12]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  -- mov 0x60(%rsp),%rax; xor %esi,%esi; mov $1,%r9d; mov $2,%r8d; mov $1,%edx
  xstep Hc with Hp (v := p)
  all_goals try rw [x4]
  all_goals try pside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  -- mov 0x14(%rax),%ecx; add %ebp,%ecx
  have a0 : (f .GPR)[0]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try rw [a0]
  all_goals try pside
  have c1 : gpr32 f 1 = BitVec.ofNat 32 fi.fc.nlocals := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals (apply BitVec.eq_of_toNat_eq; simp)
  have c5 : gpr32 f 5 = BitVec.ofNat 32 (d - 1) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, x5]
    all_goals (apply BitVec.eq_of_toNat_eq; simp <;> omega)
  xstep Hc
  have c1' : gpr32 f 1 = BitVec.ofNat 32 (fi.fc.nlocals + (d - 1)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, c1, c5]
    all_goals (apply BitVec.eq_of_toNat_eq; simp <;> omega)
  have c5' : gpr32 f 5 = BitVec.ofNat 32 (d - 1) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, x5]
    all_goals (apply BitVec.eq_of_toNat_eq; simp <;> omega)
  -- movslq %ebp,%rbp
  xstep Hc
  rw [c5', xjo14_sx _ (by omega)] at hgpr
  -- mov %ecx,%eax; mov $0x8b,%ecx; shl $3,%eax
  have c1'' : gpr32 f 1 = BitVec.ofNat 32 (fi.fc.nlocals + (d - 1)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, c1, c5]
    all_goals (apply BitVec.eq_of_toNat_eq; simp <;> omega)
  xstep Hc
  xstep Hc
  have c0 : gpr32 f 0 = BitVec.ofNat 32 (fi.fc.nlocals + (d - 1)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, c1'']
    all_goals (apply BitVec.eq_of_toNat_eq; simp <;> omega)
  xstep Hc
  have hrax : (f .GPR)[0]! = BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, c0]
    exact xjo14_shl3 _ (by omega)
  have v4 : (f .GPR)[4]! = S := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, x4]
  have v6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals first | rfl | (apply BitVec.eq_of_toNat_eq; simp)
  have v2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have v1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x8b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have v8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 2 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have v9 : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have v5 : (f .GPR)[5]! = BitVec.ofNat 64 (d - 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have v15 : (f .GPR)[15]! = BitVec.ofNat 64 (d - 3) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, x15]
  have v14 : (f .GPR)[14]! = p := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, x14]
  have v13 : (f .GPR)[13]! = BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, x13]
  have v3 : (f .GPR)[3]! = BitVec.ofNat 64 (pc + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, x3]
  have v12 : (f .GPR)[12]! = BitVec.ofNat 64 (pc + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, x12]
  clear hgpr
  generalize hF : f .GPR = F1 at *
  -- push %rax; push $3; lea 0x70(%rsp),%rdi; call emit
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8)))
  all_goals try (rw [v4]; (try rw [hrax]); mside)
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [v4, show S - 8 - 8 = S - 16#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40f835#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra2)
  all_goals try (rw [v4, show S - 8 - 8 - 8 = S - 24#64 by bv_omega]; subst hra2; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, v4]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, v4]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, v6]
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, v2]
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x8b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, v1]
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 2 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, v8]
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, v9]
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = F1[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hvd : (BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8)).setWidth 32 =
      BitVec.ofInt 32 (((fi.fc.nlocals + (d - 1) : Nat) : Int) * 8) := by
    rw [show (((fi.fc.nlocals + (d - 1) : Nat) : Int) * 8) = (((fi.fc.nlocals + (d - 1)) * 8 : Nat) : Int) by
      omega]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := st)
    (ra := ra2) (va := 3#64) (vd := BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8)) (rm := 3)
    (disp := (((fi.fc.nlocals + (d - 1) : Nat) : Int) * 8))
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega, show S - 24#64 + 8#64 = S - 16#64 by bv_omega,
    show S - 24#64 + 16#64 = S - 8#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs31 Hos Hst
  subst hra2
  have hk3' : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = F1[i]! := fun i hi => (hk3 i hi).trans (hk1 i hi)
  have h4' : (f3 .GPR)[4]! = S - 16#64 := by rw [h43]; bv_omega
  have u5 : (f3 .GPR)[5]! = BitVec.ofNat 64 (d - 1) := by rw [hk3' 5 (by simp [calleeSaved]), v5]
  have u15 : (f3 .GPR)[15]! = BitVec.ofNat 64 (d - 3) := by rw [hk3' 15 (by simp [calleeSaved]), v15]
  have u14 : (f3 .GPR)[14]! = p := by rw [hk3' 14 (by simp [calleeSaved]), v14]
  have u13 : (f3 .GPR)[13]! = BitVec.ofNat 64 pc := by rw [hk3' 13 (by simp [calleeSaved]), v13]
  have u3 : (f3 .GPR)[3]! = BitVec.ofNat 64 (pc + 1) := by rw [hk3' 3 (by simp [calleeSaved]), v3]
  have u12 : (f3 .GPR)[12]! = BitVec.ofNat 64 (pc + 1) := by rw [hk3' 12 (by simp [calleeSaved]), v12]
  clear hk3 hk1 hk3' h6c h7c h4c h2c h1c h8c h9c hcfg hrip h43 M
  generalize (Jit.jexec (Jit.emit 0 1 0x8b 2 true 3 (((fi.fc.nlocals + (d - 1) : Nat) : Int) * 8))
    (xjcIn fi fb) st).2 = st3 at *
  have U := xjo5_unlay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  have L2 := xjo5_lay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L2
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L2 $$ Hs
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega]
  have hk : d - 1 < st3.stype.length := by rw [hT3, hsty]; omega
  have hte : st3.stype.getD (d - 1) 0 = s.stype.getD (d - 1) 0 := by rw [hT3]
  -- mov 0x1b0(%rsp),%rax; mov 0x10(%rsp),%edx; movzbl (%rax,%rbp,1),%ebp
  ihave ⟨%ps, %hTb, Pps, Bk, Kst⟩ := xjo14_sty (pmp := pmp) (k := d - 1) hk $$ Hst
  rw [hte] at hTb
  rw [show S + 0x60#64 + 320#64 = S + 0x1a0#64 by bv_omega]
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc with Pps (v := ps)
  all_goals try (rw [h4', show S - 16#64 + 432#64 = S + 0x1a0#64 by bv_omega])
  all_goals try mside
  all_goals try pside
  xstep Hc with Hpc (v := BitVec.ofNat 32 pc)
  all_goals try (rw [h4', show S - 16#64 + 16#64 = S by bv_omega])
  all_goals try pside
  xstep Hc with Bk (v := (BitVec.ofNat 8 (st3.stype.getD (d - 1) 0) : BitVec (8 * 1)))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, u5])
  all_goals try mside
  all_goals try pside
  ihave Hst := Kst $$ Pps Bk
  -- mov 0x70(%rsp),%rax; mov 0x50(%rax),%rsi; mov 0x20(%rax),%rdi; call strategy
  xstep Hc with Hp (v := p)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4'])
  all_goals try (rw [h4', show S - 16#64 + 112#64 = S + 0x60#64 by bv_omega])
  all_goals try (rw [show S - 16#64 + 112#64 = S + 0x60#64 by bv_omega])
  all_goals try pside
  rw [ptsN_eq_bytes 8 (p + 80#64) fi.fbP, ptsN_eq_bytes 8 (p + 32#64) fi.codeP]
  xstep Hc with Hfp (v := fi.fbP)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try pside
  xstep Hc with Hcp (v := fi.codeP)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try pside
  have y5 : (f .GPR)[5]! = BitVec.ofNat 64 (s.stype.getD (d - 1) 0) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals (try rw [hte])
    all_goals first | rfl | bv_omega | (apply BitVec.eq_of_toNat_eq; simp; omega)
  have y4 : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']
  have y15 : (f .GPR)[15]! = BitVec.ofNat 64 (d - 3) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, u15]
  have y14 : (f .GPR)[14]! = p := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, u14]
  have y13 : (f .GPR)[13]! = BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, u13]
  have y3 : (f .GPR)[3]! = BitVec.ofNat 64 (pc + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, u3]
  have y12 : (f .GPR)[12]! = BitVec.ofNat 64 (pc + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, u12]
  have y7 : (f .GPR)[7]! = fi.codeP := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have y6 : (f .GPR)[6]! = fi.fbP := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have y2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals (apply BitVec.eq_of_toNat_eq; simp)
  clear hgpr
  have hs8 : (f .GPR)[4]! - 8 = S - 24#64 := by rw [y4]; bv_omega
  generalize hG4 : f .GPR = G4 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f857#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = fi.codeP := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, y7]
  have h6c : (f .GPR)[6]! = fi.fbP := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, y6]
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, y2]
  have hG4k : ∀ k, k ≠ 4 → (f .GPR)[k]! = G4[k]! := by
    intro k a; rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm a)]
  have M := xh_strategy_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (dqc := .discard) (dqf := .own 1) (i := xjcIn fi fb) (pc := pc)
    hcfg hrip rfl (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h2c
    hn (by show pc < fb.length; omega) (by omega)
  rw [h4c, h7c, h6c] at M
  simp only [show (xjcIn fi fb).fc = fi.fc from rfl, show (xjcIn fi fb).fb = fb from rfl] at M
  iapply M $$ HR HΦ Hcode Hfb Ha
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%⟨hst0, hpres⟩, -, Hfb⟩ Ha
  subst hra1
  ihave Ha := xji_slot $$ Ha
  ihave ⟨%wa, Ha⟩ := xjo5_cell $$ Ha
  have q4 : (f2 .GPR)[4]! = S - 16#64 := by rw [h42]; bv_omega
  have hP : ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 4 → k ≠ 7 → (f2 .GPR)[k]! = G4[k]! := by
    intro k a b c d' e; rw [hpres k a b c d' e, hG4k k d']
  have p5 : (f2 .GPR)[5]! = BitVec.ofNat 64 (s.stype.getD (d - 1) 0) := by
    rw [hP 5 (by decide) (by decide) (by decide) (by decide) (by decide), y5]
  have p15 : (f2 .GPR)[15]! = BitVec.ofNat 64 (d - 3) := by
    rw [hP 15 (by decide) (by decide) (by decide) (by decide) (by decide), y15]
  have p14 : (f2 .GPR)[14]! = p := by
    rw [hP 14 (by decide) (by decide) (by decide) (by decide) (by decide), y14]
  have p13 : (f2 .GPR)[13]! = BitVec.ofNat 64 pc := by
    rw [hP 13 (by decide) (by decide) (by decide) (by decide) (by decide), y13]
  have p3 : (f2 .GPR)[3]! = BitVec.ofNat 64 (pc + 1) := by
    rw [hP 3 (by decide) (by decide) (by decide) (by decide) (by decide), y3]
  have p12 : (f2 .GPR)[12]! = BitVec.ofNat 64 (pc + 1) := by
    rw [hP 12 (by decide) (by decide) (by decide) (by decide) (by decide), y12]
  clear hP M hk2 hpres hG4k
  generalize hG5 : f2 .GPR = G5 at *
  -- pop %r8; pop %r9
  xstep Hc with Hb (v := wb)
  all_goals try (rw [q4])
  all_goals try pside
  xstep Hc with Hcc (v := wc)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, q4])
  all_goals try (rw [q4])
  all_goals try (rw [show S - 16#64 + 8 = S - 8#64 by bv_omega])
  all_goals try pside
  -- mov %eax,%edx; movslq %r15d,%rax
  have g0 : gpr32 f 0 = BitVec.ofNat 32 (Jit.strategy (xjcIn fi fb) pc) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hst0
  xstep Hc
  have g15 : gpr32 f 15 = BitVec.ofNat 32 (d - 3) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, p15]
    all_goals (apply BitVec.eq_of_toNat_eq; simp <;> omega)
  xstep Hc
  rw [g15, xjo14_sx _ (by omega)] at hgpr
  ihave Hs := xjo14_relay $$ [Hs0 Hs28 Ha Hb Hcc Hz]
  · iframe
  ihave Hfr := Kfr $$ Hp Hx8 Hs16 Hs
  rw [← xjo14_pc_eq]
  ihave Hpc := xjo14_pc_mk $$ [Hpc Hpa]
  · iframe
  have hslt := Jit.xjo14_strat_lt (xjcIn fi fb) pc
  have g2 : gpr32 f 2 = BitVec.ofNat 32 (Jit.strategy (xjcIn fi fb) pc) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [g0]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have t4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, q4]
    all_goals bv_omega
  have t0 : (f .GPR)[0]! = BitVec.ofNat 64 (d - 3) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have t5 : (f .GPR)[5]! = BitVec.ofNat 64 (s.stype.getD (d - 1) 0) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, p5]
  have t15 : (f .GPR)[15]! = BitVec.ofNat 64 (d - 3) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, p15]
  have t14 : (f .GPR)[14]! = p := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, p14]
  have t13 : (f .GPR)[13]! = BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, p13]
  have t3 : (f .GPR)[3]! = BitVec.ofNat 64 (pc + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, p3]
  have t12 : (f .GPR)[12]! = BitVec.ofNat 64 (pc + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, p12]
  clear hgpr
  generalize hG6 : f .GPR = G6 at *
  -- cmp $4,%edx; je
  xstep Hc
  rw [g2, xjo14_cmpz _ _ (by omega) (by omega)] at hzf
  xstep Hc
  have hkn : fi.fc.nlocals + (d - 3) < 2 ^ 20 := by omega
  have hks : d - 3 < st3.stype.length := by rw [hT3, hsty]; omega
  have hks2 : d - 2 < st3.stype.length := by rw [hT3, hsty]; omega
  by_cases hq : Jit.strategy (xjcIn fi fb) pc = 4
  · simp only [hq, _root_.decide_true, ↓reduceIte] at hrip
    rw [if_pos hq]
    have T := xjo5a_a40 (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fi := fi)
      (fb := fb) (pc := pc) (k := d - 3) (k2 := d - 2) (t := s.stype.getD (d - 1) 0) (s := st3)
      (S := S) (p := p) hS hsl hcfg hrip
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t4])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t14])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t13])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t3])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t12])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t0])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t15])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t5])
      hTb hks hks2 hkn (by omega)
    unfold xjoGoal8 at T
    iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K
  · simp only [hq, _root_.decide_false, Bool.false_eq_true, ↓reduceIte] at hrip
    rw [if_neg hq]
    ihave Hfr := xjo14_fr8_close $$ Hfr
    have T := xjo5a_g40 (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fi := fi)
      (fb := fb) (pc := pc) (k := d - 3) (t := s.stype.getD (d - 1) 0) (s := st3) (S := S) (p := p)
      hS hsl hcfg hrip
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t4])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t14])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t13])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t3])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t12])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t0])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t15])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t5])
      hTb hks hkn (by omega)
    unfold xjoGoal at T
    iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K

end

end SafeJIT.X86.Sep
