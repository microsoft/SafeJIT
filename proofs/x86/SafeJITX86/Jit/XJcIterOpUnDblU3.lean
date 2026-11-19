import SafeJITX86.Jit.XJcIterOpUnDblA1
import SafeJITX86.Jit.XJcIterOpUnDblU2
import SafeJITX86.Jit.Xh14LdG3

/-! # `xji_case`, unary operators with double feedback, `TONUM`: `deopt_if(j, CC_A)` (`0x40d205`) and the
jump to the loop's tail (`0x40c0df`) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Jit

theorem xjo15_de_ok (c : Nat) (i : JIn) (s : JS) (h : s.guards.length ≠ 64) :
    (jexec (deoptIf (some c)) i s).2 = { s with
      buf := s.buf ++ branchFwdB (some c)
      guards := s.guards ++ [s.buf.length + 2]
      nguardsTotal := s.nguardsTotal + 1 } := by
  simp [deoptIf, jexec_bind, h, jexec_branchFwdB, SafeJIT.X86.Sep.xld_jexec_modify]
  simp [branchFwdB, le32]

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `0x40d205`: a free guard slot; `deopt_if(j, CC_A)` and on to the loop's tail (`0x40c0df`). -/
theorem xjo15_tD {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc op : Nat} {v : BitVec 32} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x40d205#64) (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op))
    (h5 : (g .GPR)[5]! = BitVec.ofNat 64 s.guards.length)
    (hl : s.buf.length + 80 < 2 ^ 29) (hn : s.guards.length < 64) :
    ⊢ xjoGoal8 E Φ fr g os pm S p pmp fi fb pc op v s
      (0, (Jit.jexec (Jit.deoptIf (some 7)) (xjcIn fi fb) s).2) := by
  rw [Jit.xjo15_de_ok 7 _ _ (by omega)]
  unfold xjoGoal8
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb HS K
  ihave #Hc := (rtCtx_text.trans xjo15_tn_code) $$ HR
  ihave #Hn := (rtCtx_text.trans xjo15_ng_code) $$ HR
  ihave ⟨Hp, H8, Hs, Kfr⟩ := xjo14_fr8_open 33 (by decide) $$ Hfr
  rw [show BitVec.ofNat 64 (8 * 33) = 264#64 from rfl]
  ihave ⟨Hs32, ⟨%w0, H0⟩⟩ := x14_top 32 (a := S - 264#64) (b := S - 8#64) (by bv_omega) $$ Hs
  ihave ⟨HB, HGd, HF, Hback⟩ := xld_xjGF $$ HS
  unfold xjGuards
  icases HGd with ⟨%vs, %⟨hg1, hg2, hg3⟩, Gv, Gn, Gt⟩
  rw [ptsN_eq_bytes 4 (S + 96#64 + 312#64) (BitVec.ofNat 32 s.guards.length)]
  generalize hG : g .GPR = G0 at *
  have g5 : gpr32 g 5 = BitVec.ofNat 32 s.guards.length := by
    simp only [gpr32]; rw [hG, h5]; apply BitVec.eq_of_toNat_eq; simp
  have hz : (BitVec.ofNat 32 s.guards.length - 64#32 == 0) = false := by
    simp only [beq_eq_false_iff_ne]; intro h
    have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
  xstep Hc
  rw [g5, hz] at hzf
  xstep Hc
  rw [if_neg (by decide)] at hrip
  xstep Hc
  xstep Hc
  xstep Hc
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 (s.guards.length + 1) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h5]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Gn writes (bytesOf 4 (BitVec.ofNat 32 (s.guards.length + 1)))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (rw [show S + 408#64 = S + 96#64 + 312#64 by bv_omega])
  all_goals try (rw [hx0])
  all_goals try pside
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d227#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h4])
  all_goals try (subst hra1; mside)
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, e1, vector_set!_getElem!_ne, h4]; rfl
  have h7c : (f .GPR)[7]! = S + 96#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 7 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : xpK G0 f := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := x14_bf (E := E) (Φ := Φ) (V := G0) (os := os) (pm := pm) (a := S - 264#64) (n := 32)
    (s := S) (ra := ra1) (j := S + 96#64) (bs := s.buf) (cc := some 7) hcfg hrip h4c hk1
    (by bv_omega) (by omega) (by omega) hS (by omega) h7c h6c (by intro c hc; cases hc; decide) (by omega)
  iapply M $$ HR HΦ Hs32 H0 Hos HB
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, h02⟩ Hs Hos HB
  subst hra1
  clear M hcfg hrip
  have q5 : (f2 .GPR)[5]! = BitVec.ofNat 64 s.guards.length := by rw [hk2 5 (by decide), h5]
  generalize hG2 : f2 .GPR = G2 at *
  have hbl : (s.buf ++ Jit.branchFwdB (some 7)).length - 4 = s.buf.length + 2 := by
    simp [Jit.branchFwdB, Jit.le32]
  rw [hbl] at h02
  rw [ptsN_eq_bytes 4 (S + 96#64 + 316#64) (BitVec.ofNat 32 s.nguardsTotal)]
  xstep Hc with Gt writes (bytesOf 4 (BitVec.ofNat 32 s.nguardsTotal + 1#32)) (v := BitVec.ofNat 32 s.nguardsTotal)
  all_goals try (rw [h42, show S + 412#64 = S + 96#64 + 316#64 by bv_omega])
  all_goals try pside
  all_goals try (exact hdat.load4 hfit)
  ihave ⟨Wn, Kw⟩ := xld_word_at _ s.guards.length (S + 96#64 + 56#64) (by omega) $$ Gv
  have hadr : G2[4]! + G2[5]! <<< 2#2 + 152#64 = S + 96#64 + 56#64 + BitVec.ofNat 64 (4 * s.guards.length) := by
    rw [h42, q5]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  have hx0' : gpr32 f 0 = BitVec.ofNat 32 (s.buf.length + 2) := by
    simp only [gpr32, hgpr]; exact h02
  xstep Hc with Wn writes (bytesOf 4 (BitVec.ofNat 32 (s.buf.length + 2)))
  all_goals try (first | rw [hadr] | rw [hgpr, hadr])
  all_goals try (rw [hx0'])
  all_goals try pside
  xstep Hc
  have e3 := hgpr
  xstep Hn with Gn (v := BitVec.ofNat 32 (s.guards.length + 1))
  all_goals try (rw [h42, show S + 408#64 = S + 96#64 + 312#64 by bv_omega])
  all_goals try pside
  all_goals try (exact hdat.load4 hfit)
  xstep Hn
  rw [show BitVec.ofNat 32 s.nguardsTotal + 1#32 = BitVec.ofNat 32 (s.nguardsTotal + 1) by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  ihave Gt := ptsN_of_bytes $$ Gt
  ihave Gn := ptsN_of_bytes $$ Gn
  ihave Gv := Kw $$ %(BitVec.ofNat 32 (s.buf.length + 2)) Wn
  ihave HS := Hback $$ %(s.buf ++ Jit.branchFwdB (some 7)) %(s.guards ++ [s.buf.length + 2])
    %(s.nguardsTotal + 1) %s.failed HB [Gv Gn Gt] HF
  · iexists vs.set s.guards.length (BitVec.ofNat 32 (s.buf.length + 2))
    simp only [List.length_append, List.length_singleton]
    iframe
    ipureintro
    refine ⟨by omega, by simp [hg2], ?_⟩
    rw [xld_take_set _ _ _ (by omega), hg3]; simp
  ihave Hfr := Kfr $$ Hp H8 Hs
  ihave Hfr := xjo14_fr8_close $$ Hfr
  have rk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have : i ≠ 0 := by simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; rw [← hG2]; exact hk2 i hi
  have r4' : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h42]
  have hx9' : gpr32 f 0 = BitVec.ofNat 32 (s.guards ++ [s.buf.length + 2]).length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  iapply K $$ %f %⟨hcfg, r4', (rk 14 (by simp [calleeSaved])).trans h14,
    (rk 13 (by simp [calleeSaved])).trans h13, (rk 3 (by simp [calleeSaved])).trans h3,
    (by rw [rk 12 (by simp [calleeSaved]), h12]; simp), .inr (.inl ⟨hrip, hx9'⟩)⟩ Hpc Hfr Hos Hfb HS


end

end SafeJIT.X86.Sep
