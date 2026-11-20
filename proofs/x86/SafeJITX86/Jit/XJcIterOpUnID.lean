import SafeJITX86.Jit.XJcIterOpUnIC
import SafeJITX86.Jit.Xh14LdG3

/-! # `xji_case`, unary operators with int feedback: `deopt_if(j, CC_O)` before the shared tail

`0x4111a2` (a free guard slot) and `0x41126d` (the guard table is full). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Jit

theorem xjo14_de_ok (c : Nat) (i : JIn) (s : JS) (h : s.guards.length ≠ 64) :
    (jexec (deoptIf (some c)) i s).2 = { s with
      buf := s.buf ++ branchFwdB (some c)
      guards := s.guards ++ [s.buf.length + 2]
      nguardsTotal := s.nguardsTotal + 1 } := by
  simp [deoptIf, jexec_bind, h, jexec_branchFwdB, SafeJIT.X86.Sep.xld_jexec_modify]
  simp [branchFwdB, le32]

theorem xjo14_de_fail (c : Nat) (i : JIn) (s : JS) (h : s.guards.length = 64) :
    (jexec (deoptIf (some c)) i s).2 = { s with failed := true } := by
  simp [deoptIf, jexec_bind, h, fail, SafeJIT.X86.Sep.xld_jexec_modify]

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.box_int_spec.Stmt]

set_option maxHeartbeats 4000000 in
/-- `0x41126d`: the guard table is full; `j->failed = 1` and on to the shared tail. -/
theorem xjo14_ui_dF {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc op k : Nat} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x41126d#64) (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op))
    (h5 : (g .GPR)[5]! = BitVec.ofNat 64 k) (hk : k < s.stype.length) (hkn : fi.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 64 < 2 ^ 29) (hn : s.guards.length = 64) :
    ⊢ xjoGoal8 E Φ fr g os pm S p pmp fi fb pc op (BitVec.ofNat 32 k) s
      (0, (Jit.jexec (Jit.deoptIf (some 0) >>= fun _ => Jit.boxInt Jit.RAX >>= fun _ =>
        Jit.storeStack Jit.RAX (k : Int) Jit.AT_INT) (xjcIn fi fb) s).2) := by
  rw [Jit.jexec_bind, Jit.xjo14_de_fail 0 _ _ hn]
  unfold xjoGoal8
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb HS K
  ihave #Hc := (rtCtx_text.trans xjo14_uit_code) $$ HR
  ihave ⟨HB, HGd, HF, Hback⟩ := xld_xjGF $$ HS
  generalize hG : g .GPR = G0 at *
  unfold xjFailed
  rw [ptsN_eq_bytes 1 (S + 96#64 + 344#64)]
  xstep Hc with HF writes (bytesOf 1 (1 : BitVec (8 * 1)))
  all_goals try (rw [h4, show S + 440#64 = S + 96#64 + 344#64 by bv_omega])
  all_goals try mside
  all_goals try pside
  xstep Hc
  ihave HF := ptsN_of_bytes $$ HF
  ihave HS := Hback $$ %s.buf %s.guards %s.nguardsTotal %true HB HGd [HF]
  · rw [if_pos rfl]; iexact HF
  have T := xjo14_ui_T (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fb := fb) (op := op)
    (S := S) (p := p) (pc := pc) (k := k) (fi := fi)
    (s := { s with failed := true }) hS hsl hcfg hrip
    (by rw [hgpr]; exact h4) (by rw [hgpr]; exact h14) (by rw [hgpr]; exact h13) (by rw [hgpr]; exact h3)
    (by rw [hgpr]; exact h12) (by rw [hgpr]; exact h5) hk hkn hl
  unfold xjoGoal8 at T
  iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb HS K

variable [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `0x4111a2`: a free guard slot; `deopt_if(j, CC_O)` and on to the shared tail. -/
theorem xjo14_ui_dO {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc op k : Nat} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x4111a2#64) (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op))
    (h5 : (g .GPR)[5]! = BitVec.ofNat 64 k) (hk : k < s.stype.length) (hkn : fi.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 80 < 2 ^ 29) (hn : s.guards.length < 64)
    (h15 : (g .GPR)[15]! = BitVec.ofNat 64 s.guards.length) :
    ⊢ xjoGoal8 E Φ fr g os pm S p pmp fi fb pc op (BitVec.ofNat 32 k) s
      (0, (Jit.jexec (Jit.deoptIf (some 0) >>= fun _ => Jit.boxInt Jit.RAX >>= fun _ =>
        Jit.storeStack Jit.RAX (k : Int) Jit.AT_INT) (xjcIn fi fb) s).2) := by
  rw [Jit.jexec_bind, Jit.xjo14_de_ok 0 _ _ (by omega)]
  unfold xjoGoal8
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb HS K
  ihave #Hc := (rtCtx_text.trans xjo14_uit_code) $$ HR
  ihave ⟨Hp, H8, Hs, Kfr⟩ := xjo14_fr8_open 33 (by decide) $$ Hfr
  rw [show BitVec.ofNat 64 (8 * 33) = 264#64 from rfl]
  ihave ⟨Hs32, ⟨%w0, H0⟩⟩ := x14_top 32 (a := S - 264#64) (b := S - 8#64) (by bv_omega) $$ Hs
  ihave ⟨HB, HGd, HF, Hback⟩ := xld_xjGF $$ HS
  unfold xjGuards
  icases HGd with ⟨%vs, %⟨hg1, hg2, hg3⟩, Gv, Gn, Gt⟩
  rw [ptsN_eq_bytes 4 (S + 96#64 + 312#64) (BitVec.ofNat 32 s.guards.length)]
  generalize hG : g .GPR = G0 at *
  xstep Hc
  xstep Hc
  xstep Hc
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 (s.guards.length + 1) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h15]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Gn writes (bytesOf 4 (BitVec.ofNat 32 (s.guards.length + 1)))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (rw [show S + 408#64 = S + 96#64 + 312#64 by bv_omega])
  all_goals try (rw [hx0])
  all_goals try pside
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4111b9#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h4])
  all_goals try (subst hra1; mside)
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, e1, vector_set!_getElem!_ne, h4]; rfl
  have h7c : (f .GPR)[7]! = S + 96#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : xpK G0 f := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := x14_bf (E := E) (Φ := Φ) (V := G0) (os := os) (pm := pm) (a := S - 264#64) (n := 32)
    (s := S) (ra := ra1) (j := S + 96#64) (bs := s.buf) (cc := some 0) hcfg hrip h4c hk1
    (by bv_omega) (by omega) (by omega) hS (by omega) h7c h6c (by intro c hc; cases hc; decide) (by omega)
  iapply M $$ HR HΦ Hs32 H0 Hos HB
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, h02⟩ Hs Hos HB
  subst hra1
  clear M hcfg hrip
  have q15 : (f2 .GPR)[15]! = BitVec.ofNat 64 s.guards.length := by rw [hk2 15 (by decide), h15]
  generalize hG2 : f2 .GPR = G2 at *
  have hbl : (s.buf ++ Jit.branchFwdB (some 0)).length - 4 = s.buf.length + 2 := by
    simp [Jit.branchFwdB, Jit.le32]
  rw [hbl] at h02
  ihave ⟨Wn, Kw⟩ := xld_word_at _ s.guards.length (S + 96#64 + 56#64) (by omega) $$ Gv
  have hadr : G2[4]! + G2[15]! <<< 2#2 + 152#64 = S + 96#64 + 56#64 + BitVec.ofNat 64 (4 * s.guards.length) := by
    rw [h42, q15]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  have hx0' : gpr32 f2 0 = BitVec.ofNat 32 (s.buf.length + 2) := by
    simp only [gpr32, hG2]; exact h02
  xstep Hc with Wn writes (bytesOf 4 (BitVec.ofNat 32 (s.buf.length + 2)))
  all_goals try (rw [hadr])
  all_goals try (rw [hx0'])
  all_goals try pside
  rw [ptsN_eq_bytes 4 (S + 96#64 + 316#64) (BitVec.ofNat 32 s.nguardsTotal)]
  xstep Hc with Gt writes (bytesOf 4 (BitVec.ofNat 32 s.nguardsTotal + 1#32)) (v := BitVec.ofNat 32 s.nguardsTotal)
  all_goals try (rw [h42, show S + 412#64 = S + 96#64 + 316#64 by bv_omega])
  all_goals try pside
  all_goals try (exact hdat.load4 hfit)
  rw [show BitVec.ofNat 32 s.nguardsTotal + 1#32 = BitVec.ofNat 32 (s.nguardsTotal + 1) by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  ihave Gt := ptsN_of_bytes $$ Gt
  ihave Gn := ptsN_of_bytes $$ Gn
  ihave Gv := Kw $$ %(BitVec.ofNat 32 (s.buf.length + 2)) Wn
  ihave HS := Hback $$ %(s.buf ++ Jit.branchFwdB (some 0)) %(s.guards ++ [s.buf.length + 2])
    %(s.nguardsTotal + 1) %s.failed HB [Gv Gn Gt] HF
  · iexists vs.set s.guards.length (BitVec.ofNat 32 (s.buf.length + 2))
    simp only [List.length_append, List.length_singleton]
    iframe
    ipureintro
    refine ⟨by omega, by simp [hg2], ?_⟩
    rw [xld_take_set _ _ _ (by omega), hg3]; simp
  ihave Hfr := Kfr $$ Hp H8 Hs
  have rk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi; rw [hgpr, ← hG2]; exact hk2 i hi
  have r4' : (f .GPR)[4]! = S := by rw [hgpr, h42]
  have T := xjo14_ui_T (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fb := fb) (op := op)
    (S := S) (p := p) (pc := pc) (k := k) (fi := fi)
    (s := { s with
      buf := s.buf ++ Jit.branchFwdB (some 0)
      guards := s.guards ++ [s.buf.length + 2]
      nguardsTotal := s.nguardsTotal + 1 }) hS hsl hcfg hrip r4'
    (by rw [rk 14 (by decide), h14]) (by rw [rk 13 (by decide), h13]) (by rw [rk 3 (by decide), h3])
    (by rw [rk 12 (by decide), h12]) (by rw [rk 5 (by decide), h5]) hk hkn
    (by simp [Jit.branchFwdB, Jit.le32]; omega)
  unfold xjoGoal8 at T
  iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb HS K
