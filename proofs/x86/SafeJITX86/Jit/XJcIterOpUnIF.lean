import SafeJITX86.Jit.XJcIterOpUnIE

/-! # `xji_case`, unary operators with int feedback: `NEG` from `0x40dc13` -/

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
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.box_int_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `0x40dc13`: `TEST eax, eax`, `deopt_if(j, CC_E)`, then `NEG` (`0x40dc6e`). -/
theorem xjo14_ui_ng1 {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc op k : Nat} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x40dc13#64) (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op))
    (h5 : (g .GPR)[5]! = BitVec.ofNat 64 k) (hk : k < s.stype.length) (hkn : fi.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 140 < 2 ^ 29) :
    ⊢ xjoGoal8 E Φ fr g os pm S p pmp fi fb pc op (BitVec.ofNat 32 k)  s
      (0, (Jit.jexec (Jit.deoptIf (some 0) >>= fun _ => Jit.boxInt Jit.RAX >>= fun _ =>
        Jit.storeStack Jit.RAX (k : Int) Jit.AT_INT) (xjcIn fi fb)
        (Jit.jexec (Jit.emit 0 0 0xf7 3 false 0 0) (xjcIn fi fb)
          (Jit.jexec (Jit.deoptIf (some 4)) (xjcIn fi fb)
            (Jit.jexec (Jit.emit 0 0 0x85 0 false 0 0) (xjcIn fi fb) s).2).2).2).2) := by
  unfold xjoGoal8
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave #Hc := (rtCtx_text.trans xjo14_uit_code) $$ HR
  ihave ⟨Hp, H8, Hs, Kfr⟩ := xjo14_fr8_open 33 (by decide) $$ Hfr
  rw [show BitVec.ofNat 64 (8 * 33) = 264#64 from rfl]
  have L := xjo5_lay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega]
  generalize hG : g .GPR = G0 at *
  xstep Hc with Hcc writes (bytesOf 8 (0#64))
  all_goals try (rw [h4]; mside)
  xstep Hc
  xstep Hc
  xstep Hc
  have hsp : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; rfl
  have eA := hgpr
  generalize hF : f .GPR = F1 at *
  xstep Hc with Hb writes (bytesOf 8 (0#64))
  all_goals try (rw [hsp, show S - 8#64 - 8 = S - 16#64 by bv_omega]; mside)
  xstep Hc
  xstep Hc
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40dc30#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra2)
  all_goals try (rw [hsp, show S - 8#64 - 8 - 8 = S - 24#64 by bv_omega]; subst hra2; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x85 := by
    rw [hgpr, eA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if false then 1#8 else 0#8 := by
    rw [hgpr, eA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eA]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := s)
    (ra := ra2) (va := 0#64) (vd := 0#64) (rm := 0) (disp := 0)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega, show S - 24#64 + 8#64 = S - 16#64 by bv_omega,
    show S - 24#64 + 16#64 = S - 8#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs31 Hos Hst
  subst hra2
  have hk3' : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G0[i]! := fun i hi => (hk3 i hi).trans (hk1 i hi)
  have h4' : (f3 .GPR)[4]! = S - 16#64 := by rw [h43]; bv_omega
  clear hk3 hk1 h6c h7c h4c h2c h1c h8c h9c hcfg hrip h43 M
  have U := xjo5_unlay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  have L2 := xjo5_lay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L2
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L2 $$ Hs
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega]
  have hs1t : (Jit.jexec (Jit.emit 0 0 0x85 0 false 0 0) (xjcIn fi fb) s).2.stype = s.stype := by
    rw [Jit.jexec_emit]
  have hs1l : (Jit.jexec (Jit.emit 0 0 0x85 0 false 0 0) (xjcIn fi fb) s).2.buf.length ≤ s.buf.length + 16 := by
    rw [Jit.jexec_emit]; simp only [List.length_append]
    have := xp_emitB_len 0 0 0x85 0 false 0 0
    omega
  generalize hs1 : (Jit.jexec (Jit.emit 0 0 0x85 0 false 0 0) (xjcIn fi fb) s).2 = s1 at *
  ihave ⟨%hgl, Gn, Kg⟩ := xjo14_gn_open $$ Hst
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc with Gn (v := BitVec.ofNat 32 s1.guards.length)
  all_goals try (rw [h4', show S - 16#64 + 424#64 = S + 96#64 + 312#64 by bv_omega])
  all_goals try pside
  rw [xjo14_sx _ (by omega)] at hgpr
  have e15 := hgpr
  xstep Hc with Hb (v := wb)
  all_goals try (rw [h4'])
  all_goals try pside
  have e0 := hgpr
  have hsp8 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4']; bv_omega
  generalize hF2 : f .GPR = F2 at *
  xstep Hc with Hcc (v := wc)
  all_goals try (rw [hsp8])
  all_goals try pside
  have hx15 : gpr32 f 15 = BitVec.ofNat 32 s1.guards.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e0]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [hx15] at hzf
  xstep Hc
  have rk : ∀ i ∈ calleeSaved, i ≠ 15 → (f .GPR)[i]! = G0[i]! := by
    intro i hi h15
    rw [← hk3' i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl h15 | simp (disch := decide) only [vector_set!_getElem!_ne, e0, hG3]
  have r4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp8]; bv_omega
  ihave HS := Kg $$ Gn
  have hsl1 : s1.buf.length + 100 < 2 ^ 29 := by omega
  by_cases hn : s1.guards.length = 64
  · rw [hn, if_pos (by decide)] at hrip
    ihave Hs := xjo14_relay $$ [Hs0 Hs28 Ha Hb Hcc Hz]
    · iframe
    ihave Hfr := Kfr $$ Hp H8 Hs
    ihave ⟨HB, HGd, HF, Hback⟩ := xld_xjGF $$ HS
    unfold xjFailed
    rw [ptsN_eq_bytes 1 (S + 96#64 + 344#64)]
    generalize hF3 : f .GPR = F3 at *
    xstep Hc with HF writes (bytesOf 1 (1 : BitVec (8 * 1)))
    all_goals try (rw [r4, show S + 440#64 = S + 96#64 + 344#64 by bv_omega])
    all_goals try mside
    all_goals try pside
    xstep Hc
    ihave HF := ptsN_of_bytes $$ HF
    ihave HS := Hback $$ %s1.buf %s1.guards %s1.nguardsTotal %true HB HGd [HF]
    · rw [if_pos rfl]; iexact HF
    rw [Jit.xjo14_de_fail 4 _ _ hn]
    have T := xjo14_ui_ng2 (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fb := fb) (op := op)
      (S := S) (p := p) (pc := pc) (k := k) (fi := fi) (s := { s1 with failed := true }) hS hsl hcfg hrip
      (by rw [hgpr, r4]) (by rw [hgpr, rk 14 (by decide) (by decide), h14])
      (by rw [hgpr, rk 13 (by decide) (by decide), h13])
      (by rw [hgpr, rk 3 (by decide) (by decide), h3]) (by rw [hgpr, rk 12 (by decide) (by decide), h12])
      (by rw [hgpr, rk 5 (by decide) (by decide), h5]) (by rw [hs1t]; exact hk) hkn hsl1
    unfold xjoGoal8 at T
    iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb HS K
  · have hz : (BitVec.ofNat 32 s1.guards.length - 64#32 == 0) = false := by
      rw [xjo14_cmpz _ _ (by omega) (by omega)]; simp [hn]
    rw [hz] at hrip
    simp only [BitVec.ofBool_false] at hrip
    rw [if_neg (by decide)] at hrip
    rw [Jit.xjo14_de_ok 4 _ _ hn]
    have h15 : (f .GPR)[15]! = BitVec.ofNat 64 s1.guards.length := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e0]
    have hn' : s1.guards.length < 64 := by omega
    ihave Hs := xjo14_relay $$ [Hs0 Hs28 Ha Hb Hcc Hz]
    · iframe
    ihave ⟨Hs32, ⟨%w0, H0⟩⟩ := x14_top 32 (a := S - 264#64) (b := S - 8#64) (by bv_omega) $$ Hs
    ihave ⟨HB, HGd, HF, Hback⟩ := xld_xjGF $$ HS
    unfold xjGuards
    icases HGd with ⟨%vs, %⟨hg1, hg2, hg3⟩, Gv, Gn, Gt⟩
    rw [ptsN_eq_bytes 4 (S + 96#64 + 312#64) (BitVec.ofNat 32 s1.guards.length)]
    generalize hGa : f .GPR = Ga at *
    xstep Hc
    xstep Hc
    xstep Hc
    have hx0 : gpr32 f 0 = BitVec.ofNat 32 (s1.guards.length + 1) := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h15]
      apply BitVec.eq_of_toNat_eq; simp; try omega
    xstep Hc with Gn writes (bytesOf 4 (BitVec.ofNat 32 (s1.guards.length + 1)))
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, r4])
    all_goals try (rw [show S + 408#64 = S + 96#64 + 312#64 by bv_omega])
    all_goals try (rw [hx0])
    all_goals try pside
    have e1 := hgpr
    generalize hG1 : f .GPR = G1 at *
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40dc5e#64 := ⟨_, rfl⟩
    xstep Hc with H0 writes (bytesOf 8 ra1)
    all_goals try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, r4])
    all_goals try (subst hra1; mside)
    have h4c : (f .GPR)[4]! = S - 8#64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, e1, vector_set!_getElem!_ne, r4]; rfl
    have h7c : (f .GPR)[7]! = S + 96#64 := by
      rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, r4]
    have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 4 := by
      rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
    have hk1 : xpK Ga f := by
      intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rw [hgpr, e1]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
    have M := x14_bf (E := E) (Φ := Φ) (V := Ga) (os := os) (pm := pm) (a := S - 264#64) (n := 32)
      (s := S) (ra := ra1) (j := S + 96#64) (bs := s1.buf) (cc := some 4) hcfg hrip h4c hk1
      (by bv_omega) (by omega) (by omega) hS (by omega) h7c h6c (by intro c hc; cases hc; decide) (by omega)
    iapply M $$ HR HΦ Hs32 H0 Hos HB
    iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, h02⟩ Hs Hos HB
    subst hra1
    clear M hcfg hrip
    have q15 : (f2 .GPR)[15]! = BitVec.ofNat 64 s1.guards.length := by rw [hk2 15 (by decide), h15]
    generalize hG2 : f2 .GPR = G2 at *
    have hbl : (s1.buf ++ Jit.branchFwdB (some 4)).length - 4 = s1.buf.length + 2 := by
      simp [Jit.branchFwdB, Jit.le32]
    rw [hbl] at h02
    rw [ptsN_eq_bytes 4 (S + 96#64 + 316#64) (BitVec.ofNat 32 s1.nguardsTotal)]
    xstep Hc with Gt writes (bytesOf 4 (BitVec.ofNat 32 s1.nguardsTotal + 1#32)) (v := BitVec.ofNat 32 s1.nguardsTotal)
    all_goals try (rw [h42, show S + 412#64 = S + 96#64 + 316#64 by bv_omega])
    all_goals try pside
    all_goals try (exact hdat.load4 hfit)
    ihave ⟨Wn, Kw⟩ := xld_word_at _ s1.guards.length (S + 96#64 + 56#64) (by omega) $$ Gv
    have hadr : G2[4]! + G2[15]! <<< 2#2 + 152#64 = S + 96#64 + 56#64 + BitVec.ofNat 64 (4 * s1.guards.length) := by
      rw [h42, q15]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
    have hx0' : gpr32 f 0 = BitVec.ofNat 32 (s1.buf.length + 2) := by
      simp only [gpr32, hgpr]; exact h02
    xstep Hc with Wn writes (bytesOf 4 (BitVec.ofNat 32 (s1.buf.length + 2)))
    all_goals try (rw [hadr])
    all_goals try (rw [hx0'])
    all_goals try pside
    rw [show BitVec.ofNat 32 s1.nguardsTotal + 1#32 = BitVec.ofNat 32 (s1.nguardsTotal + 1) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
    ihave Gt := ptsN_of_bytes $$ Gt
    ihave Gn := ptsN_of_bytes $$ Gn
    ihave Gv := Kw $$ %(BitVec.ofNat 32 (s1.buf.length + 2)) Wn
    ihave HS := Hback $$ %(s1.buf ++ Jit.branchFwdB (some 4)) %(s1.guards ++ [s1.buf.length + 2])
      %(s1.nguardsTotal + 1) %s1.failed HB [Gv Gn Gt] HF
    · iexists vs.set s1.guards.length (BitVec.ofNat 32 (s1.buf.length + 2))
      simp only [List.length_append, List.length_singleton]
      iframe
      ipureintro
      refine ⟨by omega, by simp [hg2], ?_⟩
      rw [xld_take_set _ _ _ (by omega), hg3]; simp
    ihave Hfr := Kfr $$ Hp H8 Hs
    have rk2 : ∀ i ∈ calleeSaved, i ≠ 15 → (f .GPR)[i]! = G0[i]! := by
      intro i hi h; rw [hgpr, ← hG2, hk2 i hi]; exact rk i hi h
    have r4' : (f .GPR)[4]! = S := by rw [hgpr, h42]
    have T := xjo14_ui_ng2 (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fb := fb) (op := op)
      (S := S) (p := p) (pc := pc) (k := k) (fi := fi)
      (s := { s1 with
        buf := s1.buf ++ Jit.branchFwdB (some 4)
        guards := s1.guards ++ [s1.buf.length + 2]
        nguardsTotal := s1.nguardsTotal + 1 }) hS hsl hcfg hrip r4'
      (by rw [rk2 14 (by decide) (by decide), h14]) (by rw [rk2 13 (by decide) (by decide), h13])
      (by rw [rk2 3 (by decide) (by decide), h3]) (by rw [rk2 12 (by decide) (by decide), h12])
      (by rw [rk2 5 (by decide) (by decide), h5]) (by show k < s1.stype.length; rw [hs1t]; exact hk) hkn
      (by simp [Jit.branchFwdB, Jit.le32]; omega)
    unfold xjoGoal8 at T
    iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb HS K

end
end SafeJIT.X86.Sep
