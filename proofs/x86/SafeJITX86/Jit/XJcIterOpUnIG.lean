import SafeJITX86.Jit.XJcIterOpUnIF
import SafeJITX86.Jit.XBinUn

/-! # `xji_case`, unary operators with int feedback: `BNOT` (`0x41127a`), `TONUM`/`INC`/`DEC` (`0x411230`) -/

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

set_option maxHeartbeats 16000000 in
/-- `0x41127a`: `BNOT`, `emit(j, 0, 0, 0xf7, 2, false, 0, 0)`, then the shared tail. -/
theorem xjo14_ui_bn {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc op k : Nat} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x41127a#64) (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op))
    (h5 : (g .GPR)[5]! = BitVec.ofNat 64 k) (hk : k < s.stype.length) (hkn : fi.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 100 < 2 ^ 29) :
    ⊢ xjoGoal8 E Φ fr g os pm S p pmp fi fb pc op (BitVec.ofNat 32 k) s
      (0, (Jit.jexec (Jit.boxInt Jit.RAX >>= fun _ => Jit.storeStack Jit.RAX (k : Int) Jit.AT_INT) (xjcIn fi fb)
        (Jit.jexec (Jit.emit 0 0 0xf7 2 false 0 0) (xjcIn fi fb) s).2).2) := by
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
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x41129a#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra2)
  all_goals try (rw [hsp, show S - 8#64 - 8 - 8 = S - 24#64 by bv_omega]; subst hra2; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0xf7 := by
    rw [hgpr, eA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 2 := by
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
  have hs1t : (Jit.jexec (Jit.emit 0 0 0xf7 2 false 0 0) (xjcIn fi fb) s).2.stype = s.stype := by
    rw [Jit.jexec_emit]
  have hs1l : (Jit.jexec (Jit.emit 0 0 0xf7 2 false 0 0) (xjcIn fi fb) s).2.buf.length ≤ s.buf.length + 16 := by
    rw [Jit.jexec_emit]; simp only [List.length_append]
    have := xp_emitB_len 0 0 0xf7 2 false 0 0
    omega
  generalize hs1 : (Jit.jexec (Jit.emit 0 0 0xf7 2 false 0 0) (xjcIn fi fb) s).2 = s1 at *
  generalize hG3 : f3 .GPR = G3 at *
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
  ihave Hs := xjo14_relay $$ [Hs0 Hs28 Ha Hb Hcc Hz]
  · iframe
  ihave Hfr := Kfr $$ Hp H8 Hs
  have T := xjo14_ui_T (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fb := fb) (op := op)
    (S := S) (p := p) (pc := pc) (k := k) (fi := fi) (s := s1) hS hsl hcfg hrip r4
    (by rw [rk 14 (by decide) (by decide), h14]) (by rw [rk 13 (by decide) (by decide), h13])
    (by rw [rk 3 (by decide) (by decide), h3]) (by rw [rk 12 (by decide) (by decide), h12])
    (by rw [rk 5 (by decide) (by decide), h5]) (by rw [hs1t]; exact hk) hkn (by omega)
  unfold xjoGoal8 at T
  iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K

variable [SafeJIT.Holds SafeJIT.X86.Sep.aluI8_os_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `0x411230`: `TONUM` goes straight to the shared tail; `INC`/`DEC` emit `ALUI(j, ADD/SUB, 0, RAX, 1)`
and `deopt_if(j, CC_O)`. -/
theorem xjo14_ui_id {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc op k : Nat} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x411230#64) (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op))
    (h5 : (g .GPR)[5]! = BitVec.ofNat 64 k) (h15 : (g .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 op)
    (h10 : (g .GPR)[10]!.setWidth 32 = BitVec.ofNat 32 op) (hop : op = 30 ∨ op = 31 ∨ op = 32)
    (hk : k < s.stype.length) (hkn : fi.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 140 < 2 ^ 29) :
    ⊢ xjoGoal8 E Φ fr g os pm S p pmp fi fb pc op (BitVec.ofNat 32 k) s
      (0, (Jit.jexec (Jit.xbUnIntCore op >>= fun _ => Jit.boxInt Jit.RAX >>= fun _ =>
        Jit.storeStack Jit.RAX (k : Int) Jit.AT_INT) (xjcIn fi fb) s).2) := by
  unfold xjoGoal8
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave #Hc := (rtCtx_text.trans xjo14_uit_code) $$ HR
  generalize hG : g .GPR = G0 at *
  xstep Hc
  xstep Hc
  xstep Hc
  have hg15 : gpr32 g 15 = BitVec.ofNat 32 op := by simp only [gpr32, hG]; exact h15
  rw [hg15] at hrip hgpr
  by_cases h30 : op = 30
  · subst h30
    rw [if_pos (by decide)] at hrip
    rw [show (Jit.jexec (Jit.xbUnIntCore 30 >>= fun _ => Jit.boxInt Jit.RAX >>= fun _ =>
        Jit.storeStack Jit.RAX (k : Int) Jit.AT_INT) (xjcIn fi fb) s) =
        Jit.jexec (Jit.boxInt Jit.RAX >>= fun _ => Jit.storeStack Jit.RAX (k : Int) Jit.AT_INT) (xjcIn fi fb) s
      from rfl]
    have T := xjo14_ui_T (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fb := fb) (op := 30)
      (S := S) (p := p) (pc := pc) (k := k) (fi := fi) (s := s) hS hsl hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h14)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h13)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h3)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h12)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5) hk hkn (by omega)
    unfold xjoGoal8 at T
    iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K
  have h3132 : op = 31 ∨ op = 32 := by omega
  rw [if_neg (by rcases h3132 with rfl | rfl <;> decide)] at hrip
  rw [show (Jit.jexec (Jit.xbUnIntCore op >>= fun _ => Jit.boxInt Jit.RAX >>= fun _ =>
      Jit.storeStack Jit.RAX (k : Int) Jit.AT_INT) (xjcIn fi fb) s) =
      Jit.jexec (Jit.deoptIf (some 0) >>= fun _ => Jit.boxInt Jit.RAX >>= fun _ =>
        Jit.storeStack Jit.RAX (k : Int) Jit.AT_INT) (xjcIn fi fb)
        (Jit.jexec (Jit.ALUI (if op = 31 then 0 else 5) 0 0 1) (xjcIn fi fb) s).2
    from by rcases h3132 with rfl | rfl <;> rfl]
  ihave ⟨Hp, H8, Hs, Kfr⟩ := xjo14_fr8_open 35 (by decide) $$ Hfr
  rw [show BitVec.ofNat 64 (8 * 35) = 280#64 from rfl]
  ihave ⟨Hs34, ⟨%w0, H0⟩⟩ := x14_top 34 (a := S - 280#64) (b := S - 8#64) (by bv_omega) $$ Hs
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have q4 : G1[4]! = S := by rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  xstep Hc
  have hx10 : gpr32 f 10 = BitVec.ofNat 32 op := by
    simp only [gpr32, hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h10
  xstep Hc
  rw [hx10] at hzf
  xstep Hc
  have hx6 : gprAt f 6 = 0#64 := by
    simp only [gprAt, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  xstep Hc
  rw [hx6] at hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x41125b#64 := ⟨_, rfl⟩
  have e2 := hgpr
  generalize hGc : f .GPR = Gc at *
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne, q4])
  all_goals try (subst hra1; mside)
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, e2, vector_set!_getElem!_ne, q4]; rfl
  have h7c : (f .GPR)[7]! = S + 96#64 := by
    rw [hgpr, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, q4]
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 (if op = 31 then 0 else 5) := by
    rw [hgpr, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rcases h3132 with rfl | rfl <;> decide
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofInt 32 1 := by
    rw [hgpr, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : xpK G1 f := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e2]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo14_ui_alu (E := E) (Φ := Φ) (V := G1) (os := os) (pm := pm) (a := S - 280#64) (n := 34)
    (s := S) (ra := ra1) (j := S + 96#64) (pmp := pmp) (i := xjcIn fi fb) (st := s) hcfg hrip h4c hk1
    (by bv_omega) (by omega) (by omega) hS (by omega) h7c h6c h2c h1c h8c
    (by split <;> decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  iapply M $$ HR HΦ Hs34 H0 Hos Hst
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs Hos Hst
  subst hra1
  clear M hcfg hrip
  have hs1t : (Jit.jexec (Jit.ALUI (if op = 31 then 0 else 5) 0 0 1) (xjcIn fi fb) s).2.stype = s.stype := by
    rw [Jit.xjexec_ALUI8 _ _ _ _ (by decide)]
  have hs1l : (Jit.jexec (Jit.ALUI (if op = 31 then 0 else 5) 0 0 1) (xjcIn fi fb) s).2.buf.length ≤
      s.buf.length + 16 := by
    rw [Jit.xjexec_ALUI8 _ _ _ _ (by decide)]; simp only [List.length_append, Jit.xjAluI8B]
    have := xp_emitB_len 0 0 0x83 (if op = 31 then 0 else 5) false 0 0
    simp; omega
  generalize hs1 : (Jit.jexec (Jit.ALUI (if op = 31 then 0 else 5) 0 0 1) (xjcIn fi fb) s).2 = s1 at *
  ihave ⟨%hgl, Gn, Kg⟩ := xjo14_gn_open $$ Hst
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc with Gn (v := BitVec.ofNat 32 s1.guards.length)
  all_goals try (rw [h42, show S + 408#64 = S + 96#64 + 312#64 by bv_omega])
  all_goals try pside
  rw [xjo14_sx _ (by omega)] at hgpr
  have hx15 : gpr32 f 15 = BitVec.ofNat 32 s1.guards.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [hx15] at hzf
  xstep Hc
  have rk : ∀ i ∈ calleeSaved, i ≠ 15 → (f .GPR)[i]! = G0[i]! := by
    intro i hi h15
    have := hk2 i hi; rw [hG2] at this
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl h15 |
        (simp (disch := decide) only [vector_set!_getElem!_ne, this, e1])
  have r4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h42
  have r15 : (f .GPR)[15]! = BitVec.ofNat 64 s1.guards.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  ihave HS := Kg $$ Gn
  ihave Hfr := Kfr $$ Hp H8 Hs
  have e14 : (f .GPR)[14]! = p := by rw [rk 14 (by decide) (by decide), h14]
  have e13 : (f .GPR)[13]! = BitVec.ofNat 64 pc := by rw [rk 13 (by decide) (by decide), h13]
  have e3 : (f .GPR)[3]! = BitVec.ofNat 64 (pc + 1) := by rw [rk 3 (by decide) (by decide), h3]
  have e12 : (f .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op) := by rw [rk 12 (by decide) (by decide), h12]
  have e5 : (f .GPR)[5]! = BitVec.ofNat 64 k := by rw [rk 5 (by decide) (by decide), h5]
  have hk1 : k < s1.stype.length := by rw [hs1t]; exact hk
  by_cases hn : s1.guards.length = 64
  · rw [hn, if_neg (by decide)] at hrip
    have T := xjo14_ui_dF (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fb := fb) (op := op)
      (S := S) (p := p) (pc := pc) (k := k) (fi := fi) (s := s1) hS hsl hcfg hrip r4 e14 e13 e3 e12 e5 hk1 hkn
      (by omega) hn
    unfold xjoGoal8 at T
    iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb HS K
  · have hz : (BitVec.ofNat 32 s1.guards.length - 64#32 == 0) = false := by
      rw [xjo14_cmpz _ _ (by omega) (by omega)]; simp [hn]
    rw [hz] at hrip
    simp only [BitVec.ofBool_false] at hrip
    rw [if_pos (by decide)] at hrip
    have T := xjo14_ui_dO (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fb := fb) (op := op)
      (S := S) (p := p) (pc := pc) (k := k) (fi := fi) (s := s1) hS hsl hcfg hrip r4 e14 e13 e3 e12 e5 hk1 hkn
      (by omega) (by omega) r15
    unfold xjoGoal8 at T
    iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb HS K

end
end SafeJIT.X86.Sep
