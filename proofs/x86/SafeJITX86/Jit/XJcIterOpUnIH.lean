import SafeJITX86.Jit.XJcIterOpUnIG

/-! # `xji_case`, unary operators with int feedback: `NOT` (`0x410d05`)

`TEST eax, eax`, `set_bool(j, CC_E)`, `store_stack(j, RAX, k, AT_BOOL)`, back to the loop's tail. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- Clear the inaccessible hypotheses (the stale states left behind by `xstep`). -/
elab "xjo14_clear_stale" : tactic => Lean.Elab.Tactic.withMainContext do
  let mut g ← Lean.Elab.Tactic.getMainGoal
  let lctx ← Lean.getLCtx
  let (fvs, _) := lctx.foldr (init := (#[], (∅ : Lean.NameSet))) fun d (acc, seen) =>
    if d.isImplementationDetail || d.binderInfo.isInstImplicit then (acc, seen)
    else if d.userName.hasMacroScopes || seen.contains d.userName then (acc.push d.fvarId, seen)
    else (acc, seen.insert d.userName)
  for fv in fvs do
    try g ← g.clear fv catch _ => pure ()
  Lean.Elab.Tactic.replaceMainGoal [g]

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

section
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.set_bool_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `0x410d05`: `NOT`. -/
theorem xjo14_ui_nt {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc op k : Nat} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x410d05#64) (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op))
    (h5 : (g .GPR)[5]! = BitVec.ofNat 64 k) (hk : k < s.stype.length) (hkn : fi.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 100 < 2 ^ 29) :
    ⊢ xjoGoal8 E Φ fr g os pm S p pmp fi fb pc op (BitVec.ofNat 32 k) s
      (0, (Jit.jexec (Jit.setBool 4 >>= fun _ => Jit.storeStack Jit.RAX (k : Int) Jit.AT_BOOL) (xjcIn fi fb)
        (Jit.jexec (Jit.emit 0 0 0x85 0 false 0 0) (xjcIn fi fb) s).2).2) := by
  unfold xjoGoal8
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave #Hc := (rtCtx_text.trans xjo14_ui_code) $$ HR
  ihave #Hnl := xjo5_nlocals $$ Hfn
  ihave ⟨Hp, H8, Hs, Kfr⟩ := xjo14_fr8_open 39 (by decide) $$ Hfr
  rw [show BitVec.ofNat 64 (8 * 39) = 312#64 from rfl]
  ihave ⟨Hs, ⟨%wc, Hcc⟩⟩ := x14_top 38 (a := S - 312#64) (b := S - 8#64) (by bv_omega) $$ Hs
  ihave ⟨Hs, ⟨%wb, Hb⟩⟩ := x14_top 37 (a := S - 312#64) (b := S - 16#64) (by bv_omega) $$ Hs
  ihave ⟨Hs, ⟨%wa, Ha⟩⟩ := x14_top 36 (a := S - 312#64) (b := S - 24#64) (by bv_omega) $$ Hs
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
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x410d22#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra2)
  all_goals try (rw [hsp, show S - 8#64 - 8 - 8 = S - 24#64 by bv_omega]; subst hra2; mside)
  have h4c : (f .GPR)[4]! = S - 16#64 - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x85 := by
    rw [hgpr, eA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if false then 1#8 else 0#8 := by
    rw [hgpr, eA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : xpK G0 f := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eA]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo14_ui_em (E := E) (Φ := Φ) (V := G0) (os := os) (pm := pm) (a := S - 312#64) (n := 36)
    (s := S - 16#64) (ra := ra2) (wa := 0#64) (wd := 0#64) (j := S + 0x60#64) (pmp := pmp) (i := xjcIn fi fb)
    (st := s) (rm := 0) (disp := 0) hcfg hrip h4c hk1 (by bv_omega) (by decide) (by decide)
    (by simp [BitVec.toNat_sub]; omega) (by simp [BitVec.toNat_sub]; omega) h7c h6c h2c h1c h8c h9c
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega)
  rw [show S - 16#64 - 8 = S - 24#64 by bv_omega, show S - 16#64 + 8 = S - 8#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs Ha Hb Hcc Hos Hst
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs Hb Hcc Hos Hst
  subst hra2
  clear M hk1 h6c h7c h4c h2c h1c h8c h9c hcfg hrip
  xjo14_clear_stale
  have hs1t : (Jit.jexec (Jit.emit 0 0 0x85 0 false 0 0) (xjcIn fi fb) s).2.stype = s.stype := by
    rw [Jit.jexec_emit]
  have hs1l : (Jit.jexec (Jit.emit 0 0 0x85 0 false 0 0) (xjcIn fi fb) s).2.buf.length ≤ s.buf.length + 16 := by
    rw [Jit.jexec_emit]; simp only [List.length_append]
    have := xp_emitB_len 0 0 0x85 0 false 0 0
    omega
  generalize hs1 : (Jit.jexec (Jit.emit 0 0 0x85 0 false 0 0) (xjcIn fi fb) s).2 = s1 at *
  ihave ⟨Hs, ⟨%wa, Ha⟩⟩ := x14_top 36 (a := S - 312#64) (b := S - 24#64) (by bv_omega) $$ Hs
  have q4 : (f3 .GPR)[4]! = S - 16#64 := h43
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc
  xstep Hc
  have e1 := hgpr
  generalize hG4 : f .GPR = G4 at *
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x410d31#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra3)
  all_goals try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, q4])
  all_goals try (rw [show S - 16#64 - 8 = S - 24#64 by bv_omega]; subst hra3; mside)
  have h4c : (f .GPR)[4]! = S - 16#64 - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, e1, vector_set!_getElem!_ne, q4]
  have h7c : (f .GPR)[7]! = S + 96#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, q4]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 4 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : xpK G0 f := by
    intro i hi
    have := hk3 i hi
    rw [hG3] at this
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo14_ui_sb (E := E) (Φ := Φ) (V := G0) (os := os) (pm := pm) (a := S - 312#64) (n := 36)
    (s := S - 16#64) (ra := ra3) (j := S + 96#64) (pmp := pmp) (i := xjcIn fi fb) (st := s1) (cc := 4)
    hcfg hrip h4c hk1 (by bv_omega) (by decide) (by decide)
    (by simp [BitVec.toNat_sub]; omega) (by simp [BitVec.toNat_sub]; omega) h7c h6c (by decide) (by omega)
  rw [show S - 16#64 - 8 = S - 24#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs Ha Hos Hst
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ Hs Hos Hst
  subst hra3
  clear M hk1 h6c h7c h4c hcfg hrip
  xjo14_clear_stale
  have hs2t : (Jit.jexec (Jit.setBool 4) (xjcIn fi fb) s1).2.stype = s1.stype := by
    rw [Jit.jexec_setBool]
  have hs2l : (Jit.jexec (Jit.setBool 4) (xjcIn fi fb) s1).2.buf.length ≤ s1.buf.length + 40 := by
    rw [Jit.jexec_setBool]; simp only [List.length_append, Jit.setBoolB]
    have := xp_emitB_len 0 0 (0x0f90 ||| 4) 0 false Jit.RAX 0
    have := xp_emitB_len 0 0 0x0fb6 Jit.RAX false Jit.RAX 0
    have := xp_emitB_len 0 1 (Jit.ALU_OR <<< 3 ||| 1) Jit.R_FALSE false Jit.RAX 0
    omega
  have hdisp : (((xjcIn fi fb).fc.nlocals : Int) + (k : Int)) * 8 = (((fi.fc.nlocals + k) * 8 : Nat) : Int) := by
    simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega
  rw [Jit.jexec_bind, Jit.xjo14_ui_stEq, hdisp]
  generalize hs2 : (Jit.jexec (Jit.setBool 4) (xjcIn fi fb) s1).2 = s2 at *
  ihave ⟨Hs, ⟨%wa, Ha⟩⟩ := x14_top 36 (a := S - 312#64) (b := S - 24#64) (by bv_omega) $$ Hs
  ihave ⟨Hs, ⟨%wd, Hd⟩⟩ := x14_top 35 (a := S - 312#64) (b := S - 32#64) (by bv_omega) $$ Hs
  ihave ⟨Hs, ⟨%we, He⟩⟩ := x14_top 34 (a := S - 312#64) (b := S - 40#64) (by bv_omega) $$ Hs
  have q4 : (f4 .GPR)[4]! = S - 16#64 := by rw [h44]
  generalize hG5 : f4 .GPR = G5 at *
  xstep Hc with Hp (v := p)
  all_goals try (rw [q4, show S - 16#64 + 112#64 = S + 96#64 by bv_omega])
  all_goals try pside
  xstep Hc with H8 (v := BitVec.ofNat 32 k)
  all_goals try (rw [q4, show S - 16#64 + 24#64 = S + 8#64 by bv_omega])
  all_goals try pside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have g1 : gpr32 f 1 = BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have r0' : (f .GPR)[0]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try rw [r0']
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
  have hrax : (f .GPR)[0]! = BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g0]
    exact xjo14_shl3 _ (by omega)
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q4]
  generalize hF : f .GPR = F1 at *
  xstep Hc with Ha writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8)))
  all_goals try (rw [hsp, show S - 16#64 - 8 = S - 24#64 by bv_omega]; (try rw [hrax]); mside)
  xstep Hc with Hd writes (bytesOf 8 (3#64))
  all_goals try (rw [hsp, show S - 16#64 - 8 - 8 = S - 32#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra4, hra4⟩ : ∃ v : BitVec 64, v = 0x410d67#64 := ⟨_, rfl⟩
  xstep Hc with He writes (bytesOf 8 ra4)
  all_goals try (rw [hsp, show S - 16#64 - 8 - 8 - 8 = S - 40#64 by bv_omega]; subst hra4; mside)
  xjo14_clear_stale
  have h4c : (f .GPR)[4]! = S - 32#64 - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 96#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x89 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : xpK G0 f := by
    intro i hi
    have := hk4 i hi
    rw [hG5] at this
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hvd : (BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8)).setWidth 32 =
      BitVec.ofInt 32 (((fi.fc.nlocals + k) * 8 : Nat) : Int) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have M := xjo14_ui_em (E := E) (Φ := Φ) (V := G0) (os := os) (pm := pm) (a := S - 312#64) (n := 34)
    (s := S - 32#64) (ra := ra4) (wa := 3#64) (wd := BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8))
    (j := S + 96#64) (pmp := pmp) (i := xjcIn fi fb) (st := s2) (rm := 3)
    (disp := (((fi.fc.nlocals + k) * 8 : Nat) : Int)) hcfg hrip h4c hk1 (by bv_omega) (by decide) (by decide)
    (by bv_omega) (by bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  rw [show S - 32#64 - 8 = S - 40#64 by bv_omega, show S - 32#64 + 8 = S - 24#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs He Hd Ha Hos Hst
  iintro %f5 %⟨hcfg5, hrip5, h45, hk5⟩ Hs Hd Ha Hos Hst
  subst hra4
  clear M hk1 h6c h7c h4c h2c h1c h8c h9c eF hcfg hrip
  xjo14_clear_stale
  have t5 : (f5 .GPR)[5]! = BitVec.ofNat 64 k := by rw [hk5 5 (by simp [calleeSaved])]; exact h5
  have T := xjo14_ui_stB (E := E) (Φ := Φ) (pm := pm) (pmp := pmp)
    (s := (Jit.jexec (Jit.emit 0 1 0x89 0 true 3 (((fi.fc.nlocals + k) * 8 : Nat) : Int)) (xjcIn fi fb) s2).2)
    hcfg5 hrip5 h45 t5 (by rw [Jit.jexec_emit, hs2t, hs1t]; exact hk)
  iapply T $$ HR Hst
  iintro %f6 %⟨hcfg6, hrip6, h46, h06, hk6⟩ Hst
  ihave Hs := x14_untop 35 (a := S - 312#64) (b := S - 32#64) (by bv_omega) $$ Hs Hd
  ihave Hs := x14_untop 36 (a := S - 312#64) (b := S - 24#64) (by bv_omega) $$ Hs Ha
  ihave Hs := x14_untop 37 (a := S - 312#64) (b := S - 16#64) (by bv_omega) $$ Hs Hb
  ihave Hs := x14_untop 38 (a := S - 312#64) (b := S - 8#64) (by bv_omega) $$ Hs Hcc
  ihave Hfr := Kfr $$ Hp H8 Hs
  ihave Hfr := xjo14_fr8_close $$ Hfr
  have hc : ∀ i, i ∈ calleeSaved → (f6 .GPR)[i]! = G0[i]! := by
    intro i hi
    have : i ≠ 0 ∧ i ≠ 4 := by
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; omega
    rw [hk6 i this.1 this.2]; exact hk5 i hi
  simp only [Nat.add_zero, show (xjcIn fi fb).fc = fi.fc from rfl]
  have hs3t : (Jit.jexec (Jit.emit 0 1 0x89 0 true 3 (((fi.fc.nlocals + k) * 8 : Nat) : Int)) (xjcIn fi fb)
      s2).2.stype = s2.stype := by rw [Jit.jexec_emit]
  have hs3s : (Jit.jexec (Jit.emit 0 1 0x89 0 true 3 (((fi.fc.nlocals + k) * 8 : Nat) : Int)) (xjcIn fi fb)
      s2).2.ssrc = s2.ssrc := by rw [Jit.jexec_emit]
  rw [← hs3t, ← hs3s, show Jit.AT_BOOL = 3 from rfl]
  iapply K $$ %f6 %⟨hcfg6, h46, (hc 14 (by simp [calleeSaved])).trans h14,
    (hc 13 (by simp [calleeSaved])).trans h13, (hc 3 (by simp [calleeSaved])).trans h3,
    (hc 12 (by simp [calleeSaved])).trans h12, .inr (.inl ⟨hrip6, h06⟩)⟩ Hpc Hfr Hos Hfb
  iexact Hst

end
end SafeJIT.X86.Sep
