import SafeJIT.X86.Jit.XG.SetPropD
import SafeJIT.X86.Jit.XG.GetPropF

/-! `gen_set_prop` (`src/x86_64/jit.c`), part E: everything between the `gen_ic_check` call and
the `store_stack` call (`0x40fc81`–`0x40fe9c`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- `Jit.genSetProp` after `genIcCheck` (up to `storeStack`), in the form the segments produce. -/
def xspMid (ms : List Nat) (i : Jit.JIn) (s : Jit.JS) : Jit.JS :=
  let S1 := (Jit.jexec (Jit.emit 0 1 0x8b 10 true 11 0x10) i (Jit.jexec (Jit.emit 0 0 0x8b 1 true 6 0x14) i s).2).2
  let S2 := (Jit.jexec (Jit.emit 0 1 0xc1 4 false 1 0) i S1).2
  let S3 : Jit.JS := { S2 with buf := S2.buf ++ [3#8] }
  let S4 := (Jit.jexec (Jit.emit 0 1 0x89 2 true 10 0) i (Jit.jexec (Jit.emit 0 1 1 1 false 10 0) i S3).2).2
  let S5 := (Jit.jexec (Jit.emit 0 1 0x85 1 false 1 0) i (Jit.jexec (Jit.emit 0 1 0x8b 1 true 6 8) i S4).2).2
  let B := Jit.jexec (Jit.branchFwd (some 4)) i S5
  let S7 := (Jit.jexec (Jit.patchHere B.1) i (Jit.jexec (Jit.emit 0 1 0x89 1 true 11 8) i B.2).2).2
  let D := Jit.jexec (Jit.branchFwd none) i (Jit.jexec (Jit.emit 0 1 0x89 2 false 0 0) i S7).2
  let S9 := (Jit.jexec (Jit.patchAll ms) i D.2).2
  (Jit.jexec (Jit.patchHere D.1) i (Jit.jexec (Jit.callHelper 10) i S9).2).2

theorem xsp_stypeAt_bind {α : Type} (k : Int) (g : Nat → Jit.JM α) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.stypeAt k >>= g) i s = Jit.jexec (g (s.stype.getD k.toNat 0)) i s := rfl

set_option maxRecDepth 100000 in
theorem xsp_hm (pc : Nat) (d : Int) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.genSetProp pc d) i s =
      Jit.jexec (Jit.storeStack 0 (d - 2) (s.stype.getD (d - 1).toNat 0)) i
        (xspMid (Jit.jexec (Jit.genIcCheck 7 6) i (Jit.jexec (Jit.loadStack 2 (d - 1)) i
          (Jit.jexec (Jit.LI 6 (Jit.icAddr i pc)) i (Jit.jexec (Jit.loadStack 7 (d - 2)) i s).2).2).2).1 i
          (Jit.jexec (Jit.genIcCheck 7 6) i (Jit.jexec (Jit.loadStack 2 (d - 1)) i
          (Jit.jexec (Jit.LI 6 (Jit.icAddr i pc)) i (Jit.jexec (Jit.loadStack 7 (d - 2)) i s).2).2).2).2) := by
  simp only [Jit.genSetProp, xsp_stypeAt_bind, Jit.jexec_bind, Jit.SHIFTI, Jit.LOAD32, Jit.LOAD, Jit.ALU,
    Jit.TEST, Jit.STORE, Jit.MOV, Jit.jumpFwd,
    Jit.jexec_put8, Jit.jexec_pure, xspMid, Jit.CC_E, Jit.T0, Jit.T1, Jit.RCX, Jit.RSI, Jit.RAX, Jit.RDI,
    Jit.RDX, Jit.SH_SHL, Jit.IC_NEXT, Jit.IC_SLOT, Jit.OB_SLOTS, Jit.OB_SHAPE, Jit.ALU_ADD, Jit.H_SET_PROP]
  rfl

theorem xspMid_len (ms : List Nat) (i : Jit.JIn) (s : Jit.JS) :
    (xspMid ms i s).buf.length ≤ s.buf.length + 256 := by
  dsimp only [xspMid]
  rw [xpatchHere_len]
  have l1 := xg_emit_len 0 0 0x8b 1 true 6 0x14 i s
  generalize (Jit.jexec (Jit.emit 0 0 0x8b 1 true 6 0x14) i s).2 = s1 at *
  have l2 := xg_emit_len 0 1 0x8b 10 true 11 0x10 i s1
  generalize (Jit.jexec (Jit.emit 0 1 0x8b 10 true 11 0x10) i s1).2 = s2 at *
  have l3 := xg_emit_len 0 1 0xc1 4 false 1 0 i s2
  generalize (Jit.jexec (Jit.emit 0 1 0xc1 4 false 1 0) i s2).2 = s3 at *
  have l4 : ({ s3 with buf := s3.buf ++ [3#8] } : Jit.JS).buf.length = s3.buf.length + 1 := by simp
  generalize ({ s3 with buf := s3.buf ++ [3#8] } : Jit.JS) = s4 at *
  have l5 := xg_emit_len 0 1 1 1 false 10 0 i s4
  generalize (Jit.jexec (Jit.emit 0 1 1 1 false 10 0) i s4).2 = s5 at *
  have l6 := xg_emit_len 0 1 0x89 2 true 10 0 i s5
  generalize (Jit.jexec (Jit.emit 0 1 0x89 2 true 10 0) i s5).2 = s6 at *
  have l7 := xg_emit_len 0 1 0x8b 1 true 6 8 i s6
  generalize (Jit.jexec (Jit.emit 0 1 0x8b 1 true 6 8) i s6).2 = s7 at *
  have l8 := xg_emit_len 0 1 0x85 1 false 1 0 i s7
  generalize (Jit.jexec (Jit.emit 0 1 0x85 1 false 1 0) i s7).2 = s8 at *
  have l9 := Jit.xgrow_branchFwd (some 4) i s8
  generalize Jit.jexec (Jit.branchFwd (some 4)) i s8 = B at *
  have l10 := xg_emit_len 0 1 0x89 1 true 11 8 i B.2
  generalize (Jit.jexec (Jit.emit 0 1 0x89 1 true 11 8) i B.2).2 = s9 at *
  have l11 := xpatchHere_len B.1 i s9
  generalize (Jit.jexec (Jit.patchHere B.1) i s9).2 = s10 at *
  have l12 := xg_emit_len 0 1 0x89 2 false 0 0 i s10
  generalize (Jit.jexec (Jit.emit 0 1 0x89 2 false 0 0) i s10).2 = s11 at *
  have l13 := Jit.xgrow_branchFwd none i s11
  generalize Jit.jexec (Jit.branchFwd none) i s11 = D at *
  have l14 := Jit.xgrow_callHelper 10 i (Jit.jexec (Jit.patchAll ms) i D.2).2
  have l15 := xpatchAll_len ms i D.2
  omega

variable [G : EngineGS]

/-- The three 32-bit cells of `gen_set_prop`'s `miss[]` array at `c`. -/
abbrev xspCells (c : Addr) : IP :=
  iprop(∃ w0 w1 w2 : BitVec 32, ptsN (c + BitVec.ofNat 64 (4 * 0)) (.own 1) rwPerm 4 w0 ∗
    ptsN (c + BitVec.ofNat 64 (4 * 1)) (.own 1) rwPerm 4 w1 ∗
    ptsN (c + BitVec.ofNat 64 (4 * 2)) (.own 1) rwPerm 4 w2)

variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds branch_fwd_spec.Stmt]
  [SafeJIT.Holds xrealloc_spec.Stmt] [SafeJIT.Holds call_helper_spec.Stmt]

set_option maxHeartbeats 32000000 in
/-- `0x40fc81`–`0x40fe9c`: from the return of `gen_ic_check` to the `store_stack` call. -/
theorem xsp_mid {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {G0 : Vector (BitVec 64) 16} {a b d : Nat} (hm : 45 ≤ m)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40fc81#64) (h4 : (f .GPR)[4]! = c) (hal : c.toNat % 16 = 0)
    (hk : ∀ i ∈ calleeSaved, i ≠ 14 → (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j)
    (h14 : G0[14]! = 3#64) (h0 : (f .GPR)[0]!.setWidth 32 = 3#32)
    (hms : ∀ g ∈ [a, b, d], g + 4 ≤ s.buf.length) (hl : s.buf.length + 1024 < 2 ^ 29) :
    ⊢ codeAt 0x40fc00#64 vsobj_xspCode -∗ gP e Φ -∗ xgW e m c s -∗
      ptsN (c + 4#64 + BitVec.ofNat 64 (4 * 0)) (.own 1) rwPerm 4 (BitVec.ofNat 32 a) -∗
      ptsN (c + 4#64 + BitVec.ofNat 64 (4 * 1)) (.own 1) rwPerm 4 (BitVec.ofNat 32 b) -∗
      ptsN (c + 4#64 + BitVec.ofNat 64 (4 * 2)) (.own 1) rwPerm 4 (BitVec.ofNat 32 d) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40fe9c#64 ∧ (f' .GPR)[4]! = c ∧
          ∀ i ∈ calleeSaved, i ≠ 13 → (f' .GPR)[i]! = G0[i]!⌝ -∗
        xspCells (c + 4#64) -∗ xgW e m c (xspMid [a, b, d] e.i s) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW C0 C1 C2 K
  simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false, forall_eq_or_imp, forall_eq] at hms
  obtain ⟨ha, hb, hd⟩ := hms
  dsimp only [xspMid]
  -- `LOAD32 RCX RSI IC_SLOT`, `LOAD T1 T0 OB_SLOTS`
  iapply (xsp_e1 (e := e) (Φ := Φ) (E := E) (m := m) (G0 := G0) (by omega) hcfg hrip h4 hal hk h3 h14 h0
    (by omega)) $$ Hc HP HW
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ HW
  have l1 := xg_emit_len 0 0 0x8b 1 true 6 0x14 e.i s
  have m1 := Jit.xmono_emit 0 0 0x8b 1 true 6 0x14 e.i s
  generalize hs1 : (Jit.jexec (Jit.emit 0 0 0x8b 1 true 6 0x14) e.i s).2 = s1 at *
  have l2 := xg_emit_len 0 1 0x8b 10 true 11 0x10 e.i s1
  have m2 := Jit.xmono_emit 0 1 0x8b 10 true 11 0x10 e.i s1
  generalize hS1 : (Jit.jexec (Jit.emit 0 1 0x8b 10 true 11 0x10) e.i s1).2 = S1 at *
  -- `SHIFTI SHL RCX 3`
  iapply (xsp_e2 (e := e) (Φ := Φ) (E := E) (m := m) (G0 := G0) (by omega) hcfg1 hrip1 h41 hal hk1 h3
    (by omega)) $$ Hc HP HW
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ HW
  have l3 := xg_emit_len 0 1 0xc1 4 false 1 0 e.i S1
  have m3 := Jit.xmono_emit 0 1 0xc1 4 false 1 0 e.i S1
  generalize hS2 : (Jit.jexec (Jit.emit 0 1 0xc1 4 false 1 0) e.i S1).2 = S2 at *
  iapply (xsp_s (e := e) (Φ := Φ) (E := E) (m := m) (G0 := G0) (by omega) hcfg2 hrip2 h42 hk2 h3
    (by omega)) $$ Hc HP HW
  iintro %f3 %⟨⟨hcfg3, hrip3, h43, hk3⟩, hR3⟩ HW
  have l4 : ({ S2 with buf := S2.buf ++ [3#8] } : Jit.JS).buf.length = S2.buf.length + 1 := by simp
  generalize hS3 : ({ S2 with buf := S2.buf ++ [3#8] } : Jit.JS) = S3 at *
  -- `ALU ADD 1 T1 RCX`, `STORE T1 0 RDX`
  iapply (xsp_e4 (e := e) (Φ := Φ) (E := E) (m := m) (G0 := G0) (by omega) hcfg3 hrip3 h43 hal hk3 h3 hR3
    (by omega)) $$ Hc HP HW
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ HW
  have l5 := xg_emit_len 0 1 1 1 false 10 0 e.i S3
  have m5 := Jit.xmono_emit 0 1 1 1 false 10 0 e.i S3
  generalize hs4 : (Jit.jexec (Jit.emit 0 1 1 1 false 10 0) e.i S3).2 = s4 at *
  have l6 := xg_emit_len 0 1 0x89 2 true 10 0 e.i s4
  have m6 := Jit.xmono_emit 0 1 0x89 2 true 10 0 e.i s4
  generalize hS4 : (Jit.jexec (Jit.emit 0 1 0x89 2 true 10 0) e.i s4).2 = S4 at *
  -- `LOAD RCX RSI IC_NEXT`, `TEST`
  iapply (xsp_e5 (e := e) (Φ := Φ) (E := E) (m := m) (G0 := G0) (by omega) hcfg4 hrip4 h44 hal hk4 h3
    (by omega)) $$ Hc HP HW
  iintro %f5 %⟨hcfg5, hrip5, h45, hk5⟩ HW
  have l7 := xg_emit_len 0 1 0x8b 1 true 6 8 e.i S4
  have m7 := Jit.xmono_emit 0 1 0x8b 1 true 6 8 e.i S4
  generalize hs5 : (Jit.jexec (Jit.emit 0 1 0x8b 1 true 6 8) e.i S4).2 = s5 at *
  have l8 := xg_emit_len 0 1 0x85 1 false 1 0 e.i s5
  have m8 := Jit.xmono_emit 0 1 0x85 1 false 1 0 e.i s5
  generalize hS5 : (Jit.jexec (Jit.emit 0 1 0x85 1 false 1 0) e.i s5).2 = S5 at *
  -- `same = branchFwd E`, `STORE T0 OB_SHAPE RCX`, `patchHere same`
  iapply (xsp_e6 (e := e) (Φ := Φ) (E := E) (m := m) (G0 := G0) (by omega) hcfg5 hrip5 h45 hal hk5 h3
    (by omega)) $$ Hc HP HW
  iintro %f6 %⟨hcfg6, hrip6, h46, hk6⟩ HW
  have lb := Jit.xgrow_branchFwd (some 4) e.i S5
  have mb := Jit.xmono_branchFwd (some 4) e.i S5
  generalize hB : Jit.jexec (Jit.branchFwd (some 4)) e.i S5 = B at *
  have l9 := xg_emit_len 0 1 0x89 1 true 11 8 e.i B.2
  have m9 := Jit.xmono_emit 0 1 0x89 1 true 11 8 e.i B.2
  generalize hs6 : (Jit.jexec (Jit.emit 0 1 0x89 1 true 11 8) e.i B.2).2 = s6 at *
  have l10 := xpatchHere_len B.1 e.i s6
  generalize hS7 : (Jit.jexec (Jit.patchHere B.1) e.i s6).2 = S7 at *
  -- `MOV RAX RDX`, `done = jumpFwd`
  have g3 : (G0.set! 13 (BitVec.ofNat 64 B.1))[3]! = e.j := by
    rw [vector_set!_getElem!_ne _ _ _ _ (by decide), h3]
  have g14 : (G0.set! 13 (BitVec.ofNat 64 B.1))[14]! = 3#64 := by
    rw [vector_set!_getElem!_ne _ _ _ _ (by decide), h14]
  iapply (xsp_e7 (e := e) (Φ := Φ) (E := E) (m := m) (G0 := G0.set! 13 (BitVec.ofNat 64 B.1)) (by omega)
    hcfg6 hrip6 h46 hal hk6 g3 g14 (by omega)) $$ Hc HP HW
  iintro %f7 %⟨hcfg7, hrip7, h47, hk7⟩ HW
  have l11 := xg_emit_len 0 1 0x89 2 false 0 0 e.i S7
  have m11 := Jit.xmono_emit 0 1 0x89 2 false 0 0 e.i S7
  generalize hs8 : (Jit.jexec (Jit.emit 0 1 0x89 2 false 0 0) e.i S7).2 = s8 at *
  have lD := Jit.xgrow_branchFwd none e.i s8
  have mD := Jit.xmono_branchFwd none e.i s8
  have pD := Jit.xbf_pos none e.i s8
  generalize hD : Jit.jexec (Jit.branchFwd none) e.i s8 = D at *
  generalize hG7 : (G0.set! 13 (BitVec.ofNat 64 B.1)).set! 13 (BitVec.ofNat 64 D.1) = G7 at *
  have k13 : ∀ i ∈ calleeSaved, i ≠ 13 → G7[i]! = G0[i]! := by
    intro i hi h13; rw [← hG7, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h13),
      vector_set!_getElem!_ne _ _ _ _ (Ne.symm h13)]
  -- the `patch_here` loop
  iapply (vsobj_xsp_loop (e := e) (Φ := Φ) (E := E) (m := m) (c := c) (s := D.2) hcfg7 hrip7
    (by rw [hk7 3 (by decide), k13 3 (by decide) (by decide), h3]) h47
    (by rw [hk7 14 (by decide), k13 14 (by decide) (by decide), h14])
    (by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false]; rintro g (rfl|rfl|rfl) <;> omega))
    $$ Hc C0 C1 C2 HW
  iintro %f8 %⟨hcfg8, hrip8, hk8⟩ C0 C1 C2 HW
  have lP := xpatchAll_len [a, b, d] e.i D.2
  generalize hS9 : (Jit.jexec (Jit.patchAll [a, b, d]) e.i D.2).2 = S9 at *
  -- `call_helper(H_SET_PROP)`, `patch_here(done)`
  have hk8' : ∀ i ∈ calleeSaved, (f8 .GPR)[i]! = G7[i]! := by
    intro i hi
    rw [← hk7 i hi]
    apply hk8
    simp only [calleeSaved, xgpKeep, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi ⊢
    omega
  iapply (xsp_t (e := e) (Φ := Φ) (E := E) (m := m) (c := c) (G0 := G7)
    (by omega) hcfg8 hrip8 (by rw [hk8 4 (by decide), h47]) hal hk8'
    (by rw [k13 3 (by decide) (by decide), h3]) (by rw [← hG7]; exact vector_set!_getElem!_self _ _ _ (by decide))
    (by omega) (by omega)) $$ Hc HP HW
  iintro %f9 %⟨hcfg9, hrip9, h49, hk9⟩ HW
  iapply K $$ %f9 %⟨hcfg9, hrip9, h49, fun i hi h13 => by rw [hk9 i hi, k13 i hi h13]⟩ [C0 C1 C2] HW
  iexists _, _, _
  iframe

end SafeJIT.X86.Sep
