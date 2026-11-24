import SafeJIT.X86.Jit.XG.GetPropD

/-! `gen_get_prop` (`src/x86_64/jit.c`), part E: everything between the `gen_ic_check` call and
the `store_stack` call (`0x40f9fc`–`0x40fba8`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- `Jit.genGetProp` after `genIcCheck` (up to `storeStack`), in the form the segments produce. -/
def xgpMid (ms : List Nat) (i : Jit.JIn) (s : Jit.JS) : Jit.JS :=
  let S1 := (Jit.jexec (Jit.emit 0 1 0x85 1 false 1 0) i (Jit.jexec (Jit.emit 0 1 0x8b 1 true 6 8) i s).2).2
  let B := Jit.jexec (Jit.branchFwd (some 5)) i S1
  let S2 := (Jit.jexec (Jit.emit 0 1 0x8b 11 true 11 0x10) i (Jit.jexec (Jit.emit 0 0 0x8b 1 true 6 0x14) i B.2).2).2
  let S3 := (Jit.jexec (Jit.emit 0 1 0xc1 4 false 1 0) i S2).2
  let S4 : Jit.JS := { S3 with buf := S3.buf ++ [3#8] }
  let S5 := (Jit.jexec (Jit.emit 0 1 0x8b 0 true 11 0) i (Jit.jexec (Jit.emit 0 1 1 1 false 11 0) i S4).2).2
  let D := Jit.jexec (Jit.branchFwd none) i S5
  let S6 := (Jit.jexec (Jit.patchAll (ms ++ [B.1])) i D.2).2
  (Jit.jexec (Jit.patchHere D.1) i (Jit.jexec (Jit.callHelper 9) i S6).2).2

set_option maxRecDepth 100000 in
theorem xgp_hm (pc : Nat) (d : Int) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.genGetProp pc d) i s =
      Jit.jexec (Jit.storeStack 0 (d - 1) 0) i
        (xgpMid (Jit.jexec (Jit.genIcCheck 7 6) i
          (Jit.jexec (Jit.LI 6 (Jit.icAddr i pc)) i (Jit.jexec (Jit.loadStack 7 (d - 1)) i s).2).2).1 i
          (Jit.jexec (Jit.genIcCheck 7 6) i
          (Jit.jexec (Jit.LI 6 (Jit.icAddr i pc)) i (Jit.jexec (Jit.loadStack 7 (d - 1)) i s).2).2).2) := by
  simp only [Jit.genGetProp, Jit.jexec_bind, Jit.SHIFTI, Jit.LOAD32, Jit.LOAD, Jit.ALU, Jit.TEST, Jit.jumpFwd,
    Jit.jexec_put8, Jit.jexec_pure, xgpMid, Jit.CC_NE, Jit.T0, Jit.R11, Jit.RCX, Jit.RSI, Jit.RAX, Jit.RDI,
    Jit.SH_SHL, Jit.IC_NEXT, Jit.IC_SLOT, Jit.OB_SLOTS, Jit.ALU_ADD, Jit.H_GET_PROP, Jit.AT_UNKNOWN]

  rfl

theorem xpatchHere_len (a : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.patchHere a) i s).2.buf.length = s.buf.length := by
  change ((((s.buf.set a _).set (a + 1) _).set (a + 2) _).set (a + 3) _).length = _
  simp

theorem xpatchAll_len : ∀ (gs : List Nat) (i : Jit.JIn) (s : Jit.JS),
    (Jit.jexec (Jit.patchAll gs) i s).2.buf.length = s.buf.length
  | [], _, _ => rfl
  | g :: gs, i, s => by
    change (Jit.jexec (Jit.patchAll gs) i (Jit.jexec (Jit.patchHere g) i s).2).2.buf.length = _
    rw [xpatchAll_len gs, xpatchHere_len]

variable [G : EngineGS]

/-- The four 32-bit cells of `gen_get_prop`'s `miss[]` array at `c`. -/
abbrev xgpCells (c : Addr) : IP :=
  iprop(∃ w0 w1 w2 w3 : BitVec 32, ptsN (c + BitVec.ofNat 64 (4 * 0)) (.own 1) rwPerm 4 w0 ∗
    ptsN (c + BitVec.ofNat 64 (4 * 1)) (.own 1) rwPerm 4 w1 ∗
    ptsN (c + BitVec.ofNat 64 (4 * 2)) (.own 1) rwPerm 4 w2 ∗
    ptsN (c + BitVec.ofNat 64 (4 * 3)) (.own 1) rwPerm 4 w3)

variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds branch_fwd_spec.Stmt]
  [SafeJIT.Holds xrealloc_spec.Stmt] [SafeJIT.Holds call_helper_spec.Stmt]

set_option maxHeartbeats 32000000 in
/-- `0x40f9fc`–`0x40fba8`: from the return of `gen_ic_check` to the `store_stack` call. -/
theorem xgp_mid {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {G0 : Vector (BitVec 64) 16} {a b d : Nat} {w : BitVec 32} (hm : 45 ≤ m)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40f9fc#64) (h4 : (f .GPR)[4]! = c) (hal : c.toNat % 16 = 0)
    (hk : ∀ i ∈ calleeSaved, i ≠ 13 → i ≠ 14 → (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j)
    (h13 : G0[13]! = 3#64) (h14 : G0[14]! = 3#64) (h0 : (f .GPR)[0]!.setWidth 32 = 3#32)
    (hms : ∀ g ∈ [a, b, d], g + 4 ≤ s.buf.length) (hl : s.buf.length + 1024 < 2 ^ 29) :
    ⊢ codeAt 0x40f9a0#64 xgpCode -∗ gP e Φ -∗ xgW e m c s -∗
      ptsN (c + BitVec.ofNat 64 (4 * 0)) (.own 1) rwPerm 4 (BitVec.ofNat 32 a) -∗
      ptsN (c + BitVec.ofNat 64 (4 * 1)) (.own 1) rwPerm 4 (BitVec.ofNat 32 b) -∗
      ptsN (c + BitVec.ofNat 64 (4 * 2)) (.own 1) rwPerm 4 (BitVec.ofNat 32 d) -∗
      ptsN (c + BitVec.ofNat 64 (4 * 3)) (.own 1) rwPerm 4 w -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40fba8#64 ∧ (f' .GPR)[4]! = c ∧
          ∀ i ∈ calleeSaved, i ≠ 12 → (f' .GPR)[i]! = G0[i]!⌝ -∗
        xgpCells c -∗ xgW e m c (xgpMid [a, b, d] e.i s) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW C0 C1 C2 C3 K
  simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false, forall_eq_or_imp, forall_eq] at hms
  obtain ⟨ha, hb, hd⟩ := hms
  dsimp only [xgpMid]
  -- `LOAD RCX RSI IC_NEXT`, `TEST`
  iapply (xgp_e1 (e := e) (Φ := Φ) (E := E) (m := m) (G0 := G0) (by omega) hcfg hrip h4 hal hk h3 h13 h14 h0
    (by omega)) $$ Hc HP HW
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ HW
  have l1 := xg_emit_len 0 1 0x8b 1 true 6 8 e.i s
  have l2 := xg_emit_len 0 1 0x85 1 false 1 0 e.i (Jit.jexec (Jit.emit 0 1 0x8b 1 true 6 8) e.i s).2
  have m1 := Jit.xmono_emit 0 1 0x8b 1 true 6 8 e.i s
  have m2 := Jit.xmono_emit 0 1 0x85 1 false 1 0 e.i (Jit.jexec (Jit.emit 0 1 0x8b 1 true 6 8) e.i s).2
  generalize hS1 : (Jit.jexec (Jit.emit 0 1 0x85 1 false 1 0) e.i
    (Jit.jexec (Jit.emit 0 1 0x8b 1 true 6 8) e.i s).2).2 = S1 at *
  -- `branch_fwd`, `LOAD32`, `LOAD`
  iapply (xgp_e2 (e := e) (Φ := Φ) (E := E) (m := m) (G0 := G0) (wm := w) (by omega) hcfg1 hrip1 h41 hal hk1 h3
    h13 (by omega)) $$ Hc HP HW C3
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ C3 HW
  have lb := Jit.xgrow_branchFwd (some 5) e.i S1
  have mb := Jit.xmono_branchFwd (some 5) e.i S1
  have pb := Jit.xbf_pos (some 5) e.i S1
  generalize hB : Jit.jexec (Jit.branchFwd (some 5)) e.i S1 = B at *
  have l3 := xg_emit_len 0 0 0x8b 1 true 6 0x14 e.i B.2
  have l4 := xg_emit_len 0 1 0x8b 11 true 11 0x10 e.i (Jit.jexec (Jit.emit 0 0 0x8b 1 true 6 0x14) e.i B.2).2
  have m3 := Jit.xmono_emit 0 0 0x8b 1 true 6 0x14 e.i B.2
  have m4 := Jit.xmono_emit 0 1 0x8b 11 true 11 0x10 e.i (Jit.jexec (Jit.emit 0 0 0x8b 1 true 6 0x14) e.i B.2).2
  generalize hS2 : (Jit.jexec (Jit.emit 0 1 0x8b 11 true 11 0x10) e.i
    (Jit.jexec (Jit.emit 0 0 0x8b 1 true 6 0x14) e.i B.2).2).2 = S2 at *
  -- `SHIFTI SHL RCX 3`
  iapply (xgp_e3 (e := e) (Φ := Φ) (E := E) (m := m) (G0 := G0) (by omega) hcfg2 hrip2 h42 hal hk2 h3
    (by omega)) $$ Hc HP HW
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ HW
  have l5 := xg_emit_len 0 1 0xc1 4 false 1 0 e.i S2
  have m5 := Jit.xmono_emit 0 1 0xc1 4 false 1 0 e.i S2
  generalize hS3 : (Jit.jexec (Jit.emit 0 1 0xc1 4 false 1 0) e.i S2).2 = S3 at *
  iapply (xgp_s (e := e) (Φ := Φ) (E := E) (m := m) (G0 := G0) (by omega) hcfg3 hrip3 h43 hk3 h3
    (by omega)) $$ Hc HP HW
  iintro %f4 %⟨⟨hcfg4, hrip4, h44, hk4⟩, hR4⟩ HW
  have l6 : ({ S3 with buf := S3.buf ++ [3#8] } : Jit.JS).buf.length = S3.buf.length + 1 := by simp
  generalize hS4 : ({ S3 with buf := S3.buf ++ [3#8] } : Jit.JS) = S4 at *
  -- `ALU ADD`, `LOAD RAX`
  iapply (xgp_e4 (e := e) (Φ := Φ) (E := E) (m := m) (G0 := G0) (by omega) hcfg4 hrip4 h44 hal hk4 h3 hR4
    (by omega)) $$ Hc HP HW
  iintro %f5 %⟨hcfg5, hrip5, h45, hk5⟩ HW
  have l7 := xg_emit_len 0 1 1 1 false 11 0 e.i S4
  have l8 := xg_emit_len 0 1 0x8b 0 true 11 0 e.i (Jit.jexec (Jit.emit 0 1 1 1 false 11 0) e.i S4).2
  have m7 := Jit.xmono_emit 0 1 1 1 false 11 0 e.i S4
  have m8 := Jit.xmono_emit 0 1 0x8b 0 true 11 0 e.i (Jit.jexec (Jit.emit 0 1 1 1 false 11 0) e.i S4).2
  generalize hS5 : (Jit.jexec (Jit.emit 0 1 0x8b 0 true 11 0) e.i
    (Jit.jexec (Jit.emit 0 1 1 1 false 11 0) e.i S4).2).2 = S5 at *
  -- `jump_fwd`
  iapply (xgp_j (e := e) (Φ := Φ) (E := E) (m := m) (G0 := G0) (by omega) hcfg5 hrip5 h45 hal hk5 h3 h14
    (by omega)) $$ Hc HP HW
  iintro %f6 %⟨hcfg6, hrip6, h46, hk6⟩ HW
  have lD := Jit.xgrow_branchFwd none e.i S5
  have mD := Jit.xmono_branchFwd none e.i S5
  have pD := Jit.xbf_pos none e.i S5
  generalize hD : Jit.jexec (Jit.branchFwd none) e.i S5 = D at *
  have k12 : ∀ i ∈ calleeSaved, i ≠ 12 → (f6 .GPR)[i]! = G0[i]! := by
    intro i hi h12; rw [hk6 i hi, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h12)]
  -- the `patch_here` loop
  iapply (xgp_loop (e := e) (Φ := Φ) (E := E) (m := m) (c := c) (s := D.2) hcfg6 hrip6
    (by rw [k12 3 (by decide) (by decide), h3]) h46 (by rw [k12 13 (by decide) (by decide), h13])
    (by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false]; rintro g (rfl|rfl|rfl|rfl) <;> omega))
    $$ Hc C0 C1 C2 C3 HW
  iintro %f7 %⟨hcfg7, hrip7, hk7⟩ C0 C1 C2 C3 HW
  have lP := xpatchAll_len [a, b, d, B.1] e.i D.2
  rw [show [a, b, d] ++ [B.1] = [a, b, d, B.1] from rfl]
  generalize hS6 : (Jit.jexec (Jit.patchAll [a, b, d, B.1]) e.i D.2).2 = S6 at *
  -- `call_helper(H_GET_PROP)`, `patch_here(done)`
  have hk7' : ∀ i ∈ calleeSaved, (f7 .GPR)[i]! = (G0.set! 12 (BitVec.ofNat 64 D.1))[i]! := by
    intro i hi
    rw [← hk6 i hi]
    apply hk7
    simp only [calleeSaved, xgpKeep, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi ⊢
    omega
  iapply (xgp_t (e := e) (Φ := Φ) (E := E) (m := m) (c := c) (G0 := G0.set! 12 (BitVec.ofNat 64 D.1))
    (by omega) hcfg7 hrip7 (by rw [hk7 4 (by decide), h46]) hal hk7'
    (by rw [vector_set!_getElem!_ne _ _ _ _ (by decide), h3]) (vector_set!_getElem!_self _ _ _ (by decide))
    (by omega) (by omega)) $$ Hc HP HW
  iintro %f8 %⟨hcfg8, hrip8, h48, hk8⟩ HW
  iapply K $$ %f8 %⟨hcfg8, hrip8, h48, fun i hi h12 => by
    rw [hk8 i hi, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h12)]⟩ [C0 C1 C2 C3] HW
  iexists _, _, _, _
  iframe

end SafeJIT.X86.Sep
