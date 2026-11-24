/-
`primary_postfix` (`0x402620`): the calls of `accept`, `expect`, `emit_const`,
`parse_prec_inner` and `syntax_error` from the body, and the join point `0x40267b` (an rvalue).
-/
import SafeJIT.X86.Sep.CompPPB
import SafeJIT.X86.Sep.CompPPrec

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

theorem pp_G (hn : n ≤ 1000) (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) :
    2192 ≤ G0[4]!.toNat := by unfold ppS at hsl; omega

/-- The continuation after a call from the body. -/
abbrev ppRet (f f2 : Regs) (a : Addr) (G0 : Vector (BitVec 64) 16) : Prop :=
  Cfg f2 ∧ f2 .RIP = a + 5 ∧ (f2 .GPR)[4]! = G0[4]! - 120 ∧
    ∀ j ∈ calleeSaved, (f2 .GPR)[j]! = (f .GPR)[j]!

section accept
variable [SafeJIT.Holds SafeJIT.X86.Sep.accept_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A call `accept(c, w)` from the body. -/
theorem pp_accept {p : Perm} {w : List Byte} (hp : p.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30) {a : Addr}
    (hc : (a, 0x402180#64) ∈ ppCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h7 : (f .GPR)[7]! = G0[7]!) :
    ⊢ codeAt 0x402620#64 ppCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      □ cstrQ (f .GPR)[6]! .discard p w -∗ ppLo G0 n -∗ cpVarsF fa -∗ rtWorld -∗
      cTkX G0[7]! src bs -∗
      (∀ f2, ⌜ppRet f f2 a G0⌝ -∗ ppLo G0 n -∗ cpVarsF fa -∗ rtWorld -∗ cTkX G0[7]! src bs -∗
        WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hsrc #Hw Lo HV HW HT K
  have hm : 246 ≤ ppS n - 32 := by unfold ppS at *; omega
  have hG := pp_G hn hsl
  iapply (pp_call (E := E) (Φ := Φ) hn hsl 246 hm hc hcfg hrip h4) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr Lo
  have M := accept_spec (E := E) (Φ := Φ) (ra := a + 5) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (src := src) (bs := bs) (p := p) (s := w) hcfg' hrip' rfl hp
    (by rw [h4']; bv_omega) (by rw [h4']; bv_omega) hbs
  rw [h4', hk' 7 (by decide), hk' 6 (by decide), h7] at M
  ihave Hsp := slots_mv (b := G0[4]! - 128 - 1968) (by bv_omega) $$ Hsp
  iapply M $$ HC HΦ Hsrc Hw Hsp HW HV HT Hr
  iintro %f2 %⟨hcfg2, hrip2, hsp2, hcs2⟩ ⟨Hsp, HW, HV, HT⟩ Hr
  ihave Hsp := slots_mv (b := G0[4]! - 128 - BitVec.ofNat 64 (8 * 246)) (by bv_omega) $$ Hsp
  ihave Lo := Lo $$ Hsp Hr
  iapply K $$ %f2 %⟨hcfg2, hrip2, ?_, ?_⟩ Lo HV HW HT
  · rw [hsp2]; bv_omega
  · intro j hj
    rw [hcs2 j hj, hk' j (by rintro rfl; simp at hj)]

end accept

section expect
variable [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A call `expect(c, w)` from the body. -/
theorem pp_expect {p : Perm} {w : List Byte} (hp : p.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hw : w.length < 2 ^ 32) {a : Addr}
    (hc : (a, 0x402330#64) ∈ ppCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h7 : (f .GPR)[7]! = G0[7]!) (h6 : (f .GPR)[6]! ≠ 0) :
    ⊢ codeAt 0x402620#64 ppCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      □ cstrQ (f .GPR)[6]! .discard p w -∗ ppLo G0 n -∗ cpVarsF fa -∗ rtWorld -∗
      cTkX G0[7]! src bs -∗
      (∀ f2, ⌜ppRet f f2 a G0⌝ -∗ ppLo G0 n -∗ cpVarsF fa -∗ rtWorld -∗ cTkX G0[7]! src bs -∗
        WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hsrc #Hw Lo HV HW HT K
  have hm : 246 ≤ ppS n - 32 := by unfold ppS at *; omega
  have hG := pp_G hn hsl
  iapply (pp_call (E := E) (Φ := Φ) hn hsl 246 hm hc hcfg hrip h4) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr Lo
  have M := expect_spec (E := E) (Φ := Φ) (ra := a + 5) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (src := src) (bs := bs) (p := p) (s := w) hcfg' hrip' rfl hp
    (by rw [h4']; bv_omega) (by rw [h4']; bv_omega) hbs (by rw [hk' 6 (by decide)]; exact h6) hw hsrc
  rw [h4', hk' 7 (by decide), hk' 6 (by decide), h7] at M
  ihave Hsp := slots_mv (b := G0[4]! - 128 - 1968) (by bv_omega) $$ Hsp
  iapply M $$ HC HΦ Hsrc Hw Hsp HW HV HT Hr
  iintro %f2 %⟨hcfg2, hrip2, hsp2, hcs2⟩ ⟨Hsp, HW, HV, HT⟩ Hr
  ihave Hsp := slots_mv (b := G0[4]! - 128 - BitVec.ofNat 64 (8 * 246)) (by bv_omega) $$ Hsp
  ihave Lo := Lo $$ Hsp Hr
  iapply K $$ %f2 %⟨hcfg2, hrip2, ?_, ?_⟩ Lo HV HW HT
  · rw [hsp2]; bv_omega
  · intro j hj
    rw [hcs2 j hj, hk' j (by rintro rfl; simp at hj)]

end expect

section ec
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_const_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A call `emit_const(c, v)` from the body: one more value on the stack. -/
theorem pp_ec (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000) (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) {a : Addr}
    (hc : (a, 0x401f20#64) ∈ ppCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h7 : (f .GPR)[7]! = G0[7]!) {e : Em}
    (hok : ExprOk e0 e opn 0) :
    ⊢ codeAt 0x402620#64 ppCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ valOk (f .GPR)[6]! -∗
      ppLo G0 n -∗ cpVarsF fa -∗ rtWorld -∗ pStX G0[7]! src bs s e ls -∗
      (∀ f2 e', ⌜ppRet f f2 a G0 ∧ ExprOk e0 e' opn 1⌝ -∗ ppLo G0 n -∗ cpVarsF fa -∗ rtWorld -∗
        pStX G0[7]! src bs s e' ls -∗ WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hv Lo HV HW HP K
  have hm : 238 ≤ ppS n - 32 := by unfold ppS at *; omega
  have hG := pp_G hn hsl
  iapply (pp_call (E := E) (Φ := Φ) hn hsl 238 hm hc hcfg hrip h4) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr Lo
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  unfold lvCs
  icases Hcs with ⟨%cs, %hcs, Hcs⟩
  ihave ⟨%hcl, Hcs⟩ := csAt_len $$ Hcs
  have M := emit_const_spec (E := E) (Φ := Φ) (ra := a + 5) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (s := s) (e := e) (cs := cs) hcfg' hrip' rfl
    (by rw [h4']; bv_omega) (by rw [h4']; bv_omega)
  rw [h4', hk' 7 (by decide), hk' 6 (by decide), h7] at M
  ihave Hsp := slots_mv (b := G0[4]! - 128 - 1904) (by bv_omega) $$ Hsp
  iapply M $$ HC HΦ Hv Hcs HV Hsp HW Hfs HE Hr
  iintro %f2 %⟨hcfg2, hrip2, hsp2, hcs2⟩ ⟨%-, Hsp, HW, HV, Hfs, Hcs, HE⟩ Hr
  ihave ⟨%hb1, HE⟩ := emAt_ok $$ HE
  have ok1 := pp_const_ok hok hcs hcl hb1.2 hb1.1
  ihave Hsp := slots_mv (b := G0[4]! - 128 - BitVec.ofNat 64 (8 * 238)) (by bv_omega) $$ Hsp
  ihave Lo := Lo $$ Hsp Hr
  iapply K $$ %f2 %_ %⟨⟨hcfg2, hrip2, ?_, ?_⟩, ok1⟩ Lo HV HW [HT Hfs HE Hcs Hlc]
  · rw [hsp2]; bv_omega
  · intro j hj
    rw [hcs2 j hj, hk' j (by rintro rfl; simp at hj)]
  · rw [emitIns_nc, emitIns_ni, emitIns_nl]
    iframe HT Hfs HE Hlc
    iexists _
    iframe Hcs
    ipureintro; rfl

end ec

section ppi

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A call `parse_prec_inner(c, 1)` from the body, at nesting `n + 1`. -/
theorem pp_ppi (hn : n + 1 ≤ 1000) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {a : Addr}
    (hc : (a, 0x402e50#64) ∈ ppCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h7 : (f .GPR)[7]! = G0[7]!)
    (h6 : (f .GPR)[6]!.setWidth 32 = 1#32) {e : Em} (hinv : e.Inv opn) :
    ⊢ codeAt 0x402620#64 ppCode -∗ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ ppLo G0 n -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
      pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! (n + 1) -∗
      (∀ f2 e', ⌜ppRet f f2 a G0 ∧ ExprOk e e' opn 1⌝ -∗ ppLo G0 n -∗ rtWorld -∗ globalsInv -∗
        cpVarsF fa -∗ pStX G0[7]! src bs s e' ls -∗ nestAt G0[7]! (n + 1) -∗
        WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HPI #HC #HΦ #Hsrc Lo HW HGl HV HP HN K
  have hs := ppS_succ (by omega : n ≤ 1000)
  have hm : ppS (n + 1) ≤ ppS n - 32 := by omega
  have hG := pp_G (by omega) hsl
  iapply (pp_call (E := E) (Φ := Φ) (by omega) hsl (ppS (n + 1)) hm hc hcfg hrip h4) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr Lo
  have M := ppix_use (E := E) (Φ := Φ) (ra := a + 5) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (src := src) (bs := bs) (s := s) (e := e) (opn := opn) (ls := ls)
    (n := n + 1) (prec := 1) hcfg' hrip' rfl h4' (by rw [hk' 7 (by decide), h7]) (by bv_omega)
    (by unfold ppS at *; bv_omega) (by rw [hk' 6 (by decide), h6]) (by omega) hn hinv hbs hsrc
  iapply M $$ HPI HC HΦ Hsrc Hsp HW HGl HV HP HN Hr
  iintro %f2 %⟨hcfg2, hrip2, hsp2, hcs2⟩ ⟨Hsp, HQ⟩ Hr
  unfold ppiPost
  icases HQ with ⟨%e', %hok, HW, HGl, HV, HP, HN⟩
  ihave Lo := Lo $$ Hsp Hr
  iapply K $$ %f2 %e' %⟨⟨hcfg2, hrip2, ?_, ?_⟩, hok⟩ Lo HW HGl HV HP HN
  · rw [hsp2]; bv_omega
  · intro j hj
    rw [hcs2 j hj, hk' j (by rintro rfl; simp at hj)]

end ppi

section err
variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A call `syntax_error(msg)` from the body. -/
theorem pp_err_lit {w : List Byte} (hn : n ≤ 1000) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) {a : Addr}
    (hc : (a, 0x401350#64) ∈ ppCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (hs : RoHas (f .GPR)[7]! (w ++ [0])) (h0 : 0 ∉ w)
    (h37 : 37 ∉ w) :
    ⊢ codeAt 0x402620#64 ppCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ ppLo G0 n -∗ cpVarsF fa -∗
      rtWorld -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ Lo HV HW
  have hm : 224 ≤ ppS n - 32 := by unfold ppS at *; omega
  have hG := pp_G hn hsl
  iapply (pp_call (E := E) (Φ := Φ) hn hsl 224 hm hc hcfg hrip h4) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr -
  have M := syntax_error_lit (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) (s := w) hcfg'
    hrip' (by rw [h4']; bv_omega) (by rw [h4']; bv_omega) (by rw [hk' 7 (by decide)]; exact hs) h0
    h37
  rw [h4'] at M
  ihave Hsp := slots_mv (b := G0[4]! - 128 - 1792) (by bv_omega) $$ Hsp
  iapply M $$ HC HV Hsp HW HΦ

end err

/-! ## The join point `0x40267b`: an rvalue -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x40267b`: the expression is an rvalue (`kd = 0`, `i = 0`); go to the postfix loop. -/
theorem pp_k0 {e : Em} (hok : ExprOk e0 e opn 1) {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x40267b#64) (h3 : (f .GPR)[3]! = G0[7]!) (h4 : (f .GPR)[4]! = G0[4]! - 120) :
    ⊢ codeAt 0x402620#64 ppCode -∗ □ ppH E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗
      ppFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ ppLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #IH HF Lo HW HGl HV HP HN
  generalize hG : f .GPR = Gr at *
  xstep Hc
  xstep Hc
  ihave #Hpn : □ lvPN 0#32 0 $$ []
  · imodintro; unfold lvPN; ileft; ipureintro; decide
  iapply IH $$ %f %e %0#32 %0 %⟨hcfg, hrip, ?_, ?_, ?_, ?_, by simpa [lvW] using hok, ?_⟩ Hpn HF Lo HW HGl HV HP HN
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne,
    vector_set!_getElem!_self])
  all_goals try assumption
  all_goals try rfl
  all_goals try bv_decide
  · exact ⟨by decide, Or.inl rfl, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

end

end SafeJIT.X86.Sep
