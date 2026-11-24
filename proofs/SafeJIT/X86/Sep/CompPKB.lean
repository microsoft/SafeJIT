/-
`parse_prec_inner` (`0x402e50`): the calls from the body (`accept`, `expect`, `emit_const`,
`parse_prec_inner`, `syntax_error`, the emitters, `strlen`, `strncmp`, `mk_number`, `load_lv`,
`emit_op`, `increment`, `primary_postfix`) and the nesting counter.
-/
import SafeJIT.X86.Sep.CompPKA
import SafeJIT.X86.Sep.Intf.CompInc

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

/-! ## Emitted code -/

/-- A binary operator on the top two of `k ≥ 2` values. -/
theorem pk_binK_ok {e0 e : Em} {opn : List (Nat × Nat)} {k op : Nat} (h : ExprOk e0 e opn k)
    (hk : 2 ≤ k) (ho : 8 ≤ op) (ho' : op ≤ 26)
    (hm : (e.emitOpEffect op 2 1).maxSp ≤ 30000) (hL : (e.emitOpEffect op 2 1).len ≤ 65535) :
    ExprOk e0 (e.emitOpEffect op 2 1) opn (k - 1) := by
  obtain ⟨f1, f2, f3, f4, -, -, f7, f8, f9, f10, f11⟩ := bin_eff ⟨op, by omega⟩ ho
  have := oins_ok (args := []) h f2 f3 f4.symm f1 hk hm hL
    (fun h => absurd h f7) (fun h => h.elim (absurd · f8) (absurd · f9))
    (fun h => h.elim (absurd · f10) (absurd · f11))
  rwa [show k - 2 + 1 = k - 1 by omega] at this

theorem pk_bin_pp : ∀ m : Fin 27, 8 ≤ m.val → cPops m.val = 2 ∧ cPushes m.val = 1 := by
  decide +kernel

theorem pk_jif_pp : cPops 34 = 1 ∧ cPushes 34 = 0 ∧ cPops 35 = 1 ∧ cPushes 35 = 0 := by
  decide +kernel

/-- `load_lv` on an lvalue of kind `kd` on top of `k ≥ lvW kd` values. -/
theorem pk_lvLoadK_ok {e0 e : Em} {opn : List (Nat × Nat)} {kd : BitVec 32} {i k : Nat}
    (h : ExprOk e0 e opn k) (hw : lvW kd ≤ k) (hlv : LvC e kd i)
    (hm : (lvLoad e kd i).maxSp ≤ 30000) (hL : (lvLoad e kd i).len ≤ 65535) :
    ExprOk e0 (lvLoad e kd i) opn (k - lvW kd + 1) := by
  obtain ⟨hi, hk, hl, hg⟩ := hlv
  obtain ⟨u1, u2, -, -⟩ := eff_u16 i
  have hu := u16l_u16b i (by omega)
  rcases hk with k' | k' | k' | k' | k' <;> subst k'
  · have : lvLoad e 0#32 i = e := by unfold lvLoad; simp
    rw [this]; simp only [lvW, if_true] at hw ⊢; rwa [Nat.sub_add_cancel hw]
  · simp only [lvLoad, if_true] at hm hL ⊢
    have := oins_ok (k := k) h (by decide) (by decide) rfl u1 (Nat.zero_le _) hm hL (by onop)
      (fun _ => by rw [hu]; exact hl rfl) (by onop)
    simpa [lvW] using this
  · simp only [lvLoad, show ((2#32 : BitVec 32) = 1#32) = False by decide, if_false, if_true] at hm hL ⊢
    have := oins_ok (k := k) h (by decide) (by decide) rfl u2 (Nat.zero_le _) hm hL (by onop) (by onop)
      (fun _ => by rw [hu]; exact hg rfl)
    simpa [lvW] using this
  · have hw' : 2 ≤ k := by simpa [lvW] using hw
    simp only [lvLoad, show ((3#32 : BitVec 32) = 1#32) = False by decide,
      show ((3#32 : BitVec 32) = 2#32) = False by decide, if_false, if_true] at hm hL ⊢
    have := oins_ok (k := k) h (by decide) (by decide) rfl (by decide) hw' hm hL (by onop)
      (by onop) (by onop)
    simpa [lvW] using this
  · have hw' : 1 ≤ k := by simpa [lvW] using hw
    obtain ⟨p1, p2, -⟩ := eff_prop e.nics
    simp only [lvLoad, show ((4#32 : BitVec 32) = 1#32) = False by decide,
      show ((4#32 : BitVec 32) = 2#32) = False by decide, show ((4#32 : BitVec 32) = 3#32) = False by decide,
      if_false, if_true] at hm hL ⊢
    split
    · simp only [ee_ins, *, if_true] at hm hL ⊢
      have := oins_ok (k := k) h (by decide) (by decide) rfl p1 hw' hm hL (by onop)
        (by onop) (by onop)
      simpa [lvW] using this
    · simp only [*, if_false] at hm hL ⊢
      have := oins_ok (k := k) h.bump (by decide) (by decide) rfl p2 hw' hm hL
        (by onop) (by onop) (by onop) (hp := fun _ => Nat.lt_succ_of_le (u16l_le _))
      simpa [lvW, Op.GET_PROP] using this

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

section accept
variable [SafeJIT.Holds SafeJIT.X86.Sep.accept_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A call `accept(c, w)` from the body. -/
theorem pk_accept {p : Perm} {w : List Byte} (hp : p.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30) {a : Addr}
    (hc : (a, 0x402180#64) ∈ pkCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h7 : (f .GPR)[7]! = G0[7]!) :
    ⊢ codeAt 0x402e50#64 pkCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      □ cstrQ (f .GPR)[6]! .discard p w -∗ pkLo G0 n -∗ cpVarsF fa -∗ rtWorld -∗
      cTkX G0[7]! src bs -∗
      (∀ f2, ⌜ppRet f f2 a G0⌝ -∗ pkLo G0 n -∗ cpVarsF fa -∗ rtWorld -∗ cTkX G0[7]! src bs -∗
        WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hsrc #Hw Lo HV HW HT K
  have hm : 246 ≤ ppS n - 16 := by unfold ppS at *; omega
  have hG := pk_G hn hsl
  iapply (pk_call (E := E) (Φ := Φ) hn hsl 246 hm hc hcfg hrip h4) $$ Hc Lo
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
theorem pk_expect {p : Perm} {w : List Byte} (hp : p.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hw : w.length < 2 ^ 32) {a : Addr}
    (hc : (a, 0x402330#64) ∈ pkCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h7 : (f .GPR)[7]! = G0[7]!) (h6 : (f .GPR)[6]! ≠ 0) :
    ⊢ codeAt 0x402e50#64 pkCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      □ cstrQ (f .GPR)[6]! .discard p w -∗ pkLo G0 n -∗ cpVarsF fa -∗ rtWorld -∗
      cTkX G0[7]! src bs -∗
      (∀ f2, ⌜ppRet f f2 a G0⌝ -∗ pkLo G0 n -∗ cpVarsF fa -∗ rtWorld -∗ cTkX G0[7]! src bs -∗
        WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hsrc #Hw Lo HV HW HT K
  have hm : 246 ≤ ppS n - 16 := by unfold ppS at *; omega
  have hG := pk_G hn hsl
  iapply (pk_call (E := E) (Φ := Φ) hn hsl 246 hm hc hcfg hrip h4) $$ Hc Lo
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
theorem pk_ec (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000) (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) {a : Addr}
    (hc : (a, 0x401f20#64) ∈ pkCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h7 : (f .GPR)[7]! = G0[7]!) {e : Em}
    (hok : ExprOk e0 e opn 0) :
    ⊢ codeAt 0x402e50#64 pkCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ valOk (f .GPR)[6]! -∗
      pkLo G0 n -∗ cpVarsF fa -∗ rtWorld -∗ pStX G0[7]! src bs s e ls -∗
      (∀ f2 e', ⌜ppRet f f2 a G0 ∧ ExprOk e0 e' opn 1⌝ -∗ pkLo G0 n -∗ cpVarsF fa -∗ rtWorld -∗
        pStX G0[7]! src bs s e' ls -∗ WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hv Lo HV HW HP K
  have hm : 238 ≤ ppS n - 16 := by unfold ppS at *; omega
  have hG := pk_G hn hsl
  iapply (pk_call (E := E) (Φ := Φ) hn hsl 238 hm hc hcfg hrip h4) $$ Hc Lo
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
/-- A call `parse_prec_inner(c, prec)` from the body, at nesting `n + 1`. -/
theorem pk_ppi {prec : Nat} (hp : prec ≤ 13) (hn : n + 1 ≤ 1000) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {a : Addr}
    (hc : (a, 0x402e50#64) ∈ pkCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h7 : (f .GPR)[7]! = G0[7]!)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 prec) {e : Em} (hinv : e.Inv opn) :
    ⊢ codeAt 0x402e50#64 pkCode -∗ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ pkLo G0 n -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
      pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! (n + 1) -∗
      (∀ f2 e', ⌜ppRet f f2 a G0 ∧ ExprOk e e' opn 1⌝ -∗ pkLo G0 n -∗ rtWorld -∗ globalsInv -∗
        cpVarsF fa -∗ pStX G0[7]! src bs s e' ls -∗ nestAt G0[7]! (n + 1) -∗
        WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HPI #HC #HΦ #Hsrc Lo HW HGl HV HP HN K
  have hs := ppS_succ (by omega : n ≤ 1000)
  have hm : ppS (n + 1) ≤ ppS n - 16 := by omega
  have hG := pk_G (by omega) hsl
  iapply (pk_call (E := E) (Φ := Φ) (by omega) hsl (ppS (n + 1)) hm hc hcfg hrip h4) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr Lo
  have M := ppix_use (E := E) (Φ := Φ) (ra := a + 5) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (src := src) (bs := bs) (s := s) (e := e) (opn := opn) (ls := ls)
    (n := n + 1) (prec := prec) hcfg' hrip' rfl h4' (by rw [hk' 7 (by decide), h7]) (by bv_omega)
    (by unfold ppS at *; bv_omega) (by rw [hk' 6 (by decide), h6]) hp hn hinv hbs hsrc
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
theorem pk_err_lit {w : List Byte} (hn : n ≤ 1000) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) {a : Addr}
    (hc : (a, 0x401350#64) ∈ pkCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (hs : RoHas (f .GPR)[7]! (w ++ [0])) (h0 : 0 ∉ w)
    (h37 : 37 ∉ w) :
    ⊢ codeAt 0x402e50#64 pkCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ pkLo G0 n -∗ cpVarsF fa -∗
      rtWorld -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ Lo HV HW
  have hm : 224 ≤ ppS n - 16 := by unfold ppS at *; omega
  have hG := pk_G hn hsl
  iapply (pk_call (E := E) (Φ := Φ) hn hsl 224 hm hc hcfg hrip h4) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr -
  have M := syntax_error_lit (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) (s := w) hcfg'
    hrip' (by rw [h4']; bv_omega) (by rw [h4']; bv_omega) (by rw [hk' 7 (by decide)]; exact hs) h0
    h37
  rw [h4'] at M
  ihave Hsp := slots_mv (b := G0[4]! - 128 - 1792) (by bv_omega) $$ Hsp
  iapply M $$ HC HV Hsp HW HΦ

end err


section nest
variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `++c->nesting > 1000`: fail with "nesting too deep" (`0x40372c`), else go on (at `b`). -/
theorem pk_nest_inc (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) {a b : Addr}
    (ha : (a = 0x402fe9#64 ∧ b = 0x403003#64) ∨ (a = 0x40303c#64 ∧ b = 0x403056#64) ∨
      (a = 0x4030c7#64 ∧ b = 0x4030e1#64) ∨ (a = 0x40311e#64 ∧ b = 0x403138#64) ∨
      (a = 0x40325c#64 ∧ b = 0x403276#64) ∨ (a = 0x40330b#64 ∧ b = 0x403325#64) ∨
      (a = 0x403469#64 ∧ b = 0x403483#64) ∨ (a = 0x4034af#64 ∧ b = 0x4034c9#64) ∨
      (a = 0x4034fc#64 ∧ b = 0x403516#64))
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a) (h5 : (f .GPR)[5]! = G0[7]!)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) :
    ⊢ codeAt 0x402e50#64 pkCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ pkLo G0 n -∗ cpVarsF fa -∗
      rtWorld -∗ nestAt G0[7]! n -∗
      (∀ f2, ⌜Cfg f2 ∧ f2 .RIP = b ∧ n + 1 ≤ 1000 ∧
          ∀ j, j ≠ 0 → (f2 .GPR)[j]! = (f .GPR)[j]!⌝ -∗
        pkLo G0 n -∗ cpVarsF fa -∗ rtWorld -∗ nestAt G0[7]! (n + 1) -∗
        WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ Lo HV HW HN K
  generalize hG : f .GPR = Gr at *
  unfold nestAt
  rw [ptsN_eq_bytes 4 (G0[7]! + 136#64)]
  have h1 : BitVec.ofNat 32 (n + 1) ≤ 1001#32 := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; show n + 1 ≤ 1001; omega
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    xstep Hc with HN (v := BitVec.ofNat 32 n)
    all_goals try rw [h5]
    all_goals try pside4
    have s1 := hgpr
    xstep Hc
    have s2 := hgpr
    xstep Hc with HN writes (bytesOf 4 (BitVec.ofNat 32 (n + 1)))
    all_goals try rw [h5]
    all_goals try pside4
    all_goals try (simp (disch := decide) only [gpr32, s2, s1, vector_set!_getElem!_self]; rw [ppr_inc]; pside4)
    have s3 := hgpr
    xstep Hc
    have s4 := hgpr
    xstep Hc
    have s5 := hgpr
    split at hrip <;> rename_i hz <;>
      simp (disch := decide) only [gpr32, s4, s3, s2, s1, vector_set!_getElem!_self, Functions.RAX,
        ppr_inc] at hz
    · -- "nesting too deep"
      xstep Hc
      xstep Hc
      iapply (pk_err_lit (w := cMsg "nesting too deep") hn hal hsl (a := 0x403733#64) (by decide)
        hcfg hrip (by kept (by first | exact h4 | (rw [s2, s1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4)))
        (by oreg; exact nest_msg) (by decide) (by decide)) $$ Hc HC HΦ Lo HV HW
    · have hn1 : n + 1 ≤ 1000 := by
        have := ppr_le h1 hz; rw [BitVec.le_def] at this; simp at this; omega
      ihave HN := ptsN_of_bytes $$ HN
      iapply K $$ %f %⟨hcfg, hrip, hn1, ?_⟩ Lo HV HW HN
      intro j hj
      simp (disch := omega) only [s5, s4, s3, s2, s1, vector_set!_getElem!_ne]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `--c->nesting` (at `a`, then `a + 7`). -/
theorem pk_nest_dec {a : Addr}
    (ha : a = 0x403010#64 ∨ a = 0x403063#64 ∨ a = 0x4030ee#64 ∨ a = 0x403145#64 ∨ a = 0x403281#64 ∨
      a = 0x403337#64 ∨ a = 0x4033e6#64 ∨ a = 0x403497#64 ∨ a = 0x4034d6#64 ∨ a = 0x403523#64)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a) (h5 : (f .GPR)[5]! = G0[7]!) (_hn : n + 1 ≤ 1000) :
    ⊢ codeAt 0x402e50#64 pkCode -∗ nestAt G0[7]! (n + 1) -∗
      (∀ f2, ⌜Cfg f2 ∧ f2 .RIP = a + 7 ∧ f2 .GPR = f .GPR⌝ -∗ nestAt G0[7]! n -∗
        WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HN K
  generalize hG : f .GPR = Gr at *
  unfold nestAt
  ihave HN := ppr_bytes $$ HN
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    xstep Hc with HN writes (bytesOf 4 (BitVec.ofNat 32 n)) (v := BitVec.ofNat 32 (n + 1))
    all_goals try (rw [h5])
    all_goals try pside4
    · rw [show BitVec.ofNat 32 (n + 1) - 1#32 = BitVec.ofNat 32 n by
        apply BitVec.eq_of_toNat_eq; simp; omega]
      pside4
    ihave HN := ptsN_of_bytes $$ HN
    iapply K $$ %f %⟨hcfg, hrip, ?_⟩ HN
    first | exact hG | (rw [hgpr]) | rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x4033bc`: as `pk_nest_inc`, with `ebx = ecx - 2` in between. -/
theorem pk_nest_inc2 (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4033bc#64) (h5 : (f .GPR)[5]! = G0[7]!)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) :
    ⊢ codeAt 0x402e50#64 pkCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ pkLo G0 n -∗ cpVarsF fa -∗
      rtWorld -∗ nestAt G0[7]! n -∗
      (∀ f2, ⌜Cfg f2 ∧ f2 .RIP = 0x4033d9#64 ∧ n + 1 ≤ 1000 ∧
          (∀ j, j ≠ 0 → j ≠ 3 → (f2 .GPR)[j]! = (f .GPR)[j]!) ∧
          (f2 .GPR)[3]!.setWidth 32 = ((f .GPR)[1]! - 2#64).setWidth 32⌝ -∗
        pkLo G0 n -∗ cpVarsF fa -∗ rtWorld -∗ nestAt G0[7]! (n + 1) -∗
        WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ Lo HV HW HN K
  generalize hG : f .GPR = Gr at *
  unfold nestAt
  rw [ptsN_eq_bytes 4 (G0[7]! + 136#64)]
  have h1 : BitVec.ofNat 32 (n + 1) ≤ 1001#32 := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; show n + 1 ≤ 1001; omega
  xstep Hc with HN (v := BitVec.ofNat 32 n)
  all_goals try rw [h5]
  all_goals try pside4
  have s1 := hgpr
  xstep Hc
  have s0 := hgpr
  xstep Hc
  have s2 := hgpr
  xstep Hc with HN writes (bytesOf 4 (BitVec.ofNat 32 (n + 1)))
  all_goals try rw [h5]
  all_goals try pside4
  all_goals try (simp (disch := decide) only [gpr32, s2, s0, s1, vector_set!_getElem!_self,
    vector_set!_getElem!_ne]; rw [ppr_inc]; pside4)
  have s3 := hgpr
  xstep Hc
  have s4 := hgpr
  xstep Hc
  have s5 := hgpr
  split at hrip <;> rename_i hz <;>
    simp (disch := decide) only [gpr32, s4, s3, s2, s0, s1, vector_set!_getElem!_self,
      vector_set!_getElem!_ne, Functions.RAX, ppr_inc] at hz
  · -- "nesting too deep"
    xstep Hc
    xstep Hc
    iapply (pk_err_lit (w := cMsg "nesting too deep") hn hal hsl (a := 0x403733#64) (by decide)
      hcfg hrip (by kept (by first | exact h4 | (rw [s2, s0, s1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4)))
      (by oreg; exact nest_msg) (by decide) (by decide)) $$ Hc HC HΦ Lo HV HW
  · have hn1 : n + 1 ≤ 1000 := by
      have := ppr_le h1 hz; rw [BitVec.le_def] at this; simp at this; omega
    ihave HN := ptsN_of_bytes $$ HN
    iapply K $$ %f %⟨hcfg, hrip, hn1, ?_, ?_⟩ Lo HV HW HN
    · intro j hj hj3
      simp (disch := omega) only [s5, s4, s3, s2, s0, s1, vector_set!_getElem!_ne]
    · simp (disch := decide) only [s5, s4, s3, s2, s0, s1, vector_set!_getElem!_ne,
        vector_set!_getElem!_self]
      exact (by intro x; bv_decide : ∀ x : BitVec 64,
        BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (x + 18446744073709551614#64))) =
          BitVec.setWidth 32 (x - 2#64)) _

end nest

section eoe
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A call `emit_op_effect(c, op, pops, pushes)` from the body. -/
theorem pk_eoe {e : Em} {op pops pushes : Nat} (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) {a : Addr}
    (hc : (a, 0x401a80#64) ∈ pkCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h7 : (f .GPR)[7]! = G0[7]!)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 pops)
    (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 pushes) (hop : op < 256) (hpo : pops ≤ e.sp)
    (hpu : pushes ≤ 4) :
    ⊢ codeAt 0x402e50#64 pkCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ pkLo G0 n -∗ cpVarsF fa -∗
      rtWorld -∗ ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      (∀ f2, ⌜ppRet f f2 a G0 ∧ e.sp - pops + pushes ≤ 30000⌝ -∗ pkLo G0 n -∗ cpVarsF fa -∗
        rtWorld -∗ ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗
        emAt s (e.emitOpEffect op pops pushes) -∗ WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ Lo HV HW Hfs HE K
  have hm : 232 ≤ ppS n - 16 := by unfold ppS at *; omega
  have hG := pk_G hn hsl
  iapply (pk_call (E := E) (Φ := Φ) hn hsl 232 hm hc hcfg hrip h4) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr Lo
  have M := emit_op_effect_spec (E := E) (Φ := Φ) (ra := a + 5) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (s := s) (e := e) (op := op) (pops := pops) (pushes := pushes)
    hcfg' hrip' rfl (by rw [h4']; bv_omega) (by rw [h4']; bv_omega)
    (by rw [hk' 6 (by decide)]; exact h6) (by rw [hk' 2 (by decide)]; exact h2)
    (by rw [hk' 1 (by decide)]; exact h1) hop hpo hpu
  rw [h4', hk' 7 (by decide), h7] at M
  ihave Hsp := slots_mv (b := G0[4]! - 128 - 1856) (by bv_omega) $$ Hsp
  iapply M $$ HC HΦ HV Hsp HW Hfs HE Hr
  iintro %f2 %⟨hcfg2, hrip2, hsp2, hcs2⟩ ⟨%hb, Hsp, HW, HV, Hfs, HE⟩ Hr
  ihave Hsp := slots_mv (b := G0[4]! - 128 - BitVec.ofNat 64 (8 * 232)) (by bv_omega) $$ Hsp
  ihave Lo := Lo $$ Hsp Hr
  iapply K $$ %f2 %⟨⟨hcfg2, hrip2, ?_, ?_⟩, hb⟩ Lo HV HW Hfs HE
  · rw [hsp2]; bv_omega
  · intro j hj
    rw [hcs2 j hj, hk' j (by rintro rfl; simp at hj)]

end eoe

section eb
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_em.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A call `emit_byte(fs, b)` from the body. -/
theorem pk_eb {e : Em} (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) {a : Addr}
    (hc : (a, 0x4019c0#64) ∈ pkCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) :
    ⊢ codeAt 0x402e50#64 pkCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ pkLo G0 n -∗ cpVarsF fa -∗
      rtWorld -∗ emAt (f .GPR)[7]! e -∗
      (∀ f2, ⌜ppRet f f2 a G0⌝ -∗ pkLo G0 n -∗ cpVarsF fa -∗ rtWorld -∗
        emAt (f .GPR)[7]! (e.emitByte ((f .GPR)[6]!.setWidth 8)) -∗
        WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ Lo HV HW HE K
  have hm : 228 ≤ ppS n - 16 := by unfold ppS at *; omega
  have hG := pk_G hn hsl
  iapply (pk_call (E := E) (Φ := Φ) hn hsl 228 hm hc hcfg hrip h4) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr Lo
  have M := emit_byte_em (E := E) (Φ := Φ) (ra := a + 5) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (e := e) hcfg' hrip' rfl (by rw [h4']; bv_omega)
    (by rw [h4']; bv_omega)
  rw [h4', hk' 7 (by decide), hk' 6 (by decide)] at M
  ihave Hsp := slots_mv (b := G0[4]! - 128 - 1824) (by bv_omega) $$ Hsp
  iapply M $$ HC HΦ HV Hsp HW HE Hr
  iintro %f2 %⟨hcfg2, hrip2, hsp2, hcs2⟩ ⟨Hsp, HW, HV, HE⟩ Hr
  ihave Hsp := slots_mv (b := G0[4]! - 128 - BitVec.ofNat 64 (8 * 228)) (by bv_omega) $$ Hsp
  ihave Lo := Lo $$ Hsp Hr
  iapply K $$ %f2 %⟨hcfg2, hrip2, ?_, ?_⟩ Lo HV HW HE
  · rw [hsp2]; bv_omega
  · intro j hj
    rw [hcs2 j hj, hk' j (by rintro rfl; simp at hj)]

end eb

section str
variable [SafeJIT.Holds SafeJIT.X86.Sep.strncmp_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A call `strlen(p)` from the body, `p` a C string in `.rodata`. -/
theorem pk_strlen {pw : Addr} {ps : List Byte} (hro : RoHas pw (ps ++ [0])) (hp0 : 0 ∉ ps)
    (hn : n ≤ 1000) (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) {a : Addr}
    (hc : (a, 0x40adc0#64) ∈ pkCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h7 : (f .GPR)[7]! = pw) :
    ⊢ codeAt 0x402e50#64 pkCode -∗ □ cCtx pm fa fn -∗ pkLo G0 n -∗
      (∀ f2, ⌜ppRet f f2 a G0 ∧ (f2 .GPR)[0]! = BitVec.ofNat 64 ps.length⌝ -∗ pkLo G0 n -∗
        WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC Lo K
  ihave #Hps := lx_ro (pm := pm) (fa := fa) (fn := fn) hro $$ HC
  ihave %hpm := lx_pm' $$ HC
  ihave #Ht := lx_text' $$ HC
  iapply (pk_call (E := E) (Φ := Φ) hn hsl 0 (by omega) hc hcfg hrip h4) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr Lo
  have M := strlen_spec (E := E) (Φ := Φ) (ra := a + 5) (dq' := .own 1) (pm' := rwPerm)
    (dq := .discard) (pm := pm) (s := ps) hcfg' hrip' hp0 hpm rfl
  rw [h4', hk' 7 (by decide), h7] at M
  iapply M $$ Ht Hps Hr
  iintro %f2 %⟨hcfg2, hrip2, hg2⟩ - Hr
  ihave Lo := Lo $$ Hsp Hr
  iapply K $$ %f2 %⟨⟨hcfg2, hrip2, ?_, ?_⟩, ?_⟩ Lo
  · rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  · intro j hj
    rw [hg2, vector_set!_getElem!_ne _ _ _ _ (by rintro rfl; simp [calleeSaved] at hj),
      vector_set!_getElem!_ne _ _ _ _ (by rintro rfl; simp [calleeSaved] at hj),
      hk' j (by rintro rfl; simp [calleeSaved] at hj)]
  · rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A call `strncmp(src + off, p, len)` from the body, `p` a C string in `.rodata`. -/
theorem pk_strncmp {pw : Addr} {ps : List Byte} (hro : RoHas pw (ps ++ [0])) (hp0 : 0 ∉ ps)
    {off len : Nat} (hoff : off ≤ bs.length)
    (hn : n ≤ 1000) (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) {a : Addr}
    (hc : (a, 0x40ae30#64) ∈ pkCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h7 : (f .GPR)[7]! = src + BitVec.ofNat 64 off)
    (h6 : (f .GPR)[6]! = pw) (h2 : (f .GPR)[2]!.toNat = len) :
    ⊢ codeAt 0x402e50#64 pkCode -∗ □ cCtx pm fa fn -∗ □ cstrQ src .discard rwPerm bs -∗
      pkLo G0 n -∗
      (∀ f2, ⌜ppRet f f2 a G0⌝ -∗ pkLo G0 n -∗ WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #Hsrc Lo K
  ihave #Hps := lx_ro (pm := pm) (fa := fa) (fn := fn) hro $$ HC
  ihave %hpm := lx_pm' $$ HC
  ihave #Ht := lx_text' $$ HC
  ihave #Hd := cstr_dropQ off hoff $$ Hsrc
  iunfold cstrQ at Hd
  icases Hd with ⟨%h0a, #Hd⟩
  iapply (pk_call (E := E) (Φ := Φ) hn hsl 0 (by omega) hc hcfg hrip h4) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr Lo
  have M := strncmp_spec (E := E) (Φ := Φ) (ra := a + 5) (dq' := .own 1) (pm' := rwPerm)
    (dqa := .discard) (dqb := .discard) (pa := rwPerm) (pb := pm) (sa := bs.drop off) (sb := ps)
    (n := len) hcfg' hrip' h0a hp0 (by rw [hk' 2 (by decide), h2]) rfl hpm rfl
  rw [h4', hk' 7 (by decide), hk' 6 (by decide), h7, h6] at M
  iapply M $$ Ht Hd Hps Hr
  iintro %f2 %⟨hcfg2, hrip2, r0, r1, r8, hg2, -⟩ - - Hr
  ihave Lo := Lo $$ Hsp Hr
  iapply K $$ %f2 %⟨hcfg2, hrip2, ?_, ?_⟩ Lo
  · rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  · intro j hj
    have hj0 : j ≠ 0 := by rintro rfl; simp [calleeSaved] at hj
    have hj1 : j ≠ 1 := by rintro rfl; simp [calleeSaved] at hj
    have hj8 : j ≠ 8 := by rintro rfl; simp [calleeSaved] at hj
    have hj4 : j ≠ 4 := by rintro rfl; simp [calleeSaved] at hj
    rw [hg2, vector_set!_getElem!_ne _ _ _ _ hj4.symm, vector_set!_getElem!_ne _ _ _ _ hj8.symm,
      vector_set!_getElem!_ne _ _ _ _ hj1.symm, vector_set!_getElem!_ne _ _ _ _ hj0.symm, hk' j hj4]

end str

section mk
variable [SafeJIT.Holds SafeJIT.X86.Sep.mk_number_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A call `mk_number(d)` from the body. -/
theorem pk_mk (hn : n ≤ 1000) (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) {a : Addr}
    (hc : (a, 0x4061e0#64) ∈ pkCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) :
    ⊢ codeAt 0x402e50#64 pkCode -∗ □ cCtx pm fa fn -∗ pkLo G0 n -∗
      (∀ f2, ⌜ppRet f f2 a G0 ∧ IsNum (f2 .GPR)[0]!⌝ -∗ pkLo G0 n -∗
        WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC Lo K
  ihave #HR := cCtx_rt $$ HC
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HM := rtCtx_mk $$ HR
  ihave #Ht := lx_text' $$ HC
  iapply (pk_call (E := E) (Φ := Φ) hn hsl 0 (by omega) hc hcfg hrip h4) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr Lo
  have M := mk_number_spec (E := E) (Φ := Φ) (ra := a + 5) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) hcfg' hrip' rfl hpm
  rw [h4'] at M
  iapply M $$ Ht HM Hr
  iintro %f2 %⟨hcfg2, hrip2, hsp2, hcs2⟩ %hv Hr
  ihave Lo := Lo $$ Hsp Hr
  iapply K $$ %f2 %⟨⟨hcfg2, hrip2, ?_, ?_⟩, hv⟩ Lo
  · rw [hsp2]; bv_omega
  · intro j hj
    rw [hcs2 j hj, hk' j (by rintro rfl; simp at hj)]

end mk

section llv
variable [SafeJIT.Holds SafeJIT.X86.Sep.load_lv_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A call `load_lv(c, lv)` from the body. -/
theorem pk_llv {e : Em} {kd : BitVec 32} {i : Nat} (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) {a : Addr}
    (hc : (a, 0x4023e0#64) ∈ pkCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h7 : (f .GPR)[7]! = G0[7]!)
    (hk : (f .GPR)[6]!.extractLsb' 0 32 = kd)
    (hi : (f .GPR)[6]!.extractLsb' 32 32 = BitVec.ofNat 32 i)
    (hok : ExprOk e0 e opn (lvW kd)) (hlv : LvC e kd i) :
    ⊢ codeAt 0x402e50#64 pkCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ lvPN kd i -∗ pkLo G0 n -∗
      rtWorld -∗ cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗
      (∀ f2, ⌜ppRet f f2 a G0 ∧ ExprOk e0 (lvLoad e kd i) opn 1⌝ -∗ pkLo G0 n -∗ rtWorld -∗
        cpVarsF fa -∗ pStX G0[7]! src bs s (lvLoad e kd i) ls -∗
        WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hpn Lo HW HV HPs K
  have hm : 241 ≤ ppS n - 16 := by unfold ppS at *; omega
  have hG := pk_G hn hsl
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  iapply (pk_call (E := E) (Φ := Φ) hn hsl 241 hm hc hcfg hrip h4) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr Lo
  have M := load_lv_spec (E := E) (Φ := Φ) (ra := a + 5) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (s := s) (e := e) (kd := kd) (i := i)
    hcfg' hrip' rfl (by rw [h4']; bv_omega) (by rw [h4']; bv_omega)
    (by rw [hk' 6 (by decide)]; exact hk) (by rw [hk' 6 (by decide)]; exact hi) hlv.1
    (fun h => by have := hok.2.2.1; subst h; simp [lvW] at this; omega)
    (fun h => by have := hok.2.2.1; subst h; simp [lvW] at this; omega)
  rw [h4', hk' 7 (by decide), h7] at M
  ihave Hsp := slots_mv (b := G0[4]! - 128 - 1928) (by bv_omega) $$ Hsp
  iapply M $$ HC HΦ Hpn Hcs HV Hsp HW Hfs HE Hr
  iintro %f2 %⟨hcfg2, hrip2, hsp2, hcs2⟩ ⟨Hsp, HW, HV, Hfs, HE, Hcs⟩ Hr
  ihave ⟨%hb1, HE⟩ := emAt_ok $$ HE
  ihave Hsp := slots_mv (b := G0[4]! - 128 - BitVec.ofNat 64 (8 * 241)) (by bv_omega) $$ Hsp
  ihave Lo := Lo $$ Hsp Hr
  iapply K $$ %f2 %⟨⟨hcfg2, hrip2, ?_, ?_⟩, ppp_lvLoad_ok hok hlv hb1.2 hb1.1⟩ Lo HW HV
    [HT Hfs HE Hcs Hlc]
  · rw [hsp2]; bv_omega
  · intro j hj
    rw [hcs2 j hj, hk' j (by rintro rfl; simp at hj)]
  · rw [lvLoad_nl]; isplitl [HT]; · iexact HT
    isplitl [Hfs]; · iexact Hfs
    isplitl [HE]; · iexact HE
    isplitl [Hcs]; · iexact Hcs
    iexact Hlc

end llv

section eop
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A call `emit_op(c, op)` from the body. -/
theorem pk_eop {e : Em} {op : Nat} (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) {a : Addr}
    (hc : (a, 0x401b00#64) ∈ pkCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h7 : (f .GPR)[7]! = G0[7]!)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op) (hop : op < 256) (hpo : cPops op ≤ e.sp) :
    ⊢ codeAt 0x402e50#64 pkCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ pkLo G0 n -∗ cpVarsF fa -∗
      rtWorld -∗ ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      (∀ f2, ⌜ppRet f f2 a G0 ∧ e.sp - cPops op + cPushes op ≤ 30000⌝ -∗ pkLo G0 n -∗ cpVarsF fa -∗
        rtWorld -∗ ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗
        emAt s (e.emitOpEffect op (cPops op) (cPushes op)) -∗
        WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ Lo HV HW Hfs HE K
  have hm : 233 ≤ ppS n - 16 := by unfold ppS at *; omega
  have hG := pk_G hn hsl
  iapply (pk_call (E := E) (Φ := Φ) hn hsl 233 hm hc hcfg hrip h4) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr Lo
  have M := emit_op_spec (E := E) (Φ := Φ) (ra := a + 5) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (s := s) (e := e) (op := op)
    hcfg' hrip' rfl (by rw [h4']; bv_omega) (by rw [h4']; bv_omega)
    (by rw [hk' 6 (by decide)]; exact h6) hop hpo
  rw [h4', hk' 7 (by decide), h7] at M
  ihave Hsp := slots_mv (b := G0[4]! - 128 - 1864) (by bv_omega) $$ Hsp
  iapply M $$ HC HΦ HV Hsp HW Hfs HE Hr
  iintro %f2 %⟨hcfg2, hrip2, hsp2, hcs2⟩ ⟨%hb, Hsp, HW, HV, Hfs, HE⟩ Hr
  ihave Hsp := slots_mv (b := G0[4]! - 128 - BitVec.ofNat 64 (8 * 233)) (by bv_omega) $$ Hsp
  ihave Lo := Lo $$ Hsp Hr
  iapply K $$ %f2 %⟨⟨hcfg2, hrip2, ?_, ?_⟩, hb⟩ Lo HV HW Hfs HE
  · rw [hsp2]; bv_omega
  · intro j hj
    rw [hcs2 j hj, hk' j (by rintro rfl; simp at hj)]

end eop

section incr
variable [SafeJIT.Holds SafeJIT.X86.Sep.increment_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A call `increment(c, lv, b, pre)` from the body. -/
theorem pk_incr {e : Em} {kd : BitVec 32} {i b : Nat} {pre : Bool} (hal : G0[4]!.toNat % 16 = 8)
    (hn : n ≤ 1000) (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) {a : Addr}
    (hc : (a, 0x4024d0#64) ∈ pkCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h7 : (f .GPR)[7]! = G0[7]!)
    (hk : (f .GPR)[6]!.extractLsb' 0 32 = kd)
    (hi : (f .GPR)[6]!.extractLsb' 32 32 = BitVec.ofNat 32 i) (hb : b ≤ 1)
    (h2 : (f .GPR)[2]!.setWidth 8 = BitVec.ofNat 8 b)
    (h1 : (f .GPR)[1]!.setWidth 8 = if pre then 1#8 else 0#8)
    (hok : ExprOk e0 e opn (lvW kd)) (hlv : LvC e kd i) :
    ⊢ codeAt 0x402e50#64 pkCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ lvPN kd i -∗ pkLo G0 n -∗
      rtWorld -∗ cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗
      (∀ f2, ⌜ppRet f f2 a G0 ∧ ExprOk e0 (incr e kd i b pre) opn 1⌝ -∗ pkLo G0 n -∗ rtWorld -∗
        cpVarsF fa -∗ pStX G0[7]! src bs s (incr e kd i b pre) ls -∗
        WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hpn Lo HW HV HPs K
  have hm : 247 ≤ ppS n - 16 := by unfold ppS at *; omega
  have hG := pk_G hn hsl
  have hsp := hok.2.2.1
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  iapply (pk_call (E := E) (Φ := Φ) hn hsl 247 hm hc hcfg hrip h4) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr Lo
  have M := increment_spec (E := E) (Φ := Φ) (ra := a + 5) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (s := s) (e := e) (opn := opn) (kd := kd) (i := i) (b := b)
    (pre := pre) hcfg' hrip' rfl (by rw [h4']; bv_omega) (by rw [h4']; bv_omega)
    (by rw [hk' 6 (by decide)]; exact hk) (by rw [hk' 6 (by decide)]; exact hi) hlv.1 hlv.2.1 hb
    (by rw [hk' 2 (by decide)]; exact h2) (by rw [hk' 1 (by decide)]; exact h1) hok.2.1
    hlv.2.2.1 hlv.2.2.2
    (fun h => by subst h; simp [lvW] at hsp; omega) (fun h => by subst h; simp [lvW] at hsp; omega)
  rw [h4', hk' 7 (by decide), h7] at M
  ihave Hsp := slots_mv (b := G0[4]! - 128 - 1976) (by bv_omega) $$ Hsp
  iapply M $$ HC HΦ Hpn HV Hsp HW Hfs HE Hcs Hr
  iintro %f2 %⟨hcfg2, hrip2, hsp2, hcs2⟩ ⟨%⟨k0, hB⟩, Hsp, HW, HV, Hfs, HE, Hcs⟩ Hr
  ihave ⟨%hb1, HE⟩ := emAt_ok $$ HE
  have ok := pk_incr_ok hok hlv k0 hb hB hb1.2 hb1.1
  ihave Hsp := slots_mv (b := G0[4]! - 128 - BitVec.ofNat 64 (8 * 247)) (by bv_omega) $$ Hsp
  ihave Lo := Lo $$ Hsp Hr
  iapply K $$ %f2 %⟨⟨hcfg2, hrip2, ?_, ?_⟩, ok⟩ Lo HW HV [HT Hfs HE Hcs Hlc]
  · rw [hsp2]; bv_omega
  · intro j hj
    rw [hcs2 j hj, hk' j (by rintro rfl; simp at hj)]
  · rw [show (incr e kd i b pre).nlocals = e.nlocals by rw [ok.2.2.2.1, hok.2.2.2.1]]
    isplitl [HT]; · iexact HT
    isplitl [Hfs]; · iexact Hfs
    isplitl [HE]; · iexact HE
    isplitl [Hcs]; · iexact Hcs
    iexact Hlc

end incr

section pp
variable [SafeJIT.Holds SafeJIT.X86.Sep.pp_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A call `primary_postfix(c)` from the body: an lvalue (in RAX). -/
theorem pk_pp (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000) (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat)
    (hbs : bs.length ≤ 2 ^ 30) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {a : Addr}
    (hc : (a, 0x402620#64) ∈ pkCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h7 : (f .GPR)[7]! = G0[7]!) {e : Em} (hinv : e.Inv opn) :
    ⊢ codeAt 0x402e50#64 pkCode -∗ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ pkLo G0 n -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
      pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
      (∀ f2 e' kd i, ⌜ppRet f f2 a G0 ∧ ExprOk e e' opn (lvW kd) ∧ LvOk (f2 .GPR)[0]! e' kd i⌝ -∗
        □ lvPN kd i -∗ pkLo G0 n -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
        pStX G0[7]! src bs s e' ls -∗ nestAt G0[7]! n -∗
        WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HPI #HC #HΦ #Hsrc Lo HW HGl HV HP HN K
  have hp0 := ppS_ge n
  have hp1 := ppS_le n
  have hG := pk_G hn hsl
  iapply (pk_call (E := E) (Φ := Φ) hn hsl (ppS n - 16) (Nat.le_refl _) hc hcfg hrip h4) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr Lo
  have M := pp_spec (E := E) (Φ := Φ) (ra := a + 5) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (src := src) (bs := bs) (s := s) (e := e) (opn := opn) (ls := ls) (n := n)
    hcfg' hrip' rfl (by rw [h4']; bv_omega) (by rw [h4']; unfold ppS at *; bv_omega) hn hinv hbs hsrc
  rw [h4', hk' 7 (by decide), h7] at M
  iapply M $$ HPI HC HΦ Hsrc Hsp HW HGl HV HP HN Hr
  iintro %f2 %⟨hcfg2, hrip2, hsp2, hcs2⟩ ⟨%e', %kd, %i, %⟨hok, hlv⟩, #Hpn, Hsp, HW, HGl, HV, HP, HN⟩ Hr
  ihave Lo := Lo $$ Hsp Hr
  iapply K $$ %f2 %e' %kd %i %⟨⟨hcfg2, hrip2, ?_, ?_⟩, hok, hlv⟩ Hpn Lo HW HGl HV HP HN
  · rw [hsp2]; bv_omega
  · intro j hj
    rw [hcs2 j hj, hk' j (by rintro rfl; simp at hj)]

end pp
end

end SafeJIT.X86.Sep
