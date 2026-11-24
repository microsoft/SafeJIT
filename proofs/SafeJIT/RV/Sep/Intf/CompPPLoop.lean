import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.CompPPAdv
import SafeJIT.RV.Sep.Intf.CompIdent
import SafeJIT.RV.Sep.Intf.CompPropName
import SafeJIT.Sep.Model.CompPPLoop

/-! The interface of `SafeJIT.Sep.CompPPLoop`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
open Em

/-! ## Pure facts -/

macro "nset" : tactic => `(tactic| first | decide |
  (simp only [Em.IsSet, Op.SET_LOCAL, Op.SET_GLOBAL]; omega))
omit G HG in
theorem ins_ok {e0 e : Em} {opn : List (Nat × Nat)} {k op po pu : Nat} {args : List (BitVec 8)}
    (h : ExprOk e0 e opn k) (hop : op < Op.COUNT) (hnj : ¬ IsJmp op)
    (hargs : args.length = opArgBytes op) (heff : effOf op args = (po, pu)) (hpo : po ≤ k)
    (hm : (e.emitIns op po pu args).maxSp ≤ 30000) (hL : (e.emitIns op po pu args).len ≤ 65535)
    (hc : op = Op.CONST → u16l args < e.nconsts)
    (hl : op = Op.GET_LOCAL ∨ op = Op.SET_LOCAL → u16l args < e.nlocals)
    (hg : op = Op.GET_GLOBAL ∨ op = Op.SET_GLOBAL → u16l args < 4096)
    (hns : ¬ IsSet op ∨ ¬ (e.byte (e.len - 1) = Op.INC ∨ e.byte (e.len - 1) = Op.DEC) := by
      exact Or.inl (by nset))
    (hp : op = Op.GET_PROP ∨ op = Op.SET_PROP → u16l args < e.nics := by nprop) :
    ExprOk e0 (e.emitIns op po pu args) opn (k - po + pu) := by
  obtain ⟨X, I, hs, hn, -⟩ := h
  obtain ⟨I', X'⟩ := e.emitIns_inv' I hop hnj hargs heff (by omega) hm hL hc hl hg hp
  have h256 : op < 256 := Nat.lt_trans hop (by decide)
  refine ⟨X.trans X', I', by rw [emitIns_sp]; omega, by rw [emitIns_nl]; exact hn, Or.inl ?_⟩
  rcases hns with h | h
  · exact eI_popSafe _ h256 h
  · exact eI_popSafe' _ h256 h
omit G HG in
theorem lvLoad_ok {e0 e : Em} {opn : List (Nat × Nat)} {kd : BitVec 32} {i : Nat}
    (h : ExprOk e0 e opn (lvW kd)) (hlv : LvC e kd i)
    (hm : (lvLoad e kd i).maxSp ≤ 30000) (hL : (lvLoad e kd i).len ≤ 65535) :
    ExprOk e0 (lvLoad e kd i) opn 1 := by
  obtain ⟨hi, hk, hl, hg⟩ := hlv
  obtain ⟨u1, u2, -, -⟩ := eff_u16 i
  have hu := u16l_u16b i (by omega)
  rcases hk with k | k | k | k | k <;> subst k
  · exact h
  · simp only [lvLoad, if_true] at hm hL ⊢
    have := ins_ok (k := 0) h (by decide) (by decide) rfl u1 (Nat.zero_le _) hm hL (by nop)
      (fun _ => by rw [hu]; exact hl rfl) (by nop)
    simpa using this
  · simp only [lvLoad, show ((2#32 : BitVec 32) = 1#32) = False by decide, if_false, if_true] at hm hL ⊢
    have := ins_ok (k := 0) h (by decide) (by decide) rfl u2 (Nat.zero_le _) hm hL (by nop) (by nop)
      (fun _ => by rw [hu]; exact hg rfl)
    simpa using this
  · simp only [lvLoad, show ((3#32 : BitVec 32) = 1#32) = False by decide,
      show ((3#32 : BitVec 32) = 2#32) = False by decide, if_false, if_true] at hm hL ⊢
    have := ins_ok (k := 2) h (by decide) (by decide) rfl (by decide) (by decide) hm hL (by nop) (by nop) (by nop)
    simpa using this
  · obtain ⟨p1, p2, -⟩ := eff_prop e.nics
    simp only [lvLoad, show ((4#32 : BitVec 32) = 1#32) = False by decide,
      show ((4#32 : BitVec 32) = 2#32) = False by decide, show ((4#32 : BitVec 32) = 3#32) = False by decide,
      if_false, if_true] at hm hL ⊢
    split
    · simp only [ee_ins, *, if_true] at hm hL ⊢
      have := ins_ok (k := lvW 4#32) h (by decide) (by decide) rfl p1 (by decide) hm hL (by nop) (by nop) (by nop)
      simpa [lvW] using this
    · simp only [*, if_false] at hm hL ⊢
      have := ins_ok (k := lvW 4#32) h.bump (by decide) (by decide) rfl p2 (by decide) hm hL (by nop) (by nop)
        (by nop) (hp := fun _ => Nat.lt_succ_of_le (u16l_le _))
      simpa [lvW, Op.GET_PROP] using this
omit G HG in
theorem ppr_cl {x v w : Nat → BitVec 64} {L : List Nat} (h : PPR x v) (hc : Clobbers v w L)
    (hL : ∀ j ∈ L, j ∈ ppL ∧ j ≠ 2 ∧ j ≠ 8) : PPR x w := by
  obtain ⟨h1, e2, e8⟩ := h
  refine ⟨fun k hk => ?_, ?_, ?_⟩
  · rw [hc k (fun hk' => hk (hL k hk').1)]; exact h1 k hk
  · rw [hc 2 (fun h' => (hL 2 h').2.1 rfl)]; exact e2
  · rw [hc 8 (fun h' => (hL 8 h').2.2 rfl)]; exact e8
omit G HG in
theorem pp_cl_ext {v u w : Nat → BitVec 64} {L L' : List Nat} (h1 : Clobbers v u L) (h2 : Clobbers u w L')
    (h : ∀ j ∈ L', j ∈ L) : Clobbers v w L :=
  h1.trans (h2.mono h)

/-! ## The loop -/

omit G HG in
theorem nest_img : (postText.drop 496).take ((cMsg "nesting too deep").length + 1) =
    cMsg "nesting too deep" ++ [0] := by
  decide +kernel
omit G HG in
theorem true_img : (postText.drop 448).take ((cMsg "true").length + 1) = cMsg "true" ++ [0] := by
  decide +kernel
omit G HG in
theorem false_img : (postText.drop 456).take ((cMsg "false").length + 1) = cMsg "false" ++ [0] := by
  decide +kernel
omit G HG in
theorem null_img : (postText.drop 464).take ((cMsg "null").length + 1) = cMsg "null" ++ [0] := by
  decide +kernel
omit G HG in
theorem undef_img : (postText.drop 472).take ((cMsg "undefined").length + 1) = cMsg "undefined" ++ [0] := by
  decide +kernel
omit G HG in
theorem lpar_img : (postText.drop 488).take ((cMsg "(").length + 1) = cMsg "(" ++ [0] := by
  decide +kernel
omit G HG in
theorem lbrace_img : (postText.drop 552).take ((cMsg "{").length + 1) = cMsg "{" ++ [0] := by
  decide +kernel
omit G HG in
theorem lbrk_img : (postText.drop 528).take ((cMsg "[").length + 1) = cMsg "[" ++ [0] := by
  decide +kernel
omit G HG in
theorem comma_img : (postText.drop 536).take ((cMsg ",").length + 1) = cMsg "," ++ [0] := by
  decide +kernel
omit G HG in
theorem const_ok {e0 e : Em} {opn : List (Nat × Nat)} {cs : List (BitVec 64)} {val : BitVec 64}
    (h : ExprOk e0 e opn 0) (hn : e.nconsts = cs.length) (hl : cs.length ≤ 65535)
    (hm : (({ e with nconsts := (addC cs val).length } : Em).emitIns Op.CONST 0 1
      (Em.u16b (cs.idxOf val))).maxSp ≤ 30000)
    (hL : (({ e with nconsts := (addC cs val).length } : Em).emitIns Op.CONST 0 1
      (Em.u16b (cs.idxOf val))).len ≤ 65535) :
    ExprOk e0 (({ e with nconsts := (addC cs val).length } : Em).emitIns Op.CONST 0 1
      (Em.u16b (cs.idxOf val))) opn 1 := by
  have ha := addC_idx cs val
  have h' := ok_nc (k := (addC cs val).length) h (by omega)
  have hu := u16l_u16b (cs.idxOf val) (by omega)
  have := ins_ok h' (by decide) (by decide) rfl (eff_const _) (Nat.le_refl _) hm hL
    (fun _ => by rw [hu]; exact ha.1) (by nop) (by nop)
  simpa using this
theorem globalsInv_props : globalsInv ⊢ propsInv ∗ (propsInv -∗ globalsInv) := by
  unfold globalsInv globalsAt
  iintro ⟨%ns, %rest, %vals, %h, A, B, C, #D, #E, P, S, L⟩
  isplitl [P]; · iexact P
  iintro P; iexists ns, rest, vals; isplitr; · ipureintro; exact h
  iframe; isplitr; · iexact D
  iexact E
section pp
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * (ppW n - 24) ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0) (hals : s.toNat % 8 = 0)
  (hbs : bs.length ≤ 2 ^ 30) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hn : n ≤ 1000)
include hx0 hgp hsp hsl hal hals hbs hsrc hn

/-- `4000179c`: enter the postfix loop with the lvalue `kd` in `s2` and `i` in `s5`. -/
spec_theorem pp_join {v g : Nat → BitVec 64} {e' : Em} {kd : BitVec 32} {i : Nat}
    (R : PPR x v) (hF : FB f g) (h18 : v 18 = kd.setWidth 64) (h21 : v 21 = BitVec.ofNat 64 i)
    (hok : ExprOk e e' opn (lvW kd)) (hc : LvC e' kd i) (h4 : kd ≠ 4#32) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e' ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x88#64, v, g⟩) {{ Φ }}

/-- `40001794`: a non-lvalue value was pushed; enter the postfix loop with `LV_NONE`. -/
spec_theorem pp_none {v g : Nat → BitVec 64} {e' : Em} (R : PPR x v) (hF : FB f g) (hok : ExprOk e e' opn 1) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e' ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x80#64, v, g⟩) {{ Φ }}

/-- `40001d54`: a number literal. -/
spec_theorem pp_num {v g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} {t2 : Tok}
    (R : PPR x v) (h10 : v 10 = x 10) (hF : FB f g) (hinv : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ lxAt (x 10) src bs o ln -∗ tokW (x 10 + 32#64) -∗
      tokAt (x 10 + 80#64) src bs t2 -∗ psRest (x 10) s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x630#64, v, g⟩) {{ Φ }}

/-- `40001cc4`: a string literal. -/
spec_theorem pp_str {v g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} {t2 : Tok} {str : Addr} {sb : List Byte}
    (R : PPR x v) (h10 : v 10 = x 10) (hF : FB f g) (hinv : e.Inv opn) (h18 : v 18 = str)
    (h21 : v 21 = (BitVec.ofNat 32 sb.length).signExtend 64) (hsb : sb.length ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      □ bytesQ str .discard rwPerm (sb ++ [0]) -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ lxAt (x 10) src bs o ln -∗ tokW (x 10 + 32#64) -∗
      tokAt (x 10 + 80#64) src bs t2 -∗ psRest (x 10) s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x5a0#64, v, g⟩) {{ Φ }}

/-- `&primary_postfix+0x6c`: the constant `1` (`true`/`false`/`null`/`undefined`). -/
spec_theorem pp_true {v g : Nat → BitVec 64} (R : PPR x v) (hF : FB f g) (hinv : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x6c#64, v, g⟩) {{ Φ }}

/-- `&primary_postfix+0x6bc`: the constant `0` (`true`/`false`/`null`/`undefined`). -/
spec_theorem pp_false {v g : Nat → BitVec 64} (R : PPR x v) (hF : FB f g) (hinv : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x6bc#64, v, g⟩) {{ Φ }}

/-- `&primary_postfix+0x120`: the constant `2` (`true`/`false`/`null`/`undefined`). -/
spec_theorem pp_null {v g : Nat → BitVec 64} (R : PPR x v) (hF : FB f g) (hinv : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x120#64, v, g⟩) {{ Φ }}

/-- `&primary_postfix+0x744`: the constant `3` (`true`/`false`/`null`/`undefined`). -/
spec_theorem pp_undef {v g : Nat → BitVec 64} (R : PPR x v) (hF : FB f g) (hinv : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x744#64, v, g⟩) {{ Φ }}

/-- `accept(c, s)` with `s` in the read-only image, from `primary_postfix`'s body. -/
spec_theorem pp_acc {v g : Nat → BitVec 64} (j : Nat) (str : List Byte)
    (himg : (postText.drop j).take (str.length + 1) = str ++ [0]) (hj : j ≤ postTextLen) (h0 : 0 ∉ str)
    (R : PPR x v) (h10 : v 10 = x 10) (h11 : v 11 = &_etext#64 + BitVec.ofNat 64 j) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ ppLo x n -∗ rtWorld -∗ cpVarsF fa -∗
      cTk (x 10) src bs -∗
      (∀ w g', ⌜Clobbers v w callerSaved ∧ FKeep g g'⌝ -∗ ppLo x n -∗ rtWorld -∗ cpVarsF fa -∗
        cTk (x 10) src bs -∗ WP (AExpr.run ⟨v 1 &&& 18446744073709551614#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&accept#64, v, g⟩) {{ Φ }}

/-- `40001e1c`: a parenthesized expression `( e )`. -/
spec_theorem pp_paren {v g : Nat → BitVec 64} (R : PPR x v) (hF : FB f g) (hinv : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x6f8#64, v, g⟩) {{ Φ }}

/-- `40001ea0`: an array literal (after `s2 := 0`) `[e, ...]`. -/
spec_theorem pp_arr {v g : Nat → BitVec 64} (R : PPR x v) (hF : FB f g) (hinv : e.Inv opn) (h18 : v 18 = 0#64) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x774#64, v, g⟩) {{ Φ }}

end pp

end SafeJIT.Sep
