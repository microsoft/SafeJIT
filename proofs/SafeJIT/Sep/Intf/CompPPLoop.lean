import SafeJIT.Holds
import SafeJIT.Sep.Intf.CompPPAdv
import SafeJIT.Sep.Intf.CompIdent
import SafeJIT.Sep.Intf.CompPropName

/-! The interface of `SafeJIT.Sep.CompPPLoop`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
open Em

/-! ## Pure facts -/

omit G HG in
theorem ExprOk.trans {e0 e1 e2 : Em} {opn : List (Nat × Nat)} {k k' : Nat} (h1 : ExprOk e0 e1 opn k)
    (h2 : ExprOk e1 e2 opn k') : ExprOk e0 e2 opn (k + k') :=
  ⟨h1.1.trans h2.1, h2.2.1, by rw [h2.2.2.1, h1.2.2.1]; omega, h2.2.2.2.1.trans h1.2.2.2.1,
    h1.2.2.2.2.trans h2.2.2.2.2⟩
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
theorem ExprOk.bump {e0 e : Em} {opn : List (Nat × Nat)} {k : Nat} (h : ExprOk e0 e opn k) :
    ExprOk e0 { e with nics := e.nics + 1 } opn k := by
  obtain ⟨X, I, hs, hn, hp⟩ := h
  obtain ⟨I', X'⟩ := e.grow_inv I { e with nics := e.nics + 1 } rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (Nat.le_refl _) (Nat.le_refl _)
  exact ⟨X.trans X', I', hs, hn, hp.trans (Or.inr ⟨rfl, fun h => h⟩)⟩
omit G HG in
theorem u16l_le (n : Nat) : u16l (u16b n) ≤ n := by
  simp [u16l, u16b, BitVec.toNat_ofNat]; omega
omit G HG in
theorem eff_prop (n : Nat) : effOf 41 [] = (1, 1) ∧ effOf Op.GET_PROP (u16b n) = (1, 1) ∧
    effOf Op.SET_PROP (u16b n) = (2, 1) := by
  refine ⟨by decide, ?_, ?_⟩ <;>
  simp [effOf, FnCode.effect, FnCode.byte, Em.u16b, Op.CONST, Op.GET_LOCAL, Op.GET_GLOBAL, Op.POP,
    Op.SET_LOCAL, Op.SET_GLOBAL, Op.GET_PROP, Op.SET_PROP] <;> rfl
/-- The arithmetic side of `LvOk`. -/
def LvC (e : Em) (kd : BitVec 32) (i : Nat) : Prop :=
  i < 2 ^ 16 ∧ (kd = 0#32 ∨ kd = 1#32 ∨ kd = 2#32 ∨ kd = 3#32 ∨ kd = 4#32) ∧ (kd = 1#32 → i < e.nlocals) ∧
    (kd = 2#32 → i < 4096)
omit G HG in
theorem LvOk.c {r : BitVec 64} {e : Em} {kd : BitVec 32} {i : Nat} (h : LvOk r e kd i) : LvC e kd i :=
  h.2.2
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

/-- The parser state but the tokens. -/
abbrev psRest (c s : Addr) (e : Em) (ls : List Loc) : IP :=
  iprop(ptsN (c + 128#64) (.own 1) rwPerm 8 s ∗ emAt s e ∗
    (∃ cs, ⌜e.nconsts = cs.length⌝ ∗ csAt s cs e.nics) ∗ lcAt s ls e.nlocals)
theorem pSt_eq {c src : Addr} {bs : List Byte} {s : Addr} {e : Em} {ls : List Loc} :
    pSt c src bs s e ls ⊣⊢ cTk c src bs ∗ psRest c s e ls := .rfl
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
theorem nest_inc {n : Nat} (h : n < 1000) :
    BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.ofNat 32 n) + 1#64))) = BitVec.ofNat 32 (n + 1) := by
  have k : ∀ b : BitVec 32, b < 1000#32 → BitVec.extractLsb' 0 32 (BitVec.signExtend 64
      (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 b + 1#64))) = b + 1#32 := by
    intro b; bv_decide
  rw [k _ (by rw [BitVec.lt_def]; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp; try omega
omit G HG in
theorem nest_dec {n : Nat} (h : n < 1000) :
    BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.ofNat 32 (n + 1)) + 18446744073709551615#64))) = BitVec.ofNat 32 n := by
  have k : ∀ b : BitVec 32, b < 1000#32 → BitVec.extractLsb' 0 32 (BitVec.signExtend 64
      (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (b + 1#32) + 18446744073709551615#64))) = b := by
    intro b; bv_decide
  have e : BitVec.ofNat 32 (n + 1) = BitVec.ofNat 32 n + 1#32 := by
    apply BitVec.eq_of_toNat_eq; simp; try omega
  rw [e, k _ (by rw [BitVec.lt_def]; simp; omega)]
omit G HG in
theorem inv_nc {e : Em} {opn : List (Nat × Nat)} {k : Nat} (h : e.Inv opn) (hk : e.nconsts ≤ k) :
    ({ e with nconsts := k } : Em).Inv opn := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := h
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, fun pc hpc hd => ?_, a10, a11, a12, a13⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := a9 pc hpc hd
  exact ⟨b1, b2, b3, b4, b5, b6, fun h => Nat.lt_of_lt_of_le (b7 h) hk, b8⟩
omit G HG in
theorem ok_nc {e0 e : Em} {opn : List (Nat × Nat)} {j k : Nat} (h : ExprOk e0 e opn j) (hk : e.nconsts ≤ k) :
    ExprOk e0 { e with nconsts := k } opn j :=
  ⟨h.1.trans ⟨Nat.le_refl _, fun _ _ h => h, fun _ _ h => h, hk, Nat.le_refl _, Nat.le_refl _⟩,
    inv_nc h.2.1 hk, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
omit G HG in
theorem eff_const (i : Nat) : effOf Op.CONST (Em.u16b i) = (0, 1) := by
  simp [effOf, FnCode.effect, FnCode.byte, Em.u16b, Op.CONST]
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
theorem csAt_len {s : Addr} {cs : List (BitVec 64)} {n : Nat} : csAt s cs n ⊢ ⌜cs.length ≤ 65535⌝ ∗ csAt s cs n := by
  iintro H
  unfold csAt csAt0
  icases H with ⟨⟨%p, %cap, %hc, A, B, C, D, #E⟩, I⟩
  isplitr
  · ipureintro; exact hc.2.2
  iframe I
  iexists p, cap
  iframe
  isplitr
  · ipureintro; exact hc
  iexact E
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
