import SafeJIT.Holds
import SafeJIT.RV.Sep.CompStmtDef
import SafeJIT.RV.Sep.Intf.CompStmtPP

/-! The interface of `SafeJIT.Sep.CompStmtA`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
open Em

/-! ## String literals -/

omit G HG in
theorem rbrace_img : (postText.drop 776).take ((cMsg "}").length + 1) = cMsg "}" ++ [0] := by
  decide +kernel
omit G HG in
theorem semi_img : (postText.drop 952).take ((cMsg ";").length + 1) = cMsg ";" ++ [0] := by
  decide +kernel
omit G HG in
theorem var_img : (postText.drop 264).take ((cMsg "var").length + 1) = cMsg "var" ++ [0] := by
  decide +kernel
omit G HG in
theorem let_img : (postText.drop 960).take ((cMsg "let").length + 1) = cMsg "let" ++ [0] := by
  decide +kernel
omit G HG in
theorem const_img : (postText.drop 968).take ((cMsg "const").length + 1) = cMsg "const" ++ [0] := by
  decide +kernel
omit G HG in
theorem function_img : (postText.drop 560).take ((cMsg "function").length + 1) =
    cMsg "function" ++ [0] := by
  decide +kernel
omit G HG in
theorem return_img : (postText.drop 976).take ((cMsg "return").length + 1) = cMsg "return" ++ [0] := by
  decide +kernel
omit G HG in
theorem if_img : (postText.drop 984).take ((cMsg "if").length + 1) = cMsg "if" ++ [0] := by
  decide +kernel
omit G HG in
theorem lparen_img : (postText.drop 488).take ((cMsg "(").length + 1) = cMsg "(" ++ [0] := by
  decide +kernel
omit G HG in
theorem rparen_img : (postText.drop 520).take ((cMsg ")").length + 1) = cMsg ")" ++ [0] := by
  decide +kernel
omit G HG in
theorem else_img : (postText.drop 992).take ((cMsg "else").length + 1) = cMsg "else" ++ [0] := by
  decide +kernel
omit G HG in
theorem while_img : (postText.drop 1000).take ((cMsg "while").length + 1) = cMsg "while" ++ [0] := by
  decide +kernel
omit G HG in
theorem for_img : (postText.drop 1008).take ((cMsg "for").length + 1) = cMsg "for" ++ [0] := by
  decide +kernel
omit G HG in
theorem break_img : (postText.drop 1040).take ((cMsg "break").length + 1) = cMsg "break" ++ [0] := by
  decide +kernel
omit G HG in
theorem brout_img : (postText.drop 1048).take ((cMsg "break outside loop").length + 1) =
    cMsg "break outside loop" ++ [0] := by
  decide +kernel
omit G HG in
theorem continue_img : (postText.drop 1072).take ((cMsg "continue").length + 1) =
    cMsg "continue" ++ [0] := by
  decide +kernel
omit G HG in
theorem coout_img : (postText.drop 1088).take ((cMsg "continue outside loop").length + 1) =
    cMsg "continue outside loop" ++ [0] := by
  decide +kernel
/-! ## The frame -/

/-- The stack below `statement_inner`'s frame. -/
abbrev stLo (x : Nat → BitVec 64) (n : Nat) (tb : BitVec 8) : IP :=
  slots (x 2 - BitVec.ofNat 64 (8 * stW n tb)) (stW n tb - 52)
/-- The registers inside `statement_inner`: the callee-saved ones are `x`'s, except the frame
pointer `s0 = c` and the scratch `s1`. -/
def SR (x v : Nat → BitVec 64) : Prop :=
  Clobbers x v (1 :: 2 :: 8 :: 9 :: callerSaved) ∧ v 2 = x 2 - 416 ∧ v 8 = x 10
omit G HG in
theorem SR.mono {x v w : Nat → BitVec 64} {L : List Nat} (h : SR x v) (hc : Clobbers v w L)
    (hL : ∀ j ∈ L, j = 1 ∨ j = 9 ∨ j ∈ callerSaved) : SR x w := by
  obtain ⟨hA, h2, h8⟩ := h
  have k : ∀ j, ¬ (j = 1 ∨ j = 9 ∨ j ∈ callerSaved) → j ∉ L := fun j hj hm => hj (hL j hm)
  exact ⟨hA.trans (hc.mono fun j hj => by
      rcases hL j hj with h | h | h <;> simp [h]),
    (hc 2 (k 2 (by decide))).trans h2, (hc 8 (k 8 (by decide))).trans h8⟩
omit G HG in
theorem SR.cs {x v w : Nat → BitVec 64} (h : SR x v) (hc : Clobbers v w callerSaved) : SR x w :=
  h.mono hc fun j hj => Or.inr (Or.inr hj)
/-- `statement_inner`'s resources besides the parser state and the loop chain. -/
abbrev stB (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (B : List (Nat × Nat)) (L : List Lp) (n : Nat) (tb : BitVec 8) : IP :=
  iprop(stLo x n tb ∗ slots (x 2 - 416) 49 ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗
    sv (x 2 - 8) (x 1) ∗ rtWorld ∗ globalsInv ∗ cpVarsF fa ∗ nestAt (x 10) n ∗ tlAt s tb ∗
    cxX (x 10) ∗ stK x f Φ fa src bs s e B L n tb)
omit HG in
theorem st_split {x : Nat → BitVec 64} {n : Nat} {tb : BitVec 8}
    (hsl : 8 * stW n tb ≤ (x 2).toNat) :
    slots (x 2 - BitVec.ofNat 64 (8 * stW n tb)) (stW n tb) ⊢
      stLo x n tb ∗ slots (x 2 - 416) 49 ∗ (∃ a, sv (x 2 - 24) a) ∗ (∃ a, sv (x 2 - 16) a) ∗
        (∃ a, sv (x 2 - 8) a) := by
  have h1 := stW_ge n tb
  have h2 := stW_le n tb
  have h3 := ppW_ge n
  iintro H
  ihave ⟨Hlo, H⟩ := (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * stW n tb)) (b := x 2 - 416)
    (k := stW n tb) 52 (by omega) (by bv_omega)).1 $$ H
  ihave ⟨H49, H⟩ := (slots_split (a := x 2 - 416) (b := x 2 - 24) 49 3 (by bv_omega)).1 $$ H
  iframe Hlo H49
  simp only [slots]
  rw [show x 2 - 24 + 8 = x 2 - 16 by bv_omega, show x 2 - 16 + 8 = x 2 - 8 by bv_omega]
  ihave ⟨A, B, C, -⟩ := H
  iframe
omit HG in
theorem st_join {x : Nat → BitVec 64} {n : Nat} {tb : BitVec 8}
    (hsl : 8 * stW n tb ≤ (x 2).toNat) :
    stLo x n tb ∗ slots (x 2 - 416) 49 ∗ (∃ a, sv (x 2 - 24) a) ∗ (∃ a, sv (x 2 - 16) a) ∗
        (∃ a, sv (x 2 - 8) a) ⊢ slots (x 2 - BitVec.ofNat 64 (8 * stW n tb)) (stW n tb) := by
  have h1 := stW_ge n tb
  have h2 := stW_le n tb
  have h3 := ppW_ge n
  iintro ⟨Hlo, H49, A, B, C⟩
  iapply (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * stW n tb)) (b := x 2 - 416)
    (k := stW n tb) 52 (by omega) (by bv_omega)).2
  iframe Hlo
  iapply (slots_split (a := x 2 - 416) (b := x 2 - 24) 49 3 (by bv_omega)).2
  iframe H49
  simp only [slots]
  rw [show x 2 - 24 + 8 = x 2 - 16 by bv_omega, show x 2 - 16 + 8 = x 2 - 8 by bv_omega]
  iframe
omit HG in
theorem st_carve {x : Nat → BitVec 64} {n : Nat} {tb : BitVec 8} (k : Nat) (hk : k ≤ stW n tb - 52)
    (hsl : 8 * stW n tb ≤ (x 2).toNat) :
    stLo x n tb ⊣⊢ slots (x 2 - BitVec.ofNat 64 (8 * stW n tb)) (stW n tb - 52 - k) ∗
      slots (x 2 - 416 - BitVec.ofNat 64 (8 * k)) k := by
  have h1 := stW_ge n tb
  have h2 := stW_le n tb
  exact slots_split_top k hk (by bv_omega)
/-! ## The exits -/

section st
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {B : List (Nat × Nat)} {L : List Lp}
  {n : Nat} {tb : BitVec 8} (hE : pEnv x src bs s (stW n tb)) (hn : n ≤ 1000)
include hE hn

/-- `40003630`: the epilogue. -/
spec_theorem st_ret {v g : Nat → BitVec 64} {e' : Em} {ls' : List Loc} {L' : List Lp}
    (R : SR x v) (hF : FKeep f g) (hok : StE e e' B L L') :
    ⊢ □ textCode -∗ stB x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e' ls' -∗ lpAt s L' -∗
      WP (AExpr.run ⟨&statement_inner+0x110#64, v, g⟩) {{ Φ }}

/-- `40003688`: restore the frame and tail-call `accept(c, ";")`. -/
spec_theorem st_tail {v g : Nat → BitVec 64} {e' : Em} {ls' : List Loc} {L' : List Lp}
    (R : SR x v) (h10 : v 10 = x 10) (h11 : v 11 = &";"#64) (hF : FKeep f g)
    (hok : StE e e' B L L') :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e' ls' -∗ lpAt s L' -∗
      WP (AExpr.run ⟨&statement_inner+0x168#64, v, g⟩) {{ Φ }}

/-! ## Calls from the body -/

section calls
variable {y g : Nat → BitVec 64} (hy2 : y 2 = x 2 - 416) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr)
  (hy10 : y 10 = x 10)
include hy2 hy0 hy3 hy10

/-- `accept(c, s)` with `s` in the read-only image. -/
spec_theorem st_acc (j : Nat) (str : List Byte)
    (himg : (postText.drop j).take (str.length + 1) = str ++ [0]) (hj : j ≤ postTextLen) (h0 : 0 ∉ str)
    (h11 : y 11 = &_etext#64 + BitVec.ofNat 64 j) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ stLo x n tb -∗ rtWorld -∗
      cpVarsF fa -∗ cTk (x 10) src bs -∗
      (∀ w g', ⌜Clobbers y w callerSaved ∧ FKeep g g'⌝ -∗ stLo x n tb -∗ rtWorld -∗ cpVarsF fa -∗
        cTk (x 10) src bs -∗ WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&accept#64, y, g⟩) {{ Φ }}

/-- `expect(c, s)` with `s` in the read-only image. -/
spec_theorem st_exp (j : Nat) (str : List Byte)
    (himg : (postText.drop j).take (str.length + 1) = str ++ [0]) (hj : j ≤ postTextLen) (h0 : 0 ∉ str)
    (hsl32 : str.length < 2 ^ 32) (h11 : y 11 = &_etext#64 + BitVec.ofNat 64 j) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ stLo x n tb -∗ rtWorld -∗
      cpVarsF fa -∗ cTk (x 10) src bs -∗
      (∀ w g', ⌜Clobbers y w callerSaved ∧ FKeep g g'⌝ -∗ stLo x n tb -∗ rtWorld -∗ cpVarsF fa -∗
        cTk (x 10) src bs -∗ WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&expect#64, y, g⟩) {{ Φ }}

/-- `parse_prec(c, 1)`. -/
spec_theorem st_pp {e1 : Em} {opn : List (Nat × Nat)} {ls : List Loc} (hI : e1.Inv opn)
    (h11 : y 11 = 1#64) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ stLo x n tb -∗ rtWorld -∗
      globalsInv -∗ cpVarsF fa -∗ pSt (x 10) src bs s e1 ls -∗ nestAt (x 10) n -∗
      (∀ w g' e2, ⌜Clobbers y w callerSaved ∧ FKeep g g' ∧ ExprOk e1 e2 opn 1⌝ -∗ stLo x n tb -∗
        rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ pSt (x 10) src bs s e2 ls -∗ nestAt (x 10) n -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&parse_prec#64, y, g⟩) {{ Φ }}

/-- `var_declaration(c, is_var)`. -/
spec_theorem st_vd {e1 : Em} {opn : List (Nat × Nat)} {ls : List Loc} (hI : e1.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ stLo x n tb -∗ rtWorld -∗
      globalsInv -∗ cpVarsF fa -∗ pSt (x 10) src bs s e1 ls -∗ nestAt (x 10) n -∗ tlAt s tb -∗
      (∀ w g' e2 ls', ⌜Clobbers y w callerSaved ∧ FKeep g g' ∧ StOk e1 e2 opn⌝ -∗ stLo x n tb -∗
        rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ pSt (x 10) src bs s e2 ls' -∗ nestAt (x 10) n -∗
        tlAt s tb -∗ WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&var_declaration#64, y, g⟩) {{ Φ }}

/-- `emit_pop(c)`. -/
spec_theorem st_pop {e1 : Em} {opn : List (Nat × Nat)} (hI : e1.Inv opn) (hs1 : 1 ≤ e1.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ stLo x n tb -∗ rtWorld -∗ cpVarsF fa -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e1 -∗
      (∀ w, ⌜Clobbers y w callerSaved⌝ -∗ stLo x n tb -∗ rtWorld -∗ cpVarsF fa -∗
        ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e1.emitPop -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&emit_pop#64, y, g⟩) {{ Φ }}

/-- `emit_op_effect(c, op, pops, pushes)`. -/
spec_theorem st_eoe {e1 : Em} {op po pu : Nat} (h11 : y 11 = BitVec.ofNat 64 op)
    (h12 : y 12 = BitVec.ofNat 64 po) (h13 : y 13 = BitVec.ofNat 64 pu) (hop : op < 256)
    (hpo : po ≤ e1.sp) (hpu : pu ≤ 4) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ stLo x n tb -∗ rtWorld -∗ cpVarsF fa -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e1 -∗
      (∀ w, ⌜Clobbers y w callerSaved⌝ -∗ stLo x n tb -∗ rtWorld -∗ cpVarsF fa -∗
        ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s (e1.emitOpEffect op po pu) -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&emit_op_effect#64, y, g⟩) {{ Φ }}

/-- `emit_const(c, val)`. -/
spec_theorem st_ec {e1 : Em} {cs : List (BitVec 64)} {val : BitVec 64} (h11 : y 11 = val) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ valOk val -∗ cpVarsF fa -∗ stLo x n tb -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e1 -∗ csAt s cs e1.nics -∗
      (∀ w, ⌜Clobbers y w callerSaved⌝ -∗ stLo x n tb -∗ rtWorld -∗ cpVarsF fa -∗
        ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ csAt s (addC cs val) e1.nics -∗
        emAt s ({ e1 with nconsts := (addC cs val).length }.emitIns Op.CONST 0 1 (Em.u16b (cs.idxOf val))) -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&emit_const#64, y, g⟩) {{ Φ }}

/-- `emit_jump(c, op)`. -/
spec_theorem st_ej {e1 : Em} {op : Nat} (h11 : y 11 = BitVec.ofNat 64 op) (hop : op < 256)
    (hpo : cPops op ≤ e1.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ stLo x n tb -∗ rtWorld -∗ cpVarsF fa -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e1 -∗
      (∀ w, ⌜Clobbers y w callerSaved ∧ w 10 = BitVec.ofNat 64 (e1.len + 1) ∧
          e1.sp - cPops op + cPushes op ≤ 30000⌝ -∗ stLo x n tb -∗ rtWorld -∗ cpVarsF fa -∗
        ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗
        emAt s (e1.emitIns op (cPops op) (cPushes op) (Em.u16b 65535)) -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&emit_jump#64, y, g⟩) {{ Φ }}

/-- `emit_jump_back(c, t)`. -/
spec_theorem st_ejb {e1 : Em} {tg : Nat} (h11 : y 11 = BitVec.ofNat 64 tg) (ht : tg < e1.len + 3) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ stLo x n tb -∗ rtWorld -∗ cpVarsF fa -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e1 -∗
      (∀ w, ⌜Clobbers y w callerSaved ∧ e1.sp ≤ 30000⌝ -∗ stLo x n tb -∗ rtWorld -∗ cpVarsF fa -∗
        ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s (e1.jumpBack tg) -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&emit_jump_back#64, y, g⟩) {{ Φ }}

end calls

end st

end SafeJIT.Sep
