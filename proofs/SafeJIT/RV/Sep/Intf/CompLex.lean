import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.CompState
import SafeJIT.RV.Sep.Intf.Main
import SafeJIT.Sep.Model.CompLex

/-! The interface of `SafeJIT.Sep.CompLex`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-- The continuation of `lex(t, l)` (`a0 = t`, `a1 = l`). -/
abbrev lexK (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) : IP :=
  iprop(∀ x' f' o ln tk, ⌜Clobbers x x' callerSaved ∧ FKeep f f' ∧ x' 10 = x 10⌝ -∗
    slots (x 2 - 1536) 192 -∗ rtWorld -∗ cpVarsF fa -∗ lxAt (x 11) src bs o ln -∗
    tokAt (x 10) src bs tk -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
/-- `lex`'s frame: the callees' stack, six scratch words and the saved registers. -/
abbrev lxFr (x : Nat → BitVec 64) : IP :=
  iprop(slots (x 2 - 1536) 180 ∗ slots (x 2 - 96) 6 ∗ sv (x 2 - 48) (x 20) ∗ sv (x 2 - 40) (x 19) ∗
    sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1))
/-- What `lex`'s inner blocks pass through: the continuation, the frame, the zeroed token,
`cur_filename`/`cur_line` and the runtime world. -/
abbrev lxP (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) : IP :=
  iprop(lexK x f Φ fa src bs ∗ lxFr x ∗ tokZ (x 10) ∗ cpVarsF fa ∗ rtWorld)
/-- The registers `lex` may change before its epilogue. -/
def lxClob : List Nat := 1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: callerSaved
/-- The register file inside `lex`: `sp` lowered, `s0 = l`, `s1 = t`. -/
def LxR (x y : Nat → BitVec 64) : Prop :=
  Clobbers x y lxClob ∧ y 2 = x 2 - 96 ∧ y 8 = x 11 ∧ y 9 = x 10
omit G HG in
theorem LxR.upd {x y : Nat → BitVec 64} (h : LxR x y) {r : Nat} (hr : r ∈ lxClob) (r2 : r ≠ 2)
    (r8 : r ≠ 8) (r9 : r ≠ 9) (v : BitVec 64) : LxR x (updX y r v) := by
  obtain ⟨hc, h2, h8, h9⟩ := h
  refine ⟨fun j hj => ?_, ?_, ?_, ?_⟩
  · have : j ≠ r := fun e => hj (e ▸ hr)
    simp only [updX, this, _root_.false_and, if_false]; exact hc j hj
  all_goals simp only [updX]; split <;> first | omega | assumption
omit G HG in
theorem LxR.call {x y z x' : Nat → BitVec 64} (hy : LxR x y) (hz : Clobbers y z lxClob)
    (hc : Clobbers z x' callerSaved) (h2 : z 2 = y 2) (h8 : z 8 = y 8) (h9 : z 9 = y 9) : LxR x x' := by
  obtain ⟨hy, y2, y8, y9⟩ := hy
  refine ⟨hy.trans (hz.trans (hc.mono fun j h => ?_)), ?_, ?_, ?_⟩
  · simp only [lxClob, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  · rw [hc 2 (by decide), h2, y2]
  · rw [hc 8 (by decide), h8, y8]
  · rw [hc 9 (by decide), h9, y9]
/-- Prove `LxR x (updX (updX y ..) ..)` from `LxR x y` for writes to clobberable registers. -/
macro "lxr" h:term : tactic => `(tactic| repeat' (first | exact $h |
  refine LxR.upd ?_ (by decide) (by decide) (by decide) (by decide) _))
section lex
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte}

/-- `400005dc`: restore the saved registers and return. -/
spec_theorem lex_ret {y g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} {tk : Tok}
    (hy : LxR x y) (hg : FAgS f g) (hsp : (x 2).toNat % 16 = 0) :
    ⊢ textCode -∗ lexK x f Φ fa src bs -∗ lxFr x -∗ tokAt (x 10) src bs tk -∗
      lxAt (x 11) src bs o ln -∗ cpVarsF fa -∗ rtWorld -∗
      WP (AExpr.run ⟨&lex+0x80#64, y, g⟩) {{ Φ }}

/-- `400007e8`: store the token (kind `a1`, text `[s2, a4)`, `fa0`, `a2`, `a3`) and return. -/
spec_theorem lex_fin {y g : Nat → BitVec 64} {o o' : Nat} {ln : BitVec 32} {sb : List Byte}
    (hy : LxR x y) (hg : FAgS f g) (hsp : (x 2).toNat % 16 = 0) (hal : (x 10).toNat % 8 = 0)
    (h14 : y 14 = src + BitVec.ofNat 64 o') (h18 : y 18 = src + BitVec.ofNat 64 o)
    (h19 : y 19 = ln.signExtend 64) (hoo : o ≤ o') (hbs : bs.length < 2 ^ 32)
    (hsb : sb.length ≤ bs.length) (h13 : BitVec.extractLsb' 0 32 (y 13) = BitVec.ofNat 32 sb.length) :
    ⊢ textCode -∗ lexK x f Φ fa src bs -∗ lxFr x -∗ tokZ (x 10) -∗
      lxAt (x 11) src bs o' ln -∗ cpVarsF fa -∗ rtWorld -∗
      (⌜BitVec.extractLsb' 0 32 (y 11) ≠ 2#32⌝ ∨ □ bytesQ (y 12) .discard rwPerm (sb ++ [0])) -∗
      WP (AExpr.run ⟨&lex+0x28c#64, y, g⟩) {{ Φ }}

section lexb
variable {pm : Perm} {fn : List Byte}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1536 ≤ (x 2).toNat)
  (hal : (x 10).toNat % 8 = 0) (hal11 : (x 11).toNat % 8 = 0) (hbs : bs.length ≤ 2 ^ 30)
include hx0 hgp hsp hsl hal hal11 hbs

/-- `40000850`: a decimal number, `strtod(p, &end)`. -/
spec_theorem lex_num {y g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32}
    (hy : LxR x y) (hg : FAgS f g) (h18 : y 18 = src + BitVec.ofNat 64 o)
    (h19 : y 19 = ln.signExtend 64) (ho : o ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ cstrQ src .discard rwPerm bs -∗ lexK x f Φ fa src bs -∗ lxFr x -∗
      tokZ (x 10) -∗ lxAt (x 11) src bs o ln -∗ cpVarsF fa -∗ rtWorld -∗
      WP (AExpr.run ⟨&lex+0x2f4#64, y, g⟩) {{ Φ }}

/-- `400008fc`: a hex number `0x...`, `strtoull(p + 2, &end, 16)`. -/
spec_theorem lex_hex {y g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32}
    (hy : LxR x y) (hg : FAgS f g) (h18 : y 18 = src + BitVec.ofNat 64 o)
    (h19 : y 19 = ln.signExtend 64) (ho : o + 2 ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ cstrQ src .discard rwPerm bs -∗ lexK x f Φ fa src bs -∗ lxFr x -∗
      tokZ (x 10) -∗ lxAt (x 11) src bs o ln -∗ cpVarsF fa -∗ rtWorld -∗
      WP (AExpr.run ⟨&lex+0x3a0#64, y, g⟩) {{ Φ }}

/-- `40000790`: an identifier starting at `src + o`. -/
spec_theorem lex_ident {y g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32}
    (hy : LxR x y) (hg : FAgS f g) (h15 : y 15 = ((bs ++ [0]).getD o 0).setWidth 64)
    (h18 : y 18 = src + BitVec.ofNat 64 o) (h19 : y 19 = ln.signExtend 64) (ho : o ≤ bs.length) :
    ⊢ □ cstrQ src .discard rwPerm bs -∗ textCode -∗ lxP x f Φ fa src bs -∗ lxAt (x 11) src bs o ln -∗
      WP (AExpr.run ⟨&lex+0x234#64, y, g⟩) {{ Φ }}

end lexb

end lex

end SafeJIT.Sep
