import SafeJIT.Holds
import SafeJIT.Sep.Intf.CompLexD

/-! The interface of `SafeJIT.Sep.CompTok`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

def exA : List Byte := cMsg "expected '"
def exB : List Byte := cMsg "' but got '"
/-- The format at `4000e178`: `"expected '%s' but got '%.*s'"`. -/
def exF : List Byte := exA ++ 37 :: 115 :: exB ++ 37 :: 46 :: 42 :: 115 :: [39]
omit G HG in
theorem exF_img : (postText.drop 384).take (exF.length + 1) = exF ++ [0] := by
  decide +kernel
omit G HG in
theorem exF_fmt (a n b : BitVec 64) (args : List (BitVec 64)) (p : Perm) (hp : p.r = true)
    (s t : List Byte) (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : 0 ∉ s) (h0' : 0 ∉ t) (hs : s.length < 2 ^ 32) (ht : t.length < 2 ^ 32) :
    ∃ mr, FmtS exF (a :: n :: b :: args) [StrR.mk a .discard p s, StrR.mk b .discard rwPerm t] mr ∧
      mr < 2 ^ 64 := by
  have h := FmtS.lits exA (by decide) <|
    FmtS.dS (t := 115 :: exB ++ 37 :: 46 :: 42 :: 115 :: [39]) (s := StrR.mk a .discard p s) (r := exB ++ 37 :: 46 :: 42 :: 115 :: [39]) rfl ha rfl hp h0 <|
    FmtS.lits exB (by decide) <| FmtS.dPS (t := 46 :: 42 :: 115 :: [39]) (n := n) (args := args) (s := StrR.mk b .discard rwPerm t)
      (r := [39]) rfl hb rfl rfl h0' <| FmtS.lit _ _ _ _ _ (by decide) (FmtS.nil _)
  refine ⟨_, h, ?_⟩
  simp [exA, exB, cMsg]; omega
/-- The parser's token state at the compiler `c`: the lexer and the `cur`/`next` tokens. -/
def cTk (c src : Addr) (bs : List Byte) : IP :=
  iprop(∃ o ln t1 t2, lxAt c src bs o ln ∗ tokAt (c + 32#64) src bs t1 ∗ tokAt (c + 80#64) src bs t2)
omit HG in
theorem cTk_eq {c src : Addr} {bs : List Byte} : cTk c src bs ⊣⊢
    ∃ o ln t1 t2, lxAt c src bs o ln ∗ tokAt (c + 32#64) src bs t1 ∗ tokAt (c + 80#64) src bs t2 := .rfl
/-- The continuation of `accept(c, s)`/`expect(c, s)`. -/
abbrev tkK (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FKeep f f'⌝ -∗ slots (x 2 - 1616) 202 -∗ rtWorld -∗
    cpVarsF fa -∗ cTk (x 10) src bs -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
omit HG in
theorem slots_tokW (a : Addr) : slots a 6 ⊣⊢ tokW a := by
  simp only [slots, tokW]
  rw [show a + 8 + 8 = a + 16#64 by bv_omega, show a + 16#64 + 8 = a + 24#64 by bv_omega,
    show a + 24#64 + 8 = a + 32#64 by bv_omega, show a + 32#64 + 8 = a + 40#64 by bv_omega]
  constructor
  · iintro ⟨⟨%v0, H0⟩, ⟨%v1, H1⟩, ⟨%v2, H2⟩, ⟨%v3, H3⟩, ⟨%v4, H4⟩, ⟨%v5, H5⟩, -⟩
    iexists v0, v1, v2, v3, v4, v5; iframe
  · iintro ⟨%v0, %v1, %v2, %v3, %v4, %v5, H0, H1, H2, H3, H4, H5⟩
    isplitl [H0]; · iexists _; iexact H0
    isplitl [H1]; · iexists _; iexact H1
    isplitl [H2]; · iexists _; iexact H2
    isplitl [H3]; · iexists _; iexact H3
    isplitl [H4]; · iexists _; iexact H4
    isplitl [H5]; · iexists _; iexact H5
    iempintro
omit HG in
theorem ptsN_join8 {dq : DFrac} {p : Perm} (a : Addr) (v : BitVec (8 * 8)) :
    ptsN a dq p 4 (v.extractLsb' 0 32) ∗ ptsN (a + 4) dq p 4 (v.extractLsb' 32 32) ⊢ ptsN a dq p 8 v := by
  refine (spec_join a _ _).1.trans ?_
  rw [cs_join8]
omit G HG in
theorem src_off_ne {src : Addr} {bs : List Byte} {off : Nat} (h : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64)
    (ho : off ≤ bs.length) : src + BitVec.ofNat 64 off ≠ 0 := by
  intro e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)] at this
  simp at this; omega
section tok
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1616 ≤ (x 2).toNat)
  (hal : (x 10).toNat % 8 = 0) (hbs : bs.length ≤ 2 ^ 30)
include hx0 hgp hsp hsl hal hbs

/-- `accept(c, s)` (`400013bc`): if `cur` is the punctuator/identifier `s`, advance. -/
spec_theorem accept_spec {p : Perm} {s : List Byte} (hp : p.r = true) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ cstrQ (x 11) .discard p s -∗
      tkK x f Φ fa src bs -∗ slots (x 2 - 1616) 202 -∗ rtWorld -∗ cpVarsF fa -∗ cTk (x 10) src bs -∗
      WP (AExpr.run ⟨&accept#64, x, f⟩) {{ Φ }}

/-- `expect(c, s)` (`400014d8`): `cur` must be the punctuator/identifier `s`; advance. -/
spec_theorem expect_spec {p : Perm} {s : List Byte} (hp : p.r = true) (hs0 : x 11 ≠ 0)
    (hsl32 : s.length < 2 ^ 32) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ cstrQ (x 11) .discard p s -∗
      tkK x f Φ fa src bs -∗ slots (x 2 - 1616) 202 -∗ rtWorld -∗ cpVarsF fa -∗ cTk (x 10) src bs -∗
      WP (AExpr.run ⟨&expect#64, x, f⟩) {{ Φ }}

/-- `advance(c)` (`400009c4`, out of line): `cur = next; next = lex(c)`. -/
spec_theorem advance_spec {o : Nat} {ln : BitVec 32} {t2 : Tok} :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ slots (x 2 - 1600) 200 -∗
      rtWorld -∗ cpVarsF fa -∗ lxAt (x 10) src bs o ln -∗ tokW (x 10 + 32#64) -∗
      tokAt (x 10 + 80#64) src bs t2 -∗
      (∀ w g, ⌜Clobbers x w callerSaved ∧ FKeep f g⌝ -∗ slots (x 2 - 1600) 200 -∗ rtWorld -∗
        cpVarsF fa -∗ cTk (x 10) src bs -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, w, g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&advance#64, x, f⟩) {{ Φ }}

end tok

end SafeJIT.Sep
