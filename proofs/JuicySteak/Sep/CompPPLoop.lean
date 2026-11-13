/-
`primary_postfix`'s postfix loop (`400017b4`): `.length`, calls and indexing.
-/
import JuicySteak.Sep.CompPPAdv
import JuicySteak.Sep.CompIdent
import JuicySteak.Sep.CompPropName

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]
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

theorem lvPN_ne {kd : BitVec 32} {i : Nat} (h : kd ≠ 4#32) : ⊢ lvPN kd i := by
  unfold lvPN; ileft; ipureintro; exact h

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
theorem zext_small {i : Nat} (h : i < 2 ^ 16) :
    BitVec.ofNat 64 i <<< 32 >>> 32 = BitVec.ofNat 64 i := by
  have hi : (BitVec.ofNat 64 i).toNat < 2 ^ 16 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  generalize BitVec.ofNat 64 i = w at hi ⊢
  have : w < 65536#64 := by rw [BitVec.lt_def]; simpa using hi
  bv_decide

theorem lv_pack {e : Em} {kd : BitVec 32} {i : Nat} (h : LvC e kd i) :
    LvOk ((kd.setWidth 64 &&& 0xffffffff#64) ||| BitVec.ofNat 64 i <<< 32) e kd i := by
  refine ⟨?_, ?_, h⟩
  · bv_decide
  · have hi : (BitVec.ofNat 64 i).toNat < 2 ^ 16 := by
      have := h.1; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have : BitVec.ofNat 32 i = (BitVec.ofNat 64 i).setWidth 32 := by
      apply BitVec.eq_of_toNat_eq; simp <;> omega
    rw [this]
    generalize BitVec.ofNat 64 i = w at hi ⊢
    have : w < 65536#64 := by rw [BitVec.lt_def]; simpa using hi
    bv_decide

omit G HG in
theorem ppr_cl {x v w : Nat → BitVec 64} {L : List Nat} (h : PPR x v) (hc : Clobbers v w L)
    (hL : ∀ j ∈ L, j ∈ ppL ∧ j ≠ 2 ∧ j ≠ 8) : PPR x w := by
  obtain ⟨h1, e2, e8⟩ := h
  refine ⟨fun k hk => ?_, ?_, ?_⟩
  · rw [hc k (fun hk' => hk (hL k hk').1)]; exact h1 k hk
  · rw [hc 2 (fun h' => (hL 2 h').2.1 rfl)]; exact e2
  · rw [hc 8 (fun h' => (hL 8 h').2.2 rfl)]; exact e8

omit G HG in
theorem cl_ext {v u w : Nat → BitVec 64} {L L' : List Nat} (h1 : Clobbers v u L) (h2 : Clobbers u w L')
    (h : ∀ j ∈ L', j ∈ L) : Clobbers v w L :=
  h1.trans (h2.mono h)

/-! ## The loop -/

/-- The parser state but the tokens. -/
abbrev psRest (c s : Addr) (e : Em) (ls : List Loc) : IP :=
  iprop(ptsN (c + 128#64) (.own 1) rwPerm 8 s ∗ emAt s e ∗
    (∃ cs, ⌜e.nconsts = cs.length⌝ ∗ csAt s cs e.nics) ∗ lcAt s ls e.nlocals)

theorem pSt_eq {c src : Addr} {bs : List Byte} {s : Addr} {e : Em} {ls : List Loc} :
    pSt c src bs s e ls ⊣⊢ cTk c src bs ∗ psRest c s e ls := .rfl

/-- The registers at the loop head: the lvalue so far has kind `kd` in `s2` and index `i` in
`s5`; `s1 = 1`, `s4 = 1000`, `s6 = 0xffffffff`, `s7 = '('`, `s8 = '['`. -/
def LI (x f v g : Nat → BitVec 64) (e e' : Em) (opn : List (Nat × Nat)) (kd : BitVec 32) (i : Nat) :
    Prop :=
  PPR x v ∧ FB f g ∧ v 9 = 1#64 ∧ v 20 = 1000#64 ∧ v 22 = 0xffffffff#64 ∧ v 23 = 40#64 ∧ v 24 = 91#64 ∧
    v 21 = BitVec.ofNat 64 i ∧ v 18 = kd.setWidth 64 ∧ ExprOk e e' opn (lvW kd) ∧ LvC e' kd i

/-- The loop head `400017b4` (the Löb hypothesis). -/
abbrev ppLH (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) : IP :=
  iprop(∀ v g e' kd i, ⌜LI x f v g e e' opn kd i⌝ -∗ □ lvPN kd i -∗ ppBd x f Φ fa src bs s e opn ls n -∗
    pSt (x 10) src bs s e' ls -∗ WP (AExpr.run ⟨&primary_postfix+0xa8#64, v, g⟩) {{ Φ }})

omit G HG in
theorem nest_img : (postText.drop 496).take ((cMsg "nesting too deep").length + 1) =
    cMsg "nesting too deep" ++ [0] := by
  decide +kernel

omit G HG in
theorem rbrk_img : (postText.drop 544).take ((cMsg "]").length + 1) = cMsg "]" ++ [0] := by
  decide +kernel

omit G HG in
theorem rpar_img : (postText.drop 520).take ((cMsg ")").length + 1) = cMsg ")" ++ [0] := by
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
theorem eff_arr {m : Nat} (h : m < 65536) : effOf 38 (Em.u16b m) = (m, 1) := by
  simp [effOf, FnCode.effect, FnCode.byte, FnCode.u16, Em.u16b, Op.NEW_ARRAY, Op.CALL, Op.CONST,
    Op.GET_LOCAL, Op.GET_GLOBAL, Op.POP, Op.SET_LOCAL, Op.SET_GLOBAL, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE,
    Op.RETURN, Op.DUP, Op.DUP2, Op.ADD, Op.SNE, Op.JMP]
  omega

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
theorem addw1 {m : Nat} (h : m < 2 ^ 20) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 m + 1#64)) = BitVec.ofNat 64 (m + 1) := by
  have k : ∀ b : BitVec 64, b < 1048576#64 →
      BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (b + 1#64)) = b + 1#64 := by
    intro b; bv_decide
  rw [k _ (by rw [BitVec.lt_def]; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp; try omega

omit G HG in
theorem slt255 {m : Nat} (h : m ≤ 30000) (hlt : ¬ (255#64).slt (BitVec.ofNat 64 m) = true) : m ≤ 255 := by
  apply Classical.byContradiction; intro hc
  apply hlt
  have k : ∀ b : BitVec 64, 255#64 < b → b ≤ 30000#64 → (255#64).slt b = true := by
    intro b; bv_decide
  exact k _ (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.le_def]; simp; omega)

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

omit HG in
/-- The stack below `primary_postfix`'s frame is what `parse_prec_inner` needs one level deeper. -/
theorem ppLo_ppi {x : Nat → BitVec 64} {n : Nat} (hn : n ≤ 1000) :
    ppLo x n ⊣⊢ slots (x 2 - 160 - BitVec.ofNat 64 (8 * ppW (n + 1))) (ppW (n + 1)) ∗
      slots (x 2 - 160 - BitVec.ofNat 64 (8 * ppW (n + 1)) - 80) 10 := by
  have h := ppW_succ hn
  have h1 := ppW_ge (n + 1)
  have hl := ppW_le n
  unfold ppLo
  rw [show ppW n - 44 = 10 + ppW (n + 1) by omega,
    show x 2 - BitVec.ofNat 64 (8 * (ppW n - 24)) = x 2 - 160 - BitVec.ofNat 64 (8 * ppW (n + 1)) - 80 by
      rw [show 8 * (ppW n - 24) = 160 + 8 * ppW (n + 1) + 80 by omega, BitVec.ofNat_add, BitVec.ofNat_add]
      bv_omega]
  exact (slots_split 10 (ppW (n + 1)) (by rw [show 8 * 10 = 80 by rfl]; bv_omega)).trans sep_comm

omit G HG in
theorem targs_img : (postText.drop 656).take ((cMsg "too many arguments").length + 1) =
    cMsg "too many arguments" ++ [0] := by
  decide +kernel

omit G HG in
set_option maxRecDepth 100000 in
theorem eff_call : ∀ m : Fin 256, effOf 36 [BitVec.ofNat 8 m.val] = (m.val + 1, 1) := by decide +kernel

/-- The registers at the argument loop head `400019a0`: `m` arguments so far in `s2`. -/
def AI (x f v g : Nat → BitVec 64) (e e' : Em) (opn : List (Nat × Nat)) (m i : Nat) : Prop :=
  PPR x v ∧ FB f g ∧ v 9 = 1#64 ∧ v 20 = 1000#64 ∧ v 22 = 0xffffffff#64 ∧ v 23 = 40#64 ∧ v 24 = 91#64 ∧
    v 21 = BitVec.ofNat 64 i ∧ i < 2 ^ 16 ∧ v 18 = BitVec.ofNat 64 m ∧ ExprOk e e' opn (1 + m)

omit G HG in
theorem AI.m {x f v g : Nat → BitVec 64} {e e' : Em} {opn : List (Nat × Nat)} {m i : Nat}
    (h : AI x f v g e e' opn m i) : m ≤ 30000 := by
  have hk := h.2.2.2.2.2.2.2.2.2.2
  have h1 := hk.2.1.2.2.2.1; have h2 := hk.2.1.2.2.2.2.1; have h3 := hk.2.2.1; omega

/-- The argument loop head `400019a0` (the inner Löb hypothesis). -/
abbrev paLH (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n i : Nat) : IP :=
  iprop(∀ m v g e', ⌜AI x f v g e e' opn m i⌝ -∗ ppBd x f Φ fa src bs s e opn ls n -∗
    pSt (x 10) src bs s e' ls -∗ WP (AExpr.run ⟨&primary_postfix+0x27c#64, v, g⟩) {{ Φ }})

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

theorem pn_lt {n : Nat} : propName n ⊢ ⌜n < 4096⌝ := by
  unfold propName
  iintro ⟨%a, %ha, -⟩; ipureintro; exact ha

theorem lvPN_prop {i : Nat} : propName i ⊢ lvPN 4#32 i := by
  unfold lvPN; iintro H; iright; iexact H

/-- The array-literal loop invariant (`s1 = m` elements so far). -/
def AL (x f v g : Nat → BitVec 64) (e e' : Em) (opn : List (Nat × Nat)) (m : Nat) : Prop :=
  PPR x v ∧ FB f g ∧ v 18 = BitVec.ofNat 64 m ∧ v 9 = 1#64 ∧ v 19 = (0x40010000#64 : Addr) ∧
    v 20 = 1000#64 ∧ v 21 = 93#64 ∧ ExprOk e e' opn m

/-- The array-literal loop head `40001ef4` (the Löb hypothesis). -/
abbrev alLH (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) : IP :=
  iprop(∀ m v g e', ⌜AL x f v g e e' opn m⌝ -∗ ppBd x f Φ fa src bs s e opn ls n -∗
    pSt (x 10) src bs s e' ls -∗ WP (AExpr.run ⟨&primary_postfix+0x7c4#64, v, g⟩) {{ Φ }})

section pp
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * (ppW n - 24) ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0) (hals : s.toNat % 8 = 0)
  (hbs : bs.length ≤ 2 ^ 30) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hn : n ≤ 1000)
include hx0 hgp hsp hsl hal hals hbs hsrc hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40001b9c`: a property access `.name`. -/
theorem pp_dot {v g : Nat → BitVec 64} {e' : Em} {kd : BitVec 32} {i o : Nat} {ln : BitVec 32} {t2 : Tok}
    (R : PPR x v) (hF : FB f g) (h9 : v 9 = 1#64) (h20 : v 20 = 1000#64) (h22 : v 22 = 0xffffffff#64)
    (h23 : v 23 = 40#64) (h24 : v 24 = 91#64) (h21 : v 21 = BitVec.ofNat 64 i)
    (hok : ExprOk e e' opn (lvW kd)) (hlv : LvOk (v 18) e' kd i) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ ppLH x f Φ fa src bs s e opn ls n -∗
      □ lvPN kd i -∗ ppBd x f Φ fa src bs s e opn ls n -∗ lxAt (x 10) src bs o ln -∗ tokW (x 10 + 32#64) -∗
      tokAt (x 10 + 80#64) src bs t2 -∗ psRest (x 10) s e' ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x158#64, v, g⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  iintro #HC #HΦ #Hb #IH #HPN ⟨Hlo, ⟨H6, HSp, H2, S88, H4, S72, S64, S56, S48, S40, S32, S24, S16, S8⟩, HW,
    HG, HV, HN, K⟩ HL HT HX ⟨Hfs, HE, Hcs, Hlc⟩
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  iapply pp_adv1864 hx0 hgp hsp hsl hal hbs R $$ HC HΦ Hb Hlo H6 HSp HW HV HL HT HX
  iintro %w %g1 %⟨hw, hg1, w10, w11⟩ Hlo H6 HSp HW HV HT
  sl_step Hc
  sl_regs u hu
  have uA : Clobbers v u (1 :: callerSaved) := by rw [← hu]; eclobu hw
  have u2 : u 2 = x 2 - 160 := by rw [uA 2 (by decide)]; exact R.2.1
  have u10 : u 10 = x 10 := by rw [← hu]; sl_simp; exact w10
  ihave ⟨Hlo, Hs⟩ := (pp_carve 198 (by omega) hsl).1 $$ Hlo
  iapply load_lv_spec (x := u) (f := g1) (i := i) (kd := kd) (by rw [uA 0 (by decide)]; exact hv0)
    (by rw [uA 3 (by decide)]; exact hv3) (by rw [u2]; bv_omega) (by rw [u2]; bv_omega)
    (by rw [u10]; exact hal) hals (by rw [← hu]; sl_simp; rw [w11]; exact hlv.1)
    (by rw [← hu]; sl_simp; rw [w11]; exact hlv.2.1) hlv.2.2.1
    (fun h => by have := hok.2.2.1; subst h; simp [lvW] at this; omega)
    (fun h => by have := hok.2.2.1; subst h; simp [lvW] at this; omega) $$ HC HΦ HPN HV [Hs] HW [Hfs] HE [Hcs]
  · rw [u2, show x 2 - 160 - BitVec.ofNat 64 (8 * 198) = x 2 - 160 - 1584 by rfl]; iexact Hs
  · rw [u10]; iexact Hfs
  · unfold lvCs; iexact Hcs
  iintro %z %hz Hs HW HV Hfs HE Hcs
  ihave ⟨%hb1, HE⟩ := emAt_ok $$ HE
  have ok1 := lvLoad_ok hok hlv.c hb1.2 hb1.1
  have zA : Clobbers v z (1 :: callerSaved) := cl_ext uA hz (by decide)
  have z8 : z 8 = x 10 := by rw [zA 8 (by decide)]; exact R.2.2
  rw [show u 1 &&& 18446744073709551614#64 = &primary_postfix+0x1dc#64 by rw [← hu]; sl_simp, u2, u10]
  ihave Hlo : ppLo x n $$ [Hlo Hs]
  · iapply (pp_carve 198 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 160 - BitVec.ofNat 64 (8 * 198) = x 2 - 160 - 1584 by rfl]; iexact Hs
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y (1 :: callerSaved) := by rw [← hy]; eclobu zA
  have y2 : y 2 = x 2 - 160 := by rw [yA 2 (by decide)]; exact R.2.1
  have y10 : y 10 = x 10 := by rw [← hy]; sl_simp; exact z8
  ihave ⟨Hlo, Hs⟩ := (pp_carve 202 (by omega) hsl).1 $$ Hlo
  ihave Hs : slots (y 2 - 1616) 202 $$ [Hs]
  · rw [y2, show x 2 - 160 - BitVec.ofNat 64 (8 * 202) = x 2 - 160 - 1616 by rfl]; iexact Hs
  ihave HT : cTk (y 10) src bs $$ [HT]
  · rw [y10]; iexact HT
  ihave ⟨HPo, HGc⟩ := globalsInv_props $$ HG
  iapply prop_name_spec (x := y) (f := g1) (by rw [yA 0 (by decide)]; exact hv0)
    (by rw [yA 3 (by decide)]; exact hv3) (by rw [y2]; bv_omega) (by rw [y2]; bv_omega)
    (by rw [y10]; exact hal) hbs hsrc $$ HC HΦ Hb
    [Hlo H6 HSp H2 S88 H4 S72 S64 S56 S48 S40 S32 S24 S16 S8 HGc HN K Hfs HE Hcs Hlc] Hs HW HPo HV HT
  iintro %x' %f' %idx %⟨hx', hf', x10'⟩ #HPN' Hs HW HPo HV HT
  ihave %hidx := pn_lt $$ HPN'
  ihave #HPN4 := lvPN_prop $$ HPN'
  ihave HG := HGc $$ HPo
  ihave Hlo : ppLo x n $$ [Hlo Hs]
  · iapply (pp_carve 202 (by omega) hsl).2; iframe Hlo
    rw [y2, show x 2 - 160 - BitVec.ofNat 64 (8 * 202) = x 2 - 160 - 1616 by rfl]; iexact Hs
  rw [y10]
  have xA : Clobbers v x' (1 :: callerSaved) := cl_ext yA hx' (by decide)
  rw [show y 1 &&& 18446744073709551614#64 = &primary_postfix+0x1e4#64 by rw [← hy]; sl_simp]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w3 hw3
  have w3A : Clobbers v w3 (1 :: 18 :: 21 :: callerSaved) := by rw [← hw3]; eclobu (xA.mono (by decide))
  have hLI : LI x f w3 f' e (lvLoad e' kd i) opn 4#32 idx := by
    refine ⟨ppr_cl R w3A (by decide), hF.keep (hg1.trans hf'), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      by simpa [lvW] using ok1, ⟨by omega, .inr (.inr (.inr (.inr rfl))), fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩⟩
    · rw [w3A 9 (by decide)]; exact h9
    · rw [w3A 20 (by decide)]; exact h20
    · rw [w3A 22 (by decide)]; exact h22
    · rw [w3A 23 (by decide)]; exact h23
    · rw [w3A 24 (by decide)]; exact h24
    · rw [← hw3]; sl_simp; rw [x10']
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [← hw3]; sl_simp; rw [xA 0 (by decide), hv0]; rfl
  iapply IH $$ %w3 %f' %(lvLoad e' kd i) %4#32 %idx %hLI HPN4 [-HT Hfs HE Hcs Hlc] [-]
  · simp only [ppBd, ppFr]
    iframe Hlo; iframe HW; iframe HG; iframe HV; iframe HN; iframe K
    iframe H6; iframe HSp; iframe H2; iframe S88; iframe H4; iframe S72; iframe S64; iframe S56
    iframe S48; iframe S40; iframe S32; iframe S24; iframe S16; iexact S8
  · iapply pSt_eq.2; iframe HT; simp only [psRest]; iframe Hfs; iframe HE
    rw [lvLoad_nl]; iframe Hlc; unfold lvCs; iexact Hcs

/-- `40001c14`: `syntax_error("expected '%s' ...", "]", cur.len, cur.start)`. -/
theorem pp_err1c14 {u g : Nat → BitVec 64} {t1 : Tok} (h2 : u 2 = x 2 - 160) (h8 : u 8 = x 10)
    (hu0 : u 0 = 0) (hu3 : u 3 = gpAddr) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ cpVarsF fa -∗ ppLo x n -∗
      rtWorld -∗ tokAt (x 10 + 32#64) src bs t1 -∗ WP (AExpr.run ⟨&primary_postfix+0x4f0#64, u, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb HV Hlo HW HT
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ HT
  ihave ⟨K2a, K2b⟩ := cs_split8 _ _ $$ K2
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  iapply pp_se_ex hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (off := t1.off) 544 (cMsg "]")
    (by rw [← hw]; sl_simp; try exact h2) (by rw [← hw]; sl_simp; try exact hu0)
    (by rw [← hw]; sl_simp; try exact hu3) (by rw [← hw]; sl_simp; try rfl)
    (by rw [← hw]; sl_simp; try rfl) rbrk_img (by unfold postTextLen; omega) (by decide) (by decide)
    (by rw [← hw]; sl_simp) (by omega) $$ HC HΦ Hb HV Hlo HW

set_option maxHeartbeats 4000000 in
/-- `40001e5c`: `syntax_error("nesting too deep")`. -/
theorem pp_err1e5c {u g : Nat → BitVec 64} (h2 : u 2 = x 2 - 160) (hu0 : u 0 = 0) (hu3 : u 3 = gpAddr) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ ppLo x n -∗ rtWorld -∗
      WP (AExpr.run ⟨&primary_postfix+0x738#64, u, g⟩) {{ Φ }} := by
  iintro #HC #HΦ HV Hlo HW
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  iapply pp_se_lit hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (g := g) 496 _
    (by rw [← hw]; sl_simp; try exact h2) (by rw [← hw]; sl_simp; try exact hu0)
    (by rw [← hw]; sl_simp; try exact hu3) (by rw [← hw]; sl_simp; try rfl) nest_img (by unfold postTextLen; omega)
    (by decide) (by decide) (by decide) $$ HC HΦ HV Hlo HW

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40001b5c`: indexing `[e]`. -/
theorem pp_brk {v g : Nat → BitVec 64} {e' : Em} {kd : BitVec 32} {i o : Nat} {ln : BitVec 32} {t2 : Tok}
    (R : PPR x v) (hF : FB f g) (h9 : v 9 = 1#64) (h20 : v 20 = 1000#64) (h22 : v 22 = 0xffffffff#64)
    (h23 : v 23 = 40#64) (h24 : v 24 = 91#64) (h21 : v 21 = BitVec.ofNat 64 i)
    (hok : ExprOk e e' opn (lvW kd)) (hlv : LvOk (v 18) e' kd i) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ ppLH x f Φ fa src bs s e opn ls n -∗
      □ PPI -∗ □ lvPN kd i -∗ ppBd x f Φ fa src bs s e opn ls n -∗ lxAt (x 10) src bs o ln -∗
      tokW (x 10 + 32#64) -∗ tokAt (x 10 + 80#64) src bs t2 -∗ psRest (x 10) s e' ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x438#64, v, g⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  unfold PPI
  iintro #HC #HΦ #Hb #IH #HPI #HPN ⟨Hlo, ⟨H6, HSp, H2, S88, H4, S72, S64, S56, S48, S40, S32, S24, S16, S8⟩, HW,
    HG, HV, HN, K⟩ HL HT HX ⟨Hfs, HE, Hcs, Hlc⟩
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  iapply pp_adv1b5c hx0 hgp hsp hsl hal hbs R $$ HC HΦ Hb Hlo H6 HSp HW HV HL HT HX
  iintro %w %g1 %⟨hw, hg1, w10, w11⟩ Hlo H6 HSp HW HV HT
  sl_step Hc
  sl_regs u hu
  have uA : Clobbers v u (1 :: callerSaved) := by rw [← hu]; eclobu hw
  have u2 : u 2 = x 2 - 160 := by rw [uA 2 (by decide)]; exact R.2.1
  have u10 : u 10 = x 10 := by rw [← hu]; sl_simp; exact w10
  ihave ⟨Hlo, Hs⟩ := (pp_carve 198 (by omega) hsl).1 $$ Hlo
  iapply load_lv_spec (x := u) (f := g1) (i := i) (kd := kd) (by rw [uA 0 (by decide)]; exact hv0)
    (by rw [uA 3 (by decide)]; exact hv3) (by rw [u2]; bv_omega) (by rw [u2]; bv_omega)
    (by rw [u10]; exact hal) hals (by rw [← hu]; sl_simp; rw [w11]; exact hlv.1)
    (by rw [← hu]; sl_simp; rw [w11]; exact hlv.2.1) hlv.2.2.1
    (fun h => by have := hok.2.2.1; subst h; simp [lvW] at this; omega)
    (fun h => by have := hok.2.2.1; subst h; simp [lvW] at this; omega) $$ HC HΦ HPN HV [Hs] HW [Hfs] HE [Hcs]
  · rw [u2, show x 2 - 160 - BitVec.ofNat 64 (8 * 198) = x 2 - 160 - 1584 by rfl]; iexact Hs
  · rw [u10]; iexact Hfs
  · unfold lvCs; iexact Hcs
  iintro %z %hz Hs HW HV Hfs HE Hcs
  ihave ⟨%hb1, HE⟩ := emAt_ok $$ HE
  have ok1 := lvLoad_ok hok hlv.c hb1.2 hb1.1
  have zA : Clobbers v z (1 :: callerSaved) := cl_ext uA hz (by decide)
  have z2 : z 2 = x 2 - 160 := by rw [zA 2 (by decide)]; exact R.2.1
  have z8 : z 8 = x 10 := by rw [zA 8 (by decide)]; exact R.2.2
  rw [show u 1 &&& 18446744073709551614#64 = &primary_postfix+0x4bc#64 by rw [← hu]; sl_simp, u2, u10]
  ihave Hlo : ppLo x n $$ [Hlo Hs]
  · iapply (pp_carve 198 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 160 - BitVec.ofNat 64 (8 * 198) = x 2 - 160 - 1584 by rfl]; iexact Hs
  sl_step Hc with HN
  all_goals try (rw [z8]; bv_omega)
  sl_step Hc
  sl_step Hc
  all_goals try (rw [z8]; bv_omega)
  sl_step Hc
  sl_cases hlt
  · sl_regs w2 hw2
    iapply pp_err1e5c hx0 hgp hsp hsl hal hals hbs hsrc hn (u := w2)
      (by rw [← hw2]; sl_simp; exact z2) (by rw [← hw2]; sl_simp; rw [zA 0 (by decide)]; exact hv0)
      (by rw [← hw2]; sl_simp; rw [zA 3 (by decide)]; exact hv3) $$ HC HΦ HV Hlo HW
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have hn1 : n < 1000 := by
    apply Classical.byContradiction; intro hc
    have : n = 1000 := by omega
    subst this; rw [zA 20 (by decide), h20] at hlt; exact hlt (by decide)
  have yA : Clobbers v y (1 :: callerSaved) := by rw [← hy]; eclobu zA
  have y2 : y 2 = x 2 - 160 := by rw [yA 2 (by decide)]; exact R.2.1
  have y10 : y 10 = x 10 := by rw [← hy]; sl_simp; exact z8
  have hW := ppW_succ (n := n) (by omega)
  have hWl := ppW_le n
  have hE : pEnv y src bs s (ppW (n + 1)) :=
    ⟨by rw [yA 0 (by decide)]; exact hv0, by rw [yA 3 (by decide)]; exact hv3,
      by rw [y2]; bv_omega, by rw [y2]; bv_omega, by rw [y10]; exact hal, hals, hbs, hsrc.1, hsrc.2⟩
  ihave ⟨Hlo, Hz⟩ := (ppLo_ppi (by omega)).1 $$ Hlo
  iapply HPI $$ %y %g1 %Φ %pm %fa %fn %src %bs %s %(lvLoad e' kd i) %opn %ls %(n + 1) %1
    %⟨hE, by rw [← hy]; sl_simp; rw [zA 0 (by decide), hv0]; rfl, by omega, by omega, ok1.2.1⟩
    HC HΦ Hb [Hlo] HW HG HV [HT Hfs HE Hcs Hlc] [HN] [-]
  · rw [y2]; iexact Hlo
  · rw [y10]; iapply pSt_eq.2; iframe HT; simp only [psRest]; iframe Hfs; iframe HE
    rw [lvLoad_nl]; iframe Hlc; unfold lvCs; iexact Hcs
  · rw [y10]; simp only [nestAt]; rw [← nest_inc hn1]; iexact HN
  simp only [ppiK]
  rw [show y 1 &&& 18446744073709551614#64 = &primary_postfix+0x4d8#64 by rw [← hy]; sl_simp, y2, y10]
  iintro %x' %f' %e3 %⟨hx', hf', ok3⟩ Hs HW HG HV HP HN
  ihave Hlo : ppLo x n $$ [Hs Hz]
  · iapply (ppLo_ppi (by omega)).2; iframe
  have xA : Clobbers v x' (1 :: callerSaved) := cl_ext yA hx' (by decide)
  have x2' : x' 2 = x 2 - 160 := by rw [xA 2 (by decide)]; exact R.2.1
  have x8' : x' 8 = x 10 := by rw [xA 8 (by decide)]; exact R.2.2
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%o', %ln', %t1, %t2', HL, H1, HX⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  ihave ⟨K0a, K0b⟩ := cs_split8 _ _ $$ K0
  sl_step Hc with HN
  all_goals try (rw [x8']; bv_omega)
  sl_step Hc
  all_goals try (rw [x8']; bv_omega)
  sl_step Hc
  sl_step Hc
  all_goals try (rw [x8']; bv_omega)
  sl_step Hc
  sl_step Hc
  ihave K0 := ptsN_join8 _ _ $$ [K0a K0b]
  · iframe
  ihave HN : nestAt (x 10) n $$ [HN]
  · simp only [nestAt]; rw [← nest_dec hn1]; iexact HN
  sl_cases hk
  · ihave ⟨K2a, K2b⟩ := cs_split8 _ _ $$ K2
    sl_step Hc
    all_goals try (rw [x8']; bv_omega)
    ihave K2 := ptsN_join8 _ _ $$ [K2a K2b]
    · iframe
    sl_step Hc
    sl_cases hl
    · sl_regs w2 hw2
      iapply pp_err1c14 hx0 hgp hsp hsl hal hals hbs hsrc hn (u := w2) (t1 := t1)
        (by rw [← hw2]; sl_simp; exact x2') (by rw [← hw2]; sl_simp; exact x8')
        (by rw [← hw2]; sl_simp; rw [xA 0 (by decide)]; exact hv0)
        (by rw [← hw2]; sl_simp; rw [xA 3 (by decide)]; exact hv3) $$ HC HΦ Hb HV Hlo HW
        [K0 K1 K2 K3 K4 K5 KD]
      iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
      iframe
    sl_step Hc
    all_goals try (rw [x8']; bv_omega)
    sl_step Hc
    ihave ⟨%h0b, HS⟩ := (show cstrQ src .discard rwPerm bs ⊢
      iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
    ihave ⟨#Hj, -⟩ := bytesQ_read (bs ++ [0]) t1.off src (by simp; omega) $$ HS
    sl_step Hc with Hj
    all_goals try bv_omega
    sl_step Hc
    sl_cases hb
    · sl_regs w2 hw2
      iapply pp_err1c14 hx0 hgp hsp hsl hal hals hbs hsrc hn (u := w2) (t1 := t1)
        (by rw [← hw2]; sl_simp; exact x2') (by rw [← hw2]; sl_simp; exact x8')
        (by rw [← hw2]; sl_simp; rw [xA 0 (by decide)]; exact hv0)
        (by rw [← hw2]; sl_simp; rw [xA 3 (by decide)]; exact hv3) $$ HC HΦ Hb HV Hlo HW
        [K0 K1 K2 K3 K4 K5 KD]
      iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
      iframe
    sl_regs w2 hw2
    have w2A : Clobbers v w2 (1 :: callerSaved) := by rw [← hw2]; eclobu xA
    iapply pp_adv1c48 hx0 hgp hsp hsl hal hbs (ppr_cl R w2A (by decide)) (o := o') (ln := ln') (t2 := t2')
      $$ HC HΦ Hb Hlo H6 HSp HW HV HL [K0 K1 K2 K3 K4 K5] HX
    · iexists _, _, _, _, _, _; iframe
    iintro %w3 %g3 %⟨hw3, hg3, w318⟩ Hlo H6 HSp HW HV HT
    have w3A : Clobbers v w3 (1 :: 18 :: callerSaved) := cl_ext (w2A.mono (by decide)) hw3 (by decide)
    have hLI : LI x f w3 g3 e e3 opn 3#32 i := by
      refine ⟨ppr_cl R w3A (by decide), hF.keep ((hg1.trans hf').trans hg3), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ⟨hlv.c.1, .inr (.inr (.inr (.inl rfl))), fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩⟩
      · rw [w3A 9 (by decide)]; exact h9
      · rw [w3A 20 (by decide)]; exact h20
      · rw [w3A 22 (by decide)]; exact h22
      · rw [w3A 23 (by decide)]; exact h23
      · rw [w3A 24 (by decide)]; exact h24
      · rw [w3A 21 (by decide)]; exact h21
      · rw [w318]; rfl
      · have := ok1.trans ok3; simpa [lvW] using this
    ihave #HPN3 := lvPN_ne (kd := 3#32) (i := i) (by decide)
    iapply IH $$ %w3 %g3 %e3 %3#32 %i %hLI HPN3 [-HT Hfs HE Hcs Hlc] [-]
    · simp only [ppBd, ppFr]
      iframe Hlo; iframe HW; iframe HG; iframe HV; iframe HN; iframe K
      iframe H6; iframe HSp; iframe H2; iframe S88; iframe H4; iframe S72; iframe S64; iframe S56
      iframe S48; iframe S40; iframe S32; iframe S24; iframe S16; iexact S8
    · iapply pSt_eq.2
      iframe HT; simp only [psRest]; iframe Hfs; iframe HE; iframe Hcs; iexact Hlc
  sl_regs w2 hw2
  iapply pp_err1c14 hx0 hgp hsp hsl hal hals hbs hsrc hn (u := w2) (t1 := t1)
    (by rw [← hw2]; sl_simp; exact x2') (by rw [← hw2]; sl_simp; exact x8')
    (by rw [← hw2]; sl_simp; rw [xA 0 (by decide)]; exact hv0)
    (by rw [← hw2]; sl_simp; rw [xA 3 (by decide)]; exact hv3) $$ HC HΦ Hb HV Hlo HW [K0 K1 K2 K3 K4 K5 KD]
  iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
  iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `400019e8`: `syntax_error("expected '%s' ...", ")", cur.len, cur.start)`. -/
theorem pp_err19e8 {u g : Nat → BitVec 64} {t1 : Tok} (h2 : u 2 = x 2 - 160) (hu0 : u 0 = 0) (hu3 : u 3 = gpAddr) (h13 : u 13 = src + BitVec.ofNat 64 t1.off) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ cpVarsF fa -∗ ppLo x n -∗
      rtWorld -∗ tokAt (x 10 + 32#64) src bs t1 -∗ WP (AExpr.run ⟨&primary_postfix+0x2c4#64, u, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb HV Hlo HW HT
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%ht1, -⟩ := tokAt_eq.1 $$ HT
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  iapply pp_se_ex hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (off := t1.off) 520 (cMsg ")")
    (by rw [← hw]; sl_simp; try exact h2) (by rw [← hw]; sl_simp; try exact hu0)
    (by rw [← hw]; sl_simp; try exact hu3) (by rw [← hw]; sl_simp; try rfl)
    (by rw [← hw]; sl_simp; try rfl) rpar_img (by unfold postTextLen; omega) (by decide) (by decide)
    (by rw [← hw]; sl_simp; exact h13) (by omega) $$ HC HΦ Hb HV Hlo HW

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40001a24`: the closing `)` of a call with `m` arguments. -/
theorem pp_close {v g : Nat → BitVec 64} {e' : Em} {m i o : Nat} {ln : BitVec 32} {t2 : Tok}
    (hA : AI x f v g e e' opn m i) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ ppLH x f Φ fa src bs s e opn ls n -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ lxAt (x 10) src bs o ln -∗ tokW (x 10 + 32#64) -∗
      tokAt (x 10 + 80#64) src bs t2 -∗ psRest (x 10) s e' ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x300#64, v, g⟩) {{ Φ }} := by
  have hm := hA.m
  obtain ⟨R, hF, h9, h20, h22, h23, h24, h21, hi, h18, hok⟩ := hA
  have h1 := ppW_ge n
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  iintro #HC #HΦ #Hb #IH ⟨Hlo, ⟨H6, HSp, H2, S88, H4, S72, S64, S56, S48, S40, S32, S24, S16, S8⟩, HW, HG,
    HV, HN, K⟩ HL HT HX ⟨Hfs, HE, Hcs, Hlc⟩
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  iapply pp_adv1a24 hx0 hgp hsp hsl hal hbs R $$ HC HΦ Hb Hlo H6 HSp HW HV HL HT HX
  iintro %w %g1 %⟨hw, hg1, -⟩ Hlo H6 HSp HW HV HT
  sl_step Hc
  sl_step Hc
  sl_cases hlt
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs w2 hw2
    have w2A : Clobbers v w2 (1 :: callerSaved) := by rw [← hw2]; eclobu hw
    iapply pp_se_lit hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w2) (g := g1) 656 _
      (by rw [w2A 2 (by decide)]; exact R.2.1) (by rw [w2A 0 (by decide)]; exact hv0)
      (by rw [w2A 3 (by decide)]; exact hv3) (by rw [← hw2]; sl_simp; try rfl) targs_img (by unfold postTextLen; omega)
      (by decide) (by decide) (by decide) $$ HC HΦ HV Hlo HW
  have wA : Clobbers v w (1 :: callerSaved) := hw
  have w0 : w 0 = 0 := by rw [wA 0 (by decide)]; exact hv0
  have hm2 : m ≤ 255 := slt255 hm (by rw [w0, wA 18 (by decide), h18] at hlt; simpa using hlt)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w2 hw2
  have w2A : Clobbers v w2 (1 :: callerSaved) := by rw [← hw2]; eclobu wA
  have w22 : w2 2 = x 2 - 160 := by rw [w2A 2 (by decide)]; exact R.2.1
  have w210 : w2 10 = x 10 := by rw [← hw2]; sl_simp; rw [wA 8 (by decide)]; exact R.2.2
  ihave ⟨Hlo, Hs⟩ := (pp_carve 190 (by omega) hsl).1 $$ Hlo
  iapply emit_op_effect_spec (x := w2) (f := g1) (op := 36) (pops := m + 1) (pushes := 1)
    (by rw [w2A 0 (by decide)]; exact hv0) (by rw [w2A 3 (by decide)]; exact hv3)
    (by rw [w22]; bv_omega) (by rw [w22]; bv_omega) (by rw [w210]; exact hal) hals
    (by rw [← hw2]; sl_simp; try (rw [w0]; try rfl))
    (by rw [← hw2]; sl_simp; rw [wA 18 (by decide), h18]; exact addw1 (by omega))
    (by rw [← hw2]; sl_simp; try (rw [w0]; try rfl))
    (by decide) (by have := hok.2.2.1; omega) (by decide) $$ HC HΦ HV [Hs] HW [Hfs] HE [-]
  · rw [w22, show x 2 - 160 - BitVec.ofNat 64 (8 * 190) = x 2 - 160 - 1520 by rfl]; iexact Hs
  · rw [w210]; iexact Hfs
  iintro %- %w3 %hw3 Hs HW HV Hfs HE
  rw [show w2 1 &&& 18446744073709551614#64 = &primary_postfix+0x390#64 by rw [← hw2]; sl_simp, w22, w210]
  ihave Hlo : ppLo x n $$ [Hlo Hs]
  · iapply (pp_carve 190 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 160 - BitVec.ofNat 64 (8 * 190) = x 2 - 160 - 1520 by rfl]; iexact Hs
  have w3A : Clobbers v w3 (1 :: callerSaved) := cl_ext w2A hw3 (by decide)
  have w38 : w3 8 = x 10 := by rw [w3A 8 (by decide)]; exact R.2.2
  sl_step Hc
  all_goals try (rw [w38]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have w3A' : Clobbers v w3 (18 :: 1 :: callerSaved) := w3A.mono (by decide)
  have yA : Clobbers v y (18 :: 1 :: callerSaved) := by rw [← hy]; eclobu w3A'
  have y2 : y 2 = x 2 - 160 := by rw [yA 2 (by decide)]; exact R.2.1
  have y10 : y 10 = s := by rw [← hy]; sl_simp
  have y11 : y 11 = BitVec.ofNat 64 m := by rw [← hy]; sl_simp; rw [w3A 18 (by decide), h18]
  ihave ⟨Hlo, Hs⟩ := (pp_carve 184 (by omega) hsl).1 $$ Hlo
  iapply emit_byte_em (x := y) (f := g1) (by rw [yA 0 (by decide)]; exact hv0)
    (by rw [yA 3 (by decide)]; exact hv3) (by rw [y2]; bv_omega) (by rw [y2]; bv_omega)
    (by rw [y10]; exact hals) $$ HC HΦ HV [Hs] HW [HE]
  · rw [y2, show x 2 - 160 - BitVec.ofNat 64 (8 * 184) = x 2 - 160 - 1472 by rfl]; iexact Hs
  · rw [y10]; iexact HE
  iintro %y' %hy' Hs HW HV HE
  rw [show y 1 &&& 18446744073709551614#64 = &primary_postfix+0x3a0#64 by rw [← hy]; sl_simp, y2, y10, y11]
  ihave Hlo : ppLo x n $$ [Hlo Hs]
  · iapply (pp_carve 184 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 160 - BitVec.ofNat 64 (8 * 184) = x 2 - 160 - 1472 by rfl]; iexact Hs
  have e8 : (BitVec.ofNat 64 m).setWidth 8 = BitVec.ofNat 8 m := by
    apply BitVec.eq_of_toNat_eq; simp; try omega
  rw [e8, show ((e'.emitOpEffect 36 (m + 1) 1).emitByte (BitVec.ofNat 8 m)) =
    e'.emitIns 36 (m + 1) 1 [BitVec.ofNat 8 m] from rfl]
  ihave ⟨%hb2, HE⟩ := emAt_ok $$ HE
  sl_step Hc
  sl_regs w4 hw4
  have y'A : Clobbers v y' (18 :: 1 :: callerSaved) := cl_ext yA hy' (by decide)
  have w4A : Clobbers v w4 (18 :: 1 :: callerSaved) := by rw [← hw4]; eclobu y'A
  have ok2 := ins_ok (op := 36) (po := m + 1) (pu := 1) (args := [BitVec.ofNat 8 m]) hok (by decide)
    (by decide) rfl (eff_call ⟨m, by omega⟩) (by omega) hb2.2 hb2.1 (by nop) (by nop) (by nop)
  have ok2' : ExprOk e (e'.emitIns 36 (m + 1) 1 [BitVec.ofNat 8 m]) opn (lvW 0#32) := by
    rw [show lvW 0#32 = 1 + m - (m + 1) + 1 by simp [lvW]; try omega]; exact ok2
  have hLI : LI x f w4 g1 e (e'.emitIns 36 (m + 1) 1 [BitVec.ofNat 8 m]) opn 0#32 i := by
    refine ⟨ppr_cl R w4A (by decide), hF.keep hg1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ok2',
      ⟨hi, .inl rfl, by nop, by nop⟩⟩
    · rw [w4A 9 (by decide)]; exact h9
    · rw [w4A 20 (by decide)]; exact h20
    · rw [w4A 22 (by decide)]; exact h22
    · rw [w4A 23 (by decide)]; exact h23
    · rw [w4A 24 (by decide)]; exact h24
    · rw [w4A 21 (by decide)]; exact h21
    · rw [← hw4]; sl_simp; rw [hy' 18 (by decide), ← hy]; sl_simp; rw [w3A 0 (by decide), hv0]; rfl
  ihave #HPN0 := lvPN_ne (kd := 0#32) (i := i) (by decide)
  iapply IH $$ %w4 %g1 %(e'.emitIns 36 (m + 1) 1 [BitVec.ofNat 8 m]) %0#32 %i %hLI HPN0 [-HT Hfs HE Hcs Hlc] [-]
  · simp only [ppBd, ppFr]
    iframe Hlo; iframe HW; iframe HG; iframe HV; iframe HN; iframe K
    iframe H6; iframe HSp; iframe H2; iframe S88; iframe H4; iframe S72; iframe S64; iframe S56
    iframe S48; iframe S40; iframe S32; iframe S24; iframe S16; iexact S8
  · iapply pSt_eq.2
    iframe HT; simp only [psRest]; iframe Hfs; iframe HE
    rw [emitIns_nc, emitIns_nl, emitIns_ni]; iframe Hcs; iexact Hlc

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `400019ac`: one argument, then `,` (loop) or `)` (close). -/
theorem pp_arg {v g : Nat → BitVec 64} {e' : Em} {m i : Nat} (hA : AI x f v g e e' opn m i) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ ppLH x f Φ fa src bs s e opn ls n -∗
      □ PPI -∗ □ paLH x f Φ fa src bs s e opn ls n i -∗ ppBd x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e' ls -∗ WP (AExpr.run ⟨&primary_postfix+0x288#64, v, g⟩) {{ Φ }} := by
  have hm := hA.m
  obtain ⟨R, hF, h9, h20, h22, h23, h24, h21, hi, h18, hok⟩ := hA
  have h1 := ppW_ge n
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  unfold PPI
  iintro #HC #HΦ #Hb #IH #HPI #IA ⟨Hlo, HFr, HW, HG, HV, HN, K⟩ HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc with HN
  all_goals try (rw [R.2.2]; try bv_omega)
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [R.2.2]; try bv_omega)
  sl_step Hc
  sl_cases hlt
  · sl_regs w2 hw2
    iapply pp_err1e5c hx0 hgp hsp hsl hal hals hbs hsrc hn (u := w2)
      (by rw [← hw2]; sl_simp; try exact R.2.1) (by rw [← hw2]; sl_simp; try exact hv0)
      (by rw [← hw2]; sl_simp; try exact hv3) $$ HC HΦ HV Hlo HW
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have hn1 : n < 1000 := by
    apply Classical.byContradiction; intro hc
    have : n = 1000 := by omega
    subst this; rw [h20] at hlt; exact hlt (by decide)
  have yA : Clobbers v y (1 :: callerSaved) := by
    rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: callerSaved))
  have y2 : y 2 = x 2 - 160 := by rw [yA 2 (by decide)]; exact R.2.1
  have y10 : y 10 = x 10 := by rw [← hy]; sl_simp; exact R.2.2
  have hW := ppW_succ (n := n) (by omega)
  have hWl := ppW_le n
  have hE : pEnv y src bs s (ppW (n + 1)) :=
    ⟨by rw [yA 0 (by decide)]; exact hv0, by rw [yA 3 (by decide)]; exact hv3,
      by rw [y2]; bv_omega, by rw [y2]; bv_omega, by rw [y10]; exact hal, hals, hbs, hsrc.1, hsrc.2⟩
  ihave ⟨Hlo, Hz⟩ := (ppLo_ppi (by omega)).1 $$ Hlo
  iapply HPI $$ %y %g %Φ %pm %fa %fn %src %bs %s %e' %opn %ls %(n + 1) %1
    %⟨hE, by rw [← hy]; sl_simp; try (rw [hv0]; try rfl), by omega, by omega, hok.2.1⟩
    HC HΦ Hb [Hlo] HW HG HV [HP] [HN] [-]
  · rw [y2]; iexact Hlo
  · rw [y10]; iexact HP
  · rw [y10]; simp only [nestAt]; rw [← nest_inc hn1]; iexact HN
  simp only [ppiK]
  rw [show y 1 &&& 18446744073709551614#64 = &primary_postfix+0x2a4#64 by rw [← hy]; sl_simp, y2, y10]
  iintro %x' %f' %e3 %⟨hx', hf', ok3⟩ Hs HW HG HV HP HN
  ihave Hlo : ppLo x n $$ [Hs Hz]
  · iapply (ppLo_ppi (by omega)).2; iframe
  have xA : Clobbers v x' (1 :: callerSaved) := cl_ext yA hx' (by decide)
  have x2' : x' 2 = x 2 - 160 := by rw [xA 2 (by decide)]; exact R.2.1
  have x8' : x' 8 = x 10 := by rw [xA 8 (by decide)]; exact R.2.2
  have hok3 := hok.trans ok3
  have hm3 : m + 1 ≤ 30000 := by
    have := hok3.2.1.2.2.2.1; have := hok3.2.1.2.2.2.2.1; have := hok3.2.2.1; omega
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%o', %ln', %t1, %t2', HL, H1, HX⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  ihave ⟨K0a, K0b⟩ := cs_split8 _ _ $$ K0
  sl_step Hc with HN
  all_goals try (rw [x8']; bv_omega)
  sl_step Hc
  all_goals try (rw [x8']; bv_omega)
  sl_step Hc
  sl_step Hc
  all_goals try (rw [x8']; bv_omega)
  sl_step Hc
  sl_step Hc
  ihave K0 := ptsN_join8 _ _ $$ [K0a K0b]
  · iframe
  ihave HN : nestAt (x 10) n $$ [HN]
  · simp only [nestAt]; rw [← nest_dec hn1]; iexact HN
  ihave ⟨K2a, K2b⟩ := cs_split8 _ _ $$ K2
  sl_cases hk
  rotate_left
  · sl_step Hc
    all_goals try (rw [x8']; bv_omega)
    sl_step Hc
    all_goals try (rw [x8']; bv_omega)
    ihave K2 := ptsN_join8 _ _ $$ [K2a K2b]
    · iframe
    sl_regs w2 hw2
    iapply pp_err19e8 hx0 hgp hsp hsl hal hals hbs hsrc hn (u := w2) (t1 := t1)
      (by rw [← hw2]; sl_simp; exact x2')
      (by rw [← hw2]; sl_simp; rw [xA 0 (by decide)]; exact hv0)
      (by rw [← hw2]; sl_simp; rw [xA 3 (by decide)]; exact hv3) (by rw [← hw2]; sl_simp)
      $$ HC HΦ Hb HV Hlo HW [K0 K1 K2 K3 K4 K5 KD]
    iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
    iframe
  sl_step Hc
  all_goals try (rw [x8']; bv_omega)
  sl_step Hc
  all_goals try (rw [x8']; bv_omega)
  ihave K2 := ptsN_join8 _ _ $$ [K2a K2b]
  · iframe
  sl_step Hc
  sl_step Hc
  sl_cases hl
  · sl_regs w2 hw2
    iapply pp_err19e8 hx0 hgp hsp hsl hal hals hbs hsrc hn (u := w2) (t1 := t1)
      (by rw [← hw2]; sl_simp; exact x2')
      (by rw [← hw2]; sl_simp; rw [xA 0 (by decide)]; exact hv0)
      (by rw [← hw2]; sl_simp; rw [xA 3 (by decide)]; exact hv3) (by rw [← hw2]; sl_simp)
      $$ HC HΦ Hb HV Hlo HW [K0 K1 K2 K3 K4 K5 KD]
    iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
    iframe
  ihave ⟨%h0b, HS⟩ := (show cstrQ src .discard rwPerm bs ⊢
    iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
  ihave ⟨#Hj, -⟩ := bytesQ_read (bs ++ [0]) t1.off src (by simp; omega) $$ HS
  sl_step Hc with Hj
  all_goals try bv_omega
  sl_step Hc
  have hA' : ∀ w g', Clobbers v w (1 :: 18 :: callerSaved) → w 18 = BitVec.ofNat 64 (m + 1) → FKeep f' g' →
      AI x f w g' e e3 opn (m + 1) i := fun w g' hw h18' hg' =>
    ⟨ppr_cl R hw (by decide), hF.keep (hf'.trans hg'), by rw [hw 9 (by decide)]; exact h9,
      by rw [hw 20 (by decide)]; exact h20, by rw [hw 22 (by decide)]; exact h22,
      by rw [hw 23 (by decide)]; exact h23, by rw [hw 24 (by decide)]; exact h24,
      by rw [hw 21 (by decide)]; exact h21, hi, h18',
      by rw [show 1 + (m + 1) = 1 + m + 1 by omega]; exact hok3⟩
  sl_step Hc
  sl_cases hc
  · sl_step Hc
    sl_cases hl2
    · sl_regs w2 hw2
      iapply pp_err19e8 hx0 hgp hsp hsl hal hals hbs hsrc hn (u := w2) (t1 := t1)
        (by rw [← hw2]; sl_simp; exact x2')
        (by rw [← hw2]; sl_simp; rw [xA 0 (by decide)]; exact hv0)
        (by rw [← hw2]; sl_simp; rw [xA 3 (by decide)]; exact hv3) (by rw [← hw2]; sl_simp)
        $$ HC HΦ Hb HV Hlo HW [K0 K1 K2 K3 K4 K5 KD]
      iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
      iframe
    sl_step Hc with Hj
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_cases hp
    · sl_regs w2 hw2
      iapply pp_err19e8 hx0 hgp hsp hsl hal hals hbs hsrc hn (u := w2) (t1 := t1)
        (by rw [← hw2]; sl_simp; exact x2')
        (by rw [← hw2]; sl_simp; rw [xA 0 (by decide)]; exact hv0)
        (by rw [← hw2]; sl_simp; rw [xA 3 (by decide)]; exact hv3) (by rw [← hw2]; sl_simp)
        $$ HC HΦ Hb HV Hlo HW [K0 K1 K2 K3 K4 K5 KD]
      iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
      iframe
    sl_regs w2 hw2
    iapply pp_close hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w2) (g := f') (o := o') (ln := ln')
      (t2 := t2') (hA' w2 f' (by rw [← hw2]; eclobu (xA.mono (by decide)))
        (by rw [← hw2]; sl_simp; rw [xA 18 (by decide), h18]; exact addw1 (by omega)) FKeep.rfl')
      $$ HC HΦ Hb IH [Hlo HFr HW HG HV HN K] HL [K0 K1 K2 K3 K4 K5] HX [Hfs HE Hcs Hlc]
    · simp only [ppBd]; iframe
    · iexists _, _, _, _, _, _; iframe
    · simp only [psRest]; iframe
  sl_regs w2 hw2
  have w2A : Clobbers v w2 (1 :: 18 :: callerSaved) := by
    rw [← hw2]; eclobu (xA.mono (by decide))
  have w218 : w2 18 = BitVec.ofNat 64 (m + 1) := by
    rw [← hw2]; sl_simp; rw [xA 18 (by decide), h18]; exact addw1 (by omega)
  ihave ⟨H6, HSp, HFr⟩ := (show ppFr x f ⊢ iprop(tokW (x 2 - 160) ∗ (∃ a, sv (x 2 - 112) a) ∗
    (slots (x 2 - 104) 2 ∗ sv (x 2 - 88) (f 8) ∗
    sv (x 2 - 80) (x 24) ∗ sv (x 2 - 72) (x 23) ∗ sv (x 2 - 64) (x 22) ∗ sv (x 2 - 56) (x 21) ∗
    sv (x 2 - 48) (x 20) ∗ sv (x 2 - 40) (x 19) ∗ sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗
    sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1))) from .rfl) $$ HFr
  iapply pp_adv1ae4 hx0 hgp hsp hsl hal hbs (ppr_cl R w2A (by decide)) (o := o') (ln := ln') (t2 := t2')
    $$ HC HΦ Hb Hlo H6 HSp HW HV HL [K0 K1 K2 K3 K4 K5] HX
  · iexists _, _, _, _, _, _; iframe
  iintro %w3 %g3 %⟨hw3, hg3, -⟩ Hlo H6 HSp HW HV HT
  iapply IA $$ %(m + 1) %w3 %g3 %e3
    %(hA' w3 g3 (cl_ext w2A hw3 (by decide)) (by rw [hw3 18 (by decide), w218]) hg3)
    [Hlo H6 HSp HFr HW HG HV HN K] [HT Hfs HE Hcs Hlc]
  · simp only [ppBd, ppFr]; iframe
  · iapply pSt_eq.2; iframe HT; simp only [psRest]; iframe

omit hx0 hgp hsp hsl hal hals hbs hsrc hn in
omit G HG in
theorem AI.cl {v w g : Nat → BitVec 64} {e' : Em} {m i : Nat} (h : AI x f v g e e' opn m i)
    (hw : Clobbers v w callerSaved) : AI x f w g e e' opn m i := by
  obtain ⟨R, hF, h9, h20, h22, h23, h24, h21, hi, h18, hok⟩ := h
  exact ⟨ppr_cl R hw (by decide), hF, by rw [hw 9 (by decide)]; exact h9,
    by rw [hw 20 (by decide)]; exact h20, by rw [hw 22 (by decide)]; exact h22,
    by rw [hw 23 (by decide)]; exact h23, by rw [hw 24 (by decide)]; exact h24,
    by rw [hw 21 (by decide)]; exact h21, hi,
    by rw [hw 18 (by decide)]; exact h18, hok⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `400019a0`: the argument loop head (Löb induction over the arguments). -/
theorem pp_args {i : Nat} :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ ppLH x f Φ fa src bs s e opn ls n -∗
      □ PPI -∗ paLH x f Φ fa src bs s e opn ls n i := by
  iintro #HC #HΦ #Hb #IH #HPI
  iloeb as IA
  iintro %m %v %g %e' %hA HB HP
  have R := hA.1
  have h9 := hA.2.2.1
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%o', %ln', %t1, %t2', HL, H1, HX⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  ihave ⟨K0a, K0b⟩ := cs_split8 _ _ $$ K0
  sl_step Hc with K0a
  all_goals try (rw [R.2.2]; try bv_omega)
  ihave K0 := ptsN_join8 _ _ $$ [K0a K0b]
  · iframe
  sl_step Hc
  sl_step Hc
  sl_cases hk
  rotate_left
  · sl_regs w hw
    iapply pp_arg hx0 hgp hsp hsl hal hals hbs hsrc hn (hA.cl (by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)))
      $$ HC HΦ Hb IH HPI IA HB [HL K0 K1 K2 K3 K4 K5 KD HX Hfs HE Hcs Hlc]
    iapply pSt_eq.2; isplitr [Hfs HE Hcs Hlc]
    · iapply cTk_eq.2; iexists _, _, _, _; iframe HL HX
      iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
      iframe
    · simp only [psRest]; iframe
  ihave ⟨K2a, K2b⟩ := cs_split8 _ _ $$ K2
  sl_step Hc with K2a
  all_goals try (rw [R.2.2]; try bv_omega)
  ihave K2 := ptsN_join8 _ _ $$ [K2a K2b]
  · iframe
  sl_step Hc
  sl_cases hl
  · sl_regs w hw
    iapply pp_arg hx0 hgp hsp hsl hal hals hbs hsrc hn (hA.cl (by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)))
      $$ HC HΦ Hb IH HPI IA HB [HL K0 K1 K2 K3 K4 K5 KD HX Hfs HE Hcs Hlc]
    iapply pSt_eq.2; isplitr [Hfs HE Hcs Hlc]
    · iapply cTk_eq.2; iexists _, _, _, _; iframe HL HX
      iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
      iframe
    · simp only [psRest]; iframe
  sl_step Hc with K1
  all_goals try (rw [R.2.2]; try bv_omega)
  sl_step Hc
  ihave ⟨%h0b, HS⟩ := (show cstrQ src .discard rwPerm bs ⊢
    iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
  ihave ⟨#Hj, -⟩ := bytesQ_read (bs ++ [0]) t1.off src (by simp; omega) $$ HS
  sl_step Hc with Hj
  all_goals try bv_omega
  sl_step Hc
  sl_cases hb
  · sl_regs w hw
    iapply pp_arg hx0 hgp hsp hsl hal hals hbs hsrc hn (hA.cl (by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)))
      $$ HC HΦ Hb IH HPI IA HB [HL K0 K1 K2 K3 K4 K5 KD HX Hfs HE Hcs Hlc]
    iapply pSt_eq.2; isplitr [Hfs HE Hcs Hlc]
    · iapply cTk_eq.2; iexists _, _, _, _; iframe HL HX
      iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
      iframe
    · simp only [psRest]; iframe
  ihave ⟨Hlo, HFr, HW, HG, HV, HN, K⟩ := HB
  sl_step Hc
  sl_cases hl2
  · sl_regs w2 hw2
    iapply pp_err19e8 hx0 hgp hsp hsl hal hals hbs hsrc hn (u := w2) (t1 := t1)
      (by rw [← hw2]; sl_simp; try exact R.2.1)
      (by rw [← hw2]; sl_simp; try exact hv0)
      (by rw [← hw2]; sl_simp; try exact hv3) (by rw [← hw2]; sl_simp)
      $$ HC HΦ Hb HV Hlo HW [K0 K1 K2 K3 K4 K5 KD]
    iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
    iframe
  sl_step Hc with Hj
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_cases hp
  · sl_regs w2 hw2
    iapply pp_err19e8 hx0 hgp hsp hsl hal hals hbs hsrc hn (u := w2) (t1 := t1)
      (by rw [← hw2]; sl_simp; try exact R.2.1)
      (by rw [← hw2]; sl_simp; try exact hv0)
      (by rw [← hw2]; sl_simp; try exact hv3) (by rw [← hw2]; sl_simp)
      $$ HC HΦ Hb HV Hlo HW [K0 K1 K2 K3 K4 K5 KD]
    iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
    iframe
  sl_regs w2 hw2
  iapply pp_close hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w2) (o := o') (ln := ln') (t2 := t2')
    (hA.cl (by rw [← hw2]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)))
    $$ HC HΦ Hb IH [Hlo HFr HW HG HV HN K] HL [K0 K1 K2 K3 K4 K5] HX [Hfs HE Hcs Hlc]
  · simp only [ppBd]; iframe
  · iexists _, _, _, _, _, _; iframe
  · simp only [psRest]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40001918`: a call `f(args...)`. -/
theorem pp_call {v g : Nat → BitVec 64} {e' : Em} {kd : BitVec 32} {i o : Nat} {ln : BitVec 32} {t2 : Tok}
    (R : PPR x v) (hF : FB f g) (h9 : v 9 = 1#64) (h20 : v 20 = 1000#64) (h22 : v 22 = 0xffffffff#64)
    (h23 : v 23 = 40#64) (h24 : v 24 = 91#64) (h21 : v 21 = BitVec.ofNat 64 i)
    (hok : ExprOk e e' opn (lvW kd)) (hlv : LvOk (v 18) e' kd i) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ ppLH x f Φ fa src bs s e opn ls n -∗
      □ PPI -∗ □ lvPN kd i -∗ ppBd x f Φ fa src bs s e opn ls n -∗ lxAt (x 10) src bs o ln -∗
      tokW (x 10 + 32#64) -∗ tokAt (x 10 + 80#64) src bs t2 -∗ psRest (x 10) s e' ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x1f4#64, v, g⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  iintro #HC #HΦ #Hb #IH #HPI #HPN ⟨Hlo, ⟨H6, HSp, HFr⟩, HW, HG, HV, HN, K⟩ HL HT HX ⟨Hfs, HE, Hcs, Hlc⟩
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  iapply pp_adv1918 hx0 hgp hsp hsl hal hbs R $$ HC HΦ Hb Hlo H6 HSp HW HV HL HT HX
  iintro %w %g1 %⟨hw, hg1, w10, w11, w18⟩ Hlo H6 HSp HW HV HT
  sl_step Hc
  sl_regs u hu
  have uA : Clobbers v u (1 :: 18 :: callerSaved) := by rw [← hu]; eclobu hw
  have u2 : u 2 = x 2 - 160 := by rw [uA 2 (by decide)]; exact R.2.1
  have u10 : u 10 = x 10 := by rw [← hu]; sl_simp; exact w10
  ihave ⟨Hlo, Hs⟩ := (pp_carve 198 (by omega) hsl).1 $$ Hlo
  iapply load_lv_spec (x := u) (f := g1) (i := i) (kd := kd) (by rw [uA 0 (by decide)]; exact hv0)
    (by rw [uA 3 (by decide)]; exact hv3) (by rw [u2]; bv_omega) (by rw [u2]; bv_omega)
    (by rw [u10]; exact hal) hals (by rw [← hu]; sl_simp; rw [w11]; exact hlv.1)
    (by rw [← hu]; sl_simp; rw [w11]; exact hlv.2.1) hlv.2.2.1
    (fun h => by have := hok.2.2.1; subst h; simp [lvW] at this; omega)
    (fun h => by have := hok.2.2.1; subst h; simp [lvW] at this; omega) $$ HC HΦ HPN HV [Hs] HW [Hfs] HE [Hcs]
  · rw [u2, show x 2 - 160 - BitVec.ofNat 64 (8 * 198) = x 2 - 160 - 1584 by rfl]; iexact Hs
  · rw [u10]; iexact Hfs
  · unfold lvCs; iexact Hcs
  iintro %z %hz Hs HW HV Hfs HE Hcs
  ihave ⟨%hb1, HE⟩ := emAt_ok $$ HE
  have ok1 := lvLoad_ok hok hlv.c hb1.2 hb1.1
  have zA : Clobbers v z (1 :: 18 :: callerSaved) := cl_ext uA hz (by decide)
  rw [show u 1 &&& 18446744073709551614#64 = &primary_postfix+0x27c#64 by rw [← hu]; sl_simp, u2, u10]
  ihave Hlo : ppLo x n $$ [Hlo Hs]
  · iapply (pp_carve 198 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 160 - BitVec.ofNat 64 (8 * 198) = x 2 - 160 - 1584 by rfl]; iexact Hs
  have hA : AI x f z g1 e (lvLoad e' kd i) opn 0 i :=
    ⟨ppr_cl R zA (by decide), hF.keep hg1, by rw [zA 9 (by decide)]; exact h9,
      by rw [zA 20 (by decide)]; exact h20, by rw [zA 22 (by decide)]; exact h22,
      by rw [zA 23 (by decide)]; exact h23, by rw [zA 24 (by decide)]; exact h24,
      by rw [zA 21 (by decide)]; exact h21, hlv.2.2.1,
      by rw [hz 18 (by decide), ← hu]; sl_simp; rw [w18]; rfl, ok1⟩
  iapply pp_args hx0 hgp hsp hsl hal hals hbs hsrc hn $$ HC HΦ Hb IH HPI %0 %z %g1 %_ %hA
    [Hlo H6 HSp HFr HW HG HV HN K] [HT Hfs HE Hcs Hlc]
  · simp only [ppBd, ppFr]; iframe
  · iapply pSt_eq.2; iframe HT; simp only [psRest]; iframe
    rw [lvLoad_nl]; iframe Hlc; unfold lvCs; iexact Hcs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `400017b4`: the postfix loop head (Löb induction over postfix operators). -/
theorem pp_loop :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppLH x f Φ fa src bs s e opn ls n := by
  iintro #HC #HΦ #Hb #HPI
  iloeb as IH
  iintro %v %g %e' %kd %i %⟨R, hF, h9, h20, h22, h23, h24, h21, h18, hok, hc⟩ #HPN HB HP
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%o', %ln', %t1, %t2', HL, H1, HX⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  ihave ⟨K0a, K0b⟩ := cs_split8 _ _ $$ K0
  sl_step Hc with K0a
  all_goals try (rw [R.2.2]; try bv_omega)
  ihave K0 := ptsN_join8 _ _ $$ [K0a K0b]
  · iframe
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hk
  rotate_left
  · sl_regs w hw
    have wA : Clobbers v w (18 :: callerSaved) := by
      rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v (18 :: callerSaved))
    iapply pp_ret hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (ppr_cl R wA (by decide)) hF hok
      (by rw [← hw]; sl_simp; rw [h18, h21, h22]; exact lv_pack hc) $$ Hc HPN HB [HL K0 K1 K2 K3 K4 K5 KD HX Hfs HE Hcs Hlc]
    iapply pSt_eq.2; isplitr [Hfs HE Hcs Hlc]
    · iapply cTk_eq.2; iexists _, _, _, _; iframe HL HX
      iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
      iframe
    · simp only [psRest]; iframe
  ihave ⟨K2a, K2b⟩ := cs_split8 _ _ $$ K2
  sl_step Hc with K2a
  all_goals try (rw [R.2.2]; try bv_omega)
  ihave K2 := ptsN_join8 _ _ $$ [K2a K2b]
  · iframe
  sl_step Hc
  sl_cases hl
  · sl_regs w hw
    have wA : Clobbers v w (18 :: callerSaved) := by
      rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v (18 :: callerSaved))
    iapply pp_ret hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (ppr_cl R wA (by decide)) hF hok
      (by rw [← hw]; sl_simp; rw [h18, h21, h22]; exact lv_pack hc) $$ Hc HPN HB [HL K0 K1 K2 K3 K4 K5 KD HX Hfs HE Hcs Hlc]
    iapply pSt_eq.2; isplitr [Hfs HE Hcs Hlc]
    · iapply cTk_eq.2; iexists _, _, _, _; iframe HL HX
      iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
      iframe
    · simp only [psRest]; iframe
  sl_step Hc with K1
  all_goals try (rw [R.2.2]; try bv_omega)
  ihave ⟨%h0b, HS⟩ := (show cstrQ src .discard rwPerm bs ⊢
    iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
  ihave ⟨#Hj, -⟩ := bytesQ_read (bs ++ [0]) t1.off src (by simp; omega) $$ HS
  sl_step Hc with Hj
  all_goals try bv_omega
  sl_step Hc
  sl_cases hp
  · sl_regs w hw
    have wA : Clobbers v w (18 :: callerSaved) := by
      rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v (18 :: callerSaved))
    iapply pp_call hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (o := o') (ln := ln') (t2 := t2')
      (ppr_cl R wA (by decide)) hF (by rw [wA 9 (by decide)]; exact h9) (by rw [wA 20 (by decide)]; exact h20)
      (by rw [wA 22 (by decide)]; exact h22) (by rw [wA 23 (by decide)]; exact h23)
      (by rw [wA 24 (by decide)]; exact h24)
      (by rw [wA 21 (by decide)]; exact h21) hok
      (by rw [← hw]; sl_simp; rw [h18, h21, h22]; exact lv_pack hc)
      $$ HC HΦ Hb IH HPI HPN HB HL [K0 K1 K2 K3 K4 K5] HX [Hfs HE Hcs Hlc]
    · iexists _, _, _, _, _, _; iframe
    · simp only [psRest]; iframe
  sl_step Hc
  sl_cases hq
  · sl_regs w hw
    have wA : Clobbers v w (18 :: callerSaved) := by
      rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v (18 :: callerSaved))
    iapply pp_brk hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (o := o') (ln := ln') (t2 := t2')
      (ppr_cl R wA (by decide)) hF (by rw [wA 9 (by decide)]; exact h9) (by rw [wA 20 (by decide)]; exact h20)
      (by rw [wA 22 (by decide)]; exact h22) (by rw [wA 23 (by decide)]; exact h23)
      (by rw [wA 24 (by decide)]; exact h24)
      (by rw [wA 21 (by decide)]; exact h21) hok
      (by rw [← hw]; sl_simp; rw [h18, h21, h22]; exact lv_pack hc)
      $$ HC HΦ Hb IH HPI HPN HB HL [K0 K1 K2 K3 K4 K5] HX [Hfs HE Hcs Hlc]
    · iexists _, _, _, _, _, _; iframe
    · simp only [psRest]; iframe
  sl_step Hc
  sl_step Hc
  sl_cases hd
  · sl_regs w hw
    have wA : Clobbers v w (18 :: callerSaved) := by
      rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v (18 :: callerSaved))
    iapply pp_ret hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (ppr_cl R wA (by decide)) hF hok
      (by rw [← hw]; sl_simp; rw [h18, h21, h22]; exact lv_pack hc) $$ Hc HPN HB [HL K0 K1 K2 K3 K4 K5 KD HX Hfs HE Hcs Hlc]
    iapply pSt_eq.2; isplitr [Hfs HE Hcs Hlc]
    · iapply cTk_eq.2; iexists _, _, _, _; iframe HL HX
      iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
      iframe
    · simp only [psRest]; iframe
  sl_regs w hw
  have wA : Clobbers v w (18 :: callerSaved) := by
    rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v (18 :: callerSaved))
  iapply pp_dot hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (o := o') (ln := ln') (t2 := t2')
    (ppr_cl R wA (by decide)) hF (by rw [wA 9 (by decide)]; exact h9) (by rw [wA 20 (by decide)]; exact h20)
    (by rw [wA 22 (by decide)]; exact h22) (by rw [wA 23 (by decide)]; exact h23)
      (by rw [wA 24 (by decide)]; exact h24)
    (by rw [wA 21 (by decide)]; exact h21) hok
    (by rw [← hw]; sl_simp; rw [h18, h21, h22]; exact lv_pack hc)
    $$ HC HΦ Hb IH HPN HB HL [K0 K1 K2 K3 K4 K5] HX [Hfs HE Hcs Hlc]
  · iexists _, _, _, _, _, _; iframe
  · simp only [psRest]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `4000179c`: enter the postfix loop with the lvalue `kd` in `s2` and `i` in `s5`. -/
theorem pp_join {v g : Nat → BitVec 64} {e' : Em} {kd : BitVec 32} {i : Nat}
    (R : PPR x v) (hF : FB f g) (h18 : v 18 = kd.setWidth 64) (h21 : v 21 = BitVec.ofNat 64 i)
    (hok : ExprOk e e' opn (lvW kd)) (hc : LvC e' kd i) (h4 : kd ≠ 4#32) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e' ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x88#64, v, g⟩) {{ Φ }} := by
  have hv0 := R.r0 hx0
  iintro #HC #HΦ #Hb #HPI HB HP
  ihave #HPN := lvPN_ne (i := i) h4
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have wA : Clobbers v w (9 :: 20 :: 21 :: 22 :: 23 :: 24 :: callerSaved) := by
    rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v (9 :: 20 :: 21 :: 22 :: 23 :: 24 :: callerSaved))
  iapply pp_loop hx0 hgp hsp hsl hal hals hbs hsrc hn $$ HC HΦ Hb HPI %w %g %e' %kd %i
    %⟨ppr_cl R wA (by decide), hF, by rw [← hw]; sl_simp; (try rw [hv0]); try rfl,
      by rw [← hw]; sl_simp; (try rw [hv0]); try rfl, by rw [← hw]; sl_simp; (try rw [hv0]); try rfl,
      by rw [← hw]; sl_simp; try rw [hv0]; try rfl, by rw [← hw]; sl_simp; try rw [hv0]; try rfl,
      by rw [← hw]; sl_simp; rw [h21]; exact zext_small hc.1,
      by rw [wA 18 (by decide)]; exact h18, hok, hc⟩ HPN HB HP

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40001794`: a non-lvalue value was pushed; enter the postfix loop with `LV_NONE`. -/
theorem pp_none {v g : Nat → BitVec 64} {e' : Em} (R : PPR x v) (hF : FB f g) (hok : ExprOk e e' opn 1) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e' ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x80#64, v, g⟩) {{ Φ }} := by
  have hv0 := R.r0 hx0
  iintro #HC #HΦ #Hb #HPI HB HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have wA : Clobbers v w (18 :: 21 :: callerSaved) := by
    rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v (18 :: 21 :: callerSaved))
  iapply pp_join hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (kd := 0#32) (i := 0)
    (ppr_cl R wA (by decide)) hF (by rw [← hw]; sl_simp; (try rw [hv0]); try rfl) (by rw [← hw]; sl_simp; (try rw [hv0]); try rfl)
    (by simpa [lvW] using hok) ⟨by decide, Or.inl rfl, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩ (by decide) $$ HC HΦ Hb HPI HB HP

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `emit_const(c, val)` from the body (entered at `40000f68`), returning to a join point. -/
theorem pp_ec {v g : Nat → BitVec 64} {e' : Em} {val r : BitVec 64} (R : PPR x v) (hF : FB f g)
    (h1 : v 1 = r) (h10 : v 10 = x 10) (h11 : v 11 = val) (hok : ExprOk e e' opn 0)
    (hr : r = &primary_postfix+0x80#64 ∨ r = &primary_postfix+0x134#64 ∨ r = &primary_postfix+0x6cc#64 ∨ r = &primary_postfix+0x758#64 ∨
      r = &primary_postfix+0x62c#64 ∨ r = &primary_postfix+0x6b8#64) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ □ valOk val -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e' ls -∗
      WP (AExpr.run ⟨&emit_const#64, v, g⟩) {{ Φ }} := by
  have h1' := ppW_ge n
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  iintro #HC #HΦ #Hb #HPI #Hv ⟨Hlo, HFr, HW, HG, HV, HN, K⟩ HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, ⟨%cs, %hcs, Hcs⟩, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%hcl, Hcs⟩ := csAt_len $$ Hcs
  ihave ⟨Hlo, Hs⟩ := (pp_carve 196 (by omega) hsl).1 $$ Hlo
  iapply emit_const_spec (x := v) (f := g) (cs := cs) (val := val) hv0 hv3 (by rw [R.2.1]; bv_omega)
    (by rw [R.2.1]; bv_omega) (by rw [h10]; exact hal) hals h11 $$ HC HΦ Hv HV [Hs] HW [Hfs] HE Hcs
  · rw [R.2.1, show x 2 - 160 - BitVec.ofNat 64 (8 * 196) = x 2 - 160 - 1568 by rfl]; iexact Hs
  · rw [h10]; iexact Hfs
  iintro %z %hz %- Hs HW HV Hfs Hcs HE
  ihave ⟨%hb1, HE⟩ := emAt_ok $$ HE
  have ok1 := const_ok (val := val) hok hcs hcl hb1.2 hb1.1
  have zA : Clobbers v z callerSaved := hz
  ihave Hlo : ppLo x n $$ [Hlo Hs]
  · iapply (pp_carve 196 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 160 - BitVec.ofNat 64 (8 * 196) = x 2 - 160 - 1568 by rfl, ← R.2.1]; iexact Hs
  ihave HB : ppBd x f Φ fa src bs s e opn ls n $$ [Hlo HFr HW HG HV HN K]
  · simp only [ppBd]; iframe
  ihave HP : pSt (x 10) src bs s (({ e' with nconsts := (addC cs val).length } : Em).emitIns Op.CONST 0 1
      (Em.u16b (cs.idxOf val))) ls $$ [HT Hfs HE Hcs Hlc]
  · iapply pSt_eq.2; iframe HT; simp only [psRest]; rw [← h10]; iframe Hfs; iframe HE
    rw [emitIns_nc, emitIns_nl, emitIns_ni]; isplitr [Hlc]
    · iexists _; iframe Hcs; ipureintro; rfl
    · iexact Hlc
  rw [h1, show r &&& 18446744073709551614#64 = r by
    rcases hr with h | h | h | h | h | h <;> subst h <;> rfl]
  have zR : PPR x z := ppr_cl R zA (by decide)
  rcases hr with h | h | h | h | h | h <;> subst h
  · iapply pp_none hx0 hgp hsp hsl hal hals hbs hsrc hn zR hF ok1 $$ HC HΦ Hb HPI HB HP
  all_goals
    sl_step Hc
    sl_regs w hw
    iapply pp_none hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w)
      (ppr_cl zR (by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers z z callerSaved)) (by decide)) hF ok1
      $$ HC HΦ Hb HPI HB HP

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40001d54`: a number literal. -/
theorem pp_num {v g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} {t2 : Tok}
    (R : PPR x v) (h10 : v 10 = x 10) (hF : FB f g) (hinv : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ lxAt (x 10) src bs o ln -∗ tokW (x 10 + 32#64) -∗
      tokAt (x 10 + 80#64) src bs t2 -∗ psRest (x 10) s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x630#64, v, g⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  iintro #HC #HΦ #Hb #HPI ⟨Hlo, ⟨H6, HSp, HFr⟩, HW, HG, HV, HN, K⟩ HL HT HX HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave #HM := rtCtx_mk $$ HR
  iapply pp_adv1d54 hx0 hgp hsp hsl hal hbs R h10 $$ HC HΦ Hb Hlo H6 HSp HW HV HL HT HX
  iintro %w %g1 %⟨hw, hg1, -⟩ Hlo H6 HSp HW HV HT
  sl_step Hc
  sl_regs u hu
  iapply mk_number_spec (x := u) (f := g1) (pm := rwPerm) (by rw [← hu]; sl_simp; rw [hw 0 (by decide)]; exact hv0)
    rfl $$ Hc HM
  iintro %y %g2 %⟨hy, hg2, hnum⟩
  ihave #Hv := num_valOk hnum
  rw [show u 1 &&& 18446744073709551614#64 = &primary_postfix+0x6ac#64 by subst hu; sl_simp]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have huA : Clobbers v u (1 :: callerSaved) := by subst hu; eclobu hw
  have hyA : Clobbers v y (1 :: callerSaved) := huA.trans (hy.mono (by decide))
  have hzA : Clobbers v z (1 :: callerSaved) := by subst hz; eclobu hyA
  have hy8 : y 8 = x 10 := (hyA 8 (by decide)).trans R.2.2
  iapply pp_ec hx0 hgp hsp hsl hal hals hbs hsrc hn (r := &primary_postfix+0x6b8#64) (val := y 10) (e' := e)
    (ppr_cl R hzA (by decide)) (hF.keep (hg1.trans hg2)) (by subst hz; sl_simp) (by subst hz; sl_simp; exact hy8)
    (by subst hz; sl_simp) ⟨Em.Ext.refl e, hinv, rfl, rfl, Em.PS.refl _⟩ (by simp) $$ HC HΦ Hb HPI Hv
    [Hlo H6 HSp HFr HW HG HV HN K] [HT HP]
  · simp only [ppBd, ppFr]; iframe
  · iapply pSt_eq.2; iframe HT; simp only [psRest] at *; iexact HP

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40001cc4`: a string literal. -/
theorem pp_str {v g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} {t2 : Tok} {str : Addr} {sb : List Byte}
    (R : PPR x v) (h10 : v 10 = x 10) (hF : FB f g) (hinv : e.Inv opn) (h18 : v 18 = str)
    (h21 : v 21 = (BitVec.ofNat 32 sb.length).signExtend 64) (hsb : sb.length ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      □ bytesQ str .discard rwPerm (sb ++ [0]) -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ lxAt (x 10) src bs o ln -∗ tokW (x 10 + 32#64) -∗
      tokAt (x 10 + 80#64) src bs t2 -∗ psRest (x 10) s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x5a0#64, v, g⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  iintro #HC #HΦ #Hb #HPI #HS ⟨Hlo, ⟨H6, HSp, HFr⟩, HW, HG, HV, HN, K⟩ HL HT HX HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨#HS1, -⟩ := (bytesQ_append sb [0] str).1 $$ HS
  iapply pp_adv1cc4 hx0 hgp hsp hsl hal hbs R h10 $$ HC HΦ Hb Hlo H6 HSp HW HV HL HT HX
  iintro %w %g1 %⟨hw, hg1, hw10, hw11⟩ Hlo H6 HSp HW HV HT
  ihave ⟨Hlo, Hs⟩ := (pp_carve 174 (by omega) hsl).1 $$ Hlo
  sl_step Hc
  sl_regs u hu
  have huA : Clobbers v u (1 :: callerSaved) := by subst hu; eclobu hw
  have hu2 : u 2 = x 2 - 160 := (huA 2 (by decide)).trans R.2.1
  iapply str_value_spec (x := u) (f := g1) (pm := pm) (bs := sb) (by rw [huA 0 (by decide)]; exact hv0)
    (by rw [huA 3 (by decide)]; exact hv3) (by rw [hu2]; bv_omega) (by rw [hu2]; bv_omega) (ps := rwPerm) rfl
    (by rw [show u 11 = w 11 by subst hu; sl_simp, hw11, h21, BitVec.toNat_signExtend]
        simp [BitVec.msb_eq_decide]; rw [if_neg (by omega)]; omega)
    $$ HR HΦ [Hs] HW [HS1]
  · rw [hu2]; iexact Hs
  · rw [show u 10 = str by subst hu; sl_simp; rw [hw10, h18]]; iexact HS1
  iintro %y %p %hy %hyp #Ho - Hs HW
  ihave #Hv := objAt_valOk $$ Ho
  rw [show u 1 &&& 18446744073709551614#64 = &primary_postfix+0x620#64 by subst hu; sl_simp]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hyA : Clobbers v y (1 :: callerSaved) := huA.trans (hy.mono (by decide))
  have hzA : Clobbers v z (1 :: callerSaved) := by subst hz; eclobu hyA
  have hy8 : y 8 = x 10 := (hyA 8 (by decide)).trans R.2.2
  ihave Hlo : ppLo x n $$ [Hlo Hs]
  · iapply (pp_carve 174 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 160 - BitVec.ofNat 64 (8 * 174) = x 2 - 160 - 1392 by rfl, ← hu2]; iexact Hs
  iapply pp_ec hx0 hgp hsp hsl hal hals hbs hsrc hn (r := &primary_postfix+0x62c#64) (val := y 10) (e' := e)
    (ppr_cl R hzA (by decide)) (hF.keep hg1) (by subst hz; sl_simp) (by subst hz; sl_simp; exact hy8)
    (by subst hz; sl_simp) ⟨Em.Ext.refl e, hinv, rfl, rfl, Em.PS.refl _⟩ (by simp) $$ HC HΦ Hb HPI [] 
    [Hlo H6 HSp HFr HW HG HV HN K] [HT HP]
  · rw [hyp]; iexact Hv
  · simp only [ppBd, ppFr]; iframe
  · iapply pSt_eq.2; iframe HT; simp only [psRest] at *; iexact HP

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `&primary_postfix+0x6c`: the constant `1` (`true`/`false`/`null`/`undefined`). -/
theorem pp_true {v g : Nat → BitVec 64} (R : PPR x v) (hF : FB f g) (hinv : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x6c#64, v, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb #HPI HB HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave #Hv := special_valOk (v := 18446744073709551613#64 <<< 49#6 + 1#64) (by unfold IsSpecial ptrMask; decide)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hzA : Clobbers v z [11, 10, 1] := by subst hz; eclobu (fun _ _ => rfl : Clobbers v v [11, 10, 1])
  iapply pp_ec hx0 hgp hsp hsl hal hals hbs hsrc hn (r := &primary_postfix+0x80#64) (val := 18446744073709551613#64 <<< 49#6 + 1#64) (e' := e)
    (ppr_cl R hzA (by decide)) hF (by subst hz; sl_simp) (by subst hz; sl_simp; exact R.2.2)
    (by subst hz; sl_simp; rw [R.r0 hx0]; rfl) ⟨Em.Ext.refl e, hinv, rfl, rfl, Em.PS.refl _⟩ (by simp) $$ HC HΦ Hb HPI Hv HB HP

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `&primary_postfix+0x6bc`: the constant `0` (`true`/`false`/`null`/`undefined`). -/
theorem pp_false {v g : Nat → BitVec 64} (R : PPR x v) (hF : FB f g) (hinv : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x6bc#64, v, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb #HPI HB HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave #Hv := special_valOk (v := 18446744073709551613#64 <<< 49#6) (by unfold IsSpecial ptrMask; decide)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hzA : Clobbers v z [11, 10, 1] := by subst hz; eclobu (fun _ _ => rfl : Clobbers v v [11, 10, 1])
  iapply pp_ec hx0 hgp hsp hsl hal hals hbs hsrc hn (r := &primary_postfix+0x6cc#64) (val := 18446744073709551613#64 <<< 49#6) (e' := e)
    (ppr_cl R hzA (by decide)) hF (by subst hz; sl_simp) (by subst hz; sl_simp; exact R.2.2)
    (by subst hz; sl_simp; rw [R.r0 hx0]; rfl) ⟨Em.Ext.refl e, hinv, rfl, rfl, Em.PS.refl _⟩ (by simp) $$ HC HΦ Hb HPI Hv HB HP

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `&primary_postfix+0x120`: the constant `2` (`true`/`false`/`null`/`undefined`). -/
theorem pp_null {v g : Nat → BitVec 64} (R : PPR x v) (hF : FB f g) (hinv : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x120#64, v, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb #HPI HB HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave #Hv := special_valOk (v := 18446744073709551613#64 <<< 49#6 + 2#64) (by unfold IsSpecial ptrMask; decide)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hzA : Clobbers v z [11, 10, 1] := by subst hz; eclobu (fun _ _ => rfl : Clobbers v v [11, 10, 1])
  iapply pp_ec hx0 hgp hsp hsl hal hals hbs hsrc hn (r := &primary_postfix+0x134#64) (val := 18446744073709551613#64 <<< 49#6 + 2#64) (e' := e)
    (ppr_cl R hzA (by decide)) hF (by subst hz; sl_simp) (by subst hz; sl_simp; exact R.2.2)
    (by subst hz; sl_simp; rw [R.r0 hx0]; rfl) ⟨Em.Ext.refl e, hinv, rfl, rfl, Em.PS.refl _⟩ (by simp) $$ HC HΦ Hb HPI Hv HB HP

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `&primary_postfix+0x744`: the constant `3` (`true`/`false`/`null`/`undefined`). -/
theorem pp_undef {v g : Nat → BitVec 64} (R : PPR x v) (hF : FB f g) (hinv : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x744#64, v, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb #HPI HB HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave #Hv := special_valOk (v := 18446744073709551613#64 <<< 49#6 + 3#64) (by unfold IsSpecial ptrMask; decide)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hzA : Clobbers v z [11, 10, 1] := by subst hz; eclobu (fun _ _ => rfl : Clobbers v v [11, 10, 1])
  iapply pp_ec hx0 hgp hsp hsl hal hals hbs hsrc hn (r := &primary_postfix+0x758#64) (val := 18446744073709551613#64 <<< 49#6 + 3#64) (e' := e)
    (ppr_cl R hzA (by decide)) hF (by subst hz; sl_simp) (by subst hz; sl_simp; exact R.2.2)
    (by subst hz; sl_simp; rw [R.r0 hx0]; rfl) ⟨Em.Ext.refl e, hinv, rfl, rfl, Em.PS.refl _⟩ (by simp) $$ HC HΦ Hb HPI Hv HB HP

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `accept(c, s)` with `s` in the read-only image, from `primary_postfix`'s body. -/
theorem pp_acc {v g : Nat → BitVec 64} (j : Nat) (str : List Byte)
    (himg : (postText.drop j).take (str.length + 1) = str ++ [0]) (hj : j ≤ postTextLen) (h0 : 0 ∉ str)
    (R : PPR x v) (h10 : v 10 = x 10) (h11 : v 11 = &_etext#64 + BitVec.ofNat 64 j) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ ppLo x n -∗ rtWorld -∗ cpVarsF fa -∗
      cTk (x 10) src bs -∗
      (∀ w g', ⌜Clobbers v w callerSaved ∧ FKeep g g'⌝ -∗ ppLo x n -∗ rtWorld -∗ cpVarsF fa -∗
        cTk (x 10) src bs -∗ WP (AExpr.run ⟨v 1 &&& 18446744073709551614#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&accept#64, v, g⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  iintro #HC #HΦ #Hb Hlo HW HV HT K
  ihave #HR := cCtx_rt $$ HC
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  ihave #HM := roImg_str (pm := pm) j _ himg hj $$ HI
  ihave #HQ : cstrQ (v 11) .discard pm str $$ []
  · rw [h11]; unfold cstrQ; isplitl; · ipureintro; exact h0
    iexact HM
  ihave ⟨Hlo, Hs⟩ := (pp_carve 202 (by omega) hsl).1 $$ Hlo
  iapply accept_spec (x := v) (f := g) (p := pm) (s := str) hv0 hv3 (by rw [R.2.1]; bv_omega)
    (by rw [R.2.1]; bv_omega) (by rw [h10]; exact hal) hbs hpm $$ HC HΦ Hb HQ [K Hlo] [Hs] HW HV [HT]
  · iintro %w %g' %hc Hs HW HV HT
    iapply K $$ %w %g' %hc [Hlo Hs] HW HV [HT]
    · iapply (pp_carve 202 (by omega) hsl).2; iframe Hlo
      rw [show x 2 - 160 - BitVec.ofNat 64 (8 * 202) = x 2 - 160 - 1616 by rfl, ← R.2.1]; iexact Hs
    · rw [← h10]; iexact HT
  · rw [R.2.1, show x 2 - 160 - BitVec.ofNat 64 (8 * 202) = x 2 - 160 - 1616 by rfl]; iexact Hs
  · rw [h10]; iexact HT

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `expect(c, s)` with `s` in the read-only image, from `primary_postfix`'s body. -/
theorem pp_exp {v g : Nat → BitVec 64} (j : Nat) (str : List Byte)
    (himg : (postText.drop j).take (str.length + 1) = str ++ [0]) (hj : j ≤ postTextLen) (h0 : 0 ∉ str)
    (R : PPR x v) (h10 : v 10 = x 10) (h11 : v 11 = &_etext#64 + BitVec.ofNat 64 j) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ ppLo x n -∗ rtWorld -∗ cpVarsF fa -∗
      cTk (x 10) src bs -∗
      (∀ w g', ⌜Clobbers v w callerSaved ∧ FKeep g g'⌝ -∗ ppLo x n -∗ rtWorld -∗ cpVarsF fa -∗
        cTk (x 10) src bs -∗ WP (AExpr.run ⟨v 1 &&& 18446744073709551614#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&expect#64, v, g⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  iintro #HC #HΦ #Hb Hlo HW HV HT K
  ihave #HR := cCtx_rt $$ HC
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  ihave #HM := roImg_str (pm := pm) j _ himg hj $$ HI
  ihave #HQ : cstrQ (v 11) .discard pm str $$ []
  · rw [h11]; unfold cstrQ; isplitl; · ipureintro; exact h0
    iexact HM
  ihave ⟨Hlo, Hs⟩ := (pp_carve 202 (by omega) hsl).1 $$ Hlo
  iapply expect_spec (x := v) (f := g) (p := pm) (s := str) hv0 hv3 (by rw [R.2.1]; bv_omega)
    (by rw [R.2.1]; bv_omega) (by rw [h10]; exact hal) hbs hpm (by rw [h11]; unfold postTextLen at hj; bv_omega)
    (by have := congrArg List.length himg; simp [postText_length, postTextLen] at this; omega) hsrc $$ HC HΦ Hb HQ [K Hlo] [Hs] HW HV [HT]
  · iintro %w %g' %hc Hs HW HV HT
    iapply K $$ %w %g' %hc [Hlo Hs] HW HV [HT]
    · iapply (pp_carve 202 (by omega) hsl).2; iframe Hlo
      rw [show x 2 - 160 - BitVec.ofNat 64 (8 * 202) = x 2 - 160 - 1616 by rfl, ← R.2.1]; iexact Hs
    · rw [← h10]; iexact HT
  · rw [R.2.1, show x 2 - 160 - BitVec.ofNat 64 (8 * 202) = x 2 - 160 - 1616 by rfl]; iexact Hs
  · rw [h10]; iexact HT

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40001e1c`: a parenthesized expression `( e )`. -/
theorem pp_paren {v g : Nat → BitVec 64} (R : PPR x v) (hF : FB f g) (hinv : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x6f8#64, v, g⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  unfold PPI
  iintro #HC #HΦ #Hb #HPI ⟨Hlo, HFr, HW, HG, HV, HN, K⟩ HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc with HN
  all_goals try (rw [R.2.2]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [R.2.2]; try bv_omega)
  sl_step Hc
  sl_cases hlt
  · sl_regs w2 hw2
    iapply pp_err1e5c hx0 hgp hsp hsl hal hals hbs hsrc hn (u := w2)
      (by rw [← hw2]; sl_simp; try exact R.2.1) (by rw [← hw2]; sl_simp; try exact hv0)
      (by rw [← hw2]; sl_simp; try exact hv3) $$ HC HΦ HV Hlo HW
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have hn1 : n < 1000 := by
    apply Classical.byContradiction; intro hc
    have : n = 1000 := by omega
    subst this; exact hlt (by decide)
  have yA : Clobbers v y [1, 10, 11, 12, 13, 14, 15] := by
    rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v [1, 10, 11, 12, 13, 14, 15])
  have yA' : Clobbers v y (1 :: callerSaved) := yA.mono (by decide)
  have y2 : y 2 = x 2 - 160 := by rw [yA 2 (by decide)]; exact R.2.1
  have y10 : y 10 = x 10 := by rw [← hy]; sl_simp; exact R.2.2
  have hW := ppW_succ (n := n) (by omega)
  have hWl := ppW_le n
  have hE : pEnv y src bs s (ppW (n + 1)) :=
    ⟨by rw [yA 0 (by decide)]; exact hv0, by rw [yA 3 (by decide)]; exact hv3,
      by rw [y2]; bv_omega, by rw [y2]; bv_omega, by rw [y10]; exact hal, hals, hbs, hsrc.1, hsrc.2⟩
  ihave ⟨Hlo, Hz⟩ := (ppLo_ppi (by omega)).1 $$ Hlo
  iapply HPI $$ %y %g %Φ %pm %fa %fn %src %bs %s %e %opn %ls %(n + 1) %1
    %⟨hE, by rw [← hy]; sl_simp; try (rw [hv0]; rfl), by omega, by omega, hinv⟩
    HC HΦ Hb [Hlo] HW HG HV [HP] [HN] [-]
  · rw [y2]; iexact Hlo
  · rw [y10]; iexact HP
  · rw [y10]; simp only [nestAt]; rw [← nest_inc hn1]; iexact HN
  simp only [ppiK]
  rw [show y 1 &&& 18446744073709551614#64 = &primary_postfix+0x718#64 by rw [← hy]; sl_simp, y2, y10]
  iintro %x' %f' %e3 %⟨hx', hf', ok3⟩ Hs HW HG HV HP HN
  ihave Hlo : ppLo x n $$ [Hs Hz]
  · iapply (ppLo_ppi (by omega)).2; iframe
  have xA : Clobbers v x' (1 :: callerSaved) := cl_ext yA' hx' (by decide)
  have x8' : x' 8 = x 10 := by rw [xA 8 (by decide)]; exact R.2.2
  ihave ⟨HT, HX⟩ := pSt_eq.1 $$ HP
  sl_step Hc with HN
  all_goals try (rw [x8']; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try (rw [x8']; try bv_omega)
  sl_step Hc
  ihave HN : nestAt (x 10) n $$ [HN]
  · simp only [nestAt]; rw [← nest_dec hn1]; iexact HN
  sl_step Hc
  sl_regs z hz
  have zA : Clobbers v z (1 :: callerSaved) := by rw [← hz]; eclobu xA
  iapply pp_exp hx0 hgp hsp hsl hal hals hbs hsrc hn 520 _ rpar_img (by unfold postTextLen; omega) (by decide)
    (ppr_cl R zA (by decide)) (by rw [← hz]; sl_simp; try exact x8') (by rw [← hz]; sl_simp; try rfl)
    $$ HC HΦ Hb Hlo HW HV HT
  iintro %w %g2 %⟨hw, hg2⟩ Hlo HW HV HT
  rw [show z 1 &&& 18446744073709551614#64 = &primary_postfix+0x734#64 by rw [← hz]; sl_simp]
  sl_step Hc
  iapply pp_none hx0 hgp hsp hsl hal hals hbs hsrc hn (ppr_cl R (cl_ext zA hw (by decide)) (by decide))
    (hF.keep (hf'.trans hg2)) ok3 $$ HC HΦ Hb [] [Hlo HFr HW HG HV HN K] [HT HX]
  · unfold PPI; iexact HPI
  · simp only [ppBd]; iframe
  · iapply pSt_eq.2; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40001f14`: the closing `]` of an array literal with `m` elements. -/
theorem pp_arr_end {v g : Nat → BitVec 64} {e' : Em} {m : Nat} (R : PPR x v) (hF : FB f g)
    (h18 : v 18 = BitVec.ofNat 64 m) (hok : ExprOk e e' opn m) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e' ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x7e4#64, v, g⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  iintro #HC #HΦ #Hb #HPI ⟨Hlo, HFr, HW, HG, HV, HN, K⟩ HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%hb0, HE⟩ := emAt_ok $$ HE
  have hm : m ≤ 30000 := by have := hok.2.1; have := hok.2.2.1; unfold Em.Inv at *; omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have zA : Clobbers v z [1, 10, 11] := by
    rw [← hz]; eclobu (fun _ _ => rfl : Clobbers v v [1, 10, 11])
  iapply pp_exp hx0 hgp hsp hsl hal hals hbs hsrc hn 544 _ rbrk_img (by unfold postTextLen; omega) (by decide)
    (ppr_cl R zA (by decide)) (by rw [← hz]; sl_simp; try exact R.2.2) (by rw [← hz]; sl_simp; try rfl)
    $$ HC HΦ Hb Hlo HW HV HT
  iintro %w %g1 %⟨hw, hg1⟩ Hlo HW HV HT
  rw [show z 1 &&& 18446744073709551614#64 = &primary_postfix+0x7f4#64 by rw [← hz]; sl_simp]
  have wA : Clobbers v w (1 :: callerSaved) := cl_ext (zA.mono (by decide)) hw (by decide)
  have w0 : w 0 = 0 := by rw [wA 0 (by decide)]; exact hv0
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w2 hw2
  have w2A : Clobbers v w2 (1 :: callerSaved) := by rw [← hw2]; eclobu wA
  have w22 : w2 2 = x 2 - 160 := by rw [w2A 2 (by decide)]; exact R.2.1
  have w210 : w2 10 = x 10 := by rw [← hw2]; sl_simp; rw [wA 8 (by decide)]; exact R.2.2
  ihave ⟨Hlo, Hs⟩ := (pp_carve 190 (by omega) hsl).1 $$ Hlo
  iapply emit_op_effect_spec (x := w2) (f := g1) (op := 38) (pops := m) (pushes := 1)
    (by rw [w2A 0 (by decide)]; exact hv0) (by rw [w2A 3 (by decide)]; exact hv3)
    (by rw [w22]; bv_omega) (by rw [w22]; bv_omega) (by rw [w210]; exact hal) hals
    (by rw [← hw2]; sl_simp; try (rw [w0]; try rfl))
    (by rw [← hw2]; sl_simp; rw [wA 18 (by decide), h18])
    (by rw [← hw2]; sl_simp; try (rw [w0]; try rfl))
    (by decide) (by have := hok.2.2.1; omega) (by decide) $$ HC HΦ HV [Hs] HW [Hfs] HE [-]
  · rw [w22, show x 2 - 160 - BitVec.ofNat 64 (8 * 190) = x 2 - 160 - 1520 by rfl]; iexact Hs
  · rw [w210]; iexact Hfs
  iintro %- %w3 %hw3 Hs HW HV Hfs HE
  rw [show w2 1 &&& 18446744073709551614#64 = &primary_postfix+0x808#64 by rw [← hw2]; sl_simp, w22, w210]
  ihave Hlo : ppLo x n $$ [Hlo Hs]
  · iapply (pp_carve 190 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 160 - BitVec.ofNat 64 (8 * 190) = x 2 - 160 - 1520 by rfl]; iexact Hs
  have w3A : Clobbers v w3 (1 :: callerSaved) := cl_ext w2A hw3 (by decide)
  have w38 : w3 8 = x 10 := by rw [w3A 8 (by decide)]; exact R.2.2
  sl_step Hc
  all_goals try (rw [w38]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y (1 :: callerSaved) := by rw [← hy]; eclobu w3A
  have y2 : y 2 = x 2 - 160 := by rw [yA 2 (by decide)]; exact R.2.1
  have y10 : y 10 = s := by rw [← hy]; sl_simp
  ihave ⟨Hlo, Hs⟩ := (pp_carve 184 (by omega) hsl).1 $$ Hlo
  iapply emit_byte_em (x := y) (f := g1) (by rw [yA 0 (by decide)]; exact hv0)
    (by rw [yA 3 (by decide)]; exact hv3) (by rw [y2]; bv_omega) (by rw [y2]; bv_omega)
    (by rw [y10]; exact hals) $$ HC HΦ HV [Hs] HW [HE]
  · rw [y2, show x 2 - 160 - BitVec.ofNat 64 (8 * 184) = x 2 - 160 - 1472 by rfl]; iexact Hs
  · rw [y10]; iexact HE
  iintro %y' %hy' Hs HW HV HE
  rw [show y 1 &&& 18446744073709551614#64 = &primary_postfix+0x814#64 by rw [← hy]; sl_simp, y2, y10]
  ihave Hlo : ppLo x n $$ [Hlo Hs]
  · iapply (pp_carve 184 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 160 - BitVec.ofNat 64 (8 * 184) = x 2 - 160 - 1472 by rfl]; iexact Hs
  have y'A : Clobbers v y' (1 :: callerSaved) := cl_ext yA hy' (by decide)
  have y'8 : y' 8 = x 10 := by rw [y'A 8 (by decide)]; exact R.2.2
  sl_step Hc
  all_goals try (rw [y'8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have uA : Clobbers v u (1 :: callerSaved) := by rw [← hu]; eclobu y'A
  have u2 : u 2 = x 2 - 160 := by rw [uA 2 (by decide)]; exact R.2.1
  have u10 : u 10 = s := by rw [← hu]; sl_simp
  ihave ⟨Hlo, Hs⟩ := (pp_carve 184 (by omega) hsl).1 $$ Hlo
  iapply emit_byte_em (x := u) (f := g1) (by rw [uA 0 (by decide)]; exact hv0)
    (by rw [uA 3 (by decide)]; exact hv3) (by rw [u2]; bv_omega) (by rw [u2]; bv_omega)
    (by rw [u10]; exact hals) $$ HC HΦ HV [Hs] HW [HE]
  · rw [u2, show x 2 - 160 - BitVec.ofNat 64 (8 * 184) = x 2 - 160 - 1472 by rfl]; iexact Hs
  · rw [u10]; iexact HE
  iintro %u' %hu' Hs HW HV HE
  rw [show u 1 &&& 18446744073709551614#64 = &primary_postfix+0x824#64 by rw [← hu]; sl_simp, u2, u10]
  ihave Hlo : ppLo x n $$ [Hlo Hs]
  · iapply (pp_carve 184 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 160 - BitVec.ofNat 64 (8 * 184) = x 2 - 160 - 1472 by rfl]; iexact Hs
  have b0 : (y 11).setWidth 8 = BitVec.ofNat 8 m := by
    rw [← hy]; sl_simp; rw [w3A 18 (by decide), h18]
    have k : ∀ b : BitVec 64, BitVec.setWidth 8 (b &&& 255#64) = b.setWidth 8 := by intro b; bv_decide
    rw [k]; apply BitVec.eq_of_toNat_eq; simp
  have b1 : (u 11).setWidth 8 = BitVec.ofNat 8 (m / 256) := by
    rw [← hu]; sl_simp; rw [y'A 18 (by decide), h18]
    have k : ∀ b : BitVec 64, b < 65536#64 → BitVec.setWidth 8 (BitVec.signExtend 64
        ((BitVec.extractLsb' 0 32 b).sshiftRight 8) &&& 255#64) = (b >>> 8).setWidth 8 := by
      intro b; bv_decide
    rw [k _ (by rw [BitVec.lt_def]; simp; omega)]; apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftRight_eq_div_pow]; omega
  rw [b0, b1, show (((e'.emitOpEffect 38 m 1).emitByte (BitVec.ofNat 8 m)).emitByte
    (BitVec.ofNat 8 (m / 256))) = e'.emitIns 38 m 1 (Em.u16b m) from rfl]
  ihave ⟨%hb2, HE⟩ := emAt_ok $$ HE
  have ok2 := ins_ok (op := 38) (po := m) (pu := 1) (args := Em.u16b m) hok (by decide)
    (by decide) rfl (eff_arr (by omega)) (by omega) hb2.2 hb2.1 (by nop) (by nop) (by nop)
  sl_step Hc
  have u'A : Clobbers v u' (1 :: callerSaved) := cl_ext uA hu' (by decide)
  iapply pp_none hx0 hgp hsp hsl hal hals hbs hsrc hn (ppr_cl R u'A (by decide)) (hF.keep hg1)
    (by simpa using ok2) $$ HC HΦ Hb HPI [Hlo HFr HW HG HV HN K] [HT Hfs HE Hcs Hlc]
  · simp only [ppBd]; iframe
  · iapply pSt_eq.2; iframe HT; simp only [psRest]; iframe Hfs; iframe HE
    rw [emitIns_nc, emitIns_nl, emitIns_ni]; iframe Hcs; iexact Hlc

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40001eb8`: an array-literal element. -/
theorem pp_arr_el {v g : Nat → BitVec 64} {e' : Em} {m : Nat} (hA : AL x f v g e e' opn m) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      □ alLH x f Φ fa src bs s e opn ls n -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e' ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x788#64, v, g⟩) {{ Φ }} := by
  obtain ⟨R, hF, h18, h9, h19, h20, h21, hok⟩ := hA
  have h1 := ppW_ge n
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  unfold PPI
  iintro #HC #HΦ #Hb #HPI #IH ⟨Hlo, HFr, HW, HG, HV, HN, K⟩ HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc with HN
  all_goals try (rw [R.2.2]; try bv_omega)
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [R.2.2]; try bv_omega)
  sl_step Hc
  sl_cases hlt
  · sl_regs w2 hw2
    iapply pp_err1e5c hx0 hgp hsp hsl hal hals hbs hsrc hn (u := w2)
      (by rw [← hw2]; sl_simp; try exact R.2.1) (by rw [← hw2]; sl_simp; try exact hv0)
      (by rw [← hw2]; sl_simp; try exact hv3) $$ HC HΦ HV Hlo HW
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have hn1 : n < 1000 := by
    apply Classical.byContradiction; intro hc
    have : n = 1000 := by omega
    subst this; rw [h20] at hlt; exact hlt (by decide)
  have yA : Clobbers v y [1, 10, 11, 14, 15] := by
    rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v [1, 10, 11, 14, 15])
  have yA' : Clobbers v y (1 :: callerSaved) := yA.mono (by decide)
  have y2 : y 2 = x 2 - 160 := by rw [yA 2 (by decide)]; exact R.2.1
  have y10 : y 10 = x 10 := by rw [← hy]; sl_simp; exact R.2.2
  have hW := ppW_succ (n := n) (by omega)
  have hWl := ppW_le n
  have hE : pEnv y src bs s (ppW (n + 1)) :=
    ⟨by rw [yA 0 (by decide)]; exact hv0, by rw [yA 3 (by decide)]; exact hv3,
      by rw [y2]; bv_omega, by rw [y2]; bv_omega, by rw [y10]; exact hal, hals, hbs, hsrc.1, hsrc.2⟩
  ihave ⟨Hlo, Hz⟩ := (ppLo_ppi (by omega)).1 $$ Hlo
  iapply HPI $$ %y %g %Φ %pm %fa %fn %src %bs %s %e' %opn %ls %(n + 1) %1
    %⟨hE, by rw [← hy]; sl_simp; try (rw [hv0]; rfl), by omega, by omega, hok.2.1⟩
    HC HΦ Hb [Hlo] HW HG HV [HP] [HN] [-]
  · rw [y2]; iexact Hlo
  · rw [y10]; iexact HP
  · rw [y10]; simp only [nestAt]; rw [← nest_inc hn1]; iexact HN
  simp only [ppiK]
  rw [show y 1 &&& 18446744073709551614#64 = &primary_postfix+0x7a4#64 by rw [← hy]; sl_simp, y2, y10]
  iintro %x' %f' %e3 %⟨hx', hf', ok3⟩ Hs HW HG HV HP HN
  ihave Hlo : ppLo x n $$ [Hs Hz]
  · iapply (ppLo_ppi (by omega)).2; iframe
  have xA : Clobbers v x' (1 :: callerSaved) := cl_ext yA' hx' (by decide)
  have x8' : x' 8 = x 10 := by rw [xA 8 (by decide)]; exact R.2.2
  have ok4 := hok.trans ok3
  have hm : m + 1 ≤ 30000 := by
    have := ok4.2.1; have := ok4.2.2.1; unfold Em.Inv at *; omega
  ihave ⟨HT, HX⟩ := pSt_eq.1 $$ HP
  sl_step Hc with HN
  all_goals try (rw [x8']; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try (rw [x8']; try bv_omega)
  sl_step Hc
  sl_step Hc
  ihave HN : nestAt (x 10) n $$ [HN]
  · simp only [nestAt]; rw [← nest_dec hn1]; iexact HN
  sl_regs z hz
  have zA : Clobbers v z (1 :: 18 :: callerSaved) := by rw [← hz]; eclobu (xA.mono (by decide))
  have z18 : z 18 = BitVec.ofNat 64 (m + 1) := by
    rw [← hz]; sl_simp; rw [xA 18 (by decide), h18]; exact addw1 (by omega)
  iapply pp_acc hx0 hgp hsp hsl hal hals hbs hsrc hn 536 _ comma_img (by unfold postTextLen; omega) (by decide)
    (ppr_cl R zA (by decide)) (by rw [← hz]; sl_simp; try exact x8')
    (by rw [← hz]; sl_simp; rw [xA 19 (by decide), h19]; rfl)
    $$ HC HΦ Hb Hlo HW HV HT
  iintro %w %g2 %⟨hw, hg2⟩ Hlo HW HV HT
  rw [show z 1 &&& 18446744073709551614#64 = &primary_postfix+0x7c0#64 by rw [← hz]; sl_simp]
  have wA : Clobbers v w (1 :: 18 :: callerSaved) := cl_ext zA hw (by decide)
  have w18 : w 18 = BitVec.ofNat 64 (m + 1) := by rw [hw 18 (by decide)]; exact z18
  sl_step Hc
  sl_cases ha
  · iapply pp_arr_end hx0 hgp hsp hsl hal hals hbs hsrc hn (ppr_cl R wA (by decide))
      (hF.keep (hf'.trans hg2)) w18 ok4 $$ HC HΦ Hb [] [Hlo HFr HW HG HV HN K] [HT HX]
    · unfold PPI; iexact HPI
    · simp only [ppBd]; iframe
    · iapply pSt_eq.2; iframe
  iapply IH $$ %(m + 1) %w %g2 %e3 [] [Hlo HFr HW HG HV HN K] [HT HX]
  · ipureintro
    exact ⟨ppr_cl R wA (by decide), hF.keep (hf'.trans hg2), w18,
      by rw [wA 9 (by decide)]; exact h9, by rw [wA 19 (by decide)]; exact h19,
      by rw [wA 20 (by decide)]; exact h20, by rw [wA 21 (by decide)]; exact h21, ok4⟩
  · simp only [ppBd]; iframe
  · iapply pSt_eq.2; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40001ef4`: the array-literal loop head (Löb induction over the elements). -/
theorem pp_arr_loop :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      alLH x f Φ fa src bs s e opn ls n := by
  iintro #HC #HΦ #Hb #HPI
  iloeb as IH
  iintro %m %v %g %e' %hA HB HP
  have hA' := hA
  obtain ⟨R, hF, h18, h9, h19, h20, h21, hok⟩ := hA'
  have hv0 := R.r0 hx0
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%o', %ln', %t1, %t2', HL, H1, HX⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  ihave ⟨K0a, K0b⟩ := cs_split8 _ _ $$ K0
  sl_step Hc with K0a
  all_goals try (rw [R.2.2]; try bv_omega)
  ihave K0 := ptsN_join8 _ _ $$ [K0a K0b]
  · iframe
  sl_step Hc
  sl_step Hc
  sl_cases hk
  · sl_regs w hw
    have wA : Clobbers v w [15] := by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [15])
    iapply pp_arr_el hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (m := m)
      ⟨ppr_cl R wA (by decide), hF, by rw [wA 18 (by decide)]; exact h18, by rw [wA 9 (by decide)]; exact h9,
        by rw [wA 19 (by decide)]; exact h19, by rw [wA 20 (by decide)]; exact h20,
        by rw [wA 21 (by decide)]; exact h21, hok⟩ $$ HC HΦ Hb HPI IH HB [HL K0 K1 K2 K3 K4 K5 KD HX Hfs HE Hcs Hlc]
    iapply pSt_eq.2; isplitr [Hfs HE Hcs Hlc]
    · iapply cTk_eq.2; iexists _, _, _, _; iframe HL HX
      iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
      iframe
    · simp only [psRest]; iframe
  ihave ⟨K2a, K2b⟩ := cs_split8 _ _ $$ K2
  sl_step Hc with K2a
  all_goals try (rw [R.2.2]; try bv_omega)
  ihave K2 := ptsN_join8 _ _ $$ [K2a K2b]
  · iframe
  sl_step Hc
  sl_cases hl
  · sl_regs w hw
    have wA : Clobbers v w [15] := by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [15])
    iapply pp_arr_el hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (m := m)
      ⟨ppr_cl R wA (by decide), hF, by rw [wA 18 (by decide)]; exact h18, by rw [wA 9 (by decide)]; exact h9,
        by rw [wA 19 (by decide)]; exact h19, by rw [wA 20 (by decide)]; exact h20,
        by rw [wA 21 (by decide)]; exact h21, hok⟩ $$ HC HΦ Hb HPI IH HB [HL K0 K1 K2 K3 K4 K5 KD HX Hfs HE Hcs Hlc]
    iapply pSt_eq.2; isplitr [Hfs HE Hcs Hlc]
    · iapply cTk_eq.2; iexists _, _, _, _; iframe HL HX
      iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
      iframe
    · simp only [psRest]; iframe
  sl_step Hc with K1
  all_goals try (rw [R.2.2]; try bv_omega)
  ihave ⟨%h0b, HS⟩ := (show cstrQ src .discard rwPerm bs ⊢
    iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
  ihave ⟨#Hj, -⟩ := bytesQ_read (bs ++ [0]) t1.off src (by simp; omega) $$ HS
  sl_step Hc with Hj
  all_goals try bv_omega
  sl_step Hc
  sl_cases hb
  · sl_regs w hw
    have wA : Clobbers v w [15] := by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [15])
    iapply pp_arr_el hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (m := m)
      ⟨ppr_cl R wA (by decide), hF, by rw [wA 18 (by decide)]; exact h18, by rw [wA 9 (by decide)]; exact h9,
        by rw [wA 19 (by decide)]; exact h19, by rw [wA 20 (by decide)]; exact h20,
        by rw [wA 21 (by decide)]; exact h21, hok⟩ $$ HC HΦ Hb HPI IH HB [HL K0 K1 K2 K3 K4 K5 KD HX Hfs HE Hcs Hlc]
    iapply pSt_eq.2; isplitr [Hfs HE Hcs Hlc]
    · iapply cTk_eq.2; iexists _, _, _, _; iframe HL HX
      iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
      iframe
    · simp only [psRest]; iframe
  sl_regs w hw
  have wA : Clobbers v w [15] := by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [15])
  iapply pp_arr_end hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (ppr_cl R wA (by decide)) hF
    (by rw [wA 18 (by decide)]; exact h18) hok $$ HC HΦ Hb HPI HB [HL K0 K1 K2 K3 K4 K5 KD HX Hfs HE Hcs Hlc]
  iapply pSt_eq.2; isplitr [Hfs HE Hcs Hlc]
  · iapply cTk_eq.2; iexists _, _, _, _; iframe HL HX
    iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
    iframe
  · simp only [psRest]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40001ea0`: an array literal (after `s2 := 0`) `[e, ...]`. -/
theorem pp_arr {v g : Nat → BitVec 64} (R : PPR x v) (hF : FB f g) (hinv : e.Inv opn) (h18 : v 18 = 0#64) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x774#64, v, g⟩) {{ Φ }} := by
  have hv0 := R.r0 hx0
  iintro #HC #HΦ #Hb #HPI HB HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have wA : Clobbers v w [9, 18, 19, 20, 21] := by
    rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [9, 18, 19, 20, 21])
  iapply pp_arr_loop hx0 hgp hsp hsl hal hals hbs hsrc hn $$ HC HΦ Hb HPI %0 %w %g %e
    %⟨ppr_cl R wA (by decide), hF, by rw [← hw]; sl_simp; (try rw [h18]); try rfl,
      by rw [← hw]; sl_simp; (try rw [hv0]); try rfl, by rw [← hw]; sl_simp; (try rw [hv0]); try rfl,
      by rw [← hw]; sl_simp; (try rw [hv0]); try rfl, by rw [← hw]; sl_simp; (try rw [hv0]); try rfl,
      ⟨Em.Ext.refl e, hinv, rfl, rfl, Em.PS.refl _⟩⟩ HB HP

end pp

end JuicySteak.Sep
