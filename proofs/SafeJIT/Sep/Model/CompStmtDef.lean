import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompPatch
import SafeJIT.Sep.Model.CompVarDecl
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.CompStmtDef`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS] [HG : HeapGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open Em
omit LY J in
omit G HG in
private theorem nodup_len_le : ∀ (N : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < N) → l.length ≤ N
  | 0, [], _, _ => Nat.le_refl _
  | 0, a :: _, _, hb => absurd (hb a (List.mem_cons_self ..)) (Nat.not_lt_zero _)
  | N+1, l, h, hb => by
    have ih := nodup_len_le N (l.erase N) (h.erase N) (fun x hx => by
      have hne : x ≠ N := fun e => by subst e; exact (h.mem_erase_iff.1 hx).1 rfl
      have := hb x (List.mem_of_mem_erase hx); omega)
    by_cases hm : N ∈ l
    · rw [List.length_erase_of_mem hm] at ih; omega
    · rw [List.erase_of_not_mem hm] at ih; omega
omit LY J in
omit G HG in
theorem JC_congr {e : Em} {opn opn' : List (Nat × Nat)} (hm : ∀ p, p ∈ opn ↔ p ∈ opn') :
    e.JC opn = e.JC opn' := by
  have hk : ∀ k, k ∈ opn.map Prod.fst ↔ k ∈ opn'.map Prod.fst := by
    intro k; simp only [List.mem_map]
    exact ⟨fun ⟨p, hp, h⟩ => ⟨p, (hm p).1 hp, h⟩, fun ⟨p, hp, h⟩ => ⟨p, (hm p).2 hp, h⟩⟩
  funext pc d
  unfold JC
  by_cases h : pc + 1 ∈ opn.map Prod.fst
  · rw [if_pos h, if_pos ((hk _).1 h), propext (hm _)]
  · rw [if_neg h, if_neg (fun h' => h ((hk _).2 h'))]
omit LY J in
omit G HG in
/-- The invariant only depends on the open jumps as a set (with distinct operand positions). -/
theorem Em.Inv.congr {e : Em} {opn opn' : List (Nat × Nat)} (hI : e.Inv opn)
    (hm : ∀ p, p ∈ opn ↔ p ∈ opn') (hnd : (opn'.map Prod.fst).Nodup) : e.Inv opn' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hiw, h10, h11, -, hop⟩ := hI
  have hJ := JC_congr (e := e) hm
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun pc hpc hd => ?_, h10, h11, hnd,
    fun a d h => hop a d ((hm _).2 h)⟩
  have := hiw pc hpc hd
  unfold IW at this ⊢
  rw [← hJ]; exact this
omit LY J in
omit G HG in
theorem Em.Inv.perm {e : Em} {opn opn' : List (Nat × Nat)} (hI : e.Inv opn) (hp : opn.Perm opn') :
    e.Inv opn' :=
  hI.congr (fun _ => hp.mem_iff) ((hp.map Prod.fst).nodup_iff.1 hI.2.2.2.2.2.2.2.2.2.2.2.1)
omit LY J in
omit G HG in
theorem Em.Inv.sub {e : Em} {opn opn' : List (Nat × Nat)} (hI : e.Inv opn) (hs : opn'.Sublist opn)
    (hm : ∀ p, p ∈ opn → p ∈ opn') : e.Inv opn' :=
  hI.congr (fun p => ⟨hm p, fun h => hs.subset h⟩) ((hs.map Prod.fst).nodup hI.2.2.2.2.2.2.2.2.2.2.2.1)
omit LY J in
omit G HG in
theorem Em.Inv.key_lt {e : Em} {opn : List (Nat × Nat)} (hI : e.Inv opn) {a d : Nat}
    (h : (a, d) ∈ opn) : a + 1 < e.len := by
  obtain ⟨pc, rfl, hpc, hd, hj⟩ := hI.2.2.2.2.2.2.2.2.2.2.2.2 a d h
  have := hI.size_le hpc hd
  unfold opSize at this; rw [jmp_args hj] at this; omega
omit LY J in
omit G HG in
theorem Em.Inv.opn_len {e : Em} {opn : List (Nat × Nat)} (hI : e.Inv opn) : opn.length ≤ 65536 := by
  have := nodup_len_le 65536 (opn.map Prod.fst) hI.2.2.2.2.2.2.2.2.2.2.2.1 (fun k hk => by
    obtain ⟨⟨a, d⟩, hp, rfl⟩ := List.mem_map.1 hk
    have := hI.key_lt hp; have := hI.2.2.1; show a < 65536; omega)
  simpa using this
omit LY J in
/-- A `Loop` on the chain: its address, `continue_target` (`none` for `-1`), and the operand
positions of the pending `break` and `continue` jumps. -/
structure Lp where
  a : Addr
  ct : Option Nat
  br : List Nat
  co : List Nat
omit LY J in
/-- What stays fixed about a loop while its body is compiled. -/
def Lp.hd (l : Lp) : Addr × Option Nat := (l.a, l.ct)
omit LY J in
/-- `continue_target` as stored. -/
def ctBv : Option Nat → BitVec 32
  | none => 0xffffffff#32
  | some t => BitVec.ofNat 32 t
omit LY J in
/-- A patch list's entries. -/
def pl32 (l : List Nat) : List (BitVec 32) := l.map (BitVec.ofNat 32)
omit LY J in
/-- The chain of `Loop`s starting at `p`. -/
def lpChain : Addr → List Lp → IP
  | p, [] => iprop(⌜p = 0⌝)
  | p, l :: L => iprop(⌜p = l.a ∧ p ≠ 0 ∧ p.toNat % 8 = 0 ∧ (l.ct.isSome → l.co = [])⌝ ∗
      ∃ nx : Addr, ptsN p (.own 1) rwPerm 8 nx ∗ ptsN (p + 8#64) (.own 1) rwPerm 4 (ctBv l.ct) ∗
        (∃ w : BitVec 32, ptsN (p + 12#64) (.own 1) rwPerm 4 w) ∗ plAt (p + 16#64) (pl32 l.br) ∗
        plAt (p + 32#64) (pl32 l.co) ∗ lpChain nx L)
omit LY J in
/-- `fs->loop` of the `FnState` at `s` and the chain of loops. -/
def lpAt (s : Addr) (L : List Lp) : IP :=
  iprop(∃ h : Addr, ptsN (s + 24672#64) (.own 1) rwPerm 8 h ∗ lpChain h L)
omit LY J in
/-- The open jumps of the loop chain, all at the statement depth `d`. -/
def chOpn (L : List Lp) (d : Nat) : List (Nat × Nat) :=
  L.flatMap fun l => (l.br ++ l.co).map (·, d)
omit LY J in
/-- The loops' continue targets are labels at the statement depth. -/
def ChCt (e : Em) (L : List Lp) : Prop := ∀ l ∈ L, ∀ t, l.ct = some t → e.JT0 t e.sp
omit LY J in
/-- The lexer's `src` and `filename` fields (which only the `for` statement touches). -/
def cxX (c : Addr) : IP :=
  iprop((∃ a : Addr, ptsN c (.own 1) rwPerm 8 a) ∗ ∃ b : Addr, ptsN (c + 16#64) (.own 1) rwPerm 8 b)
omit LY J in
/-- The native stack (in words) `statement_inner` needs at nesting `n`: two frames per level
(`statement_inner` and `loop_body`), the expression parser's stack, room for a rejected
`function_declaration` (which allocates its frame before checking the scope), and, at the top
level (`tb ≠ 0`), an accepted one (with `finish_function` printing the bytecode). -/
def stW (n : Nat) (tb : BitVec 8) : Nat :=
  100 * (1001 - n) + ppW n + 3800 + (if tb = 0#8 then 0 else 35400)
omit LY J in
/-- What a statement leaves: `e'` extends `e` at the same depth, and the loops on the chain
collected more `break`s and `continue`s. -/
def StE (e e' : Em) (B : List (Nat × Nat)) (L L' : List Lp) : Prop :=
  e.Ext e' ∧ e'.sp = e.sp ∧ e'.Inv (B ++ chOpn L' e.sp) ∧ L'.map Lp.hd = L.map Lp.hd
omit LY J in
omit G HG in
theorem stW_ge (n : Nat) (tb : BitVec 8) : ppW n + 3800 ≤ stW n tb := by unfold stW; omega
omit LY J in
omit G HG in
theorem stW_le (n : Nat) (tb : BitVec 8) : stW n tb ≤ 200000 := by
  unfold stW ppW; split <;> omega
omit LY J in
omit G HG in
theorem stW_succ (n : Nat) (tb : BitVec 8) (h : n < 1000) : stW (n + 1) tb + 144 ≤ stW n tb := by
  unfold stW ppW; omega
omit LY J in
omit G HG in
theorem chOpn_cons (l : Lp) (L : List Lp) (d : Nat) :
    chOpn (l :: L) d = (l.br ++ l.co).map (·, d) ++ chOpn L d := rfl
omit LY J in
omit G HG in
theorem chOpn_len_br {l : Lp} {L : List Lp} {d : Nat} :
    l.br.length ≤ (chOpn (l :: L) d).length := by
  simp [chOpn_cons]
omit LY J in
omit G HG in
theorem chOpn_len_co {l : Lp} {L : List Lp} {d : Nat} :
    l.co.length ≤ (chOpn (l :: L) d).length := by
  simp [chOpn_cons]; omega
omit LY J in
omit G HG in
theorem perm_ins3 {α} (a : α) (A B C X : List α) :
    (a :: (A ++ (B ++ (C ++ X)))).Perm (A ++ (B ++ (C ++ a :: X))) := by
  have : A ++ (B ++ (C ++ a :: X)) = (A ++ B ++ C) ++ a :: X := by simp
  rw [this]; exact (List.perm_middle.trans (by simp)).symm
omit LY J in
omit G HG in
/-- A `break` jump joins the head loop's list. -/
theorem chOpn_br_perm (B : List (Nat × Nat)) (l : Lp) (L : List Lp) (d a : Nat) :
    ((a, d) :: (B ++ chOpn (l :: L) d)).Perm (B ++ chOpn ({ l with br := l.br ++ [a] } :: L) d) := by
  simp only [chOpn_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
    List.singleton_append]
  exact perm_ins3 _ B _ [] _
omit LY J in
omit G HG in
/-- A `continue` jump joins the head loop's list. -/
theorem chOpn_co_perm (B : List (Nat × Nat)) (l : Lp) (L : List Lp) (d a : Nat) :
    ((a, d) :: (B ++ chOpn (l :: L) d)).Perm (B ++ chOpn ({ l with co := l.co ++ [a] } :: L) d) := by
  simp only [chOpn_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
    List.singleton_append]
  exact perm_ins3 _ B _ _ _

end SafeJIT.Sep
