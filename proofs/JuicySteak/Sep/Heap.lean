import JuicySteak.Sep.Runtime
import JuicySteak.Jit.Code
import JuicySteak.Sep.StrtodTail

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

theorem si_eq {m : AMem} {ns obs nt} :
    stateInterp (GF := JuicyS) m ns obs nt = memInterp m := rfl

/-- Owning a cell shows its address is a user address. -/
theorem wp_cell_user {E : CoPset} {r : ARegs} {Φ : Byte → IP} {a : Addr} {dq : DFrac} {c : Cell} :
    ⊢ (a ↦ₘ{dq} c) -∗ (⌜UserAddr a⌝ -∗ (a ↦ₘ{dq} c) -∗ WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  unfold ptsC
  iintro Hc H
  rw [wp_unfold.to_eq]
  simp only [wp.pre, ToVal.toVal, si_eq]
  iintro %σ %ns %obs %obs' %nt Hσ
  ihave Hσ := (show memInterp σ ⊢ memInterp σ from .rfl) $$ Hσ
  unfold memInterp
  icases Hσ with ⟨%h, Hauth, %hok, Hos⟩
  ihave %hh := ghost_map_lookup $$ Hauth Hc
  have hu := hok.user _ _ hh
  ispecialize H $$ %hu Hc %σ %ns %obs %obs' %nt
  iapply H
  iexists h
  iframe Hauth Hos
  ipureintro; exact hok

/-- Owning `n ≥ 1` cells at `a` shows `a` is a user address. -/
theorem wp_ptsN_user {E : CoPset} {r : ARegs} {Φ : Byte → IP} {a : Addr} {dq : DFrac} {p : Perm}
    {n : Nat} {w : BitVec (8 * (n + 1))} :
    ⊢ ptsN a dq p (n + 1) w -∗ (⌜UserAddr a⌝ -∗ ptsN a dq p (n + 1) w -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro Hp H
  simp only [ptsN]
  icases Hp with ⟨H0, Hr⟩
  iapply wp_cell_user $$ H0
  iintro %hu H0
  iapply H $$ %hu
  iframe

theorem ptsN_persist {p : Perm} :
    ∀ (n : Nat) (a : Addr) (dq : DFrac) (w : BitVec (8 * n)),
    ⊢ ptsN a dq p n w ==∗ ptsN a .discard p n w
  | 0, _, _, _ => by iintro _; imodintro; simp only [ptsN]; iempintro
  | n + 1, a, dq, w => by
    simp only [ptsN, ptsC]
    iintro ⟨H0, Hr⟩
    imod ghost_map_elem_persist $$ H0 with H0
    imod ptsN_persist n (a + 1) dq _ $$ Hr with Hr
    imodintro; iframe

theorem bytesQ_persist {p : Perm} :
    ∀ (bs : List Byte) (a : Addr) (dq : DFrac), ⊢ bytesQ a dq p bs ==∗ bytesQ a .discard p bs
  | [], _, _ => by iintro _; imodintro; simp only [bytesQ]; iempintro
  | b :: bs, a, dq => by
    simp only [bytesQ, ptsC]
    iintro ⟨H0, Hr⟩
    imod ghost_map_elem_persist $$ H0 with H0
    imod bytesQ_persist bs (a + 1) dq $$ Hr with Hr
    imodintro; iframe

/-! ## The heap -/

/-- The heap's ghost state: an authoritative map from object addresses to kinds. -/
class HeapGS where
  [gm : GhostMapG JuicyS Addr Kind MemF]
  γh : GName

attribute [reducible, instance] HeapGS.gm

def ptrMask : BitVec 64 := 0x0000FFFFFFFFFFFF#64
def objTag : BitVec 64 := 0xFFFC000000000000#64
def maxStrLen : Nat := 2 ^ 30 - 25

/-- `false`, `true`, `null` or `undefined`. -/
def IsSpecial (v : BitVec 64) : Prop := v >>> 48 = 0xFFFA#64 ∧ (v &&& ptrMask).toNat ≤ 3

/-- The entry points of the natives `print`, `sqrt`, `floor`, `Array`, `push` and `clock`. -/
def nativeFns : List Addr :=
  [&nat_print#64, &nat_sqrt#64, &nat_floor#64, &nat_array#64, &nat_push#64, &nat_clock#64]

def Kind.code : Kind → BitVec 32
  | .str _ => 0 | .arr => 1 | .fn _ => 2 | .nat => 3

section heap
variable [HG : HeapGS]

/-- The object at `p` has kind `k` (persistent). -/
def tyIs (p : Addr) (k : Kind) : IP := HG.γh ↪◯MAP[p]{.discard} k

/-- The name of the function object `p`: a constant C string. -/
def nameAt (p : Addr) : IP := iprop(∃ (nm : Addr) (pn : Perm) (s : List Byte),
  ⌜pn.r = true ∧ nm ≠ 0 ∧ s.length < 2 ^ 32⌝ ∗ ptsN (p + 8#64) .discard rwPerm 8 nm ∗ cstrQ nm .discard pn s)

/-- The bytes of a list of 64-bit words. -/
def wordsBytes (vs : List (BitVec 64)) : List Byte := vs.flatMap (bytesOf 8)

/-- The bytes of a list of `int16_t`s. -/
def halfsBytes (hs : List (BitVec 16)) : List Byte := hs.flatMap (bytesOf 2)

/-- The immutable fields of the function `p` (`struct Function`), and its bytecode, constants,
depths and jump-target flags. -/
def fnRo (p : Addr) (fi : FnInfo) : IP := iprop(
  ⌜fi.fc.CodeWF ∧ fi.nparams ≤ fi.fc.nlocals ∧ fi.consts.length = fi.fc.nconsts ∧
    fi.tgts.length = fi.fc.len ∧ fi.constsP.toNat % 8 = 0 ∧ fi.depthP.toNat % 2 = 0 ∧
    fi.fc.WalkWF ∧ fi.fc.TgtWF fi.tgts ∧ 1 ≤ fi.fc.maxStack⌝ ∗
  ptsN (p + 16#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.nparams) ∗
  ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.nlocals) ∗
  ptsN (p + 24#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.maxStack) ∗
  ptsN (p + 32#64) .discard rwPerm 8 fi.codeP ∗
  ptsN (p + 40#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.len) ∗
  ptsN (p + 48#64) .discard rwPerm 8 fi.constsP ∗
  ptsN (p + 56#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.nconsts) ∗
  ptsN (p + 64#64) .discard rwPerm 8 fi.depthP ∗
  ptsN (p + 72#64) .discard rwPerm 8 fi.tgtP ∗
  ptsN (p + 80#64) .discard rwPerm 8 fi.fbP ∗
  bytesQ fi.codeP .discard rwPerm fi.fc.code ∗
  bytesQ fi.constsP .discard rwPerm (wordsBytes fi.consts) ∗
  bytesQ fi.depthP .discard rwPerm (halfsBytes fi.fc.depth) ∗
  bytesQ fi.tgtP .discard rwPerm fi.tgts)

/-- The fields of a fresh object beyond its type word, handed to `heap_alloc`: a string's
length and bytes (owned), or the immutable fields of a function or native. -/
def objRest (p : Addr) : Kind → IP
  | .str cs => iprop(⌜cs.length ≤ maxStrLen⌝ ∗
      ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cs.length) ∗
      bytesQ (p + 8#64) (.own 1) rwPerm (cs ++ [0]))
  | .arr => iprop(emp)
  | .fn fi => iprop(nameAt p ∗ fnRo p fi)
  | .nat => iprop(nameAt p ∗ ∃ fp : Addr, ⌜fp ∈ nativeFns⌝ ∗ ptsN (p + 16#64) .discard rwPerm 8 fp)

/-- The persistent part of an object.  Functions and natives are immortal: their type word and
immutable fields are read-only.  Strings and arrays are collectible: only facts about them live
here, their memory is `objMem`. -/
def objRo (p : Addr) : Kind → IP
  | .str cs => iprop(⌜cs.length ≤ maxStrLen⌝)
  | .arr => iprop(emp)
  | .fn fi => iprop(ptsN p .discard rwPerm 4 (Kind.fn fi).code ∗ objRest p (.fn fi))
  | .nat => iprop(ptsN p .discard rwPerm 4 Kind.nat.code ∗ objRest p .nat)

/-- A fraction `q` of the immutable memory of a collectible object: the type word, and a
string's length and bytes. -/
def objMem (p : Addr) (q : Qp) : Kind → IP
  | .str cs => iprop(ptsN p (.own q) rwPerm 4 0 ∗
      ptsN (p + 4#64) (.own q) rwPerm 4 (BitVec.ofNat 32 cs.length) ∗
      bytesQ (p + 8#64) (.own q) rwPerm (cs ++ [0]))
  | .arr => iprop(ptsN p (.own q) rwPerm 4 1)
  | _ => iprop(emp)

/-- A live object of kind `k` at `p` (persistent). -/
def objAt (p : Addr) (k : Kind) : IP :=
  iprop(⌜p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat < 2 ^ 38⌝ ∗ tyIs p k ∗ objRo p k)

/-- A valid value: a number, a special constant or a pointer to a live object. -/
def valOk (v : BitVec 64) : IP :=
  iprop(⌜IsNum v⌝ ∨ ⌜IsSpecial v⌝ ∨ ∃ k, ⌜v >>> 48 = 0xFFFC#64⌝ ∗ objAt (v &&& ptrMask) k)

/-- The fields of an array holding `vs`: `len`, `cap`, and the `malloc`ed data block
of `8 * cap` bytes starting with `vs`. -/
def arrRaw (p : Addr) (vs : List (BitVec 64)) : IP := iprop(∃ (cap : Nat) (d : Addr) (rest : List Byte),
  ⌜vs.length ≤ cap ∧ 0 < cap ∧ cap < 2 ^ 28⌝ ∗
  ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 vs.length) ∗
  ptsN (p + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ anyBytes (p + 12#64) 4 ∗
  ptsN (p + 16#64) (.own 1) rwPerm 8 d ∗
  mblock d (8 * cap) (wordsBytes vs ++ rest))

/-- The mutable part of an array: its fields, its elements and their validity. -/
def arrBody (p : Addr) : IP := iprop(∃ vs, arrRaw p vs ∗ [∗list] v ∈ vs, valOk v)

/-- The input of `jit_compile` for the function `fi`, with some type feedback, from which the JIT
compiled without failing. -/
def jitIn (fi : FnInfo) (i : Jit.JIn) : Prop :=
  i.fc = fi.fc ∧ i.consts = fi.consts ∧ i.tgts = fi.tgts ∧ i.helpers = Jit.helpersAddr ∧
    i.globals = Jit.globalsAddr ∧ (Jit.compile i).failed = false ∧ 4 * (Jit.compile i).buf.length < 2 ^ 31

/-- The `pc_map` entry of the JIT code of `i` at `pc`: the byte offset of its code, or `-1`. -/
def jcMap (i : Jit.JIn) (pc : Nat) : BitVec 32 :=
  BitVec.ofInt 32 (if 0 ≤ (Jit.compile i).pcMap.getD pc (-1) then 4 * (Jit.compile i).pcMap.getD pc (-1) else -1)

/-- `j` (a `JitCode *`) is JIT code for the function `p`: `mem` holds the instructions the JIT's
model produces for some feedback, and `pc_map` the byte offsets of the bytecode instructions. -/
def jitCode (_p : Addr) (fi : FnInfo) (j : Addr) : IP := iprop(∃ (i : Jit.JIn) (mem pmA : Addr),
  ⌜jitIn fi i ∧ j.toNat % 8 = 0 ∧ pmA.toNat % 4 = 0⌝ ∗ ptsN j .discard rwPerm 8 mem ∗ ptsN (j + 16#64) .discard rwPerm 8 pmA ∗
  Jit.codeAt mem (Jit.compile i).buf ∗
  □ (∀ pc, ⌜pc < fi.fc.len⌝ → ptsN (pmA + BitVec.ofNat 64 (4 * pc)) .discard rwPerm 4 (jcMap i pc)))

/-- The JIT code `j` of `p` can be entered at bytecode offset `pc`: its `pc_map` entry is set. -/
def jitEntry (_p : Addr) (_fi : FnInfo) (j : Addr) (pc : Nat) : IP := iprop(∃ (pmA : Addr) (v : BitVec 32),
  ptsN (j + 16#64) .discard rwPerm 8 pmA ∗ ptsN (pmA + BitVec.ofNat 64 (4 * pc)) .discard rwPerm 4 v ∗
  ⌜j.toNat % 8 = 0 ∧ pmA.toNat % 4 = 0 ∧ 0 ≤ v.toInt⌝)

/-- The `fn->jit` field `j` of the function `p`: none, or JIT code. -/
def jitOk (p : Addr) (fi : FnInfo) (j : Addr) : IP := iprop(⌜j = 0⌝ ∨ jitCode p fi j)

/-- The mutable part of the function `p`: its type feedback, tiering counters and JIT code,
and the validity of its constants (which cannot be in `objRest`, as `valOk` refers to it). -/
def fnBody (p : Addr) (fi : FnInfo) : IP := iprop(∃ (fb : List Byte) (calls loops deopts : BitVec 32)
    (j : Addr) (nj : BitVec 8),
  ⌜fb.length = fi.fc.len⌝ ∗ bytesQ fi.fbP (.own 1) rwPerm fb ∗
  ptsN (p + 88#64) (.own 1) rwPerm 4 calls ∗ ptsN (p + 92#64) (.own 1) rwPerm 4 loops ∗
  ptsN (p + 96#64) (.own 1) rwPerm 4 deopts ∗ ptsN (p + 104#64) (.own 1) rwPerm 8 j ∗ jitOk p fi j ∗
  ptsN (p + 112#64) (.own 1) rwPerm 1 nj ∗ □ [∗list] v ∈ fi.consts, valOk v)

/-- The mutable part of an object. -/
def objBody (p : Addr) : Kind → IP
  | .arr => arrBody p
  | .fn fi => fnBody p fi
  | _ => iprop(emp)

/-- `(1/2)^n`. -/
def hpow : Nat → Qp
  | 0 => 1
  | n + 1 => (hpow n).half

/-- A heap entry: the object's persistent part, the fraction of its memory not lent out
(each of the `LS.count p` loans of `p` took half of what was left), and its mutable part. -/
def heapEnt (LS : List Addr) (p : Addr) (k : Kind) : IP :=
  iprop(objRo p k ∗ objMem p (hpow (LS.count p)) k ∗ objBody p k)

/-- The heap with the loans `LS` outstanding: every object in the ghost map is well-formed. -/
def heapL (LS : List Addr) : IP := iprop(∃ M : MemF Kind, (HG.γh ↪●MAP M) ∗
  [∗map] p ↦ k ∈ M, heapEnt LS p k)

/-- The heap, with no loans outstanding. -/
abbrev heapInv : IP := heapL []

instance {p k} : Persistent (tyIs p k) := by unfold tyIs; infer_instance
instance {p} : Persistent (nameAt p) := by unfold nameAt; infer_instance
instance {p fi} : Persistent (fnRo p fi) := by unfold fnRo; infer_instance
instance {p fi j} : Persistent (jitCode p fi j) := by unfold jitCode; infer_instance
instance {p fi j pc} : Persistent (jitEntry p fi j pc) := by unfold jitEntry; infer_instance
instance {p fi j} : Persistent (jitOk p fi j) := by unfold jitOk; infer_instance
instance {p k} : Persistent (objRo p k) := by
  cases k <;> simp only [objRo, objRest] <;> infer_instance
instance {p k} : Persistent (objAt p k) := by unfold objAt; infer_instance
instance {v} : Persistent (valOk v) := by unfold valOk; infer_instance

omit G in
theorem tyIs_agree {p : Addr} {k k' : Kind} : ⊢ tyIs p k -∗ tyIs p k' -∗ ⌜k = k'⌝ := by
  unfold tyIs; iintro H1 H2
  iapply ghost_map_elem_agree HG.γh p _ _ k k'; iframe

theorem objAt_agree {p : Addr} {k k' : Kind} : ⊢ objAt p k -∗ objAt p k' -∗ ⌜k = k'⌝ := by
  unfold objAt; iintro ⟨-, H1, -⟩ ⟨-, H2, -⟩
  iapply tyIs_agree $$ H1 H2

/-! ### Fractions -/

omit HG in
theorem ptsC_frac {a : Addr} {c : Cell} {q : Qp} :
    a ↦ₘ{.own q} c ⊣⊢ (a ↦ₘ{.own q.half} c) ∗ (a ↦ₘ{.own q.half} c) := by
  unfold ptsC
  have := (ghost_map_elem_fractional (GF := JuicyS) (H := MemF) G.γm a c).fractional q.half q.half
  rw [Qp.half_add_half] at this
  exact this

omit HG in
theorem ptsN_frac {p : Perm} {q : Qp} : ∀ (n : Nat) (a : Addr) (w : BitVec (8 * n)),
    ptsN a (.own q) p n w ⊣⊢ ptsN a (.own q.half) p n w ∗ ptsN a (.own q.half) p n w
  | 0, _, _ => by
    simp only [ptsN]; constructor
    · iintro -; isplitl []; · iempintro
      iempintro
    · iintro -; iempintro
  | n + 1, a, w => by
    simp only [ptsN]; constructor
    · iintro ⟨H, R⟩
      ihave ⟨H1, H2⟩ := ptsC_frac.1 $$ H
      ihave ⟨R1, R2⟩ := (ptsN_frac n _ _).1 $$ R
      isplitl [H1 R1]
      · isplitl [H1]; · iexact H1
        iexact R1
      · isplitl [H2]; · iexact H2
        iexact R2
    · iintro ⟨⟨H1, R1⟩, ⟨H2, R2⟩⟩
      isplitl [H1 H2]
      · iapply ptsC_frac.2; isplitl [H1]; · iexact H1
        iexact H2
      · iapply (ptsN_frac n _ _).2; isplitl [R1]; · iexact R1
        iexact R2

omit HG in
theorem bytesQ_frac {p : Perm} {q : Qp} : ∀ (bs : List Byte) (a : Addr),
    bytesQ a (.own q) p bs ⊣⊢ bytesQ a (.own q.half) p bs ∗ bytesQ a (.own q.half) p bs
  | [], _ => by
    simp only [bytesQ]; constructor
    · iintro -; isplitl []; · iempintro
      iempintro
    · iintro -; iempintro
  | b :: bs, a => by
    simp only [bytesQ]; constructor
    · iintro ⟨H, R⟩
      ihave ⟨H1, H2⟩ := ptsC_frac.1 $$ H
      ihave ⟨R1, R2⟩ := (bytesQ_frac bs _).1 $$ R
      isplitl [H1 R1]
      · isplitl [H1]; · iexact H1
        iexact R1
      · isplitl [H2]; · iexact H2
        iexact R2
    · iintro ⟨⟨H1, R1⟩, ⟨H2, R2⟩⟩
      isplitl [H1 H2]
      · iapply ptsC_frac.2; isplitl [H1]; · iexact H1
        iexact H2
      · iapply (bytesQ_frac bs _).2; isplitl [R1]; · iexact R1
        iexact R2

omit HG in
theorem objMem_frac {p : Addr} {q : Qp} {k : Kind} :
    objMem p q k ⊣⊢ objMem p q.half k ∗ objMem p q.half k := by
  cases k with
  | str cs =>
    simp only [objMem]; constructor
    · iintro ⟨H0, H1, H2⟩
      ihave ⟨H0, H0'⟩ := (ptsN_frac 4 _ _).1 $$ H0
      ihave ⟨H1, H1'⟩ := (ptsN_frac 4 _ _).1 $$ H1
      ihave ⟨H2, H2'⟩ := (bytesQ_frac _ _).1 $$ H2
      isplitl [H0 H1 H2]
      · iframe
      · iframe
    · iintro ⟨⟨H0, H1, H2⟩, ⟨H0', H1', H2'⟩⟩
      isplitl [H0 H0']; · iapply (ptsN_frac 4 _ _).2; iframe
      isplitl [H1 H1']; · iapply (ptsN_frac 4 _ _).2; iframe
      iapply (bytesQ_frac _ _).2; iframe
  | arr => exact ptsN_frac 4 _ _
  | fn => simp only [objMem]; exact ⟨sep_emp.2, sep_emp.1⟩
  | nat => simp only [objMem]; exact ⟨sep_emp.2, sep_emp.1⟩

omit HG in
theorem objMem_hpow {p : Addr} {k : Kind} : ∀ n, objMem p 1 k ⊢ objMem p (hpow n) k
  | 0 => .rfl
  | n + 1 => (objMem_hpow n).trans (objMem_frac.1.trans sep_elim_left)

/-! ### Opening the heap -/

/-- Open the heap at a live object. -/
theorem heap_open {LS : List Addr} {p : Addr} {k : Kind} :
    ⊢ heapL LS -∗ tyIs p k -∗ objBody p k ∗ (objBody p k -∗ heapL LS) := by
  unfold heapL heapEnt tyIs
  iintro ⟨%M, Hauth, Hm⟩ #Ht
  ihave %hp := ghost_map_lookup $$ Hauth Ht
  icases (BigSepM.bigSepM_lookup_acc hp).1 $$ Hm with ⟨⟨#Hro, Hmem, Hb⟩, Hcl⟩
  iframe Hb
  iintro Hb
  iexists M; iframe Hauth
  iapply Hcl; iframe; iexact Hro

omit G HG in
theorem count_cons_ne {LS : List Addr} {p q : Addr} (h : q ≠ p) : (p :: LS).count q = LS.count q := by
  simp [Ne.symm h]

/-- Borrow half of what is left of the memory of the live object `p`. -/
theorem heap_borrow {LS : List Addr} {p : Addr} {k : Kind} :
    ⊢ heapL LS -∗ tyIs p k -∗ heapL (p :: LS) ∗ objMem p (hpow (LS.count p + 1)) k := by
  unfold heapL heapEnt tyIs
  iintro ⟨%M, Hauth, Hm⟩ #Ht
  ihave %hp := ghost_map_lookup $$ Hauth Ht
  icases BigSepM.bigSepM_lookup_acc_impl hp $$ Hm with ⟨⟨#Hro, Hmem, Hb⟩, Hcl⟩
  icases objMem_frac.1 $$ Hmem with ⟨H1, H2⟩
  simp only [hpow]
  iframe H2
  iexists M; iframe Hauth
  iapply Hcl $$ [] [Hro H1 Hb]
  · imodintro; iintro %q %v %_ %hne Hq
    rw [count_cons_ne hne]; iexact Hq
  · simp only [List.count_cons_self, hpow]; iframe; iexact Hro

/-- Return a loan of the memory of the live object `p`. -/
theorem heap_return {LS : List Addr} {p : Addr} {k : Kind} :
    ⊢ heapL (p :: LS) -∗ tyIs p k -∗ objMem p (hpow (LS.count p + 1)) k -∗ heapL LS := by
  unfold heapL heapEnt tyIs
  iintro ⟨%M, Hauth, Hm⟩ #Ht H2
  ihave %hp := ghost_map_lookup $$ Hauth Ht
  icases BigSepM.bigSepM_lookup_acc_impl hp $$ Hm with ⟨⟨#Hro, H1, Hb⟩, Hcl⟩
  simp only [List.count_cons_self, hpow]
  iexists M; iframe Hauth
  iapply Hcl $$ [] [Hro H1 H2 Hb]
  · imodintro; iintro %q %v %_ %hne Hq
    rw [count_cons_ne hne]; iexact Hq
  · iframe Hro Hb
    iapply objMem_frac.2; iframe

/-- Borrow a live string, for reading it alongside other borrows. -/
theorem heap_borrow_str {LS : List Addr} {p : Addr} {cs : List Byte} :
    ⊢ heapL LS -∗ objAt p (.str cs) -∗ ∃ dq, heapL (p :: LS) ∗ ptsN p dq rwPerm 4 0 ∗
      ptsN (p + 4#64) dq rwPerm 4 (BitVec.ofNat 32 cs.length) ∗ bytesQ (p + 8#64) dq rwPerm (cs ++ [0]) ∗
      (ptsN p dq rwPerm 4 0 -∗ ptsN (p + 4#64) dq rwPerm 4 (BitVec.ofNat 32 cs.length) -∗
        bytesQ (p + 8#64) dq rwPerm (cs ++ [0]) -∗ heapL (p :: LS) -∗ heapL LS) := by
  iintro HH Ho
  unfold objAt
  icases Ho with ⟨-, #Hty, -⟩
  icases heap_borrow $$ HH Hty with ⟨HH, Hm⟩
  simp only [objMem]
  icases Hm with ⟨H0, H1, H2⟩
  iexists .own (hpow (LS.count p + 1))
  iframe HH H0 H1 H2
  iintro H0 H1 H2 HH
  iapply heap_return $$ HH Hty
  simp only [objMem]; iframe

/-- Owning the cells at `p` shows no object lives at `p`. -/
theorem heap_fresh {LS : List Addr} {M : MemF Kind} {p : Addr} {pm : Perm} {n : Nat}
    {w : BitVec (8 * (n + 1))} :
    ⊢ ([∗map] q ↦ k ∈ M, heapEnt LS q k) -∗ ptsN p (.own 1) pm (n + 1) w -∗
      ⌜get? M p = none⌝ ∗ ([∗map] q ↦ k ∈ M, heapEnt LS q k) ∗ ptsN p (.own 1) pm (n + 1) w := by
  iintro Hm Hc
  cases hp : get? M p with
  | none => iframe; ipureintro; rfl
  | some k =>
    unfold heapEnt
    icases (BigSepM.bigSepM_lookup_acc hp).1 $$ Hm with ⟨⟨Hro, Hmem, -⟩, -⟩
    simp only [ptsN, ptsC]
    icases Hc with ⟨Hc, -⟩
    cases k <;> simp only [objRo, objMem, ptsN, ptsC]
    · icases Hmem with ⟨⟨H0, -⟩, -⟩
      ihave %hne := ghost_map_elem_ne $$ Hc H0
      exact absurd rfl hne
    · icases Hmem with ⟨H0, -⟩
      ihave %hne := ghost_map_elem_ne $$ Hc H0
      exact absurd rfl hne
    all_goals
      icases Hro with ⟨⟨H0, -⟩, -⟩
      ihave %hne := ghost_map_elem_ne $$ Hc H0
      exact absurd rfl hne

omit HG in
/-- A fresh object's fields: a function's or native's become read-only. -/
theorem objRest_init {p : Addr} {k : Kind} :
    ⊢ ptsN p (.own 1) rwPerm 4 k.code -∗ objRest p k ==∗ objRo p k ∗ objMem p 1 k := by
  iintro Ht Hr
  cases k with
  | str cs =>
    simp only [objRo, objMem, objRest, Kind.code]
    icases Hr with ⟨%hl, H1, H2⟩
    imodintro; isplitr; · ipureintro; exact hl
    iframe
  | arr =>
    simp only [objRo, objMem, Kind.code]; imodintro
    isplitl []; · iempintro
    iexact Ht
  | fn fi =>
    simp only [objRo, objMem]
    imod ptsN_persist 4 p (.own 1) _ $$ Ht with #Ht
    imodintro; iframe; iexact Ht
  | nat =>
    simp only [objRo, objMem]
    imod ptsN_persist 4 p (.own 1) _ $$ Ht with #Ht
    imodintro; iframe; iexact Ht

/-- Allocate an object from its type word, the rest of its fields (`objRest`) and its mutable
part.  A function's or native's fields become read-only. -/
theorem heap_alloc {LS : List Addr} {p : Addr} {k : Kind}
    (hp : p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat < 2 ^ 38) :
    ⊢ heapL LS -∗ ptsN p (.own 1) rwPerm 4 k.code -∗ objRest p k -∗ objBody p k ==∗
      heapL LS ∗ objAt p k := by
  unfold heapL
  iintro ⟨%M, Hauth, Hm⟩ Ht Hr Hb
  icases heap_fresh (n := 3) $$ Hm Ht with ⟨%hf, Hm, Ht⟩
  imod ghost_map_insert_persist p k hf $$ Hauth with ⟨Hauth, #Hty⟩
  imod objRest_init $$ Ht Hr with ⟨#Hro, Hmem⟩
  imodintro
  isplitl [Hauth Hm Hb Hmem]
  · iexists _; iframe Hauth
    iapply (BigSepM.bigSepM_insert hf).2
    iframe Hm
    unfold heapEnt; iframe Hro Hb
    iapply objMem_hpow; iexact Hmem
  · unfold objAt tyIs
    isplitl []; · ipureintro; exact hp
    iframe Hty Hro

/-- The readable memory of an object, with fraction `dq`: its type word, and a string's length
and bytes. -/
def objView (p : Addr) (dq : DFrac) : Kind → IP
  | .str cs => iprop(ptsN p dq rwPerm 4 0 ∗
      ptsN (p + 4#64) dq rwPerm 4 (BitVec.ofNat 32 cs.length) ∗
      bytesQ (p + 8#64) dq rwPerm (cs ++ [0]))
  | k => iprop(ptsN p dq rwPerm 4 k.code)

/-- View a live object: borrow its memory if it is collectible. -/
theorem heap_view {LS : List Addr} {p : Addr} {k : Kind} :
    ⊢ heapL LS -∗ objAt p k -∗ ∃ dq, objView p dq k ∗ (objView p dq k -∗ heapL LS) := by
  iintro HH #Ho
  unfold objAt
  icases Ho with ⟨-, #Ht, #Hro⟩
  cases k with
  | str cs =>
    icases heap_borrow $$ HH Ht with ⟨HH, Hm⟩
    iexists .own (hpow (LS.count p + 1))
    simp only [objView, objMem]
    try simp only [Kind.code]
    iframe Hm
    iintro Hm
    iapply heap_return $$ HH Ht [Hm]
    simp only [objMem]; iexact Hm
  | arr =>
    icases heap_borrow $$ HH Ht with ⟨HH, Hm⟩
    iexists .own (hpow (LS.count p + 1))
    simp only [objView, objMem]
    try simp only [Kind.code]
    iframe Hm
    iintro Hm
    iapply heap_return $$ HH Ht [Hm]
    simp only [objMem]; iexact Hm
  | fn fi =>
    simp only [objRo]
    icases Hro with ⟨#Hw, -⟩
    iexists .discard; simp only [objView]; isplitl []; · iexact Hw
    iintro -; iexact HH
  | nat =>
    simp only [objRo]
    icases Hro with ⟨#Hw, -⟩
    iexists .discard; simp only [objView]; isplitl []; · iexact Hw
    iintro -; iexact HH

/-- The type word of a view. -/
theorem objView_ty {p : Addr} {dq : DFrac} {k : Kind} :
    objView p dq k ⊢ ptsN p dq rwPerm 4 k.code ∗ (ptsN p dq rwPerm 4 k.code -∗ objView p dq k) := by
  cases k with
  | str cs =>
    simp only [objView, Kind.code]
    iintro ⟨H0, H1, H2⟩
    iframe H0
    iintro H0; iframe
  | _ => simp only [objView]; iintro H; iframe H; iintro H; iexact H

/-- Read access to the type word of a live object. -/
theorem heap_ty {LS : List Addr} {p : Addr} {k : Kind} :
    ⊢ heapL LS -∗ objAt p k -∗ ∃ dq, ptsN p dq rwPerm 4 k.code ∗ (ptsN p dq rwPerm 4 k.code -∗ heapL LS) := by
  iintro HH #Ho
  icases heap_view $$ HH Ho with ⟨%dq, Hv, Hcl⟩
  icases objView_ty $$ Hv with ⟨Ht, Hv⟩
  iexists dq; iframe Ht
  iintro Ht
  iapply Hcl; iapply Hv $$ Ht

/-- Read access to a live string. -/
theorem heap_str {LS : List Addr} {p : Addr} {cs : List Byte} :
    ⊢ heapL LS -∗ objAt p (.str cs) -∗ ∃ dq, ptsN p dq rwPerm 4 0 ∗
      ptsN (p + 4#64) dq rwPerm 4 (BitVec.ofNat 32 cs.length) ∗ bytesQ (p + 8#64) dq rwPerm (cs ++ [0]) ∗
      (ptsN p dq rwPerm 4 0 -∗ ptsN (p + 4#64) dq rwPerm 4 (BitVec.ofNat 32 cs.length) -∗
        bytesQ (p + 8#64) dq rwPerm (cs ++ [0]) -∗ heapL LS) := by
  iintro HH #Ho
  icases heap_view $$ HH Ho with ⟨%dq, Hv, Hcl⟩
  simp only [objView]
  icases Hv with ⟨H0, H1, H2⟩
  iexists dq; iframe H0; iframe H1; iframe H2
  iintro H0 H1 H2
  iapply Hcl; iframe

theorem objAt_str_len {p : Addr} {cs : List Byte} : objAt p (.str cs) ⊢ ⌜cs.length ≤ maxStrLen⌝ := by
  unfold objAt objRo; iintro ⟨-, -, %h⟩; ipureintro; exact h

theorem objAt_pure {p : Addr} {k : Kind} :
    objAt p k ⊢ ⌜p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat < 2 ^ 38⌝ := by
  unfold objAt; iintro ⟨%h, -⟩; ipureintro; exact h

/-! ## The runtime's context and world -/

/-- The read-only data after `.text`, starting at `&_etext`. -/
def roImg (pm : Perm) : IP := bytesQ &_etext#64 .discard pm postText

omit G HG in
theorem postText_length : postText.length = 18576 := by decide +kernel

omit HG in
/-- A NUL-terminated string at offset `j` of the read-only data. -/
theorem roImg_str {pm : Perm} (j : Nat) (s : List Byte)
    (h : (postText.drop j).take (s.length + 1) = s ++ [0]) (hj : j ≤ 18576) :
    roImg pm ⊢ bytesQ (&_etext#64 + BitVec.ofNat 64 j) .discard pm (s ++ [0]) := by
  unfold roImg
  refine (bytesQ_split postText j _).1.trans (sep_elim_right.trans ?_)
  rw [postText_length, Nat.min_eq_left hj]
  refine (bytesQ_split _ (s.length + 1) _).1.trans (sep_elim_left.trans ?_)
  rw [h]

/-- The runtime's `.sdata` `double` constants (`+∞`, `-∞`, NaN, `1.0`, `2^31`, `2^32`, …). -/
def numRo : IP :=
  iprop(roWord &sdata+0x20#64 ∗ roWord &sdata+0x28#64 ∗ roWord &sdata+0x30#64 ∗ roWord &sdata+0x38#64 ∗
    roWord &sdata+0x10#64 ∗ roWord &sdata+0x18#64 ∗ roWord &sdata+0x40#64 ∗ roWord &sdata+0x48#64 ∗
    roWord &sdata+0x50#64 ∗ roWord &sdata+0x58#64)

instance : Persistent numRo := by unfold numRo; infer_instance

theorem numRo_at (a : Addr) (h : a = &sdata+0x20#64 ∨ a = &sdata+0x28#64 ∨ a = &sdata+0x30#64 ∨
    a = &sdata+0x38#64 ∨ a = &sdata+0x10#64 ∨ a = &sdata+0x18#64 ∨ a = &sdata+0x40#64 ∨
    a = &sdata+0x48#64 ∨ a = &sdata+0x50#64 ∨ a = &sdata+0x58#64) :
    numRo ⊢ ∃ w : BitVec (8 * 8), ptsN a .discard rwPerm 8 w := by
  unfold numRo roWord
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · iintro ⟨H, -⟩; iexact H
  · iintro ⟨-, H, -⟩; iexact H
  · iintro ⟨-, -, H, -⟩; iexact H
  · iintro ⟨-, -, -, H, -⟩; iexact H
  · iintro ⟨-, -, -, -, H, -⟩; iexact H
  · iintro ⟨-, -, -, -, -, H, -⟩; iexact H
  · iintro ⟨-, -, -, -, -, -, H, -⟩; iexact H
  · iintro ⟨-, -, -, -, -, -, -, H, -⟩; iexact H
  · iintro ⟨-, -, -, -, -, -, -, -, H, -⟩; iexact H
  · iintro ⟨-, -, -, -, -, -, -, -, -, H⟩; iexact H

/-- The persistent context of the runtime: its code and read-only data. -/
def rtCtx (pm : Perm) : IP :=
  iprop(⌜pm.r = true⌝ ∗ textCode ∗ fmtRo pm ∗ rtRo pm ∗ (mkRo rwPerm ∗ numRo) ∗ roImg pm)

instance {pm} : Persistent (rtCtx pm) := by unfold rtCtx roImg; infer_instance

theorem rtCtx_num {pm : Perm} : rtCtx pm ⊢ numRo := by
  unfold rtCtx; iintro ⟨-, -, -, -, ⟨-, H⟩, -⟩; iexact H

/-- `strtod`'s static scratch: `dig`, `num` and `den`. -/
abbrev sdWorld : IP := iprop(anyBytes sdDig 801 ∗ bnAt sdNum ∗ bnAt sdDen)

/-- The runtime's mutable world: the kernel, the standard streams, `errno`,
the allocator, the heap and `printf`'s and `strtod`'s scratch buffers. -/
def rtWorld : IP := iprop(∃ os, osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗ heapInv ∗
  bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld)

/-- The runtime's world with the loans `LS` outstanding: allocation is still possible. -/
def rtWorldL (LS : List Addr) : IP := iprop(∃ os, osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗
  heapL LS ∗ bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld)

/-- View a live object in the runtime's world. -/
theorem rtWorld_view {p : Addr} {k : Kind} :
    ⊢ rtWorld -∗ objAt p k -∗ ∃ dq, objView p dq k ∗ (objView p dq k -∗ rtWorld) := by
  iintro HW #Ho
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, HR⟩
  icases heap_view $$ HH Ho with ⟨%dq, Hv, Hcl⟩
  iexists dq; iframe Hv
  iintro Hv
  iexists os; iframe
  iapply Hcl $$ Hv

/-- Read access to the type word of a live object in the runtime's world. -/
theorem rtWorld_ty {p : Addr} {k : Kind} :
    ⊢ rtWorld -∗ objAt p k -∗ ∃ dq, ptsN p dq rwPerm 4 k.code ∗ (ptsN p dq rwPerm 4 k.code -∗ rtWorld) := by
  iintro HW #Ho
  icases rtWorld_view $$ HW Ho with ⟨%dq, Hv, Hcl⟩
  icases objView_ty $$ Hv with ⟨Ht, Hv⟩
  iexists dq; iframe Ht
  iintro Ht
  iapply Hcl; iapply Hv $$ Ht

/-- Read access to a live string in the runtime's world. -/
theorem rtWorld_str {p : Addr} {cs : List Byte} :
    ⊢ rtWorld -∗ objAt p (.str cs) -∗ ∃ dq, ptsN p dq rwPerm 4 0 ∗
      ptsN (p + 4#64) dq rwPerm 4 (BitVec.ofNat 32 cs.length) ∗ bytesQ (p + 8#64) dq rwPerm (cs ++ [0]) ∗
      (ptsN p dq rwPerm 4 0 -∗ ptsN (p + 4#64) dq rwPerm 4 (BitVec.ofNat 32 cs.length) -∗
        bytesQ (p + 8#64) dq rwPerm (cs ++ [0]) -∗ rtWorld) := by
  iintro HW #Ho
  icases rtWorld_view $$ HW Ho with ⟨%dq, Hv, Hcl⟩
  simp only [objView]
  icases Hv with ⟨H0, H1, H2⟩
  iexists dq; iframe H0; iframe H1; iframe H2
  iintro H0 H1 H2
  iapply Hcl; iframe

/-- The heap in the runtime's world. -/
theorem rtWorld_heap : rtWorld ⊢ heapInv ∗ (heapInv -∗ rtWorld) := by
  unfold rtWorld
  iintro ⟨%os, Hos, HS, He, HA, HH, HR⟩
  iframe HH
  iintro HH; iexists os; iframe

/-- Borrow a live string out of the runtime's world, keeping the rest of the world usable. -/
theorem rtWorld_borrow_str {p : Addr} {cs : List Byte} :
    ⊢ rtWorld -∗ objAt p (.str cs) -∗ ∃ dq, rtWorldL [p] ∗ ptsN p dq rwPerm 4 0 ∗
      ptsN (p + 4#64) dq rwPerm 4 (BitVec.ofNat 32 cs.length) ∗ bytesQ (p + 8#64) dq rwPerm (cs ++ [0]) ∗
      (ptsN p dq rwPerm 4 0 -∗ ptsN (p + 4#64) dq rwPerm 4 (BitVec.ofNat 32 cs.length) -∗
        bytesQ (p + 8#64) dq rwPerm (cs ++ [0]) -∗ rtWorldL [p] -∗ rtWorld) := by
  iintro HW #Ho
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, HR⟩
  icases heap_borrow_str (LS := []) $$ HH Ho with ⟨%dq, HH, H0, H1, H2, Hret⟩
  iexists dq; iframe H0 H1 H2
  isplitl [Hos HS He HA HH HR]
  · unfold rtWorldL; iexists os; iframe
  iintro H0 H1 H2 HW
  unfold rtWorldL
  icases HW with ⟨%os', Hos, HS, He, HA, HH, HR⟩
  ihave HH := Hret $$ H0 H1 H2 HH
  iexists os'; iframe

/-- `free(p)` in the runtime's world. -/
theorem free_rt {x f : Nat → BitVec 64} {Φ : Byte → IP} (hx0 : x 0 = 0) :
    ⊢ textCode -∗ rtWorld -∗ freeable (x 10) -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ rtWorld -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&free#64, x, f⟩) {{ Φ }} := by
  iintro #Hc HW Hb K
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HW⟩
  iapply free_any hx0 $$ Hc HA Hb
  iintro %x' %hc HA
  iapply K $$ %x' %hc
  iexists os; iframe Hos HS He HA HW

theorem objAt_valOk {p : Addr} {k : Kind} : objAt p k ⊢ valOk (objTag ||| p) := by
  iintro #H
  unfold objAt
  icases H with ⟨%hp, #Ht, #Hr⟩
  unfold valOk
  iright; iright; iexists k
  have hp' : p < 274877906944#64 := by bv_omega
  rw [show (objTag ||| p) &&& ptrMask = p by simp only [objTag, ptrMask]; bv_decide]
  isplitr
  · ipureintro; simp only [objTag]; bv_decide
  · unfold objAt
    isplitr; · ipureintro; exact hp
    isplitl []; · iexact Ht
    iexact Hr

/-! ## Strings -/

/-- "RangeError: Invalid string length" -/
def strLenMsg : List Byte := "RangeError: Invalid string length".toList.map fun ch => BitVec.ofNat 8 ch.toNat

/-- The continuation of `str_new`. -/
abbrev strK (x f : Nat → BitVec 64) (dq : DFrac) (ps : Perm) (bs : List Byte) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ objAt (x' 10) (.str bs) -∗ bytesQ (x 10) dq ps bs -∗
    slots (x 2 - 1392) 174 -∗ rtWorld -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

/-- The continuation of `str_new` with the loans `LS` outstanding. -/
abbrev strKL (LS : List Addr) (x f : Nat → BitVec 64) (dq : DFrac) (ps : Perm) (bs : List Byte)
    (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ objAt (x' 10) (.str bs) -∗ bytesQ (x 10) dq ps bs -∗
    slots (x 2 - 1392) 174 -∗ rtWorldL LS -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

omit HG in
/-- A fresh zeroed string block: type, length, characters and NUL. -/
theorem str_blk {p : Addr} {L : Nat} :
    bytesAt p rwPerm (List.replicate (L + 9) 0) ⊢
      ptsN p (.own 1) rwPerm 4 0 ∗ ptsN (p + 4#64) (.own 1) rwPerm 4 0 ∗
      bytesAt (p + 8#64) rwPerm (List.replicate L 0) ∗
      ptsN (p + 8#64 + BitVec.ofNat 64 L) (.own 1) rwPerm 1 0 := by
  have hr : List.replicate (L + 9) (0 : Byte) =
      bytesOf 4 0 ++ (bytesOf 4 0 ++ (List.replicate L 0 ++ bytesOf 1 0)) := by
    simp only [bytesOf]
    rw [show L + 9 = 8 + (L + 1) by omega, ← List.replicate_append_replicate,
      ← List.replicate_append_replicate (n := L)]
    rfl
  rw [hr]
  refine (bytesQ_append _ _ _).1.trans (sep_mono ?_ ?_)
  · rw [ptsN_eq_bytes]
  refine (bytesQ_append _ _ _).1.trans (sep_mono ?_ ?_)
  · rw [ptsN_eq_bytes]; simp [bytesOf_length]
  refine (bytesQ_append _ _ _).1.trans (sep_mono ?_ ?_)
  · simp [bytesOf_length]; rw [show p + 4#64 + 4#64 = p + 8#64 by bv_omega]
  · rw [ptsN_eq_bytes]; simp [bytesOf_length]
    rw [show p + 4#64 + 4#64 = p + 8#64 by bv_omega]

set_option maxHeartbeats 4000000 in
/-- `str_new(s, len)` (`40008248`), with the loans `LS` outstanding. -/
theorem str_new_specL {LS : List Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm ps : Perm} {dq : DFrac}
    {bs : List Byte}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1392 ≤ (x 2).toNat)
    (hps : ps.r = true) (hlen : bs.length = (x 11).toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (x 2 - 1392) 174 -∗ rtWorldL LS -∗ bytesQ (x 10) dq ps bs -∗
      strKL LS x f dq ps bs Φ -∗ WP (AExpr.run ⟨&str_new#64, x, f⟩) {{ Φ }} := by
  unfold rtCtx rtWorldL
  iintro #⟨%hpm, Hc, HF, HR, -, HI⟩ #HΦ Hs ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ Hb K
  ihave ⟨Hs, Hf⟩ := (slots_split (a := x 2 - 1392) (b := x 2 - 32) 170 4 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, H1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, H2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ Hf
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hbig
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    ihave HM := roImg_str (pm := pm) 2820 strLenMsg (by decide +kernel) (by decide) $$ HI
    iapply js_error_lit (fs := strLenMsg) (by sl_simp; try exact hx0) (by sl_simp; try exact hgp)
      (by sl_simp; bv_omega) (by sl_simp; bv_omega) hpm hpm (by decide) (by decide) (by decide)
      $$ Hc HF HR [Hs] Hos HS [HM] Hbn Hd HΦ
    · sl_simp; iapply slots_mv (by bv_omega) $$ Hs
    · sl_simp; iexact HM
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    ihave ⟨Hs, H6⟩ := (slots_split (a := x 2 - 1392) (b := x 2 - 80) 164 6 (by bv_omega)).1 $$ Hs
    iapply malloc_spec _ f os (by sl_simp; try exact hx0) (by sl_simp; try exact hgp)
      (by sl_simp; bv_omega) $$ Hc Hos He HA [H6]
    · sl_simp; iapply slots_mv (by bv_omega) $$ H6
    iintro %x' %hc Hm HA H6 Hos He
    have h2 : x' 2 = x 2 - 32 := by rw [hc 2 (by decide)]; sl_simp; bv_omega
    have h0 : x' 0 = 0 := by rw [hc 0 (by decide)]; sl_simp; try exact hx0
    have h3 : x' 3 = gpAddr := by rw [hc 3 (by decide)]; sl_simp; try exact hgp
    sl_simp
    sl_step Hc
    sl_step Hc
    sl_cases hz
    · ihave Hs := (slots_split (a := x 2 - 1392) (b := x 2 - 80) 164 6 (by bv_omega)).2 $$ [Hs H6]
      · iframe Hs; iapply slots_mv (by bv_omega) $$ H6
      ihave ⟨-, Hs⟩ := (slots_split (a := x 2 - 1392) (b := x 2 - 160) 154 16 (by bv_omega)).1 $$ Hs
      iapply oom_exit (Φ := Φ) _ (by sl_simp; try exact h0) (by sl_simp; try exact h3)
        (by sl_simp; rw [h2]; bv_omega) hpm (.inr (.inl rfl)) $$ Hc HR [Hs] Hos HS HΦ
      sl_simp; iapply slots_mv (by bv_omega) $$ Hs
    icases Hm with (%hm | Hm)
    · exact absurd hm hz
    have hL : (x 11 + 9#64).toNat = (x 11).toNat + 9 := by bv_omega
    rw [hL]
    unfold mblock
    icases Hm with ⟨%hmb, -, -, Hm⟩
    ihave ⟨Ht, Hl, Hm, Hn⟩ := str_blk $$ Hm
    have h10 : (updX x' 8 (x' 10)) 10 = x' 10 := by sl_simp
    have h8 : (updX x' 8 (x' 10)) 8 = x' 10 := by sl_simp
    sl_step Hc
    sl_step Hc
    sl_step Hc
    have h9 : x' 9 = x 11 := by rw [hc 9 (by decide)]; sl_simp
    have h18 : x' 18 = x 10 := by rw [hc 18 (by decide)]; sl_simp
    have h8' : x' 8 = x 8 := by rw [hc 8 (by decide)]; sl_simp
    have h1' : x' 1 = 1073775224#64 := by rw [hc 1 (by decide)]; sl_simp
    sl_step Hc
    sl_step Hc
    sl_step Hc
    ihave Hn := ptsN_mv (b := x' 10 + x' 9 + 8#64) (by rw [h9]; bv_omega) $$ Hn
    sl_step Hc
    sl_step Hc
    sl_regs y hy
    have M := memcpy_spec y f dq ps rwPerm hps rfl rfl bs (List.replicate (x 11).toNat 0)
      (by simp [hlen]) (by rw [hlen]; exact (x 11).isLt)
      (by subst hy; sl_simp; rw [h9, hlen]; simp) (by subst hy; sl_simp <;> exact h0) Φ
    subst hy
    simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot] at M
    ihave Hb := (show bytesQ (x 10) dq ps bs ⊢ bytesQ (x' 18) dq ps bs from h18 ▸ .rfl) $$ Hb
    iapply M $$ Hc Hb Hm
    iintro Hb Hm %x'' %hcl'
    rw [clobbers_eq hcl' (by decide)]
    simp only [List.foldl]
    sl_simp
    sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
    sl_step Hc; sl_step Hc; sl_step Hc
    sl_regs z hz
    have hcz : Clobbers x z callerSaved := by
      intro j hj
      by_cases h2j : j = 2
      · subst h2j hz; simp [updX, h2]; try bv_omega
      have hj' := hc j hj
      subst hz
      unfold callerSaved at hj
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
      simp only [updX] at hj' ⊢
      by_cases a1 : j = 18 <;> by_cases a2 : j = 9 <;> by_cases a3 : j = 8 <;>
        by_cases a4 : j = 1 <;> simp [*] at hj' ⊢ <;> omega
    have hz10 : z 10 = x' 10 := by subst hz; sl_simp
    have hz2 : z 2 = x 2 := by subst hz; sl_simp; rw [h2]; bv_omega
    ihave Hb := (show bytesQ (x' 18) dq ps bs ⊢ bytesQ (x 10) dq ps bs from h18 ▸ .rfl) $$ Hb
    ihave Hn := (show ptsN (x' 10 + x' 9 + 8#64) (.own 1) rwPerm 1 0#8 ⊢
        bytesQ (x' 10 + 8#64 + BitVec.ofNat 64 bs.length) (.own 1) rwPerm [0] from by
      rw [ptsN_eq_bytes, h9, hlen, show x' 10 + x 11 + 8#64 = x' 10 + 8#64 + BitVec.ofNat 64 (x 11).toNat by
        simp; bv_omega]; exact .rfl) $$ Hn
    ihave Hm := (bytesQ_append bs [0] _).2 $$ [Hm Hn]
    · iframe
    iapply wp_ptsN_user (n := 3) $$ Ht
    iintro %hu Ht
    have hp : (x' 10).toNat % 16 = 0 ∧ 16 ≤ (x' 10).toNat ∧ (x' 10).toNat < 2 ^ 38 := by
      refine ⟨hmb.1, hmb.2.1, ?_⟩
      simpa [UserAddr, Sys.userTop] using hu.1
    ihave Ht := (show ptsN (x' 10) (.own 1) rwPerm (3+1) 0#32 ⊢
      ptsN (x' 10) (.own 1) rwPerm 4 (Kind.str bs).code from .rfl) $$ Ht
    imod heap_alloc (k := .str bs) hp $$ HH Ht [Hl Hm] [] with ⟨HH, #Ho⟩
    · simp only [objRest]
      isplitr
      · ipureintro; simp only [maxStrLen]; bv_omega
      isplitl [Hl]
      · rw [h9, show BitVec.extractLsb' 0 32 (x 11) = BitVec.ofNat 32 bs.length by
          rw [hlen]; apply BitVec.eq_of_toNat_eq; simp]
        iexact Hl
      · iexact Hm
    · simp only [objBody]; iempintro
    rw [← hz10] at hp
    ihave Hs := (slots_split (a := x 2 - 1392) (b := x 2 + 18446744073709551584#64 - 48) 164 6
      (by bv_omega)).2 $$ [Hs H6]
    · iframe
    ihave Ho2 := (show objAt (x' 10) (.str bs) ⊢ objAt (z 10) (.str bs) from hz10 ▸ .rfl) $$ Ho
    iapply K $$ %z %hcz Ho2 Hb [Hs H0 H1 H2 H3] [Hos HS He HA HH Hbn Hd Hsd]
    · iapply (slots_split (a := x 2 - 1392) (b := x 2 - 32) 170 4 (by bv_omega)).2
      isplitl [Hs]; · iexact Hs
      iapply slots_succ.2; isplitl [H0]; · iexists _; iexact H0
      iapply slots_succ.2; isplitl [H1]; · iexists _; iexact H1
      iapply slots_succ.2; isplitl [H2]; · iexists _; iexact H2
      iapply slots_succ.2; isplitl [H3]; · iexists _; iexact H3
      simp only [slots]; iempintro
    · unfold rtWorldL; iexists os; iframe

/-- `str_new(s, len)` (`40008248`): a new string object holding the `len` bytes at `s`. -/
theorem str_new_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm ps : Perm} {dq : DFrac} {bs : List Byte}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1392 ≤ (x 2).toNat)
    (hps : ps.r = true) (hlen : bs.length = (x 11).toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (x 2 - 1392) 174 -∗ rtWorld -∗ bytesQ (x 10) dq ps bs -∗
      strK x f dq ps bs Φ -∗ WP (AExpr.run ⟨&str_new#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ Hs HW Hb K
  iapply str_new_specL (LS := []) hx0 hgp hsp hsl hps hlen $$ HC HΦ Hs [HW] Hb
  · iapply (show rtWorld ⊢ rtWorldL [] from .rfl) $$ HW
  iintro %x' %hc Ho Hb Hs HW
  iapply K $$ %x' %hc Ho Hb Hs [HW]
  iapply (show rtWorldL [] ⊢ rtWorld from .rfl) $$ HW


/-- The continuation of `str_value`. -/
abbrev strVK (x f : Nat → BitVec 64) (dq : DFrac) (ps : Perm) (bs : List Byte) (Φ : Byte → IP) : IP :=
  iprop(∀ x' p, ⌜Clobbers x x' callerSaved⌝ -∗ ⌜x' 10 = objTag ||| p⌝ -∗ objAt p (.str bs) -∗
    bytesQ (x 10) dq ps bs -∗ slots (x 2 - 1392) 174 -∗ rtWorld -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

set_option maxHeartbeats 4000000 in
/-- `str_value(s, len)` (`40008420`): `str_new` tagged as a value. -/
theorem str_value_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm ps : Perm} {dq : DFrac} {bs : List Byte}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1392 ≤ (x 2).toNat)
    (hps : ps.r = true) (hlen : bs.length = (x 11).toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (x 2 - 1392) 174 -∗ rtWorld -∗ bytesQ (x 10) dq ps bs -∗
      strVK x f dq ps bs Φ -∗ WP (AExpr.run ⟨&str_value#64, x, f⟩) {{ Φ }} := by
  unfold rtCtx rtWorld
  iintro #⟨%hpm, Hc, HF, HR, -, HI⟩ #HΦ Hs ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ Hb K
  ihave ⟨Hs, Hf⟩ := (slots_split (a := x 2 - 1392) (b := x 2 - 32) 170 4 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, H1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, H2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ Hf
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hbig
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    ihave HM := roImg_str (pm := pm) 2820 strLenMsg (by decide +kernel) (by decide) $$ HI
    iapply js_error_lit (fs := strLenMsg) (by sl_simp; try exact hx0) (by sl_simp; try exact hgp)
      (by sl_simp; bv_omega) (by sl_simp; bv_omega) hpm hpm (by decide) (by decide) (by decide)
      $$ Hc HF HR [Hs] Hos HS [HM] Hbn Hd HΦ
    · sl_simp; iapply slots_mv (by bv_omega) $$ Hs
    · sl_simp; iexact HM
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    ihave ⟨Hs, H6⟩ := (slots_split (a := x 2 - 1392) (b := x 2 - 80) 164 6 (by bv_omega)).1 $$ Hs
    iapply malloc_spec _ f os (by sl_simp; try exact hx0) (by sl_simp; try exact hgp)
      (by sl_simp; bv_omega) $$ Hc Hos He HA [H6]
    · sl_simp; iapply slots_mv (by bv_omega) $$ H6
    iintro %x' %hc Hm HA H6 Hos He
    have h2 : x' 2 = x 2 - 32 := by rw [hc 2 (by decide)]; sl_simp; bv_omega
    have h0 : x' 0 = 0 := by rw [hc 0 (by decide)]; sl_simp; try exact hx0
    have h3 : x' 3 = gpAddr := by rw [hc 3 (by decide)]; sl_simp; try exact hgp
    sl_simp
    sl_step Hc
    sl_step Hc
    sl_cases hz
    · ihave Hs := (slots_split (a := x 2 - 1392) (b := x 2 - 80) 164 6 (by bv_omega)).2 $$ [Hs H6]
      · iframe Hs; iapply slots_mv (by bv_omega) $$ H6
      ihave ⟨-, Hs⟩ := (slots_split (a := x 2 - 1392) (b := x 2 - 160) 154 16 (by bv_omega)).1 $$ Hs
      iapply oom_exit (Φ := Φ) _ (by sl_simp; try exact h0) (by sl_simp; try exact h3)
        (by sl_simp; rw [h2]; bv_omega) hpm (.inr (.inr (.inl rfl))) $$ Hc HR [Hs] Hos HS HΦ
      sl_simp; iapply slots_mv (by bv_omega) $$ Hs
    icases Hm with (%hm | Hm)
    · exact absurd hm hz
    have hL : (x 11 + 9#64).toNat = (x 11).toNat + 9 := by bv_omega
    rw [hL]
    unfold mblock
    icases Hm with ⟨%hmb, -, -, Hm⟩
    ihave ⟨Ht, Hl, Hm, Hn⟩ := str_blk $$ Hm
    have h10 : (updX x' 8 (x' 10)) 10 = x' 10 := by sl_simp
    have h8 : (updX x' 8 (x' 10)) 8 = x' 10 := by sl_simp
    sl_step Hc
    sl_step Hc
    sl_step Hc
    have h9 : x' 9 = x 11 := by rw [hc 9 (by decide)]; sl_simp
    have h18 : x' 18 = x 10 := by rw [hc 18 (by decide)]; sl_simp
    have h8' : x' 8 = x 8 := by rw [hc 8 (by decide)]; sl_simp
    have h1' : x' 1 = 1073775696#64 := by rw [hc 1 (by decide)]; sl_simp
    sl_step Hc
    sl_step Hc
    sl_step Hc
    ihave Hn := ptsN_mv (b := x' 10 + x' 9 + 8#64) (by rw [h9]; bv_omega) $$ Hn
    sl_step Hc
    sl_step Hc
    sl_regs y hy
    have M := memcpy_spec y f dq ps rwPerm hps rfl rfl bs (List.replicate (x 11).toNat 0)
      (by simp [hlen]) (by rw [hlen]; exact (x 11).isLt)
      (by subst hy; sl_simp; rw [h9, hlen]; simp) (by subst hy; sl_simp <;> exact h0) Φ
    subst hy
    simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot] at M
    ihave Hb := (show bytesQ (x 10) dq ps bs ⊢ bytesQ (x' 18) dq ps bs from h18 ▸ .rfl) $$ Hb
    iapply M $$ Hc Hb Hm
    iintro Hb Hm %x'' %hcl'
    rw [clobbers_eq hcl' (by decide)]
    simp only [List.foldl]
    sl_simp
    sl_step Hc; sl_step Hc
    sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
    sl_step Hc; sl_step Hc; sl_step Hc
    sl_regs z hz
    have hcz : Clobbers x z callerSaved := by
      intro j hj
      by_cases h2j : j = 2
      · subst h2j hz; simp [updX, h2]; try bv_omega
      have hj' := hc j hj
      subst hz
      unfold callerSaved at hj
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
      simp only [updX] at hj' ⊢
      by_cases a1 : j = 18 <;> by_cases a2 : j = 9 <;> by_cases a3 : j = 8 <;>
        by_cases a4 : j = 1 <;> simp [*] at hj' ⊢ <;> omega
    have hz10 : z 10 = objTag ||| x' 10 := by subst hz; sl_simp; simp only [objTag]; bv_decide
    have hz2 : z 2 = x 2 := by subst hz; sl_simp; rw [h2]; bv_omega
    ihave Hb := (show bytesQ (x' 18) dq ps bs ⊢ bytesQ (x 10) dq ps bs from h18 ▸ .rfl) $$ Hb
    ihave Hn := (show ptsN (x' 10 + x' 9 + 8#64) (.own 1) rwPerm 1 0#8 ⊢
        bytesQ (x' 10 + 8#64 + BitVec.ofNat 64 bs.length) (.own 1) rwPerm [0] from by
      rw [ptsN_eq_bytes, h9, hlen, show x' 10 + x 11 + 8#64 = x' 10 + 8#64 + BitVec.ofNat 64 (x 11).toNat by
        simp; bv_omega]; exact .rfl) $$ Hn
    ihave Hm := (bytesQ_append bs [0] _).2 $$ [Hm Hn]
    · iframe
    iapply wp_ptsN_user (n := 3) $$ Ht
    iintro %hu Ht
    have hp : (x' 10).toNat % 16 = 0 ∧ 16 ≤ (x' 10).toNat ∧ (x' 10).toNat < 2 ^ 38 := by
      refine ⟨hmb.1, hmb.2.1, ?_⟩
      simpa [UserAddr, Sys.userTop] using hu.1
    ihave Ht := (show ptsN (x' 10) (.own 1) rwPerm (3+1) 0#32 ⊢
      ptsN (x' 10) (.own 1) rwPerm 4 (Kind.str bs).code from .rfl) $$ Ht
    imod heap_alloc (k := .str bs) hp $$ HH Ht [Hl Hm] [] with ⟨HH, #Ho⟩
    · simp only [objRest]
      isplitr
      · ipureintro; simp only [maxStrLen]; bv_omega
      isplitl [Hl]
      · rw [h9, show BitVec.extractLsb' 0 32 (x 11) = BitVec.ofNat 32 bs.length by
          rw [hlen]; apply BitVec.eq_of_toNat_eq; simp]
        iexact Hl
      · iexact Hm
    · simp only [objBody]; iempintro
    ihave Hs := (slots_split (a := x 2 - 1392) (b := x 2 + 18446744073709551584#64 - 48) 164 6
      (by bv_omega)).2 $$ [Hs H6]
    · iframe
    iapply K $$ %z %(x' 10) %hcz %hz10 Ho Hb [Hs H0 H1 H2 H3] [Hos HS He HA HH Hbn Hd Hsd]
    · iapply (slots_split (a := x 2 - 1392) (b := x 2 - 32) 170 4 (by bv_omega)).2
      isplitl [Hs]; · iexact Hs
      iapply slots_succ.2; isplitl [H0]; · iexists _; iexact H0
      iapply slots_succ.2; isplitl [H1]; · iexists _; iexact H1
      iapply slots_succ.2; isplitl [H2]; · iexists _; iexact H2
      iapply slots_succ.2; isplitl [H3]; · iexists _; iexact H3
      simp only [slots]; iempintro
    · unfold rtWorld; iexists os; iframe

end heap

end JuicySteak.Sep
