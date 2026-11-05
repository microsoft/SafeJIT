import JuicySteak.Sep.Runtime
import JuicySteak.Sep.Strtod
import JuicySteak.Sep.Bytecode
import JuicySteak.Jit.Code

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

/-- The immutable part of a compiled function: its bytecode and metadata, and where they live. -/
structure FnInfo where
  fc : FnCode
  nparams : Nat
  consts : List (BitVec 64)
  tgts : List Byte
  codeP : Addr
  constsP : Addr
  depthP : Addr
  tgtP : Addr
  fbP : Addr
  deriving DecidableEq

inductive Kind where
  /-- an immutable string with contents `cs` -/
  | str (cs : List Byte)
  | arr
  /-- a bytecode function -/
  | fn (fi : FnInfo)
  | nat
  deriving DecidableEq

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
  [0x40008c5c#64, 0x400092dc#64, 0x40009298#64, 0x400091d8#64, 0x40009e34#64, 0x400083e0#64]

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

/-- The immutable part of an object, beyond its type word. -/
def objRest (p : Addr) : Kind → IP
  | .str cs => iprop(⌜cs.length ≤ maxStrLen⌝ ∗
      ptsN (p + 4#64) .discard rwPerm 4 (BitVec.ofNat 32 cs.length) ∗
      bytesQ (p + 8#64) .discard rwPerm (cs ++ [0]))
  | .arr => iprop(emp)
  | .fn fi => iprop(nameAt p ∗ fnRo p fi)
  | .nat => iprop(nameAt p ∗ ∃ fp : Addr, ⌜fp ∈ nativeFns⌝ ∗ ptsN (p + 16#64) .discard rwPerm 8 fp)

/-- The immutable part of an object: its type word and `objRest`. -/
def objRo (p : Addr) (k : Kind) : IP := iprop(ptsN p .discard rwPerm 4 k.code ∗ objRest p k)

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

/-- The heap: every object in the ghost map is well-formed. -/
def heapInv : IP := iprop(∃ M : MemF Kind, (HG.γh ↪●MAP M) ∗
  [∗map] p ↦ k ∈ M, objRo p k ∗ objBody p k)

instance {p k} : Persistent (tyIs p k) := by unfold tyIs; infer_instance
instance {p} : Persistent (nameAt p) := by unfold nameAt; infer_instance
instance {p fi} : Persistent (fnRo p fi) := by unfold fnRo; infer_instance
instance {p fi j} : Persistent (jitCode p fi j) := by unfold jitCode; infer_instance
instance {p fi j pc} : Persistent (jitEntry p fi j pc) := by unfold jitEntry; infer_instance
instance {p fi j} : Persistent (jitOk p fi j) := by unfold jitOk; infer_instance
instance {p k} : Persistent (objRest p k) := by cases k <;> simp only [objRest] <;> infer_instance
instance {p k} : Persistent (objRo p k) := by unfold objRo; infer_instance
instance {p k} : Persistent (objAt p k) := by unfold objAt; infer_instance
instance {v} : Persistent (valOk v) := by unfold valOk; infer_instance

omit G in
theorem tyIs_agree {p : Addr} {k k' : Kind} : ⊢ tyIs p k -∗ tyIs p k' -∗ ⌜k = k'⌝ := by
  unfold tyIs; iintro H1 H2
  iapply ghost_map_elem_agree HG.γh p _ _ k k'; iframe

theorem objAt_agree {p : Addr} {k k' : Kind} : ⊢ objAt p k -∗ objAt p k' -∗ ⌜k = k'⌝ := by
  unfold objAt; iintro ⟨-, H1, -⟩ ⟨-, H2, -⟩
  iapply tyIs_agree $$ H1 H2

/-- Open the heap at a live object. -/
theorem heap_open {p : Addr} {k : Kind} :
    ⊢ heapInv -∗ tyIs p k -∗ objBody p k ∗ (objBody p k -∗ heapInv) := by
  unfold heapInv tyIs
  iintro ⟨%M, Hauth, Hm⟩ #Ht
  ihave %hp := ghost_map_lookup $$ Hauth Ht
  icases (BigSepM.bigSepM_lookup_acc hp).1 $$ Hm with ⟨⟨#Hro, Hb⟩, Hcl⟩
  iframe Hb
  iintro Hb
  iexists M; iframe Hauth
  iapply Hcl; iframe; iexact Hro

/-- Owning the cells at `p` shows no object lives at `p`. -/
theorem heap_fresh {M : MemF Kind} {p : Addr} {pm : Perm} {n : Nat} {w : BitVec (8 * (n + 1))} :
    ⊢ ([∗map] q ↦ k ∈ M, objRo q k ∗ objBody q k) -∗ ptsN p (.own 1) pm (n + 1) w -∗
      ⌜get? M p = none⌝ ∗ ([∗map] q ↦ k ∈ M, objRo q k ∗ objBody q k) ∗ ptsN p (.own 1) pm (n + 1) w := by
  iintro Hm Hc
  cases hp : get? M p with
  | none => iframe; ipureintro; rfl
  | some k =>
    icases (BigSepM.bigSepM_lookup_acc hp).1 $$ Hm with ⟨⟨Hro, -⟩, -⟩
    unfold objRo; icases Hro with ⟨Hty, -⟩
    simp only [ptsN, ptsC]
    icases Hty with ⟨H0, -⟩
    icases Hc with ⟨Hc, -⟩
    ihave %hne := ghost_map_elem_ne $$ Hc H0
    exact absurd rfl hne

/-- Allocate an object: its type word becomes read-only. -/
theorem heap_alloc {p : Addr} {k : Kind} (hp : p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat < 2 ^ 38) :
    ⊢ heapInv -∗ ptsN p (.own 1) rwPerm 4 k.code -∗ objRest p k -∗ objBody p k ==∗
      heapInv ∗ objAt p k := by
  unfold heapInv
  iintro ⟨%M, Hauth, Hm⟩ Ht #Hr Hb
  icases heap_fresh (n := 3) $$ Hm Ht with ⟨%hf, Hm, Ht⟩
  imod ptsN_persist 4 p (.own 1) _ $$ Ht with #Ht
  imod ghost_map_insert_persist p k hf $$ Hauth with ⟨Hauth, #Hty⟩
  imodintro
  isplitl [Hauth Hm Hb]
  · iexists _; iframe Hauth
    iapply (BigSepM.bigSepM_insert hf).2
    iframe Hm Hb
    unfold objRo; isplitl []; · iexact Ht
    iexact Hr
  · unfold objAt tyIs objRo
    isplitl []; · ipureintro; exact hp
    isplitl []; · iexact Hty
    isplitl []; · iexact Ht
    iexact Hr

/-! ## The runtime's context and world -/

/-- The read-only data after `.text`, starting at `0x4000e074`. -/
def roImg (pm : Perm) : IP := bytesQ 0x4000e074#64 .discard pm postText

omit G HG in
theorem postText_length : postText.length = 18560 := by decide +kernel

omit HG in
/-- A NUL-terminated string at offset `j` of the read-only data. -/
theorem roImg_str {pm : Perm} (j : Nat) (s : List Byte)
    (h : (postText.drop j).take (s.length + 1) = s ++ [0]) (hj : j ≤ 18560) :
    roImg pm ⊢ bytesQ (0x4000e074#64 + BitVec.ofNat 64 j) .discard pm (s ++ [0]) := by
  unfold roImg
  refine (bytesQ_split postText j _).1.trans (sep_elim_right.trans ?_)
  rw [postText_length, Nat.min_eq_left hj]
  refine (bytesQ_split _ (s.length + 1) _).1.trans (sep_elim_left.trans ?_)
  rw [h]

/-- The runtime's `.sdata` `double` constants (`+∞`, `-∞`, NaN, `1.0`, `2^31`, `2^32`, …). -/
def numRo : IP :=
  iprop(roWord 0x4001e288#64 ∗ roWord 0x4001e290#64 ∗ roWord 0x4001e298#64 ∗ roWord 0x4001e2a0#64 ∗
    roWord 0x4001e278#64 ∗ roWord 0x4001e280#64 ∗ roWord 0x4001e2a8#64 ∗ roWord 0x4001e2b0#64 ∗
    roWord 0x4001e2b8#64 ∗ roWord 0x4001e2c0#64)

instance : Persistent numRo := by unfold numRo; infer_instance

theorem numRo_at (a : Addr) (h : a = 0x4001e288#64 ∨ a = 0x4001e290#64 ∨ a = 0x4001e298#64 ∨
    a = 0x4001e2a0#64 ∨ a = 0x4001e278#64 ∨ a = 0x4001e280#64 ∨ a = 0x4001e2a8#64 ∨
    a = 0x4001e2b0#64 ∨ a = 0x4001e2b8#64 ∨ a = 0x4001e2c0#64) :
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
  iprop(⌜pm.r = true⌝ ∗ textCode ∗ fmtRo pm ∗ rtRo pm ∗ (mkRo pm ∗ numRo) ∗ roImg pm)

instance {pm} : Persistent (rtCtx pm) := by unfold rtCtx roImg; infer_instance

theorem rtCtx_num {pm : Perm} : rtCtx pm ⊢ numRo := by
  unfold rtCtx; iintro ⟨-, -, -, -, ⟨-, H⟩, -⟩; iexact H

/-- `strtod`'s static scratch: `dig`, `num` and `den`. -/
abbrev sdWorld : IP := iprop(anyBytes sdDig 801 ∗ bnAt sdNum ∗ bnAt sdDen)

/-- The runtime's mutable world: the kernel, the standard streams, `errno`,
the allocator, the heap and `printf`'s and `strtod`'s scratch buffers. -/
def rtWorld : IP := iprop(∃ os, osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗ heapInv ∗
  bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld)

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
/-- `str_new(s, len)` (`40008248`): a new string object holding the `len` bytes at `s`. -/
theorem str_new_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm ps : Perm} {dq : DFrac} {bs : List Byte}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1392 ≤ (x 2).toNat)
    (hps : ps.r = true) (hlen : bs.length = (x 11).toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (x 2 - 1392) 174 -∗ rtWorld -∗ bytesQ (x 10) dq ps bs -∗
      strK x f dq ps bs Φ -∗ WP (AExpr.run ⟨0x40008248#64, x, f⟩) {{ Φ }} := by
  unfold rtCtx rtWorld
  iintro #⟨%hpm, Hc, HF, HR, -, HI⟩ #HΦ Hs ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ Hb K
  ihave ⟨Hs, Hf⟩ := (slots_split (a := x 2 - 1392) (b := x 2 - 32) 170 4 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, H1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, H2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ Hf
  sl_step Hc
  sl_step Hc
  sl_step Hc with H3
  sl_step Hc with H2
  sl_step Hc with H1
  sl_step Hc with H0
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
    sl_step Hc with Hl
    sl_step Hc
    sl_step Hc with Ht
    have h9 : x' 9 = x 11 := by rw [hc 9 (by decide)]; sl_simp
    have h18 : x' 18 = x 10 := by rw [hc 18 (by decide)]; sl_simp
    have h8' : x' 8 = x 8 := by rw [hc 8 (by decide)]; sl_simp
    have h1' : x' 1 = 1073775224#64 := by rw [hc 1 (by decide)]; sl_simp
    sl_step Hc
    sl_step Hc
    sl_step Hc
    ihave Hn := ptsN_mv (b := x' 10 + x' 9 + 8#64) (by rw [h9]; bv_omega) $$ Hn
    sl_step Hc with Hn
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
    sl_step Hc with H3; sl_step Hc; sl_step Hc with H2; sl_step Hc with H1
    sl_step Hc with H0; sl_step Hc; sl_step Hc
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
    -- persistent string parts
    ihave Hb := (show bytesQ (x' 18) dq ps bs ⊢ bytesQ (x 10) dq ps bs from h18 ▸ .rfl) $$ Hb
    ihave Hn := (show ptsN (x' 10 + x' 9 + 8#64) (.own 1) rwPerm 1 0#8 ⊢
        bytesQ (x' 10 + 8#64 + BitVec.ofNat 64 bs.length) (.own 1) rwPerm [0] from by
      rw [ptsN_eq_bytes, h9, hlen, show x' 10 + x 11 + 8#64 = x' 10 + 8#64 + BitVec.ofNat 64 (x 11).toNat by
        simp; bv_omega]; exact .rfl) $$ Hn
    ihave Hm := (bytesQ_append bs [0] _).2 $$ [Hm Hn]
    · iframe
    imod bytesQ_persist _ _ _ $$ Hm with #Hm
    imod ptsN_persist 4 _ _ _ $$ Hl with #Hl
    iapply wp_ptsN_user (n := 3) $$ Ht
    iintro %hu Ht
    have hp : (x' 10).toNat % 16 = 0 ∧ 16 ≤ (x' 10).toNat ∧ (x' 10).toNat < 2 ^ 38 := by
      refine ⟨hmb.1, hmb.2.1, ?_⟩
      simpa [UserAddr, Sys.userTop] using hu.1
    ihave Ht := (show ptsN (x' 10) (.own 1) rwPerm (3+1) 0#32 ⊢
      ptsN (x' 10) (.own 1) rwPerm 4 (Kind.str bs).code from .rfl) $$ Ht
    imod heap_alloc (k := .str bs) hp $$ HH Ht [] [] with ⟨HH, #Ho⟩
    · simp only [objRest]
      isplitr
      · ipureintro; simp only [maxStrLen]; bv_omega
      isplitl []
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
    · unfold rtWorld; iexists os; iframe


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
      strVK x f dq ps bs Φ -∗ WP (AExpr.run ⟨0x40008420#64, x, f⟩) {{ Φ }} := by
  unfold rtCtx rtWorld
  iintro #⟨%hpm, Hc, HF, HR, -, HI⟩ #HΦ Hs ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ Hb K
  ihave ⟨Hs, Hf⟩ := (slots_split (a := x 2 - 1392) (b := x 2 - 32) 170 4 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, H1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, H2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ Hf
  sl_step Hc
  sl_step Hc
  sl_step Hc with H3
  sl_step Hc with H2
  sl_step Hc with H1
  sl_step Hc with H0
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
    sl_step Hc with Hl
    sl_step Hc
    sl_step Hc with Ht
    have h9 : x' 9 = x 11 := by rw [hc 9 (by decide)]; sl_simp
    have h18 : x' 18 = x 10 := by rw [hc 18 (by decide)]; sl_simp
    have h8' : x' 8 = x 8 := by rw [hc 8 (by decide)]; sl_simp
    have h1' : x' 1 = 1073775696#64 := by rw [hc 1 (by decide)]; sl_simp
    sl_step Hc
    sl_step Hc
    sl_step Hc
    ihave Hn := ptsN_mv (b := x' 10 + x' 9 + 8#64) (by rw [h9]; bv_omega) $$ Hn
    sl_step Hc with Hn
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
    sl_step Hc with H3; sl_step Hc; sl_step Hc with H2; sl_step Hc with H1
    sl_step Hc with H0; sl_step Hc; sl_step Hc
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
    -- persistent string parts
    ihave Hb := (show bytesQ (x' 18) dq ps bs ⊢ bytesQ (x 10) dq ps bs from h18 ▸ .rfl) $$ Hb
    ihave Hn := (show ptsN (x' 10 + x' 9 + 8#64) (.own 1) rwPerm 1 0#8 ⊢
        bytesQ (x' 10 + 8#64 + BitVec.ofNat 64 bs.length) (.own 1) rwPerm [0] from by
      rw [ptsN_eq_bytes, h9, hlen, show x' 10 + x 11 + 8#64 = x' 10 + 8#64 + BitVec.ofNat 64 (x 11).toNat by
        simp; bv_omega]; exact .rfl) $$ Hn
    ihave Hm := (bytesQ_append bs [0] _).2 $$ [Hm Hn]
    · iframe
    imod bytesQ_persist _ _ _ $$ Hm with #Hm
    imod ptsN_persist 4 _ _ _ $$ Hl with #Hl
    iapply wp_ptsN_user (n := 3) $$ Ht
    iintro %hu Ht
    have hp : (x' 10).toNat % 16 = 0 ∧ 16 ≤ (x' 10).toNat ∧ (x' 10).toNat < 2 ^ 38 := by
      refine ⟨hmb.1, hmb.2.1, ?_⟩
      simpa [UserAddr, Sys.userTop] using hu.1
    ihave Ht := (show ptsN (x' 10) (.own 1) rwPerm (3+1) 0#32 ⊢
      ptsN (x' 10) (.own 1) rwPerm 4 (Kind.str bs).code from .rfl) $$ Ht
    imod heap_alloc (k := .str bs) hp $$ HH Ht [] [] with ⟨HH, #Ho⟩
    · simp only [objRest]
      isplitr
      · ipureintro; simp only [maxStrLen]; bv_omega
      isplitl []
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
