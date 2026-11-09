import JuicySteak.Sep.Vfprintf

/-! # Separation-logic `perror`

`perror(s)` writes `"s: "` (unless `s` is empty), then the message for `errno` (from the
`CSWTCH.28` table, or `"Unknown error %d"` via `fprintf`) and a newline to `stderr`, flushing it if
it is unbuffered.  The rodata it reads is the persistent `perrRo`. -/

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

set_option linter.unusedSectionVars false

def perrA : List Byte := [0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x3a#8, 0x20#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x55#8, 0x6e#8, 0x6b#8, 0x6e#8, 0x6f#8, 0x77#8, 0x6e#8, 0x20#8, 0x65#8, 0x72#8, 0x72#8, 0x6f#8, 0x72#8, 0x20#8, 0x25#8, 0x64#8, 0x0a#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x4e#8, 0x6f#8, 0x20#8, 0x73#8, 0x75#8, 0x63#8, 0x68#8, 0x20#8, 0x66#8, 0x69#8, 0x6c#8, 0x65#8, 0x20#8, 0x6f#8, 0x72#8, 0x20#8, 0x64#8, 0x69#8, 0x72#8, 0x65#8, 0x63#8, 0x74#8, 0x6f#8, 0x72#8, 0x79#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x49#8, 0x6e#8, 0x74#8, 0x65#8, 0x72#8, 0x72#8, 0x75#8, 0x70#8, 0x74#8, 0x65#8, 0x64#8, 0x20#8, 0x73#8, 0x79#8, 0x73#8, 0x74#8, 0x65#8, 0x6d#8, 0x20#8, 0x63#8, 0x61#8, 0x6c#8, 0x6c#8, 0x00#8, 0x49#8, 0x6e#8, 0x70#8, 0x75#8, 0x74#8, 0x2f#8, 0x6f#8, 0x75#8, 0x74#8, 0x70#8, 0x75#8, 0x74#8, 0x20#8, 0x65#8, 0x72#8, 0x72#8, 0x6f#8, 0x72#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x42#8, 0x61#8, 0x64#8, 0x20#8, 0x66#8, 0x69#8, 0x6c#8, 0x65#8, 0x20#8, 0x64#8, 0x65#8, 0x73#8, 0x63#8, 0x72#8, 0x69#8, 0x70#8, 0x74#8, 0x6f#8, 0x72#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x52#8, 0x65#8, 0x73#8, 0x6f#8, 0x75#8, 0x72#8, 0x63#8, 0x65#8, 0x20#8, 0x74#8, 0x65#8, 0x6d#8, 0x70#8, 0x6f#8, 0x72#8, 0x61#8, 0x72#8, 0x69#8, 0x6c#8, 0x79#8, 0x20#8, 0x75#8, 0x6e#8, 0x61#8, 0x76#8, 0x61#8, 0x69#8, 0x6c#8, 0x61#8, 0x62#8, 0x6c#8, 0x65#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x43#8, 0x61#8, 0x6e#8, 0x6e#8, 0x6f#8, 0x74#8, 0x20#8, 0x61#8, 0x6c#8, 0x6c#8, 0x6f#8, 0x63#8, 0x61#8, 0x74#8, 0x65#8, 0x20#8, 0x6d#8, 0x65#8, 0x6d#8, 0x6f#8, 0x72#8, 0x79#8, 0x00#8, 0x00#8, 0x50#8, 0x65#8, 0x72#8, 0x6d#8, 0x69#8, 0x73#8, 0x73#8, 0x69#8, 0x6f#8, 0x6e#8, 0x20#8, 0x64#8, 0x65#8, 0x6e#8, 0x69#8, 0x65#8, 0x64#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x4e#8, 0x6f#8, 0x74#8, 0x20#8, 0x61#8, 0x20#8, 0x64#8, 0x69#8, 0x72#8, 0x65#8, 0x63#8, 0x74#8, 0x6f#8, 0x72#8, 0x79#8, 0x00#8, 0x49#8, 0x73#8, 0x20#8, 0x61#8, 0x20#8, 0x64#8, 0x69#8, 0x72#8, 0x65#8, 0x63#8, 0x74#8, 0x6f#8, 0x72#8, 0x79#8, 0x00#8, 0x00#8, 0x49#8, 0x6e#8, 0x76#8, 0x61#8, 0x6c#8, 0x69#8, 0x64#8, 0x20#8, 0x61#8, 0x72#8, 0x67#8, 0x75#8, 0x6d#8, 0x65#8, 0x6e#8, 0x74#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x54#8, 0x6f#8, 0x6f#8, 0x20#8, 0x6d#8, 0x61#8, 0x6e#8, 0x79#8, 0x20#8, 0x6f#8, 0x70#8, 0x65#8, 0x6e#8, 0x20#8, 0x66#8, 0x69#8, 0x6c#8, 0x65#8, 0x73#8, 0x20#8, 0x69#8, 0x6e#8, 0x20#8, 0x73#8, 0x79#8, 0x73#8, 0x74#8, 0x65#8, 0x6d#8, 0x00#8, 0x00#8, 0x00#8, 0x54#8, 0x6f#8, 0x6f#8, 0x20#8, 0x6d#8, 0x61#8, 0x6e#8, 0x79#8, 0x20#8, 0x6f#8, 0x70#8, 0x65#8, 0x6e#8, 0x20#8, 0x66#8, 0x69#8, 0x6c#8, 0x65#8, 0x73#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x4e#8, 0x75#8, 0x6d#8, 0x65#8, 0x72#8, 0x69#8, 0x63#8, 0x61#8, 0x6c#8, 0x20#8, 0x72#8, 0x65#8, 0x73#8, 0x75#8, 0x6c#8, 0x74#8, 0x20#8, 0x6f#8, 0x75#8, 0x74#8, 0x20#8, 0x6f#8, 0x66#8, 0x20#8, 0x72#8, 0x61#8, 0x6e#8, 0x67#8, 0x65#8, 0x00#8, 0x00#8, 0x00#8, 0x46#8, 0x69#8, 0x6c#8, 0x65#8, 0x20#8, 0x6e#8, 0x61#8, 0x6d#8, 0x65#8, 0x20#8, 0x74#8, 0x6f#8, 0x6f#8, 0x20#8, 0x6c#8, 0x6f#8, 0x6e#8, 0x67#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x54#8, 0x6f#8, 0x6f#8, 0x20#8, 0x6d#8, 0x61#8, 0x6e#8, 0x79#8, 0x20#8, 0x6c#8, 0x65#8, 0x76#8, 0x65#8, 0x6c#8, 0x73#8, 0x20#8, 0x6f#8, 0x66#8, 0x20#8, 0x73#8, 0x79#8, 0x6d#8, 0x62#8, 0x6f#8, 0x6c#8, 0x69#8, 0x63#8, 0x20#8, 0x6c#8, 0x69#8, 0x6e#8, 0x6b#8, 0x73#8, 0x00#8, 0x00#8, 0x00#8]


/-- `.rodata` at `&rodata+0x2574` (320 bytes): `CSWTCH.28`. -/
def perrB : List Byte := [0xb0#8, 0xc2#8, 0x00#8, 0x40#8, 0x48#8, 0xf4#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x68#8, 0xf4#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x80#8, 0xf4#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x98#8, 0xf4#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0xb0#8, 0xf4#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0xd8#8, 0xf4#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0xf0#8, 0xf4#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x08#8, 0xf5#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x18#8, 0xf5#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x28#8, 0xf5#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x40#8, 0xf5#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x60#8, 0xf5#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x78#8, 0xf5#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x98#8, 0xf5#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0xb0#8, 0xf5#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8, 0x00#8]

/-- The NUL-terminated string at offset `i` of `perrA`. -/
def strA (i : Nat) : List Byte := (perrA.drop i).takeWhile (· ≠ 0)

/-- `perrA` holds a C string at offset `i`. -/
def StrAOk (i : Nat) : Prop :=
  i + (strA i).length + 1 ≤ 432 ∧ (perrA.drop i).take ((strA i).length + 1) = strA i ++ [0] ∧ 0 ∉ strA i

instance (i : Nat) : Decidable (StrAOk i) := by unfold StrAOk; infer_instance

/-- The doubleword at offset `i` of `perrB`, as a number. -/
def tblN (i : Nat) : Nat := (wordOf ((perrB.drop i).take 8)).toNat

set_option maxRecDepth 100000 in
/-- `CSWTCH.28` (at `&CSWTCH_28`), indexed by `errno - 2`: `NULL` or a string of `perrA`. -/
theorem perr_tbl : ∀ e < 39, tblN (4 + 8 * e) = 0 ∨
    (&rodata+0x13ac ≤ tblN (4 + 8 * e) ∧ StrAOk (tblN (4 + 8 * e) - &rodata+0x13ac)) := by
  decide +kernel

theorem perr_strs : StrAOk 4 ∧ StrAOk 12 ∧ StrAOk 28 ∧
    strA 12 = [85, 110, 107, 110, 111, 119, 110, 32, 101, 114, 114, 111, 114, 32, 37, 100, 10] ∧
    strA 4 = [58, 32] ∧ strA 28 = [10] := by decide +kernel

omit G in
theorem FmtS.lits {t : List Byte} {args : List (BitVec 64)} {ss : List StrR} {m : Nat} :
    ∀ l : List Byte, 37 ∉ l → FmtS t args ss m → FmtS (l ++ t) args ss (l.length + m)
  | [], _, h => by simpa using h
  | c :: l, hl, h => by
    rw [List.cons_append, List.length_cons, Nat.add_right_comm]
    exact FmtS.lit _ _ _ _ _ (fun e => hl (e ▸ List.mem_cons_self ..))
      (FmtS.lits l (fun e => hl (List.mem_cons_of_mem _ e)) h)

theorem unk_fmtS (a : List (BitVec 64)) (h : 1 ≤ a.length) :
    ∃ mr, FmtS (strA 12) a [] mr ∧ mr ≤ 41 := by
  rw [perr_strs.2.2.2.1,
    show ([85, 110, 107, 110, 111, 119, 110, 32, 101, 114, 114, 111, 114, 32, 37, 100, 10] : List Byte) =
      [85, 110, 107, 110, 111, 119, 110, 32, 101, 114, 114, 111, 114, 32] ++ 37 :: [100, 10] from rfl,
    show ([] : List StrR) = [] ++ [] from rfl]
  have hd := FmtS.dir [100, 10] a [] [] 26 _ ?_ (FmtS.lit 10 [] _ [] 0 (by decide) (FmtS.nil _))
  · exact ⟨_, FmtS.lits _ (by decide) hd, by decide⟩
  · simp [DirS, parseDir, pw, pflags, pnum, pprec, plen, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, intMax, h]

/-- `perror`'s read-only data: the message strings and `CSWTCH.28`. -/
abbrev perrRo (pm : Perm) : IP :=
  iprop(bytesQ &rodata+0x13ac#64 .discard pm perrA ∗ bytesQ &rodata+0x2574#64 .discard pm perrB)

set_option maxRecDepth 100000 in
theorem perr_cstr {pm : Perm} {i : Nat} (h : StrAOk i) :
    bytesQ &rodata+0x13ac#64 .discard pm perrA ⊢
      cstrQ (&rodata+0x13ac#64 + BitVec.ofNat 64 i) .discard pm (strA i) := by
  obtain ⟨hl, he, h0⟩ := h
  have hA : perrA.length = 432 := rfl
  iintro H
  ihave ⟨-, H⟩ := (bytesQ_split perrA i _).1 $$ H
  ihave ⟨H, -⟩ := (bytesQ_split (perrA.drop i) ((strA i).length + 1) _).1 $$ H
  rw [he, Nat.min_eq_left (by omega)]
  unfold cstrQ; isplitr; · ipureintro; exact h0
  iexact H

set_option maxRecDepth 100000 in
theorem perr_tblw {pm : Perm} (e : Nat) (he : e < 39) :
    bytesQ &rodata+0x2574#64 .discard pm perrB ⊢ ∃ w : BitVec (8 * 8), ⌜w.toNat = tblN (4 + 8 * e)⌝ ∗
      ptsN (&rodata+0x2574#64 + BitVec.ofNat 64 (4 + 8 * e)) .discard pm 8 w := by
  have hB : perrB.length = 320 := rfl
  iintro H
  ihave ⟨-, Hw, -⟩ := (bytes_word perrB (4 + 8 * e) 8 _ (by omega)).1 $$ H
  iexists ((wordOf ((perrB.drop (4 + 8 * e)).take 8)).cast (by simp; omega))
  isplitr
  · ipureintro; simp [tblN]
  iexact Hw

section perk
variable (x f : Nat → BitVec 64) (os : OS) (pe : Addr) (dqe dqs : DFrac) (ps : Perm) (s : List Byte)
  (Φ : Byte → IP)

/-- What `perror` keeps unchanged: `stderr`, `errno`, the prefix string and `__fmt`'s statics. -/
abbrev pRest : IP :=
  iprop(ptsN &stderr#64 dqe rwPerm 8 pe ∗ errno ∗ cstrQ (x 10) dqs ps s ∗ bnAt eBn ∗ anyBytes eDig 780)

/-- `perror`'s frame: two free slots, then the saved `s2`, `s1`, `s0` and `ra`. -/
abbrev pFrame : IP :=
  iprop(word8 (x 2 - 48) ∗ word8 (x 2 - 48 + 8) ∗ ptsN (x 2 - 48 + 8 + 8) (.own 1) rwPerm 8 (x 18) ∗
    ptsN (x 2 - 48 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 9) ∗
    ptsN (x 2 - 48 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 8) ∗
    ptsN (x 2 - 48 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1))

/-- The continuation of `perror`. -/
abbrev perK : IP :=
  iprop(∀ os' x' f', ⌜Clobbers x x' callerSaved ∧ FAg f f' ∧ SameFds os os'⌝ -∗
    slots (x 2 - 1376) 172 -∗ osIs os' -∗ (∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt pe fd u af pos) -∗
    pRest x pe dqe dqs ps s -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

/-- `perror`'s state between its prologue and epilogue. -/
abbrev pMid (os' : OS) : IP :=
  iprop(slots (x 2 - 1376) 166 ∗ pFrame x ∗ osIs os' ∗
    (∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt pe fd u af pos) ∗ pRest x pe dqe dqs ps s ∗
    perK x f os pe dqe dqs ps s Φ)

end perk

theorem pframe_slots {x : Nat → BitVec 64} : pFrame x ⊢ slots (x 2 - 48) 6 := by
  iintro ⟨H0, H1, H2, H3, H4, H5⟩
  simp only [slots]
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexact H1
  isplitl [H2]; · iexists _; iexact H2
  isplitl [H3]; · iexists _; iexact H3
  isplitl [H4]; · iexists _; iexact H4
  isplitl [H5]; · iexists _; iexact H5
  iempintro

theorem perr_slots {x : Nat → BitVec 64} (_h : 1376 ≤ (x 2).toNat) :
    slots (x 2 - 1376) 166 ∗ slots (x 2 - 48) 6 ⊣⊢ slots (x 2 - 1376) 172 :=
  (slots_split (a := x 2 - 1376) (b := x 2 - 48) 166 6 (by bv_omega)).symm

section pp
variable {x f : Nat → BitVec 64} {os : OS} {pe : Addr} {dqe dqs : DFrac} {ps : Perm} {s : List Byte}
  {Φ : Byte → IP}

/-- `perror`'s registers between its prologue and epilogue. -/
def PRegs (x y : Nat → BitVec 64) : Prop :=
  Clobbers x y (1 :: 2 :: 8 :: 18 :: callerSaved) ∧ y 2 = x 2 - 48 ∧ 1376 ≤ (x 2).toNat ∧
    (x 2).toNat % 16 = 0 ∧ x 0 = 0

/-- `perror`'s plain return (`4000d364`). -/
theorem perr_ret {y g : Nat → BitVec 64} {os' : OS} (hy : PRegs x y) (hg : FAg f g) (hs : SameFds os os') :
    ⊢ textCode -∗ pMid x f os pe dqe dqs ps s Φ os' -∗ WP (AExpr.run ⟨&perror+0xd4#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hy, hy2, hsl, hsp, hx0⟩ := hy
  iintro #Hc ⟨Hs, ⟨H0, H1, H2, H3, H4, H5⟩, Hos, HF, HR, K⟩
  sl_step Hc with H5
  sl_step Hc with H4
  sl_step Hc with H3
  sl_step Hc with H2
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  iapply K $$ %os' %z %g [] [Hs H0 H1 H2 H3 H4 H5] Hos HF HR
  · ipureintro; exact ⟨by rw [← hz]; restore_clob hy, hg, hs⟩
  · iapply (perr_slots hsl).1
    isplitl [Hs]; · iexact Hs
    slots_close6

/-- `perror`'s tail call of `flush_buf(stderr)` (`4000d328`). -/
theorem perr_flush {y g : Nat → BitVec 64} {os' : OS} (hy : PRegs x y) (hg : FAg f g) (hs : SameFds os os')
    (h10 : y 10 = pe) :
    ⊢ textCode -∗ pMid x f os pe dqe dqs ps s Φ os' -∗ WP (AExpr.run ⟨&perror+0x98#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hy, hy2, hsl, hsp, hx0⟩ := hy
  iintro #Hc ⟨Hs, ⟨H0, H1, H2, H3, H4, H5⟩, Hos, ⟨%fd, %u, %af, %pos, %hout, HF⟩, HR, K⟩
  sl_step Hc with H4
  sl_step Hc with H5
  sl_step Hc with H3
  sl_step Hc with H2
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hzc : Clobbers x z callerSaved := by rw [← hz]; restore_clob hy
  have e2 : z 2 = x 2 := by rw [← hz]; sl_simp; bv_omega
  have e10 : z 10 = pe := by rw [← hz]; sl_simp; exact h10
  have e1 : z 1 = x 1 := by rw [← hz]; sl_simp
  have P := flush_buf_spec (x := z) (f := g) (os := os') (fd := fd) (u := u) (af := af) (pos := pos) (Φ := Φ)
    (by rw [← hz]; sl_simp; exact (hy 0 (by decide)).trans hx0) (by rw [e2]; exact hsp) (fun _ => hout.of_same hs)
  simp only [flK] at P
  rw [e2, e10, e1] at P
  iapply P $$ Hc [H0 H1 H2 H3 H4 H5] Hos HF
  · slots_close6
  iintro %os'' %z' %⟨hcl, hs'⟩ HL Hos HF
  iapply K $$ %os'' %z' %g [] [Hs HL] Hos [HF] HR
  · ipureintro; exact ⟨hzc.trans hcl, hg, hs.trans hs'⟩
  · iapply (perr_slots hsl).1; iframe Hs HL
  · iexists fd, u, af, 0; iframe HF; ipureintro; exact hout

omit G in
theorem PRegs.of {x y y' : Nat → BitVec 64} (hP : PRegs x y) (h : Clobbers y y' (1 :: 8 :: 18 :: callerSaved)) :
    PRegs x y' := by
  obtain ⟨hy, hy2, hsl, hsp, hx0⟩ := hP
  refine ⟨hy.trans (h.mono fun j hj => by
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega), ?_, hsl, hsp, hx0⟩
  rw [h 2 (by decide), hy2]

omit G in
theorem SameFds.symm {a b : OS} (h : SameFds a b) : SameFds b a := ⟨h.1.symm, h.2.symm⟩

omit G in
theorem FAg.trans {f g h : Nat → BitVec 64} (h1 : FAg f g) (h2 : FAg g h) : FAg f h :=
  fun r hr => (h2 r hr).trans (h1 r hr)

set_option hygiene false in
/-- Reassemble `pFrame` from `H0` … `H5`. -/
macro "pframe_close" : tactic => `(tactic| (
  isplitl [H0]; · first | iexact H0 | (iexists _; iexact H0)
  isplitl [H1]; · first | iexact H1 | (iexists _; iexact H1)
  isplitl [H2]; · iexact H2
  isplitl [H3]; · iexact H3
  isplitl [H4]; · iexact H4
  iexact H5))

set_option hygiene false in
/-- Reassemble `pMid` from `HS`, the frame (`HP` or `H0` … `H5`), `Hos`, the file (`HFl`, or opened as
`hfp`, `Hfd`, …), `Hpe`, `Her`, `Hstr`, `Hbn`, `Hd` and `K`, given `hout2`. -/
macro "pmid_close" : tactic => `(tactic| (
  isplitl [HS]; · iapply slots_mv (by bv_omega) $$ HS
  first | (isplitl [HP]; · iexact HP) | (isplitl [H0 H1 H2 H3 H4 H5]; · pframe_close)
  isplitl [Hos]; · iexact Hos
  first
    | (isplitl [HFl]; · iexists _, _, _, _; isplitr; (· ipureintro; exact hout2); iexact HFl)
    | (isplitl [Hfd Hu Haf Herr Hpos Hbuf]
       · iexists fd', u', af', pos'; isplitr; · ipureintro; exact hout2
         file_close)
  isplitl [Hpe Her Hstr Hbn Hd]
  · isplitl [Hpe]; · iexact Hpe
    iframe Her Hstr Hbn Hd
  iexact K))

theorem cstrQ_bytes {a : Addr} {dq : DFrac} {p : Perm} {s : List Byte} :
    cstrQ a dq p s ⊢ bytesQ a dq p (s ++ [0]) := by
  unfold cstrQ; iintro ⟨-, H⟩; iexact H

set_option maxHeartbeats 4000000 in
/-- `perror`'s `Unknown error %d` path (`4000d344`). -/
theorem perr_unk {y g : Nat → BitVec 64} {os' : OS} (hP : PRegs x y) (hg : FAg f g) (hs : SameFds os os')
    (h8 : y 8 = pe) (h3 : y 3 = gpAddr) (hpe : pe ≠ 0) (pm : Perm) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ □ perrRo pm -∗ pMid x f os pe dqe dqs ps s Φ os' -∗
      WP (AExpr.run ⟨&perror+0xb4#64, y, g⟩) {{ Φ }} := by
  have hP' := hP
  obtain ⟨hy, hy2, hsl, hsp, hx0⟩ := hP'
  iintro #Hc #HF #HR ⟨Hs, HP, Hos, ⟨%fd, %u, %af, %pos, %hout, HFl⟩, ⟨Hpe, Her, Hstr, Hbn, Hd⟩, K⟩
  icases HR with ⟨#HA, -⟩
  ihave #Hf := perr_cstr (pm := pm) perr_strs.2.1 $$ HA
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have e1 : z 1 = &perror+0xc8#64 := by rw [← hz]; sl_simp
  have e2 : z 2 = x 2 - 48 := by rw [← hz]; sl_simp; exact hy2
  have e10 : z 10 = pe := by rw [← hz]; sl_simp; exact h8
  have e11 : z 11 = &"Unknown error %d\n"#64 := by rw [← hz]; sl_simp
  have hyz : Clobbers y z (1 :: 8 :: 18 :: callerSaved) := by rw [← hz]; unfold callerSaved; clobbers
  have h0 : 0 ∉ strA 12 := perr_strs.2.1.2.2
  have hl12 : (strA 12).length = 17 := by rw [perr_strs.2.2.2.1]; rfl
  have P := fprintf_spec (x := z) (f := g) (os := os') (fd := fd) (u := u) (af := af) (pos := pos) (m := 41)
    (dqf := .discard) (pf := pm) (fs := strA 12) (ss := []) (Φ := Φ)
    (by rw [← hz]; sl_simp; exact (hy 0 (by decide)).trans hx0) (by rw [e2]; bv_omega) hpm h0 (by omega)
    (by omega) pm hpm (unk_fmtS _ (by simp)) (by rw [e10]; exact hpe) (hout.of_same hs) (by rw [e2]; bv_omega)
  simp only [fpK] at P
  rw [e1, e2, e10, e11] at P
  simp only [BitVec.reduceAnd] at P
  ihave HS := slots_mv (b := x 2 - 48 - 1328) (by bv_omega) $$ Hs
  ihave Hf := cstrQ_bytes $$ Hf
  iapply P $$ Hc HF HS Hos HFl Hf [] Hbn Hd
  · simp only [strsAt]; iempintro
  iintro %os'' %x' %f' %⟨hcl, hfa, hs'⟩ HS Hos ⟨%fd', %u', %af', %pos', %hout', HFl⟩ - - Hbn Hd
  have hP1 : PRegs x x' := hP.of (hyz.trans (hcl.mono fun j h => by
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega))
  have e3 : x' 3 = gpAddr := (hcl 3 (by decide)).trans ((hyz 3 (by decide)).trans h3)
  icases HFl with ⟨%hfp, Hfd, Hu, Haf, Herr, Hpos, Hbuf⟩
  sl_step Hc with Hpe
  sl_step Hc with Haf
  sl_step Hc
  sl_regs y' hy'
  have hP2 : PRegs x y' := hP1.of (by rw [← hy']; unfold callerSaved; clobbers)
  have e10' : y' 10 = pe := by rw [← hy']; sl_simp
  have hs2 : SameFds os os'' := hs.trans hs'
  have hout2 : OutFd os fd' := hout'.of_same hs.symm
  sl_cases hc
  · iapply perr_flush hP2 (hg.trans hfa) hs2 e10' $$ Hc
    pmid_close
  · iapply perr_ret hP2 (hg.trans hfa) hs2 $$ Hc
    pmid_close

omit G in
theorem perr_k1 (v : BitVec 64) : BitVec.signExtend 64 (BitVec.extractLsb' 0 32
    (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 v))) = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 v) := by
  bv_decide

omit G in
theorem perr_k2 (t : BitVec 64) (h : ¬ 38#64 < t) : t <<< 32#6 >>> 29#6 = t <<< 3 := by bv_decide

omit G in
theorem perr_adr (t : BitVec 64) (h : ¬ 0 + 38#64 < t) :
    1073808880#64 + t <<< 32#6 >>> 29#6 = 1073808876#64 + BitVec.ofNat 64 (4 + 8 * t.toNat) := by
  rw [perr_k2 _ (by simpa using h)]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft]; omega

omit G in
theorem StrAOk.len {i : Nat} (h : StrAOk i) : (BitVec.ofNat 64 (strA i).length).toNat = (strA i).length := by
  have h1 := h.1; revert h1; generalize (strA i).length = n; intro h1
  rw [BitVec.toNat_ofNat]; omega

theorem cstrQ_str {a : Addr} {dq : DFrac} {p : Perm} {s : List Byte} : cstrQ a dq p s ⊢ bytesQ a dq p s := by
  unfold cstrQ; iintro ⟨-, H⟩; ihave ⟨H, -⟩ := (bytesQ_append s [0] a).1 $$ H; iexact H

/-- The `"\n"` at `&"Unknown error %d\n"+0x10`. -/
theorem bytesQ_mv {a b : Addr} {dq : DFrac} {p : Perm} {bs : List Byte} (h : a = b) :
    bytesQ a dq p bs ⊢ bytesQ b dq p bs := h ▸ .rfl

theorem perr_nl {pm : Perm} : bytesQ &rodata+0x13ac#64 .discard pm perrA ⊢ bytesQ &"Unknown error %d\n"+0x10#64 .discard pm [10] := by
  iintro H
  ihave H := perr_cstr perr_strs.2.2.1 $$ H
  ihave H := cstrQ_str $$ H
  rw [perr_strs.2.2.2.2.2]
  ihave H := bytesQ_mv (b := &"Unknown error %d\n"+0x10#64) (by decide) $$ H
  iexact H

omit G in
theorem perr_w (w : BitVec 64) (T : Nat) (hw : w.toNat = T) (hw0 : ¬ w = 0)
    (htb : T = 0 ∨ (&rodata+0x13ac ≤ T ∧ StrAOk (T - &rodata+0x13ac))) :
    ∃ i, StrAOk i ∧ w = &rodata+0x13ac#64 + BitVec.ofNat 64 i := by
  have hwn : T ≠ 0 := by
    rw [← hw]; intro h; exact hw0 (BitVec.eq_of_toNat_eq (by simpa using h))
  obtain ⟨hlo, hok⟩ := htb.resolve_left hwn
  refine ⟨_, hok, ?_⟩
  clear hok htb
  apply BitVec.eq_of_toNat_eq; have := w.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

/-- `__stdio_write` called from inside `perror`'s frame, using the top of its 166 free slots. -/
theorem perr_write {z f : Nat → BitVec 64} {os : OS} {fd u af : BitVec 32} {dq : DFrac} {p : Perm}
    {bs : List Byte} {pos : Nat} {Φ : Byte → IP} (sp : Addr) (hz0 : z 0 = 0) (hz2 : z 2 = sp - 48)
    (_hsl : 1376 ≤ sp.toNat) (hsp : sp.toNat % 16 = 0) (hlen : bs.length = (z 12).toNat) (hr : p.r = true)
    (hout : OutFd os fd) :
    ⊢ textCode -∗ slots (sp - 1376) 166 -∗ osIs os -∗ fileAt (z 10) fd u af pos -∗ bytesQ (z 11) dq p bs -∗
      (∀ os' x' pos', ⌜Clobbers z x' callerSaved ∧ SameFds os os'⌝ -∗ slots (sp - 1376) 166 -∗ osIs os' -∗
        fileAt (z 10) fd u af pos' -∗ bytesQ (z 11) dq p bs -∗
        WP (AExpr.run ⟨z 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&__stdio_write#64, z, f⟩) {{ Φ }} := by
  iintro #Hc HS Hos HF Hb K
  ihave ⟨HA, HB⟩ := (slots_split (a := sp - 1376) (b := z 2 - 96) 154 12 (by rw [hz2]; bv_omega)).1 $$ HS
  iapply stdio_write_spec hz0 (by rw [hz2]; bv_omega) hlen hr hout $$ Hc HB Hos HF Hb
  iintro %os' %x' %pos' %hc HB Hos HF Hb
  iapply K $$ %os' %x' %pos' %hc [HA HB] Hos HF Hb
  iapply (slots_split (a := sp - 1376) (b := z 2 - 96) 154 12 (by rw [hz2]; bv_omega)).2
  iframe HA HB

/-- `perror`'s message path (`4000d2b8`): look up `errno`'s message. -/
theorem perr_msg {y g : Nat → BitVec 64} {os' : OS} (hP : PRegs x y) (hg : FAg f g) (hs : SameFds os os')
    (h3 : y 3 = gpAddr) (hpe : pe ≠ 0) (pm : Perm) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ □ perrRo pm -∗ pMid x f os pe dqe dqs ps s Φ os' -∗
      WP (AExpr.run ⟨&perror+0x28#64, y, g⟩) {{ Φ }} := by
  have hP' := hP
  obtain ⟨hy, hy2, hsl, hsp, hx0⟩ := hP'
  iintro #Hc #HF #HR ⟨Hs, ⟨H0, H1, H2, H3, H4, H5⟩, Hos, ⟨%fd, %u, %af, %pos, %hout, HFl⟩, ⟨Hpe, Her, Hstr, Hbn, Hd⟩, K⟩
  icases HR with ⟨#HA, #HB⟩
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hpe
  sl_step Hc
  sl_cases hc
  · sl_regs y' hy'
    have hP2 : PRegs x y' := hP.of (by rw [← hy']; unfold callerSaved; clobbers)
    iapply perr_unk hP2 hg hs (by rw [← hy']; sl_simp) (by rw [← hy']; sl_simp; exact h3) hpe pm hpm $$ Hc HF []
    · imodintro; isplitl []; · iexact HA
      iexact HB
    have hout2 := hout
    ihave HS := Hs
    pmid_close
  generalize ha3 : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64
    (BitVec.extractLsb' 0 32 (y 18 + 18446744073709551614#64)))) = a3 at hc
  rw [(hy 0 (by decide)).trans hx0] at hc
  have he : a3.toNat < 39 := by bv_omega
  ihave ⟨%w, %hw, Hw⟩ := perr_tblw (pm := pm) a3.toNat he $$ HB
  rw [perr_k1] at ha3
  have hadr : 1073808880#64 + BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 18 + 18446744073709551614#64)) <<<
      32#6 >>> 29#6 = 1073808876#64 + BitVec.ofNat 64 (4 + 8 * a3.toNat) := by
    rw [ha3]; exact perr_adr a3 hc
  ihave Hw := ptsN_mv hadr.symm $$ Hw
  icases H1 with ⟨%w1, H1⟩
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with H1
  sl_step Hc with Hw
  sl_step Hc
  sl_cases hw0
  · sl_step Hc with H1
    sl_regs y' hy'
    have hP2 : PRegs x y' := hP.of (by
      rw [← hy']
      exact Clobbers.restore (A := 19 :: 1 :: 8 :: 18 :: callerSaved) (by unfold callerSaved; clobbers) rfl
        (by decide) (by unfold callerSaved; decide))
    iapply perr_unk hP2 hg hs (by rw [← hy']; sl_simp) (by rw [← hy']; sl_simp; exact h3) hpe pm hpm $$ Hc HF []
    · imodintro; isplitl []; · iexact HA
      iexact HB
    have hout2 := hout
    ihave HS := Hs
    pmid_close
  rw [(hy 0 (by decide)).trans hx0] at hw0
  have htb := perr_tbl a3.toNat he
  generalize tblN (4 + 8 * a3.toNat) = T at hw htb
  obtain ⟨i, hok, hwe⟩ := perr_w w T hw hw0 htb
  ihave #Hm := perr_cstr (pm := pm) hok $$ HA
  ihave #Hm := cstrQ_mv hwe.symm $$ Hm
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hyz : Clobbers y z (19 :: 1 :: 8 :: 18 :: callerSaved) := by rw [← hz]; unfold callerSaved; clobbers
  have ez0 : z 0 = 0 := by rw [← hz]; sl_simp; exact (hy 0 (by decide)).trans hx0
  have ez1 : z 1 = &perror+0x64#64 := by rw [← hz]; sl_simp
  have ez8 : z 8 = pe := by rw [← hz]; sl_simp
  have ez19 : z 19 = w := by rw [← hz]; sl_simp
  ihave #Hm1 := cstrQ_mv (show w = z 10 by rw [← hz]; sl_simp) $$ Hm
  iapply strlen_spec z g .discard pm hpm _ ez0 Φ $$ Hc Hm1
  iintro - %z1 %⟨hc1, hl1⟩
  rw [ez1]; simp only [BitVec.reduceAnd, BitVec.reduceNot]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z2 hz2
  have hzz2 : Clobbers z z2 [1, 10, 11, 12, 14, 15] := by
    rw [← hz2]; exact Clobbers.trans (hc1.mono (by decide)) (by clobbers)
  have hyz2 : Clobbers y z2 (19 :: 1 :: 8 :: 18 :: callerSaved) :=
    hyz.trans (hzz2.mono (by unfold callerSaved; decide))
  have e0 : z2 0 = 0 := (hyz2 0 (by decide)).trans ((hy 0 (by decide)).trans hx0)
  have e2 : z2 2 = x 2 - 48 := (hyz2 2 (by decide)).trans hy2
  have e1 : z2 1 = &perror+0x74#64 := by rw [← hz2]; sl_simp
  have e10 : z2 10 = pe := by rw [← hz2]; sl_simp; rw [hc1 8 (by decide), ez8]
  have e11 : z2 11 = w := by rw [← hz2]; sl_simp; rw [hc1 19 (by decide), ez19]
  have e12 : z2 12 = BitVec.ofNat 64 (strA i).length := by rw [← hz2]; sl_simp; exact hl1
  ihave Hb := cstrQ_mv e11.symm $$ Hm
  ihave Hb := cstrQ_str $$ Hb
  ihave HFl := fileAt_mv e10.symm $$ HFl
  iapply perr_write (x 2) e0 e2 hsl hsp (by rw [e12]; exact hok.len.symm) hpm (hout.of_same hs) $$ Hc Hs Hos HFl Hb
  iintro %os2 %x3 %pos2 %⟨hc3, hs3⟩ Hs Hos HFl -
  rw [e1]; simp only [BitVec.reduceAnd]
  have hyx3 : Clobbers y x3 (19 :: 1 :: 8 :: 18 :: callerSaved) :=
    hyz2.trans (hc3.mono (by unfold callerSaved; decide))
  have g3' : x3 3 = gpAddr := (hyx3 3 (by decide)).trans h3
  ihave #Hn := perr_nl $$ HA
  sl_step Hc with Hpe
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z3 hz3
  have hyz3 : Clobbers y z3 (19 :: 1 :: 8 :: 18 :: callerSaved) :=
    hyx3.trans (by rw [← hz3]; unfold callerSaved; clobbers)
  have f0 : z3 0 = 0 := (hyz3 0 (by decide)).trans ((hy 0 (by decide)).trans hx0)
  have f2 : z3 2 = x 2 - 48 := (hyz3 2 (by decide)).trans hy2
  have f1 : z3 1 = &perror+0x88#64 := by rw [← hz3]; sl_simp
  have f10 : z3 10 = pe := by rw [← hz3]; sl_simp
  have f11 : z3 11 = &"Unknown error %d\n"+0x10#64 := by rw [← hz3]; sl_simp
  have f12 : z3 12 = 1#64 := by
    rw [← hz3]; sl_simp; rw [(hyx3 0 (by decide)).trans ((hy 0 (by decide)).trans hx0)]; rfl
  have hpz : z2 10 = z3 10 := e10.trans f10.symm
  ihave HFl := fileAt_mv hpz $$ HFl
  ihave Hn := bytesQ_mv f11.symm $$ Hn
  iapply perr_write (x 2) f0 f2 hsl hsp (by rw [f12]; rfl) hpm ((hout.of_same hs).of_same hs3) $$ Hc Hs Hos HFl Hn
  iintro %os3 %x4 %pos3 %⟨hc4, hs4⟩ Hs Hos HFl -
  rw [f1]; simp only [BitVec.reduceAnd]
  have hyx4 : Clobbers y x4 (19 :: 1 :: 8 :: 18 :: callerSaved) :=
    hyz3.trans (hc4.mono (by unfold callerSaved; decide))
  have g2 : x4 2 = x 2 - 48 := (hyx4 2 (by decide)).trans hy2
  have g3 : x4 3 = gpAddr := (hyx4 3 (by decide)).trans h3
  ihave HFl := fileAt_mv f10 $$ HFl
  icases HFl with ⟨%hfp, Hfd, Hu, Haf, Herr, Hpos, Hbuf⟩
  sl_step Hc with Hpe
  sl_step Hc with H1
  sl_step Hc with Haf
  sl_step Hc
  sl_regs y' hy'
  have r1 : Clobbers y (updX x4 10 pe) (19 :: 1 :: 8 :: 18 :: callerSaved) :=
    hyx4.trans (by unfold callerSaved; clobbers)
  have r2 : Clobbers y (updX (updX x4 10 pe) 19 (y 19)) (1 :: 8 :: 18 :: callerSaved) :=
    Clobbers.restore r1 rfl (by decide) (by unfold callerSaved; decide)
  have hP2 : PRegs x y' := hP.of (by rw [← hy']; exact r2.trans (by unfold callerSaved; clobbers))
  have e10' : y' 10 = pe := by rw [← hy']; sl_simp
  have hs2 : SameFds os os3 := (hs.trans hs3).trans hs4
  have hout2 : OutFd os fd := hout
  ihave HFl : fileAt pe fd u af pos3 $$ [Hfd Hu Haf Herr Hpos Hbuf]
  · file_close
  ihave HS := Hs
  sl_cases hc
  · iapply perr_ret hP2 hg hs2 $$ Hc
    pmid_close
  · iapply perr_flush hP2 hg hs2 e10' $$ Hc
    pmid_close

theorem cstrQ_open {a : Addr} {dq : DFrac} {p : Perm} {s : List Byte} :
    cstrQ a dq p s ⊣⊢ ⌜0 ∉ s⌝ ∗ bytesQ a dq p (s ++ [0]) := .rfl

omit G in
theorem PRegs.refl_frame {x : Nat → BitVec 64} {v : BitVec 64} (hsl : 1376 ≤ (x 2).toNat)
    (hsp : (x 2).toNat % 16 = 0) (hx0 : x 0 = 0) :
    PRegs x (updX (updX x 2 (x 2 + 18446744073709551568#64)) 18 v) :=
  ⟨by unfold callerSaved; clobbers, by sl_simp; bv_omega, hsl, hsp, hx0⟩

set_option hygiene false in
/-- Jump into `perr_msg` with `hP2` from the prologue state (`Hs`, `H0` … `H5`, `HFl`, `Hpe`, …). -/
macro "perr_to_msg" hs:term:max : tactic => `(tactic| (
  iapply perr_msg hP2 (fun _ _ => rfl) $hs (hP2.1 3 (by decide) ▸ hgp) hpe pm hpm $$ Hc HF HR
  icases HFl with ⟨%fd', %u', %af', %pos', %hout2, HFl⟩
  ihave HS := Hs
  pmid_close))

omit G in
theorem len_ofNat {n : Nat} (h : n < 2 ^ 64) : n = (BitVec.ofNat 64 n).toNat := by
  rw [BitVec.toNat_ofNat]; omega

/-- The `": "` at `&": "`. -/
theorem perr_colon {pm : Perm} :
    bytesQ &rodata+0x13ac#64 .discard pm perrA ⊢ bytesQ &": "#64 .discard pm [58, 32] := by
  iintro H
  ihave H := perr_cstr perr_strs.1 $$ H
  ihave H := cstrQ_str $$ H
  rw [perr_strs.2.2.2.2.1]
  ihave H := bytesQ_mv (b := &": "#64) (by decide) $$ H
  iexact H

theorem slots_six (a : Addr) : slots a 6 ⊢ word8 a ∗ word8 (a + 8) ∗ word8 (a + 8 + 8) ∗ word8 (a + 8 + 8 + 8) ∗
    word8 (a + 8 + 8 + 8 + 8) ∗ word8 (a + 8 + 8 + 8 + 8 + 8) := by
  simp only [slots]; iintro ⟨H0, H1, H2, H3, H4, H5, -⟩; iframe H0 H1 H2 H3 H4 H5

set_option maxHeartbeats 4000000 in
/-- `perror(s)` (`4000d290`): write `"s: <message>\n"` (just `"<message>\n"` if `s` is empty) to `stderr`. -/
theorem perror_spec (hx0 : x 0 = 0) (hsl : 1376 ≤ (x 2).toNat) (hsp : (x 2).toNat % 16 = 0)
    (hgp : x 3 = gpAddr) (hpe : pe ≠ 0) (hps : ps.r = true) (hsn : s.length < 2 ^ 64) (pm : Perm)
    (hpm : pm.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ □ perrRo pm -∗ slots (x 2 - 1376) 172 -∗ osIs os -∗
      (∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt pe fd u af pos) -∗ pRest x pe dqe dqs ps s -∗
      perK x f os pe dqe dqs ps s Φ -∗ WP (AExpr.run ⟨&perror#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #HF #HR HS Hos HFl ⟨Hpe, Her, Hstr, Hbn, Hd⟩ K
  ihave ⟨Hs, H6⟩ := (perr_slots hsl).2 $$ HS
  ihave ⟨H0, H1, ⟨%w2, H2⟩, ⟨%w3, H3⟩, ⟨%w4, H4⟩, ⟨%w5, H5⟩⟩ := slots_six _ $$ H6
  ihave ⟨%we, He⟩ := errno_open $$ Her
  sl_step Hc
  sl_step Hc with H3
  sl_step Hc with H2
  sl_step Hc with H5
  sl_step Hc with H4
  sl_step Hc with He
  ihave Her := errno_intro $$ He
  sl_step Hc
  sl_cases hz
  · sl_regs y hy
    have hP2 : PRegs x y := by rw [← hy]; exact PRegs.refl_frame hsl hsp hx0
    perr_to_msg (SameFds.refl _)
  ihave ⟨%h0, Hb⟩ := cstrQ_open.1 $$ Hstr
  ihave ⟨Hb0, Hbw⟩ := bytesQ_read (s ++ [0]) 0 (x 10) (by simp) $$ Hb
  sl_step Hc with Hb0
  ihave Hb := Hbw $$ Hb0
  ihave Hstr := cstrQ_open.2 $$ [Hb]
  · isplitr; · ipureintro; exact h0
    iexact Hb
  sl_step Hc
  sl_step Hc
  sl_cases hb
  rotate_left
  · sl_regs y hy
    have hP2 : PRegs x y := by
      rw [← hy]; exact (PRegs.refl_frame (v := BitVec.signExtend 64 we) hsl hsp hx0).of (by unfold callerSaved; clobbers)
    perr_to_msg (SameFds.refl _)
  icases H1 with ⟨%w1, H1⟩
  sl_step Hc with H1
  sl_step Hc with Hpe
  sl_step Hc
  sl_regs z hz
  have hxz : Clobbers x z (1 :: 2 :: 8 :: 15 :: 18 :: 19 :: []) := by rw [← hz]; clobbers
  have ez0 : z 0 = 0 := (hxz 0 (by decide)).trans hx0
  have ez10 : z 10 = x 10 := hxz 10 (by decide)
  have ez1 : z 1 = &perror+0xf8#64 := by rw [← hz]; sl_simp
  ihave Hstr := cstrQ_mv ez10.symm $$ Hstr
  iapply strlen_spec z f dqs ps hps s ez0 Φ $$ Hc Hstr
  iintro Hstr %z1 %⟨hc1, hl1⟩
  rw [ez1]; simp only [BitVec.reduceAnd, BitVec.reduceNot]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z2 hz2
  have hxz2 : Clobbers x z2 (1 :: 2 :: 8 :: 18 :: 19 :: callerSaved) :=
    (hxz.mono (by unfold callerSaved; decide)).trans
      (by rw [← hz2]; exact Clobbers.trans (hc1.mono (by unfold callerSaved; decide)) (by unfold callerSaved; clobbers))
  have e0 : z2 0 = 0 := (hxz2 0 (by decide)).trans hx0
  have e2 : z2 2 = x 2 - 48 := by
    rw [← hz2]; sl_simp; rw [hc1 2 (by decide), ← hz]; sl_simp; bv_omega
  have e1 : z2 1 = &perror+0x108#64 := by rw [← hz2]; sl_simp
  have e10 : z2 10 = pe := by rw [← hz2]; sl_simp; rw [hc1 19 (by decide), ← hz]; sl_simp
  have e11 : z2 11 = x 10 := by rw [← hz2]; sl_simp; rw [hc1 8 (by decide), ← hz]; sl_simp
  have e12 : z2 12 = BitVec.ofNat 64 s.length := by rw [← hz2]; sl_simp; exact hl1
  ihave ⟨%h0, Hb⟩ := cstrQ_open.1 $$ Hstr
  ihave ⟨Hb, Hz⟩ := (bytesQ_append s [0] _).1 $$ Hb
  ihave Hb := bytesQ_mv (show z 10 = z2 11 by rw [e11, ez10]) $$ Hb
  icases HFl with ⟨%fd, %u, %af, %pos, %hout, HFl⟩
  ihave HFl := fileAt_mv e10.symm $$ HFl
  iapply perr_write (x 2) e0 e2 hsl hsp (by rw [e12]; exact len_ofNat hsn) hps hout $$ Hc Hs Hos HFl Hb
  iintro %os2 %x3 %pos2 %⟨hc3, hs3⟩ Hs Hos HFl Hb
  ihave Hb := bytesQ_mv (show z2 11 = z 10 by rw [e11, ez10]) $$ Hb
  ihave Hstr := cstrQ_open.2 $$ [Hb Hz]
  · isplitr; · ipureintro; exact h0
    iapply (bytesQ_append s [0] _).2; iframe Hb Hz
  rw [e1]; simp only [BitVec.reduceAnd]
  have hxx3 : Clobbers x x3 (1 :: 2 :: 8 :: 18 :: 19 :: callerSaved) :=
    hxz2.trans (hc3.mono (by unfold callerSaved; decide))
  have g3 : x3 3 = gpAddr := (hxx3 3 (by decide)).trans hgp
  icases HR with ⟨#HA, #HB⟩
  ihave #Hn := perr_colon $$ HA
  sl_step Hc with Hpe
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z3 hz3
  have hxz3 : Clobbers x z3 (1 :: 2 :: 8 :: 18 :: 19 :: callerSaved) :=
    hxx3.trans (by rw [← hz3]; unfold callerSaved; clobbers)
  have f0 : z3 0 = 0 := (hxz3 0 (by decide)).trans hx0
  have f2 : z3 2 = x 2 - 48 := by rw [← hz3]; sl_simp; rw [hc3 2 (by decide), e2]
  have f1 : z3 1 = &perror+0x11c#64 := by rw [← hz3]; sl_simp
  have f10 : z3 10 = pe := by rw [← hz3]; sl_simp
  have f11 : z3 11 = &": "#64 := by rw [← hz3]; sl_simp
  have f12 : z3 12 = 2#64 := by
    rw [← hz3]; sl_simp; rw [(hxx3 0 (by decide)).trans hx0]; rfl
  ihave HFl := fileAt_mv (e10.trans f10.symm) $$ HFl
  ihave Hn := bytesQ_mv f11.symm $$ Hn
  iapply perr_write (x 2) f0 f2 hsl hsp (by rw [f12]; rfl) hpm (hout.of_same hs3) $$ Hc Hs Hos HFl Hn
  iintro %os3 %x4 %pos3 %⟨hc4, hs4⟩ Hs Hos HFl -
  rw [f1]; simp only [BitVec.reduceAnd]
  have hxx4 : Clobbers x x4 (1 :: 2 :: 8 :: 18 :: 19 :: callerSaved) :=
    hxz3.trans (hc4.mono (by unfold callerSaved; decide))
  have g2 : x4 2 = x 2 - 48 := (hc4 2 (by decide)).trans f2
  sl_step Hc with H1
  sl_step Hc
  sl_regs y hy
  have r1 : Clobbers x (updX x4 19 (x 19)) (1 :: 2 :: 8 :: 18 :: callerSaved) :=
    Clobbers.restore hxx4 rfl (by decide) (by unfold callerSaved; decide)
  have hP2 : PRegs x y := by
    rw [← hy]; refine ⟨r1, ?_, hsl, hsp, hx0⟩; sl_simp; exact g2
  ihave HFl : ∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt pe fd u af pos $$ [HFl]
  · iexists fd, u, af, pos3; isplitr; · ipureintro; exact hout
    iapply fileAt_mv f10 $$ HFl
  ihave Hstr := cstrQ_mv ez10 $$ Hstr
  ihave #HR : perrRo pm $$ []
  · isplitl []; · iexact HA
    iexact HB
  perr_to_msg (hs3.trans hs4)

end pp

end JuicySteak.Sep
