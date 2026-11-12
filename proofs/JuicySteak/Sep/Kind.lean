/-
The kinds of heap objects.  They are defined before `Sep.Res` because the
resource algebra of a juicy proof includes the ghost map of the heap.
-/
import JuicySteak.Sep.Bytecode
import JuicySteak.Proc.Mem

namespace JuicySteak.Sep
open JuicySteak.Proc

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
  /-- the inline caches of its property accesses, and their property names -/
  icsP : Addr
  ics : List Nat
  deriving DecidableEq

inductive Kind where
  /-- an immutable string with contents `cs` -/
  | str (cs : List Byte)
  | arr
  /-- a bytecode function -/
  | fn (fi : FnInfo)
  | nat
  /-- a plain object, with a hidden class (shape) -/
  | obj
  deriving DecidableEq

end JuicySteak.Sep
