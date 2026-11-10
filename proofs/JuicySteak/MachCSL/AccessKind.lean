/-
Copied from xv6iris's `MachCSL/TsoMem.lean` (https://github.com/mit-pdos/xv6iris
at d4f20820, MIT; see `LICENSE` in this directory), trimmed to the
classification of the model's memory access kinds.
-/
import LeanRV64D.Defs

namespace MachCSL

open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D

/-! ## Access kinds -/

/-- The architecture-specific access kind of the RISC-V model. -/
abbrev AK := Access_kind RISCV_strong_access

/-- An exclusive or read-modify-write access. -/
def akExcl : AK → Bool
  | .AK_explicit e => match e.variety with | .AV_plain => false | _ => true
  | .AK_arch a => match a.variety with | .AV_plain => false | _ => true
  | _ => false

/-- An instruction fetch. -/
def akIfetch : AK → Bool
  | .AK_ifetch _ => true
  | _ => false

end MachCSL
