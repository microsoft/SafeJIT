/-
The classification of the model's memory access kinds (originally from
xv6iris's `MachCSL/TsoMem.lean`, https://github.com/mit-pdos/xv6iris at
d4f20820, MIT; see `LICENSE` in this directory), over sail-riscv's
`access_kind`.
-/
import LeanRV64D.Defs

namespace MachCSL

open LeanRV64D

/-! ## Access kinds -/

/-- The architecture-specific access kind of the RISC-V model. -/
abbrev AK := access_kind

/-- An exclusive or read-modify-write access (LR, SC, AMO). -/
def akExcl : AK → Bool
  | .AK_Read (_, .LoadReserved _) | .AK_Read (_, .Atomic _)
  | .AK_Write (_, .StoreConditional _) | .AK_Write (_, .Atomic _) => true
  | _ => false

/-- An instruction fetch. -/
def akIfetch : AK → Bool
  | .AK_Read (_, .InstructionFetch _) => true
  | _ => false

/-- The access kind of an instruction fetch. -/
abbrev akFetch : AK := .AK_Read (.Read_plain, .InstructionFetch ())

end MachCSL
