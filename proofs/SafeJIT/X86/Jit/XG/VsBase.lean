import SafeJIT.X86.Jit.XGenBuf
import SafeJIT.X86.Jit.XG.Arr
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.CompState

/-! Shared facts for the virtual-stack / register-local generators (VSCORE): the rodata
tables `pool[]` (`0x419dd0`) and the local registers (`0x419de0`). -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem vscore_loc_has : ∀ l, l < 4 →
    RoHas (BitVec.ofNat 64 (0x419de0 + 4 * l)) (bytesOf 4 (BitVec.ofNat 32 (Jit.locReg l))) := by
  intro l hl
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> decide +kernel

theorem vscore_pool_has : ∀ k, k < 4 →
    RoHas (BitVec.ofNat 64 (0x419dd0 + 4 * k)) (bytesOf 4 (BitVec.ofNat 32 (Jit.pool.getD k 0))) := by
  intro k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> decide +kernel

theorem vscore_locReg_lt (l : Nat) : Jit.locReg l < 16 := by
  unfold Jit.locReg Jit.locRegs
  rcases l with _ | _ | _ | _ | l <;> simp [Jit.R12, Jit.R13, Jit.R14, Jit.R15]

theorem vscore_preg_lt (k : Nat) : Jit.preg k < 16 := by
  unfold Jit.preg Jit.pool
  have : k % Jit.NPOOL < 4 := Nat.mod_lt _ (by decide)
  rcases h : k % Jit.NPOOL with _ | _ | _ | _ | m <;> simp [Jit.RSI, Jit.RDI, Jit.R8, Jit.R9] <;> omega

variable [G : EngineGS]

theorem vscore_loc_ro {pm : Perm} {l : Nat} (hl : l < 4) :
    rtCtx pm ⊢ bytesQ (BitVec.ofNat 64 (0x419de0 + 4 * l)) .discard pm
      (bytesOf 4 (BitVec.ofNat 32 (Jit.locReg l))) :=
  rtCtx_ro.trans (roImg_bytes (vscore_loc_has l hl))

theorem vscore_pool_ro {pm : Perm} {k : Nat} (hk : k < 4) :
    rtCtx pm ⊢ bytesQ (BitVec.ofNat 64 (0x419dd0 + 4 * k)) .discard pm
      (bytesOf 4 (BitVec.ofNat 32 (Jit.pool.getD k 0))) :=
  rtCtx_ro.trans (roImg_bytes (vscore_pool_has k hk))

end SafeJIT.X86.Sep
