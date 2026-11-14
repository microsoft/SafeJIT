import SafeJIT.Holds
import SafeJIT.Sep.Intf.MainTail

/-! The interface of `SafeJIT.Sep.MainSpec`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

section spec
variable {Φ : Byte → IP}

/-- `main` (`4000017c`). -/
spec_theorem main_spec {x f : Nat → BitVec 64} {pm : Perm} {args : List (Addr × List Byte)} {fd0 af0 : BitVec 32}
    {pos0 : Nat} (hx0 : x 0 = 0) (hra : x 1 = &__libc_start_main+0x10#64) (hsp : (x 2).toNat % 16 = 0)
    (hsl : 8 * mtW + 112 ≤ (x 2).toNat) (hgp : x 3 = gpAddr)
    (h10 : x 10 = BitVec.signExtend 64 ((BitVec.ofNat 64 args.length).extractLsb' 0 32))
    (hav : (x 11).toNat % 8 = 0) (hab : (x 11).toNat + 8 * (args.length + 1) < 2 ^ 64)
    (hlen : args.length < 2 ^ 31) (hnd : ∀ a ∈ args.drop 1, ¬ Dbg a.2) :
    ⊢ □ VC -∗ □ CP -∗ □ rtCtx pm -∗ □ (∀ b, Φ b) -∗ □ perrRo pm -∗ □ argvAt (x 11) args -∗
      optSt -∗ optRest -∗ vmVars -∗ fileAt fopenSlot fd0 0 af0 pos0 -∗ rtWorld -∗ globalsInv -∗
      cpVars -∗ joinSt 0 -∗ cdIs 0 -∗ slots (x 2 - 112 - BitVec.ofNat 64 (8 * mtW)) mtW -∗
      slots (x 2 - 112) 14 -∗ WP (AExpr.run ⟨&main#64, x, f⟩) {{ Φ }}

end spec

end SafeJIT.Sep
