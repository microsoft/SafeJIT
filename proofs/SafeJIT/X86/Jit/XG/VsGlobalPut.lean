import SafeJIT.X86.Jit.XGenBuf
import SafeJIT.X86.Jit.XG.Arr
import SafeJIT.X86.Jit.XG.Put8
import SafeJIT.X86.Jit.Intf.XGenLeaf
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.CompState

/-! Shared definitions for the inlined `put8` sites of `gen_get_global` / `gen_set_global`
(`emit_abs`, inlined): continuation-passing site lemmas keep `rsp`, `rbx = j` and the
callee-saved registers other than `rbx`/`rbp` (`vsarith_gR`); the `put32` loop additionally
tracks `ebp = 8 i` (`vsarith_gL`). -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem vsarith_cs_ne {k : Nat} (hk : k ∈ calleeSaved) :
    k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 4 ∧ k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 9 ∧ k ≠ 10 ∧ k ≠ 11 := by
  simp [calleeSaved] at hk; omega

/-- The registers between two `put8` sites. -/
def vsarith_gR (c j : Addr) (V : Vector (BitVec 64) 16) (rip : Addr) (f : Regs) : Prop :=
  Cfg f ∧ f .RIP = rip ∧ (f .GPR)[4]! = c ∧ (f .GPR)[3]! = j ∧
    ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = V[i]!

/-- The registers at the head of iteration `i` of the `put32` loop (`hd`; after it `ex`),
`t` the temporary. -/
def vsarith_gL (c j : Addr) (V : Vector (BitVec 64) 16) (t : Nat) (hd ex : Addr) (i : Nat) (f : Regs) : Prop :=
  Cfg f ∧ f .RIP = (if i < 4 then hd else ex) ∧ (f .GPR)[4]! = c ∧ (f .GPR)[3]! = j ∧
    (f .GPR)[5]! = BitVec.ofNat 64 (8 * i) ∧ ∀ k ∈ calleeSaved, k ≠ 3 → k ≠ 5 → k ≠ t → (f .GPR)[k]! = V[k]!

/-- Byte `i` of the low 32 bits of `x`. -/
def vsarith_gB (x : BitVec 64) (i : Nat) : Byte := (x.setWidth 32 >>> (8 * i)).setWidth 8

/-- The bytes iterations `i..3` append. -/
def vsarith_gBs (x : BitVec 64) (i : Nat) : List Byte := (List.range' i (4 - i)).map (vsarith_gB x)

theorem vsarith_gBs_succ {x : BitVec 64} {i : Nat} (hi : i < 4) :
    vsarith_gBs x i = vsarith_gB x i :: vsarith_gBs x (i + 1) := by
  obtain _ | _ | _ | _ | i := i <;> first | rfl | omega

theorem vsarith_gBs_le32 (x : BitVec 64) : vsarith_gBs x 0 = Jit.le32 (x.setWidth 32) := by
  simp only [vsarith_gBs, vsarith_gB, Jit.le32, List.range', List.map]
  refine List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_, rfl⟩⟩⟩⟩ <;>
    bv_decide

/-- The closure of `xg8_open`. -/
abbrev vsarith_gCl (e : XGEnv) (m : Nat) (c : Addr) (s : Jit.JS) : IP :=
  iprop(∀ bs, ⌜s.buf.length ≤ bs.length⌝ -∗ slots (c - 152) 19 -∗ xjOs e.os -∗ xjBuf e.j bs -∗
    xgW e m c { s with buf := bs })

/-- The continuation of a site appending `bs`. -/
abbrev vsarith_gK (e : XGEnv) (Φ : Byte → IP) (E : CoPset) (m : Nat) (c : Addr) (P : Regs → Prop)
    (s : Jit.JS) (bs : List Byte) : IP :=
  iprop(∀ f', ⌜P f'⌝ -∗ xgW e m c { s with buf := s.buf ++ bs } -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

end SafeJIT.X86.Sep
