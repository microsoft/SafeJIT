/-
Shared definitions for the proofs of the inlined `put8(j, v)` sites of the x86 JIT emitter
helpers (`src/x86_64/jit.c`): the per-site lemmas keep the callee-saved registers (`xpK`) and the
stack pointer, and hand the extended code buffer (`xjBuf`) to a continuation (`xpPost`).
-/
import SafeJITX86.Jit.Intf.Emitter
import SafeJITX86.Sep.CompState

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The callee-saved registers of `f` are those of `Gr`. -/
def xpK (Gr : Vector (BitVec 64) 16) (f : Regs) : Prop := ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!

/-- The state reached after a `put8` site: configuration, return point (`Np`), stack pointer `s`,
callee-saved registers `Gr`. -/
def xpPost (Gr : Vector (BitVec 64) 16) (s : Addr) (Np : BitVec 64 → Prop) (f : Regs) : Prop :=
  Cfg f ∧ Np (f .RIP) ∧ (f .GPR)[4]! = s ∧ xpK Gr f

variable [G : EngineGS]

theorem xp_gbuf_len {p : Addr} {cap : Nat} {bs : List Byte} :
    gbuf p cap bs ⊢ ⌜bs.length ≤ cap⌝ ∗ gbuf p cap bs := by
  unfold gbuf
  iintro ⟨%rest, %hr, Ho⟩
  isplitr
  · ipureintro; exact hr.1
  iexists rest
  isplitr
  · ipureintro; exact hr
  iexact Ho

/-- Re-close `xjBuf` after a grow path (`cap = nc`). -/
theorem xp_close_grow {P : Regs → Prop} {Ψ : Regs → IP} {A B : IP} {j : Addr} {bs : List Byte}
    {y : Byte} {nc : Nat} (h2 : nc ≤ max 4096 (2 * (bs.length + 1)))
    (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ (∀ f', ⌜P f'⌝ -∗ A -∗ B -∗ xjBuf j (bs ++ [y]) -∗ Ψ f') -∗
      ∀ f' (b' : Addr), ⌜P f'⌝ -∗ A -∗ B -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (bs.length + 1)) -∗
        ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nc) -∗ gbuf b' nc (bs ++ [y]) -∗ Ψ f' := by
  iintro K %f' %b' %hp HA HB Hpb Hlen Hcap Bc
  iapply K $$ %f' %hp HA HB
  unfold xjBuf
  iexists b', nc
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [show (bs ++ [y]).length = bs.length + 1 by simp]
  iframe Hpb Hlen Hcap Bc

/-- Re-close `xjBuf` after an in-place append (`len < cap`). -/
theorem xp_close_room {P : Regs → Prop} {Ψ : Regs → IP} {A B : IP} {j b : Addr} {bs : List Byte}
    {y : Byte} {cap : Nat} (h2 : cap ≤ max 4096 (2 * bs.length)) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ A -∗ B -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗
      (∀ f', ⌜P f'⌝ -∗ A -∗ B -∗ xjBuf j (bs ++ [y]) -∗ Ψ f') -∗
      ∀ f', ⌜P f'⌝ -∗ ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (bs.length + 1)) -∗
        gbuf b cap (bs ++ [y]) -∗ Ψ f' := by
  iintro HA HB Hpb Hcap K %f' %hp Hlen Bc
  iapply K $$ %f' %hp HA HB
  unfold xjBuf
  iexists b, cap
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [show (bs ++ [y]).length = bs.length + 1 by simp]
  iframe Hpb Hlen Hcap Bc

theorem xp_open {j : Addr} {bs : List Byte} :
    xjBuf j bs ⊢ ∃ (b : Addr) (cap : Nat), ⌜cap ≤ max 4096 (2 * bs.length) ∧ bs.length < 2 ^ 29⌝ ∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b ∗ ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) ∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ gbuf b cap bs := by
  unfold xjBuf; exact .rfl

theorem xp_emitB_len (pfx w opc reg : Nat) (mem : Bool) (rm : Nat) (disp : Int) :
    (SafeJIT.X86.Jit.emitB pfx w opc reg mem rm disp).length ≤ 10 := by
  cases mem <;> simp only [SafeJIT.X86.Jit.emitB, SafeJIT.X86.Jit.memB, List.length_append,
    apply_ite List.length, List.length_cons, List.length_nil, Bool.not_true, Bool.not_false,
    SafeJIT.X86.Jit.le32] <;> (repeat' split) <;> omega

theorem xp_byte (code : List Byte) (y : Byte) : code ++ [y] = code ++ bytesOf 1 y := by
  simp only [bytesOf, List.append_cancel_left_eq, List.cons.injEq, _root_.and_true]; bv_decide

end SafeJIT.X86.Sep
