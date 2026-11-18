/-
`gen_binop.constprop.0` (`0x40a3d0`, `src/x86_64/jit.c` `gen_binop`): shared definitions — the
code, the body stack (`xgboPool`) and the body resources (`xgboF`).
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.PutBase
import SafeJITX86.Jit.Intf.XGen
import SafeJITX86.Jit.XhGuardArrayBase
import SafeJITX86.Jit.XhElemAddr
import SafeJITX86.Jit.XhGenBinopCode

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] {E : CoPset} {Φ : Byte → IP}

/-- Pushed qwords, the most recent (lowest address) first. -/
def xgboStk : Addr → List (BitVec 64) → IP
  | _, [] => emp
  | a, v :: l => iprop(ptsN a (.own 1) rwPerm 8 v ∗ xgboStk (a + 8#64) l)

/-- The body stack below the body `rsp = sp - 56`: the qwords `l` pushed (for `emit`'s stacked
arguments), and free slots down to `sp - 432`. -/
def xgboPool (sp : Addr) (l : List (BitVec 64)) : IP :=
  iprop(slots (sp - 432) (47 - l.length) ∗ xgboStk (sp - 56 - BitVec.ofNat 64 (8 * l.length)) l)

theorem xgbo_pool_nil (sp : Addr) : xgboPool sp [] ⊣⊢ slots (sp - 432) 47 := by
  unfold xgboPool xgboStk; simp only [List.length_nil, Nat.sub_zero]; exact sep_emp

/-- A push: the slot below the top. -/
theorem xgbo_push {sp : Addr} {l : List (BitVec 64)} (hl : l.length < 47) :
    xgboPool sp l ⊢ (∃ w : BitVec 64, bytesAt (sp - 56 - BitVec.ofNat 64 (8 * (l.length + 1))) rwPerm (bytesOf 8 w)) ∗
      (∀ v : BitVec 64, bytesAt (sp - 56 - BitVec.ofNat 64 (8 * (l.length + 1))) rwPerm (bytesOf 8 v) -∗
        xgboPool sp (v :: l)) := by
  unfold xgboPool
  iintro ⟨Hs, Hk⟩
  have e : 47 - l.length = (46 - l.length) + 1 := by omega
  rw [e]
  ihave ⟨Hs, H1⟩ := (slots_split (b := sp - 56 - BitVec.ofNat 64 (8 * (l.length + 1))) (46 - l.length) 1
    (by apply BitVec.eq_of_toNat_eq; simp; bv_omega)).1 $$ Hs
  ihave ⟨⟨%w, Hw⟩, -⟩ := slots_succ.1 $$ H1
  rw [ptsN_eq_bytes 8 _ w]
  isplitl [Hw]
  · iexists w; iexact Hw
  iintro %v Hv
  ihave Hv := ptsN_of_bytes $$ Hv
  simp only [List.length_cons, show 47 - (l.length + 1) = 46 - l.length by omega]
  iframe Hs
  simp only [xgboStk]
  iframe Hv
  have e2 : sp - 56 - BitVec.ofNat 64 (8 * (l.length + 1)) + 8#64 = sp - 56 - BitVec.ofNat 64 (8 * l.length) := by
    apply BitVec.eq_of_toNat_eq; simp; bv_omega
  rw [e2]; iexact Hk

/-- A pop (or `add rsp, 8`): the top qword. -/
theorem xgbo_pop {sp : Addr} {v : BitVec 64} {l : List (BitVec 64)} (hl : l.length < 47) :
    xgboPool sp (v :: l) ⊢ bytesAt (sp - 56 - BitVec.ofNat 64 (8 * (l.length + 1))) rwPerm (bytesOf 8 v) ∗
      (∀ w : BitVec 64, bytesAt (sp - 56 - BitVec.ofNat 64 (8 * (l.length + 1))) rwPerm (bytesOf 8 w) -∗
        xgboPool sp l) := by
  simp only [xgboPool, xgboStk, List.length_cons, show 47 - (l.length + 1) = 46 - l.length by omega]
  iintro ⟨Hs, Hv, Hk⟩
  rw [ptsN_eq_bytes 8 _ v]
  have e2 : sp - 56 - BitVec.ofNat 64 (8 * (l.length + 1)) + 8#64 = sp - 56 - BitVec.ofNat 64 (8 * l.length) := by
    apply BitVec.eq_of_toNat_eq; simp; bv_omega
  rw [e2]
  iframe Hv
  iintro %w Hw
  ihave Hw := ptsN_of_bytes $$ Hw
  ihave Hw := slots_of_ptsN $$ Hw
  ihave Hs := slots_cat (b := sp - 56 - BitVec.ofNat 64 (8 * (l.length + 1))) (46 - l.length) 1
    (by apply BitVec.eq_of_toNat_eq; simp; bv_omega) $$ Hs Hw
  rw [show 46 - l.length + 1 = 47 - l.length by omega]
  iframe

theorem xgbo_drop {sp : Addr} {v : BitVec 64} {l : List (BitVec 64)} (hl : l.length < 47) :
    xgboPool sp (v :: l) ⊢ xgboPool sp l := by
  iintro H
  ihave ⟨Hv, K⟩ := xgbo_pop hl $$ H
  iapply K $$ %v Hv

/-- The callee's slots below the top (`n` of them, the lowest at `sp - 56 - 8 (|l| + n)`). -/
theorem xgbo_open {sp : Addr} {l : List (BitVec 64)} (n : Nat) (hl : l.length + n ≤ 47) :
    xgboPool sp l ⊢ slots (sp - 56 - BitVec.ofNat 64 (8 * (l.length + n))) n ∗
      (slots (sp - 56 - BitVec.ofNat 64 (8 * (l.length + n))) n -∗ xgboPool sp l) := by
  unfold xgboPool
  iintro ⟨Hs, Hk⟩
  have e : 47 - l.length = (47 - l.length - n) + n := by omega
  rw [e]
  ihave ⟨Hs, H1⟩ := (slots_split (b := sp - 56 - BitVec.ofNat 64 (8 * (l.length + n))) (47 - l.length - n) n
    (by apply BitVec.eq_of_toNat_eq; simp; bv_omega)).1 $$ Hs
  iframe H1
  iintro H1
  ihave Hs := slots_cat (b := sp - 56 - BitVec.ofNat 64 (8 * (l.length + n))) (47 - l.length - n) n
    (by apply BitVec.eq_of_toNat_eq; simp; bv_omega) $$ Hs H1
  iframe

section q
variable [J : SafeJIT.Sep.JitModel]

/-- The body resources: the stack, `j->fn`, the OS and the compiler state. -/
def xgboF (sp j p pmp : Addr) (dq : DFrac) (os : OS) (l : List (BitVec 64)) (s : Jit.JS) : IP :=
  iprop(xgboPool sp l ∗ ptsN j dq rwPerm 8 p ∗ xjOs os ∗ xjSt j pmp s)

end q

end SafeJIT.X86.Sep
