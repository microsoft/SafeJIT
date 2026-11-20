/-
`gen_binop.constprop.0` (`0x40d8d0`, `src/x86_64/jit.c` `gen_binop`): shared definitions — the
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


/-- The pool with its two topmost qwords (`emit`'s stacked arguments) exposed. -/
theorem xgbo_top2 {sp : Addr} {va vd : BitVec 64} {l : List (BitVec 64)} (hl : l.length + 2 ≤ 47) :
    xgboPool sp (va :: vd :: l) ⊣⊢ slots (sp - 432) (45 - l.length) ∗
      ptsN (sp - 56 - BitVec.ofNat 64 (8 * (l.length + 2))) (.own 1) rwPerm 8 va ∗
      ptsN (sp - 56 - BitVec.ofNat 64 (8 * (l.length + 2)) + 8#64) (.own 1) rwPerm 8 vd ∗
      xgboStk (sp - 56 - BitVec.ofNat 64 (8 * l.length)) l := by
  have e : sp - 56 - BitVec.ofNat 64 (8 * (l.length + 2)) + 8#64 + 8#64 = sp - 56 - BitVec.ofNat 64 (8 * l.length) := by
    apply BitVec.eq_of_toNat_eq; simp; bv_omega
  simp only [xgboPool, xgboStk, List.length_cons, show 47 - (l.length + 1 + 1) = 45 - l.length by omega,
    show l.length + 1 + 1 = l.length + 2 by omega, e]
  exact .rfl

/-- A call from top of stack `r = sp - 56 - 8 n` (`n ≤ |l|` pushed qwords above the free
slots): the return-address slot `r - 8` and the callee's `k` slots below it. -/
theorem xgbo_call {sp : Addr} {l : List (BitVec 64)} (k : Nat) (hl : l.length + k + 1 ≤ 47) :
    xgboPool sp l ⊢ slots (sp - 56 - BitVec.ofNat 64 (8 * (l.length + 1 + k))) k ∗
      (∃ w : BitVec 64, bytesAt (sp - 56 - BitVec.ofNat 64 (8 * (l.length + 1))) rwPerm (bytesOf 8 w)) ∗
      (slots (sp - 56 - BitVec.ofNat 64 (8 * (l.length + 1 + k))) k -∗
        slots (sp - 56 - BitVec.ofNat 64 (8 * (l.length + 1))) 1 -∗ xgboPool sp l) := by
  iintro H
  ihave ⟨Hs, K⟩ := xgbo_open (k + 1) (by omega) $$ H
  ihave Hs := slots_mv (b := sp - 56 - BitVec.ofNat 64 (8 * (l.length + 1 + k)))
      (by apply BitVec.eq_of_toNat_eq; simp; bv_omega) $$ Hs
  ihave ⟨Hs, H1⟩ := (slots_split (b := sp - 56 - BitVec.ofNat 64 (8 * (l.length + 1))) k 1
    (by apply BitVec.eq_of_toNat_eq; simp; bv_omega)).1 $$ Hs
  ihave ⟨⟨%w, Hw⟩, -⟩ := slots_succ.1 $$ H1
  rw [ptsN_eq_bytes 8 _ w]
  iframe Hs
  isplitl [Hw]
  · iexists w; iexact Hw
  iintro Hs H1
  iapply K
  iapply slots_mv (a := sp - 56 - BitVec.ofNat 64 (8 * (l.length + 1 + k)))
    (by apply BitVec.eq_of_toNat_eq; simp; bv_omega)
  iapply (slots_split (b := sp - 56 - BitVec.ofNat 64 (8 * (l.length + 1))) k 1
    (by apply BitVec.eq_of_toNat_eq; simp; bv_omega)).2
  iframe

section q
variable [J : SafeJIT.Sep.JitModel]

/-- The body resources: the stack, `j->fn`, the OS and the compiler state. -/
def xgboF (sp j p pmp : Addr) (dq : DFrac) (os : OS) (l : List (BitVec 64)) (s : Jit.JS) : IP :=
  iprop(xgboPool sp l ∗ ptsN j dq rwPerm 8 p ∗ xjOs os ∗ xjSt j pmp s)

theorem xgbo_xjB {j pmp : Addr} {s : Jit.JS} :
    xjSt j pmp s ⊢ xjBuf j s.buf ∗ (∀ bs, xjBuf j bs -∗ xjSt j pmp { s with buf := bs }) := xga_xjB

end q

/-- The body registers: `rsp = sp - 56 - 8 n`, `rbx = j`. -/
def xgboR (sp j : Addr) (n : Nat) (f : Regs) : Prop :=
  Cfg f ∧ (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * n) ∧ (f .GPR)[3]! = j

/-- The 49 `call emit` sites. -/
def xgboES : List (BitVec 64) :=
  [0x40d951, 0x40d980, 0x40d9a5, 0x40d9ee, 0x40da7e, 0x40daa2, 0x40dadb, 0x40db35, 0x40db66, 0x40dbc2,
   0x40dc0c, 0x40dc88, 0x40dcc5, 0x40dd8f, 0x40dde1, 0x40de3a, 0x40de5b, 0x40de8f, 0x40df0b, 0x40df34,
   0x40df87, 0x40dfb7, 0x40e08a, 0x40e0ab, 0x40e101, 0x40e11f, 0x40e177, 0x40e192, 0x40e1ea, 0x40e23d,
   0x40e25b, 0x40e2ab, 0x40e2d8, 0x40e2fa, 0x40e3b6, 0x40e40f, 0x40e42a, 0x40e449, 0x40e470, 0x40e4c0,
   0x40e4db, 0x40e509, 0x40e524, 0x40e543, 0x40e561, 0x40e580, 0x40e5cc, 0x40e5fd, 0x40e66c]

end SafeJIT.X86.Sep
