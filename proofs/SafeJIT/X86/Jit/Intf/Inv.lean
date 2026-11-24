import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Jit.Traj
import SafeJIT.X86.Jit.Emit
import SafeJIT.X86.Sep.Call
import SafeJIT.X86.Sep.Intf.VmCall

/-! The interface of the invariant of x86 JIT code (`SafeJIT.X86.Jit.Inv`): the definitions the
per-opcode proofs share, and the specifications of the code's exits.

# The invariant of x86 JIT code

As on RV64 (`SafeJIT.Jit.Intf.Inv`): while the JIT code of a call runs, the registers hold the
pinned values the prologue set up (`XPin`), the locals 0–3 live in `r12`–`r15` (`XLocOk`; their
frame slots are stale), and the top stack slots from the pending base `pb` on may be pending:
held in a pool register, a copy of a local or a constant (`XPendAt`, `xjResP`); the frame in
memory holds the other slots. The
compiler's type facts hold of the values (`xtyOk`); the code relies on the `AT_ARRAY` and
`AT_BOOL` facts to omit guards.

The JIT code runs on `jit_enter`'s stack: `jit_enter` tail-jumps into the prologue with `rsp = sp`
pointing at its caller's return address `ra`. The prologue pushes the six callee-saved
registers it pins (`rbx rbp r12 r13 r14 r15`, at `sp - 8` … `sp - 48`) and pads by one word, so
`rsp = sp - 56` (16-byte aligned) while the code runs; helpers are called with `call [disp32]`
on the native stack below (`xjStk`). The epilogue pops them and `ret`s to `ra`.

**Code facts.** Branch offsets are `rel32` fields patched after emission (`patchTo`), so the
final code (`(compile i).buf`) differs from a state's buffer at the `rel32` fields of the jumps
to bytecode pcs (`fix`, patched to `xjLab`) and of the pending guards (patched to the step's
deopt stub `q`). `XCF i q s s'` says what the final code holds in the code emitted from `s` to
`s'` within a step.

**The per-opcode obligation.** `XSS ε Φ m` specifies the code of step `m` of the main loop. The
code of an instruction (`genInsn`, from the state `s`) is specified by lemmas of the shape

```
(hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length) (hls : ls.length = ε.i.fc.nlocals)
(hs : XStW s) (hc : XCF ε.i q s (jexec (genInsn pc op d) ε.i s).2) :
⊢ xjCtx ε Φ -∗ xjKF ε Φ (jexec (genInsn pc op d) ε.i s).2 n' -∗ [▷ xjKJ ε Φ t s.head -∗]
  [xjKD ε Φ q (jexec (genInsn pc op d) ε.i s).2 ls st -∗] xtyOk s ls st -∗ xjRes ε Φ ls st -∗
  ▷ VC -∗ WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }}
```

(falling through to the end of the instruction's code with `n'` stack entries, jumping to the
code of bytecode `t`, or deoptimizing through the stub `q`; instructions calling back into the
VM take `∀ HG1, xjCtx (HG := HG1) ε Φ -∗ xjKF (HG := HG1) …` instead of `xjKF …`). Virtual
instructions (which may keep their operands and results pending) take `xjResP ε Φ s.pkind s.parg
s.pb f ls st`, `xjKFP` and `xjKDP … s …` instead (the stub materializes the slots pending at the
start `s`). -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## Code facts -/

/-- The jumps to bytecode pcs have their `rel32` fields inside the code, at increasing
positions. -/
def xjFixW (s : JS) : Prop :=
  (∀ f ∈ s.fix, f.1 + 4 ≤ s.buf.length) ∧ (s.fix.map Prod.fst).Pairwise (· < ·)

/-- The loop heads recorded in `s` lie in its code. -/
def xjHB (s : JS) : Prop := ∀ t, s.head.getD t (-1) ≤ s.buf.length

/-- Well-formedness of the states within a step: also the pending guards' `rel32` fields and
the loop heads are inside the code. -/
def XStW (s : JS) : Prop := xjFixW s ∧ (∀ g ∈ s.guards, g + 4 ≤ s.buf.length) ∧ xjHB s

/-- Byte `k` of the code lies in the `rel32` field at `a`. -/
abbrev xjIn32 (a k : Nat) : Prop := a ≤ k ∧ k < a + 4

/-- What the final code holds at byte `k` of the code emitted so far (state `s`) in a step of
the main loop whose deopt stub starts at `q`: the byte of `s`, unless it is in the `rel32` field
of a jump to a bytecode pc (patched to its code) or of a pending guard (patched to the stub). -/
def XCd (i : JIn) (q : Nat) (s : JS) (k : Nat) : Prop :=
  k < (compile i).buf.length ∧
  (∀ a t, (a, t) ∈ s.fix → xjIn32 a k → 0 ≤ (xjLoopEnd i).pcMap.getD t (-1) ∧
      (compile i).buf.getD k 0 = (le32 (relTo a (xjLab i t))).getD (k - a) 0) ∧
  ((∀ a t, (a, t) ∈ s.fix → ¬ xjIn32 a k) → ∀ g ∈ s.guards, xjIn32 g k →
      (compile i).buf.getD k 0 = (le32 (relTo g q)).getD (k - g) 0) ∧
  ((∀ a t, (a, t) ∈ s.fix → ¬ xjIn32 a k) → (∀ g ∈ s.guards, ¬ xjIn32 g k) →
      (compile i).buf.getD k 0 = s.buf.getD k 0)

/-- The code facts for the code emitted from `s` to `s'` (which has not failed). -/
def XCF (i : JIn) (q : Nat) (s s' : JS) : Prop :=
  s'.failed = false ∧ ∀ k, s.buf.length ≤ k → k < s'.buf.length → XCd i q s' k

/-! ## The environment and the registers -/

/-- The parameters of an activation of JIT code. -/
structure XJEnv where
  i : JIn
  /-- the code -/
  B : Addr
  /-- the frame, its function and its VM stack (of `N` words, at `a`) -/
  fr : Addr
  p : Addr
  fi : FnInfo
  a : Addr
  N : Nat
  /-- `rsp` when the prologue starts (it points at the return address `ra`, owned with
  `dq`/`pr`), and the general registers then -/
  sp : Addr
  ra : Addr
  dq : DFrac
  pr : Perm
  Gr : Vector (BitVec 64) 16
  /-- the mask of the weakest preconditions -/
  msk : CoPset
  nj : Nat
  d : Nat
  pm : Perm
  /-- `vm_stack_end` and the options' bytes -/
  Ee : Addr
  ob : List Byte
  /-- the roots below the frame: the VM stack from `Bl` up to `a` -/
  Bl : Addr
  rs : List (BitVec 64)

/-- The native stack of the activation below `sp`: `jit_enter`'s budget. -/
abbrev xjW (ε : XJEnv) : Nat := jeW + vcW ε.nj (ε.d + 1)

/-- The pinned registers while JIT code runs: `rsp` below the saved registers, `rbx` the VM
stack, `rbp` the frame. -/
def XPin (ε : XJEnv) (f : Regs) : Prop :=
  Cfg f ∧ (f .GPR)[RSP]! = ε.sp - 56#64 ∧ (f .GPR)[R_SLOTS]! = ε.a ∧ (f .GPR)[R_FRAME]! = ε.fr

/-- The register locals `r12`–`r15` hold the first `NLREG` locals `ls`. -/
def XLocOk (f : Regs) (ls : List (BitVec 64)) : Prop :=
  ∀ j v, j < NLREG → ls[j]? = some v → (f .GPR)[locReg j]! = v

/-- The registers while JIT code runs with the locals `ls`. -/
def XRegsOk (ε : XJEnv) (f : Regs) (ls : List (BitVec 64)) : Prop := XPin ε f ∧ XLocOk f ls

theorem xlocReg_cases {j : Nat} (h : j < NLREG) :
    locReg j = R12 ∨ locReg j = R13 ∨ locReg j = R14 ∨ locReg j = R15 := by
  unfold NLREG at h
  rcases j with _ | _ | _ | _ | j
  all_goals first | (simp [locReg, locRegs]; done) | omega

theorem xlocReg_ge {j : Nat} (h : j < NLREG) : 12 ≤ locReg j ∧ locReg j < 16 := by
  rcases xlocReg_cases h with e | e | e | e <;> rw [e] <;> decide

theorem XLocOk.agree {f g : Regs} {ls : List (BitVec 64)} (h : XLocOk f ls)
    (hg : ∀ r, 12 ≤ r → r < 16 → (g .GPR)[r]! = (f .GPR)[r]!) : XLocOk g ls :=
  fun j v hj hv => by rw [hg _ (xlocReg_ge hj).1 (xlocReg_ge hj).2]; exact h j v hj hv

/-! ## The pending stack slots -/

/-- The value of the pending slot `k` of the given kind. -/
def xpval (f : Regs) (ls : List (BitVec 64)) (k kind : Nat) (a : BitVec 64) : BitVec 64 :=
  if kind = P_REG then (f .GPR)[preg k]! else if kind = P_LOCAL then ls.getD a.toNat 0 else constVal a

/-- The slots `[pb, st.length)` of the stack `st` are pending, as `pk`/`pa` say. -/
def XPendAt (pk : List Nat) (pa : List (BitVec 64)) (pb : Nat) (f : Regs)
    (ls st : List (BitVec 64)) : Prop :=
  st.length ≤ pb + NPOOL ∧ ∀ k, pb ≤ k → k < st.length →
    st[k]? = some (xpval f ls k (pk.getD k 0) (pa.getD k 0)) ∧
    (pk.getD k 0 = P_LOCAL → (pa.getD k 0).toNat < ls.length)

/-- The pending state `s` at the start of an instruction's code with `d` stack entries: at most
two of them pending (`genBody` flushes the others), none if the instruction is not virtual, and
room for the pending kinds and arguments of every slot. -/
structure XVOk (i : JIn) (s : JS) (d : Nat) : Prop where
  pb : d ≤ s.pb + 2
  nv : s.virt = false → d ≤ s.pb
  pk : i.fc.maxStack ≤ s.pkind.length
  pa : i.fc.maxStack ≤ s.parg.length

section
variable [G : EngineGS] [HG : HeapGS]

/-! ## Type facts -/

/-- An array value. -/
def xarrV (v : BitVec 64) : IP := iprop(⌜v >>> 48 = 0xFFFC#64⌝ ∗ objAt (v &&& ptrMask) .arr)
instance {v} : Persistent (xarrV (G := G) (HG := HG) v) := by unfold xarrV; infer_instance
/-- What the compiler's type `t` says about the value `v`. -/
def xtyV (t : Nat) (v : BitVec 64) : IP :=
  iprop((if t = AT_ARRAY then xarrV v else emp) ∗ ⌜t = AT_BOOL → v = V_TRUE ∨ v = V_FALSE⌝)
instance {t v} : Persistent (xtyV (G := G) (HG := HG) t v) := by
  unfold xtyV; split <;> infer_instance
/-- The type facts of the compiler state `s` about the locals `ls` and the stack `st`. -/
def xtyOk (s : JS) (ls st : List (BitVec 64)) : IP := iprop(
  ⌜∀ k < st.length, 0 ≤ s.ssrc.getD k (-1) → st[k]? = ls[(s.ssrc.getD k (-1)).toNat]?⌝ ∗
  □ (∀ k v, ⌜st[k]? = some v⌝ → xtyV (s.stype.getD k 0) v) ∗
  □ (∀ j v, ⌜ls[j]? = some v⌝ → xtyV (s.ltype.getD j 0) v))
instance {s ls st} : Persistent (xtyOk (G := G) (HG := HG) s ls st) := by
  unfold xtyOk; infer_instance
/-- The type facts `lt` about the locals `ls`. -/
def xltV (lt : List Nat) (ls : List (BitVec 64)) : IP :=
  iprop(□ (∀ j v, ⌜ls[j]? = some v⌝ → xtyV (lt.getD j 0) v))
instance {lt ls} : Persistent (xltV (G := G) (HG := HG) lt ls) := by
  unfold xltV; infer_instance
theorem xtyOk_ltV {s : JS} {ls st} : xtyOk (G := G) (HG := HG) s ls st ⊢ xltV s.ltype ls := by
  unfold xtyOk xltV; iintro ⟨-, -, #H⟩; iexact H

/-! ## The resources -/

/-- Words `vs` from `a` on. -/
def xwds : Addr → List (BitVec 64) → IP
  | _, [] => emp
  | a, v :: vs => iprop(ptsN a (.own 1) rwPerm 8 v ∗ xwds (a + 8#64) vs)

/-- The saved registers, as the prologue pushed them: `r15` at `sp - 48` … `rbx` at `sp - 8`. -/
def xjSaved (ε : XJEnv) : IP :=
  xwds (ε.sp - 48#64) (savedRegs.reverse.map fun r => ε.Gr[r]!)

/-- The native stack below the saved registers and the padding word (`rsp = sp - 56` on). -/
def xjStk (ε : XJEnv) : IP :=
  slots (ε.sp - BitVec.ofNat 64 (8 * xjW ε)) (xjW ε - 7)

/-- What `jit_enter` hands back in the heap epoch `HG'`: `0` with a valid value in `fr->ret`, or
`1` with a consistent interpreter state in the frame (`jeQ`'s alternatives). -/
def xjOut (ε : XJEnv) (HG' : HeapGS) (f' : Regs) : IP := iprop(
  (⌜(f' .GPR)[0]!.setWidth 32 = 0⌝ ∗ ptsN ε.fr (.own 1) rwPerm 8 ε.p ∗
      ptsN (ε.fr + 8) (.own 1) rwPerm 8 ε.a ∗ anyBytes (ε.fr + 16) 8 ∗
      (∃ r : BitVec 64, ptsN (ε.fr + 24) (.own 1) rwPerm 8 r ∗ □ valOk (HG := HG') r) ∗ slots ε.a ε.N) ∨
    (⌜(f' .GPR)[0]!.setWidth 32 = 1⌝ ∗ ∃ pc' ls' st' n', ⌜pc' < ε.fi.fc.len ∧
      ls'.length + st'.length + n' = ε.N⌝ ∗ frameAt (HG := HG') ε.fr ε.p ε.fi ε.a pc' ls' st' n'))

/-- The continuation of the JIT code: `jit_enter`'s, in any later heap epoch that kept the
roots `ε.rs`. -/
def xjKont (ε : XJEnv) (Φ : Byte → IP) : IP := iprop(
  ∀ (HG' : HeapGS) (f' : Regs), ⌜XRet ε.Gr ε.sp ε.ra f'⌝ -∗ epT HG HG' ε.rs -∗
    vstk (HG := HG') ε.Bl ε.rs -∗ slots (ε.sp - BitVec.ofNat 64 (8 * xjW ε)) (xjW ε) -∗
    vmWorld (HG := HG') ε.nj (ε.d + 1) -∗ xjOut ε HG' f' -∗ bytesQ ε.sp ε.dq ε.pr (qword ε.ra) -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; ε.msk {{ Φ }})

/-- The continuation with the roots below the frame. -/
def xjKontR (ε : XJEnv) (Φ : Byte → IP) : IP := iprop(
  ⌜ε.Bl.toNat % 8 = 0 ∧ ε.Bl.toNat + 8 * ε.rs.length = ε.a.toNat ∧ ε.Bl.toNat + 0x800000 = ε.Ee.toNat⌝ ∗
    vstk ε.Bl ε.rs ∗ xjKont ε Φ)

/-- The persistent context. -/
def xjCtx (ε : XJEnv) (Φ : Byte → IP) : IP := iprop(
  ⌜x86JitIn ε.fi ε.i ∧ x86JitFits ε.B (compile ε.i).buf.length ∧
    ε.fi.fc.nlocals + ε.fi.fc.maxStack ≤ ε.N ∧ ε.a.toNat % 8 = 0 ∧ ε.a.toNat + 8 * ε.N = ε.Ee.toNat ∧
    ε.fr.toNat % 8 = 0 ∧ ε.sp.toNat % 16 = 8 ∧ 8 * xjW ε ≤ ε.sp.toNat ∧ ε.nj ≤ 1000 ∧
    ε.d < 20000 ∧ ε.pr.r = true⌝ ∗
  codeAt ε.B (compile ε.i).buf ∗ objAt ε.p (.fn ε.fi) ∗ rtCtx ε.pm ∗ □ Φ 1 ∗ vmRo ε.Ee ε.ob)
instance {ε Φ} : Persistent (xjCtx (G := G) (HG := HG) ε Φ) := by unfold xjCtx; infer_instance

/-- The resources of running JIT code with the locals `ls` and the stack `st`, except
`fr->ret`. -/
def xjRes0 (ε : XJEnv) (Φ : Byte → IP) (ls st : List (BitVec 64)) : IP := iprop(
  ⌜ls.length + st.length ≤ ε.N⌝ ∗
  bytesQ ε.sp ε.dq ε.pr (qword ε.ra) ∗ xjSaved ε ∗ slots (ε.sp - 56#64) 1 ∗ xjStk ε ∗
  ptsN ε.fr (.own 1) rwPerm 8 ε.p ∗ ptsN (ε.fr + 8) (.own 1) rwPerm 8 ε.a ∗ anyBytes (ε.fr + 16) 8 ∗
  vstk ε.a (ls ++ st) ∗
  slots (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (ε.N - (ls.length + st.length)) ∗
  vmWorld ε.nj (ε.d + 1) ∗ xjKontR ε Φ)

/-- The resources of running JIT code with the frame `ls ++ st` in memory. -/
def xjResM (ε : XJEnv) (Φ : Byte → IP) (ls st : List (BitVec 64)) : IP :=
  iprop(xjRes0 ε Φ ls st ∗ anyBytes (ε.fr + 24) 8)

/-- The resources of running JIT code with the locals `ls` and the stack `st`: the frame in
memory agrees with them except for the (stale) slots of the register locals. -/
def xjRes (ε : XJEnv) (Φ : Byte → IP) (ls st : List (BitVec 64)) : IP := iprop(
  ∃ lm : List (BitVec 64), ⌜lm.length = ls.length ∧ ∀ j, NLREG ≤ j → lm[j]? = ls[j]?⌝ ∗
    xjResM ε Φ lm st ∗ □ (∀ (j : Nat) (v : BitVec 64), ⌜ls[j]? = some v⌝ → valOk v))

/-- The resources of running JIT code with the locals `ls` and the stack `st` whose slots
`[pb, st.length)` are pending (as `pk`/`pa` say, in the registers `f`): the frame holds the
others. -/
def xjResP (ε : XJEnv) (Φ : Byte → IP) (pk : List Nat) (pa : List (BitVec 64)) (pb : Nat)
    (f : Regs) (ls st : List (BitVec 64)) : IP := iprop(
  ⌜XPendAt pk pa pb f ls st⌝ ∗ xjRes ε Φ ls (st.take pb) ∗
    □ (∀ (k : Nat) (v : BitVec 64), ⌜pb ≤ k ∧ st[k]? = some v⌝ → valOk v))

/-! ## Continuations of an instruction's code -/

/-- Falling through to the end `s` of the instruction's code with `n` stack entries (nothing
pending). -/
def xjKF (ε : XJEnv) (Φ : Byte → IP) (s : JS) (n : Nat) : IP := iprop(
  ∀ (f : Regs) (ls st : List (BitVec 64)),
    ⌜XRegsOk ε f ls ∧ f .RIP = jpc ε.B s.buf.length ∧ ls.length = ε.i.fc.nlocals ∧ st.length = n⌝ -∗
    xtyOk s ls st -∗ xjRes ε Φ ls st -∗ ▷ VC (G := G) (J := x86Jit) -∗
    WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }})

/-- Falling through to the end `s` of a virtual instruction's code with `n` stack entries, the
slots from `s.pb` on pending. -/
def xjKFP (ε : XJEnv) (Φ : Byte → IP) (s : JS) (n : Nat) : IP := iprop(
  ∀ (f : Regs) (ls st : List (BitVec 64)),
    ⌜XRegsOk ε f ls ∧ f .RIP = jpc ε.B s.buf.length ∧ ls.length = ε.i.fc.nlocals ∧ st.length = n⌝ -∗
    xtyOk s ls st -∗ xjResP ε Φ s.pkind s.parg s.pb f ls st -∗ ▷ VC (G := G) (J := x86Jit) -∗
    WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }})

/-- A jump from a state `s` with the loop heads `hd` to the bytecode `t` (a jump target): to the
head of `t` if `s`'s local types imply its loop facts (`xjHead`), else to its entry. Only the types
of the locals are needed. -/
def xjKJ (ε : XJEnv) (Φ : Byte → IP) (t : Nat) (hd : List Int) : IP := iprop(
  ∀ (s : JS) (f : Regs) (ls st : List (BitVec 64)),
    ⌜s.head = hd ∧ XRegsOk ε f ls ∧ f .RIP = jpc ε.B (xjDest ε.i s t) ∧ ls.length = ε.i.fc.nlocals ∧
      ε.i.fc.depthAt t = st.length ∧ (¬ xjHead ε.i s t → 0 ≤ (xjLoopEnd ε.i).pcMap.getD t (-1))⌝ -∗
    xltV s.ltype ls -∗ xjRes ε Φ ls st -∗ ▷ VC (G := G) (J := x86Jit) -∗
    WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }})

/-- The deopt stub `q` of the current instruction (it exists if the instruction has guards):
it deoptimizes with the locals `ls` and the stack `st`. -/
def xjKD (ε : XJEnv) (Φ : Byte → IP) (q : Nat) (s : JS) (ls st : List (BitVec 64)) : IP := iprop(
  ⌜s.guards ≠ []⌝ -∗ ∀ f : Regs, ⌜XRegsOk ε f ls ∧ f .RIP = jpc ε.B q⌝ -∗ xjRes ε Φ ls st -∗
    WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }})

/-- The deopt stub `q` of a virtual instruction starting in the state `p` (whose code ends in
`s`): it materializes the slots pending at the start (`p`'s pending state) and deoptimizes. -/
def xjKDP (ε : XJEnv) (Φ : Byte → IP) (q : Nat) (s p : JS) (ls st : List (BitVec 64)) : IP := iprop(
  ⌜s.guards ≠ []⌝ -∗ ∀ f : Regs, ⌜XRegsOk ε f ls ∧ f .RIP = jpc ε.B q⌝ -∗
    xjResP ε Φ p.pkind p.parg p.pb f ls st -∗ WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }})

/-- **The specification of the code of step `m` of the main loop** (at a reachable
instruction): the stack slots from the pending base on are pending as the compiler's state
says. -/
def XSS (ε : XJEnv) (Φ : Byte → IP) (m : Nat) : IP := iprop(
  □ ∀ (f : Regs) (ls st : List (BitVec 64)),
    ⌜(xjTraj ε.i m).1 < ε.i.fc.len ∧ ε.i.fc.depthAt (xjTraj ε.i m).1 = st.length ∧ XRegsOk ε f ls ∧
      f .RIP = jpc ε.B (xjTraj ε.i m).2.buf.length ∧ ls.length = ε.i.fc.nlocals⌝ -∗
    xtyOk (xjPreInsn (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2) ls st -∗
    xjResP ε Φ (xjPreInsn (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2).pkind
      (xjPreInsn (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2).parg
      (xjPreInsn (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2).pb f ls st -∗
    ▷ VC (G := G) (J := x86Jit) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }})
instance {ε Φ m} : Persistent (XSS (G := G) (HG := HG) ε Φ m) := by unfold XSS; infer_instance

/-! ## Leaving JIT code -/

/-- **Deoptimization**: the deopt exit, with `eax`/`ecx` holding a pc and the depth of the
operand stack, spills the register locals and returns to `jit_enter`'s caller with the corresponding frame. -/
spec_theorem xwp_exit {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {pc : Nat}
    (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B (xjStart ε.i).deoptExit) (hpc : pc < ε.fi.fc.len)
    (hd : ε.fi.fc.depthAt pc = st.length) (hls : ls.length = ε.fi.fc.nlocals)
    (h0 : (f .GPR)[RAX]!.setWidth 32 = BitVec.ofNat 32 pc)
    (h1 : (f .GPR)[RCX]!.setWidth 32 = BitVec.ofNat 32 st.length) :
    ⊢ xjCtx ε Φ -∗ xjRes ε Φ ls st -∗ WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }}

/-- **Returning**: the epilogue, with `eax = 0` and a valid value in `fr->ret`, returns to
`jit_enter`'s caller. -/
spec_theorem xwp_return {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)}
    {r : BitVec 64} (hr : XPin ε f) (hrip : f .RIP = jpc ε.B (xjStart ε.i).epilogue)
    (h0 : (f .GPR)[RAX]!.setWidth 32 = 0) :
    ⊢ xjCtx ε Φ -∗ ptsN (ε.fr + 24) (.own 1) rwPerm 8 r -∗ □ valOk r -∗ xjRes0 ε Φ ls st -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }}

/-- **The code of every step** of the main loop meets its specification. -/
spec_theorem XSS_all {ε : XJEnv} {Φ : Byte → IP} : ⊢ xjCtx ε Φ -∗ ∀ m, XSS ε Φ m

end

end SafeJIT.X86.Jit
