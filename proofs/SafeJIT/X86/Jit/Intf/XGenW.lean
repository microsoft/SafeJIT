import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Jit.Intf.XJState
import SafeJIT.X86.Sep.Intf.Heap
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.BinopE
import SafeJIT.X86.Sep.Lemmas

/-! # The code generators of the x86 JIT: a uniform calling convention

Like the RV64 JIT (`SafeJIT.Jit.GenW`), every code generator of `src/x86_64/jit.c` is a separate
(`noipa`, `GEN`) function. They all work on the same `struct J` and only differ in their
arguments, the model function (`SafeJIT.X86.Jit.genX …`) they implement and the stack they need.

`XGSpec e Φ E n f s m r` says: running the machine from `f` (the entry of the function, called
with `call`, so that `rsp` points at the return address `ra`), when the state of the
compilation is `s` and `n` stack slots below `rsp` are free, runs `m` and returns to `ra`
(`retK`: `rsp` popped, the callee-saved registers `rbx`, `rbp`, `r12`–`r15` preserved), with
`r (exec m).1 f'` of the registers `f'` at the return and the state `(exec m).2`.
`XGSpecR` generalises it with an extra resource `P` the callee takes and gives back
transformed (`Q`), for the generators that take pointers into their caller's frame
(`gen_ic_check`'s `miss`).

The pieces:

* `XGEnv`: the fixed parameters of a compilation (the world `os`, the function `fp`/`fi`, the
  model's input `i`, the `struct J` at `j` and the pointers it holds that never change:
  `pc_map` (`pmp`), `lf` (`lfp`), `nf` (`nfp`) and `head` (`hdp`)), with the facts tying `i`
  to `fi` that `jit_compile` establishes once.
* `xgR e s`: everything a generator owns besides the stack: the allocator's world (`xjOs`, what
  `xrealloc` needs), the compiler state `s` in `struct J` (`xjSt`, see `Intf/XJState`), the
  `fn` field, the loop-fact fields (`xjLoop`), the type feedback bytes, the virtual operand
  stack fields (`xjVirt`: the pending slots `pb`/`pkind`/`parg`, `virt`, and the snapshot
  `spb`/`spk`/`spa` of the deopt stub, exactly the model's), and the length facts
  `XTL` of the per-slot / per-local / per-pc arrays and the positions in the code buffer
  (`XPos`: the branches still to patch lie in it).
* `xgW e n sp s`: `n` free stack slots below `sp` and `xgR e s`.
* `gP e Φ`: the persistent context (code, `.rodata`, `Φ 1`, the function's read-only fields).
* `XGC e f a`: the registers at the entry of a generator at `a` (`rdi = j`, ABI alignment).

The arguments other than `j` are hypotheses of each specification (`Intf/XGenLeaf`,
`Intf/XGenOps`, `Intf/XGenTop`).

Calls between generators compose with `xgW_push` (a caller's own frame), `xgW_call` (the slot
of the return address) and `xgspec_call` (the callee's specification, then back to the
caller's `xgW`); tail calls (`jmp callee` after the epilogue) with `xgspec_tail`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The fixed parameters of a compilation (see the module doc). -/
structure XGEnv where
  os : OS
  pm : Perm
  fi : FnInfo
  i : Jit.JIn
  /-- the `struct J` -/
  j : Addr
  /-- `j->fn` -/
  fp : Addr
  /-- `j->pc_map` -/
  pmp : Addr
  /-- `j->lf` -/
  lfp : Addr
  /-- `j->nf` -/
  nfp : Addr
  /-- `j->head` -/
  hdp : Addr
  hfc : i.fc = fi.fc
  hconsts : i.consts = fi.consts
  htgts : i.tgts = fi.tgts
  hhelpers : i.helpers = Jit.helpersAddr
  hglobals : i.globals = Jit.globalsAddr
  hics : i.ics = fi.icsP
  hfbl : i.fb.length = fi.fc.len
  hlfl : i.lf.length = fi.fc.len
  hpm : pm.r = true
  hj : j.toNat % 8 = 0
  hfp : fp.toNat % 8 = 0
  /-- from `fnRo` (`CodeWF`), for convenience -/
  hnl : fi.fc.nlocals ≤ 65535
  hms : 1 ≤ fi.fc.maxStack ∧ fi.fc.maxStack ≤ 30001
  hlen : fi.fc.len ≤ 65535

/-- The positions in the code buffer the compiler state holds lie in it: the `rel32` fields of
the guard branches and the fixups (which get patched), the deopt exit, the epilogue and the
loop heads (jump targets). Every generator only appends to the buffer or patches it in place,
so these only need checking for the positions it adds. -/
def XPos (s : Jit.JS) : Prop :=
  (∀ g ∈ s.guards, g + 4 ≤ s.buf.length) ∧ (∀ x ∈ s.fix, x.1 + 4 ≤ s.buf.length) ∧
    s.deoptExit ≤ s.buf.length ∧ s.epilogue ≤ s.buf.length ∧ (∀ h ∈ s.head, h ≤ s.buf.length)

theorem XPos.mono {s : Jit.JS} {bs : List Byte} (h : XPos s) (hb : s.buf.length ≤ bs.length) :
    XPos { s with buf := bs } := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun g hg => ?_, fun x hx => ?_, ?_, ?_, fun x hx => ?_⟩
  · have := h1 g hg; simp only; omega
  · have := h2 x hx; simp only; omega
  · simp only; omega
  · simp only; omega
  · have := h5 x hx; simp only; omega

/-- The lengths of the compiler state's arrays, and `XPos`. -/
def XTL (i : Jit.JIn) (s : Jit.JS) : Prop :=
  s.stype.length = i.fc.maxStack ∧ s.ssrc.length = i.fc.maxStack ∧
    s.ltype.length = max i.fc.nlocals 1 ∧ s.pcMap.length = i.fc.len ∧ s.head.length = i.fc.len ∧
    XPos s

theorem XTL.mono {i : Jit.JIn} {s : Jit.JS} {bs : List Byte} (h : XTL i s)
    (hb : s.buf.length ≤ bs.length) : XTL i { s with buf := bs } :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.mono hb⟩

/-- No result. -/
abbrev noRes {α} : α → Regs → Prop := fun _ _ => True

/-- The 32-bit result `x` in `eax`. -/
abbrev eaxRes : Nat → Regs → Prop := fun x f' => (f' .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 x

/-- A condition code `cc` (`none`: `CC_ALWAYS = -1`) as an `int` argument. -/
abbrev ccW (cc : Option Nat) : BitVec 32 :=
  match cc with | none => 0xffffffff#32 | some c => BitVec.ofNat 32 c

/-- The register facts at the entry `a` of a generator. -/
structure XGC (e : XGEnv) (f : Regs) (a : Addr) : Prop where
  cfg : Cfg f
  rip : f .RIP = a
  al : (f .GPR)[4]!.toNat % 16 = 8
  r7 : (f .GPR)[7]! = e.j

variable [G : EngineGS]

/-- The loop-fact fields of the `struct J` at `e.j` (offsets 352 … 376): `lf` (the facts of
`e.i`), `nf` (any contents: `note_jump` hints for the next pass, not modelled), `head` (`hd`)
and `falls` (any value, not modelled). -/
def xjLoop (e : XGEnv) (hd : List Int) : IP := iprop(∃ (nf : List (BitVec 64)) (fl : BitVec 8),
  ⌜nf.length = e.fi.fc.len ∧ ∀ v ∈ hd, -1 ≤ v ∧ v < 2 ^ 31⌝ ∗
  ptsN (e.j + 352#64) (.own 1) rwPerm 8 e.lfp ∗ mblock e.lfp (8 * e.i.lf.length) (wordsBytes e.i.lf) ∗
  ptsN (e.j + 360#64) (.own 1) rwPerm 8 e.nfp ∗ mblock e.nfp (8 * nf.length) (wordsBytes nf) ∗
  ptsN (e.j + 368#64) (.own 1) rwPerm 8 e.hdp ∗
  mblock e.hdp (4 * hd.length) (xjI32 (hd.map (BitVec.ofInt 32))) ∗
  ptsN (e.j + 376#64) (.own 1) rwPerm 1 fl)

/-- The invariant of the virtual operand stack fields: `pb` and `spb` fit an `int`, the arrays
have their lengths (`pkind`/`parg`: one entry per stack slot, at least one; `spk`/`spa`: `NPOOL`)
and the kinds are `P_MEM` … `P_CONST`, the locals of the `P_LOCAL` entries are locals of the
function. -/
@[reducible] def XVInv (i : Jit.JIn) (s : Jit.JS) : Prop :=
  s.pb < 2 ^ 31 ∧ s.spb < 2 ^ 31 ∧ s.pkind.length = max i.fc.maxStack 1 ∧
    s.parg.length = max i.fc.maxStack 1 ∧ s.spk.length = Jit.NPOOL ∧ s.spa.length = Jit.NPOOL ∧
    (∀ x ∈ s.pkind, x < 4) ∧ (∀ x ∈ s.spk, x < 4) ∧
    (∀ k, s.pkind.getD k 0 = Jit.P_LOCAL → (s.parg.getD k 0).toNat < i.fc.nlocals) ∧
    (∀ k, s.spk.getD k 0 = Jit.P_LOCAL → (s.spa.getD k 0).toNat < i.fc.nlocals)

/-- The virtual operand stack fields of the `struct J` at `e.j` (offsets 377 … 440): `virt`,
`pb`, `pkind`, `parg` (their blocks), `spb`, `spk[4]`, `spa[4]`, holding exactly the model's
`virt`, `pb`, `pkind`, `parg`, `spb`, `spk`, `spa` (the padding bytes `378`, `379` are not
owned). -/
@[reducible] def xjVirt (e : XGEnv) (s : Jit.JS) : IP := iprop(∃ (pk pa : Addr), ⌜XVInv e.i s⌝ ∗
  ptsN (e.j + 377#64) (.own 1) rwPerm 1 (if s.virt then (1 : BitVec (8 * 1)) else 0) ∗
  ptsN (e.j + 380#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.pb) ∗
  ptsN (e.j + 384#64) (.own 1) rwPerm 8 pk ∗ mblock pk s.pkind.length (s.pkind.map (BitVec.ofNat 8)) ∗
  ptsN (e.j + 392#64) (.own 1) rwPerm 8 pa ∗ mblock pa (8 * s.parg.length) (wordsBytes s.parg) ∗
  ptsN (e.j + 400#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.spb) ∗
  bytesAt (e.j + 404#64) rwPerm (s.spk.map (BitVec.ofNat 8)) ∗
  bytesAt (e.j + 408#64) rwPerm (wordsBytes s.spa))

/-- Everything the generators own besides the stack (see the module doc). -/
def xgR (e : XGEnv) (s : Jit.JS) : IP :=
  iprop(xjOs e.os ∗ xjSt e.j e.pmp s ∗ ptsN e.j (.own 1) rwPerm 8 e.fp ∗ xjLoop e s.head ∗
    bytesQ e.fi.fbP (.own 1) rwPerm e.i.fb ∗ xjVirt e s ∗ ⌜XTL e.i s⌝)

/-- The state of a generator: `n` free stack slots below `sp`, and `xgR`. -/
def xgW (e : XGEnv) (n : Nat) (sp : Addr) (s : Jit.JS) : IP :=
  iprop(⌜8 * n ≤ sp.toNat⌝ ∗ slots (sp - BitVec.ofNat 64 (8 * n)) n ∗ xgR e s)

/-- The persistent context of the generators: the code and `.rodata` (`rtCtx`), `Φ 1` (for
the steps), and the function's read-only fields. -/
def gP (e : XGEnv) (Φ : Byte → IP) : IP :=
  iprop(□ X86.Sep.rtCtx e.pm ∗ □ Φ 1 ∗ □ fnRo e.fp e.fi)

instance {e : XGEnv} {Φ : Byte → IP} : Persistent (gP e Φ) := by unfold gP; infer_instance

/-- The calling convention of the generators with an extra resource `P`, given back as
`Q (exec m).1 f'` (see the module doc). -/
def XGSpecR {α} (e : XGEnv) (Φ : Byte → IP) (E : CoPset) (n : Nat) (f : Regs) (s : Jit.JS)
    (m : Jit.JM α) (P : IP) (Q : α → Regs → IP) : IP :=
  iprop(∀ (ra : Addr) (dq' : DFrac) (pm' : Perm), ⌜pm'.r = true⌝ -∗ gP e Φ -∗
    xgW e n (f .GPR)[4]! s -∗ P -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
    retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' =>
      iprop(Q (Jit.jexec m e.i s).1 f' ∗ xgW e n (f .GPR)[4]! (Jit.jexec m e.i s).2)) -∗
    WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

/-- The calling convention of the generators (see the module doc). -/
def XGSpec {α} (e : XGEnv) (Φ : Byte → IP) (E : CoPset) (n : Nat) (f : Regs) (s : Jit.JS)
    (m : Jit.JM α) (r : α → Regs → Prop) : IP :=
  XGSpecR e Φ E n f s m iprop(emp) (fun a f' => iprop(⌜r a f'⌝))

/-! ## The read-only context -/

theorem gP_ctx {e : XGEnv} {Φ : Byte → IP} : gP e Φ ⊢ X86.Sep.rtCtx e.pm := by
  unfold gP; iintro ⟨#H, -⟩; iexact H

theorem gP_text {e : XGEnv} {Φ : Byte → IP} : gP e Φ ⊢ X86.Sep.textCode := by
  refine gP_ctx.trans ?_
  exact @X86.Sep.rtCtx_text G e.pm

theorem gP_phi {e : XGEnv} {Φ : Byte → IP} : gP e Φ ⊢ Φ 1 := by
  unfold gP; iintro ⟨-, #H, -⟩; iexact H

theorem gP_fn {e : XGEnv} {Φ : Byte → IP} : gP e Φ ⊢ fnRo e.fp e.fi := by
  unfold gP; iintro ⟨-, -, #H⟩; iexact H

theorem fnRo_nl {fp : Addr} {fi : FnInfo} :
    fnRo fp fi ⊢ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.nlocals) := by
  unfold fnRo
  iintro ⟨-, -, Hp, -⟩
  iexact Hp

theorem fnRo_ms {fp : Addr} {fi : FnInfo} :
    fnRo fp fi ⊢ ptsN (fp + 24#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.maxStack) := by
  unfold fnRo
  iintro ⟨-, -, -, Hp, -⟩
  iexact Hp

theorem gP_nl {e : XGEnv} {Φ : Byte → IP} :
    gP e Φ ⊢ ptsN (e.fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 e.fi.fc.nlocals) :=
  gP_fn.trans fnRo_nl

theorem gP_ms {e : XGEnv} {Φ : Byte → IP} :
    gP e Φ ⊢ ptsN (e.fp + 24#64) .discard rwPerm 4 (BitVec.ofNat 32 e.fi.fc.maxStack) :=
  gP_fn.trans fnRo_ms

/-! ## The stack -/

theorem xgW_sp {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ⌜8 * n ≤ sp.toNat⌝ ∗ xgW e n sp s := by
  unfold xgW; iintro ⟨%h, Hs, HR⟩; isplitr; · ipureintro; exact h
  iframe Hs HR; ipureintro; exact h

theorem xgW_tl {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ⌜XTL e.i s⌝ ∗ xgW e n sp s := by
  unfold xgW xgR
  iintro ⟨%h, Hs, Hos, HS, Hfn, HL, Hfb, HV, %ht⟩
  isplitr; · ipureintro; exact ht
  iframe Hs Hos HS Hfn HL Hfb HV; isplitr <;> ipureintro <;> assumption

theorem xgW_congr {e : XGEnv} {n : Nat} {sp sp' : Addr} {s s' : Jit.JS} (h1 : sp = sp') (h2 : s = s') :
    xgW e n sp s ⊢ xgW e n sp' s' := h1 ▸ h2 ▸ .rfl

/-- Allocate a frame of `k` slots (pushes, `sub rsp`). -/
theorem xgW_push {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} (k : Nat) (hk : k ≤ n) :
    xgW e n sp s ⊢ slots (sp - BitVec.ofNat 64 (8 * k)) k ∗ xgW e (n - k) (sp - BitVec.ofNat 64 (8 * k)) s := by
  unfold xgW
  iintro ⟨%h, Hs, HR⟩
  have hs := slots_split_top (a := sp - BitVec.ofNat 64 (8 * n)) (b := sp - BitVec.ofNat 64 (8 * k)) k hk
    (by apply BitVec.eq_of_toNat_eq; simp; omega)
  have ea : sp - BitVec.ofNat 64 (8 * k) - BitVec.ofNat 64 (8 * (n - k)) = sp - BitVec.ofNat 64 (8 * n) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  ihave ⟨H1, H2⟩ := hs.1 $$ Hs
  rw [ea]
  iframe H1 H2 HR
  ipureintro; simp; omega

/-- Free a frame of `k` slots (pops, `add rsp`). -/
theorem xgW_pop {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} (k : Nat) (hk : k ≤ n) (hs : 8 * k ≤ sp.toNat) :
    slots (sp - BitVec.ofNat 64 (8 * k)) k ∗ xgW e (n - k) (sp - BitVec.ofNat 64 (8 * k)) s ⊢ xgW e n sp s := by
  unfold xgW
  iintro ⟨H1, %h, H2, HR⟩
  have hs' := slots_split_top (a := sp - BitVec.ofNat 64 (8 * n)) (b := sp - BitVec.ofNat 64 (8 * k)) k hk
    (by apply BitVec.eq_of_toNat_eq; simp at h ⊢; omega)
  have ea : sp - BitVec.ofNat 64 (8 * k) - BitVec.ofNat 64 (8 * (n - k)) = sp - BitVec.ofNat 64 (8 * n) := by
    apply BitVec.eq_of_toNat_eq; simp at h ⊢; omega
  rw [ea]
  isplitr
  · ipureintro; simp at h; omega
  iframe HR
  iapply hs'.2; iframe H1 H2

/-- Give up `n - k` of the free slots. -/
theorem xgW_mono {e : XGEnv} {n k : Nat} {sp : Addr} {s : Jit.JS} (hk : k ≤ n) :
    xgW e n sp s ⊢ xgW e k sp s ∗ slots (sp - BitVec.ofNat 64 (8 * n)) (n - k) := by
  unfold xgW
  iintro ⟨%h, Hs, HR⟩
  have hs := slots_split (a := sp - BitVec.ofNat 64 (8 * n)) (b := sp - BitVec.ofNat 64 (8 * k)) (n - k) k
    (by apply BitVec.eq_of_toNat_eq; simp; omega)
  rw [show n - k + k = n by omega] at hs
  ihave ⟨H1, H2⟩ := hs.1 $$ Hs
  iframe H1 H2 HR; ipureintro; omega

/-- Take back `n - k` free slots. -/
theorem xgW_unmono {e : XGEnv} {n k : Nat} {sp : Addr} {s : Jit.JS} (hk : k ≤ n) (hn : 8 * n ≤ sp.toNat) :
    xgW e k sp s ∗ slots (sp - BitVec.ofNat 64 (8 * n)) (n - k) ⊢ xgW e n sp s := by
  unfold xgW
  iintro ⟨⟨%h, H2, HR⟩, H1⟩
  have hs := slots_split (a := sp - BitVec.ofNat 64 (8 * n)) (b := sp - BitVec.ofNat 64 (8 * k)) (n - k) k
    (by apply BitVec.eq_of_toNat_eq; simp; omega)
  rw [show n - k + k = n by omega] at hs
  iframe HR
  isplitr; · ipureintro; exact hn
  iapply hs.2; iframe H1 H2

/-- The return-address slot of a call from a generator with `n + 1` free slots below `c`. -/
theorem xgW_call {e : XGEnv} {n : Nat} {c : Addr} {s : Jit.JS} :
    xgW e (n + 1) c s ⊢ (∃ w : BitVec (8 * 8), ptsN (c - 8) (.own 1) rwPerm 8 w) ∗ xgW e n (c - 8) s := by
  iintro H
  ihave ⟨Hs, HW⟩ := xgW_push (e := e) (sp := c) (s := s) 1 (by omega) $$ H
  rw [show (8 * 1 : Nat) = 8 from rfl, show n + 1 - 1 = n by omega]
  rw [show (c - BitVec.ofNat 64 8) = c - 8 from rfl]
  ihave ⟨Hw, -⟩ := slots_succ.1 $$ Hs
  iframe Hw HW

/-- Back from a call: the return-address slot rejoins the caller's free slots. -/
theorem xgW_ret {e : XGEnv} {n : Nat} {c ra : Addr} {s : Jit.JS} (h8 : 8 ≤ c.toNat) :
    bytesQ (c - 8) (.own 1) rwPerm (qword ra) ∗ xgW e n (c - 8) s ⊢ xgW e (n + 1) c s := by
  iintro ⟨Hr, HW⟩
  iapply xgW_pop (e := e) (sp := c) (s := s) 1 (by omega) (by omega)
  rw [show (8 * 1 : Nat) = 8 from rfl, show n + 1 - 1 = n by omega,
    show (c - BitVec.ofNat 64 8) = c - 8 from rfl]
  iframe HW
  rw [← bytesOf_qword]
  ihave H := ptsN_of_bytes $$ Hr
  iapply slots_of_ptsN $$ H

/-! ## Opening the state -/

/-- The `fn` field (`j->fn`). -/
theorem xgW_fn {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ptsN e.j (.own 1) rwPerm 8 e.fp ∗ (ptsN e.j (.own 1) rwPerm 8 e.fp -∗ xgW e n sp s) := by
  unfold xgW xgR
  iintro ⟨%hk, Hs, Hos, HS, Hfn, HL, Hfb, HV, %ht⟩
  iframe Hfn
  iintro Hfn
  iframe Hs Hos HS Hfn HL Hfb HV
  isplitr <;> ipureintro <;> assumption

/-- `xjVirt` only depends on the virtual operand stack fields. -/
theorem xjVirt_congr {e : XGEnv} {s s' : Jit.JS} (h1 : s'.virt = s.virt) (h2 : s'.pb = s.pb)
    (h3 : s'.pkind = s.pkind) (h4 : s'.parg = s.parg) (h5 : s'.spb = s.spb) (h6 : s'.spk = s.spk)
    (h7 : s'.spa = s.spa) : xjVirt e s ⊢ xjVirt e s' := by
  unfold xjVirt XVInv; rw [h1, h2, h3, h4, h5, h6, h7]

/-- The abstract types (`stype`, `ssrc`, `ltype`): any new ones of the same lengths close it. -/
theorem xgW_types {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ⌜XTL e.i s⌝ ∗ xjTypes e.j s.stype s.ssrc s.ltype ∗
      (∀ st ss lt, ⌜st.length = s.stype.length ∧ ss.length = s.ssrc.length ∧ lt.length = s.ltype.length⌝ -∗
        xjTypes e.j st ss lt -∗ xgW e n sp { s with stype := st, ssrc := ss, ltype := lt }) := by
  unfold xgW xgR xjSt
  iintro ⟨%hk, Hs, Hos, ⟨%hfx, Hb, Hpm, Hfx, Hde, Hg, HT, Hf⟩, Hfn, HL, Hfb, HV, %ht⟩
  isplitr; · ipureintro; exact ht
  iframe HT
  iintro %st %ss %lt %⟨h1, h2, h3⟩ HT
  ihave HV := xjVirt_congr (e := e) (s := s) (s' := { s with stype := st, ssrc := ss, ltype := lt })
    rfl rfl rfl rfl rfl rfl rfl $$ HV
  iframe Hs Hos Hb Hpm Hfx Hde Hg HT Hf Hfn HL Hfb HV
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := ht
  isplitr; · ipureintro; exact hk
  isplitr; · ipureintro; exact hfx
  ipureintro; exact ⟨h1 ▸ t1, h2 ▸ t2, h3 ▸ t3, t4, t5, t6⟩

/-- The virtual operand stack fields: any new ones close it. -/
theorem xgW_virt {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ⌜XTL e.i s⌝ ∗ xjVirt e s ∗
      (∀ (v1 : Bool) (v2 : Nat) (v3 : List Nat) (v4 : List (BitVec 64)) (v5 : Nat) (v6 : List Nat)
          (v7 : List (BitVec 64)),
        xjVirt e { s with virt := v1, pb := v2, pkind := v3, parg := v4, spb := v5, spk := v6,
                          spa := v7 } -∗
        xgW e n sp { s with virt := v1, pb := v2, pkind := v3, parg := v4, spb := v5, spk := v6,
                            spa := v7 }) := by
  unfold xgW xgR xjSt
  iintro ⟨%hk, Hs, Hos, ⟨%hfx, Hb, Hpm, Hfx, Hde, Hg, HT, Hf⟩, Hfn, HL, Hfb, HV, %ht⟩
  isplitr; · ipureintro; exact ht
  iframe HV
  iintro %v1 %v2 %v3 %v4 %v5 %v6 %v7 HV
  dsimp only
  iframe Hs Hos Hb Hpm Hfx Hde Hg HT Hf Hfn HL Hfb HV
  isplitr; · ipureintro; exact hk
  isplitr; · ipureintro; exact hfx
  ipureintro; exact ht

/-! ## Calls between generators -/

/-- Call a generator (after the `call`: `rsp = c - 8` holds the return address `ra`). The
continuation gets the registers at the return (`XRet`, the result `Q`) and the caller's
`xgW` with the return-address slot back. -/
theorem xgspecR_call {α} {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {m : Jit.JM α} {P : IP} {Q : α → Regs → IP} {c ra : Addr}
    (hsp : (f .GPR)[4]! = c - 8) (h8 : 8 ≤ c.toNat) :
    XGSpecR e Φ E n f s m P Q ⊢ gP e Φ -∗ xgW e n (c - 8) s -∗ P -∗
      bytesQ (c - 8) (.own 1) rwPerm (qword ra) -∗
      (∀ f', ⌜XRet (f .GPR) (c - 8) ra f'⌝ -∗ Q (Jit.jexec m e.i s).1 f' -∗
        xgW e (n + 1) c (Jit.jexec m e.i s).2 -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro Hs #HP HW HPr Hr Hk
  unfold XGSpecR
  rw [hsp]
  iapply Hs $$ %ra %(DFrac.own 1) %rwPerm %rfl HP HW HPr Hr
  iintro %f' %hr ⟨HQ, HW⟩ Hr
  iapply Hk $$ %f' %(hsp ▸ hr) HQ
  iapply xgW_ret h8
  iframe Hr HW

/-- `xgspecR_call` for `XGSpec`. -/
theorem xgspec_call {α} {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {m : Jit.JM α} {r : α → Regs → Prop} {c ra : Addr}
    (hsp : (f .GPR)[4]! = c - 8) (h8 : 8 ≤ c.toNat) :
    XGSpec e Φ E n f s m r ⊢ gP e Φ -∗ xgW e n (c - 8) s -∗
      bytesQ (c - 8) (.own 1) rwPerm (qword ra) -∗
      (∀ f', ⌜XRet (f .GPR) (c - 8) ra f' ∧ r (Jit.jexec m e.i s).1 f'⌝ -∗
        xgW e (n + 1) c (Jit.jexec m e.i s).2 -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  unfold XGSpec
  iintro Hs #HP HW Hr Hk
  iapply (xgspecR_call (e := e) (Φ := Φ) (E := E) (n := n) (s := s) (m := m) (P := iprop(emp))
    (Q := fun a f' => iprop(⌜r a f'⌝)) hsp h8) $$ Hs HP HW [] Hr
  · iempintro
  iintro %f' %h1 %h2 HW
  iapply Hk $$ %f' %⟨h1, h2⟩ HW

/-- Tail-call a generator (`jmp` after restoring the callee-saved registers and `rsp`): the
caller's own continuation, for the entry registers `G0`, serves the callee at `f`. -/
theorem xgspecR_tail {α} {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {G0 : Vector (BitVec 64) 16} {s : Jit.JS}
    {m : Jit.JM α} {P : IP} {Q : α → Regs → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {R : Regs → IP}
    (hsp : (f .GPR)[4]! = G0[4]!) (hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!)
    (hpm : pm'.r = true) :
    XGSpecR e Φ E n f s m P Q ⊢ gP e Φ -∗ xgW e n G0[4]! s -∗ P -∗
      bytesQ G0[4]! dq' pm' (qword ra) -∗
      retK E Φ G0[4]! ra dq' pm' G0 R -∗
      (∀ f', Q (Jit.jexec m e.i s).1 f' ∗ xgW e n G0[4]! (Jit.jexec m e.i s).2 -∗ R f') -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro Hs #HP HW HPr Hr Hk Himp
  unfold XGSpecR
  rw [hsp]
  iapply Hs $$ %ra %dq' %pm' %hpm HP HW HPr Hr
  iintro %f' %hr HQ Hr
  iapply Hk $$ %f' %(XRet.mono hr hcs) [Himp HQ] Hr
  iapply Himp $$ HQ

/-- `xgspecR_tail` for `XGSpec` and a caller's `XGSpec` continuation. -/
theorem xgspec_tail {α} {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {G0 : Vector (BitVec 64) 16} {s : Jit.JS}
    {m : Jit.JM α} {r : α → Regs → Prop} {ra : Addr} {dq' : DFrac} {pm' : Perm} {R : Regs → IP}
    (hsp : (f .GPR)[4]! = G0[4]!) (hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!)
    (hpm : pm'.r = true) :
    XGSpec e Φ E n f s m r ⊢ gP e Φ -∗ xgW e n G0[4]! s -∗
      bytesQ G0[4]! dq' pm' (qword ra) -∗
      retK E Φ G0[4]! ra dq' pm' G0 R -∗
      (∀ f', ⌜r (Jit.jexec m e.i s).1 f'⌝ -∗ xgW e n G0[4]! (Jit.jexec m e.i s).2 -∗ R f') -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  unfold XGSpec
  iintro Hs #HP HW Hr Hk Himp
  iapply (xgspecR_tail (e := e) (Φ := Φ) (E := E) (n := n) (s := s) (m := m) (P := iprop(emp))
    (Q := fun a f' => iprop(⌜r a f'⌝)) (R := R) hsp hcs hpm) $$ Hs HP HW [] Hr Hk
  · iempintro
  iintro %f' ⟨%h, HW⟩
  iapply Himp $$ %f' %h HW

/-- Specifications are about `jexec m`: equal runs, equal specifications. -/
theorem xgspecR_congr {α β} {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {m : Jit.JM α} {m' : Jit.JM β} {P : IP} {Q : α → Regs → IP} {Q' : β → Regs → IP}
    (hs : (Jit.jexec m e.i s).2 = (Jit.jexec m' e.i s).2)
    (hq : ∀ f', Q (Jit.jexec m e.i s).1 f' ⊢ Q' (Jit.jexec m' e.i s).1 f') :
    XGSpecR e Φ E n f s m P Q ⊢ XGSpecR e Φ E n f s m' P Q' := by
  unfold XGSpecR
  iintro Hs %ra %dq %pm %hpm #HP HW HPr Hr Hk
  iapply Hs $$ %ra %dq %pm %hpm HP HW HPr Hr
  iintro %f' %hr ⟨HQ, HW⟩ Hr
  ihave HQ := hq f' $$ HQ
  ihave HW := xgW_congr rfl hs $$ HW
  iapply Hk $$ %f' %hr [HQ HW] Hr
  dsimp only
  iframe HQ HW

theorem xgspec_congr {α β} {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {m : Jit.JM α} {m' : Jit.JM β} {r : α → Regs → Prop} {r' : β → Regs → Prop}
    (hs : (Jit.jexec m e.i s).2 = (Jit.jexec m' e.i s).2)
    (hq : ∀ f', r (Jit.jexec m e.i s).1 f' → r' (Jit.jexec m' e.i s).1 f') :
    XGSpec e Φ E n f s m r ⊢ XGSpec e Φ E n f s m' r' :=
  xgspecR_congr hs fun f' => by iintro %h; ipureintro; exact hq f' h

/-! ## The code-buffer-only helpers -/

theorem xgW_buf0 {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ slots (sp - BitVec.ofNat 64 (8 * n)) n ∗ xjOs e.os ∗ xjBuf e.j s.buf ∗
      (∀ bs, ⌜s.buf.length ≤ bs.length⌝ -∗ slots (sp - BitVec.ofNat 64 (8 * n)) n -∗ xjOs e.os -∗
        xjBuf e.j bs -∗ xgW e n sp { s with buf := bs }) := by
  unfold xgW xgR xjSt
  iintro ⟨%hk, Hs, Hos, ⟨%hfx, Hb, HS⟩, Hfn, HL, Hfb, HV, %ht⟩
  iframe Hs Hos Hb
  iintro %bs %hb Hs Hos Hb
  ihave HV := xjVirt_congr (e := e) (s := s) (s' := { s with buf := bs }) rfl rfl rfl rfl rfl rfl rfl $$ HV
  dsimp only
  iframe Hs Hos Hb HS Hfn HL Hfb HV
  isplitr; · ipureintro; exact hk
  isplitr; · ipureintro; exact hfx
  ipureintro; exact ht.mono hb

/-- Open `xgW` for a code-buffer-only helper (`emit`, `LI`, `branch_fwd`, `tag_of`): its `K`
stack slots, the allocator's world and the code buffer; any new buffer closes it again. -/
theorem xgW_buf {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} (K : Nat) (hK : K ≤ n) :
    xgW e n sp s ⊢ slots (sp - BitVec.ofNat 64 (8 * K)) K ∗ xjOs e.os ∗ xjBuf e.j s.buf ∗
      (∀ bs, ⌜s.buf.length ≤ bs.length⌝ -∗ slots (sp - BitVec.ofNat 64 (8 * K)) K -∗ xjOs e.os -∗
        xjBuf e.j bs -∗ xgW e n sp { s with buf := bs }) := by
  iintro H
  ihave ⟨%hn, H⟩ := xgW_sp $$ H
  ihave ⟨HK, Hr⟩ := xgW_mono (k := K) hK $$ H
  ihave ⟨Hs, Hos, Hb, Hcl⟩ := xgW_buf0 $$ HK
  iframe Hs Hos Hb
  iintro %bs %hb Hs Hos Hb
  iapply xgW_unmono (e := e) (s := { s with buf := bs }) hK hn
  iframe Hr
  iapply Hcl $$ %bs %hb Hs Hos Hb

/-- A code-buffer-only helper: its raw specification (on `xjBuf`, appending `B`) gives the
calling convention, if the model only appends `B` (`hm`). -/
theorem xgspecR_of_buf {α} {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {m : Jit.JM α} {P : IP} {Q : α → Regs → IP} (K : Nat) (hK : K ≤ n) {B : List Byte} {a : α}
    {Q' : Regs → IP} (hm : Jit.jexec m e.i s = (a, { s with buf := s.buf ++ B }))
    (raw : 8 * n ≤ (f .GPR)[4]!.toNat → ⊢ ∀ (ra : Addr) (dq' : DFrac) (pm' : Perm), ⌜pm'.r = true⌝ -∗ gP e Φ -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * K)) K -∗ xjOs e.os -∗ xjBuf e.j s.buf -∗ P -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(Q' f' ∗
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * K)) K ∗ xjOs e.os ∗ xjBuf e.j (s.buf ++ B))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})
    (hQ : ∀ f', Q' f' ⊢ Q a f') :
    ⊢ XGSpecR e Φ E n f s m P Q := by
  unfold XGSpecR
  iintro %ra %dq %pm %hpm #HP HW HPr Hr Hk
  ihave ⟨%hn, HW⟩ := xgW_sp $$ HW
  ihave ⟨Hs, Hos, Hb, Hcl⟩ := xgW_buf K hK $$ HW
  iapply (raw hn) $$ %ra %dq %pm %hpm HP Hs Hos Hb HPr Hr
  iintro %f' %hr ⟨HQ, Hs, Hos, Hb⟩ Hr
  iapply Hk $$ %f' %hr [HQ Hs Hos Hb Hcl] Hr
  rw [hm]
  dsimp only
  ihave HQ := hQ f' $$ HQ
  iframe HQ
  iapply Hcl $$ %(s.buf ++ B) %(by simp) Hs Hos Hb

end SafeJIT.X86.Sep
