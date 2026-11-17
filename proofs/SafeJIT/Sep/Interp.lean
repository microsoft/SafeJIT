/-
The bytecode interpreter (`vm_call` with `run` inlined, `40004654`): its state, its stack
budget, and its specification `VC`, which is proven under abstract specifications `JH` of the
JIT's entry points (`jit_compile`, `jit_has_entry`, `jit_enter`). JIT code calls back into
`vm_call` (through `rt_call`), so `jit_enter`'s specification may assume `▷ VC`.
-/
import SafeJIT.Sep.Epoch
import SafeJIT.Sep.BcSem

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section
variable [HG : HeapGS]

/-- `call_depth`. -/
abbrev cdA : Addr := &call_depth#64
/-- `vm_stack_end`. -/
abbrev vmEndA : Addr := &vm_stack_end#64
/-- `opt`. -/
abbrev optA : Addr := &opt#64

/-- Valid values on the VM stack. -/
def vstk : Addr → List (BitVec 64) → IP
  | _, [] => emp
  | a, v :: vs => iprop(ptsN a (.own 1) rwPerm 8 v ∗ □ valOk v ∗ vstk (a + 8) vs)

/-- `call_depth = d`. -/
def cdIs (d : Nat) : IP := ptsN cdA (.own 1) rwPerm 4 (BitVec.ofNat 32 d)

/-- The interpreter's read-only globals: `vm_stack_end = E`, the options `opt`, whose
bytes are `ob`, and `vm_stack = E - 8 MiB`. -/
def vmRo (E : Addr) (ob : List Byte) : IP := iprop(
  ⌜ob.length = 16 ∧ E.toNat % 8 = 0 ∧ E.toNat ≤ 2 ^ 47⌝ ∗
  ptsN vmEndA .discard rwPerm 8 E ∗ bytesQ optA .discard rwPerm ob ∗
  ptsN &vm_stack#64 .discard rwPerm 8 (E - 0x800000#64))

instance {E ob} : Persistent (vmRo E ob) := by unfold vmRo; infer_instance

/-- The deepest native stack `jit_compile` may use. -/
def jcW : Nat := 40000
/-- The native stack an activation of JIT code may use between `jit_enter` and its calls back
into `vm_call`. -/
def jeW : Nat := 64
/-- `vm_call`'s frame. -/
def vcF : Nat := 20
/-- The native stack used per level of `call_depth`. -/
def vcL : Nat := vcF + jeW
/-- Enough native stack for any runtime function the interpreter calls. -/
def vcR (nj : Nat) : Nat := natW nj + boW nj + uoW nj + geW nj + seW nj + 172 + 24 + jcW
/-- The native stack `vm_call` needs at `call_depth = d`. -/
def vcW (nj d : Nat) : Nat := vcF + vcR nj + (20000 - d) * vcL

/-- The interpreter's view of the world, besides the heap: the globals, the join state of
`to_string`, and `call_depth`. -/
abbrev vmWorld (nj d : Nat) : IP := iprop(rtWorld ∗ globalsInv ∗ joinSt nj ∗ cdIs d)

/-- The locals of a bytecode function's frame on entry with the arguments `vs`: the first
`nparams` arguments (missing ones `undefined`), then `undefined`. -/
def entryLs (fi : FnInfo) (vs : List (BitVec 64)) : List (BitVec 64) :=
  vs.take (min vs.length fi.nparams) ++ List.replicate (fi.fc.nlocals - min vs.length fi.nparams) undefV

/-- `r` is a possible result of calling the object at `c` with the arguments `vs`: if `c` is a
bytecode function, its code returns `r` from its entry frame (`Bc.Returns`). -/
def callSpec (c : Addr) (vs : List (BitVec 64)) (r : BitVec 64) : IP :=
  iprop(□ ∀ fi : FnInfo, objAt c (.fn fi) -∗ ⌜Bc.Returns fi.fc fi.consts ⟨0, entryLs fi vs, []⟩ r⌝)

instance {c vs r} : Persistent (callSpec (G := G) c vs r) := by unfold callSpec; infer_instance

theorem objAt_agree' {p : Addr} {k k' : Kind} : ⊢ objAt p k -∗ objAt p k' -∗ ⌜k = k'⌝ := by
  unfold objAt tyIs; iintro ⟨-, H1, -⟩ ⟨-, H2, -⟩
  iapply ghost_map_elem_agree HG.γh p _ _ k k'; iframe

theorem callSpec_fn {c : Addr} {fi : FnInfo} {vs : List (BitVec 64)} {r : BitVec 64}
    (h : Bc.Returns fi.fc fi.consts ⟨0, entryLs fi vs, []⟩ r) : objAt c (.fn fi) ⊢ callSpec c vs r := by
  unfold callSpec
  iintro #Ho !> %fi' #Ho'
  ihave %e := objAt_agree' $$ Ho Ho'
  cases e
  ipureintro; exact h

theorem callSpec_nat {c : Addr} {vs : List (BitVec 64)} {r : BitVec 64} :
    objAt c .nat ⊢ callSpec c vs r := by
  unfold callSpec
  iintro #Ho !> %fi' #Ho'
  ihave %e := objAt_agree' $$ Ho Ho'
  cases e

/-- The continuation of `vm_call(callee, args, argc)`, whose callers' frames below `args` hold the
values `rs` at `B` (the *lower roots*): in a later heap epoch `HG'` that kept the objects of `rs`, a
valid value in `a0`, the lower roots and the VM stack from `args` on (`m` words) handed back. -/
abbrev vcK (x f : Nat → BitVec 64) (nj d : Nat) (c : Addr) (vs : List (BitVec 64)) (B : Addr)
    (rs : List (BitVec 64)) (m : Nat) (Φ : Byte → IP) : IP :=
  iprop(∀ (HG' : HeapGS) (x' f' : Nat → BitVec 64), ⌜Clobbers x x' callerSaved ∧ FKeep f f'⌝ -∗
    epT HG HG' rs -∗ □ valOk (HG := HG') (x' 10) -∗ callSpec (HG := HG') c vs (x' 10) -∗
    vstk (HG := HG') B rs -∗
    slots (x 11) m -∗ slots (x 2 - BitVec.ofNat 64 (8 * vcW nj d)) (vcW nj d) -∗
    vmWorld (HG := HG') nj d -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

/-- `vm_call`'s continuation with its lower roots, which lie right below `args` and start at
`vm_stack` (the `m` words from `args` on end at `vm_stack_end`). -/
def vcKR (x f : Nat → BitVec 64) (nj d : Nat) (c : Addr) (vs : List (BitVec 64)) (m : Nat)
    (Φ : Byte → IP) : IP :=
  iprop(∃ (B : Addr) (rs : List (BitVec 64)),
    ⌜B.toNat % 8 = 0 ∧ B.toNat + 8 * rs.length = (x 11).toNat ∧ rs.length + m = 0x100000⌝ ∗
    vstk B rs ∗ vcK x f nj d c vs B rs m Φ)

/-- Return from `vm_call` without changing the heap epoch. -/
theorem vcKR_ret {x f : Nat → BitVec 64} {nj d m : Nat} {c : Addr} {vs : List (BitVec 64)}
    {Φ : Byte → IP} :
    vcKR x f nj d c vs m Φ ⊢ ∀ x' f', ⌜Clobbers x x' callerSaved ∧ FKeep f f'⌝ -∗ □ valOk (x' 10) -∗
      callSpec c vs (x' 10) -∗ slots (x 11) m -∗ slots (x 2 - BitVec.ofNat 64 (8 * vcW nj d)) (vcW nj d) -∗ vmWorld nj d -∗
      WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }} := by
  unfold vcKR
  iintro ⟨%B, %rs, -, Hl, HK⟩ %x' %f' %h #Hv #Hc Hm Hs HW
  iapply HK $$ %HG %x' %f' %h [] Hv Hc Hl Hm Hs HW
  iapply epT_refl

/-- Move the continuation to a later epoch that kept its lower roots. -/
theorem vcK_epoch {HG1 : HeapGS} {x f : Nat → BitVec 64} {nj d m : Nat} {c : Addr}
    {vs : List (BitVec 64)} {Φ : Byte → IP} {B : Addr} {rs R : List (BitVec 64)} (h : ∀ v ∈ rs, v ∈ R) :
    epT HG HG1 R ⊢ vcK (HG := HG) x f nj d c vs B rs m Φ -∗ vcK (HG := HG1) x f nj d c vs B rs m Φ := by
  iintro #T HK %HG' %x' %f' %hc #T' Hv Hcs Hl Hm Hs HW
  iapply HK $$ %HG' %x' %f' %hc [] Hv Hcs Hl Hm Hs HW
  iapply epT_trans (HG := HG) (HG' := HG1) (HG'' := HG') $$ [] T'
  iapply epT_mono (HG := HG) (HG' := HG1) h $$ T

/-- Rebuild the continuation with its lower roots in a later epoch. -/
theorem vcKR_mk {HG1 : HeapGS} {x f : Nat → BitVec 64} {nj d m : Nat} {c : Addr}
    {vs : List (BitVec 64)} {Φ : Byte → IP} {B : Addr} {rs : List (BitVec 64)}
    (hB : B.toNat % 8 = 0 ∧ B.toNat + 8 * rs.length = (x 11).toNat ∧ rs.length + m = 0x100000) :
    epT HG HG1 rs ⊢ vstk (HG := HG1) B rs -∗ vcK (HG := HG) x f nj d c vs B rs m Φ -∗
      vcKR (HG := HG1) x f nj d c vs m Φ := by
  iintro #T Hl HK
  unfold vcKR
  iexists B, rs
  isplitr; · ipureintro; exact hB
  iframe Hl
  iapply vcK_epoch (HG := HG) (HG1 := HG1) (fun _ h => h) $$ T HK

/-- The values `vs` at `a` in a later epoch, if all objects survive. -/
theorem vstk_epAll {HG' : HeapGS} : ∀ (vs : List (BitVec 64)) (a : Addr),
    epAll HG HG' ⊢ vstk (HG := HG) a vs -∗ vstk (HG := HG') a vs
  | [], _ => by simp only [vstk]; iintro - H; iexact H
  | v :: vs, a => by
    simp only [vstk]
    iintro #T ⟨H, #Hv, Hs⟩
    iframe H
    isplitr
    · ihave #Hv' := epAll_valOk (HG := HG) (HG' := HG') $$ T Hv
      iexact Hv'
    iapply vstk_epAll (HG' := HG') vs (a + 8) $$ T Hs

/-- **End the heap epoch**, keeping the objects of the roots `R` at `B`. For now nothing is freed. -/
theorem vm_epoch {B : Addr} {R : List (BitVec 64)} {nj d : Nat} :
    ⊢ vstk B R -∗ vmWorld nj d ==∗ ∃ HG' : HeapGS,
      vstk (HG := HG') B R ∗ vmWorld (HG := HG') nj d ∗ epT HG HG' R := by
  iintro Hv ⟨HW, HG, HJ, HD⟩
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, HR⟩
  imod heap_epoch $$ HH HG with ⟨%HG', HH, HG, #T⟩
  imodintro
  iexists HG'
  isplitl [Hv]; · iapply vstk_epAll (HG := HG) (HG' := HG') $$ T Hv
  isplitl [Hos HS He HA HH HR HG HJ HD]
  · isplitl [Hos HS He HA HH HR]
    · unfold rtWorld; iexists os; iframe
    iframe
  iapply epAll_epT (HG := HG) (HG' := HG') $$ T

/-- The frame of an interpreted call (`struct Frame` at `fr`) and its VM stack: the function
`p`, its locals `ls` and operand stack `st` at `a`, followed by `n` free words, and the saved
`pc`. The `sp` field is the operand stack depth. -/
def frameAt (fr : Addr) (p : Addr) (fi : FnInfo) (a : Addr) (pc : Nat) (ls st : List (BitVec 64))
    (n : Nat) : IP := iprop(
  ⌜ls.length = fi.fc.nlocals ∧ fi.fc.depthAt pc = st.length ∧ st.length ≤ fi.fc.maxStack⌝ ∗
  ptsN fr (.own 1) rwPerm 8 p ∗ ptsN (fr + 8) (.own 1) rwPerm 8 a ∗
  ptsN (fr + 16) (.own 1) rwPerm 4 (BitVec.ofNat 32 pc) ∗
  ptsN (fr + 20) (.own 1) rwPerm 4 (BitVec.ofNat 32 st.length) ∗
  anyBytes (fr + 24) 8 ∗ vstk a (ls ++ st) ∗ slots (a + BitVec.ofNat 64 (8 * (ls.length + st.length))) n)

end

/-- The specification of `vm_call(callee, args, argc)` (the safepoint wrapper): the `argc` valid
arguments `vs` at `args` are followed by `n` free words up to `vm_stack_end`. -/
def VC : IP := iprop(□ ∀ (_ : HeapGS) (x f : Nat → BitVec 64) (nj d n : Nat) (Φ : Byte → IP) (pm : Perm)
    (E : Addr) (ob : List Byte) (vs : List (BitVec 64)),
  ⌜x 0 = 0 ∧ x 3 = gpAddr ∧ (x 2).toNat % 16 = 0 ∧ 8 * vcW nj d ≤ (x 2).toNat ∧ nj ≤ 1000 ∧
    d ≤ 20000 ∧ x 12 = BitVec.ofNat 64 vs.length ∧ vs.length < 2 ^ 31 ∧ (x 11).toNat % 8 = 0 ∧
    (x 11).toNat + 8 * (vs.length + n) = E.toNat⌝ -∗
  □ rtCtx pm -∗ □ Φ 1 -∗ □ vmRo E ob -∗ □ valOk (x 10) -∗ vstk (x 11) vs -∗ slots (x 11 + BitVec.ofNat 64 (8 * vs.length)) n -∗
  slots (x 2 - BitVec.ofNat 64 (8 * vcW nj d)) (vcW nj d) -∗ vmWorld nj d -∗
  vcKR x f nj d (x 10 &&& ptrMask) vs (vs.length + n) Φ -∗
  WP (AExpr.run ⟨&vm_call#64, x, f⟩) {{ Φ }})

instance : Persistent (VC (G := G)) := by unfold VC; infer_instance

/-- The specification of `vm_call_body`: the same as `VC`, past the safepoint. -/
def VCB : IP := iprop(□ ∀ (_ : HeapGS) (x f : Nat → BitVec 64) (nj d n : Nat) (Φ : Byte → IP) (pm : Perm)
    (E : Addr) (ob : List Byte) (vs : List (BitVec 64)),
  ⌜x 0 = 0 ∧ x 3 = gpAddr ∧ (x 2).toNat % 16 = 0 ∧ 8 * vcW nj d ≤ (x 2).toNat ∧ nj ≤ 1000 ∧
    d ≤ 20000 ∧ x 12 = BitVec.ofNat 64 vs.length ∧ vs.length < 2 ^ 31 ∧ (x 11).toNat % 8 = 0 ∧
    (x 11).toNat + 8 * (vs.length + n) = E.toNat⌝ -∗
  □ rtCtx pm -∗ □ Φ 1 -∗ □ vmRo E ob -∗ □ valOk (x 10) -∗ vstk (x 11) vs -∗ slots (x 11 + BitVec.ofNat 64 (8 * vs.length)) n -∗
  slots (x 2 - BitVec.ofNat 64 (8 * vcW nj d)) (vcW nj d) -∗ vmWorld nj d -∗
  vcKR x f nj d (x 10 &&& ptrMask) vs (vs.length + n) Φ -∗
  WP (AExpr.run ⟨&vm_call_body#64, x, f⟩) {{ Φ }})

instance : Persistent (VCB (G := G)) := by unfold VCB; infer_instance

/-- The JIT's entry points, as used by the interpreter.

* `jit_compile(fn)` (`400066c4`) returns `NULL` or JIT code for `fn`.
* `jit_has_entry(jc, pc)` (`40007f84`) returns nonzero only if `jc` can be entered at `pc`.
* `jit_enter(jc, f, pc)` (`40007fa0`) runs the JIT code `jc` of the frame `f` from `pc`
  (`0`, or an entry at a jump target, where the code assumes no type facts). It returns `0`
  with a valid value in `f->ret`, or deoptimizes: returns `1` with `f->pc` and `f->sp`
  describing a consistent interpreter state. It may call `vm_call` one level deeper. -/
def JH : IP := iprop(
  (□ ∀ (_ : HeapGS) (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) (pm : Perm) (E : Addr)
      (ob : List Byte) (p : Addr) (fi : FnInfo),
    ⌜x 0 = 0 ∧ x 3 = gpAddr ∧ (x 2).toNat % 16 = 0 ∧ 8 * jcW ≤ (x 2).toNat ∧ x 10 = p ∧ nj ≤ 1000⌝ -∗
    □ rtCtx pm -∗ □ Φ 1 -∗ □ vmRo E ob -∗ objAt p (.fn fi) -∗
    slots (x 2 - BitVec.ofNat 64 (8 * jcW)) jcW -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
    (∀ x' f', ⌜Clobbers x x' callerSaved ∧ FKeep f f'⌝ -∗ jitOk p fi (x' 10) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * jcW)) jcW -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }}) -∗
    WP (AExpr.run ⟨&jit_compile#64, x, f⟩) {{ Φ }}) ∗
  (□ ∀ (x f : Nat → BitVec 64) (Φ : Byte → IP) (p : Addr) (fi : FnInfo) (pc : Nat),
    ⌜x 0 = 0 ∧ x 11 = BitVec.ofNat 64 pc ∧ pc < fi.fc.len⌝ -∗ jitCode p fi (x 10) -∗
    (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ (⌜x' 10 = 0⌝ ∨ jitEntry p fi (x 10) pc) -∗
      WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
    WP (AExpr.run ⟨&jit_has_entry#64, x, f⟩) {{ Φ }}) ∗
  (□ ∀ (HG : HeapGS) (x f : Nat → BitVec 64) (nj d : Nat) (Φ : Byte → IP) (pm : Perm) (E : Addr)
      (ob : List Byte) (p : Addr) (fi : FnInfo) (a : Addr) (pc : Nat) (ls st : List (BitVec 64)) (n : Nat)
      (B : Addr) (rs : List (BitVec 64)),
    ⌜x 0 = 0 ∧ x 3 = gpAddr ∧ (x 2).toNat % 16 = 0 ∧ 8 * (jeW + vcW nj (d + 1)) ≤ (x 2).toNat ∧
      nj ≤ 1000 ∧ d < 20000 ∧ x 12 = BitVec.ofNat 64 pc ∧ a.toNat % 8 = 0 ∧ (x 11).toNat % 8 = 0 ∧
      a.toNat + 8 * (ls.length + st.length + n) = E.toNat ∧
      fi.fc.nlocals + fi.fc.maxStack ≤ ls.length + st.length + n ∧
      B.toNat % 8 = 0 ∧ B.toNat + 8 * rs.length = a.toNat ∧ B.toNat + 0x800000 = E.toNat⌝ -∗
    □ rtCtx pm -∗ □ Φ 1 -∗ □ vmRo E ob -∗ ▷ VC -∗ objAt p (.fn fi) -∗ jitCode p fi (x 10) -∗
    (⌜pc = 0⌝ ∨ (jitEntry p fi (x 10) pc ∗ ⌜fi.tgts.getD pc 0 ≠ 0⌝)) -∗ frameAt (x 11) p fi a pc ls st n -∗
    vstk B rs -∗ slots (x 2 - BitVec.ofNat 64 (8 * (jeW + vcW nj (d + 1)))) (jeW + vcW nj (d + 1)) -∗
    vmWorld nj (d + 1) -∗
    (∀ (HG' : HeapGS) x' f', ⌜Clobbers x x' callerSaved ∧ FKeep f f'⌝ -∗ epT HG HG' rs -∗
      vstk (HG := HG') B rs -∗
      slots (x 2 - BitVec.ofNat 64 (8 * (jeW + vcW nj (d + 1)))) (jeW + vcW nj (d + 1)) -∗
      vmWorld (HG := HG') nj (d + 1) -∗
      ((⌜x' 10 = 0⌝ ∗ ptsN (x 11) (.own 1) rwPerm 8 p ∗
          ptsN (x 11 + 8) (.own 1) rwPerm 8 a ∗ anyBytes (x 11 + 16) 8 ∗
          (∃ r : BitVec 64, ptsN (x 11 + 24) (.own 1) rwPerm 8 r ∗ □ valOk (HG := HG') r ∗
            ⌜Bc.Returns fi.fc fi.consts ⟨pc, ls, st⟩ r⌝) ∗
          slots a (ls.length + st.length + n)) ∨
        (⌜x' 10 = 1⌝ ∗ ∃ pc' ls' st' n', ⌜pc' < fi.fc.len ∧ ls'.length + st'.length + n' =
          ls.length + st.length + n ∧
          Bc.Steps fi.fc fi.consts ⟨pc, ls, st⟩ ⟨pc', ls', st'⟩⌝ ∗ frameAt (HG := HG') (x 11) p fi a pc' ls' st' n')) -∗
      WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }}) -∗
    WP (AExpr.run ⟨&jit_enter#64, x, f⟩) {{ Φ }}))

instance : Persistent (JH (G := G)) := by unfold JH; infer_instance

end SafeJIT.Sep
