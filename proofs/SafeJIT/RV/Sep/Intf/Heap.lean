import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.Runtime
import SafeJIT.RV.Jit.Code
import SafeJIT.RV.Sep.Intf.StrtodTail
import SafeJIT.Sep.Model.Heap
import SafeJIT.RV.Sep.LayoutRV
import SafeJIT.Sep.Model.HeapExt

/-! The interface of `SafeJIT.Sep.Heap`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem si_eq {m : AMem} {ns obs nt} :
    stateInterp (GF := EngineS) m ns obs nt = memInterp m := rfl
/-- Owning a cell shows its address is a user address. -/
theorem wp_cell_user {E : CoPset} {r : ARegs} {Φ : Byte → IP} {a : Addr} {dq : DFrac} {c : Cell} :
    ⊢ (a ↦ₘ{dq} c) -∗ (⌜UserAddr a⌝ -∗ (a ↦ₘ{dq} c) -∗ WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  unfold ptsC
  iintro Hc H
  rw [wp_unfold.to_eq]
  simp only [wp.pre, ToVal.toVal, si_eq]
  iintro %σ %ns %obs %obs' %nt Hσ
  ihave Hσ := (show memInterp σ ⊢ memInterp σ from .rfl) $$ Hσ
  unfold memInterp
  icases Hσ with ⟨%h, Hauth, %hok, Hos, Hcl⟩
  ihave %hh := ghost_map_lookup $$ Hauth Hc
  have hu := hok.user _ _ hh
  ispecialize H $$ %hu Hc %σ %ns %obs %obs' %nt
  iapply H
  iexists h
  iframe Hauth Hos Hcl
  ipureintro; exact hok
/-- Owning `n ≥ 1` cells at `a` shows `a` is a user address. -/
theorem wp_ptsN_user {E : CoPset} {r : ARegs} {Φ : Byte → IP} {a : Addr} {dq : DFrac} {p : Perm}
    {n : Nat} {w : BitVec (8 * (n + 1))} :
    ⊢ ptsN a dq p (n + 1) w -∗ (⌜UserAddr a⌝ -∗ ptsN a dq p (n + 1) w -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro Hp H
  simp only [ptsN]
  icases Hp with ⟨H0, Hr⟩
  iapply wp_cell_user $$ H0
  iintro %hu H0
  iapply H $$ %hu
  iframe
/-! ## The JIT model -/

/-- The input of `jit_compile` for the function `fi`, with some type feedback, from which the JIT
compiled without failing. -/
def jitIn (fi : FnInfo) (i : Jit.JIn) : Prop :=
  i.fc = fi.fc ∧ i.consts = fi.consts ∧ i.tgts = fi.tgts ∧ i.helpers = Jit.helpersAddr ∧
    i.globals = Jit.globalsAddr ∧ i.ics = fi.icsP ∧ (Jit.compile i).failed = false ∧ 4 * (Jit.compile i).buf.length < 2 ^ 31
/-- The `pc_map` entry of the JIT code of `i` at `pc`: the byte offset of its code, or `-1`. -/
def jcMap (i : Jit.JIn) (pc : Nat) : BitVec 32 :=
  BitVec.ofInt 32 (if 0 ≤ (Jit.compile i).pcMap.getD pc (-1) then 4 * (Jit.compile i).pcMap.getD pc (-1) else -1)
/-- The RV64 JIT (`src/jit.c`), modelled by `Jit.compile`. -/
instance rvJit : JitModel where
  In := Jit.JIn
  ok := jitIn
  pcMap := jcMap
  code mem i := Jit.codeAt mem (Jit.compile i).buf
  code_persist _ _ := inferInstance
theorem jitCode_rv {p : Addr} {fi : FnInfo} {j : Addr} : jitCode p fi j = iprop(∃ (i : Jit.JIn) (mem pmA : Addr),
  ⌜jitIn fi i ∧ j.toNat % 8 = 0 ∧ pmA.toNat % 4 = 0⌝ ∗ ptsN j .discard rwPerm 8 mem ∗ ptsN (j + 16#64) .discard rwPerm 8 pmA ∗
  Jit.codeAt mem (Jit.compile i).buf ∗
  □ (∀ pc, ⌜pc < fi.fc.len⌝ → ptsN (pmA + BitVec.ofNat 64 (4 * pc)) .discard rwPerm 4 (jcMap i pc))) := rfl

section heap
variable [HG : HeapGS]

/-- `gc_add(o)`: add the fresh collectible object `o`, its fields initialized, to the heap. -/
spec_theorem gc_add_spec {LS : List Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP} {k : Kind} (hk : k.Coll)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr)
    (hp : (x 10).toNat % 16 = 0 ∧ 16 ≤ (x 10).toNat ∧ (x 10).toNat < 2 ^ 47) :
    ⊢ textCode -∗ heapL LS -∗ ptsN (x 10) (.own 1) rwPerm 4 k.code -∗ objRest (x 10) k -∗
      objBody (x 10) k -∗ newBlk (x 10) k -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ heapL LS -∗ objAt (x 10) k -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gc_add#64, x, f⟩) {{ Φ }}

/-- `gc_add_fn(fn)`: add the fresh function `fn`, its fields initialized, to the heap and to the
registry `gc_fns` (a fresh `{fn, next}` cell, never freed). -/
spec_theorem gc_add_fn_spec {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {fi : FnInfo}
    {p : Addr} (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true)
    (h10 : x 10 = p) (hp : p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat < 2 ^ 47) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 160) 20 -∗ osIs os -∗ stdStreams os -∗ errno -∗
      allocInv -∗ heapInv -∗ ptsN p (.own 1) rwPerm 4 (Kind.fn fi).code -∗ objRest p (.fn fi) -∗
      objBody p (.fn fi) -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 160) 20 -∗ osIs os -∗ stdStreams os -∗ errno -∗
        allocInv -∗ heapInv -∗ objAt p (.fn fi) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gc_add_fn#64, x, f⟩) {{ Φ }}

/-! ## The runtime's context and world -/

/-- The read-only data after `.text`, starting at `&_etext`. -/
def roImg (pm : Perm) : IP := bytesQ &_etext#64 .discard pm postText
omit G HG in
theorem postText_length : postText.length = postTextLen := by decide +kernel
omit G HG in
/-- A coarse bound on the size of `.rodata` (and what follows it in the text segment). -/
theorem postTextLen_lt : postTextLen < 2 ^ 20 := by decide
omit HG in
/-- A NUL-terminated string at offset `j` of the read-only data. -/
theorem roImg_str {pm : Perm} (j : Nat) (s : List Byte)
    (h : (postText.drop j).take (s.length + 1) = s ++ [0]) (hj : j ≤ postTextLen) :
    roImg pm ⊢ bytesQ (&_etext#64 + BitVec.ofNat 64 j) .discard pm (s ++ [0]) := by
  unfold roImg
  refine (bytesQ_split postText j _).1.trans (sep_elim_right.trans ?_)
  rw [postText_length, Nat.min_eq_left hj]
  refine (bytesQ_split _ (s.length + 1) _).1.trans (sep_elim_left.trans ?_)
  rw [h]
/-- The runtime's `.sdata` `double` constants (`+∞`, `-∞`, NaN, `1.0`, `2^31`, `2^32`, …); the
value of `1.0` is fixed. -/
def numRo : IP :=
  iprop(roWord &sdata+0x20#64 ∗ roWord &sdata+0x28#64 ∗ roWord &sdata+0x30#64 ∗
    ptsN &sdata+0x38#64 .discard rwPerm 8 0x3ff0000000000000#64 ∗
    roWord &sdata+0x10#64 ∗ roWord &sdata+0x18#64 ∗ roWord &sdata+0x40#64 ∗ roWord &sdata+0x48#64 ∗
    roWord &sdata+0x50#64 ∗ roWord &sdata+0x58#64)
instance : Persistent numRo := by unfold numRo; infer_instance
theorem numRo_at (a : Addr) (h : a = &sdata+0x20#64 ∨ a = &sdata+0x28#64 ∨ a = &sdata+0x30#64 ∨
    a = &sdata+0x38#64 ∨ a = &sdata+0x10#64 ∨ a = &sdata+0x18#64 ∨ a = &sdata+0x40#64 ∨
    a = &sdata+0x48#64 ∨ a = &sdata+0x50#64 ∨ a = &sdata+0x58#64) :
    numRo ⊢ ∃ w : BitVec (8 * 8), ptsN a .discard rwPerm 8 w := by
  unfold numRo roWord
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · iintro ⟨H, -⟩; iexact H
  · iintro ⟨-, H, -⟩; iexact H
  · iintro ⟨-, -, H, -⟩; iexact H
  · iintro ⟨-, -, -, H, -⟩; iexists _; iexact H
  · iintro ⟨-, -, -, -, H, -⟩; iexact H
  · iintro ⟨-, -, -, -, -, H, -⟩; iexact H
  · iintro ⟨-, -, -, -, -, -, H, -⟩; iexact H
  · iintro ⟨-, -, -, -, -, -, -, H, -⟩; iexact H
  · iintro ⟨-, -, -, -, -, -, -, -, H, -⟩; iexact H
  · iintro ⟨-, -, -, -, -, -, -, -, -, H⟩; iexact H
/-- The constant `1.0` (`++` and `--`). -/
theorem numRo_one : numRo ⊢ ptsN &sdata+0x38#64 .discard rwPerm 8 0x3ff0000000000000#64 := by
  unfold numRo; iintro ⟨-, -, -, H, -⟩; iexact H
/-- The debugging output's read-only data in `.data`: the opcode names `op_names`. -/
def dbgRo : IP := bytesQ &op_names#64 .discard rwPerm (dataBytes.take 360)
instance : Persistent dbgRo := by unfold dbgRo; infer_instance
/-- The persistent context of the runtime: its code and read-only data. -/
def rtCtx (pm : Perm) : IP :=
  iprop(⌜pm.r = true⌝ ∗ textCode ∗ fmtRo pm ∗ rtRo pm ∗ (mkRo rwPerm ∗ numRo ∗ dbgRo) ∗ roImg pm)
instance {pm} : Persistent (rtCtx pm) := by unfold rtCtx roImg dbgRo; infer_instance
omit HG in
theorem rtCtx_num {pm : Perm} : rtCtx pm ⊢ numRo := by
  unfold rtCtx; iintro ⟨-, -, -, -, ⟨-, H, -⟩, -⟩; iexact H
omit HG in
theorem rtCtx_dbg {pm : Perm} : rtCtx pm ⊢ dbgRo := by
  unfold rtCtx; iintro ⟨-, -, -, -, ⟨-, -, H⟩, -⟩; iexact H
/-- `strtod`'s static scratch: `dig`, `num` and `den`. -/
abbrev sdWorld : IP := iprop(anyBytes sdDig 801 ∗ bnAt sdNum ∗ bnAt sdDen)
/-- The runtime's mutable world: the kernel, the standard streams, `errno`,
the allocator, the heap and `printf`'s and `strtod`'s scratch buffers. -/
def rtWorld : IP := iprop(∃ os, osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗ heapInv ∗
  bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld)
/-- The runtime's world with the loans `LS` outstanding: allocation is still possible. -/
def rtWorldL (LS : List Addr) : IP := iprop(∃ os, osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗
  heapL LS ∗ bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld)
/-- View a live object in the runtime's world. -/
theorem rtWorld_view {p : Addr} {k : Kind} :
    ⊢ rtWorld -∗ objAt p k -∗ ∃ dq, objView p dq k ∗ (objView p dq k -∗ rtWorld) := by
  iintro HW #Ho
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, HR⟩
  icases heap_view $$ HH Ho with ⟨%dq, Hv, Hcl⟩
  iexists dq; iframe Hv
  iintro Hv
  iexists os; iframe
  iapply Hcl $$ Hv
/-- Read access to the type word of a live object in the runtime's world. -/
theorem rtWorld_ty {p : Addr} {k : Kind} :
    ⊢ rtWorld -∗ objAt p k -∗ ∃ dq, ptsN p dq rwPerm 4 k.code ∗ (ptsN p dq rwPerm 4 k.code -∗ rtWorld) := by
  iintro HW #Ho
  icases rtWorld_view $$ HW Ho with ⟨%dq, Hv, Hcl⟩
  icases objView_ty $$ Hv with ⟨Ht, Hv⟩
  iexists dq; iframe Ht
  iintro Ht
  iapply Hcl; iapply Hv $$ Ht
/-- Read access to a live string in the runtime's world. -/
theorem rtWorld_str {p : Addr} {cs : List Byte} :
    ⊢ rtWorld -∗ objAt p (.str cs) -∗ ∃ dq, ptsN p dq rwPerm 4 0 ∗
      ptsN (p + 4#64) dq rwPerm 4 (BitVec.ofNat 32 cs.length) ∗ bytesQ (p + 8#64) dq rwPerm (cs ++ [0]) ∗
      (ptsN p dq rwPerm 4 0 -∗ ptsN (p + 4#64) dq rwPerm 4 (BitVec.ofNat 32 cs.length) -∗
        bytesQ (p + 8#64) dq rwPerm (cs ++ [0]) -∗ rtWorld) := by
  iintro HW #Ho
  icases rtWorld_view $$ HW Ho with ⟨%dq, Hv, Hcl⟩
  simp only [objView]
  icases Hv with ⟨H0, H1, H2⟩
  iexists dq; iframe H0; iframe H1; iframe H2
  iintro H0 H1 H2
  iapply Hcl; iframe
/-- The heap in the runtime's world. -/
theorem rtWorld_heap : rtWorld ⊢ heapInv ∗ (heapInv -∗ rtWorld) := by
  unfold rtWorld
  iintro ⟨%os, Hos, HS, He, HA, HH, HR⟩
  iframe HH
  iintro HH; iexists os; iframe
/-- Borrow a live string out of the runtime's world, keeping the rest of the world usable. -/
theorem rtWorld_borrow_str {p : Addr} {cs : List Byte} :
    ⊢ rtWorld -∗ objAt p (.str cs) -∗ ∃ dq, rtWorldL [p] ∗ ptsN p dq rwPerm 4 0 ∗
      ptsN (p + 4#64) dq rwPerm 4 (BitVec.ofNat 32 cs.length) ∗ bytesQ (p + 8#64) dq rwPerm (cs ++ [0]) ∗
      (ptsN p dq rwPerm 4 0 -∗ ptsN (p + 4#64) dq rwPerm 4 (BitVec.ofNat 32 cs.length) -∗
        bytesQ (p + 8#64) dq rwPerm (cs ++ [0]) -∗ rtWorldL [p] -∗ rtWorld) := by
  iintro HW #Ho
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, HR⟩
  icases heap_borrow_str (LS := []) $$ HH Ho with ⟨%dq, HH, H0, H1, H2, Hret⟩
  iexists dq; iframe H0 H1 H2
  isplitl [Hos HS He HA HH HR]
  · unfold rtWorldL; iexists os; iframe
  iintro H0 H1 H2 HW
  unfold rtWorldL
  icases HW with ⟨%os', Hos, HS, He, HA, HH, HR⟩
  ihave HH := Hret $$ H0 H1 H2 HH
  iexists os'; iframe
/-- `free(p)` in the runtime's world. -/
spec_theorem free_rt {x f : Nat → BitVec 64} {Φ : Byte → IP} (hx0 : x 0 = 0) :
    ⊢ textCode -∗ rtWorld -∗ freeable (x 10) -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ rtWorld -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&free#64, x, f⟩) {{ Φ }}

/-! ## Strings -/
/-- The continuation of `str_new`. -/
abbrev strK (x f : Nat → BitVec 64) (dq : DFrac) (ps : Perm) (bs : List Byte) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ objAt (x' 10) (.str bs) -∗ bytesQ (x 10) dq ps bs -∗
    slots (x 2 - 1392) 174 -∗ rtWorld -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
/-- The continuation of `str_new` with the loans `LS` outstanding. -/
abbrev strKL (LS : List Addr) (x f : Nat → BitVec 64) (dq : DFrac) (ps : Perm) (bs : List Byte)
    (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ objAt (x' 10) (.str bs) -∗ bytesQ (x 10) dq ps bs -∗
    slots (x 2 - 1392) 174 -∗ rtWorldL LS -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
/-- `str_new(s, len)` (`40008248`), with the loans `LS` outstanding. -/
spec_theorem str_new_specL {LS : List Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm ps : Perm} {dq : DFrac}
    {bs : List Byte}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1392 ≤ (x 2).toNat)
    (hps : ps.r = true) (hlen : bs.length = (x 11).toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (x 2 - 1392) 174 -∗ rtWorldL LS -∗ bytesQ (x 10) dq ps bs -∗
      strKL LS x f dq ps bs Φ -∗ WP (AExpr.run ⟨&str_new#64, x, f⟩) {{ Φ }}

/-- `str_new(s, len)` (`40008248`): a new string object holding the `len` bytes at `s`. -/
spec_theorem str_new_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm ps : Perm} {dq : DFrac} {bs : List Byte}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1392 ≤ (x 2).toNat)
    (hps : ps.r = true) (hlen : bs.length = (x 11).toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (x 2 - 1392) 174 -∗ rtWorld -∗ bytesQ (x 10) dq ps bs -∗
      strK x f dq ps bs Φ -∗ WP (AExpr.run ⟨&str_new#64, x, f⟩) {{ Φ }}

/-- The continuation of `str_value`. -/
abbrev strVK (x f : Nat → BitVec 64) (dq : DFrac) (ps : Perm) (bs : List Byte) (Φ : Byte → IP) : IP :=
  iprop(∀ x' p, ⌜Clobbers x x' callerSaved⌝ -∗ ⌜x' 10 = objTag ||| p⌝ -∗ objAt p (.str bs) -∗
    bytesQ (x 10) dq ps bs -∗ slots (x 2 - 1392) 174 -∗ rtWorld -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
/-- `str_value(s, len)` (`40008420`): `str_new` tagged as a value. -/
spec_theorem str_value_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm ps : Perm} {dq : DFrac} {bs : List Byte}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1392 ≤ (x 2).toNat)
    (hps : ps.r = true) (hlen : bs.length = (x 11).toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (x 2 - 1392) 174 -∗ rtWorld -∗ bytesQ (x 10) dq ps bs -∗
      strVK x f dq ps bs Φ -∗ WP (AExpr.run ⟨&str_value#64, x, f⟩) {{ Φ }}

end heap

end SafeJIT.Sep
