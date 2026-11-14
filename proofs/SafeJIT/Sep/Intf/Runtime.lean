import SafeJIT.Holds
import SafeJIT.Sep.Intf.Perror

/-! The interface of `SafeJIT.Sep.Runtime`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! # The engine runtime in separation logic

`xmalloc`, `xrealloc`, their out-of-memory exits, `js_error` and `mk_number`. -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

set_option linter.unusedSectionVars false

/-- `"out of memory\n"`. -/
def oomMsg : List Byte := [111, 117, 116, 32, 111, 102, 32, 109, 101, 109, 111, 114, 121, 10]
/-- `"Uncaught "`. -/
def uncMsg : List Byte := [85, 110, 99, 97, 117, 103, 104, 116, 32]
/-- The runtime's read-only data: the out-of-memory and uncaught-error messages. -/
abbrev rtRo (pm : Perm) : IP :=
  iprop(bytesQ &"out of memory\n"#64 .discard pm oomMsg ∗ bytesQ &"Uncaught "#64 .discard pm uncMsg)
/-- The common out-of-memory exit: `fwrite("out of memory\n", 1, 14, stderr); exit(1)`. -/
spec_theorem oom_exit {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} (pc : Addr)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hpc : pc = &xmalloc+0x24#64 ∨ pc = &str_new+0x88#64 ∨ pc = &str_value+0x90#64 ∨ pc = &array_new+0xa8#64 ∨
      pc = &install_natives+0xa4#64) :
    ⊢ textCode -∗ □ rtRo pm -∗ slots (x 2 - 128) 16 -∗ osIs os -∗ stdStreams os -∗ Φ 1 -∗
      WP (AExpr.run ⟨pc, x, f⟩) {{ Φ }}

/-- The size `xmalloc(n)` asks for: `n`, or `1` if `n = 0`. -/
abbrev xmSize (v : BitVec 64) : Nat := if v = 0 then 1 else v.toNat
/-- The continuation of `xmalloc`. -/
abbrev xmK (x f : Nat → BitVec 64) (os : OS) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ mblock (x' 10) (xmSize (x 10)) (List.replicate (xmSize (x 10)) 0) -∗
    allocInv -∗ slots (x 2 - 144) 18 -∗ osIs os -∗ stdStreams os -∗ errno -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
/-- `xmalloc(n)` (`400082e8`): a fresh zeroed block of `max n 1` bytes, or exit on out-of-memory. -/
spec_theorem xmalloc_spec {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 144) 18 -∗ osIs os -∗ stdStreams os -∗ errno -∗
      allocInv -∗ xmK x f os Φ -∗ WP (AExpr.run ⟨&xmalloc#64, x, f⟩) {{ Φ }}

/-- `xrealloc.part.0` (`400080b4`): the out-of-memory exit of `xrealloc`. -/
spec_theorem oom_part {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ rtRo pm -∗ slots (x 2 - 144) 18 -∗ osIs os -∗ stdStreams os -∗ Φ 1 -∗
      WP (AExpr.run ⟨&xrealloc_part_0#64, x, f⟩) {{ Φ }}

/-- The old block passed to `realloc`. -/
abbrev oldBlk (p : Addr) (bs : List Byte) : IP := iprop(⌜p = 0 ∧ bs = []⌝ ∨ mblock p bs.length bs)
theorem oldBlk_freeable {p : Addr} {bs : List Byte} : oldBlk p bs ⊢ freeable p := by
  iintro (⟨%h, -⟩ | H)
  · iexists 0, []; ileft; ipureintro; exact h
  · iapply mblock_freeable $$ H
/-- The continuation of `xrealloc(p, n)` on the block `bs` at `p`: the old block comes back
only if it was kept. -/
abbrev xrK (x f : Nat → BitVec 64) (os : OS) (bs : List Byte) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗
    (⌜x' 10 = x 10 ∧ xmSize (x 11) ≤ bs.length⌝ ∗ oldBlk (x 10) bs ∨
      mblock (x' 10) (xmSize (x 11)) (bs ++ List.replicate (xmSize (x 11) - bs.length) 0)) -∗
    allocInv -∗ slots (x 2 - 160) 20 -∗ osIs os -∗ stdStreams os -∗ errno -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
/-- `xrealloc(p, n)` (`4000832c`): grow the block `bs` at `p` to `max n 1` bytes (in place if it
already fits), or exit on out-of-memory. -/
spec_theorem xrealloc_spec {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {bs : List Byte}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 160) 20 -∗ osIs os -∗ stdStreams os -∗ errno -∗
      allocInv -∗ oldBlk (x 10) bs -∗ xrK x f os bs Φ -∗ WP (AExpr.run ⟨&xrealloc#64, x, f⟩) {{ Φ }}

/-- `v` is a NaN-boxed number: a double below the tag space or a tagged int32. -/
def IsNum (v : BitVec 64) : Prop := v < 0xFFF9000000000000#64 ∨ v >>> 48 = 0xFFF9#64
/-- The callee-saved FP registers `fs0..fs11` are preserved. -/
def FKeep (f f' : Nat → BitVec 64) : Prop := ∀ r, (r = 8 ∨ r = 9 ∨ (18 ≤ r ∧ r ≤ 27)) → f' r = f r
/-- `mk_number`'s int32 range bounds `-2^31` and `2^31 - 1`. -/
abbrev mkRo (pm : Perm) : IP :=
  iprop(ptsN &__SDATA_BEGIN__#64 .discard pm 8 0xc1e0000000000000#64 ∗
    ptsN &sdata+0x8#64 .discard pm 8 0x41dfffffffc00000#64)
/-- The continuation of `mk_number`. -/
abbrev mkK (x f : Nat → BitVec 64) (Φ : Byte → IP) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FKeep f f' ∧ IsNum (x' 10)⌝ -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
omit G in
theorem FKeep.rfl' {f : Nat → BitVec 64} : FKeep f f := fun _ _ => rfl
spec_theorem mk_number_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} (hx0 : x 0 = 0)
    (hpm : pm.r = true) :
    ⊢ textCode -∗ □ mkRo pm -∗ mkK x f Φ -∗ WP (AExpr.run ⟨&mk_number#64, x, f⟩) {{ Φ }}

/-- `js_error(fmt, ...)` (`400081cc`): flush `stdout`, print `Uncaught ` and the formatted message
to `stderr`, and exit with status 1. -/
spec_theorem js_error_spec {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm pf : Perm} {dqf : DFrac}
    {fs : List Byte} {ss : List StrR}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1360 ≤ (x 2).toNat)
    (hpm : pm.r = true) (hpf : pf.r = true) (h0 : 0 ∉ fs) (hfs : fs.length < 2 ^ 64)
    (hV : ∃ mr, FmtS fs [x 11, x 12, x 13, x 14, x 15, x 16, x 17] ss mr ∧ mr < 2 ^ 64) :
    ⊢ textCode -∗ □ fmtRo pm -∗ □ rtRo pm -∗ slots (x 2 - 1360) 170 -∗ osIs os -∗ stdStreams os -∗
      bytesQ (x 10) dqf pf (fs ++ [0]) -∗ strsAt ss -∗ bnAt eBn -∗ anyBytes eDig 780 -∗ Φ 1 -∗
      WP (AExpr.run ⟨&js_error#64, x, f⟩) {{ Φ }}

/-- `js_error(fmt)` with a `%`-free format. -/
spec_theorem js_error_lit {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm pf : Perm} {dqf : DFrac}
    {fs : List Byte} (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
    (hsl : 1360 ≤ (x 2).toNat) (hpm : pm.r = true) (hpf : pf.r = true) (h0 : 0 ∉ fs) (hp : 37 ∉ fs)
    (hfs : fs.length < 2 ^ 64) :
    ⊢ textCode -∗ □ fmtRo pm -∗ □ rtRo pm -∗ slots (x 2 - 1360) 170 -∗ osIs os -∗ stdStreams os -∗
      bytesQ (x 10) dqf pf (fs ++ [0]) -∗ bnAt eBn -∗ anyBytes eDig 780 -∗ Φ 1 -∗
      WP (AExpr.run ⟨&js_error#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
