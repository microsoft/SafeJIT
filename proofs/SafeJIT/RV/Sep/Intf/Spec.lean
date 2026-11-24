import SafeJIT.Holds
import SafeJIT.RV.Sep.Tactic
import SafeJIT.RV.Sep.Sys
import SafeJIT.RV.Prog.Spec

/-! The interface of `SafeJIT.Sep.Spec`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-! ## `strlen`

```
4000d480: lbu  a5,0(a0)       4000d490: addi a0,a0,1
          addi a4,a0,0                  add  a5,a4,a0
          addi a0,zero,0                lbu  a5,0(a5)
          beq  a5,zero,4000d4a4         bne  a5,zero,4000d490
                                        jalr zero,0(ra)
                              4000d4a4: jalr zero,0(ra)
```
-/

/-- `strlen(s)`: the length of the C string `s`. -/
spec_theorem strlen_spec (x f : Nat → BitVec 64) (dq : DFrac) (p : Perm) (hpr : p.r = true)
    (s : List Byte) (hx0 : x 0 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ cstrQ (x 10) dq p s -∗
      (cstrQ (x 10) dq p s -∗ ∀ x', ⌜Clobbers x x' [10, 14, 15] ∧
          x' 10 = BitVec.ofNat 64 s.length⌝ -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&strlen#64, x, f⟩) {{ Φ }}

/-! ## `memcpy`

```
4000d3b4: beq  a2,zero,4000d3d4   4000d3c0: lbu  a4,0(a1)
          addi a5,a0,0                      addi a1,a1,1
          add  a2,a1,a2                     addi a5,a5,1
                                            sb   a4,-1(a5)
                                            bne  a1,a2,4000d3c0
                                  4000d3d4: jalr zero,0(ra)
```

The source and destination are separate resources, so they cannot overlap.
-/

/-- `memcpy(dst, src, n)`: the `n` source bytes are copied into the
destination, which is separate from the source. -/
spec_theorem memcpy_spec (x f : Nat → BitVec 64) (dq : DFrac) (ps pd : Perm) (hsr : ps.r = true)
    (hdr : pd.r = true) (hdw : pd.w = true) (bs ds : List Byte) (hl : bs.length = ds.length)
    (hlen : bs.length < 2 ^ 64) (h12 : x 12 = BitVec.ofNat 64 bs.length) (hx0 : x 0 = 0)
    (Φ : Byte → IP) :
    ⊢ textCode -∗ bytesQ (x 11) dq ps bs -∗ bytesAt (x 10) pd ds -∗
      (bytesQ (x 11) dq ps bs -∗ bytesAt (x 10) pd bs -∗ ∀ x', ⌜Clobbers x x' [11, 12, 14, 15]⌝ -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&memcpy#64, x, f⟩) {{ Φ }}

/-! ## `_Exit`

```
4000dfd8: addi a6,a0,0     li a2,0; li a3,0; li a4,0; li a5,0
          li   a7,94       ecall
          addi a0,a6,0     jal zero,4000dfdc
          li   a1,0
```
-/

/-- `_Exit(code)` terminates the process with `code`. -/
spec_theorem exit_spec (x f : Nat → BitVec 64) (hx0 : x 0 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ Φ ((x 10).setWidth 8) -∗ WP (AExpr.run ⟨&_Exit#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
