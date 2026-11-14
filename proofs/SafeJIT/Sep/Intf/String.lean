import SafeJIT.Holds
import SafeJIT.Prog.Spec
import SafeJIT.Sep.Tactic

/-! The interface of `SafeJIT.Sep.String`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

omit G in
theorem setWidth_byte_inj' {b c : BitVec 8} (h : b.setWidth 64 = c.setWidth 64) : b = c := by
  bv_decide
omit G in
theorem cstr_getD_lt {s : List Byte} {i : Nat} (h0 : 0 ∉ s) (hi : i < s.length) :
    (s ++ [0]).getD i 0 ≠ 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  exact fun h => h0 (h ▸ List.getElem_mem hi)
omit G in
theorem cstr_getD_len (s : List Byte) : (s ++ [0]).getD s.length 0 = 0 := by
  simp [List.getD_eq_getElem?_getD]
omit G in
/-- A NUL inside `s ++ [0]` is the terminator. -/
theorem cstr_getD_zero {s : List Byte} {i : Nat} (h0 : 0 ∉ s) (hi : i ≤ s.length)
    (hz : (s ++ [0]).getD i 0 = 0) : i = s.length := by
  rcases Nat.lt_or_eq_of_le hi with h | h
  · exact absurd hz (cstr_getD_lt h0 h)
  · exact h
abbrev cmpRegs : List Nat := [10, 11, 12, 13, 14, 15]
/-! ## `strcmp`

```
4000d4a8: lbu  a4,0(a0)          4000d4c0: add  a3,a1,a5
          li   a5,0                        lbu  a3,0(a3)
          bnez a4,4000d4c0                 addi a5,a5,1
          j    4000d4e4                    add  a2,a0,a5
4000d4b8: lbu  a4,0(a2)                    beq  a3,a4,4000d4b8
          beqz a4,4000d4e0                 sext.w a0,a4; subw a0,a0,a3; ret
4000d4e0: add  a1,a1,a5
4000d4e4: lbu  a3,0(a1); li a0,0; subw a0,a0,a3; ret
```
-/

/-- `strcmp(a, b)` reads the two C strings. -/
spec_theorem strcmp_spec (x f : Nat → BitVec 64) (dqa dqb : DFrac) (pa pb : Perm) (hra : pa.r = true)
    (hrb : pb.r = true) (sa sb : List Byte) (hx0 : x 0 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ cstrQ (x 10) dqa pa sa -∗ cstrQ (x 11) dqb pb sb -∗
      (cstrQ (x 10) dqa pa sa -∗ cstrQ (x 11) dqb pb sb -∗
        ∀ x', ⌜Clobbers x x' cmpRegs⌝ -∗ WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&strcmp#64, x, f⟩) {{ Φ }}

/-! ## `strncmp`

```
4000d4f4: beqz a2,4000d524      4000d508: lbu  a5,0(a0)
          add  a2,a0,a2                   lbu  a4,0(a1)
          j    4000d508                   addi a0,a0,1
4000d500: beqz a5,4000d524                addi a1,a1,1
4000d504: beq  a0,a2,4000d524             beq  a5,a4,4000d500
                                          subw a0,a5,a4; ret
4000d524: li   a0,0; ret
```
-/

/-- `strncmp`'s result: `0` only if the strings agree on their first `n` bytes. -/
abbrev NcmpRes (n : Nat) (sa sb : List Byte) (r : BitVec 64) : Prop :=
  r = 0 → min n sa.length = min n sb.length
/-- `strncmp(a, b, n)` reads (prefixes of) the two C strings; it returns `0` only if they
agree on their first `n` bytes. -/
spec_theorem strncmp_spec (x f : Nat → BitVec 64) (dqa dqb : DFrac) (pa pb : Perm) (hra : pa.r = true)
    (hrb : pb.r = true) (sa sb : List Byte) (hx0 : x 0 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ cstrQ (x 10) dqa pa sa -∗ cstrQ (x 11) dqb pb sb -∗
      (cstrQ (x 10) dqa pa sa -∗ cstrQ (x 11) dqb pb sb -∗
        ∀ x', ⌜Clobbers x x' cmpRegs ∧ NcmpRes (x 12).toNat sa sb (x' 10)⌝ -∗
          WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&strncmp#64, x, f⟩) {{ Φ }}

/-! ## `memcmp`

```
4000d444: beqz a2,4000d478      4000d454: lbu  a4,0(a0)
          add  a2,a0,a2                   lbu  a5,0(a1)
          j    4000d454                   addi a0,a0,1
4000d450: beq  a0,a2,4000d478             addi a1,a1,1
                                          beq  a4,a5,4000d450
          li a0,1; bgeu a4,a5,4000d47c; li a0,-1; ret
4000d478: li   a0,0
4000d47c: ret
```
-/

/-- `memcmp(a, b, n)` reads `n` bytes of each range. -/
spec_theorem memcmp_spec (x f : Nat → BitVec 64) (dqa dqb : DFrac) (pa pb : Perm) (hra : pa.r = true)
    (hrb : pb.r = true) (sa sb : List Byte) (ha : (x 12).toNat ≤ sa.length)
    (hb : (x 12).toNat ≤ sb.length) (hx0 : x 0 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ bytesQ (x 10) dqa pa sa -∗ bytesQ (x 11) dqb pb sb -∗
      (bytesQ (x 10) dqa pa sa -∗ bytesQ (x 11) dqb pb sb -∗
        ∀ x', ⌜Clobbers x x' cmpRegs⌝ -∗ WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&memcmp#64, x, f⟩) {{ Φ }}

/-! ## `memmove`

```
4000d3d8: sub  a3,a0,a1            4000d3f0: lbu  a3,0(a5)
          mv   a5,a1                         addi a5,a5,1
          mv   a4,a0                         addi a4,a4,1
          bltu a3,a2,4000d408                sb   a3,-1(a4)
          beqz a2,4000d420                   bne  a5,a2,4000d3f0
          add  a2,a1,a2                      ret
4000d408: addi a2,a2,-1; add a5,a1,a2; lbu a4,0(a5); add a5,a0,a2; sb a4,0(a5)
          bnez a2,4000d408
4000d420: ret
```
-/

abbrev mvRegs : List Nat := [12, 13, 14, 15]
omit G in
@[simp] theorem extract_setWidth_byte (b : Byte) : BitVec.extractLsb' 0 8 (BitVec.setWidth 64 b) = b := by
  bv_decide
/-! ## `strcpy`

```
4000d52c: lbu  a4,0(a1)            4000d538: add  a2,a0,a5
          beqz a4,4000d55c                   addi a5,a5,1
          li   a5,0                          add  a3,a1,a5
                                             sb   a4,0(a2)
                                             lbu  a4,0(a3)
                                             bnez a4,4000d538
          add a5,a0,a5; sb zero,0(a5); ret
4000d55c: mv  a5,a0;    sb zero,0(a5); ret
```
-/

/-- `strcpy(dst, src)`: `dst` has room for `src` and its terminator. -/
spec_theorem strcpy_spec (x f : Nat → BitVec 64) (dq : DFrac) (ps pd : Perm) (hsr : ps.r = true)
    (hdr : pd.r = true) (hdw : pd.w = true) (s ds : List Byte)
    (hl : ds.length = s.length + 1) (hx0 : x 0 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ cstrQ (x 11) dq ps s -∗ bytesAt (x 10) pd ds -∗
      (cstrQ (x 11) dq ps s -∗ bytesAt (x 10) pd (s ++ [0]) -∗
        ∀ x', ⌜Clobbers x x' mvRegs⌝ -∗ WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&strcpy#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
