import SafeJIT.Holds
import SafeJIT.Prog.Spec
import SafeJIT.Sep.Sys
import SafeJIT.Sep.Tactic

/-! The interface of `SafeJIT.Sep.LibcSys`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The global pointer `gp` of the image. -/
abbrev gpAddr : Addr := &global_pointer#64
abbrev errnoAddr : Addr := &errno#64
/-- Ownership of `errno`. -/
def errno : IP := iprop(∃ w : BitVec (8 * 4), ptsN errnoAddr (.own 1) rwPerm 4 w)
/-- `__syscall_ret` reports a kernel error `r ∈ [-4095, -1]`. -/
def sysFailed (r : BitVec 64) : Prop := r + 4095#64 ≤ 4094#64
instance (r : BitVec 64) : Decidable (sysFailed r) := by unfold sysFailed; infer_instance
/-- The result of `__syscall_ret r`. -/
def sysRetVal (r : BitVec 64) : BitVec 64 := if sysFailed r then -1 else r
omit G in
theorem sysFailed_iff (r : BitVec 64) : sysFailed r ↔ Sys.isErr r := by
  unfold sysFailed Sys.isErr
  constructor
  · intro h; exact ⟨(0 - r).toNat, by bv_omega, by bv_omega, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_decide⟩
  · rintro ⟨e, h1, h2, rfl⟩; bv_omega
theorem errno_intro {w : BitVec (8 * 4)} : ptsN errnoAddr (.own 1) rwPerm 4 w ⊢ errno := by
  unfold errno; iintro H; iexists w; iexact H
theorem errno_open : errno ⊢ ∃ w : BitVec (8 * 4), ptsN errnoAddr (.own 1) rwPerm 4 w := by
  unfold errno; exact .rfl
set_option hygiene false in
/-- The `__syscall_ret` tail of a wrapper on the result `v`, up to its `ret`:
splits on `hf : sysFailed v`, storing `errno` (`He`) on failure. -/
macro "sl_errno" v:term : tactic => `(tactic| (
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  by_cases hf : sysFailed $v
  rw [if_pos (by unfold sysFailed at hf; bv_decide)]
  sl_step Hc
  ihave He := errno_open $$ He
  icases He with ⟨%w, He⟩
  sl_step Hc with He
  ihave He := errno_intro $$ He
  sl_step Hc
  sl_step Hc
  rotate_left
  rw [if_neg (by unfold sysFailed at hf; bv_decide)]
  repeat sl_step Hc
  rotate_left))
/-- `mmap(0, len, prot, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0)`: `-1`, or fresh zeroed
pages below `Sys.userTop` (a mapping reaching above it is unmapped again and
reported as `ENOMEM`). -/
spec_theorem mmap_spec (x f : Nat → BitVec 64) (os : OS) (hx0 : x 0 = 0) (hgp : x 3 = gpAddr)
    (ha : x 10 = 0) (hlen : 0 < (x 11).toNat) (hfl : (x 13).toNat = Sys.MAP_PRIVATE_ANON)
    (hfd : x 14 = -1) (hof : x 15 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ osIs os -∗ errno -∗
      (∀ v L x', ⌜Clobbers x x' [10, 12, 13, 14, 15, 16, 17] ∧ x' 10 = v ∧
          ((v = -1 ∧ L = 0) ∨ (MmapOk v L ∧ L = pageUp (x 11).toNat))⌝ -∗
        bytesAt v (Perm.ofProt (x 12)) (List.replicate L 0) -∗ osIs os -∗ errno -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&mmap#64, x, f⟩) {{ Φ }}

/-- `munmap(addr, len)` of an owned, page-aligned mapping. -/
spec_theorem munmap_spec (x f : Nat → BitVec 64) (os : OS) (p : Perm) (bs : List Byte) (hx0 : x 0 = 0)
    (hgp : x 3 = gpAddr) (hal : Sys.pageAligned (x 10)) (hlen : bs.length = (x 11).toNat)
    (hpg : bs.length % pageSize = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ osIs os -∗ errno -∗ bytesAt (x 10) p bs -∗
      (∀ bs' x', ⌜Clobbers x x' [10, 12, 13, 14, 15, 17] ∧
          ((x' 10 = -1 ∧ bs' = bs) ∨ (x' 10 = 0 ∧ bs' = []))⌝ -∗
        bytesAt (x 10) p bs' -∗ osIs os -∗ errno -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&munmap#64, x, f⟩) {{ Φ }}

/-- `mprotect(addr, len, prot)` of an owned, page-aligned mapping. -/
spec_theorem mprotect_spec (x f : Nat → BitVec 64) (os : OS) (p : Perm) (bs : List Byte) (hx0 : x 0 = 0)
    (hgp : x 3 = gpAddr) (hal : Sys.pageAligned (x 10)) (hlen : bs.length = (x 11).toNat)
    (hpg : bs.length % pageSize = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ osIs os -∗ errno -∗ bytesAt (x 10) p bs -∗
      (∀ p' x', ⌜Clobbers x x' [10, 13, 14, 15, 17] ∧
          ((x' 10 = -1 ∧ p' = p) ∨ (x' 10 = 0 ∧ p' = Perm.ofProt (x 12)))⌝ -∗
        bytesAt (x 10) p' bs -∗ osIs os -∗ errno -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&mprotect#64, x, f⟩) {{ Φ }}

/-- `clock_gettime(clk, ts)` into an owned 16-byte `ts`. -/
spec_theorem clock_gettime_spec (x f : Nat → BitVec 64) (os : OS) (p : Perm) (w : BitVec (8 * 16))
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hpw : p.w = true) (Φ : Byte → IP) :
    ⊢ textCode -∗ osIs os -∗ errno -∗ ptsN (x 11) (.own 1) p 16 w -∗
      (∀ w' x', ⌜Clobbers x x' [10, 12, 13, 14, 15, 17] ∧ (x' 10 = -1 ∨ x' 10 = 0)⌝ -∗
        ptsN (x 11) (.own 1) p 16 w' -∗ osIs os -∗ errno -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&clock_gettime#64, x, f⟩) {{ Φ }}

/-- `__riscv_flush_icache(start, end, flags)`: on success the read-only bytes
`bs` become coherent with the instruction cache. -/
spec_theorem flush_icache_spec (x f : Nat → BitVec 64) (os : OS) {dq : DFrac} {p : Perm}
    {bs : List Byte} {a : Addr} (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hpw : p.w = false)
    (Φ : Byte → IP) :
    ⊢ textCode -∗ osIs os -∗ errno -∗ bytesQ a dq p bs -∗
      (∀ x', ⌜Clobbers x x' [10, 13, 14, 15, 17]⌝ -∗
        ((⌜x' 10 = -1⌝ ∗ bytesQ a dq p bs) ∨
          (⌜x' 10 = 0⌝ ∗ bytesQ a .discard p bs ∗ cleanN a bs.length)) -∗
        osIs os -∗ errno -∗ WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&__riscv_flush_icache#64, x, f⟩) {{ Φ }}

/-! ## `syscall` and `__syscall_ret`

`syscall(n, a, …)` shifts its arguments into place and executes its `ecall`
(at `&__syscall+0x1c`, followed by `ret`); the caller applies the rule of `Sep.Sys`
for its syscall there.
-/

/-- The registers at the `ecall` of `syscall(n, a0, …, a5)`. -/
def syscallRegs (x : Nat → BitVec 64) : Nat → BitVec 64 :=
  updX (updX (updX (updX (updX (updX (updX x 17 (x 10)) 10 (x 11)) 11 (x 12)) 12 (x 13)) 13 (x 14))
    14 (x 15)) 15 (x 16)
spec_theorem syscall_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) :
    ⊢ textCode -∗ WP (AExpr.run ⟨&__syscall+0x1c#64, syscallRegs x, f⟩) {{ Φ }} -∗
      WP (AExpr.run ⟨&__syscall#64, x, f⟩) {{ Φ }}

/-- `__syscall_ret(r)`: `-1` with `errno` set on a kernel error, else `r`. -/
spec_theorem syscall_ret_spec (x f : Nat → BitVec 64) (hx0 : x 0 = 0) (hgp : x 3 = gpAddr)
    (Φ : Byte → IP) :
    ⊢ textCode -∗ errno -∗
      (errno -∗ ∀ x', ⌜Clobbers x x' [10, 14, 15] ∧ x' 10 = sysRetVal (x 10)⌝ -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&__syscall_ret#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
