import SafeJIT.Holds
import SafeJIT.Sep.Intf.Vfprintf

/-! The interface of `SafeJIT.Sep.Snprintf`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! # Separation-logic `snprintf` and `sprintf`

Both build a buffer-mode sink on their stack, run `__fmt` and NUL-terminate the buffer.  Half of
the sink's `FILE *`, `buf` and `cap` fields stay with the caller, so their values are known again
after `__fmt` returns. -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

set_option linter.unusedSectionVars false

/-- The register arguments of `snprintf(buf, cap, fmt, …)`. -/
abbrev snArgs (x : Nat → BitVec 64) : List (BitVec 64) := [x 13, x 14, x 15, x 16, x 17]
/-- `buf` (`ws`) after `snprintf(buf, cap, …)` formatted `out`: its first `cap - 1` bytes, then NUL. -/
def SnOut (cap : Nat) (out ws : List Byte) : Prop :=
  ws.length = cap ∧ (∀ j, j < out.length → j < cap - 1 → ws.getD j 0 = out.getD j 0) ∧
    ws.getD (min out.length (cap - 1)) 0 = 0
/-- What the `printf` family returns after emitting `n` bytes. -/
def pfRet (n : Nat) : BitVec 64 := if 0x7fffffff < n then 0xffffffffffffffff#64 else BitVec.ofNat 64 n
section snk
variable (x f : Nat → BitVec 64) (os : OS) (m : Nat) (dqf : DFrac) (pf : Perm) (fs : List Byte)
  (ss : List StrR) (Φ : Byte → IP)

/-- The continuation of `snprintf`. -/
abbrev snK : IP :=
  iprop(∀ os' x' f' out ws, ⌜Clobbers x x' callerSaved ∧ FAg f f' ∧ SameFds os os' ∧ out.length ≤ m ∧
      (EObA fs (snArgs x) → (101#8 : Byte) ∈ out) ∧ SnOut (x 11).toNat out ws ∧ x' 10 = pfRet out.length⌝ -∗
    slots (x 2 - 1328) 166 -∗ osIs os' -∗ bytesAt (x 10) rwPerm ws -∗ bytesQ (x 12) dqf pf (fs ++ [0]) -∗
    strsAt ss -∗ bnAt eBn -∗ anyBytes eDig 780 -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
/-- The continuation of `sprintf`. -/
abbrev spK : IP :=
  iprop(∀ os' x' f' out ws, ⌜Clobbers x x' callerSaved ∧ FAg f f' ∧ SameFds os os' ∧ out.length ≤ m ∧
      (EObA fs (regArgs x) → (101#8 : Byte) ∈ out) ∧ SnOut (m + 1) out ws ∧ x' 10 = pfRet out.length⌝ -∗
    slots (x 2 - 1328) 166 -∗ osIs os' -∗ bytesAt (x 10) rwPerm ws -∗ bytesQ (x 11) dqf pf (fs ++ [0]) -∗
    strsAt ss -∗ bnAt eBn -∗ anyBytes eDig 780 -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
end snk

section snp
variable {x f : Nat → BitVec 64} {os : OS} {m : Nat} {dqf : DFrac} {pf : Perm} {fs : List Byte}
  {ss : List StrR} {Φ : Byte → IP}

/-- `snprintf(buf, cap, fmt, …)` (`4000c4b0`) with `cap ≠ 0` and at most five variadic arguments. -/
spec_theorem snprintf_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hpf : pf.r = true) (h0 : 0 ∉ fs)
    (hfs : fs.length < 2 ^ 64) (pm : Perm) (hpm : pm.r = true)
    (hV : ∃ mr, FmtS fs (snArgs x) ss mr ∧ mr ≤ m) (hcap : x 11 ≠ 0) (hmc : m + (x 11).toNat + 1 < 2 ^ 64)
    (hsl : 1328 ≤ (x 2).toNat) {ws0 : List Byte} (hws0 : ws0.length = (x 11).toNat) :
    ⊢ textCode -∗ □ fmtRo pm -∗ slots (x 2 - 1328) 166 -∗ osIs os -∗ bytesAt (x 10) rwPerm ws0 -∗
      bytesQ (x 12) dqf pf (fs ++ [0]) -∗ strsAt ss -∗ bnAt eBn -∗ anyBytes eDig 780 -∗
      snK x f os m dqf pf fs ss Φ -∗ WP (AExpr.run ⟨&snprintf#64, x, f⟩) {{ Φ }}

end snp

section spp
variable {x f : Nat → BitVec 64} {os : OS} {m : Nat} {dqf : DFrac} {pf : Perm} {fs : List Byte}
  {ss : List StrR} {Φ : Byte → IP}

/-- `sprintf(buf, fmt, …)` (`4000c54c`) emitting at most `m` bytes, with register arguments. -/
spec_theorem sprintf_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hpf : pf.r = true) (h0 : 0 ∉ fs)
    (hfs : fs.length < 2 ^ 64) (pm : Perm) (hpm : pm.r = true)
    (hV : ∃ mr, FmtS fs (regArgs x) ss mr ∧ mr ≤ m) (hm : m + 2 < 2 ^ 64)
    (hsl : 1328 ≤ (x 2).toNat) {ws0 : List Byte} (hws0 : ws0.length = m + 1) :
    ⊢ textCode -∗ □ fmtRo pm -∗ slots (x 2 - 1328) 166 -∗ osIs os -∗ bytesAt (x 10) rwPerm ws0 -∗
      bytesQ (x 11) dqf pf (fs ++ [0]) -∗ strsAt ss -∗ bnAt eBn -∗ anyBytes eDig 780 -∗
      spK x f os m dqf pf fs ss Φ -∗ WP (AExpr.run ⟨&sprintf#64, x, f⟩) {{ Φ }}

end spp

end SafeJIT.Sep
