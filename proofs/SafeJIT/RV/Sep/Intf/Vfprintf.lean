import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.Printf

/-! The interface of `SafeJIT.Sep.Vfprintf`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! # Separation-logic `vfprintf` and `fprintf`

`vfprintf(f, fmt, ap)` builds a `FILE`-mode sink on its stack, runs `__fmt`, flushes an
unbuffered stream and checks the error flag.  It keeps half of the sink's `FILE *` field, so
`__fmt` must hand back the very stream it was given. -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

set_option linter.unusedSectionVars false

section vfk
variable (x f : Nat → BitVec 64) (os : OS) (dqf : DFrac) (pf : Perm) (fs : List Byte) (dqa : DFrac)
  (pa : Perm) (args : List (BitVec 64)) (ss : List StrR) (Φ : Byte → IP)

/-- The continuation of `vfprintf`. -/
abbrev vfK : IP :=
  iprop(∀ os' x' f', ⌜Clobbers x x' callerSaved ∧ FAg f f' ∧ SameFds os os'⌝ -∗
    slots (x 2 - 1248) 156 -∗ osIs os' -∗ (∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt (x 10) fd u af pos) -∗
    bytesQ (x 11) dqf pf (fs ++ [0]) -∗ argsAt (x 12) dqa pa args -∗ strsAt ss -∗ bnAt eBn -∗
    anyBytes eDig 780 -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
/-- What `vfprintf` holds besides the stream once `__fmt` has returned. -/
abbrev vfRest : IP :=
  iprop(slots (x 2 - 48 - 1200) 150 ∗ ptsN (x 2 - 48) (.own 1) rwPerm 8 (x 10) ∗ word8 (x 2 - 48 + 8) ∗
    word8 (x 2 - 48 + 8 + 8) ∗ word8 (x 2 - 48 + 8 + 8 + 8) ∗
    ptsN (x 2 - 48 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 8) ∗
    ptsN (x 2 - 48 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1) ∗
    bytesQ (x 11) dqf pf (fs ++ [0]) ∗ argsAt (x 12) dqa pa args ∗ strsAt ss ∗ bnAt eBn ∗
    anyBytes eDig 780 ∗ vfK x f os dqf pf fs dqa pa args ss Φ)
end vfk

section vfp
variable {x f : Nat → BitVec 64} {os : OS} {fd u af : BitVec 32} {pos m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {dqa : DFrac} {pa : Perm} {args : List (BitVec 64)} {ss : List StrR} {Φ : Byte → IP}

set_option hygiene false in
/-- Repack `vfRest`. -/
macro "vf_rest" : tactic => `(tactic| (
  ihave HR : vfRest x f os dqf pf fs dqa pa args ss Φ $$ [HS H0 W1 W2 W3 HR]
  · isplitl [HS]; · iexact HS
    isplitl [H0]; · iexact H0
    isplitl [W1]; · iexact W1
    isplitl [W2]; · iexact W2
    isplitl [W3]; · iexists _; iexact W3
    iexact HR))
set_option hygiene false in
/-- Reassemble `fileAt (x 10) …` from its fields. -/
macro "vf_file" : tactic => `(tactic| (
  isplitr; · ipureintro; assumption
  isplitl [Hfd]; · iexact Hfd
  isplitl [Hu]; · iexact Hu
  isplitl [Haf]; · iexact Haf
  isplitl [Herr]; · iexists _; iexact Herr
  isplitl [Hpos]; · iexact Hpos
  iexact Hbuf))
spec_theorem vfprintf_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hap : (x 12).toNat % 8 = 0)
    (hpf : pf.r = true) (hpa : pa.r = true) (h0 : 0 ∉ fs) (hm : m < 2 ^ 64) (hfs : fs.length < 2 ^ 64)
    (pm : Perm) (hpm : pm.r = true) (hV : ∃ mr, FmtS fs args ss mr ∧ mr ≤ m) (hfp : x 10 ≠ 0)
    (hout : OutFd os fd) (hsl : 1248 ≤ (x 2).toNat) :
    ⊢ textCode -∗ □ fmtRo pm -∗ slots (x 2 - 1248) 156 -∗ osIs os -∗ fileAt (x 10) fd u af pos -∗
      bytesQ (x 11) dqf pf (fs ++ [0]) -∗ argsAt (x 12) dqa pa args -∗ strsAt ss -∗ bnAt eBn -∗
      anyBytes eDig 780 -∗ vfK x f os dqf pf fs dqa pa args ss Φ -∗
      WP (AExpr.run ⟨&vfprintf#64, x, f⟩) {{ Φ }}

end vfp

section fpk
variable (x f : Nat → BitVec 64) (os : OS) (dqf : DFrac) (pf : Perm) (fs : List Byte) (ss : List StrR)
  (Φ : Byte → IP)

/-- The continuation of `fprintf`. -/
abbrev fpK : IP :=
  iprop(∀ os' x' f', ⌜Clobbers x x' callerSaved ∧ FAg f f' ∧ SameFds os os'⌝ -∗
    slots (x 2 - 1328) 166 -∗ osIs os' -∗ (∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt (x 10) fd u af pos) -∗
    bytesQ (x 11) dqf pf (fs ++ [0]) -∗ strsAt ss -∗ bnAt eBn -∗ anyBytes eDig 780 -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
end fpk

/-- The variadic arguments that `fprintf` passes in registers. -/
abbrev regArgs (x : Nat → BitVec 64) : List (BitVec 64) := [x 12, x 13, x 14, x 15, x 16, x 17]
section fpp
variable {x f : Nat → BitVec 64} {os : OS} {fd u af : BitVec 32} {pos m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {ss : List StrR} {Φ : Byte → IP}

/-- `fprintf(f, fmt, …)` (`4000cbf8`) with at most six variadic arguments (`a2` … `a7`). -/
spec_theorem fprintf_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hpf : pf.r = true) (h0 : 0 ∉ fs)
    (hm : m < 2 ^ 64) (hfs : fs.length < 2 ^ 64) (pm : Perm) (hpm : pm.r = true)
    (hV : ∃ mr, FmtS fs (regArgs x) ss mr ∧ mr ≤ m) (hfp : x 10 ≠ 0) (hout : OutFd os fd)
    (hsl : 1328 ≤ (x 2).toNat) :
    ⊢ textCode -∗ □ fmtRo pm -∗ slots (x 2 - 1328) 166 -∗ osIs os -∗ fileAt (x 10) fd u af pos -∗
      bytesQ (x 11) dqf pf (fs ++ [0]) -∗ strsAt ss -∗ bnAt eBn -∗ anyBytes eDig 780 -∗
      fpK x f os dqf pf fs ss Φ -∗ WP (AExpr.run ⟨&fprintf#64, x, f⟩) {{ Φ }}

end fpp

end SafeJIT.Sep
