import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.Stdio
import SafeJIT.Sep.Model.Fmt

/-! The interface of `SafeJIT.Sep.Fmt`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-!
# Separation-logic specs for the formatting sink (`src/libc/fmt.c`)

A `sink` either buffers into a caller-owned byte array (`snprintf`/`sprintf`) or writes to a
`FILE` (`vfprintf`).  `sinkAt os o acc r` owns the sink, which has emitted `acc`, and a
budget of `r` more bytes.  A buffer holds the prefix of `acc` that fits.
-/
namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
variable [G : EngineGS]
set_option linter.unusedSectionVars false

section out
variable (x f : Nat → BitVec 64) (os : OS) (acc : List Byte) (dq : DFrac) (p : Perm) (bs : List Byte) (r : Nat)
  (Φ : Byte → IP)

/-- The continuation of `out(o, p, n)`. -/
abbrev outK : IP :=
  iprop(∀ os' x', ⌜Clobbers x x' callerSaved ∧ SameFds os os'⌝ -∗ slots (x 2 - 128) 16 -∗
    osIs os' -∗ sinkAt os' (x 10) (acc ++ bs) (r - bs.length) -∗ bytesQ (x 11) dq p bs -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
variable {x f os acc dq p bs r Φ}

set_option hygiene false in
/-- Reassemble `out`'s `slots (x 2 - 128) 16` from `HL` and `H0` … `H3`. -/
macro "out_slots" : tactic => `(tactic| (
  iapply (slots_split (a := x 2 - 128) (b := x 2 - 32) 12 4 (by bv_omega)).2
  isplitl [HL]; · iexact HL
  iapply slots_succ.2; isplitl [H0]; · first | iexact H0 | (iexists _; iexact H0)
  iapply slots_succ.2; isplitl [H1]; · first | iexact H1 | (iexists _; iexact H1)
  iapply slots_succ.2; isplitl [H2]; · first | iexact H2 | (iexists _; iexact H2)
  iapply slots_succ.2; isplitl [H3]; · first | iexact H3 | (iexists _; iexact H3)
  iempintro))
/-- `out(o, p, n)` (`4000b21c`): emit `p[0..n)` to the sink `o`. -/
spec_theorem out_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hlen : bs.length = (x 12).toNat)
    (hpr : p.r = true) (hr : bs.length ≤ r) :
    ⊢ textCode -∗ slots (x 2 - 128) 16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ bytesQ (x 11) dq p bs -∗
      outK x f os acc dq p bs r Φ -∗ WP (AExpr.run ⟨&out#64, x, f⟩) {{ Φ }}

end out
section pad
variable (f : Nat → BitVec 64) (Φ : Byte → IP) (s o : Addr) (c : Byte)

variable {f Φ s o c}

end pad

/-! ## `field` -/

set_option hygiene false in
/-- `Clobbers x z callerSaved` after `field`'s epilogue, from `hy : Clobbers x y fdClob` and `h2`. -/
macro "fd_clob" hy:ident : tactic => `(tactic| (
  intro j hj
  by_cases hj' : j ∈ fdClob
  · simp only [fdClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj hj'
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
    all_goals first
      | (exfalso; omega)
      | (simp (disch := decide) only [updX_same, updX_ne]; done)
      | (simp (disch := decide) only [updX_same, updX_ne]; rw [h2]; bv_omega)
  · simp only [fdClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj'
    simp (disch := omega) only [updX_ne]
    exact $hy j (by simp only [fdClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or]; omega)))
/-- The registers `field` may change before restoring. -/
abbrev fdClob : List Nat := 1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: 22 :: 23 :: 24 :: 25 :: 26 :: callerSaved
section field
variable (x f : Nat → BitVec 64) (os : OS) (acc : List Byte) (r : Nat) (left zero : BitVec 32) (width : BitVec 64)
  (dqp : DFrac) (pp : Perm) (pre : List Byte) (zeros : Nat) (dqb : DFrac) (pb : Perm) (body : List Byte)
  (Φ : Byte → IP)

/-- The continuation of `field`. -/
abbrev fieldK : IP :=
  iprop(∀ os' x', ⌜Clobbers x x' callerSaved ∧ SameFds os os'⌝ -∗ slots (x 2 - 272) 34 -∗
    osIs os' -∗
    sinkAt os' (x 10) (acc ++ fieldOut left zero width pre zeros body)
      (r - (fieldOut left zero width pre zeros body).length) -∗
    specAt (x 11) left zero width -∗ bytesQ (x 12) dqp pp pre -∗ bytesQ (x 15) dqb pb body -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
variable {x f os acc r left zero width dqp pp pre zeros dqb pb body Φ}

spec_theorem field_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0)
    (hpp : pp.r = true) (hpb : pb.r = true) (hp : x 13 = BitVec.ofNat 64 pre.length)
    (hz : x 14 = BitVec.ofNat 64 zeros) (hb : x 16 = BitVec.ofNat 64 body.length)
    (hn : pre.length + zeros + body.length < 2 ^ 64) (hr : (fieldOut left zero width pre zeros body).length ≤ r) :
    ⊢ textCode -∗ slots (x 2 - 272) 34 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗
      specAt (x 11) left zero width -∗ bytesQ (x 12) dqp pp pre -∗ bytesQ (x 15) dqb pb body -∗
      fieldK x f os acc r left zero width dqp pp pre zeros dqb pb body Φ -∗
      WP (AExpr.run ⟨&field#64, x, f⟩) {{ Φ }}

end field

section fmtint
variable (f : Nat → BitVec 64) (Φ : Byte → IP) (sp : Addr)

variable {f Φ sp}

section intk
variable (x f : Nat → BitVec 64) (os : OS) (acc : List Byte) (r : Nat) (left : BitVec 32) (width : BitVec 64)
  (prec : BitVec 32) (Φ : Byte → IP)

/-- The continuation of `fmt_int`. -/
abbrev intK : IP :=
  iprop(∀ os' x' out zero', ⌜Clobbers x x' callerSaved ∧ SameFds os os' ∧ out.length ≤ intMax width prec⌝ -∗
    slots (x 2 - 320) 40 -∗ osIs os' -∗ sinkAt os' (x 10) (acc ++ out) (r - out.length) -∗
    specAt (x 11) left zero' width -∗ ptsN (x 11 + 16) (.own 1) rwPerm 4 prec -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
variable {x f os acc r left width prec Φ} {zero : BitVec 32}

/-- `fmt_int(o, spec, v, neg, base, upper)` (`&fmt_int`) emits at most `intMax width prec` bytes. -/
spec_theorem fmt_int_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm pd : Perm)
    (hpm : pm.r = true) (hpd : pd.r = true) (du dl : List Byte) (hdu : du.length = 16) (hdl : dl.length = 16)
    (hneg : x 13 = 0 ∨ x 13 = 1) (hb1 : 0 < (x 14).toNat) (hb2 : (x 14).toNat ≤ 16)
    (hr : intMax width prec ≤ r) :
    ⊢ textCode -∗ □ bytesQ &"0123456789ABCDEF"#64 .discard pd du -∗ □ bytesQ &"0123456789abcdef"#64 .discard pd dl -∗
      □ bytesQ &"-"#64 .discard pm [45] -∗ slots (x 2 - 320) 40 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗
      specAt (x 11) left zero width -∗ ptsN (x 11 + 16) (.own 1) rwPerm 4 prec -∗
      intK x f os acc r left width prec Φ -∗ WP (AExpr.run ⟨&fmt_int#64, x, f⟩) {{ Φ }}

end intk
end fmtint

end SafeJIT.Sep
