import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.FmtE
import SafeJIT.Sep.Model.Printf

/-! The interface of `SafeJIT.Sep.Printf`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! # Separation-logic `__fmt`: the format-string interpreter

`__fmt(o, fmt, ap)` walks the format string and dispatches to `out`, `fmt_int`, `field`
and `fmt_e`. Its specification is phrased in terms of an abstract parser (`parseDir`) that
mirrors the C code of `fmt.c` on the bytes of the format string, the argument words `args`
(stored at `ap`), and the list `ss` of the strings that the `%s` directives read, in order.
`FmtS fs args ss m` says the format `fs` emits at most `m` bytes. -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

set_option linter.unusedSectionVars false

/-! ## The directive parser -/

namespace Dir

end Dir

/-! ## Format specifications -/

/-! ## Read-only data -/

/-- Jump-table targets, indexed by the conversion byte `c` (`c - 69 < 52`). -/
def tgt0 (c : Byte) : BitVec 32 :=
  if c = 69 ∨ c = 101 then &__fmt+0x4f4#32 else if c = 99 then &__fmt+0x5f8#32
  else if c = 115 then &__fmt+0x58c#32 else if c = 88 ∨ c = 117 ∨ c = 120 then &__fmt+0x3ac#32
  else if c = 105 then &__fmt+0x650#32 else &__fmt+0x2c8#32
def tgtH (c : Byte) : BitVec 32 :=
  if c = 69 ∨ c = 101 then &__fmt+0x4f4#32 else if c = 99 then &__fmt+0x5f8#32
  else if c = 115 then &__fmt+0x58c#32 else if c = 88 ∨ c = 117 ∨ c = 120 then &__fmt+0x4d4#32
  else if c = 105 then &__fmt+0x528#32 else &__fmt+0x2c8#32
def tgtL (c : Byte) : BitVec 32 :=
  if c = 69 ∨ c = 101 then &__fmt+0x4f4#32 else if c = 99 then &__fmt+0x5f8#32
  else if c = 115 then &__fmt+0x58c#32 else if c = 88 ∨ c = 117 ∨ c = 120 then &__fmt+0x518#32
  else if c = 105 then &__fmt+0x3ec#32 else &__fmt+0x2c8#32
/-- The `.rodata` that `__fmt` and its callees read. -/
abbrev fmtRo (pm : Perm) : IP :=
  iprop(bytesQ &fr+0x100#64 .discard pm (tblB (fun k => tgt0 (BitVec.ofNat 8 (k + 69))) 52) ∗
    bytesQ &rodata+0x22a8#64 .discard pm (tblB (fun k => tgtH (BitVec.ofNat 8 (k + 69))) 52) ∗
    bytesQ &rodata+0x2378#64 .discard pm (tblB (fun k => tgtL (BitVec.ofNat 8 (k + 69))) 52) ∗
    bytesQ &"%"#64 .discard pm [37] ∗ bytesQ &"    %4x:  %08x  "+0x10#64 .discard pm [0] ∗
    bytesQ &"(null)"#64 .discard pm [40, 110, 117, 108, 108, 41, 0] ∗
    (∃ du dl : List Byte, ⌜du.length = 16 ∧ dl.length = 16⌝ ∗
      bytesQ &"0123456789ABCDEF"#64 .discard pm du ∗ bytesQ &"0123456789abcdef"#64 .discard pm dl) ∗
    bytesQ &"-"#64 .discard pm [45] ∗ bytesQ &"."#64 .discard pm [46] ∗ eStrs pm)
/-! ## `__fmt`'s frame -/

/-- The registers `__fmt`'s body may change (before restoring them). -/
abbrev fClob : List Nat := 1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: 22 :: 23 :: 24 :: 25 :: callerSaved
/-- The loop registers at `be2c`: `i` format bytes and `k` arguments consumed. -/
def FRegs (x y : Nat → BitVec 64) (i k : Nat) : Prop :=
  Clobbers x y fClob ∧ y 2 = x 2 - 128 ∧ y 9 = x 10 ∧ y 18 = x 12 + BitVec.ofNat 64 (8 * k) ∧
    y 19 = 1#64 ∧ y 20 = 0xffffffffffffffff#64 ∧ y 21 = 37#64 ∧ y 22 = 48#64 ∧
    y 23 = x 11 + BitVec.ofNat 64 i ∧ y 24 = 0xcccccc1#64
section fmtk
variable (x f : Nat → BitVec 64) (os : OS) (acc : List Byte) (r m : Nat) (dqf : DFrac) (pf : Perm)
  (fs : List Byte) (dqa : DFrac) (pa : Perm) (args : List (BitVec 64)) (ss : List StrR) (Φ : Byte → IP)

/-- The continuation of `__fmt`. -/
abbrev fmtK : IP :=
  iprop(∀ os' x' f' out, ⌜Clobbers x x' callerSaved ∧ FAg f f' ∧ SameFds os os' ∧ out.length ≤ m ∧
      (EObA fs args → (101#8 : Byte) ∈ out)⌝ -∗
    slots (x 2 - 1200) 150 -∗ osIs os' -∗ sinkAt os' (x 10) (acc ++ out) (r - out.length) -∗
    bytesQ (x 11) dqf pf (fs ++ [0]) -∗ argsAt (x 12) dqa pa args -∗ strsAt ss -∗ bnAt eBn -∗
    anyBytes eDig 780 -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
end fmtk

section floop
variable {x f : Nat → BitVec 64} {os : OS} {acc : List Byte} {r m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {dqa : DFrac} {pa : Perm} {args : List (BitVec 64)} {ss : List StrR} {Φ : Byte → IP}

end floop

/-! ## The directive dispatch state -/

/-- The registers at a directive handler: `%t` at format offset `i`, `k` arguments consumed
before it; `s9` points past the directive and `s0` at its value argument. -/
def FDRegs (x y : Nat → BitVec 64) (fs t : List Byte) (i k : Nat) : Prop :=
  Clobbers x y fClob ∧ y 2 = x 2 - 128 ∧ y 9 = x 10 ∧ y 18 = x 12 + BitVec.ofNat 64 (8 * k) ∧
    y 19 = 1#64 ∧ y 20 = 0xffffffffffffffff#64 ∧ y 21 = 37#64 ∧ y 22 = 48#64 ∧
    y 23 = x 11 + BitVec.ofNat 64 i ∧ y 24 = 0xcccccc1#64 ∧
    y 25 = x 11 + BitVec.ofNat 64 (fs.length - (parseDir t).rest.length) ∧
    y 8 = x 12 + BitVec.ofNat 64 (8 * (k + (parseDir t).valSlot))
section fdisp
variable (x f : Nat → BitVec 64) (os : OS) (acc : List Byte) (r m : Nat) (dqf : DFrac) (pf : Perm)
  (fs : List Byte) (dqa : DFrac) (pa : Perm) (args : List (BitVec 64)) (ss : List StrR) (Φ : Byte → IP)

end fdisp

section handlers
variable {x f : Nat → BitVec 64} {os : OS} {acc : List Byte} {r m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {dqa : DFrac} {pa : Perm} {args : List (BitVec 64)} {ss : List StrR} {Φ : Byte → IP}

end handlers

section handlers2
variable {x f : Nat → BitVec 64} {os : OS} {acc : List Byte} {r m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {dqa : DFrac} {pa : Perm} {args : List (BitVec 64)} {ss : List StrR} {Φ : Byte → IP}

end handlers2

section fpost
variable (x f : Nat → BitVec 64) (os : OS) (acc : List Byte) (r m : Nat) (dqf : DFrac) (pf : Perm)
  (fs : List Byte) (dqa : DFrac) (pa : Perm) (args : List (BitVec 64)) (ss : List StrR) (Φ : Byte → IP)

end fpost

section handlers3
variable {x f : Nat → BitVec 64} {os : OS} {acc : List Byte} {r m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {dqa : DFrac} {pa : Perm} {args : List (BitVec 64)} {ss : List StrR} {Φ : Byte → IP}

end handlers3

open Lean Meta Elab Tactic in
/-- Run straight-line code and branches up to one of `tgts`, reading an 8-byte value slot `hv`
(split into `hv` and `hhi` for a 4-byte load). -/
partial def slRunCore (hc hv hhi : Ident) (tgts : List Nat) : TacticM Unit := do
  let gs ← getGoals
  let mut out : Array MVarId := #[]
  for g in gs do
    if ← g.isAssigned then continue
    unless (← instantiateMVars (← g.getType)).consumeMData.isAppOfArity ``Iris.ProofMode.Entails' 4 do
      out := out.push g; continue
    setGoals [g]
    let pcE ← slGoalPcExpr g
    if pcE.isAppOfArity ``ite 5 then
      evalTactic (← `(tactic| sl_cases))
    else
      let pc ← slGoalPc g
      if tgts.contains pc then
        out := out.push g; continue
      let some k := pcIndex? pc | throwError "sl_run: {pc} is not in .text"
      match textAt k with
      | .insn i =>
        if i.accessKind == 1 then
          match i with
          | .lw .. | .lwu .. =>
            evalTactic (← `(tactic| ihave ⟨$hv:ident, $hhi:ident⟩ := (ptsN_8_split _).1 $$ $hv:ident))
          | _ => pure ()
          evalTactic (← `(tactic| sl_step $hc:ident with $hv:ident))
        else evalTactic (← `(tactic| sl_step $hc:ident))
      | _ => throwError "sl_run: ecall at {pc}"
    slRunCore hc hv hhi tgts
    out := out ++ (← getGoals)
  setGoals out.toList
open Lean Elab Tactic in
elab "sl_run " hc:ident hv:ident hhi:ident " to " tgts:term:max,+ : tactic => do
  let ns ← tgts.getElems.toList.mapM fun t => do
    let some n := (← liftMacroM <| expandMacros t).isNatLit?
      | throwErrorAt t "expected an address literal"
    pure n
  slRunCore hc hv hhi ns
section loaders
variable {x f : Nat → BitVec 64} {os : OS} {acc : List Byte} {r m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {dqa : DFrac} {pa : Perm} {args : List (BitVec 64)} {ss : List StrR} {Φ : Byte → IP}

end loaders

section strs
variable {g : Nat → BitVec 64} {a : Addr} {dq : DFrac} {p : Perm} {bs : List Byte} {Φ : Byte → IP}

end strs

section stail
variable {x f : Nat → BitVec 64} {os : OS} {acc : List Byte} {r m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {dqa : DFrac} {pa : Perm} {args : List (BitVec 64)} {ss : List StrR} {Φ : Byte → IP}
  {a : Addr} {dq : DFrac} {p : Perm} {bs : List Byte}

end stail

/-! ## The conversion dispatch -/

section disp
variable {x f : Nat → BitVec 64} {os : OS} {acc : List Byte} {r m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {dqa : DFrac} {pa : Perm} {args : List (BitVec 64)} {ss : List StrR} {Φ : Byte → IP}

end disp

syntax "dregs" : tactic
macro_rules | `(tactic| dregs) => `(tactic| (intro j hj _; simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj; simp (disch := omega) only [updX_ne]))
syntax "dregs0" : tactic
macro_rules | `(tactic| dregs0) => `(tactic| (intro j hj; simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj; simp (disch := omega) only [updX_ne]))
/-- The dispatch state at the length modifier `q`: `FDRegs` up to `s9 = x11 + q`. -/
def DPre (x : Nat → BitVec 64) (fs t : List Byte) (i k q : Nat) (y : Nat → BitVec 64) : Prop :=
  FDRegs x (updX y 25 (x 11 + BitVec.ofNat 64 (fs.length - (parseDir t).rest.length))) fs t i k ∧
  y 25 = x 11 + BitVec.ofNat 64 q ∧ y 0 = 0 ∧ fs.drop q = (pprec (pw t).2.2).2 ∧ q ≤ fs.length ∧ 0 ∉ fs
section disp
variable {x f : Nat → BitVec 64} {os : OS} {acc : List Byte} {r m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {dqa : DFrac} {pa : Perm} {args : List (BitVec 64)} {ss : List StrR} {Φ : Byte → IP}

end disp

omit G in
theorem DPre.of {x y : Nat → BitVec 64} {fs t : List Byte} {i k q : Nat} (h : FRegs x y i k)
    (h8 : y 8 = x 12 + BitVec.ofNat 64 (8 * (k + (parseDir t).valSlot))) (h25 : y 25 = x 11 + BitVec.ofNat 64 q)
    (hy0 : y 0 = 0) (hr : fs.drop q = (pprec (pw t).2.2).2) (hq : q ≤ fs.length) (hz : 0 ∉ fs) :
    DPre x fs t i k q y := by
  obtain ⟨hy, h2, h9, h18, h19, h20, h21, h22, h23, h24⟩ := h
  refine ⟨⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h25, hy0, hr, hq, hz⟩
  · by_cases e : j = 25
    · subst e; exact absurd (by decide) hj
    · rw [updX_ne _ _ _ _ e]; exact hy j hj
  all_goals simp (disch := decide) only [updX_ne, updX_same]
  all_goals assumption
syntax "fregs" : tactic
macro_rules | `(tactic| fregs) => `(tactic| (intro j hj _ _; simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj; simp (disch := omega) only [updX_ne]))
section parse
variable {x : Nat → BitVec 64} {dqf : DFrac} {pf : Perm} {dqa : DFrac} {pa : Perm}
  {args : List (BitVec 64)} {Φ : Byte → IP}

end parse

section parse2
variable {x : Nat → BitVec 64} {dqf : DFrac} {pf : Perm} {Φ : Byte → IP}

end parse2

section parse3
variable {x : Nat → BitVec 64} {dqf : DFrac} {pf : Perm} {dqa : DFrac} {pa : Perm}
  {args : List (BitVec 64)} {Φ : Byte → IP}

end parse3

section parse4
variable {x : Nat → BitVec 64} {dqf : DFrac} {pf : Perm} {dqa : DFrac} {pa : Perm}
  {args : List (BitVec 64)} {Φ : Byte → IP}

end parse4

section parse5
variable {x : Nat → BitVec 64} {dqf : DFrac} {pf : Perm} {dqa : DFrac} {pa : Perm}
  {args : List (BitVec 64)} {Φ : Byte → IP}

end parse5

section parse6
variable {x : Nat → BitVec 64} {dqf : DFrac} {pf : Perm} {Φ : Byte → IP}

end parse6

section parse7
variable {x : Nat → BitVec 64} {dqf : DFrac} {pf : Perm} {dqa : DFrac} {pa : Perm}
  {args : List (BitVec 64)} {Φ : Byte → IP}

end parse7

section parse8
variable {x : Nat → BitVec 64} {dqf : DFrac} {pf : Perm} {dqa : DFrac} {pa : Perm}
  {args : List (BitVec 64)} {Φ : Byte → IP}

end parse8

section fdir
variable {x f : Nat → BitVec 64} {os : OS} {acc : List Byte} {r m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {dqa : DFrac} {pa : Perm} {args : List (BitVec 64)} {ss : List StrR} {Φ : Byte → IP}

/-- `__fmt(o, fmt, ap)` at `bd98`. -/
spec_theorem fmt_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hap : (x 12).toNat % 8 = 0) (hpf : pf.r = true)
    (hpa : pa.r = true) (h0 : 0 ∉ fs) (hmr : m ≤ r) (hr64 : r < 2 ^ 64) (hfs : fs.length < 2 ^ 64)
    (pm : Perm) (hpm : pm.r = true) (hV : ∃ mr, FmtS fs args ss mr ∧ mr ≤ m) :
    ⊢ textCode -∗ □ fmtRo pm -∗ slots (x 2 - 1200) 150 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗
      bytesQ (x 11) dqf pf (fs ++ [0]) -∗ argsAt (x 12) dqa pa args -∗ strsAt ss -∗ bnAt eBn -∗
      anyBytes eDig 780 -∗ fmtK x f os acc r m dqf pf fs dqa pa args ss Φ -∗
      WP (AExpr.run ⟨&__fmt#64, x, f⟩) {{ Φ }}

end fdir

end SafeJIT.Sep
