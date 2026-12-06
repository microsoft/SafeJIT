-- Executable bodies for some of the opaque floating-point externs, ported
-- from sail-x86's emulator harness (emu-shared/x86-externals-common.cpp)
-- for the default MXCSR (round to nearest even, no DAZ/FTZ) and x87 control
-- word, raising no exception flags.  `tools/gen_x86_extras.py` inlines this file into X86Extras.lean and
-- gives each extern defined here this body: `opaque f : T := HostFP.f`.
-- An `opaque` constant's body is only used by compiled code (the `x86sim`
-- test harness), never by the logic, so the proofs still know nothing about
-- these functions.  The f64/f32 arithmetic uses the host's IEEE operations.

namespace LeanX86.HostFP

private def f64 (a : BitVec 64) : Float := Float.ofBits a.toNat.toUInt64
private def b64 (x : Float) : BitVec 64 := BitVec.ofNat 64 x.toBits.toNat
private def f32 (a : BitVec 32) : Float32 := Float32.ofBits a.toNat.toUInt32
private def b32 (x : Float32) : BitVec 32 := BitVec.ofNat 32 x.toBits.toNat

private def __f64_add (a b : BitVec 64) : BitVec 64 := b64 (f64 a + f64 b)
private def __f64_sub (a b : BitVec 64) : BitVec 64 := b64 (f64 a - f64 b)
private def __f64_mul (a b : BitVec 64) : BitVec 64 := b64 (f64 a * f64 b)
private def __f64_div (a b : BitVec 64) : BitVec 64 := b64 (f64 a / f64 b)
private def __f64_sqrt (a : BitVec 64) : BitVec 64 := b64 (f64 a).sqrt
private def __f32_add (a b : BitVec 32) : BitVec 32 := b32 (f32 a + f32 b)
private def __f32_sub (a b : BitVec 32) : BitVec 32 := b32 (f32 a - f32 b)
private def __f32_mul (a b : BitVec 32) : BitVec 32 := b32 (f32 a * f32 b)
private def __f32_div (a b : BitVec 32) : BitVec 32 := b32 (f32 a / f32 b)
private def __f32_sqrt (a : BitVec 32) : BitVec 32 := b32 (f32 a).sqrt

-- "If either source is NaN or both are zero, return SRC2."
private def __f64_min (a b : BitVec 64) : BitVec 64 :=
  if (f64 a).isNaN || (f64 b).isNaN || (f64 a == 0 && f64 b == 0) then b
  else if f64 a < f64 b then a else b
private def __f64_max (a b : BitVec 64) : BitVec 64 :=
  if (f64 a).isNaN || (f64 b).isNaN || (f64 a == 0 && f64 b == 0) then b
  else if f64 a > f64 b then a else b
private def __f32_min (a b : BitVec 32) : BitVec 32 :=
  if (f32 a).isNaN || (f32 b).isNaN || (f32 a == 0 && f32 b == 0) then b
  else if f32 a < f32 b then a else b
private def __f32_max (a b : BitVec 32) : BitVec 32 :=
  if (f32 a).isNaN || (f32 b).isNaN || (f32 a == 0 && f32 b == 0) then b
  else if f32 a > f32 b then a else b

private def __f64_compare (a b : BitVec 64) : FPCompareResult :=
  if (f64 a).isNaN || (f64 b).isNaN then .FP_UNORDERED
  else if f64 a < f64 b then .FP_LT else if f64 a > f64 b then .FP_GT else .FP_EQ
private def __f32_compare (a b : BitVec 32) : FPCompareResult :=
  if (f32 a).isNaN || (f32 b).isNaN then .FP_UNORDERED
  else if f32 a < f32 b then .FP_LT else if f32 a > f32 b then .FP_GT else .FP_EQ

private def __f32_to_f64 (a : BitVec 32) : BitVec 64 := b64 (f32 a).toFloat
private def __f64_to_f32 (a : BitVec 64) : BitVec 32 := b32 (f64 a).toFloat32

/-- Round to an integer, ties to even (`llrint` in the default mode). -/
private def rint (x : Float) : Float :=
  let r := x.round
  if (r - x).abs == 0.5 then 2 * (x / 2).round else r

/-- `x`, an integral float, as a signed integer if it fits in `w` bits; else
the integer indefinite `-2^(w-1)`. -/
private def toIntW (w : Nat) (x : Float) : BitVec w :=
  if x.isNaN || x.isInf || x ≥ (2 : Float) ^ (w - 1).toFloat || x < -((2 : Float) ^ (w - 1).toFloat) then
    BitVec.ofInt w (-(2 ^ (w - 1) : Int))
  else BitVec.ofInt w x.toInt64.toInt

private def __f64_to_int32 (a : BitVec 64) : BitVec 32 := toIntW 32 (rint (f64 a))
private def __f64_to_int64 (a : BitVec 64) : BitVec 64 := toIntW 64 (rint (f64 a))
private def __f64_to_int32_trunc (a : BitVec 64) : BitVec 32 := toIntW 32 (f64 a)
private def __f64_to_int64_trunc (a : BitVec 64) : BitVec 64 := toIntW 64 (f64 a)
private def __f32_to_int32 (a : BitVec 32) : BitVec 32 := toIntW 32 (rint (f32 a).toFloat)
private def __f32_to_int64 (a : BitVec 32) : BitVec 64 := toIntW 64 (rint (f32 a).toFloat)
private def __f32_to_int32_trunc (a : BitVec 32) : BitVec 32 := toIntW 32 (f32 a).toFloat
private def __f32_to_int64_trunc (a : BitVec 32) : BitVec 64 := toIntW 64 (f32 a).toFloat

private def __int32_to_f64 (a : BitVec 32) : BitVec 64 := b64 (Float.ofInt a.toInt)
private def __int64_to_f64 (a : BitVec 64) : BitVec 64 := b64 (Int64.ofInt a.toInt).toFloat
private def __int32_to_f32 (a : BitVec 32) : BitVec 32 := b32 (Int64.ofInt a.toInt).toFloat32
private def __int64_to_f32 (a : BitVec 64) : BitVec 32 := b32 (Int64.ofInt a.toInt).toFloat32

/-! ### x87 extended precision (FLD/FSTP m64fp, FPREM), with integers -/

/-- `m >> s`, rounded to nearest even. -/
private def rne (m s : Nat) : Nat :=
  if s = 0 then m else
  let q := m >>> s
  let r := m % 2 ^ s
  let h := 2 ^ (s - 1)
  if r > h || (r == h && q % 2 == 1) then q + 1 else q

/-- `(-1)^sign * m * 2^e` (`m > 0`) as a double, rounded to nearest even. -/
private def roundF64 (sign : Bool) (m : Nat) (e : Int) : BitVec 64 :=
  let s : Nat := if sign then 2 ^ 63 else 0
  let l := Nat.log2 m + 1
  let ev : Int := e + l - 1
  if ev ≥ -1022 then
    let (m', ev) :=
      if l > 53 then
        let q := rne m (l - 53)
        if q = 2 ^ 53 then (q / 2, ev + 1) else (q, ev)
      else (m <<< (53 - l), ev)
    if ev > 1023 then BitVec.ofNat 64 (s + 0x7FF0000000000000)
    else BitVec.ofNat 64 (s + (ev + 1023).toNat * 2 ^ 52 + m' % 2 ^ 52)
  else
    -- a denormal (or zero, or the smallest normal after rounding up)
    let sh : Int := -1074 - e
    let m' := if sh ≥ 0 then rne m sh.toNat else m <<< (-sh).toNat
    BitVec.ofNat 64 (s + m')

private def __f80_from_f64 (a : BitVec 64) : BitVec 80 :=
  let sign := a.toNat >>> 63
  let e := (a.toNat >>> 52) % 2 ^ 11
  let frac := a.toNat % 2 ^ 52
  let pack (se m : Nat) : BitVec 80 := BitVec.ofNat 80 (se * 2 ^ 64 + m)
  if e = 0x7FF then
    if frac = 0 then pack (sign * 2 ^ 15 + 0x7FFF) (2 ^ 63)
    else pack (sign * 2 ^ 15 + 0x7FFF) (0xC000000000000000 ||| (frac <<< 11))
  else if e = 0 ∧ frac = 0 then pack (sign * 2 ^ 15) 0
  else
    let (m, ex) : Nat × Int := if e = 0 then (frac, -1074) else (2 ^ 52 + frac, e - 1075)
    let sh := 63 - Nat.log2 m
    pack (sign * 2 ^ 15 + (ex - sh + 16383 + 63).toNat) (m <<< sh)

private def __f80_to_f64 (a : BitVec 80) : BitVec 64 :=
  let sign := a.toNat >>> 79
  let x := (a.toNat >>> 64) % 2 ^ 15
  let m := a.toNat % 2 ^ 64
  if x = 0x7FFF then
    if m % 2 ^ 63 = 0 then BitVec.ofNat 64 (sign * 2 ^ 63 + 0x7FF0000000000000)
    else BitVec.ofNat 64 (sign * 2 ^ 63 + (0x7FF8000000000000 ||| ((m >>> 11) % 2 ^ 52)))
  else if m = 0 then BitVec.ofNat 64 (sign * 2 ^ 63)
  else roundF64 (sign = 1) m ((if x = 0 then 1 else (x : Int)) - 16383 - 63)

private def clz64 (s : Nat) : Nat := 63 - Nat.log2 s

/-- `f80_prem` of the harness with `nearest = false`: the 80-bit result and,
in bits 80-83, Q0, Q1, Q2 and C2. -/
private def __f80_prem (a b : BitVec 80) : BitVec 84 := Id.run do
  let ma := a.toNat % 2 ^ 64
  let sea := a.toNat >>> 64
  let mb := b.toNat % 2 ^ 64
  let seb := b.toNat >>> 64
  let ea := sea % 2 ^ 15
  let eb := seb % 2 ^ 15
  let sign := sea >>> 15
  let finish (m se cc : Nat) : BitVec 84 := BitVec.ofNat 84 (cc * 2 ^ 80 + se * 2 ^ 64 + m)
  let unsupported (e s : Nat) := e != 0 && s >>> 63 == 0
  let isNaN (e s : Nat) := e == 0x7FFF && s % 2 ^ 63 != 0
  if unsupported ea ma || unsupported eb mb ||
      (!isNaN ea ma && !isNaN eb mb && (ea == 0x7FFF || (eb == 0 && mb == 0))) then
    return finish 0xC000000000000000 0xFFFF 0
  if isNaN ea ma || isNaN eb mb then
    let aS := isNaN ea ma && (ma >>> 62) % 2 == 0
    let bS := isNaN eb mb && (mb >>> 62) % 2 == 0
    let takeA :=
      if isNaN ea ma && isNaN eb mb && aS == bS then
        let qa := ma ||| 0xC000000000000000
        let qb := mb ||| 0xC000000000000000
        if qa != qb then qa > qb else sea < seb
      else isNaN ea ma && !(aS && isNaN eb mb)
    return finish ((if takeA then ma else mb) ||| 0xC000000000000000) (if takeA then sea else seb) 0
  let normalize (e s : Nat) : Int × Nat :=
    if e == 0 && s != 0 then (1 - (clz64 s : Int), s <<< clz64 s) else (e, s)
  let mut rem : Nat := 0
  let mut ebase : Int := 1
  let mut cc : Nat := 0
  if ea == 0 && ma == 0 then
    pure ()
  else if eb == 0x7FFF then
    let (ea', ma') := normalize ea ma
    rem := ma'; ebase := ea'
  else
    let (ea', ma') := normalize ea ma
    let (eb', mb') := normalize eb mb
    let d := ea' - eb'
    if d ≥ 64 then
      let n := 32 + (d % 32).toNat
      rem := (ma' <<< n) % mb'; ebase := ea' - n; cc := 8
    else if d < 0 then
      rem := ma'; ebase := ea'
    else
      let num := ma' <<< d.toNat
      let q := num / mb'
      rem := num % mb'; ebase := eb'; cc := q % 8
  let r := rem % 2 ^ 64
  if r == 0 then return finish 0 (sign * 2 ^ 15) cc
  let sh := clz64 r
  let e := ebase - sh
  if e ≥ 1 then return finish (r <<< sh) (sign * 2 ^ 15 + e.toNat) cc
  let m := if ebase ≥ 1 then r <<< (ebase - 1).toNat else r >>> (1 - ebase).toNat
  return finish m (sign * 2 ^ 15) cc

/-! ### The externs: each takes the MXCSR (x87 control word) and returns its
result with the exceptions it raises.  The flags are not computed (always
none raised), which is what the default MXCSR and control word mask anyway. -/

def __fpe_f64_add (_ : BitVec 32) (a b : BitVec 64) : fpr64 := { r := __f64_add a b, f := 0 }
def __fpe_f64_sub (_ : BitVec 32) (a b : BitVec 64) : fpr64 := { r := __f64_sub a b, f := 0 }
def __fpe_f64_mul (_ : BitVec 32) (a b : BitVec 64) : fpr64 := { r := __f64_mul a b, f := 0 }
def __fpe_f64_div (_ : BitVec 32) (a b : BitVec 64) : fpr64 := { r := __f64_div a b, f := 0 }
def __fpe_f64_sqrt (_ : BitVec 32) (a : BitVec 64) : fpr64 := { r := __f64_sqrt a, f := 0 }
def __fpe_f32_add (_ : BitVec 32) (a b : BitVec 32) : fpr32 := { r := __f32_add a b, f := 0 }
def __fpe_f32_sub (_ : BitVec 32) (a b : BitVec 32) : fpr32 := { r := __f32_sub a b, f := 0 }
def __fpe_f32_mul (_ : BitVec 32) (a b : BitVec 32) : fpr32 := { r := __f32_mul a b, f := 0 }
def __fpe_f32_div (_ : BitVec 32) (a b : BitVec 32) : fpr32 := { r := __f32_div a b, f := 0 }
def __fpe_f32_sqrt (_ : BitVec 32) (a : BitVec 32) : fpr32 := { r := __f32_sqrt a, f := 0 }
def __fpe_f64_min (_ : BitVec 32) (a b : BitVec 64) : fpr64 := { r := __f64_min a b, f := 0 }
def __fpe_f64_max (_ : BitVec 32) (a b : BitVec 64) : fpr64 := { r := __f64_max a b, f := 0 }
def __fpe_f32_min (_ : BitVec 32) (a b : BitVec 32) : fpr32 := { r := __f32_min a b, f := 0 }
def __fpe_f32_max (_ : BitVec 32) (a b : BitVec 32) : fpr32 := { r := __f32_max a b, f := 0 }
def __fpe_f64_compare (_ : BitVec 32) (a b : BitVec 64) : fprcmp := { r := __f64_compare a b, f := 0 }
def __fpe_f32_compare (_ : BitVec 32) (a b : BitVec 32) : fprcmp := { r := __f32_compare a b, f := 0 }
def __fpe_f32_to_f64 (_ : BitVec 32) (a : BitVec 32) : fpr64 := { r := __f32_to_f64 a, f := 0 }
def __fpe_f64_to_f32 (_ : BitVec 32) (a : BitVec 64) : fpr32 := { r := __f64_to_f32 a, f := 0 }
def __fpe_f64_to_int32 (_ : BitVec 32) (a : BitVec 64) : fpr32 := { r := __f64_to_int32 a, f := 0 }
def __fpe_f64_to_int64 (_ : BitVec 32) (a : BitVec 64) : fpr64 := { r := __f64_to_int64 a, f := 0 }
def __fpe_f64_to_int32_trunc (_ : BitVec 32) (a : BitVec 64) : fpr32 := { r := __f64_to_int32_trunc a, f := 0 }
def __fpe_f64_to_int64_trunc (_ : BitVec 32) (a : BitVec 64) : fpr64 := { r := __f64_to_int64_trunc a, f := 0 }
def __fpe_f32_to_int32 (_ : BitVec 32) (a : BitVec 32) : fpr32 := { r := __f32_to_int32 a, f := 0 }
def __fpe_f32_to_int64 (_ : BitVec 32) (a : BitVec 32) : fpr64 := { r := __f32_to_int64 a, f := 0 }
def __fpe_f32_to_int32_trunc (_ : BitVec 32) (a : BitVec 32) : fpr32 := { r := __f32_to_int32_trunc a, f := 0 }
def __fpe_f32_to_int64_trunc (_ : BitVec 32) (a : BitVec 32) : fpr64 := { r := __f32_to_int64_trunc a, f := 0 }
def __fpe_int32_to_f64 (_ : BitVec 32) (a : BitVec 32) : fpr64 := { r := __int32_to_f64 a, f := 0 }
def __fpe_int64_to_f64 (_ : BitVec 32) (a : BitVec 64) : fpr64 := { r := __int64_to_f64 a, f := 0 }
def __fpe_int32_to_f32 (_ : BitVec 32) (a : BitVec 32) : fpr32 := { r := __int32_to_f32 a, f := 0 }
def __fpe_int64_to_f32 (_ : BitVec 32) (a : BitVec 64) : fpr32 := { r := __int64_to_f32 a, f := 0 }
def __fpx_f80_from_f64 (_ : BitVec 16) (a : BitVec 64) : fxr80 := { r := __f80_from_f64 a, f := 0 }
def __fpx_f80_to_f64 (_ : BitVec 16) (a : BitVec 80) : fxr64 := { r := __f80_to_f64 a, f := 0 }
def __fpx_f80_prem (_ : BitVec 16) (a b : BitVec 80) : fxr84 := { r := __f80_prem a b, f := 0 }

end LeanX86.HostFP
