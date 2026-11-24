import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.Stdio
import SafeJIT.Sep.Model.Fmt

/-! The interface of `SafeJIT.X86.Sep.Fmt`, as on RV64 (`SafeJIT.Sep.Intf.Fmt`): the
formatting sink's `out`, `field` and `fmt_int` (`src/libc/fmt.c`).

A `sink` either buffers into a caller-owned byte array (`snprintf`/`sprintf`) or writes to
a `FILE` (`vfprintf`); `sinkAt os o acc r` owns the sink, which has emitted `acc`, and a
budget of `r` more bytes.  On x86 `field` takes its last argument `nbody` on the stack, and
its inlined padding loop stores 16-byte constants with `movaps`, so it (and everything that
calls it) needs the System V stack alignment `RSP ≡ 8 (mod 16)` at entry. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The 16-byte runs of spaces and of `'0'`s in `.rodata` that `field` pads from. -/
abbrev padRo (pm : Perm) : IP :=
  iprop(bytesQ &rodata+0x1180#64 .discard pm (List.replicate 16 32) ∗
    bytesQ &rodata+0x1190#64 .discard pm (List.replicate 16 48))

/-- `out(o, p, n)`: emit `p[0..n)` to the sink `o`. -/
spec_theorem out_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {acc : List Byte} {dq : DFrac} {p : Perm} {bs : List Byte} {r : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &out#64) (hpr' : pm'.r = true)
    (hlen : bs.length = (f .GPR)[2]!.toNat) (hpr : p.r = true) (hr : bs.length ≤ r) :
    ⊢ textCode -∗ slots ((f .GPR)[4]! - 112) 14 -∗ osIs os -∗ sinkAt os (f .GPR)[7]! acc r -∗
      bytesQ (f .GPR)[6]! dq p bs -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(∃ os', ⌜SameFds os os'⌝ ∗
        slots ((f .GPR)[4]! - 112) 14 ∗ osIs os' ∗
        sinkAt os' (f .GPR)[7]! (acc ++ bs) (r - bs.length) ∗ bytesQ (f .GPR)[6]! dq p bs)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `field(o, spec, pre, npre, zeros, body, nbody)`: emit `pre`, `zeros` `'0'`s and `body`,
padded to the spec's width.  `nbody` is the stack argument at `RSP + 8`. -/
spec_theorem field_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {acc : List Byte} {r : Nat} {left zero : BitVec 32} {width : BitVec 64}
    {dqp : DFrac} {pp : Perm} {pre : List Byte} {zeros : Nat} {dqb : DFrac} {pb : Perm} {body : List Byte}
    {dqn : DFrac} {pn : Perm} {pm : Perm}
    (hcfg : Cfg f) (hrip : f .RIP = &field#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hpm : pm.r = true) (hpp : pp.r = true) (hpb : pb.r = true)
    (hpn : pn.r = true) (hp : (f .GPR)[1]! = BitVec.ofNat 64 pre.length)
    (hz : (f .GPR)[8]! = BitVec.ofNat 64 zeros) (hn : pre.length + zeros + body.length < 2 ^ 64)
    (hr : (fieldOut left zero width pre zeros body).length ≤ r) :
    ⊢ textCode -∗ □ padRo pm -∗ slots ((f .GPR)[4]! - 256) 32 -∗ osIs os -∗
      sinkAt os (f .GPR)[7]! acc r -∗ specAt (f .GPR)[6]! left zero width -∗
      bytesQ (f .GPR)[2]! dqp pp pre -∗ bytesQ (f .GPR)[9]! dqb pb body -∗
      ptsN ((f .GPR)[4]! + 8) dqn pn 8 (BitVec.ofNat 64 body.length) -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(∃ os', ⌜SameFds os os'⌝ ∗
        slots ((f .GPR)[4]! - 256) 32 ∗ osIs os' ∗
        sinkAt os' (f .GPR)[7]! (acc ++ fieldOut left zero width pre zeros body)
          (r - (fieldOut left zero width pre zeros body).length) ∗
        specAt (f .GPR)[6]! left zero width ∗ bytesQ (f .GPR)[2]! dqp pp pre ∗
        bytesQ (f .GPR)[9]! dqb pb body ∗ ptsN ((f .GPR)[4]! + 8) dqn pn 8 (BitVec.ofNat 64 body.length))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `fmt_int(o, spec, v, neg, base, upper)`: emits at most `intMax width prec` bytes.  `neg`
(ECX) is `0` or `1`, the base (R8D) is in `1 … 16`. -/
spec_theorem fmt_int_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {acc : List Byte} {r : Nat} {left zero : BitVec 32} {width : BitVec 64} {prec : BitVec 32}
    {pm : Perm} {du dl : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &fmt_int#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hpm : pm.r = true) (hdu : du.length = 16) (hdl : dl.length = 16)
    (hneg : (f .GPR)[1]!.setWidth 32 = 0 ∨ (f .GPR)[1]!.setWidth 32 = 1)
    (hb1 : 0 < ((f .GPR)[8]!.setWidth 32).toNat) (hb2 : ((f .GPR)[8]!.setWidth 32).toNat ≤ 16)
    (hr : intMax width prec ≤ r) :
    ⊢ textCode -∗ □ bytesQ &"0123456789ABCDEF"#64 .discard pm du -∗
      □ bytesQ &"0123456789abcdef"#64 .discard pm dl -∗ □ bytesQ &"--"+0x1#64 .discard pm [45] -∗
      □ padRo pm -∗ slots ((f .GPR)[4]! - 336) 42 -∗ osIs os -∗ sinkAt os (f .GPR)[7]! acc r -∗
      specAt (f .GPR)[6]! left zero width -∗ ptsN ((f .GPR)[6]! + 16) (.own 1) rwPerm 4 prec -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(∃ os' out zero',
        ⌜SameFds os os' ∧ out.length ≤ intMax width prec⌝ ∗
        slots ((f .GPR)[4]! - 336) 42 ∗ osIs os' ∗ sinkAt os' (f .GPR)[7]! (acc ++ out) (r - out.length) ∗
        specAt (f .GPR)[6]! left zero' width ∗ ptsN ((f .GPR)[6]! + 16) (.own 1) rwPerm 4 prec)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
