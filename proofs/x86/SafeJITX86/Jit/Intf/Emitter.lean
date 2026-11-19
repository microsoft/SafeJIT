import SafeJITX86.SpecParam
import SafeJIT.Holds
import SafeJITX86.Jit.Exec
import SafeJITX86.Sep.Intf.CompState

/-! The interface of the binary JIT emitter helpers of `src/x86_64/jit.c`: the code buffer of a
`struct J` (`xjBuf`), `emit` and the imm8 branch of `ALUI` (`ALUI.part.0`).

The x86 `struct J` starts `fn` (8 bytes), `buf` at 8, `len` at 16 and `cap` at 20 (`int`s);
`put8` (inlined everywhere) grows the buffer to `cap ? 2 * cap : 4096` bytes with `xrealloc`
when it is full. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The bytes `ALUI op w d imm` appends for an `imm` in `[-128, 128)` (`ALUI.part.0`):
`op r/m, imm8` (`0x83 /op ib`). -/
def aluI8B (op w d : Nat) (imm : Int) : List Byte :=
  SafeJIT.X86.Jit.emitB 0 w 0x83 op false d 0 ++ [BitVec.ofInt 8 imm]

/-- The code buffer of the `struct J` at `j` (`buf`, `len`, `cap`), holding the bytes `bs`. -/
def xjBuf (j : Addr) (bs : List Byte) : IP := iprop(∃ (b : Addr) (cap : Nat),
  ⌜cap ≤ max 4096 (2 * bs.length) ∧ bs.length < 2 ^ 29⌝ ∗
  ptsN (j + 8#64) (.own 1) rwPerm 8 b ∗ ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) ∗
  ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ gbuf b cap bs)

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `emit(j, pfx, w, opc, reg, mem, rm, disp)` (`0x4088c0`): append the instruction
`[pfx] [REX] opcode ModRM [SIB] [disp]` (`SafeJIT.X86.Jit.emitB`) to the code buffer.  The first
six arguments are in EDI … R9B, `rm` and `disp` are the 32-bit stack arguments at `rsp + 8` and
`rsp + 16`. -/
spec_theorem emit_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} {dqa : DFrac} {pa : Perm} {va vd : BitVec 64} {j : Addr} {bs : List Byte}
    {pfx w opc reg rm : Nat} {mem : Bool} {disp : Int}
    (hcfg : Cfg f) (hrip : f .RIP = &emit#64) (hpr' : pm'.r = true) (hpa : pa.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 232 ≤ (f .GPR)[4]!.toNat)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pfx)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 w) (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 opc)
    (h8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 reg)
    (h9 : (f .GPR)[9]!.setWidth 8 = if mem then 1#8 else 0#8)
    (hva : va.setWidth 32 = BitVec.ofNat 32 rm) (hvd : vd.setWidth 32 = BitVec.ofInt 32 disp)
    (hpfx : pfx < 256) (hw : w < 2) (hopc : opc < 65536) (hreg : reg < 16) (hrm : rm < 16)
    (hd1 : -2 ^ 31 ≤ disp) (hd2 : disp < 2 ^ 31) (hl : bs.length + 16 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 224) 28 -∗ rtWorld -∗ xjBuf j bs -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗ ptsN ((f .GPR)[4]! + 8#64) dqa pa 8 va -∗
      ptsN ((f .GPR)[4]! + 16#64) dqa pa 8 vd -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - 224) 28 ∗ rtWorld ∗ xjBuf j (bs ++ SafeJIT.X86.Jit.emitB pfx w opc reg mem rm disp) ∗
        ptsN ((f .GPR)[4]! + 8#64) dqa pa 8 va ∗ ptsN ((f .GPR)[4]! + 16#64) dqa pa 8 vd)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `ALUI.part.0(j, op, w, d, imm)` (`0x408d50`), the imm8 case of `ALUI` (`-128 ≤ imm < 128`):
`emit(j, 0, w, 0x83, op, false, d, 0); put8(j, imm)`. -/
spec_theorem aluI8_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} {j : Addr} {bs : List Byte} {op w d : Nat} {imm : Int}
    (hcfg : Cfg f) (hrip : f .RIP = &ALUI#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 280 ≤ (f .GPR)[4]!.toNat)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 w) (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 d)
    (h8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofInt 32 imm)
    (hop : op < 16) (hw : w < 2) (hd : d < 16) (hi1 : -128 ≤ imm) (hi2 : imm < 128)
    (hl : bs.length + 32 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 272) 34 -∗ rtWorld -∗ xjBuf j bs -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - 272) 34 ∗ rtWorld ∗ xjBuf j (bs ++ aluI8B op w d imm))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `emit_spec` with the runtime's world split into the components `put8`'s `xrealloc` uses
(`osIs os ∗ stdStreams os ∗ errno ∗ allocInv`), leaving the rest of `rtWorld` (e.g. the heap) to
the caller.  `emit(j, pfx, w, opc, reg, mem, rm, disp)` (`0x4088c0`): append the instruction
`[pfx] [REX] opcode ModRM [SIB] [disp]` (`SafeJIT.X86.Jit.emitB`) to the code buffer.  The first
six arguments are in EDI … R9B, `rm` and `disp` are the 32-bit stack arguments at `rsp + 8` and
`rsp + 16`. -/
spec_theorem emit_os_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {pm : Perm} {dqa : DFrac} {pa : Perm} {va vd : BitVec 64} {j : Addr} {bs : List Byte}
    {pfx w opc reg rm : Nat} {mem : Bool} {disp : Int}
    (hcfg : Cfg f) (hrip : f .RIP = &emit#64) (hpr' : pm'.r = true) (hpa : pa.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 232 ≤ (f .GPR)[4]!.toNat)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pfx)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 w) (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 opc)
    (h8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 reg)
    (h9 : (f .GPR)[9]!.setWidth 8 = if mem then 1#8 else 0#8)
    (hva : va.setWidth 32 = BitVec.ofNat 32 rm) (hvd : vd.setWidth 32 = BitVec.ofInt 32 disp)
    (hpfx : pfx < 256) (hw : w < 2) (hopc : opc < 65536) (hreg : reg < 16) (hrm : rm < 16)
    (hd1 : -2 ^ 31 ≤ disp) (hd2 : disp < 2 ^ 31) (hl : bs.length + 16 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 224) 28 -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ xjBuf j bs -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗ ptsN ((f .GPR)[4]! + 8#64) dqa pa 8 va -∗
      ptsN ((f .GPR)[4]! + 16#64) dqa pa 8 vd -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - 224) 28 ∗ osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗ xjBuf j (bs ++ SafeJIT.X86.Jit.emitB pfx w opc reg mem rm disp) ∗
        ptsN ((f .GPR)[4]! + 8#64) dqa pa 8 va ∗ ptsN ((f .GPR)[4]! + 16#64) dqa pa 8 vd)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `aluI8_spec` in component form (as `emit_os_spec`).  `ALUI.part.0(j, op, w, d, imm)` (`0x408d50`), the imm8 case of `ALUI` (`-128 ≤ imm < 128`):
`emit(j, 0, w, 0x83, op, false, d, 0); put8(j, imm)`. -/
spec_theorem aluI8_os_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {pm : Perm} {j : Addr} {bs : List Byte} {op w d : Nat} {imm : Int}
    (hcfg : Cfg f) (hrip : f .RIP = &ALUI#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 280 ≤ (f .GPR)[4]!.toNat)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 w) (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 d)
    (h8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofInt 32 imm)
    (hop : op < 16) (hw : w < 2) (hd : d < 16) (hi1 : -128 ≤ imm) (hi2 : imm < 128)
    (hl : bs.length + 32 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 272) 34 -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ xjBuf j bs -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - 272) 34 ∗ osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗ xjBuf j (bs ++ aluI8B op w d imm))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end heap

end SafeJIT.X86.Sep
