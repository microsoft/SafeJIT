import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.CompProg
import SafeJIT.X86.Sep.Intf.VmCall
import SafeJIT.X86.Sep.Intf.PropIndex
import SafeJIT.X86.Sep.Intf.Stdio
import SafeJIT.X86.Sep.Intf.Perror
import SafeJIT.Sep.Model.Main

/-! The interface of `SafeJIT.X86.Sep.Usage` and `SafeJIT.X86.Sep.Main`: `usage` and `main`, as on
RV64 (`SafeJIT.Sep.Intf.Main`, `SafeJIT.Sep.Intf.MainSpec`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-! ## `usage` -/

/-- `usage(argv0)` (`0x405dd0`): print the usage text to `stderr` and `exit(2)`.  It never
returns, so it needs no return address. -/
spec_theorem usage_spec {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm pa : Perm} {s : List Byte}
    {dq dq2 : DFrac} {thr md : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = &usage#64) (hal : (f .GPR)[4]!.toNat % 16 = 8)
    (hsl : 1592 ≤ (f .GPR)[4]!.toNat) (hpm : pm.r = true) (hpa : pa.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ □ roImg pm -∗ □ argv0 (f .GPR)[7]! pa s -∗
      slots ((f .GPR)[4]! - 1584) 198 -∗ ptsN &opt+0x4#64 dq rwPerm 4 thr -∗
      ptsN &opt+0x8#64 dq2 rwPerm 4 md -∗ rtWorld -∗ Φ 2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-! ## `main` -/

/-- The options `main` writes: `opt.jit`, `opt.jit_threshold`, `opt.max_deopts`, and the
debugging flags `opt.trace_jit`, `opt.dump_jit` and `opt.dump_bytecode`. -/
def optSt : IP := iprop(∃ (b : BitVec (8 * 1)) (thr md : BitVec (8 * 4)) (tj dj db : BitVec (8 * 1)),
  ptsN &opt#64 (.own 1) rwPerm 1 b ∗ ptsN &opt+0x4#64 (.own 1) rwPerm 4 thr ∗
  ptsN &opt+0x8#64 (.own 1) rwPerm 4 md ∗ ptsN &opt+0xc#64 (.own 1) rwPerm 1 tj ∗
  ptsN &opt+0xd#64 (.own 1) rwPerm 1 dj ∗ ptsN &opt+0xe#64 (.own 1) rwPerm 1 db)
/-- `opt`'s padding, zero. -/
def optRest : IP := iprop(bytesAt &opt+0x1#64 rwPerm [0, 0, 0] ∗ bytesAt &opt+0xf#64 rwPerm [0])
/-- The bytes of `opt`. -/
def optOb (b : BitVec (8 * 1)) (thr md : BitVec (8 * 4)) (tj dj db : BitVec (8 * 1)) : List Byte :=
  bytesOf 1 b ++ ([0, 0, 0] ++ (bytesOf 4 thr ++ (bytesOf 4 md ++
    (bytesOf 1 tj ++ (bytesOf 1 dj ++ (bytesOf 1 db ++ [0]))))))

/-- The native stack (in words) `main` needs below its saved registers and the return-address
slot of its callees. -/
def mW : Nat := 256 + cpW + vcW 0 0

/-- The `argv` array at `a`, readable with permission `pa`: pointers to the given (short)
C strings, then `NULL`. -/
def mnArgv (pa : Perm) : Addr → List (Addr × List Byte) → IP
  | a, [] => bytesQ a .discard pa (qword 0)
  | a, e :: t => iprop(bytesQ a .discard pa (qword e.1) ∗ ⌜e.1 ≠ 0 ∧ e.2.length < 2 ^ 47⌝ ∗
      cstrQ e.1 .discard pa e.2 ∗ mnArgv pa (a + 8) t)

instance {pa a l} : Persistent (mnArgv (G := G) pa a l) := by
  induction l generalizing a with
  | nil => simp only [mnArgv]; infer_instance
  | cons e t ih => simp only [mnArgv, cstrQ]; infer_instance

/-- What `main` hands back on return: 0 in RAX, its stack, and the world (in a later heap
epoch). -/
abbrev mainPost (sp : Addr) (f' : Regs) : IP :=
  iprop(⌜(f' .GPR)[0]! = 0⌝ ∗ slots (sp - BitVec.ofNat 64 (8 * (mW + 6))) (mW + 6) ∗
    ∃ HG' : HeapGS, rtWorld (HG := HG'))

/-- **`main(argc, argv)`** (`0x401030`): parse the options, read the script, compile it with
`compile_program` (`CP`), run it with `vm_call` (`VC`), flush `stdout` and return 0, or exit
(via `usage`, `perror` or `fprintf`) on bad usage or an unreadable script.  Any options may
be given, including the debugging options `--trace-jit`, `--dump-jit` and `--dump-bytecode`. -/
spec_theorem main_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm pa : Perm} {args : List (Addr × List Byte)} {fd0 af0 : BitVec 32} {pos0 : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &main#64) (hpr' : pm'.r = true) (hpa : pa.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 8 * (mW + 6) ≤ (f .GPR)[4]!.toNat)
    (h7 : (f .GPR)[7]!.setWidth 32 = BitVec.ofNat 32 args.length)
    (hab : (f .GPR)[6]!.toNat + 8 * (args.length + 1) < 2 ^ 64)
    (hlen : args.length < 2 ^ 31) :
    ⊢ □ VC -∗ □ CP -∗ □ rtCtx pm -∗ □ (∀ b, Φ b) -∗ □ mnArgv pa (f .GPR)[6]! args -∗
      optSt -∗ optRest -∗ vmVars -∗ fileAt fopenSlot fd0 0 af0 pos0 -∗ rtWorld -∗ globalsInv -∗
      cpVars -∗ joinSt 0 -∗ cdIs 0 -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * (mW + 6))) (mW + 6) -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (mainPost (f .GPR)[4]!) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
