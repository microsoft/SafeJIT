import SafeJIT.HoldsLink
import SafeJITX86.Sep.BootMain
import SafeJITX86.Sep.VmCall
import SafeJITX86.Sep.Main
import SafeJITX86.Sep.Usage
import SafeJITX86.Sep.PropIndex
import SafeJITX86.Sep.Gc
import SafeJITX86.Sep.Runtime
import SafeJITX86.Sep.Strtol
import SafeJITX86.Sep.StrtolEntry
import SafeJITX86.Sep.JsErrorProof
import SafeJITX86.Sep.Vfprintf
import SafeJITX86.Sep.Perror
import SafeJITX86.Sep.VfprintfFprintf
import SafeJITX86.Sep.GcMark
import SafeJITX86.Sep.InstallNatives
import SafeJITX86.Sep.Globals
import SafeJITX86.Sep.Libc
import SafeJITX86.Sep.InterpVM
import SafeJITX86.Sep.PrintfFmt
import SafeJITX86.Sep.FlushBuf
import SafeJITX86.Sep.Fflush
import SafeJITX86.Sep.Fputc
import SafeJITX86.Sep.StdioFile
import SafeJITX86.Sep.Fseek
import SafeJITX86.Sep.Fclose
import SafeJITX86.Sep.Fopen
import SafeJITX86.Sep.Fread
import SafeJITX86.Sep.Array
import SafeJITX86.Sep.Bignum
import SafeJITX86.Sep.BignumDiv
import SafeJITX86.Sep.BignumLeaf
import SafeJITX86.Sep.BignumMuladd
import SafeJITX86.Sep.BignumMulpow
import SafeJITX86.Sep.BignumShlSpec
import SafeJITX86.Sep.BignumShr1
import SafeJITX86.Sep.BignumSub
import SafeJITX86.Sep.Binop
import SafeJITX86.Sep.Calloc
import SafeJITX86.Sep.Eq
import SafeJITX86.Sep.Exit
import SafeJITX86.Sep.Fmt
import SafeJITX86.Sep.FmtEMain
import SafeJITX86.Sep.FmtFieldMain
import SafeJITX86.Sep.FmtInt
import SafeJITX86.Sep.Free
import SafeJITX86.Sep.GetElem
import SafeJITX86.Sep.Heap
import SafeJITX86.Sep.HeapStr
import SafeJITX86.Sep.LibcSys
import SafeJITX86.Sep.LooseEq
import SafeJITX86.Sep.Malloc
import SafeJITX86.Sep.MallocMain
import SafeJITX86.Sep.Math
import SafeJITX86.Sep.MathFmod
import SafeJITX86.Sep.MathMakeDouble
import SafeJITX86.Sep.Memcmp
import SafeJITX86.Sep.Memcpy
import SafeJITX86.Sep.Memset
import SafeJITX86.Sep.Natives
import SafeJITX86.Sep.NewObject
import SafeJITX86.Sep.PropGet
import SafeJITX86.Sep.PropSet
import SafeJITX86.Sep.Realloc
import SafeJITX86.Sep.SetElem
import SafeJITX86.Sep.Snprintf
import SafeJITX86.Sep.SnprintfSprintf
import SafeJITX86.Sep.Strcmp
import SafeJITX86.Sep.Strcpy
import SafeJITX86.Sep.Strlen
import SafeJITX86.Sep.Strncmp
import SafeJITX86.Sep.StrncmpZ
import SafeJITX86.Sep.Strtod
import SafeJITX86.Sep.ToInt32P
import SafeJITX86.Sep.ToNum
import SafeJITX86.Sep.ToStrArr11
import SafeJITX86.Sep.UnOp
import SafeJITX86.Sep.Value
import SafeJITX86.Sep.ValueLen

/-! # Memory safety of `safejit-x86_64`

The x86-64 analogue of `SafeJIT.Sep.Safe`: `memory_safe_of_cp` (`BootMain`) with the
bytecode compiler's specification `cp_spec`.  x86 has no concrete JIT model yet, so the
theorem is parametric in `J`; the specifications not yet proved on x86 (`cp_spec`, and
`stdio_write_spec`, whose statement lacks the readability of the source buffer, and the
JIT entry points `jit_has_entry_spec`/`jit_enter_spec`/`jit_compile_spec`) are premises;
everything else is closed by instance search through the `spec_holds` instances
of everything already proved. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep

set_option synthInstance.maxSize 100000 in
/-- **Memory safety of `safejit-x86_64`**, from the specifications still to be proved on
x86.  Started on any arguments without the debugging options and on any file system, the
executable never gets stuck (see `SafeJIT.Sep.memory_safe`). -/
theorem memory_safe [J : SafeJIT.Sep.JitModel]
    [∀ G : EngineGS, SafeJIT.Holds (@stdio_write_spec.Stmt G)]
    [∀ G : EngineGS, SafeJIT.Holds (@jit_has_entry_spec.Stmt G)]
    [∀ G : EngineGS, SafeJIT.Holds (@jit_enter_spec.Stmt G)]
    [∀ G : EngineGS, SafeJIT.Holds (@jit_compile_spec.Stmt G)]
    [∀ G : EngineGS, SafeJIT.Holds (@cp_spec.Stmt G)] :
    BinarySafeOn NoDbg :=
  memory_safe_of_cp (J := J) (by intro _ _; exact cp_spec)

end SafeJIT.X86.Sep
