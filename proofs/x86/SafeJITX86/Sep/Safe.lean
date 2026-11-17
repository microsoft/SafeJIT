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

/-! # Memory safety of `safejit-x86_64`

The x86-64 analogue of `SafeJIT.Sep.Safe`: `memory_safe_of_cp` (`BootMain`) with the
bytecode compiler's specification `cp_spec`.  x86 has no concrete JIT model yet, so the
theorem is parametric in `J`; the specifications not yet proved on x86 (`cp_spec`, the
interpreter body `vm_call_body_spec`, and the stdio layer) are premises, closed by
instance search through the `spec_holds` instances of everything already proved. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep

/-- **Memory safety of `safejit-x86_64`**, from the specifications still to be proved on
x86.  Started on any arguments without the debugging options and on any file system, the
executable never gets stuck (see `SafeJIT.Sep.memory_safe`). -/
theorem memory_safe [J : SafeJIT.Sep.JitModel]
    [∀ G : EngineGS, SafeJIT.Holds (libc_exit_spec.Stmt (G := G))]
    [∀ G : EngineGS, SafeJIT.Holds (vm_call_body_spec.Stmt (G := G))]
    [∀ G : EngineGS, SafeJIT.Holds (fwrite_spec.Stmt (G := G))]
    [∀ G : EngineGS, SafeJIT.Holds (ftell_spec.Stmt (G := G))]
    [∀ G : EngineGS, SafeJIT.Holds (fseek_spec.Stmt (G := G))]
    [∀ G : EngineGS, SafeJIT.Holds (fopen_spec.Stmt (G := G))]
    [∀ G : EngineGS, SafeJIT.Holds (fputc_spec.Stmt (G := G))]
    [∀ G : EngineGS, SafeJIT.Holds (flush_buf_spec.Stmt (G := G))]
    [∀ G : EngineGS, SafeJIT.Holds (fmt_spec.Stmt (G := G))]
    [∀ G : EngineGS, SafeJIT.Holds (fflush_spec.Stmt (G := G))]
    [∀ G : EngineGS, SafeJIT.Holds (fclose_spec.Stmt (G := G))]
    [∀ G : EngineGS, SafeJIT.Holds (fread_spec.Stmt (G := G))]
    [∀ G : EngineGS, SafeJIT.Holds (stdio_write_spec.Stmt (G := G))]
    [∀ G : EngineGS, SafeJIT.Holds (cp_spec.Stmt (G := G))] :
    BinarySafeOn NoDbg :=
  memory_safe_of_cp (J := J) (by intro _ _; exact cp_spec)

end SafeJIT.X86.Sep
