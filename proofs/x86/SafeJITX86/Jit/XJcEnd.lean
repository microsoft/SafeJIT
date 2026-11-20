import SafeJITX86.SpecParam
import SafeJITX86.Jit.Intf.XJc

/-! # `jit_compile`'s second half from the fixups and the end -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
variable [SafeJIT.Holds xjc_fix.Stmt] [SafeJIT.Holds xjc_fin.Stmt]

spec_holds xjc_end := by
  iintro #HC #HΦ #Ho #Hvm Hfr Hlow HW Hg Hj HJ Hra K
  ihave #Hfn := xjc_objAt_fnRo $$ Ho
  iapply xjc_fix (fb := fb) hcfg hrip hS h14 h1 $$ HC Hfn Hfr HJ
  iintro %g' %b %fx %⟨hc', h4', h14', h5', h15', hr'⟩ Hfr HJ
  iapply xjc_fin hc' hal hsl h4' h14' h5' h15' hr' hpr' $$ HC HΦ Ho Hvm Hfr Hlow HW Hg Hj HJ Hra K

end SafeJIT.X86.Sep
