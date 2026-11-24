/-
`parse_prec(c, prec)` (`40002b9c`): `enter`, `parse_prec_inner`, `leave`.
-/
import SafeJIT.RV.Sep.Intf.CompStmtPP
import SafeJIT.RV.Sep.Intf.CompPPIEntry

set_option linter.unusedSectionVars false

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Sep.pp_wrap_gen.Stmt]
variable [Holds SafeJIT.Sep.ppi_spec.Stmt]
open Em

spec_holds pp_wrap_spec := by
  have PI := ppi_spec (G := G) (HG := HG)
  iintro #HC #HΦ #Hb HS HW HG HV HP HN K
  ihave #HPI := PI
  iapply pp_wrap_gen (by have := ppW_succ hn; omega) hE h11 hp hn hI $$ HPI HC HΦ Hb HS HW HG HV HP HN K

end SafeJIT.Sep
