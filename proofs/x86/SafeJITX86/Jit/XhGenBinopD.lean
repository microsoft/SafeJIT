/-
`gen_binop`, `S_DOUBLE` path (`0x40a520`): both `load_double` calls (`xgbd_lds`), then the
arithmetic branch (`xgbd_ar`) or the compare branch (`xgbd_cmp_spec`).
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinop
import SafeJITX86.Jit.XhGenBinopDS
import SafeJITX86.Jit.XhGenBinopDL
import SafeJITX86.Jit.XhGenBinopDB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The state after both loads keeps the fixups, the `pcMap` and the types and grows the
buffer by at most 256 bytes. -/
theorem xgbd_s2 (i : Jit.JIn) (s : Jit.JS) (d : Nat) :
    (xgbdS2 i s d).fix = s.fix ∧ (xgbdS2 i s d).pcMap = s.pcMap ∧ (xgbdS2 i s d).stype = s.stype ∧
    (xgbdS2 i s d).buf.length ≤ s.buf.length + 256 := by
  obtain ⟨L1, P1, T1, -, B1⟩ := xgbd_ld 0 (d - 2) i s
  obtain ⟨L2, P2, T2, -, B2⟩ := xgbd_ld 1 (d - 1) i (Jit.jexec (Jit.loadDouble 0 ((d - 2 : Nat) : Int)) i s).2
  unfold xgbdS2
  exact ⟨L2.trans L1, P2.trans P1, T2.trans T1, by omega⟩

section main
variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds xh_load_double_spec.Stmt]
variable [SafeJIT.Holds canon_nan_spec.Stmt] [SafeJIT.Holds xgbd_cmp_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
spec_holds xgbo_dbl_spec := by
  replace hrip : f .RIP = 0x40a520#64 := hrip
  obtain ⟨S1, S2, S3, S4⟩ := xgbd_s2 i s d
  have hnl' : fi.fc.nlocals + d < 2 ^ 20 := by rw [← hfc]; exact hnl
  by_cases ha : op = 8 ∨ op = 9 ∨ op = 10 ∨ op = 11
  · rw [xgbd_jexec_ar hst hd ha]
    iintro #Hc #HR #HΦ #Hfn HF Fr K
    ihave #Pnl := xgbo_fnnl $$ Hfn
    rw [← hfc]
    iapply xgbd_lds hR hrip h12 h15 hfc hd hds hnl' hal hsl hl $$ Hc HR HΦ Hfn HF
    iintro %f' %⟨hR', hrip', hcs⟩ HF
    iapply xgbd_ar (nl := i.fc.nlocals) (k := d - 2) hR' hrip'
      (by rw [hcs 5 (by decide)]; exact h5) (by rw [hcs 12 (by decide)]; exact h12) ha (by omega)
      (by rw [S3]; omega) hal hsl hpr' (by omega) $$ Hc HR HΦ Pnl HF Fr K
  · rw [show (Jit.jexec (Jit.genBinop pc op (d : Int) br) i s).2 = xgbdCmpPost i op d br (xgbdS2 i s d) by
      rcases br with _ | ⟨o, t⟩
      · exact xgbd_jexec_un hst hd ha
      · exact xgbd_jexec_fu hst hd ha]
    iintro #Hc #HR #HΦ #Hfn HF Fr K
    ihave #Pnl := xgbo_fnnl $$ Hfn
    rw [← hfc]
    iapply xgbd_lds hR hrip h12 h15 hfc hd hds hnl' hal hsl hl $$ Hc HR HΦ Hfn HF
    iintro %f' %⟨hR', hrip', hcs⟩ HF
    have h13' : xgboBrR br (f' .GPR)[13]! (f' .GPR)[14]! :=
      xgbo_h13 (by rw [hcs 13 (by decide)]) (by rw [hcs 14 (by decide)]) h13
    iapply xgbd_cmp_spec (br := br) hR' hrip' (by rw [hcs 5 (by decide)]; exact h5)
      (by rw [hcs 12 (by decide)]; exact h12) (by rw [hcs 15 (by decide)]; exact h15) h13' hop ha hd
      (by rw [S3]; exact hds) hnl (by rw [S2]; exact hbr) hal hsl hpr' (by rw [S1]; exact hF) (by omega)
      $$ Hc HR HΦ Pnl HF Fr K

end main

end SafeJIT.X86.Sep
