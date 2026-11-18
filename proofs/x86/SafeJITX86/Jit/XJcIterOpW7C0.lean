import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpW7B
import SafeJITX86.Jit.XJcIterStub1

/-! # `xji_case`: calls of `LI` and `CALL_M` on the compiler state `xjSt` -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS] [J : SafeJIT.Sep.JitModel]

section
variable [SafeJIT.Holds SafeJIT.X86.Sep.li_spec.Stmt]

/-- `LI` on the compiler state. -/
theorem xjo7_li {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm} {j pmp ra : Addr}
    {s : Jit.JS} {d : Nat} {v : Int}
    (hcfg : Cfg f) (hrip : f .RIP = &LI#64)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 312 ≤ (f .GPR)[4]!.toNat)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 d)
    (h2 : (f .GPR)[2]! = BitVec.ofInt 64 v)
    (hd : d < 16) (hv1 : -2 ^ 63 ≤ v) (hv2 : v < 2 ^ 63) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * 38)) 38 -∗ xjOs os -∗
      xjSt j pmp s -∗ bytesAt (f .GPR)[4]! rwPerm (bytesOf 8 ra) -∗
      (∀ f', ⌜XRet (f .GPR) (f .GPR)[4]! ra f'⌝ -∗ slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * 38)) (38 + 1) -∗
        xjOs os -∗ xjSt j pmp { s with buf := s.buf ++ Jit.liB d v } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ Hs Hos Hst Hra K
  ihave ⟨Hb, Hst⟩ := xjo5_st_buf $$ Hst
  rw [bytesOf_qword ra]
  rw [show BitVec.ofNat 64 (8 * 38) = 304 from rfl]
  iapply li_spec (os := os) (pm := pm) (dq' := .own 1) (pm' := rwPerm) (E := E) (Φ := Φ) (ra := ra)
    hcfg hrip rfl hal hsl h7 h6 h2 hd hv1 hv2 hl $$ HR HΦ Hs Hos Hb Hra
  iintro %f' %hr ⟨Hs, Hos, Hb⟩ Hra
  ihave Hst := Hst $$ %_ Hb
  have R := xjo7_ra (a := (f .GPR)[4]!) (k := 38) (w := ra)
  rw [show BitVec.ofNat 64 (8 * 38) = 304 from rfl, bytesOf_qword] at R
  ihave Hs := R $$ [Hs Hra]
  · iframe
  iapply K $$ %f' %hr Hs Hos Hst

end

section
variable [SafeJIT.Holds SafeJIT.X86.Sep.call_m_spec.Stmt]

/-- `CALL_M` on the compiler state. -/
theorem xjo7_callm {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm} {j pmp ra : Addr}
    {s : Jit.JS} {off : Int}
    (hcfg : Cfg f) (hrip : f .RIP = &CALL_M#64)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 200 ≤ (f .GPR)[4]!.toNat)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 off)
    (ho1 : -128 ≤ off) (ho2 : off < 128) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * 24)) 24 -∗ xjOs os -∗
      xjSt j pmp s -∗ bytesAt (f .GPR)[4]! rwPerm (bytesOf 8 ra) -∗
      (∀ f', ⌜XRet (f .GPR) (f .GPR)[4]! ra f'⌝ -∗ slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * 24)) (24 + 1) -∗
        xjOs os -∗ xjSt j pmp { s with buf := s.buf ++ Jit.callMB Jit.R_HELPERS off } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ Hs Hos Hst Hra K
  ihave ⟨Hb, Hst⟩ := xjo5_st_buf $$ Hst
  rw [bytesOf_qword ra]
  rw [show BitVec.ofNat 64 (8 * 24) = 192 from rfl]
  iapply call_m_spec (os := os) (pm := pm) (dq' := .own 1) (pm' := rwPerm) (E := E) (Φ := Φ) (ra := ra)
    hcfg hrip rfl hal hsl h7 h6 ho1 ho2 hl $$ HR HΦ Hs Hos Hb Hra
  iintro %f' %hr ⟨Hs, Hos, Hb⟩ Hra
  ihave Hst := Hst $$ %_ Hb
  have R := xjo7_ra (a := (f .GPR)[4]!) (k := 24) (w := ra)
  rw [show BitVec.ofNat 64 (8 * 24) = 192 from rfl, bytesOf_qword] at R
  ihave Hs := R $$ [Hs Hra]
  · iframe
  iapply K $$ %f' %hr Hs Hos Hst

end

end SafeJIT.X86.Sep
