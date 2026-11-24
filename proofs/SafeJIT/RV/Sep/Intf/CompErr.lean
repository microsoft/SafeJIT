import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.BinopS
import SafeJIT.Sep.Model.CompErr

/-! The interface of `SafeJIT.Sep.CompErr`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-! ### Directives with a known parse -/

/-- `cur_filename = fa` and `cur_line`, and `to_string`'s join state at depth `0` (which
`finish_function` needs to print the bytecode). -/
def cpVarsF (fa : Addr) : IP :=
  iprop(ptsN &cur_filename#64 (.own 1) rwPerm 8 fa ∗
    (∃ w : BitVec 32, ptsN &cur_line#64 (.own 1) rwPerm 4 w) ∗ joinSt 0)
/-- The compiler's persistent context: the runtime's, and the NUL-terminated file name `fn` at
`fa` (`cur_filename`), and read access to `opt.dump_bytecode` (any value). -/
def cCtx (pm : Perm) (fa : Addr) (fn : List Byte) : IP :=
  iprop(rtCtx pm ∗ ⌜fa ≠ 0 ∧ 0 ∉ fn ∧ fn.length < 2 ^ 47⌝ ∗ bytesQ fa .discard rwPerm (fn ++ [0]) ∗
    ∃ b : Byte, ptsN &opt+0xe#64 .discard rwPerm 1 b)
instance {pm fa fn} : Persistent (cCtx pm fa fn) := by unfold cCtx rtCtx roImg dbgRo; infer_instance
omit HG in
theorem cCtx_rt {pm : Perm} {fa : Addr} {fn : List Byte} : cCtx pm fa fn ⊢ rtCtx pm := by
  unfold cCtx; iintro ⟨H, -⟩; iexact H
/-- `syntax_error(fmt, ...)` over the runtime's world. -/
spec_theorem syntax_error_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm pf : Perm} {dqf : DFrac}
    {fs : List Byte} {ss : List StrR} {fa : Addr} {fn : List Byte}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1440 ≤ (x 2).toNat)
    (hpf : pf.r = true) (h0 : 0 ∉ fs) (hfs : fs.length < 2 ^ 64)
    (hV : ∃ mr, FmtS fs [x 11, x 12, x 13, x 14, x 15, x 16, x 17] ss mr ∧ mr < 2 ^ 64) :
    ⊢ □ cCtx pm fa fn -∗ cpVarsF fa -∗ slots (x 2 - 1440) 180 -∗ rtWorld -∗
      bytesQ (x 10) dqf pf (fs ++ [0]) -∗ strsAt ss -∗ Φ 1 -∗
      WP (AExpr.run ⟨&syntax_error#64, x, f⟩) {{ Φ }}

/-- `syntax_error(msg)` with a literal message `s` at offset `j` of the read-only data. -/
spec_theorem syntax_error_lit {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} (j : Nat) (s : List Byte)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1440 ≤ (x 2).toNat)
    (h10 : x 10 = &_etext#64 + BitVec.ofNat 64 j)
    (h : (postText.drop j).take (s.length + 1) = s ++ [0]) (hj : j ≤ postTextLen) (h0 : 0 ∉ s)
    (h37 : 37 ∉ s) (hs : s.length < 2 ^ 64) :
    ⊢ □ cCtx pm fa fn -∗ cpVarsF fa -∗ slots (x 2 - 1440) 180 -∗ rtWorld -∗ Φ 1 -∗
      WP (AExpr.run ⟨&syntax_error#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
