import SafeJIT.X86.Sep.Intf.Runtime
import SafeJIT.X86.Sep.HeapStr

/-! `js_error` in the shape used by its callers `global_index`, `prop_index` and `rt_unop`:
`js_error_spec'` and `js_error_lit'` are `js_error_spec` and `js_error_lit` (from
`SafeJIT.X86.Sep.Intf.Runtime`) with the read-only data taken from `rtCtx` and a return-address
slot (which `js_error`, never returning, just drops). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

set_option maxRecDepth 100000

theorem rtCtx_fmt {pm : Perm} : rtCtx pm ⊢ fmtRo pm := rtCtx_ro.trans roImg_fmt

theorem js_error_spec' [SafeJIT.Holds js_error_spec.Stmt] {E : CoPset} {Φ : Byte → IP} {ra : Addr}
    {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {pm pf po : Perm} {dqf dqo : DFrac} {fs : List Byte} {O args : List (BitVec 64)}
    {ss : List StrR}
    (hcfg : Cfg f) (hrip : f .RIP = &js_error#64) (_hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1576 ≤ (f .GPR)[4]!.toNat)
    (hpf : pf.r = true) (hpo : po.r = true) (h0 : 0 ∉ fs) (hfs : fs.length < 2 ^ 64)
    (hva : ∀ R, RsaOk f 1 R → VaF R O fs ⟨8, 48, 0⟩ args) (hV : ∃ mr, FmtS fs args ss mr ∧ mr < 2 ^ 64) :
    ⊢ □ rtCtx pm -∗ slots ((f .GPR)[4]! - 1568) 196 -∗ osIs os -∗
      stdStreams os -∗ bytesQ (f .GPR)[7]! dqf pf (fs ++ [0]) -∗ argsAt ((f .GPR)[4]! + 8) dqo po O -∗
      strsAt ss -∗ bnAt eBn -∗ anyBytes eDig 780 -∗ Φ 1 -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC Hs Hos HS Hf Ho Hss Hb Hd HΦ -
  ihave %hpm := rtCtx_pm $$ HC
  ihave Ht := rtCtx_text $$ HC
  ihave #HF := rtCtx_fmt $$ HC
  ihave #HR := rtCtx_rt $$ HC
  iapply (js_error_spec (E := E) (Φ := Φ) hcfg hrip hal hsl hpm hpf hpo h0 hfs hva hV)
    $$ Ht HF HR Hs Hos HS Hf Ho Hss Hb Hd HΦ

theorem js_error_lit' [SafeJIT.Holds js_error_lit.Stmt] {E : CoPset} {Φ : Byte → IP} {ra : Addr}
    {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {pm pf : Perm} {dqf : DFrac} {fs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &js_error#64) (_hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1576 ≤ (f .GPR)[4]!.toNat)
    (hpf : pf.r = true) (h0 : 0 ∉ fs) (hp : 37 ∉ fs) (hfs : fs.length < 2 ^ 64) :
    ⊢ □ rtCtx pm -∗ slots ((f .GPR)[4]! - 1568) 196 -∗ osIs os -∗
      stdStreams os -∗ bytesQ (f .GPR)[7]! dqf pf (fs ++ [0]) -∗ bnAt eBn -∗ anyBytes eDig 780 -∗ Φ 1 -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC Hs Hos HS Hf Hb Hd HΦ -
  ihave %hpm := rtCtx_pm $$ HC
  ihave Ht := rtCtx_text $$ HC
  ihave #HF := rtCtx_fmt $$ HC
  ihave #HR := rtCtx_rt $$ HC
  iapply (js_error_lit (E := E) (Φ := Φ) hcfg hrip hal hsl hpm hpf h0 hp hfs)
    $$ Ht HF HR Hs Hos HS Hf Hb Hd HΦ

end SafeJIT.X86.Sep
