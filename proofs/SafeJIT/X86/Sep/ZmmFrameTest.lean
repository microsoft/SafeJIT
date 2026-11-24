/-
The vector registers survive integer code: every integer bridge lemma states
`f' .ZMM = f .ZMM`, which `xstep` turns into `hzmm` and chains across steps.
Here: `nopw` and `add $0x1,%rax` in `strlen`.
-/
import SafeJIT.X86.Sep.Strlen

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- Starting from a named vector register file `Z`. -/
example {E : CoPset} {Φ : Byte → IP} {f : Regs} {Z} (hcfg : Cfg f)
    (hrip : f .RIP = 0x40adc7#64) (hzmm : f .ZMM = Z) :
    ⊢ codeAt 0x40adc0#64 strlenCode -∗
      (∀ f', ⌜f' .ZMM = Z⌝ -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc K
  xstep Hc
  xstep Hc
  iapply K $$ %f %hzmm

/-- Relative to the initial state, which the steps shadow. -/
example {E : CoPset} {Φ : Byte → IP} {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40adc7#64) :
    ⊢ codeAt 0x40adc0#64 strlenCode -∗
      (∀ f', ⌜f' .ZMM = f .ZMM⌝ -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc K
  xstep Hc
  xstep Hc
  iapply K $$ %f %hzmm

end SafeJIT.X86.Sep
