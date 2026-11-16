import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Epoch
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Interp`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

section
variable [HG : HeapGS]
omit J in
/-- Valid values on the VM stack. -/
def vstk : Addr → List (BitVec 64) → IP
  | _, [] => emp
  | a, v :: vs => iprop(ptsN a (.own 1) rwPerm 8 v ∗ □ valOk v ∗ vstk (a + 8) vs)
end

section
variable [HG : HeapGS]
omit LY J in
/-- The native stack an activation of JIT code may use between `jit_enter` and its calls back
into `vm_call`. -/
def jeW : Nat := 64
end

section
variable [HG : HeapGS]
omit LY J in
/-- `vm_call`'s frame. -/
def vcF : Nat := 20
end

section
variable [HG : HeapGS]
omit LY J in
/-- The native stack used per level of `call_depth`. -/
def vcL : Nat := vcF + jeW
end

section
variable [HG : HeapGS]
omit J in
/-- The values `vs` at `a` in a later epoch, if all objects survive. -/
theorem vstk_epAll {HG' : HeapGS} : ∀ (vs : List (BitVec 64)) (a : Addr),
    epAll HG HG' ⊢ vstk (HG := HG) a vs -∗ vstk (HG := HG') a vs
  | [], _ => by simp only [vstk]; iintro - H; iexact H
  | v :: vs, a => by
    simp only [vstk]
    iintro #T ⟨H, #Hv, Hs⟩
    iframe H
    isplitr
    · ihave #Hv' := epAll_valOk (HG := HG) (HG' := HG') $$ T Hv
      iexact Hv'
    iapply vstk_epAll (HG' := HG') vs (a + 8) $$ T Hs
end

section
variable [HG : HeapGS]
omit J in
/-- The frame of an interpreted call (`struct Frame` at `fr`) and its VM stack: the function
`p`, its locals `ls` and operand stack `st` at `a`, followed by `n` free words, and the saved
`pc`. The `sp` field is the operand stack depth. -/
def frameAt (fr : Addr) (p : Addr) (fi : FnInfo) (a : Addr) (pc : Nat) (ls st : List (BitVec 64))
    (n : Nat) : IP := iprop(
  ⌜ls.length = fi.fc.nlocals ∧ fi.fc.depthAt pc = st.length ∧ st.length ≤ fi.fc.maxStack⌝ ∗
  ptsN fr (.own 1) rwPerm 8 p ∗ ptsN (fr + 8) (.own 1) rwPerm 8 a ∗
  ptsN (fr + 16) (.own 1) rwPerm 4 (BitVec.ofNat 32 pc) ∗
  ptsN (fr + 20) (.own 1) rwPerm 4 (BitVec.ofNat 32 st.length) ∗
  anyBytes (fr + 24) 8 ∗ vstk a (ls ++ st) ∗ slots (a + BitVec.ofNat 64 (8 * (ls.length + st.length))) n)
end


end SafeJIT.Sep
