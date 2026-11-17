import SafeJIT.Holds
import SafeJIT.Sep.Intf.InterpBin

/-! The interface of `SafeJIT.Sep.InterpUn`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

section run
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}

/-- The opcodes that replace the top of the stack. -/
def UnOp (op : Nat) : Prop := (27 ≤ op ∧ op ≤ 32) ∨ op = 41
/-- The registers inside a unary instruction: the loop's, with `s0` the opcode. -/
structure UH0 (x y : Nat → BitVec 64) (fi : FnInfo) (p a : Addr) (pc : Nat) (ls st : List (BitVec 64)) :
    Prop extends RS x y fi p a pc (ls.length + st.length + 1) where
  h8 : y 8 = BitVec.ofNat 64 (fi.fc.byte pc)
  hop : UnOp (fi.fc.byte pc)
/-- The unary operators `NEG` … `DEC` (`4000490c`). -/
spec_theorem op_unop {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hds : DS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (hop : 27 ≤ fi.fc.byte pc ∧ fi.fc.byte pc ≤ 32) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x2b8#64, y, g⟩) {{ Φ }}

/-- `GET_LENGTH` (`40004ad4`). -/
spec_theorem op_getlen {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hds : DS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (hop : fi.fc.byte pc = 41) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x480#64, y, g⟩) {{ Φ }}

omit G HG in
theorem u16_v (b1 b2 : Byte) :
    BitVec.setWidth 64 b2 <<< (8#6) ||| BitVec.setWidth 64 b1 =
      BitVec.ofNat 64 (b1.toNat + 256 * b2.toNat) := by
  have h1 := b1.isLt; have h2 := b2.isLt
  have e : BitVec.ofNat 64 (b1.toNat + 256 * b2.toNat) =
      BitVec.setWidth 64 b1 + 256#64 * BitVec.setWidth 64 b2 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_add]
  rw [e]; bv_decide
set_option hygiene false in
macro "jif_regs" : tactic => `(tactic| (
  sl_regs w hw
  obtain ⟨k0, k3, k4, k2, k9, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hrs.clob hx1
  have k8 : x1 8 = BitVec.ofNat 64 (fi.fc.byte pc) := (hx1 8 (by decide)).trans h8))
set_option hygiene false in
macro "jif_adv" : tactic => `(tactic| (
  jif_regs
  ihave Hfr := rsFr_stepE (pc' := pc + 3) (ls' := ls) (st' := st)
    (Bc.Step.jmpIf _ (by simp [hb, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE]) htr)
    (by simp [e10, hb, Op.JMP_IF_TRUE]) $$ Hfr
  iapply run_adv (pc := pc) (ls := ls) (st := st) (n := n + 1) ?rs (hg.trans hf1.fkeep)
    (by rw [← hw]; sl_simp; first | exact k8 | (rw [← e8]; exact k8)) (by omega) (by rw [hsz]; have := hfx.wf.2.1; omega) $$ HR IH
  case rs => rs_close hw
  unfold rsRes; rw [hsz]; iframe Hv Hsl Hfr; ipureintro
  exact ⟨hls, by rw [hnext]; try simp, by omega, by omega⟩))
set_option hygiene false in
macro "jif_jmp" : tactic => `(tactic| (
  jif_regs
  ihave Hfr := rsFr_stepE (pc' := fi.fc.u16 (pc + 1)) (ls' := ls) (st' := st)
    (Bc.Step.jmpIf _ (by simp [hb, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE]) htr)
    (by simp [e10, hb, Op.JMP_IF_TRUE]) $$ Hfr
  ihave IH := runLoop_here $$ IH
  unfold runLoopAt
  iapply IH $$ %w %f1 %(fi.fc.u16 (pc + 1)) %ls %st %(n + 1) [] [Hv Hsl Hfr]
  · ipureintro
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hg.trans hf1.fkeep⟩ <;>
      rw [← hw] <;> first | (guard_target =~ Clobbers _ _ _; lclob (by assumption); done) | sl_simp <;>
      try with_reducible assumption
    rw [u16_v]; try rfl
  unfold rsRes; iframe Hv Hsl Hfr; ipureintro
  exact ⟨hls, by rw [hjmp]; try simp, by omega, by omega⟩))
set_option hygiene false in
macro "jif_jb" : tactic => `(tactic| (
  sl_step Hc with Hb2
  try any_goals (have := hfx.al; bv_omega)
  sl_step Hc with Hb1
  try any_goals (have := hfx.al; bv_omega)
  sl_step Hc; sl_step Hc; sl_step Hc
  jif_jmp))
/-- `JMP_IF_FALSE` and `JMP_IF_TRUE` (`40004984`). -/
spec_theorem op_jif {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hds : DS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (hop : fi.fc.byte pc = 34 ∨ fi.fc.byte pc = 35) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x330#64, y, g⟩) {{ Φ }}

end run
end SafeJIT.Sep
