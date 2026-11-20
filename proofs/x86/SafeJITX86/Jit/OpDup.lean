import SafeJITX86.Jit.Emit

/-! # A first opcode end-to-end: `DUP`

The compile model's code for `DUP` at operand stack depth `d` (`dupB`), and running it from JIT
code at a symbolic address: it copies the stack slot `d - 1` to slot `d` (slots of the frame's
`slots` array at `rbx`), through the scratch register `r11`. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem jexec_map {α β} (g : α → β) (m : JM α) (i : JIn) (s : JS) :
    jexec (g <$> m) i s = (g (jexec m i s).1, (jexec m i s).2) := rfl

@[simp] theorem jexec_modify (g : JS → JS) (i : JIn) (s : JS) :
    jexec (modify g : JM PUnit) i s = ((), g s) := rfl

/-- The code of `DUP` at depth `d` in a function with `nl` locals. -/
def dupB (nl : Nat) (d : Int) : List Byte :=
  ldB T0 R_SLOTS ((nl + (d - 1)) * 8) ++ stB R_SLOTS ((nl + d) * 8) T0

theorem jexec_genInsn_dup (pc : Nat) (d : Int) (i : JIn) (s : JS) :
    (jexec (genInsn pc Sep.Op.DUP d) i s).2.buf = s.buf ++ dupB i.fc.nlocals d := by
  simp (config := { decide := true }) only [genInsn, genDup, loadStack, stackOff, ite_false,
    ite_true]
  simp [jexec_bind, jexec_map, dupB]

variable [G : EngineGS]

/-- The address of stack slot `k` of a frame with `nl` locals whose `slots` array is at `S`. -/
abbrev dupSlot (S : Addr) (nl : Nat) (k : Int) : Addr := S + BitVec.ofInt 64 ((nl + k) * 8)

/-- **Running the code of `DUP`** at depth `d`: slot `d` gets the value of slot `d - 1`; only
`r11` and `rip` change. -/
theorem wp_dup {E : CoPset} {B : Addr} {C : List Byte} {n nl : Nat} {d : Int} {f : Regs}
    {dq : DFrac} {p q : Perm} {v old : BitVec 64} {Φ : Byte → IP}
    (hd1 : (1 : Int) ≤ nl + d) (hd2 : ((nl : Int) + d) * 8 < 2 ^ 31)
    (hs : JSeg C n (dupB nl d)) (hfit : x86JitFits B C.length) (hcfg : Cfg f)
    (hrip : f .RIP = jpc B n) (hpr : p.r = true) (hqr : q.r = true) (hqw : q.w = true) :
    ⊢ codeAt B C -∗ ptsN (dupSlot ((f .GPR)[RBX]!) nl (d - 1)) dq p 8 v -∗
      ptsN (dupSlot ((f .GPR)[RBX]!) nl d) (.own 1) q 8 old -∗
      ▷ (ptsN (dupSlot ((f .GPR)[RBX]!) nl (d - 1)) dq p 8 v -∗
          ptsN (dupSlot ((f .GPR)[RBX]!) nl d) (.own 1) q 8 v -∗
          ∀ f', ⌜jldPost f f' (jpc B (n + (dupB nl d).length)) T0 v⌝ -∗
          WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hv Ho HΦ
  have hsl := hs.left
  have hsr := hs.right
  have L := wp_jload (E := E) (Φ := Φ) (r := T0) (base := R_SLOTS) (dq := dq) (w := v)
    (a := dupSlot ((f .GPR)[RBX]!) nl (d - 1)) (by decide) (by decide) (by decide) (by omega)
    (by omega) hsl hfit hcfg hrip rfl hpr
  iapply L $$ Hc Hv
  iintro !> Hv %f1 %h1
  obtain ⟨hcfg1, hrip1, hg1, hz1, hs1, hp1, hc1, ho1, hm1⟩ := h1
  have hb1 : (f1 .GPR)[RBX]! = (f .GPR)[RBX]! := by
    rw [hg1]; exact vector_set!_getElem!_ne _ _ _ _ (by decide)
  have ht1 : (f1 .GPR)[T0]! = v := by
    rw [hg1]; exact vector_set!_getElem!_self _ _ _ (by decide)
  have W := wp_jstore (E := E) (Φ := Φ) (r := T0) (base := R_SLOTS) (off := (nl + d) * 8)
    (a := dupSlot ((f .GPR)[RBX]!) nl d) (w := old) (by decide) (by decide) (by decide) (by omega)
    (by omega) hsr hfit hcfg1 hrip1 (by rw [show R_SLOTS = RBX from rfl, hb1]) hqr hqw
  rw [ht1] at W
  iapply W $$ Hc Ho
  iintro !> Ho %f2 %h2
  obtain ⟨hcfg2, hrip2, hg2, hz2, hs2, hp2, hc2, ho2, hm2⟩ := h2
  iapply HΦ $$ Hv Ho
  ipureintro
  refine ⟨hcfg2, ?_, by rw [hg2, hg1], by rw [hz2, hz1], by rw [hs2, hs1], by rw [hp2, hp1],
    by rw [hc2, hc1], by rw [ho2, ho1], by rw [hm2, hm1]⟩
  rw [hrip2, dupB, List.length_append, Nat.add_assoc]

end SafeJIT.X86.Jit
