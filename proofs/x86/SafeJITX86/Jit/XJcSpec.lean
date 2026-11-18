import SafeJITX86.SpecParam
import SafeJITX86.Jit.Intf.XJc
import SafeJITX86.Sep.Intf.JitEntry

/-! # `jit_compile` (`0x40b280`)

`xjit_compile` is `jit_compile_spec` (`Sep/Intf/JitEntry`) for the x86 JIT (`J := x86Jit`), from
its two halves `xjc_main` and `xjc_end`: the function's body is opened in the runtime's world
for the whole compilation (its type feedback is the compiler's input), and the allocator part
of the world (`xjOs`) is all the compiler uses. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

theorem xjc_objAt_fnRo {p : Addr} {fi : FnInfo} : objAt p (.fn fi) ⊢ fnRo p fi := by
  unfold objAt objRo
  simp only [objRest]
  iintro ⟨-, -, -, -, H, -⟩
  iexact H

/-- The world, opened at a live function: its allocator part and its body. -/
theorem xjc_rtWorld_fnOs {p : Addr} {fi : FnInfo} :
    ⊢ objAt p (.fn fi) -∗ rtWorld -∗ ∃ os, xjOs os ∗ fnBody p fi ∗
      (xjOs os -∗ fnBody p fi -∗ rtWorld) := by
  iintro #Ho HW
  unfold objAt
  icases Ho with ⟨-, #Hty, -⟩
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
  ihave ⟨Hb, Hcl⟩ := heap_open $$ HH Hty
  simp only [objBody]
  icases Hb with ⟨Hb, Hi⟩
  iexists os
  unfold xjOs
  iframe Hos HS He HA Hb
  iintro ⟨Hos, HS, He, HA⟩ Hb
  ihave HH := Hcl $$ [Hb Hi]
  · iframe
  iexists os; iframe

variable [SafeJIT.Holds xjc_main.Stmt] [SafeJIT.Holds xjc_end.Stmt]

/-- **`jit_compile(fn)`** (`0x40b280`) for the x86 JIT: `jit_compile_spec` with `J := x86Jit`. -/
theorem xjit_compile {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {nj : Nat} {pm : Perm} {Ee : Addr} {ob : List Byte} {p : Addr} {fi : FnInfo}
    (hcfg : Cfg f) (hrip : f .RIP = &jit_compile#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 8 * jcW ≤ (f .GPR)[4]!.toNat)
    (hp : (f .GPR)[7]! = p) (_hnj : nj ≤ 1000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ vmRo Ee ob -∗ objAt p (.fn fi) -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * jcW)) jcW -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(jitOk p fi (f' .GPR)[0]! ∗
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * jcW)) jcW ∗ rtWorld ∗ globalsInv ∗ joinSt nj)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hvm #Ho Hs HW Hg Hj Hra K
  ihave #Hfn := xjc_objAt_fnRo $$ Ho
  ihave ⟨%os, Hos, Hb, Hcl⟩ := xjc_rtWorld_fnOs $$ Ho HW
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j, %nb, %hfb, Hfb, Hca, Hlo, Hde, Hjp, #Hjo, Hn, #Hcs⟩
  have hN : 8 * xjcN ≤ (f .GPR)[4]!.toNat := by unfold jcW at hsl; unfold xjcN; omega
  have hsplit := slots_split_top (a := (f .GPR)[4]! - BitVec.ofNat 64 (8 * jcW))
    (b := (f .GPR)[4]! - BitVec.ofNat 64 (8 * xjcN)) (k := jcW) xjcN (by unfold jcW xjcN; omega)
    (by unfold jcW xjcN at *; bv_omega)
  ihave ⟨Hlow, Hs⟩ := hsplit.1 $$ Hs
  iapply xjc_main (fi := fi) (fb := fb) hcfg hrip hal hN hp hfb $$ HC HΦ Hfn Hs Hos Hfb
  iintro %g %pmp %⟨hg, hgr, hgs, hg14, hg1⟩ Hfr Hos Hfb HJ
  iapply xjc_end hg hgr hal hN hgs hg14 hg1 hpr' $$ HC HΦ Hfn Hvm Hfr Hos HJ Hra
  iintro %f' %hr ⟨Hok, Hs, Hos⟩ Hra
  iapply K $$ %f' %hr [Hok Hs Hos Hlow Hfb Hca Hlo Hde Hjp Hn Hg Hj Hcl] Hra
  dsimp only
  iframe Hok Hg Hj
  isplitl [Hlow Hs]
  · iapply hsplit.2
    iframe Hlow Hs
  · iapply Hcl $$ Hos
    iexists fb, calls, loops, deopts, j, nb
    iframe; isplitr; · ipureintro; exact hfb
    isplitr; · iexact Hjo
    iexact Hcs

section xjCompileHolds
attribute [local instance] x86Jit

spec_holds jit_compile_spec := xjit_compile hcfg hrip hpr' hal hsl hp hnj

end xjCompileHolds

end SafeJIT.X86.Sep
