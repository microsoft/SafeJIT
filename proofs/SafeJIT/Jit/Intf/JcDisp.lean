import SafeJIT.Holds
import SafeJIT.Jit.Intf.JcLoop
import SafeJIT.Jit.Intf.JcSet

/-! The interface of `SafeJIT.Jit.JcDisp`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `jit_compile`: the dispatch on the opcode (`400069bc`), including the feedback deopt (`400069f4`). -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The jump table of `jit_compile`'s `switch (op)` (both copies, at `4000fc00` and `4000fca8`). -/
def jcJT (k : Nat) : BitVec 32 :=
  ([&jit_compile+0x10ec#32, &jit_compile+0x364#32, &jit_compile+0x108c#32, &jit_compile+0x101c#32, &jit_compile+0xfa4#32, &jit_compile+0xf00#32, &jit_compile+0xe90#32,
    &jit_compile+0xe48#32] ++ List.replicate 25 &jit_compile+0x1154#32 ++
   [&jit_compile+0xe24#32, &jit_compile+0x930#32, &jit_compile+0x930#32, &jit_compile+0xb20#32, &jit_compile+0xac4#32, &jit_compile+0xa08#32, &jit_compile+0xcec#32,
    &jit_compile+0xc2c#32, &jit_compile+0xba8#32]).getD k 0
section
variable [G : EngineGS]

/-- The jump-table slots `8(sp)`, `16(sp)` of `jit_compile`. -/
def jTbl (S : Addr) : IP :=
  iprop(ptsN (S + 8) (.own 1) rwPerm 8 &rodata+0x1cc0#64 ∗ ptsN (S + 16) (.own 1) rwPerm 8 &rodata+0x1d68#64)
/-- `400069bc`: the dispatch on `op` via the jump tables; ops collecting feedback without any feedback
deopt unconditionally (`400069f4`). -/
spec_theorem jc_disp {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc op d : Nat} {Rf : IP}
    (h : JcA x y S fp fi.codeP pc op d) (hfc : i.fc = fi.fc) (hfb : i.fb = fb) (hop : fi.fc.byte pc = op)
    (hop42 : op < 42) (hpfb : pc < fb.length) (hg : s.guards = []) (hl : s.buf.length + 1 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jTbl S -∗ Rf -∗ jcW os S fp fi.fbP fb s -∗
      (jTbl S -∗ Rf -∗ jcK x f os S fp fi.fbP fb Φ pc op (exec (genInsn pc op (d : Int)) i s)) -∗
      (⌜¬(collectsFeedback op ∧ fbAt i pc = 0)⌝ -∗ ∀ y', ⌜JcR x y' S fp fi.codeP pc op d⌝ -∗ jTbl S -∗ Rf -∗
        jcW os S fp fi.fbP fb s -∗
        (jTbl S -∗ Rf -∗ jcK x f os S fp fi.fbP fb Φ pc op (exec (genInsn pc op (d : Int)) i s)) -∗
        WP (AExpr.run ⟨(jcJT op).setWidth 64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x2f8#64, y, f⟩) {{ Φ }}

end

end SafeJIT.Jit
