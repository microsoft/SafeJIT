import SafeJIT.X86.Jit.Intf.XGenW
import SafeJIT.X86.Jit.Intf.Helpers

/-! # The code-buffer-only helpers in the generators' calling convention

`emit`, `LI`, `branch_fwd` and `tag_of` have raw (`retK`) specifications on the code buffer
(`Intf/Emitter`, `Intf/Helpers`). Here they are lifted to `XGSpec`/`XGSpecR` (with
`xgspecR_of_buf`), so that a generator calls them like any other generator (`xgspec_call`).

The stack: a helper with a raw specification for `K` slots needs `K ≤ n`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The two stack arguments of `emit` (`rm`, `disp`), in the caller's frame. -/
abbrev emitArgs (sp : Addr) (va vd : BitVec 64) : IP :=
  iprop(ptsN (sp + 8#64) (.own 1) rwPerm 8 va ∗ ptsN (sp + 16#64) (.own 1) rwPerm 8 vd)

section
variable [SafeJIT.Holds emit_os_spec.Stmt]

/-- **`emit(j, pfx, w, opc, reg, mem, rm, disp)`** in the calling convention: `Jit.emit`. -/
theorem emit_g {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {va vd : BitVec 64} {pfx w opc reg rm : Nat} {mem : Bool} {disp : Int}
    (hc : XGC e f &emit#64) (hn : 28 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pfx)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 w) (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 opc)
    (h8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 reg)
    (h9 : (f .GPR)[9]!.setWidth 8 = if mem then 1#8 else 0#8)
    (hva : va.setWidth 32 = BitVec.ofNat 32 rm) (hvd : vd.setWidth 32 = BitVec.ofInt 32 disp)
    (hpfx : pfx < 256) (hw : w < 2) (hopc : opc < 65536) (hreg : reg < 16) (hrm : rm < 16)
    (hd1 : -2 ^ 31 ≤ disp) (hd2 : disp < 2 ^ 31) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ XGSpecR e Φ E n f s (Jit.emit pfx w opc reg mem rm disp) (emitArgs (f .GPR)[4]! va vd)
      (fun _ _ => emitArgs (f .GPR)[4]! va vd) := by
  refine xgspecR_of_buf 28 hn (Jit.jexec_emit ..) (Q' := fun _ => emitArgs (f .GPR)[4]! va vd)
    (fun hsp => ?_) (fun _ => .rfl)
  have hsl : 232 ≤ (f .GPR)[4]!.toNat := by have := hc.al; omega
  iintro %ra %dq %pm %hpm #HP Hs Hos Hb ⟨Ha, Hd⟩ Hr Hk
  ihave #HC := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  unfold xjOs
  icases Hos with ⟨Ho, Hst, He, Hal⟩
  iapply (emit_os_spec (os := e.os) (pm := e.pm) hc.cfg hc.rip hpm rfl hc.al hsl hc.r7 h6 h2 h1 h8 h9
    hva hvd hpfx hw hopc hreg hrm hd1 hd2 hl) $$ HC HΦ Hs Ho Hst He Hal Hb Hr Ha Hd
  iintro %f' %hr ⟨Hs, Ho, Hst, He, Hal, Hb, Ha, Hd⟩ Hr
  iapply Hk $$ %f' %hr [Hs Ho Hst He Hal Hb Ha Hd] Hr
  dsimp only [emitArgs]
  iframe Ha Hd Ho Hst He Hal Hb
  iexact Hs

end

section
variable [SafeJIT.Holds li_spec.Stmt]

/-- **`LI(j, d, v)`** in the calling convention: `Jit.LI`. -/
theorem li_g {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {d : Nat} {v : Int}
    (hc : XGC e f &LI#64) (hn : 38 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 d) (h2 : (f .GPR)[2]! = BitVec.ofInt 64 v)
    (hd : d < 16) (hv1 : -2 ^ 63 ≤ v) (hv2 : v < 2 ^ 63) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.LI d v) noRes := by
  refine xgspecR_of_buf 38 hn (Jit.jexec_LI ..) (Q' := fun _ => emp) (fun hsp => ?_)
    (fun _ => by iintro -; ipureintro; trivial)
  have hsl : 312 ≤ (f .GPR)[4]!.toNat := by have := hc.al; omega
  iintro %ra %dq %pm %hpm #HP Hs Hos Hb - Hr Hk
  ihave #HC := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  iapply (li_spec (os := e.os) (pm := e.pm) hc.cfg hc.rip hpm hc.al hsl hc.r7 h6 h2 hd hv1 hv2 hl)
    $$ HC HΦ Hs Hos Hb Hr
  iintro %f' %hr ⟨Hs, Hos, Hb⟩ Hr
  iapply Hk $$ %f' %hr [Hs Hos Hb] Hr
  dsimp only
  iframe Hos Hb
  iexact Hs

end

section
variable [SafeJIT.Holds branch_fwd_spec.Stmt]

/-- **`branch_fwd(j, cc)`** in the calling convention: `Jit.branchFwd`, returning the offset
of the `rel32` field in `eax`. -/
theorem branch_fwd_g {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {cc : Option Nat}
    (hc : XGC e f &branch_fwd#64) (hn : 24 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = match cc with | none => 0xffffffff#32 | some c => BitVec.ofNat 32 c)
    (hcc : ∀ c, cc = some c → c < 16) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.branchFwd cc) eaxRes := by
  refine xgspecR_of_buf 24 hn (Jit.jexec_branchFwdB ..)
    (Q' := fun f' => iprop(⌜eaxRes ((s.buf ++ Jit.branchFwdB cc).length - 4) f'⌝)) (fun hsp => ?_)
    (fun _ => .rfl)
  have hsl : 200 ≤ (f .GPR)[4]!.toNat := by have := hc.al; omega
  iintro %ra %dq %pm %hpm #HP Hs Hos Hb - Hr Hk
  ihave #HC := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  iapply (branch_fwd_spec (os := e.os) (pm := e.pm) hc.cfg hc.rip hpm hc.al hsl hc.r7 h6 hcc hl)
    $$ HC HΦ Hs Hos Hb Hr
  iintro %f' %hr ⟨%hx, Hs, Hos, Hb⟩ Hr
  iapply Hk $$ %f' %hr [Hs Hos Hb] Hr
  dsimp only
  iframe Hos Hb
  isplitr; · ipureintro; exact hx
  iexact Hs

end

section
variable [SafeJIT.Holds tag_of_spec.Stmt]

/-- **`tag_of(j, r)`** in the calling convention: `Jit.tagOf`. -/
theorem tag_of_g {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {r : Nat}
    (hc : XGC e f &tag_of#64) (hn : 34 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 r)
    (hr : r < 16) (hl : s.buf.length + 32 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.tagOf r) noRes := by
  refine xgspecR_of_buf 34 hn (Jit.jexec_tagOf ..) (Q' := fun _ => emp) (fun hsp => ?_)
    (fun _ => by iintro -; ipureintro; trivial)
  have hsl : 280 ≤ (f .GPR)[4]!.toNat := by have := hc.al; omega
  iintro %ra %dq %pm %hpm #HP Hs Hos Hb - Hr Hk
  ihave #HC := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  iapply (tag_of_spec (os := e.os) (pm := e.pm) hc.cfg hc.rip hpm hc.al hsl hc.r7 h6 hr hl)
    $$ HC HΦ Hs Hos Hb Hr
  iintro %f' %hr ⟨Hs, Hos, Hb⟩ Hr
  iapply Hk $$ %f' %hr [Hs Hos Hb] Hr
  dsimp only
  iframe Hos Hb
  iexact Hs

end

end SafeJIT.X86.Sep
