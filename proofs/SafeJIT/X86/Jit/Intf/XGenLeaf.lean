import SafeJIT.X86.Jit.Intf.XGenW

/-! # The generators of the x86 JIT: frame access, guards, boxing (interfaces)

The specifications of the small generators of `src/x86_64/jit.c`, in the calling convention
`XGSpec` (`Intf/XGenW`): each runs its model function (`Jit.…`, `Jit/Model.lean`).

Conventions of all generator specifications (also `Intf/XGenOps`, `Intf/XGenTop`):

* `hc : XGC e f &fn#64`: the entry, `rdi = j`;
* `hn : K ≤ n`: the stack the function needs (its depth from `proofs/tools/x86_stack.py`,
  in 8-byte slots below the return address, plus 4 slots of slack); a caller with frame `F`
  bytes (below its return address) needs `F / 8 + 1 + K_callee` (`xgW_push`, `xgW_call`);
* the other arguments: `int`s as `(f .GPR)[r]!.setWidth 32 = BitVec.ofNat 32 x` (`Nat`
  arguments) or `BitVec.ofInt 32 x` (stack indices `k`, `d : Int`, as in the model), in
  `rsi` (6), `rdx` (2), `rcx` (1), `r8`, `r9`; condition codes as `ccW cc`; 64-bit values
  as `(f .GPR)[r]! = v`;
* `hl : s.buf.length + C < 2 ^ 29`: room in the code buffer; `C` bounds twice what the function
  (with its callees) appends, rounded up to a power of 2 (a caller's `C` is at least what it
  appends before a call plus the callee's `C`);
* `hF : s.fix.length < 2 ^ 26` for the generators that may add a fixup (one per instruction);
* the stack slots a generator writes satisfy `0 ≤ k < maxStack` (`stype`/`ssrc` index), the
  ones it reads `0 ≤ k` too (`stypeAt` of a negative index is the model's `0`, but the C would
  read out of bounds);
* the virtual operand stack: the slots `[pb, d)` of the current depth `d` may be pending
  (`pkind`/`parg`, `xjVirt` in `Intf/XGenW`, whose invariant `XVInv` bounds the locals of the
  `P_LOCAL` entries); a generator that reads slot `k` with `virt` set and `pb ≤ k` needs
  `k < maxStack` (`pkind[k]`), see `load_stack_spec`; the snapshot `spb` of `gen_stub` needs
  `spb ≤ maxStack`.

The out-of-line helpers that only touch the code buffer (`emit`, `LI`, `branch_fwd`,
`tag_of`) are in `Jit/XGenBuf` (`emit_g`, …), from their raw specifications
(`Intf/Emitter`, `Intf/Helpers`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- **`note_jump(j, pc)`** (not `GEN`, out of line): record the facts of a jump to `pc` in
`nf[pc]` (existential in `xjLoop`; not modelled). -/
spec_theorem note_jump_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {pc : Nat}
    (hc : XGC e f &note_jump#64) (hn : 5 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc) (hpc : pc < e.fi.fc.len) :
    ⊢ XGSpec e Φ E n f s (pure () : Jit.JM Unit) noRes

/-- **`refine(j, k, t)`**: `Jit.refine`. -/
spec_theorem refine_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {k : Int} {t : Nat}
    (hc : XGC e f &refine#64) (hn : 4 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 k) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 t)
    (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack) (ht : t < 256) :
    ⊢ XGSpec e Φ E n f s (Jit.refine k t) noRes

/-- **`forget_all(j)`**: `Jit.forgetAll`. -/
spec_theorem forget_all_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    (hc : XGC e f &forget_all#64) (hn : 6 ≤ n) :
    ⊢ XGSpec e Φ E n f s Jit.forgetAll noRes

/-- **`deopt_if(j, cc)`**: `Jit.deoptIf` (a guard branch, or `failed` after 64 of them). -/
spec_theorem deopt_if_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {cc : Option Nat}
    (hc : XGC e f &deopt_if#64) (hn : 30 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = ccW cc) (hcc : ∀ c, cc = some c → c < 16)
    (hl : s.buf.length + 128 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.deoptIf cc) noRes

/-- **`spill_locals(j)`**: `Jit.spillLocals` (`mov [rbx + 8l], R(l)` for the register locals). -/
spec_theorem spill_locals_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    (hc : XGC e f &spill_locals#64) (hn : 38 ≤ n)
    (hl : s.buf.length + 128 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s Jit.spillLocals noRes

/-- **`fill_locals(j)`**: `Jit.fillLocals` (`mov R(l), [rbx + 8l]` for the register locals). -/
spec_theorem fill_locals_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    (hc : XGC e f &fill_locals#64) (hn : 38 ≤ n)
    (hl : s.buf.length + 128 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s Jit.fillLocals noRes

/-- **`call_helper(j, h)`**: `Jit.callHelper` (`spill_locals`, then `call [&helpers[h]]`). -/
spec_theorem call_helper_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {h : Nat}
    (hc : XGC e f &call_helper#64) (hn : 44 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 h) (hh : h < 2 ^ 16)
    (hl : s.buf.length + 128 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.callHelper h) noRes

/-- **`load_local(j, rd, l)`**: `Jit.loadLocal` (`mov rd, R(l)` or a load from the frame). -/
spec_theorem load_local_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {rd l : Nat}
    (hc : XGC e f &load_local#64) (hn : 36 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 rd) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 l)
    (hrd : rd < 16) (hlo : l < 2 ^ 16)
    (hl : s.buf.length + 128 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.loadLocal rd l) noRes

/-- **`load_const(j, rd, v)`**: `Jit.loadConst` (`LI` of `constVal v`; `v` in `rdx`). -/
spec_theorem load_const_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {rd : Nat} {v : BitVec 64}
    (hc : XGC e f &load_const#64) (hn : 40 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 rd) (h2 : (f .GPR)[2]! = v) (hrd : rd < 16)
    (hl : s.buf.length + 128 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.loadConst rd v) noRes

/-- **`load_stack(j, rd, k)`**: `Jit.loadStack` (from the frame, or from the pending slot `k`:
its register, its local or its constant). -/
spec_theorem load_stack_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {rd : Nat} {k : Int}
    (hc : XGC e f &load_stack#64) (hn : 40 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 rd) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 k)
    (hrd : rd < 16) (hk0 : -2 ^ 27 ≤ k) (hk : k < 2 ^ 27)
    (hkv : s.virt = true → (s.pb : Int) ≤ k → k < e.fi.fc.maxStack)
    (hl : s.buf.length + 128 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.loadStack rd k) noRes

/-- **`store_stack(j, rs, k, type)`**: `Jit.storeStack` (with `virt`: `mov preg(k), rs`, and
slot `k` pending in it; else a store to the frame). -/
spec_theorem store_stack_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {rs : Nat} {k : Int} {t : Nat}
    (hc : XGC e f &store_stack#64) (hn : 40 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 rs) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 k)
    (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 t)
    (hrs : rs < 16) (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack) (ht : t < 256)
    (hl : s.buf.length + 128 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.storeStack rs k t) noRes

/-- **`materialize(j, k, kind, arg)`**: `Jit.materialize` (write the pending slot `k` of kind
`kind`, argument `arg` in `rcx`, to the frame). -/
spec_theorem materialize_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {k : Int} {kind : Nat} {a : BitVec 64}
    (hc : XGC e f &materialize#64) (hn : 44 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 k) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 kind)
    (h1 : (f .GPR)[1]! = a)
    (hk0 : 0 ≤ k) (hk : k < 2 ^ 27) (hkind : kind < 4)
    (ha : kind = Jit.P_LOCAL → a.toNat < e.fi.fc.nlocals)
    (hl : s.buf.length + 128 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.materialize k kind a) noRes

/-- **`flush_below(j, n)`**: `Jit.flushBelow` (materialize the pending slots below `d`). -/
spec_theorem flush_below_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {d : Int}
    (hc : XGC e f &flush_below#64) (hn : 50 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 d) (hd0 : 0 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 256 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.flushBelow d) noRes

/-- **`box_int(j, r)`**: `Jit.boxInt`. -/
spec_theorem box_int_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {r : Nat}
    (hc : XGC e f &box_int#64) (hn : 46 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 r) (hr : r < 16)
    (hl : s.buf.length + 128 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.boxInt r) noRes

/-- **`box_bool(j, r)`**: `Jit.boxBool`. -/
spec_theorem box_bool_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {r : Nat}
    (hc : XGC e f &box_bool#64) (hn : 44 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 r) (hr : r < 16)
    (hl : s.buf.length + 128 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.boxBool r) noRes

/-- **`jump_to_pc_if(j, cc, target_pc)`**: `Jit.jumpToPcIf` (a fixup, or a branch straight to
the loop head). -/
spec_theorem jump_to_pc_if_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {cc : Option Nat} {t : Nat}
    (hc : XGC e f &jump_to_pc_if#64) (hn : 32 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = ccW cc) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 t)
    (hcc : ∀ c, cc = some c → c < 16) (ht : t < e.fi.fc.len)
    (hl : s.buf.length + 128 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) :
    ⊢ XGSpec e Φ E n f s (Jit.jumpToPcIf cc t) noRes

/-- **`guard_int(j, r, k)`**: `Jit.guardInt`. -/
spec_theorem guard_int_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {r : Nat} {k : Int}
    (hc : XGC e f &guard_int#64) (hn : 44 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 r) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 k)
    (hr : r < 16) (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack)
    (hl : s.buf.length + 256 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.guardInt r k) noRes

/-- **`guard_bool(j, r, k)`**: `Jit.guardBool`. -/
spec_theorem guard_bool_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {r : Nat} {k : Int}
    (hc : XGC e f &guard_bool#64) (hn : 44 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 r) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 k)
    (hr : r < 16) (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack)
    (hl : s.buf.length + 256 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.guardBool r k) noRes

/-- **`guard_array(j, r, k)`**: `Jit.guardArray`. -/
spec_theorem guard_array_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {r : Nat} {k : Int}
    (hc : XGC e f &guard_array#64) (hn : 46 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 r) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 k)
    (hr : r < 16) (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack)
    (hl : s.buf.length + 512 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.guardArray r k) noRes

/-- **`check_facts(j, f)`**: `Jit.checkFacts` (the fact `fv` in `rsi`). -/
spec_theorem check_facts_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {fv : BitVec 64}
    (hc : XGC e f &check_facts#64) (hn : 50 ≤ n) (h6 : (f .GPR)[6]! = fv)
    (hl : s.buf.length + 8192 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.checkFacts fv) noRes

/-- **`load_double(j, x, k)`**: `Jit.loadDouble`. -/
spec_theorem load_double_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {x : Nat} {k : Int}
    (hc : XGC e f &load_double#64) (hn : 46 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 x) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 k)
    (hx : x < 16) (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack)
    (hl : s.buf.length + 512 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.loadDouble x k) noRes

/-- **`canon_nan(j, r)`**: `Jit.canonNan`. -/
spec_theorem canon_nan_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {r : Nat}
    (hc : XGC e f &canon_nan#64) (hn : 46 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 r) (hr : r < 16)
    (hl : s.buf.length + 256 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.canonNan r) noRes

/-- **`elem_addr(j)`** (not `GEN`, out of line): `Jit.elemAddr`. -/
spec_theorem elem_addr_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    (hc : XGC e f &elem_addr#64) (hn : 38 ≤ n)
    (hl : s.buf.length + 512 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s Jit.elemAddr noRes

end SafeJIT.X86.Sep
