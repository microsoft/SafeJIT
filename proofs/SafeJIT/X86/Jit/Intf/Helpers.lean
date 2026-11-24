import SafeJIT.X86.SpecParam
import SafeJIT.X86.Jit.Intf.XJState
import SafeJIT.X86.Jit.Intf.Emitter

/-! The interface of the non-`GEN` helpers of `src/x86_64/jit.c` that the code generators call
(besides `emit`, `Intf/Emitter`, and `note_jump`, `Intf/XGenLeaf`): `branch_fwd`, `LI`,
`tag_of` and `strategy.isra.0`. These are raw (`retK`) specifications on the code buffer only
(`xjBuf`); `Jit/XGenBuf` lifts them to the generators' calling convention (`XGSpec`). The
buffer-only helpers each append to the code buffer (`xjBuf`) exactly the bytes its model in
`SafeJIT.X86.Jit` appends (the `jexec_*` lemmas give the bytes in closed form). -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

/-- The bytes of `branchFwd cc`: `jmp rel32` or `jcc rel32`, with a zero `rel32`. -/
def branchFwdB (cc : Option Nat) : List (BitVec 8) :=
  (match cc with
   | none => [0xe9]
   | some c => [0x0f, BitVec.ofNat 8 (0x80 ||| c)]) ++ le32 0

theorem jexec_map_get {α} (g : JS → α) (i : JIn) (s : JS) :
    jexec (g <$> (get : JM JS)) i s = (g s, s) := rfl

theorem jexec_branchFwdB (cc : Option Nat) (i : JIn) (s : JS) :
    jexec (branchFwd cc) i s = ((s.buf ++ branchFwdB cc).length - 4,
      { s with buf := s.buf ++ branchFwdB cc }) := by
  cases cc <;> simp [branchFwd, branchFwdB, jexec_bind, len, le32, jexec_map_get]

/-- The bytes of `LI d v`. -/
def liB (d : Nat) (v : Int) : List (BitVec 8) :=
  if 0 ≤ v ∧ v ≤ 0xffffffff then
    (if d ≥ 8 then [0x41] else []) ++ [BitVec.ofNat 8 (0xb8 ||| d % 8)] ++ le32 (BitVec.ofInt 32 v)
  else if -2 ^ 31 ≤ v ∧ v < 2 ^ 31 then
    emitB 0 1 0xc7 0 false d 0 ++ le32 (BitVec.ofInt 32 v)
  else
    [BitVec.ofNat 8 (0x48 ||| d / 8 % 2), BitVec.ofNat 8 (0xb8 ||| d % 8)] ++
      le32 ((BitVec.ofInt 64 v).extractLsb' 0 32) ++ le32 ((BitVec.ofInt 64 v).extractLsb' 32 32)

theorem jexec_LI (d : Nat) (v : Int) (i : JIn) (s : JS) :
    jexec (LI d v) i s = ((), { s with buf := s.buf ++ liB d v }) := by
  unfold LI liB
  by_cases h1 : 0 ≤ v ∧ v ≤ 0xffffffff
  · by_cases h2 : d ≥ 8 <;> simp [h1, h2, jexec_bind]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : -2 ^ 31 ≤ v ∧ v < 2 ^ 31
    · rw [if_pos h2, if_pos h2]; simp [jexec_bind, jexec_emit]
    · rw [if_neg h2, if_neg h2]; simp [jexec_bind, put64]

/-- The bytes of `tagOf r`: `mov r11, r; shr r11, 48`. -/
def tagOfB (r : Nat) : List (BitVec 8) :=
  emitB 0 1 0x89 r false T0 0 ++ emitB 0 1 0xc1 SH_SHR false T0 0 ++ [BitVec.ofNat 8 48]

theorem jexec_tagOf (r : Nat) (i : JIn) (s : JS) :
    jexec (tagOf r) i s = ((), { s with buf := s.buf ++ tagOfB r }) := by
  simp [tagOf, tagOfB, MOV, SHIFTI, jexec_bind, jexec_emit]

/-- The bytes of `boxBool r`: `movabs r11, V_FALSE; or r, r11`. -/
def boxBoolB (r : Nat) : List (BitVec 8) :=
  liB T0 V_FALSE.toInt ++ emitB 0 1 (ALU_OR <<< 3 ||| 1) T0 false r 0

theorem jexec_boxBool (r : Nat) (i : JIn) (s : JS) :
    jexec (boxBool r) i s = ((), { s with buf := s.buf ++ boxBoolB r }) := by
  simp [boxBool, boxBoolB, ALU, jexec_bind, jexec_emit, jexec_LI]

/-- The bytes of `setBool cc`: `setcc al; movzx eax, al; movabs r11, V_FALSE; or rax, r11`. -/
def setBoolB (cc : Nat) : List (BitVec 8) :=
  emitB 0 0 (0x0f90 ||| cc) 0 false RAX 0 ++ emitB 0 0 0x0fb6 RAX false RAX 0 ++ boxBoolB RAX

theorem jexec_setBool (cc : Nat) (i : JIn) (s : JS) :
    jexec (setBool cc) i s = ((), { s with buf := s.buf ++ setBoolB cc }) := by
  simp [setBool, setBoolB, SETCC, MOVZX8, jexec_boxBool, jexec_bind, jexec_emit]

/-- The bytes of `boxInt r`: `mov r32, r32; movabs r11, INT_BOX; or r, r11`. -/
def boxIntB (r : Nat) : List (BitVec 8) :=
  emitB 0 0 0x89 r false r 0 ++ liB T0 INT_BOX.toInt ++ emitB 0 1 (ALU_OR <<< 3 ||| 1) T0 false r 0

theorem jexec_boxInt (r : Nat) (i : JIn) (s : JS) :
    jexec (boxInt r) i s = ((), { s with buf := s.buf ++ boxIntB r }) := by
  simp [boxInt, boxIntB, MOV32, ALU, jexec_bind, jexec_emit, jexec_LI]

/-- The bytes of `emitAbs w opc reg addr` (`emit_abs`, inlined into its callers):
`[REX] opc ModRM(00, reg, 100) SIB(0x25) disp32`. -/
def emitAbsB (w opc reg : Nat) (addr : BitVec 64) : List (BitVec 8) :=
  (if rexOf w reg 0 ≠ 0x40 then [BitVec.ofNat 8 (rexOf w reg 0)] else []) ++
    [BitVec.ofNat 8 opc, BitVec.ofNat 8 ((reg % 8) <<< 3 ||| RSP), 0x25] ++ le32 (addr.setWidth 32)

theorem jexec_emitAbsB (w opc reg : Nat) (addr : BitVec 64) (i : JIn) (s : JS) :
    jexec (emitAbs w opc reg addr) i s = ((), { s with buf := s.buf ++ emitAbsB w opc reg addr }) := by
  unfold emitAbs emitAbsB
  by_cases h : rexOf w reg 0 ≠ 0x40 <;> simp [h, jexec_bind, le32, put32]

/-- The bytes of `callHelper`'s `CALL_ABS addr`: `call [addr]`. -/
abbrev callAbsB (addr : BitVec 64) : List (BitVec 8) := emitAbsB 0 0xff 2 addr

theorem jexec_CALL_ABS (addr : BitVec 64) (i : JIn) (s : JS) :
    jexec (CALL_ABS addr) i s = ((), { s with buf := s.buf ++ callAbsB addr }) :=
  jexec_emitAbsB ..

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `branch_fwd(j, cc)` (`0x40c020`): append `jmp rel32` (`cc = -1`, `CC_ALWAYS`) or
`jcc rel32` with a zero `rel32` (`Jit.branchFwd`); returns the offset of the `rel32` field. -/
spec_theorem branch_fwd_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {pm : Perm} {j : Addr} {bs : List Byte} {cc : Option Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &branch_fwd#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 200 ≤ (f .GPR)[4]!.toNat)
    (h7 : (f .GPR)[7]! = j)
    (h6 : (f .GPR)[6]!.setWidth 32 = match cc with | none => 0xffffffff#32 | some c => BitVec.ofNat 32 c)
    (hcc : ∀ c, cc = some c → c < 16) (hl : bs.length + 16 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 192) 24 -∗ xjOs os -∗ xjBuf j bs -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        ⌜(f' .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 ((bs ++ Jit.branchFwdB cc).length - 4)⌝ ∗
        slots ((f .GPR)[4]! - 192) 24 ∗ xjOs os ∗ xjBuf j (bs ++ Jit.branchFwdB cc))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `LI(j, d, v)` (`0x40c7b0`): append a load of the 64-bit constant `v` into `d`. -/
spec_theorem li_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {pm : Perm} {j : Addr} {bs : List Byte} {d : Nat} {v : Int}
    (hcfg : Cfg f) (hrip : f .RIP = &LI#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 312 ≤ (f .GPR)[4]!.toNat)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 d)
    (h2 : (f .GPR)[2]! = BitVec.ofInt 64 v)
    (hd : d < 16) (hv1 : -2 ^ 63 ≤ v) (hv2 : v < 2 ^ 63) (hl : bs.length + 16 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 304) 38 -∗ xjOs os -∗ xjBuf j bs -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - 304) 38 ∗ xjOs os ∗ xjBuf j (bs ++ Jit.liB d v))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `tag_of(j, r)` (`0x40d170`): append `mov r11, r; shr r11, 48`. -/
spec_theorem tag_of_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {pm : Perm} {j : Addr} {bs : List Byte} {r : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &tag_of#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 280 ≤ (f .GPR)[4]!.toNat)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 r)
    (hr : r < 16) (hl : bs.length + 32 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 272) 34 -∗ xjOs os -∗ xjBuf j bs -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - 272) 34 ∗ xjOs os ∗ xjBuf j (bs ++ Jit.tagOfB r))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `strategy.isra.0(code, feedback, pc)` (`0x40bc30`), `strategy(fn, pc)` with `fn->code` and
`fn->feedback` passed directly: the code-generation strategy of the instruction at `pc`
(`Jit.strategy`). A leaf; it writes only `rax`, `rcx`, `rdx` and `rdi`. -/
spec_theorem strategy_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} {dqc dqf : DFrac} {i : Jit.JIn} {pc : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &strategy#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 8 ≤ (f .GPR)[4]!.toNat)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 pc)
    (hpc : pc < i.fc.code.length) (hpf : pc < i.fb.length) (hpc' : pc < 2 ^ 31) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ bytesQ (f .GPR)[7]! dqc rwPerm i.fc.code -∗ bytesQ (f .GPR)[6]! dqf rwPerm i.fb -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        ⌜(f' .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (Jit.strategy i pc) ∧
          ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 4 → k ≠ 7 → (f' .GPR)[k]! = (f .GPR)[k]!⌝ ∗
        bytesQ (f .GPR)[7]! dqc rwPerm i.fc.code ∗ bytesQ (f .GPR)[6]! dqf rwPerm i.fb)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
