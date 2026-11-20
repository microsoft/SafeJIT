import SafeJITX86.SpecParam
import SafeJITX86.Jit.Intf.XJState
import SafeJITX86.Jit.Intf.Emitter

/-! The interface of the code-buffer-only emitter helpers of `src/x86_64/jit.c` that `jit_compile`
calls: `branch_fwd`, `CALL_M.constprop.0`, `LI`, `tag_of`, `set_bool`, `box_int.constprop.0` and
`canon_nan.constprop.0`. Each appends to the code buffer (`xjBuf`) exactly the bytes its model in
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

/-- The bytes of `setBool cc`: `setcc al; movzx eax, al; or rax, r15`. -/
def setBoolB (cc : Nat) : List (BitVec 8) :=
  emitB 0 0 (0x0f90 ||| cc) 0 false RAX 0 ++ emitB 0 0 0x0fb6 RAX false RAX 0 ++
    emitB 0 1 (ALU_OR <<< 3 ||| 1) R_FALSE false RAX 0

theorem jexec_setBool (cc : Nat) (i : JIn) (s : JS) :
    jexec (setBool cc) i s = ((), { s with buf := s.buf ++ setBoolB cc }) := by
  simp [setBool, setBoolB, SETCC, MOVZX8, boxBool, ALU, jexec_bind, jexec_emit]

/-- The bytes of `boxInt r`: `mov r32, r32; or r, r14`. -/
def boxIntB (r : Nat) : List (BitVec 8) :=
  emitB 0 0 0x89 r false r 0 ++ emitB 0 1 (ALU_OR <<< 3 ||| 1) R_INTBOX false r 0

theorem jexec_boxInt (r : Nat) (i : JIn) (s : JS) :
    jexec (boxInt r) i s = ((), { s with buf := s.buf ++ boxIntB r }) := by
  simp [boxInt, boxIntB, MOV32, ALU, jexec_bind, jexec_emit]

/-- The bytes of `callHelper`'s `CALL_M base off`: `call [base + off]`. -/
abbrev callMB (base : Nat) (off : Int) : List (BitVec 8) := emitB 0 0 0xff 2 true base off

theorem jexec_CALL_M (base : Nat) (off : Int) (i : JIn) (s : JS) :
    jexec (CALL_M base off) i s = ((), { s with buf := s.buf ++ callMB base off }) :=
  jexec_emit ..

/-- The bytes of `canonNan r`: `cmp r, r14; jb +n; LI r CANON_NAN` (the `jb` skips the `LI`). -/
def canonNanB (r : Nat) : List (BitVec 8) :=
  emitB 0 1 (ALU_CMP <<< 3 ||| 1) R_INTBOX false r 0 ++ [0x0f, BitVec.ofNat 8 (0x80 ||| CC_B)] ++
    le32 (BitVec.ofNat 32 (liB r CANON_NAN.toInt).length) ++ liB r CANON_NAN.toInt

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `branch_fwd(j, cc)` (`0x40ba50`): append `jmp rel32` (`cc = -1`, `CC_ALWAYS`) or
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

/-- `CALL_M.constprop.0(j, off)` (`0x40bc60`), `CALL_M(j, R_HELPERS, off)` for a disp8 `off`:
append `call [r13 + off]`. -/
spec_theorem call_m_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {pm : Perm} {j : Addr} {bs : List Byte} {off : Int}
    (hcfg : Cfg f) (hrip : f .RIP = &CALL_M#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 200 ≤ (f .GPR)[4]!.toNat)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 off)
    (ho1 : -128 ≤ off) (ho2 : off < 128) (hl : bs.length + 16 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 192) 24 -∗ xjOs os -∗ xjBuf j bs -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - 192) 24 ∗ xjOs os ∗ xjBuf j (bs ++ Jit.callMB Jit.R_HELPERS off))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `LI(j, d, v)` (`0x40c2d0`): append a load of the 64-bit constant `v` into `d`. -/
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

/-- `tag_of(j, r)` (`0x40c8c0`): append `mov r11, r; shr r11, 48`. -/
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

/-- `set_bool(j, cc)` (`0x40c770`): append `setcc al; movzx eax, al; or rax, r15`. -/
spec_theorem set_bool_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {pm : Perm} {j : Addr} {bs : List Byte} {cc : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &set_bool#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 296 ≤ (f .GPR)[4]!.toNat)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 cc)
    (hcc : cc < 16) (hl : bs.length + 32 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 288) 36 -∗ xjOs os -∗ xjBuf j bs -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - 288) 36 ∗ xjOs os ∗ xjBuf j (bs ++ Jit.setBoolB cc))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `box_int.constprop.0(j)` (`0x40d700`), `box_int(j, RAX)`: append `mov eax, eax; or rax, r14`. -/
spec_theorem box_int_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {pm : Perm} {j : Addr} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &box_int#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 184 ≤ (f .GPR)[4]!.toNat)
    (h7 : (f .GPR)[7]! = j) (hl : bs.length + 16 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 176) 22 -∗ xjOs os -∗ xjBuf j bs -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - 176) 22 ∗ xjOs os ∗ xjBuf j (bs ++ Jit.boxIntB Jit.RAX))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `canon_nan.constprop.0(j)` (`0x40c5f0`), `canon_nan(j, RAX)`: append
`cmp rax, r14; jb over; LI rax CANON_NAN` (`Jit.canonNan`, with `patch_here` resolved). -/
spec_theorem canon_nan_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {pm : Perm} {j : Addr} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &canon_nan#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 344 ≤ (f .GPR)[4]!.toNat)
    (h7 : (f .GPR)[7]! = j) (hl : bs.length + 64 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 336) 42 -∗ xjOs os -∗ xjBuf j bs -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - 336) 42 ∗ xjOs os ∗ xjBuf j (bs ++ Jit.canonNanB Jit.RAX))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end heap

end SafeJIT.X86.Sep
