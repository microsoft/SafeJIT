/-
What exec guarantees about the registers `cycle` depends on.  `InitRegs`
lets the power-on file and every `undefined` value be arbitrary; `RegRun` is
reduced to `regRunO`, a function of an oracle and the power-on file, and the
facts in `ExecPost` are then checked by kernel evaluation for symbolic
oracle and file (the exec program never branches on either).
-/
import SafeJIT.X86.InitRegs
import SafeJIT.X86.Exec

namespace SafeJIT.X86

open Sail Sail.ArchSem
open LeanX86

/-- `RegRun` with choices answered from an oracle. -/
def regRunO {X : Type} : Orc → SailM X → Regs → Option (X × Regs)
  | _, .pure x, f => some (x, f)
  | _, .impure (.inl (.error _)) _, _ => none
  | orc, .impure (.inr n) k, f =>
    if h : (show Nat from n) = 0 then none
    else regRunO orc.tail (k ⟨(orc 0 ((show Nat from n) - 1)).val, by
      have := (orc 0 ((show Nat from n) - 1)).isLt; simp only at h this ⊢; omega⟩) f
  | orc, .impure (.inl (.ok o)) k, f =>
    match o, k with
    | .regRead r _, k => regRunO orc (k (f r)) f
    | .regWrite r _ v, k => regRunO orc (k ()) (f.set r v)
    | .printMessage _, k => regRunO orc (k ()) f
    | _, _ => none

theorem regRunO_of_regRun {X : Type} {m : SailM X} {f : Regs} {x : X} {f' : Regs}
    (h : RegRun m f x f') : ∃ orc, regRunO orc m f = some (x, f') := by
  induction h with
  | pure x f => exact ⟨default, rfl⟩
  | regRead r a k f x f' _ ih => obtain ⟨orc, h⟩ := ih; exact ⟨orc, by simpa [regRunO] using h⟩
  | regWrite r a v k f x f' _ ih => obtain ⟨orc, h⟩ := ih; exact ⟨orc, by simpa [regRunO] using h⟩
  | choose m k v f x f' _ ih =>
    obtain ⟨orc, h⟩ := ih
    exact ⟨Orc.cons v orc, by simpa [regRunO, Orc.cons_zero, Orc.cons_tail] using h⟩
  | message s k f x f' _ ih => obtain ⟨orc, h⟩ := ih; exact ⟨orc, by simpa [regRunO] using h⟩

/-- The registers exec leaves determined that a `cycle` at `_start` reads
(found by tracing `cycle` over `execProg`'s file), and those `regWriteOk`
and later instructions need. -/
structure ExecPost (entry sp : BitVec 64) (f : Regs) : Prop where
  system_mode : f .system_mode = false
  system_state : f .system_state = .SysRunning
  fault_pending : f .fault_pending = false
  exception_depth : f .exception_depth = 0
  CR0 : f .CR0 = cr0User
  CR4 : f .CR4 = cr4User
  EFER : f .EFER = eferUser
  cur_mode : f .cur_mode = .LongMode
  cur_cpl : f .cur_cpl = 3
  SegReg : f .SegReg = #v[0#16, 0x33#16, 0x2b#16, 0#16, 0#16, 0#16]
  SegCache : f .SegCache = #v[nullSeg, userCS, userDS, nullSeg, nullSeg, nullSeg]
  CF : f .CF = 0#1
  PF : f .PF = 0#1
  AF : f .AF = 0#1
  ZF : f .ZF = 0#1
  SF : f .SF = 0#1
  OF : f .OF = 0#1
  DF : f .DF = 0#1
  IF_flag : f .IF_flag = 1#1
  TF : f .TF = 0#1
  IOPL : f .IOPL = 0#2
  NT : f .NT = 0#1
  RF : f .RF = 0#1
  AC_flag : f .AC_flag = 0#1
  ID : f .ID = 0#1
  VIF : f .VIF = 0#1
  VIP : f .VIP = 0#1
  MXCSR : f .MXCSR = 0x00001F80#32
  x87_cw : f .x87_cw = 0x037F#16
  x87_sw : f .x87_sw = 0x0000#16
  ZMM : f .ZMM = Vector.replicate 32 0#512
  ss_shadow : f .ss_shadow = 0
  sti_shadow : f .sti_shadow = 0
  DR0 : f .DR0 = 0#64
  DR1 : f .DR1 = 0#64
  DR2 : f .DR2 = 0#64
  DR3 : f .DR3 = 0#64
  DR7 : f .DR7 = 0x0000000000000400#64
  in_vmx_non_root : f .in_vmx_non_root = false
  vmx_mtf_pending : f .vmx_mtf_pending = false
  ept_active : f .ept_active = false
  in_smm : f .in_smm = false
  GPR : f .GPR = (Vector.replicate 16 0#64).set 4 sp
  RIP : f .RIP = entry

/-- All of `ExecPost` as one tuple, so the kernel evaluates exec only once. -/
def execPostTuple (f : Regs) :=
  (f .system_mode, f .system_state, f .fault_pending, f .exception_depth, f .CR0, f .CR4, f .EFER, f .cur_mode, f .cur_cpl, f .SegReg, f .SegCache, f .CF, f .PF, f .AF, f .ZF, f .SF, f .OF, f .DF, f .IF_flag, f .TF, f .IOPL, f .NT, f .RF, f .AC_flag, f .ID, f .VIF, f .VIP, f .MXCSR, f .x87_cw, f .x87_sw, f .ZMM, f .ss_shadow, f .sti_shadow, f .DR0, f .DR1, f .DR2, f .DR3, f .DR7, f .in_vmx_non_root, f .vmx_mtf_pending, f .ept_active, f .in_smm, f .GPR, f .RIP)

set_option maxRecDepth 200000 in
theorem execPost_eval (entry sp : BitVec 64) (orc : Orc) (g : Regs) :
    (regRunO orc (execProg entry sp) g).map (fun p => execPostTuple p.2) =
      some (false, .SysRunning, false, 0, cr0User, cr4User, eferUser, .LongMode, 3, #v[0#16, 0x33#16, 0x2b#16, 0#16, 0#16, 0#16], #v[nullSeg, userCS, userDS, nullSeg, nullSeg, nullSeg], 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 1#1, 0#1, 0#2, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0x00001F80#32, 0x037F#16, 0x0000#16, Vector.replicate 32 0#512, 0, 0, 0#64, 0#64, 0#64, 0#64, 0x0000000000000400#64, false, false, false, false, (Vector.replicate 16 0#64).set 4 sp, entry) := by
  with_unfolding_all rfl

theorem execPost_of_initRegs {entry sp : BitVec 64} {f : Regs} (h : InitRegs entry sp f) :
    ExecPost entry sp f := by
  obtain ⟨g, hr⟩ := h
  obtain ⟨orc, ho⟩ := regRunO_of_regRun hr
  have := execPost_eval entry sp orc g
  simp only [ho, Option.map_some, Option.some.injEq, execPostTuple, Prod.mk.injEq] at this
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43⟩ := this
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43⟩

end SafeJIT.X86
