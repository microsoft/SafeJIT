import SafeJIT.Holds
import SafeJIT.Jit.Intf.BinopGen
import SafeJIT.Jit.Intf.StrategyBin

/-! The interface of `SafeJIT.Jit.BinopTop`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option maxRecDepth 100000
variable [G : EngineGS]

theorem strategy_lt (i : JIn) (pc : Nat) : strategy i pc < 8 := by
  unfold strategy; simp only [S_NO_FEEDBACK, S_ARRAY, S_GENERIC, S_BOOL, S_INT, S_DOUBLE]
  repeat' split
  all_goals decide
theorem addiw_m2 {n : Nat} (h : n + 2 < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (n + 2) + 18446744073709551614#64)) =
      BitVec.ofNat 64 n := by
  have e : BitVec.ofNat 64 (n + 2) + 18446744073709551614#64 = BitVec.ofNat 64 n := by
    rw [show ∀ v : BitVec 64, v + 18446744073709551614#64 = v - 2#64 from fun v => by bv_decide,
      BitVec.ofNat_add, BitVec.add_sub_cancel]
  have e2 : BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e, e2, sext_ofNat (by omega)]
/-- `gen_binop(j, pc, op, d, branch_op, branch_target)` with `d = k + 2`: emit the code of a binary
operation `op` at `pc` (optionally fused with the conditional jump `branch`). -/
def GenBinopSpec : Prop := ∀ (x f : Nat → BitVec 64) (os : OS) (Φ : Byte → IP) (pm : Perm) (i : JIn) (s : JS)
  (pc op k tgt : Nat) (bop : Int) (br : Option (Nat × Nat)) (fp cp fbp : Addr) (dq dq1 dq2 : DFrac)
  (b : BitVec 8),
  x 0 = 0 → x 3 = gpAddr → (x 2).toNat % 16 = 0 → pm.r = true → (x 10).toNat % 8 = 0 → fp.toNat % 8 = 0 →
  x 11 = BitVec.ofNat 64 pc → x 12 = BitVec.ofNat 64 op → x 13 = BitVec.ofNat 64 (k + 2) →
  x 14 = BitVec.ofInt 64 bop → x 15 = BitVec.ofNat 64 tgt →
  i.fc.byte pc = op → 8 ≤ op → op ≤ 26 → fbAt i pc = b.toNat → BrRel br bop tgt → tgt < 2 ^ 31 →
  k + 1 < s.stype.length → i.fc.nlocals + k + 1 < 2 ^ 20 → i.fc.nlocals ≤ 65535 →
  s.buf.length + 58 < 2 ^ 28 → s.fix.length + 1 < 2 ^ 28 →
  ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
    □ ptsN (fp + 32#64) .discard rwPerm 8 cp -∗ □ ptsN (fp + 80#64) .discard rwPerm 8 fbp -∗
    □ bytesQ &rodata+0x1c78#64 .discard pm (tblB giTgt 11) -∗ □ bytesQ &rodata+0x1ca4#64 .discard pm (tblB gcTgt 7) -∗
    (cp + BitVec.ofNat 64 pc) ↦ₘ{dq1} ⟨rwPerm, BitVec.ofNat 8 op⟩ -∗ (fbp + BitVec.ofNat 64 pc) ↦ₘ{dq2} ⟨rwPerm, b⟩ -∗
    ptsN (x 10) dq rwPerm 8 fp -∗ slots (x 2 - BitVec.ofNat 64 (8 * 58)) 58 -∗ osIs os -∗
    stdStreams os -∗ errno -∗ allocInv -∗ jCore (x 10) s -∗ jFix (x 10) s.fix -∗
    ((cp + BitVec.ofNat 64 pc) ↦ₘ{dq1} ⟨rwPerm, BitVec.ofNat 8 op⟩ -∗ (fbp + BitVec.ofNat 64 pc) ↦ₘ{dq2} ⟨rwPerm, b⟩ -∗
      ptsN (x 10) dq rwPerm 8 fp -∗ jKf x f os 58 (exec (genBinop pc op ((k + 2 : Nat) : Int) br) i s).2 Φ) -∗
    WP (AExpr.run ⟨&gen_binop#64, x, f⟩) {{ Φ }}
spec_theorem gen_binop_bin : GenBinopSpec

end SafeJIT.Jit
