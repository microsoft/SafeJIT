import SafeJIT.Holds
import SafeJIT.RV.Jit.Intf.LiBin

/-! The interface of `SafeJIT.Jit.LdxBin`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! Binary specs of the `LDX`/`SDX` emitters: loads and stores with arbitrary 32-bit offsets. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem add_word (base : Nat) (hb : base < 32) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 base) <<< 20#5) ||| 1019827#64))) =
      encR 0 base T6 0 T6 51 := by
  unfold encR
  rw [ofNat32_of_lt hb, show T6 = 31 from rfl]
  have : BitVec.ofNat 64 base < 32#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 base = B at *
  bv_decide
theorem ld0_word (rd : Nat) (hrd : rd < 32) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (1028099#64 ||| BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 rd) <<< 7#5)))) =
      encI 0 T6 3 rd 3 := by
  unfold encI
  rw [ofNat32_of_lt hrd, show T6 = 31 from rfl]
  have : BitVec.ofNat 64 rd < 32#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 rd = R at *
  bv_decide
variable [G : EngineGS]

theorem ldx_open (a : Addr) : slots (a - BitVec.ofNat 64 (8 * 40)) 40 ⊣⊢
    slots (a - BitVec.ofNat 64 (8 * 40)) 16 ∗ slots (a - 192) 24 :=
  slots_split 16 24 (by bv_omega)
theorem ldx_close (a : Addr) {w0 w1 w2 w3 : BitVec 64} :
    slots (a - BitVec.ofNat 64 (8 * 40)) 36 ∗ ptsN (a - 32) (.own 1) rwPerm 8 w0 ∗
      ptsN (a - 32 + 8) (.own 1) rwPerm 8 w1 ∗ ptsN (a - 32 + 8 + 8) (.own 1) rwPerm 8 w2 ∗
      ptsN (a - 32 + 8 + 8 + 8) (.own 1) rwPerm 8 w3 ⊢
    slots (a - BitVec.ofNat 64 (8 * 40)) 16 ∗ slots (a - 192) 24 := by
  refine .trans ?_ (ldx_open a).1
  iintro ⟨Hs, F0, F1, F2, F3⟩
  iapply (slots_split (b := a - 32) 36 4 (by bv_omega)).2
  iframe Hs
  iapply slots_succ.2; isplitl [F0]; · iexists _; iexact F0
  iapply slots_succ.2; isplitl [F1]; · iexists _; iexact F1
  iapply slots_succ.2; isplitl [F2]; · iexists _; iexact F2
  iapply slots_succ.2; isplitl [F3]; · iexists _; iexact F3
  simp only [slots]; iempintro
def LDXSpec : Prop := ∀ (x f : Nat → BitVec 64) (os : OS) (Φ : Byte → IP) (pm : Perm) (ws : List W)
  (rd base : Nat) (off : Int), x 0 = 0 → x 3 = gpAddr → (x 2).toNat % 16 = 0 → pm.r = true → (x 10).toNat % 8 = 0 →
  rd < 32 → base < 32 → x 11 = BitVec.ofNat 64 rd → x 12 = BitVec.ofNat 64 base → x 13 = BitVec.ofInt 64 off →
  -2 ^ 31 ≤ off → off < 2 ^ 31 → ws.length + 7 < 2 ^ 28 →
  ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - BitVec.ofNat 64 (8 * 40)) 40 -∗ osIs os -∗
    stdStreams os -∗ errno -∗ allocInv -∗ jBuf (x 10) ws -∗
    emK x f os 40 7 ws (LDX rd base off) Φ -∗ WP (AExpr.run ⟨&LDX#64, x, f⟩) {{ Φ }}
spec_theorem ldx_bin : LDXSpec

def SDXSpec : Prop := ∀ (x f : Nat → BitVec 64) (os : OS) (Φ : Byte → IP) (pm : Perm) (ws : List W)
  (rd base : Nat) (off : Int), x 0 = 0 → x 3 = gpAddr → (x 2).toNat % 16 = 0 → pm.r = true → (x 10).toNat % 8 = 0 →
  rd < 32 → base < 32 → x 11 = BitVec.ofNat 64 rd → x 12 = BitVec.ofNat 64 base → x 13 = BitVec.ofInt 64 off →
  -2 ^ 31 ≤ off → off < 2 ^ 31 → ws.length + 7 < 2 ^ 28 →
  ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - BitVec.ofNat 64 (8 * 40)) 40 -∗ osIs os -∗
    stdStreams os -∗ errno -∗ allocInv -∗ jBuf (x 10) ws -∗
    emK x f os 40 7 ws (SDX rd base off) Φ -∗ WP (AExpr.run ⟨&SDX#64, x, f⟩) {{ Φ }}
spec_theorem sdx_bin : SDXSpec

end SafeJIT.Jit
