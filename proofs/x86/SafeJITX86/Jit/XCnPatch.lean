/-
`canon_nan.constprop.0` (`0x40c5f0`, `src/x86_64/jit.c`): the loop patching the `rel32` of the
`jb` (`0x40c693`).
-/
import SafeJITX86.Jit.XCnLoop
import SafeJITX86.Jit.XLiLoopA
import SafeJITX86.Sep.CompPopBuf

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- Byte `i` of the patched `rel32` (`= 10`, the length of `LI rax, CANON_NAN`). -/
def xcnY (i : Nat) : Byte := (10#32 >>> (8 * i)).setWidth 8

theorem xcn_byte (i : Nat) (hi : i < 4) :
    ((10#32 >>> BitVec.ofNat 8 (8 * i)).setWidth 64).setWidth 8 = xcnY i := by
  have : ∀ i : Fin 4, ((10#32 >>> BitVec.ofNat 8 (8 * i.val)).setWidth 64).setWidth 8 = xcnY i.val := by
    decide
  exact this ⟨i, hi⟩

theorem xcn_le32 : Jit.le32 10#32 = [xcnY 0, xcnY 1, xcnY 2, xcnY 3] := by decide

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable {E : CoPset} {Φ : Byte → IP}

theorem xcn_b1 (y : Byte) : bytesOf 1 y = [y] := by
  have := xp_byte [] y; simp only [List.nil_append] at this; exact this.symm


set_option maxHeartbeats 8000000 in
/-- One iteration of the patch loop: store byte `i` of `10` at `buf[|A|]`. -/
theorem xcn_pi {f : Regs} {j b : Addr} {cap : Nat} {bs A C : List Byte} {x : Byte} {i : Nat}
    (hbs : bs = A ++ [x] ++ C) (hi : i < 4) (hcfg : Cfg f) (hrip : f .RIP = 0x40c693#64) (h3 : (f .GPR)[3]! = j)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 (8 * i)) (h0 : (f .GPR)[0]! = BitVec.ofNat 64 A.length)
    (h6 : (f .GPR)[6]!.setWidth 32 = 10#32) (hA : A.length + 1 + C.length < 2 ^ 31) :
    ⊢ codeAt 0x40c5f0#64 xcnCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap bs -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = (if i = 3 then 0x40c6ad#64 else 0x40c693#64) ∧
          (f' .GPR)[5]! = BitVec.ofNat 64 (8 * (i + 1)) ∧ (f' .GPR)[0]! = BitVec.ofNat 64 (A.length + 1) ∧
          (f' .GPR)[6]!.setWidth 32 = 10#32 ∧ ∀ k ∈ [3, 4, 12, 13, 14, 15], (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap (A ++ [xcnY i] ++ C) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst hbs
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hpb Bc K
  ihave ⟨%⟨ha1, ha2⟩, Hb, Kb⟩ := xpp_gbuf_range (p := b) A.length 1 (by simp) (by omega) $$ Bc
  rw [show ((A ++ [x] ++ C).drop A.length).take 1 = bytesOf 1 x by simp [xcn_b1]]
  rw [ptsN_eq_bytes 8 (j + 8#64) b]
  have hx5 : gpr32 f 5 = BitVec.ofNat 32 (8 * i) := by
    simp only [gpr32, hG, h5]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [hx5] at hgpr
  xstep Hc with Hpb (v := b)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h3])
  all_goals try mside
  have hx6 : gpr32 f 6 = 10#32 := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h6
  xstep Hc
  rw [hx6] at hgpr
  have hx5' : gpr32 f 5 = BitVec.ofNat 32 (8 * i) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h5]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [hx5'] at hgpr
  have hx7 : gpr32 f 7 = 10#32 := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_decide
  xstep Hc
  rw [hx7, xli_n32 i hi] at hgpr
  clear hpost4
  xstep Hc with Hb writes (bytesOf 1 (xcnY i))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h0])
  all_goals try (exact xcn_byte i hi)
  all_goals try pside
  all_goals try (rw [xcn_byte i hi]; pside)
  xstep Hc
  have hx5'' : gpr32 f 5 = BitVec.ofNat 32 (8 * (i + 1)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  xstep Hc
  rw [hx5''] at hzf
  xstep Hc
  have hr' : f .RIP = if i = 3 then 0x40c6ad#64 else 0x40c693#64 := by
    rw [hrip]
    have : ∀ i : Fin 4, (if BitVec.ofBool (BitVec.ofNat 32 (8 * (i.val + 1)) - 32#32 == 0) = 0#1 then
        0x40c693#64 else 0x40c6ad#64) = (if i.val = 3 then 0x40c6ad#64 else 0x40c693#64) := by decide
    exact this ⟨i, hi⟩
  ihave Bc := Kb $$ %(bytesOf 1 (xcnY i)) %(by simp [xcn_b1]) Hb
  iapply K $$ %f %⟨hcfg, hr', ?_, ?_, ?_, ?_⟩ Hpb [Bc]
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h0]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
  · intro k hk
    rw [hgpr]
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  · rw [show A ++ [xcnY i] ++ C = (A ++ [x] ++ C).take A.length ++ bytesOf 1 (xcnY i) ++
      (A ++ [x] ++ C).drop (A.length + 1) by simp [xcn_b1]]
    iexact Bc

/-- The whole patch loop: overwrite the four zero bytes after `P` with `le32 10`. -/
theorem xcn_patch {f : Regs} {j b : Addr} {cap : Nat} {P T : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c693#64) (h3 : (f .GPR)[3]! = j)
    (h5 : (f .GPR)[5]! = 0#64) (h0 : (f .GPR)[0]! = BitVec.ofNat 64 P.length)
    (h6 : (f .GPR)[6]!.setWidth 32 = 10#32) (hA : P.length + 4 + T.length < 2 ^ 31) :
    ⊢ codeAt 0x40c5f0#64 xcnCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      gbuf b cap (P ++ [0#8, 0#8, 0#8, 0#8] ++ T) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40c6ad#64 ∧ ∀ k ∈ [3, 4, 12, 13, 14, 15], (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap (P ++ Jit.le32 10#32 ++ T) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hpb Bc K
  iapply (xcn_pi (i := 0) (A := P) (x := 0#8) (C := [0#8, 0#8, 0#8] ++ T) (by simp) (by decide) hcfg hrip h3
    (by rw [h5]; try rfl) h0 h6 (by simp; omega)) $$ Hc Hpb Bc
  iintro %f1 %⟨hc1, hr1, h51, h01, h61, hk1⟩ Hpb Bc
  have h31 : (f1 .GPR)[3]! = j := by rw [hk1 3 (by simp), h3]
  iapply (xcn_pi (i := 1) (A := P ++ [xcnY 0]) (x := 0#8) (C := [0#8, 0#8] ++ T) (by simp) (by decide) hc1
    (by simpa using hr1) h31 h51 (by simpa using h01) h61 (by simp; omega)) $$ Hc Hpb Bc
  iintro %f2 %⟨hc2, hr2, h52, h02, h62, hk2⟩ Hpb Bc
  have h32 : (f2 .GPR)[3]! = j := by rw [hk2 3 (by simp), h31]
  iapply (xcn_pi (i := 2) (A := P ++ [xcnY 0] ++ [xcnY 1]) (x := 0#8) (C := [0#8] ++ T) (by simp) (by decide) hc2
    (by simpa using hr2) h32 h52 (by simpa [Nat.add_assoc] using h02) h62 (by simp; omega)) $$ Hc Hpb Bc
  iintro %f3 %⟨hc3, hr3, h53, h03, h63, hk3⟩ Hpb Bc
  have h33 : (f3 .GPR)[3]! = j := by rw [hk3 3 (by simp), h32]
  iapply (xcn_pi (i := 3) (A := P ++ [xcnY 0] ++ [xcnY 1] ++ [xcnY 2]) (x := 0#8) (C := T) (by simp) (by decide) hc3
    (by simpa using hr3) h33 h53 (by simpa [Nat.add_assoc] using h03) h63 (by simp; omega)) $$ Hc Hpb Bc
  iintro %f4 %⟨hc4, hr4, -, -, -, hk4⟩ Hpb Bc
  iapply K $$ %f4 %⟨hc4, by simpa using hr4, ?_⟩ Hpb [Bc]
  · intro k hk; rw [hk4 k hk, hk3 k hk, hk2 k hk, hk1 k hk]
  · rw [xcn_le32]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    iexact Bc

end SafeJIT.X86.Sep
