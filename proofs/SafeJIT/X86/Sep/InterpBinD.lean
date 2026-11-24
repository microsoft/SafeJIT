/-
The interpreter's binary operators: the slow-path feedback (`0x4055f4`) and the int fast path's
dispatch (`0x405ad2`).
-/
import SafeJIT.X86.Sep.InterpBinI

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The int fast path's jump table at `0x419300`: the cases of the opcodes `9`–`26`. -/
def vbBjt : List Nat :=
  [0x405c57, 0x405c30, 0x405cae, 0x405c92, 0x405c89, 0x405c80, 0x405d5f, 0x405d51, 0x405d43,
   0x405d33, 0x405d1a, 0x405d01, 0x405ce8, 0x405ccf, 0x405bf8, 0x405c1a, 0x405bf8, 0x405c1a]

theorem vb_bjt_has : ∀ i, i < 18 →
    RoHas (BitVec.ofNat 64 (0x419300 + 8 * i)) (qword (BitVec.ofNat 64 (vbBjt.getD i 0))) := by
  decide +kernel

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]

theorem vb_bjt_addr (b : BitVec 8) : BitVec.setWidth 64 b <<< 3#2 + 4297472#64 =
    BitVec.ofNat 64 (0x419300 + 8 * b.toNat) := by
  have key : ∀ b : BitVec 8, BitVec.setWidth 64 b <<< 3#2 + 4297472#64 =
      4297472#64 + BitVec.setWidth 64 b * 8#64 := by intro b; bv_decide
  rw [key, BitVec.ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have := b.isLt
  omega

theorem vb_bd_ja (x : BitVec 32) (h1 : 8#32 ≤ x) (h2 : x ≤ 26#32) :
    (BitVec.ofBool ((BitVec.setWidth 8 (BitVec.setWidth 64 (x - 9#32))).usubOverflow 17#8) = 0#1 ∧
      BitVec.ofBool (BitVec.setWidth 8 (BitVec.setWidth 64 (x - 9#32)) - 17#8 == 0) = 0#1) ↔
    x = 8#32 := by
  bv_decide

theorem vb_bd_op {op : Nat} (h8 : 8 ≤ op) (h26 : op ≤ 26) :
    8#32 ≤ BitVec.ofNat 32 op ∧ BitVec.ofNat 32 op ≤ 26#32 ∧
    (BitVec.ofNat 32 op = 8#32 ↔ op = 8) := by
  refine ⟨?_, ?_, fun h => ?_, fun h => by subst h; rfl⟩
  · rw [BitVec.le_def]; simp; omega
  · rw [BitVec.le_def]; simp; omega
  · have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega

theorem vb_bd_idx {op : Nat} (h9 : 9 ≤ op) (h26 : op ≤ 26) :
    (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 op - 9#32))).toNat = op - 9 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (a := op) (by omega)]
  omega

theorem vb_bjt {pm : Perm} {i : Nat} (h : i < 18) :
    rtCtx pm ⊢ bytesQ (BitVec.ofNat 64 (0x419300 + 8 * i)) .discard pm
      (qword (BitVec.ofNat 64 (vbBjt.getD i 0))) :=
  rtCtx_ro.trans (roImg_bytes (vb_bjt_has i h))

set_option maxRecDepth 100000

set_option maxHeartbeats 8000000 in
/-- `0x4055f4`: the feedback of a non-int right operand. -/
theorem vb_b4f4 {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    [SafeJIT.Holds rt_binop_spec.Stmt]
    (hfx : VbFx A p fi) {HG1 : HeapGS} {f : Regs} {pc op : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hr : VbBR A p fi f pc op (ls.length + st.length)) (hp : VbBP A fi pc op ls st n)
    (hrip : f .RIP = 0x4055f4#64) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ □ valOk (HG := HG1) (f .GPR)[7]! -∗
      □ valOk (HG := HG1) (f .GPR)[6]! -∗
      vstk (HG := HG1) A.a (ls ++ st) -∗ slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) 1 -∗
      slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) (n + 1) -∗
      vbBF (HG := HG1) HG0 E Φ A p fi (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  vb_bi_pre
  xstep Hc
  xstep Hc
  xstep Hc
  split at hrip
  · guard_hyp hrip : f .RIP = 0x40561b#64
    vb_bi_fin vb_b1b
  · guard_hyp hrip : f .RIP = 0x405602#64
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    vb_bi_fin vb_b1b

set_option hygiene false in
/-- Continue with the lemma `l` (`MOD`/`DIV`) at the current state, given `h11f`, `h1f`. -/
macro "vb_bd_fin2 " l:ident : tactic => `(tactic| (
  have hR : VbBR A p fi f pc op (ls.length + st.length) := by
    refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3, h4, h5, h12, h13, h14, h15]
  have m7 : (f .GPR)[7]! = va := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hva]
  have m6 : (f .GPR)[6]! = vb := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hvb]
  have VP := $l (HG0 := HG0) (E := E) (Φ := Φ) (HG1 := HG1) hfx hR hp h11f h1f (by rw [hrip])
  rw [m7, m6] at VP
  iapply VP $$ HX IH Ha Hb Hv Ht Hsl Hfr))

set_option maxHeartbeats 8000000 in
/-- `0x405ad2`: the int fast path's dispatch on the opcode `op` (in RAX). -/
theorem vb_bint {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    [SafeJIT.Holds rt_binop_spec.Stmt]
    (hfx : VbFx A p fi) {HG1 : HeapGS} {f : Regs} {pc op : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hr : VbBR A p fi f pc op (ls.length + st.length)) (hp : VbBP A fi pc op ls st n)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 op) (hop8 : 8 ≤ op) (hop26 : op ≤ 26)
    (hrip : f .RIP = 0x405ad2#64) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ □ valOk (HG := HG1) (f .GPR)[7]! -∗
      □ valOk (HG := HG1) (f .GPR)[6]! -∗
      vstk (HG := HG1) A.a (ls ++ st) -∗ slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) 1 -∗
      slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) (n + 1) -∗
      vbBF (HG := HG1) HG0 E Φ A p fi (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  vb_bi_pre
  have e0 : gpr32 f 0 = BitVec.ofNat 32 op := by
    unfold gpr32; rw [hG, h0]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  have k7 : gpr32 f 7 = BitVec.setWidth 32 va := by
    unfold gpr32; simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hva]
  xstep Hc
  have k6 : gpr32 f 6 = BitVec.setWidth 32 vb := by
    unfold gpr32; simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hvb]
  xstep Hc
  xstep Hc
  xstep Hc
  split at hrip
  · guard_hyp hrip : f .RIP = 0x405d75#64
    rename_i hc
    simp (disch := decide) only [e0, vector_set!_getElem!_self, Functions.RAX] at hc
    vb_bi_fin vb_bt_add
  · guard_hyp hrip : f .RIP = 0x405ae3#64
    rename_i hc
    simp (disch := decide) only [e0, vector_set!_getElem!_self, Functions.RAX] at hc
    obtain ⟨b1, b2, b3⟩ := vb_bd_op hop8 hop26
    have h9 : 9 ≤ op := by
      have : op ≠ 8 := fun h => hc ((vb_bd_ja _ b1 b2).2 (b3.2 h))
      omega
    have hbn := vb_bd_idx h9 hop26
    have eaddr : BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 op - 9#32))) <<< 3#2
        + 4297472#64 = BitVec.ofNat 64 (0x419300 + 8 * (op - 9)) := by
      rw [vb_bjt_addr, hbn]
    ihave #T := vb_bjt (pm := A.pm) (i := op - 9) (by omega) $$ HC
    xstep Hc
    xstep Hc with T (v := BitVec.ofNat 64 (vbBjt.getD (op - 9) 0))
    all_goals vc_side (try (rw [e0, eaddr]))
    all_goals vc_side (try (simpa using (huser 0 (by simp [qword])).canonical))
    all_goals vc_side (try (simpa using hdat.readable hfit hfx.pr (n := 8) (off := 0) (by simp [qword])))
    all_goals vc_side (try (exact hdat.load8 hfit))
    have h11f : (f .GPR)[11]! = BitVec.signExtend 64 (BitVec.setWidth 32 (f .GPR)[7]!) := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, k7, hva]
    have h1f : (f .GPR)[1]! = BitVec.signExtend 64 (BitVec.setWidth 32 (f .GPR)[6]!) := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, k6, hvb]
    have hcs : op = 9 ∨ op = 10 ∨ op = 11 ∨ op = 12 ∨ op = 13 ∨ op = 14 ∨ op = 15 ∨ op = 16 ∨ op = 17 ∨ op = 18 ∨ op = 19 ∨ op = 20 ∨ op = 21 ∨ op = 22 ∨ op = 23 ∨ op = 24 ∨ op = 25 ∨ op = 26 := by omega
    rcases hcs with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
    · rw [hk] at hrip; simp [vbBjt] at hrip
      vb_bi_fin vb_bt_sub
    · rw [hk] at hrip; simp [vbBjt] at hrip
      vb_bi_fin vb_bt_mul
    · rw [hk] at hrip; simp [vbBjt] at hrip
      vb_bd_fin2 vb_bt_div
    · rw [hk] at hrip; simp [vbBjt] at hrip
      vb_bd_fin2 vb_bt_mod
    · rw [hk] at hrip; simp [vbBjt] at hrip
      vb_bi_fin vb_bt_and
    · rw [hk] at hrip; simp [vbBjt] at hrip
      vb_bi_fin vb_bt_or
    · rw [hk] at hrip; simp [vbBjt] at hrip
      vb_bi_fin vb_bt_xor
    · rw [hk] at hrip; simp [vbBjt] at hrip
      vb_bi_fin vb_bt_shl
    · rw [hk] at hrip; simp [vbBjt] at hrip
      vb_bi_fin vb_bt_sar
    · rw [hk] at hrip; simp [vbBjt] at hrip
      vb_bi_fin vb_bt_shr
    · rw [hk] at hrip; simp [vbBjt] at hrip
      vb_bi_fin vb_bt_cd1a
    · rw [hk] at hrip; simp [vbBjt] at hrip
      vb_bi_fin vb_bt_cd01
    · rw [hk] at hrip; simp [vbBjt] at hrip
      vb_bi_fin vb_bt_cce8
    · rw [hk] at hrip; simp [vbBjt] at hrip
      vb_bi_fin vb_bt_cccf
    · rw [hk] at hrip; simp [vbBjt] at hrip
      vb_bi_fin vb_bt_eq
    · rw [hk] at hrip; simp [vbBjt] at hrip
      vb_bi_fin vb_bt_cc1a
    · rw [hk] at hrip; simp [vbBjt] at hrip
      vb_bi_fin vb_bt_eq
    · rw [hk] at hrip; simp [vbBjt] at hrip
      vb_bi_fin vb_bt_cc1a

set_option maxHeartbeats 8000000 in
/-- `0x4055a4`: the operands' tags (in RDI, RSI) select the int fast path or the slow path. -/
theorem vb_btag {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    [SafeJIT.Holds rt_binop_spec.Stmt]
    (hfx : VbFx A p fi) {HG1 : HeapGS} {f : Regs} {pc op : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hr : VbBR A p fi f pc op (ls.length + st.length)) (hp : VbBP A fi pc op ls st n)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 op) (hop8 : 8 ≤ op) (hop26 : op ≤ 26)
    (hrip : f .RIP = 0x4055a4#64) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ □ valOk (HG := HG1) (f .GPR)[7]! -∗
      □ valOk (HG := HG1) (f .GPR)[6]! -∗
      vstk (HG := HG1) A.a (ls ++ st) -∗ slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) 1 -∗
      slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) (n + 1) -∗
      vbBF (HG := HG1) HG0 E Φ A p fi (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  vb_bi_pre
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  split at hrip
  · guard_hyp hrip : f .RIP = 0x405ac0#64
    xstep Hc
    xstep Hc
    xstep Hc
    split at hrip
    · guard_hyp hrip : f .RIP = 0x4055f4#64
      vb_bi_fin vb_b4f4
    · guard_hyp hrip : f .RIP = 0x405ad2#64
      have h0f : (f .GPR)[0]! = BitVec.ofNat 64 op := by
        simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h0]
      have hR : VbBR A p fi f pc op (ls.length + st.length) := by
        refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3, h4, h5, h12, h13, h14, h15]
      have m7 : (f .GPR)[7]! = va := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hva]
      have m6 : (f .GPR)[6]! = vb := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hvb]
      have VP := vb_bint (HG0 := HG0) (E := E) (Φ := Φ) (HG1 := HG1) hfx hR hp h0f hop8 hop26 (by rw [hrip])
      rw [m7, m6] at VP
      iapply VP $$ HX IH Ha Hb Hv Ht Hsl Hfr
  · guard_hyp hrip : f .RIP = 0x4055bf#64
    xstep Hc
    xstep Hc
    xstep Hc
    split at hrip
    all_goals try (guard_hyp hrip : f .RIP = 0x4055cd#64; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc)
    all_goals
      xstep Hc
      xstep Hc
      xstep Hc
      split at hrip
      · guard_hyp hrip : f .RIP = 0x40561b#64
        vb_bi_fin vb_b1b
      · guard_hyp hrip : f .RIP = 0x4055f4#64
        vb_bi_fin vb_b4f4

end SafeJIT.X86.Sep
