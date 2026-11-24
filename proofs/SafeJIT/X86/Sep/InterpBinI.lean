/-
The interpreter's binary operators: the int fast path's cases (`0x405c30`..`0x405d9b`).
-/
import SafeJIT.X86.Sep.InterpBinT
import SafeJIT.Sep.Model.BinopE

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]

set_option maxRecDepth 100000

section
variable [HG : HeapGS]
theorem vb_int_valOk {v : BitVec 64} (h : v >>> 48 = 0xFFF9#64) : ⊢ valOk v := by
  unfold valOk; ileft; ipureintro; exact Or.inr h
end

set_option hygiene false in
/-- The common start of an int case. -/
macro "vb_bi_pre" : tactic => `(tactic| (
  iintro #HX #IH #Ha #Hb Hv Ht Hsl Hfr
  obtain ⟨hcfg, h3, h4, h5, h12, h13, h14, h15⟩ := hr
  ihave #HC := vbCx_C $$ HX
  ihave #Htx := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Htx
  generalize hva : (f .GPR)[7]! = va at *
  generalize hvb : (f .GPR)[6]! = vb at *
  generalize hG : f .GPR = Gr at *))

set_option hygiene false in
/-- Continue with the lemma `l` at the current state. -/
macro "vb_bi_fin " l:ident : tactic => `(tactic| (
  have hR : VbBR A p fi f pc op (ls.length + st.length) := by
    refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3, h4, h5, h12, h13, h14, h15]
  have m7 : (f .GPR)[7]! = va := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hva]
  have m6 : (f .GPR)[6]! = vb := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hvb]
  have VP := $l (HG0 := HG0) (E := E) (Φ := Φ) (HG1 := HG1) hfx hR hp (by rw [hrip])
  rw [m7, m6] at VP
  iapply VP $$ HX IH Ha Hb Hv Ht Hsl Hfr))

set_option hygiene false in
/-- Continue with `vb_bres` at the current state, given RAX's validity `hv`. -/
macro "vb_bi_res " hv:term : tactic => `(tactic| (
  have hR : VbBR A p fi f pc op (ls.length + st.length) := by
    refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3, h4, h5, h12, h13, h14, h15]
  ihave #Hr0 := ($hv : ⊢ valOk (HG := HG1) (f .GPR)[0]!)
  iapply vb_bres (HG0 := HG0) (E := E) (Φ := Φ) (HG1 := HG1) hfx hR hp (by rw [hrip]) $$
    HX IH Hr0 Hv Ht Hsl Hfr))

set_option maxHeartbeats 8000000 in
/-- `0x405c46`: box EDX as an int. -/
theorem vb_b46 {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    [SafeJIT.Holds rt_binop_spec.Stmt]
    (hfx : VbFx A p fi) {HG1 : HeapGS} {f : Regs} {pc op : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hr : VbBR A p fi f pc op (ls.length + st.length)) (hp : VbBP A fi pc op ls st n)
    (hrip : f .RIP = 0x405c46#64) :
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
  vb_bi_res (vb_int_valOk (by simp (disch := decide) only [hgpr, vector_set!_getElem!_self]; bv_decide))

set_option maxHeartbeats 8000000 in
/-- `0x405c60`: keep RAX if it fits in 32 bits, else fall back. -/
theorem vb_b60 {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    [SafeJIT.Holds rt_binop_spec.Stmt]
    (hfx : VbFx A p fi) {HG1 : HeapGS} {f : Regs} {pc op : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hr : VbBR A p fi f pc op (ls.length + st.length)) (hp : VbBP A fi pc op ls st n)
    (hrip : f .RIP = 0x405c60#64) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ □ valOk (HG := HG1) (f .GPR)[7]! -∗
      □ valOk (HG := HG1) (f .GPR)[6]! -∗
      vstk (HG := HG1) A.a (ls ++ st) -∗ slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) 1 -∗
      slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) (n + 1) -∗
      vbBF (HG := HG1) HG0 E Φ A p fi (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  vb_bi_pre
  xstep Hc
  xstep Hc
  split at hrip
  · guard_hyp hrip : f .RIP = 0x405c46#64
    vb_bi_fin vb_b46
  · guard_hyp hrip : f .RIP = 0x405c65#64
    vb_bi_fin vb_bslow

set_option maxHeartbeats 8000000 in
/-- `0x405d75`: `ADD`. -/
theorem vb_bt_add {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    [SafeJIT.Holds rt_binop_spec.Stmt]
    (hfx : VbFx A p fi) {HG1 : HeapGS} {f : Regs} {pc op : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hr : VbBR A p fi f pc op (ls.length + st.length)) (hp : VbBP A fi pc op ls st n)
    (hrip : f .RIP = 0x405d75#64) :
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
  vb_bi_fin vb_b60

set_option maxHeartbeats 8000000 in
/-- `0x405c57`: `SUB`. -/
theorem vb_bt_sub {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    [SafeJIT.Holds rt_binop_spec.Stmt]
    (hfx : VbFx A p fi) {HG1 : HeapGS} {f : Regs} {pc op : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hr : VbBR A p fi f pc op (ls.length + st.length)) (hp : VbBP A fi pc op ls st n)
    (hrip : f .RIP = 0x405c57#64) :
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
  vb_bi_fin vb_b60

set_option maxHeartbeats 8000000 in
/-- `0x405c80`: a bitwise operator. -/
theorem vb_bt_or {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    [SafeJIT.Holds rt_binop_spec.Stmt]
    (hfx : VbFx A p fi) {HG1 : HeapGS} {f : Regs} {pc op : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hr : VbBR A p fi f pc op (ls.length + st.length)) (hp : VbBP A fi pc op ls st n)
    (hrip : f .RIP = 0x405c80#64) :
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
  vb_bi_fin vb_b46

set_option maxHeartbeats 8000000 in
/-- `0x405c89`: a bitwise operator. -/
theorem vb_bt_and {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    [SafeJIT.Holds rt_binop_spec.Stmt]
    (hfx : VbFx A p fi) {HG1 : HeapGS} {f : Regs} {pc op : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hr : VbBR A p fi f pc op (ls.length + st.length)) (hp : VbBP A fi pc op ls st n)
    (hrip : f .RIP = 0x405c89#64) :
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
  vb_bi_fin vb_b46

set_option maxHeartbeats 8000000 in
/-- `0x405d5f`: a bitwise operator. -/
theorem vb_bt_xor {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    [SafeJIT.Holds rt_binop_spec.Stmt]
    (hfx : VbFx A p fi) {HG1 : HeapGS} {f : Regs} {pc op : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hr : VbBR A p fi f pc op (ls.length + st.length)) (hp : VbBP A fi pc op ls st n)
    (hrip : f .RIP = 0x405d5f#64) :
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
  vb_bi_fin vb_b46

set_option maxHeartbeats 8000000 in
/-- `0x405d51`: a shift. -/
theorem vb_bt_shl {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    [SafeJIT.Holds rt_binop_spec.Stmt]
    (hfx : VbFx A p fi) {HG1 : HeapGS} {f : Regs} {pc op : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hr : VbBR A p fi f pc op (ls.length + st.length)) (hp : VbBP A fi pc op ls st n)
    (hrip : f .RIP = 0x405d51#64) :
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
  vb_bi_fin vb_b46

set_option maxHeartbeats 8000000 in
/-- `0x405d43`: a shift. -/
theorem vb_bt_sar {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    [SafeJIT.Holds rt_binop_spec.Stmt]
    (hfx : VbFx A p fi) {HG1 : HeapGS} {f : Regs} {pc op : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hr : VbBR A p fi f pc op (ls.length + st.length)) (hp : VbBP A fi pc op ls st n)
    (hrip : f .RIP = 0x405d43#64) :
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
  vb_bi_fin vb_b46

set_option maxHeartbeats 8000000 in
/-- `0x405d33`: `>>>`. -/
theorem vb_bt_shr {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    [SafeJIT.Holds rt_binop_spec.Stmt]
    (hfx : VbFx A p fi) {HG1 : HeapGS} {f : Regs} {pc op : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hr : VbBR A p fi f pc op (ls.length + st.length)) (hp : VbBP A fi pc op ls st n)
    (hrip : f .RIP = 0x405d33#64) :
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
  vb_bi_fin vb_b60

set_option maxHeartbeats 8000000 in
/-- `0x405bf8`: an equality. -/
theorem vb_bt_eq {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    [SafeJIT.Holds rt_binop_spec.Stmt]
    (hfx : VbFx A p fi) {HG1 : HeapGS} {f : Regs} {pc op : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hr : VbBR A p fi f pc op (ls.length + st.length)) (hp : VbBP A fi pc op ls st n)
    (hrip : f .RIP = 0x405bf8#64) :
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
  have hx0 : gprAt f 0 = 0 := by
    unfold gprAt; simp (disch := decide) only [hgpr, vector_set!_getElem!_self]; bv_decide
  xstep Hc
  xstep Hc
  vb_bi_res (special_valOk (by simp (disch := decide) only [hgpr, vector_set!_getElem!_self, vector_set!_getElem!_ne, hx0]; unfold IsSpecial ptrMask; split <;> decide))

set_option maxHeartbeats 8000000 in
/-- `0x405c1a`: a comparison. -/
theorem vb_bt_cc1a {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    [SafeJIT.Holds rt_binop_spec.Stmt]
    (hfx : VbFx A p fi) {HG1 : HeapGS} {f : Regs} {pc op : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hr : VbBR A p fi f pc op (ls.length + st.length)) (hp : VbBP A fi pc op ls st n)
    (hrip : f .RIP = 0x405c1a#64) :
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
  have hx0 : gprAt f 0 = 0 := by
    unfold gprAt; simp (disch := decide) only [hgpr, vector_set!_getElem!_self]; bv_decide
  xstep Hc
  xstep Hc
  xstep Hc
  vb_bi_res (special_valOk (by simp (disch := decide) only [hgpr, vector_set!_getElem!_self, vector_set!_getElem!_ne, hx0]; unfold IsSpecial ptrMask; split <;> decide))

set_option maxHeartbeats 8000000 in
/-- `0x405ccf`: a comparison. -/
theorem vb_bt_cccf {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    [SafeJIT.Holds rt_binop_spec.Stmt]
    (hfx : VbFx A p fi) {HG1 : HeapGS} {f : Regs} {pc op : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hr : VbBR A p fi f pc op (ls.length + st.length)) (hp : VbBP A fi pc op ls st n)
    (hrip : f .RIP = 0x405ccf#64) :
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
  have hx0 : gprAt f 0 = 0 := by
    unfold gprAt; simp (disch := decide) only [hgpr, vector_set!_getElem!_self]; bv_decide
  xstep Hc
  xstep Hc
  xstep Hc
  vb_bi_res (special_valOk (by simp (disch := decide) only [hgpr, vector_set!_getElem!_self, vector_set!_getElem!_ne, hx0]; unfold IsSpecial ptrMask; split <;> decide))

set_option maxHeartbeats 8000000 in
/-- `0x405ce8`: a comparison. -/
theorem vb_bt_cce8 {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    [SafeJIT.Holds rt_binop_spec.Stmt]
    (hfx : VbFx A p fi) {HG1 : HeapGS} {f : Regs} {pc op : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hr : VbBR A p fi f pc op (ls.length + st.length)) (hp : VbBP A fi pc op ls st n)
    (hrip : f .RIP = 0x405ce8#64) :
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
  have hx0 : gprAt f 0 = 0 := by
    unfold gprAt; simp (disch := decide) only [hgpr, vector_set!_getElem!_self]; bv_decide
  xstep Hc
  xstep Hc
  xstep Hc
  vb_bi_res (special_valOk (by simp (disch := decide) only [hgpr, vector_set!_getElem!_self, vector_set!_getElem!_ne, hx0]; unfold IsSpecial ptrMask; split <;> decide))

set_option maxHeartbeats 8000000 in
/-- `0x405d01`: a comparison. -/
theorem vb_bt_cd01 {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    [SafeJIT.Holds rt_binop_spec.Stmt]
    (hfx : VbFx A p fi) {HG1 : HeapGS} {f : Regs} {pc op : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hr : VbBR A p fi f pc op (ls.length + st.length)) (hp : VbBP A fi pc op ls st n)
    (hrip : f .RIP = 0x405d01#64) :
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
  have hx0 : gprAt f 0 = 0 := by
    unfold gprAt; simp (disch := decide) only [hgpr, vector_set!_getElem!_self]; bv_decide
  xstep Hc
  xstep Hc
  xstep Hc
  vb_bi_res (special_valOk (by simp (disch := decide) only [hgpr, vector_set!_getElem!_self, vector_set!_getElem!_ne, hx0]; unfold IsSpecial ptrMask; split <;> decide))

set_option maxHeartbeats 8000000 in
/-- `0x405d1a`: a comparison. -/
theorem vb_bt_cd1a {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    [SafeJIT.Holds rt_binop_spec.Stmt]
    (hfx : VbFx A p fi) {HG1 : HeapGS} {f : Regs} {pc op : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hr : VbBR A p fi f pc op (ls.length + st.length)) (hp : VbBP A fi pc op ls st n)
    (hrip : f .RIP = 0x405d1a#64) :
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
  have hx0 : gprAt f 0 = 0 := by
    unfold gprAt; simp (disch := decide) only [hgpr, vector_set!_getElem!_self]; bv_decide
  xstep Hc
  xstep Hc
  xstep Hc
  vb_bi_res (special_valOk (by simp (disch := decide) only [hgpr, vector_set!_getElem!_self, vector_set!_getElem!_ne, hx0]; unfold IsSpecial ptrMask; split <;> decide))

set_option maxHeartbeats 8000000 in
/-- `0x405c30`: `MUL`. -/
theorem vb_bt_mul {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    [SafeJIT.Holds rt_binop_spec.Stmt]
    (hfx : VbFx A p fi) {HG1 : HeapGS} {f : Regs} {pc op : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hr : VbBR A p fi f pc op (ls.length + st.length)) (hp : VbBP A fi pc op ls st n)
    (hrip : f .RIP = 0x405c30#64) :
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
  split at hrip
  · guard_hyp hrip : f .RIP = 0x405d95#64
    xstep Hc
    xstep Hc
    xstep Hc
    vb_bi_fin vb_b60
  · guard_hyp hrip : f .RIP = 0x405c40#64
    xstep Hc
    xstep Hc
    xstep Hc
    split at hrip
    · guard_hyp hrip : f .RIP = 0x405c65#64
      vb_bi_fin vb_bslow
    · guard_hyp hrip : f .RIP = 0x405c46#64
      vb_bi_fin vb_b46

set_option maxHeartbeats 8000000 in
/-- `0x405c92`: `MOD`. -/
theorem vb_bt_mod {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    [SafeJIT.Holds rt_binop_spec.Stmt]
    (hfx : VbFx A p fi) {HG1 : HeapGS} {f : Regs} {pc op : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hr : VbBR A p fi f pc op (ls.length + st.length)) (hp : VbBP A fi pc op ls st n)
    (h11 : (f .GPR)[11]! = BitVec.signExtend 64 (BitVec.setWidth 32 (f .GPR)[7]!))
    (h1 : (f .GPR)[1]! = BitVec.signExtend 64 (BitVec.setWidth 32 (f .GPR)[6]!))
    (hrip : f .RIP = 0x405c92#64) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ □ valOk (HG := HG1) (f .GPR)[7]! -∗
      □ valOk (HG := HG1) (f .GPR)[6]! -∗
      vstk (HG := HG1) A.a (ls ++ st) -∗ slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) 1 -∗
      slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) (n + 1) -∗
      vbBF (HG := HG1) HG0 E Φ A p fi (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  vb_bi_pre
  xstep Hc
  xstep Hc
  split at hrip
  · guard_hyp hrip : f .RIP = 0x405c65#64
    vb_bi_fin vb_bslow
  · guard_hyp hrip : f .RIP = 0x405c97#64
    obtain hnz : ¬BitVec.ofBool (Gr[1]! == 0) = 1#1 := (by assumption)
    have hc0 : Gr[1]! ≠ 0 := (by intro h; rw [h] at hnz; exact hnz rfl)
    have hno : ¬(Gr[11]! = BitVec.intMin 64 ∧ Gr[1]! = -1) := (by rw [h11]; bv_decide)
    xstep Hc
    xstep Hc
    xstep Hc
    all_goals (try (vc_side (first | exact hc0 | exact hno)))
    xstep Hc
    xstep Hc
    xstep Hc
    split at hrip
    · guard_hyp hrip : f .RIP = 0x405c60#64
      vb_bi_fin vb_b60
    · guard_hyp hrip : f .RIP = 0x405ca7#64
      xstep Hc
      xstep Hc
      split at hrip
      · guard_hyp hrip : f .RIP = 0x405c65#64
        vb_bi_fin vb_bslow
      · guard_hyp hrip : f .RIP = 0x405cac#64
        xstep Hc
        vb_bi_fin vb_b60

set_option maxHeartbeats 8000000 in
/-- `0x405cae`: `DIV`. -/
theorem vb_bt_div {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    [SafeJIT.Holds rt_binop_spec.Stmt]
    (hfx : VbFx A p fi) {HG1 : HeapGS} {f : Regs} {pc op : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hr : VbBR A p fi f pc op (ls.length + st.length)) (hp : VbBP A fi pc op ls st n)
    (h11 : (f .GPR)[11]! = BitVec.signExtend 64 (BitVec.setWidth 32 (f .GPR)[7]!))
    (h1 : (f .GPR)[1]! = BitVec.signExtend 64 (BitVec.setWidth 32 (f .GPR)[6]!))
    (hrip : f .RIP = 0x405cae#64) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ □ valOk (HG := HG1) (f .GPR)[7]! -∗
      □ valOk (HG := HG1) (f .GPR)[6]! -∗
      vstk (HG := HG1) A.a (ls ++ st) -∗ slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) 1 -∗
      slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) (n + 1) -∗
      vbBF (HG := HG1) HG0 E Φ A p fi (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  vb_bi_pre
  xstep Hc
  xstep Hc
  split at hrip
  · guard_hyp hrip : f .RIP = 0x405c65#64
    vb_bi_fin vb_bslow
  · guard_hyp hrip : f .RIP = 0x405cb3#64
    obtain hnz : ¬BitVec.ofBool (Gr[1]! == 0) = 1#1 := (by assumption)
    have hc0 : Gr[1]! ≠ 0 := (by intro h; rw [h] at hnz; exact hnz rfl)
    have hno : ¬(Gr[11]! = BitVec.intMin 64 ∧ Gr[1]! = -1) := (by rw [h11]; bv_decide)
    xstep Hc
    xstep Hc
    xstep Hc
    all_goals (try (vc_side (first | exact hc0 | exact hno)))
    xstep Hc
    xstep Hc
    split at hrip
    · guard_hyp hrip : f .RIP = 0x405c65#64
      vb_bi_fin vb_bslow
    · guard_hyp hrip : f .RIP = 0x405cc0#64
      xstep Hc
      xstep Hc
      split at hrip
      · guard_hyp hrip : f .RIP = 0x405cca#64
        xstep Hc
        xstep Hc
        vb_bi_fin vb_b60
      · guard_hyp hrip : f .RIP = 0x405cc5#64
        xstep Hc
        xstep Hc
        split at hrip
        · guard_hyp hrip : f .RIP = 0x405c65#64
          vb_bi_fin vb_bslow
        · guard_hyp hrip : f .RIP = 0x405cca#64
          xstep Hc
          xstep Hc
          vb_bi_fin vb_b60

end SafeJIT.X86.Sep
