/-
`rt_binop`'s relational operators (`<`, `>`, `<=`, `>=`): two strings by `memcmp`, anything
else through `to_number`; the result is a boolean.
-/
import SafeJIT.X86.Sep.BinopEq
import SafeJIT.X86.Sep.BinopNum
import SafeJIT.X86.Sep.Intf.Memcmp
import SafeJIT.X86.Sep.LooseEq
import SafeJIT.X86.Sep.Eq

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS] [J : SafeJIT.Sep.JitModel]
variable [SafeJIT.Holds to_number_spec.Stmt] [SafeJIT.Holds to_int32_spec.Stmt]
variable [SafeJIT.Holds mk_number_spec.Stmt]
variable [SafeJIT.Holds loose_eq_spec.Stmt] [SafeJIT.Holds strict_eq_spec.Stmt]
variable [SafeJIT.Holds memcmp_spec.Stmt]

set_option hygiene false in
/-- A register fact carried over the last steps (`hgpr`). -/
macro "bc_reg " h:term : tactic => `(tactic| first
  | exact $h
  | (rw [hgpr]; exact $h)
  | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact $h))

theorem bc_min (x y : BitVec 32) :
    (if BitVec.ofBool (x.usubOverflow y) = 1#1 ∨ BitVec.ofBool (x - y == 0) = 1#1 then
        BitVec.setWidth 64 x else BitVec.setWidth 64 y).toNat ≤ y.toNat % 2 ^ 32 ∧
    (if BitVec.ofBool (x.usubOverflow y) = 1#1 ∨ BitVec.ofBool (x - y == 0) = 1#1 then
        BitVec.setWidth 64 x else BitVec.setWidth 64 y).toNat ≤ x.toNat % 2 ^ 32 := by
  have h : (if BitVec.ofBool (x.usubOverflow y) = 1#1 ∨ BitVec.ofBool (x - y == 0) = 1#1 then
        x else y) ≤ y ∧
      (if BitVec.ofBool (x.usubOverflow y) = 1#1 ∨ BitVec.ofBool (x - y == 0) = 1#1 then
        x else y) ≤ x := by
    bv_decide
  have := x.isLt; have := y.isLt
  by_cases hc : BitVec.ofBool (x.usubOverflow y) = 1#1 ∨ BitVec.ofBool (x - y == 0) = 1#1
  · rw [if_pos hc] at h ⊢; simp only [BitVec.toNat_setWidth, BitVec.le_def] at h ⊢; omega
  · rw [if_neg hc] at h ⊢; simp only [BitVec.toNat_setWidth, BitVec.le_def] at h ⊢; omega

section heap
set_option maxRecDepth 100000

set_option maxHeartbeats 16000000 in
/-- `0x4073c0`: `false`. -/
theorem bo_false {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {op : BitVec 64}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x4073c0#64) (h4 : (f .GPR)[4]! = sp - 88) :
    ⊢ codeAt 0x407310#64 boCode -∗ boFr sp nj Gr -∗ rtWorld -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ boK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Fr HW HJ Hra K
  generalize hF : f .GPR = F0 at *
  xstep Hc; xstep Hc
  have s4 : (f .GPR)[4]! = sp - 88 := by bc_reg h4
  have s0 : (f .GPR)[0]! = 0xFFFA000000000000#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  iapply (bo_retb (op := op) hpr' hcfg hrip s4 (Or.inr s0)) $$ Hc Fr HW HJ Hra K

set_option hygiene false in
/-- Close a branch of the relational result at `true` (`0x4073eb`) or `false` (`0x4073c0`). -/
macro "bc_fin" : tactic => `(tactic| first
  | (iapply (bo_retb (op := op) hpr' hcfg hrip (by bc_reg h4) (Or.inl (by
       rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])))
       $$ Hc Fr HW HJ Hra K)
  | (iapply (bo_false (op := op) hpr' hcfg hrip (by bc_reg h4)) $$ Hc Fr HW HJ Hra K))

set_option maxHeartbeats 32000000 in
/-- `0x40738f`: the comparison result (`EDX` = -1, 0, 1) turned into a boolean. -/
theorem bo_cmpfin {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {op : BitVec 64}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x40738f#64) (h4 : (f .GPR)[4]! = sp - 88) :
    ⊢ codeAt 0x407310#64 boCode -∗ boFr sp nj Gr -∗ rtWorld -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ boK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Fr HW HJ Hra K
  generalize hF : f .GPR = F0 at *
  repeat' first
    | bc_fin
    | (xstep Hc; try split at hrip)

set_option maxHeartbeats 32000000 in
/-- `0x407353`: both operands through `to_number`, then the comparison. -/
theorem bo_cmpnum {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {a b op : BitVec 64}
    (hpr' : pm'.r = true) (hsl : 8 * boWx nj ≤ sp.toNat)
    (hal : sp.toNat % 16 = 8) (hcfg : Cfg f) (hrip : f .RIP = 0x407353#64)
    (h4 : (f .GPR)[4]! = sp - 88) (h3 : (f .GPR)[3]! = a) (h5 : (f .GPR)[5]! = b) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x407310#64 boCode -∗ □ valOk a -∗ □ valOk b -∗ boFr sp nj Gr -∗
      rtWorld -∗ joinSt nj -∗ bytesQ sp dq' pm' (qword ra) -∗ boK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Ha #Hb ⟨A, B, L, Sv⟩ HW HJ Hra K
  ihave ⟨W0, W1, W2, W3, W4⟩ := bo_L_open $$ L
  ihave ⟨%w1, W1⟩ := bo_word $$ W1
  generalize hF : f .GPR = F0 at *
  xstep Hc
  have q4 : (f .GPR)[4]! = sp - 88 := by bc_reg h4
  have q7 : (f .GPR)[7]! = a := by bc_reg h3
  have q5 : (f .GPR)[5]! = b := by bc_reg h5
  clear hgpr
  iapply (bo_tn (E := E) (pc := 0x407356#64) (by simp) hsl hal hcfg hrip q4 q7) $$ HC HΦ Hc Ha A B HW HJ
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ A B HW HJ
  simp only [BitVec.reduceAdd] at hrip1
  have h51 : (f1 .GPR)[5]! = b := (hk1 5 (by decide)).trans q5
  clear hk1 q4 q5 q7
  generalize hF1 : f1 .GPR = F1 at *
  obtain ⟨V, hV⟩ : ∃ V : BitVec 64, V = ((f1 .ZMM)[0]!).extractLsb' 0 64 := ⟨_, rfl⟩
  xstep Hc
  xstep Hc with W1 writes (bytesOf 8 V)
  all_goals try (rw [← hV])
  all_goals bo_noniris (try (rw [show F1[4]! + 8#64 = sp - 80 by rw [h41]; bv_omega]))
  all_goals bo_noniris (try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h41, show sp - 88 + 8#64 = sp - 80 by bv_omega]))
  all_goals bo_noniris (try mside)
  have q4 : (f1 .GPR)[4]! = sp - 88 := by bc_reg h41
  have q7 : (f1 .GPR)[7]! = b := by bc_reg h51
  clear hgpr
  iapply (bo_tn (E := E) (pc := 0x407364#64) (by simp) hsl hal hcfg hrip q4 q7) $$ HC HΦ Hc Hb A B HW HJ
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ A B HW HJ
  simp only [BitVec.reduceAdd] at hrip2
  clear hk2
  generalize hF2 : f2 .GPR = F2 at *
  xstep Hc with W1 (v := V)
  all_goals bo_noniris (try (rw [show F2[4]! + 8#64 = sp - 80 by rw [h42]; bv_omega]))
  all_goals bo_noniris (try mside)
  rw [bytesOf_qword V]
  ihave W1 := bo_slot $$ W1
  ihave Fr : boFr sp nj Gr $$ [A B W0 W1 W2 W3 W4 Sv]
  · unfold boFr; iframe; iapply bo_L_close; iframe
  clear hV
  have h4 := h42
  clear h42
  repeat' first
    | bc_fin
    | (iapply (bo_cmpfin (op := op) hpr' hcfg hrip (by bc_reg h4)) $$ Hc Fr HW HJ Hra K)
    | (xstep Hc; try split at hrip)

set_option maxHeartbeats 64000000 in
/-- `0x407870`: the first operand is an object; two strings are compared by `memcmp`. -/
theorem bo_cmpobj {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {a b op : BitVec 64}
    (hpr' : pm'.r = true) (hsl : 8 * boWx nj ≤ sp.toNat)
    (hal : sp.toNat % 16 = 8) (hcfg : Cfg f) (hrip : f .RIP = 0x407870#64) (ha : a >>> 48 = 0xFFFC#64)
    (h4 : (f .GPR)[4]! = sp - 88) (h3 : (f .GPR)[3]! = a) (h5 : (f .GPR)[5]! = b)
    (h6 : (f .GPR)[6]! = a) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x407310#64 boCode -∗ □ valOk a -∗ □ valOk b -∗ boFr sp nj Gr -∗
      rtWorld -∗ joinSt nj -∗ bytesQ sp dq' pm' (qword ra) -∗ boK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Ha #Hb Fr HW HJ Hra K
  ihave ⟨%ka, #Hoa⟩ := le_valOk ha $$ Ha
  generalize hF : f .GPR = F0 at *
  xstep Hc; xstep Hc; xstep Hc
  have m2 : (f .GPR)[2]! = a &&& ptrMask := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h6]; rfl
  have m0 : (f .GPR)[0]! = 0xffffffffffff#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q3 : (f .GPR)[3]! = a := by bc_reg h3
  have q4 : (f .GPR)[4]! = sp - 88 := by bc_reg h4
  have q5 : (f .GPR)[5]! = b := by bc_reg h5
  clear hgpr h3 h4 h5 h6
  generalize hF1 : f .GPR = F1 at *
  ihave ⟨HH, Hwc⟩ := rtWorld_heap $$ HW
  ihave ⟨%dq, V, Hret⟩ := heap_view $$ HH Hoa
  ihave ⟨T, Tr⟩ := objView_ty $$ V
  simp only [ptsN_eq_bytes]
  xstep Hc with T (v := ka.code)
  all_goals try (rw [m2])
  all_goals try pside
  have hc0 : gpr32 f 6 = ka.code := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    simp
  xstep Hc; xstep Hc
  ihave V := Tr $$ T
  ihave HH := Hret $$ V
  ihave HW := Hwc $$ HH
  have r3 : (f .GPR)[3]! = a := by bc_reg q3
  have r4 : (f .GPR)[4]! = sp - 88 := by bc_reg q4
  have r5 : (f .GPR)[5]! = b := by bc_reg q5
  have r2 : (f .GPR)[2]! = a &&& ptrMask := by bc_reg m2
  have r0 : (f .GPR)[0]! = 0xffffffffffff#64 := by bc_reg m0
  split at hrip
  · iapply (bo_cmpnum (op := op) hpr' hsl hal hcfg hrip r4 r3 r5) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K
  rename_i hc
  rw [hc0] at hc
  cases ka with
  | str csa => ?_
  | _ => exfalso; simp [Kind.code] at hc
  clear hgpr q3 q4 q5 m2 m0 hc0 hc
  generalize hF2 : f .GPR = F2 at *
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  have s3 : (f .GPR)[3]! = a := by bc_reg r3
  have s4 : (f .GPR)[4]! = sp - 88 := by bc_reg r4
  have s5 : (f .GPR)[5]! = b := by bc_reg r5
  split at hrip
  · iapply (bo_cmpnum (op := op) hpr' hsl hal hcfg hrip s4 s3 s5) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K
  rename_i hc
  have hb : b >>> 48 = 0xFFFC#64 := by rw [r5] at hc; exact se_tag_aux b hc
  ihave ⟨%kb, #Hob⟩ := le_valOk hb $$ Hb
  xstep Hc
  have n0 : (f .GPR)[0]! = b &&& ptrMask := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [r0, r5]; unfold ptrMask; bv_decide
  have n2 : (f .GPR)[2]! = a &&& ptrMask := by bc_reg r2
  have n3 : (f .GPR)[3]! = a := by bc_reg r3
  have n4 : (f .GPR)[4]! = sp - 88 := by bc_reg r4
  have n5 : (f .GPR)[5]! = b := by bc_reg r5
  clear hgpr r0 r2 r3 r4 r5 s3 s4 s5 hc
  generalize hF3 : f .GPR = F3 at *
  ihave ⟨HH, Hwc⟩ := rtWorld_heap $$ HW
  ihave ⟨%dq, V, Hret⟩ := heap_view $$ HH Hob
  ihave ⟨T, Tr⟩ := objView_ty $$ V
  simp only [ptsN_eq_bytes]
  xstep Hc with T (v := kb.code)
  all_goals try (rw [n0])
  all_goals try pside
  have hc0 : gpr32 f 1 = kb.code := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    simp
  xstep Hc; xstep Hc
  ihave V := Tr $$ T
  ihave HH := Hret $$ V
  have r3 : (f .GPR)[3]! = a := by bc_reg n3
  have r4 : (f .GPR)[4]! = sp - 88 := by bc_reg n4
  have r5 : (f .GPR)[5]! = b := by bc_reg n5
  have r0 : (f .GPR)[0]! = b &&& ptrMask := by bc_reg n0
  have r2 : (f .GPR)[2]! = a &&& ptrMask := by bc_reg n2
  split at hrip
  · ihave HW := Hwc $$ HH
    iapply (bo_cmpnum (op := op) hpr' hsl hal hcfg hrip r4 r3 r5) $$ HC HΦ Hc Ha Hb Fr HW HJ Hra K
  rename_i hc
  rw [hc0] at hc
  cases kb with
  | str csb => ?_
  | _ => exfalso; simp [Kind.code] at hc
  clear hgpr n0 n2 n3 n4 n5 hc0 hc
  ihave %hla := objAt_str_len $$ Hoa
  ihave %hlb := objAt_str_len $$ Hob
  ihave ⟨%dqa, HH, Ta, La, Ba, RA⟩ := heap_borrow_str (LS := []) $$ HH Hoa
  ihave ⟨%dqb, HH, Tb, Lb, Bb, RB⟩ := heap_borrow_str $$ HH Hob
  generalize hF4 : f .GPR = F4 at *
  simp only [ptsN_eq_bytes]
  xstep Hc with Lb (v := BitVec.ofNat 32 csb.length)
  all_goals try (rw [r0])
  all_goals try pside
  xstep Hc with La (v := BitVec.ofNat 32 csa.length)
  all_goals try (rw [show F4[2]! = a &&& ptrMask from r2])
  all_goals try pside
  xstep Hc; xstep Hc
  have g3 : gpr32 f 3 = BitVec.ofNat 32 csb.length := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_decide
  have g5 : gpr32 f 5 = BitVec.ofNat 32 csa.length := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_decide
  xstep Hc
  have g5' : gpr32 f 5 = BitVec.ofNat 32 csa.length := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_decide
  xstep Hc; xstep Hc; xstep Hc
  rw [g3, g5, g5'] at hgpr
  have c2 := bc_min (BitVec.ofNat 32 csb.length) (BitVec.ofNat 32 csa.length)
  have m2 : (f .GPR)[2]!.toNat ≤ (csa ++ [0]).length ∧ (f .GPR)[2]!.toNat ≤ (csb ++ [0]).length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    simp only [BitVec.toNat_ofNat, List.length_append, List.length_singleton] at c2 ⊢
    unfold maxStrLen at hla hlb; omega
  have m4 : (f .GPR)[4]! = sp - 88 := by bc_reg r4
  have m7 : (f .GPR)[7]! = (a &&& ptrMask) + 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [r2]
  have m6 : (f .GPR)[6]! = (b &&& ptrMask) + 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [r0]
  clear hgpr
  generalize hF5 : f .GPR = F5 at *
  unfold boFr
  ihave ⟨A, B, L, Sv⟩ := Fr
  ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 96) w0]
  have hs8 : F5[4]! - 8 = sp - 96 := by rw [m4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4078c9#64 := ⟨_, rfl⟩
  xstep Hc with B writes (bytesOf 8 ra1)
  all_goals bo_noniris (try (rw [hs8]))
  all_goals bo_noniris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 96 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = (a &&& ptrMask) + 8#64 := by bc_reg m7
  have h6c : (f .GPR)[6]! = (b &&& ptrMask) + 8#64 := by bc_reg m6
  have h2c : (f .GPR)[2]!.toNat ≤ (csa ++ [0]).length ∧ (f .GPR)[2]!.toNat ≤ (csb ++ [0]).length := by
    bc_reg m2
  ihave #Ht := rtCtx_text $$ HC
  have M := memcmp_spec (E := E) (Φ := Φ) (sa := csa ++ [0]) (sb := csb ++ [0]) (ra := ra1)
    (dqa := dqa) (dqb := dqb) (dq' := .own 1) (pa := rwPerm) (pb := rwPerm) (pm' := rwPerm)
    hcfg hrip h2c.1 h2c.2 rfl rfl rfl
  rw [h4c, h7c, h6c] at M
  iapply M $$ Ht Ba Bb B
  iintro %f %⟨hcfg, hrip, r0', r1', hgpr2, -⟩ Ba Bb B
  clear M
  rw [h7c, h6c]
  subst hra1
  have t4 : (f .GPR)[4]! = sp - 88 := by
    rw [hgpr2]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  clear hgpr2
  ihave HH := RB $$ Tb Lb Bb HH
  ihave HH := RA $$ Ta La Ba HH
  ihave HW := Hwc $$ HH
  ihave B := bo_slot $$ B
  ihave Fr : boFr sp nj Gr $$ [A B L Sv]
  · unfold boFr; iframe
  generalize hF6 : f .GPR = F6 at *
  repeat' first
    | (iapply (bo_cmpfin (op := op) hpr' hcfg hrip (by bc_reg t4)) $$ Hc Fr HW HJ Hra K)
    | (xstep Hc; try split at hrip)

end heap

end SafeJIT.X86.Sep
