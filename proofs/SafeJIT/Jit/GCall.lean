import SafeJIT.Jit.GSetL

/-! `gen_call`, `gen_new_array` and `gen_return`. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- `gen_call(j, argc, d)`. -/
def genCall (argc : Nat) (d : Int) : JM Unit := do
  let k := d - 1 - argc
  ADDI A0 S5 0
  LI A1 ((← read).fc.nlocals + k)
  LI A2 argc
  callHelper H_CALL
  storeStack A0 k AT_UNKNOWN

/-- The code `call_helper(j, h)` emits. -/
def chW (i : JIn) (h : Nat) : List W :=
  spillCode 0 (nlr i) ++ [(Instr.ld (rg T0) (rg S6) (BitVec.ofInt 12 ((h * 8 : Nat) : Int))).encode,
   (Instr.jalr (rg RA) (rg T0) (BitVec.ofInt 12 0)).encode]

theorem exec_callHelper' (h : Nat) (i : JIn) (s : JS) :
    exec (callHelper h) i s = ((), { s with buf := s.buf ++ chW i h }) := by
  simp [callHelper, chW, exec_bind, exec_spillLocals, LD_eq _ (show T0 < 32 by decide) (show S6 < 32 by decide),
    JALR_eq _ (show RA < 32 by decide) (show T0 < 32 by decide)]

theorem chW_len (i : JIn) (h : Nat) : (chW i h).length ≤ 7 := by
  have := nlr_le i
  simp only [chW, List.length_append, spillCode_length, List.length_cons, List.length_nil, NLREG] at *; omega

/-- The code `gen_call` emits before `store_stack`. -/
def callW (i : JIn) (argc k : Nat) : List W :=
  [encI 0 S5 0 A0 0x13] ++ liCode A1 ((i.fc.nlocals : Int) + k) ++ liCode A2 argc ++ chW i H_CALL

theorem callW_len {i : JIn} {argc k : Nat} (h : i.fc.nlocals + k < 2 ^ 30) (ha : argc < 2 ^ 30) :
    (callW i argc k).length ≤ 12 := by
  have := chW_len i H_CALL
  have := liCode_short A1 ((i.fc.nlocals : Int) + k) (by omega) (by omega)
  have := liCode_short A2 (argc : Int) (by omega) (by omega)
  simp only [callW, List.length_append, List.length_singleton, List.length_cons, List.length_nil]; omega

theorem exec_genCall {argc d : Nat} (hk : argc + 1 ≤ d) (hd : d < 2 ^ 30) (i : JIn) (s : JS)
    (hnl : i.fc.nlocals < 2 ^ 30) :
    exec (genCall argc (d : Int)) i s = exec (storeStack A0 ((d - 1 - argc : Nat) : Int) AT_UNKNOWN) i
      { s with buf := s.buf ++ callW i argc (d - 1 - argc) } := by
  have e : (d : Int) - 1 - argc = ((d - 1 - argc : Nat) : Int) := by omega
  simp only [genCall, exec_bind, ADDI, exec_put, exec_read, e,
    exec_LI (show A1 < 32 by decide) ((i.fc.nlocals : Int) + ((d - 1 - argc : Nat) : Int)) (by omega) (by omega),
    exec_LI (show A2 < 32 by decide) (argc : Int) (by omega) (by omega), exec_callHelper', callW,
    List.append_assoc]


/-- `gen_new_array(j, n, d)`. -/
def genNewArray (m : Nat) (d : Int) : JM Unit := do
  let k := d - m
  LI T0 (← stackOff k)
  ADD A0 S1 T0
  LI A1 m
  callHelper H_NEW_ARRAY
  storeStack A0 k AT_UNKNOWN

/-- The code `gen_new_array` emits before `store_stack`. -/
def newArrW (i : JIn) (m k : Nat) : List W :=
  liCode T0 (((i.fc.nlocals : Int) + k) * 8) ++ [encR 0 T0 S1 0 A0 0x33] ++ liCode A1 m ++ chW i H_NEW_ARRAY

theorem newArrW_len {i : JIn} {m k : Nat} (h : i.fc.nlocals + k < 2 ^ 20) (hm : m < 2 ^ 30) :
    (newArrW i m k).length ≤ 12 := by
  have := chW_len i H_NEW_ARRAY
  have := liCode_short T0 (((i.fc.nlocals : Int) + k) * 8) (by omega) (by omega)
  have := liCode_short A1 (m : Int) (by omega) (by omega)
  simp only [newArrW, List.length_append, List.length_singleton, List.length_cons, List.length_nil]; omega

theorem exec_genNewArray {m d : Nat} (hk : m ≤ d) (hd : d < 2 ^ 20) (i : JIn) (s : JS)
    (hnl : i.fc.nlocals < 2 ^ 20) :
    exec (genNewArray m (d : Int)) i s = exec (storeStack A0 ((d - m : Nat) : Int) AT_UNKNOWN) i
      { s with buf := s.buf ++ newArrW i m (d - m) } := by
  have e : (d : Int) - m = ((d - m : Nat) : Int) := by omega
  simp only [genNewArray, stackOff, exec_bind, ADD, exec_put, exec_read, exec_pure, e,
    exec_LI (show T0 < 32 by decide) (((i.fc.nlocals : Int) + ((d - m : Nat) : Int)) * 8) (by omega) (by omega),
    exec_LI (show A1 < 32 by decide) (m : Int) (by omega) (by omega), exec_callHelper', newArrW,
    List.append_assoc, List.singleton_append]


/-- `gen_return(j, d)`. -/
def genReturn (d : Int) : JM Unit := do
  loadStack A0 (d - 1)
  SD A0 S5 F_RET
  ADDI A0 ZERO 0
  jumpBack (← get).epilogue

/-- The code `gen_return` emits before patching its jump. -/
def rtnW (nl k : Nat) : List W :=
  ldxCode A0 S1 (((nl : Int) + k) * 8) ++ [encS F_RET A0 S5 3 0x23, encI 0 ZERO 0 A0 0x13, encJ 0 ZERO]

theorem exec_genReturn {d : Nat} (hd1 : 1 ≤ d) (hd : d < 2 ^ 20) (i : JIn) (s : JS)
    (hnl : i.fc.nlocals < 2 ^ 20) :
    exec (genReturn (d : Int)) i s = exec (patchTo (s.buf.length + (rtnW i.fc.nlocals (d - 1)).length - 1)
      s.epilogue) i { s with buf := s.buf ++ rtnW i.fc.nlocals (d - 1) } := by
  have e : (d : Int) - 1 = ((d - 1 : Nat) : Int) := by omega
  simp only [genReturn, loadStack_exec, exec_bind, SD, ADDI, jumpBack, exec_put, exec_get, len, e, exec_pure,
    exec_LDX (show A0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) * 8)
      (by omega) (by omega), rtnW, List.append_assoc, List.length_append, List.cons_append, List.nil_append,
    List.length_cons, List.length_nil]

theorem sext_pred' {d : Nat} (h1 : 1 ≤ d) (h : d < 2 ^ 28) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 d + 18446744073709551615#64)) =
      BitVec.ofNat 64 (d - 1) := by
  have := sext_pred (L := d - 1) (by omega); rwa [show d - 1 + 1 = d by omega] at this

theorem ex_sext32 (x : BitVec 32) : BitVec.extractLsb' 0 32 (BitVec.signExtend 64 x) = x := by bv_decide

theorem subw_nat {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a) - BitVec.extractLsb' 0 32 (BitVec.ofNat 64 b)) =
      BitVec.ofNat 64 (a - b) := by
  rw [ex32, ex32, show BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega, sext_ofNat (by omega)]

theorem addw_nat {a b : Nat} (h : a + b < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a) +
      BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 b))) = BitVec.ofNat 64 (a + b) := by
  rw [ex32, ex_sext32, ← BitVec.ofNat_add, sext_ofNat h]

theorem ofNat_ofInt (a : Nat) : BitVec.ofNat 64 a = BitVec.ofInt 64 (a : Int) := by
  rw [BitVec.ofInt_natCast]

variable [G : EngineGS] [GDeps]

set_option maxHeartbeats 16000000 in
theorem w_call {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {argc d : Nat}
    (hn : 44 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 argc)
    (h12 : y 12 = BitVec.ofNat 64 d) (hk : argc + 1 ≤ d) (ha : argc < 256)
    (hd : e.i.fc.nlocals + d < 2 ^ 20) (hds : d - 1 - argc < s.stype.length)
    (hl : s.buf.length + 21 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_call#64 y f s (genCall argc (d : Int)) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ HW K
  rw [exec_genCall hk (by omega) _ _ (by omega)]
  ihave #Hnl := gRo_nl $$ Hfi
  rw [← e.hfc]
  ihave ⟨Hf, HW⟩ := (gW_push 6 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, F4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, F5⟩, -⟩ := slots_succ.1 $$ Hf
  rinit y
  have hsp0 := hc.sp
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hp := w_put (e := e) (Φ := Φ) (n := n - 6) (y := z) (f := f) (s := s) (by omega) (by omega) hc
    (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rw [r2]; bv_omega) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  rcarry hcl
  simp only [exec_put]
  rw [show (689427#64 : BitVec 64).setWidth 32 = encI 0 S5 0 A0 0x13 by decide]
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR
  icases HG with ⟨Hos, HS, He, HA, HJC, HF, HX, HM, HD, HB⟩
  sl_step Hc with HX
  all_goals try exact e.hj
  sl_steps Hc
  sl_step Hc with Hnl
  all_goals try (have := e.hfp; bv_omega)
  sl_steps Hc
  sl_step Hc
  sl_regs z2 hz2
  rcarry hz2
  replace r19 : z2 19 = BitVec.ofNat 64 (d - 1 - argc) := by
    rw [r19, sext_pred' (by omega) (by omega), subw_nat (by omega) (by omega)]
  replace r12 : z2 12 = BitVec.ofInt 64 ((e.i.fc.nlocals : Int) + ((d - 1 - argc : Nat) : Int)) := by
    rw [r12, sext_pred' (by omega) (by omega), subw_nat (by omega) (by omega), addw_nat (by omega),
      ofNat_ofInt]; congr 1; push_cast; omega
  have hli := w_li (e := e) (Φ := Φ) (n := n - 6) (y := z2) (f := f)
    (s := { s with buf := s.buf ++ [encI 0 S5 0 A0 0x13] }) (rd := A1)
    (v := (e.i.fc.nlocals : Int) + ((d - 1 - argc : Nat) : Int)) (by omega) (by omega)
    ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ r11 r12 (by decide) (by omega) (by omega)
    (by simp only [List.length_append, List.length_singleton]; omega)
  unfold GSpec gP at hli
  iapply hli $$ [] [Hs Hos HS He HA HJC HF HX HM HD HB]
  · iframe Hc HR HΦ Hfi
  · iapply gW_close; unfold gR; rw [r2]
    iframe Hos HS He HA HJC HF HX HM HD HB
    iapply slots_mv (by bv_omega) $$ Hs
  iintro %y2 %⟨hcl, -⟩ HW
  rcarry hcl
  rw [exec_LI (show A1 < 32 by decide) _ (by omega) (by omega)]
  have hl1 := liCode_short A1 ((e.i.fc.nlocals : Int) + ((d - 1 - argc : Nat) : Int)) (by omega) (by omega)
  sl_steps Hc
  sl_step Hc
  sl_regs z3 hz3
  rcarry hz3
  have hli2 := w_li (e := e) (Φ := Φ) (n := n - 6) (y := z3) (f := f)
    (s := { s with
      buf := s.buf ++ [encI 0 S5 0 A0 0x13] ++
        liCode A1 ((e.i.fc.nlocals : Int) + ((d - 1 - argc : Nat) : Int)) }) (rd := A2)
    (v := (argc : Int)) (by omega) (by omega)
    ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by assumption)
    (by rw [← ofNat_ofInt]; assumption) (by decide) (by omega) (by omega)
    (by simp only [List.length_append, List.length_singleton]; omega)
  unfold GSpec gP at hli2
  iapply hli2 $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %y3 %⟨hcl, -⟩ HW
  rcarry hcl
  rw [exec_LI (show A2 < 32 by decide) _ (by omega) (by omega)]
  have hl2 := liCode_short A2 (argc : Int) (by omega) (by omega)
  sl_steps Hc
  sl_step Hc
  sl_regs z4 hz4
  rcarry hz4
  have hch := w_callHelper (e := e) (Φ := Φ) (n := n - 6) (y := z4) (f := f)
    (s := { s with
      buf := s.buf ++ [encI 0 S5 0 A0 0x13] ++
        liCode A1 ((e.i.fc.nlocals : Int) + ((d - 1 - argc : Nat) : Int)) ++ liCode A2 (argc : Int) })
    (h := H_CALL) (by omega) (by omega)
    ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by assumption) (by decide)
    (by simp only [List.length_append, List.length_singleton]; omega)
  unfold GSpec gP at hch
  iapply hch $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %y4 %⟨hcl, -⟩ HW
  rcarry hcl
  rw [exec_callHelper']
  sl_steps Hc
  all_goals try bv_omega
  sl_regs z5 hz5
  rcarry hz5
  have hc5 : GC e z5 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
  have hret : Clobbers y z5 callerSaved := by rret
  have hs := w_storeStack (e := e) (Φ := Φ) (n := n) (y := z5) (f := f) (rs := A0) (k := d - 1 - argc)
    (t := AT_UNKNOWN)
    (s := { s with buf := s.buf ++ callW e.i argc (d - 1 - argc) }) hn hn' hc5 (by rfacts; try rfl)
    (by assumption) (by rfacts; try rfl) (by decide) (by omega) hds (by decide)
    (by have := callW_len (i := e.i) (argc := argc) (k := d - 1 - argc) (by omega) (by omega)
        simp only [List.length_append]; omega)
  unfold GSpec gP at hs
  sl_step Hc
  iapply hs $$ [] [HW F0 F1 F2 F3 F4 F5]
  · iframe Hc HR HΦ Hfi
  · rw [r2]
    iapply (gW_push 6 (by omega) hn').2
    rw [show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl]
    isplitl [F0 F1 F2 F3 F4 F5]
    · rw [show y 2 + 18446744073709551568#64 + 48#64 = y 2 by bv_omega]
      iapply slots6_close (a := y 2 - 48#64); iframe F0
      isplitl [F1]; · iapply ptsN_mv (by bv_omega) $$ F1
      isplitl [F2]; · iapply ptsN_mv (by bv_omega) $$ F2
      isplitl [F3]; · iapply ptsN_mv (by bv_omega) $$ F3
      isplitl [F4]; · iapply ptsN_mv (by bv_omega) $$ F4
      iapply ptsN_mv (by bv_omega) $$ F5
    · iapply gW_congr (by bv_omega) (by simp only [callW, List.append_assoc]) $$ HW
  iintro %y5 %⟨hcl5, -⟩ HW
  rw [r1]
  iapply K $$ %y5 %⟨hret.trans hcl5, trivial⟩
  iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW

set_option maxHeartbeats 16000000 in
theorem w_newArray {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {m d : Nat}
    (hn : 44 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 m)
    (h12 : y 12 = BitVec.ofNat 64 d) (hk : m ≤ d) (hd : e.i.fc.nlocals + d < 2 ^ 20)
    (hds : d - m < s.stype.length) (hl : s.buf.length + 21 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_new_array#64 y f s (genNewArray m (d : Int)) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ HW K
  rw [exec_genNewArray hk (by omega) _ _ (by omega)]
  ihave #Hnl := gRo_nl $$ Hfi
  rw [← e.hfc]
  ihave ⟨Hf, HW⟩ := (gW_push 4 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, -⟩ := slots_succ.1 $$ Hf
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR
  icases HG with ⟨Hos, HS, He, HA, HJC, HF, HX, HM, HD, HB⟩
  rinit y
  have hsp0 := hc.sp
  have hj0 : e.j = y 10 := hc.r10.symm
  rw [hj0]
  sl_step Hc with HX
  all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc with Hnl
  all_goals try (have := e.hfp; bv_omega)
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z hz
  rcarry hz
  replace r9 : z 9 = BitVec.ofNat 64 (d - m) := by rw [r9, subw_nat hk (by omega)]
  replace h12 : z 12 = BitVec.ofInt 64 (((e.i.fc.nlocals : Int) + ((d - m : Nat) : Int)) * 8) := by
    rw [h12, subw_nat hk (by omega), addw_nat (by omega), ls_e2 (by omega), ofNat_ofInt]
    congr 1; push_cast; omega
  have hli := w_li (e := e) (Φ := Φ) (n := n - 4) (y := z) (f := f) (s := s) (rd := T0)
    (v := ((e.i.fc.nlocals : Int) + ((d - m : Nat) : Int)) * 8) (by omega) (by omega)
    ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ h11 h12 (by decide) (by omega) (by omega)
    (by omega)
  unfold GSpec gP at hli
  iapply hli $$ [] [Hs Hos HS He HA HJC HF HX HM HD HB]
  · iframe Hc HR HΦ Hfi
  · iapply gW_close; unfold gR; rw [r2, ← hj0]
    iframe Hos HS He HA HJC HF HX HM HD HB
    iapply slots_mv (by bv_omega) $$ Hs
  iintro %y1 %⟨hcl, -⟩ HW
  rcarry hcl
  rw [exec_LI (show T0 < 32 by decide) _ (by omega) (by omega)]
  have hl1 := liCode_short T0 (((e.i.fc.nlocals : Int) + ((d - m : Nat) : Int)) * 8) (by omega) (by omega)
  sl_steps Hc
  sl_step Hc
  sl_regs z2 hz2
  rcarry hz2
  have hp := w_put (e := e) (Φ := Φ) (n := n - 4) (y := z2) (f := f)
    (s := { s with buf := s.buf ++ liCode T0 (((e.i.fc.nlocals : Int) + ((d - m : Nat) : Int)) * 8) })
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by simp only [List.length_append]; omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %y2 %⟨hcl, -⟩ HW
  rcarry hcl
  simp only [exec_put]
  rw [show (0x548533#64 : BitVec 64).setWidth 32 = encR 0 T0 S1 0 A0 0x33 by decide]
  sl_steps Hc
  sl_step Hc
  sl_regs z3 hz3
  rcarry hz3
  have hli2 := w_li (e := e) (Φ := Φ) (n := n - 4) (y := z3) (f := f)
    (s := { s with
      buf := s.buf ++ liCode T0 (((e.i.fc.nlocals : Int) + ((d - m : Nat) : Int)) * 8) ++
        [encR 0 T0 S1 0 A0 0x33] }) (rd := A1)
    (v := (m : Int)) (by omega) (by omega)
    ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by assumption)
    (by rw [← ofNat_ofInt]; assumption) (by decide) (by omega) (by omega)
    (by simp only [List.length_append, List.length_singleton]; omega)
  unfold GSpec gP at hli2
  iapply hli2 $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %y3 %⟨hcl, -⟩ HW
  rcarry hcl
  rw [exec_LI (show A1 < 32 by decide) _ (by omega) (by omega)]
  have hl2 := liCode_short A1 (m : Int) (by omega) (by omega)
  sl_steps Hc
  sl_step Hc
  sl_regs z4 hz4
  rcarry hz4
  have hch := w_callHelper (e := e) (Φ := Φ) (n := n - 4) (y := z4) (f := f)
    (s := { s with
      buf := s.buf ++ liCode T0 (((e.i.fc.nlocals : Int) + ((d - m : Nat) : Int)) * 8) ++
        [encR 0 T0 S1 0 A0 0x33] ++ liCode A1 (m : Int) })
    (h := H_NEW_ARRAY) (by omega) (by omega)
    ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by assumption) (by decide)
    (by simp only [List.length_append, List.length_singleton]; omega)
  unfold GSpec gP at hch
  iapply hch $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %y4 %⟨hcl, -⟩ HW
  rcarry hcl
  rw [exec_callHelper']
  sl_steps Hc
  all_goals try bv_omega
  sl_regs z5 hz5
  rcarry hz5
  have hc5 : GC e z5 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
  have hret : Clobbers y z5 callerSaved := by rret
  have hs := w_storeStack (e := e) (Φ := Φ) (n := n) (y := z5) (f := f) (rs := A0) (k := d - m)
    (t := AT_UNKNOWN)
    (s := { s with buf := s.buf ++ newArrW e.i m (d - m) }) hn hn' hc5 (by rfacts; try rfl)
    (by assumption) (by rfacts; try rfl) (by decide) (by omega) hds (by decide)
    (by have := newArrW_len (i := e.i) (m := m) (k := d - m) (by omega) (by omega)
        simp only [List.length_append]; omega)
  unfold GSpec gP at hs
  sl_step Hc
  iapply hs $$ [] [HW F0 F1 F2 F3]
  · iframe Hc HR HΦ Hfi
  · rw [r2]
    iapply (gW_push 4 (by omega) hn').2
    rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
    isplitl [F0 F1 F2 F3]
    · rw [show y 2 + 18446744073709551584#64 + 32#64 = y 2 by bv_omega]
      iapply slots4_close (a := y 2); iframe F0
      isplitl [F1]; · iapply ptsN_mv (by bv_omega) $$ F1
      isplitl [F2]; · iapply ptsN_mv (by bv_omega) $$ F2
      iapply ptsN_mv (by bv_omega) $$ F3
    · iapply gW_congr (by bv_omega) (by simp only [newArrW, List.append_assoc, List.singleton_append]) $$ HW
  iintro %y5 %⟨hcl5, -⟩ HW
  rw [r1]
  iapply K $$ %y5 %⟨hret.trans hcl5, trivial⟩
  iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW

set_option maxHeartbeats 16000000 in
theorem w_return {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {d : Nat}
    (hn : 44 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 d) (hd1 : 1 ≤ d)
    (hd : e.i.fc.nlocals + d < 2 ^ 20) (hep : s.epilogue < 2 ^ 28) (hl : s.buf.length + 21 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_return#64 y f s (genReturn (d : Int)) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ HW K
  rw [exec_genReturn hd1 (by omega) _ _ (by omega)]
  have hlx := ldx_len' A0 S1 (((e.i.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) * 8) (by omega) (by omega)
  ihave ⟨Hf, HW⟩ := (gW_push 4 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, -⟩ := slots_succ.1 $$ Hf
  rinit y
  have hsp0 := hc.sp
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have h12 : z 12 = BitVec.ofNat 64 (d - 1) := by rw [r12, sext_pred' hd1 (by omega)]
  have hp := w_ldstack (e := e) (Φ := Φ) (n := n - 4) (y := z) (f := f) (s := s) (rd := A0) (k := d - 1)
    (by omega) (by omega) hc (by assumption) h12 (by decide) (by omega) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rw [r2]; bv_omega) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  rcarry hcl
  ihave HW := gW_congr (s' := { s with
      buf := s.buf ++ ldxCode A0 S1 (((e.i.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) * 8) })
    rfl (by rw [loadStack_exec, exec_LDX (by decide) (by decide) _ (by omega) (by omega)]) $$ HW
  sl_steps Hc
  sl_step Hc
  sl_regs z2 hz2
  rcarry hz2
  have hp1 := w_put (e := e) (Φ := Φ) (n := n - 4) (y := z2) (f := f)
    (s := { s with buf := s.buf ++ ldxCode A0 S1 (((e.i.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) * 8) })
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by simp only [List.length_append]; omega)
  unfold GSpec gP at hp1
  iapply hp1 $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %y2 %⟨hcl, -⟩ HW
  rcarry hcl
  simp only [exec_put]
  rw [show (11189283#64 : BitVec 64).setWidth 32 = encS F_RET A0 S5 3 0x23 by decide]
  sl_steps Hc
  sl_step Hc
  sl_regs z3 hz3
  rcarry hz3
  have hp2 := w_put (e := e) (Φ := Φ) (n := n - 4) (y := z3) (f := f)
    (s := { s with
      buf := s.buf ++ ldxCode A0 S1 (((e.i.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) * 8) ++
        [encS F_RET A0 S5 3 0x23] })
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by simp only [List.length_append, List.length_singleton]; omega)
  unfold GSpec gP at hp2
  iapply hp2 $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %y3 %⟨hcl, -⟩ HW
  rcarry hcl
  simp only [exec_put]
  rw [show (1299#64 : BitVec 64).setWidth 32 = encI 0 ZERO 0 A0 0x13 by decide]
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jDE
  icases HG with ⟨Hos, HS, He, HA, HJC, HF, HX, HM, ⟨HDe, HEp⟩, HB⟩
  sl_steps Hc
  sl_step Hc with HEp
  all_goals try (have := e.hj; bv_omega)
  sl_steps Hc
  sl_regs z4 hz4
  rcarry hz4
  have hp3 := w_put (e := e) (Φ := Φ) (n := n - 4) (y := z4) (f := f)
    (s := { s with
      buf := s.buf ++ ldxCode A0 S1 (((e.i.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) * 8) ++
        [encS F_RET A0 S5 3 0x23] ++ [encI 0 ZERO 0 A0 0x13] })
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by simp only [List.length_append, List.length_singleton]; omega)
  unfold GSpec gP at hp3
  iapply hp3 $$ [] [Hs Hos HS He HA HJC HF HX HM HDe HEp HB]
  · iframe Hc HR HΦ Hfi
  · iapply gW_close; unfold gR jDE; rw [r2]
    iframe Hos HS He HA HJC HF HX HM HDe HEp HB
    iapply slots_mv (by bv_omega) $$ Hs
  iintro %y4 %⟨hcl, -⟩ HW
  rcarry hcl
  simp only [exec_put]
  rw [show (111#64 : BitVec 64).setWidth 32 = encJ 0 ZERO by decide]
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  ihave ⟨Hlen, HJk⟩ := jBuf_len _ _ $$ HJ
  sl_step Hc with Hlen
  all_goals try (have := e.hj; bv_omega)
  sl_steps Hc
  all_goals try bv_omega
  sl_regs z5 hz5
  rcarry hz5
  have hb : s.buf ++ ldxCode A0 S1 (((e.i.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) * 8) ++
      [encS F_RET A0 S5 3 0x23] ++ [encI 0 ZERO 0 A0 0x13] ++ [encJ 0 ZERO] =
      s.buf ++ rtnW e.i.fc.nlocals (d - 1) := by
    simp only [rtnW, List.append_assoc, List.cons_append, List.nil_append]
  have hrl : (rtnW e.i.fc.nlocals (d - 1)).length ≤ 7 := by
    simp only [rtnW, List.length_append, List.length_cons, List.length_nil]; omega
  have hrl1 : 1 ≤ (rtnW e.i.fc.nlocals (d - 1)).length := by
    simp only [rtnW, List.length_append, List.length_cons, List.length_nil]; omega
  rw [hb] at r11
  rw [hb]
  replace r11 : z5 11 = BitVec.ofNat 64 (s.buf.length + (rtnW e.i.fc.nlocals (d - 1)).length - 1) := by
    rw [r11, List.length_append, sext_ofNat (by omega), sext_pred' (by omega) (by omega)]
  replace r12 : z5 12 = BitVec.ofNat 64 s.epilogue := by rw [r12, sext_ofNat (by omega)]
  sl_step Hc
  have hret : Clobbers y z5 callerSaved := by rret
  have hpt := w_patch (e := e) (Φ := Φ) (n := n) (y := z5) (f := f)
    (s := { s with buf := s.buf ++ rtnW e.i.fc.nlocals (d - 1) }) hn'
    ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ r11 r12
    (by simp only [List.length_append]; omega) hep
  ihave HJ := HJk $$ Hlen
  iapply gspec_tail hret (by rfacts) (by rfacts; bv_omega) hpt $$ [] [Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB F0 F1 F2 F3] K
  · unfold gP; iframe Hc HR HΦ Hfi
  · iapply (gW_push 4 (by omega) hn').2
    rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
    isplitl [F0 F1 F2 F3]
    · iapply slots4_close (a := y 2); iframe F0
      isplitl [F1]; · iapply ptsN_mv (by bv_omega) $$ F1
      isplitl [F2]; · iapply ptsN_mv (by bv_omega) $$ F2
      iapply ptsN_mv (by bv_omega) $$ F3
    iapply gW_close
    unfold gR jCore
    dsimp only
    iframe Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB
    isplitl [Hs]
    · iapply slots_mv (by bv_omega) $$ Hs
    ipureintro; tl_close

end SafeJIT.Jit
