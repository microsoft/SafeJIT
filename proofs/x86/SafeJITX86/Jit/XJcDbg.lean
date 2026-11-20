import SafeJITX86.Jit.XJcDbgLine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! # `jit_compile`'s debugging output after a successful compilation (`xjc_dbg`) -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

theorem xjd_i32_len (vs : List (BitVec 32)) : (xjI32 vs).length = 4 * vs.length := by
  induction vs <;> simp_all [xjI32]; try omega

theorem xjd_i32_set (vs : List (BitVec 32)) (n : Nat) (w : BitVec 32) (h : n < vs.length) :
    xjI32 (vs.set n w) = (xjI32 vs).take (4 * n) ++ bytesOf 4 w ++ (xjI32 vs).drop (4 * n + 4) := by
  induction vs generalizing n with
  | nil => simp at h
  | cons v vs ih =>
    cases n with
    | zero => simp [xjI32]
    | succ n =>
      simp only [List.set_cons_succ, List.length_cons] at h ⊢
      have := ih n (by omega)
      simp only [xjI32, List.flatMap_cons] at this ⊢
      rw [this]
      have hv : (bytesOf 4 v).length = 4 := by simp [bytesOf]
      rw [show 4 * (n + 1) = (bytesOf 4 v).length + 4 * n by omega,
        show (bytesOf 4 v).length + 4 * n + 4 = (bytesOf 4 v).length + (4 * n + 4) by omega,
        List.take_append, List.drop_append]
      simp only [List.take_of_length_le (show (bytesOf 4 v).length ≤ (bytesOf 4 v).length + 4 * n by omega),
        List.drop_of_length_le (show (bytesOf 4 v).length ≤ (bytesOf 4 v).length + (4 * n + 4) by omega)]
      simp

theorem xjd_pmS (vs : List (BitVec 32)) (n : Nat) (h : n < vs.length) (a : Addr) :
    bytesAt a rwPerm (xjI32 vs) ⊣⊢ bytesAt a rwPerm ((xjI32 vs).take (4 * n)) ∗
      bytesAt (a + BitVec.ofNat 64 (4 * n)) rwPerm (bytesOf 4 (vs.getD n 0)) ∗
      bytesAt (a + BitVec.ofNat 64 (4 * n + 4)) rwPerm ((xjI32 vs).drop (4 * n + 4)) := by
  have e : xjI32 vs = (xjI32 vs).take (4 * n) ++ bytesOf 4 (vs.getD n 0) ++ (xjI32 vs).drop (4 * n + 4) := by
    rw [← xjd_i32_set vs n _ h]
    congr 1
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  have M := bytesQ_set_word (dq := .own 1) (p := rwPerm) (xjI32 vs) (4 * n) 4 a (vs.getD n 0)
    (by rw [xjd_i32_len]; omega)
  rw [← e, ptsN_eq_bytes] at M
  exact M.symm

omit G HG in
theorem xjd_jle (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = 1#1 ∨
      BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb ≠
        BitVec.ofBool ((BitVec.ofNat 32 a).ssubOverflow (BitVec.ofNat 32 b))) ↔ a ≤ b := by
  have h : ∀ x y : BitVec 32, x < 0x80000000#32 → y < 0x80000000#32 →
      ((BitVec.ofBool (x - y == 0) = 1#1 ∨ BitVec.ofBool (x - y).msb ≠ BitVec.ofBool (x.ssubOverflow y)) ↔
        x ≤ y) := by
    intro x y; bv_decide
  rw [h _ _ (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega), BitVec.le_def]
  simp only [BitVec.toNat_ofNat]; omega

omit G HG in
theorem xjd_oi (w : Int) (h : 0 ≤ w) : BitVec.ofInt 32 w = BitVec.ofNat 32 w.toNat := by
  have e := BitVec.ofInt_natCast 32 w.toNat
  rw [Int.toNat_of_nonneg h] at e
  exact e

omit G HG in
theorem xjd_msb (w : Int) (h : -1 ≤ w ∧ w < 2 ^ 31) : (BitVec.ofInt 32 w).msb = decide (w < 0) := by
  rcases (by omega : w = -1 ∨ 0 ≤ w) with rfl | h0
  · decide
  · rw [xjd_oi w h0, BitVec.msb_eq_decide]; simp; omega

omit G HG in
theorem xjd_shl2 (n : Nat) (h : n < 2 ^ 31) :
    BitVec.ofNat 64 n <<< 2#2 = BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

set_option maxRecDepth 200000 in
/-- `0x410291` → `0x40ed36`: restore `rbp`, `r15`, `r12`. -/
theorem xjd_exit {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {S pmp r15 R : Addr}
    (hcfg : Cfg f) (hrip : f .RIP = 0x410291#64) (h4 : (f .GPR)[4]! = S) :
    ⊢ □ rtCtx pm -∗ bytesAt (S + 0x30#64) rwPerm (bytesOf 8 pmp) -∗ bytesAt (S + 0x40#64) rwPerm (bytesOf 8 r15) -∗
      bytesAt (S + 0x48#64) rwPerm (bytesOf 8 R) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40ed36#64 ∧ (f' .GPR)[4]! = S ∧ (f' .GPR)[5]! = pmp ∧
          (f' .GPR)[12]! = R ∧ (f' .GPR)[15]! = r15⌝ -∗
        bytesAt (S + 0x30#64) rwPerm (bytesOf 8 pmp) -∗ bytesAt (S + 0x40#64) rwPerm (bytesOf 8 r15) -∗
        bytesAt (S + 0x48#64) rwPerm (bytesOf 8 R) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC H30 H40 H48 K
  ihave #Ht := SafeJIT.X86.Sep.rtCtx_text $$ HC
  ihave #Hc := xjd_dc $$ Ht
  generalize hG : f .GPR = G0 at *
  xstep Hc with H30 (v := pmp)
  all_goals try (rw [h4]; mside)
  xstep Hc with H40 (v := r15)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4]; mside)
  all_goals try (rw [h4]; mside)
  xstep Hc with H48 (v := R)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4]; mside)
  all_goals try (rw [h4]; mside)
  xstep Hc
  iapply K $$ %f [] H30 H40 H48
  ipureintro; rw [hgpr]
  simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  exact ⟨hcfg, hrip, h4, by trivial, by trivial, by trivial⟩

variable [SafeJIT.Holds fprintf_spec.Stmt] [SafeJIT.Holds fputc_spec.Stmt] [SafeJIT.Holds fwrite_spec.Stmt]
  [SafeJIT.Holds xh_strategy_spec.Stmt] [SafeJIT.Holds disasm_insn_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x410020`: the loop over `pc ≤ len` (`r11 = pc`, `r10d = start`, `eax = len`). -/
theorem xjd_loop {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm pq : Perm} {S pe p v pmp R r15 : Addr}
    {fi : FnInfo} {C : List Byte} {P : List Int} {K nj pc st : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x410020#64) (h4 : (f .GPR)[4]! = S)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 fi.fc.len) (h10 : (f .GPR)[10]!.setWidth 32 = BitVec.ofNat 32 st)
    (h11 : (f .GPR)[11]! = BitVec.ofNat 64 pc) (h13 : (f .GPR)[13]! = pe) (h14 : (f .GPR)[14]! = v)
    (h15 : (f .GPR)[15]! = p) (hpcl : pc ≤ fi.fc.len) (hst : st ≤ C.length)
    (hal : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hKd : diWx nj + 1 ≤ K) (hK1 : 197 ≤ K)
    (hpq : pq.r = true) (hC : C.length < 2 ^ 29) (hP : P.length = fi.fc.len) (hL : fi.fc.len ≤ 65535)
    (hPv : ∀ (t : Nat) (w : Int), P[t]? = some w → 0 ≤ w → w ≤ C.length ∧ 0 ≤ fi.fc.depthAt t)
    (hP1 : ∀ w ∈ P, -1 ≤ w ∧ w < 2 ^ 31) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ objAt p (.fn fi) -∗
      □ bytesQ v .discard pq C -∗ bytesAt pmp rwPerm (xjI32 (P.map (BitVec.ofInt 32))) -∗
      slots S 1 -∗ slots (S + 8#64) 1 -∗ slots (S + 0x18#64) 1 -∗ slots (S + 0x20#64) 1 -∗
      slots (S + 0x28#64) 1 -∗ bytesAt (S + 0x30#64) rwPerm (bytesOf 8 pmp) -∗
      bytesAt (S + 0x3c#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 C.length)) -∗
      bytesAt (S + 0x40#64) rwPerm (bytesOf 8 r15) -∗ bytesAt (S + 0x48#64) rwPerm (bytesOf 8 R) -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40ed36#64 ∧ (f' .GPR)[4]! = S ∧ (f' .GPR)[5]! = pmp ∧
          (f' .GPR)[12]! = R ∧ (f' .GPR)[15]! = r15⌝ -∗
        bytesAt pmp rwPerm (xjI32 (P.map (BitVec.ofInt 32))) -∗
        slots S 1 -∗ slots (S + 8#64) 1 -∗ slots (S + 0x18#64) 1 -∗ slots (S + 0x20#64) 1 -∗
        slots (S + 0x28#64) 1 -∗ bytesAt (S + 0x30#64) rwPerm (bytesOf 8 pmp) -∗
        bytesAt (S + 0x3c#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 C.length)) -∗
        bytesAt (S + 0x40#64) rwPerm (bytesOf 8 r15) -∗ bytesAt (S + 0x48#64) rwPerm (bytesOf 8 R) -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨n, hn⟩ : ∃ n, fi.fc.len + 1 - pc = n := ⟨_, rfl⟩
  induction n using Nat.strongRecOn generalizing f pc st with
  | ind n IH =>
  have tail : ∀ (g : Regs) (st' : Nat), Cfg g → g .RIP = 0x410284#64 → (g .GPR)[4]! = S →
      (g .GPR)[0]! = BitVec.ofNat 64 fi.fc.len → (g .GPR)[10]!.setWidth 32 = BitVec.ofNat 32 st' →
      st' ≤ C.length → (g .GPR)[11]! = BitVec.ofNat 64 pc → (g .GPR)[13]! = pe → (g .GPR)[14]! = v →
      (g .GPR)[15]! = p → pc < fi.fc.len →
      ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ objAt p (.fn fi) -∗
      □ bytesQ v .discard pq C -∗ bytesAt pmp rwPerm (xjI32 (P.map (BitVec.ofInt 32))) -∗
      slots S 1 -∗ slots (S + 8#64) 1 -∗ slots (S + 0x18#64) 1 -∗ slots (S + 0x20#64) 1 -∗
      slots (S + 0x28#64) 1 -∗ bytesAt (S + 0x30#64) rwPerm (bytesOf 8 pmp) -∗
      bytesAt (S + 0x3c#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 C.length)) -∗
      bytesAt (S + 0x40#64) rwPerm (bytesOf 8 r15) -∗ bytesAt (S + 0x48#64) rwPerm (bytesOf 8 R) -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40ed36#64 ∧ (f' .GPR)[4]! = S ∧ (f' .GPR)[5]! = pmp ∧
          (f' .GPR)[12]! = R ∧ (f' .GPR)[15]! = r15⌝ -∗
        bytesAt pmp rwPerm (xjI32 (P.map (BitVec.ofInt 32))) -∗
        slots S 1 -∗ slots (S + 8#64) 1 -∗ slots (S + 0x18#64) 1 -∗ slots (S + 0x20#64) 1 -∗
        slots (S + 0x28#64) 1 -∗ bytesAt (S + 0x30#64) rwPerm (bytesOf 8 pmp) -∗
        bytesAt (S + 0x3c#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 C.length)) -∗
        bytesAt (S + 0x40#64) rwPerm (bytesOf 8 r15) -∗ bytesAt (S + 0x48#64) rwPerm (bytesOf 8 R) -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
    intro g st' hcfg hrip h4 h0 h10 hst' h11 h13 h14 h15 hpc
    iintro #HC #HΦ #Hpe #Ho #HCv HP H0 H8 H18 H20 H28 H30 H3c H40 H48 Hs HW Hg Hj K
    ihave #Ht := SafeJIT.X86.Sep.rtCtx_text $$ HC
    ihave #Hc := xjd_dc $$ Ht
    generalize hG : g .GPR = G0 at *
    xstep Hc
    xstep Hc
    xstep Hc
    have e4 : (f .GPR)[4]! = S := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
    split at hrip <;> rename_i hb
    · iapply IH _ (by omega : fi.fc.len + 1 - (pc + 1) < n) (f := f) (pc := pc + 1) (st := st') hcfg hrip e4
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h0)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h10)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h11]
            apply BitVec.eq_of_toNat_eq; simp; try omega)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h13)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h14)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h15)
        (by omega) hst' rfl $$ HC HΦ Hpe Ho HCv HP H0 H8 H18 H20 H28 H30 H3c H40 H48 Hs HW Hg Hj K
    · iapply xjd_exit (pmp := pmp) (r15 := r15) (R := R) hcfg hrip e4 $$ HC H30 H40 H48
      iintro %f' %hf' H30 H40 H48
      iapply K $$ %f' [] HP H0 H8 H18 H20 H28 H30 H3c H40 H48 Hs HW Hg Hj
      ipureintro; exact hf'
  iintro #HC #HΦ #Hpe #Ho #HCv HP H0 H8 H18 H20 H28 H30 H3c H40 H48 Hs HW Hg Hj K
  ihave #Ht := SafeJIT.X86.Sep.rtCtx_text $$ HC
  ihave #Hc := xjd_dc $$ Ht
  ihave %hpm := rtCtx_pm $$ HC
  ihave ⟨-, #O40, -, -⟩ := xjd_objAt_f $$ Ho
  generalize hG : f .GPR = G0 at *
  have b11 : gpr32 f 11 = BitVec.ofNat 32 pc := by
    simp only [gpr32, hG, h11]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [b11, xjd_zx pc (by omega)] at hgpr
  have c11 : gpr32 f 11 = BitVec.ofNat 32 pc := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h11]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have c0 : gpr32 f 0 = BitVec.ofNat 32 fi.fc.len := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h0]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  xstep Hc
  have q4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have q10 : (f .GPR)[10]!.setWidth 32 = BitVec.ofNat 32 st := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h10
  have q11 : (f .GPR)[11]! = BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h11
  have q12 : (f .GPR)[12]! = BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have q13 : (f .GPR)[13]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h13
  have q14 : (f .GPR)[14]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h14
  have q15 : (f .GPR)[15]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h15
  have q0 : (f .GPR)[0]! = BitVec.ofNat 64 fi.fc.len := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h0
  split at hrip <;> rename_i hb
  all_goals rw [c11, c0] at hb
  all_goals clear hgpr b11 c11 c0
  all_goals generalize hG1 : f .GPR = G1 at *
  all_goals rw [xjd_jle _ _ (by omega) (by omega)] at hb
  case isTrue =>
    have hpe' : pc = fi.fc.len := by omega
    clear hzf hsf hpf hcf hof
    ihave ⟨%x0, %y0, H0a, H0b⟩ := xjd_s2h $$ H0
    xstep Hc with H3c (v := BitVec.ofNat 32 C.length)
    all_goals try (rw [q4]; pside)
    have d0 : gpr32 f 0 = BitVec.ofNat 32 C.length := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp; try omega
    xstep Hc with H0a writes (bytesOf 4 (BitVec.ofNat 32 C.length))
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [q4])
    all_goals try rw [q4]
    all_goals try rw [d0]
    all_goals try pside
    xstep Hc
    iapply xjd_rows (pc := pq) (C := C) (K := K) (st := st) (e := C.length) (q := pc) (p := p) hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q4)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q13)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q14)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q15)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q10)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q11)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q12)
      hst (le_refl _) hC (by omega) hal hK hK1 hpq $$ HC Hpe HCv H0a H8 H18 H20 H28 Hs HW
    iintro %f1 %⟨hc1, hr1, h41, h111, h121, h131, h141, h151⟩ H0a H8 H18 H20 H28 Hs HW
    have d12 : gpr32 f1 12 = BitVec.ofNat 32 fi.fc.len := by
      simp only [gpr32, h121, ← hpe']; apply BitVec.eq_of_toNat_eq; simp; try omega
    clear hgpr hzf hsf hpf hcf hof
    generalize hG2 : f1 .GPR = G2 at *
    xstep Hc with O40 (v := BitVec.ofNat 32 fi.fc.len)
    all_goals try (rw [h151]; pside)
    xstep Hc
    split at hrip <;> rename_i hb2
    · iapply xjd_exit (pmp := pmp) (r15 := r15) (R := R) hcfg hrip (by rw [hgpr]; exact h41) $$ HC H30 H40 H48
      iintro %f' %hf' H30 H40 H48
      ihave H0 : slots S 1 $$ [H0a H0b]
      · iapply xjd_h2s; isplitl [H0a]
        · iexact H0a
        · iexact H0b
      iapply K $$ %f' [] HP H0 H8 H18 H20 H28 H30 H3c H40 H48 Hs HW Hg Hj
      ipureintro; exact hf'
    · exfalso; rw [d12] at hb2; simp at hb2
  have hpc : pc < fi.fc.len := by omega
  obtain ⟨w, hw⟩ : ∃ w, P[pc]? = some w := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hwP := hP1 w (List.mem_of_getElem? hw)
  have hv : (P.map (BitVec.ofInt 32)).getD pc 0 = BitVec.ofInt 32 w := by
    simp [List.getD_eq_getElem?_getD, hw]
  ihave ⟨HPa, HPe, HPb⟩ := (xjd_pmS (P.map (BitVec.ofInt 32)) pc (by simp; omega) pmp).1 $$ HP
  rw [hv]
  ihave ⟨%x0, %y0, H0a, H0b⟩ := xjd_s2h $$ H0
  xstep Hc with H30 (v := pmp)
  all_goals try (rw [q4]; mside)
  xstep Hc with HPe (v := BitVec.ofInt 32 w)
  all_goals try (rw [q11, xjd_shl2 pc (by omega)]; pside)
  have d1 : gpr32 f 1 = BitVec.ofInt 32 w := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with H0a writes (bytesOf 4 (BitVec.ofInt 32 w))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [q4])
  all_goals try rw [q4]
  all_goals try rw [d1]
  all_goals try pside
  have d2 : gpr32 f 1 = BitVec.ofInt 32 w := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  xstep Hc
  rw [d2, xjd_msb w hwP] at hrip
  have p4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q4
  have p0 : (f .GPR)[0]! = BitVec.ofNat 64 fi.fc.len := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q0
  have p10 : (f .GPR)[10]!.setWidth 32 = BitVec.ofNat 32 st := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q10
  have p11 : (f .GPR)[11]! = BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q11
  have p12 : (f .GPR)[12]! = BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q12
  have p13 : (f .GPR)[13]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q13
  have p14 : (f .GPR)[14]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q14
  have p15 : (f .GPR)[15]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q15
  clear hgpr
  split at hrip <;> rename_i hb3
  · ihave H0 : slots S 1 $$ [H0a H0b]
    · iapply xjd_h2s; isplitl [H0a]
      · iexact H0a
      · iexact H0b
    ihave HP := (xjd_pmS (P.map (BitVec.ofInt 32)) pc (by simp; omega) pmp).2 $$ [HPa HPe HPb]
    · isplitl [HPa]
      · iexact HPa
      isplitl [HPe]
      · rw [hv]; iexact HPe
      · iexact HPb
    iapply tail f st hcfg hrip p4 p0 p10 hst p11 p13 p14 p15 hpc $$ HC HΦ Hpe Ho HCv HP H0 H8 H18 H20 H28 H30 H3c H40 H48 Hs HW Hg Hj K
  have hw0 : 0 ≤ w := by
    refine Classical.byContradiction fun hc => hb3 ?_
    simp [show w < 0 by omega]
  obtain ⟨heC, hd⟩ := hPv pc w hw hw0
  rw [xjd_oi w hw0]
  have heC' : w.toNat ≤ C.length := by omega
  iapply xjd_rows (pc := pq) (C := C) (K := K) (st := st) (e := w.toNat) (q := pc) (p := p) hcfg hrip
    p4 p13 p14 p15 p10 p11 p12 hst heC' hC (by omega) hal hK hK1 hpq $$ HC Hpe HCv H0a H8 H18 H20 H28 Hs HW
  iintro %f1 %⟨hc1, hr1, h41, h111, h121, h131, h141, h151⟩ H0a H8 H18 H20 H28 Hs HW
  generalize hG2 : f1 .GPR = G2 at *
  xstep Hc with O40 (v := BitVec.ofNat 32 fi.fc.len)
  all_goals try (rw [h151]; pside)
  xstep Hc
  have ee4 : (f .GPR)[4]! = S := by rw [hgpr]; exact h41
  have ee11 : (f .GPR)[11]! = BitVec.ofNat 64 pc := by rw [hgpr]; exact h111
  have ee13 : (f .GPR)[13]! = pe := by rw [hgpr]; exact h131
  have ee14 : (f .GPR)[14]! = v := by rw [hgpr]; exact h141
  have ee15 : (f .GPR)[15]! = p := by rw [hgpr]; exact h151
  clear hgpr
  split at hrip <;> rename_i hb2
  · iapply xjd_exit (pmp := pmp) (r15 := r15) (R := R) hcfg hrip ee4 $$ HC H30 H40 H48
    iintro %f' %hf' H30 H40 H48
    ihave H0 : slots S 1 $$ [H0a H0b]
    · iapply xjd_h2s; isplitl [H0a]
      · iexact H0a
      · iexact H0b
    ihave HP := (xjd_pmS (P.map (BitVec.ofInt 32)) pc (by simp; omega) pmp).2 $$ [HPa HPe HPb]
    · isplitl [HPa]
      · iexact HPa
      isplitl [HPe]
      · rw [hv, xjd_oi w hw0]; iexact HPe
      · iexact HPb
    iapply K $$ %f' [] HP H0 H8 H18 H20 H28 H30 H3c H40 H48 Hs HW Hg Hj
    ipureintro; exact hf'
  iapply xjd_ins (pc := pc) (e := w.toNat) (fi := fi) (nj := nj) (K := K) hcfg hrip ee4 ee11 ee13 ee15 hpc hL hd
    hal hK hKd hK1 $$ HC HΦ Hpe Ho H0a H8 H18 Hs HW Hg Hj
  iintro %g %⟨hcg, hrg, hg4, hg0, hg10, hg11, hg13, hg14, hg15⟩ H0a H8 H18 Hs HW Hg Hj
  ihave H0 : slots S 1 $$ [H0a H0b]
  · iapply xjd_h2s; isplitl [H0a]
    · iexact H0a
    · iexact H0b
  ihave HP := (xjd_pmS (P.map (BitVec.ofInt 32)) pc (by simp; omega) pmp).2 $$ [HPa HPe HPb]
  · isplitl [HPa]
    · iexact HPa
    isplitl [HPe]
    · rw [hv, xjd_oi w hw0]; iexact HPe
    · iexact HPb
  iapply tail g w.toNat hcg hrg hg4 hg0 hg10 heC' hg11 hg13 (by rw [hg14]; exact ee14) hg15 hpc $$
    HC HΦ Hpe Ho HCv HP H0 H8 H18 H20 H28 H30 H3c H40 H48 Hs HW Hg Hj K

omit G HG in
theorem xjd_msbN (n : Nat) (h : n < 2 ^ 31) : (BitVec.ofNat 32 n).msb = false := by
  rw [BitVec.msb_eq_decide]; simp; omega

omit HG in
theorem xjd_sl4 {a b c d : Addr} (hb : b = a + 8#64) (hc : c = a + 16#64) (hd : d = a + 24#64) :
    slots a 4 ⊣⊢ slots a 1 ∗ slots b 1 ∗ slots c 1 ∗ slots d 1 :=
  (slots_split (b := b) 1 3 (by rw [hb])).trans (sep_congr .rfl
    ((slots_split (a := b) (b := c) 1 2 (by subst hb hc; bv_omega)).trans (sep_congr .rfl
      (slots_split (a := c) (b := d) 1 1 (by subst hc hd; bv_omega)))))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
/-- `0x40ffae` → `0x40ed36`: `opt.dump_jit`'s listing. -/
theorem xjd_dump {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {Ee : Addr} {ob : List Byte}
    {S p pmp R v : Addr} {fi : FnInfo} {pq : Perm} {C : List Byte} {P : List Int} {gt : BitVec 32}
    {nj K : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40ffae#64) (hS : (f .GPR)[4]! = S) (h5 : (f .GPR)[5]! = pmp)
    (h10 : (f .GPR)[10]!.setWidth 32 = 0#32) (h12 : (f .GPR)[12]! = R)
    (hal : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hKd : diWx nj + 1 ≤ K) (hK1 : 197 ≤ K)
    (hpq : pq.r = true) (hC : C.length < 2 ^ 29) (hP : P.length = fi.fc.len) (hL : fi.fc.len ≤ 65535)
    (hPv : ∀ (t : Nat) (w : Int), P[t]? = some w → 0 ≤ w → w ≤ C.length ∧ 0 ≤ fi.fc.depthAt t)
    (hP1 : ∀ w ∈ P, -1 ≤ w ∧ w < 2 ^ 31) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ vmRo Ee ob -∗ □ objAt p (.fn fi) -∗ □ ptsN R .discard rwPerm 8 v -∗
      □ bytesQ v .discard pq C -∗ bytesAt pmp rwPerm (xjI32 (P.map (BitVec.ofInt 32))) -∗
      xjdFr S p C.length gt -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗
      joinSt nj -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40ed36#64 ∧ (f' .GPR)[4]! = S ∧ (f' .GPR)[5]! = pmp ∧
          (f' .GPR)[12]! = R ∧ (f' .GPR)[15]! = (f .GPR)[15]!⌝ -∗
        bytesAt pmp rwPerm (xjI32 (P.map (BitVec.ofInt 32))) -∗ xjdFr S p C.length gt -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #HRo #Ho #HRv #HCv HP HF Hs HW Hg Hj K
  ihave #Ht := SafeJIT.X86.Sep.rtCtx_text $$ HC
  ihave #Hc := xjd_dc $$ Ht
  ihave %hpm := rtCtx_pm $$ HC
  ihave #O := xjd_ro 13 (by decide) $$ HRo
  rw [ptsN_eq_bytes 1 (&opt#64 + BitVec.ofNat 64 13)]
  obtain ⟨r15, h15⟩ : ∃ r, (f .GPR)[15]! = r := ⟨_, rfl⟩
  rw [h15]
  generalize hG : f .GPR = G0 at *
  xstep Hc with O (v := ob.getD 13 0)
  all_goals try pside
  xstep Hc
  split at hrip <;> rename_i hb
  case isTrue =>
    iapply K $$ %f [] HP HF Hs HW Hg Hj
    ipureintro; exact ⟨hcfg, hrip, by rw [hgpr]; exact ⟨hS, h5, h12, h15⟩⟩
  rw [← hgpr] at hS h5 h10 h12 h15
  clear hzf hsf hpf hcf hof hb hgpr
  generalize hG1 : f .GPR = G1 at *
  unfold xjdFr
  icases HF with ⟨H0, H8, H18, H3c, H40, H60, H19c⟩
  rw [ptsN_eq_bytes 4 (S + 0x3c#64), ptsN_eq_bytes 8 (S + 0x60#64), ptsN_eq_bytes 4 (S + 0x19c#64)]
  ihave ⟨%nm, %pn, %s, %⟨hpn, hnm, h0s, hsn⟩, #Hn, #Hs'⟩ := xjd_objAt_name $$ Ho
  ihave ⟨-, #O40, -, -⟩ := xjd_objAt_f $$ Ho
  ihave ⟨%pe, #Hpe, HW⟩ := rtWorld_errP $$ HW
  ihave #Hnb := (show ptsN (p + 8#64) .discard rwPerm 8 nm ⊢ bytesQ (p + 8#64) .discard rwPerm (bytesOf 8 nm) by
    rw [ptsN_eq_bytes]) $$ Hn
  ihave #Hpb := (show ptsN &stderr#64 .discard rwPerm 8 pe ⊢ bytesQ &stderr#64 .discard rwPerm (bytesOf 8 pe) by
    rw [ptsN_eq_bytes]) $$ Hpe
  ihave #HRb := (show ptsN R .discard rwPerm 8 v ⊢ bytesQ R .discard rwPerm (bytesOf 8 v) by
    rw [ptsN_eq_bytes]) $$ HRv
  ihave #HB := (rtCtx_ro.trans (roImg_bytes xjd_ro_hd)) $$ HC
  ihave ⟨%x8, %y8, H8a, H8b⟩ := xjd_s2h $$ H8
  ihave ⟨%w0, H0⟩ := xjd_unslot $$ H0
  xstep Hc with H60 (v := p)
  all_goals try (rw [hS]; first | pside | mside)
  xstep Hc with H3c (v := BitVec.ofNat 32 C.length)
  all_goals try (rw [hS]; first | pside | mside)
  xstep Hc
  xstep Hc
  xstep Hc with Hpb (v := pe)
  all_goals try (first | pside | mside)
  xstep Hc with HRb (v := v)
  all_goals try (rw [h12]; first | pside | mside)
  have d10 : gpr32 f 10 = 0#32 := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h10
  xstep Hc with H8a writes (bytesOf 4 (0#32 : BitVec 32))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hS])
  all_goals try rw [hS]
  all_goals try rw [d10]
  all_goals try pside
  xstep Hc with Hnb (v := nm)
  all_goals try mside
  xstep Hc with H19c (v := gt)
  all_goals try (rw [hS]; first | pside | mside)
  xstep Hc with H0 writes (bytesOf 8 p)
  all_goals try (rw [hS]; first | pside | mside)
  xstep Hc
  ihave ⟨Hs, Hr⟩ := (xjd_stk_ra (S := S) (K := K) (by omega) hK).1 $$ Hs
  ihave ⟨%w, Hr⟩ := xjd_unslot $$ Hr
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x40fff3#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra)
  all_goals try (rw [hS])
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hS])
  all_goals try (subst hra; mside)
  have q4 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [hS]; rfl
  have q6 : (f .GPR)[6]! = 0x419860#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q7 : (f .GPR)[7]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q2 : (f .GPR)[2]! = nm := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  obtain ⟨mr, hmr, hV⟩ := xjd_hd_fmt nm (f .GPR)[1]! (f .GPR)[8]! pn s hnm hpn h0s
  have M := xjd_fprintf (E := E) (Φ := Φ) (K := K) (pm := pm) (S := S) (pe := pe) (ra := ra) (dqf := .discard)
    (pf := pm) (fs := xjdHdF) (args := [nm, (f .GPR)[1]!, (f .GPR)[8]!]) (ss := [⟨nm, .discard, pn, s⟩])
    hcfg hrip q4 hal hK hK1 q7 hpm (by decide +kernel) (by decide +kernel)
    (fun R hR => xjd_hd_va (by rw [hR.2.1 2 (by decide) (by decide)]; exact q2)
      (hR.2.1 3 (by decide) (by decide)) (hR.2.1 4 (by decide) (by decide))) hV (by omega)
  rw [q6] at M
  ihave HSs : strsAt [⟨nm, .discard, pn, s⟩] $$ []
  · simp only [strsAt]; iframe Hs'
  iapply M $$ HC Hpe Hs HW HB HSs Hr
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ Hs HW - -
  rw [hra] at hrip1
  have k : ∀ i ∈ calleeSaved, (f1 .GPR)[i]! = (f .GPR)[i]! := hk1
  have k4 : (f1 .GPR)[4]! = S := by rw [h41]; bv_omega
  have k5 : (f1 .GPR)[5]! = pmp := by
    rw [k 5 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5
  have k12 : (f1 .GPR)[12]! = R := by
    rw [k 12 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h12
  have k13 : (f1 .GPR)[13]! = pe := by
    rw [k 13 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k14 : (f1 .GPR)[14]! = v := by
    rw [k 14 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k15 : (f1 .GPR)[15]! = r15 := by
    rw [k 15 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h15
  clear hgpr hk1 h41 k M hzf hsf hpf hcf hof
  generalize hG2 : f1 .GPR = G2 at *
  xstep Hc with H0 (v := p)
  all_goals try (rw [k4]; first | pside | mside)
  xstep Hc
  xstep Hc with O40 (v := BitVec.ofNat 32 fi.fc.len)
  all_goals try (first | pside | mside)
  have e0 : gpr32 f 0 = BitVec.ofNat 32 fi.fc.len := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  xstep Hc
  split at hrip <;> rename_i hb
  · exfalso; rw [e0, xjd_msbN _ (by omega)] at hb; simp at hb
  ihave ⟨H18, H20, H28, H30⟩ := (xjd_sl4 (a := S + 0x18#64) (b := S + 0x20#64) (c := S + 0x28#64)
    (d := S + 0x30#64) (by bv_omega) (by bv_omega) (by bv_omega)).1 $$ H18
  ihave ⟨H40, H48, H50, H58⟩ := (xjd_sl4 (a := S + 0x40#64) (b := S + 0x48#64) (c := S + 0x50#64)
    (d := S + 0x58#64) (by bv_omega) (by bv_omega) (by bv_omega)).1 $$ H40
  ihave ⟨%w30, H30⟩ := xjd_unslot $$ H30
  ihave ⟨%w48, H48⟩ := xjd_unslot $$ H48
  ihave ⟨%w40, H40⟩ := xjd_unslot $$ H40
  xstep Hc with H30 writes (bytesOf 8 pmp)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try rw [k4]
  all_goals try rw [k5]
  all_goals try (first | pside | mside)
  xstep Hc with H8a (v := 0#32)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try rw [k4]
  all_goals try (first | pside | mside)
  xstep Hc with H48 writes (bytesOf 8 R)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try rw [k4]
  all_goals try rw [k12]
  all_goals try (first | pside | mside)
  xstep Hc with H40 writes (bytesOf 8 r15)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try rw [k4]
  all_goals try rw [k15]
  all_goals try (first | pside | mside)
  xstep Hc
  xstep Hc
  ihave H8 : slots (S + 8#64) 1 $$ [H8a H8b]
  · iapply xjd_h2s; isplitl [H8a]
    · iexact H8a
    · iexact H8b
  ihave H0 := xjd_slot $$ H0
  iapply xjd_loop (pc := 0) (st := 0) (r15 := r15) (R := R) (pmp := pmp) (p := p) (v := v) (pe := pe)
    (K := K) (nj := nj) (fi := fi) (C := C) (P := P) (pq := pq) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> first | rfl | assumption | (apply BitVec.eq_of_toNat_eq; simp; try omega)) (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> first | rfl | assumption | (apply BitVec.eq_of_toNat_eq; simp; try omega)) (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> first | rfl | assumption | (apply BitVec.eq_of_toNat_eq; simp; try omega)) (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> first | rfl | assumption | (apply BitVec.eq_of_toNat_eq; simp; try omega)) (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> first | rfl | assumption | (apply BitVec.eq_of_toNat_eq; simp; try omega)) (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> first | rfl | assumption | (apply BitVec.eq_of_toNat_eq; simp; try omega)) (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> first | rfl | assumption | (apply BitVec.eq_of_toNat_eq; simp; try omega)) (Nat.zero_le _) (Nat.zero_le _) hal hK hKd hK1 hpq hC hP hL hPv hP1 $$
    HC HΦ Hpe Ho HCv HP H0 H8 H18 H20 H28 H30 H3c H40 H48 Hs HW Hg Hj
  iintro %f' %hf' HP H0 H8 H18 H20 H28 H30 H3c H40 H48 Hs HW Hg Hj
  ihave H30 := xjd_slot $$ H30
  ihave H40 := xjd_slot $$ H40
  ihave H48 := xjd_slot $$ H48
  iapply K $$ %f' [] HP [H0 H8 H18 H20 H28 H30 H3c H40 H48 H50 H58 H60 H19c] Hs HW Hg Hj
  · ipureintro; exact hf'
  iframe H0 H8 H3c H60 H19c
  isplitl [H18 H20 H28 H30]
  · iapply (xjd_sl4 (a := S + 0x18#64) (b := S + 0x20#64) (c := S + 0x28#64)
      (d := S + 0x30#64) (by bv_omega) (by bv_omega) (by bv_omega)).2; iframe
  · iapply (xjd_sl4 (a := S + 0x40#64) (b := S + 0x48#64) (c := S + 0x50#64)
      (d := S + 0x58#64) (by bv_omega) (by bv_omega) (by bv_omega)).2; iframe

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
spec_holds xjc_dbg := by
  iintro #HC #HΦ #HRo #Ho #HRv #HCv HP HF Hs HW Hg Hj K
  ihave #Ht := SafeJIT.X86.Sep.rtCtx_text $$ HC
  ihave #Hc := xjd_dc $$ Ht
  ihave %hpm := rtCtx_pm $$ HC
  ihave #O := xjd_ro 12 (by decide) $$ HRo
  rw [ptsN_eq_bytes 1 (&opt#64 + BitVec.ofNat 64 12)]
  generalize hG : g .GPR = G0 at *
  xstep Hc with O (v := ob.getD 12 0)
  all_goals try pside
  xstep Hc
  split at hrip <;> rename_i hb
  case isFalse =>
    iapply xjd_dump (f := f) (pq := pc) (gt := gt) hcfg hrip (by rw [hgpr]; exact hS) (by rw [hgpr]; exact h5)
      (by rw [hgpr]; exact h10) (by rw [hgpr]; exact h12) hal hK hKd hK1 hpc hC hP hL hPv hP1 $$
      HC HΦ HRo Ho HRv HCv HP HF Hs HW Hg Hj
    iintro %f' %⟨hc', hr', h4', h5', h12', h15'⟩ HP HF Hs HW Hg Hj
    iapply K $$ %f' [] HP HF Hs HW Hg Hj
    ipureintro; refine ⟨hc', hr', ?_, ?_, ?_, ?_⟩
    · rw [h4', hS]
    · rw [h5', h5]
    · rw [h12', h12]
    · rw [h15', hgpr]
  clear hzf hsf hpf hcf hof hb
  unfold xjdFr
  icases HF with ⟨H0, H8, H18, H3c, H40, H60, H19c⟩
  rw [ptsN_eq_bytes 4 (S + 0x3c#64), ptsN_eq_bytes 4 (S + 0x19c#64)]
  ihave ⟨%nm, %pn, %s, %⟨hpn, hnm, h0s, hsn⟩, #Hn, #Hs'⟩ := xjd_objAt_name $$ Ho
  ihave ⟨-, #O40, -, -⟩ := xjd_objAt_f $$ Ho
  ihave ⟨%pe, #Hpe, HW⟩ := rtWorld_errP $$ HW
  ihave #Hnb := (show ptsN (p + 8#64) .discard rwPerm 8 nm ⊢ bytesQ (p + 8#64) .discard rwPerm (bytesOf 8 nm) by
    rw [ptsN_eq_bytes]) $$ Hn
  ihave #Hpb := (show ptsN &stderr#64 .discard rwPerm 8 pe ⊢ bytesQ &stderr#64 .discard rwPerm (bytesOf 8 pe) by
    rw [ptsN_eq_bytes]) $$ Hpe
  ihave #HB := (rtCtx_ro.trans (roImg_bytes xjd_ro_tr)) $$ HC
  ihave ⟨%x0, %y0, H0a, H0b⟩ := xjd_s2h $$ H0
  xstep Hc with O40 (v := BitVec.ofNat 32 fi.fc.len)
  all_goals try (rw [h14]; first | pside | mside)
  xstep Hc with Hnb (v := nm)
  all_goals try (rw [h14]; first | pside | mside)
  xstep Hc
  xstep Hc
  xstep Hc with H3c (v := BitVec.ofNat 32 C.length)
  all_goals try (rw [hS]; first | pside | mside)
  xstep Hc with H19c (v := gt)
  all_goals try (rw [hS]; first | pside | mside)
  have d10 : gpr32 f 10 = 0#32 := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h10
  xstep Hc with H0a writes (bytesOf 4 (0#32 : BitVec 32))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hS])
  all_goals try rw [hS]
  all_goals try rw [d10]
  all_goals try pside
  xstep Hc with Hpb (v := pe)
  all_goals try (first | pside | mside)
  ihave ⟨Hs, Hr⟩ := (xjd_stk_ra (S := S) (K := K) (by omega) hK).1 $$ Hs
  ihave ⟨%w, Hr⟩ := xjd_unslot $$ Hr
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x410110#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra)
  all_goals try (rw [hS])
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hS])
  all_goals try (subst hra; mside)
  have q4 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [hS]; rfl
  have q6 : (f .GPR)[6]! = 0x419800#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q7 : (f .GPR)[7]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q2 : (f .GPR)[2]! = nm := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  obtain ⟨mr, hmr, hV⟩ := xjd_tr_fmt nm (f .GPR)[1]! (f .GPR)[8]! (f .GPR)[9]! pn s hnm hpn h0s
  have M := xjd_fprintf (E := E) (Φ := Φ) (K := K) (pm := pm) (S := S) (pe := pe) (ra := ra) (dqf := .discard)
    (pf := pm) (fs := xjdTrF) (args := [nm, (f .GPR)[1]!, (f .GPR)[8]!, (f .GPR)[9]!])
    (ss := [⟨nm, .discard, pn, s⟩])
    hcfg hrip q4 hal hK hK1 q7 hpm (by decide +kernel) (by decide +kernel)
    (fun R hR => xjd_tr_va (by rw [hR.2.1 2 (by decide) (by decide)]; exact q2)
      (hR.2.1 3 (by decide) (by decide)) (hR.2.1 4 (by decide) (by decide))
      (hR.2.1 5 (by decide) (by decide))) hV (by omega)
  rw [q6] at M
  ihave HSs : strsAt [⟨nm, .discard, pn, s⟩] $$ []
  · simp only [strsAt]; iframe Hs'
  iapply M $$ HC Hpe Hs HW HB HSs Hr
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ Hs HW - -
  rw [hra] at hrip1
  have k : ∀ i ∈ calleeSaved, (f1 .GPR)[i]! = (f .GPR)[i]! := hk1
  have k4 : (f1 .GPR)[4]! = S := by rw [h41]; bv_omega
  have k5 : (f1 .GPR)[5]! = pmp := by
    rw [k 5 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5
  have k12 : (f1 .GPR)[12]! = R := by
    rw [k 12 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h12
  have k15 : (f1 .GPR)[15]! = G0[15]! := by
    rw [k 15 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hgpr hk1 h41 k M hzf hsf hpf hcf hof
  generalize hG2 : f1 .GPR = G2 at *
  xstep Hc with H0a (v := 0#32)
  all_goals try (rw [k4]; first | pside | mside)
  xstep Hc
  ihave H0 : slots S 1 $$ [H0a H0b]
  · iapply xjd_h2s; isplitl [H0a]
    · iexact H0a
    · iexact H0b
  rw [← ptsN_eq_bytes 4 (S + 0x3c#64), ← ptsN_eq_bytes 4 (S + 0x19c#64)]
  ihave HF : xjdFr S p C.length gt $$ [H0 H8 H18 H3c H40 H60 H19c]
  · unfold xjdFr; iframe
  iapply xjd_dump (f := f) (pq := pc) (gt := gt) hcfg hrip (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; assumption) (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; assumption)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rfl) (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; assumption) hal hK hKd hK1 hpc hC hP hL hPv hP1 $$
    HC HΦ HRo Ho HRv HCv HP HF Hs HW Hg Hj
  iintro %f' %⟨hc', hr', h4', h5', h12', h15'⟩ HP HF Hs HW Hg Hj
  unfold xjdFr
  iapply K $$ %f' [] HP HF Hs HW Hg Hj
  ipureintro; refine ⟨hc', hr', ?_, ?_, ?_, ?_⟩
  · rw [h4', hS]
  · rw [h5', h5]
  · rw [h12', h12]
  · rw [h15', hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact k15

end SafeJIT.X86.Sep
