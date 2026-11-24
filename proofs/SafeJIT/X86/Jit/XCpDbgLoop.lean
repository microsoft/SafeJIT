import SafeJIT.X86.Jit.XCpDbgLine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! # `dump_jit`: the loop over the instructions (`0x411890` … `0x411ba6`) -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

theorem xcd_i32_len (vs : List (BitVec 32)) : (xjI32 vs).length = 4 * vs.length := by
  induction vs <;> simp_all [xjI32]; try omega

theorem xcd_i32_set (vs : List (BitVec 32)) (n : Nat) (w : BitVec 32) (h : n < vs.length) :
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

theorem xcd_pmS (vs : List (BitVec 32)) (n : Nat) (h : n < vs.length) (a : Addr) :
    bytesAt a rwPerm (xjI32 vs) ⊣⊢ bytesAt a rwPerm ((xjI32 vs).take (4 * n)) ∗
      bytesAt (a + BitVec.ofNat 64 (4 * n)) rwPerm (bytesOf 4 (vs.getD n 0)) ∗
      bytesAt (a + BitVec.ofNat 64 (4 * n + 4)) rwPerm ((xjI32 vs).drop (4 * n + 4)) := by
  have e : xjI32 vs = (xjI32 vs).take (4 * n) ++ bytesOf 4 (vs.getD n 0) ++ (xjI32 vs).drop (4 * n + 4) := by
    rw [← xcd_i32_set vs n _ h]
    congr 1
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  have M := bytesQ_set_word (dq := .own 1) (p := rwPerm) (xjI32 vs) (4 * n) 4 a (vs.getD n 0)
    (by rw [xcd_i32_len]; omega)
  rw [← e, ptsN_eq_bytes] at M
  exact M.symm

omit G HG in
theorem xcd_oi (w : Int) (h : 0 ≤ w) : BitVec.ofInt 32 w = BitVec.ofNat 32 w.toNat := by
  have e := BitVec.ofInt_natCast 32 w.toNat
  rw [Int.toNat_of_nonneg h] at e
  exact e

omit G HG in
theorem xcd_msb (w : Int) (h : -1 ≤ w ∧ w < 2 ^ 31) : (BitVec.ofInt 32 w).msb = decide (w < 0) := by
  rcases (by omega : w = -1 ∨ 0 ≤ w) with rfl | h0
  · decide
  · rw [xcd_oi w h0, BitVec.msb_eq_decide]; simp; omega

omit G HG in
theorem xcd_shl2 (n : Nat) (h : n < 2 ^ 31) :
    BitVec.ofNat 64 n <<< 2#2 = BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

omit G HG in
theorem xcd_msbN (n : Nat) (h : n < 2 ^ 31) : (BitVec.ofNat 32 n).msb = false := by
  rw [BitVec.msb_eq_decide]; simp; omega

set_option maxRecDepth 200000 in
/-- `0x411b90` → `0x411963`: restore `r15 = R` (saved at `S + 0x28`). -/
theorem xcd_exit {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {S R : Addr}
    (hcfg : Cfg f) (hrip : f .RIP = 0x411b90#64) (h4 : (f .GPR)[4]! = S) :
    ⊢ □ rtCtx pm -∗ bytesAt (S + 0x28#64) rwPerm (bytesOf 8 R) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x411963#64 ∧ (f' .GPR)[4]! = S ∧ (f' .GPR)[15]! = R⌝ -∗
        bytesAt (S + 0x28#64) rwPerm (bytesOf 8 R) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC H28 K
  ihave #Ht := SafeJIT.X86.Sep.rtCtx_text $$ HC
  ihave #Hc := xcd_dc $$ Ht
  generalize hG : f .GPR = G0 at *
  xstep Hc with H28 (v := R)
  all_goals try (rw [h4]; mside)
  xstep Hc
  iapply K $$ %f [] H28
  ipureintro; rw [hgpr]
  simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  exact ⟨hcfg, hrip, h4, trivial⟩

variable [SafeJIT.Holds fprintf_spec.Stmt] [SafeJIT.Holds fputc_spec.Stmt] [SafeJIT.Holds fwrite_spec.Stmt]
  [SafeJIT.Holds strategy_spec.Stmt] [SafeJIT.Holds disasm_insn_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x411890`: the loop over `pc ≤ len` (`r8 = pc`, `edx = start`, `eax = len`), exiting at
`0x411963` with `r15 = R`. -/
theorem xcd_loop {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm pq : Perm} {S pe p v pmp R : Addr}
    {fi : FnInfo} {C : List Byte} {P : List Int} {K nj pc st : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x411890#64) (h4 : (f .GPR)[4]! = S)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 fi.fc.len) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 st)
    (h8 : (f .GPR)[8]! = BitVec.ofNat 64 pc) (h12 : (f .GPR)[12]! = pe) (h13 : (f .GPR)[13]! = v)
    (h15 : (f .GPR)[15]! = p) (hpcl : pc ≤ fi.fc.len) (hst : st ≤ C.length)
    (hal : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hKd : diWx nj + 1 ≤ K) (hK1 : 197 ≤ K)
    (hpq : pq.r = true) (hC : C.length < 2 ^ 29) (hP : P.length = fi.fc.len) (hL : fi.fc.len ≤ 65535)
    (hPv : ∀ (t : Nat) (w : Int), P[t]? = some w → 0 ≤ w → w ≤ C.length ∧ 0 ≤ fi.fc.depthAt t)
    (hP1 : ∀ w ∈ P, -1 ≤ w ∧ w < 2 ^ 31) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ objAt p (.fn fi) -∗
      □ bytesQ v .discard pq C -∗ bytesAt pmp rwPerm (xjI32 (P.map (BitVec.ofInt 32))) -∗
      slots S 1 -∗ slots (S + 8#64) 1 -∗ slots (S + 0x10#64) 1 -∗ slots (S + 0x18#64) 1 -∗
      slots (S + 0x20#64) 1 -∗ bytesAt (S + 0x28#64) rwPerm (bytesOf 8 R) -∗
      bytesAt (S + 0x40#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 C.length)) -∗
      bytesAt (S + 0x48#64) rwPerm (bytesOf 8 pmp) -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x411963#64 ∧ (f' .GPR)[4]! = S ∧ (f' .GPR)[15]! = R⌝ -∗
        bytesAt pmp rwPerm (xjI32 (P.map (BitVec.ofInt 32))) -∗
        slots S 1 -∗ slots (S + 8#64) 1 -∗ slots (S + 0x10#64) 1 -∗ slots (S + 0x18#64) 1 -∗
        slots (S + 0x20#64) 1 -∗ bytesAt (S + 0x28#64) rwPerm (bytesOf 8 R) -∗
        bytesAt (S + 0x40#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 C.length)) -∗
        bytesAt (S + 0x48#64) rwPerm (bytesOf 8 pmp) -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨n, hn⟩ : ∃ n, fi.fc.len + 1 - pc = n := ⟨_, rfl⟩
  induction n using Nat.strongRecOn generalizing f pc st with
  | ind n IH =>
  have tail : ∀ (g : Regs) (st' : Nat), Cfg g → g .RIP = 0x411b83#64 → (g .GPR)[4]! = S →
      (g .GPR)[0]! = BitVec.ofNat 64 fi.fc.len → (g .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 st' →
      st' ≤ C.length → (g .GPR)[8]! = BitVec.ofNat 64 pc → (g .GPR)[12]! = pe → (g .GPR)[13]! = v →
      (g .GPR)[15]! = p → pc < fi.fc.len →
      ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ objAt p (.fn fi) -∗
      □ bytesQ v .discard pq C -∗ bytesAt pmp rwPerm (xjI32 (P.map (BitVec.ofInt 32))) -∗
      slots S 1 -∗ slots (S + 8#64) 1 -∗ slots (S + 0x10#64) 1 -∗ slots (S + 0x18#64) 1 -∗
      slots (S + 0x20#64) 1 -∗ bytesAt (S + 0x28#64) rwPerm (bytesOf 8 R) -∗
      bytesAt (S + 0x40#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 C.length)) -∗
      bytesAt (S + 0x48#64) rwPerm (bytesOf 8 pmp) -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x411963#64 ∧ (f' .GPR)[4]! = S ∧ (f' .GPR)[15]! = R⌝ -∗
        bytesAt pmp rwPerm (xjI32 (P.map (BitVec.ofInt 32))) -∗
        slots S 1 -∗ slots (S + 8#64) 1 -∗ slots (S + 0x10#64) 1 -∗ slots (S + 0x18#64) 1 -∗
        slots (S + 0x20#64) 1 -∗ bytesAt (S + 0x28#64) rwPerm (bytesOf 8 R) -∗
        bytesAt (S + 0x40#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 C.length)) -∗
        bytesAt (S + 0x48#64) rwPerm (bytesOf 8 pmp) -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
    intro g st' hcfg hrip h4 h0 h2 hst' h8 h12 h13 h15 hpc
    iintro #HC #HΦ #Hpe #Ho #HCv HP H0 H8 H10 H18 H20 H28 H40 H48 Hs HW Hg Hj K
    ihave #Ht := SafeJIT.X86.Sep.rtCtx_text $$ HC
    ihave #Hc := xcd_dc $$ Ht
    generalize hG : g .GPR = G0 at *
    xstep Hc
    xstep Hc
    xstep Hc
    have e4 : (f .GPR)[4]! = S := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
    split at hrip <;> rename_i hb
    · iapply IH _ (by omega : fi.fc.len + 1 - (pc + 1) < n) (f := f) (pc := pc + 1) (st := st') hcfg hrip e4
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h0)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h2)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h8]
            apply BitVec.eq_of_toNat_eq; simp; try omega)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h12)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h13)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h15)
        (by omega) hst' rfl $$ HC HΦ Hpe Ho HCv HP H0 H8 H10 H18 H20 H28 H40 H48 Hs HW Hg Hj K
    · iapply xcd_exit (R := R) hcfg hrip e4 $$ HC H28
      iintro %f' %hf' H28
      iapply K $$ %f' [] HP H0 H8 H10 H18 H20 H28 H40 H48 Hs HW Hg Hj
      ipureintro; exact hf'
  iintro #HC #HΦ #Hpe #Ho #HCv HP H0 H8 H10 H18 H20 H28 H40 H48 Hs HW Hg Hj K
  ihave #Ht := SafeJIT.X86.Sep.rtCtx_text $$ HC
  ihave #Hc := xcd_dc $$ Ht
  ihave %hpm := rtCtx_pm $$ HC
  ihave ⟨-, #O40, -, -⟩ := xcd_objAt_f $$ Ho
  generalize hG : f .GPR = G0 at *
  have b8 : gpr32 f 8 = BitVec.ofNat 32 pc := by
    simp only [gpr32, hG, h8]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [b8, xcd_zx pc (by omega)] at hgpr
  have c8 : gpr32 f 8 = BitVec.ofNat 32 pc := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h8]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have c0 : gpr32 f 0 = BitVec.ofNat 32 fi.fc.len := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h0]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  xstep Hc
  have q4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have q2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 st := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h2
  have q8 : (f .GPR)[8]! = BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h8
  have q14 : (f .GPR)[14]! = BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have q12 : (f .GPR)[12]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h12
  have q13 : (f .GPR)[13]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h13
  have q15 : (f .GPR)[15]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h15
  have q0 : (f .GPR)[0]! = BitVec.ofNat 64 fi.fc.len := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h0
  split at hrip <;> rename_i hb
  all_goals rw [c8, c0] at hb
  all_goals clear hgpr b8 c8 c0
  all_goals generalize hG1 : f .GPR = G1 at *
  all_goals rw [xcd_jle _ _ (by omega) (by omega)] at hb
  case isTrue =>
    have hpe' : pc = fi.fc.len := by omega
    clear hzf hsf hpf hcf hof
    ihave ⟨%x0, %y0, H0a, H0b⟩ := xcd_s2h $$ H0
    xstep Hc with H40 (v := BitVec.ofNat 32 C.length)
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
    iapply xcd_rows (pc := pq) (C := C) (K := K) (st := st) (e := C.length) (q := pc) (p := p) hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q4)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q12)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q13)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q15)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q2)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q8)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q14)
      hst (le_refl _) hC (by omega) hal hK hK1 hpq $$ HC Hpe HCv H0a H8 H10 H18 H20 Hs HW
    iintro %f1 %⟨hc1, hr1, h41, h81, h141, h121, h131, h151⟩ H0a H8 H10 H18 H20 Hs HW
    have d14 : gpr32 f1 14 = BitVec.ofNat 32 fi.fc.len := by
      simp only [gpr32, h141, ← hpe']; apply BitVec.eq_of_toNat_eq; simp; try omega
    clear hgpr hzf hsf hpf hcf hof
    generalize hG2 : f1 .GPR = G2 at *
    xstep Hc with O40 (v := BitVec.ofNat 32 fi.fc.len)
    all_goals try (rw [h151]; pside)
    xstep Hc
    split at hrip <;> rename_i hb2
    · iapply xcd_exit (R := R) hcfg hrip (by rw [hgpr]; exact h41) $$ HC H28
      iintro %f' %hf' H28
      ihave H0 : slots S 1 $$ [H0a H0b]
      · iapply xcd_h2s; isplitl [H0a]
        · iexact H0a
        · iexact H0b
      iapply K $$ %f' [] HP H0 H8 H10 H18 H20 H28 H40 H48 Hs HW Hg Hj
      ipureintro; exact hf'
    · exfalso; rw [d14] at hb2; simp at hb2
  have hpc : pc < fi.fc.len := by omega
  obtain ⟨w, hw⟩ : ∃ w, P[pc]? = some w := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hwP := hP1 w (List.mem_of_getElem? hw)
  have hv : (P.map (BitVec.ofInt 32)).getD pc 0 = BitVec.ofInt 32 w := by
    simp [List.getD_eq_getElem?_getD, hw]
  ihave ⟨HPa, HPe, HPb⟩ := (xcd_pmS (P.map (BitVec.ofInt 32)) pc (by simp; omega) pmp).1 $$ HP
  rw [hv]
  ihave ⟨%x0, %y0, H0a, H0b⟩ := xcd_s2h $$ H0
  xstep Hc with H48 (v := pmp)
  all_goals try (rw [q4]; mside)
  xstep Hc with HPe (v := BitVec.ofInt 32 w)
  all_goals try (rw [q8, xcd_shl2 pc (by omega)]; pside)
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
  rw [d2, xcd_msb w hwP] at hrip
  have p4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q4
  have p0 : (f .GPR)[0]! = BitVec.ofNat 64 fi.fc.len := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q0
  have p2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 st := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q2
  have p8 : (f .GPR)[8]! = BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q8
  have p14 : (f .GPR)[14]! = BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q14
  have p12 : (f .GPR)[12]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q12
  have p13 : (f .GPR)[13]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q13
  have p15 : (f .GPR)[15]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q15
  clear hgpr
  split at hrip <;> rename_i hb3
  · ihave H0 : slots S 1 $$ [H0a H0b]
    · iapply xcd_h2s; isplitl [H0a]
      · iexact H0a
      · iexact H0b
    ihave HP := (xcd_pmS (P.map (BitVec.ofInt 32)) pc (by simp; omega) pmp).2 $$ [HPa HPe HPb]
    · isplitl [HPa]
      · iexact HPa
      isplitl [HPe]
      · rw [hv]; iexact HPe
      · iexact HPb
    iapply tail f st hcfg hrip p4 p0 p2 hst p8 p12 p13 p15 hpc $$
      HC HΦ Hpe Ho HCv HP H0 H8 H10 H18 H20 H28 H40 H48 Hs HW Hg Hj K
  have hw0 : 0 ≤ w := by
    refine Classical.byContradiction fun hc => hb3 ?_
    simp [show w < 0 by omega]
  obtain ⟨heC, hd⟩ := hPv pc w hw hw0
  rw [xcd_oi w hw0]
  have heC' : w.toNat ≤ C.length := by omega
  iapply xcd_rows (pc := pq) (C := C) (K := K) (st := st) (e := w.toNat) (q := pc) (p := p) hcfg hrip
    p4 p12 p13 p15 p2 p8 p14 hst heC' hC (by omega) hal hK hK1 hpq $$ HC Hpe HCv H0a H8 H10 H18 H20 Hs HW
  iintro %f1 %⟨hc1, hr1, h41, h81, h141, h121, h131, h151⟩ H0a H8 H10 H18 H20 Hs HW
  generalize hG2 : f1 .GPR = G2 at *
  xstep Hc with O40 (v := BitVec.ofNat 32 fi.fc.len)
  all_goals try (rw [h151]; pside)
  xstep Hc
  have ee4 : (f .GPR)[4]! = S := by rw [hgpr]; exact h41
  have ee8 : (f .GPR)[8]! = BitVec.ofNat 64 pc := by rw [hgpr]; exact h81
  have ee12 : (f .GPR)[12]! = pe := by rw [hgpr]; exact h121
  have ee13 : (f .GPR)[13]! = v := by rw [hgpr]; exact h131
  have ee15 : (f .GPR)[15]! = p := by rw [hgpr]; exact h151
  clear hgpr
  split at hrip <;> rename_i hb2
  · iapply xcd_exit (R := R) hcfg hrip ee4 $$ HC H28
    iintro %f' %hf' H28
    ihave H0 : slots S 1 $$ [H0a H0b]
    · iapply xcd_h2s; isplitl [H0a]
      · iexact H0a
      · iexact H0b
    ihave HP := (xcd_pmS (P.map (BitVec.ofInt 32)) pc (by simp; omega) pmp).2 $$ [HPa HPe HPb]
    · isplitl [HPa]
      · iexact HPa
      isplitl [HPe]
      · rw [hv, xcd_oi w hw0]; iexact HPe
      · iexact HPb
    iapply K $$ %f' [] HP H0 H8 H10 H18 H20 H28 H40 H48 Hs HW Hg Hj
    ipureintro; exact hf'
  iapply xcd_ins (pc := pc) (e := w.toNat) (fi := fi) (nj := nj) (K := K) hcfg hrip ee4 ee8 ee12 ee15 hpc hL hd
    hal hK hKd hK1 $$ HC HΦ Hpe Ho H0a H8 H10 Hs HW Hg Hj
  iintro %g %⟨hcg, hrg, hg4, hg0, hg2, hg8, hg12, hg13, hg15⟩ H0a H8 H10 Hs HW Hg Hj
  ihave H0 : slots S 1 $$ [H0a H0b]
  · iapply xcd_h2s; isplitl [H0a]
    · iexact H0a
    · iexact H0b
  ihave HP := (xcd_pmS (P.map (BitVec.ofInt 32)) pc (by simp; omega) pmp).2 $$ [HPa HPe HPb]
  · isplitl [HPa]
    · iexact HPa
    isplitl [HPe]
    · rw [hv, xcd_oi w hw0]; iexact HPe
    · iexact HPb
  iapply tail g w.toNat hcg hrg hg4 hg0 hg2 heC' hg8 hg12 (by rw [hg13]; exact ee13) hg15 hpc $$
    HC HΦ Hpe Ho HCv HP H0 H8 H10 H18 H20 H28 H40 H48 Hs HW Hg Hj K

end SafeJIT.X86.Sep
