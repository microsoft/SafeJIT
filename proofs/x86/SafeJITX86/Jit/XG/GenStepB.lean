import SafeJITX86.Jit.XG.GenStepA

/-! `gen_step`, part B: clearing the `pc_map` entries of the operand bytes (`0x4111a2`–`0x4111ff`,
unrolled twice) and the epilogue. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xgs_m1 : (0xffffffff#32 : BitVec 32) = BitVec.ofInt 32 (-1) := by decide

theorem xgs_jgb (a b : BitVec 32) (ha : a < 0x80000000#32) (hb : b < 0x80000000#32) :
    (BitVec.ofBool (a - b == 0) = 0#1 ∧ BitVec.ofBool (a - b).msb = BitVec.ofBool (a.ssubOverflow b)) ↔
      b < a := by
  bv_decide

theorem xgs_jg (n k : Nat) (hn : n < 2 ^ 31) (hk : k < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 n - BitVec.ofNat 32 k == 0) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 n - BitVec.ofNat 32 k).msb =
        BitVec.ofBool ((BitVec.ofNat 32 n).ssubOverflow (BitVec.ofNat 32 k))) ↔ k < n := by
  rw [xgs_jgb _ _ (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega), BitVec.lt_def]
  simp only [BitVec.toNat_ofNat]; omega

theorem xgs_jle (n k : Nat) (hn : n < 2 ^ 31) (hk : k < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 n - BitVec.ofNat 32 k == 0) = 1#1 ∨
      BitVec.ofBool (BitVec.ofNat 32 n - BitVec.ofNat 32 k).msb ≠
        BitVec.ofBool ((BitVec.ofNat 32 n).ssubOverflow (BitVec.ofNat 32 k))) ↔ n ≤ k := by
  have hb : ∀ a b : BitVec 32, a < 0x80000000#32 → b < 0x80000000#32 →
      ((BitVec.ofBool (a - b == 0) = 1#1 ∨ BitVec.ofBool (a - b).msb ≠ BitVec.ofBool (a.ssubOverflow b)) ↔
        a ≤ b) := by
    intro a b; bv_decide
  rw [hb _ _ (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega), BitVec.le_def]
  simp only [BitVec.toNat_ofNat]; omega

theorem xgs_par (k n : Nat) (hk : k < n) (_hn : n < 2 ^ 31) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64
      ((~~~(BitVec.ofNat 64 k)).setWidth 32 + BitVec.ofNat 32 n))) &&& 1#32) =
      BitVec.ofNat 32 ((n - (k + 1)) % 2) := by
  have hb : ∀ a : BitVec 64, ∀ b : BitVec 32,
      BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64
        ((~~~a).setWidth 32 + b))) &&& 1#32) = (b - a.setWidth 32 - 1#32) &&& 1#32 := by
    intro a b; bv_decide
  rw [hb]
  apply BitVec.eq_of_toNat_eq
  have e : (BitVec.ofNat 32 n - (BitVec.ofNat 64 k).setWidth 32 - 1#32) = BitVec.ofNat 32 (n - (k + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  rw [e, BitVec.toNat_and]; simp [Nat.and_one_is_mod]; omega

variable [G : EngineGS]

/-- Clearing the entry `a + j` of the pc map. -/
theorem xgs_clr_set {pmp : Addr} {L : Nat} {P : List Int} {a j : Nat} (h : a + j < P.length) :
    mblock pmp L (xjI32 ((Jit.xgsClr P a j).map (BitVec.ofInt 32))) ⊢ ∃ w : BitVec 32,
      ptsN (pmp + BitVec.ofNat 64 (4 * (a + j))) (.own 1) rwPerm 4 w ∗
      (ptsN (pmp + BitVec.ofNat 64 (4 * (a + j))) (.own 1) rwPerm 4 0xffffffff#32 -∗
        mblock pmp L (xjI32 ((Jit.xgsClr P a (j + 1)).map (BitVec.ofInt 32)))) := by
  iintro H
  ihave ⟨Hx, K⟩ := xg_mset32 (k := a + j) (by simp; omega) $$ H
  iexists _
  iframe Hx
  iintro Hy
  ihave R := K $$ %(0xffffffff#32) Hy
  rw [Jit.xgsClr_snoc, List.map_set, xgs_m1]
  iexact R

set_option maxHeartbeats 4000000 in
/-- The unrolled loop at `0x4111e8`, from entry `k` (an even number of entries to go). -/
theorem xgs_clr_loop {E : CoPset} {Φ : Byte → IP} {pmp : Addr} {L : Nat} {P : List Int} {a nx : Nat}
    (hnx : nx ≤ P.length) (hL : P.length < 2 ^ 30) :
    ∀ m k g, nx - k ≤ 2 * m → a ≤ k → k + 2 ≤ nx → (nx - k) % 2 = 0 → Cfg g → g .RIP = 0x4111e8#64 →
      (g .GPR)[2]! = pmp → (g .GPR)[0]! = BitVec.ofNat 64 k → (g .GPR)[5]! = BitVec.ofNat 64 nx →
    ⊢ codeAt 0x4110b0#64 xgsCode -∗
      mblock pmp L (xjI32 ((Jit.xgsClr P a (k - a)).map (BitVec.ofInt 32))) -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x4111ff#64 ∧ ∀ i, i ≠ 0 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        mblock pmp L (xjI32 ((Jit.xgsClr P a (nx - a)).map (BitVec.ofInt 32))) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro m
  induction m with
  | zero => intro k g hm _ hk; omega
  | succ m ih =>
  intro k g hm hak hk hev hcfg hrip h2 h0 h5
  iintro #Hc Hp K
  generalize hG : g .GPR = Gr at *
  have hk60 : k + 1 < 2 ^ 30 := by omega
  ihave ⟨%w, Hx, Kx⟩ := xgs_clr_set (P := P) (a := a) (j := k - a) (by omega) $$ Hp
  have ha : pmp + BitVec.ofNat 64 (4 * (a + (k - a))) = Gr[2]! + Gr[0]! <<< 2#2 := by
    rw [h2, h0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft]; omega
  rw [ptsN_eq_bytes 4 _ w]
  iapply (wp_step_w _ (bytesOf 4 (4294967295#32)) ?hlen ?hS) $$ Hc Hx
  case hlen => rw [bytesOf_length, bytesOf_length]
  case hS =>
    intro μ os hcode hdat hfit huser
    x86_step (cycle_store_imm32_l_sx0 (b := 0x04#8) (s := 0x82#8) (i := 4294967295#32))
    all_goals try (rw [← ha])
    all_goals try xgside4
  iintro !> Hx %f %hpost
  clear hcfg hrip
  obtain ⟨hcfg, hrip, hgpr, -, -, -, -, -, -⟩ := hpost
  ihave Hx := ptsN_of_bytes $$ Hx
  ihave Hp := Kx $$ Hx
  ihave ⟨%w', Hx, Kx⟩ := xgs_clr_set (P := P) (a := a) (j := k - a + 1) (by omega) $$ Hp
  have ha2 : pmp + BitVec.ofNat 64 (4 * (a + (k - a + 1))) = Gr[2]! + Gr[0]! <<< 2#2 + 4#64 := by
    rw [h2, h0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft]; omega
  rw [ptsN_eq_bytes 4 _ w']
  iapply (wp_step_w _ (bytesOf 4 (4294967295#32)) ?hlen ?hS) $$ Hc Hx
  case hlen => rw [bytesOf_length, bytesOf_length]
  case hS =>
    intro μ os hcode hdat hfit huser
    x86_step (cycle_store_imm32_l_sx8 (b := 0x44#8) (s := 0x82#8) (d := 0x04#8) (i := 4294967295#32))
    all_goals try (rw [hgpr])
    all_goals try (rw [← ha2])
    all_goals try xgside4
  iintro !> Hx %f2 %hpost
  have hgpr1 := hgpr
  clear hgpr hcfg hrip
  obtain ⟨hcfg, hrip, hgpr2, -, -, -, -, -, -⟩ := hpost
  have hG2 : f2 .GPR = Gr := hgpr2
  clear hgpr1 hgpr2
  ihave Hx := ptsN_of_bytes $$ Hx
  ihave Hp := Kx $$ Hx
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have hg32 : ((Gr[0]! + 2#64).setWidth 32 : BitVec 32) = BitVec.ofNat 32 (k + 2) := by
    rw [h0]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have hn32 : (Gr[5]!.setWidth 32 : BitVec 32) = BitVec.ofNat 32 nx := by
    rw [h5]; apply BitVec.eq_of_toNat_eq; simp; try omega
  simp (disch := decide) only [gpr32, e1, hG2, vector_set!_getElem!_self, vector_set!_getElem!_ne, hg32, hn32] at hzf hsf hof
  xstep Hc
  have hk2 : k - a + 1 + 1 = k + 2 - a := by omega
  rw [hk2]
  have hreg : ∀ i, i ≠ 0 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi)]
  have hj := xgs_jg nx (k + 2) (by omega) (by omega)
  split at hrip
  · rename_i hc; have hc := hj.1 hc
    iapply ih (k + 2) f (by omega) (by omega) (by omega) (by omega) hcfg hrip
      (by rw [hreg 2 (by decide), h2]) (by rw [hgpr, vector_set!_getElem!_self _ _ _ (by decide), h0]; apply BitVec.eq_of_toNat_eq; simp; try omega)
      (by rw [hreg 5 (by decide), h5]) $$ Hc Hp
    iintro %g' %⟨hc', hr', hi'⟩ Hq
    iapply K $$ %g' %⟨hc', hr', fun i hi => by rw [hi' i hi, hreg i hi]⟩ Hq
  · rename_i hc; have hc := mt hj.2 hc
    have : k + 2 = nx := by omega
    rw [this]
    iapply K $$ %f %⟨hcfg, hrip, hreg⟩ Hp

/-- Leaving the clearing loop at `0x4111ff`: restore the state and run the epilogue. -/
theorem xgs_clr_exit {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {g : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {pc N k : Nat}
    (hn : 9 ≤ n) (hcfg : Cfg g) (hrip : g .RIP = 0x4111ff#64) (h4 : (g .GPR)[4]! = sp - 72)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (h13 : (g .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 N)
    (hpm : pm.r = true) (hk : k = N - 1) :
    ⊢ codeAt 0x4110b0#64 xgsCode -∗ slots (sp - 72) 3 -∗ ptsN (e.j + 24#64) (.own 1) rwPerm 8 e.pmp -∗
      mblock e.pmp (4 * s.pcMap.length) (xjI32 ((Jit.xgsClr s.pcMap (pc + 1) k).map (BitVec.ofInt 32))) -∗
      (∀ P : List Int, ⌜P.length = s.pcMap.length⌝ -∗ ptsN (e.j + 24#64) (.own 1) rwPerm 8 e.pmp -∗
        mblock e.pmp (4 * P.length) (xjI32 (P.map (BitVec.ofInt 32))) -∗
        xgW e (n - 9) (sp - 72) { s with pcMap := P }) -∗
      xgsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes N f'⌝ ∗
        xgW e n sp { s with pcMap := Jit.xgsClr s.pcMap (pc + 1) (N - 1) })) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst hk
  iintro #Hc Hs H8 Hm K Hfr
  have hl : 4 * s.pcMap.length = 4 * (Jit.xgsClr s.pcMap (pc + 1) (N - 1)).length := by simp
  rw [hl]
  ihave HW := K $$ %(Jit.xgsClr s.pcMap (pc + 1) (N - 1)) %(by simp) H8 Hm
  iapply (xgs_epi (s := { s with pcMap := Jit.xgsClr s.pcMap (pc + 1) (N - 1) }) hn hcfg hrip h4 hsp hs8 h13 hpm)
    $$ Hc Hs HW Hfr

set_option maxHeartbeats 16000000 in
/-- `0x4111a2` → return: `for (i = pc + 1; i < pc + n; i++) pc_map[i] = -1; return n;`. -/
theorem xgs_clr {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {pc N : Nat}
    (hn : 9 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x4111a2#64) (h4 : (f .GPR)[4]! = sp - 72)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (hpm : pm.r = true)
    (h3 : (f .GPR)[3]! = e.j) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 pc)
    (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 N)
    (hN : 1 ≤ N) (hpcN : pc + N ≤ s.pcMap.length) (hL : s.pcMap.length < 2 ^ 30) :
    ⊢ codeAt 0x4110b0#64 xgsCode -∗ slots (sp - 72) 3 -∗ xgW e (n - 9) (sp - 72) s -∗
      xgsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes N f'⌝ ∗
        xgW e n sp { s with pcMap := Jit.xgsClr s.pcMap (pc + 1) (N - 1) })) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs HW Hfr
  ihave ⟨%htl, H8, Hm, K⟩ := xgs_pm $$ HW
  ihave Hm := xg_cv (P := mblock e.pmp (4 * s.pcMap.length) (xjI32 (s.pcMap.map (BitVec.ofInt 32)))) (Q := mblock e.pmp (4 * s.pcMap.length)
    (xjI32 ((Jit.xgsClr s.pcMap (pc + 1) 0).map (BitVec.ofInt 32)))) rfl $$ Hm
  generalize hG : f .GPR = G0 at *
  -- lea 0x1(%rbp),%eax
  xstep Hc
  have u0 : gpr32 f 0 = BitVec.ofNat 32 (pc + 1) := by
    unfold gpr32; xreg; rw [h5]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have t5 : gpr32 f 5 = BitVec.ofNat 32 pc := by
    unfold gpr32; xreg; rw [h5]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have t13 : gpr32 f 13 = BitVec.ofNat 32 N := by unfold gpr32; xreg; exact h13
  have hr0 : ∀ i, i ≠ 0 → (f .GPR)[i]! = G0[i]! := fun i h0 => by
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0)]
  -- add %r13d,%ebp
  xstep Hc
  have k0 : (f .GPR)[0]! = BitVec.ofNat 64 (pc + 1) := by
    xreg; rw [h5]; apply BitVec.eq_of_toNat_eq; simp; omega
  have k5 : (f .GPR)[5]! = BitVec.ofNat 64 (pc + N) := by
    xreg; rw [t5, t13]; apply BitVec.eq_of_toNat_eq; simp; omega
  have k3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have k4 : (f .GPR)[4]! = sp - 72 := by xreg; exact h4
  have k13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 N := by xreg; exact h13
  clear hgpr u0 t5 t13 hr0
  generalize hG1 : f .GPR = G1 at k0 k3 k4 k5 k13
  have v13 : gpr32 f 13 = BitVec.ofNat 32 N := by unfold gpr32; rw [hG1]; exact k13
  -- cmp $0x1,%r13d; jle
  xstep Hc
  xstep Hc
  simp only [v13] at hrip
  have hj := xgs_jle N 1 (by omega) (by omega)
  split at hrip
  · rename_i hc; have hc := hj.1 hc
    iapply (xgs_clr_exit (e := e) (s := s) (pc := pc) (N := N) (k := 0) hn hcfg hrip (by rw [hgpr]; exact k4)
      hsp hs8 (by rw [hgpr]; exact k13) hpm (by omega)) $$ Hc Hs H8 Hm K Hfr
  rename_i hc; have hc := mt hj.2 hc
  have w0 : gpr32 f 0 = BitVec.ofNat 32 (pc + 1) := by
    unfold gpr32; rw [hgpr, k0]; apply BitVec.eq_of_toNat_eq; simp; try omega
  -- cltq
  xstep Hc
  have l0 : (f .GPR)[0]! = BitVec.ofNat 64 (pc + 1) := by
    xreg; rw [w0, cs_sext_ofNat (by omega)]
  -- mov 0x18(%rbx),%rdx
  rw [ptsN_eq_bytes 8 (e.j + 24#64) e.pmp]
  xstep Hc with H8 (v := e.pmp)
  all_goals try (rw [k3])
  all_goals try pside
  rw [← ptsN_eq_bytes 8 (e.j + 24#64) e.pmp]
  have m0 : (f .GPR)[0]! = BitVec.ofNat 64 (pc + 1) := by xreg; rw [w0, cs_sext_ofNat (by omega)]
  have m2 : (f .GPR)[2]! = e.pmp := by xreg
  have m4 : (f .GPR)[4]! = sp - 72 := by xreg; exact k4
  have m5 : (f .GPR)[5]! = BitVec.ofNat 64 (pc + N) := by xreg; exact k5
  have m13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 N := by xreg; exact k13
  clear hgpr l0 w0 v13
  generalize hG2 : f .GPR = G2 at m0 m2 m4 m5 m13
  -- mov %rax,%rcx; not %rcx
  xstep Hc
  xstep Hc
  have n1 : (f .GPR)[1]! = ~~~(BitVec.ofNat 64 (pc + 1)) := by xreg; rw [m0]
  have n0 : (f .GPR)[0]! = BitVec.ofNat 64 (pc + 1) := by xreg; exact m0
  have n2 : (f .GPR)[2]! = e.pmp := by xreg; exact m2
  have n4 : (f .GPR)[4]! = sp - 72 := by xreg; exact m4
  have n5 : (f .GPR)[5]! = BitVec.ofNat 64 (pc + N) := by xreg; exact m5
  have n13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 N := by xreg; exact m13
  clear hgpr
  generalize hG3 : f .GPR = G3 at n0 n1 n2 n4 n5 n13
  -- movl $-1,(%rdx,%rax,4)
  have hs := xgs_clr_set (pmp := e.pmp) (L := 4 * s.pcMap.length) (P := s.pcMap) (a := pc + 1) (j := 0) (by omega)
  ihave ⟨%w, Hx, Kx⟩ := hs $$ Hm
  have ha : e.pmp + BitVec.ofNat 64 (4 * (pc + 1 + 0)) = G3[2]! + G3[0]! <<< 2#2 := by
    rw [n2, n0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft]; omega
  rw [ptsN_eq_bytes 4 _ w]
  iapply (wp_step_w _ (bytesOf 4 (4294967295#32)) ?hlen ?hS) $$ Hc Hx
  case hlen => rw [bytesOf_length, bytesOf_length]
  case hS =>
    intro μ os hcode hdat hfit huser
    x86_step (cycle_store_imm32_l_sx0 (b := 0x04#8) (s := 0x82#8) (i := 4294967295#32))
    all_goals try (rw [← ha])
    all_goals try xgside4
  iintro !> Hx %f %hpost
  clear hcfg hrip
  obtain ⟨hcfg, hrip, hgpr, -, -, -, -, -, -⟩ := hpost
  ihave Hx := ptsN_of_bytes $$ Hx
  ihave Hm := Kx $$ Hx
  try rw [hG3] at hgpr
  -- add $0x1,%rax
  xstep Hc
  have q0 : (f .GPR)[0]! = BitVec.ofNat 64 (pc + 2) := by
    xreg; rw [n0]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have q1 : (f .GPR)[1]! = ~~~(BitVec.ofNat 64 (pc + 1)) := by xreg; exact n1
  have q2 : (f .GPR)[2]! = e.pmp := by xreg; exact n2
  have q4 : (f .GPR)[4]! = sp - 72 := by xreg; exact n4
  have q5 : (f .GPR)[5]! = BitVec.ofNat 64 (pc + N) := by xreg; exact n5
  have q13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 N := by xreg; exact n13
  clear hgpr
  generalize hG4 : f .GPR = G4 at q0 q1 q2 q4 q5 q13
  -- add %ebp,%ecx
  xstep Hc
  have r1 : (f .GPR)[1]! = BitVec.setWidth 64 ((~~~(BitVec.ofNat 64 (pc + 1))).setWidth 32 + BitVec.ofNat 32 (pc + N)) := by
    xreg; unfold gpr32; rw [hG4, q1, q5]; congr 2; apply BitVec.eq_of_toNat_eq; simp; try omega
  have r0 : (f .GPR)[0]! = BitVec.ofNat 64 (pc + 2) := by xreg; exact q0
  have r2 : (f .GPR)[2]! = e.pmp := by xreg; exact q2
  have r4 : (f .GPR)[4]! = sp - 72 := by xreg; exact q4
  have r5 : (f .GPR)[5]! = BitVec.ofNat 64 (pc + N) := by xreg; exact q5
  have r13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 N := by xreg; exact q13
  clear hgpr
  generalize hG5 : f .GPR = G5 at r0 r1 r2 r4 r5 r13
  -- and $0x1,%ecx
  xstep Hc
  have x1 : gpr32 f 1 = BitVec.ofNat 32 ((pc + N - (pc + 2)) % 2) := by
    unfold gpr32; xreg; unfold gpr32; rw [hG5, r1]; exact xgs_par _ _ (by omega) (by omega)
  have x0 : gpr32 f 0 = BitVec.ofNat 32 (pc + 2) := by
    unfold gpr32; xreg; rw [r0]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have x5 : gpr32 f 5 = BitVec.ofNat 32 (pc + N) := by
    unfold gpr32; xreg; rw [r5]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have s0 : (f .GPR)[0]! = BitVec.ofNat 64 (pc + 2) := by xreg; exact r0
  have s2 : (f .GPR)[2]! = e.pmp := by xreg; exact r2
  have s4 : (f .GPR)[4]! = sp - 72 := by xreg; exact r4
  have s5 : (f .GPR)[5]! = BitVec.ofNat 64 (pc + N) := by xreg; exact r5
  have s13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 N := by xreg; exact r13
  clear hgpr
  generalize hG6 : f .GPR = G6 at s0 s2 s4 s5 s13
  -- cmp %eax,%ebp; jle
  xstep Hc
  xstep Hc
  simp only [x0, x5] at hrip
  have hl := xgs_jle (pc + N) (pc + 2) (by omega) (by omega)
  split at hrip
  · rename_i hc2; have hc2 := hl.1 hc2
    iapply (xgs_clr_exit (e := e) (s := s) (pc := pc) (N := N) (k := 0 + 1) hn hcfg hrip (by rw [hgpr]; exact s4)
      hsp hs8 (by rw [hgpr]; exact s13) hpm (by omega)) $$ Hc Hs H8 Hm K Hfr
  rename_i hc2; have hc2 := mt hl.2 hc2
  have y1 : gpr32 f 1 = BitVec.ofNat 32 ((pc + N - (pc + 2)) % 2) := by
    unfold gpr32 at x1 ⊢; rw [hgpr]; first | exact x1 | (rw [← hG6]; exact x1)
  have t0 : (f .GPR)[0]! = BitVec.ofNat 64 (pc + 2) := by rw [hgpr]; exact s0
  have t2 : (f .GPR)[2]! = e.pmp := by rw [hgpr]; exact s2
  have t4 : (f .GPR)[4]! = sp - 72 := by rw [hgpr]; exact s4
  have t5 : (f .GPR)[5]! = BitVec.ofNat 64 (pc + N) := by rw [hgpr]; exact s5
  have t13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 N := by rw [hgpr]; exact s13
  clear hgpr
  generalize hG7 : f .GPR = G7 at t0 t2 t4 t5 t13
  -- test %ecx,%ecx; je
  xstep Hc
  xstep Hc
  rw [y1] at hrip
  have hp1 : Jit.xgsClr s.pcMap (pc + 1) (0 + 1) = Jit.xgsClr s.pcMap (pc + 1) (pc + 2 - (pc + 1)) := by
    rw [show pc + 2 - (pc + 1) = 0 + 1 by omega]
  split at hrip
  · rename_i hz
    have hev : (pc + N - (pc + 2)) % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one (pc + N - (pc + 2)) with h | h
      · exact h
      · rw [h] at hz; exact absurd hz (by decide)
    rw [hp1]
    iapply (xgs_clr_loop (pmp := e.pmp) (L := 4 * s.pcMap.length) (P := s.pcMap) (a := pc + 1) (nx := pc + N)
      (by omega) hL (pc + N) (pc + 2) f (by omega) (by omega) (by omega) hev hcfg hrip
      (by rw [hgpr]; exact t2) (by rw [hgpr]; exact t0) (by rw [hgpr]; exact t5)) $$ Hc Hm
    iintro %g1 %⟨hc1, hr1, he1⟩ Hm
    iapply (xgs_clr_exit (e := e) (s := s) (pc := pc) (N := N) (k := pc + N - (pc + 1)) hn hc1 hr1
      (by rw [he1 4 (by decide), hgpr]; exact t4) hsp hs8 (by rw [he1 13 (by decide), hgpr]; exact t13) hpm
      (by omega)) $$ Hc Hs H8 Hm K Hfr
  rename_i hz
  have hod : (pc + N - (pc + 2)) % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (pc + N - (pc + 2)) with h | h
    · rw [h] at hz; exact absurd (by decide) hz
    · exact h
  have u0 : (f .GPR)[0]! = BitVec.ofNat 64 (pc + 2) := by rw [hgpr]; exact t0
  have u2 : (f .GPR)[2]! = e.pmp := by rw [hgpr]; exact t2
  have u4 : (f .GPR)[4]! = sp - 72 := by rw [hgpr]; exact t4
  have u5 : (f .GPR)[5]! = BitVec.ofNat 64 (pc + N) := by rw [hgpr]; exact t5
  have u13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 N := by rw [hgpr]; exact t13
  clear hgpr
  generalize hG8 : f .GPR = G8 at u0 u2 u4 u5 u13
  -- movl $-1,(%rdx,%rax,4)
  have hs2 := xgs_clr_set (pmp := e.pmp) (L := 4 * s.pcMap.length) (P := s.pcMap) (a := pc + 1) (j := 0 + 1) (by omega)
  ihave ⟨%w2, Hx, Kx⟩ := hs2 $$ Hm
  have ha3 : e.pmp + BitVec.ofNat 64 (4 * (pc + 1 + (0 + 1))) = G8[2]! + G8[0]! <<< 2#2 := by
    rw [u2, u0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft]; omega
  rw [ptsN_eq_bytes 4 _ w2]
  iapply (wp_step_w _ (bytesOf 4 (4294967295#32)) ?hlen ?hS) $$ Hc Hx
  case hlen => rw [bytesOf_length, bytesOf_length]
  case hS =>
    intro μ os hcode hdat hfit huser
    x86_step (cycle_store_imm32_l_sx0 (b := 0x04#8) (s := 0x82#8) (i := 4294967295#32))
    all_goals try (rw [← ha3])
    all_goals try xgside4
  iintro !> Hx %f %hpost
  clear hcfg hrip
  obtain ⟨hcfg, hrip, hgpr, -, -, -, -, -, -⟩ := hpost
  try rw [hG8] at hgpr
  ihave Hx := ptsN_of_bytes $$ Hx
  ihave Hm := Kx $$ Hx
  -- add $0x1,%rax
  xstep Hc
  have z0 : gpr32 f 0 = BitVec.ofNat 32 (pc + 3) := by
    unfold gpr32; xreg; rw [u0]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have z5 : gpr32 f 5 = BitVec.ofNat 32 (pc + N) := by
    unfold gpr32; xreg; rw [u5]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have v0 : (f .GPR)[0]! = BitVec.ofNat 64 (pc + 3) := by
    xreg; rw [u0]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have v2 : (f .GPR)[2]! = e.pmp := by xreg; exact u2
  have v4 : (f .GPR)[4]! = sp - 72 := by xreg; exact u4
  have v5 : (f .GPR)[5]! = BitVec.ofNat 64 (pc + N) := by xreg; exact u5
  have v13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 N := by xreg; exact u13
  clear hgpr
  generalize hG9 : f .GPR = G9 at v0 v2 v4 v5 v13
  -- cmp %eax,%ebp; jle
  xstep Hc
  xstep Hc
  simp only [z0, z5] at hrip
  have hl3 := xgs_jle (pc + N) (pc + 3) (by omega) (by omega)
  split at hrip
  · rename_i hc3; have hc3 := hl3.1 hc3
    iapply (xgs_clr_exit (e := e) (s := s) (pc := pc) (N := N) (k := 0 + 1 + 1) hn hcfg hrip (by rw [hgpr]; exact v4)
      hsp hs8 (by rw [hgpr]; exact v13) hpm (by omega)) $$ Hc Hs H8 Hm K Hfr
  rename_i hc3; have hc3 := mt hl3.2 hc3
  -- nopl
  xstep Hc
  have hp2 : Jit.xgsClr s.pcMap (pc + 1) (0 + 1 + 1) = Jit.xgsClr s.pcMap (pc + 1) (pc + 3 - (pc + 1)) := by
    rw [show pc + 3 - (pc + 1) = 0 + 1 + 1 by omega]
  rw [hp2]
  iapply (xgs_clr_loop (pmp := e.pmp) (L := 4 * s.pcMap.length) (P := s.pcMap) (a := pc + 1) (nx := pc + N)
    (by omega) hL (pc + N) (pc + 3) f (by omega) (by omega) (by omega) (by omega) hcfg hrip
    (by rw [hgpr]; exact v2) (by rw [hgpr]; exact v0) (by rw [hgpr]; exact v5)) $$ Hc Hm
  iintro %g1 %⟨hc1, hr1, he1⟩ Hm
  iapply (xgs_clr_exit (e := e) (s := s) (pc := pc) (N := N) (k := pc + N - (pc + 1)) hn hc1 hr1
    (by rw [he1 4 (by decide), hgpr]; exact v4) hsp hs8 (by rw [he1 13 (by decide), hgpr]; exact v13) hpm
    (by omega)) $$ Hc Hs H8 Hm K Hfr

end SafeJIT.X86.Sep
