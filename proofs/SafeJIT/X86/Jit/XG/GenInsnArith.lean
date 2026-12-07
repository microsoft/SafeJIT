import SafeJIT.X86.Jit.XG.GenInsnBin

/-! `gen_insn`: the arithmetic operations (`0x4111a0`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ArchSem LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xgins_leaw (g c : BitVec 64) (x k : BitVec 32) (h : g.setWidth 32 = x) (hc : c.setWidth 32 = -k) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (g + c))) = x - k := by
  rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_setWidth_of_le _ (by omega),
    BitVec.setWidth_add _ _ (by omega), h, hc, ← BitVec.sub_eq_add_neg]

theorem xgins_leasub (g c : BitVec 64) (op k : Nat) (h : g.setWidth 32 = BitVec.ofNat 32 op)
    (hc : c.setWidth 32 = -(BitVec.ofNat 32 k)) (hk : k ≤ op) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (g + c))) = BitVec.ofNat 32 (op - k) := by
  rw [xgins_leaw g c _ _ h hc]
  have : BitVec.ofNat 32 op = BitVec.ofNat 32 (op - k) + BitVec.ofNat 32 k := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [this]
  exact BitVec.add_sub_cancel _ _

theorem xgins_jlen (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = 1#1 ∨
      BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb ≠
        BitVec.ofBool ((BitVec.ofNat 32 a).ssubOverflow (BitVec.ofNat 32 b))) ↔ a ≤ b := by
  have hs : (BitVec.ofNat 32 a).ssubOverflow (BitVec.ofNat 32 b) = false := by
    simp [BitVec.ssubOverflow, BitVec.toInt_eq_toNat_cond]; split <;> split <;> omega
  have h1 : ∀ c : Bool, (BitVec.ofBool c = 1#1) ↔ c = true := by decide
  have h0 : ∀ c : Bool, (BitVec.ofBool c ≠ BitVec.ofBool false) ↔ c = true := by decide
  rw [hs, h1, h0, beq_iff_eq, BitVec.msb_eq_decide, BitVec.toNat_eq]
  simp [BitVec.toNat_sub]
  omega

theorem xgins_jak (a k c : Nat) (ha : a < 2 ^ 31) (hk : k < 2 ^ 31) (hc : c < 2 ^ 31) :
    (BitVec.ofNat 32 c).toNat < (BitVec.ofNat 32 a - BitVec.ofNat 32 k).toNat ↔ a < k ∨ k + c < a := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 32), Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : c < 2 ^ 32)]
  omega

theorem xgins_sx (a : Nat) (ha : a < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 a) = BitVec.ofNat 64 a := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega

theorem xgins_zx64 (b : BitVec (8 * 1)) :
    BitVec.setWidth 64 (BitVec.setWidth 32 b) = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq; simp

theorem xgins_ob1 (c : Bool) : (BitVec.ofBool c = 1#1) ↔ c = true := by cases c <;> decide

variable [G : EngineGS]

theorem xgins_tgt_1 {p : Addr} {fi : FnInfo} {i : Nat} (h : i < fi.tgts.length) :
    fnRo p fi ⊢ bytesQ (fi.tgtP + BitVec.ofNat 64 i) .discard rwPerm (bytesOf 1 (fi.tgts.getD i 0)) := by
  have hb : bytesOf 1 (fi.tgts.getD i 0) = [fi.tgts.getD i 0] := by
    simp only [bytesOf, List.cons.injEq, and_true]; apply BitVec.eq_of_toNat_eq; simp
  rw [hb]; exact xgins_tgt_b h

set_option maxHeartbeats 32000000 in
/-- A binary operation without a fused branch. -/
theorem xgins_binN' {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {R : Nat × Jit.JS}
    {pc op : Nat} {d : Int}
    (hn : 8 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x4111e0#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (h15 : (f .GPR)[15]! = Gr[15]!) (hpm : pm.r = true)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 op)
    (h3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 pc) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 d)
    (h7 : (f .GPR)[7]! = e.j)
    (hop : 8 ≤ op ∧ op ≤ 26) (hfb : ¬(Jit.collectsFeedback op ∧ Jit.fbAt e.i pc = 0))
    (hf : ¬(Jit.isCompare op ∧ pc + opSize op < e.fi.fc.len ∧
      (e.fi.fc.byte (pc + opSize op) = 34 ∨ e.fi.fc.byte (pc + opSize op) = 35) ∧
      e.fi.tgts.getD (pc + opSize op) 0 = 0))
    (ht : R = Jit.jexec (Jit.genInsn pc op d) e.i s)
    (hB : ∀ (br : Option (Nat × Nat)) (f1 : Regs), Cfg f1 → f1 .RIP = &gen_binop#64 →
      (f1 .GPR)[4]! = sp - 64 → (f1 .GPR)[7]! = e.j → (f1 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc →
      (f1 .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 op → (f1 .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 d →
      XBr f1 8 9 br →
      (br = none ∨ (Jit.isCompare op ∧ pc + opSize op < e.fi.fc.len ∧
        (e.fi.fc.byte (pc + opSize op) = 34 ∨ e.fi.fc.byte (pc + opSize op) = 35) ∧
        e.fi.tgts.getD (pc + opSize op) 0 = 0 ∧
        br = some (e.fi.fc.byte (pc + opSize op), e.fi.fc.u16 (pc + opSize op + 1)))) →
      ⊢ XGSpec e Φ E (n - 8) f1 s (Jit.genBinop pc op d br) noRes) :
    ⊢ codeAt 0x411100#64 xginsCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      xginsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes R.1 f'⌝ ∗ xgW e n sp R.2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} :=
  xgins_binN (m := Jit.genBinop pc op d none) (r := noRes) hn hcfg hrip h4 hsp hs8 h15 hpm h2 h3 h6 h7
    (by rw [ht, Jit.xgins_m_binop pc d e.i s op hop hfb (by rw [e.hfc, e.htgts]; exact hf)])
    (fun f1 hc1 hr1 h41 h71 h61 h21 h11 h81 =>
      hB none f1 hc1 hr1 h41 h71 h61 h21 h11 ⟨h81, fun _ hb => nomatch hb⟩ (Or.inl rfl))

set_option maxHeartbeats 32000000 in
/-- The binary operations (`0x4111af`): fused with a following conditional jump or not. -/
theorem xgins_binB {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {R : Nat × Jit.JS}
    {pc op : Nat} {d : Int}
    (hn : 8 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x4111af#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (h15 : (f .GPR)[15]! = Gr[15]!) (hpm : pm.r = true)
    (h0 : (f .GPR)[0]! = e.fp) (h9 : (f .GPR)[9]! = e.fi.codeP)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 op)
    (h3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 pc)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 (opArgBytes op + 1))
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 d) (h7 : (f .GPR)[7]! = e.j)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op))
    (hop : 8 ≤ op ∧ op ≤ 26) (hpcl : pc + opSize op ≤ e.fi.fc.len)
    (hfb : ¬(Jit.collectsFeedback op ∧ Jit.fbAt e.i pc = 0))
    (ht : R = Jit.jexec (Jit.genInsn pc op d) e.i s)
    (hB : ∀ (br : Option (Nat × Nat)) (f1 : Regs), Cfg f1 → f1 .RIP = &gen_binop#64 →
      (f1 .GPR)[4]! = sp - 64 → (f1 .GPR)[7]! = e.j → (f1 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc →
      (f1 .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 op → (f1 .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 d →
      XBr f1 8 9 br →
      (br = none ∨ (Jit.isCompare op ∧ pc + opSize op < e.fi.fc.len ∧
        (e.fi.fc.byte (pc + opSize op) = 34 ∨ e.fi.fc.byte (pc + opSize op) = 35) ∧
        e.fi.tgts.getD (pc + opSize op) 0 = 0 ∧
        br = some (e.fi.fc.byte (pc + opSize op), e.fi.fc.u16 (pc + opSize op + 1)))) →
      ⊢ XGSpec e Φ E (n - 8) f1 s (Jit.genBinop pc op d br) noRes)
    (hfz : Jit.isCompare op → pc + opSize op < e.fi.fc.len →
      (e.fi.fc.byte (pc + opSize op) = 34 ∨ e.fi.fc.byte (pc + opSize op) = 35) →
      pc + opSize op + 2 < e.fi.fc.len)
    (hlen : e.fi.fc.len ≤ 65535) :
    ⊢ codeAt 0x411100#64 xginsCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      xginsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes R.1 f'⌝ ∗ xgW e n sp R.2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Hf
  ihave #Hfn := gP_fn $$ HP
  have hl := xgins_fn_len (p := e.fp) (fi := e.fi)
  rw [ptsN_eq_bytes] at hl
  ihave #Hl := hl $$ Hfn
  ihave %hro := xgins_fnro $$ Hfn
  obtain ⟨-, -, -, htl, -⟩ := hro
  have hnx : pc + opSize op < 2 ^ 31 := by omega
  generalize hG : f .GPR = G0 at *
  have e12 : gpr32 f 12 = BitVec.ofNat 32 (pc + opSize op) := by
    unfold gpr32; rw [hG, h12]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hl (v := BitVec.ofNat 32 e.fi.fc.len)
  all_goals try (rw [h0])
  all_goals try pside
  xstep Hc
  rw [e12] at hrip
  split at hrip
  · rename_i hj
    rw [xgins_jlen _ _ (by omega) hnx] at hj
    iapply (xgins_binN' hn hcfg hrip (by rw [hgpr]; exact h4) hsp hs8 (by rw [hgpr]; exact h15) hpm
      (by rw [hgpr]; exact h2) (by rw [hgpr]; exact h3) (by rw [hgpr]; exact h6) (by rw [hgpr]; exact h7)
      hop hfb (by omega) ht hB) $$ Hc HP HW Hf
  rename_i hj
  rw [xgins_jlen _ _ (by omega) hnx] at hj
  xstep Hc
  have e1 : gpr32 f 1 = BitVec.ofNat 32 op - BitVec.ofNat 32 19 := by
    unfold gpr32; xreg; exact xgins_leaw _ _ _ _ h2 (by decide)
  xstep Hc
  xstep Hc
  rw [e1] at hrip
  split at hrip
  · rename_i hja
    rw [xgins_ja, xgins_jak _ _ _ (by omega) (by omega) (by omega)] at hja
    iapply (xgins_binN' hn hcfg hrip (by xreg; exact h4) hsp hs8 (by xreg; exact h15) hpm (by xreg; exact h2)
      (by xreg; exact h3) (by xreg; exact h6) (by xreg; exact h7) hop hfb
      (by simp only [Jit.isCompare]; try delta Jit.Op.LT Op.SNE; simp; omega) ht hB) $$ Hc HP HW Hf
  rename_i hja
  rw [xgins_ja, xgins_jak _ _ _ (by omega) (by omega) (by omega)] at hja
  have hcmp : Jit.isCompare op = true := by simp only [Jit.isCompare]; try delta Jit.Op.LT Op.SNE; simp; omega
  have e12 : gpr32 f 12 = BitVec.ofNat 32 (pc + opSize op) := by
    unfold gpr32; xreg; rw [h12]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [e12, xgins_sx _ hnx] at hgpr
  ihave #Hu := xgins_code_1 (i := pc + opSize op) (by omega) $$ Hfn
  xstep Hc with Hu (v := e.fi.fc.code.getD (pc + opSize op) 0)
  all_goals try (rw [h9])
  all_goals try pside
  have hbl := (e.fi.fc.code.getD (pc + opSize op) 0).isLt
  have g14 : BitVec.setWidth 64 (e.fi.fc.code.getD (pc + opSize op) 0) =
      BitVec.ofNat 64 (e.fi.fc.byte (pc + opSize op)) := by
    unfold FnCode.byte; apply BitVec.eq_of_toNat_eq; simp
  have e14 : (BitVec.setWidth 64 (e.fi.fc.code.getD (pc + opSize op) 0)).setWidth 32 =
      BitVec.ofNat 32 (e.fi.fc.byte (pc + opSize op)) := by
    rw [g14]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  have e1 : gpr32 f 1 = BitVec.ofNat 32 (e.fi.fc.byte (pc + opSize op)) - BitVec.ofNat 32 34 := by
    unfold gpr32; xreg; exact xgins_leaw _ _ _ _ e14 (by decide)
  xstep Hc
  xstep Hc
  rw [e1] at hrip
  have hb256 : e.fi.fc.byte (pc + opSize op) < 256 := by unfold FnCode.byte; omega
  split at hrip
  · rename_i hja
    rw [xgins_ja, xgins_jak _ _ _ (by omega) (by omega) (by omega)] at hja
    iapply (xgins_binN' hn hcfg hrip (by xreg; exact h4) hsp hs8 (by xreg; exact h15) hpm (by xreg; exact h2)
      (by xreg; exact h3) (by xreg; exact h6) (by xreg; exact h7) hop hfb (by omega) ht hB) $$ Hc HP HW Hf
  rename_i hja
  rw [xgins_ja, xgins_jak _ _ _ (by omega) (by omega) (by omega)] at hja
  have htp := xgins_fn_tgtP (p := e.fp) (fi := e.fi)
  rw [ptsN_eq_bytes] at htp
  ihave #Htp := htp $$ Hfn
  ihave #Ht := xgins_tgt_1 (i := pc + opSize op) (by omega) $$ Hfn
  xstep Hc with Htp (v := e.fi.tgtP)
  all_goals try (rw [h0])
  all_goals try pside
  xstep Hc with Ht (v := e.fi.tgts.getD (pc + opSize op) 0)
  all_goals try (rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne, vector_set!_getElem!_eq])
  all_goals try pside
  xstep Hc
  split at hrip
  · rename_i hje
    rw [xgins_ob1, beq_iff_eq] at hje
    have hnop : e.fi.fc.byte (pc + opSize op) = 34 ∨ e.fi.fc.byte (pc + opSize op) = 35 := by omega
    have hlt : pc + opSize op < e.fi.fc.len := by omega
    iapply (xgins_fused (next := pc + opSize op) (nop := e.fi.fc.byte (pc + opSize op)) hn hcfg hrip
      (by xreg; exact h4) hsp hs8 (by xreg; exact h15) hpm (by xreg; exact h9) (by xreg) (by xreg; exact h12)
      (by xreg; exact g14) (by xreg; exact h2) (by xreg; exact h3) (by xreg; exact h5) (by xreg; exact h6)
      (by xreg; exact h7) rfl hnop (hfz hcmp hlt hnop) hlen
      (by rw [ht, Jit.xgins_m_fused pc d e.i s op hop hfb (by rw [e.hfc, e.htgts]; exact ⟨hcmp, hlt, hnop, hje⟩),
        e.hfc]) ?_) $$ Hc HP HW Hf
    intro f1 hc1 hr1 h41 h71 h61 h21 h11 h81 h91
    exact hB _ f1 hc1 hr1 h41 h71 h61 h21 h11 ⟨h81, fun b hb => by cases hb; exact h91⟩
      (Or.inr ⟨hcmp, hlt, hnop, hje, rfl⟩)
  rename_i hje
  rw [xgins_ob1, beq_iff_eq] at hje
  xstep Hc
  iapply (xgins_binN' hn hcfg hrip (by xreg; exact h4) hsp hs8 (by xreg; exact h15) hpm (by xreg; exact h2)
    (by xreg; exact h3) (by xreg; exact h6) (by xreg; exact h7) hop hfb (fun h => hje h.2.2.2) ht hB) $$ Hc HP HW Hf

set_option maxHeartbeats 32000000 in
/-- The arithmetic operations (`0x4111a0`): unary (`gen_unop`), binary (`gen_binop`), or a
comparison fused with the following conditional jump. -/
theorem xgins_arith {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {R : Nat × Jit.JS}
    {pc op : Nat} {d : Int}
    (hn : 8 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x4111a0#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (h15 : (f .GPR)[15]! = Gr[15]!) (hpm : pm.r = true)
    (h0 : (f .GPR)[0]! = e.fp) (h9 : (f .GPR)[9]! = e.fi.codeP)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 op)
    (h3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 pc)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 (opArgBytes op))
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 d) (h7 : (f .GPR)[7]! = e.j)
    (hop : 8 ≤ op ∧ op ≤ 32) (hpcl : pc + opSize op ≤ e.fi.fc.len)
    (hfb : ¬(Jit.collectsFeedback op ∧ Jit.fbAt e.i pc = 0))
    (ht : R = Jit.jexec (Jit.genInsn pc op d) e.i s)
    (hU : 27 ≤ op → ∀ f1 : Regs, Cfg f1 → f1 .RIP = &gen_unop#64 → (f1 .GPR)[4]! = sp - 64 →
      (f1 .GPR)[7]! = e.j → (f1 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc →
      (f1 .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 op → (f1 .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 d →
      ⊢ XGSpec e Φ E (n - 8) f1 s (Jit.genUnop pc op d) noRes)
    (hB : op ≤ 26 → ∀ (br : Option (Nat × Nat)) (f1 : Regs), Cfg f1 → f1 .RIP = &gen_binop#64 →
      (f1 .GPR)[4]! = sp - 64 → (f1 .GPR)[7]! = e.j → (f1 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc →
      (f1 .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 op → (f1 .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 d →
      XBr f1 8 9 br →
      (br = none ∨ (Jit.isCompare op ∧ pc + opSize op < e.fi.fc.len ∧
        (e.fi.fc.byte (pc + opSize op) = 34 ∨ e.fi.fc.byte (pc + opSize op) = 35) ∧
        e.fi.tgts.getD (pc + opSize op) 0 = 0 ∧
        br = some (e.fi.fc.byte (pc + opSize op), e.fi.fc.u16 (pc + opSize op + 1)))) →
      ⊢ XGSpec e Φ E (n - 8) f1 s (Jit.genBinop pc op d br) noRes)
    (hfz : Jit.isCompare op → pc + opSize op < e.fi.fc.len →
      (e.fi.fc.byte (pc + opSize op) = 34 ∨ e.fi.fc.byte (pc + opSize op) = 35) →
      pc + opSize op + 2 < e.fi.fc.len)
    (hlen : e.fi.fc.len ≤ 65535) :
    ⊢ codeAt 0x411100#64 xginsCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      xginsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes R.1 f'⌝ ∗ xgW e n sp R.2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Hf
  generalize hG : f .GPR = G0 at *
  xstep Hc
  have e1 : gpr32 f 1 = BitVec.ofNat 32 (op - 8) := by
    unfold gpr32; xreg; exact xgins_leasub _ _ _ _ h2 (by decide) hop.1
  xstep Hc
  xstep Hc
  rw [e1] at hrip
  split at hrip
  · rename_i hja
    rw [xgins_ja] at hja
    have hu : 27 ≤ op := by simp at hja; omega
    iapply (xgins_ecx (T := 0x411218#64) (c := 0x41121c#64) (X := &gen_unop#64) (m := Jit.genUnop pc op d) (r := noRes) (by simp [xginsEcx]) hn hcfg hrip
      (by xreg; exact h4) hsp hs8 (by xreg; exact h15) hpm (by xreg; exact h3) (by xreg; exact h6)
      (by rw [ht, Jit.xgins_m_unop pc d e.i s op ⟨hu, hop.2⟩ hfb]) ?_) $$ Hc HP HW Hf
    intro f1 hc1 hr1 h41 hk1 h61 h11
    exact hU hu f1 hc1 hr1 h41 (by rw [hk1 7 (by decide) (by decide) (by decide)]; xreg; exact h7) h61
      (by rw [hk1 2 (by decide) (by decide) (by decide)]; xreg; exact h2) h11
  · rename_i hja
    rw [xgins_ja] at hja
    have hb : op ≤ 26 := by simp at hja; omega
    have hpn : pc + opSize op = pc + 1 + opArgBytes op := by rw [opSize]; omega
    have hob2 : opArgBytes op ≤ 2 := by unfold opArgBytes; (repeat' split) <;> omega
    have e5 : gpr32 f 5 = BitVec.ofNat 32 (opArgBytes op) := by unfold gpr32; xreg; exact h5
    xstep Hc
    rw [e5] at hgpr
    have e3 : gpr32 f 3 = BitVec.ofNat 32 pc := by unfold gpr32; xreg; exact h3
    have e5 : gpr32 f 5 = BitVec.ofNat 32 (opArgBytes op + 1) := by
      unfold gpr32; xreg; apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    have e12 : (f .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op) := by
      xreg; unfold opSize at *
      apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat h3; simp [BitVec.toNat_add] at this ⊢
      omega
    iapply (xgins_binB hn hcfg hrip (by xreg; exact h4) hsp hs8 (by xreg; exact h15) hpm (by xreg; exact h0)
      (by xreg; exact h9) (by xreg; exact h2) (by xreg; exact h3) (by xreg; apply BitVec.eq_of_toNat_eq; simp) (by xreg; exact h6)
      (by xreg; exact h7) e12 ⟨hop.1, hb⟩ hpcl hfb ht (hB hb) hfz hlen) $$ Hc HP HW Hf

end SafeJIT.X86.Sep
