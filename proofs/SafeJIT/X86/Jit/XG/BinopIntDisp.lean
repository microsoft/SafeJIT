import SafeJIT.X86.Jit.XG.BinopIntAr
import SafeJIT.X86.Jit.XG.BinopIntC

/-! `gen_binop_int`: after the guards (`0x410956`), the dispatch between the comparisons (with
their condition code from the table at `0x419cd0`) and the arithmetic. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Jit

theorem jgr_genIntArith (op : Nat) : JGr 200 (genIntArith op) := by
  unfold genIntArith ALU MOV IMUL TEST CQO IDIV MOVSXD SHIFT_CL
  jgr

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xbi_ccl (op : Nat) : Jit.compareCc op < 16 := by
  unfold Jit.compareCc
  repeat' split
  all_goals decide

/-- The body of `gen_binop_int` after the loads and guards. -/
def xbiBody (op : Nat) (d : Int) (br : Option (Nat × Nat)) : Jit.JM Unit :=
  if Jit.isCompare op then xbiCmp br (Jit.compareCc op) d
  else do
    Jit.genIntArith op
    Jit.boxInt Jit.RAX
    Jit.storeStack Jit.RAX (d - 2) Jit.AT_INT

theorem xbi_body (op : Nat) (d : Int) (br : Option (Nat × Nat)) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.genBinopInt op d br) i s = Jit.jexec (xbiBody op d br) i
      (Jit.jexec (Jit.guardInt Jit.RCX (d - 1)) i (Jit.jexec (Jit.guardInt Jit.RAX (d - 2)) i
        (Jit.jexec (Jit.loadStack Jit.RCX (d - 1)) i (Jit.jexec (Jit.loadStack Jit.RAX (d - 2)) i s).2).2).2).2 := by
  cases br <;> rfl

theorem xbi_ja (op : Nat) (hop : op < 256) :
    (BitVec.ofBool ((BitVec.ofNat 32 op - 19#32).usubOverflow 7#32) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 op - 19#32 - 7#32 == 0) = 0#1) ↔ (op < 19 ∨ 26 < op) := by
  have hx : (BitVec.ofNat 32 op).toNat = op := by simp; omega
  generalize BitVec.ofNat 32 op = x at hx ⊢
  subst hx
  have h' : x < 256#32 := by bv_omega
  have e : (x.toNat < 19 ∨ 26 < x.toNat) ↔ (x < 19#32 ∨ 26#32 < x) := by
    simp only [BitVec.lt_def]; simp
  rw [e]
  bv_decide

theorem xbi_jne (op : Nat) (hop : op < 256) :
    (BitVec.ofBool (BitVec.ofNat 32 op - 19#32 - 7#32 == 0) = 0#1) ↔ op ≠ 26 := by
  have hx : (BitVec.ofNat 32 op).toNat = op := by simp; omega
  generalize BitVec.ofNat 32 op = x at hx ⊢
  subst hx
  have h' : x < 256#32 := by bv_omega
  have e : x.toNat ≠ 26 ↔ x ≠ 26#32 := by
    constructor
    · intro h h2; exact h (by rw [h2]; rfl)
    · intro h h2; exact h (BitVec.eq_of_toNat_eq (by rw [h2]; rfl))
  rw [e]
  bv_decide

variable [G : EngineGS]
variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds deopt_if_spec.Stmt]
  [SafeJIT.Holds branch_fwd_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]
  [SafeJIT.Holds store_stack_spec.Stmt] [SafeJIT.Holds box_int_spec.Stmt]
  [SafeJIT.Holds jump_to_pc_if_spec.Stmt] [SafeJIT.Holds box_bool_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- From `0x410956` (`r15d = op`, after the guards): the comparisons and the arithmetic. -/
theorem xbi_disp {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w7 : BitVec 64}
    {d : Int} {op : Nat} {br : Option (Nat × Nat)}
    (hn : 54 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x410956#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hR : XbiR e d (f .GPR)) (h15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 op) (hop : op < 256)
    (hbr : XBr f 12 14 br) (hbr' : XBrOk e.fi.fc.len br)
    (hd0 : 2 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 1024 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) (hpm : pm.r = true) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗ xbiFr Gr sp w7 -∗
      xbiRet E Φ e n sp ra dq pm Gr (Jit.jexec (xbiBody op d br) e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Fr Ret
  ihave #HR := gP_ctx $$ HP
  ihave %hpr := rtCtx_pm $$ HR
  have g3 := hR.r3
  have g13 := hR.r13
  clear hR
  obtain ⟨h12, h14⟩ := hbr
  generalize hG : f .GPR = G0 at *
  -- lea -0x13(%r15),%eax; cmp $7,%eax; ja 0x4109d0
  xstep Hc
  have hx : BitVec.setWidth 32 (G0[15]! + 18446744073709551597#64) = BitVec.ofNat 32 op - 19#32 := by
    rw [← h15]; bv_omega
  rw [hx] at hgpr
  have e0 : gpr32 f 0 = BitVec.ofNat 32 op - 19#32 := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    exact BitVec.setWidth_setWidth_of_le _ (by decide)
  have x0 : (f .GPR)[0]! = BitVec.ofNat 64 (op - 19) ∨ op < 19 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    by_cases h : op < 19
    · exact .inr h
    · left; apply BitVec.eq_of_toNat_eq; simp; omega
  have x4 : (f .GPR)[4]! = sp - 56 := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have xR : XbiR e d (f .GPR) := by rw [hgpr]; exact xbiR_set (by decide) (by decide) ⟨g3, g13⟩
  have x15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 op := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h15
  have x12 : (f .GPR)[12]!.setWidth 32 = xbiBop br := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h12
  have x14 : ∀ b, br = some b → (f .GPR)[14]!.setWidth 32 = BitVec.ofNat 32 b.2 := fun b hb => by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h14 b hb
  clear hgpr h4 h15 h12 h14 g3 g13 hx hG
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  xstep Hc
  rw [e0] at hrip
  clear hsf hpf hof hzmm
  by_cases hc : op < 19 ∨ 26 < op
  · rw [if_pos ((xbi_ja op hop).2 hc)] at hrip
    have hnc : ¬ (Jit.isCompare op = true) := by
      simp [Jit.isCompare, Jit.Op.LT, SafeJIT.Sep.Op.SNE]; omega
    have hb : (Jit.jexec (xbiBody op d br) e.i s).2 = (Jit.jexec (Jit.boxInt Jit.RAX >>= fun _ =>
        Jit.storeStack Jit.RAX (d - 2) Jit.AT_INT) e.i (Jit.jexec (Jit.genIntArith op) e.i s).2).2 := by
      rw [xbiBody, if_neg hnc]; rfl
    rw [hb]
    have hgl := (Jit.jgr_genIntArith op).h e.i s
    iapply (xbi_ar (N := n - 7) (c := sp - 56) (d := d) (s := s) (by omega) hcfg hrip
      (by rw [hgpr]; exact x4) (by bv_omega) (by bv_omega) (by rw [hgpr]; exact xR)
      (by rw [hgpr]; exact x15) hop (by omega) (by omega)) $$ Hc HP HW
    iintro %f' %⟨hc', hr', h4', hR'⟩ HW
    iapply (xbi_bi hn hc' hr' h4' hsp hal hs8 hR' hd0 hd (by omega) hpm) $$ Hc HP HW Fr Ret
  · rw [if_neg (fun h => hc ((xbi_ja op hop).1 h))] at hrip
    have hcmp : Jit.isCompare op = true := by
      simp [Jit.isCompare, Jit.Op.LT, SafeJIT.Sep.Op.SNE]; omega
    have hb : (Jit.jexec (xbiBody op d br) e.i s).2 = (Jit.jexec (xbiCmp br (Jit.compareCc op) d) e.i s).2 := by
      rw [xbiBody, if_pos hcmp]
    rw [hb]
    have hz : G1[0]! = BitVec.ofNat 64 (op - 19) := x0.resolve_right (by omega)
    clear x0 hb hcmp hcf
    xstep Hc
    xstep Hc
    rw [e0] at hrip
    have hR5 : XbiR e d (f .GPR) := by rw [hgpr]; exact xbiR_set (by decide) (by decide) xR
    have h45 : (f .GPR)[4]! = sp - 56 := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact x4
    have y12 : (f .GPR)[12]!.setWidth 32 = xbiBop br := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact x12
    have y14 : ∀ b, br = some b → (f .GPR)[14]!.setWidth 32 = BitVec.ofNat 32 b.2 := fun b hb => by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact x14 b hb
    have h05 : (f .GPR)[0]! = BitVec.ofNat 64 (op - 19) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hz
    by_cases h26 : op = 26
    · rw [if_neg (fun h => ((xbi_jne op hop).1 h) h26)] at hrip
      have h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 (Jit.compareCc op) := by
        subst h26; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rfl
      iapply (xbi_cmp (by omega) hcfg hrip h45 hsp hal hs8 hR5 h5 (xbi_ccl op) ⟨y12, y14⟩ hbr' hd0 hd (by omega) hF hpm)
        $$ Hc HP HW Fr Ret
    · rw [if_pos ((xbi_jne op hop).2 h26)] at hrip
      have hops : op = 19 ∨ op = 20 ∨ op = 21 ∨ op = 22 ∨ op = 23 ∨ op = 24 ∨ op = 25 := by omega
      have had : BitVec.ofNat 64 (op - 19) <<< 2#2 + 4299984#64 = BitVec.ofNat 64 (4299984 + 4 * (op - 19)) := by
        rcases hops with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hcc : Jit.compareCc op = xbiCc.getD (op - 19) 0 := by
        rcases hops with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      ihave #Hj := xbi_cc (pm := e.pm) (k := op - 19) (by omega) $$ HR
      clear hgpr hz
      generalize hG2 : f .GPR = G2 at *
      xstep Hc with Hj (v := BitVec.ofNat 32 (xbiCc.getD (op - 19) 0))
      all_goals try rw [h05, had]
      all_goals try (simpa using (huser 0 (by simp [bytesOf])).canonical)
      all_goals try (exact hdat.load4 hfit)
      all_goals try (simpa using hdat.readable hfit hpr (n := 4) (off := 0) (by simp [bytesOf]))
      have h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 (Jit.compareCc op) := by
        rw [hgpr, hcc]; simp (disch := decide) only [vector_set!_getElem!_self]; exact xbi_ps1 _
      have h46 : (f .GPR)[4]! = sp - 56 := by xreg; exact h45
      have hR6 : XbiR e d (f .GPR) := by rw [hgpr]; exact xbiR_set (by decide) (by decide) hR5
      have z12 : (f .GPR)[12]!.setWidth 32 = xbiBop br := by xreg; exact y12
      have z14 : ∀ b, br = some b → (f .GPR)[14]!.setWidth 32 = BitVec.ofNat 32 b.2 := fun b hb => by
        xreg; exact y14 b hb
      clear hgpr
      generalize hG3 : f .GPR = G3 at *
      xstep Hc
      iapply (xbi_cmp (by omega) hcfg hrip (by rw [hgpr]; exact h46) hsp hal hs8 (by rw [hgpr]; exact hR6)
        (by rw [hgpr]; exact h5) (xbi_ccl op) ⟨by rw [hgpr]; exact z12, fun b hb => by rw [hgpr]; exact z14 b hb⟩
        hbr' hd0 hd (by omega) hF hpm) $$ Hc HP HW Fr Ret

end SafeJIT.X86.Sep
