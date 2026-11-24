import SafeJIT.RV.Jit.GBinopInt
import SafeJIT.RV.Jit.GBinopDbl
import SafeJIT.RV.Jit.GUnopD

/-! `gen_binop`: dispatch on the feedback strategy to the int, double or generic generator. -/

set_option linter.unusedSimpArgs false

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def biDisp (op : Nat) (ka kb : Int) (br : Option (Nat × Nat)) (st : Nat) : JM Unit :=
  if st = S_INT then genBinopInt op ka kb br
  else if st = S_DOUBLE then genBinopDouble op ka kb br
  else genBinopGeneric op ka kb br

theorem ite_prop_ne {α} (P Q : Prop) [Decidable P] [Decidable Q] [Decidable (P ≠ Q)] (a b : α) :
    (if P ≠ Q then a else b) = (if decide P ≠ decide Q then a else b) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem genBinop_disp {pc op d : Nat} {br : Option (Nat × Nat)} (hd2 : 2 ≤ d) :
    genBinop pc op (d : Int) br = (do
      let i ← read
      biDisp op ((d - 2 : Nat) : Int) ((d - 1 : Nat) : Int) br (strategy i pc)) := by
  have hk1 : (d : Int) - 2 = ((d - 2 : Nat) : Int) := by omega
  have hk2 : (d : Int) - 1 = ((d - 1 : Nat) : Int) := by omega
  unfold genBinop
  rw [hk1, hk2]
  refine congrArg (fun f => (read : JM JIn) >>= f) (funext fun i => ?_)
  dsimp only
  unfold biDisp
  by_cases h1 : strategy i pc = S_INT
  · rw [if_pos h1, if_pos h1]
    rcases br with _ | ⟨o, t⟩ <;>
      simp only [genBinopInt, biBody, biCmpN, biIntTl, biBoolTl, bind_assoc, jm_ite_bind,
        Option.map_some, Option.some.injEq]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : strategy i pc = S_DOUBLE
    · rw [if_pos h2, if_pos h2]
      rcases br with _ | ⟨o, t⟩ <;>
        simp only [genBinopDouble, bdArith, bdCmp, jm_ite_bind, ite_prop_ne, Option.map_some, Option.some.injEq]
    · rw [if_neg h2, if_neg h2]
      rcases br with _ | ⟨o, t⟩ <;> simp only [genBinopGeneric, Option.map_some, Option.some.injEq]

theorem biDisp_int {op : Nat} {ka kb : Int} {br : Option (Nat × Nat)} {st : Nat} (h : st = 1) :
    biDisp op ka kb br st = genBinopInt op ka kb br := by
  subst h; rfl

theorem biDisp_dbl {op : Nat} {ka kb : Int} {br : Option (Nat × Nat)} {st : Nat} (h : st = 2) :
    biDisp op ka kb br st = genBinopDouble op ka kb br := by
  subst h; rfl

theorem biDisp_gen {op : Nat} {ka kb : Int} {br : Option (Nat × Nat)} {st : Nat} (h : st ≠ 1 ∧ st ≠ 2) :
    biDisp op ka kb br st = genBinopGeneric op ka kb br := by
  unfold biDisp; simp only [S_INT, S_DOUBLE]; rw [if_neg h.1, if_neg h.2]

theorem strat_gen2_bv {i : JIn} {pc : Nat} {o b : BitVec 8} (ho : i.fc.byte pc = o.toNat)
    (hb : fbAt i pc = b.toNat) (h : stratBV o b ≠ 1 ∧ stratBV o b ≠ 2) :
    strategy i pc ≠ 1 ∧ strategy i pc ≠ 2 := by
  rw [← strategy_bv i pc o b ho hb] at h
  refine ⟨fun e => h.1 ?_, fun e => h.2 ?_⟩ <;> rw [e] <;> rfl

variable [G : EngineGS] [GDeps]

set_option hygiene false in
local macro "bn_fin " P:term ", " pf:term ", " L:term ", " w:term : tactic => `(tactic| (
  sl_regs z hz
  rcarry hz
  have hret : Clobbers y z callerSaved := by rret
  have hc : GC e z := ⟨r0y, r3, by rw [hclT 2 (by decide)]; exact hsp0, r10⟩
  have hS : $P := $pf ho hb (by
    clear hz hclT hret; simp only [updX, r0y] at *; simp at *; (try simp only [shr_fix] at *); unfold stratBV; keep_only o b; bv_decide)
  rw [$L:term hS]
  iapply gspec_tail hret (hclT 1 (by decide)) (hclT 2 (by decide)) $w $$ [] [HW] K
  · unfold gP; iframe Hc HR HΦ Hfi
  · iexact HW))

set_option hygiene false in
local macro "bn_leaf" : tactic => `(tactic| first
  | (sl_pc_is 1073802344; bn_fin strategy e.i pc = 1, (strat_of_bv (hv := by decide)), biDisp_int,
      (w_binopInt (e := e) (Φ := Φ) (n := n) (f := f) (s := s) (op := op) (d := d) (br := br) (by omega) hn' hc
        (by first | assumption | rfacts) (by first | assumption | rfacts) (by first | assumption | rfacts)
        (by first | assumption | rfacts) hop hbr hd2 hd hds hl hF))
  | (sl_pc_is 1073803544; bn_fin strategy e.i pc = 2, (strat_of_bv (hv := by decide)), biDisp_dbl,
      (w_binopDouble (e := e) (Φ := Φ) (n := n) (f := f) (s := s) (op := op) (d := d) (br := br) (by omega) hn' hc
        (by first | assumption | rfacts) (by first | assumption | rfacts) (by first | assumption | rfacts)
        (by first | assumption | rfacts) hop hbr hd2 hd hds hl hF))
  | (sl_pc_is 1073804160; bn_fin strategy e.i pc ≠ 1 ∧ strategy e.i pc ≠ 2, strat_gen2_bv, biDisp_gen,
      (w_binopGeneric (e := e) (Φ := Φ) (n := n) (f := f) (s := s) (op := op) (d := d) (br := br) (by omega) hn' hc
        (by first | assumption | rfacts) (by first | assumption | rfacts) (by first | assumption | rfacts)
        (by first | assumption | rfacts) hop hbr hd2 hd hds (by omega) hF)))

set_option maxHeartbeats 32000000 in
/-- `gen_binop(j, pc, op, d, branch_op, branch_target)`: dispatch on the feedback strategy. -/
theorem w_binop {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {pc op d : Nat}
    {br : Option (Nat × Nat)}
    (hn : 66 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 pc)
    (h12 : y 12 = BitVec.ofNat 64 op) (h13 : y 13 = BitVec.ofNat 64 d) (h14 : y 14 = brOpV br)
    (h15 : y 15 = brTgV br) (hpc : pc < e.fi.fc.len)
    (hop : op < 256) (hbr : brOk e.i.fc.len br) (hd2 : 2 ≤ d) (hd : e.i.fc.nlocals + d < 2 ^ 20) (hds : d ≤ s.stype.length)
    (hl : s.buf.length + 62 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_binop#64 y f s (genBinop pc op (d : Int) br) noRes := by
  rw [genBinop_disp hd2]
  have ho : e.i.fc.byte pc = (e.fi.fc.code.getD pc 0).toNat := by rw [e.hfc]; rfl
  have hb : fbAt e.i pc = (e.i.fb.getD pc 0).toNat := rfl
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ HW K
  rw [exec_bind, exec_read]
  ihave #Hfb := gRo_fb $$ Hfi
  ihave #⟨Hcp, Hcb⟩ := gRo_code $$ Hfi
  have hfbl := e.hfbl
  ihave ⟨Ha, Wa⟩ := bytesQ_read _ pc e.fi.codeP (by unfold FnCode.len at hpc; omega) $$ Hcb
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR
  icases HG with ⟨Hos, HS, He, HA, HJC, HF, HX, HM, HD, HB, %hTL⟩
  ihave ⟨Hb, Wb⟩ := bytesQ_read _ pc e.fbp (by omega) $$ HB
  rinit y
  have hsp0 := hc.sp
  have r0y : y 0 = 0 := hc.r0
  have hj := e.hj
  rw [← hc.r10] at hj
  sl_step Hc with HX
  all_goals try exact hj
  all_goals try exact hc.r10
  all_goals try exact e.hj
  sl_steps Hc
  sl_step Hc with Hfb
  all_goals try (have := e.hfp; bv_omega)
  sl_step Hc with Hcp
  all_goals try (have := e.hfp; bv_omega)
  sl_steps Hc
  sl_step Hc with Hb
  all_goals try (rw [h11, e.hfb])
  sl_steps Hc
  sl_step Hc with Ha
  all_goals try (rw [h11])
  ihave HB := Wb $$ Hb
  iclear Ha Wa
  ihave HW : gW e n (y 2) s $$ [Hs Hos HS He HA HJC HF HX HM HD HB]
  · unfold gW gR; iframe Hs Hos HS He HA HJC HF HX HM HD HB; ipureintro; exact hTL
  generalize e.i.fb.getD pc 0 = b at *
  generalize e.fi.fc.code.getD pc 0 = o at *
  repeat' (first | sl_cases | bn_leaf | sl_step Hc)

end SafeJIT.Jit
