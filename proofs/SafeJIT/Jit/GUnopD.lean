import SafeJIT.Jit.GUnop

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem jm_ite_bind {α β} (c : Prop) [Decidable c] (a b : JM α) (f : α → JM β) :
    ((if c then a else b) >>= f) = if c then a >>= f else b >>= f := by split <;> rfl

def unDisp (op : Nat) (k : Int) (st : Nat) : JM Unit :=
  if st = S_INT then genUnopInt op k
  else if st = S_BOOL then genUnopBool k
  else if st = S_DOUBLE then genUnopDouble op k
  else genUnopGeneric op k

theorem unDisp_int {op : Nat} {k : Int} {st : Nat} (h : st = 1) : unDisp op k st = genUnopInt op k := by
  subst h; rfl
theorem unDisp_bool {op : Nat} {k : Int} {st : Nat} (h : st = 3) : unDisp op k st = genUnopBool k := by
  subst h; rfl
theorem unDisp_dbl {op : Nat} {k : Int} {st : Nat} (h : st = 2) : unDisp op k st = genUnopDouble op k := by
  subst h; rfl

theorem genUnop_eq {pc op d : Nat} (hd1 : 1 ≤ d) :
    genUnop pc op (d : Int) = (do
      let i ← read
      unDisp op ((d - 1 : Nat) : Int) (strategy i pc)) := by
  have hk : (d : Int) - 1 = ((d - 1 : Nat) : Int) := by omega
  unfold genUnop
  rw [hk]
  simp (config := {contextual := true}) only [unDisp, genUnopInt, genUnopBool, genUnopDouble, genUnopGeneric, udArith,
    unIntPre, unIntBody, bind_assoc, jm_ite_bind, pure_bind, ↓reduceIte]

theorem strategy_le (i : JIn) (pc : Nat) : strategy i pc ≤ 5 := by
  dsimp only [strategy, S_NO_FEEDBACK, S_ARRAY, S_GENERIC, S_BOOL, S_INT, S_DOUBLE]
  repeat' split
  all_goals decide

theorem strat_of_bv {i : JIn} {pc : Nat} {v : Nat} {o b : BitVec 8} (ho : i.fc.byte pc = o.toNat)
    (hb : fbAt i pc = b.toNat) (hv : v < 6) (h : stratBV o b = BitVec.ofNat 64 v) : strategy i pc = v := by
  rw [← strategy_bv i pc o b ho hb] at h
  exact (ofNat_eq_small (by have := strategy_le i pc; omega) (by omega)).1 h

theorem unDisp_gen {op : Nat} {k : Int} {st : Nat} (h : st ≠ 1 ∧ st ≠ 2 ∧ st ≠ 3) :
    unDisp op k st = genUnopGeneric op k := by
  unfold unDisp; simp only [S_INT, S_BOOL, S_DOUBLE]
  rw [if_neg h.1, if_neg h.2.2, if_neg h.2.1]

theorem strat_gen_bv {i : JIn} {pc : Nat} {o b : BitVec 8} (ho : i.fc.byte pc = o.toNat)
    (hb : fbAt i pc = b.toNat) (h : stratBV o b ≠ 1 ∧ stratBV o b ≠ 2 ∧ stratBV o b ≠ 3) :
    strategy i pc ≠ 1 ∧ strategy i pc ≠ 2 ∧ strategy i pc ≠ 3 := by
  rw [← strategy_bv i pc o b ho hb] at h
  refine ⟨fun e => h.1 ?_, fun e => h.2.1 ?_, fun e => h.2.2 ?_⟩ <;> rw [e] <;> rfl

theorem shr_fix (x : BitVec 64) (o : BitVec 8) : x >>> (o.toNat % 64) = x >>> (o.setWidth 6) := by
  rw [BitVec.ushiftRight_eq']; simp [BitVec.toNat_setWidth]

open Lean Elab Tactic Meta in
/-- Clear every hypothesis except the given variables and the propositions only about them. -/
elab "keep_only " xs:ident* : tactic => withMainContext do
  let keep ← xs.mapM fun x => return (← getLocalDeclFromUserName x.getId).fvarId
  let mut g ← getMainGoal
  for d in (← getLCtx).decls.toArray.reverse do
    let some d := d | continue
    if d.isImplementationDetail || keep.contains d.fvarId then continue
    let t ← instantiateMVars d.type
    let ok := (← isProp t) && !t.hasAnyFVar (fun f => !keep.contains f)
    unless ok do
      try g ← g.clear d.fvarId catch _ => pure ()
  replaceMainGoal [g]

open Lean Elab Tactic Meta in
elab "sl_pc_notin " ns:num* : tactic => do
  let pc ← SafeJIT.Sep.slGoalPc (← Lean.Elab.Tactic.getMainGoal)
  if ns.any (·.getNat = pc) then throwError "sl_pc_notin: pc {pc}"

open Lean Elab Tactic Meta in
elab "sl_pc_is " n:num : tactic => do
  let pc ← SafeJIT.Sep.slGoalPc (← getMainGoal)
  unless pc = n.getNat do throwError "sl_pc_is: pc {pc}"

variable [G : EngineGS]

theorem gspec_exec {α} {e : GEnv} {Φ : Byte → IP} {n : Nat} {a : Addr} {y f : Nat → BitVec 64} {s : JS}
    {m m' : JM α} {r : α → BitVec 64 → Prop} (h : exec m e.i s = exec m' e.i s)
    (H : ⊢ GSpec e Φ n a y f s m r) : ⊢ GSpec e Φ n a y f s m' r := by
  unfold GSpec at *; rw [← h]; exact H

theorem gRo_fb {e : GEnv} : gRo e ⊢ ptsN (e.fp + 80#64) .discard rwPerm 8 e.fi.fbP := by
  unfold gRo fnRo; iintro ⟨⟨-, -, -, -, -, -, -, -, -, -, Hp, -⟩, -⟩; iexact Hp

theorem gRo_code {e : GEnv} : gRo e ⊢ ptsN (e.fp + 32#64) .discard rwPerm 8 e.fi.codeP ∗
    bytesQ e.fi.codeP .discard rwPerm e.fi.fc.code := by
  unfold gRo fnRo; iintro ⟨⟨-, -, -, -, Hp, -, -, -, -, -, -, Hc, -⟩, -⟩; iframe Hp Hc

set_option hygiene false in
local macro "un_fin " P:term ", " pf:term ", " L:term ", " w:term : tactic => `(tactic| (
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
local macro "un_leaf" : tactic => `(tactic| first
  | (sl_pc_is 1073799736; un_fin strategy e.i pc = 1, (strat_of_bv (hv := by decide)), unDisp_int,
      (w_unopInt (e := e) (Φ := Φ) (n := n) (f := f) (s := s) (op := op) (d := d) (by omega) hn' hc
        (by first | assumption | rfacts) (by first | assumption | rfacts) hop hd1 hd hds (by omega)))
  | (sl_pc_is 1073799632; un_fin strategy e.i pc = 3, (strat_of_bv (hv := by decide)), unDisp_bool,
      (w_unopBool (e := e) (Φ := Φ) (n := n) (f := f) (s := s) (d := d) (by omega) hn' hc
        (by first | assumption | rfacts) hd1 hd hds (by omega)))
  | (sl_pc_is 1073801116; un_fin strategy e.i pc = 2, (strat_of_bv (hv := by decide)), unDisp_dbl,
      (w_unopDouble (e := e) (Φ := Φ) (n := n) (f := f) (s := s) (op := op) (d := d) (by omega) hn' hc
        (by first | assumption | rfacts) (by first | assumption | rfacts) hop hd1 hd hds (by omega)))
  | (sl_pc_is 1073797416; un_fin strategy e.i pc ≠ 1 ∧ strategy e.i pc ≠ 2 ∧ strategy e.i pc ≠ 3,
      strat_gen_bv, unDisp_gen, (w_unopGeneric (e := e) (Φ := Φ) (n := n) (f := f) (s := s) (op := op) (d := d)
          (by omega) hn' hc (by first | assumption | rfacts) (by first | assumption | rfacts) hop hd1 hd hds (by omega))))

set_option maxHeartbeats 32000000 in
theorem w_unop {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {pc op d : Nat}
    (hn : 50 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 pc)
    (h12 : y 12 = BitVec.ofNat 64 op) (h13 : y 13 = BitVec.ofNat 64 d) (hpc : pc < e.fi.fc.len)
    (hop : op < 256) (hd1 : 1 ≤ d) (hd : e.i.fc.nlocals + d < 2 ^ 20) (hds : d ≤ s.stype.length)
    (hl : s.buf.length + 30 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_unop#64 y f s (genUnop pc op (d : Int)) noRes := by
  rw [genUnop_eq hd1]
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
  icases HG with ⟨Hos, HS, He, HA, HJC, HF, HX, HM, HD, HB⟩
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
  · unfold gW gR; iframe Hs Hos HS He HA HJC HF HX HM HD HB
  generalize e.i.fb.getD pc 0 = b at *
  generalize e.fi.fc.code.getD pc 0 = o at *
  repeat' (first | sl_cases | un_leaf | sl_step Hc)

end SafeJIT.Jit
