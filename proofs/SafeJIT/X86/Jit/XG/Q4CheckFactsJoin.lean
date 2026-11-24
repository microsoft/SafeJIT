import SafeJIT.X86.Jit.XG.CheckFactsCode

/-! `check_facts` (`src/x86_64/jit.c`): the join `0x40e786` of the loop body (the store of the
local's new abstract type into `ltype`, the reload of `j->fn`), and the loop invariant `xcfH`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The registers at the loop head (`0x40e6c0`) and latch (`0x40e794`): `rsi = j->fn`. -/
def xcfH (e : XGEnv) (sp : Addr) (fv : BitVec 64) (l : Nat) (a : Addr) (f : Regs) : Prop :=
  Cfg f ∧ f .RIP = a ∧ (f .GPR)[4]! = sp - 72 ∧ (f .GPR)[3]! = e.j ∧ (f .GPR)[12]! = fv ∧
    (f .GPR)[14]! = BitVec.ofNat 64 l ∧ (f .GPR)[6]! = e.fp

theorem xcf_tyinv {st lt : List Nat} {ss : List Int} {l t : Nat} (h : xjTyInv st ss lt) (ht : t < 256) :
    xjTyInv st ss (lt.set l t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, by simpa using h3, by simpa using h4, h5, ?_, by simpa using h7⟩
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact h6 x hx
  · exact ht

set_option maxHeartbeats 8000000 in
/-- The join `0x40e786`: `ltype[l] = t; rsi = j->fn`. -/
theorem xcf_join {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {sp : Addr} {fv : BitVec 64} {l t : Nat}
    (hP : xcfP e sp fv l t 0x40e786#64 f) (ht : t ≤ 4) (hlo : l < e.fi.fc.nlocals) :
    ⊢ codeAt 0x40e690#64 xcfCode -∗ xgW e (n - 9) (sp - 72) s -∗ slots (sp - 72) 3 -∗
      xcfK e Φ E n sp (xcfH e sp fv l 0x40e794#64) { s with ltype := s.ltype.set l t } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HW Sc K
  obtain ⟨hcfg, hrip, h4, h3, h12, h13, h5⟩ := hP
  generalize hG : f .GPR = G0 at *
  ihave ⟨%htl, HT, Cl⟩ := xgW_types $$ HW
  unfold xjTypes
  ihave ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩ := HT
  have hll : l < s.ltype.length := by rw [htl.2.2.1, e.hfc]; omega
  have hinv' := xcf_tyinv (l := l) hinv (show t < 256 by omega)
  -- mov 0x150(%rbx),%rax
  rw [ptsN_eq_bytes 8 (e.j + 336#64) pl]
  xstep Hc with Ppl (v := pl)
  all_goals try (rw [h3])
  all_goals try pside
  -- mov %bpl,(%rax,%r14,1)
  have hd8 : BitVec.setWidth 8 (BitVec.ofNat 64 t) = BitVec.ofNat 8 t := by
    apply BitVec.eq_of_toNat_eq; first | simp | (simp; omega)
  ihave ⟨Pt, Ml⟩ := xg_mset8 (k := l) (by simp; omega) $$ Ml
  rw [ptsN_eq_bytes 1 (pl + BitVec.ofNat 64 l) _]
  xstep Hc with Pt writes (bytesOf 1 ((BitVec.ofNat 8 t : BitVec 8) : BitVec (8 * 1)))
  all_goals try xreg
  all_goals try (simp only [h13, h5])
  all_goals try (simp only [hd8])
  all_goals try pside
  ihave Pt := ptsN_of_bytes $$ Pt
  ihave Ml := Ml $$ Pt
  ihave Ppl := ptsN_of_bytes $$ Ppl
  have hMl : mblock pl s.ltype.length ((s.ltype.map (BitVec.ofNat 8)).set l (BitVec.ofNat 8 t)) =
      mblock pl (s.ltype.set l t).length ((s.ltype.set l t).map (BitVec.ofNat 8)) := by simp [List.map_set]
  ihave Ml := xg_cv hMl $$ Ml
  ihave HW := Cl $$ %s.stype %s.ssrc %(s.ltype.set l t) %⟨rfl, rfl, by simp⟩ [Pps Ppq Ppl Ms Mq Ml]
  · iexists ps, pq, pl
    isplitr
    · ipureintro; exact hinv'
    iframe
  have a3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have a4 : (f .GPR)[4]! = sp - 72 := by xreg; exact h4
  have a12 : (f .GPR)[12]! = fv := by xreg; exact h12
  have a13 : (f .GPR)[14]! = BitVec.ofNat 64 l := by xreg; exact h13
  have a5 : (f .GPR)[5]! = BitVec.ofNat 64 t := by xreg; exact h5
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  -- mov (%rbx),%rsi
  ihave ⟨Fn, HW⟩ := xgW_fn $$ HW
  rw [ptsN_eq_bytes 8 e.j e.fp]
  xstep Hc with Fn (v := e.fp)
  all_goals try (simp only [a3])
  all_goals try pside
  ihave HW := HW $$ Fn
  iapply K $$ %f %⟨hcfg, hrip, by xreg; exact a4, by xreg; exact a3, by xreg; exact a12,
    by xreg; exact a13, by xreg⟩ HW Sc
