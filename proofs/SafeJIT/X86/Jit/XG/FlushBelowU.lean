import SafeJIT.X86.Jit.XG.FlushBelowT

/-! `flush_below`: the tail (`0x40cfef`: `pb := d` if `pb < d`) and the epilogue (`0x40cffb`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
set_option maxHeartbeats 16000000 in
/-- `cmp %esi,%r13d; jle; mov %r13d,0x17c(%rbx)`, then the epilogue. -/
theorem xfb_tail {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {Gr : Vector (BitVec 64) 16}
    {sp ra : Addr} {dq : DFrac} {pm : Perm} {s T : Jit.JS} {d : Int} {B : List Byte}
    (hpm : pm.r = true) (hn : 50 ≤ n) (hn8 : 8 * n ≤ sp.toNat) (hd0 : 0 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (htg : (if (s.pb : Int) < d then { s with buf := B, pb := d.toNat } else { s with buf := B }) = T)
    (f : Regs) (hcfg : Cfg f) (hrip : f .RIP = 0x40cfef#64)
    (h4 : (f .GPR)[4]! = sp - 40) (h3 : (f .GPR)[3]! = e.j)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 s.pb)
    (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 d.toNat)
    (hk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]!) :
    ⊢ gP e Φ -∗ xgW e (n - 5) (sp - 40) { s with buf := B } -∗
      (∃ w : BitVec (8 * 8), ptsN (sp - 40) (.own 1) rwPerm 8 w) -∗
      ptsN (sp - 32) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[12]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[13]! -∗
      bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp T)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hms := e.hms
  generalize hG : f .GPR = G0 at *
  iintro #HP HW Hs1 P3 P5 P12 P13 Hr Hk
  ihave #Hc := (gP_text.trans xfbCode_code) $$ HP
  ihave ⟨%hv, %pk, %pa, Hpb, Hpk, Mk, Hpa, Ma, HC⟩ := xfb_open $$ HW
  have hpb : s.pb < 2 ^ 31 := hv.1
  have k6 : gpr32 f 6 = BitVec.ofNat 32 s.pb := by unfold gpr32; rw [hG]; exact h6
  have k13 : gpr32 f 13 = BitVec.ofNat 32 d.toNat := by unfold gpr32; rw [hG]; exact h13
  xstep Hc
  rw [k6, k13] at hzf hsf hof
  xstep Hc
  have hcnd := xfb_jle d.toNat s.pb (by omega) hpb
  split at hrip <;> rename_i hz
  · -- `d ≤ pb`: nothing to do
    have hle : ¬ (s.pb : Int) < d := by have := hcnd.1 hz; omega
    rw [if_neg hle] at htg
    subst htg
    ihave HW := HC $$ %s.pb %hpb Hpb Hpk Mk Hpa Ma
    iapply (xfb_epi (Gr := Gr) hpm hn hn8 f hcfg hrip (by rw [hgpr]; exact h4)
      (by rw [hgpr]; exact hk)) $$ HP HW Hs1 P3 P5 P12 P13 Hr Hk
  · have hlt : (s.pb : Int) < d := by
      have : ¬ d.toNat ≤ s.pb := fun h => hz (hcnd.2 h)
      omega
    rw [if_pos hlt] at htg
    subst htg
    have k13' : gpr32 f 13 = BitVec.ofNat 32 d.toNat := by unfold gpr32; rw [hgpr]; exact h13
    rw [ptsN_eq_bytes 4 (e.j + 380#64) (BitVec.ofNat 32 s.pb)]
    xstep Hc with Hpb writes (bytesOf 4 (BitVec.ofNat 32 d.toNat))
    all_goals try (rw [h3])
    all_goals try (rw [k13'])
    all_goals try pside
    ihave Hpb := ptsN_of_bytes $$ Hpb
    ihave HW := HC $$ %d.toNat %(by omega) Hpb Hpk Mk Hpa Ma
    iapply (xfb_epi (Gr := Gr) hpm hn hn8 f hcfg hrip (by rw [hgpr]; exact h4)
      (by intro i hi a b c d'; rw [hgpr]; exact hk i hi a b c d')) $$ HP HW Hs1 P3 P5 P12 P13 Hr Hk

end SafeJIT.X86.Sep
