import SafeJIT.RV.Jit.GHelp

/-! # The per-opcode code generators of `jit.c` -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem ldxCode_le4 (rd b : Nat) (off : Int) (h1 : -2 ^ 31 ≤ off) (h2 : off < 2 ^ 31) :
    (ldxCode rd b off).length ≤ 4 := by
  have := liCode_short T6 off h1 h2
  unfold ldxCode; split <;> simp <;> omega

/-- `gen_get_global(j, g, d)`. -/
def genGetGlobal (g : Nat) (d : Int) : JM Unit := do
  LDX T0 S7 (g * 8)
  storeStack T0 d AT_UNKNOWN

variable [G : EngineGS] [GDeps]

set_option maxHeartbeats 8000000 in
theorem w_getGlobal {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {g d : Nat}
    (hn : 44 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 g)
    (h12 : y 12 = BitVec.ofNat 64 d) (hg : g < 65536)
    (hd : e.i.fc.nlocals + d < 2 ^ 20) (hds : d < s.stype.length)
    (hl : s.buf.length + 11 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_get_global#64 y f s (genGetGlobal g (d : Int)) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ HW K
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
  have h13 : z 13 = BitVec.ofInt 64 ((g : Int) * 8) := by
    rw [r13, ls_e2 (by omega), show ((g : Int) * 8) = ((8 * g : Nat) : Int) by omega, BitVec.ofInt_natCast]
  have hx := w_ldx (e := e) (Φ := Φ) (n := n - 4) (y := z) (f := f) (s := s) (rd := 5) (base := 23)
    (off := (g : Int) * 8) (by omega) (by omega) hc h11 h12 h13 (by decide) (by decide) (by omega) (by omega)
    (by omega)
  unfold GSpec gP at hx
  iapply hx $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rw [r2]; bv_omega) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  rcarry hcl
  sl_steps Hc
  all_goals try bv_omega
  sl_regs z2 hz2
  rcarry hz2
  have hc2 : GC e z2 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
  have hret : Clobbers y z2 callerSaved := by rret
  rw [exec_LDX (by decide) (by decide) _ (by omega) (by omega)]
  have hs := w_storeStack (e := e) (Φ := Φ) (n := n) (y := z2) (f := f) (rs := 5) (k := d) (t := 0)
    (s := { s with buf := s.buf ++ ldxCode 5 23 ((g : Int) * 8) }) hn hn' hc2 (by assumption) (by assumption)
    (by assumption) (by decide) hd hds (by decide)
    (by have := ldxCode_le4 5 23 ((g : Int) * 8) (by omega) (by omega); simp; omega)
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
    · iapply gW_congr (by bv_omega) rfl $$ HW
  iintro %y3 %⟨hcl3, -⟩ HW
  rw [r1]
  iapply K $$ %y3 %⟨hret.trans hcl3, trivial⟩
  unfold genGetGlobal
  rw [exec_bind, exec_LDX (by decide) (by decide) _ (by omega) (by omega)]
  dsimp only
  iapply gW_congr (by rw [r2]; bv_omega) (by rfl) $$ HW

end SafeJIT.Jit
