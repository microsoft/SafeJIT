import SafeJIT.RV.Jit.GBinopD

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [GDeps]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- `gen_binop_double` for the arithmetic operators. -/
theorem w_bdArith {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {op d : Nat}
    {br : Option (Nat × Nat)}
    (hn : 66 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 op)
    (h12 : y 12 = BitVec.ofNat 64 d) (h13 : y 13 = brOpV br) (h14 : y 14 = brTgV br)
    (hop : op < 256) (hbr : brOk e.i.fc.len br) (hd2 : 2 ≤ d)
    (hd : e.i.fc.nlocals + d < 2 ^ 20) (hds : d ≤ s.stype.length)
    (hl : s.buf.length + 62 < 2 ^ 28)
    (hA : op = Sep.Op.ADD ∨ op = Op.SUB ∨ op = Op.MUL ∨ op = Op.DIV) :
    ⊢ GSpec e Φ n &gen_binop_double#64 y f s
      (genBinopDouble op ((d - 2 : Nat) : Int) ((d - 1 : Nat) : Int) br) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ HW K
  ihave ⟨%hloc, HW⟩ := gW_loc $$ HW
  ihave ⟨Hf, HW⟩ := (gW_push 8 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 8) = 64#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, F4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, F5⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w6, F6⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w7, F7⟩, -⟩ := slots_succ.1 $$ Hf
  rinit y
  have hsp0 := hc.sp
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z hz
  rcarry hz
  replace r21 : z 21 = BitVec.ofNat 64 (d - 2) := by rw [r21]; exact sext_sub2 hd2 (by omega)
  have hp := w_loadDouble (e := e) (Φ := Φ) (n := n - 8) (y := z) (f := f) (s := s) (fr := FT0) (k := d - 2)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by first | (rw [r11]; rfl) | (rw [h11]; rfl)) (by first | (rw [r12, r21]) | (rw [h12, r21]) | (rw [h12]; exact sext_sub2 hd2 (by omega))) (by decide) (by omega) (by omega) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  rcarry hcl
  have ⟨hL1t, hL1l⟩ := ldd_facts FT0 (d - 2) e.i s (by omega) hloc
  sl_steps Hc
  sl_step Hc
  sl_regs z2 hz2
  rcarry hz2
  replace r12 : z2 12 = BitVec.ofNat 64 (d - 1) := by rw [r12]; exact sext_pred' (by omega) (by omega)
  have hp := w_loadDouble (e := e) (Φ := Φ) (n := n - 8) (y := z2) (f := f)
    (s := (exec (loadDouble FT0 ((d - 2 : Nat) : Int)) e.i s).2) (fr := FT1) (k := d - 1)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rw [r11]; rfl) r12 (by decide) (by rw [hL1t]; omega) (by omega) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %y2 %⟨hcl, -⟩ HW
  rcarry hcl
  have ⟨hL2t, hL2l⟩ := ldd_facts FT1 (d - 1) e.i (exec (loadDouble FT0 ((d - 2 : Nat) : Int)) e.i s).2 (by omega)
      (pk_loc (pk_loadDouble _ _) e.i s hloc)
  have ⟨hSt, hSl⟩ := bdS2_facts (d := d) e.i s (by omega) hloc
  have hA' := hA
  rcases hA with h | h | h | h
  case inl =>
    bd_br; bd_br; bd_br; bd_aput (encR 0x01 FT1 FT0 7 FT0 0x53)
    sl_steps Hc; sl_step Hc
    bd_atail
  case inr.inl =>
    bd_br; bd_br; bd_br; bd_br; bd_aput (encR 0x05 FT1 FT0 7 FT0 0x53)
    sl_steps Hc; sl_step Hc
    bd_atail
  case inr.inr.inl =>
    bd_br; bd_aput (encR 0x09 FT1 FT0 7 FT0 0x53)
    sl_steps Hc; sl_step Hc
    bd_atail
  case inr.inr.inr =>
    bd_br; bd_br; bd_br; bd_aput (encR 0x0d FT1 FT0 7 FT0 0x53)
    bd_atail


end SafeJIT.Jit
