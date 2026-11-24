import SafeJIT.RV.Jit.GInsnOps

/-! `gen_insn`: the arithmetic target of the jump table (unary and binary operators, and the
fusion of a comparison with the following conditional jump). -/

set_option linter.unusedSimpArgs false

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [GDeps]

theorem gi_cfb : ∀ o < 33, 8 ≤ o → collectsFeedback o = true := by decide

theorem gi_unc : ∀ o < 33, 8 ≤ o → (18#64 < BitVec.signExtend 64
    (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 o + 18446744073709551608#64)) ↔ 27 ≤ o) := by decide

theorem gi_eff2 {m : FnCode} {pc op : Nat} (hop : m.byte pc = op) (h8 : 8 ≤ op) (h26 : op ≤ 26) :
    m.effect pc = (2, 1) := by
  have h : op = 8 ∨ op = 9 ∨ op = 10 ∨ op = 11 ∨ op = 12 ∨ op = 13 ∨ op = 14 ∨ op = 15 ∨ op = 16 ∨ op = 17 ∨ op = 18 ∨ op = 19 ∨ op = 20 ∨ op = 21 ∨ op = 22 ∨ op = 23 ∨ op = 24 ∨ op = 25 ∨ op = 26 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> gi_eff

theorem gi_eff1 {m : FnCode} {pc op : Nat} (hop : m.byte pc = op) (h27 : 27 ≤ op) (h32 : op ≤ 32) :
    m.effect pc = (1, 1) := by
  have h : op = 27 ∨ op = 28 ∨ op = 29 ∨ op = 30 ∨ op = 31 ∨ op = 32 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> gi_eff

theorem gi_cmpc : ∀ o < 27, 8 ≤ o → (7#64 < BitVec.signExtend 64
    (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 o + 18446744073709551597#64)) ↔ isCompare o = false) := by decide

theorem gi_jc : ∀ b < 256, (1#64 < BitVec.signExtend 64
    (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 b + 18446744073709551582#64)) ↔ ¬(b = 34 ∨ b = 35)) := by
  decide +kernel

theorem gi_res (pc o : Nat) (ho : o = 34 ∨ o = 35) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
        (BitVec.signExtend 64 (oabT o) + 1#64))) + BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (pc + 1)))) -
      BitVec.extractLsb' 0 32 (BitVec.ofNat 64 pc))) - BitVec.extractLsb' 0 32 (1#64)) =
    BitVec.ofNat 64 (1 + opArgBytes o) := by
  have hb : BitVec.ofNat 64 (pc + 1) = BitVec.ofNat 64 pc + 1#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [hb]
  generalize BitVec.ofNat 64 pc = a
  rcases ho with rfl | rfl
  · rw [show oabT 34 = 2#32 by decide, show opArgBytes 34 = 2 by decide]; bv_decide
  · rw [show oabT 35 = 2#32 by decide, show opArgBytes 35 = 2 by decide]; bv_decide

theorem gi_oab0 : ∀ o < 27, 8 ≤ o → oabT o = 0#32 := by decide

omit G in
theorem gi_nx {pc : Nat} (h : pc + 1 < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 pc) +
      BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
        (BitVec.signExtend 64 (0#32) + 1#64)))) = BitVec.ofNat 64 (pc + 1) := by
  rw [show BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
        (BitVec.signExtend 64 (0#32) + 1#64))) = 1#32 by decide,
    show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 pc) + 1#32 = BitVec.ofNat 32 (pc + 1) by
      apply BitVec.eq_of_toNat_eq; simp <;> omega]
  exact sext_ofNat h

variable [G : EngineGS] in
theorem gRo_wf {e : GEnv} : gRo e ⊢ ⌜e.fi.fc.CodeWF ∧ e.fi.tgts.length = e.fi.fc.len⌝ := by
  unfold gRo fnRo
  iintro ⟨⟨%h, -⟩, -⟩
  ipureintro; exact ⟨h.1, h.2.2.2.1⟩

theorem gi_osz : ∀ o < 27, 8 ≤ o → opSize o = 1 := by decide

theorem gi_m1 : BitVec.extractLsb' 0 32 (18446744073709551615#64) = BitVec.ofInt 32 (-1) := by decide

set_option hygiene false in
/-- The non-fused binary operator at `4000f234`. -/
macro "gi_nf " hnf:term : tactic => `(tactic| (
  sl_steps Hc
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hch := w_binop (e := e) (Φ := Φ) (n := n - 8) (y := z) (f := f) (s := s) (pc := pc) (op := op) (d := d)
    (br := none) (by omega) (by omega) gi_gc (by rfacts) (by rfacts) (by rfacts) (by rfacts <;> rfl)
    (by rfacts <;> rfl) hpc
    (by omega) trivial hpop (by rw [hfc]; omega) (by omega) (by omega) hF
  unfold GSpec gP at hch
  iapply hch $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts <;> bv_omega) rfl $$ HW
  iintro %yh %⟨hcl, -⟩ HW
  rcarry hcl
  clear hch
  sl_step Hc
  sl_step Hc with F3
  all_goals try (rfacts <;> bv_omega)
  sl_step Hc with F2
  all_goals try (rfacts <;> bv_omega)
  sl_step Hc with F1
  all_goals try (rfacts <;> bv_omega)
  sl_step Hc
  sl_regs zr hzr
  rcarry hzr
  ihave HW := gW_congr (sp' := y 2 - 64#64) (by bv_omega) rfl $$ HW
  have hcl2 : Clobbers y zr giCl := by rret' giCl
  have hx2 : zr 2 = y 2 - 64#64 := by rfacts <;> bv_omega
  have hx10 : insnRes 0 (zr 10) := by rfacts <;> rfl
  ihave Hs4 : slots (y 2 - 64#64) 4 $$ [F0 F1 F2 F3]
  · iapply slots4_close'; iframe F0 F1 F2 F3
  iapply gi_epi (n := n) (Φ := Φ) (f := f) (gi_binN (s := s) (d := (d : Int)) h8 h26 hfb $hnf) (by omega) hn'
    hc0.1 hcl2 hx2 hx10 $$ [] Hs4 F4 F5 F6 F7 HW K
  · unfold gP; iframe Hc HR HΦ Hfi))

theorem jCore_pcMap (j : Addr) (s : JS) (l) : jCore j {s with pcMap := l} = jCore j s := rfl

set_option maxHeartbeats 64000000 in
theorem gi_tBin {e : GEnv} {Φ : Byte → IP} {n : Nat} {y x f : Nat → BitVec 64} {s : JS} {pc op d : Nat}
    (h : GiH e n y x s pc op d) (h8 : 8 ≤ op) (h32 : op ≤ 32) :
    ⊢ giWP e Φ n y x f s pc op d &gen_insn+0xdc#64 := by
  gi_pre
  have hfb : fbAt e.i pc ≠ 0 := fun h => hFB ⟨gi_cfb op (by omega) h8, h⟩
  sl_steps Hc
  sl_step Hc
  sl_cases c
  · rw [x17, gi_unc op (by omega) h8] at c
    have hef := gi_eff1 hop c h32
    rw [hef] at hpop hdm'
    dsimp only at hpop hdm'
    sl_steps Hc
    gi_leaf (w_unop (e := e) (Φ := Φ) (n := n - 8) (y := z) (f := f) (s := s) (pc := pc) (op := op) (d := d)
      (by omega) (by omega) gi_gc (by rfacts) (by rfacts) (by rfacts) hpc (by omega) (by omega)
      (by rw [hfc]; omega) (by omega) (by omega)), (gi_un (s := s) (d := (d : Int)) c h32 hfb)
  rw [x17, gi_unc op (by omega) h8] at c
  have h26 : op ≤ 26 := by omega
  have hef := gi_eff2 hop h8 h26
  rw [hef] at hpop hdm'
  dsimp only at hpop hdm'
  ihave ⟨⟨%w0, F0⟩, Hs⟩ := slots_succ.1 $$ Hs4
  ihave ⟨⟨%w1, F1⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w2, F2⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w3, F3⟩, -⟩ := slots_succ.1 $$ Hs
  have y19 : x 19 = y 19 := hclT 19 (by decide)
  have y20 : x 20 = y 20 := hclT 20 (by decide)
  have y21 : x 21 = y 21 := hclT 21 (by decide)
  ihave Hlen := gRo_len $$ Hfi
  ihave %hwf := gRo_wf $$ Hfi
  have hwf65 : e.fi.fc.len ≤ 65535 := hwf.1.2.1
  sl_step Hc with Hlen
  all_goals try ((try rfacts); have := e.hfp; bv_omega)
  sl_step Hc with F2
  all_goals try (rfacts <;> bv_omega)
  sl_step Hc
  sl_step Hc with F3
  all_goals try (rfacts <;> bv_omega)
  sl_step Hc with F1
  all_goals try (rfacts <;> bv_omega)
  sl_steps Hc
  sl_step Hc
  have hnx : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (x 9) + BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (x 28 + 1#64)))) = BitVec.ofNat 64 (pc + 1) := by
    rw [x9, x28, gi_oab0 op (by omega) h8]; exact gi_nx (by omega)
  sl_cases c1
  · rw [hnx, sext_ofNat (by omega), slt_ofNat64 (by omega) (by omega)] at c1
    simp at c1
    gi_nf (fun hu => by unfold giFused at hu; rw [hfc] at hu; omega)
  rw [hnx, sext_ofNat (by omega), slt_ofNat64 (by omega) (by omega)] at c1
  simp at c1
  sl_steps Hc
  sl_step Hc
  sl_cases c2
  · rw [x17, gi_cmpc op (by omega) h8] at c2
    gi_nf (fun hu => by unfold giFused at hu; rw [c2] at hu; exact absurd hu.1 (by decide))
  rw [x17, gi_cmpc op (by omega) h8] at c2
  ihave ⟨Hnb, -⟩ := bytesQ_read _ (pc + 1) e.fi.codeP (by omega) $$ Hcb
  sl_step Hc
  sl_step Hc with Hnb
  all_goals try (rfacts <;> bv_omega)
  sl_steps Hc
  sl_step Hc
  sl_cases c3
  · rw [byte_bv, gi_jc _ (byte_lt _ _)] at c3
    gi_nf (fun hu => by unfold giFused at hu; rw [hfc] at hu; exact c3 hu.2.2.1)
  rw [byte_bv, gi_jc _ (byte_lt _ _)] at c3
  ihave ⟨Ht, Hts⟩ := gRo_tgts $$ Hfi
  ihave ⟨Htb, -⟩ := bytesQ_read _ (pc + 1) e.fi.tgtP (by omega) $$ Hts
  sl_step Hc with Ht
  all_goals try ((try rfacts); have := e.hfp; bv_omega)
  sl_step Hc
  sl_step Hc with Htb
  all_goals try (rfacts <;> bv_omega)
  sl_step Hc
  sl_cases c4
  rotate_left
  · gi_nf (fun hu => by unfold giFused at hu; rw [hti] at hu; exact c4 (by rw [hu.2.2.2]; rfl))
  have htg : e.fi.tgts.getD (pc + 1) 0 = 0 := by bv_omega
  have hu : giFused e.i pc op := ⟨by simpa using c2, by rw [hfc]; omega, by rw [hfc]; omega, by rw [hti]; exact htg⟩
  have hsz1 : opSize op = 1 := gi_osz op (by omega) h8
  have hn1 : 0 ≤ e.fi.fc.depthAt (pc + 1) := by
    have := hi0.2.2.2.2.2.2.2.2.2.2.2; rw [hop, hsz1] at this; exact this c1
  have hi1 := hwf.1.2.2.2.2.2 (pc + 1) hn1
  have hsz3 : pc + 1 + 3 ≤ e.fi.fc.len := by
    have := hi1.2.1
    rcases (by omega : e.fi.fc.byte (pc + 1) = 34 ∨ e.fi.fc.byte (pc + 1) = 35) with h | h <;> rw [h] at this <;>
      simpa [opSize, opArgBytes] using this
  have y22 : x 22 = y 22 := hclT 22 (by decide)
  sl_step Hc with F0
  all_goals try (rfacts <;> bv_omega)
  ihave ⟨Hb1, -⟩ := bytesQ_read _ (pc + 2 + 1) e.fi.codeP (by omega) $$ Hcb
  ihave ⟨Hb0, -⟩ := bytesQ_read _ (pc + 2) e.fi.codeP (by omega) $$ Hcb
  sl_step Hc with Hb1
  all_goals try (rfacts <;> bv_omega)
  sl_step Hc with Hb0
  all_goals try (rfacts <;> bv_omega)
  sl_steps Hc
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hnb : e.fi.fc.byte (pc + 1) = 34 ∨ e.fi.fc.byte (pc + 1) = 35 := by omega
  rw [gi_oab0 op (by omega) h8] at y19 y20 y21 x6 x28
  rw [gi_nx (by omega)] at y19 y21 x6
  rw [show BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (0#32) + 1#64)) = 1#64 by decide]
    at y20
  rw [byte_bv, sext_ext_ofNat (by omega)] at y22 r14
  rw [u16_bv] at r15
  have hch := w_binop (e := e) (Φ := Φ) (n := n - 8) (y := z) (f := f) (s := s) (pc := pc) (op := op) (d := d)
    (br := some (e.i.fc.byte (pc + 1), e.i.fc.u16 (pc + 2))) (by omega) (by omega) gi_gc (by rfacts) (by rfacts)
    (by rfacts) (by rw [r14, hfc]; rfl) (by rw [r15, hfc]; rfl) hpc
    (by omega) ⟨byte_lt _ _, u16_lt _ _, by
      rw [hfc]; have := iwf_tgt hi1 (by simp only [Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE]; omega); simpa using this⟩ hpop (by rw [hfc]; omega) (by omega) (by omega) hF
  unfold GSpec gP at hch
  iapply hch $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts <;> bv_omega) rfl $$ HW
  iintro %yh %⟨hcl, -⟩ HW
  rcarry hcl
  clear hch
  have hpl' : pc + 1 < (exec (genBinop pc op (d : Int) (some (e.i.fc.byte (pc + 1), e.i.fc.u16 (pc + 2)))) e.i
      s).2.pcMap.length := by
    rw [genBinop_keep' _ _ _ _ _ _ hw hg, hpl]; exact c1
  ihave HI := gRo_img $$ Hfi
  ihave HT := roImg_bytes (pm := e.pm) 6864 _ oabT_img (by decide) $$ HI
  ihave ⟨#Ho, -⟩ := tbl_rd _ 45 (e.fi.fc.byte (pc + 1)) (by omega) (&_etext#64 + BitVec.ofNat 64 6864)
    (&op_operand_bytes#64 + BitVec.ofNat 64 (4 * e.fi.fc.byte (pc + 1))) (by bv_omega) $$ HT
  ihave HW := gW_congr (sp' := y 2 - 64#64) (by rfacts <;> bv_omega) rfl $$ HW
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jMaps jPcMap
  icases HG with ⟨Hos, HS, He, HA, HJC, HF, HX, ⟨⟨%p, Hpp, Hm⟩, HLp⟩, HD, HB⟩
  ihave ⟨%hp4, Hw, Hmk⟩ := mb32_rw' p _ (pc + 1) hpl' $$ Hm
  sl_step Hc
  sl_step Hc
  sl_step Hc with Ho
  case haa => rfacts; rw [shl2_nat]
  sl_step Hc with Hpp
  all_goals try ((try rfacts); have := e.hj; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with F3
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F2
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F1
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F0
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with Hw
  case haa => rw [y19, shl2_nat]
  sl_step Hc
  sl_regs zr hzr
  rcarry hzr
  ihave Hm := Hmk $$ %(-1) [Hw]
  · rw [show (4294967295#32) = BitVec.ofInt 32 (-1) by decide]; iexact Hw
  ihave HW : gW e (n - 8) (y 2 - 64#64) (exec (setPcMap (pc + 1) (-1)) e.i (exec (genBinop pc op (d : Int)
      (some (e.i.fc.byte (pc + 1), e.i.fc.u16 (pc + 2)))) e.i s).2).2 $$ [Hs Hos HS He HA HJC HF HX Hpp Hm HLp HD HB]
  · generalize (exec (genBinop pc op (d : Int) (some (e.i.fc.byte (pc + 1), e.i.fc.u16 (pc + 2)))) e.i s).2 = s'
    rw [exec_setPcMap]; dsimp only; unfold gW gR jMaps jPcMap; simp only [jCore_pcMap]
    isplitl [Hs]; · iexact Hs
    isplitl [Hos]; · iexact Hos
    isplitl [HS]; · iexact HS
    isplitl [He]; · iexact He
    isplitl [HA]; · iexact HA
    isplitl [HJC]; · iexact HJC
    isplitl [HF]; · iexact HF
    isplitl [HX]; · iexact HX
    isplitl [Hpp Hm HLp]
    · isplitl [Hpp Hm]; · iexists p; iframe Hpp; rw [List.length_set]; iexact Hm
      iexact HLp
    isplitl [HD]; · iexact HD
    icases HB with ⟨HB, %hTL⟩; iframe HB; ipureintro; exact hTL
  have hcl2 : Clobbers y zr giCl := by rret' giCl
  have hx2 : zr 2 = y 2 - 64#64 := by rfacts <;> bv_omega
  have hx10 : insnRes (1 + opArgBytes (e.i.fc.byte (pc + 1))) (zr 10) := by
    unfold insnRes; rfacts; rw [hfc]; exact gi_res pc _ hnb
  ihave Hs4 : slots (y 2 - 64#64) 4 $$ [F0 F1 F2 F3]
  · iapply slots4_close'; iframe F0 F1 F2 F3
  iapply gi_epi (n := n) (Φ := Φ) (f := f) (gi_binF (s := s) (d := (d : Int)) h8 h26 hfb hu) (by omega) hn'
    hc0.1 hcl2 hx2 hx10 $$ [] Hs4 F4 F5 F6 F7 HW K
  unfold gP; iframe Hc HR HΦ Hfi
/-
  all_goals try ((try rfacts) <;> (try rw [shl2_nat]) <;> bv_omega)
  sl_step Hc with Hpp
  all_goals try ((try rfacts) <;> (have := e.hj; bv_omega))
  sl_steps Hc
  sl_step Hc with F3
  all_goals try (rfacts <;> bv_omega)
  sl_step Hc with F2
  all_goals try (rfacts <;> bv_omega)
  sl_step Hc with F1
  all_goals try (rfacts <;> bv_omega)
  sl_step Hc with F0
  all_goals try (rfacts <;> bv_omega)
  sl_step Hc with Hw
  all_goals try ((try rfacts) <;> (try rw [shl2_nat]) <;> bv_omega)
-/


end SafeJIT.Jit
