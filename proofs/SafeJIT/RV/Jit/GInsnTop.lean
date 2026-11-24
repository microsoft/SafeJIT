import SafeJIT.RV.Jit.GInsnOps
import SafeJIT.RV.Jit.GInsnBin

/-! `gen_insn`: the dispatch and the whole function. -/

set_option linter.unusedSimpArgs false

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [GDeps]

omit G in
theorem GiH.mv {e : GEnv} {n : Nat} {y x z : Nat → BitVec 64} {s : JS} {pc op d : Nat}
    (h : GiH e n y x s pc op d) (hz : Clobbers x z [10, 11, 14, 15]) : GiH e n y z s pc op d := by
  have m : ∀ j ∈ [0, 2, 3, 6, 8, 9, 12, 13, 16, 17, 18, 28], z j = x j := by
    intro j hj; apply hz; simp at hj ⊢; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at m
  obtain ⟨m0, m2, m3, m6, m8, m9, m12, m13, m16, m17, m18, m28⟩ := m
  exact { h with
    hcl := fun j hj => (hz j (by intro hm; apply hj; simp [giCl, callerSaved] at hm ⊢; omega)).trans (h.hcl j hj)
    x0 := m0.trans h.x0, x2 := m2.trans h.x2, x3 := m3.trans h.x3, x6 := m6.trans h.x6,
    x8 := m8.trans h.x8, x9 := m9.trans h.x9, x12 := m12.trans h.x12, x13 := m13.trans h.x13,
    x16 := m16.trans h.x16, x17 := m17.trans h.x17, x18 := m18.trans h.x18, x28 := m28.trans h.x28 }

set_option hygiene false in
/-- A target of the jump table: `k` with address `T`, by the lemma `t`. -/
local macro "gi_case " k:term ", " T:term ", " t:term : tactic => `(tactic| (
  rw [show BitVec.signExtend 64 (giJT $k) &&& 18446744073709551614#64 = $T by decide]
  have hT := $t
  unfold giWP at hT
  iapply hT $$ [] Hs4 F4 F5 F6 F7 HW K
  unfold gP; iframe Hc HR HΦ Hfi))

set_option maxHeartbeats 64000000 in
/-- `gen_insn` from `4000f16c`: the jump table, for `op ≤ 41` with feedback (if needed). -/
theorem gi_disp {e : GEnv} {Φ : Byte → IP} {n : Nat} {y x f : Nat → BitVec 64} {s : JS} {pc op d : Nat}
    (h : GiH e n y x s pc op d) (x14 : x 14 = BitVec.ofNat 64 (4 * op)) :
    ⊢ giWP e Φ n y x f s pc op d 1073806104#64 := by
  have h' := h
  gi_open
  ihave HI := gRo_img $$ Hfi
  ihave HT := roImg_bytes (pm := e.pm) 9696 _ giJT_img (by decide) $$ HI
  ihave ⟨#Ht, -⟩ := tbl_rd _ 42 op (by omega) (&_etext#64 + BitVec.ofNat 64 9696)
    (1073849824#64 + BitVec.ofNat 64 (4 * op)) (by bv_omega) $$ HT
  sl_steps Hc
  sl_step Hc
  sl_cases c
  · exfalso; revert c; rfacts; bv_omega
  clear c
  sl_steps Hc
  sl_step Hc with Ht
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc
  sl_regs z hz
  have hzx : Clobbers x z [10, 11, 14, 15] := by
    intro j hj; rw [← hz]; simp at hj; simp [updX, hj]
  have hG := GiH.mv h' hzx
  have z15 : z 15 = e.fi.codeP + BitVec.ofNat 64 (pc + 1) := by
    rw [← hz]; simp [updX]; rw [x6, x9]; bv_omega
  clear h'
  by_cases hb : 8 ≤ op ∧ op ≤ 32
  · rw [giJT_ar op (by omega) hb.1 hb.2]
    have hT := gi_tBin (Φ := Φ) (f := f) hG hb.1 hb.2
    unfold giWP at hT
    iapply hT $$ [] Hs4 F4 F5 F6 F7 HW K
    unfold gP; iframe Hc HR HΦ Hfi
  have ho : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 ∨ op = 33 ∨
      op = 34 ∨ op = 35 ∨ op = 36 ∨ op = 37 ∨ op = 38 ∨ op = 39 ∨ op = 40 ∨ op = 41 := by omega
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · gi_case 0, &gen_insn+0x300#64, gi_tConst (Φ := Φ) (f := f) hG z15
  · gi_case 1, &gen_insn+0xa8#64, gi_tPop (Φ := Φ) (f := f) hG
  · gi_case 2, &gen_insn+0x334#64, gi_tDup (Φ := Φ) (f := f) hG
  · gi_case 3, &gen_insn+0x1e0#64, gi_tDup2 (Φ := Φ) (f := f) hG
  · gi_case 4, &gen_insn+0x1f4#64, gi_tGetL (Φ := Φ) (f := f) hG z15
  · gi_case 5, &gen_insn+0x1bc#64, gi_tSetL (Φ := Φ) (f := f) hG z15
  · gi_case 6, &gen_insn+0x248#64, gi_tGetG (Φ := Φ) (f := f) hG z15
  · gi_case 7, &gen_insn+0x26c#64, gi_tSetG (Φ := Φ) (f := f) hG z15
  · gi_case 33, &gen_insn+0x290#64, gi_tJmp (Φ := Φ) (f := f) hG z15
  · gi_case 34, &gen_insn+0x164#64, gi_tCond (Φ := Φ) (f := f) (Or.inl rfl) hG z15
  · gi_case 35, &gen_insn+0x164#64, gi_tCond (Φ := Φ) (f := f) (Or.inr rfl) hG z15
  · gi_case 36, &gen_insn+0x2e8#64, gi_tCall (Φ := Φ) (f := f) hG z15
  · gi_case 37, &gen_insn+0x2b0#64, gi_tRet (Φ := Φ) (f := f) hG
  · gi_case 38, &gen_insn+0x2c4#64, gi_tNewArr (Φ := Φ) (f := f) hG z15
  · gi_case 39, &gen_insn+0x218#64, gi_tGetElem (Φ := Φ) (f := f) hG
  · gi_case 40, &gen_insn+0x230#64, gi_tSetElem (Φ := Φ) (f := f) hG
  · gi_case 41, &gen_insn+0x1a4#64, gi_tLen (Φ := Φ) (f := f) hG

omit G in
theorem gi_sx : ∀ op ≤ 41,
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 op)) = BitVec.ofNat 64 op := by
  decide

set_option hygiene false in
local macro "gi_call_disp" : tactic => `(tactic| (
  have hG : GiH e n y z s pc op d := ⟨hn, hn', hc0.1, hcl2, by rfacts, by rfacts <;> bv_omega, by rfacts,
    by rfacts <;> exact hc0.1.r10, by rfacts, by rfacts, by rfacts <;> exact gi_sx op hop41,
    by rfacts, by rfacts, by rfacts, by rfacts, by rfacts <;> decide, hop41, hFB, hop, hpc, hi0, hnl, hms, hcs, hti, hics, hst, hlt, hl,
    hF, hep, hw, hg, hpl⟩
  have hT := gi_disp (Φ := Φ) (f := f) hG (by rfacts <;> exact shl2_nat op)
  unfold giWP at hT
  iapply hT $$ [] Hs4 F4 F5 F6 F7 HW K
  unfold gP; iframe Hc HR HΦ Hfi))

set_option maxHeartbeats 64000000 in
/-- `gen_insn(j, pc, op, d)`. -/
theorem w_insn {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {pc op d : Nat}
    (hn : 80 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 pc)
    (h12 : y 12 = BitVec.ofNat 64 op) (h13 : y 13 = BitVec.ofNat 64 d)
    (hop : e.fi.fc.byte pc = op) (hpc : pc < e.fi.fc.len) (hi : e.fi.fc.InstWF pc d)
    (hnl : e.fi.fc.nlocals ≤ 65535) (hms : e.fi.fc.maxStack ≤ 30001)
    (hcs : e.i.consts = e.fi.consts) (hti : e.i.tgts = e.fi.tgts) (hics : e.i.ics = e.fi.icsP)
    (hst : s.stype.length = e.fi.fc.maxStack) (hlt : s.ltype.length = max e.fi.fc.nlocals 1)
    (hl : s.buf.length + 100 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) (hep : s.epilogue < 2 ^ 28)
    (hw : FixW s) (hg : ∀ g ∈ s.guards, g < s.buf.length) (hpl : s.pcMap.length = e.fi.fc.len) :
    ⊢ GSpec e Φ n &gen_insn#64 y f s (genInsn pc op (d : Int)) insnRes := by
  have hfc := e.hfc
  have hlen : e.fi.fc.len = e.fi.fc.code.length := rfl
  have hi0 := hi
  unfold FnCode.InstWF at hi
  simp only [hop] at hi
  obtain ⟨hop45, hsz, hpop, hdm, hdm', -, hcst, hloc, hglb, -, -, -⟩ := hi
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ HW K
  ihave #⟨Hcp, Hcb⟩ := gRo_code $$ Hfi
  ihave #Hfb := gRo_fb $$ Hfi
  ihave %hro := gRo_pure $$ Hfi
  ihave HI := gRo_img $$ Hfi
  ihave HT := roImg_bytes (pm := e.pm) 6864 _ oabT_img (by decide) $$ HI
  ihave ⟨#Ho, -⟩ := tbl_rd _ 45 op hop45 (&_etext#64 + BitVec.ofNat 64 6864)
    (&op_operand_bytes#64 + BitVec.ofNat 64 (4 * op)) (by bv_omega) $$ HT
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
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR
  icases HG with ⟨Hos, HS, He, HA, HJC, HF, HX, HM, HD, HB, %hTL⟩
  rinit y
  have hsp0 := hc.sp
  have r0y : y 0 = 0 := hc.r0
  have hj := e.hj
  rw [← hc.r10] at hj
  sl_steps Hc
  sl_step Hc with HX
  all_goals try exact hj
  all_goals try exact hc.r10
  all_goals try exact e.hj
  sl_steps Hc
  all_goals try bv_omega
  have hpmr := e.hpm
  sl_step Hc with Ho
  all_goals try (rw [h12, shl2_nat])
  sl_step Hc with Hcp
  all_goals try (have := e.hfp; bv_omega)
  sl_steps Hc
  ihave F4 := ptsN_mv (b := y 2 - 64#64 + 32#64) (by bv_omega) $$ F4
  ihave F5 := ptsN_mv (b := y 2 - 64#64 + 40#64) (by bv_omega) $$ F5
  ihave F6 := ptsN_mv (b := y 2 - 64#64 + 48#64) (by bv_omega) $$ F6
  ihave F7 := ptsN_mv (b := y 2 - 64#64 + 56#64) (by bv_omega) $$ F7
  have hc0 : GC e y ∧ True := ⟨hc, trivial⟩
  have hop' : e.i.fc.byte pc = op := by rw [hfc]; exact hop
  sl_step Hc
  sl_cases c
  · have h42 : 42 ≤ op := by unfold Op.COUNT at hop45; bv_omega
    have h44 : op ≤ 44 := by unfold Op.COUNT at hop45; omega
    clear c
    sl_steps Hc
    sl_step Hc
    sl_cases c
    · exfalso; rcases (by omega : op = 42 ∨ op = 43 ∨ op = 44) with rfl | rfl | rfl <;> revert c <;> decide
    have hef : e.fi.fc.effect pc = (if op = 42 then (0, 1) else if op = 44 then (2, 1) else (1, 1)) := by
      rcases (by omega : op = 42 ∨ op = 43 ∨ op = 44) with rfl | rfl | rfl <;> gi_eff
    have hos : opSize op = 3 ∨ op = 42 := by
      rcases (by omega : op = 42 ∨ op = 43 ∨ op = 44) with rfl | rfl | rfl <;> decide
    rw [hef] at hpop hdm'
    have q1 : e.i.fc.byte pc ≠ 42 → pc + 2 < e.fi.fc.len := fun h => by
      rw [hop'] at h; omega
    have q2 : e.i.fc.byte pc = 43 → 1 ≤ d := fun h => by rw [hop'] at h; subst h; simp at hpop; omega
    have q3 : e.i.fc.byte pc ≠ 42 → e.i.fc.byte pc ≠ 43 → 2 ≤ d := fun h h' => by
      rw [hop'] at h h'; rw [if_neg h, if_pos (by omega)] at hpop; simpa using hpop
    have q4 : e.i.fc.nlocals + d < 2 ^ 20 := by rw [hfc]; omega
    have q5 : d ≤ s.stype.length := by omega
    have q6 : e.i.fc.byte pc = 42 → d < s.stype.length := fun h => by
      rw [hop'] at h; subst h; simp at hdm'; omega
    clear hef hos
    gi_hw
    sl_steps Hc
    gi_leaf (w_objOp (e := e) (Φ := Φ) (n := n - 8) (y := z) (f := f) (s := s) (pc := pc) (d := d)
      (by omega) (by omega) hc (by rfacts) (by rfacts) hpc q1 q2 q3 q4 q5 q6 hics (by omega)), (gi_obj h42 h44)
  have hop41 : op ≤ 41 := by unfold Op.COUNT at hop45; bv_omega
  clear c
  sl_steps Hc
  sl_step Hc
  sl_cases c
  · have hcf := (gi_fbm op (by omega)).1 c
    have hFB : ¬(collectsFeedback op = true ∧ fbAt e.i pc = 0) := by simp [hcf]
    clear c
    gi_hw
    sl_regs z hz
    rcarry hz
    have hcl2 : Clobbers y z giCl := by rret' giCl
    gi_call_disp
  have hcf : collectsFeedback op = true := by
    cases h : collectsFeedback op
    · exact absurd ((gi_fbm op (by omega)).2 h) c
    · rfl
  clear c
  have hfbl := e.hfbl
  ihave ⟨Hb, Wb⟩ := bytesQ_read _ pc e.fbp (by omega) $$ HB
  sl_step Hc with Hfb
  all_goals try (have := e.hfp; bv_omega)
  sl_steps Hc
  sl_step Hc with Hb
  all_goals try (rw [h11, e.hfb]; done)
  ihave HB := Wb $$ Hb
  sl_step Hc
  sl_cases c
  · have hfb0 : fbAt e.i pc = 0 := by unfold fbAt; bv_omega
    clear c
    gi_hw
    sl_steps Hc
    gi_leaf' (w_deopt (e := e) (Φ := Φ) (n := n - 8) (y := z) (f := f) (s := s) (f3 := BEQ) (rs1 := ZERO) (rs2 := ZERO)
      (by omega) (by omega) hc (by rfacts; rfl) (by rfacts; rfl) (by rfacts; rfl) (by decide) (by decide)
      (by decide) (by omega)), (gi_nofb (d := (d : Int)) (s := s) hcf hfb0)
  have hFB : ¬(collectsFeedback op = true ∧ fbAt e.i pc = 0) := by
    unfold fbAt; intro ⟨_, h⟩; apply c; bv_omega
  clear c
  gi_hw
  sl_regs z hz
  rcarry hz
  have hcl2 : Clobbers y z giCl := by rret' giCl
  gi_call_disp

end SafeJIT.Jit
