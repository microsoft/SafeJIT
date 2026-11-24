import SafeJIT.RV.Jit.GBinopIA
import SafeJIT.RV.Jit.GBinopIC

/-! `gen_binop_int`: the operator dispatch and the top-level spec. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSimpArgs false

def biTgt1 (k : Nat) : BitVec 32 :=
  [&gen_binop_int+0x1c0, &gen_binop_int+0x1c0, &gen_binop_int+0x21c, &gen_binop_int+0xb4, &gen_binop_int+0x2a0,
    &gen_binop_int+0x2f0, &gen_binop_int+0x304, &gen_binop_int+0x318, &gen_binop_int+0x32c, &gen_binop_int+0x340,
    &gen_binop_int+0x354].getD k 0

theorem biTgt1_img : (postText.drop 9624).take (tblB biTgt1 11).length = tblB biTgt1 11 := by
  decide +kernel

def biTgt2 (k : Nat) : BitVec 32 :=
  [&gen_binop_int+0x3c4, &gen_binop_int+0x39c, &gen_binop_int+0x38c, &gen_binop_int+0x37c, &gen_binop_int+0x1e4,
    &gen_binop_int+0x3e0, &gen_binop_int+0x1e4].getD k 0

theorem biTgt2_img : (postText.drop 9668).take (tblB biTgt2 7).length = tblB biTgt2 7 := by
  decide +kernel

theorem bi_rngA_bv (b : BitVec 64) (hb : b < 256#64) :
    (7#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (b + 18446744073709551597#64))))) ↔
      ¬(19#64 ≤ b ∧ b ≤ 26#64) := by
  bv_decide

theorem bi_rngB_bv (b : BitVec 64) (hb : b < 256#64) :
    (6#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (b + 18446744073709551597#64))))) ↔
      ¬(19#64 ≤ b ∧ b ≤ 25#64) := by
  bv_decide

theorem bi_rngC_bv (b : BitVec 64) (hb : b < 256#64) :
    (10#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (b + 18446744073709551608#64))))) ↔
      ¬(8#64 ≤ b ∧ b ≤ 18#64) := by
  bv_decide

theorem bi_rng_nat {op lo hi : Nat} (h : op < 256) (hl : lo < 256) (hh : hi < 256) :
    (BitVec.ofNat 64 lo ≤ BitVec.ofNat 64 op ∧ BitVec.ofNat 64 op ≤ BitVec.ofNat 64 hi) ↔ (lo ≤ op ∧ op ≤ hi) := by
  simp only [BitVec.le_def, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem bi_lt256 {op : Nat} (h : op < 256) : BitVec.ofNat 64 op < 256#64 := by
  rw [BitVec.lt_def]; simp; omega

theorem bi_idx1 {t : Nat} (ht : t < 11) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (t + 8) + 18446744073709551608#64)) <<< 32#6 >>> 30#6 =
      BitVec.ofNat 64 (4 * t) := by
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem bi_idx2 {t : Nat} (ht : t < 7) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (t + 19) + 18446744073709551597#64)) <<< 32#6 >>> 30#6 =
      BitVec.ofNat 64 (4 * t) := by
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

variable [G : EngineGS] [GDeps]

set_option hygiene false in
macro "bi_cmp " LN:term "," LS:term "," pcv:term : tactic => `(tactic| (
    sl_regs q hq
    rcarry hq
    rcases br with _ | ⟨o, tt⟩
    · bi_seg_tail ($LN (e := e) (Φ := Φ) (n := n) (d := d) (y := y) (z := q) (f := f) (s := s) (T := T) (m := m)
        (w0 := w0) (pc := $pcv) (by omega) hn' hsp0 hclT r0 r3 r2 r8 r20 (by rw [r19]; try rfl) hd (by omega) (by omega)
        (by rw [hm]; simp only [biBody, biCmpN, isCompare, exec_bind, Nat.reduceAdd]; rfl) rfl)
    · bi_seg_tail ($LS (e := e) (Φ := Φ) (n := n) (y := y) (z := q) (f := f) (s := s) (T := T) (m := m)
        (w0 := w0) (pc := $pcv) (o := o) (t := tt) (by omega) hn' hsp0 hclT r0 r3 r2 r8 (by rw [r19]; try rfl)
        (by rw [r21]; try rfl) hbr.1 hbr.2.2 (by omega) hF
        (by rw [hm]; simp only [biBody, isCompare, exec_bind, Option.map_some, Option.some.injEq, Nat.reduceAdd]; rfl)
        rfl)))

set_option hygiene false in
macro "bi_ar " L:term "," pcv:term : tactic => `(tactic| (
    sl_regs q hq
    rcarry hq
    bi_seg_tail ($L (e := e) (Φ := Φ) (n := n) (d := d) (y := y) (z := q) (f := f) (s := s) (T := T) (m := m)
      (w0 := w0) (pc := $pcv) (by omega) hn' hsp0 hclT r0 r3 r2 r8 r20 hd (by omega) (by omega)
      (by rw [hm]; simp only [biBody, genIntArith, isCompare, exec_bind, Nat.reduceAdd]; rfl) rfl)))

set_option hygiene false in
macro "bi_ar8 " L:term "," pcv:term : tactic => `(tactic| (
    sl_regs q hq
    rcarry hq
    bi_seg_tail ($L (e := e) (Φ := Φ) (n := n) (d := d) (y := y) (z := q) (f := f) (s := s) (T := T) (m := m)
      (w0 := w0) (pc := $pcv) (by omega) hn' hsp0 hclT r0 r3 r2 r8 r20 (by rw [r18]; try rfl) hd (by omega) (by omega)
      (by rw [hm]; simp only [biBody, genIntArith, isCompare, exec_bind, Nat.reduceAdd]; rfl) rfl)))

set_option hygiene false in
macro "bi_jmp " k:term "," a:term : tactic => `(tactic| (
    sl_steps Hc
    sl_step Hc
    rw [show BitVec.signExtend 64 $k &&& 18446744073709551614#64 = $a by decide +kernel]))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- The operator dispatch at `+0x78`, after both operands are loaded and guarded. -/
theorem bi_disp {e : GEnv} {Φ : Byte → IP} {n d op : Nat} {br : Option (Nat × Nat)} {y z f : Nat → BitVec 64}
    {s T : JS} {m : JM Unit} {w0 : BitVec 64} {pc : Addr} (hn : 54 ≤ n) (hn' : n < 2 ^ 60)
    (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r18 : z 18 = BitVec.ofNat 64 op) (r19 : z 19 = brOpV br) (r20 : z 20 = BitVec.ofNat 64 (d - 2))
    (r21 : z 21 = brTgV br) (hop : op < 256) (hbr : brOk e.i.fc.len br)
    (hd : e.i.fc.nlocals + d < 2 ^ 20) (hds : d - 2 < T.stype.length) (hl : T.buf.length + 34 < 2 ^ 28)
    (hF : T.fix.length + 1 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (biBody op ((d - 2 : Nat) : Int) br) e.i T).2)
    (hpc : pc = 1073802464#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  subst hpc
  unfold biTail gP
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ K F0 F1 F2 F3 F4 F5 F6 F7 HW
  unfold bdL at hclT
  sl_steps Hc
  sl_step Hc
  rw [r18]
  have hop' := bi_lt256 hop
  by_cases hA : 19 ≤ op ∧ op ≤ 26
  · rw [if_pos (fun h => (bi_rngA_bv _ hop').1 h ((bi_rng_nat hop (by decide) (by decide)).2 hA))]
    sl_steps Hc
    sl_step Hc
    by_cases hB : op = 26
    · subst hB
      rw [if_pos ((bi_rngB_bv _ hop').2 (by decide))]
      bi_cmp bi_neN, bi_neS, 1073803336#64
    · rw [if_neg (fun h => (bi_rngB_bv _ hop').1 h ((bi_rng_nat hop (by decide) (by decide)).2 ⟨hA.1, by omega⟩))]
      obtain ⟨t, ht, rfl⟩ : ∃ t, t < 7 ∧ op = t + 19 := ⟨op - 19, by omega, by omega⟩
      ihave HI := gRo_img $$ Hfi
      ihave HT := roImg_bytes (pm := e.pm) 9668 _ biTgt2_img (by decide) $$ HI
      ihave ⟨Ht, -⟩ := tbl_rd _ 7 t ht (&_etext#64 + BitVec.ofNat 64 9668)
        (1073849796#64 + BitVec.ofNat 64 (4 * t)) (by bv_omega) $$ HT
      sl_steps Hc
      sl_regs z3 hz3
      rcarry hz3
      rw [bi_idx2 ht] at r15
      have hpmr := e.hpm
      sl_step Hc with Ht
      rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6) with h | h | h | h | h | h | h <;> subst h
      ·
        bi_jmp (biTgt2 0), 1073803308#64
        bi_cmp bi_ltN, bi_ltS, 1073803308#64
      ·
        bi_jmp (biTgt2 1), 1073803268#64
        bi_cmp bi_leN, bi_leS, 1073803268#64
      ·
        bi_jmp (biTgt2 2), 1073803252#64
        bi_cmp bi_gtN, bi_gtS, 1073803252#64
      ·
        bi_jmp (biTgt2 3), 1073803236#64
        bi_cmp bi_geN, bi_geS, 1073803236#64
      ·
        bi_jmp (biTgt2 4), 1073802828#64
        bi_cmp bi_eqN, bi_eqS, 1073802828#64
      ·
        bi_jmp (biTgt2 5), 1073803336#64
        bi_cmp bi_neN, bi_neS, 1073803336#64
      ·
        bi_jmp (biTgt2 6), 1073802828#64
        bi_cmp bi_eqN, bi_eqS, 1073802828#64
  · rw [if_neg (fun h => h ((bi_rngA_bv _ hop').2 (fun h' => hA ((bi_rng_nat hop (by decide) (by decide)).1 h'))))]
    sl_steps Hc
    sl_step Hc
    rw [r18]
    by_cases hB : 8 ≤ op ∧ op ≤ 18
    · rw [if_neg (fun h => (bi_rngC_bv _ hop').1 h ((bi_rng_nat hop (by decide) (by decide)).2 hB))]
      obtain ⟨t, ht, rfl⟩ : ∃ t, t < 11 ∧ op = t + 8 := ⟨op - 8, by omega, by omega⟩
      ihave HI := gRo_img $$ Hfi
      ihave HT := roImg_bytes (pm := e.pm) 9624 _ biTgt1_img (by decide) $$ HI
      ihave ⟨Ht, -⟩ := tbl_rd _ 11 t ht (&_etext#64 + BitVec.ofNat 64 9624)
        (1073849752#64 + BitVec.ofNat 64 (4 * t)) (by bv_omega) $$ HT
      sl_steps Hc
      sl_regs z3 hz3
      rcarry hz3
      rw [bi_idx1 ht] at r15
      have hpmr := e.hpm
      sl_step Hc with Ht
      rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10) with h | h | h | h | h | h | h | h | h | h | h <;> subst h
      ·
        bi_jmp (biTgt1 0), 1073802792#64
        bi_ar8 bi_add, 1073802792#64
      ·
        bi_jmp (biTgt1 1), 1073802792#64
        bi_ar8 bi_sub, 1073802792#64
      ·
        bi_jmp (biTgt1 2), 1073802884#64
        bi_ar bi_mul, 1073802884#64
      ·
        bi_jmp (biTgt1 3), 1073802524#64
        bi_ar bi_div, 1073802524#64
      ·
        bi_jmp (biTgt1 4), 1073803016#64
        bi_ar bi_mod, 1073803016#64
      ·
        bi_jmp (biTgt1 5), 1073803096#64
        bi_ar bi_band, 1073803096#64
      ·
        bi_jmp (biTgt1 6), 1073803116#64
        bi_ar bi_bor, 1073803116#64
      ·
        bi_jmp (biTgt1 7), 1073803136#64
        bi_ar bi_bxor, 1073803136#64
      ·
        bi_jmp (biTgt1 8), 1073803156#64
        bi_ar bi_shl, 1073803156#64
      ·
        bi_jmp (biTgt1 9), 1073803176#64
        bi_ar bi_shr, 1073803176#64
      ·
        bi_jmp (biTgt1 10), 1073803196#64
        bi_ar bi_ushr, 1073803196#64
    · rw [if_pos ((bi_rngC_bv _ hop').2 (fun h' => hB ((bi_rng_nat hop (by decide) (by decide)).1 h')))]
      sl_regs q hq
      rcarry hq
      bi_seg_tail (bi_intTail (e := e) (Φ := Φ) (n := n) (d := d) (y := y) (z := q) (f := f) (s := s) (T := T)
        (m := m) (w0 := w0) (pc := 1073802692#64) (by omega) hn' hsp0 hclT r0 r3 r2 r8 r20 hd (by omega) (by omega)
        (by rw [hm]; exact biBody_dflt _ _ _ _ _ (by omega)) rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- `gen_binop_int(j, op, d, branch_op, branch_target)`. -/
theorem w_binopInt {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {op d : Nat}
    {br : Option (Nat × Nat)}
    (hn : 66 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 op)
    (h12 : y 12 = BitVec.ofNat 64 d) (h13 : y 13 = brOpV br) (h14 : y 14 = brTgV br)
    (hop : op < 256) (hbr : brOk e.i.fc.len br) (hd2 : 2 ≤ d)
    (hd : e.i.fc.nlocals + d < 2 ^ 20) (hds : d ≤ s.stype.length)
    (hl : s.buf.length + 62 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_binop_int#64 y f s
      (genBinopInt op ((d - 2 : Nat) : Int) ((d - 1 : Nat) : Int) br) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ HW K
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
  replace r20 : z 20 = BitVec.ofNat 64 (d - 2) := by rw [r20]; exact sext_sub2 hd2 (by omega)
  replace r9 : z 9 = BitVec.ofNat 64 (d - 1) := by rw [r9]; exact sext_pred' (by omega) (by omega)
  have hp := w_ldstack (e := e) (Φ := Φ) (n := n - 8) (y := z) (f := f) (s := s) (rd := A0) (k := d - 2)
    (by omega) (by omega) hc (by rw [h11]; rfl) (by rw [h12]; exact sext_sub2 hd2 (by omega)) (by decide)
    (by omega) (by (try simp only); omega) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rw [r2]; bv_omega) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  rcarry hcl
  have ⟨hL1t, hL1l⟩ := ls_facts (rd := A0) (k := d - 2) e.i s (by decide) (by omega) hloc
  sl_steps Hc
  sl_step Hc
  sl_regs z2 hz2
  rcarry hz2
  have hp := w_ldstack (e := e) (Φ := Φ) (n := n - 8) (y := z2) (f := f)
    (s := (exec (loadStack A0 ((d - 2 : Nat) : Int)) e.i s).2) (rd := A1) (k := d - 1)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rw [r11]; rfl) (by first | (rw [r12, r9]) | rw [r12]) (by decide) (by omega) (by rw [hL1t]; omega) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %y2 %⟨hcl, -⟩ HW
  rcarry hcl
  have ⟨hL2t, hL2l⟩ := ls_facts (rd := A1) (k := d - 1) e.i (exec (loadStack A0 ((d - 2 : Nat) : Int)) e.i s).2
    (by decide) (by omega) (ls_loc (by decide) e.i (by unfold SmallS; omega) s hloc)
  sl_steps Hc
  sl_step Hc
  sl_regs z3 hz3
  rcarry hz3
  have hp := w_guardInt (e := e) (Φ := Φ) (n := n - 8) (y := z3) (f := f)
    (s := (exec (loadStack A1 ((d - 1 : Nat) : Int)) e.i (exec (loadStack A0 ((d - 2 : Nat) : Int)) e.i s).2).2)
    (r := A0) (k := d - 2)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rw [r11]; rfl) (by first | (rw [r12, r20]) | rw [r12]) (by decide) (by rw [hL2t, hL1t]; omega) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %y3 %⟨hcl, -⟩ HW
  rcarry hcl
  have ⟨hG1t, hG1l⟩ := gi_facts' A0 (d - 2) e.i
    (exec (loadStack A1 ((d - 1 : Nat) : Int)) e.i (exec (loadStack A0 ((d - 2 : Nat) : Int)) e.i s).2).2
  sl_steps Hc
  sl_step Hc
  sl_regs z4 hz4
  rcarry hz4
  have hp := w_guardInt (e := e) (Φ := Φ) (n := n - 8) (y := z4) (f := f)
    (s := (exec (guardInt A0 ((d - 2 : Nat) : Int)) e.i (exec (loadStack A1 ((d - 1 : Nat) : Int)) e.i
      (exec (loadStack A0 ((d - 2 : Nat) : Int)) e.i s).2).2).2)
    (r := A1) (k := d - 1)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rw [r11]; rfl) (by first | (rw [r12, r9]) | rw [r12]) (by decide) (by rw [hG1t, hL2t, hL1t]; omega) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %y4 %⟨hcl, -⟩ HW
  rcarry hcl
  have ⟨hSt, hSl, hSf⟩ := biS4_facts (d := d) e.i s hd hloc
  ihave HW := gW_congr rfl (show (exec (guardInt A1 ((d - 1 : Nat) : Int)) e.i (exec (guardInt A0 ((d - 2 : Nat) : Int)) e.i
    (exec (loadStack A1 ((d - 1 : Nat) : Int)) e.i (exec (loadStack A0 ((d - 2 : Nat) : Int)) e.i s).2).2).2).2 =
      biS4 d e.i s from rfl) $$ HW
  bi_seg_tail (bi_disp (e := e) (Φ := Φ) (n := n) (d := d) (op := op) (br := br) (y := y) (z := y4) (f := f) (s := s)
    (T := biS4 d e.i s) (m := genBinopInt op ((d - 2 : Nat) : Int) ((d - 1 : Nat) : Int) br) (w0 := w0)
    (pc := 1073802464#64) (by omega) hn' hsp0 (by unfold bdL; rret) r0 r3 r2 r8 r18 r19 r20 r21 hop hbr hd (by rw [hSt]; omega) (by omega)
    (by rw [hSf]; exact hF) (genBinopInt_exec op d br e.i s) rfl)

end SafeJIT.Jit
