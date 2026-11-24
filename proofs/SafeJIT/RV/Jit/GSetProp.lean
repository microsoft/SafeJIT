import SafeJIT.RV.Jit.GProp

/-! `gen_set_prop`. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The words `gen_set_prop` emits after the shape check, up to the `same` patch. -/
def spWa : List W := [0x145e683#32, 0x102b303#32, 0x369693#32, 0xd30333#32, 0xc33023#32, 0x85b683#32, 0x68063#32,
  0xd2b423#32]

/-- The words after the `same` patch. -/
def spW2 : List W := [0x60513#32, 111#32]

/-- The state after the three miss patches of `SET_PROP`. -/
def spP (L : Nat) (i : JIn) (S : JS) : JS :=
  (exec (patchTo (L + 10) (L + 21)) i
    (exec (patchTo (L + 7) (L + 21)) i (exec (patchTo (L + 2) (L + 21)) i S).2).2).2

def spRest (i : JIn) (d : Int) (t : Nat) (s2 : JS) : JS :=
  let L := s2.buf.length
  (exec (storeStack A0 (d - 2) t) i (exec (patchTo (L + 20) (L + 21 + (nlr i + 2))) i
    (exec (callHelper H_SET_PROP) i (spP L i (putsS (exec (patchTo (L + 17) (L + 19)) i
      (putsS { s2 with buf := s2.buf ++ icW } spWa 8)).2 spW2 2))).2).2).2

theorem genSP_eq (pc : Nat) (d : Int) (i : JIn) (s : JS) :
    (exec (genSetProp pc d) i s).2 =
      let s1 := (exec (loadStack A0 (d - 2)) i s).2
      spRest i d (s.stype.getD (d - 1).toNat 0)
        (exec (loadStack A2 (d - 1)) i { s1 with buf := s1.buf ++ liCode A1 (icAddr i pc) }).2 := by
  have h1 : -2 ^ 63 ≤ icAddr i pc := by unfold icAddr; have := @BitVec.le_toInt 64 (i.ics + BitVec.ofNat 64 (IC_SIZE * i.fc.u16 (pc + 1))); omega
  have h2 : icAddr i pc < 2 ^ 63 := by unfold icAddr; have := @BitVec.toInt_lt 64 (i.ics + BitVec.ofNat 64 (IC_SIZE * i.fc.u16 (pc + 1))); omega
  rw [exec_genSetProp]
  simp only [spRest, exec_LI (by decide : A1 < 32) _ h1 h2, exec_callHelper', exec_put, spP, putsS, spWa, spW2, chW]
  simp only [List.take, List.append_assoc, List.cons_append, List.nil_append]
  rfl

theorem addiw_m1_64 {n : Nat} (h : n < 2 ^ 31) (h1 : 1 ≤ n) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.ofNat 32 n) + 18446744073709551615#64)) = BitVec.ofNat 64 (n - 1) := by
  have e : ∀ b : BitVec 32, BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 b + 18446744073709551615#64)) = BitVec.signExtend 64 (b - 1) := by intro b; bv_decide
  rw [e, show BitVec.ofNat 32 n - 1 = BitVec.ofNat 32 (n - 1) by apply BitVec.eq_of_toNat_eq; simp; omega,
    sext_ofNat (by omega)]

theorem setWidth_ofNat8 {a : Nat} (h : a < 256) : BitVec.setWidth 64 (BitVec.ofNat 8 a) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem putsS_zero (s : JS) (ws : List W) : putsS s ws 0 = s := by simp [putsS]

variable [G : EngineGS] [GDeps]

-- A `patch_to(j, L + o, L + 21)` call from state `$st`.
set_option hygiene false in
local macro "sp_patch " st:term ", " o:num : tactic => `(tactic| (
  sl_regs zz hzz
  rcarry hzz
  have hpa := w_patch (e := e) (Φ := Φ) (n := n - 10) (y := zz) (f := f) (s := $st)
    (at_ := s2.buf.length + $o) (t := s2.buf.length + 21) (by omega)
    ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rw [r11]; exact (sext_ofNat (by omega)).trans (congrArg (BitVec.ofNat 64) (by omega)))
    (by rw [r12]; exact (sext_ofNat (by omega)).trans (congrArg (BitVec.ofNat 64) (by omega)))
    (by (try simp only [patchTo_len]); rw [putsS_len _ spW2 (by decide), hS9]; omega) (by omega)
  unfold GSpec gP at hpa
  iapply hpa $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %qq %⟨hcl, -⟩ HW
  rcarry hcl
  clear hpa))

-- Drop the impossible side of a branch on `s1 = s2` (loop pointers) or `s2 ≤ 0`.
set_option hygiene false in
local macro "sp_br" : tactic => `(tactic| (
  all_goals try (exfalso; revert c; simp only [r9, r18, show (3#64 : BitVec 64) <<< 2#6 = 12#64 from rfl]; (try simp) <;> bv_omega)
  all_goals try (exfalso; simp only [r18] at c <;> (revert c; decide))))

-- The loop step after a `patch_to` call, up to the next one (loading the miss branch `$m`).
set_option hygiene false in
local macro "sp_iter " m:ident : tactic => `(tactic| (
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  sl_cases c
  sp_br
  ihave $m:ident := ptsN_mv (b := qq 9) (by rfacts <;> bv_omega) $$ $m:ident
  ihave ⟨Hlen, HWk⟩ := gW_len $$ HW
  try simp only [patchTo_len]
  rw [putsS_len _ spW2 (by decide), hS9]
  have hj := e.hj
  rw [← r8] at hj ⊢
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  ihave HW := HWk $$ Hlen))

-- `put(j, $W[k])` from state `putsS $S $W k`.
set_option hygiene false in
local macro "sp_put " S:term ", " W:term ", " k:num : tactic => `(tactic| (
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs zp hzp
  rcarry hzp
  have hpt := w_put (e := e) (Φ := Φ) (n := n - 10) (y := zp) (f := f) (s := putsS $S $W $k)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rw [putsS_len $S $W (by decide)]; first | omega | (simp only [patchTo_len]; omega))
  rw [show (zp 11).setWidth 32 = ($W)[$k] by rfacts; first | rfl | decide | bv_decide] at hpt
  unfold GSpec gP at hpt
  iapply hpt $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %yd %⟨hcl, -⟩ HW
  rcarry hcl
  have hput := putsS_put $S $W $k e.i (by decide)
  ihave HW := gW_congr rfl hput $$ HW
  clear hput))

set_option maxHeartbeats 64000000 in
theorem w_setProp {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {pc d : Nat}
    (hn : 62 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 pc)
    (h12 : y 12 = BitVec.ofNat 64 d) (hpc : pc + 2 < e.fi.fc.len) (hd2 : 2 ≤ d)
    (hd : e.i.fc.nlocals + d < 2 ^ 20) (hds : d ≤ s.stype.length) (hics : e.i.ics = e.fi.icsP)
    (hl : s.buf.length + 84 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_set_prop#64 y f s (genSetProp pc (d : Int)) noRes := by
  unfold GSpec gP
  rw [genSP_eq]
  dsimp only
  rw [show (d : Int) - 2 = ((d - 2 : Nat) : Int) by omega, show (d : Int) - 1 = ((d - 1 : Nat) : Int) by omega,
    show ((d - 1 : Nat) : Int).toNat = d - 1 by omega]
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ HW K
  ihave ⟨%hloc, HW⟩ := gW_loc $$ HW
  ihave ⟨Hf, HW⟩ := (gW_push 10 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 10) = 80#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, F4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, F5⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w6, F6⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w7, F7⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w8, F8⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w9, F9⟩, -⟩ := slots_succ.1 $$ Hf
  ihave ⟨%ps, %hty, Hps, Hk, Hcl⟩ := gW_ty (d - 1) (by omega) $$ HW
  have es1 : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 12 + 18446744073709551615#64)) =
      BitVec.ofNat 64 (d - 1) := by rw [h12]; exact sext_pred' (by omega) (by omega)
  have es2 : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 12 + 18446744073709551614#64)) =
      BitVec.ofNat 64 (d - 2) := by rw [h12]; exact sext_sub2 (by omega) (by omega)
  rinit y
  have hsp0 := hc.sp
  sl_step Hc with Hps
  all_goals try (rw [hc.r10])
  all_goals try (have := e.hj; bv_omega)
  sl_steps Hc
  all_goals try bv_omega
  simp only [es1, es2]
  clear es1 es2
  sl_step Hc with Hk
  all_goals try (rfacts; bv_omega)
  ihave HW := Hcl $$ Hps Hk
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hp := w_ldstack (e := e) (Φ := Φ) (n := n - 10) (y := z) (f := f) (s := s) (rd := A0) (k := d - 2)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rfacts <;> rfl) (by rfacts <;> rfl) (by decide) (by omega) (by (try simp only); omega) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  clear hz hp
  rw [setWidth_ofNat8 hty] at r20
  rcarry hcl
  have hk2 : e.i.fc.nlocals + (d - 2) < 2 ^ 20 := Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.sub_le d 2) _) hd
  have hLf := ls_facts (rd := A0) (k := d - 2) e.i s (by decide) hk2 hloc
  obtain ⟨hL1t, hL1l⟩ := hLf
  have hloc1 := ls_loc (rd := A0) (k := ((d - 2 : Nat) : Int)) (by decide) e.i (by unfold SmallS; omega) s hloc
  generalize (exec (loadStack A0 ((d - 2 : Nat) : Int)) e.i s).2 = s1 at hL1t hL1l hloc1 ⊢
  ihave #⟨Hcp, Hcb⟩ := gRo_code $$ Hfi
  ihave #Hics := gRo_ics $$ Hfi
  ihave ⟨Hb1, Wb1⟩ := bytesQ_read _ (pc + 1) e.fi.codeP (by unfold FnCode.len at hpc; omega) $$ Hcb
  ihave ⟨Hb2, Wb2⟩ := bytesQ_read _ (pc + 2) e.fi.codeP (by unfold FnCode.len at hpc; omega) $$ Hcb
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR
  icases HG with ⟨Hos, HS, He, HA, HJC, HF, HX, HM, HD, HB, %hTL⟩
  have hj := e.hj
  rw [← hc.r10] at hj
  sl_step Hc with HX
  all_goals try exact hj
  all_goals try exact hc.r10
  all_goals try exact e.hj
  all_goals try (rfacts; first | exact hj | exact e.hj)
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc with Hcp
  all_goals try (have := e.hfp; bv_omega)
  sl_step Hc with Hics
  all_goals try (have := e.hfp; bv_omega)
  sl_step Hc
  sl_step Hc with Hb2
  all_goals try (rfacts; bv_omega)
  sl_step Hc with Hb1
  all_goals try (rfacts; bv_omega)
  sl_steps Hc
  sl_step Hc
  sl_regs zl hzl
  rcarry hzl
  iclear Hb1 Wb1 Hb2 Wb2
  ihave HW : gW e (n - 10) (y 2 + 18446744073709551536#64) s1 $$ [Hs Hos HS He HA HJC HF HX HM HD HB]
  · unfold gW gR; iframe Hs Hos HS He HA HJC HF HX HM HD HB; ipureintro; exact hTL
  have e12 : zl 12 = e.i.ics + BitVec.ofNat 64 (IC_SIZE * e.i.fc.u16 (pc + 1)) := by
    rw [r12, hics, e.hfc]; exact ic_bv' e.fi.icsP e.fi.fc pc
  rw [show icAddr e.i pc = (zl 12).toInt by rw [e12]; rfl]
  have hx1 : -2 ^ 63 ≤ (zl 12).toInt := BitVec.le_toInt (zl 12)
  have hx2 : (zl 12).toInt < 2 ^ 63 := BitVec.toInt_lt
  have hli := w_li64 (e := e) (Φ := Φ) (n := n - 10) (y := zl) (f := f) (s := s1) (rd := A1)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rfacts; rfl) (by decide) (by omega)
  unfold GSpec gP at hli
  rw [exec_LI (by decide) _ hx1 hx2] at hli
  have hli_len := liCode_le64 A1 (by decide) (zl 12) e.i s1
  generalize (liCode A1 (zl 12).toInt) = lc at hli_len hli ⊢
  iapply hli $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %y2 %⟨hcl, -⟩ HW
  rcarry hcl
  clear hli e12 hx1 hx2
  try clear r12
  try clear r14
  try clear r15
  iclear Hcp Hics Hb1 Hb2
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs zm hzm
  rcarry hzm
  have hp2 := w_ldstack (e := e) (Φ := Φ) (n := n - 10) (y := zm) (f := f)
    (s := ({ s1 with buf := s1.buf ++ lc } : JS)) (rd := A2) (k := d - 1)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rfacts <;> rfl) (by rfacts <;> rfl) (by decide) (by omega)
    (by (try simp only); rw [hL1t]; omega) (by simp only [List.length_append]; omega)
  unfold GSpec gP at hp2
  iapply hp2 $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %y4 %⟨hcl, -⟩ HW
  rcarry hcl
  clear hp2
  have ⟨hL2t, hL2l⟩ := ls_facts (rd := A2) (k := d - 1) e.i ({ s1 with buf := s1.buf ++ lc } : JS)
    (by decide) (by omega) hloc1
  have hs2l : (exec (loadStack A2 ((d - 1 : Nat) : Int)) e.i ({ s1 with buf := s1.buf ++ lc } : JS)).2.buf.length
      ≤ s1.buf.length + 25 := by simp only [List.length_append] at hL2l; omega
  have hs2t : (exec (loadStack A2 ((d - 1 : Nat) : Int)) e.i ({ s1 with buf := s1.buf ++ lc } : JS)).2.stype
      = s.stype := hL2t.trans hL1t
  clear hL2t hL2l
  generalize (exec (loadStack A2 ((d - 1 : Nat) : Int)) e.i ({ s1 with buf := s1.buf ++ lc } : JS)).2 = s2
    at hs2l hs2t ⊢
  unfold spRest
  dsimp only
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs zc hzc
  rcarry hzc
  ihave Hm : slots (zc 13) 2 $$ [F0 F1]
  · simp only [slots]
    isplitl [F0]; · iexists _; iapply ptsN_mv (by rfacts; bv_omega) $$ F0
    isplitl [F1]; · iexists _; iapply ptsN_mv (by rfacts; bv_omega) $$ F1
    iempintro
  ihave ⟨M0, M1, M2, M3⟩ := miss_open' (a := zc 13) (b := zc 13 + 4#64) (c := zc 13 + 8#64)
    (e := zc 13 + 12#64) rfl rfl rfl $$ Hm
  have hic := w_icCheck (e := e) (Φ := Φ) (n := n - 10) (y := zc) (f := f) (s := s2)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rfacts <;> rfl) (by rfacts <;> rfl) (by rfacts; bv_omega) (by omega)
  unfold gP at hic
  iapply hic $$ [] [HW] M0 M1 M2
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %y3 %⟨hcl, h3⟩ HW M0 M1 M2
  rcarry hcl
  have hS3 : ({ s2 with buf := s2.buf ++ icW } : JS).buf.length = s2.buf.length + 11 := by
    simp [icW]
  ihave HW := gW_congr rfl (show ({ s2 with buf := s2.buf ++ icW } : JS) =
    putsS ({ s2 with buf := s2.buf ++ icW } : JS) spWa 0 by simp [putsS]) $$ HW
  sp_put ({ s2 with buf := s2.buf ++ icW } : JS), spWa, 0
  sp_put ({ s2 with buf := s2.buf ++ icW } : JS), spWa, 1
  sp_put ({ s2 with buf := s2.buf ++ icW } : JS), spWa, 2
  sp_put ({ s2 with buf := s2.buf ++ icW } : JS), spWa, 3
  sp_put ({ s2 with buf := s2.buf ++ icW } : JS), spWa, 4
  sp_put ({ s2 with buf := s2.buf ++ icW } : JS), spWa, 5
  sp_put ({ s2 with buf := s2.buf ++ icW } : JS), spWa, 6
  ihave ⟨Hlen, HWk⟩ := gW_len $$ HW
  rw [putsS_len _ spWa (by decide), hS3]
  have hj := e.hj
  rw [← r8] at hj ⊢
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  ihave HW := HWk $$ Hlen
  sp_put ({ s2 with buf := s2.buf ++ icW } : JS), spWa, 7
  ihave ⟨Hlen, HWk⟩ := gW_len $$ HW
  rw [putsS_len _ spWa (by decide), hS3]
  have hj := e.hj
  rw [← r8] at hj ⊢
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  ihave HW := HWk $$ Hlen
  sl_regs zz hzz
  rcarry hzz
  have hpa := w_patch (e := e) (Φ := Φ) (n := n - 10) (y := zz) (f := f)
    (s := putsS ({ s2 with buf := s2.buf ++ icW } : JS) spWa 8)
    (at_ := s2.buf.length + 17) (t := s2.buf.length + 19) (by omega)
    ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rfacts <;> (try rw [addiw_m1_64 (by omega) (by omega)]) <;> (first | rfl | (congr 1; omega)))
    (by rw [r12]; exact (sext_ofNat (by omega)).trans (congrArg (BitVec.ofNat 64) (by omega)))
    (by rw [putsS_len _ spWa (by decide), hS3]; omega) (by omega)
  unfold GSpec gP at hpa
  iapply hpa $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %qq %⟨hcl, -⟩ HW
  rcarry hcl
  clear hpa
  have hS9 : (exec (patchTo (s2.buf.length + 17) (s2.buf.length + 19)) e.i
      (putsS ({ s2 with buf := s2.buf ++ icW } : JS) spWa 8)).2.buf.length = s2.buf.length + 19 := by
    rw [patchTo_len, putsS_len _ spWa (by decide), hS3]
  ihave HW := gW_congr rfl (show (exec (patchTo (s2.buf.length + 17) (s2.buf.length + 19)) e.i
      (putsS ({ s2 with buf := s2.buf ++ icW } : JS) spWa 8)).2 =
    putsS (exec (patchTo (s2.buf.length + 17) (s2.buf.length + 19)) e.i
      (putsS ({ s2 with buf := s2.buf ++ icW } : JS) spWa 8)).2 spW2 0 from (putsS_zero _ _).symm) $$ HW
  sp_put (exec (patchTo (s2.buf.length + 17) (s2.buf.length + 19)) e.i
      (putsS ({ s2 with buf := s2.buf ++ icW } : JS) spWa 8)).2, spW2, 0
  sp_put (exec (patchTo (s2.buf.length + 17) (s2.buf.length + 19)) e.i
      (putsS ({ s2 with buf := s2.buf ++ icW } : JS) spWa 8)).2, spW2, 1
  ihave ⟨Hlen, HWk⟩ := gW_len $$ HW
  rw [putsS_len _ spW2 (by decide), hS9]
  have hj := e.hj
  rw [← r8] at hj ⊢
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  ihave HW := HWk $$ Hlen
  sl_step Hc
  sl_cases c
  sp_br
  icases M3 with ⟨%u3, M3⟩
  ihave M0 := ptsN_mv (b := yd 2) (by rw [r2]) $$ M0
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  sp_patch (putsS (exec (patchTo (s2.buf.length + 17) (s2.buf.length + 19)) e.i (putsS ({ s2 with buf := s2.buf ++ icW } : JS) spWa 8)).2 spW2 2), 2
  sp_iter M1
  sp_patch (exec (patchTo (s2.buf.length + 2) (s2.buf.length + 21)) e.i (putsS (exec (patchTo (s2.buf.length + 17) (s2.buf.length + 19)) e.i (putsS ({ s2 with buf := s2.buf ++ icW } : JS) spWa 8)).2 spW2 2)).2, 7
  sp_iter M2
  sp_patch (exec (patchTo (s2.buf.length + 7) (s2.buf.length + 21)) e.i (exec (patchTo (s2.buf.length + 2) (s2.buf.length + 21)) e.i (putsS (exec (patchTo (s2.buf.length + 17) (s2.buf.length + 19)) e.i (putsS ({ s2 with buf := s2.buf ++ icW } : JS) spWa 8)).2 spW2 2)).2).2, 10
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  sl_cases c
  sp_br
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  sl_regs zh hzh
  rcarry hzh
  have hch := w_callHelper (e := e) (Φ := Φ) (n := n - 10) (y := zh) (f := f) (h := H_SET_PROP)
    (s := (spP s2.buf.length e.i (putsS (exec (patchTo (s2.buf.length + 17) (s2.buf.length + 19)) e.i (putsS ({ s2 with buf := s2.buf ++ icW } : JS) spWa 8)).2 spW2 2)))
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rfacts <;> rfl) (by decide)
    (by simp only [spP, patchTo_len]; rw [putsS_len _ spW2 (by decide), hS9]; omega)
  unfold GSpec gP at hch
  ihave HW := gW_congr rfl (show (exec (patchTo (s2.buf.length + 10) (s2.buf.length + 21)) e.i (exec (patchTo (s2.buf.length + 7) (s2.buf.length + 21)) e.i (exec (patchTo (s2.buf.length + 2) (s2.buf.length + 21)) e.i (putsS (exec (patchTo (s2.buf.length + 17) (s2.buf.length + 19)) e.i (putsS ({ s2 with buf := s2.buf ++ icW } : JS) spWa 8)).2 spW2 2)).2).2).2 = (spP s2.buf.length e.i (putsS (exec (patchTo (s2.buf.length + 17) (s2.buf.length + 19)) e.i (putsS ({ s2 with buf := s2.buf ++ icW } : JS) spWa 8)).2 spW2 2)) from rfl) $$ HW
  iapply hch $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %yh %⟨hcl, -⟩ HW
  rcarry hcl
  clear hch
  have hnlr : nlr e.i ≤ 5 := nlr_le e.i
  have hCL : (exec (callHelper H_SET_PROP) e.i (spP s2.buf.length e.i (putsS (exec (patchTo (s2.buf.length + 17) (s2.buf.length + 19)) e.i (putsS ({ s2 with buf := s2.buf ++ icW } : JS) spWa 8)).2 spW2 2))).2.buf.length = s2.buf.length + 21 + (nlr e.i + 2) := by
    rw [callHelper_len]; simp only [spP, patchTo_len]; rw [putsS_len _ spW2 (by decide), hS9]; omega
  ihave ⟨Hlen, HWk⟩ := gW_len $$ HW
  rw [hCL]
  have hj := e.hj
  rw [← r8] at hj ⊢
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  ihave HW := HWk $$ Hlen
  sl_regs zq hzq
  rcarry hzq
  have hpa := w_patch (e := e) (Φ := Φ) (n := n - 10) (y := zq) (f := f)
    (s := (exec (callHelper H_SET_PROP) e.i (spP s2.buf.length e.i (putsS (exec (patchTo (s2.buf.length + 17) (s2.buf.length + 19)) e.i (putsS ({ s2 with buf := s2.buf ++ icW } : JS) spWa 8)).2 spW2 2))).2)
    (at_ := s2.buf.length + 20) (t := s2.buf.length + 21 + (nlr e.i + 2)) (by omega)
    ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rfacts <;> (try rw [addiw_m1_64 (by omega) (by omega)]) <;> (first | rfl | (congr 1; omega)))
    (by rw [r12]; exact (sext_ofNat (by omega)).trans (congrArg (BitVec.ofNat 64) (by omega)))
    (by rw [hCL]; omega) (by omega)
  unfold GSpec gP at hpa
  iapply hpa $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %yq %⟨hcl, -⟩ HW
  rcarry hcl
  clear hpa
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  sl_regs zt hzt
  rcarry hzt
  have hs := w_storeStack (e := e) (Φ := Φ) (n := n - 10) (y := zt) (f := f) (rs := A0) (k := d - 2)
    (t := s.stype.getD (d - 1) 0) (s := (exec (patchTo (s2.buf.length + 20) (s2.buf.length + 21 + (nlr e.i + 2))) e.i (exec (callHelper H_SET_PROP) e.i (spP s2.buf.length e.i (putsS (exec (patchTo (s2.buf.length + 17) (s2.buf.length + 19)) e.i (putsS ({ s2 with buf := s2.buf ++ icW } : JS) spWa 8)).2 spW2 2))).2).2)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rfacts <;> rfl) (by rfacts <;> rfl) (by rfacts <;> rfl) (by decide) (by omega)
    (by simp only [patchTo_stype', exec_callHelper', spP, putsS, hs2t]; omega) hty
    (by rw [patchTo_len, hCL]; omega)
  unfold GSpec gP at hs
  iapply hs $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %yt %⟨hcl, -⟩ HW
  rcarry hcl
  clear hs
  ihave F9 := ptsN_mv (b := yt 2 + 72#64) (by rfacts <;> bv_omega) $$ F9
  ihave F8 := ptsN_mv (b := yt 2 + 64#64) (by rfacts <;> bv_omega) $$ F8
  ihave F7 := ptsN_mv (b := yt 2 + 56#64) (by rfacts <;> bv_omega) $$ F7
  ihave F6 := ptsN_mv (b := yt 2 + 48#64) (by rfacts <;> bv_omega) $$ F6
  ihave F5 := ptsN_mv (b := yt 2 + 40#64) (by rfacts <;> bv_omega) $$ F5
  ihave F4 := ptsN_mv (b := yt 2 + 32#64) (by rfacts <;> bv_omega) $$ F4
  ihave F3 := ptsN_mv (b := yt 2 + 24#64) (by rfacts <;> bv_omega) $$ F3
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  sl_regs zr hzr
  rcarry hzr
  sl_step Hc
  rw [r1]
  iapply K $$ %zr %⟨by rret, trivial⟩
  rw [show (d : Int) - 2 = ((d - 2 : Nat) : Int) by omega]
  iapply (gW_push 10 (by omega) hn').2
  rw [show BitVec.ofNat 64 (8 * 10) = 80#64 from rfl]
  isplitl [M0 M1 M2 M3 F2 F3 F4 F5 F6 F7 F8 F9]
  · ihave Hm : slots (y 2 - 80#64) 2 $$ [M0 M1 M2 M3]
    · iapply (miss_close' (a := y 2 - 80#64) rfl rfl rfl)
      isplitl [M0]; · iexists _; iapply ptsN_mv (by rfacts <;> bv_omega) $$ M0
      isplitl [M1]; · iexists _; iapply ptsN_mv (by rfacts <;> bv_omega) $$ M1
      isplitl [M2]; · iexists _; iapply ptsN_mv (by rfacts <;> bv_omega) $$ M2
      iexists _; iapply ptsN_mv (by (try rfacts) <;> bv_omega) $$ M3
    ihave F3 := ptsN_mv (b := y 2 - 80#64 + 24#64) (by rfacts <;> bv_omega) $$ F3
    ihave F4 := ptsN_mv (b := y 2 - 80#64 + 32#64) (by rfacts <;> bv_omega) $$ F4
    ihave F5 := ptsN_mv (b := y 2 - 80#64 + 40#64) (by rfacts <;> bv_omega) $$ F5
    ihave F6 := ptsN_mv (b := y 2 - 80#64 + 48#64) (by rfacts <;> bv_omega) $$ F6
    ihave F7 := ptsN_mv (b := y 2 - 80#64 + 56#64) (by rfacts <;> bv_omega) $$ F7
    ihave F8 := ptsN_mv (b := y 2 - 80#64 + 64#64) (by rfacts <;> bv_omega) $$ F8
    ihave F9 := ptsN_mv (b := y 2 - 80#64 + 72#64) (by rfacts <;> bv_omega) $$ F9
    sl_slots Hf : slots (y 2 - 80#64) 10
    iexact Hf
  · iapply gW_congr (by (try rfacts) <;> bv_omega) rfl $$ HW

end SafeJIT.Jit
