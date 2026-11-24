import SafeJIT.RV.Jit.GIc

/-! `gen_get_prop`. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The state after the first `k` words of `ws`. -/
def putsS (s : JS) (ws : List W) (k : Nat) : JS := { s with buf := s.buf ++ ws.take k }

theorem putsS_len (s : JS) (ws : List W) {k : Nat} (hk : k ≤ ws.length) :
    (putsS s ws k).buf.length = s.buf.length + k := by
  simp [putsS]; omega

theorem putsS_put (s : JS) (ws : List W) (k : Nat) (i : JIn) (hk : k < ws.length) :
    (exec (put ws[k]) i (putsS s ws k)).2 = putsS s ws (k + 1) := by
  rw [exec_put]; simp [putsS, List.take_add_one]

/-- The words `gen_get_prop` emits after the shape check. -/
def gprW : List W := [0x85b683#32, 0x69063#32, 0x145e683#32, 0x102b283#32, 0x369693#32, 0xd282b3#32, 0x2b503#32,
  111#32]

/-- The state after the four miss patches of `GET_PROP`. -/
def gpP (L : Nat) (i : JIn) (S : JS) : JS :=
  (exec (patchTo (L + 12) (L + 19)) i (exec (patchTo (L + 10) (L + 19)) i
    (exec (patchTo (L + 7) (L + 19)) i (exec (patchTo (L + 2) (L + 19)) i S).2).2).2).2

def gpRest (i : JIn) (d : Int) (s2 : JS) : JS :=
      let L := s2.buf.length
      (exec (storeStack A0 (d - 1) AT_UNKNOWN) i (exec (patchTo (L + 18) (L + 19 + (nlr i + 2))) i
        (exec (callHelper H_GET_PROP) i (gpP L i (putsS { s2 with buf := s2.buf ++ icW } gprW 8))).2).2).2

theorem genGP_eq (pc : Nat) (d : Int) (i : JIn) (s : JS) :
    (exec (genGetProp pc d) i s).2 =
      let s1 := (exec (loadStack A0 (d - 1)) i s).2
      gpRest i d { s1 with buf := s1.buf ++ liCode A1 (icAddr i pc) } := by
  have h1 : -2 ^ 63 ≤ icAddr i pc := by unfold icAddr; have := @BitVec.le_toInt 64 (i.ics + BitVec.ofNat 64 (IC_SIZE * i.fc.u16 (pc + 1))); omega
  have h2 : icAddr i pc < 2 ^ 63 := by unfold icAddr; have := @BitVec.toInt_lt 64 (i.ics + BitVec.ofNat 64 (IC_SIZE * i.fc.u16 (pc + 1))); omega
  rw [exec_genGetProp]
  simp only [gpRest, exec_LI (by decide : A1 < 32) _ h1 h2, exec_callHelper', exec_put, gpP, putsS, gprW, chW]
  simp only [List.take, List.length_append, List.append_assoc, List.cons_append, List.nil_append]
  rfl

theorem ic_bv' (ics : BitVec 64) (fc : FnCode) (j : Nat) :
    ics + (((BitVec.setWidth 64 (fc.code.getD (j + 2) 0) <<< 8#6 ||| BitVec.setWidth 64 (fc.code.getD (j + 1) 0))
      <<< 1#6 + (BitVec.setWidth 64 (fc.code.getD (j + 2) 0) <<< 8#6 |||
        BitVec.setWidth 64 (fc.code.getD (j + 1) 0))) <<< 3#6) =
    ics + BitVec.ofNat 64 (IC_SIZE * fc.u16 (j + 1)) := by
  have e : ∀ a b : BitVec 8, BitVec.setWidth 64 b <<< 8#6 ||| BitVec.setWidth 64 a =
      BitVec.setWidth 64 a + BitVec.setWidth 64 b * 256#64 := by intro a b; bv_decide
  rw [e]
  have : fc.u16 (j + 1) = (fc.code.getD (j + 1) 0).toNat + (fc.code.getD (j + 2) 0).toNat * 256 := by
    unfold FnCode.u16 FnCode.byte; rw [show j + 1 + 1 = j + 2 by omega]; omega
  rw [this]
  have := (fc.code.getD (j + 1) 0).isLt; have := (fc.code.getD (j + 2) 0).isLt
  congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, IC_SIZE]; omega

variable [G : EngineGS] [GDeps]

theorem miss_open' {a b c e : Addr} (hb : b = a + 4) (hc : c = a + 8) (he : e = a + 12) :
    slots a 2 ⊢ word4 a ∗ word4 b ∗ word4 c ∗ word4 e := by
  subst hb hc he
  simp only [slots]
  iintro ⟨H0, H1, -⟩
  ihave ⟨A, B⟩ := (word8_split a).1 $$ H0
  ihave ⟨C, D⟩ := (word8_split (a + 8)).1 $$ H1
  iframe A B C
  rw [show a + 12 = a + 8 + 4 by bv_omega]; iexact D

theorem miss_close' {a b c e : Addr} (hb : b = a + 4) (hc : c = a + 8) (he : e = a + 12) :
    word4 a ∗ word4 b ∗ word4 c ∗ word4 e ⊢ slots a 2 := by
  subst hb hc he
  iintro ⟨A, B, C, D⟩
  simp only [slots]
  isplitl [A B]; · iapply (word8_split a).2; iframe A B
  isplitl [C D]; · iapply (word8_split (a + 8)).2; iframe C; rw [show a + 8 + 4 = a + 12 by bv_omega]; iexact D
  iempintro


omit G in
theorem patchTo_stype' (p t : Nat) (i : JIn) (s : JS) :
    (exec (patchTo p t) i s).2.stype = s.stype := by
  simp [exec_patchTo]

-- A `patch_to(j, L + o, L + 19)` call from state `$st`.
set_option hygiene false in
local macro "gp_patch " st:term ", " o:num : tactic => `(tactic| (
  sl_regs zz hzz
  rcarry hzz
  have hpa := w_patch (e := e) (Φ := Φ) (n := n - 10) (y := zz) (f := f) (s := $st)
    (at_ := s2.buf.length + $o) (t := s2.buf.length + 19) (by omega)
    ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rw [r11]; exact (sext_ofNat (by omega)).trans (congrArg (BitVec.ofNat 64) (by omega)))
    (by rw [r12]; exact (sext_ofNat (by omega)).trans (congrArg (BitVec.ofNat 64) (by omega)))
    (by (try simp only [patchTo_len]); rw [putsS_len _ gprW (by decide), hS3]; omega) (by omega)
  unfold GSpec gP at hpa
  iapply hpa $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %qq %⟨hcl, -⟩ HW
  rcarry hcl
  clear hpa))

-- The loop step after a `patch_to` call, up to the next one (loading the miss branch `$m`).
set_option hygiene false in
local macro "gp_iter " m:ident : tactic => `(tactic| (
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  sl_cases c
  all_goals try (exfalso; simp only [updX_ne, ne_eq, r18, r19] at c <;> (revert c; decide))
  ihave $m:ident := ptsN_mv (b := qq 9 + 4#64) (by rfacts <;> bv_omega) $$ $m:ident
  ihave ⟨Hlen, HWk⟩ := gW_len $$ HW
  try simp only [patchTo_len]
  rw [putsS_len _ gprW (by decide), hS3]
  have hj := e.hj
  rw [← r8] at hj ⊢
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  ihave HW := HWk $$ Hlen))

set_option hygiene false in
local macro "gp_put " k:num : tactic => `(tactic| (
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs zp hzp
  rcarry hzp
  have hpt := w_put (e := e) (Φ := Φ) (n := n - 10) (y := zp) (f := f) (s := putsS ({ s2 with buf := s2.buf ++ icW } : JS) gprW $k)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rw [putsS_len ({ s2 with buf := s2.buf ++ icW } : JS) gprW (by decide)]; omega)
  rw [show (zp 11).setWidth 32 = gprW[$k] by rfacts; first | rfl | decide | bv_decide] at hpt
  unfold GSpec gP at hpt
  iapply hpt $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %yd %⟨hcl, -⟩ HW
  rcarry hcl
  have hput := putsS_put ({ s2 with buf := s2.buf ++ icW } : JS) gprW $k e.i (by decide)
  ihave HW := gW_congr rfl hput $$ HW
  clear hput))

set_option maxHeartbeats 64000000 in
theorem w_getProp {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {pc d : Nat}
    (hn : 62 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 pc)
    (h12 : y 12 = BitVec.ofNat 64 d) (hpc : pc + 2 < e.fi.fc.len) (hd1 : 1 ≤ d)
    (hd : e.i.fc.nlocals + d < 2 ^ 20) (hds : d ≤ s.stype.length) (hics : e.i.ics = e.fi.icsP)
    (hl : s.buf.length + 74 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_get_prop#64 y f s (genGetProp pc (d : Int)) noRes := by
  unfold GSpec gP
  rw [genGP_eq]
  dsimp only
  rw [show (d : Int) - 1 = ((d - 1 : Nat) : Int) by omega]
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
  rinit y
  have hsp0 := hc.sp
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z hz
  rcarry hz
  replace r20 : z 20 = BitVec.ofNat 64 (d - 1) := by rw [r20]; exact sext_pred' hd1 (by omega)
  have hp := w_ldstack (e := e) (Φ := Φ) (n := n - 10) (y := z) (f := f) (s := s) (rd := A0) (k := d - 1)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by assumption) (by rfacts; exact sext_pred' hd1 (by omega)) (by decide) (by omega) (by (try simp only); omega) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  rcarry hcl
  have ⟨hL1t, hL1l⟩ := ls_facts (rd := A0) (k := d - 1) e.i s (by decide) (by omega) hloc
  generalize (exec (loadStack A0 ((d - 1 : Nat) : Int)) e.i s).2 = s1 at hL1t hL1l ⊢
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
  clear hli e12 hx1 hx2 r12 r14 r15
  have hs2l : ({ s1 with buf := s1.buf ++ lc } : JS).buf.length ≤ s1.buf.length + 11 := by
    simp only [List.length_append]; omega
  have hs2t : ({ s1 with buf := s1.buf ++ lc } : JS).stype = s1.stype := rfl
  generalize ({ s1 with buf := s1.buf ++ lc } : JS) = s2 at hs2l hs2t ⊢
  unfold gpRest
  dsimp only
  iclear Hcp Hics Hb1 Hb2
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
    putsS ({ s2 with buf := s2.buf ++ icW } : JS) gprW 0 by simp [putsS]) $$ HW
  gp_put 0
  gp_put 1
  icases M3 with ⟨%u3, M3⟩
  ihave ⟨Hlen, HWk⟩ := gW_len $$ HW
  rw [putsS_len _ gprW (by decide), hS3]
  have hj := e.hj
  rw [← r8] at hj ⊢
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  simp only [r19, show (3#64 : BitVec 64) <<< 2#6 = 12#64 from rfl]
  ihave M3 := ptsN_mv (b := 28#64 + yd 2 + 18446744073709551600#64) (by rw [r2]; bv_omega) $$ M3
  iapply (wp_text_store 14612 (by decide) rfl
    (by exact (by decide : (&gen_get_prop+0xc8#64 : BitVec 64) = textAddr 14612)) rfl
    ?ha ?haa (by decide) ?hal rfl rfl) $$ Hc M3
  case ha => simp only [Instr.access]; sl_simp; rfl
  case haa => bv_omega
  case hal => bv_omega
  iintro !> M3
  sl_simp
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  ihave HW := HWk $$ Hlen
  rw [addiw_m1'' (n := s2.buf.length + 11 + (1 + 1)) (by omega) (by omega),
    show s2.buf.length + 11 + (1 + 1) - 1 = s2.buf.length + 12 by omega]
  gp_put 2
  gp_put 3
  gp_put 4
  gp_put 5
  gp_put 6
  gp_put 7
  ihave ⟨Hlen, HWk⟩ := gW_len $$ HW
  rw [putsS_len _ gprW (by decide), hS3]
  have hj := e.hj
  rw [← r8] at hj ⊢
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  sl_cases c
  · exfalso; simp only [r19] at c; revert c; decide
  ihave M0 := ptsN_mv (b := yd 2) (by rw [r2]) $$ M0
  ihave F6 := ptsN_mv (b := yd 2 + 48#64) (by rw [r2]; bv_omega) $$ F6
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  rw [show yd 18 = y 18 from hclT 18 (by decide)]
  sl_step Hc
  ihave HW := HWk $$ Hlen
  have hP : (putsS ({ s2 with buf := s2.buf ++ icW } : JS) gprW 8).buf.length = s2.buf.length + 19 := by
    rw [putsS_len _ gprW (by decide), hS3]
  gp_patch putsS ({ s2 with buf := s2.buf ++ icW } : JS) gprW 8, 2
  gp_iter M1
  gp_patch (exec (patchTo (s2.buf.length + 2) (s2.buf.length + 19)) e.i
    (putsS ({ s2 with buf := s2.buf ++ icW } : JS) gprW 8)).2, 7
  gp_iter M2
  gp_patch (exec (patchTo (s2.buf.length + 7) (s2.buf.length + 19)) e.i
    (exec (patchTo (s2.buf.length + 2) (s2.buf.length + 19)) e.i
    (putsS ({ s2 with buf := s2.buf ++ icW } : JS) gprW 8)).2).2, 10
  gp_iter M3
  gp_patch (exec (patchTo (s2.buf.length + 10) (s2.buf.length + 19)) e.i
    (exec (patchTo (s2.buf.length + 7) (s2.buf.length + 19)) e.i
    (exec (patchTo (s2.buf.length + 2) (s2.buf.length + 19)) e.i
    (putsS ({ s2 with buf := s2.buf ++ icW } : JS) gprW 8)).2).2).2, 12
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  sl_cases c
  all_goals try (exfalso; simp only [r18, r19] at c <;> (revert c; decide))
  ihave F6 := ptsN_mv (b := qq 2 + 48#64) (by rfacts <;> bv_omega) $$ F6
  rw [sext_ofNat (by omega), show s2.buf.length + 11 + (7 + 1) = (s2.buf.length + 18) + 1 by omega,
    sext_pred (by omega)] at r21
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  sl_regs zh hzh
  rcarry hzh
  have hch := w_callHelper (e := e) (Φ := Φ) (n := n - 10) (y := zh) (f := f) (h := H_GET_PROP)
    (s := gpP s2.buf.length e.i (putsS ({ s2 with buf := s2.buf ++ icW } : JS) gprW 8))
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rfacts <;> rfl) (by decide)
    (by simp only [gpP, patchTo_len]; rw [putsS_len _ gprW (by decide), hS3]; omega)
  unfold GSpec gP at hch
  ihave HW := gW_congr rfl (show (exec (patchTo (s2.buf.length + 12) (s2.buf.length + 19)) e.i
    (exec (patchTo (s2.buf.length + 10) (s2.buf.length + 19)) e.i
    (exec (patchTo (s2.buf.length + 7) (s2.buf.length + 19)) e.i
    (exec (patchTo (s2.buf.length + 2) (s2.buf.length + 19)) e.i
    (putsS ({ s2 with buf := s2.buf ++ icW } : JS) gprW 8)).2).2).2).2 = gpP s2.buf.length e.i
    (putsS ({ s2 with buf := s2.buf ++ icW } : JS) gprW 8) from rfl) $$ HW
  iapply hch $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %yh %⟨hcl, -⟩ HW
  rcarry hcl
  clear hch
  have hnlr : nlr e.i ≤ 5 := nlr_le e.i
  have hCL : (exec (callHelper H_GET_PROP) e.i (gpP s2.buf.length e.i
      (putsS ({ s2 with buf := s2.buf ++ icW } : JS) gprW 8))).2.buf.length = s2.buf.length + 19 + (nlr e.i + 2) := by
    rw [callHelper_len]; simp only [gpP, patchTo_len]; rw [putsS_len _ gprW (by decide), hS3]; omega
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
    (s := (exec (callHelper H_GET_PROP) e.i (gpP s2.buf.length e.i
      (putsS ({ s2 with buf := s2.buf ++ icW } : JS) gprW 8))).2)
    (at_ := s2.buf.length + 18) (t := s2.buf.length + 19 + (nlr e.i + 2)) (by omega)
    ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rfacts <;> rfl)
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
  have hs := w_storeStack (e := e) (Φ := Φ) (n := n - 10) (y := zt) (f := f) (rs := A0) (k := d - 1)
    (t := AT_UNKNOWN) (s := (exec (patchTo (s2.buf.length + 18) (s2.buf.length + 19 + (nlr e.i + 2))) e.i
      (exec (callHelper H_GET_PROP) e.i (gpP s2.buf.length e.i
        (putsS ({ s2 with buf := s2.buf ++ icW } : JS) gprW 8))).2).2)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rfacts <;> rfl) (by rfacts <;> rfl) (by rfacts <;> rfl) (by decide) (by omega)
    (by simp only [patchTo_stype', exec_callHelper', gpP, putsS, hs2t, hL1t]; omega) (by decide)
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
  rw [show (d : Int) - 1 = ((d - 1 : Nat) : Int) by omega]
  iapply (gW_push 10 (by omega) hn').2
  rw [show BitVec.ofNat 64 (8 * 10) = 80#64 from rfl]
  isplitl [M0 M1 M2 M3 F2 F3 F4 F5 F6 F7 F8 F9]
  · ihave Hm : slots (y 2 - 80#64) 2 $$ [M0 M1 M2 M3]
    · iapply (miss_close' (a := y 2 - 80#64) rfl rfl rfl)
      isplitl [M0]; · iexists _; iapply ptsN_mv (by rfacts <;> bv_omega) $$ M0
      isplitl [M1]; · iexists _; iapply ptsN_mv (by rfacts <;> bv_omega) $$ M1
      isplitl [M2]; · iexists _; iapply ptsN_mv (by rfacts <;> bv_omega) $$ M2
      iexists _; iapply ptsN_mv (by rfacts <;> bv_omega) $$ M3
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
