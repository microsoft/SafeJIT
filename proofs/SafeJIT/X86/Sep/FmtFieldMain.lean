/-
`field` (`src/libc/fmt.c`) in separation logic: the main body.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.FmtField

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.out_spec.Stmt]

section fdm
variable {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {Gr : Vector (BitVec 64) 16}
  {os : OS} {acc : List Byte} {r : Nat} {left zero : BitVec 32} {width : BitVec 64}
  {dqp : DFrac} {pp : Perm} {pre : List Byte} {zeros : Nat} {dqb : DFrac} {pb : Perm} {body : List Byte}
  {dqn : DFrac} {pn : Perm} {pm : Perm}

/-- What `field` has emitted before the body. -/
abbrev fdPfx (left zero : BitVec 32) (width : BitVec 64) (pre : List Byte) (zeros : Nat) (body : List Byte) :
    List Byte :=
  padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32 ++ pre ++
    padIf (left = 0 ∧ zero ≠ 0) (fieldFill width pre zeros body) 48 ++ List.replicate zeros 48

set_option maxHeartbeats 4000000 in
/-- `field` from `0x408b90`: emit the body, then pad on the right. -/
theorem fd_T (hpr' : pm'.r = true) (hpm : pm.r = true) (hpb : pb.r = true) (hpn : pn.r = true)
    (hal : sp.toNat % 16 = 8) (hn : pre.length + zeros + body.length < 2 ^ 64)
    (hw : fieldFill width pre zeros body < 2 ^ 64)
    (hr : (fieldOut left zero width pre zeros body).length ≤ r)
    {os1 : OS} (hs : SameFds os os1) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x408b90#64)
    (h4 : (f .GPR)[4]! = sp - 136) (h3 : (f .GPR)[3]! = Gr[7]!)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 (fieldFill width pre zeros body)) :
    ⊢ codeAt 0x408ae0#64 fieldCode -∗ textCode -∗ □ padRo pm -∗ fdFr sp Gr -∗ slots (sp - 256) 14 -∗
      word8 (sp - 144) -∗ slots (sp - 120) 2 -∗ slots (sp - 88) 4 -∗ osIs os1 -∗
      sinkAt os1 Gr[7]! (acc ++ fdPfx left zero width pre zeros body)
        (r - (fdPfx left zero width pre zeros body).length) -∗
      fdU sp Gr left zero width dqp pp pre dqb pb body dqn pn -∗ bytesQ sp dq' pm' (qword ra) -∗
      fdK E Φ sp ra dq' pm' Gr os acc r left zero width dqp pp pre zeros dqb pb body dqn pn -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht #Hro ⟨H136, H128, H104, H96, H56, Hp3, Hp5, Hp12, Hp13, Hp14, Hp15⟩ Hs Hra H120 Hbuf Hos Hk
    ⟨⟨Hl, Hz, Hwd⟩, Hpre, Hbody, Hnb⟩ Hr K
  rw [ptsN_eq_bytes 8 (sp + 8) _]
  xstep Hc with Hnb (v := BitVec.ofNat 64 body.length)
  all_goals try (rw [h4, show (sp - 136 + 144#64 : BitVec 64) = sp + 8 by bv_omega])
  all_goals try mside
  all_goals try exact hdat.load8 hfit
  all_goals try (simpa using hdat.readable hfit hpn (n := 8) (off := 0) (by simp [bytesOf]))
  rw [ptsN_eq_bytes 8 (sp - 96) _]
  xstep Hc with H96 (v := Gr[9]!)
  all_goals try (rw [h4, show (sp - 136 + 40#64 : BitVec 64) = sp - 96 by bv_omega])
  all_goals try mside
  xstep Hc
  have k4 : (f .GPR)[4]! = sp - 136 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have k2 : (f .GPR)[2]! = BitVec.ofNat 64 body.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k6 : (f .GPR)[6]! = Gr[9]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k7 : (f .GPR)[7]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h3
  have k5 : (f .GPR)[5]! = BitVec.ofNat 64 (fieldFill width pre zeros body) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5
  have k3 : (f .GPR)[3]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h3
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨%w0, H0⟩ := Hra
  rw [ptsN_eq_bytes 8 (sp - 144) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x408ba5#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try rw [k4, show sp - 136 - 8 = sp - 144 by bv_omega]
  all_goals try (subst hra1; mside)
  have q4 : (f .GPR)[4]! = sp - 144 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [k4]; bv_omega
  have q : ∀ j, j ≠ 4 → (f .GPR)[j]! = G1[j]! := by
    intro j hj; rw [hgpr]; simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm hj)]
  have hfo := fieldOut_len' left zero width pre zeros body
  have hpl : (fdPfx left zero width pre zeros body).length + body.length +
      (padIf (left ≠ 0) (fieldFill width pre zeros body) 32).length =
      (fieldOut left zero width pre zeros body).length := by
    simp only [fdPfx, fieldOut, List.length_append]
  ihave H0 : bytesQ (sp - 144) (.own 1) rwPerm (qword ra1) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  iapply (fd_out (bs := body) (dq := dqb) (p := pb) hcfg hrip q4 (by rw [q 7 (by decide), k7])
    (by rw [q 2 (by decide), k2, BitVec.toNat_ofNat]; omega) hpb (by omega)) $$ Ht Hs H0 Hos Hk [Hbody]
  · rw [q 6 (by decide), k6]; iexact Hbody
  iintro %f' %os' %hx %hs' Hs Hra Hos Hk Hbody
  rw [q 6 (by decide), k6]
  obtain ⟨hcfg', hrip', h4', hcs'⟩ := hx
  clear hcfg hrip
  have hcfg := hcfg'
  have hrip : f' .RIP = 0x408ba5#64 := by rw [hrip', hra1]
  clear hgpr hzmm
  generalize hG2 : f' .GPR = G2 at *
  rw [ptsN_eq_bytes 8 (sp - 128) _]
  xstep Hc with H128 (v := Gr[6]!)
  all_goals try (rw [h4', show (sp - 144 + 8 + 8#64 : BitVec 64) = sp - 128 by bv_omega])
  all_goals try mside
  rw [ptsN_eq_bytes 4 Gr[6]! _]
  xstep Hc with Hl (v := left)
  · simpa using (huser 0 (by simp [bytesOf])).canonical
  · exact hdat.loadW hfit
  · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])
  have hax : gpr32 f' 0 = left := by simp [gpr32, hgpr]
  have g2 : ∀ j, j ≠ 0 → (f' .GPR)[j]! = G2[j]! := by
    intro j hj; rw [hgpr]; simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm hj)]
  clear hgpr
  generalize hG3 : f' .GPR = G3 at *
  xstep Hc
  xstep Hc
  rw [hax] at hrip
  have e4 : G3[4]! = sp - 136 := by rw [g2 4 (by decide), h4']; bv_omega
  have e3 : G3[3]! = Gr[7]! := by
    rw [g2 3 (by decide), hcs' 3 (by decide), q 3 (by decide), k3]
  have e5 : G3[5]! = BitVec.ofNat 64 (fieldFill width pre zeros body) := by
    rw [g2 5 (by decide), hcs' 5 (by decide), q 5 (by decide), k5]
  have hfo2 : fieldOut left zero width pre zeros body =
      fdPfx left zero width pre zeros body ++ body ++ padIf (left ≠ 0) (fieldFill width pre zeros body) 32 :=
    rfl
  ihave H128 := ptsN_of_bytes $$ H128
  ihave H96 := ptsN_of_bytes $$ H96
  ihave Hl := ptsN_of_bytes $$ Hl
  by_cases hl0 : left = 0
  · rw [if_neg (by simp [hl0])] at hrip
    have hC : padIf (left ≠ 0) (fieldFill width pre zeros body) 32 = [] := by simp [padIf, hl0]
    iapply (fd_epi (E := E) (Φ := Φ) (Gr := Gr) (os := os) (acc := acc) (r := r) (left := left) (zero := zero)
      (width := width) (pre := pre) (zeros := zeros) (body := body) hpr' (hs.trans hs') hcfg (.inl hrip)
      (by rw [hgpr, e4])) $$ Hc [H136 H128 H104 H96 H56 Hp3 Hp5 Hp12 Hp13 Hp14 Hp15] Hs Hra H120 Hbuf Hos [Hk]
      [Hl Hz Hwd Hpre Hbody Hnb] Hr K
    · unfold fdFr; iframe
    · simp only [hfo2, hC, fdPfx, List.append_nil, List.append_assoc, List.length_append, Nat.sub_sub, Nat.add_assoc]
      iexact Hk
    · unfold fdU specAt; rw [ptsN_eq_bytes 8 (sp + 8) (BitVec.ofNat 64 body.length)]; iframe
  · have hb : (left == 0) = false := by simpa using hl0
    rw [if_pos (by simp only [hb]; rfl)] at hrip
    ihave #⟨Hs1, Hz1⟩ := Hro
    generalize hZ0 : f' .ZMM = Z0 at *
    xstep Hc with Hs1 (v := leBytes 16 fun j => (List.replicate 16 (32 : Byte)).getD j 0)
    all_goals try (simpa using hdat.load hfit (n := 16) (off := 0) (by simp))
    all_goals try (simpa using hdat.readable hfit hpm (n := 16) (off := 0) (by simp))
    rw [spc16_le] at hzmm
    have hx : ((f' .ZMM)[0]!).extractLsb' 0 128 = spc16 := by rw [hzmm]; exact xmm0_lo _ (by decide) _
    iapply (fd_fill (E := E) (Φ := Φ) spc16_bytes (pc := 0x408c1f#64) (.inr (.inr (.inl rfl))) hcfg hrip
      (by rw [hgpr, e4]) hal hx) $$ Hc Hbuf
    iintro %f2 %⟨hcfg2, hrip2, hgpr2, -⟩ Hbuf
    rw [hgpr] at hgpr2
    simp only [BitVec.reduceAdd] at hrip2
    clear hzmm hx
    xstep Hc
    xstep Hc
    have hC' : padIf (left ≠ 0) (fieldFill width pre zeros body) 32 =
        List.replicate (fieldFill width pre zeros body) 32 := by unfold padIf; exact if_pos hl0
    have hL : (fieldOut left zero width pre zeros body).length =
        (fdPfx left zero width pre zeros body).length + body.length + fieldFill width pre zeros body := by
      rw [hfo2]; simp only [List.length_append, hC', List.length_replicate]
    by_cases hf : fieldFill width pre zeros body = 0
    · rw [e5, hf, if_pos (by decide)] at hrip
      ihave Hbuf := bytes_slots 4 _ _ (by simp) $$ Hbuf
      iapply (fd_epi (E := E) (Φ := Φ) (Gr := Gr) (os := os) (acc := acc) (r := r) (left := left) (zero := zero)
        (width := width) (pre := pre) (zeros := zeros) (body := body) hpr' (hs.trans hs') hcfg (.inl hrip)
        (by rw [hgpr, e4])) $$ Hc [H136 H128 H104 H96 H56 Hp3 Hp5 Hp12 Hp13 Hp14 Hp15] Hs Hra H120 Hbuf Hos [Hk]
        [Hl Hz Hwd Hpre Hbody Hnb] Hr K
      · unfold fdFr; iframe
      · rw [hfo2, hC', hf, List.replicate_zero, List.append_nil]
        simp only [fdPfx, List.append_assoc, List.length_append, Nat.sub_sub, Nat.add_assoc]
        iexact Hk
      · unfold fdU specAt; rw [ptsN_eq_bytes 8 (sp + 8) (BitVec.ofNat 64 body.length)]; iframe
    · have hne : BitVec.ofNat 64 (fieldFill width pre zeros body) ≠ 0 := by
        intro h; apply hf; have := congrArg BitVec.toNat h; simp at this; omega
      have hne' : (BitVec.ofNat 64 (fieldFill width pre zeros body) == 0) = false := by simpa using hne
      rw [if_neg (by rw [e5, hne']; decide)] at hrip
      xstep Hc
      xstep Hc
      have hP := padD_all (E := E) (Φ := Φ) (sp := sp) (o := Gr[7]!) (G0 := Gr) (c := 32)
        (fieldFill width pre zeros body / 32 + 1) (fieldFill width pre zeros body) (by omega) (by omega) hw
        os' (acc ++ fdPfx left zero width pre zeros body ++ body)
        (r - (fdPfx left zero width pre zeros body).length - body.length) f2 (by omega) hcfg hrip
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact e4)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact e3)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [e4]; bv_omega)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact e5) (by simp)
      iapply hP $$ Hc Ht Hs Hra Hbuf Hos Hk
      iintro %f4 %os4 %⟨hcfg4, hrip4, h44, -, -, -, hs4⟩ Hs Hra Hbuf Hos Hk
      ihave Hbuf := bytes_slots 4 _ _ (by simp) $$ Hbuf
      iapply (fd_epi (E := E) (Φ := Φ) (Gr := Gr) (os := os) (acc := acc) (r := r) (left := left) (zero := zero)
        (width := width) (pre := pre) (zeros := zeros) (body := body) hpr' ((hs.trans hs').trans hs4) hcfg4
        (.inr hrip4) h44) $$ Hc [H136 H128 H104 H96 H56 Hp3 Hp5 Hp12 Hp13 Hp14 Hp15] Hs Hra H120 Hbuf Hos [Hk]
        [Hl Hz Hwd Hpre Hbody Hnb] Hr K
      · unfold fdFr; iframe
      · rw [hfo2, hC']
        simp only [fdPfx, List.append_assoc, List.length_append, List.length_replicate, Nat.sub_sub, Nat.add_assoc]
        iexact Hk
      · unfold fdU specAt; rw [ptsN_eq_bytes 8 (sp + 8) (BitVec.ofNat 64 body.length)]; iframe

/-- What `field` has emitted before the leading zeros. -/
abbrev fdPfx0 (left zero : BitVec 32) (width : BitVec 64) (pre : List Byte) (zeros : Nat) (body : List Byte) :
    List Byte :=
  padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32 ++ pre ++
    padIf (left = 0 ∧ zero ≠ 0) (fieldFill width pre zeros body) 48

set_option maxHeartbeats 4000000 in
/-- `field` from `0x408b5a`: emit the leading zeros, then the body and right padding. -/
theorem fd_B (hpr' : pm'.r = true) (hpm : pm.r = true) (hpb : pb.r = true) (hpn : pn.r = true)
    (hal : sp.toNat % 16 = 8) (hn : pre.length + zeros + body.length < 2 ^ 64)
    (hw : fieldFill width pre zeros body < 2 ^ 64)
    (hr : (fieldOut left zero width pre zeros body).length ≤ r)
    {os1 : OS} (hs : SameFds os os1) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x408b5a#64)
    (h4 : (f .GPR)[4]! = sp - 136) (h3 : (f .GPR)[3]! = Gr[7]!)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 (fieldFill width pre zeros body))
    (h13 : (f .GPR)[13]! = BitVec.ofNat 64 zeros) (hx : ((f .ZMM)[0]!).extractLsb' 0 128 = zer16) :
    ⊢ codeAt 0x408ae0#64 fieldCode -∗ textCode -∗ □ padRo pm -∗ fdFr sp Gr -∗ slots (sp - 256) 14 -∗
      word8 (sp - 144) -∗ slots (sp - 120) 2 -∗ slots (sp - 88) 4 -∗ osIs os1 -∗
      sinkAt os1 Gr[7]! (acc ++ fdPfx0 left zero width pre zeros body)
        (r - (fdPfx0 left zero width pre zeros body).length) -∗
      fdU sp Gr left zero width dqp pp pre dqb pb body dqn pn -∗ bytesQ sp dq' pm' (qword ra) -∗
      fdK E Φ sp ra dq' pm' Gr os acc r left zero width dqp pp pre zeros dqb pb body dqn pn -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Ht #Hro HF Hs Hra H120 Hbuf Hos Hk HU Hr K
  iapply (fd_fill (E := E) (Φ := Φ) zer16_bytes (pc := 0x408b5a#64) (.inl rfl) hcfg hrip h4 hal hx) $$ Hc Hbuf
  iintro %f1 %⟨hcfg2, hrip2, hgpr2, -⟩ Hbuf
  simp only [BitVec.reduceAdd] at hrip2
  generalize hG : f .GPR = G0 at *
  clear hx
  have hL : (fieldOut left zero width pre zeros body).length =
      (fdPfx0 left zero width pre zeros body).length + zeros + body.length +
        (padIf (left ≠ 0) (fieldFill width pre zeros body) 32).length := by
    simp only [fieldOut, fdPfx0, List.length_append, List.length_replicate]
  xstep Hc
  xstep Hc
  by_cases hz : zeros = 0
  · rw [h13, hz, if_pos (by decide)] at hrip
    ihave Hbuf := bytes_slots 4 _ _ (by simp) $$ Hbuf
    iapply (fd_T (E := E) (Φ := Φ) (Gr := Gr) (os := os) (acc := acc) (r := r) (left := left) (zero := zero)
      (width := width) (pre := pre) (zeros := zeros) (body := body) (dqp := dqp) (pp := pp) (dqb := dqb)
      (pb := pb) (dqn := dqn) (pn := pn) (ra := ra) (dq' := dq') (pm := pm) hpr' hpm hpb hpn hal hn hw hr hs
      hcfg hrip (by rw [hgpr, h4]) (by rw [hgpr, h3]) (by rw [hgpr, h5]))
      $$ Hc Ht Hro HF Hs Hra H120 Hbuf Hos [Hk] HU Hr K
    simp only [fdPfx, hz, List.replicate_zero, List.append_nil]
    iexact Hk
  · have hne : BitVec.ofNat 64 zeros ≠ 0 := by
      intro h; apply hz; have := congrArg BitVec.toNat h; simp at this; omega
    have hne' : (BitVec.ofNat 64 zeros == 0) = false := by simpa using hne
    rw [if_neg (by rw [h13, hne']; decide)] at hrip
    xstep Hc
    xstep Hc
    have hP := padB_all (E := E) (Φ := Φ) (sp := sp) (o := Gr[7]!) (G0 := G0) (c := 48)
      (zeros / 32 + 1) zeros (by omega) (by omega) (by omega)
      os1 (acc ++ fdPfx0 left zero width pre zeros body)
      (r - (fdPfx0 left zero width pre zeros body).length) f1 (by omega) hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h3)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; bv_omega)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h13)
      (by intro j hj; simp at hj; subst hj; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
    iapply hP $$ Hc Ht Hs Hra Hbuf Hos Hk
    iintro %f4 %os4 %⟨hcfg4, hrip4, h44, h43, -, h4S, hs4⟩ Hs Hra Hbuf Hos Hk
    ihave Hbuf := bytes_slots 4 _ _ (by simp) $$ Hbuf
    iapply (fd_T (E := E) (Φ := Φ) (Gr := Gr) (os := os) (acc := acc) (r := r) (left := left) (zero := zero)
      (width := width) (pre := pre) (zeros := zeros) (body := body) (dqp := dqp) (pp := pp) (dqb := dqb)
      (pb := pb) (dqn := dqn) (pn := pn) (ra := ra) (dq' := dq') (pm := pm) hpr' hpm hpb hpn hal hn hw hr
      (hs.trans hs4) hcfg4 hrip4 h44 h43 (by rw [h4S 5 (by simp), h5]))
      $$ Hc Ht Hro HF Hs Hra H120 Hbuf Hos [Hk] HU Hr K
    simp only [fdPfx, List.append_assoc, List.length_append, List.length_replicate, Nat.sub_sub, Nat.add_assoc]
    iexact Hk

theorem fd_bytes16 (a w : BitVec 64) :
    bytesOf 16 ((w ++ a).cast (by decide) : BitVec (8 * 16)) = bytesOf 8 a ++ bytesOf 8 w := by
  simp only [bytesOf, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

theorem fd_w120 {sp : Addr} (a : BitVec 64) :
    ptsN (sp - 120) (.own 1) rwPerm 8 a ∗ word8 (sp - 112) ⊢
      ∃ W : BitVec 128, bytesAt (sp - 120) rwPerm (bytesOf 16 W) := by
  iintro ⟨Ha, %w, Hw⟩
  iexists ((w ++ a).cast (by decide))
  rw [fd_bytes16]
  iapply (bytesQ_append _ _ _).2
  rw [ptsN_eq_bytes, ptsN_eq_bytes, bytesOf_length, show sp - 120 + BitVec.ofNat 64 8 = sp - 112 by bv_omega]
  isplitl [Ha]
  · iexact Ha
  · iexact Hw

set_option maxHeartbeats 4000000 in
/-- `field` from `0x408b25`: emit the prefix, then the zeros, the body and the right padding. -/
theorem fd_M (hpr' : pm'.r = true) (hpm : pm.r = true) (hpp : pp.r = true) (hpb : pb.r = true)
    (hpn : pn.r = true) (hal : sp.toNat % 16 = 8) (hn : pre.length + zeros + body.length < 2 ^ 64)
    (hw : fieldFill width pre zeros body < 2 ^ 64)
    (hr : (fieldOut left zero width pre zeros body).length ≤ r) (hp : Gr[1]! = BitVec.ofNat 64 pre.length)
    {os1 : OS} (hs : SameFds os os1) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x408b25#64)
    (h4 : (f .GPR)[4]! = sp - 136) (h3 : (f .GPR)[3]! = Gr[7]!)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 (fieldFill width pre zeros body))
    (h13 : (f .GPR)[13]! = BitVec.ofNat 64 zeros) :
    ⊢ codeAt 0x408ae0#64 fieldCode -∗ textCode -∗ □ padRo pm -∗ fdFr sp Gr -∗ slots (sp - 256) 14 -∗
      word8 (sp - 144) -∗ ptsN (sp - 120) (.own 1) rwPerm 8 Gr[2]! -∗ word8 (sp - 112) -∗
      slots (sp - 88) 4 -∗ osIs os1 -∗
      sinkAt os1 Gr[7]! (acc ++ padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32)
        (r - (padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32).length) -∗
      fdU sp Gr left zero width dqp pp pre dqb pb body dqn pn -∗ bytesQ sp dq' pm' (qword ra) -∗
      fdK E Φ sp ra dq' pm' Gr os acc r left zero width dqp pp pre zeros dqb pb body dqn pn -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht #Hro HF Hs Hra H120 H112 Hbuf Hos Hk ⟨⟨Hl, Hz, Hwd⟩, Hpre, Hbody, Hnb⟩ Hr K
  ihave ⟨H136, H128, H104, H96, H56, Hp3, Hp5, Hp12, Hp13, Hp14, Hp15⟩ := HF
  rw [ptsN_eq_bytes 8 (sp - 104) _]
  xstep Hc with H104 (v := Gr[1]!)
  all_goals try (rw [h4, show (sp - 136 + 32#64 : BitVec 64) = sp - 104 by bv_omega])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 120) _]
  xstep Hc with H120 (v := Gr[2]!)
  all_goals try (rw [h4, show (sp - 136 + 16#64 : BitVec 64) = sp - 120 by bv_omega])
  all_goals try mside
  xstep Hc
  have k4 : (f .GPR)[4]! = sp - 136 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have k2 : (f .GPR)[2]! = Gr[1]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k6 : (f .GPR)[6]! = Gr[2]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k7 : (f .GPR)[7]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h3
  have k5 : (f .GPR)[5]! = BitVec.ofNat 64 (fieldFill width pre zeros body) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5
  have k3 : (f .GPR)[3]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h3
  have k13 : (f .GPR)[13]! = BitVec.ofNat 64 zeros := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h13
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨%w0, H0⟩ := Hra
  rw [ptsN_eq_bytes 8 (sp - 144) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x408b37#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try rw [k4, show sp - 136 - 8 = sp - 144 by bv_omega]
  all_goals try (subst hra1; mside)
  have q4 : (f .GPR)[4]! = sp - 144 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [k4]; bv_omega
  have q : ∀ j, j ≠ 4 → (f .GPR)[j]! = G1[j]! := by
    intro j hj; rw [hgpr]; simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm hj)]
  have hfl : (fieldOut left zero width pre zeros body).length =
      (padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32).length + pre.length +
        (padIf (left = 0 ∧ zero ≠ 0) (fieldFill width pre zeros body) 48).length + zeros + body.length +
        (padIf (left ≠ 0) (fieldFill width pre zeros body) 32).length := by
    simp only [fieldOut, List.length_append, List.length_replicate]
  ihave H0 : bytesQ (sp - 144) (.own 1) rwPerm (qword ra1) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  iapply (fd_out (bs := pre) (dq := dqp) (p := pp) hcfg hrip q4 (by rw [q 7 (by decide), k7])
    (by rw [q 2 (by decide), k2, hp, BitVec.toNat_ofNat]; omega) hpp (by omega)) $$ Ht Hs H0 Hos Hk [Hpre]
  · rw [q 6 (by decide), k6]; iexact Hpre
  iintro %f' %os' %hx %hs' Hs Hra Hos Hk Hpre
  rw [q 6 (by decide), k6]
  obtain ⟨hcfg', hrip', h4', hcs'⟩ := hx
  clear hcfg hrip
  have hcfg := hcfg'
  have hrip : f' .RIP = 0x408b37#64 := by rw [hrip', hra1]
  clear hgpr hzmm
  generalize hG2 : f' .GPR = G2 at *
  rw [ptsN_eq_bytes 8 (sp - 128) _]
  xstep Hc with H128 (v := Gr[6]!)
  all_goals try (rw [h4', show (sp - 144 + 8 + 8#64 : BitVec 64) = sp - 128 by bv_omega])
  all_goals try mside
  ihave #⟨Hs1, Hz1⟩ := Hro
  xstep Hc with Hz1 (v := leBytes 16 fun j => (List.replicate 16 (48 : Byte)).getD j 0)
  all_goals try (simpa using hdat.load hfit (n := 16) (off := 0) (by simp))
  all_goals try (simpa using hdat.readable hfit hpm (n := 16) (off := 0) (by simp))
  rw [zer16_le] at hzmm
  have hx0 : ((f' .ZMM)[0]!).extractLsb' 0 128 = zer16 := by rw [hzmm]; exact xmm0_lo _ (by decide) _
  clear hzmm
  generalize hZ1 : f' .ZMM = Z1 at *
  rw [ptsN_eq_bytes 4 Gr[6]! _]
  xstep Hc with Hl (v := left)
  · simpa using (huser 0 (by simp [bytesOf])).canonical
  · exact hdat.loadW hfit
  · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])
  have hax : gpr32 f' 1 = left := by simp [gpr32, hgpr]
  have g2 : ∀ j, j ≠ 0 → j ≠ 1 → (f' .GPR)[j]! = G2[j]! := by
    intro j hj hj1; rw [hgpr]
    simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm hj), vector_set!_getElem!_ne _ _ _ _ (Ne.symm hj1)]
  clear hgpr
  generalize hG3 : f' .GPR = G3 at *
  xstep Hc
  xstep Hc
  rw [hax] at hrip
  have e4 : G3[4]! = sp - 136 := by rw [g2 4 (by decide) (by decide), h4']; bv_omega
  have e3 : G3[3]! = Gr[7]! := by
    rw [g2 3 (by decide) (by decide), hcs' 3 (by decide), q 3 (by decide), k3]
  have e5 : G3[5]! = BitVec.ofNat 64 (fieldFill width pre zeros body) := by
    rw [g2 5 (by decide) (by decide), hcs' 5 (by decide), q 5 (by decide), k5]
  have e13 : G3[13]! = BitVec.ofNat 64 zeros := by
    rw [g2 13 (by decide) (by decide), hcs' 13 (by decide), q 13 (by decide), k13]
  ihave H104 := ptsN_of_bytes $$ H104
  ihave Hl := ptsN_of_bytes $$ Hl
  ihave H120 := ptsN_of_bytes $$ H120
  by_cases hl0 : left = 0
  · have hb : (left == 0) = true := by simp [hl0]
    rw [if_neg (by rw [hb]; decide)] at hrip
    xstep Hc with H128 (v := Gr[6]!)
    all_goals try (rw [e4, show (sp - 136 + 8#64 : BitVec 64) = sp - 128 by bv_omega])
    all_goals try mside
    rw [ptsN_eq_bytes 4 (Gr[6]! + 4) _]
    xstep Hc with Hz (v := zero)
    · simpa using (huser 0 (by simp [bytesOf])).canonical
    · exact hdat.loadW hfit
    · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])
    have hax2 : gpr32 f' 2 = zero := by simp [gpr32, hgpr]
    xstep Hc
    xstep Hc
    rw [hax2] at hrip
    ihave Hz := ptsN_of_bytes $$ Hz
    ihave H128 := ptsN_of_bytes $$ H128
    by_cases hz0 : zero = 0
    · have hb2 : (zero == 0) = true := by simp [hz0]
      rw [if_neg (by rw [hb2]; decide)] at hrip
      have hB : padIf (left = 0 ∧ zero ≠ 0) (fieldFill width pre zeros body) 48 = [] := by
        unfold padIf; exact if_neg (fun h => h.2 hz0)
      ihave H120 := slots_of_ptsN $$ H120
      ihave H112 := slots_of_word $$ H112
      ihave H120 := slots_cat (b := sp - 112) 1 1 (by bv_omega) $$ H120 H112
      iapply (fd_B (E := E) (Φ := Φ) (Gr := Gr) (os := os) (acc := acc) (r := r) (left := left) (zero := zero)
        (width := width) (pre := pre) (zeros := zeros) (body := body) (dqp := dqp) (pp := pp) (dqb := dqb)
        (pb := pb) (dqn := dqn) (pn := pn) (ra := ra) (dq' := dq') (pm := pm) hpr' hpm hpb hpn hal hn hw hr
        (hs.trans hs') hcfg hrip (by rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne]); exact e4)
        (by rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne]); exact e3)
        (by rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne]); exact e5)
        (by rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne]); exact e13)
        (by rw [hzmm]; exact hx0))
        $$ Hc Ht Hro [H136 H128 H104 H96 H56 Hp3 Hp5 Hp12 Hp13 Hp14 Hp15] Hs Hra H120 Hbuf Hos [Hk]
        [Hl Hz Hwd Hpre Hbody Hnb] Hr K
      · unfold fdFr; iframe
      · simp only [fdPfx0, hB, List.append_nil, List.append_assoc, List.length_append, Nat.sub_sub,
          List.length_replicate, Nat.add_assoc]
        iexact Hk
      · unfold fdU specAt; iframe
    · have hb2 : (zero == 0) = false := by simpa using hz0
      rw [if_pos (by rw [hb2]; decide)] at hrip
      have hB : padIf (left = 0 ∧ zero ≠ 0) (fieldFill width pre zeros body) 48 =
          List.replicate (fieldFill width pre zeros body) 48 := by
        unfold padIf; exact if_pos ⟨hl0, hz0⟩
      have hBl := congrArg List.length hB
      simp only [List.length_replicate] at hBl
      iapply (fd_fill (E := E) (Φ := Φ) zer16_bytes (pc := 0x408c67#64) (.inr (.inr (.inr rfl))) hcfg hrip
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact e4) hal
        (by rw [hzmm]; exact hx0)) $$ Hc Hbuf
      iintro %f2 %⟨hcfg2, hrip2, hgpr2, hzmm2⟩ Hbuf
      simp only [BitVec.reduceAdd] at hrip2
      have e4' : (f2 .GPR)[4]! = sp - 136 := by
        rw [hgpr2, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact e4
      have e3' : (f2 .GPR)[3]! = Gr[7]! := by
        rw [hgpr2, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact e3
      have e5' : (f2 .GPR)[5]! = BitVec.ofNat 64 (fieldFill width pre zeros body) := by
        rw [hgpr2, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact e5
      have e13' : (f2 .GPR)[13]! = BitVec.ofNat 64 zeros := by
        rw [hgpr2, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact e13
      have hx2 : ((f2 .ZMM)[0]!).extractLsb' 0 128 = zer16 := by rw [hzmm2, hzmm]; exact hx0
      clear hgpr2 hzmm2 hgpr hzmm e4 e3 e5 e13 hx0
      generalize hG4 : f2 .GPR = G4 at *
      generalize hZ2 : f2 .ZMM = Z2 at *
      xstep Hc
      xstep Hc
      by_cases hf : fieldFill width pre zeros body = 0
      · rw [e5', hf, if_pos (by decide)] at hrip
        have e4 := e4'
        have e3 := e3'
        have e5 := e5'
        have e13 := e13'
        have hx0 := hx2
        have hB : padIf (left = 0 ∧ zero ≠ 0) (fieldFill width pre zeros body) 48 = [] := by rw [hB, hf]; rfl
        ihave Hbuf := bytes_slots 4 _ _ (by simp) $$ Hbuf
        ihave H120 := slots_of_ptsN $$ H120
        ihave H112 := slots_of_word $$ H112
        ihave H120 := slots_cat (b := sp - 112) 1 1 (by bv_omega) $$ H120 H112
        iapply (fd_B (E := E) (Φ := Φ) (Gr := Gr) (os := os) (acc := acc) (r := r) (left := left) (zero := zero)
          (width := width) (pre := pre) (zeros := zeros) (body := body) (dqp := dqp) (pp := pp) (dqb := dqb)
          (pb := pb) (dqn := dqn) (pn := pn) (ra := ra) (dq' := dq') (pm := pm) hpr' hpm hpb hpn hal hn hw hr
          (hs.trans hs') hcfg hrip (by rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne]); exact e4)
          (by rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne]); exact e3)
          (by rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne]); exact e5)
          (by rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne]); exact e13)
          (by rw [hzmm]; exact hx0))
          $$ Hc Ht Hro [H136 H128 H104 H96 H56 Hp3 Hp5 Hp12 Hp13 Hp14 Hp15] Hs Hra H120 Hbuf Hos [Hk]
          [Hl Hz Hwd Hpre Hbody Hnb] Hr K
        · unfold fdFr; iframe
        · simp only [fdPfx0, hB, List.append_nil, List.append_assoc, List.length_append, Nat.sub_sub,
            List.length_replicate, Nat.add_assoc]
          iexact Hk
        · unfold fdU specAt; iframe
      · have hne : BitVec.ofNat 64 (fieldFill width pre zeros body) ≠ 0 := by
          intro h; apply hf; have := congrArg BitVec.toNat h; simp at this; omega
        have hne' : (BitVec.ofNat 64 (fieldFill width pre zeros body) == 0) = false := by simpa using hne
        rw [if_neg (by rw [e5', hne']; decide)] at hrip
        xstep Hc
        xstep Hc
        xstep Hc
        ihave ⟨%W, H120⟩ := fd_w120 (sp := sp) Gr[2]! $$ [H120 H112]
        · iframe
        have hP := padC_all (E := E) (Φ := Φ) (sp := sp) (o := Gr[7]!) (G0 := G4) (V := zer16) (c := 48)
          (fieldFill width pre zeros body / 32 + 1) (fieldFill width pre zeros body) (by omega) (by omega) hw
          os' (acc ++ padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32 ++ pre)
          (r - (padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32).length - pre.length) W f2 hal
          (by omega) hcfg hrip
          (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact e4')
          (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact e3')
          (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
              rw [e4']; bv_omega)
          (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
              exact e5')
          (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> rw [hgpr] <;>
                simp (disch := decide) only [vector_set!_getElem!_ne])
          (by rw [hzmm]; exact hx2)
        iapply hP $$ Hc Ht Hs Hra Hbuf H120 Hos Hk
        iintro %f4 %os4 %W' %⟨hcfg4, hrip4, h44, h43, -, h4S, hx4, hs4⟩ Hs Hra Hbuf H120 Hos Hk
        ihave Hbuf := bytes_slots 4 _ _ (by simp) $$ Hbuf
        ihave H120 := bytes_slots 2 _ _ (by simp) $$ H120
        iapply (fd_B (E := E) (Φ := Φ) (Gr := Gr) (os := os) (acc := acc) (r := r) (left := left)
          (zero := zero) (width := width) (pre := pre) (zeros := zeros) (body := body) (dqp := dqp) (pp := pp)
          (dqb := dqb) (pb := pb) (dqn := dqn) (pn := pn) (ra := ra) (dq' := dq') (pm := pm) hpr' hpm hpb hpn
          hal hn hw hr ((hs.trans hs').trans hs4) hcfg4 hrip4 h44 h43 (by rw [h4S 5 (by simp), e5'])
          (by rw [h4S 13 (by simp), e13']) hx4)
          $$ Hc Ht Hro [H136 H128 H104 H96 H56 Hp3 Hp5 Hp12 Hp13 Hp14 Hp15] Hs Hra H120 Hbuf Hos [Hk]
          [Hl Hz Hwd Hpre Hbody Hnb] Hr K
        · unfold fdFr; iframe
        · simp only [fdPfx0, hB, List.append_nil, List.append_assoc, List.length_append, Nat.sub_sub,
            List.length_replicate, Nat.add_assoc]
          iexact Hk
        · unfold fdU specAt; iframe
  · have hb : (left == 0) = false := by simpa using hl0
    rw [if_pos (by rw [hb]; decide)] at hrip
    have hB : padIf (left = 0 ∧ zero ≠ 0) (fieldFill width pre zeros body) 48 = [] := by
      unfold padIf; exact if_neg (fun h => hl0 h.1)
    ihave H128 := ptsN_of_bytes $$ H128
    ihave H120 := slots_of_ptsN $$ H120
    ihave H112 := slots_of_word $$ H112
    ihave H120 := slots_cat (b := sp - 112) 1 1 (by bv_omega) $$ H120 H112
    iapply (fd_B (E := E) (Φ := Φ) (Gr := Gr) (os := os) (acc := acc) (r := r) (left := left) (zero := zero)
      (width := width) (pre := pre) (zeros := zeros) (body := body) (dqp := dqp) (pp := pp) (dqb := dqb)
      (pb := pb) (dqn := dqn) (pn := pn) (ra := ra) (dq' := dq') (pm := pm) hpr' hpm hpb hpn hal hn hw hr
      (hs.trans hs') hcfg hrip (by rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne]); exact e4)
      (by rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne]); exact e3)
      (by rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne]); exact e5)
      (by rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne]); exact e13)
      (by rw [hzmm]; exact hx0))
      $$ Hc Ht Hro [H136 H128 H104 H96 H56 Hp3 Hp5 Hp12 Hp13 Hp14 Hp15] Hs Hra H120 Hbuf Hos [Hk]
      [Hl Hz Hwd Hpre Hbody Hnb] Hr K
    · unfold fdFr; iframe
    · simp only [fdPfx0, hB, List.append_nil, List.append_assoc, List.length_append, Nat.sub_sub,
        Nat.add_assoc]
      iexact Hk
    · unfold fdU specAt; iframe

end fdm


theorem fd_open {sp : Addr} :
    slots (sp - 256) 32 ⊢ slots (sp - 256) 14 ∗ word8 (sp - 144) ∗ word8 (sp - 136) ∗ word8 (sp - 128) ∗
      word8 (sp - 120) ∗ word8 (sp - 112) ∗ word8 (sp - 104) ∗ word8 (sp - 96) ∗ slots (sp - 88) 4 ∗
      word8 (sp - 56) ∗ word8 (sp - 48) ∗ word8 (sp - 40) ∗ word8 (sp - 32) ∗ word8 (sp - 24) ∗
      word8 (sp - 16) ∗ word8 (sp - 8) := by
  iintro Hs
  ihave ⟨Hs, H8, -⟩ := slots_pick (b := sp - 8) 31 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H16, -⟩ := slots_pick (b := sp - 16) 30 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H24, -⟩ := slots_pick (b := sp - 24) 29 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H32, -⟩ := slots_pick (b := sp - 32) 28 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H40, -⟩ := slots_pick (b := sp - 40) 27 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H48, -⟩ := slots_pick (b := sp - 48) 26 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H56, -⟩ := slots_pick (b := sp - 56) 25 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, Hbuf⟩ := (slots_split (a := sp - 256) (b := sp - 88) 21 4 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, H96, -⟩ := slots_pick (b := sp - 96) 20 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H104, -⟩ := slots_pick (b := sp - 104) 19 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H112, -⟩ := slots_pick (b := sp - 112) 18 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H120, -⟩ := slots_pick (b := sp - 120) 17 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H128, -⟩ := slots_pick (b := sp - 128) 16 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H136, -⟩ := slots_pick (b := sp - 136) 15 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H144, -⟩ := slots_pick (b := sp - 144) 14 0 rfl (by bv_omega) rfl $$ Hs
  iframe

theorem padIf_zero {p : Prop} [Decidable p] {c : Byte} : padIf p 0 c = [] := by
  unfold padIf; split <;> rfl

theorem fd_join0 (l z : BitVec 32) :
    ((((z ++ l).cast (by decide) : BitVec 64) == 0) = true) ↔ (l = 0 ∧ z = 0) := by
  simp only [beq_iff_eq]
  constructor
  · intro h; constructor <;> bv_decide
  · rintro ⟨rfl, rfl⟩; rfl

set_option maxHeartbeats 8000000 in
spec_holds field_spec := by
  replace hrip : f .RIP = 0x408ae0#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #Ht #Hro Hs Hos Hk ⟨Hl, Hz, Hwd⟩ Hpre Hbody Hnb Hr K
  ihave #Hc := field_code $$ Ht
  ihave ⟨Hs, H144, H136, H128, H120, H112, H104, H96, Hbuf, H56, Hp3, Hp5, Hp12, Hp13, Hp14, Hp15⟩ :=
    fd_open $$ Hs
  ihave ⟨%w, Hp15⟩ := Hp15
  rw [ptsN_eq_bytes 8 (sp - 8) w]
  xstep Hc with Hp15 writes (bytesOf 8 Gr[15]!)
  all_goals try rw [hsp]
  all_goals try mside
  ihave ⟨%w, Hp14⟩ := Hp14
  rw [ptsN_eq_bytes 8 (sp - 16) w]
  xstep Hc with Hp14 writes (bytesOf 8 Gr[14]!)
  all_goals try rw [hsp, show sp - 8 - 8 = sp - 16 by bv_omega]
  all_goals try mside
  ihave ⟨%w, Hp13⟩ := Hp13
  rw [ptsN_eq_bytes 8 (sp - 24) w]
  xstep Hc with Hp13 writes (bytesOf 8 Gr[13]!)
  all_goals try rw [hsp, show sp - 8 - 8 - 8 = sp - 24 by bv_omega]
  all_goals try mside
  xstep Hc
  ihave ⟨%w, Hp12⟩ := Hp12
  rw [ptsN_eq_bytes 8 (sp - 32) w]
  xstep Hc with Hp12 writes (bytesOf 8 Gr[12]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  all_goals try rw [hsp, show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega]
  all_goals try mside
  ihave ⟨%w, Hp5⟩ := Hp5
  rw [ptsN_eq_bytes 8 (sp - 40) w]
  xstep Hc with Hp5 writes (bytesOf 8 Gr[5]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  all_goals try rw [hsp, show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega]
  all_goals try mside
  ihave ⟨%w, Hp3⟩ := Hp3
  rw [ptsN_eq_bytes 8 (sp - 48) w]
  xstep Hc with Hp3 writes (bytesOf 8 Gr[3]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  all_goals try rw [hsp, show sp - 8 - 8 - 8 - 8 - 8 - 8 = sp - 48 by bv_omega]
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (Gr[6]! + 8) width]
  xstep Hc with Hwd (v := width)
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp + 8) _]
  xstep Hc with Hnb (v := BitVec.ofNat 64 body.length)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  all_goals try rw [hsp, show sp - 8 - 8 - 8 - 8 - 8 - 8 - 88#64 + 144#64 = sp + 8 by bv_omega]
  all_goals try mside
  · simpa using hdat.readable hfit hpn (n := 8) (off := 0) (by simp)
  ihave ⟨%w, H128⟩ := H128
  rw [ptsN_eq_bytes 8 (sp - 128) w]
  xstep Hc with H128 writes (bytesOf 8 Gr[6]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  all_goals try rw [hsp, show sp - 8 - 8 - 8 - 8 - 8 - 8 - 88#64 + 8#64 = sp - 128 by bv_omega]
  all_goals try mside
  ihave ⟨%w, H120⟩ := H120
  rw [ptsN_eq_bytes 8 (sp - 120) w]
  xstep Hc with H120 writes (bytesOf 8 Gr[2]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  all_goals try rw [hsp, show sp - 8 - 8 - 8 - 8 - 8 - 8 - 88#64 + 16#64 = sp - 120 by bv_omega]
  all_goals try mside
  xstep Hc
  ihave ⟨%w, H104⟩ := H104
  rw [ptsN_eq_bytes 8 (sp - 104) w]
  xstep Hc with H104 writes (bytesOf 8 Gr[1]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  all_goals try rw [hsp, show sp - 8 - 8 - 8 - 8 - 8 - 8 - 88#64 + 32#64 = sp - 104 by bv_omega]
  all_goals try mside
  xstep Hc
  ihave ⟨%w, H96⟩ := H96
  rw [ptsN_eq_bytes 8 (sp - 96) w]
  xstep Hc with H96 writes (bytesOf 8 Gr[9]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  all_goals try rw [hsp, show sp - 8 - 8 - 8 - 8 - 8 - 8 - 88#64 + 40#64 = sp - 96 by bv_omega]
  all_goals try mside
  xstep Hc
  xstep Hc
  have hrax : BitVec.ofNat 64 body.length + Gr[8]! + Gr[1]! = BitVec.ofNat 64 (pre.length + zeros + body.length) := by
    rw [hz, hp]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hrax] at hrip hgpr
  have k4 : (f .GPR)[4]! = sp - 136 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [hsp]; bv_omega
  have k3 : (f .GPR)[3]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k13 : (f .GPR)[13]! = BitVec.ofNat 64 zeros := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact hz
  have k5 : (f .GPR)[5]! = width := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k0 : (f .GPR)[0]! = BitVec.ofNat 64 (pre.length + zeros + body.length) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  ihave H128 := ptsN_of_bytes $$ H128
  ihave H104 := ptsN_of_bytes $$ H104
  ihave H96 := ptsN_of_bytes $$ H96
  ihave H120 := ptsN_of_bytes $$ H120
  ihave Hp3 := ptsN_of_bytes $$ Hp3
  ihave Hp5 := ptsN_of_bytes $$ Hp5
  ihave Hp12 := ptsN_of_bytes $$ Hp12
  ihave Hp13 := ptsN_of_bytes $$ Hp13
  ihave Hp14 := ptsN_of_bytes $$ Hp14
  ihave Hp15 := ptsN_of_bytes $$ Hp15
  ihave Hwd := ptsN_of_bytes $$ Hwd
  rw [← ptsN_eq_bytes]
  have hw : fieldFill width pre zeros body < 2 ^ 64 := by unfold fieldFill; have := width.isLt; omega
  by_cases hlt : pre.length + zeros + body.length < width.toNat
  · have hc : (BitVec.ofNat 64 (pre.length + zeros + body.length)).usubOverflow width = true := by
      simp only [BitVec.usubOverflow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; simpa using hlt
    rw [hc, if_pos (by decide)] at hrip
    have hfill : width - BitVec.ofNat 64 (pre.length + zeros + body.length) =
        BitVec.ofNat 64 (fieldFill width pre zeros body) := by
      unfold fieldFill; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; omega
    xstep Hc
    rw [ptsN_eq_bytes 8 (sp - 128) _]
    xstep Hc with H128 (v := Gr[6]!)
    all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals try rw [hsp, show sp - 8 - 8 - 8 - 8 - 8 - 8 - 88#64 + 8#64 = sp - 128 by bv_omega]
    all_goals try mside
    ihave Hlz := (spec_join Gr[6]! left zero).1 $$ [Hl Hz]
    · isplitl [Hl]; iexact Hl; iexact Hz
    rw [ptsN_eq_bytes 8 Gr[6]! _]
    xstep Hc with Hlz (v := ((zero ++ left).cast (by decide) : BitVec 64))
    all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals try mside
    xstep Hc
    ihave H128 := ptsN_of_bytes $$ H128
    have hL := fieldOut_len' left zero width pre zeros body
    by_cases hb : left = 0 ∧ zero = 0
    · have hj : (((zero ++ left).cast (by decide) : BitVec 64) == 0) = true := (fd_join0 left zero).2 hb
      rw [hj, if_neg (by decide)] at hrip
      ihave #⟨Hs1, Hz1⟩ := Hro
      xstep Hc with Hs1 (v := leBytes 16 fun j => (List.replicate 16 (32 : Byte)).getD j 0)
      all_goals try (simpa using hdat.load hfit (n := 16) (off := 0) (by simp))
      all_goals try (simpa using hdat.readable hfit hpm (n := 16) (off := 0) (by simp))
      rw [spc16_le] at hzmm
      xstep Hc
      xstep Hc
      have hx : ((f .ZMM)[0]!).extractLsb' 0 128 = spc16 := by rw [hzmm]; exact xmm0_lo _ (by decide) _
      clear hzmm
      iapply (fd_fill (E := E) (Φ := Φ) spc16_bytes (pc := 0x408be2#64) (.inr (.inl rfl)) hcfg hrip
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [hsp]; bv_omega) hal hx) $$ Hc Hbuf
      iintro %f2 %⟨hcfg2, hrip2, hgpr2, -⟩ Hbuf
      rw [hgpr] at hgpr2
      simp only [BitVec.reduceAdd] at hrip2
      clear hx
      xstep Hc
      have hP := padA_all (E := E) (Φ := Φ) (sp := sp) (o := Gr[7]!) (G0 := f2 .GPR) (c := 32)
        (fieldFill width pre zeros body / 32 + 1) (fieldFill width pre zeros body)
        (by unfold fieldFill; omega) (by omega) hw os acc r f2 (by omega) hcfg hrip
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [hsp]; bv_omega)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [hsp]; bv_omega)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact hfill)
        (by intro j _; rfl)
      iapply hP $$ Hc Ht Hs H144 Hbuf Hos Hk
      iintro %f4 %os4 %⟨hcfg4, hrip4, h44, h43, -, hS4, hs4⟩ Hs H144 Hbuf Hos Hk
      ihave Hbuf := bytes_slots 4 _ _ (by simp) $$ Hbuf
      ihave Hlz := ptsN_of_bytes $$ Hlz
      ihave ⟨Hl, Hz⟩ := (spec_join Gr[6]! left zero).2 $$ Hlz
      iapply (fd_M (E := E) (Φ := Φ) (Gr := Gr) (os := os) (acc := acc) (r := r) (left := left) (zero := zero)
        (width := width) (pre := pre) (zeros := zeros) (body := body) (dqp := dqp) (pp := pp) (dqb := dqb)
        (pb := pb) (dqn := dqn) (pn := pn) (ra := ra) (dq' := dq') (pm := pm) hpr' hpm hpp hpb hpn hal hn
        hw hr hp hs4 hcfg4 hrip4 h44 h43
        (by rw [hS4 5 (by simp), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact hfill)
        (by rw [hS4 13 (by simp), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact hz))
        $$ Hc Ht Hro [H136 H128 H104 H96 H56 Hp3 Hp5 Hp12 Hp13 Hp14 Hp15] Hs H144 H120 H112 Hbuf Hos [Hk]
          [Hl Hz Hwd Hpre Hbody Hnb] Hr K
      · unfold fdFr; iframe
      · have hP : padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32 =
            List.replicate (fieldFill width pre zeros body) 32 := by
          unfold padIf; exact if_pos hb
        rw [hP, List.length_replicate]; iexact Hk
      · unfold fdU specAt; iframe
    · have hj : (((zero ++ left).cast (by decide) : BitVec 64) == 0) = false := by
        rw [← Bool.not_eq_true, fd_join0]; exact hb
      rw [hj, if_pos (by decide)] at hrip
      ihave Hlz := ptsN_of_bytes $$ Hlz
      ihave ⟨Hl, Hz⟩ := (spec_join Gr[6]! left zero).2 $$ Hlz
      iapply (fd_M (E := E) (Φ := Φ) (Gr := Gr) (os := os) (acc := acc) (r := r) (left := left) (zero := zero)
        (width := width) (pre := pre) (zeros := zeros) (body := body) (dqp := dqp) (pp := pp) (dqb := dqb)
        (pb := pb) (dqn := dqn) (pn := pn) (ra := ra) (dq' := dq') (pm := pm) hpr' hpm hpp hpb hpn hal hn
        hw hr hp (SameFds.refl os) hcfg hrip
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [hsp]; bv_omega)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact hfill)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact hz))
        $$ Hc Ht Hro [H136 H128 H104 H96 H56 Hp3 Hp5 Hp12 Hp13 Hp14 Hp15] Hs H144 H120 H112 Hbuf Hos [Hk]
          [Hl Hz Hwd Hpre Hbody Hnb] Hr K
      · unfold fdFr; iframe
      · have hP : padIf (left = 0 ∧ zero = 0) (fieldFill width pre zeros body) 32 = [] := by
          unfold padIf; exact if_neg hb
        rw [hP, List.append_nil, List.length_nil, Nat.sub_zero]; iexact Hk
      · unfold fdU specAt; iframe
  · have hc : (BitVec.ofNat 64 (pre.length + zeros + body.length)).usubOverflow width = false := by
      simp only [BitVec.usubOverflow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; simpa using hlt
    rw [hc, if_neg (by decide)] at hrip
    have hf0 : fieldFill width pre zeros body = 0 := by unfold fieldFill; omega
    xstep Hc
    iapply (fd_M (E := E) (Φ := Φ) (Gr := Gr) (os := os) (acc := acc) (r := r) (left := left) (zero := zero)
      (width := width) (pre := pre) (zeros := zeros) (body := body) (dqp := dqp) (pp := pp) (dqb := dqb)
      (pb := pb) (dqn := dqn) (pn := pn) (ra := ra) (dq' := dq') (pm := pm) hpr' hpm hpp hpb hpn hal hn
      hw hr hp (SameFds.refl os) hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [hsp]; bv_omega)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by rw [hgpr, hf0]; simp (disch := decide) only [vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact hz))
      $$ Hc Ht Hro [H136 H128 H104 H96 H56 Hp3 Hp5 Hp12 Hp13 Hp14 Hp15] Hs H144 H120 H112 Hbuf Hos [Hk]
        [Hl Hz Hwd Hpre Hbody Hnb] Hr K
    · unfold fdFr; iframe
    · rw [hf0, padIf_zero, List.append_nil, List.length_nil, Nat.sub_zero]; iexact Hk
    · unfold fdU specAt; iframe

end SafeJIT.X86.Sep
