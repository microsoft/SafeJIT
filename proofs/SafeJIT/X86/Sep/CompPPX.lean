/-
`primary_postfix` (`0x402620`): the postfix loop head `0x402680` (by Löb induction: the loop
invariant `ppH`), the prologue, and the specification `pp_spec`.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.CompPPQ
import SafeJIT.X86.Sep.CompPPS
import SafeJIT.X86.Sep.CompPPW

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xmalloc_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.memcpy_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.global_index_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.strncmp_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.accept_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.emit_const_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.mk_number_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.str_value_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.object_literal_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_em.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.load_lv_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.prop_name_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- The loop head `0x402680`: a postfix `(`, `[` or `.` after an lvalue or a name, else return
the lvalue. -/
theorem ppx_head (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) :
    ⊢ codeAt 0x402620#64 ppCode -∗ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ ppH E Φ ra dq' pm' fa src bs s e0 opn ls n G0 := by
  iintro #Hc #HPI #HC #HΦ #Hsrc
  iloeb as IH
  iintro %f %e %kd %i %⟨hcfg, hrip, h3, h4, h5, h12, hok, hlv⟩ #Hpn HF Lo HW HGl HV HPs HN
  generalize hG : f .GPR = Gr at *
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩ := cTkX_eq.1 $$ HT
  ihave ⟨%hb1, K1, P1, X1, N1, L1, M1, St1, Q1, P12, #D1⟩ := tokAtX_eq.1 $$ T1
  rw [ptsN_eq_bytes 4 (G0[7]! + 32#64)]
  xstep Hc with K1 (v := t1.kind)
  all_goals try rw [h3]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  ihave K1 := ptsN_of_bytes $$ K1
  ihave T1 := tkX_close hb1 $$ K1 P1 X1 N1 L1 M1 St1 Q1 P12 D1
  ihave #HP := ppP_mk (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm) (fa := fa)
    (fn := fn) (src := src) (bs := bs) (s := s) (e0 := e0) (opn := opn) (ls := ls) (n := n)
    (G0 := G0) $$ Hc HPI HC HΦ Hsrc IH
  have c3 : (f .GPR)[3]! = G0[7]! := by pprr h3
  have c4 : (f .GPR)[4]! = G0[4]! - 120 := by pprr h4
  have c5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i := by pprr h5
  have c12 : (f .GPR)[12]!.setWidth 32 = kd := by pprr h12
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  xstep Hc
  xstep Hc
  split at hrip
  · -- a punctuator or an operator
    have q48 : G0[7]! + 32#64 + 16#64 = G0[7]! + 48#64 := by bv_omega
    ihave ⟨%hb1, K1, P1, X1, N1, L1, M1, St1, Q1, P12, #D1⟩ := tokAtX_eq.1 $$ T1
    rw [q48, ptsN_eq_bytes 4 (G0[7]! + 48#64)]
    xstep Hc with N1 (v := BitVec.ofNat 32 t1.len)
    all_goals try (rw [c3])
    all_goals try (exact (user_canonical0 (by simp) huser))
    all_goals try (exact hdat.load4 hfit)
    all_goals try (exact hdat.readable4 hfit rfl)
    ihave N1 := ptsN_of_bytes $$ N1
    rw [← q48]
    ihave T1 := tkX_close hb1 $$ K1 P1 X1 N1 L1 M1 St1 Q1 P12 D1
    xstep Hc
    split at hrip
    · ihave HT := cTkX_intro $$ HL T1 T2
      ihave HPs : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
      · unfold pStX; iframe
      iapply (pp_exit hpr' hal hn hsl hok hlv hcfg hrip (by ppk c4) (by ppk c5) (by ppk c12))
        $$ Hc Hpn HF Lo HW HGl HV HPs HN
    have d3 : (f .GPR)[3]! = G0[7]! := by ppk c3
    have q40 : G0[7]! + 32#64 + 8#64 = G0[7]! + 40#64 := by bv_omega
    ihave ⟨%hb1, K1, P1, X1, N1, L1, M1, St1, Q1, P12, #D1⟩ := tokAtX_eq.1 $$ T1
    rw [q40, ptsN_eq_bytes 8 (G0[7]! + 40#64)]
    xstep Hc with X1 (v := src + BitVec.ofNat 64 t1.off)
    all_goals try (rw [d3])
    all_goals try (rw [c3])
    all_goals try (pside)
    all_goals try (exact (user_canonical0 (by simp) huser))
    all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp))
    ihave X1 := ptsN_of_bytes $$ X1
    rw [← q40]
    ihave Hs := lx_cstr $$ Hsrc
    xstep Hc with Hs (v := (bs ++ [0]).getD t1.off 0)
    all_goals try exact (huser t1.off (by simp; omega)).canonical
    all_goals try exact hdat.load1 (by simp; omega)
    all_goals try exact hdat.readable hfit rfl (by simp; omega)
    ihave T1 := tkX_close hb1 $$ K1 P1 X1 N1 L1 M1 St1 Q1 P12 D1
    ihave HT := cTkX_intro $$ HL T1 T2
    ihave HPs : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
    · unfold pStX; iframe
    have e3 : (f .GPR)[3]! = G0[7]! := by ppk c3
    have e4 : (f .GPR)[4]! = G0[4]! - 120 := by ppk c4
    have e5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i := by ppk c5
    have e12 : (f .GPR)[12]!.setWidth 32 = kd := by ppk c12
    clear hgpr
    generalize hG2 : f .GPR = G2 at *
    xstep Hc
    xstep Hc
    split at hrip
    · iapply (ppw_call hal hn hsl hbs hsrc hok hlv hcfg hrip (by ppk e3) (by ppk e4) (by ppk e5)
        (by ppk e12)) $$ HP Hpn HF Lo HW HGl HV HPs HN
    xstep Hc
    xstep Hc
    split at hrip
    · iapply (pps_brk hal hn hsl hbs hsrc hok hlv hcfg hrip (by ppk e3) (by ppk e4) (by ppk e5)
        (by ppk e12)) $$ HP Hpn HF Lo HW HGl HV HPs HN
    xstep Hc
    xstep Hc
    split at hrip
    · iapply (pp_exit hpr' hal hn hsl hok hlv hcfg hrip (by ppk e4) (by ppk e5) (by ppk e12))
        $$ Hc Hpn HF Lo HW HGl HV HPs HN
    · iapply (ppq_dot hal hn hsl hbs hsrc hok hlv hcfg hrip (by ppk e3) (by ppk e4) (by ppk e5)
        (by ppk e12)) $$ HP Hpn HF Lo HW HGl HV HPs HN
  · ihave HT := cTkX_intro $$ HL T1 T2
    ihave HPs : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
    · unfold pStX; iframe
    iapply (pp_exit hpr' hal hn hsl hok hlv hcfg hrip (by ppk c4) (by ppk c5) (by ppk c12))
      $$ Hc Hpn HF Lo HW HGl HV HPs HN


set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
spec_holds pp_spec := by
  replace hrip : f .RIP = 0x402620#64 := hrip
  generalize hG : f .GPR = G0 at *
  iintro #HPI #HC #HΦ #Hsrc Hs HW HGl HV HP HN Hra K
  ihave #HR := cCtx_rt $$ HC
  unfold rtCtx
  icases HR with ⟨%hpm, #Ht, #Hro, -⟩
  ihave #Hc := pp_code $$ Ht
  have hp1 := ppS_le n
  have hp0 := ppS_ge n
  ihave Hs := (show slots (G0[4]! - BitVec.ofNat 64 (8 * (ppS n - 16))) (ppS n - 16) ⊢
      slots (G0[4]! - BitVec.ofNat 64 (8 * (ppS n - 16))) (ppS n - 31 + 9 + 1 + 1 + 1 + 1 + 1 + 1) by
    rw [show ppS n - 31 + 9 + 1 + 1 + 1 + 1 + 1 + 1 = ppS n - 16 by omega]; try exact .rfl) $$ Hs
  ihave ⟨Hs, H15⟩ := (slots_split (b := G0[4]! - 8) (ppS n - 31 + 9 + 1 + 1 + 1 + 1 + 1) 1
    (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, H14⟩ := (slots_split (b := G0[4]! - 16) (ppS n - 31 + 9 + 1 + 1 + 1 + 1) 1
    (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, H13⟩ := (slots_split (b := G0[4]! - 24) (ppS n - 31 + 9 + 1 + 1 + 1) 1
    (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, H12⟩ := (slots_split (b := G0[4]! - 32) (ppS n - 31 + 9 + 1 + 1) 1
    (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, H5⟩ := (slots_split (b := G0[4]! - 40) (ppS n - 31 + 9 + 1) 1 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, H3⟩ := (slots_split (b := G0[4]! - 48) (ppS n - 31 + 9) 1 (by bv_omega)).1 $$ Hs
  ihave ⟨Lo, Hsl⟩ := (slots_split (b := G0[4]! - 120) (ppS n - 31) 9 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w15, H15⟩, -⟩ := slots_succ.1 $$ H15
  ihave ⟨⟨%w14, H14⟩, -⟩ := slots_succ.1 $$ H14
  ihave ⟨⟨%w13, H13⟩, -⟩ := slots_succ.1 $$ H13
  ihave ⟨⟨%w12, H12⟩, -⟩ := slots_succ.1 $$ H12
  ihave ⟨⟨%w5, H5⟩, -⟩ := slots_succ.1 $$ H5
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ H3
  rw [ptsN_eq_bytes 8 (G0[4]! - 8) w15, ptsN_eq_bytes 8 (G0[4]! - 16) w14,
    ptsN_eq_bytes 8 (G0[4]! - 24) w13, ptsN_eq_bytes 8 (G0[4]! - 32) w12,
    ptsN_eq_bytes 8 (G0[4]! - 40) w5, ptsN_eq_bytes 8 (G0[4]! - 48) w3]
  have hs0 : G0[4]! = G0[4]! - 0 := by bv_omega
  xstep Hc with H15 writes (bytesOf 8 G0[15]!)
  all_goals try pside hs0
  have hs8 : (f .GPR)[4]! = G0[4]! - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try bv_omega
  xstep Hc with H14 writes (bytesOf 8 G0[14]!)
  all_goals try pside hs8
  have hs16 : (f .GPR)[4]! = G0[4]! - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try bv_omega
  xstep Hc with H13 writes (bytesOf 8 G0[13]!)
  all_goals try pside hs16
  have hs24 : (f .GPR)[4]! = G0[4]! - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try bv_omega
  xstep Hc with H12 writes (bytesOf 8 G0[12]!)
  all_goals try pside hs24
  have hs32 : (f .GPR)[4]! = G0[4]! - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try bv_omega
  xstep Hc with H5 writes (bytesOf 8 G0[5]!)
  all_goals try pside hs32
  have hs40 : (f .GPR)[4]! = G0[4]! - 40 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try bv_omega
  xstep Hc with H3 writes (bytesOf 8 G0[3]!)
  all_goals try pside hs40
  xstep Hc
  xstep Hc
  have c4 : (f .GPR)[4]! = G0[4]! - 120 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try bv_omega
  have c3 : (f .GPR)[3]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have c7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  ihave HF : ppFr E Φ ra dq' pm' fa src bs s e opn ls n G0 $$ [H15 H14 H13 H12 H5 H3 Hsl Hra K]
  · unfold ppFr; iframe
  ihave #IH := ppx_head (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm)
    (fa := fa) (fn := fn) (src := src) (bs := bs) (s := s) (e0 := e) (opn := opn) (ls := ls)
    (n := n) (G0 := G0) hpr' hal hn hsl hbs hsrc $$ Hc HPI HC HΦ Hsrc
  ihave #HPP := ppP_mk (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm)
    (fa := fa) (fn := fn) (src := src) (bs := bs) (s := s) (e0 := e) (opn := opn) (ls := ls)
    (n := n) (G0 := G0) $$ Hc HPI HC HΦ Hsrc IH
  iapply (ppo_body (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm) (fa := fa)
    (fn := fn) (src := src) (bs := bs) (s := s) (e0 := e) (opn := opn) (ls := ls) (n := n)
    (G0 := G0) hal hn hsl hbs hsrc hinv hcfg hrip c3 c4 c7) $$ HPP HF Lo HW HGl HV HP HN

end

end SafeJIT.X86.Sep
