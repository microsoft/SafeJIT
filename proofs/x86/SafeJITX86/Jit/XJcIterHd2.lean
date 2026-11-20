import SafeJITX86.Jit.XJcIterHd1
import SafeJITX86.Jit.Intf.XGen

/-! # One iteration of `jit_compile`'s main loop: the head, part 2

`0x40ede0` → `0x40eb9c`: `forget_all(j)` at a jump target. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

omit G in
theorem xji_b84 (w : BitVec (8 * 8)) :
    bytesOf 8 w = bytesOf 4 (w.extractLsb' 0 32) ++ bytesOf 4 (w.extractLsb' 32 32) := by
  simp only [bytesOf, List.cons_append, List.nil_append, List.cons.injEq]
  revert w; simp only [Nat.reduceMul]; intro w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> bv_decide

omit G in
theorem xji_sw32 (b : Nat) (h : b < 2 ^ 32) : BitVec.setWidth 32 (BitVec.ofNat 64 b) = BitVec.ofNat 32 b := by
  apply BitVec.eq_of_toNat_eq; simp; try omega

omit G in
theorem xji_zx64 (b : Nat) (h : b < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 b) = BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq; simp; try omega

/-- A slot as two 4-byte halves. -/
theorem xji_sl4 {a : Addr} : slots a 1 ⊢ ∃ x y : BitVec 32,
    bytesAt a rwPerm (bytesOf 4 x) ∗ bytesAt (a + 4#64) rwPerm (bytesOf 4 y) := by
  iintro H
  ihave ⟨⟨%w, H⟩, -⟩ := slots_succ.1 $$ H
  rw [ptsN_eq_bytes, xji_b84]
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ _).1 $$ H
  simp only [bytesOf_length]
  iexists w.extractLsb' 0 32, w.extractLsb' 32 32
  iframe H1
  iexact H2

theorem xji_sl4c {a : Addr} {x y : BitVec 32} :
    bytesAt a rwPerm (bytesOf 4 x) ∗ bytesAt (a + 4#64) rwPerm (bytesOf 4 y) ⊢ slots a 1 := by
  have e : a + 4#64 = a + BitVec.ofNat 64 (bytesOf 4 x).length := by simp
  rw [e]
  iintro ⟨H1, H2⟩
  ihave H := (bytesQ_append (bytesOf 4 x) (bytesOf 4 y) a).2 $$ [H1 H2]
  · iframe H1; iexact H2
  obtain ⟨w, hw⟩ := bytesOf_surj (n := 8) (bs := bytesOf 4 x ++ bytesOf 4 y) (by simp)
  rw [← hw]
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

theorem xji_sl8 {a : Addr} {x : BitVec 64} : bytesAt a rwPerm (bytesOf 8 x) ⊢ slots a 1 := by
  iintro H
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

section
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xh_forget_all_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `forget_all(j)` at a jump target (`0x40ede0` → `0x40eb9c`). -/
theorem xji_fa {E : CoPset} {Φ : Byte → IP} {pm : Perm} {S p pmp : Addr} {fi : FnInfo} {i : Jit.JIn}
    {s : Jit.JS} {b d : Nat} (g : Regs) (hcfg : Cfg g) (hrip : g .RIP = 0x40ede0#64)
    (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p) (h1 : (g .GPR)[1]! = pmp)
    (h10 : (g .GPR)[10]! = BitVec.ofNat 64 b) (h5 : (g .GPR)[5]! = BitVec.ofNat 64 d)
    (hb : b < 2 ^ 32) (hd : d < 2 ^ 32) (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hfc : i.fc = fi.fc) (hst : s.stype.length = fi.fc.maxStack)
    (hlt : s.ltype.length = max fi.fc.nlocals 1) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ slots (S - 2056#64) 257 -∗ slots (S + 8#64) 11 -∗
      ptsN (S + 0x60#64) (.own 1) rwPerm 8 p -∗ xjSt (S + 0x60#64) pmp s -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40eb9c#64 ∧ (g' .GPR)[4]! = S ∧ (g' .GPR)[1]! = pmp ∧
          (g' .GPR)[6]! = fi.codeP ∧ (g' .GPR)[10]! = BitVec.ofNat 64 b ∧
          (g' .GPR)[0]! = BitVec.ofNat 64 d ∧ ∀ k ∈ calleeSaved, (g' .GPR)[k]! = (g .GPR)[k]!⌝ -∗
        slots (S - 2056#64) 257 -∗ slots (S + 8#64) 11 -∗ ptsN (S + 0x60#64) (.own 1) rwPerm 8 p -∗
        xjSt (S + 0x60#64) pmp (Jit.xjFaState i s) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ #Hfn Hlo Hhi Hp Hst K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave #Hc := (xji_dn_code (G := G)) $$ Ht
  ihave ⟨Hlo, Hs7⟩ := (slots_split (b := S - 56#64) 250 7 (by bv_omega)).1 $$ Hlo
  ihave ⟨Hs6, Hs1⟩ := (slots_split (b := S - 8#64) 6 1 (by bv_omega)).1 $$ Hs7
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 8 (S - 8#64) w0]
  ihave ⟨⟨%w8, H8⟩, Hhi⟩ := slots_succ.1 $$ Hhi
  ihave ⟨⟨%w16, H16⟩, Hhi⟩ := slots_succ.1 $$ Hhi
  ihave ⟨⟨%w24, H24⟩, Hhi⟩ := slots_succ.1 $$ Hhi
  rw [show S + 8#64 + 8 = S + 16#64 by bv_omega, show S + 16#64 + 8 = S + 24#64 by bv_omega,
    show S + 24#64 + 8 = S + 32#64 by bv_omega]
  ihave H8 := slots_of_ptsN $$ H8
  ihave H16 := slots_of_ptsN $$ H16
  ihave ⟨%x8, %y8, H8, H8'⟩ := xji_sl4 $$ H8
  ihave ⟨%x16, %y16, H16, H16'⟩ := xji_sl4 $$ H16
  rw [ptsN_eq_bytes 8 (S + 24#64) w24]
  have w10 := xji_sw32 b hb
  have w5 := xji_sw32 d hd
  generalize hG : g .GPR = G0 at *
  xstep Hc
  have e1 := hgpr
  xstep Hc with H24 writes (bytesOf 8 pmp)
  all_goals try rw [h4]
  all_goals try rw [h1]
  all_goals try pside
  have g10 : gpr32 f 10 = BitVec.ofNat 32 b := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h10, w10]
  xstep Hc with H16 writes (bytesOf 4 (BitVec.ofNat 32 b))
  all_goals try rw [h4]
  all_goals try rw [g10]
  all_goals try pside
  have g5 : gpr32 f 5 = BitVec.ofNat 32 d := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h5, w5]
  xstep Hc with H8 writes (bytesOf 4 (BitVec.ofNat 32 d))
  all_goals try rw [h4]
  all_goals try rw [g5]
  all_goals try pside
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; rfl
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]
  have hk1 : ∀ k ∈ calleeSaved, (f .GPR)[k]! = G0[k]! := by
    intro k hk
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hk
    rw [hgpr]
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40edf8#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c' : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7c]
  have hk1' : ∀ k ∈ calleeSaved, (f .GPR)[k]! = G0[k]! := by
    intro k hk
    have := hk1 k hk
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hk
    rw [hgpr, ← this]
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xh_forget_all_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (j := S + 0x60#64) (p := p) (pmp := pmp) (dq := .own 1) (fi := fi) (i := i) (s := s)
    hcfg hrip rfl (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c' hfc hst hlt
  rw [h4c, show S - 8#64 - 48 = S - 56#64 by bv_omega] at M
  iapply M $$ HR HΦ Hfn Hs6 Hp Hst H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs6, Hp, Hst⟩ H0
  subst hra1
  ihave H0 := xji_slot $$ H0
  have hk2' : ∀ k ∈ calleeSaved, (f2 .GPR)[k]! = G0[k]! := fun k hk => (hk2 k hk).trans (hk1' k hk)
  have h4' : (f2 .GPR)[4]! = S := by rw [h42]; bv_omega
  have q14 : (f2 .GPR)[14]! = p := (hk2' 14 (by decide)).trans h14
  clear M hk2 hk1 hk1' h7c h7c' h4c hs8 e1 hcfg hrip h42 g10 g5
  unfold fnRo
  icases Hfn with ⟨%hwf, -, -, -, #Hcp, -⟩
  rw [ptsN_eq_bytes 8 (p + 32#64) fi.codeP]
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc with Hcp (v := fi.codeP)
  all_goals try rw [q14]
  all_goals try pside
  xstep Hc with H24 (v := pmp)
  all_goals try rw [h4']
  all_goals try pside
  xstep Hc with H16 (v := BitVec.ofNat 32 b)
  all_goals try rw [h4']
  all_goals try pside
  xstep Hc with H8 (v := BitVec.ofNat 32 d)
  all_goals try rw [h4']
  all_goals try pside
  xstep Hc
  rw [Jit.jexec_forgetAll]
  iapply K $$ %f %⟨hcfg, hrip, ?_, ?_, ?_, ?_, ?_, ?_⟩ [Hlo Hs6 H0] [H8 H8' H16 H16' H24 Hhi] Hp Hst
  rotate_right 2
  · iapply (slots_split (b := S - 56#64) 250 7 (by bv_omega)).2
    iframe Hlo
    iapply (slots_split (b := S - 8#64) 6 1 (by bv_omega)).2
    iframe
  · ihave H8 := xji_sl4c $$ [H8 H8']
    · iframe
    ihave H16 := xji_sl4c $$ [H16 H16']
    · iframe
    ihave H24 := xji_sl8 $$ H24
    iapply (slots_split (b := S + 16#64) 1 10 (by bv_omega)).2
    iframe H8
    iapply (slots_split (b := S + 24#64) 1 9 (by bv_omega)).2
    iframe H16
    iapply (slots_split (b := S + 32#64) 1 8 (by bv_omega)).2
    iframe
  all_goals rw [hgpr]
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4']
  · exact xji_zx64 b hb
  · exact xji_zx64 d hd
  · intro k hk
    have := hk2' k hk
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact this
theorem xji_fn_tg {p : Addr} {fi : FnInfo} : fnRo p fi ⊢ ⌜fi.tgts.length = fi.fc.len⌝ ∗
    ptsN (p + 72#64) .discard rwPerm 8 fi.tgtP ∗ bytesQ fi.tgtP .discard rwPerm fi.tgts := by
  unfold fnRo
  iintro ⟨%hwf, -, -, -, -, -, -, -, -, Htp, -, -, -, -, Htg, -⟩
  iframe
  ipureintro; exact hwf.2.2.2.1

set_option maxHeartbeats 8000000 in
/-- The jump-target test (`0x40eb8d` → `0x40eb9c`): `forget_all(j)` if `pc` is a jump target. -/
theorem xji_hdb {E : CoPset} {Φ : Byte → IP} {pm : Perm} {S p pmp : Addr} {fi : FnInfo} {i : Jit.JIn}
    {s : Jit.JS} {pc b d : Nat} (g : Regs) (hcfg : Cfg g) (hrip : g .RIP = 0x40eb8d#64)
    (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p) (h1 : (g .GPR)[1]! = pmp)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h6 : (g .GPR)[6]! = fi.codeP)
    (h10 : (g .GPR)[10]! = BitVec.ofNat 64 b) (h5 : (g .GPR)[5]! = BitVec.ofNat 64 d)
    (h0 : (g .GPR)[0]! = BitVec.ofNat 64 d)
    (hb : b < 2 ^ 32) (hd : d < 2 ^ 32) (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hpc : pc < fi.fc.len) (hfc : i.fc = fi.fc) (hti : i.tgts = fi.tgts)
    (hst : s.stype.length = fi.fc.maxStack) (hlt : s.ltype.length = max fi.fc.nlocals 1) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ slots (S - 2056#64) 257 -∗ slots (S + 8#64) 11 -∗
      ptsN (S + 0x60#64) (.own 1) rwPerm 8 p -∗ xjSt (S + 0x60#64) pmp s -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40eb9c#64 ∧ (g' .GPR)[4]! = S ∧ (g' .GPR)[1]! = pmp ∧
          (g' .GPR)[6]! = fi.codeP ∧ (g' .GPR)[10]! = BitVec.ofNat 64 b ∧
          (g' .GPR)[0]! = BitVec.ofNat 64 d ∧ ∀ k ∈ calleeSaved, (g' .GPR)[k]! = (g .GPR)[k]!⌝ -∗
        slots (S - 2056#64) 257 -∗ slots (S + 8#64) 11 -∗ ptsN (S + 0x60#64) (.own 1) rwPerm 8 p -∗
        xjSt (S + 0x60#64) pmp (if i.tgts.getD pc 0 ≠ 0 then Jit.xjFaState i s else s) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ #Hfn Hlo Hhi Hp Hst K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave #Hc := (xji_hd_code (G := G)) $$ Ht
  ihave ⟨%htl, #Htp, #Htg⟩ := xji_fn_tg $$ Hfn
  ihave ⟨#Hb, -⟩ := bytesQ_read _ pc _ (by omega) $$ Htg
  ihave #Hb := cell_ptsN1 $$ Hb
  rw [ptsN_eq_bytes 1, ptsN_eq_bytes 8 (p + 72#64) fi.tgtP]
  generalize hG : g .GPR = G0 at *
  xstep Hc with Htp (v := fi.tgtP)
  all_goals try rw [h14]
  all_goals try pside
  xstep Hc with Hb (v := fi.tgts.getD pc 0)
  all_goals try rw [h13]
  all_goals try pside
  xstep Hc
  have hk : ∀ k ∈ calleeSaved, (f .GPR)[k]! = G0[k]! := by
    intro k hk
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hk
    rw [hgpr]
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  rw [hti]
  by_cases ht : fi.tgts.getD pc 0 = 0
  · have hr : f .RIP = 0x40eb9c#64 := by rw [hrip, ht]; rfl
    simp only [ht, ne_eq, not_true_eq_false, if_false]
    iapply K $$ %f %⟨hcfg, hr, ?_, ?_, ?_, ?_, ?_, hk⟩ Hlo Hhi Hp Hst
    all_goals rw [hgpr]
    all_goals simp (disch := decide) only [vector_set!_getElem!_ne, h4, h1, h6, h10, h0]
  · have hr : f .RIP = 0x40ede0#64 := by
      have : (fi.tgts.getD pc 0 == 0) = false := by simpa using ht
      rw [hrip, this]; rfl
    simp only [ne_eq, ht, not_false_eq_true, if_true]
    have M := xji_fa (E := E) (Φ := Φ) (pm := pm) (S := S) (p := p) (pmp := pmp) (fi := fi) (i := i)
      (s := s) (b := b) (d := d) f hcfg hr
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h14])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h1])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h10])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h5])
      hb hd hS hsl hfc hst hlt
    iapply M $$ HR HΦ Hfn Hlo Hhi Hp Hst
    iintro %g' %⟨hc', hr', h4', h1', h6', h10', h0', hk'⟩
    iapply K $$ %g' %⟨hc', hr', h4', h1', h6', h10', h0', fun k hk2 => (hk' k hk2).trans (hk k hk2)⟩

end

end SafeJIT.X86.Sep
