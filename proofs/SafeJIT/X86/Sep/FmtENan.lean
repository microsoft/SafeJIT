/-
`fmt_e`: NaN and infinity (`0x40910b`–`0x40914a`, `0x4091f5`), via `field`.
-/
import SafeJIT.X86.Sep.FmtEOut

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.out_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.field_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.stdio_write_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.bn_set_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.bn_shl_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.bn_mulpow_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.bn_divsmall_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x409129`: `field(o, spec, "-", neg, 0, T, 3)`, then to the epilogue. -/
theorem e_nan_call {P : EP} (hP : EOk P) {f : Regs} {T : Addr} {bs : List Byte} {neg : Nat}
    {zero : BitVec 32} (hcfg : Cfg f) (hrip : f .RIP = 0x409129#64) (h4 : (f .GPR)[4]! = P.S)
    (h15 : (f .GPR)[15]! = P.o) (h14 : (f .GPR)[14]! = P.spc) (h9 : (f .GPR)[9]! = T) (hneg : neg ≤ 1)
    (hbs : bs.length = 3) :
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ □ bytesQ &"--"+0x1#64 .discard P.pm [45] -∗
      □ bytesQ T .discard P.pm bs -∗ slots (P.S - 280) 35 -∗
      ptsN (P.S + 32) (.own 1) rwPerm 8 (BitVec.ofNat 64 neg) -∗
      osIs P.os -∗ sinkAt P.os P.o P.acc P.r -∗ specAt P.spc P.left zero P.width -∗
      (∀ f' os', ⌜Cfg f' ∧ f' .RIP = 0x4090dd#64 ∧ (f' .GPR)[4]! = P.S ∧ SameFds P.os os'⌝ -∗
        slots (P.S - 280) 35 -∗ ptsN (P.S + 32) (.own 1) rwPerm 8 (BitVec.ofNat 64 neg) -∗ osIs os' -∗
        sinkAt os' P.o (P.acc ++ fieldOut P.left zero P.width (List.replicate neg 45) 0 bs)
          (P.r - (fieldOut P.left zero P.width (List.replicate neg 45) 0 bs).length) -∗
        specAt P.spc P.left zero P.width -∗ WP (AExpr.run f') @ Stuckness.NotStuck; P.E {{ P.Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  iintro #Hc #Ht #Hro #Hm #HT Hs H32 Hos Hk HS K
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hs, H8⟩ := (slots_split (b := P.S - 8) 34 1 (by bvo)).1 $$ Hs
  ihave ⟨Hs, H16⟩ := (slots_split (b := P.S - 16) 33 1 (by bvo)).1 $$ Hs
  ihave ⟨Hs, H24⟩ := (slots_split (b := P.S - 24) 32 1 (by bvo)).1 $$ Hs
  ihave ⟨%w8, H8⟩ := slots1_word _ $$ H8
  ihave ⟨%w16, H16⟩ := slots1_word _ $$ H16
  ihave ⟨%w24, H24⟩ := slots1_word _ $$ H24
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (P.S - 16) w16]
  obtain ⟨v3, hv3⟩ : ∃ v : BitVec 64, v = 3#64 := ⟨_, rfl⟩
  xstep Hc with H16 writes (bytesOf 8 v3)
  all_goals try rw [h4, show P.S - 8#64 - 8 = P.S - 16 by bvo]
  all_goals try (subst hv3; mside)
  rw [ptsN_eq_bytes 8 (P.S + 32) _]
  xstep Hc with H32 (v := BitVec.ofNat 64 neg)
  all_goals try rw [h4, show P.S - 8#64 - 8 + 48#64 = P.S + 32 by bvo]
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (P.S - 24) w24]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x409147#64 := ⟨_, rfl⟩
  xstep Hc with H24 writes (bytesOf 8 ra1)
  all_goals try rw [h4, show P.S - 8#64 - 8 - 8 = P.S - 24 by bvo]
  all_goals try (subst hra1; mside)
  rw [← ptsN_eq_bytes 8 (P.S + 32) (BitVec.ofNat 64 neg)]
  have q4 : (f .GPR)[4]! = P.S - 24 := by pfxreg; rw [h4]; bvo
  have q7 : (f .GPR)[7]! = P.o := by pfxreg; exact h15
  have q6 : (f .GPR)[6]! = P.spc := by pfxreg; exact h14
  have q2 : (f .GPR)[2]! = 0x41822d#64 := by pfxreg
  have q9 : (f .GPR)[9]! = T := by pfxreg; exact h9
  have q1 : (f .GPR)[1]! = BitVec.ofNat 64 (List.replicate neg (45 : Byte)).length := by
    pfxreg; rw [List.length_replicate]
  have q8 : (f .GPR)[8]! = BitVec.ofNat 64 0 := by pfxreg
  have hal' : (f .GPR)[4]!.toNat % 16 = 8 := by have := hP.al; rw [q4]; bvo
  have hfo := fieldOut_len' P.left zero P.width (List.replicate neg (45 : Byte)) 0 bs
  have hmx : (fieldOut P.left zero P.width (List.replicate neg (45 : Byte)) 0 bs).length ≤
      eMax P.width P.prec := by
    rw [hfo]; simp only [List.length_replicate, hbs, fieldFill, eMax]; omega
  have hmr := hP.rmax
  ihave H16 : ptsN (P.S - 24 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 bs.length) $$ [H16]
  · rw [hbs, show P.S - 24 + 8 = P.S - 16 by bvo, ptsN_eq_bytes, hv3]; iexact H16
  ihave Hpre : bytesQ (0x41822d#64) .discard P.pm (List.replicate neg 45) $$ []
  · rcases (show neg = 0 ∨ neg = 1 by omega) with rfl | rfl
    · rw [List.replicate_zero, bytesQ_nil]; iempintro
    · rw [List.replicate_one]; iexact Hm
  have M := field_spec (E := P.E) (Φ := P.Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (os := P.os)
    (acc := P.acc) (r := P.r) (left := P.left) (zero := zero) (width := P.width) (dqp := .discard) (pp := P.pm)
    (pre := List.replicate neg 45) (zeros := 0) (dqb := .discard) (pb := P.pm) (body := bs)
    (dqn := .own 1) (pn := rwPerm) (pm := P.pm) hcfg (by rw [hrip]) rfl hal' hP.pm hP.pm hP.pm rfl q1 q8
    (by simp only [List.length_replicate, hbs]; omega) (by omega)
  rw [q4, q7, q6, q2, q9, show P.S - 24 - 256 = P.S - 280 by bvo] at M
  iapply M $$ Ht Hro Hs Hos Hk HS Hpre HT H16 [H24]
  · rw [← bytesOf_qword]; iexact H24
  iintro %f' %hx ⟨%os', %hs, Hs, Hos, Hk, HS, -, -, H16⟩ H24
  obtain ⟨hcfg', hrip', h4', hcs'⟩ := hx
  clear hcfg hrip hgpr hzmm
  rename_i hzf hsf hpf hcf hof
  clear hzf hsf hpf hcf hof
  generalize hG2 : f' .GPR = G2 at *
  rw [hra1] at hrip'
  have hcfg := hcfg'
  have hrip := hrip'
  clear hcfg' hrip'
  rw [ptsN_eq_bytes 8 (P.S - 24 + 8) _, ptsN_eq_bytes 8 (P.S - 8) w8]
  xstep Hc with H16 (v := BitVec.ofNat 64 bs.length)
  all_goals try rw [h4']
  all_goals try mside
  xstep Hc with H8 (v := w8)
  all_goals try (rw [h4', show P.S - 24 + 8 + 8 = P.S - 8 by bvo])
  all_goals try mside
  xstep Hc
  ihave H16 := ptsN_of_bytes $$ H16
  ihave H8 := ptsN_of_bytes $$ H8
  ihave H16 := slots_of_ptsN $$ H16
  ihave H8 := slots_of_ptsN $$ H8
  ihave H24 := slots_of_ptsN (w := ra1) $$ [H24]
  · rw [ptsN_eq_bytes, bytesOf_qword]; iexact H24
  ihave Hs := slots_cat 32 1 (by bvo) $$ Hs H24
  ihave Hs := slots_cat 33 1 (by bvo) $$ Hs H16
  ihave Hs := slots_cat 34 1 (by bvo) $$ Hs H8
  iapply K $$ %f %os' [] Hs H32 Hos Hk HS
  ipureintro
  exact ⟨hcfg, hrip, by pfxreg; rw [h4']; bvo, hs⟩

/-- The frame of the NaN/infinity path, as the epilogue wants it. -/
theorem e_nan_frame (P : EP) (up : BitVec 32) :
    word8 P.S ∗ ptsN (P.S + 8) (.own 1) rwPerm 4 up ∗ (∃ j : BitVec 32, ptsN (P.S + 12) (.own 1) rwPerm 4 j) ∗
      word8 (P.S + 24) ∗ anyBytes (P.S + 48) 16 ∗ anyBytes (P.S + 64) 808 ⊢
    eRest P ∗ word8 (P.S + 8) ∗ (∃ pv : BitVec 32, ptsN (P.S + 28) (.own 1) rwPerm 4 pv) ∗
      anyBytes (P.S + 48) 48 := by
  iintro ⟨H0, H8, ⟨%j, H12⟩, ⟨%w, H24⟩, H48, H64⟩
  ihave ⟨H24, H28⟩ := (ptsN8_split (P.S + 24) w).1 $$ H24
  rw [show P.S + 24 + 4 = P.S + 28 by bvo]
  ihave H8 := ptsN8_join (P.S + 8) up j $$ [H8 H12]
  · isplitl [H8]; · iexact H8
    rw [show P.S + 8 + 4 = P.S + 12 by bvo]; iexact H12
  ihave ⟨H64, H96⟩ := (e_any_split (P.S + 64) 32 776).1 $$ H64
  ihave H48 := (e_any_split (P.S + 48) 16 32).2 $$ [H48 H64]
  · isplitl [H48]; · iexact H48
    rw [show P.S + 48 + BitVec.ofNat 64 16 = P.S + 64 by bvo]; iexact H64
  rw [show P.S + 64 + BitVec.ofNat 64 32 = P.S + 96 by bvo]
  isplitl [H0 H24 H96]
  · isplitl [H0]; · iexact H0
    isplitl [H24]; · iexists _; iexact H24
    iexact H96
  isplitl [H8]; · iexists _; iexact H8
  isplitl [H28]; · iexists _; iexact H28
  iexact H48

/-- `0x409129` with the whole frame: `field`, then the epilogue. -/
theorem e_nan_go {P : EP} (hP : EOk P) (hW : ¬ P.W) {f : Regs} {T : Addr} {bs : List Byte} {up : BitVec 32}
    {neg : Nat} {zero : BitVec 32} (hcfg : Cfg f) (hrip : f .RIP = 0x409129#64) (h4 : (f .GPR)[4]! = P.S)
    (h15 : (f .GPR)[15]! = P.o) (h14 : (f .GPR)[14]! = P.spc) (h9 : (f .GPR)[9]! = T) (hneg : neg ≤ 1)
    (hbs : bs.length = 3) :
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ □ bytesQ &"--"+0x1#64 .discard P.pm [45] -∗
      □ bytesQ T .discard P.pm bs -∗ slots (P.S - 280) 35 -∗ word8 P.S -∗ ptsN (P.S + 8) (.own 1) rwPerm 4 up -∗
      (∃ j : BitVec 32, ptsN (P.S + 12) (.own 1) rwPerm 4 j) -∗ word8 (P.S + 16) -∗ word8 (P.S + 24) -∗
      ptsN (P.S + 32) (.own 1) rwPerm 8 (BitVec.ofNat 64 neg) -∗ word8 (P.S + 40) -∗
      anyBytes (P.S + 48) 16 -∗ anyBytes (P.S + 64) 808 -∗ anyBytes eDig 780 -∗
      osIs P.os -∗ sinkAt P.os P.o P.acc P.r -∗ specAt P.spc P.left zero P.width -∗
      eEnd P (eMax P.width P.prec) P.W P.os P.acc P.r -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  iintro #Hc #Ht #Hro #Hm #HT Hs H0 H8 H12 H16 H24 H32 H40 H48 H64 HD Hos Hk HS K
  ihave ⟨HR, H8, H28, H48⟩ := e_nan_frame P up $$ [H0 H8 H12 H24 H48 H64]
  · iframe
  have hfo := fieldOut_len' P.left zero P.width (List.replicate neg (45 : Byte)) 0 bs
  have hmx : (fieldOut P.left zero P.width (List.replicate neg (45 : Byte)) 0 bs).length ≤
      eMax P.width P.prec := by
    rw [hfo]; simp only [List.length_replicate, hbs, fieldFill, eMax]; omega
  iapply (e_nan_call hP hcfg hrip h4 h15 h14 h9 hneg hbs) $$ Hc Ht Hro Hm HT Hs H32 Hos Hk HS
  iintro %f' %os' %⟨hc, hr, h4', hs⟩ Hs H32 Hos Hk HS
  iapply K $$ %f' %os' %_ %zero [] Hs HR H8 H16 H28 [H32] H40 H48 Hos Hk HS HD
  · ipureintro; exact ⟨hc, hr, h4', hs, hmx, fun h => absurd h hW⟩
  · iexists _; iexact H32

set_option maxHeartbeats 8000000 in
/-- `0x40910b`: NaN (`0x4091f5`) or infinity, then `field`. -/
theorem e_nan {P : EP} (hP : EOk P) (hW : ¬ P.W) {f : Regs} {up : BitVec 32} {neg : Nat} {zero : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40910b#64) (h4 : (f .GPR)[4]! = P.S)
    (h15 : (f .GPR)[15]! = P.o) (h14 : (f .GPR)[14]! = P.spc) (h2 : (f .GPR)[2]!.setWidth 32 = up)
    (hneg : neg ≤ 1) :
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ □ bytesQ &"--"+0x1#64 .discard P.pm [45] -∗
      □ eStrs P.pm -∗ slots (P.S - 280) 35 -∗ word8 P.S -∗ ptsN (P.S + 8) (.own 1) rwPerm 4 up -∗
      (∃ j : BitVec 32, ptsN (P.S + 12) (.own 1) rwPerm 4 j) -∗ word8 (P.S + 16) -∗ word8 (P.S + 24) -∗
      ptsN (P.S + 32) (.own 1) rwPerm 8 (BitVec.ofNat 64 neg) -∗ word8 (P.S + 40) -∗
      anyBytes (P.S + 48) 16 -∗ anyBytes (P.S + 64) 808 -∗ anyBytes eDig 780 -∗
      osIs P.os -∗ sinkAt P.os P.o P.acc P.r -∗ specAt P.spc P.left zero P.width -∗
      eEnd P (eMax P.width P.prec) P.W P.os P.acc P.r -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  iintro #Hc #Ht #Hro #Hm #⟨Hnan, Hinf, HINF, HNAN⟩ Hs H0 H8 H12 H16 H24 H32 H40 H48 H64 HD Hos Hk HS K
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  split at hrip
  · have e2 : gpr32 f 2 = up := by unfold gpr32; rw [hgpr]; exact h2
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    rw [e2] at hgpr
    by_cases hu : up = 0
    · have q9 : (f .GPR)[9]! = 0x418514#64 := by rw [hgpr]; simp [hu]
      iapply (e_nan_go hP hW (bs := [110, 97, 110]) hcfg hrip (by pfxreg; exact h4) (by pfxreg; exact h15)
        (by pfxreg; exact h14) q9 hneg rfl) $$ Hc Ht Hro Hm Hnan Hs H0 H8 H12 H16 H24 H32 H40 H48 H64 HD Hos Hk HS K
    · have q9 : (f .GPR)[9]! = 0x418520#64 := by
        have hb : (up == 0#32) = false := beq_eq_false_iff_ne.mpr hu
        rw [hgpr]; simp [hb]
      iapply (e_nan_go hP hW (bs := [78, 65, 78]) hcfg hrip (by pfxreg; exact h4) (by pfxreg; exact h15)
        (by pfxreg; exact h14) q9 hneg rfl) $$ Hc Ht Hro Hm HNAN Hs H0 H8 H12 H16 H24 H32 H40 H48 H64 HD Hos Hk HS K
  · rw [ptsN_eq_bytes 4 (P.S + 8) up]
    xstep Hc with H8 (v := up)
    all_goals try rw [h4, show P.S + 8#64 = P.S + 8 by bvo]
    all_goals try pfmside4
    ihave H8 := ptsN_of_bytes $$ H8
    xstep Hc
    xstep Hc
    have e5 : gpr32 f 5 = up := by
      unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    xstep Hc
    rw [e5] at hgpr
    by_cases hu : up = 0
    · have q9 : (f .GPR)[9]! = 0x418518#64 := by rw [hgpr]; simp [hu]
      iapply (e_nan_go hP hW (bs := [105, 110, 102]) hcfg hrip (by pfxreg; exact h4) (by pfxreg; exact h15)
        (by pfxreg; exact h14) q9 hneg rfl) $$ Hc Ht Hro Hm Hinf Hs H0 H8 H12 H16 H24 H32 H40 H48 H64 HD Hos Hk HS K
    · have q9 : (f .GPR)[9]! = 0x41851c#64 := by
        have hb : (up == 0#32) = false := beq_eq_false_iff_ne.mpr hu
        rw [hgpr]; simp [hb]
      iapply (e_nan_go hP hW (bs := [73, 78, 70]) hcfg hrip (by pfxreg; exact h4) (by pfxreg; exact h15)
        (by pfxreg; exact h14) q9 hneg rfl) $$ Hc Ht Hro Hm HINF Hs H0 H8 H12 H16 H24 H32 H40 H48 H64 HD Hos Hk HS K

end SafeJIT.X86.Sep
