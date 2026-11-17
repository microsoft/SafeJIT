/-
`fmt_e`: the prologue (`0x40e730`–`0x40e794`) and the whole function, with 150 stack slots.
-/
import SafeJITX86.Sep.FmtEPro
import SafeJITX86.Sep.FmtENan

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

/-- `fmt_e`'s 150 stack slots, as the prologue uses them. -/
theorem e_open (P : EP) :
    slots (P.sp - 1200) 150 ⊢ slots (P.S - 280) 35 ∗ word8 P.S ∗ word8 (P.S + 8) ∗ word8 (P.S + 16) ∗
      word8 (P.S + 24) ∗ word8 (P.S + 32) ∗ word8 (P.S + 40) ∗ anyBytes (P.S + 48) 16 ∗
      anyBytes (P.S + 64) 808 ∗ word8 (P.sp - 48) ∗ word8 (P.sp - 40) ∗ word8 (P.sp - 32) ∗
      word8 (P.sp - 24) ∗ word8 (P.sp - 16) ∗ word8 (P.sp - 8) := by
  iintro Hs
  ihave ⟨Hs, HR⟩ := (slots_split (a := P.sp - 1200) (b := P.S) 35 115 (by bvo)).1 $$ Hs
  rw [show P.sp - 1200 = P.S - 280 by bvo]
  ihave ⟨H0, HR⟩ := (slots_split (a := P.S) (b := P.S + 8) 1 114 (by bvo)).1 $$ HR
  ihave ⟨H8, HR⟩ := (slots_split (a := P.S + 8) (b := P.S + 16) 1 113 (by bvo)).1 $$ HR
  ihave ⟨H16, HR⟩ := (slots_split (a := P.S + 16) (b := P.S + 24) 1 112 (by bvo)).1 $$ HR
  ihave ⟨H24, HR⟩ := (slots_split (a := P.S + 24) (b := P.S + 32) 1 111 (by bvo)).1 $$ HR
  ihave ⟨H32, HR⟩ := (slots_split (a := P.S + 32) (b := P.S + 40) 1 110 (by bvo)).1 $$ HR
  ihave ⟨H40, HR⟩ := (slots_split (a := P.S + 40) (b := P.S + 48) 1 109 (by bvo)).1 $$ HR
  ihave ⟨H48, HR⟩ := (slots_split (a := P.S + 48) (b := P.S + 64) 2 107 (by bvo)).1 $$ HR
  ihave ⟨H64, HR⟩ := (slots_split (a := P.S + 64) (b := P.sp - 48) 101 6 (by bvo)).1 $$ HR
  ihave ⟨S48, HR⟩ := (slots_split (a := P.sp - 48) (b := P.sp - 40) 1 5 (by bvo)).1 $$ HR
  ihave ⟨S40, HR⟩ := (slots_split (a := P.sp - 40) (b := P.sp - 32) 1 4 (by bvo)).1 $$ HR
  ihave ⟨S32, HR⟩ := (slots_split (a := P.sp - 32) (b := P.sp - 24) 1 3 (by bvo)).1 $$ HR
  ihave ⟨S24, HR⟩ := (slots_split (a := P.sp - 24) (b := P.sp - 16) 1 2 (by bvo)).1 $$ HR
  ihave ⟨S16, S8⟩ := (slots_split (a := P.sp - 16) (b := P.sp - 8) 1 1 (by bvo)).1 $$ HR
  ihave H48 := slots_any 2 _ $$ H48
  ihave H64 := slots_any 101 _ $$ H64
  ihave H0 := slots1_word _ $$ H0
  ihave H8 := slots1_word _ $$ H8
  ihave H16 := slots1_word _ $$ H16
  ihave H24 := slots1_word _ $$ H24
  ihave H32 := slots1_word _ $$ H32
  ihave H40 := slots1_word _ $$ H40
  ihave S48 := slots1_word _ $$ S48
  ihave S40 := slots1_word _ $$ S40
  ihave S32 := slots1_word _ $$ S32
  ihave S24 := slots1_word _ $$ S24
  ihave S16 := slots1_word _ $$ S16
  ihave S8 := slots1_word _ $$ S8
  iframe

theorem fe_nan_bits {x : BitVec 64}
    (h : BitVec.ofBool ((BitVec.setWidth 32 (x >>> (52#8 &&& 63#8)) &&& 2047#32) - 2047#32 == 0) = 1#1) :
    x >>> 52#6 &&& 2047#64 = 2047#64 := by
  revert h; bv_decide

set_option maxHeartbeats 8000000 in
/-- `0x40e730`: the whole of `fmt_e`. -/
theorem e_main {P : EP} (hP : EOk P) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40e730#64)
    (hGr : f .GPR = P.Gr) (hW : P.W = EWant f) :
    ⊢ textCode -∗ □ bytesQ &"."#64 .discard P.pm [46] -∗ □ bytesQ &"--"+0x1#64 .discard P.pm [45] -∗
      □ eStrs P.pm -∗ □ padRo P.pm -∗ slots (P.sp - 1200) 150 -∗ osIs P.os -∗
      sinkAt P.os P.o P.acc P.r -∗ specAt P.spc P.left P.zero P.width -∗
      ptsN (P.spc + 16) (.own 1) rwPerm 4 P.prec -∗ bnAt eBn -∗ anyBytes eDig 780 -∗
      bytesQ P.sp P.dq' P.pm' (qword P.ra) -∗ eK P -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  iintro #Ht #Hdot #Hm #Hstr #Hro Hs Hos Hk ⟨HL, HZ, HWd⟩ Hp Hbn HD Hra K
  ihave #Hc := fe_code $$ Ht
  ihave ⟨Hs, H0, H8, H16, H24, H32, H40, H48, H64, S48, S40, S32, S24, S16, S8⟩ := e_open P $$ Hs
  have hWx : P.W ↔ (P.Gr[2]!.setWidth 32 = 0 ∧ xmm0d f >>> 52#6 &&& 2047#64 ≠ 2047#64) := by
    rw [hW, EWant, hGr]
  have hx : xmm0d f = (f .ZMM)[0]!.extractLsb' 0 64 := rfl
  generalize hX : (f .ZMM)[0]! = X at hx
  generalize hx' : xmm0d f = x at hx hWx
  clear hW
  ihave ⟨%w, S8⟩ := S8
  rw [ptsN_eq_bytes 8 (P.sp - 8) w]
  xstep Hc with S8 writes (bytesOf 8 P.Gr[15]!)
  all_goals try rw [hGr]
  all_goals try mside
  xstep Hc
  ihave ⟨%w, S16⟩ := S16
  rw [ptsN_eq_bytes 8 (P.sp - 16) w]
  xstep Hc with S16 writes (bytesOf 8 P.Gr[14]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  all_goals try rw [show P.Gr[4]! - 8 - 8 = P.sp - 16 by bvo]
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [hX, ← hx] at hgpr
  ihave ⟨%w, S24⟩ := S24
  rw [ptsN_eq_bytes 8 (P.sp - 24) w]
  xstep Hc with S24 writes (bytesOf 8 P.Gr[13]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  all_goals try rw [show P.Gr[4]! - 8 - 8 - 8 = P.sp - 24 by bvo]
  all_goals try mside
  xstep Hc
  xstep Hc
  ihave ⟨%w, S32⟩ := S32
  rw [ptsN_eq_bytes 8 (P.sp - 32) w]
  xstep Hc with S32 writes (bytesOf 8 P.Gr[12]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  all_goals try rw [show P.Gr[4]! - 8 - 8 - 8 - 8 = P.sp - 32 by bvo]
  all_goals try mside
  xstep Hc
  xstep Hc
  ihave ⟨%w, S40⟩ := S40
  rw [ptsN_eq_bytes 8 (P.sp - 40) w]
  xstep Hc with S40 writes (bytesOf 8 P.Gr[5]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  all_goals try rw [show P.Gr[4]! - 8 - 8 - 8 - 8 - 8 = P.sp - 40 by bvo]
  all_goals try mside
  have e13 : gpr32 f 13 = (x >>> (52#8 &&& 63#8)).setWidth 32 := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  xstep Hc
  rw [e13] at hgpr
  ihave ⟨%w, S48⟩ := S48
  rw [ptsN_eq_bytes 8 (P.sp - 48) w]
  xstep Hc with S48 writes (bytesOf 8 P.Gr[3]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  all_goals try rw [show P.Gr[4]! - 8 - 8 - 8 - 8 - 8 - 8 = P.sp - 48 by bvo]
  all_goals try mside
  xstep Hc
  have g : ∀ j ∈ [2, 7, 12, 1], (f .GPR)[j]! = P.Gr[j]! := by
    intro j hj; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;>
    (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  have g4 : (f .GPR)[4]! = P.S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bvo
  have g15 : (f .GPR)[15]! = P.o := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g14 : (f .GPR)[14]! = P.spc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g6 : (f .GPR)[6]! = x := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g0 : (f .GPR)[0]! = x >>> 63#8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g13 : (f .GPR)[13]! = BitVec.setWidth 64 ((x >>> (52#8 &&& 63#8)).setWidth 32 &&& 2047#32) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨%w, H32⟩ := H32
  rw [ptsN_eq_bytes 8 (P.S + 32) w]
  xstep Hc with H32 writes (bytesOf 8 (x >>> 63#8))
  all_goals try rw [g0]
  all_goals try rw [g4, show P.S + 32#64 = P.S + 32 by bvo]
  all_goals try mside
  ihave H32 := ptsN_of_bytes $$ H32
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨%w8, H8⟩ := H8
  ihave ⟨H8, H12⟩ := (ptsN8_split (P.S + 8) w8).1 $$ H8
  rw [show P.S + 8 + 4 = P.S + 12 by bvo]
  obtain ⟨u, hu⟩ : ∃ u : BitVec 32, gpr32 f 2 = u := ⟨_, rfl⟩
  have hu' : u = P.Gr[2]!.setWidth 32 := by
    rw [← hu]; unfold gpr32; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [g 2 (by simp)]
  rw [ptsN_eq_bytes 4 (P.S + 8) _]
  xstep Hc with H8 writes (bytesOf 4 u)
  all_goals try rw [hu]
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  all_goals try rw [g4, show P.S + 8#64 = P.S + 8 by bvo]
  all_goals try mside4
  ihave H8 := ptsN_of_bytes $$ H8
  xstep Hc
  have k : ∀ j ∈ [2, 4, 7, 12, 13, 14, 15, 1, 3, 5], (f .GPR)[j]! = G1[j]! := by
    intro j hj; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  clear hgpr
  obtain ⟨a, ha⟩ : ∃ a : BitVec 32, gpr32 f 0 = a := ⟨_, rfl⟩
  rw [ptsN_eq_bytes 4 (P.spc + 4) P.zero]
  xstep Hc with HZ writes (bytesOf 4 (P.zero &&& a)) (v := P.zero)
  all_goals try rw [ha]
  all_goals try rw [k 14 (by simp), g14, show P.spc + 4#64 = P.spc + 4 by bvo]
  all_goals try mside4
  ihave HZ := ptsN_of_bytes $$ HZ
  have e13 : gpr32 f 13 = (x >>> (52#8 &&& 63#8)).setWidth 32 &&& 2047#32 := by
    unfold gpr32; rw [hgpr, k 13 (by simp), g13]; simp
  have k2 : ∀ j ∈ [2, 4, 7, 12, 13, 14, 15, 1, 3, 5], (f .GPR)[j]! = G1[j]! := fun j hj => by
    rw [hgpr]; exact k j hj
  xstep Hc
  xstep Hc
  have h4 : (f .GPR)[4]! = P.S := by rw [hgpr]; first | rw [k2 4 (by simp), g4] | rw [k 4 (by simp), g4]
  have h15 : (f .GPR)[15]! = P.o := by rw [hgpr]; first | rw [k2 15 (by simp), g15] | rw [k 15 (by simp), g15]
  have h14 : (f .GPR)[14]! = P.spc := by rw [hgpr]; first | rw [k2 14 (by simp), g14] | rw [k 14 (by simp), g14]
  have h2 : (f .GPR)[2]!.setWidth 32 = u := by rw [hgpr]; first | rw [k2 2 (by simp), g 2 (by simp), hu'] | rw [k 2 (by simp), g 2 (by simp), hu']
  have h01 : x >>> 63#8 = 0#64 ∨ x >>> 63#8 = 1#64 := by bv_decide
  have hneg : (x >>> 63#8).toNat ≤ 1 := by rcases h01 with h | h <;> rw [h] <;> decide
  have hn : BitVec.ofNat 64 (x >>> 63#8).toNat = x >>> 63#8 := by rcases h01 with h | h <;> rw [h] <;> decide
  ihave H32 : ptsN (P.S + 32) (.own 1) rwPerm 8 (BitVec.ofNat 64 (x >>> 63#8).toNat) $$ [H32]
  · rw [hn]; iexact H32
  ihave Hsv : eSaves P $$ [S8 S16 S24 S32 S40 S48]
  · ihave S8 := ptsN_of_bytes $$ S8
    ihave S16 := ptsN_of_bytes $$ S16
    ihave S24 := ptsN_of_bytes $$ S24
    ihave S32 := ptsN_of_bytes $$ S32
    ihave S40 := ptsN_of_bytes $$ S40
    ihave S48 := ptsN_of_bytes $$ S48
    unfold eSaves; iframe
  rw [e13] at hrip
  split at hrip
  · rename_i hc
    have hnW : ¬ P.W := by
      rw [hWx]; rintro ⟨-, h⟩; exact h (fe_nan_bits hc)
    iapply (e_nan (zero := P.zero &&& a) hP hnW hcfg hrip h4 h15 h14 h2 hneg) $$ Hc Ht Hro Hm Hstr Hs H0 H8 [H12] H16 H24 H32 H40
      H48 H64 HD Hos Hk [HL HZ HWd] [Ht Hsv Hp Hra K Hbn]
    · iexists _; iexact H12
    · isplitl [HL]; · iexact HL
      isplitl [HZ]; · iexact HZ
      iexact HWd
    iapply e_exit hP $$ Ht [Hsv Hp Hra K] Hbn
    unfold eKeep; iframe
  · iapply (e_body (zero := P.zero &&& a) hP hcfg hrip h4 h15 h14 (up := u) (fun hw => by rw [hu']; exact (hWx.1 hw).1) hneg) $$
      Hc Ht Hro Hdot Hm Hs H0 H8 [H12] H16 H24 H32 H40 H48 H64 HD Hbn Hos Hk [HL HZ HWd] Hp Hsv Hra K
    · iexists _; iexact H12
    · isplitl [HL]; · iexact HL
      isplitl [HZ]; · iexact HZ
      iexact HWd

/-- `fmt_e_spec` with the 150 stack slots `fmt_e` needs (the interface's 148 are two short: the
NaN/infinity path calls `field` with the deepest stack). -/
theorem fmt_e_spec150 {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {acc : List Byte} {r : Nat} {left zero : BitVec 32} {width : BitVec 64} {prec : BitVec 32}
    {pm : Perm}
    (hcfg : Cfg f) (hrip : f .RIP = &fmt_e#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hpm : pm.r = true) (hr : eMax width prec ≤ r) (hr64 : r < 2 ^ 64) :
    ⊢ textCode -∗ □ bytesQ &"."#64 .discard pm [46] -∗ □ bytesQ &"--"+0x1#64 .discard pm [45] -∗
      □ eStrs pm -∗ □ padRo pm -∗ slots ((f .GPR)[4]! - 1200) 150 -∗ osIs os -∗
      sinkAt os (f .GPR)[7]! acc r -∗ specAt (f .GPR)[6]! left zero width -∗
      ptsN ((f .GPR)[6]! + 16) (.own 1) rwPerm 4 prec -∗ bnAt eBn -∗ anyBytes eDig 780 -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(∃ os' out zero',
        ⌜SameFds os os' ∧ out.length ≤ eMax width prec ∧ (EWant f → (101#8 : Byte) ∈ out)⌝ ∗
        slots ((f .GPR)[4]! - 1200) 150 ∗ osIs os' ∗ sinkAt os' (f .GPR)[7]! (acc ++ out) (r - out.length) ∗
        specAt (f .GPR)[6]! left zero' width ∗ ptsN ((f .GPR)[6]! + 16) (.own 1) rwPerm 4 prec ∗
        bnAt eBn ∗ anyBytes eDig 780)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} :=
  e_main (P := ⟨E, Φ, ra, dq', pm', f .GPR, os, acc, r, left, zero, width, prec, pm, EWant f⟩)
    ⟨hpr', hal, hpm, hr, hr64⟩ hcfg hrip rfl rfl

end SafeJIT.X86.Sep
