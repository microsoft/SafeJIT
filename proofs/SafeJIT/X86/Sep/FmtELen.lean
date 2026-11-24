/-
`fmt_e`: the leading spaces (`0x40934a`) and the length check (`0x409026`).
-/
import SafeJIT.X86.Sep.FmtESign

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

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

omit G in
theorem fe_bytesOf_4_4 (a b : BitVec 32) : bytesOf 4 a ++ bytesOf 4 b = bytesOf 8 (b ++ a) := by
  simp only [bytesOf, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

omit G in
theorem fe_append_ne_zero {a b : BitVec 32} (h : ¬(a = 0 ∧ b = 0)) : BitVec.ofBool (b ++ a == 0) = 0#1 := by
  have : (b ++ a == 0) = false := by
    rw [beq_eq_false_iff_ne]; intro h'; apply h; constructor <;> bv_decide
  rw [this]; rfl

set_option maxHeartbeats 8000000 in
/-- `0x40934a`: the leading spaces (`fl` of them), then the sign. -/
theorem e_sp1 {P : EP} (hP : EOk P) {Pn neg nt fl nd : Nat} {w : List Byte} (hw : EW P nt w) {f : Regs}
    {os : OS} {acc : List Byte} {r B : Nat} {zero : BitVec 32} (hcfg : Cfg f) (hrip : f .RIP = 0x40934a#64)
    (h4 : (f .GPR)[4]! = P.S) (h15 : (f .GPR)[15]! = P.o) (h14 : (f .GPR)[14]! = P.spc)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 Pn) (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 nd)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 fl) (hfl : 0 < fl) (hl : P.left = 0) (hz : zero = 0)
    (hneg : neg ≤ 1) (hnd : nd ≤ 780) (hPn : Pn < 2 ^ 31)
    (hB : fl + neg + eLen Pn nt ≤ B) (hBr : B ≤ r) (hr : r < 2 ^ 64) :
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ □ bytesQ &"."#64 .discard P.pm [46] -∗
      □ bytesQ &"--"+0x1#64 .discard P.pm [45] -∗ eOR P Pn neg nt w -∗ osIs os -∗
      sinkAt os P.o acc r -∗ specAt P.spc P.left zero P.width -∗ eEnd P B P.W os acc r -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  iintro #Hc #Ht #Hro #Hdot #Hm ⟨Hs, HR, H8, H16, H28, H32, H40, H48, H64, HD⟩ Hos Hk HS K
  simp only [eLen] at hB
  ihave #⟨Hs1, -⟩ := Hro
  generalize hZ0 : f .ZMM = Z0 at *
  generalize hG : f .GPR = G0 at *
  xstep Hc with Hs1 (v := leBytes 16 fun j => (List.replicate 16 (32 : Byte)).getD j 0)
  all_goals try (simpa using hdat.load hfit (n := 16) (off := 0) (by simp))
  all_goals try (simpa using hdat.readable hfit hP.pm (n := 16) (off := 0) (by simp))
  rw [spc16_le] at hzmm
  xstep Hc
  xstep Hc
  have hx : ((f .ZMM)[0]!).extractLsb' 0 128 = spc16 := by rw [hzmm]; exact xmm0_lo _ (by decide) _
  clear hzmm
  iapply (e_fill hP spc16_bytes (pc := 0x40935a#64) (.inl rfl) hcfg hrip (by pfxreg; exact h4) hx)
    $$ Hc H64
  iintro %f2 %⟨hcfg2, hrip2, hgpr2⟩ Hbuf
  rw [hgpr] at hgpr2
  simp only [BitVec.reduceAdd] at hrip2
  clear hx
  xstep Hc
  have k12 : (f2 .GPR)[12]! = BitVec.ofNat 64 Pn := by pfxreg; exact h12
  have k13 : (f2 .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 nd := by pfxreg; exact h13
  have k14 : (f2 .GPR)[14]! = P.spc := by pfxreg; exact h14
  have k5 : (f2 .GPR)[5]! = BitVec.ofNat 64 fl := by pfxreg; exact h5
  iapply (epadA_all (P := P) (G0 := f2 .GPR) (c := 32) (.inl rfl) (fl / 32 + 1) fl hfl (by omega) (by omega)
    os acc r f2 (by omega) hcfg hrip (by pfxreg; exact h4) (by pfxreg; exact h15) (by pfxreg; rw [h4]; rfl)
    (by pfxreg; exact h5) (fun _ _ => rfl)) $$ Hc Ht Hs H8 H16 Hbuf Hos Hk
  iintro %f' %os' %⟨hc', hr', h4', h15', -, hK, hs'⟩ Hs H8 H16 Hbuf Hos Hk
  have hE' := eEnd_step (P := P) (acc1 := acc) (r1 := r) (d := List.replicate fl 32) (B' := B - fl)
    (W := P.W) (W' := P.W) (B := B) hs' (by simp; omega) (fun h => .inl h)
  simp only [List.length_replicate] at hE'
  ihave K := hE' $$ K
  ihave Hbuf := anyBytes_of (n := 32) (by simp) $$ Hbuf
  iapply (e_sign hP (fl := fl) (nd := nd) hw hc' hr' h4' h15' ((hK 14 (by simp)).trans k14)
    ((hK 12 (by simp)).trans k12) (by rw [hK 13 (by simp)]; exact k13) ((hK 5 (by simp)).trans k5)
    hneg hnd hPn (B := B - fl) (by rw [if_pos (show P.left = 0 ∧ zero = 0 from ⟨hl, hz⟩)]; simp only [eLen]; omega)
    (by omega) (by omega)) $$
    Hc Ht Hro Hdot Hm [Hs HR H8 H16 H28 H32 H40 H48 Hbuf HD] Hos Hk HS K
  · unfold eOR; iframe

set_option maxHeartbeats 8000000 in
/-- `0x409026`: store the last exponent digits, compute the length and the padding, then the leading
spaces or the sign. -/
theorem e_len {P : EP} (hP : EOk P) {Pn neg nt nd a s : Nat} {c d : Byte} {w0 : List Byte}
    (hw : EW P nt ((w0.set (8 + a) c).set (8 + s) d)) (hw0 : w0.length = 16) (ha : a < 8) (hs : s < 8)
    {f : Regs} {os : OS} {acc : List Byte} {r B : Nat} {zero : BitVec 32} (hcfg : Cfg f)
    (hrip : f .RIP = 0x409026#64)
    (h4 : (f .GPR)[4]! = P.S) (h15 : (f .GPR)[15]! = P.o) (h14 : (f .GPR)[14]! = P.spc)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 Pn) (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 nd)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 a) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 s)
    (h1 : (f .GPR)[1]!.setWidth 8 = c) (h2 : (f .GPR)[2]!.setWidth 8 = d)
    (hneg : neg ≤ 1) (hnd : nd ≤ 780) (hPn : Pn < 2 ^ 31)
    (hB : neg + eLen Pn nt ≤ B) (hBw : P.width.toNat ≤ B) (hBr : B ≤ r) (hr : r < 2 ^ 64) :
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ □ bytesQ &"."#64 .discard P.pm [46] -∗
      □ bytesQ &"--"+0x1#64 .discard P.pm [45] -∗ eOR P Pn neg nt w0 -∗ osIs os -∗
      sinkAt os P.o acc r -∗ specAt P.spc P.left zero P.width -∗ eEnd P B P.W os acc r -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  iintro #Hc #Ht #Hro #Hdot #Hm ⟨Hs, HR, H8, H16, H28, H32, H40, H48, H64, HD⟩ Hos Hk ⟨HL, HZ, HW⟩ K
  simp only [eLen] at hB
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 4 (P.S + 28) _]
  xstep Hc with H28 (v := BitVec.ofNat 32 Pn)
  all_goals try rw [h4, show P.S + 28#64 = P.S + 28 by bv_omega]
  all_goals try (simpa using (huser 0 (by simp [bytesOf])).canonical)
  all_goals try exact hdat.loadW hfit
  all_goals try (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  rw [ptsN_eq_bytes 8 (P.spc + 8) _]
  xstep Hc with HW (v := P.width)
  all_goals try rw [h14]
  all_goals try mside
  have hk1 : 8 + a < w0.length := by omega
  have ad1 : G0[4]! + G0[0]! + 56#64 = P.S + 48 + BitVec.ofNat 64 (8 + a) := by
    rw [h4, h0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  xstep Hc with H48 writes (w0.set (8 + a) c)
  all_goals try rw [ad1]
  all_goals try rw [h1]
  all_goals try exact (huser _ hk1).canonical
  all_goals try exact hdat.readable hfit rfl (by omega)
  all_goals try exact hdat.writable hfit rfl (by omega)
  all_goals try exact writes_store1 hk1 _
  all_goals try exact hdat.store1 (by omega) hk1 _
  xstep Hc
  have hk2 : 8 + s < (w0.set (8 + a) c).length := by simp; omega
  have ad2 : G0[4]! + G0[6]! + 56#64 = P.S + 48 + BitVec.ofNat 64 (8 + s) := by
    rw [h4, h6]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  xstep Hc with H48 writes ((w0.set (8 + a) c).set (8 + s) d)
  all_goals try rw [ad2]
  all_goals try rw [h2]
  all_goals try exact (huser _ hk2).canonical
  all_goals try exact hdat.readable hfit rfl (by omega)
  all_goals try exact hdat.writable hfit rfl (by omega)
  all_goals try exact writes_store1 hk2 _
  all_goals try exact hdat.store1 (by omega) hk2 _
  xstep Hc
  rw [ptsN_eq_bytes 8 (P.S + 40) _]
  xstep Hc with H40 (v := BitVec.ofNat 64 nt)
  all_goals try rw [h4]
  all_goals try mside
  have hr8 : gpr32 f 8 = BitVec.ofNat 32 Pn := by simp [gpr32, hgpr]
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (P.S + 32) _]
  xstep Hc with H32 (v := BitVec.ofNat 64 neg)
  all_goals try rw [h4]
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have hnt := hw.nt8
  have hd : (if BitVec.ofBool (BitVec.ofNat 32 Pn == 0) = 1#1 then 0#64 else G0[12]! + 1#64) =
      BitVec.ofNat 64 (if Pn = 0 then 0 else Pn + 1) := by
    rw [h12]
    by_cases hp : Pn = 0
    · subst hp; rfl
    · have hz : (BitVec.ofNat 32 Pn == 0) = false :=
        beq_eq_false_iff_ne.mpr (fun h' => by have := congrArg BitVec.toNat h'; simp at this; omega)
      rw [hz, if_neg (by decide), if_neg hp, BitVec.ofNat_add]
  have hL : BitVec.ofNat 64 neg + BitVec.ofNat 64 nt + 1#64 + BitVec.ofNat 64 (if Pn = 0 then 0 else Pn + 1) =
      BitVec.ofNat 64 (neg + (1 + (if Pn = 0 then 0 else Pn + 1) + nt)) := by
    have : (if Pn = 0 then 0 else Pn + 1) < 2 ^ 32 := by split <;> omega
    generalize (if Pn = 0 then 0 else Pn + 1) = q at *
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  rw [hr8, hd, hL] at hrip
  rw [hr8, hd, hL] at hgpr
  generalize hLd : neg + (1 + (if Pn = 0 then 0 else Pn + 1) + nt) = L at *
  have hu : (BitVec.ofNat 64 L).usubOverflow P.width = decide (L < P.width.toNat) := by
    simp only [BitVec.usubOverflow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show L < 2 ^ 64 by omega)]
  rw [hu] at hrip
  have hw0' : ((w0.set (8 + a) c).set (8 + s) d).length = 16 := by simp [hw0]
  by_cases hlt : L < P.width.toNat
  · rw [if_pos (by simp [hlt])] at hrip
    xstep Hc
    ihave HLZ : bytesQ P.spc (.own 1) rwPerm (bytesOf 8 (zero ++ P.left)) $$ [HL HZ]
    · rw [← fe_bytesOf_4_4]; iapply (bytesQ_append (bytesOf 4 P.left) (bytesOf 4 zero) P.spc).2
      rw [bytesOf_length, ← ptsN_eq_bytes, ← ptsN_eq_bytes, show P.spc + BitVec.ofNat 64 4 = P.spc + 4 by rfl]
      iframe
    xstep Hc with HLZ (v := zero ++ P.left)
    all_goals try rw [h14]
    all_goals try mside
    xstep Hc
    ihave ⟨HL, HZ⟩ := (bytesQ_append (bytesOf 4 P.left) (bytesOf 4 zero) P.spc).1 $$ [HLZ]
    · rw [fe_bytesOf_4_4]; iexact HLZ
    rw [bytesOf_length, show P.spc + BitVec.ofNat 64 4 = P.spc + 4 by rfl, ← ptsN_eq_bytes 4 P.spc P.left,
      ← ptsN_eq_bytes 4 (P.spc + 4) zero]
    ihave H28 := ptsN_of_bytes $$ H28
    ihave H32 := ptsN_of_bytes $$ H32
    ihave H40 := ptsN_of_bytes $$ H40
    ihave HS : specAt P.spc P.left zero P.width $$ [HL HZ HW]
    · rw [← ptsN_eq_bytes]; unfold specAt; iframe
    have k5 : (f .GPR)[5]! = BitVec.ofNat 64 (P.width.toNat - L) := by
      pfxreg; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
    by_cases hlz : P.left = 0 ∧ zero = 0
    · rw [hlz.1, hlz.2, if_neg (by decide)] at hrip
      iapply (e_sp1 hP (fl := P.width.toNat - L) (nd := nd) hw hcfg hrip (by pfxreg; exact h4) (by pfxreg; exact h15)
        (by pfxreg; exact h14) (by pfxreg; exact h12) (by pfxreg; exact h13) k5 (by omega) hlz.1 hlz.2 hneg hnd hPn
        (by simp only [eLen]; generalize (if Pn = 0 then 0 else Pn + 1) = q at *; omega) hBr hr) $$
        Hc Ht Hro Hdot Hm [Hs HR H8 H16 H28 H32 H40 H48 H64 HD] Hos Hk HS K
      · unfold eOR; iframe
    · split at hrip
      rotate_left
      · next h => exact absurd (fe_append_ne_zero hlz) h
      iapply (e_sign hP (fl := P.width.toNat - L) (nd := nd) hw hcfg hrip (by pfxreg; exact h4) (by pfxreg; exact h15)
        (by pfxreg; exact h14) (by pfxreg; exact h12) (by pfxreg; exact h13) k5 hneg hnd hPn
        (by simp only [eLen]; rw [if_neg hlz]; generalize (if Pn = 0 then 0 else Pn + 1) = q at *; omega) hBr hr) $$
        Hc Ht Hro Hdot Hm [Hs HR H8 H16 H28 H32 H40 H48 H64 HD] Hos Hk HS K
      · unfold eOR; iframe
  · rw [if_neg (by simp [hlt])] at hrip
    xstep Hc
    ihave H28 := ptsN_of_bytes $$ H28
    ihave H32 := ptsN_of_bytes $$ H32
    ihave H40 := ptsN_of_bytes $$ H40
    ihave HS : specAt P.spc P.left zero P.width $$ [HL HZ HW]
    · rw [← ptsN_eq_bytes]; unfold specAt; iframe
    iapply (e_sign hP (fl := 0) (nd := nd) hw hcfg hrip (by pfxreg; exact h4) (by pfxreg; exact h15)
      (by pfxreg; exact h14) (by pfxreg; exact h12) (by pfxreg; exact h13) (by pfxreg) hneg hnd hPn
      (by simp only [eLen]; rw [hLd]; split <;> omega) hBr hr) $$
      Hc Ht Hro Hdot Hm [Hs HR H8 H16 H28 H32 H40 H48 H64 HD] Hos Hk HS K
    · unfold eOR; iframe

end SafeJIT.X86.Sep
