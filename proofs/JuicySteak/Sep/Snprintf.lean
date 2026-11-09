import JuicySteak.Sep.Vfprintf

/-! # Separation-logic `snprintf` and `sprintf`

Both build a buffer-mode sink on their stack, run `__fmt` and NUL-terminate the buffer.  Half of
the sink's `FILE *`, `buf` and `cap` fields stay with the caller, so their values are known again
after `__fmt` returns. -/

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

set_option linter.unusedSectionVars false


/-- The register arguments of `snprintf(buf, cap, fmt, …)`. -/
abbrev snArgs (x : Nat → BitVec 64) : List (BitVec 64) := [x 13, x 14, x 15, x 16, x 17]

/-- `buf` (`ws`) after `snprintf(buf, cap, …)` formatted `out`: its first `cap - 1` bytes, then NUL. -/
def SnOut (cap : Nat) (out ws : List Byte) : Prop :=
  ws.length = cap ∧ (∀ j, j < out.length → j < cap - 1 → ws.getD j 0 = out.getD j 0) ∧
    ws.getD (min out.length (cap - 1)) 0 = 0

/-- What the `printf` family returns after emitting `n` bytes. -/
def pfRet (n : Nat) : BitVec 64 := if 0x7fffffff < n then 0xffffffffffffffff#64 else BitVec.ofNat 64 n

section snk
variable (x f : Nat → BitVec 64) (os : OS) (m : Nat) (dqf : DFrac) (pf : Perm) (fs : List Byte)
  (ss : List StrR) (Φ : Byte → IP)

/-- The continuation of `snprintf`. -/
abbrev snK : IP :=
  iprop(∀ os' x' f' out ws, ⌜Clobbers x x' callerSaved ∧ FAg f f' ∧ SameFds os os' ∧ out.length ≤ m ∧
      (EObA fs (snArgs x) → (101#8 : Byte) ∈ out) ∧ SnOut (x 11).toNat out ws ∧ x' 10 = pfRet out.length⌝ -∗
    slots (x 2 - 1328) 166 -∗ osIs os' -∗ bytesAt (x 10) rwPerm ws -∗ bytesQ (x 12) dqf pf (fs ++ [0]) -∗
    strsAt ss -∗ bnAt eBn -∗ anyBytes eDig 780 -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

/-- The continuation of `sprintf`. -/
abbrev spK : IP :=
  iprop(∀ os' x' f' out ws, ⌜Clobbers x x' callerSaved ∧ FAg f f' ∧ SameFds os os' ∧ out.length ≤ m ∧
      (EObA fs (regArgs x) → (101#8 : Byte) ∈ out) ∧ SnOut (m + 1) out ws ∧ x' 10 = pfRet out.length⌝ -∗
    slots (x 2 - 1328) 166 -∗ osIs os' -∗ bytesAt (x 10) rwPerm ws -∗ bytesQ (x 11) dqf pf (fs ++ [0]) -∗
    strsAt ss -∗ bnAt eBn -∗ anyBytes eDig 780 -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

end snk

omit G in
theorem snOut_set {cap : Nat} {out ws rest : List Byte} (hws : ws.length = cap - 1)
    (hl : (ws ++ rest).length = cap) (hc : cap ≠ 0)
    (hpre : ∀ j, j < out.length → j < cap - 1 → ws.getD j 0 = out.getD j 0) :
    SnOut cap out ((ws ++ rest).set (min out.length (cap - 1)) 0) := by
  refine ⟨by simp only [List.length_set]; exact hl, fun j hj hjc => ?_, ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD, hpre j hj hjc]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl

omit G in
theorem pfRet_eq {n : Nat} (hn : n < 2 ^ 64) :
    pfRet n = if 18446744071562067968#64 ^^^ 18446744073709551615#64 < BitVec.ofNat 64 n then
      18446744073709551615#64 else BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n)) := by
  unfold pfRet
  have hx : (18446744071562067968#64 ^^^ 18446744073709551615#64) = 0x7fffffff#64 := by decide
  rw [hx]
  by_cases h : 0x7fffffff < n
  · rw [if_pos h, if_pos (by bv_omega)]
  · rw [if_neg h, if_neg (by bv_omega)]
    have h' : BitVec.ofNat 64 n ≤ 0x7fffffff#64 := by bv_omega
    generalize BitVec.ofNat 64 n = L at *
    bv_decide

theorem slots_cons {a b : Addr} {k : Nat} {w : BitVec 64} (h : a + 8 = b) :
    ptsN a (.own 1) rwPerm 8 w ∗ slots b k ⊢ slots a (k + 1) := by
  subst h; simp only [slots]; iintro ⟨H, Hs⟩; isplitl [H]; · iexists _; iexact H
  iexact Hs

section snp
variable {x f : Nat → BitVec 64} {os : OS} {m : Nat} {dqf : DFrac} {pf : Perm} {fs : List Byte}
  {ss : List StrR} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
/-- `snprintf(buf, cap, fmt, …)` (`4000c4b0`) with `cap ≠ 0` and at most five variadic arguments. -/
theorem snprintf_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hpf : pf.r = true) (h0 : 0 ∉ fs)
    (hfs : fs.length < 2 ^ 64) (pm : Perm) (hpm : pm.r = true)
    (hV : ∃ mr, FmtS fs (snArgs x) ss mr ∧ mr ≤ m) (hcap : x 11 ≠ 0) (hmc : m + (x 11).toNat + 1 < 2 ^ 64)
    (hsl : 1328 ≤ (x 2).toNat) {ws0 : List Byte} (hws0 : ws0.length = (x 11).toNat) :
    ⊢ textCode -∗ □ fmtRo pm -∗ slots (x 2 - 1328) 166 -∗ osIs os -∗ bytesAt (x 10) rwPerm ws0 -∗
      bytesQ (x 12) dqf pf (fs ++ [0]) -∗ strsAt ss -∗ bnAt eBn -∗ anyBytes eDig 780 -∗
      snK x f os m dqf pf fs ss Φ -∗ WP (AExpr.run ⟨&snprintf#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #HR Hs Hos HW HB HSs Hbn Hd K
  ihave ⟨HS, Hs⟩ := (slots_split (a := x 2 - 1328) (b := x 2 - 128) 150 16 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w2, H2⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w4, H4⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w5, H5⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w6, H6⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w7, H7⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w8, H8⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w9, H9⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w10, H10⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w11, H11⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w12, H12⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w13, H13⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w14, H14⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w15, H15⟩, -⟩ := slots_succ.1 $$ Hs
  rw [show x 2 - 128 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 8 from by bv_omega]
  rw [show x 2 - 128 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 16 from by bv_omega]
  rw [show x 2 - 128 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 24 from by bv_omega]
  rw [show x 2 - 128 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 32 from by bv_omega]
  rw [show x 2 - 128 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 40 from by bv_omega]
  rw [show x 2 - 128 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 48 from by bv_omega]
  rw [show x 2 - 128 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 56 from by bv_omega]
  rw [show x 2 - 128 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 64 from by bv_omega]
  rw [show x 2 - 128 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 72 from by bv_omega]
  rw [show x 2 - 128 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 80 from by bv_omega]
  rw [show x 2 - 128 + 8 + 8 + 8 + 8 + 8 = x 2 - 88 from by bv_omega]
  rw [show x 2 - 128 + 8 + 8 + 8 + 8 = x 2 - 96 from by bv_omega]
  rw [show x 2 - 128 + 8 + 8 + 8 = x 2 - 104 from by bv_omega]
  rw [show x 2 - 128 + 8 + 8 = x 2 - 112 from by bv_omega]
  rw [show x 2 - 128 + 8 = x 2 - 120 from by bv_omega]
  sl_step Hc
  sl_step Hc with H8
  sl_step Hc with H7
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with H13
  sl_step Hc with H9
  sl_step Hc with H11
  sl_step Hc with H12
  sl_step Hc with H14
  sl_step Hc with H15
  sl_step Hc with H1
  sl_step Hc with H2
  sl_step Hc with H3
  sl_step Hc with H4
  sl_step Hc with H5
  sl_step Hc
  sl_regs y hy
  have e2 : y 2 = x 2 - 128 := by rw [← hy]; sl_simp; bv_omega
  have e10 : y 10 = x 2 - 112 := by rw [← hy]; sl_simp; bv_omega
  have e11 : y 11 = x 12 := by rw [← hy]; sl_simp
  have e12 : y 12 = x 2 - 40 := by rw [← hy]; sl_simp; bv_omega
  have e1 : y 1 = &snprintf+0x50#64 := by rw [← hy]; sl_simp
  have hcn : (x 11).toNat ≠ 0 := fun h => hcap (BitVec.eq_of_toNat_eq (by simpa using h))
  have P := fmt_spec (x := y) (f := f) (os := os) (acc := []) (r := m + (x 11).toNat) (m := m) (dqf := dqf)
    (pf := pf) (fs := fs) (dqa := .own 1) (pa := rwPerm) (args := snArgs x) (ss := ss) (Φ := Φ)
    (by rw [← hy]; sl_simp) (by rw [e2]; bv_omega) (by rw [e12]; bv_omega) hpf rfl h0 (by omega) (by omega)
    hfs pm hpm hV
  simp only [fmtK] at P
  rw [e1, e2, e10, e11, e12] at P
  simp only [BitVec.reduceAnd] at P
  ihave ⟨HWa, HWb⟩ := (bytesQ_split ws0 ((x 11).toNat - 1) (x 10)).1 $$ HW
  ihave ⟨H2a, H2b⟩ := (ptsN_halves 8 _ _).1 $$ H2
  ihave ⟨H3a, H3b⟩ := (ptsN_halves 8 _ _).1 $$ H3
  ihave ⟨H4a, H4b⟩ := (ptsN_halves 8 _ _).1 $$ H4
  ihave HS := slots_mv (b := x 2 - 128 - 1200) (by bv_omega) $$ HS
  iapply P $$ Hc HR HS Hos [H2a H3a H4a H5 HWa] HB [H11 H12 H13 H14 H15] HSs Hbn Hd
  · unfold sinkAt
    rw [show x 2 - 112 + 8 = x 2 - 104 from by bv_omega, show x 2 - 104 + 8 = x 2 - 96 from by bv_omega,
      show x 2 - 96 + 8 = x 2 - 88 from by bv_omega]
    isplitr; · ipureintro; constructor <;> bv_omega
    iexists 0
    isplitl [H2a]; · iexact H2a
    isplitl [H5]; · iexact H5
    ileft
    isplitr; · ipureintro; rfl
    iexists x 10; iexists x 11; iexists ws0.take ((x 11).toNat - 1)
    rw [show x 2 - 112 + 8 = x 2 - 104 from by bv_omega, show x 2 - 104 + 8 = x 2 - 96 from by bv_omega]
    isplitl [H3a]; · iexact H3a
    isplitl [H4a]; · iexact H4a
    isplitr
    · ipureintro; refine ⟨by simp; omega, by simp; omega, fun j h _ => by simp at h⟩
    iexact HWa
  · simp only [argsAt]
    rw [show x 2 - 40 + 8 = x 2 - 32 from by bv_omega, show x 2 - 32 + 8 = x 2 - 24 from by bv_omega,
      show x 2 - 24 + 8 = x 2 - 16 from by bv_omega, show x 2 - 16 + 8 = x 2 - 8 from by bv_omega]
    iframe H11 H12 H13 H14 H15
  iintro %os' %x' %f' %out %⟨hcl, hfa, hsf, hlen, hE⟩ HS Hos Hk HB HA HSs Hbn Hd
  unfold sinkAt
  icases Hk with ⟨%-, %fp, Hfp, Hlen, HT⟩
  ihave %efp := ptsN_agree 8 _ _ _ $$ [$H2b $Hfp]
  subst efp
  icases HT with (⟨%-, %buf, %cap, %ws, Hbuf, Hcap, %⟨hl1, hws, hpre⟩, Hws⟩ | ⟨%h, -⟩)
  rotate_left
  · exact absurd rfl h
  rw [show x 2 - 112 + 8 = x 2 - 104 from by bv_omega, show x 2 - 104 + 8 = x 2 - 96 from by bv_omega,
    show x 2 - 96 + 8 = x 2 - 88 from by bv_omega]
  ihave %eb := ptsN_agree 8 _ _ _ $$ [$H3b $Hbuf]
  ihave %ec := ptsN_agree 8 _ _ _ $$ [$H4b $Hcap]
  subst eb ec
  ihave H2 := (ptsN_halves 8 _ _).2 $$ [$H2b $Hfp]
  ihave H3 := (ptsN_halves 8 _ _).2 $$ [$H3b $Hbuf]
  ihave H4 := (ptsN_halves 8 _ _).2 $$ [$H4b $Hcap]
  have hx' : Clobbers x x' (1 :: 2 :: 8 :: 9 :: callerSaved) :=
    Clobbers.trans (by rw [← hy]; unfold callerSaved; clobbers) (hcl.mono fun j h => by
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega)
  have e2' : x' 2 = x 2 - 128 := (hcl 2 (by decide)).trans e2
  have e8' : x' 8 = x 11 := (hcl 8 (by decide)).trans (by rw [← hy]; sl_simp)
  have e9' : x' 9 = x 10 := (hcl 9 (by decide)).trans (by rw [← hy]; sl_simp)
  have hx0' : x' 0 = 0 := (hx' 0 (by decide)).trans hx0
  simp only [List.nil_append] at hws hpre ⊢
  sl_step Hc with Hlen
  have hwsl : ws.length = (x 11).toNat - 1 := by rw [hws]; omega
  rw [show min ((x 11).toNat - 1) ws0.length = ws.length from by omega]
  ihave HW := (bytesQ_append ws _ (x 10)).2 $$ [$Hws $HWb]
  have hWl : (ws ++ ws0.drop ((x 11).toNat - 1)).length = (x 11).toNat := by simp; omega
  ihave ⟨Hb, Hw⟩ := bytesQ_write _ (min out.length ((x 11).toNat - 1)) (x 10) (by omega) $$ HW
  sl_step Hc
  sl_cases hc0
  · exfalso; apply hcap; simpa [e8'] using hc0
  sl_step Hc
  sl_step Hc
  sl_cases hc1
  case' pos => sl_step Hc; sl_step Hc
  all_goals
    sl_step Hc
    sl_step Hc with Hb
    ihave HW := Hw $$ %0 Hb
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_cases hc2
    case' pos => sl_step Hc; sl_step Hc
    case' neg => sl_step Hc
    all_goals
      sl_step Hc with H9
      sl_step Hc with H8
      sl_step Hc with H7
      sl_step Hc
      sl_step Hc
      simp only [snK]
      simp only [argsAt]
      icases HA with ⟨A1, A2, A3, A4, A5, -⟩
      rw [show x 2 - 40 + 8 = x 2 - 32 from by bv_omega, show x 2 - 32 + 8 = x 2 - 24 from by bv_omega,
        show x 2 - 24 + 8 = x 2 - 16 from by bv_omega, show x 2 - 16 + 8 = x 2 - 8 from by bv_omega]
      sl_regs z hz
      iapply K $$ %os' %z %f' %out %((ws ++ ws0.drop ((x 11).toNat - 1)).set (min out.length ((x 11).toNat - 1)) 0) [] [HS H0 H1 H2 H3 H4 Hlen H6 H7 H8 H9 H10 A1 A2 A3 A4 A5] Hos [HW] HB HSs
        Hbn Hd
      · ipureintro
        refine ⟨by rw [← hz]; restore_clob hx', hfa, hsf, hlen, hE, snOut_set hwsl hWl hcn hpre, ?_⟩
        rw [← hz, pfRet_eq (by omega)]; sl_simp
        first | rw [if_pos hc2] | rw [if_neg hc2]
      · ihave HS := slots_mv (b := x 2 - 1328) (by bv_omega) $$ HS
        iapply (slots_split (a := x 2 - 1328) (b := x 2 - 128) 150 16 (by bv_omega)).2
        isplitl [HS]; · iexact HS
        iapply slots_cons (b := x 2 - 120) (by bv_omega); isplitl [H0]; · iexact H0
        iapply slots_cons (b := x 2 - 112) (by bv_omega); isplitl [H1]; · iexact H1
        iapply slots_cons (b := x 2 - 104) (by bv_omega); isplitl [H2]; · iexact H2
        iapply slots_cons (b := x 2 - 96) (by bv_omega); isplitl [H3]; · iexact H3
        iapply slots_cons (b := x 2 - 88) (by bv_omega); isplitl [H4]; · iexact H4
        iapply slots_cons (b := x 2 - 80) (by bv_omega); isplitl [Hlen]; · iexact Hlen
        iapply slots_cons (b := x 2 - 72) (by bv_omega); isplitl [H6]; · iexact H6
        iapply slots_cons (b := x 2 - 64) (by bv_omega); isplitl [H7]; · iexact H7
        iapply slots_cons (b := x 2 - 56) (by bv_omega); isplitl [H8]; · iexact H8
        iapply slots_cons (b := x 2 - 48) (by bv_omega); isplitl [H9]; · iexact H9
        iapply slots_cons (b := x 2 - 40) (by bv_omega); isplitl [H10]; · iexact H10
        iapply slots_cons (b := x 2 - 32) (by bv_omega); isplitl [A1]; · iexact A1
        iapply slots_cons (b := x 2 - 24) (by bv_omega); isplitl [A2]; · iexact A2
        iapply slots_cons (b := x 2 - 16) (by bv_omega); isplitl [A3]; · iexact A3
        iapply slots_cons (b := x 2 - 8) (by bv_omega); isplitl [A4]; · iexact A4
        iapply slots_cons (b := x 2) (by bv_omega); isplitl [A5]; · iexact A5
        iempintro
      · iexact HW

end snp

section spp
variable {x f : Nat → BitVec 64} {os : OS} {m : Nat} {dqf : DFrac} {pf : Perm} {fs : List Byte}
  {ss : List StrR} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
/-- `sprintf(buf, fmt, …)` (`4000c54c`) emitting at most `m` bytes, with register arguments. -/
theorem sprintf_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hpf : pf.r = true) (h0 : 0 ∉ fs)
    (hfs : fs.length < 2 ^ 64) (pm : Perm) (hpm : pm.r = true)
    (hV : ∃ mr, FmtS fs (regArgs x) ss mr ∧ mr ≤ m) (hm : m + 2 < 2 ^ 64)
    (hsl : 1328 ≤ (x 2).toNat) {ws0 : List Byte} (hws0 : ws0.length = m + 1) :
    ⊢ textCode -∗ □ fmtRo pm -∗ slots (x 2 - 1328) 166 -∗ osIs os -∗ bytesAt (x 10) rwPerm ws0 -∗
      bytesQ (x 11) dqf pf (fs ++ [0]) -∗ strsAt ss -∗ bnAt eBn -∗ anyBytes eDig 780 -∗
      spK x f os m dqf pf fs ss Φ -∗ WP (AExpr.run ⟨&sprintf#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #HR Hs Hos HW HB HSs Hbn Hd K
  ihave ⟨HS, Hs⟩ := (slots_split (a := x 2 - 1328) (b := x 2 - 128) 150 16 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w2, H2⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w4, H4⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w5, H5⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w6, H6⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w7, H7⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w8, H8⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w9, H9⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w10, H10⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w11, H11⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w12, H12⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w13, H13⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w14, H14⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w15, H15⟩, -⟩ := slots_succ.1 $$ Hs
  rw [show x 2 - 128 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 8 from by bv_omega]
  rw [show x 2 - 128 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 16 from by bv_omega]
  rw [show x 2 - 128 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 24 from by bv_omega]
  rw [show x 2 - 128 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 32 from by bv_omega]
  rw [show x 2 - 128 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 40 from by bv_omega]
  rw [show x 2 - 128 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 48 from by bv_omega]
  rw [show x 2 - 128 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 56 from by bv_omega]
  rw [show x 2 - 128 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 64 from by bv_omega]
  rw [show x 2 - 128 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 72 from by bv_omega]
  rw [show x 2 - 128 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 80 from by bv_omega]
  rw [show x 2 - 128 + 8 + 8 + 8 + 8 + 8 = x 2 - 88 from by bv_omega]
  rw [show x 2 - 128 + 8 + 8 + 8 + 8 = x 2 - 96 from by bv_omega]
  rw [show x 2 - 128 + 8 + 8 + 8 = x 2 - 104 from by bv_omega]
  rw [show x 2 - 128 + 8 + 8 = x 2 - 112 from by bv_omega]
  rw [show x 2 - 128 + 8 = x 2 - 120 from by bv_omega]
  sl_step Hc
  sl_step Hc
  sl_step Hc with H8
  sl_step Hc with H7
  sl_step Hc
  sl_step Hc with H10
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with H13
  sl_step Hc with H9
  sl_step Hc with H11
  sl_step Hc with H12
  sl_step Hc with H14
  sl_step Hc with H15
  sl_step Hc with H1
  sl_step Hc with H2
  sl_step Hc with H3
  sl_step Hc with H4
  sl_step Hc with H5
  sl_step Hc
  sl_regs y hy
  have e2 : y 2 = x 2 - 128 := by rw [← hy]; sl_simp; bv_omega
  have e10 : y 10 = x 2 - 112 := by rw [← hy]; sl_simp; bv_omega
  have e11 : y 11 = x 11 := by rw [← hy]; sl_simp
  have e12 : y 12 = x 2 - 48 := by rw [← hy]; sl_simp; bv_omega
  have e1 : y 1 = &sprintf+0x54#64 := by rw [← hy]; sl_simp
  have P := fmt_spec (x := y) (f := f) (os := os) (acc := []) (r := m) (m := m) (dqf := dqf)
    (pf := pf) (fs := fs) (dqa := .own 1) (pa := rwPerm) (args := regArgs x) (ss := ss) (Φ := Φ)
    (by rw [← hy]; sl_simp) (by rw [e2]; bv_omega) (by rw [e12]; bv_omega) hpf rfl h0 (Nat.le_refl _) (by omega)
    hfs pm hpm hV
  simp only [fmtK] at P
  rw [e1, e2, e10, e11, e12] at P
  simp only [BitVec.reduceAnd] at P
  ihave ⟨HWa, HWb⟩ := (bytesQ_split ws0 m (x 10)).1 $$ HW
  ihave ⟨H2a, H2b⟩ := (ptsN_halves 8 _ _).1 $$ H2
  ihave ⟨H3a, H3b⟩ := (ptsN_halves 8 _ _).1 $$ H3
  ihave ⟨H4a, H4b⟩ := (ptsN_halves 8 _ _).1 $$ H4
  ihave HS := slots_mv (b := x 2 - 128 - 1200) (by bv_omega) $$ HS
  iapply P $$ Hc HR HS Hos [H2a H3a H4a H5 HWa] HB [H10 H11 H12 H13 H14 H15] HSs Hbn Hd
  · unfold sinkAt
    rw [show x 2 - 112 + 8 = x 2 - 104 from by bv_omega, show x 2 - 104 + 8 = x 2 - 96 from by bv_omega,
      show x 2 - 96 + 8 = x 2 - 88 from by bv_omega]
    isplitr; · ipureintro; constructor <;> bv_omega
    iexists 0
    isplitl [H2a]; · iexact H2a
    isplitl [H5]; · iexact H5
    ileft
    isplitr; · ipureintro; rfl
    iexists x 10; iexists 18446744073709551615#64; iexists ws0.take m
    rw [show x 2 - 112 + 8 = x 2 - 104 from by bv_omega, show x 2 - 104 + 8 = x 2 - 96 from by bv_omega]
    isplitl [H3a]; · iexact H3a
    isplitl [H4a]; · iexact H4a
    isplitr
    · ipureintro; refine ⟨by simp; omega, by simp; omega, fun j h _ => by simp at h⟩
    iexact HWa
  · simp only [argsAt]
    rw [show x 2 - 48 + 8 = x 2 - 40 from by bv_omega, show x 2 - 40 + 8 = x 2 - 32 from by bv_omega,
      show x 2 - 32 + 8 = x 2 - 24 from by bv_omega, show x 2 - 24 + 8 = x 2 - 16 from by bv_omega,
      show x 2 - 16 + 8 = x 2 - 8 from by bv_omega]
    iframe H10 H11 H12 H13 H14 H15
  iintro %os' %x' %f' %out %⟨hcl, hfa, hsf, hlen, hE⟩ HS Hos Hk HB HA HSs Hbn Hd
  unfold sinkAt
  icases Hk with ⟨%-, %fp, Hfp, Hlen, HT⟩
  ihave %efp := ptsN_agree 8 _ _ _ $$ [$H2b $Hfp]
  subst efp
  icases HT with (⟨%-, %buf, %cap, %ws, Hbuf, Hcap, %⟨hl1, hws, hpre⟩, Hws⟩ | ⟨%h, -⟩)
  rotate_left
  · exact absurd rfl h
  rw [show x 2 - 112 + 8 = x 2 - 104 from by bv_omega, show x 2 - 104 + 8 = x 2 - 96 from by bv_omega,
    show x 2 - 96 + 8 = x 2 - 88 from by bv_omega]
  ihave %eb := ptsN_agree 8 _ _ _ $$ [$H3b $Hbuf]
  ihave %ec := ptsN_agree 8 _ _ _ $$ [$H4b $Hcap]
  subst eb ec
  ihave H2 := (ptsN_halves 8 _ _).2 $$ [$H2b $Hfp]
  ihave H3 := (ptsN_halves 8 _ _).2 $$ [$H3b $Hbuf]
  ihave H4 := (ptsN_halves 8 _ _).2 $$ [$H4b $Hcap]
  have hx' : Clobbers x x' (1 :: 2 :: 8 :: 9 :: callerSaved) :=
    Clobbers.trans (by rw [← hy]; unfold callerSaved; clobbers) (hcl.mono fun j h => by
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega)
  have e2' : x' 2 = x 2 - 128 := (hcl 2 (by decide)).trans e2
  have e8' : x' 8 = x 10 := (hcl 8 (by decide)).trans (by rw [← hy]; sl_simp)
  have e9' : x' 9 = 18446744073709551615#64 := (hcl 9 (by decide)).trans (by rw [← hy]; sl_simp)
  have hx0' : x' 0 = 0 := (hx' 0 (by decide)).trans hx0
  simp only [List.nil_append] at hws hpre ⊢
  sl_step Hc with Hlen
  have hwsl : ws.length = m := by rw [hws]; simp; omega
  rw [show min m ws0.length = ws.length from by omega]
  ihave HW := (bytesQ_append ws _ (x 10)).2 $$ [$Hws $HWb]
  have hWl : (ws ++ ws0.drop m).length = m + 1 := by simp; omega
  have hpre' : ∀ j, j < out.length → j < m + 1 - 1 → ws.getD j 0 = out.getD j 0 := fun j h1 h2 =>
    hpre j h1 (by simp; omega)
  have hSn := snOut_set (rest := ws0.drop m) (by omega) hWl (by omega) hpre'
  rw [show min out.length (m + 1 - 1) = out.length from by omega] at hSn
  ihave ⟨Hb, Hw⟩ := bytesQ_write _ out.length (x 10) (by omega) $$ HW
  sl_step Hc
  sl_cases hc0
  rotate_left
  · exfalso; apply hc0; rw [e9']; bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hb
  ihave HW := Hw $$ %0 Hb
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hc2
  case' pos => sl_step Hc; sl_step Hc
  all_goals
    sl_step Hc with H9
    sl_step Hc with H8
    sl_step Hc with H7
    sl_step Hc
    sl_step Hc
    simp only [spK]
    simp only [argsAt]
    icases HA with ⟨A0, A1, A2, A3, A4, A5, -⟩
    rw [show x 2 - 48 + 8 = x 2 - 40 from by bv_omega, show x 2 - 40 + 8 = x 2 - 32 from by bv_omega,
      show x 2 - 32 + 8 = x 2 - 24 from by bv_omega, show x 2 - 24 + 8 = x 2 - 16 from by bv_omega,
      show x 2 - 16 + 8 = x 2 - 8 from by bv_omega]
    sl_regs z hz
    iapply K $$ %os' %z %f' %out %((ws ++ ws0.drop m).set out.length 0) []
      [HS H0 H1 H2 H3 H4 Hlen H6 H7 H8 H9 A0 A1 A2 A3 A4 A5] Hos [HW] HB HSs Hbn Hd
    · ipureintro
      refine ⟨by rw [← hz]; restore_clob hx', hfa, hsf, hlen, hE, hSn, ?_⟩
      rw [← hz, pfRet_eq (by omega)]; sl_simp
      first | rw [if_pos hc2] | rw [if_neg hc2]
    · ihave HS := slots_mv (b := x 2 - 1328) (by bv_omega) $$ HS
      iapply (slots_split (a := x 2 - 1328) (b := x 2 - 128) 150 16 (by bv_omega)).2
      isplitl [HS]; · iexact HS
      iapply slots_cons (b := x 2 - 120) (by bv_omega); isplitl [H0]; · iexact H0
      iapply slots_cons (b := x 2 - 112) (by bv_omega); isplitl [H1]; · iexact H1
      iapply slots_cons (b := x 2 - 104) (by bv_omega); isplitl [H2]; · iexact H2
      iapply slots_cons (b := x 2 - 96) (by bv_omega); isplitl [H3]; · iexact H3
      iapply slots_cons (b := x 2 - 88) (by bv_omega); isplitl [H4]; · iexact H4
      iapply slots_cons (b := x 2 - 80) (by bv_omega); isplitl [Hlen]; · iexact Hlen
      iapply slots_cons (b := x 2 - 72) (by bv_omega); isplitl [H6]; · iexact H6
      iapply slots_cons (b := x 2 - 64) (by bv_omega); isplitl [H7]; · iexact H7
      iapply slots_cons (b := x 2 - 56) (by bv_omega); isplitl [H8]; · iexact H8
      iapply slots_cons (b := x 2 - 48) (by bv_omega); isplitl [H9]; · iexact H9
      iapply slots_cons (b := x 2 - 40) (by bv_omega); isplitl [A0]; · iexact A0
      iapply slots_cons (b := x 2 - 32) (by bv_omega); isplitl [A1]; · iexact A1
      iapply slots_cons (b := x 2 - 24) (by bv_omega); isplitl [A2]; · iexact A2
      iapply slots_cons (b := x 2 - 16) (by bv_omega); isplitl [A3]; · iexact A3
      iapply slots_cons (b := x 2 - 8) (by bv_omega); isplitl [A4]; · iexact A4
      iapply slots_cons (b := x 2) (by bv_omega); isplitl [A5]; · iexact A5
      iempintro
    · iexact HW

end spp

end JuicySteak.Sep
