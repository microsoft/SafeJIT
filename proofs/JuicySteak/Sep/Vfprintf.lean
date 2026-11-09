import JuicySteak.Sep.Printf

/-! # Separation-logic `vfprintf` and `fprintf`

`vfprintf(f, fmt, ap)` builds a `FILE`-mode sink on its stack, runs `__fmt`, flushes an
unbuffered stream and checks the error flag.  It keeps half of the sink's `FILE *` field, so
`__fmt` must hand back the very stream it was given. -/

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

set_option linter.unusedSectionVars false


section vfk
variable (x f : Nat → BitVec 64) (os : OS) (dqf : DFrac) (pf : Perm) (fs : List Byte) (dqa : DFrac)
  (pa : Perm) (args : List (BitVec 64)) (ss : List StrR) (Φ : Byte → IP)

/-- The continuation of `vfprintf`. -/
abbrev vfK : IP :=
  iprop(∀ os' x' f', ⌜Clobbers x x' callerSaved ∧ FAg f f' ∧ SameFds os os'⌝ -∗
    slots (x 2 - 1248) 156 -∗ osIs os' -∗ (∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt (x 10) fd u af pos) -∗
    bytesQ (x 11) dqf pf (fs ++ [0]) -∗ argsAt (x 12) dqa pa args -∗ strsAt ss -∗ bnAt eBn -∗
    anyBytes eDig 780 -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

/-- What `vfprintf` holds besides the stream once `__fmt` has returned. -/
abbrev vfRest : IP :=
  iprop(slots (x 2 - 48 - 1200) 150 ∗ ptsN (x 2 - 48) (.own 1) rwPerm 8 (x 10) ∗ word8 (x 2 - 48 + 8) ∗
    word8 (x 2 - 48 + 8 + 8) ∗ word8 (x 2 - 48 + 8 + 8 + 8) ∗
    ptsN (x 2 - 48 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 8) ∗
    ptsN (x 2 - 48 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1) ∗
    bytesQ (x 11) dqf pf (fs ++ [0]) ∗ argsAt (x 12) dqa pa args ∗ strsAt ss ∗ bnAt eBn ∗
    anyBytes eDig 780 ∗ vfK x f os dqf pf fs dqa pa args ss Φ)

end vfk

section vfp
variable {x f : Nat → BitVec 64} {os : OS} {fd u af : BitVec 32} {pos m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {dqa : DFrac} {pa : Perm} {args : List (BitVec 64)} {ss : List StrR} {Φ : Byte → IP}

set_option maxHeartbeats 4000000 in
/-- `vfprintf`'s epilogue (`4000cbd4`). -/
theorem vf_ret (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) {y g : Nat → BitVec 64} {os' : OS}
    (hy : Clobbers x y (1 :: 2 :: 8 :: callerSaved)) (h2 : y 2 = x 2 - 48) (hg : FAg f g)
    (hs : SameFds os os') (hout : OutFd os fd) :
    ⊢ textCode -∗ vfRest x f os dqf pf fs dqa pa args ss Φ -∗ osIs os' -∗ fileAt (x 10) fd u af pos -∗
      WP (AExpr.run ⟨&vfprintf+0x4c#64, y, g⟩) {{ Φ }} := by
  iintro #Hc ⟨HS, H0, W1, W2, W3, H4, H5, HB, HA, HSs, Hbn, Hd, K⟩ Hos HF
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc with H5
  sl_step Hc with H4
  sl_step Hc
  sl_step Hc
  iapply K $$ %os' %_ %g [] [HS H0 W1 W2 W3 H4 H5] Hos [HF] HB HA HSs Hbn Hd
  · ipureintro; exact ⟨by restore_clob hy, hg, hs⟩
  · ihave HS := slots_mv (b := x 2 - 1248) (by bv_omega) $$ HS
    iapply (slots_split (a := x 2 - 1248) (b := x 2 - 48) 150 6 (by bv_omega)).2
    isplitl [HS]; · iexact HS
    iapply slots_succ.2; isplitl [H0]; · iexists _; iexact H0
    iapply slots_succ.2; isplitl [W1]; · iexact W1
    iapply slots_succ.2; isplitl [W2]; · iexact W2
    iapply slots_succ.2; isplitl [W3]; · iexact W3
    iapply slots_succ.2; isplitl [H4]; · iexists _; iexact H4
    iapply slots_succ.2; isplitl [H5]; · iexists _; iexact H5
    iempintro
  · iexists fd; iexists u; iexists af; iexists pos
    isplitr; · ipureintro; exact hout
    iexact HF

set_option hygiene false in
/-- Repack `vfRest`. -/
macro "vf_rest" : tactic => `(tactic| (
  ihave HR : vfRest x f os dqf pf fs dqa pa args ss Φ $$ [HS H0 W1 W2 W3 HR]
  · isplitl [HS]; · iexact HS
    isplitl [H0]; · iexact H0
    isplitl [W1]; · iexact W1
    isplitl [W2]; · iexact W2
    isplitl [W3]; · iexists _; iexact W3
    iexact HR))

set_option hygiene false in
/-- Reassemble `fileAt (x 10) …` from its fields. -/
macro "vf_file" : tactic => `(tactic| (
  isplitr; · ipureintro; assumption
  isplitl [Hfd]; · iexact Hfd
  isplitl [Hu]; · iexact Hu
  isplitl [Haf]; · iexact Haf
  isplitl [Herr]; · iexists _; iexact Herr
  isplitl [Hpos]; · iexact Hpos
  iexact Hbuf))

set_option maxHeartbeats 4000000 in
/-- `vfprintf` after the optional flush (`4000cbb8`): the error and length checks. -/
theorem vf_tail (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) {y g : Nat → BitVec 64} {os' : OS}
    (hy : Clobbers x y (1 :: 2 :: 8 :: callerSaved)) (h2 : y 2 = x 2 - 48) (h8 : y 8 = x 10) (hg : FAg f g)
    (hs : SameFds os os') (hout : OutFd os fd) :
    ⊢ textCode -∗ vfRest x f os dqf pf fs dqa pa args ss Φ -∗ osIs os' -∗ fileAt (x 10) fd u af pos -∗
      WP (AExpr.run ⟨&vfprintf+0x30#64, y, g⟩) {{ Φ }} := by
  iintro #Hc ⟨HS, H0, W1, W2, ⟨%w3, W3⟩, HR⟩ Hos ⟨%hfa, Hfd, Hu, Haf, ⟨%we, Herr⟩, Hpos, Hbuf⟩
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc with Herr
  sl_step Hc
  sl_cases he
  · sl_step Hc
    sl_step Hc
    vf_rest
    sl_regs z hz
    iapply vf_ret hx0 hsp (y := z) (hy.trans (by rw [← hz]; unfold callerSaved; clobbers))
      (by rw [← hz]; sl_simp; exact h2) hg hs hout $$ Hc HR Hos
    vf_file
  · sl_step Hc with W3
    vf_rest
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_cases hl
    · sl_step Hc
      sl_step Hc
      sl_regs z hz
      iapply vf_ret hx0 hsp (y := z) (hy.trans (by rw [← hz]; unfold callerSaved; clobbers))
        (by rw [← hz]; sl_simp; exact h2) hg hs hout $$ Hc HR Hos
      vf_file
    · sl_step Hc
      sl_regs z hz
      iapply vf_ret hx0 hsp (y := z) (hy.trans (by rw [← hz]; unfold callerSaved; clobbers))
        (by rw [← hz]; sl_simp; exact h2) hg hs hout $$ Hc HR Hos
      vf_file

set_option maxHeartbeats 4000000 in
theorem vfprintf_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hap : (x 12).toNat % 8 = 0)
    (hpf : pf.r = true) (hpa : pa.r = true) (h0 : 0 ∉ fs) (hm : m < 2 ^ 64) (hfs : fs.length < 2 ^ 64)
    (pm : Perm) (hpm : pm.r = true) (hV : ∃ mr, FmtS fs args ss mr ∧ mr ≤ m) (hfp : x 10 ≠ 0)
    (hout : OutFd os fd) (hsl : 1248 ≤ (x 2).toNat) :
    ⊢ textCode -∗ □ fmtRo pm -∗ slots (x 2 - 1248) 156 -∗ osIs os -∗ fileAt (x 10) fd u af pos -∗
      bytesQ (x 11) dqf pf (fs ++ [0]) -∗ argsAt (x 12) dqa pa args -∗ strsAt ss -∗ bnAt eBn -∗
      anyBytes eDig 780 -∗ vfK x f os dqf pf fs dqa pa args ss Φ -∗
      WP (AExpr.run ⟨&vfprintf#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #HR Hs Hos HF HB HA HSs Hbn Hd K
  ihave ⟨HS, Hs⟩ := (slots_split (a := x 2 - 1248) (b := x 2 - 48) 150 6 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w2, H2⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w4, H4⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w5, H5⟩, -⟩ := slots_succ.1 $$ Hs
  sl_step Hc
  sl_step Hc with H4
  sl_step Hc
  sl_step Hc
  sl_step Hc with H5
  sl_step Hc with H0
  sl_step Hc with H1
  sl_step Hc with H2
  sl_step Hc with H3
  sl_step Hc
  sl_regs y hy
  have e2 : y 2 = x 2 - 48 := by rw [← hy]; sl_simp; bv_omega
  have e10 : y 10 = x 2 - 48 := by rw [← hy]; sl_simp; bv_omega
  have e11 : y 11 = x 11 := by rw [← hy]; sl_simp
  have e12 : y 12 = x 12 := by rw [← hy]; sl_simp
  have e1 : y 1 = &vfprintf+0x28#64 := by rw [← hy]; sl_simp
  have P := fmt_spec (x := y) (f := f) (os := os) (acc := []) (r := m) (m := m) (dqf := dqf) (pf := pf)
    (fs := fs) (dqa := dqa) (pa := pa) (args := args) (ss := ss) (Φ := Φ) (by rw [← hy]; sl_simp)
    (by rw [e2]; bv_omega) (by rw [e12]; exact hap) hpf hpa h0 (Nat.le_refl _) hm hfs pm hpm hV
  rw [e2, e10, e11, e12] at P
  ihave ⟨H0a, H0b⟩ := (ptsN_halves 8 _ _).1 $$ H0
  ihave HS := slots_mv (b := x 2 - 48 - 1200) (by bv_omega) $$ HS
  iapply P $$ Hc HR HS Hos [H0a H1 H2 H3 HF] HB HA HSs Hbn Hd
  · unfold sinkAt
    isplitr; · ipureintro; constructor <;> bv_omega
    iexists x 10
    isplitl [H0a]; · iexact H0a
    isplitl [H3]; · iexact H3
    iright
    isplitr; · ipureintro; exact hfp
    isplitl [H1]; · iexists _; iexact H1
    isplitl [H2]; · iexists _; iexact H2
    iexists fd; iexists u; iexists af; iexists pos
    isplitr; · ipureintro; exact hout
    iexact HF
  simp only [fmtK]; rw [e1, e2, e10, e11, e12]; simp only [BitVec.reduceAnd]
  iintro %os' %x' %f' %out %⟨hcl, hfa, hsf, hlen, -⟩ HS Hos Hk HB HA HSs Hbn Hd
  unfold sinkAt
  icases Hk with ⟨%-, %fp, Hfp, Hlen, HT⟩
  ihave %efp := ptsN_agree 8 _ _ _ $$ [$H0b $Hfp]
  subst efp
  icases HT with (⟨%h, -⟩ | ⟨%-, W1, W2, %fd', %u', %af', %pos', %hout', HF⟩)
  · exfalso; exact hfp h
  ihave H0 := (ptsN_halves 8 _ _).2 $$ [$H0b $Hfp]
  have hx' : Clobbers x x' (1 :: 2 :: 8 :: callerSaved) :=
    Clobbers.trans (by rw [← hy]; unfold callerSaved; clobbers) (hcl.mono fun j h => by
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega)
  have e2' : x' 2 = x 2 - 48 := (hcl 2 (by decide)).trans e2
  have e8' : x' 8 = x 10 := (hcl 8 (by decide)).trans (by rw [← hy]; sl_simp)
  have hx0' : x' 0 = 0 := (hx' 0 (by decide)).trans hx0
  have ho : OutFd os fd' := by obtain ⟨s, h⟩ := hout'; rw [hsf.1] at h; exact ⟨s, h⟩
  icases HF with ⟨%hfi, Hfd, Hu, Haf, Herr, Hpos, Hbuf⟩
  ihave ⟨HS, HL⟩ := (slots_split (a := x 2 - 48 - 1200) (b := x 2 - 96) 144 6 (by bv_omega)).1 $$ HS
  sl_step Hc with Haf
  sl_step Hc
  sl_cases ha
  · sl_step Hc
    sl_step Hc
    sl_regs z hz
    have P := flush_buf_spec (x := z) (f := f') (os := os') (fd := fd') (u := u') (af := af') (pos := pos')
      (Φ := Φ) (by rw [← hz]; sl_simp) (by rw [← hz]; sl_simp; rw [e2']; bv_omega)
      (fun _ => hout')
    have ez2 : z 2 = x 2 - 48 := by rw [← hz]; sl_simp; exact e2'
    have ez10 : z 10 = x 10 := by rw [← hz]; sl_simp; exact e8'
    have ez1 : z 1 = &vfprintf+0x64#64 := by rw [← hz]; sl_simp
    simp only [flK] at P
    rw [ez2, ez10, ez1] at P; simp only [BitVec.reduceAnd] at P
    ihave HL := slots_mv (b := x 2 - 48 - 48) (by bv_omega) $$ HL
    iapply P $$ Hc HL Hos [Hfd Hu Haf Herr Hpos Hbuf]
    · isplitr; · ipureintro; assumption
      isplitl [Hfd]; · iexact Hfd
      isplitl [Hu]; · iexact Hu
      isplitl [Haf]; · iexact Haf
      isplitl [Herr]; · iexact Herr
      isplitl [Hpos]; · iexact Hpos
      iexact Hbuf
    iintro %os'' %x'' %⟨hcl', hs''⟩ HL Hos HF
    sl_step Hc
    ihave HL := slots_mv (b := x 2 - 96) (by bv_omega) $$ HL
    ihave HS := (slots_split (a := x 2 - 48 - 1200) (b := x 2 - 96) 144 6 (by bv_omega)).2 $$ [$HS $HL]
    sl_regs v hv
    have hzz : Clobbers x v (1 :: 2 :: 8 :: callerSaved) := by
      rw [← hv]
      refine hx'.trans (Clobbers.trans (by rw [← hz]; unfold callerSaved; clobbers) (hcl'.mono fun j h => by
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega))
    iapply vf_tail hx0 hsp (y := v) hzz (by rw [← hv]; exact (hcl' 2 (by decide)).trans ez2)
      (by rw [← hv]; exact (hcl' 8 (by decide)).trans (by rw [← hz]; sl_simp; exact e8')) hfa (hsf.trans hs'') ho
      $$ Hc [HS H0 W1 W2 Hlen H4 H5 HB HA HSs Hbn Hd K] Hos HF
    · isplitl [HS]; · iexact HS
      isplitl [H0]; · iexact H0
      isplitl [W1]; · iexact W1
      isplitl [W2]; · iexact W2
      isplitl [Hlen]; · iexists _; iexact Hlen
      isplitl [H4]; · iexact H4
      isplitl [H5]; · iexact H5
      isplitl [HB]; · iexact HB
      isplitl [HA]; · iexact HA
      isplitl [HSs]; · iexact HSs
      isplitl [Hbn]; · iexact Hbn
      isplitl [Hd]; · iexact Hd
      iexact K
  · sl_regs v hv
    ihave HS := (slots_split (a := x 2 - 48 - 1200) (b := x 2 - 96) 144 6 (by bv_omega)).2 $$ [$HS $HL]
    iapply vf_tail hx0 hsp (y := v) (by rw [← hv]; exact hx'.trans (by unfold callerSaved; clobbers))
      (by rw [← hv]; sl_simp; exact e2') (by rw [← hv]; sl_simp; exact e8') hfa hsf ho
      $$ Hc [HS H0 W1 W2 Hlen H4 H5 HB HA HSs Hbn Hd K] Hos [Hfd Hu Haf Herr Hpos Hbuf]
    · isplitl [HS]; · iexact HS
      isplitl [H0]; · iexact H0
      isplitl [W1]; · iexact W1
      isplitl [W2]; · iexact W2
      isplitl [Hlen]; · iexists _; iexact Hlen
      isplitl [H4]; · iexact H4
      isplitl [H5]; · iexact H5
      isplitl [HB]; · iexact HB
      isplitl [HA]; · iexact HA
      isplitl [HSs]; · iexact HSs
      isplitl [Hbn]; · iexact Hbn
      isplitl [Hd]; · iexact Hd
      iexact K
    · isplitr; · ipureintro; assumption
      isplitl [Hfd]; · iexact Hfd
      isplitl [Hu]; · iexact Hu
      isplitl [Haf]; · iexact Haf
      isplitl [Herr]; · iexact Herr
      isplitl [Hpos]; · iexact Hpos
      iexact Hbuf

end vfp

section fpk
variable (x f : Nat → BitVec 64) (os : OS) (dqf : DFrac) (pf : Perm) (fs : List Byte) (ss : List StrR)
  (Φ : Byte → IP)

/-- The continuation of `fprintf`. -/
abbrev fpK : IP :=
  iprop(∀ os' x' f', ⌜Clobbers x x' callerSaved ∧ FAg f f' ∧ SameFds os os'⌝ -∗
    slots (x 2 - 1328) 166 -∗ osIs os' -∗ (∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt (x 10) fd u af pos) -∗
    bytesQ (x 11) dqf pf (fs ++ [0]) -∗ strsAt ss -∗ bnAt eBn -∗ anyBytes eDig 780 -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

end fpk

/-- The variadic arguments that `fprintf` passes in registers. -/
abbrev regArgs (x : Nat → BitVec 64) : List (BitVec 64) := [x 12, x 13, x 14, x 15, x 16, x 17]

section fpp
variable {x f : Nat → BitVec 64} {os : OS} {fd u af : BitVec 32} {pos m : Nat} {dqf : DFrac} {pf : Perm}
  {fs : List Byte} {ss : List StrR} {Φ : Byte → IP}

set_option maxHeartbeats 4000000 in
/-- `fprintf(f, fmt, …)` (`4000cbf8`) with at most six variadic arguments (`a2` … `a7`). -/
theorem fprintf_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hpf : pf.r = true) (h0 : 0 ∉ fs)
    (hm : m < 2 ^ 64) (hfs : fs.length < 2 ^ 64) (pm : Perm) (hpm : pm.r = true)
    (hV : ∃ mr, FmtS fs (regArgs x) ss mr ∧ mr ≤ m) (hfp : x 10 ≠ 0) (hout : OutFd os fd)
    (hsl : 1328 ≤ (x 2).toNat) :
    ⊢ textCode -∗ □ fmtRo pm -∗ slots (x 2 - 1328) 166 -∗ osIs os -∗ fileAt (x 10) fd u af pos -∗
      bytesQ (x 11) dqf pf (fs ++ [0]) -∗ strsAt ss -∗ bnAt eBn -∗ anyBytes eDig 780 -∗
      fpK x f os dqf pf fs ss Φ -∗ WP (AExpr.run ⟨&fprintf#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #HR Hs Hos HF HB HSs Hbn Hd K
  ihave ⟨HS, Hs⟩ := (slots_split (a := x 2 - 1328) (b := x 2 - 80) 156 10 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w2, H2⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w4, H4⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w5, H5⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w6, H6⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w7, H7⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w8, H8⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w9, H9⟩, -⟩ := slots_succ.1 $$ Hs
  sl_step Hc
  sl_step Hc
  sl_step Hc with H4
  sl_step Hc
  sl_step Hc with H3
  sl_step Hc with H5
  sl_step Hc with H6
  sl_step Hc with H7
  sl_step Hc with H8
  sl_step Hc with H9
  sl_step Hc with H1
  sl_step Hc
  sl_regs y hy
  have e2 : y 2 = x 2 - 80 := by rw [← hy]; sl_simp; bv_omega
  have e10 : y 10 = x 10 := by rw [← hy]; sl_simp
  have e11 : y 11 = x 11 := by rw [← hy]; sl_simp
  have e12 : y 12 = x 2 - 48 := by rw [← hy]; sl_simp; bv_omega
  have e1 : y 1 = &fprintf+0x30#64 := by rw [← hy]; sl_simp
  have P := vfprintf_spec (x := y) (f := f) (os := os) (fd := fd) (u := u) (af := af) (pos := pos) (m := m)
    (dqf := dqf) (pf := pf) (fs := fs) (dqa := .own 1) (pa := rwPerm) (args := regArgs x) (ss := ss) (Φ := Φ)
    (by rw [← hy]; sl_simp) (by rw [e2]; bv_omega) (by rw [e12]; bv_omega) hpf rfl h0 hm hfs pm hpm hV
    (by rw [e10]; exact hfp) hout (by rw [e2]; bv_omega)
  simp only [vfK] at P
  rw [e1, e2, e10, e11, e12] at P
  simp only [BitVec.reduceAnd] at P
  ihave HS := slots_mv (b := x 2 - 80 - 1248) (by bv_omega) $$ HS
  rw [show x 2 - 80 + 8 + 8 + 8 + 8 = x 2 - 48 from by bv_omega]
  iapply P $$ Hc HR HS Hos HF HB [H4 H5 H6 H7 H8 H9] HSs Hbn Hd
  · simp only [argsAt]
    isplitl [H4]; · iexact H4
    isplitl [H5]; · iexact H5
    isplitl [H6]; · iexact H6
    isplitl [H7]; · iexact H7
    isplitl [H8]; · iexact H8
    isplitl [H9]; · iexact H9
    iempintro
  iintro %os' %x' %f' %⟨hcl, hfa, hsf⟩ HS Hos HF HB HA HSs Hbn Hd
  simp only [argsAt]
  icases HA with ⟨H4, H5, H6, H7, H8, H9, -⟩
  have hx' : Clobbers x x' (1 :: 2 :: callerSaved) :=
    Clobbers.trans (by rw [← hy]; unfold callerSaved; clobbers) (hcl.mono fun j h => by
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega)
  have e2' : x' 2 = x 2 - 80 := (hcl 2 (by decide)).trans e2
  have hx0' : x' 0 = 0 := (hx' 0 (by decide)).trans hx0
  rw [← show x 2 - 80 + 8 + 8 + 8 + 8 = x 2 - 48 from by bv_omega]
  sl_step Hc with H3
  sl_step Hc
  sl_step Hc
  iapply K $$ %os' %_ %f' [] [HS H0 H1 H2 H3 H4 H5 H6 H7 H8 H9] Hos HF HB HSs Hbn Hd
  · ipureintro; exact ⟨by restore_clob hx', hfa, hsf⟩
  · ihave HS := slots_mv (b := x 2 - 1328) (by bv_omega) $$ HS
    iapply (slots_split (a := x 2 - 1328) (b := x 2 - 80) 156 10 (by bv_omega)).2
    isplitl [HS]; · iexact HS
    iapply slots_succ.2; isplitl [H0]; · iexists _; iexact H0
    iapply slots_succ.2; isplitl [H1]; · iexists _; iexact H1
    iapply slots_succ.2; isplitl [H2]; · iexists _; iexact H2
    iapply slots_succ.2; isplitl [H3]; · iexists _; iexact H3
    iapply slots_succ.2; isplitl [H4]; · iexists _; iexact H4
    iapply slots_succ.2; isplitl [H5]; · iexists _; iexact H5
    iapply slots_succ.2; isplitl [H6]; · iexists _; iexact H6
    iapply slots_succ.2; isplitl [H7]; · iexists _; iexact H7
    iapply slots_succ.2; isplitl [H8]; · iexists _; iexact H8
    iapply slots_succ.2; isplitl [H9]; · iexists _; iexact H9
    iempintro

end fpp

end JuicySteak.Sep
