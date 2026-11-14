import SafeJIT.Holds
import SafeJIT.Sep.Intf.Fmt
import SafeJIT.Sep.Intf.Bignum

/-! The interface of `SafeJIT.Sep.FmtE`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

set_option linter.unusedSectionVars false

/-! ## `%e`: `fmt_e` -/

/-- `fmt_e`'s static big integer `x`. -/
abbrev eBn : Addr := &x#64
/-- `fmt_e`'s static digit buffer `edig` (780 bytes). -/
abbrev eDig : Addr := &edig#64
/-- A bound on the length of `fmt_e`'s output. -/
def eMax (width : BitVec 64) (prec : BitVec 32) : Nat := max width.toNat (14 + prec.toInt.toNat)
/-- `fmt_e`'s output contains an `e`: lowercase and a finite argument. -/
def EWant (x f : Nat → BitVec 64) : Prop := x 12 = 0 ∧ f 10 >>> 52#6 &&& 2047#64 ≠ 2047#64
/-- The registers `fmt_e`'s body may change (before restoring them). -/
abbrev eClob : List Nat := 1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: 22 :: 23 :: 24 :: 25 :: callerSaved
section epad
variable (f : Nat → BitVec 64) (Φ : Byte → IP) (sp o : Addr) (c : Byte)

variable {f Φ sp o c}

/-- `∀ j, j ∈ l → j ∈ l'` for concrete register lists. -/
macro "cmono" : term => `(fun j h => by
  simp only [callerSaved, eClob, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega)
set_option hygiene false in
/-- The common tail of a `fmt_e` pad loop body: `out(o, chunk, kk)` and loop. -/
macro "epad_body" cnt:num k:num lim:num : tactic => `(tactic| (
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs w hw
  have P := out_spec (x := w) (f := f) (os := os) (acc := acc) (dq := .own 1) (p := rwPerm)
    (bs := List.replicate kk c) (r := r) (Φ := Φ)
    (by subst hw; sl_simp <;> exact hz0) (by subst hw; sl_simp; rw [hz2]; exact hs)
    (by subst hw; sl_simp; simp [hzk] <;> omega) rfl (by simp; omega)
  subst hw
  simp (disch := decide) only [outK, updX_same, updX_ne, BitVec.reduceAnd, List.length_replicate] at P
  have e : List.replicate 32 c = List.replicate (kk + (32 - kk)) c := by congr 1; omega
  ihave Hch : bytesAt (sp + 40) rwPerm (List.replicate (kk + (32 - kk)) c) $$ [Hch]
  · rw [← e]; iexact Hch
  ihave ⟨Hc1, Hc2⟩ := (bytesAt_rep_add (sp + 40) c kk (32 - kk)).1 $$ Hch
  ihave Hsl : slots (z 2 - 128) 16 $$ [Hsl]
  · rw [hz2]; iexact Hsl
  ihave Hk : sinkAt os (z 10) acc r $$ [Hk]
  · rw [hz10]; iexact Hk
  ihave Hc1 : bytesQ (z 11) (DFrac.own 1) rwPerm (List.replicate kk c) $$ [Hc1]
  · rw [hz11]; iexact Hc1
  iapply P $$ Hc Hsl Hos Hk Hc1
  iintro %os' %x' %⟨hcl, hs'⟩ Hsl Hos Hk Hc1
  rw [hz2, hz10, hz11]
  clear P
  ihave Hch : bytesAt (sp + 40) rwPerm (List.replicate 32 c) $$ [Hc1 Hc2]
  · rw [e]; iapply (bytesAt_rep_add (sp + 40) c kk (32 - kk)).2; isplitl [Hc1]; · iexact Hc1
    iexact Hc2
  have hx : Clobbers y x' (1 :: $cnt :: $k :: callerSaved) :=
    Clobbers.trans (hzc.mono cmono) (Clobbers.trans (by unfold callerSaved; clobbers) (hcl.mono cmono))
  have e0 : x' 0 = 0 := (hx 0 (by decide)).trans hy0
  have e2 : x' 2 = sp := (hcl 2 (by decide)).trans (by sl_simp; exact hz2)
  have e24 : x' 24 = o := (hcl 24 (by decide)).trans (by sl_simp; exact hz24)
  have e22 : x' 22 = sp + 40 := (hcl 22 (by decide)).trans (by sl_simp; exact hz22)
  have el : x' $lim = 32 := (hcl $lim (by decide)).trans (by sl_simp; exact hzl)
  have ecn : x' $cnt = BitVec.ofNat 64 (m - kk) := (hcl $cnt (by decide)).trans (by
    sl_simp; rw [hzcn, hzk]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega)
  sl_step Hc
  sl_cases hne
  · iapply IH $$ %(m - kk) %x' %(acc ++ List.replicate kk c) %(r - kk) %os' [] Hch Hsl Hos Hk [K]
    · ipureintro
      refine ⟨e0, e2, e24, e22, el, ecn, ?_, by omega, by omega⟩
      rcases Nat.eq_zero_or_pos (m - kk) with h | h
      · exfalso; apply hne; rw [ecn, h]; rfl
      · exact h
    iintro %y' %os'' %⟨hc2, hs2, h8'⟩ Hch Hsl Hos Hk
    iapply K $$ %y' %os'' [] Hch Hsl Hos [Hk]
    · ipureintro; exact ⟨Clobbers.trans hx hc2, hs'.trans hs2, h8'⟩
    rw [List.append_assoc, List.replicate_append_replicate, Nat.sub_sub, Nat.add_sub_cancel' (by omega)]
    iexact Hk
  · have hm : m - kk = 0 := by
      have := congrArg BitVec.toNat (Decidable.not_not.1 hne); rw [ecn] at this; simp at this; omega
    iapply K $$ %x' %os' [] Hch Hsl Hos [Hk]
    · ipureintro; exact ⟨hx, hs', by rw [ecn, hm]; rfl⟩
    rw [show kk = m by omega]
    iexact Hk))
set_option hygiene false in
/-- The proof of a `fmt_e` pad loop with counter `cnt`, chunk length `k` and limit `lim` (= 32). -/
macro "epad_tac" cnt:num k:num lim:num : tactic => `(tactic| (
  iloeb as IH
  iintro %m %y %acc %r %os %⟨hy0, h2, h24, h22, hl, hcn, hm0, hm64, hmr⟩ Hch Hsl Hos Hk K
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases hb
  · have hm32 : m ≤ 32 := by
      rw [hl, hcn] at hb; simp [BitVec.lt_def] at hb; omega
    sl_regs z hz
    obtain ⟨kk, hkk⟩ : ∃ kk, kk = m := ⟨m, rfl⟩
    have hzk : z $k = BitVec.ofNat 64 kk := by subst hz; sl_simp; rw [hkk]; exact hcn
    have hkm : kk ≤ m ∧ kk ≤ 32 ∧ 0 < kk := by omega
    have hzc : Clobbers y z [10, 11, $k] := by subst hz; clobbers
    have hz0 : z 0 = 0 := by subst hz; sl_simp <;> exact hy0
    have hz2 : z 2 = sp := by subst hz; sl_simp; exact h2
    have hz10 : z 10 = o := by subst hz; sl_simp; exact h24
    have hz11 : z 11 = sp + 40 := by subst hz; sl_simp; exact h22
    have hzcn : z $cnt = BitVec.ofNat 64 m := by subst hz; sl_simp; exact hcn
    have hzl : z $lim = 32 := by subst hz; sl_simp; exact hl
    have hz24 : z 24 = o := by subst hz; sl_simp; exact h24
    have hz22 : z 22 = sp + 40 := by subst hz; sl_simp; exact h22
    clear hz
    epad_body $cnt $k $lim
  · have hm32 : 32 < m := by
      rw [hl, hcn] at hb; simp [BitVec.lt_def] at hb; omega
    sl_step Hc
    sl_regs z hz
    obtain ⟨kk, hkk⟩ : ∃ kk, kk = 32 := ⟨32, rfl⟩
    have hzk : z $k = BitVec.ofNat 64 kk := by subst hz; sl_simp; rw [hkk]; try rfl
    have hkm : kk ≤ m ∧ kk ≤ 32 ∧ 0 < kk := by omega
    have hzc : Clobbers y z [10, 11, $k] := by subst hz; clobbers
    have hz0 : z 0 = 0 := by subst hz; sl_simp <;> exact hy0
    have hz2 : z 2 = sp := by subst hz; sl_simp; exact h2
    have hz10 : z 10 = o := by subst hz; sl_simp; exact h24
    have hz11 : z 11 = sp + 40 := by subst hz; sl_simp; exact h22
    have hzcn : z $cnt = BitVec.ofNat 64 m := by subst hz; sl_simp; exact hcn
    have hzl : z $lim = 32 := by subst hz; sl_simp; exact hl
    have hz24 : z 24 = o := by subst hz; sl_simp; exact h24
    have hz22 : z 22 = sp + 40 := by subst hz; sl_simp; exact h22
    clear hz
    epad_body $cnt $k $lim))
end epad

set_option autoImplicit false

omit G in
/-- The buffer facts after `put(b)` stored `b` (room left). -/
theorem sinkBuf_put_st {acc ws : List Byte} {r cap : Nat} (b : Byte) (hr : 1 ≤ r)
    (hlr : acc.length + r + 1 < 2 ^ 64) (hws : ws.length = min (acc.length + r) (cap - 1))
    (hpre : ∀ j, j < acc.length → j < cap - 1 → ws.getD j 0 = acc.getD j 0) (hc : acc.length + 1 < cap) :
    acc.length < ws.length ∧ (acc ++ [b]).length + (r - 1) + 1 < 2 ^ 64 ∧
      (ws.set acc.length b).length = min ((acc ++ [b]).length + (r - 1)) (cap - 1) ∧
      ∀ j, j < (acc ++ [b]).length → j < cap - 1 → (ws.set acc.length b).getD j 0 = (acc ++ [b]).getD j 0 := by
  have hk : acc.length < ws.length := by rw [hws]; omega
  refine ⟨hk, by simp; omega, by simp [hws]; omega, ?_⟩
  have := getD_set_ext (b := b) (Q := fun j => j < cap - 1) (L := acc ++ [b]) hk
    (fun j h1 h2 => by rw [hpre j h1 h2, getD_append_l h1]) (by rw [getD_append_r (by omega)]; simp)
  simpa using this
omit G in
/-- The buffer facts after `put(b)` skipped the store (buffer full). -/
theorem sinkBuf_put_skip {acc ws : List Byte} {r cap : Nat} (b : Byte) (hr : 1 ≤ r)
    (hlr : acc.length + r + 1 < 2 ^ 64) (hws : ws.length = min (acc.length + r) (cap - 1))
    (hpre : ∀ j, j < acc.length → j < cap - 1 → ws.getD j 0 = acc.getD j 0) (hc : ¬ acc.length + 1 < cap) :
    (acc ++ [b]).length + (r - 1) + 1 < 2 ^ 64 ∧ ws.length = min ((acc ++ [b]).length + (r - 1)) (cap - 1) ∧
      ∀ j, j < (acc ++ [b]).length → j < cap - 1 → ws.getD j 0 = (acc ++ [b]).getD j 0 := by
  refine ⟨by simp; omega, by simp [hws]; omega, fun j h1 h2 => ?_⟩
  rw [hpre j (by omega) h2, getD_append_l (by omega)]
/-- Close a buffer-mode sink. -/
theorem sinkAt_buf {os : OS} {o : Addr} {acc : List Byte} {r : Nat} {buf cap : BitVec 64} {ws : List Byte}
    (ho : o.toNat % 8 = 0 ∧ o.toNat + 32 < 2 ^ 64) (hlr : acc.length + r + 1 < 2 ^ 64)
    (hws : ws.length = min (acc.length + r) (cap.toNat - 1))
    (hpre : ∀ j, j < acc.length → j < cap.toNat - 1 → ws.getD j 0 = acc.getD j 0) :
    ptsN o sinkQ rwPerm 8 0 ∗ ptsN (o + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 acc.length) ∗
      ptsN (o + 8) sinkQ rwPerm 8 buf ∗ ptsN (o + 8 + 8) sinkQ rwPerm 8 cap ∗ bytesAt buf rwPerm ws ⊢
      sinkAt os o acc r := by
  iintro ⟨Hfp, Hlen, Hbuf, Hcap, Hws⟩
  unfold sinkAt
  isplitr; · ipureintro; exact ho
  iexists 0
  isplitl [Hfp]; · iexact Hfp
  isplitl [Hlen]; · iexact Hlen
  ileft; isplitr; · ipureintro; rfl
  iexists buf, cap, ws
  isplitl [Hbuf]; · iexact Hbuf
  isplitl [Hcap]; · iexact Hcap
  isplitr; · ipureintro; exact ⟨hlr, hws, hpre⟩
  iexact Hws
/-- Close a `FILE`-mode sink. -/
theorem sinkAt_file {os : OS} {o : Addr} {acc : List Byte} {r : Nat} {fp : BitVec 64} {fd u af : BitVec 32}
    {pos : Nat} (ho : o.toNat % 8 = 0 ∧ o.toNat + 32 < 2 ^ 64) (hfp : fp ≠ 0) (hout : OutFd os fd) :
    ptsN o sinkQ rwPerm 8 fp ∗ ptsN (o + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 acc.length) ∗
      word8 (o + 8) ∗ word8 (o + 8 + 8) ∗ fileAt fp fd u af pos ⊢ sinkAt os o acc r := by
  iintro ⟨Hfp, Hlen, Hw1, Hw2, HF⟩
  unfold sinkAt
  isplitr; · ipureintro; exact ho
  iexists fp
  isplitl [Hfp]; · iexact Hfp
  isplitl [Hlen]; · iexact Hlen
  iright; isplitr; · ipureintro; exact hfp
  isplitl [Hw1]; · iexact Hw1
  isplitl [Hw2]; · iexact Hw2
  iexists fd, u, af, pos
  isplitr; · ipureintro; exact hout
  iexact HF
section ek
variable (x f : Nat → BitVec 64) (os : OS) (acc : List Byte) (r : Nat) (left : BitVec 32) (width : BitVec 64)
  (prec : BitVec 32) (Φ : Byte → IP)

/-- The continuation of `fmt_e`. -/
abbrev eK : IP :=
  iprop(∀ os' x' out zero', ⌜Clobbers x x' callerSaved ∧ SameFds os os' ∧ out.length ≤ eMax width prec ∧
      (EWant x f → (101#8 : Byte) ∈ out)⌝ -∗
    slots (x 2 - 1072) 134 -∗ osIs os' -∗ sinkAt os' (x 10) (acc ++ out) (r - out.length) -∗
    specAt (x 11) left zero' width -∗ ptsN (x 11 + 16) (.own 1) rwPerm 4 prec -∗ bnAt eBn -∗
    anyBytes eDig 780 -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
variable {x f os acc r left width prec Φ}

theorem eB_close {pv : BitVec 64} {w16 : List Byte} (h : w16.length = 24) :
    slots (x 2 - 1072) 16 ∗ ptsN (x 2 - 944) (.own 1) rwPerm 8 pv ∗ word8 (x 2 - 936) ∗
      bytesAt (x 2 - 928) rwPerm w16 ∗ slots (x 2 - 904) 100 ⊢ slots (x 2 - 1072) 121 := by
  iintro ⟨HL, Hp, H8, HW, HT⟩
  ihave HW := bytes_slots 3 _ _ (by simp [h]) $$ HW
  iapply (slots_split (a := x 2 - 1072) (b := x 2 - 944) 16 105 (by bv_omega)).2
  isplitl [HL]; · iexact HL
  iapply slots_succ.2; isplitl [Hp]; · iexists _; iexact Hp
  iapply slots_succ.2; isplitl [H8]; · rw [show x 2 - 944 + 8 = x 2 - 936 by bv_omega]; iexact H8
  iapply (slots_split (a := x 2 - 944 + 8 + 8) (b := x 2 - 904) 3 100 (by bv_omega)).2
  isplitl [HW]; · iapply slots_mv (by bv_omega) $$ HW
  iexact HT
end ek

section eout
variable {x f : Nat → BitVec 64} {left : BitVec 32} {width : BitVec 64} {prec : BitVec 32} {Φ : Byte → IP}

theorem slots_four' (a : Addr) : slots a 4 ⊢ word8 a ∗ word8 (a + 8) ∗ word8 (a + 8 + 8) ∗ word8 (a + 8 + 8 + 8) :=
  slots_four a
set_option hygiene false in
/-- Store the chunk word at `sp + 40` … `sp + 64` from `HT : slots (x 2 - 904) 100`, giving `Hch`, `HT`. -/
macro "e_chunk" c:term:max w:term:max : tactic => `(tactic| (
  ihave ⟨Hq, HT⟩ := (slots_split (a := x 2 - 904) (b := x 2 - 872) 4 96 (by bv_omega)).1 $$ HT
  ihave ⟨⟨%q0, Hq0⟩, ⟨%q1, Hq1⟩, ⟨%q2, Hq2⟩, ⟨%q3, Hq3⟩⟩ := slots_four' _ $$ Hq
  sl_regs zc hzc
  have hq : zc 15 = $w := by subst hzc; sl_simp; try decide
  have hzc2 : zc 2 = x 2 - 944 := by subst hzc; sl_simp; exact h2
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  ihave Hch := chunk_fill (x 2 - 904) (zc 15) $c (by rw [hq]; decide) $$ [Hq0 Hq1 Hq2 Hq3]
  · isplitl [Hq0]; · iexact Hq0
    isplitl [Hq1]; · iexact Hq1
    isplitl [Hq2]; · iexact Hq2
    iexact Hq3
  subst hzc))
set_option hygiene false in
/-- Give the chunk back to `HT`. -/
macro "e_unchunk" : tactic => `(tactic| (
  ihave Hch := bytes_slots 4 _ _ (by simp) $$ Hch
  ihave HT := (slots_split (a := x 2 - 904) (b := x 2 - 872) 4 96 (by bv_omega)).2 $$ [Hch HT]
  · isplitl [Hch]; · iapply slots_mv (by bv_omega) $$ Hch
    iexact HT))
macro "eclob" : tactic => `(tactic| (simp only [eClob, callerSaved]; clobbers))
set_option hygiene false in
/-- `out(o, sp + 32, nt)` and load `spec->left` (shared by `4000b844` and `4000bba4`). -/
macro "e844_pre" : tactic => `(tactic| (
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs w hw'
  have P := out_spec (x := w) (f := f) (os := os) (acc := acc) (dq := .own 1) (p := rwPerm)
    (bs := (w16.drop 16).take nt) (r := r) (Φ := Φ) (by subst hw'; sl_simp <;> exact hy0)
    (by subst hw'; sl_simp; rw [h2]; bv_omega) (by subst hw'; sl_simp; rw [h18]; simp; omega) rfl
    (by simp; omega)
  subst hw'
  simp (disch := decide) only [outK, updX_same, updX_ne, BitVec.reduceAnd] at P
  ihave HL : slots (y 2 - 128) 16 $$ [HL]
  · rw [h2]; iapply slots_mv (by bv_omega) $$ HL
  ihave Hk : sinkAt os (y 24) acc r $$ [Hk]
  · rw [h24]; iexact Hk
  ihave HW2 : bytesQ (y 2 + 32) (.own 1) rwPerm ((w16.drop 16).take nt) $$ [HW2]
  · rw [h2]; iapply bytesAt_mv (by simp [hw]; bv_omega) $$ HW2
  iapply P $$ Hc HL Hos Hk HW2
  iintro %os' %x' %⟨hcl, hs'⟩ HL Hos Hk HW2
  clear P
  have hx' : Clobbers x x' eClob := Clobbers.trans hy (Clobbers.trans (by eclob) (hcl.mono cmono))
  have e2 : x' 2 = x 2 - 944 := (hcl 2 (by decide)).trans (by sl_simp; exact h2)
  have e21 : x' 21 = x 11 := (hcl 21 (by decide)).trans (by sl_simp; exact h21)
  have e24 : x' 24 = x 10 := (hcl 24 (by decide)).trans (by sl_simp; exact h24)
  have e9 : x' 9 = BitVec.ofNat 64 fill := (hcl 9 (by decide)).trans (by sl_simp; exact h9)
  have ex0 : x' 0 = 0 := (hx' 0 (by decide)).trans hx0
  ihave HSl : ptsN (x' 21) (.own 1) rwPerm 4 left $$ [HSl]
  · rw [e21]; iexact HSl
  have ha21 : (x' 21).toNat % 4 = 0 := by rw [e21]; omega
  sl_step Hc
  ihave HL := slots_mv (b := x 2 - 1072) (by rw [h2]; bv_omega) $$ HL
  ihave Hk : sinkAt os' (x 10) (acc ++ (w16.drop 16).take nt) (r - nt) $$ [Hk]
  · rw [← h24]; simp only [List.length_take, List.length_drop, hw]
    rw [show min nt (24 - 16) = nt by omega]; iexact Hk
  ihave HSl : ptsN (x 11) (.own 1) rwPerm 4 left $$ [HSl]
  · rw [← e21]; iexact HSl
  ihave HW2 : bytesQ (x 2 - 928 + BitVec.ofNat 64 (min 16 w16.length)) (.own 1) rwPerm ((w16.drop 16).take nt) $$ [HW2]
  · rw [h2]; iapply bytesAt_mv (by simp [hw]; bv_omega) $$ HW2
  ihave HW := (bytesQ_split (w16.drop 16) nt _).2 $$ [HW2 HW3]
  · isplitl [HW2]; · iexact HW2
    iexact HW3
  ihave HW := (bytesQ_split w16 16 _).2 $$ [HW1 HW]
  · isplitl [HW1]; · iexact HW1
    iexact HW))
set_option hygiene false in
macro "e844_end" : tactic => `(tactic| (
  have hl0 : left = 0#32 := by sl_simp at hb; bv_decide
  have hE' : nt ≤ E := by rw [if_pos hl0] at hE; omega
  iapply K $$ %_ %os' %((w16.drop 16).take nt) %zv [] [HL Hp H8 HW HT] HK Hos [Hk] [HSl HSz HSw]
  · ipureintro
    refine ⟨Clobbers.trans hx' (by eclob), by sl_simp; exact e2, hs', by simp [hw]; omega, fun h => ?_⟩
    have h16 := htl h.1
    apply List.mem_iff_getElem.2
    refine ⟨0, by simp [hw]; omega, ?_⟩
    simp only [List.getElem_take, List.getElem_drop, Nat.add_zero]
    rw [← h16, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  · iapply eB_close hw; isplitl [HL]; · iexact HL
    isplitl [Hp]; · iexact Hp
    isplitl [H8]; · iexact H8
    isplitl [HW]; · iexact HW
    iexact HT
  · simp only [List.length_take, List.length_drop, hw]; rw [show min nt (24 - 16) = nt by omega]; iexact Hk
  · isplitl [HSl]; · iexact HSl
    isplitl [HSz]; · iexact HSz
    iexact HSw))
end eout

set_option autoImplicit false

omit G in
theorem clob_upd {x y : Nat → BitVec 64} {rs : List Nat} {j : Nat} {v : BitVec 64}
    (h : Clobbers x y rs) (hj : j ∈ rs) : Clobbers x (updX y j v) rs := by
  intro i hi
  have : i ≠ j := fun e => hi (e ▸ hj)
  simp only [updX, this, false_and, if_false]; exact h i hi
/-- `Clobbers x (updX … y …) rs` from `h : Clobbers x y rs`, one update at a time. -/
macro "eclobu" h:term : tactic => `(tactic| repeat' (first | exact $h | refine clob_upd ?_ (by decide)))
theorem anyBytes_open (a : Addr) (n : Nat) :
    anyBytes a n ⊢ ∃ bs : List Byte, ⌜bs.length = n⌝ ∗ bytesAt a rwPerm bs := by
  unfold anyBytes; exact .rfl
theorem sinkAt_open (os : OS) (o : Addr) (acc : List Byte) (r : Nat) :
    sinkAt os o acc r ⊢ ⌜o.toNat % 8 = 0 ∧ o.toNat + 32 < 2 ^ 64⌝ ∗ ∃ fp : BitVec 64,
      ptsN o sinkQ rwPerm 8 fp ∗ ptsN (o + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 acc.length) ∗
      ((⌜fp = 0⌝ ∗ sinkBuf o acc r) ∨ (⌜fp ≠ 0⌝ ∗ sinkFile os o fp)) := by
  unfold sinkAt; exact .rfl
theorem slot_close (a : Addr) (k : Nat) (bs : List Byte) (h : bs.length = 8) :
    bytesAt a rwPerm bs ∗ slots (a + 8) k ⊢ slots a (k + 1) := by
  iintro ⟨Hb, Hs⟩
  ihave Hb := bytes_slots 1 a bs (by simp [h]) $$ Hb
  ihave ⟨Hw, -⟩ := slots_succ.1 $$ Hb
  iapply slots_succ.2; isplitl [Hw]; · iexact Hw
  iexact Hs
set_option hygiene false in
/-- Return the digit slot to `HT` and `edig` to `anyBytes`. -/
macro "edig_close" : tactic => `(tactic| (
  ihave HT := slot_close (x 2 - 904) 99 (cb.set 0 b) hcb' $$ [HB HT]
  · isplitl [HB]; · iexact HB
    iapply slots_mv (by bv_omega) $$ HT
  ihave HD := anyBytes_of hds $$ HD))
set_option hygiene false in
/-- After the digit put, loop back to `4000baf4`. -/
macro "edig_loop" o:term:max : tactic => `(tactic| (
  have hi : i + 1 < m := by
    rcases Nat.lt_or_ge (i + 1) m with h | h
    · exact h
    · exfalso; apply hb; sl_simp; rw [g19, g22]
      rw [show m = i + 1 by omega]; bv_omega
  iapply IH $$ %(i + 1) %_ %$o %(acc ++ [b]) %(r - 1) %(E - 1) []
    [HL Hp H8 HW HT HF Hpr Hbn HD] Hos Hk HS K
  · ipureintro
    refine ⟨Clobbers.trans gc (by eclob), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hi, by omega, by omega,
      by omega⟩ <;> sl_simp
    · exact g2
    · exact g24
    · exact g21
    · exact g18
    · exact g9
    · exact g8
    · exact g20
    · rw [g19]; bv_omega
    · exact g22
  · isplitl [HL]; · iexact HL
    isplitl [Hp]; · iexact Hp
    isplitl [H8]; · iexact H8
    isplitl [HW]; · iexact HW
    isplitl [HT]; · iexact HT
    isplitl [HF]; · iexact HF
    isplitl [Hpr]; · iexact Hpr
    isplitl [Hbn]; · iexact Hbn
    iexact HD))
section edig
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {left : BitVec 32} {width : BitVec 64} {prec : BitVec 32}

end edig

set_option autoImplicit false

section e81
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {left : BitVec 32} {width : BitVec 64} {prec : BitVec 32}

end e81

set_option autoImplicit false

section e7
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {left : BitVec 32} {width : BitVec 64} {prec : BitVec 32}

end e7

section e7b
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {left : BitVec 32} {width : BitVec 64} {prec : BitVec 32}

end e7b

omit G in
theorem clob_fix {x z : Nat → BitVec 64} {j : Nat} {rs : List Nat} (h : Clobbers x z (j :: rs))
    (hj : z j = x j) : Clobbers x z rs := fun k hk => by
  by_cases e : k = j
  · subst e; exact hj
  · exact h k (by simp [hk, e])
section ebc
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {left : BitVec 32} {width : BitVec 64} {prec : BitVec 32}

end ebc

section eb7d
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {left : BitVec 32} {width : BitVec 64} {prec : BitVec 32}

end eb7d

section eb7b
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {left : BitVec 32} {width : BitVec 64} {prec : BitVec 32}

end eb7b

section eb72
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {left : BitVec 32} {width : BitVec 64} {prec : BitVec 32}

end eb72

set_option hygiene false in
/-- Rebuild `eA` from its 11 named parts. -/
macro "eA_close" : tactic => `(tactic| (
  isplitl [HL]; · iexact HL
  isplitl [Hp]; · iexact Hp
  isplitl [H8]; · iexact H8
  isplitl [HW]; · iexact HW
  isplitl [HT]; · iexact HT
  isplitl [H27]; · iexact H27
  isplitl [H26]; · iexact H26
  isplitl [HF]; · iexact HF
  isplitl [HKr]; · iexact HKr
  isplitl [Hbn]; · iexact Hbn
  iexact HD))
section eb96
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {left : BitVec 32} {width : BitVec 64} {prec : BitVec 32}

end eb96

section eb8f
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {left : BitVec 32} {width : BitVec 64} {prec : BitVec 32}

end eb8f

section edl
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {left : BitVec 32} {width : BitVec 64} {prec : BitVec 32}

end edl

/-- `fmt_e`'s NaN/infinity strings `"nan"`, `"inf"`, `"INF"`, `"NAN"`. -/
abbrev eStrs (pm : Perm) : IP :=
  iprop(bytesQ &"nan"#64 .discard pm [110, 97, 110] ∗ bytesQ &"inf"#64 .discard pm [105, 110, 102] ∗
    bytesQ &"INF"#64 .discard pm [73, 78, 70] ∗ bytesQ &"NAN"#64 .discard pm [78, 65, 78])
section eentry
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {left : BitVec 32} {width : BitVec 64} {prec : BitVec 32}

end eentry

section efmt
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {left zero : BitVec 32} {width : BitVec 64} {prec : BitVec 32}
  {os : OS} {acc : List Byte} {r : Nat}

/-- `fmt_e(o, spec, v, upper)` (`&fmt_e`): `%e`, emitting at most `eMax width prec` bytes, including an
`e` when lowercase and finite. -/
spec_theorem fmt_e_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (hr : eMax width prec ≤ r) (hr64 : r < 2 ^ 64) :
    ⊢ textCode -∗ □ bytesQ &"."#64 .discard pm [46] -∗ □ bytesQ &"-"#64 .discard pm [45] -∗
      □ eStrs pm -∗ slots (x 2 - 1072) 134 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗
      specAt (x 11) left zero width -∗ ptsN (x 11 + 16) (.own 1) rwPerm 4 prec -∗ bnAt eBn -∗
      anyBytes eDig 780 -∗ eK x f os acc r left width prec Φ -∗
      WP (AExpr.run ⟨&fmt_e#64, x, f⟩) {{ Φ }}

end efmt

end SafeJIT.Sep
