import JuicySteak.Sep.Fmt

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

set_option linter.unusedSectionVars false

/-! ## `%e`: `fmt_e` -/

/-- `fmt_e`'s static big integer `x`. -/
abbrev eBn : Addr := 0x40030270#64
/-- `fmt_e`'s static digit buffer `edig` (780 bytes). -/
abbrev eDig : Addr := 0x40030478#64

/-- A bound on the length of `fmt_e`'s output. -/
def eMax (width : BitVec 64) (prec : BitVec 32) : Nat := max width.toNat (14 + prec.toInt.toNat)

/-- `fmt_e`'s output contains an `e`: lowercase and a finite argument. -/
def EWant (x f : Nat → BitVec 64) : Prop := x 12 = 0 ∧ f 10 >>> 52#6 &&& 2047#64 ≠ 2047#64

/-- The registers `fmt_e`'s body may change (before restoring them). -/
abbrev eClob : List Nat := 1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: 22 :: 23 :: 24 :: 25 :: callerSaved

section epad
variable (f : Nat → BitVec 64) (Φ : Byte → IP) (sp o : Addr) (c : Byte)

/-- The continuation of one of `fmt_e`'s pad loops (chunk at `sp + 40`) emitting `m` copies of `c`. -/
abbrev epadK (exit : Addr) (cnt k : Nat) (y : Nat → BitVec 64) (os : OS) (acc : List Byte) (r m : Nat) : IP :=
  iprop(∀ y' os', ⌜Clobbers y y' (1 :: cnt :: k :: callerSaved) ∧ SameFds os os' ∧ y' cnt = 0⌝ -∗
    bytesAt (sp + 40) rwPerm (List.replicate 32 c) -∗ slots (sp - 128) 16 -∗ osIs os' -∗
    sinkAt os' o (acc ++ List.replicate m c) (r - m) -∗ WP (AExpr.run ⟨exit, y', f⟩) {{ Φ }})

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

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- `fmt_e`'s pad loops (`4000bc64`, `4000bd08`, `4000bb80`, `4000bbf4`): `out(o, chunk, k)` for
`k = min n 32` until `n = 0`. -/
theorem e_pad (hs : sp.toNat % 16 = 0) {pc : Addr} {cnt k lim : Nat}
    (hI : (pc, cnt, k, lim) = (0x4000bc64#64, 19, 25, 26) ∨ (pc, cnt, k, lim) = (0x4000bd08#64, 19, 23, 25) ∨
      (pc, cnt, k, lim) = (0x4000bb80#64, 8, 19, 20) ∨ (pc, cnt, k, lim) = (0x4000bbf4#64, 9, 8, 18)) :
    ⊢ textCode -∗ ∀ m y acc r os, ⌜y 0 = 0 ∧ y 2 = sp ∧ y 24 = o ∧ y 22 = sp + 40 ∧ y lim = 32 ∧
        y cnt = BitVec.ofNat 64 m ∧ 0 < m ∧ m < 2 ^ 64 ∧ m ≤ r⌝ -∗
      bytesAt (sp + 40) rwPerm (List.replicate 32 c) -∗ slots (sp - 128) 16 -∗ osIs os -∗ sinkAt os o acc r -∗
      epadK f Φ sp o c (pc + 36) cnt k y os acc r m -∗ WP (AExpr.run ⟨pc, y, f⟩) {{ Φ }} := by
  iintro #Hc
  rcases hI with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  · epad_tac 19 25 26
  · epad_tac 19 23 25
  · epad_tac 8 19 20
  · epad_tac 9 8 18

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
    ptsN o (.own 1) rwPerm 8 0 ∗ ptsN (o + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 acc.length) ∗
      ptsN (o + 8) (.own 1) rwPerm 8 buf ∗ ptsN (o + 8 + 8) (.own 1) rwPerm 8 cap ∗ bytesAt buf rwPerm ws ⊢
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
    ptsN o (.own 1) rwPerm 8 fp ∗ ptsN (o + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 acc.length) ∗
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

/-- `fmt_e`'s saved `s10`, `s11` slots and saved registers `s9` … `ra` (`sp + 840` … `sp + 936`). -/
abbrev eFrame (x : Nat → BitVec 64) : IP :=
  iprop(slots (x 2 - 104) 2 ∗ ptsN (x 2 - 88) (.own 1) rwPerm 8 (x 25) ∗
    ptsN (x 2 - 80) (.own 1) rwPerm 8 (x 24) ∗ ptsN (x 2 - 72) (.own 1) rwPerm 8 (x 23) ∗
    ptsN (x 2 - 64) (.own 1) rwPerm 8 (x 22) ∗ ptsN (x 2 - 56) (.own 1) rwPerm 8 (x 21) ∗
    ptsN (x 2 - 48) (.own 1) rwPerm 8 (x 20) ∗ ptsN (x 2 - 40) (.own 1) rwPerm 8 (x 19) ∗
    ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) ∗ ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) ∗
    ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) ∗ ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1))

/-- What `fmt_e` passes through untouched after its prologue. -/
abbrev eKeep (x : Nat → BitVec 64) (prec : BitVec 32) : IP :=
  iprop(eFrame x ∗ ptsN (x 11 + 16) (.own 1) rwPerm 4 prec ∗ bnAt eBn ∗ anyBytes eDig 780)

/-- `fmt_e`'s stack in its output phase: the callee area, the precision slot, slot 8, the 24 bytes
at `sp + 16` (first digit at `31`, exponent tail at `32`), and the 800-byte scratch area. -/
abbrev eB (x : Nat → BitVec 64) (prec : BitVec 32) (pv : BitVec 64) (w16 : List Byte) : IP :=
  iprop(slots (x 2 - 1072) 16 ∗ ptsN (x 2 - 944) (.own 1) rwPerm 8 pv ∗ word8 (x 2 - 936) ∗
    bytesAt (x 2 - 928) rwPerm w16 ∗ slots (x 2 - 904) 100 ∗ eKeep x prec)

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

/-- Reaching `fmt_e`'s epilogue (`4000b85c`) having emitted at most `E` more bytes on top of `acc`,
including an `e` if `W`. -/
abbrev eEndK (E : Nat) (W : Prop) : IP :=
  iprop(∀ y os' e zero', ⌜Clobbers x y eClob ∧ y 2 = x 2 - 944 ∧ SameFds os os' ∧ e.length ≤ E ∧
      (W → (101#8 : Byte) ∈ e)⌝ -∗
    slots (x 2 - 1072) 121 -∗ eKeep x prec -∗ osIs os' -∗ sinkAt os' (x 10) (acc ++ e) (r - e.length) -∗
    specAt (x 11) left zero' width -∗ WP (AExpr.run ⟨0x4000b85c#64, y, f⟩) {{ Φ }})

variable {x f os acc r left width prec Φ}

/-- Emitting `d` first. -/
theorem eEndK_step {os1 : OS} {d : List Byte} {E E' : Nat} {W W' : Prop} (hs : SameFds os os1)
    (hE : d.length + E' ≤ E) (hW : W → W' ∨ (101#8 : Byte) ∈ d) :
    eEndK x f os acc r left width prec Φ E W ⊢ eEndK x f os1 (acc ++ d) (r - d.length) left width prec Φ E' W' := by
  iintro K %y %os' %e %zv %⟨hy, h2, hs', he, hw⟩ HL HK Hos Hk HS
  iapply K $$ %y %os' %(d ++ e) %zv [] HL HK Hos [Hk] HS
  · ipureintro
    refine ⟨hy, h2, hs.trans hs', by simp; omega, fun h => ?_⟩
    rcases hW h with h' | h'
    · exact List.mem_append_right _ (hw h')
    · exact List.mem_append_left _ h'
  · rw [← List.append_assoc, List.length_append, Nat.sub_add_eq]; iexact Hk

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

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `4000b85c`: restore and return. -/
theorem e_exit (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) :
    ⊢ textCode -∗ eK x f os acc r left width prec Φ -∗
      eEndK x f os acc r left width prec Φ (eMax width prec) (EWant x f) := by
  iintro #Hc K %y %os' %e %zv %⟨hy, h2, hs, he, hw⟩ HL ⟨⟨HS2, H9, H8, H7, H6, H5, H4, H3, H2, H1, H0, Hra⟩, Hp, Hbn, Hd⟩
    Hos Hk HS
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc with H0
  sl_step Hc with Hra
  sl_step Hc with H1
  sl_step Hc with H2
  sl_step Hc with H3
  sl_step Hc with H6
  sl_step Hc with H4
  sl_step Hc with H5
  sl_step Hc with H7
  sl_step Hc with H8
  sl_step Hc with H9
  sl_step Hc; sl_step Hc
  iapply K $$ %os' %_ %e %zv [] [HL HS2 H9 H8 H7 H6 H5 H4 H3 H2 H1 H0 Hra] Hos Hk HS Hp Hbn Hd
  · ipureintro
    refine ⟨?_, hs, he, hw⟩
    intro j hj
    by_cases hj' : j ∈ eClob
    · simp only [eClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj hj'
      rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
      all_goals first
        | (exfalso; omega)
        | (simp (disch := decide) only [updX_same, updX_ne]; done)
        | (simp (disch := decide) only [updX_same, updX_ne]; rw [h2]; bv_omega)
    · simp only [eClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj'
      simp (disch := omega) only [updX_ne]
      exact hy j (by simp only [eClob, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or]; omega)
  · iapply (slots_split (a := x 2 - 1072) (b := x 2 - 104) 121 13 (by bv_omega)).2
    isplitl [HL]; · iexact HL
    iapply (slots_split (a := x 2 - 104) (b := x 2 - 88) 2 11 (by bv_omega)).2
    isplitl [HS2]; · iexact HS2
    simp only [slots]
    isplitl [H9]; · iexists _; iexact H9
    isplitl [H8]; · iexists _; rw [show x 2 - 88 + 8 = x 2 - 80 by bv_omega]; iexact H8
    isplitl [H7]; · iexists _; rw [show x 2 - 88 + 8 + 8 = x 2 - 72 by bv_omega]; iexact H7
    isplitl [H6]; · iexists _; rw [show x 2 - 88 + 8 + 8 + 8 = x 2 - 64 by bv_omega]; iexact H6
    isplitl [H5]; · iexists _; rw [show x 2 - 88 + 8 + 8 + 8 + 8 = x 2 - 56 by bv_omega]; iexact H5
    isplitl [H4]; · iexists _; rw [show x 2 - 88 + 8 + 8 + 8 + 8 + 8 = x 2 - 48 by bv_omega]; iexact H4
    isplitl [H3]; · iexists _; rw [show x 2 - 88 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 40 by bv_omega]; iexact H3
    isplitl [H2]; · iexists _; rw [show x 2 - 88 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 32 by bv_omega]; iexact H2
    isplitl [H1]; · iexists _; rw [show x 2 - 88 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 24 by bv_omega]; iexact H1
    isplitl [H0]; · iexists _; rw [show x 2 - 88 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 16 by bv_omega]; iexact H0
    isplitl [Hra]; · iexists _; rw [show x 2 - 88 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = x 2 - 8 by bv_omega]; iexact Hra
    iempintro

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
  sl_step Hc with Hq0; sl_step Hc with Hq1; sl_step Hc with Hq2; sl_step Hc with Hq3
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

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `4000bbbc`: right-pad with `fill` spaces, then the epilogue. -/
theorem e_bbbc (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) :
    ⊢ textCode -∗ ∀ y os acc r E fill pv w16 zv, ⌜Clobbers x y eClob ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 9 = BitVec.ofNat 64 fill ∧ fill ≤ E ∧ E ≤ r ∧ r < 2 ^ 64 ∧ w16.length = 24⌝ -∗
      eB x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E False -∗ WP (AExpr.run ⟨0x4000bbbc#64, y, f⟩) {{ Φ }} := by
  iintro #Hc %y %os %acc %r %E %fill %pv %w16 %zv %⟨hy, h2, h24, h9, hfE, hEr, hr64, hw⟩
    ⟨HL, Hp, H8, HW, HT, HK⟩ Hos Hk HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  iterate 7 sl_step Hc
  e_chunk 32#8 0x2020202020202020#64
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases hz
  · have hf0 : fill = 0 := by
      sl_simp at hz; rw [h9] at hz; have := congrArg BitVec.toNat hz; simp at this; omega
    subst hf0
    e_unchunk
    iapply K $$ %_ %os %([] : List Byte) %zv [] [HL Hp H8 HW HT] HK Hos [Hk] HS
    · ipureintro; exact ⟨Clobbers.trans hy (by eclob), by sl_simp; exact h2, SameFds.refl _, by simp, by simp⟩
    · iapply eB_close hw; isplitl [HL]; · iexact HL
      isplitl [Hp]; · iexact Hp
      isplitl [H8]; · iexact H8
      isplitl [HW]; · iexact HW
      iexact HT
    · simp only [List.append_nil, List.length_nil, Nat.sub_zero]; iexact Hk
  · sl_regs z hz'
    have hf0 : 0 < fill := by
      rcases Nat.eq_zero_or_pos fill with h | h
      · exfalso; apply hz; sl_simp; rw [h9, h]; rfl
      · exact h
    have hzc : Clobbers y z eClob := by subst hz'; eclob
    ihave HL := slots_mv (b := x 2 - 944 - 128) (by bv_omega) $$ HL
    iapply (e_pad (sp := x 2 - 944) (o := x 10) (c := 32#8) (by bv_omega) (Or.inr (Or.inr (Or.inr rfl))))
      $$ Hc %fill %z %acc %r %os [] [Hch] HL Hos Hk
    · ipureintro; subst hz'; sl_simp
      exact ⟨by sl_simp <;> exact hy0, h2, h24, by bv_omega, rfl, h9, hf0, by omega, by omega⟩
    · rw [show x 2 - 944 + 40 = x 2 - 904 by bv_omega]; iexact Hch
    iintro %y' %os' %⟨hc', hs', -⟩ Hch HL Hos Hk
    have hy' : Clobbers x y' eClob := Clobbers.trans (Clobbers.trans hy hzc) (hc'.mono cmono)
    simp only [BitVec.reduceAdd]
    sl_step Hc
    rw [show x 2 - 944 + 40 = x 2 - 904 by bv_omega]
    e_unchunk
    ihave HL := slots_mv (b := x 2 - 1072) (by bv_omega) $$ HL
    iapply K $$ %_ %os' %(List.replicate fill 32#8) %zv [] [HL Hp H8 HW HT] HK Hos [Hk] HS
    · ipureintro
      refine ⟨hy', ?_, hs', by simp; omega, fun h => h.elim⟩
      sl_simp; rw [hc' 2 (by decide)]; subst hz'; sl_simp; exact h2
    · iapply eB_close hw; isplitl [HL]; · iexact HL
      isplitl [Hp]; · iexact Hp
      isplitl [H8]; · iexact H8
      isplitl [HW]; · iexact HW
      iexact HT
    · simp only [List.length_replicate]; iexact Hk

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
  sl_step Hc with HSl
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

set_option hygiene false in
macro "e844_pad" : tactic => `(tactic| (
  have hl0 : left ≠ 0#32 := by intro h; apply hb; sl_simp; rw [h]; rfl
  have hfE : nt + fill ≤ E := by rw [if_neg hl0] at hE; omega
  ihave K := eEndK_step (d := (w16.drop 16).take nt) (E' := E - nt) (W' := False) hs' (by simp [hw]; omega)
    (fun h => by
      right
      have h16 := htl h.1
      apply List.mem_iff_getElem.2
      refine ⟨0, by simp [hw]; omega, ?_⟩
      simp only [List.getElem_take, List.getElem_drop, Nat.add_zero]
      rw [← h16, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl) $$ K
  simp only [List.length_take, List.length_drop, hw]
  rw [show min nt (24 - 16) = nt by omega]
  iapply e_bbbc hx0 hsp $$ Hc %_ %os' %_ %(r - nt) %(E - nt) %fill %pv %w16 %zv [] [HL Hp H8 HW HT HK] Hos Hk
    [HSl HSz HSw] K
  · ipureintro
    exact ⟨Clobbers.trans hx' (by eclob), by sl_simp; exact e2, by sl_simp; exact e24, by sl_simp; exact e9,
      by omega, by omega, by omega, hw⟩
  · isplitl [HL]; · iexact HL
    isplitl [Hp]; · iexact Hp
    isplitl [H8]; · iexact H8
    isplitl [HW]; · iexact HW
    isplitl [HT]; · iexact HT
    iexact HK
  · isplitl [HSl]; · iexact HSl
    isplitl [HSz]; · iexact HSz
    iexact HSw))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- `4000b844` / `4000bba4`: `out(o, tail, nt)`, then right-pad if `left`. -/
theorem e_b844 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) {pc : Addr}
    (hpc : pc = 0x4000b844#64 ∨ pc = 0x4000bba4#64) :
    ⊢ textCode -∗ ∀ y os acc r E nt fill pv w16 zv, ⌜Clobbers x y eClob ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 18 = BitVec.ofNat 64 nt ∧ y 9 = BitVec.ofNat 64 fill ∧ 1 ≤ nt ∧ nt ≤ 8 ∧
        w16.length = 24 ∧ (x 12 = 0 → w16.getD 16 0 = 101#8) ∧
        nt + (if left = 0#32 then 0 else fill) ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eB x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨pc, y, f⟩) {{ Φ }} := by
  iintro #Hc %y %os %acc %r %E %nt %fill %pv %w16 %zv
    %⟨hy, h2, h24, h21, h18, h9, hn1, hn8, hw, htl, hE, hEr, hr64⟩ ⟨HL, Hp, H8, HW, HT, HK⟩ Hos Hk
    ⟨HSl, HSz, HSw⟩ K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  ihave ⟨HW1, HW2⟩ := (bytesQ_split w16 16 (x 2 - 928)).1 $$ HW
  ihave ⟨HW2, HW3⟩ := (bytesQ_split (w16.drop 16) nt _).1 $$ HW2
  rcases hpc with rfl | rfl
  · e844_pre
    sl_step Hc
    sl_cases hb
    · e844_pad
    · sl_simp at hb; e844_end
  · e844_pre
    sl_step Hc
    sl_cases hb
    · e844_end
    · e844_pad

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `4000bb48`: `zc` zeros of exponent-side padding, then `4000b844`/`4000bba4`. -/
theorem e_bb48 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) :
    ⊢ textCode -∗ ∀ y os acc r E zc nt fill pv w16 zv, ⌜Clobbers x y eClob ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 18 = BitVec.ofNat 64 nt ∧ y 9 = BitVec.ofNat 64 fill ∧ y 8 = BitVec.ofNat 64 zc ∧
        1 ≤ nt ∧ nt ≤ 8 ∧ w16.length = 24 ∧ (x 12 = 0 → w16.getD 16 0 = 101#8) ∧
        zc + nt + (if left = 0#32 then 0 else fill) ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eB x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000bb48#64, y, f⟩) {{ Φ }} := by
  iintro #Hc %y %os %acc %r %E %zc %nt %fill %pv %w16 %zv
    %⟨hy, h2, h24, h21, h18, h9, h8, hn1, hn8, hw, htl, hE, hEr, hr64⟩ ⟨HL, Hp, H8, HW, HT, HK⟩ Hos Hk HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  iterate 7 sl_step Hc
  e_chunk 48#8 0x3030303030303030#64
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases hz
  · have hf0 : zc = 0 := by
      sl_simp at hz; rw [h8] at hz; have := congrArg BitVec.toNat hz; simp at this; omega
    subst hf0
    e_unchunk
    iapply e_b844 hx0 hsp hsa (Or.inl rfl) $$ Hc %_ %os %acc %r %E %nt %fill %pv %w16 %zv []
      [HL Hp H8 HW HT HK] Hos Hk HS K
    · ipureintro
      exact ⟨Clobbers.trans hy (by eclob), by sl_simp; exact h2, by sl_simp; exact h24, by sl_simp; exact h21,
        by sl_simp; exact h18, by sl_simp; exact h9, hn1, hn8, hw, htl, by omega, hEr, hr64⟩
    · isplitl [HL]; · iexact HL
      isplitl [Hp]; · iexact Hp
      isplitl [H8]; · iexact H8
      isplitl [HW]; · iexact HW
      isplitl [HT]; · iexact HT
      iexact HK
  · sl_regs z hz'
    have hf0 : 0 < zc := by
      rcases Nat.eq_zero_or_pos zc with h | h
      · exfalso; apply hz; sl_simp; rw [h8, h]; rfl
      · exact h
    have hzc : Clobbers y z eClob := by subst hz'; eclob
    ihave HL := slots_mv (b := x 2 - 944 - 128) (by bv_omega) $$ HL
    iapply (e_pad (sp := x 2 - 944) (o := x 10) (c := 48#8) (by bv_omega) (Or.inr (Or.inr (Or.inl rfl))))
      $$ Hc %zc %z %acc %r %os [] [Hch] HL Hos Hk
    · ipureintro; subst hz'; sl_simp
      exact ⟨by sl_simp <;> exact hy0, h2, h24, by bv_omega, rfl, h8, hf0, by omega, by omega⟩
    · rw [show x 2 - 944 + 40 = x 2 - 904 by bv_omega]; iexact Hch
    iintro %y' %os' %⟨hc', hs', -⟩ Hch HL Hos Hk
    have hy' : Clobbers x y' eClob := Clobbers.trans (Clobbers.trans hy hzc) (hc'.mono cmono)
    simp only [BitVec.reduceAdd]
    rw [show x 2 - 944 + 40 = x 2 - 904 by bv_omega]
    e_unchunk
    ihave HL := slots_mv (b := x 2 - 1072) (by bv_omega) $$ HL
    ihave K := eEndK_step (d := List.replicate zc 48#8) (E' := E - zc) (W' := EWant x f) hs'
      (by simp; omega) (fun h => Or.inl h) $$ K
    simp only [List.length_replicate]
    iapply e_b844 hx0 hsp hsa (Or.inr rfl) $$ Hc %_ %os' %_ %(r - zc) %(E - zc) %nt %fill %pv %w16 %zv []
      [HL Hp H8 HW HT HK] Hos Hk HS K
    · ipureintro
      have g : ∀ j, j ∈ [2, 24, 21, 18, 9] → y' j = z j := fun j hj => hc' j (by
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false]; omega)
      have g2 := g 2 (by simp); have g24 := g 24 (by simp); have g21 := g 21 (by simp)
      have g18 := g 18 (by simp); have g9 := g 9 (by simp)
      subst hz'; sl_simp at g2 g24 g21 g18 g9
      exact ⟨hy', g2.trans h2, g24.trans h24, g21.trans h21, g18.trans h18, g9.trans h9, hn1, hn8, hw, htl,
        by omega, by omega, by omega⟩
    · isplitl [HL]; · iexact HL
      isplitl [Hp]; · iexact Hp
      isplitl [H8]; · iexact H8
      isplitl [HW]; · iexact HW
      isplitl [HT]; · iexact HT
      iexact HK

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
      ptsN o (.own 1) rwPerm 8 fp ∗ ptsN (o + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 acc.length) ∗
      ((⌜fp = 0⌝ ∗ sinkBuf o acc r) ∨ (⌜fp ≠ 0⌝ ∗ sinkFile os o fp)) := by
  unfold sinkAt; exact .rfl

theorem slot_open (a : Addr) (k : Nat) :
    slots a (k + 1) ⊢ ∃ bs : List Byte, ⌜bs.length = 8⌝ ∗ bytesAt a rwPerm bs ∗ slots (a + 8) k := by
  iintro H
  ihave ⟨⟨%w, Hw⟩, Hs⟩ := slots_succ.1 $$ H
  iexists bytesOf 8 w
  isplitr; · ipureintro; exact bytesOf_length 8 w
  rw [ptsN_eq_bytes]; isplitl [Hw]; · iexact Hw
  iexact Hs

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
/-- After the digit put, leave the loop via `4000bb44`. The current registers are an update of `x'`
(`gc`, `g2` … `g22`). -/
macro "edig_exit" o:term:max : tactic => `(tactic| (
  have hi : i + 1 = m := by
    sl_simp at hb; (try simp only [Decidable.not_not, ne_eq] at hb); rw [g19, g22] at hb; bv_omega
  sl_step Hc
  iapply e_bb48 hx0 hsp hsa $$ Hc %_ %$o %(acc ++ [b]) %(r - 1) %(E - 1) %(p - m) %nt %fill %pv %w16 %zv []
    [HL Hp H8 HW HT HF Hpr Hbn HD] Hos Hk HS K
  · ipureintro
    refine ⟨Clobbers.trans gc (by eclob), ?_, ?_, ?_, ?_, ?_, ?_, hn1, hn8, hw, htl, by omega, by omega,
      by omega⟩ <;> sl_simp
    · exact g2
    · exact g24
    · exact g21
    · exact g18
    · exact g9
    · rw [g8, g20]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  · isplitl [HL]; · iexact HL
    isplitl [Hp]; · iexact Hp
    isplitl [H8]; · iexact H8
    isplitl [HW]; · iexact HW
    isplitl [HT]; · iexact HT
    isplitl [HF]; · iexact HF
    isplitl [Hpr]; · iexact Hpr
    isplitl [Hbn]; · iexact Hbn
    iexact HD))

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

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- The mantissa digit loop at `4000baf4`: one byte per digit `edig[i+1]`, `i < m`. -/
theorem e_dig (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0)
    (p m nt fill : Nat) (pv : BitVec 64) (w16 : List Byte) (zv : BitVec 32)
    (hm : m ≤ 779) (hmp : m ≤ p) (hp : p < 2 ^ 64) (hn1 : 1 ≤ nt) (hn8 : nt ≤ 8) (hw : w16.length = 24)
    (htl : x 12 = 0 → w16.getD 16 0 = 101#8) :
    ⊢ textCode -∗ ∀ i y os acc r E, ⌜Clobbers x y eClob ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 18 = BitVec.ofNat 64 nt ∧ y 9 = BitVec.ofNat 64 fill ∧ y 8 = BitVec.ofNat 64 p ∧
        y 20 = BitVec.ofNat 64 m ∧ y 19 = eDig + BitVec.ofNat 64 i ∧ y 22 = eDig + BitVec.ofNat 64 m ∧ i < m ∧
        (m - i) + (p - m) + nt + (if left = 0#32 then 0 else fill) ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eB x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000baf4#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro %i %y %os %acc %r %E %⟨hy, h2, h24, h21, h18, h9, h8, h20, h19, h22, him, hE, hEr, hr64⟩
    ⟨HL, Hp, H8, HW, HT, HF, Hpr, Hbn, HD⟩ Hos Hk HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  ihave ⟨%ds, %hds, HD⟩ := anyBytes_open _ _ $$ HD
  have ea : y 19 + 1 = eDig + BitVec.ofNat 64 (i + 1) := by rw [h19]; bv_omega
  ihave ⟨Hd, HDw⟩ := bytesQ_read ds (i + 1) eDig (by omega) $$ HD
  sl_step Hc with Hd
  ihave HD := HDw $$ Hd
  ihave ⟨%ho, %fp, Hfp, Hlen, HT'⟩ := sinkAt_open _ _ _ _ $$ Hk
  ihave Hfp : ptsN (y 24) (.own 1) rwPerm 8 fp $$ [Hfp]
  · rw [h24]; iexact Hfp
  sl_step Hc with Hfp
  sl_step Hc; sl_step Hc
  ihave ⟨HB, HT⟩ := (slots_split (a := x 2 - 904) (b := x 2 - 896) 1 99 (by bv_omega)).1 $$ HT
  ihave ⟨%cb, %hcb, HB, -⟩ := slot_open (x 2 - 904) 0 $$ HB
  ihave ⟨Hb, HBw⟩ := bytesQ_write cb 0 (x 2 - 904) (by omega) $$ HB
  sl_step Hc with Hb
  ihave HB := HBw $$ Hb
  sl_step Hc; sl_step Hc
  generalize hbd : BitVec.extractLsb' 0 8 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
    (BitVec.setWidth 64 (ds.getD (i + 1) 0) + 48#64))) = b
  have hcb' : (cb.set 0 b).length = 8 := by simp [hcb]
  sl_cases hf
  · icases HT' with (⟨%hne, -⟩ | ⟨%hne, Hw1, Hw2, %fd, %u, %af, %pos, %hout, HFl⟩)
    · exfalso; apply hf; sl_simp; exact hne
    sl_step Hc
    sl_regs z hz
    have P := stdio_write_spec (x := z) (f := f) (os := os) (fd := fd) (u := u) (af := af)
      (dq := .own 1) (p := rwPerm) (bs := (cb.set 0 b).take 1) (Φ := Φ)
      (by subst hz; sl_simp <;> exact hy0) (by subst hz; sl_simp; rw [h2]; bv_omega)
      (by subst hz; sl_simp; simp [hcb]) rfl hout (pos := pos)
    subst hz
    simp (disch := decide) only [swK, updX_same, updX_ne, BitVec.reduceAnd] at P
    ihave ⟨HL1, HL⟩ := (slots_split (a := x 2 - 1072) (b := x 2 - 1040) 4 12 (by bv_omega)).1 $$ HL
    ihave HL : slots (y 2 - 96) 12 $$ [HL]
    · rw [h2]; iapply slots_mv (by bv_omega) $$ HL
    ihave ⟨HB1, HB2⟩ := (bytesQ_split (cb.set 0 b) 1 (x 2 - 904)).1 $$ HB
    ihave HB1 : bytesQ (y 2 + 40) (.own 1) rwPerm ((cb.set 0 b).take 1) $$ [HB1]
    · rw [h2, show x 2 - 944 + 40 = x 2 - 904 by bv_omega]; iexact HB1
    iapply P $$ Hc HL Hos HFl HB1
    iintro %os' %x' %pos' %⟨hcl, hs'⟩ HL Hos HFl HB1
    clear P
    have hx' : Clobbers x x' eClob := Clobbers.trans hy (Clobbers.trans (by eclob) (hcl.mono cmono))
    have e2 : x' 2 = x 2 - 944 := (hcl 2 (by decide)).trans (by sl_simp; exact h2)
    have e24 : x' 24 = x 10 := (hcl 24 (by decide)).trans (by sl_simp; exact h24)
    have gc : Clobbers x x' eClob := hx'
    have g2 := e2
    have g24 := e24
    have g19 : x' 19 = eDig + BitVec.ofNat 64 i := (hcl 19 (by decide)).trans (by sl_simp; exact h19)
    have g21 : x' 21 = x 11 := (hcl 21 (by decide)).trans (by sl_simp; exact h21)
    have g18 : x' 18 = BitVec.ofNat 64 nt := (hcl 18 (by decide)).trans (by sl_simp; exact h18)
    have g9 : x' 9 = BitVec.ofNat 64 fill := (hcl 9 (by decide)).trans (by sl_simp; exact h9)
    have g8 : x' 8 = BitVec.ofNat 64 p := (hcl 8 (by decide)).trans (by sl_simp; exact h8)
    have g20 : x' 20 = BitVec.ofNat 64 m := (hcl 20 (by decide)).trans (by sl_simp; exact h20)
    have g22 : x' 22 = eDig + BitVec.ofNat 64 m := (hcl 22 (by decide)).trans (by sl_simp; exact h22)
    ihave Hlen : ptsN (x' 24 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 acc.length) $$ [Hlen]
    · rw [e24]; iexact Hlen
    sl_step Hc with Hlen
    sl_step Hc
    sl_step Hc with Hlen
    sl_step Hc
    sl_step Hc
    ihave HB1 : bytesQ (x 2 - 904) (.own 1) rwPerm ((cb.set 0 b).take 1) $$ [HB1]
    · rw [h2, show x 2 - 944 + 40#64 = x 2 - 904 by bv_omega]; iexact HB1
    ihave HB := (bytesQ_split (cb.set 0 b) 1 (x 2 - 904)).2 $$ [HB1 HB2]
    · isplitl [HB1]; · iexact HB1
      iexact HB2
    ihave HL : slots (x 2 - 1040) 12 $$ [HL]
    · rw [h2]; iapply slots_mv (by bv_omega) $$ HL
    ihave HL := (slots_split (a := x 2 - 1072) (b := x 2 - 1040) 4 12 (by bv_omega)).2 $$ [HL1 HL]
    · isplitl [HL1]; · iexact HL1
      iexact HL
    ihave Hfp : ptsN (x 10) (.own 1) rwPerm 8 fp $$ [Hfp]
    · rw [← h24]; iexact Hfp
    have hl1 : BitVec.ofNat 64 acc.length + 1#64 = BitVec.ofNat 64 (acc ++ [b]).length := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    ihave Hlen : ptsN (x 10 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 (acc ++ [b]).length) $$ [Hlen]
    · rw [← e24, ← hl1]; iexact Hlen
    ihave Hk := sinkAt_file (os := os') (acc := acc ++ [b]) (r := r - 1) ho hf (hout.of_same hs')
      $$ [Hfp Hlen Hw1 Hw2 HFl]
    · isplitl [Hfp]; · iexact Hfp
      isplitl [Hlen]; · iexact Hlen
      isplitl [Hw1]; · iexact Hw1
      isplitl [Hw2]; · iexact Hw2
      iexact HFl
    ihave K := eEndK_step (d := [b]) (E' := E - 1) (W' := EWant x f) hs' (by simp; omega)
      (fun h => Or.inl h) $$ K
    simp only [List.length_singleton]
    edig_close
    sl_cases hb
    · edig_exit os'
    · edig_loop os'
  · have hf0 : fp = 0 := by sl_simp at hf; exact Classical.not_not.mp hf
    subst hf0
    icases HT' with (⟨%-, HBf⟩ | ⟨%hne, -⟩)
    all_goals first | (exfalso; exact hne rfl) | skip
    icases HBf with ⟨%buf, %cap, %ws, Hbuf, Hcap, %⟨hlr, hws, hpre⟩, Hws⟩
    have gc : Clobbers x y eClob := hy
    have g2 := h2
    have g24 := h24
    have g19 := h19
    have g21 := h21
    have g18 := h18
    have g9 := h9
    have g8 := h8
    have g20 := h20
    have g22 := h22
    have hs' : SameFds os os := SameFds.refl _
    ihave Hlen : ptsN (y 24 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 acc.length) $$ [Hlen]
    · rw [h24]; iexact Hlen
    ihave Hcap : ptsN (y 24 + 8 + 8) (.own 1) rwPerm 8 cap $$ [Hcap]
    · rw [h24]; iexact Hcap
    ihave Hbuf : ptsN (y 24 + 8) (.own 1) rwPerm 8 buf $$ [Hbuf]
    · rw [h24]; iexact Hbuf
    sl_step Hc with Hlen
    sl_step Hc with Hcap
    sl_step Hc
    sl_step Hc
    have hl1 : BitVec.ofNat 64 acc.length + 1#64 = BitVec.ofNat 64 (acc ++ [b]).length := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    ihave K := eEndK_step (d := [b]) (E' := E - 1) (W' := EWant x f) hs' (by simp; omega)
      (fun h => Or.inl h) $$ K
    simp only [List.length_singleton]
    sl_cases hc
    · have hc' : ¬ acc.length + 1 < cap.toNat := by
        sl_simp at hc; intro h; apply hc
        simp only [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      obtain ⟨hlr', hws', hpre'⟩ := sinkBuf_put_skip b (by omega) hlr hws hpre hc'
      sl_step Hc with Hlen
      sl_step Hc
      sl_step Hc
      ihave Hfp : ptsN (x 10) (.own 1) rwPerm 8 0 $$ [Hfp]
      · rw [← h24]; iexact Hfp
      ihave Hlen : ptsN (x 10 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 (acc ++ [b]).length) $$ [Hlen]
      · rw [← h24, ← hl1]; iexact Hlen
      ihave Hcap : ptsN (x 10 + 8 + 8) (.own 1) rwPerm 8 cap $$ [Hcap]
      · rw [← h24]; iexact Hcap
      ihave Hbuf : ptsN (x 10 + 8) (.own 1) rwPerm 8 buf $$ [Hbuf]
      · rw [← h24]; iexact Hbuf
      ihave Hk := sinkAt_buf (os := os) (acc := acc ++ [b]) (r := r - 1) ho hlr' hws' hpre'
        $$ [Hfp Hlen Hbuf Hcap Hws]
      · isplitl [Hfp]; · iexact Hfp
        isplitl [Hlen]; · iexact Hlen
        isplitl [Hbuf]; · iexact Hbuf
        isplitl [Hcap]; · iexact Hcap
        iexact Hws
      edig_close
      sl_cases hb
      · edig_exit os
      · edig_loop os
    · have hc' : acc.length + 1 < cap.toNat := by
        sl_simp at hc; have h := Classical.not_not.mp hc
        simp only [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat] at h; omega
      obtain ⟨hk, hlr', hws', hpre'⟩ := sinkBuf_put_st b (by omega) hlr hws hpre hc'
      sl_step Hc with Hbuf
      ihave ⟨Hb0, HBw⟩ := bytesQ_read (cb.set 0 b) 0 (x 2 - 904) (by omega) $$ HB
      sl_step Hc with Hb0
      ihave HB := HBw $$ Hb0
      sl_step Hc
      sl_step Hc
      ihave ⟨Hw0, HWw⟩ := bytesQ_write ws acc.length buf hk $$ Hws
      sl_step Hc with Hw0
      ihave Hws := HWw $$ Hw0
      sl_step Hc with Hlen
      sl_step Hc
      sl_step Hc with Hlen
      sl_step Hc
      have hbb : (cb.set 0 b).getD 0 0 = b := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega : 0 < cb.length)]; rfl
      rw [hbb]
      ihave Hfp : ptsN (x 10) (.own 1) rwPerm 8 0 $$ [Hfp]
      · rw [← h24]; iexact Hfp
      ihave Hlen : ptsN (x 10 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 (acc ++ [b]).length) $$ [Hlen]
      · rw [← h24, ← hl1]; iexact Hlen
      ihave Hcap : ptsN (x 10 + 8 + 8) (.own 1) rwPerm 8 cap $$ [Hcap]
      · rw [← h24]; iexact Hcap
      ihave Hbuf : ptsN (x 10 + 8) (.own 1) rwPerm 8 buf $$ [Hbuf]
      · rw [← h24]; iexact Hbuf
      ihave Hk := sinkAt_buf (os := os) (acc := acc ++ [b]) (r := r - 1) ho hlr' hws' hpre'
        $$ [Hfp Hlen Hbuf Hcap Hws]
      · isplitl [Hfp]; · iexact Hfp
        isplitl [Hlen]; · iexact Hlen
        isplitl [Hbuf]; · iexact Hbuf
        isplitl [Hcap]; · iexact Hcap
        iexact Hws
      edig_close
      sl_cases hb
      · edig_loop os
      · edig_exit os

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `4000bab0`: store the length after the `.`, then the digits `edig[1 .. min (nd - 1) P]` or none. -/
theorem e_bab0 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0)
    (P nd nt fill : Nat) (pv : BitVec 64) (w16 : List Byte) (zv : BitVec 32)
    (hP0 : 0 < P) (hP : P < 2 ^ 64) (hnd : nd ≤ 780) (hn1 : 1 ≤ nt) (hn8 : nt ≤ 8) (hw : w16.length = 24)
    (htl : x 12 = 0 → w16.getD 16 0 = 101#8) :
    ⊢ textCode -∗ ∀ y os0 os acc r E (v : BitVec 64), ⌜Clobbers x y eClob ∧ SameFds os0 os ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 18 = BitVec.ofNat 64 nt ∧ y 9 = BitVec.ofNat 64 fill ∧ y 8 = BitVec.ofNat 64 P ∧
        y 20 = BitVec.ofNat 64 nd ∧ y 14 = BitVec.ofNat 64 acc.length ∧
        ((x 10).toNat % 8 = 0 ∧ (x 10).toNat + 32 < 2 ^ 64) ∧ 1 + P + nt + (if left = 0#32 then 0 else fill) ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eB x prec pv w16 -∗ osIs os -∗ ptsN (x 10 + 8 + 8 + 8) (.own 1) rwPerm 8 v -∗
      (ptsN (x 10 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 (acc ++ [46#8]).length) -∗
        sinkAt os (x 10) (acc ++ [46#8]) (r - 1)) -∗ specAt (x 11) left zv width -∗
      eEndK x f os0 acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000bab0#64, y, f⟩) {{ Φ }} := by
  iintro #Hc %y %os0 %os %acc %r %E %v %⟨hy, hs0, h2, h24, h21, h18, h9, h8, h20, h14, ho, hE, hEr, hr64⟩ HB Hos Hlen Hcl HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  ihave Hlen : ptsN (y 24 + 8 + 8 + 8) (.own 1) rwPerm 8 v $$ [Hlen]
  · rw [h24]; iexact Hlen
  sl_step Hc
  sl_step Hc with Hlen
  ihave Hlen : ptsN (x 10 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 (acc ++ [46#8]).length) $$ [Hlen]
  · rw [← h24]
    have : y 14 + 1#64 = BitVec.ofNat 64 (acc ++ [46#8]).length := by
      rw [h14]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    sl_simp; rw [this]; iexact Hlen
  ihave Hk := Hcl $$ Hlen
  ihave K := eEndK_step (d := [46#8]) (E' := E - 1) (W' := EWant x f) hs0 (by simp; omega)
    (fun h => Or.inl h) $$ K
  simp only [List.length_singleton]
  sl_step Hc
  sl_step Hc
  sl_cases hb
  · have hnd1 : nd ≤ 1 := by
      have key : ∀ w : BitVec 64, w ≤ 780#64 → (1#64).slt w = false → w ≤ 1#64 := by intro w; bv_decide
      sl_simp at hb; rw [h20] at hb
      have := key (BitVec.ofNat 64 nd) (by rw [BitVec.le_def]; simp; omega) (by simpa using hb)
      rw [BitVec.le_def] at this; simp at this; omega
    iapply e_bb48 hx0 hsp hsa $$ Hc %_ %os %(acc ++ [46#8]) %(r - 1) %(E - 1) %P %nt %fill %pv %w16 %zv []
      HB Hos Hk HS K
    ipureintro
    refine ⟨Clobbers.trans hy (by eclob), ?_, ?_, ?_, ?_, ?_, ?_, hn1, hn8, hw, htl, by omega, by omega,
      by omega⟩ <;> sl_simp <;> assumption
  · have hnd2 : 2 ≤ nd := by
      rcases Nat.lt_or_ge nd 2 with h | h
      · exfalso; apply hb; sl_simp; rw [h20]
        have key : ∀ w : BitVec 64, w ≤ 1#64 → (1#64).slt w = false := by intro w; bv_decide
        simpa using key (BitVec.ofNat 64 nd) (by rw [BitVec.le_def]; simp; omega)
      · exact h
    sl_step Hc
    sl_step Hc
    sl_cases hc
    · have hm : nd - 1 ≤ P := by
        sl_simp at hc; rw [h8, h20] at hc; bv_omega
      iterate 4 sl_step Hc
      iapply e_dig hx0 hsp hsa P (nd - 1) nt fill pv w16 zv (by omega) hm hP hn1 hn8 hw htl $$ Hc %0 %_ %os
        %(acc ++ [46#8]) %(r - 1) %(E - 1) [] HB Hos Hk HS K
      ipureintro
      refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, by omega, by omega,
        by omega⟩
      · sl_simp; exact h2
      · sl_simp; exact h24
      · sl_simp; exact h21
      · sl_simp; exact h18
      · sl_simp; exact h9
      · sl_simp; exact h8
      · sl_simp; rw [h20]; bv_omega
      · sl_simp
      · sl_simp; rw [h20]; bv_omega
    · have hm : P < nd - 1 := by
        sl_simp at hc; rw [h8, h20] at hc; bv_omega
      iterate 5 sl_step Hc
      iapply e_dig hx0 hsp hsa P P nt fill pv w16 zv (by omega) (Nat.le_refl _) hP hn1 hn8 hw htl $$ Hc %0 %_ %os
        %(acc ++ [46#8]) %(r - 1) %(E - 1) [] HB Hos Hk HS K
      ipureintro
      refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, by omega, by omega,
        by omega⟩
      · sl_simp; exact h2
      · sl_simp; exact h24
      · sl_simp; exact h21
      · sl_simp; exact h18
      · sl_simp; exact h9
      · sl_simp; exact h8
      · sl_simp; exact h8
      · sl_simp
      · sl_simp; rw [h8]; bv_omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `4000ba94`: `out(o, ".", 1)` (inlined), then `4000bab0`. -/
theorem e_ba94 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (P nd nt fill : Nat) (pv : BitVec 64) (w16 : List Byte) (zv : BitVec 32)
    (hP0 : 0 < P) (hP : P < 2 ^ 64) (hnd : nd ≤ 780) (hn1 : 1 ≤ nt) (hn8 : nt ≤ 8) (hw : w16.length = 24)
    (htl : x 12 = 0 → w16.getD 16 0 = 101#8) :
    ⊢ textCode -∗ □ bytesQ 0x4000e548#64 .discard pm [46] -∗ ∀ y os acc r E, ⌜Clobbers x y eClob ∧
        y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 18 = BitVec.ofNat 64 nt ∧ y 9 = BitVec.ofNat 64 fill ∧ y 8 = BitVec.ofNat 64 P ∧
        y 20 = BitVec.ofNat 64 nd ∧ y 14 = BitVec.ofNat 64 acc.length ∧
        y 15 + 2#64 = BitVec.ofNat 64 (acc.length + 1) ∧
        1 + P + nt + (if left = 0#32 then 0 else fill) ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eB x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000ba94#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM %y %os %acc %r %E %⟨hy, h2, h24, h21, h18, h9, h8, h20, h14, h15, hE, hEr, hr64⟩
    ⟨HL, Hp, H8, HW, HT, HF, Hpr, Hbn, HD⟩ Hos Hk HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  ihave ⟨%ho, %fp, Hfp, Hlen, HT'⟩ := sinkAt_open _ _ _ _ $$ Hk
  ihave Hfp : ptsN (y 24) (.own 1) rwPerm 8 fp $$ [Hfp]
  · rw [h24]; iexact Hfp
  sl_step Hc with Hfp
  sl_step Hc
  sl_cases hf
  · have hf0 : fp = 0 := by sl_simp at hf; exact hf
    subst hf0
    icases HT' with (⟨%-, HBf⟩ | ⟨%hne, -⟩)
    all_goals first | (exfalso; exact hne rfl) | skip
    icases HBf with ⟨%buf, %cap, %ws, Hbuf, Hcap, %⟨hlr, hws, hpre⟩, Hws⟩
    ihave Hcap : ptsN (y 24 + 8 + 8) (.own 1) rwPerm 8 cap $$ [Hcap]
    · rw [h24]; iexact Hcap
    ihave Hbuf : ptsN (y 24 + 8) (.own 1) rwPerm 8 buf $$ [Hbuf]
    · rw [h24]; iexact Hbuf
    sl_step Hc with Hcap
    sl_step Hc
    sl_step Hc
    have hr1 : 1 ≤ r := by omega
    ihave Hfp : ptsN (x 10) (.own 1) rwPerm 8 0 $$ [Hfp]
    · rw [← h24]; iexact Hfp
    sl_cases hc
    · have hc' : ¬ acc.length + 1 < cap.toNat := by
        sl_simp at hc; rw [h15] at hc; intro h; apply hc
        simp only [BitVec.lt_def, BitVec.toNat_ofNat]; omega
      obtain ⟨hlr', hws', hpre'⟩ := sinkBuf_put_skip (46#8) hr1 hlr hws hpre hc'
      ihave Hcap : ptsN (x 10 + 8 + 8) (.own 1) rwPerm 8 cap $$ [Hcap]
      · rw [← h24]; iexact Hcap
      ihave Hbuf : ptsN (x 10 + 8) (.own 1) rwPerm 8 buf $$ [Hbuf]
      · rw [← h24]; iexact Hbuf
      ihave Hcl : (ptsN (x 10 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 (acc ++ [46#8]).length) -∗
          sinkAt os (x 10) (acc ++ [46#8]) (r - 1)) $$ [Hfp Hbuf Hcap Hws]
      · iintro Hl
        iapply sinkAt_buf (os := os) ho hlr' hws' hpre'
        isplitl [Hfp]; · iexact Hfp
        isplitl [Hl]; · iexact Hl
        isplitl [Hbuf]; · iexact Hbuf
        isplitl [Hcap]; · iexact Hcap
        iexact Hws
      iapply e_bab0 hx0 hsp hsa P nd nt fill pv w16 zv hP0 hP hnd hn1 hn8 hw htl $$ Hc %_ %os %os %acc %r %E
        %_ [] [HL Hp H8 HW HT HF Hpr Hbn HD] Hos Hlen Hcl HS K
      · ipureintro
        refine ⟨Clobbers.trans hy (by eclobu (fun _ _ => rfl : Clobbers y y eClob)), SameFds.refl _, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ho, hE, hEr, hr64⟩
        · sl_simp; exact h2
        · sl_simp; exact h24
        · sl_simp; exact h21
        · sl_simp; exact h18
        · sl_simp; exact h9
        · sl_simp; exact h8
        · sl_simp; exact h20
        · sl_simp; exact h14
      · isplitl [HL]; · iexact HL
        isplitl [Hp]; · iexact Hp
        isplitl [H8]; · iexact H8
        isplitl [HW]; · iexact HW
        isplitl [HT]; · iexact HT
        isplitl [HF]; · iexact HF
        isplitl [Hpr]; · iexact Hpr
        isplitl [Hbn]; · iexact Hbn
        iexact HD
    · have hc' : acc.length + 1 < cap.toNat := by
        sl_simp at hc; have h := Classical.not_not.mp hc; rw [h15] at h
        simp only [BitVec.lt_def, BitVec.toNat_ofNat] at h; omega
      obtain ⟨hk, hlr', hws', hpre'⟩ := sinkBuf_put_st (46#8) hr1 hlr hws hpre hc'
      sl_step Hc with Hbuf
      sl_step Hc
      sl_step Hc
      ihave ⟨Hw0, HWw⟩ := bytesQ_write ws acc.length buf hk $$ Hws
      sl_step Hc with Hw0
      ihave Hws := HWw $$ Hw0
      ihave Hlen : ptsN (y 24 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 acc.length) $$ [Hlen]
      · rw [h24]; iexact Hlen
      sl_step Hc with Hlen
      sl_step Hc
      ihave Hlen : ptsN (x 10 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 acc.length) $$ [Hlen]
      · rw [← h24]; iexact Hlen
      ihave Hcap : ptsN (x 10 + 8 + 8) (.own 1) rwPerm 8 cap $$ [Hcap]
      · rw [← h24]; iexact Hcap
      ihave Hbuf : ptsN (x 10 + 8) (.own 1) rwPerm 8 buf $$ [Hbuf]
      · rw [← h24]; iexact Hbuf
      ihave Hcl : (ptsN (x 10 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 (acc ++ [46#8]).length) -∗
          sinkAt os (x 10) (acc ++ [46#8]) (r - 1)) $$ [Hfp Hbuf Hcap Hws]
      · iintro Hl
        iapply sinkAt_buf (os := os) ho hlr' hws' hpre'
        isplitl [Hfp]; · iexact Hfp
        isplitl [Hl]; · iexact Hl
        isplitl [Hbuf]; · iexact Hbuf
        isplitl [Hcap]; · iexact Hcap
        iexact Hws
      iapply e_bab0 hx0 hsp hsa P nd nt fill pv w16 zv hP0 hP hnd hn1 hn8 hw htl $$ Hc %_ %os %os %acc %r %E
        %_ [] [HL Hp H8 HW HT HF Hpr Hbn HD] Hos Hlen Hcl HS K
      · ipureintro
        refine ⟨Clobbers.trans hy (by eclobu (fun _ _ => rfl : Clobbers y y eClob)), SameFds.refl _, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ho, hE, hEr, hr64⟩
        · sl_simp; exact h2
        · sl_simp; exact h24
        · sl_simp; exact h21
        · sl_simp; exact h18
        · sl_simp; exact h9
        · sl_simp; exact h8
        · sl_simp; exact h20
        · sl_simp
      · isplitl [HL]; · iexact HL
        isplitl [Hp]; · iexact Hp
        isplitl [H8]; · iexact H8
        isplitl [HW]; · iexact HW
        isplitl [HT]; · iexact HT
        isplitl [HF]; · iexact HF
        isplitl [Hpr]; · iexact Hpr
        isplitl [Hbn]; · iexact Hbn
        iexact HD
  · icases HT' with (⟨%hne, -⟩ | ⟨%hne, Hw1, Hw2, %fd, %u, %af, %pos, %hout, HFl⟩)
    · exfalso; apply hf; sl_simp; exact hne
    iterate 4 sl_step Hc
    sl_regs z hz
    have P := stdio_write_spec (x := z) (f := f) (os := os) (fd := fd) (u := u) (af := af)
      (dq := .discard) (p := pm) (bs := [46#8]) (Φ := Φ)
      (by subst hz; sl_simp <;> exact hy0) (by subst hz; sl_simp; rw [h2]; bv_omega)
      (by subst hz; sl_simp; rfl) hpm hout (pos := pos)
    subst hz
    simp (disch := decide) only [swK, updX_same, updX_ne, BitVec.reduceAnd] at P
    ihave ⟨HL1, HL⟩ := (slots_split (a := x 2 - 1072) (b := x 2 - 1040) 4 12 (by bv_omega)).1 $$ HL
    ihave HL : slots (y 2 - 96) 12 $$ [HL]
    · rw [h2]; iapply slots_mv (by bv_omega) $$ HL
    iapply P $$ Hc HL Hos HFl HM
    iintro %os' %x' %pos' %⟨hcl, hs'⟩ HL Hos HFl -
    clear P
    have hx' : Clobbers x x' eClob := Clobbers.trans hy (Clobbers.trans (by eclob) (hcl.mono cmono))
    have e2 : x' 2 = x 2 - 944 := (hcl 2 (by decide)).trans (by sl_simp; exact h2)
    have e24 : x' 24 = x 10 := (hcl 24 (by decide)).trans (by sl_simp; exact h24)
    ihave Hlen : ptsN (x' 24 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 acc.length) $$ [Hlen]
    · rw [e24]; iexact Hlen
    sl_step Hc with Hlen
    ihave HL : slots (x 2 - 1040) 12 $$ [HL]
    · rw [h2]; iapply slots_mv (by bv_omega) $$ HL
    ihave HL := (slots_split (a := x 2 - 1072) (b := x 2 - 1040) 4 12 (by bv_omega)).2 $$ [HL1 HL]
    · isplitl [HL1]; · iexact HL1
      iexact HL
    ihave Hfp : ptsN (x 10) (.own 1) rwPerm 8 fp $$ [Hfp]
    · rw [← h24]; iexact Hfp
    ihave Hlen : ptsN (x 10 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 acc.length) $$ [Hlen]
    · rw [← e24]; iexact Hlen
    ihave Hcl : (ptsN (x 10 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 (acc ++ [46#8]).length) -∗
        sinkAt os' (x 10) (acc ++ [46#8]) (r - 1)) $$ [Hfp Hw1 Hw2 HFl]
    · iintro Hl
      iapply sinkAt_file (os := os') ho hf (hout.of_same hs')
      isplitl [Hfp]; · iexact Hfp
      isplitl [Hl]; · iexact Hl
      isplitl [Hw1]; · iexact Hw1
      isplitl [Hw2]; · iexact Hw2
      iexact HFl
    iapply e_bab0 hx0 hsp hsa P nd nt fill pv w16 zv hP0 hP hnd hn1 hn8 hw htl $$ Hc %_ %os %os' %acc %r %E
      %_ [] [HL Hp H8 HW HT HF Hpr Hbn HD] Hos Hlen Hcl HS K
    · ipureintro
      refine ⟨Clobbers.trans hx' (by eclobu (fun _ _ => rfl : Clobbers x' x' eClob)), hs', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ho, hE, hEr, hr64⟩
      · sl_simp; exact e2
      · sl_simp; exact e24
      · sl_simp; exact (hcl 21 (by decide)).trans (by sl_simp; exact h21)
      · sl_simp; exact (hcl 18 (by decide)).trans (by sl_simp; exact h18)
      · sl_simp; exact (hcl 9 (by decide)).trans (by sl_simp; exact h9)
      · sl_simp; exact (hcl 8 (by decide)).trans (by sl_simp; exact h8)
      · sl_simp; exact (hcl 20 (by decide)).trans (by sl_simp; exact h20)
      · sl_simp
    · isplitl [HL]; · iexact HL
      isplitl [Hp]; · iexact Hp
      isplitl [H8]; · iexact H8
      isplitl [HW]; · iexact HW
      isplitl [HT]; · iexact HT
      isplitl [HF]; · iexact HF
      isplitl [Hpr]; · iexact Hpr
      isplitl [Hbn]; · iexact Hbn
      iexact HD


end edig


set_option autoImplicit false

set_option hygiene false in
/-- At `4000ba94` (`pv ≠ 0`): continue with `.` and the digits. Registers are an update of `w` (`gc`, `g2` …). -/
macro "e81_dot" o:term:max w:term:max : tactic => `(tactic| (
  have hP0 : 0 < P := by
    rcases Nat.eq_zero_or_pos P with h | h
    · exfalso; apply hz; sl_simp; (try rw [g0]); rw [hpv, h]; rfl
    · exact h
  iapply e_ba94 hx0 hsp hsa pm hpm P nd nt fill pv w16 zv hP0 hP hnd hn1 hn8 hw htl $$ Hc HM %_ %$o
    %(acc ++ [w16.getD 15 0]) %(r - 1) %(E - 1) [] [HL Hp H8 HW HT HF Hpr Hbn HD] Hos Hk HS K
  · ipureintro
    refine ⟨Clobbers.trans gc (by eclobu (fun _ _ => rfl : Clobbers $w $w eClob)), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, hEd hP0, by omega, by omega⟩
    · sl_simp; exact g2
    · sl_simp; exact g24
    · sl_simp; exact g21
    · sl_simp; exact g18
    · sl_simp; exact g9
    · sl_simp; exact g8
    · sl_simp; exact g20
    · sl_simp; simp only [List.length_append, List.length_singleton]; bv_omega
    · sl_simp; simp only [List.length_append, List.length_singleton]; bv_omega
  · isplitl [HL]; · iexact HL
    isplitl [Hp]; · iexact Hp
    isplitl [H8]; · iexact H8
    isplitl [HW]; · iexact HW
    isplitl [HT]; · iexact HT
    isplitl [HF]; · iexact HF
    isplitl [Hpr]; · iexact Hpr
    isplitl [Hbn]; · iexact Hbn
    iexact HD))

set_option hygiene false in
/-- At `4000b844` (`pv = 0`): the exponent. -/
macro "e81_end" o:term:max w:term:max : tactic => `(tactic| (
  have hP0 : P = 0 := by
    sl_simp at hz; (try simp only [Decidable.not_not, ne_eq] at hz); (try rw [g0] at hz); rw [hpv] at hz
    have := congrArg BitVec.toNat hz; simp only [BitVec.toNat_ofNat] at this; rw [show BitVec.toNat (0 : BitVec 64) = 0 from rfl] at this; omega
  iapply e_b844 hx0 hsp hsa (Or.inl rfl) $$ Hc %_ %$o %(acc ++ [w16.getD 15 0]) %(r - 1) %(E - 1) %nt %fill
    %pv %w16 %zv [] [HL Hp H8 HW HT HF Hpr Hbn HD] Hos Hk HS K
  · ipureintro
    refine ⟨Clobbers.trans gc (by eclobu (fun _ _ => rfl : Clobbers $w $w eClob)), ?_, ?_, ?_, ?_, ?_, hn1, hn8,
      hw, htl, hEe hP0, by omega, by omega⟩
    · sl_simp; exact g2
    · sl_simp; exact g24
    · sl_simp; exact g21
    · sl_simp; exact g18
    · sl_simp; exact g9
  · isplitl [HL]; · iexact HL
    isplitl [Hp]; · iexact Hp
    isplitl [H8]; · iexact H8
    isplitl [HW]; · iexact HW
    isplitl [HT]; · iexact HT
    isplitl [HF]; · iexact HF
    isplitl [Hpr]; · iexact Hpr
    isplitl [Hbn]; · iexact Hbn
    iexact HD))

section e81
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {left : BitVec 32} {width : BitVec 64} {prec : BitVec 32}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `4000b81c`: `out(o, sp + 31, 1)` (the first digit, inlined), then `.` and the rest if `pv ≠ 0`. -/
theorem e_b81c (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (P nd nt fill : Nat) (pv : BitVec 64) (w16 : List Byte) (zv : BitVec 32)
    (hpv : pv = BitVec.ofNat 64 P) (hP : P < 2 ^ 64) (hnd : nd ≤ 780) (hn1 : 1 ≤ nt) (hn8 : nt ≤ 8)
    (hw : w16.length = 24) (htl : x 12 = 0 → w16.getD 16 0 = 101#8) :
    ⊢ textCode -∗ □ bytesQ 0x4000e548#64 .discard pm [46] -∗ ∀ y os acc r E, ⌜Clobbers x y eClob ∧
        y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 18 = BitVec.ofNat 64 nt ∧ y 9 = BitVec.ofNat 64 fill ∧ y 8 = BitVec.ofNat 64 P ∧
        y 20 = BitVec.ofNat 64 nd ∧
        1 + (if P = 0 then 0 else P + 1) + nt + (if left = 0#32 then 0 else fill) ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eB x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000b81c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM %y %os %acc %r %E %⟨hy, h2, h24, h21, h18, h9, h8, h20, hE, hEr, hr64⟩
    ⟨HL, Hp, H8, HW, HT, HF, Hpr, Hbn, HD⟩ Hos Hk HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hEd : 0 < P → 1 + P + nt + (if left = 0#32 then 0 else fill) ≤ E - 1 := by
    intro h; rw [if_neg (by omega)] at hE; omega
  have hEe : P = 0 → nt + (if left = 0#32 then 0 else fill) ≤ E - 1 := by
    intro h; rw [if_pos h] at hE; omega
  have hr1 : 1 ≤ r := by omega
  have hl1 : BitVec.ofNat 64 acc.length + 1#64 = BitVec.ofNat 64 (acc ++ [w16.getD 15 0]).length := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  ihave ⟨%ho, %fp, Hfp, Hlen, HT'⟩ := sinkAt_open _ _ _ _ $$ Hk
  ihave Hfp : ptsN (y 24) (.own 1) rwPerm 8 fp $$ [Hfp]
  · rw [h24]; iexact Hfp
  sl_step Hc with Hfp
  sl_step Hc
  sl_cases hf
  · have hf0 : fp = 0 := by sl_simp at hf; exact hf
    subst hf0
    icases HT' with (⟨%-, HBf⟩ | ⟨%hne, -⟩)
    all_goals first | (exfalso; exact hne rfl) | skip
    icases HBf with ⟨%buf, %cap, %ws, Hbuf, Hcap, %⟨hlr, hws, hpre⟩, Hws⟩
    have gc : Clobbers x y eClob := hy
    have g0 := hy0
    have g2 := h2
    have g24 := h24
    have g21 := h21
    have g18 := h18
    have g9 := h9
    have g8 := h8
    have g20 := h20
    ihave Hlen : ptsN (y 24 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 acc.length) $$ [Hlen]
    · rw [h24]; iexact Hlen
    ihave Hcap : ptsN (y 24 + 8 + 8) (.own 1) rwPerm 8 cap $$ [Hcap]
    · rw [h24]; iexact Hcap
    ihave Hbuf : ptsN (y 24 + 8) (.own 1) rwPerm 8 buf $$ [Hbuf]
    · rw [h24]; iexact Hbuf
    ihave Hp : ptsN (y 2) (.own 1) rwPerm 8 pv $$ [Hp]
    · rw [h2]; iexact Hp
    sl_step Hc with Hlen
    sl_step Hc with Hcap
    sl_step Hc
    sl_step Hc
    ihave Hfp : ptsN (x 10) (.own 1) rwPerm 8 0 $$ [Hfp]
    · rw [← h24]; iexact Hfp
    ihave K := eEndK_step (d := [w16.getD 15 0]) (E' := E - 1) (W' := EWant x f) (SameFds.refl os)
      (by simp; omega) (fun h => Or.inl h) $$ K
    simp only [List.length_singleton]
    sl_cases hc
    · have hc' : ¬ acc.length + 1 < cap.toNat := by
        sl_simp at hc; intro h; apply hc
        simp only [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      obtain ⟨hlr', hws', hpre'⟩ := sinkBuf_put_skip (w16.getD 15 0) hr1 hlr hws hpre hc'
      sl_step Hc with Hp
      sl_step Hc with Hlen
      ihave Hp : ptsN (x 2 - 944) (.own 1) rwPerm 8 pv $$ [Hp]
      · rw [← h2]; iexact Hp
      ihave Hlen : ptsN (x 10 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 (acc ++ [w16.getD 15 0]).length) $$ [Hlen]
      · rw [← h24, ← hl1]; iexact Hlen
      ihave Hcap : ptsN (x 10 + 8 + 8) (.own 1) rwPerm 8 cap $$ [Hcap]
      · rw [← h24]; iexact Hcap
      ihave Hbuf : ptsN (x 10 + 8) (.own 1) rwPerm 8 buf $$ [Hbuf]
      · rw [← h24]; iexact Hbuf
      ihave Hk := sinkAt_buf (os := os) (acc := acc ++ [w16.getD 15 0]) (r := r - 1) ho hlr' hws' hpre'
        $$ [Hfp Hlen Hbuf Hcap Hws]
      · isplitl [Hfp]; · iexact Hfp
        isplitl [Hlen]; · iexact Hlen
        isplitl [Hbuf]; · iexact Hbuf
        isplitl [Hcap]; · iexact Hcap
        iexact Hws
      sl_step Hc
      sl_cases hz
      · e81_dot os y
      · e81_end os y
    · have hc' : acc.length + 1 < cap.toNat := by
        sl_simp at hc; have h := Classical.not_not.mp hc
        simp only [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat] at h; omega
      obtain ⟨hk, hlr', hws', hpre'⟩ := sinkBuf_put_st (w16.getD 15 0) hr1 hlr hws hpre hc'
      sl_step Hc with Hbuf
      have ea : y 2 + 31 = x 2 - 928 + BitVec.ofNat 64 15 := by rw [h2]; bv_omega
      ihave ⟨Hb, HWr⟩ := bytesQ_read w16 15 (x 2 - 928) (by omega) $$ HW
      sl_step Hc with Hb
      ihave HW := HWr $$ Hb
      sl_step Hc
      ihave ⟨Hw0, HWw⟩ := bytesQ_write ws acc.length buf hk $$ Hws
      sl_step Hc with Hw0
      ihave Hws := HWw $$ Hw0
      sl_step Hc with Hlen
      sl_step Hc with Hp
      sl_step Hc
      sl_step Hc with Hlen
      ihave Hp : ptsN (x 2 - 944) (.own 1) rwPerm 8 pv $$ [Hp]
      · rw [← h2]; iexact Hp
      ihave Hlen : ptsN (x 10 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 (acc ++ [w16.getD 15 0]).length) $$ [Hlen]
      · rw [← h24, ← hl1]; iexact Hlen
      ihave Hcap : ptsN (x 10 + 8 + 8) (.own 1) rwPerm 8 cap $$ [Hcap]
      · rw [← h24]; iexact Hcap
      ihave Hbuf : ptsN (x 10 + 8) (.own 1) rwPerm 8 buf $$ [Hbuf]
      · rw [← h24]; iexact Hbuf
      ihave Hk := sinkAt_buf (os := os) (acc := acc ++ [w16.getD 15 0]) (r := r - 1) ho hlr' hws' hpre'
        $$ [Hfp Hlen Hbuf Hcap Hws]
      · isplitl [Hfp]; · iexact Hfp
        isplitl [Hlen]; · iexact Hlen
        isplitl [Hbuf]; · iexact Hbuf
        isplitl [Hcap]; · iexact Hcap
        iexact Hws
      sl_step Hc
      sl_cases hz
      · e81_end os y
      · e81_dot os y
  · icases HT' with (⟨%hne, -⟩ | ⟨%hne, Hw1, Hw2, %fd, %u, %af, %pos, %hout, HFl⟩)
    · exfalso; apply hf; sl_simp; exact hne
    iterate 3 sl_step Hc
    sl_regs z hz
    have P := stdio_write_spec (x := z) (f := f) (os := os) (fd := fd) (u := u) (af := af)
      (dq := .own 1) (p := rwPerm) (bs := (w16.drop 15).take 1) (Φ := Φ)
      (by subst hz; sl_simp <;> exact hy0) (by subst hz; sl_simp; rw [h2]; bv_omega)
      (by subst hz; sl_simp; simp [hw]) rfl hout (pos := pos)
    subst hz
    simp (disch := decide) only [swK, updX_same, updX_ne, BitVec.reduceAnd] at P
    ihave ⟨HL1, HL⟩ := (slots_split (a := x 2 - 1072) (b := x 2 - 1040) 4 12 (by bv_omega)).1 $$ HL
    ihave HL : slots (y 2 - 96) 12 $$ [HL]
    · rw [h2]; iapply slots_mv (by bv_omega) $$ HL
    ihave ⟨HW1, HW2⟩ := (bytesQ_split w16 15 (x 2 - 928)).1 $$ HW
    ihave ⟨HW2, HW3⟩ := (bytesQ_split (w16.drop 15) 1 _).1 $$ HW2
    ihave HW2 : bytesQ (y 2 + 31) (.own 1) rwPerm ((w16.drop 15).take 1) $$ [HW2]
    · rw [h2, show x 2 - 944 + 31 = x 2 - 928 + BitVec.ofNat 64 (min 15 w16.length) by rw [hw]; bv_omega]
      iexact HW2
    iapply P $$ Hc HL Hos HFl HW2
    iintro %os' %x' %pos' %⟨hcl, hs'⟩ HL Hos HFl HW2
    clear P
    have gc : Clobbers x x' eClob := Clobbers.trans hy (Clobbers.trans (by eclob) (hcl.mono cmono))
    have g0 : x' 0 = 0 := (hcl 0 (by decide)).trans (by sl_simp <;> exact hy0)
    have g2 : x' 2 = x 2 - 944 := (hcl 2 (by decide)).trans (by sl_simp; exact h2)
    have g24 : x' 24 = x 10 := (hcl 24 (by decide)).trans (by sl_simp; exact h24)
    have g21 : x' 21 = x 11 := (hcl 21 (by decide)).trans (by sl_simp; exact h21)
    have g18 : x' 18 = BitVec.ofNat 64 nt := (hcl 18 (by decide)).trans (by sl_simp; exact h18)
    have g9 : x' 9 = BitVec.ofNat 64 fill := (hcl 9 (by decide)).trans (by sl_simp; exact h9)
    have g8 : x' 8 = BitVec.ofNat 64 P := (hcl 8 (by decide)).trans (by sl_simp; exact h8)
    have g20 : x' 20 = BitVec.ofNat 64 nd := (hcl 20 (by decide)).trans (by sl_simp; exact h20)
    ihave HW2 : bytesQ (x 2 - 928 + BitVec.ofNat 64 (min 15 w16.length)) (.own 1) rwPerm ((w16.drop 15).take 1)
      $$ [HW2]
    · rw [← show x 2 - 944 + 31 = x 2 - 928 + BitVec.ofNat 64 (min 15 w16.length) by rw [hw]; bv_omega, ← h2]
      iexact HW2
    ihave HW2 := (bytesQ_split (w16.drop 15) 1 _).2 $$ [HW2 HW3]
    · isplitl [HW2]; · iexact HW2
      iexact HW3
    ihave HW := (bytesQ_split w16 15 (x 2 - 928)).2 $$ [HW1 HW2]
    · isplitl [HW1]; · iexact HW1
      iexact HW2
    ihave HL : slots (x 2 - 1040) 12 $$ [HL]
    · rw [h2]; iapply slots_mv (by bv_omega) $$ HL
    ihave HL := (slots_split (a := x 2 - 1072) (b := x 2 - 1040) 4 12 (by bv_omega)).2 $$ [HL1 HL]
    · isplitl [HL1]; · iexact HL1
      iexact HL
    ihave Hlen : ptsN (x' 24 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 acc.length) $$ [Hlen]
    · rw [g24]; iexact Hlen
    ihave Hp : ptsN (x' 2) (.own 1) rwPerm 8 pv $$ [Hp]
    · rw [g2]; iexact Hp
    sl_step Hc with Hlen
    sl_step Hc
    sl_step Hc with Hp
    sl_step Hc with Hlen
    ihave Hp : ptsN (x 2 - 944) (.own 1) rwPerm 8 pv $$ [Hp]
    · rw [← g2]; iexact Hp
    ihave Hlen : ptsN (x 10 + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 (acc ++ [w16.getD 15 0]).length) $$ [Hlen]
    · rw [← g24, ← hl1]; iexact Hlen
    ihave Hfp : ptsN (x 10) (.own 1) rwPerm 8 fp $$ [Hfp]
    · rw [← h24]; iexact Hfp
    ihave Hk := sinkAt_file (os := os') (acc := acc ++ [w16.getD 15 0]) (r := r - 1) ho hf (hout.of_same hs')
      $$ [Hfp Hlen Hw1 Hw2 HFl]
    · isplitl [Hfp]; · iexact Hfp
      isplitl [Hlen]; · iexact Hlen
      isplitl [Hw1]; · iexact Hw1
      isplitl [Hw2]; · iexact Hw2
      iexact HFl
    ihave K := eEndK_step (d := [w16.getD 15 0]) (E' := E - 1) (W' := EWant x f) hs'
      (by simp; omega) (fun h => Or.inl h) $$ K
    simp only [List.length_singleton]
    sl_step Hc
    sl_cases hz
    · e81_dot os' x'
    · e81_end os' x'

end e81


set_option autoImplicit false

section e7
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {left : BitVec 32} {width : BitVec 64} {prec : BitVec 32}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `4000bccc`: `fill` zeros (`zero`-padding), then the first digit at `4000b81c`. -/
theorem e_bccc (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (P nd nt fill : Nat) (pv : BitVec 64) (w16 : List Byte) (zv : BitVec 32)
    (hpv : pv = BitVec.ofNat 64 P) (hP : P < 2 ^ 64) (hnd : nd ≤ 780) (hn1 : 1 ≤ nt) (hn8 : nt ≤ 8)
    (hw : w16.length = 24) (htl : x 12 = 0 → w16.getD 16 0 = 101#8) :
    ⊢ textCode -∗ □ bytesQ 0x4000e548#64 .discard pm [46] -∗ ∀ y os acc r E, ⌜Clobbers x y eClob ∧
        y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 18 = BitVec.ofNat 64 nt ∧ y 9 = BitVec.ofNat 64 fill ∧ y 8 = BitVec.ofNat 64 P ∧
        y 20 = BitVec.ofNat 64 nd ∧ fill < 2 ^ 64 ∧
        fill + 1 + (if P = 0 then 0 else P + 1) + nt + (if left = 0#32 then 0 else fill) ≤ E ∧ E ≤ r ∧
        r < 2 ^ 64⌝ -∗
      eB x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000bccc#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM %y %os %acc %r %E %⟨hy, h2, h24, h21, h18, h9, h8, h20, hfl, hE, hEr, hr64⟩
    ⟨HL, Hp, H8, HW, HT, HK⟩ Hos Hk HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  iterate 7 sl_step Hc
  e_chunk 48#8 0x3030303030303030#64
  iterate 4 sl_step Hc
  sl_cases hz
  · have hf0 : fill = 0 := by
      sl_simp at hz; rw [h9] at hz; have := congrArg BitVec.toNat hz; simp at this; omega
    subst hf0
    e_unchunk
    iapply e_b81c hx0 hsp hsa pm hpm P nd nt 0 pv w16 zv hpv hP hnd hn1 hn8 hw htl $$ Hc HM %_ %os %acc %r %E []
      [HL Hp H8 HW HT HK] Hos Hk HS K
    · ipureintro
      refine ⟨Clobbers.trans hy (by eclobu (fun _ _ => rfl : Clobbers y y eClob)), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        by omega, hEr, hr64⟩
      · sl_simp; exact h2
      · sl_simp; exact h24
      · sl_simp; exact h21
      · sl_simp; exact h18
      · sl_simp; exact h9
      · sl_simp; exact h8
      · sl_simp; exact h20
    · isplitl [HL]; · iexact HL
      isplitl [Hp]; · iexact Hp
      isplitl [H8]; · iexact H8
      isplitl [HW]; · iexact HW
      isplitl [HT]; · iexact HT
      iexact HK
  · sl_regs z hz'
    have hf0 : 0 < fill := by
      rcases Nat.eq_zero_or_pos fill with h | h
      · exfalso; apply hz; sl_simp; rw [h9, h]; rfl
      · exact h
    have hzc : Clobbers y z eClob := by subst hz'; eclobu (fun _ _ => rfl : Clobbers y y eClob)
    ihave HL := slots_mv (b := x 2 - 944 - 128) (by bv_omega) $$ HL
    iapply (e_pad (sp := x 2 - 944) (o := x 10) (c := 48#8) (by bv_omega) (Or.inr (Or.inl rfl)))
      $$ Hc %fill %z %acc %r %os [] [Hch] HL Hos Hk
    · ipureintro; subst hz'; sl_simp
      exact ⟨by sl_simp <;> exact hy0, h2, h24, by bv_omega, rfl, h9, hf0, hfl, by omega⟩
    · rw [show x 2 - 944 + 40 = x 2 - 904 by bv_omega]; iexact Hch
    iintro %y' %os' %⟨hc', hs', -⟩ Hch HL Hos Hk
    have hy' : Clobbers x y' eClob := Clobbers.trans (Clobbers.trans hy hzc) (hc'.mono cmono)
    simp only [BitVec.reduceAdd]
    sl_step Hc
    rw [show x 2 - 944 + 40 = x 2 - 904 by bv_omega]
    e_unchunk
    ihave HL := slots_mv (b := x 2 - 1072) (by bv_omega) $$ HL
    ihave K := eEndK_step (d := List.replicate fill 48#8) (E' := E - fill) (W' := EWant x f) hs'
      (by simp; omega) (fun h => Or.inl h) $$ K
    simp only [List.length_replicate]
    iapply e_b81c hx0 hsp hsa pm hpm P nd nt fill pv w16 zv hpv hP hnd hn1 hn8 hw htl $$ Hc HM %_ %os'
      %(acc ++ List.replicate fill 48#8) %(r - fill) %(E - fill) [] [HL Hp H8 HW HT HK] Hos Hk HS K
    · ipureintro
      have g : ∀ j, j ∈ [2, 24, 21, 18, 9, 8, 20] → y' j = z j := fun j hj => hc' j (by
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false]; omega)
      have g2 := g 2 (by simp); have g24 := g 24 (by simp); have g21 := g 21 (by simp)
      have g18 := g 18 (by simp); have g9 := g 9 (by simp); have g8 := g 8 (by simp)
      have g20 := g 20 (by simp)
      subst hz'; sl_simp at g2 g24 g21 g18 g9 g8 g20
      refine ⟨Clobbers.trans hy' (by eclobu (fun _ _ => rfl : Clobbers y' y' eClob)), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        by omega, by omega, by omega⟩
      · sl_simp; exact g2.trans h2
      · sl_simp; exact g24.trans h24
      · sl_simp; exact g21.trans h21
      · sl_simp; exact g18.trans h18
      · sl_simp; exact g9.trans h9
      · sl_simp; exact g8.trans h8
      · sl_simp; exact g20.trans h20
    · isplitl [HL]; · iexact HL
      isplitl [Hp]; · iexact Hp
      isplitl [H8]; · iexact H8
      isplitl [HW]; · iexact HW
      isplitl [HT]; · iexact HT
      iexact HK

end e7

set_option hygiene false in
/-- From `x'` (after `out("-", neg)`), continue at `4000b81c`. -/
macro "e7_81" hb:term : tactic => `(tactic| (
  iapply e_b81c hx0 hsp hsa pm hpm P nd nt fill pv w16 zv hpv hP hnd hn1 hn8 hw htl $$ Hc HM %_ %os'
    %(acc ++ List.replicate neg 45) %(r - neg) %(E - neg) [] [HL Hp H8 HW HT HK] Hos Hk [HSl HSz HSw] K
  · ipureintro
    refine ⟨Clobbers.trans gc (by eclobu (fun _ _ => rfl : Clobbers x' x' eClob)), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      $hb, by omega, by omega⟩
    · sl_simp; exact g2
    · sl_simp; exact g24
    · sl_simp; exact g21
    · sl_simp; exact g18
    · sl_simp; exact g9
    · sl_simp; exact g8
    · sl_simp; exact g20
  · isplitl [HL]; · iexact HL
    isplitl [Hp]; · iexact Hp
    isplitl [H8]; · iexact H8
    isplitl [HW]; · iexact HW
    isplitl [HT]; · iexact HT
    iexact HK
  · isplitl [HSl]; · iexact HSl
    isplitl [HSz]; · iexact HSz
    iexact HSw))

section e7b
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {left : BitVec 32} {width : BitVec 64} {prec : BitVec 32}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `4000b7f8`: `out(o, "-", neg)`, then zero-pad if `!left && zero`, then the digits. -/
theorem e_b7f8 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (P nd nt fill neg : Nat) (pv : BitVec 64) (w16 : List Byte) (zv : BitVec 32)
    (hpv : pv = BitVec.ofNat 64 P) (hP : P < 2 ^ 64) (hnd : nd ≤ 780) (hn1 : 1 ≤ nt) (hn8 : nt ≤ 8)
    (hneg : neg ≤ 1) (hfl : fill < 2 ^ 64)
    (hw : w16.length = 24) (htl : x 12 = 0 → w16.getD 16 0 = 101#8) :
    ⊢ textCode -∗ □ bytesQ 0x4000e548#64 .discard pm [46] -∗ □ bytesQ 0x4000e2f0#64 .discard pm [45] -∗
      ∀ y os acc r E, ⌜Clobbers x y eClob ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 18 = BitVec.ofNat 64 nt ∧ y 9 = BitVec.ofNat 64 fill ∧ y 8 = BitVec.ofNat 64 P ∧
        y 20 = BitVec.ofNat 64 nd ∧ y 23 = BitVec.ofNat 64 neg ∧
        neg + (if left = 0#32 ∧ zv ≠ 0#32 then fill else 0) + 1 + (if P = 0 then 0 else P + 1) + nt +
          (if left = 0#32 then 0 else fill) ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eB x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000b7f8#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM #HN %y %os %acc %r %E %⟨hy, h2, h24, h21, h18, h9, h8, h20, h23, hE, hEr, hr64⟩
    ⟨HL, Hp, H8, HW, HT, HK⟩ Hos Hk ⟨HSl, HSz, HSw⟩ K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hEa : left ≠ 0#32 → 1 + (if P = 0 then 0 else P + 1) + nt + (if left = 0#32 then 0 else fill) ≤ E - neg := by
    intro h1; rw [if_neg (fun h => h1 h.1)] at hE; omega
  have hEb : left = 0#32 → zv = 0#32 →
      1 + (if P = 0 then 0 else P + 1) + nt + (if left = 0#32 then 0 else fill) ≤ E - neg := by
    intro h1 h2; rw [if_neg (fun h => h.2 h2)] at hE; omega
  have hEc : left = 0#32 → zv ≠ 0#32 →
      fill + 1 + (if P = 0 then 0 else P + 1) + nt + (if left = 0#32 then 0 else fill) ≤ E - neg := by
    intro h1 h2; rw [if_pos ⟨h1, h2⟩] at hE; omega
  iterate 5 sl_step Hc
  sl_regs w hw'
  have Pq := out_spec (x := w) (f := f) (os := os) (acc := acc) (dq := .discard) (p := pm)
    (bs := List.replicate neg 45) (r := r) (Φ := Φ) (by subst hw'; sl_simp <;> exact hy0)
    (by subst hw'; sl_simp; rw [h2]; bv_omega) (by subst hw'; sl_simp; rw [h23]; simp; omega) hpm
    (by simp; omega)
  subst hw'
  simp (disch := decide) only [outK, updX_same, updX_ne, BitVec.reduceAnd] at Pq
  ihave HL : slots (y 2 - 128) 16 $$ [HL]
  · rw [h2]; iapply slots_mv (by bv_omega) $$ HL
  ihave Hk : sinkAt os (y 24) acc r $$ [Hk]
  · rw [h24]; iexact Hk
  ihave HP : bytesQ (1073799920#64) .discard pm (List.replicate neg 45) $$ []
  · rcases (by omega : neg = 0 ∨ neg = 1) with h | h <;> rw [h]
    · rw [show List.replicate 0 (45 : Byte) = [] from rfl, bytesQ_nil]; iempintro
    · rw [show List.replicate 1 (45 : Byte) = [45] from rfl]; iexact HN
  iapply Pq $$ Hc HL Hos Hk HP
  iintro %os' %x' %⟨hcl, hs'⟩ HL Hos Hk -
  clear Pq
  have gc : Clobbers x x' eClob := Clobbers.trans hy (Clobbers.trans (by eclob) (hcl.mono cmono))
  have g0 : x' 0 = 0 := (hcl 0 (by decide)).trans (by sl_simp <;> exact hy0)
  have g2 : x' 2 = x 2 - 944 := (hcl 2 (by decide)).trans (by sl_simp; exact h2)
  have g24 : x' 24 = x 10 := (hcl 24 (by decide)).trans (by sl_simp; exact h24)
  have g21 : x' 21 = x 11 := (hcl 21 (by decide)).trans (by sl_simp; exact h21)
  have g18 : x' 18 = BitVec.ofNat 64 nt := (hcl 18 (by decide)).trans (by sl_simp; exact h18)
  have g9 : x' 9 = BitVec.ofNat 64 fill := (hcl 9 (by decide)).trans (by sl_simp; exact h9)
  have g8 : x' 8 = BitVec.ofNat 64 P := (hcl 8 (by decide)).trans (by sl_simp; exact h8)
  have g20 : x' 20 = BitVec.ofNat 64 nd := (hcl 20 (by decide)).trans (by sl_simp; exact h20)
  ihave HL := slots_mv (b := x 2 - 1072) (by rw [h2]; bv_omega) $$ HL
  ihave Hk : sinkAt os' (x 10) (acc ++ List.replicate neg 45) (r - neg) $$ [Hk]
  · rw [← h24]; simp only [List.length_replicate]; iexact Hk
  ihave K := eEndK_step (d := List.replicate neg 45) (E' := E - neg) (W' := EWant x f) hs'
    (by simp; omega) (fun h => Or.inl h) $$ K
  simp only [List.length_replicate]
  ihave HSl : ptsN (x' 21) (.own 1) rwPerm 4 left $$ [HSl]
  · rw [g21]; iexact HSl
  ihave HSz : ptsN (x' 21 + 4) (.own 1) rwPerm 4 zv $$ [HSz]
  · rw [g21]; iexact HSz
  have ha21 : (x' 21).toNat % 4 = 0 := by rw [g21]; omega
  sl_step Hc with HSl
  sl_step Hc
  ihave HSl : ptsN (x 11) (.own 1) rwPerm 4 left $$ [HSl]
  · rw [← g21]; iexact HSl
  sl_cases hb
  · have hl0 : left ≠ 0#32 := by intro h; apply hb; sl_simp; rw [h]; rfl
    ihave HSz : ptsN (x 11 + 4) (.own 1) rwPerm 4 zv $$ [HSz]
    · rw [← g21]; iexact HSz
    e7_81 (hEa hl0)
  · have hl0 : left = 0#32 := by sl_simp at hb; bv_decide
    sl_step Hc with HSz
    sl_step Hc
    ihave HSz : ptsN (x 11 + 4) (.own 1) rwPerm 4 zv $$ [HSz]
    · rw [← g21]; iexact HSz
    sl_cases hz
    · have hz0 : zv ≠ 0#32 := by intro h; apply hz; sl_simp; rw [h]; rfl
      iapply e_bccc hx0 hsp hsa pm hpm P nd nt fill pv w16 zv hpv hP hnd hn1 hn8 hw htl $$ Hc HM %_ %os'
        %(acc ++ List.replicate neg 45) %(r - neg) %(E - neg) [] [HL Hp H8 HW HT HK] Hos Hk [HSl HSz HSw] K
      · ipureintro
        refine ⟨Clobbers.trans gc (by eclobu (fun _ _ => rfl : Clobbers x' x' eClob)), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          hfl, hEc hl0 hz0, by omega, by omega⟩
        · sl_simp; exact g2
        · sl_simp; exact g24
        · sl_simp; exact g21
        · sl_simp; exact g18
        · sl_simp; exact g9
        · sl_simp; exact g8
        · sl_simp; exact g20
      · isplitl [HL]; · iexact HL
        isplitl [Hp]; · iexact Hp
        isplitl [H8]; · iexact H8
        isplitl [HW]; · iexact HW
        isplitl [HT]; · iexact HT
        iexact HK
      · isplitl [HSl]; · iexact HSl
        isplitl [HSz]; · iexact HSz
        iexact HSw
    · have hz0 : zv = 0#32 := by sl_simp at hz; bv_decide
      e7_81 (hEb hl0 hz0)

end e7b


omit G in
theorem clob_fix {x z : Nat → BitVec 64} {j : Nat} {rs : List Nat} (h : Clobbers x z (j :: rs))
    (hj : z j = x j) : Clobbers x z rs := fun k hk => by
  by_cases e : k = j
  · subst e; exact hj
  · exact h k (by simp [hk, e])

section ebc
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {left : BitVec 32} {width : BitVec 64} {prec : BitVec 32}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `4000bc1c`: `fill = width - T`; space-pad unless `left || zero`, then `4000b7f8`. -/
theorem e_bc1c (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (P nd nt neg T : Nat) (pv : BitVec 64) (w16 : List Byte) (zv : BitVec 32)
    (hpv : pv = BitVec.ofNat 64 P) (hP : P < 2 ^ 64) (hnd : nd ≤ 780) (hn1 : 1 ≤ nt) (hn8 : nt ≤ 8)
    (hneg : neg ≤ 1) (hT : T = neg + 1 + nt + (if P = 0 then 0 else P + 1))
    (hw : w16.length = 24) (htl : x 12 = 0 → w16.getD 16 0 = 101#8) :
    ⊢ textCode -∗ □ bytesQ 0x4000e548#64 .discard pm [46] -∗ □ bytesQ 0x4000e2f0#64 .discard pm [45] -∗
      ∀ y os acc r E, ⌜Clobbers x y eClob ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 18 = BitVec.ofNat 64 nt ∧ y 9 = width ∧ y 15 = BitVec.ofNat 64 T ∧
        y 8 = BitVec.ofNat 64 P ∧ y 20 = BitVec.ofNat 64 nd ∧ y 23 = BitVec.ofNat 64 neg ∧
        T < width.toNat ∧ width.toNat ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eB x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000bc1c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM #HN %y %os %acc %r %E %⟨hy, h2, h24, h21, h18, h9, h15, h8, h20, h23, hlt, hE, hEr, hr64⟩
    ⟨HL, Hp, H8, HW, HT, ⟨⟨HS2, HF⟩, HKr⟩⟩ Hos Hk ⟨HSl, HSz, HSw⟩ K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hfv : width - BitVec.ofNat 64 T = BitVec.ofNat 64 (width.toNat - T) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  have hfl : width.toNat - T < 2 ^ 64 := by have := width.isLt; omega
  ihave HSj := (spec_join (x 11) left zv).1 $$ [HSl HSz]
  · isplitl [HSl]; · iexact HSl
    iexact HSz
  ihave HSj : ptsN (y 21) (.own 1) rwPerm 8 ((zv ++ left).cast (by decide)) $$ [HSj]
  · rw [h21]; iexact HSj
  have ha21 : (y 21).toNat % 8 = 0 := by rw [h21]; exact hsa
  sl_step Hc with HSj
  sl_step Hc
  sl_step Hc
  ihave HSj : ptsN (x 11) (.own 1) rwPerm 8 ((zv ++ left).cast (by decide)) $$ [HSj]
  · rw [← h21]; iexact HSj
  icases (spec_join (x 11) left zv).2 $$ HSj with ⟨HSl, HSz⟩
  sl_cases hb
  · iapply e_b7f8 hx0 hsp hsa pm hpm P nd nt (width.toNat - T) neg pv w16 zv hpv hP hnd hn1 hn8 hneg hfl hw htl
      $$ Hc HM HN %_ %os %acc %r %E [] [HL Hp H8 HW HT HS2 HF HKr] Hos Hk [HSl HSz HSw] K
    · ipureintro
      refine ⟨Clobbers.trans hy (by eclobu (fun _ _ => rfl : Clobbers y y eClob)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, hEr, hr64⟩
      · sl_simp; exact h2
      · sl_simp; exact h24
      · sl_simp; exact h21
      · sl_simp; exact h18
      · sl_simp; rw [h9, h15]; exact hfv
      · sl_simp; exact h8
      · sl_simp; exact h20
      · sl_simp; exact h23
      · rw [hT] at hlt; generalize (if P = 0 then 0 else P + 1) = Pp at *
        by_cases q1 : left = 0#32 <;> by_cases q2 : zv = 0#32 <;> simp [q1, q2] <;> omega
    · isplitl [HL]; · iexact HL
      isplitl [Hp]; · iexact Hp
      isplitl [H8]; · iexact H8
      isplitl [HW]; · iexact HW
      isplitl [HT]; · iexact HT
      isplitl [HS2 HF]; · isplitl [HS2]; · iexact HS2
                          iexact HF
      iexact HKr
    · isplitl [HSl]; · iexact HSl
      isplitl [HSz]; · iexact HSz
      iexact HSw
  · obtain ⟨hl0, hz0⟩ := (join_zero left zv).1 (Decidable.not_not.1 hb)
    have hf0 : 0 < width.toNat - T := by omega
    iterate 7 sl_step Hc
    ihave ⟨HS0, HS1⟩ := slots_succ.1 $$ HS2
    ihave ⟨⟨%sv, HS1⟩, -⟩ := slots_succ.1 $$ HS1
    ihave HS1 : ptsN (x 2 - 96) (.own 1) rwPerm 8 sv $$ [HS1]
    · rw [show x 2 - 104 + 8 = x 2 - 96 by bv_omega]; iexact HS1
    sl_step Hc with HS1
    e_chunk 32#8 0x2020202020202020#64
    iterate 3 sl_step Hc
    sl_regs z hz'
    have hzc : Clobbers y z (26 :: eClob) := by
      subst hz'; eclobu (fun _ _ => rfl : Clobbers y y (26 :: eClob))
    ihave HL := slots_mv (b := x 2 - 944 - 128) (by bv_omega) $$ HL
    iapply (e_pad (sp := x 2 - 944) (o := x 10) (c := 32#8) (by bv_omega) (Or.inl rfl))
      $$ Hc %(width.toNat - T) %z %acc %r %os [] [Hch] HL Hos Hk
    · ipureintro; subst hz'; sl_simp
      exact ⟨by sl_simp <;> exact hy0, h2, h24, by bv_omega, rfl, by rw [h9, h15]; exact hfv, hf0, hfl, by omega⟩
    · rw [show x 2 - 944 + 40 = x 2 - 904 by bv_omega]; iexact Hch
    iintro %y' %os' %⟨hc', hs', -⟩ Hch HL Hos Hk
    have g : ∀ j, j ∈ [2, 24, 21, 18, 9, 8, 20, 23] → y' j = z j := fun j hj => hc' j (by
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false]; omega)
    have g2 := g 2 (by simp); have g24 := g 24 (by simp); have g21 := g 21 (by simp)
    have g18 := g 18 (by simp); have g9 := g 9 (by simp); have g8 := g 8 (by simp)
    have g20 := g 20 (by simp); have g23 := g 23 (by simp)
    have hcz := hc'
    subst hz'; sl_simp at g2 g24 g21 g18 g9 g8 g20 g23
    have g2' : y' 2 = x 2 - 944 := g2.trans h2
    simp only [BitVec.reduceAdd]
    sl_step Hc with HS1
    sl_step Hc
    rw [show x 2 - 944 + 40 = x 2 - 904 by bv_omega]
    e_unchunk
    ihave HL := slots_mv (b := x 2 - 1072) (by bv_omega) $$ HL
    ihave HS2 : slots (x 2 - 104) 2 $$ [HS0 HS1]
    · iapply slots_succ.2; isplitl [HS0]; · iexact HS0
      iapply slots_succ.2; isplitl [HS1]
      · iexists _; rw [show x 2 - 104 + 8 = x 2 - 96 by bv_omega]; iexact HS1
      simp only [slots]; iempintro
    ihave K := eEndK_step (d := List.replicate (width.toNat - T) 32#8) (E' := E - (width.toNat - T))
      (W' := EWant x f) hs' (by simp; omega) (fun h => Or.inl h) $$ K
    simp only [List.length_replicate]
    iapply e_b7f8 hx0 hsp hsa pm hpm P nd nt (width.toNat - T) neg pv w16 zv hpv hP hnd hn1 hn8 hneg hfl hw htl
      $$ Hc HM HN %_ %os' %(acc ++ List.replicate (width.toNat - T) 32#8) %(r - (width.toNat - T))
      %(E - (width.toNat - T)) [] [HL Hp H8 HW HT HS2 HF HKr] Hos Hk [HSl HSz HSw] K
    · ipureintro
      have hu : Clobbers x (updX y' 26 (y 26)) eClob := clob_fix (j := 26)
        (Clobbers.trans (hy.mono cmono) (Clobbers.trans hzc (Clobbers.trans (hc'.mono cmono)
          (by eclobu (fun _ _ => rfl : Clobbers y' y' (26 :: eClob))))))
        (by sl_simp; exact hy 26 (by decide))
      refine ⟨hu, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, by omega⟩
      · sl_simp; exact g2'
      · sl_simp; exact g24.trans h24
      · sl_simp; exact g21.trans h21
      · sl_simp; exact g18.trans h18
      · sl_simp; rw [g9, h9, h15]; exact hfv
      · sl_simp; exact g8.trans h8
      · sl_simp; exact g20.trans h20
      · sl_simp; exact g23.trans h23
      · rw [if_neg (fun h => h.2 hz0), if_pos (show left = 0#32 from hl0)]; rw [hT] at hlt
        generalize (if P = 0 then 0 else P + 1) = Pp at *; omega
    · isplitl [HL]; · iexact HL
      isplitl [Hp]; · iexact Hp
      isplitl [H8]; · iexact H8
      isplitl [HW]; · iexact HW
      isplitl [HT]; · iexact HT
      isplitl [HS2 HF]; · isplitl [HS2]; · iexact HS2
                          iexact HF
      iexact HKr
    · isplitl [HSl]; · iexact HSl
      isplitl [HSz]; · iexact HSz
      iexact HSw

end ebc

set_option hygiene false in
/-- `4000b7e0`: `T = neg + 1 + nt + a4`, `s1 = width`, then `T < width ? 4000bc1c : 4000b7f8`. -/
macro "e7d_tail" : tactic => `(tactic| (
  sl_regs w hw'
  have hwc : Clobbers x w eClob := Clobbers.trans hy (by subst hw'; eclobu (fun _ _ => rfl : Clobbers y y eClob))
  have hw2 : w 2 = x 2 - 944 := by subst hw'; sl_simp; exact h2
  have hw24 : w 24 = x 10 := by subst hw'; sl_simp; exact h24
  have hw21 : w 21 = x 11 := by subst hw'; sl_simp; exact h21
  have hw18 : w 18 = BitVec.ofNat 64 nt := by subst hw'; sl_simp; exact h18
  have hw8 : w 8 = BitVec.ofNat 64 P := by subst hw'; sl_simp; exact h8
  have hw20 : w 20 = BitVec.ofNat 64 nd := by subst hw'; sl_simp; exact h20
  have hw23 : w 23 = BitVec.ofNat 64 neg := by subst hw'; sl_simp; exact h23
  have hw14 : w 14 = BitVec.ofNat 64 (if P = 0 then 0 else P + 1) := by subst hw'; sl_simp; exact ha4
  have hw0 : w 0 = 0 := (hwc 0 (by decide)).trans hx0
  clear hw'
  ihave HSw : ptsN (w 21 + 8) (.own 1) rwPerm 8 width $$ [HSw]
  · rw [hw21]; iexact HSw
  have ha21 : (w 21).toNat % 8 = 0 := by rw [hw21]; exact hsa
  sl_step Hc
  sl_step Hc with HSw
  sl_step Hc; sl_step Hc
  ihave HSw : ptsN (x 11 + 8) (.own 1) rwPerm 8 width $$ [HSw]
  · rw [← hw21]; iexact HSw
  have hsum : w 23 + 1#64 + w 18 + w 14 = BitVec.ofNat 64 T := by rw [hw23, hw18, hw14]; exact hTv
  sl_step Hc
  rw [hsum]
  sl_cases hc
  · have hlt : T < width.toNat := by
      simp [BitVec.lt_def] at hc; rw [Nat.mod_eq_of_lt hT64] at hc; exact hc
    iapply e_bc1c hx0 hsp hsa pm hpm P nd nt neg T pv w16 zv hpv hP hnd hn1 hn8 hneg hT hw htl
      $$ Hc HM HN %_ %os %acc %r %E [] [HL Hp H8 HW HT HK] Hos Hk [HSl HSz HSw] K
    · ipureintro
      refine ⟨Clobbers.trans hwc (by eclobu (fun _ _ => rfl : Clobbers w w eClob)), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, hlt, by omega, hEr, hr64⟩
      · sl_simp; exact hw2
      · sl_simp; exact hw24
      · sl_simp; exact hw21
      · sl_simp; exact hw18
      · sl_simp
      · sl_simp
      · sl_simp; exact hw8
      · sl_simp; exact hw20
      · sl_simp; exact hw23
    · isplitl [HL]; · iexact HL
      isplitl [Hp]; · iexact Hp
      isplitl [H8]; · iexact H8
      isplitl [HW]; · iexact HW
      isplitl [HT]; · iexact HT
      iexact HK
    · isplitl [HSl]; · iexact HSl
      isplitl [HSz]; · iexact HSz
      iexact HSw
  · sl_step Hc
    iapply e_b7f8 hx0 hsp hsa pm hpm P nd nt 0 neg pv w16 zv hpv hP hnd hn1 hn8 hneg (by decide) hw htl
      $$ Hc HM HN %_ %os %acc %r %E [] [HL Hp H8 HW HT HK] Hos Hk [HSl HSz HSw] K
    · ipureintro
      refine ⟨Clobbers.trans hwc (by eclobu (fun _ _ => rfl : Clobbers w w eClob)), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, hEr, hr64⟩
      · sl_simp; exact hw2
      · sl_simp; exact hw24
      · sl_simp; exact hw21
      · sl_simp; exact hw18
      · sl_simp; rfl
      · sl_simp; exact hw8
      · sl_simp; exact hw20
      · sl_simp; exact hw23
      · simp only [ite_self, Nat.add_zero]; rw [hT] at hE; omega
    · isplitl [HL]; · iexact HL
      isplitl [Hp]; · iexact Hp
      isplitl [H8]; · iexact H8
      isplitl [HW]; · iexact HW
      isplitl [HT]; · iexact HT
      iexact HK
    · isplitl [HSl]; · iexact HSl
      isplitl [HSz]; · iexact HSz
      iexact HSw))

section eb7d
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {left : BitVec 32} {width : BitVec 64} {prec : BitVec 32}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `4000b7d0`: the field length `T = neg + 1 + (P ? P + 1 : 0) + nt` against `width`. -/
theorem e_b7d0 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (P nd nt neg T : Nat) (pv : BitVec 64) (w16 : List Byte) (zv : BitVec 32)
    (hpv : pv = BitVec.ofNat 64 P) (hP : P < 2 ^ 64) (hnd : nd ≤ 780) (hn1 : 1 ≤ nt) (hn8 : nt ≤ 8)
    (hneg : neg ≤ 1) (hT : T = neg + 1 + nt + (if P = 0 then 0 else P + 1))
    (hw : w16.length = 24) (htl : x 12 = 0 → w16.getD 16 0 = 101#8) :
    ⊢ textCode -∗ □ bytesQ 0x4000e548#64 .discard pm [46] -∗ □ bytesQ 0x4000e2f0#64 .discard pm [45] -∗
      ∀ y os acc r E, ⌜Clobbers x y eClob ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 18 = BitVec.ofNat 64 nt ∧ y 8 = BitVec.ofNat 64 P ∧ y 20 = BitVec.ofNat 64 nd ∧
        y 23 = BitVec.ofNat 64 neg ∧ T + (width.toNat - T) ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eB x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000b7d0#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM #HN %y %os %acc %r %E %⟨hy, h2, h24, h21, h18, h8, h20, h23, hE, hEr, hr64⟩
    ⟨HL, Hp, H8, HW, HT, HK⟩ Hos Hk ⟨HSl, HSz, HSw⟩ K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hT64 : T < 2 ^ 64 := by omega
  have hTv : BitVec.ofNat 64 neg + 1 + BitVec.ofNat 64 nt + BitVec.ofNat 64 (if P = 0 then 0 else P + 1) =
      BitVec.ofNat 64 T := by
    rw [hT] at hT64 ⊢; generalize (if P = 0 then 0 else P + 1) = Pp at *
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  sl_step Hc with Hp
  sl_step Hc
  sl_step Hc
  sl_cases hz
  · have hP0 : P = 0 := by
      sl_simp at hz; rw [hpv] at hz; have := congrArg BitVec.toNat hz; simp at this; omega
    have ha4 : (0 : BitVec 64) = BitVec.ofNat 64 (if P = 0 then 0 else P + 1) := by rw [if_pos hP0]; rfl
    e7d_tail
  · have hP0 : P ≠ 0 := by
      intro h; apply hz; sl_simp; rw [hpv, h]; rfl
    have ha4 : y 8 + 1#64 = BitVec.ofNat 64 (if P = 0 then 0 else P + 1) := by
      rw [if_neg hP0, h8]; apply BitVec.eq_of_toNat_eq; simp <;> omega
    sl_step Hc
    e7d_tail

end eb7d

set_option hygiene false in
/-- The two exponent-digit stores at offsets `i`, `j` of `w16`, then `4000b7d0`. -/
macro "e7b_st" i:num j:num : tactic => `(tactic| (
  iterate 3 sl_step Hc
  ihave ⟨Hb, Hwr⟩ := bytesQ_write w16 $i (x 2 - 928) (by omega) $$ HW
  sl_step Hc with Hb
  ihave HW := Hwr $$ %_ Hb
  iterate 2 sl_step Hc
  ihave ⟨Hb, Hwr⟩ := bytesQ_write (w16.set $i (BitVec.extractLsb' 0 8 (y 12))) $j (x 2 - 928)
    (by simp; omega) $$ HW
  sl_step Hc with Hb
  ihave HW := Hwr $$ %(BitVec.extractLsb' 0 8 (y 15)) Hb
  iapply e_b7d0 hx0 hsp hsa pm hpm P nd _ neg T pv
    ((w16.set $i (BitVec.extractLsb' 0 8 (y 12))).set $j (BitVec.extractLsb' 0 8 (y 15))) zv hpv hP hnd
    (by omega) (by omega) hneg hT (by simp [hw])
    (fun h => by
      have := htl h; simp only [List.getD_eq_getElem?_getD] at this ⊢
      rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]; exact this)
    $$ Hc HM HN %_ %os %acc %r %E [] [HL Hp H8 HW HT HK] Hos Hk HS K
  · ipureintro
    refine ⟨Clobbers.trans hy (by eclobu (fun _ _ => rfl : Clobbers y y eClob)), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hE, hEr, hr64⟩
    · sl_simp; exact h2
    · sl_simp; exact h24
    · sl_simp; exact h21
    · sl_simp; exact h18
    · sl_simp; exact h8
    · sl_simp; exact h20
    · sl_simp; exact h23
  · isplitl [HL]; · iexact HL
    isplitl [Hp]; · iexact Hp
    isplitl [H8]; · iexact H8
    isplitl [HW]; · iexact HW
    isplitl [HT]; · iexact HT
    iexact HK))

section eb7b
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {left : BitVec 32} {width : BitVec 64} {prec : BitVec 32}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `4000b7b4`: store the last two exponent digits `a2`, `a5` at `sp + 32 + nt - 2`, `sp + 32 + nt - 1`. -/
theorem e_b7b4 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (P nd nt neg T : Nat) (pv : BitVec 64) (w16 : List Byte) (zv : BitVec 32)
    (hpv : pv = BitVec.ofNat 64 P) (hP : P < 2 ^ 64) (hnd : nd ≤ 780) (hnt : nt = 4 ∨ nt = 5)
    (hneg : neg ≤ 1) (hT : T = neg + 1 + nt + (if P = 0 then 0 else P + 1))
    (hw : w16.length = 24) (htl : x 12 = 0 → w16.getD 16 0 = 101#8) :
    ⊢ textCode -∗ □ bytesQ 0x4000e548#64 .discard pm [46] -∗ □ bytesQ 0x4000e2f0#64 .discard pm [45] -∗
      ∀ y os acc r E, ⌜Clobbers x y eClob ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 18 = BitVec.ofNat 64 nt ∧ y 8 = BitVec.ofNat 64 P ∧ y 20 = BitVec.ofNat 64 nd ∧
        y 23 = BitVec.ofNat 64 neg ∧ y 11 = BitVec.ofNat 64 (nt - 1) ∧ y 13 = BitVec.ofNat 64 (nt - 2) ∧
        T + (width.toNat - T) ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eB x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000b7b4#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM #HN %y %os %acc %r %E %⟨hy, h2, h24, h21, h18, h8, h20, h23, h11, h13, hE, hEr, hr64⟩
    ⟨HL, Hp, H8, HW, HT, HK⟩ Hos Hk HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  rcases hnt with rfl | rfl <;> simp only [Nat.reduceSub] at h11 h13
  · e7b_st 18 19
  · e7b_st 19 20

end eb7b


/-- `fmt_e`'s saved registers `s9` … `ra` (`sp + 856` … `sp + 936`). -/
abbrev eSaved (x : Nat → BitVec 64) : IP :=
  iprop(ptsN (x 2 - 88) (.own 1) rwPerm 8 (x 25) ∗
    ptsN (x 2 - 80) (.own 1) rwPerm 8 (x 24) ∗ ptsN (x 2 - 72) (.own 1) rwPerm 8 (x 23) ∗
    ptsN (x 2 - 64) (.own 1) rwPerm 8 (x 22) ∗ ptsN (x 2 - 56) (.own 1) rwPerm 8 (x 21) ∗
    ptsN (x 2 - 48) (.own 1) rwPerm 8 (x 20) ∗ ptsN (x 2 - 40) (.own 1) rwPerm 8 (x 19) ∗
    ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) ∗ ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) ∗
    ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) ∗ ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1))

/-- `eB` before `s10`, `s11` are restored (at `4000b72c`): their slots hold `x 26`, `x 27`. -/
abbrev eA (x : Nat → BitVec 64) (prec : BitVec 32) (pv : BitVec 64) (w16 : List Byte) : IP :=
  iprop(slots (x 2 - 1072) 16 ∗ ptsN (x 2 - 944) (.own 1) rwPerm 8 pv ∗ word8 (x 2 - 936) ∗
    bytesAt (x 2 - 928) rwPerm w16 ∗ slots (x 2 - 904) 100 ∗ ptsN (x 2 - 104) (.own 1) rwPerm 8 (x 27) ∗
    ptsN (x 2 - 96) (.own 1) rwPerm 8 (x 26) ∗ eSaved x ∗ ptsN (x 11 + 16) (.own 1) rwPerm 4 prec ∗
    bnAt eBn ∗ anyBytes eDig 780)

omit G in
theorem getD_word16 (L : List Byte) (v : BitVec (8 * 2)) (hL : 18 ≤ L.length) :
    (L.take 16 ++ bytesOf 2 v ++ L.drop (16 + 2)).getD 16 0 = v.extractLsb' 0 8 := by
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
  simp only [List.length_take, Nat.min_eq_left (by omega : 16 ≤ L.length), Nat.sub_self]
  simp [bytesOf]

omit G in
theorem e_sign_lo (v : BitVec 64) : BitVec.extractLsb' 0 8 (BitVec.extractLsb' 0 16 (101#64 |||
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (((v ^^^ 18446744073709551615#64).sshiftRight 63 &&& 18446744073709551614#64) + 45#64) <<< 8#5))) =
    101#8 := by
  bv_decide

set_option hygiene false in
/-- Restore `s10`, `s11` and call `4000b7b4` with `nt` digits. -/
macro "e72_fin" nt:num w2:term:max : tactic => `(tactic| (
  iapply e_b7b4 hx0 hsp hsa pm hpm P nd $nt neg _ pv $w2 zv hpv hP hnd (by omega) hneg rfl hw2 htl2
    $$ Hc HM HN %_ %os %acc %r %E [] [HL Hp H8 HW HT H27 H26 HF HKr] Hos Hk HS K
  · ipureintro
    refine ⟨clob_fix (j := 27) (clob_fix (j := 26)
      (Clobbers.trans hwc (by eclobu (fun _ _ => rfl : Clobbers w w (26 :: 27 :: eClob))))
      (by sl_simp)) (by sl_simp), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, hEr, hr64⟩
    · sl_simp <;> exact hw2'
    · sl_simp <;> exact hw24
    · sl_simp <;> exact hw21
    · sl_simp <;> rfl
    · sl_simp <;> exact hw8
    · sl_simp <;> exact hw20
    · sl_simp <;> exact hw23
    · sl_simp <;> rfl
    · sl_simp <;> rfl
    · generalize (if P = 0 then 0 else P + 1) = Pp at *; omega
  · isplitl [HL]; · iexact HL
    isplitl [Hp]; · iexact Hp
    isplitl [H8]; · iexact H8
    isplitl [HW]; · iexact HW
    isplitl [HT]; · iexact HT
    isplitl [H27 H26 HF]
    · isplitl [H27 H26]
      · iapply slots_succ.2; isplitl [H27]; · iexists _; iexact H27
        iapply slots_succ.2; isplitl [H26]
        · iexists _; rw [show x 2 - 104 + 8 = x 2 - 96 by bv_omega]; iexact H26
        simp only [slots]; iempintro
      iexact HF
    iexact HKr))

set_option hygiene false in
/-- From `4000b76c` (`a1` = `E`/`e`): the sign, `sh` at `sp + 32`, then 2 or 3 exponent digits. -/
macro "e72_rest" t:tacticSeq : tactic => `(tactic| (
  sl_regs w hw'
  have ha1 : x 12 = 0 → w 11 = 101#64 := by subst hw'; intro h; sl_simp; first | done | ($t)
  have hwc : Clobbers x w (26 :: 27 :: eClob) := Clobbers.trans hy (by
    subst hw'; eclobu (fun _ _ => rfl : Clobbers y y (26 :: 27 :: eClob)))
  have hw2' : w 2 = x 2 - 944 := by subst hw'; sl_simp; exact h2
  have hw24 : w 24 = x 10 := by subst hw'; sl_simp; exact h24
  have hw21 : w 21 = x 11 := by subst hw'; sl_simp; exact h21
  have hw8 : w 8 = BitVec.ofNat 64 P := by subst hw'; sl_simp; exact h8
  have hw20 : w 20 = BitVec.ofNat 64 nd := by subst hw'; sl_simp; exact h20
  have hw23 : w 23 = BitVec.ofNat 64 neg := by subst hw'; sl_simp; exact h23
  have hw0 : w 0 = 0 := (hwc 0 (by decide)).trans hx0
  clear hw'
  iterate 6 sl_step Hc
  ihave ⟨H0, Hh, H1⟩ := (bytes_word (w16.set 15 (BitVec.extractLsb' 0 8 (y 14))) 16 2 (x 2 - 928)
    (by simp; omega)).1 $$ HW
  sl_step Hc with Hh
  ihave HW : ∃ w1 : List Byte, bytesAt (x 2 - 928) rwPerm w1 ∗
      ⌜w1.length = 24 ∧ (x 12 = 0 → w1.getD 16 0 = 101#8)⌝ $$ [H0 Hh H1]
  · iexists _; isplitl [H0 Hh H1]
    · iapply (bytesQ_set_word (w16.set 15 (BitVec.extractLsb' 0 8 (y 14))) 16 2 (x 2 - 928) _ (by simp; omega)).1
      isplitl [H0]; · iexact H0
      isplitl [Hh]; · iexact Hh
      iexact H1
    ipureintro
    refine ⟨by simp; omega, fun h => ?_⟩
    rw [getD_word16 _ _ (by simp; omega), ha1 h]
    exact e_sign_lo _
  icases HW with ⟨%w1, HW, %⟨hw1, htl1⟩⟩
  sl_step Hc; sl_step Hc
  sl_cases hd
  · sl_step Hc with H26
    sl_step Hc with H27
    iterate 4 sl_step Hc
    have hw2 := hw1
    have htl2 := htl1
    e72_fin 4 w1
  · iterate 2 sl_step Hc
    sl_step Hc with H26
    sl_step Hc with H27
    iterate 4 sl_step Hc
    ihave ⟨Hb, Hwr⟩ := bytesQ_write w1 18 (x 2 - 928) (by omega) $$ HW
    sl_step Hc with Hb
    ihave HW := Hwr $$ %_ Hb
    ihave HW : ∃ w2 : List Byte, bytesAt (x 2 - 928) rwPerm w2 ∗
        ⌜w2.length = 24 ∧ (x 12 = 0 → w2.getD 16 0 = 101#8)⌝ $$ [HW]
    · iexists _; isplitl [HW]; · iexact HW
      ipureintro
      refine ⟨by simp; omega, fun h => ?_⟩
      have := htl1 h; simp only [List.getD_eq_getElem?_getD] at this ⊢
      rw [List.getElem?_set_ne (by decide)]; exact this
    icases HW with ⟨%w2, HW, %⟨hw2, htl2⟩⟩
    e72_fin 5 w2))


section eb72
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {left : BitVec 32} {width : BitVec 64} {prec : BitVec 32}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `4000b72c`: the first digit `a4` at `sp + 31`, `e±` at `sp + 32`, the exponent digits of `s3`;
restore `s10`, `s11`. -/
theorem e_b72c (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (P nd neg : Nat) (pv : BitVec 64) (w16 : List Byte) (zv : BitVec 32)
    (hpv : pv = BitVec.ofNat 64 P) (hP : P < 2 ^ 64) (hnd : nd ≤ 780) (hneg : neg ≤ 1) (hw : w16.length = 24) :
    ⊢ textCode -∗ □ bytesQ 0x4000e548#64 .discard pm [46] -∗ □ bytesQ 0x4000e2f0#64 .discard pm [45] -∗
      ∀ y os acc r E, ⌜Clobbers x y (26 :: 27 :: eClob) ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 8 = BitVec.ofNat 64 P ∧ y 20 = BitVec.ofNat 64 nd ∧
        y 23 = BitVec.ofNat 64 neg ∧ y 25 = x 12 ∧
        (neg + 1 + 5 + (if P = 0 then 0 else P + 1)) + (width.toNat - (neg + 1 + 5 + (if P = 0 then 0 else P + 1)))
          ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eA x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000b72c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM #HN %y %os %acc %r %E %⟨hy, h2, h24, h21, h8, h20, h23, h25, hE, hEr, hr64⟩
    ⟨HL, Hp, H8, HW, HT, H27, H26, HF, HKr⟩ Hos Hk HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  iterate 5 sl_step Hc
  ihave ⟨Hb, Hwr⟩ := bytesQ_write w16 15 (x 2 - 928) (by omega) $$ HW
  sl_step Hc with Hb
  ihave HW := Hwr $$ %_ Hb
  iterate 9 sl_step Hc
  sl_cases hb
  · e72_rest (exact absurd (h25.trans h) hb)
  · sl_step Hc
    e72_rest (rfl)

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

omit G in
theorem sext32_lt {k : BitVec 32} (h : k.toNat < 2 ^ 31) :
    BitVec.signExtend 64 k = BitVec.ofNat 64 k.toNat := by
  have : k < 2147483648#32 := by rw [BitVec.lt_def]; simpa using h
  have e : BitVec.ofNat 64 k.toNat = k.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e]; bv_decide

omit G in
theorem sext_dec' (i : Nat) (hi : i + 1 < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (i + 1) + 18446744073709551615#64)) =
      BitVec.ofNat 64 i := by
  have : (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (i + 1) + 18446744073709551615#64)).toNat = i := by
    have : BitVec.ofNat 64 (i + 1) + 18446744073709551615#64 = BitVec.ofNat 64 i := by bv_omega
    rw [this]; simp; omega
  rw [sext32_lt (by omega), this]

omit G in
theorem sext_add (p c : Nat) (h : p + c < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 p + BitVec.ofNat 64 c)) =
      BitVec.ofNat 64 (p + c) := by
  have : BitVec.ofNat 64 p + BitVec.ofNat 64 c = BitVec.ofNat 64 (p + c) := by bv_omega
  have h2 : (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (p + c))).toNat = p + c := by simp; omega
  rw [this, sext32_lt (by rw [h2]; omega), h2]

omit G in
theorem tie_len (a b : Nat) (h1 : b + 3 ≤ a) (h2 : a < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64
      (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a) - BitVec.extractLsb' 0 32 (BitVec.ofNat 64 b)) +
        18446744073709551613#64)) <<< 32#6 >>> 32#6 = BitVec.ofNat 64 (a - b - 3) := by
  have e1 : (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a) - BitVec.extractLsb' 0 32 (BitVec.ofNat 64 b)).toNat =
      a - b := by
    simp [BitVec.toNat_sub]; omega
  rw [sext32_lt (k := BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a) - BitVec.extractLsb' 0 32 (BitVec.ofNat 64 b))
    (by rw [e1]; omega), e1]
  have e2 : BitVec.ofNat 64 (a - b) + 18446744073709551613#64 = BitVec.ofNat 64 (a - b - 3) := by bv_omega
  have e3 : (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (a - b - 3))).toNat = a - b - 3 := by simp; omega
  rw [e2, sext32_lt (by rw [e3]; omega), e3]
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : a - b - 3 < 2 ^ 64)]; omega

section eb96
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {left : BitVec 32} {width : BitVec 64} {prec : BitVec 32}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `4000b968`: `first = '0' + edig[0]`, then the exponent tail. -/
theorem e_b968 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (P nd neg : Nat) (pv : BitVec 64) (w16 : List Byte) (zv : BitVec 32)
    (hpv : pv = BitVec.ofNat 64 P) (hP : P < 2 ^ 64) (hnd : nd ≤ 780) (hneg : neg ≤ 1) (hw : w16.length = 24) :
    ⊢ textCode -∗ □ bytesQ 0x4000e548#64 .discard pm [46] -∗ □ bytesQ 0x4000e2f0#64 .discard pm [45] -∗
      ∀ y os acc r E, ⌜Clobbers x y (26 :: 27 :: eClob) ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 8 = BitVec.ofNat 64 P ∧ y 20 = BitVec.ofNat 64 nd ∧
        y 23 = BitVec.ofNat 64 neg ∧ y 25 = x 12 ∧ y 9 = eBn ∧
        (neg + 1 + 5 + (if P = 0 then 0 else P + 1)) + (width.toNat - (neg + 1 + 5 + (if P = 0 then 0 else P + 1)))
          ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eA x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000b968#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM #HN %y %os %acc %r %E %⟨hy, h2, h24, h21, h8, h20, h23, h25, h9, hE, hEr, hr64⟩
    ⟨HL, Hp, H8, HW, HT, H27, H26, HF, HKr, Hbn, HD⟩ Hos Hk HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  ihave ⟨%ds, %hds, HD⟩ := anyBytes_open _ _ $$ HD
  have ea : y 9 + 520 = eDig + BitVec.ofNat 64 0 := by rw [h9]; rfl
  ihave ⟨Hd, HDw⟩ := bytesQ_read ds 0 eDig (by omega) $$ HD
  sl_step Hc with Hd
  ihave HD := HDw $$ Hd
  ihave HD := anyBytes_of hds $$ HD
  iterate 3 sl_step Hc
  iapply e_b72c hx0 hsp hsa pm hpm P nd neg pv w16 zv hpv hP hnd hneg hw $$ Hc HM HN %_ %os %acc %r %E []
    [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
  · ipureintro
    refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hE, hEr, hr64⟩ <;> sl_simp
    · exact h2
    · exact h24
    · exact h21
    · exact h8
    · exact h20
    · exact h23
    · exact h25
  · isplitl [HL]; · iexact HL
    isplitl [Hp]; · iexact Hp
    isplitl [H8]; · iexact H8
    isplitl [HW]; · iexact HW
    isplitl [HT]; · iexact HT
    isplitl [H27]; · iexact H27
    isplitl [H26]; · iexact H26
    isplitl [HF]; · iexact HF
    isplitl [HKr]; · iexact HKr
    isplitl [Hbn]; · iexact Hbn
    iexact HD

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `4000bd50`: the carry ran out of the top digit: `edig[0] = 1`, `e10 + 1`, first digit `'1'`. -/
theorem e_bd50 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (P nd neg : Nat) (pv : BitVec 64) (w16 : List Byte) (zv : BitVec 32)
    (hpv : pv = BitVec.ofNat 64 P) (hP : P < 2 ^ 64) (hnd : nd ≤ 780) (hneg : neg ≤ 1) (hw : w16.length = 24) :
    ⊢ textCode -∗ □ bytesQ 0x4000e548#64 .discard pm [46] -∗ □ bytesQ 0x4000e2f0#64 .discard pm [45] -∗
      ∀ y os acc r E, ⌜Clobbers x y (26 :: 27 :: eClob) ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 8 = BitVec.ofNat 64 P ∧ y 20 = BitVec.ofNat 64 nd ∧
        y 23 = BitVec.ofNat 64 neg ∧ y 25 = x 12 ∧ y 9 = eBn ∧
        (neg + 1 + 5 + (if P = 0 then 0 else P + 1)) + (width.toNat - (neg + 1 + 5 + (if P = 0 then 0 else P + 1)))
          ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eA x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000bd50#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM #HN %y %os %acc %r %E %⟨hy, h2, h24, h21, h8, h20, h23, h25, h9, hE, hEr, hr64⟩
    ⟨HL, Hp, H8, HW, HT, H27, H26, HF, HKr, Hbn, HD⟩ Hos Hk HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  ihave ⟨%ds, %hds, HD⟩ := anyBytes_open _ _ $$ HD
  have ea : y 9 + 520 = eDig + BitVec.ofNat 64 0 := by rw [h9]; rfl
  sl_step Hc
  ihave ⟨Hb, Hwr⟩ := bytesQ_write ds 0 eDig (by omega) $$ HD
  sl_step Hc with Hb
  ihave HD := Hwr $$ %_ Hb
  ihave HD := anyBytes_of (n := 780) (by simp [hds]) $$ HD
  iterate 3 sl_step Hc
  iapply e_b72c hx0 hsp hsa pm hpm P nd neg pv w16 zv hpv hP hnd hneg hw $$ Hc HM HN %_ %os %acc %r %E []
    [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
  · ipureintro
    refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hE, hEr, hr64⟩ <;> sl_simp
    · exact h2
    · exact h24
    · exact h21
    · exact h8
    · exact h20
    · exact h23
    · exact h25
  · eA_close

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- The round-up carry loop at `4000b950`: `while (edig[i] == 9) edig[i--] = 0`, then `edig[i]++`. -/
theorem e_up (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (P nd neg : Nat) (pv : BitVec 64) (w16 : List Byte) (zv : BitVec 32)
    (hpv : pv = BitVec.ofNat 64 P) (hP : P < 2 ^ 64) (hnd : nd ≤ 780) (hneg : neg ≤ 1) (hw : w16.length = 24) :
    ⊢ textCode -∗ □ bytesQ 0x4000e548#64 .discard pm [46] -∗ □ bytesQ 0x4000e2f0#64 .discard pm [45] -∗
      ∀ i y os acc r E, ⌜Clobbers x y (26 :: 27 :: eClob) ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 8 = BitVec.ofNat 64 P ∧ y 20 = BitVec.ofNat 64 nd ∧
        y 23 = BitVec.ofNat 64 neg ∧ y 25 = x 12 ∧ y 9 = eBn ∧ i < 780 ∧ y 14 = BitVec.ofNat 64 i ∧
        y 15 = eDig + BitVec.ofNat 64 i ∧ y 12 = 9#64 ∧ y 10 = 18446744073709551615#64 ∧
        (neg + 1 + 5 + (if P = 0 then 0 else P + 1)) + (width.toNat - (neg + 1 + 5 + (if P = 0 then 0 else P + 1)))
          ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eA x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000b950#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM #HN
  iloeb as IH
  iintro %i %y %os %acc %r %E %⟨hy, h2, h24, h21, h8, h20, h23, h25, h9, hi, h14, h15, h12, h10, hE, hEr, hr64⟩
    ⟨HL, Hp, H8, HW, HT, H27, H26, HF, HKr, Hbn, HD⟩ Hos Hk HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  ihave ⟨%ds, %hds, HD⟩ := anyBytes_open _ _ $$ HD
  ihave ⟨Hd, HDw⟩ := bytesQ_read ds i eDig (by omega) $$ HD
  sl_step Hc with Hd
  ihave HD := HDw $$ Hd
  sl_step Hc
  sl_cases h9b
  · ihave ⟨Hb, Hwr⟩ := bytesQ_write ds i eDig (by omega) $$ HD
    sl_step Hc with Hb
    ihave HD := Hwr $$ %_ Hb
    ihave HD := anyBytes_of (n := 780) (by simp [hds]) $$ HD
    iterate 3 sl_step Hc
    sl_cases hz
    · iapply e_bd50 hx0 hsp hsa pm hpm P nd neg pv w16 zv hpv hP hnd hneg hw $$ Hc HM HN %_ %os %acc %r %E []
        [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
      · ipureintro
        refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hE, hEr, hr64⟩ <;> sl_simp
        · exact h2
        · exact h24
        · exact h21
        · exact h8
        · exact h20
        · exact h23
        · exact h25
        · exact h9
      · eA_close
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := by
        rcases i with _ | j
        · exfalso; apply hz; sl_simp; rw [h14, h10]; decide
        · exact ⟨j, rfl⟩
      iapply IH $$ %j %_ %os %acc %r %E [] [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
      · ipureintro
        refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_, ?_, hE, hEr, hr64⟩ <;> sl_simp
        · exact h2
        · exact h24
        · exact h21
        · exact h8
        · exact h20
        · exact h23
        · exact h25
        · exact h9
        · rw [h14]; exact sext_dec' j (by omega)
        · rw [h15]; bv_omega
        · exact h12
        · exact h10
      · eA_close
  · have ea : y 9 + y 14 + 520 = eDig + BitVec.ofNat 64 i := by rw [h9, h14]; bv_omega
    sl_step Hc
    ihave ⟨Hd, HDw⟩ := bytesQ_read ds i eDig (by omega) $$ HD
    sl_step Hc with Hd
    ihave HD := HDw $$ Hd
    sl_step Hc
    ihave ⟨Hb, Hwr⟩ := bytesQ_write ds i eDig (by omega) $$ HD
    sl_step Hc with Hb
    ihave HD := Hwr $$ %_ Hb
    ihave HD := anyBytes_of (n := 780) (by simp [hds]) $$ HD
    iapply e_b968 hx0 hsp hsa pm hpm P nd neg pv w16 zv hpv hP hnd hneg hw $$ Hc HM HN %_ %os %acc %r %E []
      [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
    · ipureintro
      refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hE, hEr, hr64⟩ <;> sl_simp
      · exact h2
      · exact h24
      · exact h21
      · exact h8
      · exact h20
      · exact h23
      · exact h25
      · exact h9
    · eA_close

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `4000b92c`: round up from digit `prec`. -/
theorem e_b92c (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (P nd neg : Nat) (pv : BitVec 64) (w16 : List Byte) (zv : BitVec 32)
    (hpv : pv = BitVec.ofNat 64 P) (hP : P < 2 ^ 64) (hnd : nd ≤ 780) (hneg : neg ≤ 1) (hw : w16.length = 24) :
    ⊢ textCode -∗ □ bytesQ 0x4000e548#64 .discard pm [46] -∗ □ bytesQ 0x4000e2f0#64 .discard pm [45] -∗
      ∀ y os acc r E, ⌜Clobbers x y (26 :: 27 :: eClob) ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 8 = BitVec.ofNat 64 P ∧ y 20 = BitVec.ofNat 64 nd ∧
        y 23 = BitVec.ofNat 64 neg ∧ y 25 = x 12 ∧ y 9 = eBn ∧ y 16 = eDig ∧ P < 780 ∧
        (neg + 1 + 5 + (if P = 0 then 0 else P + 1)) + (width.toNat - (neg + 1 + 5 + (if P = 0 then 0 else P + 1)))
          ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eA x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000b92c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM #HN %y %os %acc %r %E %⟨hy, h2, h24, h21, h8, h20, h23, h25, h9, h16, hP7, hE, hEr, hr64⟩
    ⟨HL, Hp, H8, HW, HT, H27, H26, HF, HKr, Hbn, HD⟩ Hos Hk HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc with Hp
  iterate 4 sl_step Hc
  iapply e_up hx0 hsp hsa pm hpm P nd neg pv w16 zv hpv hP hnd hneg hw $$ Hc HM HN %P %_ %os %acc %r %E []
        [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
  · ipureintro
    refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hP7, ?_, ?_, ?_, ?_, hE, hEr, hr64⟩ <;> sl_simp
    · exact h2
    · exact h24
    · exact h21
    · exact h8
    · exact h20
    · exact h23
    · exact h25
    · exact h9
    · exact hpv
    · rw [h16, hpv]
    all_goals (rw [hy0]; rfl)
  · eA_close

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- The sticky-digit scan at `4000ba30` (round half to even): `a4 |= edig[i] != 0` for `i ∈ [q+2, K)`. -/
theorem e_tie (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (P nd neg : Nat) (pv : BitVec 64) (w16 : List Byte) (zv : BitVec 32)
    (hpv : pv = BitVec.ofNat 64 P) (hP : P < 2 ^ 64) (hnd : nd ≤ 780) (hneg : neg ≤ 1) (hw : w16.length = 24) :
    ⊢ textCode -∗ □ bytesQ 0x4000e548#64 .discard pm [46] -∗ □ bytesQ 0x4000e2f0#64 .discard pm [45] -∗
      ∀ q K y os acc r E, ⌜Clobbers x y (26 :: 27 :: eClob) ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 8 = BitVec.ofNat 64 P ∧ y 20 = BitVec.ofNat 64 nd ∧
        y 23 = BitVec.ofNat 64 neg ∧ y 25 = x 12 ∧ y 9 = eBn ∧ y 16 = eDig ∧ P < 780 ∧
        q + 3 ≤ K ∧ K ≤ 780 ∧ y 13 = eDig + BitVec.ofNat 64 q ∧ y 12 = eDig + BitVec.ofNat 64 (K - 2) ∧
        (neg + 1 + 5 + (if P = 0 then 0 else P + 1)) + (width.toNat - (neg + 1 + 5 + (if P = 0 then 0 else P + 1)))
          ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eA x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000ba30#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM #HN
  iloeb as IH
  iintro %q %K %y %os %acc %r %E %⟨hy, h2, h24, h21, h8, h20, h23, h25, h9, h16, hP7, hqK, hK, h13, h12,
    hE, hEr, hr64⟩ ⟨HL, Hp, H8, HW, HT, H27, H26, HF, HKr, Hbn, HD⟩ Hos Hk HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  ihave ⟨%ds, %hds, HD⟩ := anyBytes_open _ _ $$ HD
  have ea : y 13 + 2 = eDig + BitVec.ofNat 64 (q + 2) := by rw [h13]; bv_omega
  ihave ⟨Hd, HDw⟩ := bytesQ_read ds (q + 2) eDig (by omega) $$ HD
  sl_step Hc with Hd
  ihave HD := HDw $$ Hd
  ihave HD := anyBytes_of (n := 780) hds $$ HD
  iterate 5 sl_step Hc
  sl_cases hl
  · iapply IH $$ %(q + 1) %K %_ %os %acc %r %E [] [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
    · ipureintro
      have hq : q + 3 ≠ K := by
        intro e; apply hl; sl_simp; rw [h12, h13, ← e]; bv_omega
      refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hP7, by omega, hK, ?_, ?_, hE, hEr, hr64⟩ <;>
        sl_simp
      · exact h2
      · exact h24
      · exact h21
      · exact h8
      · exact h20
      · exact h23
      · exact h25
      · exact h9
      · exact h16
      · rw [h13]; bv_omega
      · exact h12
    · eA_close
  · sl_step Hc
    sl_cases hz
    · iapply e_b92c hx0 hsp hsa pm hpm P nd neg pv w16 zv hpv hP hnd hneg hw $$ Hc HM HN %_ %os %acc %r %E []
        [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
      · ipureintro
        refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hP7, hE, hEr, hr64⟩ <;> sl_simp
        · exact h2
        · exact h24
        · exact h21
        · exact h8
        · exact h20
        · exact h23
        · exact h25
        · exact h9
        · exact h16
      · eA_close
    · sl_step Hc
      iapply e_b968 hx0 hsp hsa pm hpm P nd neg pv w16 zv hpv hP hnd hneg hw $$ Hc HM HN %_ %os %acc %r %E []
        [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
      · ipureintro
        refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hE, hEr, hr64⟩ <;> sl_simp
        · exact h2
        · exact h24
        · exact h21
        · exact h8
        · exact h20
        · exact h23
        · exact h25
        · exact h9
      · eA_close

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `4000b910` (when `K > prec + 1` digits were produced): round on `edig[prec+1]`. -/
theorem e_b910 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (P neg : Nat) (pv : BitVec 64) (w16 : List Byte) (zv : BitVec 32)
    (hpv : pv = BitVec.ofNat 64 P) (hneg : neg ≤ 1) (hw : w16.length = 24) :
    ⊢ textCode -∗ □ bytesQ 0x4000e548#64 .discard pm [46] -∗ □ bytesQ 0x4000e2f0#64 .discard pm [45] -∗
      ∀ K y os acc r E, ⌜Clobbers x y (26 :: 27 :: eClob) ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 8 = BitVec.ofNat 64 P ∧
        y 23 = BitVec.ofNat 64 neg ∧ y 25 = x 12 ∧ y 9 = eBn ∧ y 16 = eDig ∧ K ≤ 780 ∧ P + 1 < K ∧
        y 12 = BitVec.ofNat 64 K ∧ y 13 = BitVec.ofNat 64 K ∧
        (neg + 1 + 5 + (if P = 0 then 0 else P + 1)) + (width.toNat - (neg + 1 + 5 + (if P = 0 then 0 else P + 1)))
          ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eA x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000b910#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM #HN %K %y %os %acc %r %E %⟨hy, h2, h24, h21, h8, h23, h25, h9, h16, hK, hPK, h12, h13,
    hE, hEr, hr64⟩ ⟨HL, Hp, H8, HW, HT, H27, H26, HF, HKr, Hbn, HD⟩ Hos Hk HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hP : P < 2 ^ 64 := by omega
  sl_step Hc with Hp
  iterate 2 sl_step Hc
  rw [show BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (pv + 1#64)) = BitVec.ofNat 64 (P + 1) by
    rw [hpv]; exact sext_add P 1 (by omega)]
  have ea : y 9 + BitVec.ofNat 64 (P + 1) + 520 = eDig + BitVec.ofNat 64 (P + 1) := by rw [h9]; bv_omega
  ihave ⟨%ds, %hds, HD⟩ := anyBytes_open _ _ $$ HD
  ihave ⟨Hd, HDw⟩ := bytesQ_read ds (P + 1) eDig (by omega) $$ HD
  sl_step Hc with Hd
  ihave HD := HDw $$ Hd
  iterate 2 sl_step Hc
  sl_cases h5
  · sl_step Hc with Hp
    sl_step Hc
    have ea0 : y 9 + pv + 520 = eDig + BitVec.ofNat 64 P := by rw [h9, hpv]; bv_omega
    ihave ⟨Hd, HDw⟩ := bytesQ_read ds P eDig (by omega) $$ HD
    sl_step Hc with Hd
    ihave HD := HDw $$ Hd
    ihave HD := anyBytes_of (n := 780) hds $$ HD
    iterate 4 sl_step Hc
    rw [show BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (pv + 2#64)) = BitVec.ofNat 64 (P + 2) by
      rw [hpv]; exact sext_add P 2 (by omega)]
    rw [h12, slt_ofNat (by omega) (by omega)]
    sl_cases hk
    · sl_step Hc
      sl_cases hz
      · iapply e_b92c hx0 hsp hsa pm hpm P (P + 1) neg pv w16 zv hpv hP (by omega) hneg hw $$ Hc HM HN %_ %os %acc %r %E []
          [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
        · ipureintro
          refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, hE, hEr, hr64⟩ <;> sl_simp <;> first | assumption | rfl
        · eA_close
      · sl_step Hc
        iapply e_b968 hx0 hsp hsa pm hpm P (P + 1) neg pv w16 zv hpv hP (by omega) hneg hw $$ Hc HM HN %_ %os %acc %r %E []
          [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
        · ipureintro
          refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,  hE, hEr, hr64⟩ <;> sl_simp <;> first | assumption | rfl
        · eA_close
    · have hk' : P + 2 < K := by simpa using hk
      iterate 8 sl_step Hc
      iapply e_tie hx0 hsp hsa pm hpm P (P + 1) neg pv w16 zv hpv hP (by omega) hneg hw $$ Hc HM HN %P %K %_
        %os %acc %r %E [] [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
      · ipureintro
        refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, by omega, hK, ?_, ?_, hE, hEr, hr64⟩ <;>
          sl_simp <;> try first | assumption | rfl
        · rw [h16, hpv]
        · rw [h13, hpv, tie_len K P (by omega) (by omega), h16]; bv_omega
      · eA_close
  · ihave HD := anyBytes_of (n := 780) hds $$ HD
    sl_step Hc
    sl_cases hg
    · iapply e_b968 hx0 hsp hsa pm hpm P (P + 1) neg pv w16 zv hpv hP (by omega) hneg hw $$ Hc HM HN %_ %os %acc %r %E []
        [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
      · ipureintro
        refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hE, hEr, hr64⟩ <;> sl_simp <;> first | assumption | rfl
      · eA_close
    · iapply e_b92c hx0 hsp hsa pm hpm P (P + 1) neg pv w16 zv hpv hP (by omega) hneg hw $$ Hc HM HN %_ %os %acc %r %E []
        [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
      · ipureintro
        refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, hE, hEr, hr64⟩ <;> sl_simp <;>
          first | assumption | rfl
      · eA_close

end eb96


section eb8f
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {left : BitVec 32} {width : BitVec 64} {prec : BitVec 32}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `4000b8fc`: after the copy, `e10 = adj + K - 1`; round if more than `prec + 1` digits. -/
theorem e_b8fc (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (P neg : Nat) (pv : BitVec 64) (w16 : List Byte) (zv : BitVec 32)
    (hpv : pv = BitVec.ofNat 64 P) (hneg : neg ≤ 1) (hw : w16.length = 24) :
    ⊢ textCode -∗ □ bytesQ 0x4000e548#64 .discard pm [46] -∗ □ bytesQ 0x4000e2f0#64 .discard pm [45] -∗
      ∀ K y os acc r E, ⌜Clobbers x y (26 :: 27 :: eClob) ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 8 = BitVec.ofNat 64 P ∧
        y 23 = BitVec.ofNat 64 neg ∧ y 25 = x 12 ∧ y 9 = eBn ∧ y 16 = eDig ∧ K ≤ 780 ∧ P < 2 ^ 32 ∧
        y 12 = BitVec.ofNat 64 K ∧ y 13 = BitVec.ofNat 64 K ∧
        (neg + 1 + 5 + (if P = 0 then 0 else P + 1)) + (width.toNat - (neg + 1 + 5 + (if P = 0 then 0 else P + 1)))
          ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eA x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000b8fc#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM #HN %K %y %os %acc %r %E %⟨hy, h2, h24, h21, h8, h23, h25, h9, h16, hK, hP3, h12, h13,
    hE, hEr, hr64⟩ ⟨HL, Hp, H8, HW, HT, H27, H26, HF, HKr, Hbn, HD⟩ Hos Hk HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hP : P < 2 ^ 64 := by omega
  icases H8 with ⟨%a8, H8⟩
  sl_step Hc with H8
  ihave H8 : word8 (x 2 - 936) $$ [H8]
  · iexists _; iexact H8
  iterate 4 sl_step Hc
  sl_cases hg
  · have ea : y 9 + 520 = eDig + BitVec.ofNat 64 0 := by rw [h9]; rfl
    ihave ⟨%ds, %hds, HD⟩ := anyBytes_open _ _ $$ HD
    ihave ⟨Hd, HDw⟩ := bytesQ_read ds 0 eDig (by omega) $$ HD
    sl_step Hc with Hd
    ihave HD := HDw $$ Hd
    ihave HD := anyBytes_of (n := 780) hds $$ HD
    iterate 4 sl_step Hc
    iapply e_b72c hx0 hsp hsa pm hpm P K neg pv w16 zv hpv hP hK hneg hw $$ Hc HM HN %_ %os %acc %r %E []
      [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
    · ipureintro
      refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hE, hEr, hr64⟩ <;> sl_simp <;> first | with_reducible assumption | with_reducible rfl
    · eA_close
  · have hlt : P + 1 < K := by
      sl_simp at hg; rw [h8, h12] at hg; bv_omega
    iapply e_b910 hx0 hsp hsa pm hpm P neg pv w16 zv hpv hneg hw $$ Hc HM HN %K %_ %os %acc %r %E []
      [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
    · ipureintro
      refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hK, hlt, ?_, ?_, hE, hEr, hr64⟩ <;> sl_simp <;>
        first | with_reducible assumption | with_reducible rfl
    · eA_close

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- The reversing copy at `4000b8e8`: `edig[j] = tmp[K-1-j]`. -/
theorem e_copy (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (P neg : Nat) (pv : BitVec 64) (w16 : List Byte) (zv : BitVec 32)
    (hpv : pv = BitVec.ofNat 64 P) (hneg : neg ≤ 1) (hw : w16.length = 24) :
    ⊢ textCode -∗ □ bytesQ 0x4000e548#64 .discard pm [46] -∗ □ bytesQ 0x4000e2f0#64 .discard pm [45] -∗
      ∀ j K y os acc r E, ⌜Clobbers x y (26 :: 27 :: eClob) ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 8 = BitVec.ofNat 64 P ∧
        y 23 = BitVec.ofNat 64 neg ∧ y 25 = x 12 ∧ y 9 = eBn ∧ y 16 = eDig ∧ K ≤ 780 ∧ P < 2 ^ 32 ∧
        y 12 = BitVec.ofNat 64 K ∧ y 13 = BitVec.ofNat 64 K ∧ j < K ∧ y 11 = x 2 - 904 ∧
        y 15 = x 2 - 904 + BitVec.ofNat 64 (K - j) ∧ y 14 = eDig + BitVec.ofNat 64 j ∧
        (neg + 1 + 5 + (if P = 0 then 0 else P + 1)) + (width.toNat - (neg + 1 + 5 + (if P = 0 then 0 else P + 1)))
          ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eA x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000b8e8#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM #HN
  iloeb as IH
  iintro %j %K %y %os %acc %r %E %⟨hy, h2, h24, h21, h8, h23, h25, h9, h16, hK, hP3, h12, h13, hj, h11,
    h15, h14, hE, hEr, hr64⟩ ⟨HL, Hp, H8, HW, HT, H27, H26, HF, HKr, Hbn, HD⟩ Hos Hk HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hs := hsp
  ihave HT := slots_any 100 _ $$ HT
  ihave ⟨%ts, %hts, HT⟩ := anyBytes_open _ _ $$ HT
  have ea : y 15 + 18446744073709551615#64 = x 2 - 904 + BitVec.ofNat 64 (K - j - 1) := by
    rw [h15]; bv_omega
  ihave ⟨Ht, HTw⟩ := bytesQ_read ts (K - j - 1) (x 2 - 904) (by omega) $$ HT
  sl_step Hc with Ht
  ihave HT := HTw $$ Ht
  ihave HT := bytes_slots 100 _ ts (by omega) $$ HT
  iterate 2 sl_step Hc
  have eb : y 14 + 1#64 + 18446744073709551615#64 = eDig + BitVec.ofNat 64 j := by rw [h14]; bv_omega
  ihave ⟨%ds, %hds, HD⟩ := anyBytes_open _ _ $$ HD
  ihave ⟨Hb, Hwr⟩ := bytesQ_write ds j eDig (by omega) $$ HD
  sl_step Hc with Hb
  ihave HD := Hwr $$ %_ Hb
  ihave HD := anyBytes_of (n := 780) (by simp [hds]) $$ HD
  sl_step Hc
  sl_cases hl
  · iapply IH $$ %(j + 1) %K %_ %os %acc %r %E [] [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
    · ipureintro
      have hj1 : j + 1 < K := by
        rcases Nat.lt_or_ge (j + 1) K with h | h
        · exact h
        · exfalso; apply hl; sl_simp; rw [h11, h15, show K - j = 1 by omega]; bv_omega
      refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hK, hP3, ?_, ?_, hj1, ?_, ?_, ?_, hE, hEr, hr64⟩ <;>
        sl_simp <;> try first | with_reducible assumption | with_reducible rfl
      · rw [h15]; bv_omega
      · rw [h14]; bv_omega
    · eA_close
  · iapply e_b8fc hx0 hsp hsa pm hpm P neg pv w16 zv hpv hneg hw $$ Hc HM HN %K %_ %os %acc %r %E []
      [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
    · ipureintro
      refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hK, hP3, ?_, ?_, hE, hEr, hr64⟩ <;> sl_simp <;>
        first | with_reducible assumption | with_reducible rfl
    · eA_close

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `4000b8d8`: copy the `K` trimmed digits from `tmp` into `edig`. -/
theorem e_b8d8 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (P neg : Nat) (pv : BitVec 64) (w16 : List Byte) (zv : BitVec 32)
    (hpv : pv = BitVec.ofNat 64 P) (hneg : neg ≤ 1) (hw : w16.length = 24) :
    ⊢ textCode -∗ □ bytesQ 0x4000e548#64 .discard pm [46] -∗ □ bytesQ 0x4000e2f0#64 .discard pm [45] -∗
      ∀ K y os acc r E, ⌜Clobbers x y (26 :: 27 :: eClob) ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 8 = BitVec.ofNat 64 P ∧
        y 23 = BitVec.ofNat 64 neg ∧ y 25 = x 12 ∧ y 9 = eBn ∧ K ≤ 780 ∧ 0 < K ∧ P < 2 ^ 32 ∧
        y 12 = BitVec.ofNat 64 K ∧ y 13 = BitVec.ofNat 64 K ∧ y 11 = x 2 - 904 ∧
        (neg + 1 + 5 + (if P = 0 then 0 else P + 1)) + (width.toNat - (neg + 1 + 5 + (if P = 0 then 0 else P + 1)))
          ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eA x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000b8d8#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM #HN %K %y %os %acc %r %E %⟨hy, h2, h24, h21, h8, h23, h25, h9, hK, hK0, hP3, h12, h13, h11,
    hE, hEr, hr64⟩ Ha Hos Hk HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  iterate 4 sl_step Hc
  iapply e_copy hx0 hsp hsa pm hpm P neg pv w16 zv hpv hneg hw $$ Hc HM HN %0 %K %_ %os %acc %r %E []
    Ha Hos Hk HS K
  ipureintro
  refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hK, hP3, ?_, ?_, hK0, ?_, ?_, ?_, hE, hEr, hr64⟩ <;>
    sl_simp <;> try first | with_reducible assumption | with_reducible rfl
  · rw [h9]; rfl
  · rw [h11, h12]; rfl
  · rw [h9]; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `4000b71c`: all digits were zero. -/
theorem e_b71c (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (P neg : Nat) (pv : BitVec 64) (w16 : List Byte) (zv : BitVec 32)
    (hpv : pv = BitVec.ofNat 64 P) (hneg : neg ≤ 1) (hw : w16.length = 24) :
    ⊢ textCode -∗ □ bytesQ 0x4000e548#64 .discard pm [46] -∗ □ bytesQ 0x4000e2f0#64 .discard pm [45] -∗
      ∀ y os acc r E, ⌜Clobbers x y (26 :: 27 :: eClob) ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 8 = BitVec.ofNat 64 P ∧
        y 23 = BitVec.ofNat 64 neg ∧ y 25 = x 12 ∧ y 9 = eBn ∧ P < 2 ^ 32 ∧
        (neg + 1 + 5 + (if P = 0 then 0 else P + 1)) + (width.toNat - (neg + 1 + 5 + (if P = 0 then 0 else P + 1)))
          ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eA x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000b71c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM #HN %y %os %acc %r %E %⟨hy, h2, h24, h21, h8, h23, h25, h9, hP3, hE, hEr, hr64⟩
    ⟨HL, Hp, H8, HW, HT, H27, H26, HF, HKr, Hbn, HD⟩ Hos Hk HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  icases H8 with ⟨%a8, H8⟩
  sl_step Hc with H8
  ihave H8 : word8 (x 2 - 936) $$ [H8]
  · iexists _; iexact H8
  iterate 3 sl_step Hc
  iapply e_b72c hx0 hsp hsa pm hpm P 0 neg pv w16 zv hpv (by omega) (by omega) hneg hw $$ Hc HM HN %_ %os %acc
    %r %E [] [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
  · ipureintro
    refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hE, hEr, hr64⟩ <;> sl_simp <;>
      first | with_reducible assumption | rfl
  · eA_close

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- Trim trailing zero digits at `4000b70c`: `while (c && !tmp[c-1]) c--`. -/
theorem e_trim (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (P neg : Nat) (pv : BitVec 64) (w16 : List Byte) (zv : BitVec 32)
    (hpv : pv = BitVec.ofNat 64 P) (hneg : neg ≤ 1) (hw : w16.length = 24) :
    ⊢ textCode -∗ □ bytesQ 0x4000e548#64 .discard pm [46] -∗ □ bytesQ 0x4000e2f0#64 .discard pm [45] -∗
      ∀ c y os acc r E, ⌜Clobbers x y (26 :: 27 :: eClob) ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 8 = BitVec.ofNat 64 P ∧
        y 23 = BitVec.ofNat 64 neg ∧ y 25 = x 12 ∧ y 9 = eBn ∧ P < 2 ^ 32 ∧ c ≤ 780 ∧ y 11 = x 2 - 904 ∧ y 13 = BitVec.ofNat 64 c ∧
        (neg + 1 + 5 + (if P = 0 then 0 else P + 1)) + (width.toNat - (neg + 1 + 5 + (if P = 0 then 0 else P + 1)))
          ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eA x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000b70c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM #HN
  iloeb as IH
  iintro %c %y %os %acc %r %E %⟨hy, h2, h24, h21, h8, h23, h25, h9, hP3, hc, h11, h13, hE, hEr, hr64⟩
    Ha Hos Hk HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  iterate 4 sl_step Hc
  have hs : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 c)) = BitVec.ofNat 64 c := by
    have h2 : (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 c)).toNat = c := by simp; omega
    rw [sext32_lt (by rw [h2]; omega), h2]
  rw [h13, hs]
  sl_cases hz
  · obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by
      rcases c with _ | c
      · exact absurd rfl hz
      · simp⟩
    have ea : y 11 + (BitVec.ofNat 64 (d + 1) + 18446744073709551615#64) = x 2 - 904 + BitVec.ofNat 64 d := by
      rw [h11]; bv_omega
    icases Ha with ⟨HL, Hp, H8, HW, HT, H27, H26, HF, HKr, Hbn, HD⟩
    ihave HT := slots_any 100 _ $$ HT
    ihave ⟨%ts, %hts, HT⟩ := anyBytes_open _ _ $$ HT
    ihave ⟨Ht, HTw⟩ := bytesQ_read ts d (x 2 - 904) (by omega) $$ HT
    sl_step Hc with Ht
    ihave HT := HTw $$ Ht
    ihave HT := bytes_slots 100 _ ts (by omega) $$ HT
    sl_step Hc
    sl_cases hnz
    · iapply e_b8d8 hx0 hsp hsa pm hpm P neg pv w16 zv hpv hneg hw $$ Hc HM HN %(d + 1) %_ %os %acc %r %E []
        [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
      · ipureintro
        refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hc, by omega, hP3, ?_, ?_, ?_, hE, hEr, hr64⟩ <;>
          sl_simp <;> first | with_reducible assumption | rfl
      · eA_close
    · sl_step Hc
      iapply IH $$ %d %_ %os %acc %r %E [] [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
      · ipureintro
        refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hP3, by omega, ?_, ?_, hE, hEr, hr64⟩ <;>
          sl_simp <;> try first | with_reducible assumption | with_reducible rfl
        bv_omega
      · eA_close
  · have hc0 : c = 0 := by
      rcases c with _ | c
      · rfl
      · exfalso; apply hz; intro h; have := congrArg BitVec.toNat h; simp at this; omega
    subst hc0
    iapply e_b71c hx0 hsp hsa pm hpm P neg pv w16 zv hpv hneg hw $$ Hc HM HN %_ %os %acc %r %E [] Ha Hos Hk HS K
    ipureintro
    refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hP3, hE, hEr, hr64⟩ <;> sl_simp <;>
      first | with_reducible assumption | rfl

end eb8f


section edl
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {left : BitVec 32} {width : BitVec 64} {prec : BitVec 32}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- The inner digit loop at `4000b6cc`: nine digits of a `divsmall` remainder into `tmp[9r ..]`. -/
theorem e_d9 (r : Nat) (hr : r ≤ 85) :
    ⊢ textCode -∗ ∀ j y, ⌜y 0 = 0 ∧ y 26 = 10#64 ∧ y 27 = x 2 - 904 + BitVec.ofNat 64 (9 * r + 9) ∧
        y 15 = x 2 - 904 + BitVec.ofNat 64 (9 * r + j) ∧ j < 9⌝ -∗ slots (x 2 - 904) 100 -∗
      (∀ y', ⌜Clobbers y y' [10, 14, 15]⌝ -∗ slots (x 2 - 904) 100 -∗
        WP (AExpr.run ⟨0x4000b6e0#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x4000b6cc#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro %j %y %⟨hy0, h26, h27, h15, hj⟩ HT K
  ihave HT := slots_any 100 _ $$ HT
  ihave ⟨%ts, %hts, HT⟩ := anyBytes_open _ _ $$ HT
  have ea : y 15 + 1#64 + 18446744073709551615#64 = x 2 - 904 + BitVec.ofNat 64 (9 * r + j) := by
    rw [h15]; bv_omega
  ihave ⟨Hb, HTw⟩ := bytesQ_write ts (9 * r + j) (x 2 - 904) (by omega) $$ HT
  sl_step Hc; sl_step Hc
  sl_step Hc with Hb
  ihave HT := HTw $$ %_ Hb
  ihave HT := bytes_slots 100 _ _ (by simp [hts]) $$ HT
  sl_step Hc; sl_step Hc
  sl_cases hl
  · iapply IH $$ %(j + 1) %_ [] HT [K]
    · ipureintro
      have hj1 : j + 1 < 9 := by
        rcases Nat.lt_or_ge (j + 1) 9 with h | h
        · exact h
        · exfalso; apply hl; sl_simp; rw [h15, h27, show j = 8 by omega]; bv_omega
      refine ⟨?_, ?_, ?_, ?_, hj1⟩ <;> sl_simp <;> try first | with_reducible assumption | with_reducible rfl
      rw [h15]; bv_omega
    · iintro %y' %hc HT
      iapply K $$ %y' [] HT
      ipureintro; exact Clobbers.trans (by clobbers) hc
  · iapply K $$ %_ [] HT
    ipureintro; clobbers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `4000b6f4`: the digits are in `tmp[0 .. c)`; trim them. -/
theorem e_b6f4 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (P neg : Nat) (pv : BitVec 64) (w16 : List Byte) (zv : BitVec 32)
    (hpv : pv = BitVec.ofNat 64 P) (hneg : neg ≤ 1) (hw : w16.length = 24) :
    ⊢ textCode -∗ □ bytesQ 0x4000e548#64 .discard pm [46] -∗ □ bytesQ 0x4000e2f0#64 .discard pm [45] -∗
      ∀ c y os acc r E, ⌜Clobbers x y (26 :: 27 :: eClob) ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 8 = BitVec.ofNat 64 P ∧
        y 23 = BitVec.ofNat 64 neg ∧ y 25 = x 12 ∧ y 9 = eBn ∧ P < 2 ^ 32 ∧ c ≤ 774 ∧ y 19 = BitVec.ofNat 64 c ∧
        (neg + 1 + 5 + (if P = 0 then 0 else P + 1)) + (width.toNat - (neg + 1 + 5 + (if P = 0 then 0 else P + 1)))
          ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eA x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000b6f4#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM #HN %c %y %os %acc %r %E %⟨hy, h2, h24, h21, h8, h23, h25, h9, hP3, hc, h19, hE, hEr, hr64⟩
    Ha Hos Hk HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  iterate 3 sl_step Hc
  iapply e_trim hx0 hsp hsa pm hpm P neg pv w16 zv hpv hneg hw $$ Hc HM HN %c %_ %os %acc %r %E [] Ha Hos Hk HS K
  ipureintro
  refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hP3, by omega, ?_, ?_, hE, hEr, hr64⟩ <;>
    sl_simp <;> try first | with_reducible assumption | with_reducible rfl
  · rw [h2]; bv_omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- The outer digit loop at `4000b6b8`: `divsmall` by `10^9`, nine digits, until the bignum is zero. -/
theorem e_dl (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (P neg : Nat) (pv : BitVec 64) (w16 : List Byte) (zv : BitVec 32)
    (hpv : pv = BitVec.ofNat 64 P) (hneg : neg ≤ 1) (hw : w16.length = 24) :
    ⊢ textCode -∗ □ bytesQ 0x4000e548#64 .discard pm [46] -∗ □ bytesQ 0x4000e2f0#64 .discard pm [45] -∗
      ∀ rd y os acc r E, ⌜Clobbers x y (26 :: 27 :: eClob) ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 8 = BitVec.ofNat 64 P ∧
        y 23 = BitVec.ofNat 64 neg ∧ y 25 = x 12 ∧ y 9 = eBn ∧ P < 2 ^ 32 ∧ rd ≤ 85 ∧
        y 18 = 0x40030000#64 ∧ y 19 = BitVec.ofNat 64 (9 * rd) ∧ y 20 = 0x3b9aca00#64 ∧ y 22 = 774#64 ∧
        y 26 = 10#64 ∧ y 27 = x 2 - 904 + BitVec.ofNat 64 (9 * rd + 9) ∧
        (neg + 1 + 5 + (if P = 0 then 0 else P + 1)) + (width.toNat - (neg + 1 + 5 + (if P = 0 then 0 else P + 1)))
          ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eA x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000b6b8#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM #HN
  iloeb as IH
  iintro %rd %y %os %acc %r %E %⟨hy, h2, h24, h21, h8, h23, h25, h9, hP3, hrd, h18, h19, h20, h22, h26, h27,
    hE, hEr, hr64⟩ ⟨HL, Hp, H8, HW, HT, H27, H26, HF, HKr, Hbn, HD⟩ Hos Hk HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs z hz
  have Pd := bn_divsmall_spec z f Φ (by subst hz; sl_simp <;> exact hy0)
  have hz10 : z 10 = eBn := by subst hz; sl_simp; rw [h18]; rfl
  have hz1 : z 1 = 0x4000b6c4#64 := by subst hz; sl_simp
  rw [hz10] at Pd; simp only [bnK, hz1, BitVec.reduceAnd] at Pd
  iapply Pd $$ Hc Hbn
  iintro %x1 %hc Hbn
  clear Pd
  have gx : Clobbers x x1 (26 :: 27 :: eClob) :=
    Clobbers.trans hy (Clobbers.trans (by subst hz; eclobu (fun _ _ => rfl)) (hc.mono cmono))
  have g0 : x1 0 = 0 := (gx 0 (by decide)).trans hx0
  have g2 : x1 2 = x 2 - 944 := (hc 2 (by decide)).trans (by subst hz; sl_simp; exact h2)
  have g24 : x1 24 = x 10 := (hc 24 (by decide)).trans (by subst hz; sl_simp; exact h24)
  have g21 : x1 21 = x 11 := (hc 21 (by decide)).trans (by subst hz; sl_simp; exact h21)
  have g8 : x1 8 = BitVec.ofNat 64 P := (hc 8 (by decide)).trans (by subst hz; sl_simp; exact h8)
  have g23 : x1 23 = BitVec.ofNat 64 neg := (hc 23 (by decide)).trans (by subst hz; sl_simp; exact h23)
  have g25 : x1 25 = x 12 := (hc 25 (by decide)).trans (by subst hz; sl_simp; exact h25)
  have g9 : x1 9 = eBn := (hc 9 (by decide)).trans (by subst hz; sl_simp; exact h9)
  have g18 : x1 18 = 0x40030000#64 := (hc 18 (by decide)).trans (by subst hz; sl_simp; exact h18)
  have g19 : x1 19 = BitVec.ofNat 64 (9 * rd) := (hc 19 (by decide)).trans (by subst hz; sl_simp; exact h19)
  have g20 : x1 20 = 0x3b9aca00#64 := (hc 20 (by decide)).trans (by subst hz; sl_simp; exact h20)
  have g22 : x1 22 = 774#64 := (hc 22 (by decide)).trans (by subst hz; sl_simp; exact h22)
  have g26 : x1 26 = 10#64 := (hc 26 (by decide)).trans (by subst hz; sl_simp; exact h26)
  have g27 : x1 27 = x 2 - 904 + BitVec.ofNat 64 (9 * rd + 9) :=
    (hc 27 (by decide)).trans (by subst hz; sl_simp; exact h27)
  clear hc hz10 hz1 hz z hy h2 h24 h21 h8 h23 h25 h9 h18 h19 h20 h22 h26 h27 hy0
  sl_step Hc; sl_step Hc
  iapply e_d9 rd hrd $$ Hc %0 %_ [] HT
  · ipureintro
    refine ⟨?_, ?_, ?_, ?_, by omega⟩ <;> sl_simp <;> try first | with_reducible assumption | with_reducible rfl
    rw [g27]; bv_omega
  iintro %y2 %hc2 HT
  have hx2 : Clobbers x y2 (26 :: 27 :: eClob) := Clobbers.trans (by eclobu gx) (hc2.mono cmono)
  have k0 : y2 0 = 0 := (hx2 0 (by decide)).trans hx0
  have k2 : y2 2 = x 2 - 944 := (hc2 2 (by decide)).trans (by sl_simp; exact g2)
  have k24 : y2 24 = x 10 := (hc2 24 (by decide)).trans (by sl_simp; exact g24)
  have k21 : y2 21 = x 11 := (hc2 21 (by decide)).trans (by sl_simp; exact g21)
  have k8 : y2 8 = BitVec.ofNat 64 P := (hc2 8 (by decide)).trans (by sl_simp; exact g8)
  have k23 : y2 23 = BitVec.ofNat 64 neg := (hc2 23 (by decide)).trans (by sl_simp; exact g23)
  have k25 : y2 25 = x 12 := (hc2 25 (by decide)).trans (by sl_simp; exact g25)
  have k9 : y2 9 = eBn := (hc2 9 (by decide)).trans (by sl_simp; exact g9)
  have k18 : y2 18 = 0x40030000#64 := (hc2 18 (by decide)).trans (by sl_simp; exact g18)
  have k19 : y2 19 = BitVec.ofNat 64 (9 * rd) := (hc2 19 (by decide)).trans (by sl_simp; exact g19)
  have k20 : y2 20 = 0x3b9aca00#64 := (hc2 20 (by decide)).trans (by sl_simp; exact g20)
  have k22 : y2 22 = 774#64 := (hc2 22 (by decide)).trans (by sl_simp; exact g22)
  have k26 : y2 26 = 10#64 := (hc2 26 (by decide)).trans (by sl_simp; exact g26)
  have k27 : y2 27 = x 2 - 904 + BitVec.ofNat 64 (9 * rd + 9) :=
    (hc2 27 (by decide)).trans (by sl_simp; exact g27)
  clear hc2 gx g0 g2 g24 g21 g8 g23 g25 g9 g18 g19 g20 g22 g26 g27
  icases Hbn with ⟨%ha, HDb, ⟨%kk, %hk, HNb⟩⟩
  have eb : y2 9 + 512#64 = eBn + 512#64 := by rw [k9]
  sl_step Hc with HNb
  rw [sext32_le128 hk]
  ihave Hbn : bnAt eBn $$ [HDb HNb]
  · isplitr; · ipureintro; exact ha
    isplitl [HDb]; · iexact HDb
    iexists kk; isplitr; · ipureintro; exact hk
    iexact HNb
  sl_step Hc
  have hs : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (9 * rd) + 9#64)) =
      BitVec.ofNat 64 (9 * rd + 9) := by
    have e : BitVec.ofNat 64 (9 * rd) + 9#64 = BitVec.ofNat 64 (9 * rd + 9) := by
      rw [BitVec.ofNat_add]; try rfl
    have h2 : (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (9 * rd + 9))).toNat = 9 * rd + 9 := by simp; omega
    rw [e, sext32_lt (by rw [h2]; omega), h2]
  rw [k19, hs]
  sl_step Hc
  sl_cases hz
  · iapply e_b6f4 hx0 hsp hsa pm hpm P neg pv w16 zv hpv hneg hw $$ Hc HM HN %(9 * rd + 9) %_ %os %acc %r %E []
      [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
    · ipureintro
      refine ⟨by eclobu hx2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hP3, by omega, ?_, hE, hEr, hr64⟩ <;> sl_simp <;>
        first | with_reducible assumption | with_reducible rfl
    · eA_close
  sl_step Hc; sl_step Hc
  sl_cases hb
  · have hrd' : rd + 1 ≤ 85 := by
      rcases Nat.lt_or_ge rd 85 with h | h
      · omega
      · exfalso; apply hb; sl_simp; rw [show rd = 85 by omega, k22]
    iapply IH $$ %(rd + 1) %_ %os %acc %r %E [] [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
    · ipureintro
      refine ⟨by eclobu hx2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hP3, hrd', ?_, ?_, ?_, ?_, ?_, ?_, hE, hEr, hr64⟩ <;>
        sl_simp <;> try first | with_reducible assumption | with_reducible rfl
      · rw [show 9 * (rd + 1) = 9 * rd + 9 by omega]
      · rw [k27]; bv_omega
    · eA_close
  · iapply e_b6f4 hx0 hsp hsa pm hpm P neg pv w16 zv hpv hneg hw $$ Hc HM HN %(9 * rd + 9) %_ %os %acc %r %E []
      [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
    · ipureintro
      refine ⟨by eclobu hx2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hP3, by omega, ?_, hE, hEr, hr64⟩ <;> sl_simp <;>
        first | with_reducible assumption | with_reducible rfl
    · eA_close


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `4000b694`: start the digit generation. -/
theorem e_b694 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (P neg : Nat) (pv : BitVec 64) (w16 : List Byte) (zv : BitVec 32)
    (hpv : pv = BitVec.ofNat 64 P) (hneg : neg ≤ 1) (hw : w16.length = 24) :
    ⊢ textCode -∗ □ bytesQ 0x4000e548#64 .discard pm [46] -∗ □ bytesQ 0x4000e2f0#64 .discard pm [45] -∗
      ∀ y os acc r E, ⌜Clobbers x y (26 :: 27 :: eClob) ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 8 = BitVec.ofNat 64 P ∧
        y 23 = BitVec.ofNat 64 neg ∧ y 25 = x 12 ∧ P < 2 ^ 32 ∧ y 18 = 0x40030000#64 ∧
        (neg + 1 + 5 + (if P = 0 then 0 else P + 1)) + (width.toNat - (neg + 1 + 5 + (if P = 0 then 0 else P + 1)))
          ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eA x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000b694#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM #HN %y %os %acc %r %E %⟨hy, h2, h24, h21, h8, h23, h25, hP3, h18, hE, hEr, hr64⟩
    ⟨HL, Hp, H8, HW, HT, H27, H26, HF, HKr, Hbn, HD⟩ Hos Hk HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  icases Hbn with ⟨%ha, HDb, ⟨%kk, %hk, HNb⟩⟩
  sl_step Hc
  have eb : y 18 + 624#64 + 512#64 = eBn + 512#64 := by rw [h18]; rfl
  sl_step Hc with HNb
  rw [sext32_le128 hk]
  ihave Hbn : bnAt eBn $$ [HDb HNb]
  · isplitr; · ipureintro; exact ha
    isplitl [HDb]; · iexact HDb
    iexists kk; isplitr; · ipureintro; exact hk
    iexact HNb
  iterate 7 sl_step Hc
  sl_cases hz
  · iapply e_b6f4 hx0 hsp hsa pm hpm P neg pv w16 zv hpv hneg hw $$ Hc HM HN %0 %_ %os %acc %r %E []
      [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
    · ipureintro
      refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hP3, by omega, ?_, hE, hEr, hr64⟩ <;> sl_simp <;>
        try first | with_reducible assumption | with_reducible rfl
      all_goals first | (rw [h18]; rfl) | rfl | (rw [h2]; bv_omega)
    · eA_close
  · iapply e_dl hx0 hsp hsa pm hpm P neg pv w16 zv hpv hneg hw $$ Hc HM HN %0 %_ %os %acc %r %E []
      [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
    · ipureintro
      refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hP3, by omega, ?_, ?_, ?_, ?_, ?_, ?_, hE, hEr, hr64⟩ <;>
        sl_simp <;> try first | with_reducible assumption | with_reducible rfl
      all_goals first | (rw [h18]; rfl) | rfl | (rw [h2]; bv_omega)
    · eA_close


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `4000b9e4`: `__bn_mulpow(x, 5, a2)`, then the digit generation. -/
theorem e_b9e4 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (P neg : Nat) (pv : BitVec 64) (w16 : List Byte) (zv : BitVec 32)
    (hpv : pv = BitVec.ofNat 64 P) (hneg : neg ≤ 1) (hw : w16.length = 24) :
    ⊢ textCode -∗ □ bytesQ 0x4000e548#64 .discard pm [46] -∗ □ bytesQ 0x4000e2f0#64 .discard pm [45] -∗
      ∀ y os acc r E, ⌜Clobbers x y (26 :: 27 :: eClob) ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 8 = BitVec.ofNat 64 P ∧
        y 23 = BitVec.ofNat 64 neg ∧ y 25 = x 12 ∧ P < 2 ^ 32 ∧ y 18 = 0x40030000#64 ∧
        (neg + 1 + 5 + (if P = 0 then 0 else P + 1)) + (width.toNat - (neg + 1 + 5 + (if P = 0 then 0 else P + 1)))
          ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eA x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000b9e4#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM #HN %y %os %acc %r %E %⟨hy, h2, h24, h21, h8, h23, h25, hP3, h18, hE, hEr, hr64⟩
    ⟨HL, Hp, H8, HW, HT, H27, H26, HF, HKr, Hbn, HD⟩ Hos Hk HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  iterate 3 sl_step Hc
  sl_regs z hz
  have Pm := bn_mulpow_spec (x := z) (f := f) (Φ := Φ) (by subst hz; sl_simp <;> exact hy0)
    (by subst hz; sl_simp; rw [h2]; bv_omega)
  have hz10 : z 10 = eBn := by subst hz; sl_simp; rw [h18]; rfl
  have hz2 : z 2 = x 2 - 944 := by subst hz; sl_simp; exact h2
  have hz1 : z 1 = 0x4000b9f0#64 := by subst hz; sl_simp
  simp only [mpK, hz1, hz10, hz2, BitVec.reduceAnd] at Pm
  ihave ⟨HL1, HL2⟩ := (slots_split (a := x 2 - 1072) (b := x 2 - 992) 10 6 (by bv_omega)).1 $$ HL
  ihave HL2 : slots (x 2 - 944 - 48) 6 $$ [HL2]
  · rw [show x 2 - 944 - 48 = x 2 - 992 by bv_omega]; iexact HL2
  iapply Pm $$ Hc HL2 Hbn
  iintro %x1 %hc HL2 Hbn
  clear Pm
  ihave HL : slots (x 2 - 1072) 16 $$ [HL1 HL2]
  · iapply (slots_split (a := x 2 - 1072) (b := x 2 - 992) 10 6 (by bv_omega)).2
    isplitl [HL1]; · iexact HL1
    rw [show x 2 - 944 - 48 = x 2 - 992 by bv_omega]; iexact HL2
  clear hz2
  have gx : Clobbers x x1 (26 :: 27 :: eClob) :=
    Clobbers.trans hy (Clobbers.trans (by subst hz; eclobu (fun _ _ => rfl)) (hc.mono cmono))
  have g2 : x1 2 = x 2 - 944 := (hc 2 (by decide)).trans (by subst hz; sl_simp; exact h2)
  have g24 : x1 24 = x 10 := (hc 24 (by decide)).trans (by subst hz; sl_simp; exact h24)
  have g21 : x1 21 = x 11 := (hc 21 (by decide)).trans (by subst hz; sl_simp; exact h21)
  have g8 : x1 8 = BitVec.ofNat 64 P := (hc 8 (by decide)).trans (by subst hz; sl_simp; exact h8)
  have g23 : x1 23 = BitVec.ofNat 64 neg := (hc 23 (by decide)).trans (by subst hz; sl_simp; exact h23)
  have g25 : x1 25 = x 12 := (hc 25 (by decide)).trans (by subst hz; sl_simp; exact h25)
  have g18 : x1 18 = 0x40030000#64 := (hc 18 (by decide)).trans (by subst hz; sl_simp; exact h18)
  have g0 : x1 0 = 0 := (gx 0 (by decide)).trans hx0
  clear hc hz10 hz1 hz z hy h2 h24 h21 h8 h23 h25 h18 hy0
  sl_step Hc
  iapply e_b694 hx0 hsp hsa pm hpm P neg pv w16 zv hpv hneg hw $$ Hc HM HN %_ %os %acc %r %E []
    [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
  · ipureintro
    refine ⟨by eclobu gx, ?_, ?_, ?_, ?_, ?_, ?_, hP3, ?_, hE, hEr, hr64⟩ <;> sl_simp <;>
      first | with_reducible assumption | rfl
  · eA_close

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `4000b680`: scale `x` by `2^e` (`__bn_shl`) or `5^-e` (`__bn_mulpow`), then generate digits. -/
theorem e_b680 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (P neg : Nat) (pv : BitVec 64) (w16 : List Byte) (zv : BitVec 32)
    (hpv : pv = BitVec.ofNat 64 P) (hneg : neg ≤ 1) (hw : w16.length = 24) :
    ⊢ textCode -∗ □ bytesQ 0x4000e548#64 .discard pm [46] -∗ □ bytesQ 0x4000e2f0#64 .discard pm [45] -∗
      ∀ y os acc r E, ⌜Clobbers x y (26 :: 27 :: eClob) ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 8 = BitVec.ofNat 64 P ∧
        y 23 = BitVec.ofNat 64 neg ∧ y 25 = x 12 ∧ P < 2 ^ 32 ∧ y 18 = 0x40030000#64 ∧
        (neg + 1 + 5 + (if P = 0 then 0 else P + 1)) + (width.toNat - (neg + 1 + 5 + (if P = 0 then 0 else P + 1)))
          ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eA x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000b680#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM #HN %y %os %acc %r %E %⟨hy, h2, h24, h21, h8, h23, h25, hP3, h18, hE, hEr, hr64⟩
    ⟨HL, Hp, H8, HW, HT, H27, H26, HF, HKr, Hbn, HD⟩ Hos Hk HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc
  sl_cases hn
  · sl_step Hc; sl_step Hc
    icases H8 with ⟨%a8, H8⟩
    sl_step Hc with H8
    ihave H8 : word8 (x 2 - 936) $$ [H8]
    · iexists _; iexact H8
    sl_step Hc; sl_step Hc
    iapply e_b9e4 hx0 hsp hsa pm hpm P neg pv w16 zv hpv hneg hw $$ Hc HM HN %_ %os %acc %r %E []
      [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
    · ipureintro
      refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, hP3, ?_, hE, hEr, hr64⟩ <;> sl_simp <;>
        first | with_reducible assumption | rfl
    · eA_close
  iterate 3 sl_step Hc
  sl_regs z hz
  have Ps := bn_shl_spec z f Φ (by subst hz; sl_simp <;> exact hy0)
  have hz10 : z 10 = eBn := by subst hz; sl_simp; rw [h18]; rfl
  have hz1 : z 1 = 0x4000b690#64 := by subst hz; sl_simp
  rw [hz10] at Ps; simp only [bnK, hz1, BitVec.reduceAnd] at Ps
  iapply Ps $$ Hc Hbn
  iintro %x1 %hc Hbn
  clear Ps
  have gx : Clobbers x x1 (26 :: 27 :: eClob) :=
    Clobbers.trans hy (Clobbers.trans (by subst hz; eclobu (fun _ _ => rfl)) (hc.mono cmono))
  have g2 : x1 2 = x 2 - 944 := (hc 2 (by decide)).trans (by subst hz; sl_simp; exact h2)
  have g24 : x1 24 = x 10 := (hc 24 (by decide)).trans (by subst hz; sl_simp; exact h24)
  have g21 : x1 21 = x 11 := (hc 21 (by decide)).trans (by subst hz; sl_simp; exact h21)
  have g8 : x1 8 = BitVec.ofNat 64 P := (hc 8 (by decide)).trans (by subst hz; sl_simp; exact h8)
  have g23 : x1 23 = BitVec.ofNat 64 neg := (hc 23 (by decide)).trans (by subst hz; sl_simp; exact h23)
  have g25 : x1 25 = x 12 := (hc 25 (by decide)).trans (by subst hz; sl_simp; exact h25)
  have g18 : x1 18 = 0x40030000#64 := (hc 18 (by decide)).trans (by subst hz; sl_simp; exact h18)
  have g0 : x1 0 = 0 := (gx 0 (by decide)).trans hx0
  clear hc hz10 hz1 hz z hy h2 h24 h21 h8 h23 h25 h18 hy0
  icases H8 with ⟨%a8, H8⟩
  sl_step Hc with H8
  ihave H8 : word8 (x 2 - 936) $$ [H8]
  · iexists _; iexact H8
  iapply e_b694 hx0 hsp hsa pm hpm P neg pv w16 zv hpv hneg hw $$ Hc HM HN %_ %os %acc %r %E []
    [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
  · ipureintro
    refine ⟨by eclobu gx, ?_, ?_, ?_, ?_, ?_, ?_, hP3, ?_, hE, hEr, hr64⟩ <;> sl_simp <;>
      first | with_reducible assumption | rfl
  · eA_close

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `4000b9c4`: a subnormal; `x = mantissa`, save `s10`, `s11`, then `x *= 5^1074`. -/
theorem e_b9c4 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (P neg : Nat) (pv : BitVec 64) (w16 : List Byte) (zv : BitVec 32)
    (hpv : pv = BitVec.ofNat 64 P) (hneg : neg ≤ 1) (hw : w16.length = 24) :
    ⊢ textCode -∗ □ bytesQ 0x4000e548#64 .discard pm [46] -∗ □ bytesQ 0x4000e2f0#64 .discard pm [45] -∗
      ∀ y os acc r E, ⌜Clobbers x y eClob ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 8 = BitVec.ofNat 64 P ∧
        y 23 = BitVec.ofNat 64 neg ∧ y 25 = x 12 ∧ P < 2 ^ 32 ∧
        (neg + 1 + 5 + (if P = 0 then 0 else P + 1)) + (width.toNat - (neg + 1 + 5 + (if P = 0 then 0 else P + 1)))
          ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eB x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000b9c4#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM #HN %y %os %acc %r %E %⟨hy, h2, h24, h21, h8, h23, h25, hP3, hE, hEr, hr64⟩
    ⟨HL, Hp, H8, HW, HT, ⟨⟨HS2, HF⟩, HKr, Hbn, HD⟩⟩ Hos Hk HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  ihave ⟨⟨%v27, H27⟩, HS2⟩ := slots_succ.1 $$ HS2
  ihave ⟨⟨%v26, H26⟩, -⟩ := slots_succ.1 $$ HS2
  ihave H26 : ptsN (x 2 - 96) (.own 1) rwPerm 8 v26 $$ [H26]
  · rw [show x 2 - 96 = x 2 - 104 + 8 by bv_omega]; iexact H26
  have y26 : y 26 = x 26 := hy 26 (by decide)
  have y27 : y 27 = x 27 := hy 27 (by decide)
  sl_step Hc; sl_step Hc
  sl_step Hc with H26
  sl_step Hc with H27
  sl_step Hc
  rw [y26, y27]
  sl_regs z hz
  have Ps := bn_set_spec z f Φ (by subst hz; sl_simp <;> exact hy0)
  have hz10 : z 10 = eBn := by subst hz; sl_simp
  have hz1 : z 1 = 0x4000b9d8#64 := by subst hz; sl_simp
  rw [hz10] at Ps; simp only [bnK, hz1, BitVec.reduceAnd] at Ps
  iapply Ps $$ Hc Hbn
  iintro %x1 %hc Hbn
  clear Ps
  have gx : Clobbers x x1 (26 :: 27 :: eClob) :=
    Clobbers.trans (hy.mono cmono) (Clobbers.trans (by subst hz; eclobu (fun _ _ => rfl)) (hc.mono cmono))
  have g2 : x1 2 = x 2 - 944 := (hc 2 (by decide)).trans (by subst hz; sl_simp; exact h2)
  have g24 : x1 24 = x 10 := (hc 24 (by decide)).trans (by subst hz; sl_simp; exact h24)
  have g21 : x1 21 = x 11 := (hc 21 (by decide)).trans (by subst hz; sl_simp; exact h21)
  have g8 : x1 8 = BitVec.ofNat 64 P := (hc 8 (by decide)).trans (by subst hz; sl_simp; exact h8)
  have g23 : x1 23 = BitVec.ofNat 64 neg := (hc 23 (by decide)).trans (by subst hz; sl_simp; exact h23)
  have g25 : x1 25 = x 12 := (hc 25 (by decide)).trans (by subst hz; sl_simp; exact h25)
  have g18 : x1 18 = 0x40030000#64 := (hc 18 (by decide)).trans (by subst hz; sl_simp)
  have g0 : x1 0 = 0 := (gx 0 (by decide)).trans hx0
  clear hc hz10 hz1 hz z hy h2 h24 h21 h8 h23 h25 hy0
  sl_step Hc
  icases H8 with ⟨%a8, H8⟩
  sl_step Hc with H8
  ihave H8 : word8 (x 2 - 936) $$ [H8]
  · iexists _; iexact H8
  sl_step Hc
  iapply e_b9e4 hx0 hsp hsa pm hpm P neg pv w16 zv hpv hneg hw $$ Hc HM HN %_ %os %acc %r %E []
    [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
  · ipureintro
    refine ⟨by eclobu gx, ?_, ?_, ?_, ?_, ?_, ?_, hP3, ?_, hE, hEr, hr64⟩ <;> sl_simp <;>
      first | with_reducible assumption | rfl
  · eA_close

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `4000b65c`: a normal number; `x = 2^52 + mantissa`, save `s10`, `s11`, then scale. -/
theorem e_b65c (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (P neg : Nat) (pv : BitVec 64) (w16 : List Byte) (zv : BitVec 32)
    (hpv : pv = BitVec.ofNat 64 P) (hneg : neg ≤ 1) (hw : w16.length = 24) :
    ⊢ textCode -∗ □ bytesQ 0x4000e548#64 .discard pm [46] -∗ □ bytesQ 0x4000e2f0#64 .discard pm [45] -∗
      ∀ y os acc r E, ⌜Clobbers x y eClob ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 8 = BitVec.ofNat 64 P ∧
        y 23 = BitVec.ofNat 64 neg ∧ y 25 = x 12 ∧ P < 2 ^ 32 ∧
        (neg + 1 + 5 + (if P = 0 then 0 else P + 1)) + (width.toNat - (neg + 1 + 5 + (if P = 0 then 0 else P + 1)))
          ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eB x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000b65c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM #HN %y %os %acc %r %E %⟨hy, h2, h24, h21, h8, h23, h25, hP3, hE, hEr, hr64⟩
    ⟨HL, Hp, H8, HW, HT, ⟨⟨HS2, HF⟩, HKr, Hbn, HD⟩⟩ Hos Hk HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  ihave ⟨⟨%v27, H27⟩, HS2⟩ := slots_succ.1 $$ HS2
  ihave ⟨⟨%v26, H26⟩, -⟩ := slots_succ.1 $$ HS2
  ihave H26 : ptsN (x 2 - 96) (.own 1) rwPerm 8 v26 $$ [H26]
  · rw [show x 2 - 96 = x 2 - 104 + 8 by bv_omega]; iexact H26
  have y26 : y 26 = x 26 := hy 26 (by decide)
  have y27 : y 27 = x 27 := hy 27 (by decide)
  iterate 6 sl_step Hc
  sl_step Hc with H26
  sl_step Hc with H27
  sl_step Hc
  rw [y26, y27]
  sl_regs z hz
  have Ps := bn_set_spec z f Φ (by subst hz; sl_simp <;> exact hy0)
  have hz10 : z 10 = eBn := by subst hz; sl_simp
  have hz1 : z 1 = 0x4000b680#64 := by subst hz; sl_simp
  rw [hz10] at Ps; simp only [bnK, hz1, BitVec.reduceAnd] at Ps
  iapply Ps $$ Hc Hbn
  iintro %x1 %hc Hbn
  clear Ps
  have gx : Clobbers x x1 (26 :: 27 :: eClob) :=
    Clobbers.trans (hy.mono cmono) (Clobbers.trans (by subst hz; eclobu (fun _ _ => rfl)) (hc.mono cmono))
  have g2 : x1 2 = x 2 - 944 := (hc 2 (by decide)).trans (by subst hz; sl_simp; exact h2)
  have g24 : x1 24 = x 10 := (hc 24 (by decide)).trans (by subst hz; sl_simp; exact h24)
  have g21 : x1 21 = x 11 := (hc 21 (by decide)).trans (by subst hz; sl_simp; exact h21)
  have g8 : x1 8 = BitVec.ofNat 64 P := (hc 8 (by decide)).trans (by subst hz; sl_simp; exact h8)
  have g23 : x1 23 = BitVec.ofNat 64 neg := (hc 23 (by decide)).trans (by subst hz; sl_simp; exact h23)
  have g25 : x1 25 = x 12 := (hc 25 (by decide)).trans (by subst hz; sl_simp; exact h25)
  have g18 : x1 18 = 0x40030000#64 := (hc 18 (by decide)).trans (by subst hz; sl_simp)
  have g0 : x1 0 = 0 := (gx 0 (by decide)).trans hx0
  clear hc hz10 hz1 hz z hy h2 h24 h21 h8 h23 h25 hy0
  iapply e_b680 hx0 hsp hsa pm hpm P neg pv w16 zv hpv hneg hw $$ Hc HM HN %_ %os %acc %r %E []
    [HL Hp H8 HW HT H27 H26 HF HKr Hbn HD] Hos Hk HS K
  · ipureintro
    refine ⟨by eclobu gx, ?_, ?_, ?_, ?_, ?_, ?_, hP3, ?_, hE, hEr, hr64⟩ <;> sl_simp <;>
      first | with_reducible assumption | rfl
  · eA_close

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `4000b890`: a zero exponent field: a subnormal (`b9c4`) or the literal zero `0e+00`. -/
theorem e_b890 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (P neg : Nat) (pv : BitVec 64) (w16 : List Byte) (zv : BitVec 32)
    (hpv : pv = BitVec.ofNat 64 P) (hneg : neg ≤ 1) (hw : w16.length = 24) :
    ⊢ textCode -∗ □ bytesQ 0x4000e548#64 .discard pm [46] -∗ □ bytesQ 0x4000e2f0#64 .discard pm [45] -∗
      ∀ y os acc r E, ⌜Clobbers x y eClob ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 8 = BitVec.ofNat 64 P ∧
        y 23 = BitVec.ofNat 64 neg ∧ y 25 = x 12 ∧ P < 2 ^ 32 ∧ y 20 = 0#64 ∧
        (neg + 1 + 5 + (if P = 0 then 0 else P + 1)) + (width.toNat - (neg + 1 + 5 + (if P = 0 then 0 else P + 1)))
          ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eB x prec pv w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000b890#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM #HN %y %os %acc %r %E %⟨hy, h2, h24, h21, h8, h23, h25, hP3, h20, hE, hEr, hr64⟩
    ⟨HL, Hp, H8, HW, HT, HK⟩ Hos Hk HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc
  sl_cases hm
  · iapply e_b9c4 hx0 hsp hsa pm hpm P neg pv w16 zv hpv hneg hw $$ Hc HM HN %_ %os %acc %r %E []
      [HL Hp H8 HW HT HK] Hos Hk HS K
    · ipureintro
      exact ⟨hy, h2, h24, h21, h8, h23, h25, hP3, hE, hEr, hr64⟩
    · isplitl [HL]; · iexact HL
      isplitl [Hp]; · iexact Hp
      isplitl [H8]; · iexact H8
      isplitl [HW]; · iexact HW
      isplitl [HT]; · iexact HT
      iexact HK
  sl_step Hc
  ihave ⟨Hb, Hwr⟩ := bytesQ_write w16 15 (x 2 - 928) (by omega) $$ HW
  sl_step Hc with Hb
  ihave HW := Hwr $$ %_ Hb
  ihave HW : ∃ w1 : List Byte, bytesAt (x 2 - 928) rwPerm w1 ∗ ⌜w1.length = 24⌝ $$ [HW]
  · iexists _; isplitl [HW]; · iexact HW
    ipureintro; simp [hw]
  icases HW with ⟨%w1, HW, %hw1⟩
  sl_step Hc; sl_step Hc
  sl_cases hs
  · sl_step Hc
    ihave ⟨H0, Hh, H1⟩ := (bytes_word w1 16 2 (x 2 - 928) (by omega)).1 $$ HW
    sl_step Hc with Hh
    ihave HW : ∃ w2 : List Byte, bytesAt (x 2 - 928) rwPerm w2 ∗
        ⌜w2.length = 24 ∧ (x 12 = 0 → w2.getD 16 0 = 101#8)⌝ $$ [H0 Hh H1]
    · iexists _; isplitl [H0 Hh H1]
      · iapply (bytesQ_set_word w1 16 2 (x 2 - 928) _ (by omega)).1
        isplitl [H0]; · iexact H0
        isplitl [Hh]; · iexact Hh
        iexact H1
      ipureintro
      refine ⟨by simp; omega, fun h => ?_⟩
      rw [getD_word16 _ _ (by omega)]
      rfl
    icases HW with ⟨%w2, HW, %⟨hw2, htl2⟩⟩
    iterate 7 sl_step Hc
    iapply e_b7b4 hx0 hsp hsa pm hpm P 0 4 neg _ pv w2 zv hpv (by omega) (by omega) (Or.inl rfl) hneg rfl hw2 htl2
      $$ Hc HM HN %_ %os %acc %r %E [] [HL Hp H8 HW HT HK] Hos Hk HS K
    · ipureintro
      refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hEr, hr64⟩ <;> sl_simp <;>
        try first | with_reducible assumption | rfl
      generalize (if P = 0 then 0 else P + 1) = Pp at *; omega
    · isplitl [HL]; · iexact HL
      isplitl [Hp]; · iexact Hp
      isplitl [H8]; · iexact H8
      isplitl [HW]; · iexact HW
      isplitl [HT]; · iexact HT
      iexact HK
  · sl_step Hc
    ihave ⟨H0, Hh, H1⟩ := (bytes_word w1 16 2 (x 2 - 928) (by omega)).1 $$ HW
    sl_step Hc with Hh
    ihave HW : ∃ w2 : List Byte, bytesAt (x 2 - 928) rwPerm w2 ∗
        ⌜w2.length = 24 ∧ (x 12 = 0 → w2.getD 16 0 = 101#8)⌝ $$ [H0 Hh H1]
    · iexists _; isplitl [H0 Hh H1]
      · iapply (bytesQ_set_word w1 16 2 (x 2 - 928) _ (by omega)).1
        isplitl [H0]; · iexact H0
        isplitl [Hh]; · iexact Hh
        iexact H1
      ipureintro
      refine ⟨by simp; omega, fun h => ?_⟩
      rw [getD_word16 _ _ (by omega)]
      exact absurd (h25.trans h) hs
    icases HW with ⟨%w2, HW, %⟨hw2, htl2⟩⟩
    iterate 6 sl_step Hc
    iapply e_b7b4 hx0 hsp hsa pm hpm P 0 4 neg _ pv w2 zv hpv (by omega) (by omega) (Or.inl rfl) hneg rfl hw2 htl2
      $$ Hc HM HN %_ %os %acc %r %E [] [HL Hp H8 HW HT HK] Hos Hk HS K
    · ipureintro
      refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hEr, hr64⟩ <;> sl_simp <;>
        try first | with_reducible assumption | rfl
      generalize (if P = 0 then 0 else P + 1) = Pp at *; omega
    · isplitl [HL]; · iexact HL
      isplitl [Hp]; · iexact Hp
      isplitl [H8]; · iexact H8
      isplitl [HW]; · iexact HW
      isplitl [HT]; · iexact HT
      iexact HK

omit G in
theorem prec_nonneg (prec : BitVec 32) (h : ¬ (BitVec.signExtend 64 prec).slt 0#64 = true) :
    BitVec.signExtend 64 prec = BitVec.ofNat 64 prec.toNat ∧ prec.toNat < 2 ^ 31 ∧
      prec.toInt.toNat = prec.toNat := by
  have hm : prec.msb = false := by revert h; bv_decide
  have hl : prec.toNat < 2 ^ 31 := by
    rw [BitVec.msb_eq_decide] at hm; simp at hm; omega
  refine ⟨?_, hl, ?_⟩
  · rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
    apply BitVec.eq_of_toNat_eq; simp
  · rw [BitVec.toInt_eq_toNat_cond]; rw [if_pos (by omega)]; simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `4000b654`: dispatch on the precision (`< 0`: use `6`) and the exponent field (`0`: `b890`). -/
theorem e_b654 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (neg : Nat) (w16 : List Byte) (zv : BitVec 32)
    (hneg : neg ≤ 1) (hw : w16.length = 24) :
    ⊢ textCode -∗ □ bytesQ 0x4000e548#64 .discard pm [46] -∗ □ bytesQ 0x4000e2f0#64 .discard pm [45] -∗
      ∀ y os acc r E, ⌜Clobbers x y eClob ∧ y 2 = x 2 - 944 ∧ y 24 = x 10 ∧
        y 21 = x 11 ∧ y 8 = BitVec.signExtend 64 prec ∧
        y 23 = BitVec.ofNat 64 neg ∧ y 25 = x 12 ∧
        eMax width prec ≤ E ∧ E ≤ r ∧ r < 2 ^ 64⌝ -∗
      eB x prec (BitVec.signExtend 64 prec) w16 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eEndK x f os acc r left width prec Φ E (EWant x f) -∗ WP (AExpr.run ⟨0x4000b654#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM #HN %y %os %acc %r %E %⟨hy, h2, h24, h21, h8, h23, h25, hE, hEr, hr64⟩
    ⟨HL, Hp, H8, HW, HT, HK⟩ Hos Hk HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc
  sl_cases hpc
  · iterate 1 sl_step Hc
    sl_step Hc with Hp
    have hB : (neg + 1 + 5 + (if 6 = 0 then 0 else 6 + 1)) +
        (width.toNat - (neg + 1 + 5 + (if 6 = 0 then 0 else 6 + 1))) ≤ E := by
      unfold eMax at hE; simp only [if_neg (by omega : ¬ (6 = 0))]; omega
    sl_step Hc; sl_step Hc
    sl_cases hz
    · iapply e_b890 hx0 hsp hsa pm hpm 6 neg _ w16 zv rfl hneg hw $$ Hc HM HN %_ %os %acc %r %E []
        [HL Hp H8 HW HT HK] Hos Hk HS K
      · ipureintro
        refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_, hB, hEr, hr64⟩ <;> sl_simp <;>
          try first | with_reducible assumption | rfl | exact hz
      · isplitl [HL]; · iexact HL
        isplitl [Hp]; · iexact Hp
        isplitl [H8]; · iexact H8
        isplitl [HW]; · iexact HW
        isplitl [HT]; · iexact HT
        iexact HK
    · sl_step Hc
      iapply e_b65c hx0 hsp hsa pm hpm 6 neg _ w16 zv rfl hneg hw $$ Hc HM HN %_ %os %acc %r %E []
        [HL Hp H8 HW HT HK] Hos Hk HS K
      · ipureintro
        refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, by omega, hB, hEr, hr64⟩ <;> sl_simp <;>
          try first | with_reducible assumption | rfl | exact hz
      · isplitl [HL]; · iexact HL
        isplitl [Hp]; · iexact Hp
        isplitl [H8]; · iexact H8
        isplitl [HW]; · iexact HW
        isplitl [HT]; · iexact HT
        iexact HK
  · rw [h8] at hpc
    obtain ⟨hpe, hpl, hpi⟩ := prec_nonneg prec hpc
    have hB : (neg + 1 + 5 + (if prec.toNat = 0 then 0 else prec.toNat + 1)) +
        (width.toNat - (neg + 1 + 5 + (if prec.toNat = 0 then 0 else prec.toNat + 1))) ≤ E := by
      unfold eMax at hE; rw [hpi] at hE; split <;> omega
    rw [hpe] at h8
    ihave Hp : ptsN (x 2 - 944) (.own 1) rwPerm 8 (BitVec.ofNat 64 prec.toNat) $$ [Hp]
    · rw [← hpe]; iexact Hp
    sl_step Hc
    sl_cases hz
    · iapply e_b890 hx0 hsp hsa pm hpm prec.toNat neg _ w16 zv rfl hneg hw $$ Hc HM HN %_ %os %acc %r %E []
        [HL Hp H8 HW HT HK] Hos Hk HS K
      · ipureintro
        refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_, hB, hEr, hr64⟩ <;> sl_simp <;>
          try first | with_reducible assumption | rfl | exact hz
      · isplitl [HL]; · iexact HL
        isplitl [Hp]; · iexact Hp
        isplitl [H8]; · iexact H8
        isplitl [HW]; · iexact HW
        isplitl [HT]; · iexact HT
        iexact HK
    · iapply e_b65c hx0 hsp hsa pm hpm prec.toNat neg _ w16 zv rfl hneg hw $$ Hc HM HN %_ %os %acc %r %E []
        [HL Hp H8 HW HT HK] Hos Hk HS K
      · ipureintro
        refine ⟨by eclobu hy, ?_, ?_, ?_, ?_, ?_, ?_, by omega, hB, hEr, hr64⟩ <;> sl_simp <;>
          try first | with_reducible assumption | rfl | exact hz
      · isplitl [HL]; · iexact HL
        isplitl [Hp]; · iexact Hp
        isplitl [H8]; · iexact H8
        isplitl [HW]; · iexact HW
        isplitl [HT]; · iexact HT
        iexact HK

end edl



/-- `fmt_e`'s frame after the first six saves of its prologue (`s9`, `s8`, `s7`, `s5`, `s4`, `ra`). -/
abbrev eFrame0 (x : Nat → BitVec 64) : IP :=
  iprop(slots (x 2 - 104) 2 ∗ ptsN (x 2 - 88) (.own 1) rwPerm 8 (x 25) ∗
    ptsN (x 2 - 80) (.own 1) rwPerm 8 (x 24) ∗ ptsN (x 2 - 72) (.own 1) rwPerm 8 (x 23) ∗
    word8 (x 2 - 64) ∗ ptsN (x 2 - 56) (.own 1) rwPerm 8 (x 21) ∗
    ptsN (x 2 - 48) (.own 1) rwPerm 8 (x 20) ∗ word8 (x 2 - 40) ∗ word8 (x 2 - 32) ∗ word8 (x 2 - 24) ∗
    word8 (x 2 - 16) ∗ ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1))

theorem eFrame0_close (x : Nat → BitVec 64) : eFrame0 x ⊢ slots (x 2 - 104) 13 := by
  iintro ⟨HS2, H25, H24, H23, H22, H21, H20, H19, H18, H9, H8, Hra⟩
  iapply (slots_split (a := x 2 - 104) (b := x 2 - 88) 2 11 (by bv_omega)).2
  isplitl [HS2]; · iexact HS2
  simp only [slots, BitVec.add_assoc, BitVec.reduceAdd]
  rw [show x 2 - 88 + 8 = x 2 - 80 by bv_omega, show x 2 - 88 + 16#64 = x 2 - 72 by bv_omega,
    show x 2 - 88 + 24#64 = x 2 - 64 by bv_omega, show x 2 - 88 + 32#64 = x 2 - 56 by bv_omega,
    show x 2 - 88 + 40#64 = x 2 - 48 by bv_omega, show x 2 - 88 + 48#64 = x 2 - 40 by bv_omega,
    show x 2 - 88 + 56#64 = x 2 - 32 by bv_omega, show x 2 - 88 + 64#64 = x 2 - 24 by bv_omega,
    show x 2 - 88 + 72#64 = x 2 - 16 by bv_omega, show x 2 - 88 + 80#64 = x 2 - 8 by bv_omega]
  isplitl [H25]; · iexists _; iexact H25
  isplitl [H24]; · iexists _; iexact H24
  isplitl [H23]; · iexists _; iexact H23
  isplitl [H22]; · iexact H22
  isplitl [H21]; · iexists _; iexact H21
  isplitl [H20]; · iexists _; iexact H20
  isplitl [H19]; · iexact H19
  isplitl [H18]; · iexact H18
  isplitl [H9]; · iexact H9
  isplitl [H8]; · iexact H8
  isplitl [Hra]; · iexists _; iexact Hra
  iempintro

/-- `fmt_e`'s NaN/infinity strings `"nan"`, `"inf"`, `"INF"`, `"NAN"`. -/
abbrev eStrs (pm : Perm) : IP :=
  iprop(bytesQ 0x4000f3f8#64 .discard pm [110, 97, 110] ∗ bytesQ 0x4000f400#64 .discard pm [105, 110, 102] ∗
    bytesQ 0x4000f408#64 .discard pm [73, 78, 70] ∗ bytesQ 0x4000f410#64 .discard pm [78, 65, 78])

section eentry
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {left : BitVec 32} {width : BitVec 64} {prec : BitVec 32}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- `4000b988`: the NaN/infinity tail of `fmt_e`, restoring and tail-calling `field` with a 3-byte body. -/
theorem e_b988 (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (neg : Nat) (hneg : neg ≤ 1) (a5 : Addr) (bs : List Byte) (hbs : bs.length = 3) :
    ⊢ textCode -∗ □ bytesQ 0x4000e2f0#64 .discard pm [45] -∗ □ bytesQ a5 .discard pm bs -∗
      ∀ y os acc r zv, ⌜Clobbers x y (1 :: 2 :: 15 :: 20 :: 21 :: 23 :: 24 :: 25 :: callerSaved) ∧
        y 2 = x 2 - 944 ∧ y 24 = x 10 ∧ y 21 = x 11 ∧ y 23 = BitVec.ofNat 64 neg ∧ y 15 = a5 ∧
        eMax width prec ≤ r ∧ ¬ EWant x f⌝ -∗
      slots (x 2 - 1072) 121 -∗ eFrame0 x -∗ ptsN (x 11 + 16) (.own 1) rwPerm 4 prec -∗ bnAt eBn -∗
      anyBytes eDig 780 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗ specAt (x 11) left zv width -∗
      eK x f os acc r left width prec Φ -∗ WP (AExpr.run ⟨0x4000b988#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM #HB %y %os %acc %r %zv %⟨hy, h2, h24, h21, h23, h15, hr, hnw⟩ HL
    ⟨HS2, H25, H24, H23, H22, H21, H20, H19, H18, H9, H8, Hra⟩ Hp Hbn Hd Hos Hk HS K
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc with Hra
  sl_step Hc with H20
  sl_step Hc with H25
  sl_step Hc; sl_step Hc
  sl_step Hc with H23
  sl_step Hc with H21
  sl_step Hc
  sl_step Hc with H24
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_step Hc
  sl_regs z hz
  have e1 : z 1 = x 1 := by subst hz; sl_simp
  have e2 : z 2 = x 2 := by subst hz; sl_simp; rw [h2]; bv_omega
  have e10 : z 10 = x 10 := by subst hz; sl_simp; exact h24
  have e11 : z 11 = x 11 := by subst hz; sl_simp; exact h21
  have e12 : z 12 = 0x4000e2f0#64 := by subst hz; sl_simp
  have e15 : z 15 = a5 := by subst hz; sl_simp; exact h15
  have hFL := fieldOut_len' left zv width (List.replicate neg 45) 0 bs
  have P := field_spec (x := z) (f := f) (os := os) (acc := acc) (r := r) (left := left) (zero := zv)
    (width := width) (dqp := .discard) (pp := pm) (pre := List.replicate neg 45) (zeros := 0)
    (dqb := .discard) (pb := pm) (body := bs) (Φ := Φ)
    (by subst hz; sl_simp <;> exact hy0) (by rw [e2]; exact hsp) (by rw [e11]; exact hsa) hpm hpm
    (by subst hz; sl_simp; rw [h23]; simp) (by subst hz; sl_simp; rfl) (by subst hz; sl_simp; rw [hbs])
    (by simp [hbs]; omega)
    (by rw [hFL]; simp only [List.length_replicate, hbs, fieldFill]; unfold eMax at hr; omega)
  ihave ⟨HL, HL2⟩ := (slots_split (a := x 2 - 1072) (b := x 2 - 272) 100 21 (by bv_omega)).1 $$ HL
  ihave HF := eFrame0_close x $$ [HS2 H25 H24 H23 H22 H21 H20 H19 H18 H9 H8 Hra]
  · isplitl [HS2]; · iexact HS2
    isplitl [H25]; · iexact H25
    isplitl [H24]; · iexact H24
    isplitl [H23]; · iexact H23
    isplitl [H22]; · iexact H22
    isplitl [H21]; · iexact H21
    isplitl [H20]; · iexact H20
    isplitl [H19]; · iexact H19
    isplitl [H18]; · iexact H18
    isplitl [H9]; · iexact H9
    isplitl [H8]; · iexact H8
    iexact Hra
  ihave HF : slots (z 2 - 272) 34 $$ [HL2 HF]
  · rw [e2]; iapply (slots_split (a := x 2 - 272) (b := x 2 - 104) 21 13 (by bv_omega)).2
    isplitl [HL2]; · iexact HL2
    iexact HF
  ihave Hk : sinkAt os (z 10) acc r $$ [Hk]
  · rw [e10]; iexact Hk
  ihave HP : bytesQ (z 12) .discard pm (List.replicate neg 45) $$ []
  · rw [e12]; rcases (by omega : neg = 0 ∨ neg = 1) with h | h <;> subst h
    · simp only [List.replicate, bytesQ_nil]; iempintro
    · simp only [List.replicate]; iexact HM
  ihave HB2 : bytesQ (z 15) .discard pm bs $$ []
  · rw [e15]; iexact HB
  ihave HS : specAt (z 11) left zv width $$ [HS]
  · rw [e11]; iexact HS
  iapply P $$ Hc HF Hos Hk HS HP HB2
  iintro %os' %x' %⟨hc, hs⟩ HF Hos Hk HS - -
  clear P
  rw [e1, e10, e11]
  ihave HF : slots (x 2 - 272) 34 $$ [HF]
  · rw [e2]; iexact HF
  ihave HL := (slots_split (a := x 2 - 1072) (b := x 2 - 272) 100 34 (by bv_omega)).2 $$ [HL HF]
  · isplitl [HL]; · iexact HL
    iexact HF
  have hfin : Clobbers x x' callerSaved := by
    intro j hj
    rw [hc j hj]
    by_cases hB : j ∈ [1, 2, 20, 21, 23, 24, 25]
    · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> subst hz <;> sl_simp
      rw [h2]; bv_omega
    · simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj hB
      subst hz; simp (disch := omega) only [updX_ne]
      exact hy j (by simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or]; omega)
  iapply K $$ %os' %x' %(fieldOut left zv width (List.replicate neg 45) 0 bs) %zv [] HL Hos Hk HS Hp Hbn Hd
  ipureintro
  refine ⟨hfin, hs, ?_, fun h => absurd h hnw⟩
  rw [hFL]; simp only [List.length_replicate, hbs, fieldFill]; unfold eMax; omega

end eentry

theorem eFrame0_open (x : Nat → BitVec 64) : slots (x 2 - 104) 13 ⊢ slots (x 2 - 104) 2 ∗ word8 (x 2 - 88) ∗
    word8 (x 2 - 80) ∗ word8 (x 2 - 72) ∗ word8 (x 2 - 64) ∗ word8 (x 2 - 56) ∗ word8 (x 2 - 48) ∗
    word8 (x 2 - 40) ∗ word8 (x 2 - 32) ∗ word8 (x 2 - 24) ∗ word8 (x 2 - 16) ∗ word8 (x 2 - 8) := by
  iintro H
  ihave ⟨HS2, H⟩ := (slots_split (a := x 2 - 104) (b := x 2 - 88) 2 11 (by bv_omega)).1 $$ H
  isplitl [HS2]; · iexact HS2
  simp only [slots, BitVec.add_assoc, BitVec.reduceAdd]
  rw [show x 2 - 88 + 8 = x 2 - 80 by bv_omega, show x 2 - 88 + 16#64 = x 2 - 72 by bv_omega,
    show x 2 - 88 + 24#64 = x 2 - 64 by bv_omega, show x 2 - 88 + 32#64 = x 2 - 56 by bv_omega,
    show x 2 - 88 + 40#64 = x 2 - 48 by bv_omega, show x 2 - 88 + 48#64 = x 2 - 40 by bv_omega,
    show x 2 - 88 + 56#64 = x 2 - 32 by bv_omega, show x 2 - 88 + 64#64 = x 2 - 24 by bv_omega,
    show x 2 - 88 + 72#64 = x 2 - 16 by bv_omega, show x 2 - 88 + 80#64 = x 2 - 8 by bv_omega]
  icases H with ⟨H0, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, -⟩
  iframe H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10

section efmt
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {left zero : BitVec 32} {width : BitVec 64} {prec : BitVec 32}
  {os : OS} {acc : List Byte} {r : Nat}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `fmt_e(o, spec, v, upper)` (`0x4000b5dc`): `%e`, emitting at most `eMax width prec` bytes, including an
`e` when lowercase and finite. -/
theorem fmt_e_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsa : (x 11).toNat % 8 = 0) (pm : Perm)
    (hpm : pm.r = true) (hr : eMax width prec ≤ r) (hr64 : r < 2 ^ 64) :
    ⊢ textCode -∗ □ bytesQ 0x4000e548#64 .discard pm [46] -∗ □ bytesQ 0x4000e2f0#64 .discard pm [45] -∗
      □ eStrs pm -∗ slots (x 2 - 1072) 134 -∗ osIs os -∗ sinkAt os (x 10) acc r -∗
      specAt (x 11) left zero width -∗ ptsN (x 11 + 16) (.own 1) rwPerm 4 prec -∗ bnAt eBn -∗
      anyBytes eDig 780 -∗ eK x f os acc r left width prec Φ -∗
      WP (AExpr.run ⟨0x4000b5dc#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #HM #HN #HE HS Hos Hk ⟨HSl, HSz, HSw⟩ Hp Hbn Hd K
  ihave ⟨HL, HF⟩ := (slots_split (a := x 2 - 1072) (b := x 2 - 104) 121 13 (by bv_omega)).1 $$ HS
  ihave ⟨HS2, ⟨%w25, H25⟩, ⟨%w24, H24⟩, ⟨%w23, H23⟩, H22, ⟨%w21, H21⟩, ⟨%w20, H20⟩, H19, H18, H9, H8,
    ⟨%wra, Hra⟩⟩ := eFrame0_open x $$ HF
  sl_step Hc
  sl_step Hc with H23
  sl_step Hc
  sl_step Hc with H20
  sl_step Hc with HSz
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_step Hc with H21
  sl_step Hc with H24
  sl_step Hc with H25
  sl_step Hc; sl_step Hc
  sl_step Hc with Hra
  sl_step Hc; sl_step Hc
  sl_step Hc with HSz
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  have hneg : (f 10 >>> 63#6).toNat ≤ 1 := by simp [Nat.shiftRight_eq_div_pow]; have := (f 10).isLt; omega
  have hn23 : f 10 >>> 63#6 = BitVec.ofNat 64 (f 10 >>> 63#6).toNat := by
    apply BitVec.eq_of_toNat_eq; simp
    rw [Nat.mod_eq_of_lt] <;> simp [Nat.shiftRight_eq_div_pow] <;> have := (f 10).isLt <;> omega
  icases HE with ⟨#S1, #S2, #S3, #S4⟩
  sl_step Hc
  sl_cases hpc
  · sl_step Hc
    sl_cases hm
    · sl_step Hc
      sl_cases hu
      · sl_step Hc; sl_step Hc; sl_step Hc
        sl_regs y hy
        iapply e_b988 hx0 hsp hsa pm hpm (f 10 >>> 63#6).toNat hneg 0x4000f3f8#64 [110, 97, 110] rfl $$ Hc HN S1 %y %os %acc %r %_ []
          HL [HS2 H25 H24 H23 H22 H21 H20 H19 H18 H9 H8 Hra] Hp Hbn Hd Hos Hk [HSl HSz HSw] K
        · ipureintro
          refine ⟨by subst hy; clobbers, by subst hy; sl_simp; bv_omega, by subst hy; sl_simp, by subst hy; sl_simp,
            by subst hy; sl_simp; exact hn23, by subst hy; sl_simp, hr, fun h => h.2 hpc⟩
        · isplitl [HS2]; · iexact HS2
          isplitl [H25]; · iexact H25
          isplitl [H24]; · iexact H24
          isplitl [H23]; · iexact H23
          isplitl [H22]; · iexact H22
          isplitl [H21]; · iexact H21
          isplitl [H20]; · iexact H20
          isplitl [H19]; · iexact H19
          isplitl [H18]; · iexact H18
          isplitl [H9]; · iexact H9
          isplitl [H8]; · iexact H8
          iexact Hra
        · isplitl [HSl]; · iexact HSl
          isplitl [HSz]; · iexact HSz
          iexact HSw
      · sl_step Hc; sl_step Hc; sl_step Hc
        sl_regs y hy
        iapply e_b988 hx0 hsp hsa pm hpm (f 10 >>> 63#6).toNat hneg 0x4000f410#64 [78, 65, 78] rfl $$ Hc HN S4 %y %os %acc %r %_ []
          HL [HS2 H25 H24 H23 H22 H21 H20 H19 H18 H9 H8 Hra] Hp Hbn Hd Hos Hk [HSl HSz HSw] K
        · ipureintro
          refine ⟨by subst hy; clobbers, by subst hy; sl_simp; bv_omega, by subst hy; sl_simp, by subst hy; sl_simp,
            by subst hy; sl_simp; exact hn23, by subst hy; sl_simp, hr, fun h => h.2 hpc⟩
        · isplitl [HS2]; · iexact HS2
          isplitl [H25]; · iexact H25
          isplitl [H24]; · iexact H24
          isplitl [H23]; · iexact H23
          isplitl [H22]; · iexact H22
          isplitl [H21]; · iexact H21
          isplitl [H20]; · iexact H20
          isplitl [H19]; · iexact H19
          isplitl [H18]; · iexact H18
          isplitl [H9]; · iexact H9
          isplitl [H8]; · iexact H8
          iexact Hra
        · isplitl [HSl]; · iexact HSl
          isplitl [HSz]; · iexact HSz
          iexact HSw
    · sl_step Hc
      sl_cases hu
      · sl_step Hc; sl_step Hc; sl_step Hc
        sl_regs y hy
        iapply e_b988 hx0 hsp hsa pm hpm (f 10 >>> 63#6).toNat hneg 0x4000f400#64 [105, 110, 102] rfl $$ Hc HN S2 %y %os %acc %r %_ []
          HL [HS2 H25 H24 H23 H22 H21 H20 H19 H18 H9 H8 Hra] Hp Hbn Hd Hos Hk [HSl HSz HSw] K
        · ipureintro
          refine ⟨by subst hy; clobbers, by subst hy; sl_simp; bv_omega, by subst hy; sl_simp, by subst hy; sl_simp,
            by subst hy; sl_simp; exact hn23, by subst hy; sl_simp, hr, fun h => h.2 hpc⟩
        · isplitl [HS2]; · iexact HS2
          isplitl [H25]; · iexact H25
          isplitl [H24]; · iexact H24
          isplitl [H23]; · iexact H23
          isplitl [H22]; · iexact H22
          isplitl [H21]; · iexact H21
          isplitl [H20]; · iexact H20
          isplitl [H19]; · iexact H19
          isplitl [H18]; · iexact H18
          isplitl [H9]; · iexact H9
          isplitl [H8]; · iexact H8
          iexact Hra
        · isplitl [HSl]; · iexact HSl
          isplitl [HSz]; · iexact HSz
          iexact HSw
      · sl_step Hc; sl_step Hc
        sl_regs y hy
        iapply e_b988 hx0 hsp hsa pm hpm (f 10 >>> 63#6).toNat hneg 0x4000f408#64 [73, 78, 70] rfl $$ Hc HN S3 %y %os %acc %r %_ []
          HL [HS2 H25 H24 H23 H22 H21 H20 H19 H18 H9 H8 Hra] Hp Hbn Hd Hos Hk [HSl HSz HSw] K
        · ipureintro
          refine ⟨by subst hy; clobbers, by subst hy; sl_simp; bv_omega, by subst hy; sl_simp, by subst hy; sl_simp,
            by subst hy; sl_simp; exact hn23, by subst hy; sl_simp, hr, fun h => h.2 hpc⟩
        · isplitl [HS2]; · iexact HS2
          isplitl [H25]; · iexact H25
          isplitl [H24]; · iexact H24
          isplitl [H23]; · iexact H23
          isplitl [H22]; · iexact H22
          isplitl [H21]; · iexact H21
          isplitl [H20]; · iexact H20
          isplitl [H19]; · iexact H19
          isplitl [H18]; · iexact H18
          isplitl [H9]; · iexact H9
          isplitl [H8]; · iexact H8
          iexact Hra
        · isplitl [HSl]; · iexact HSl
          isplitl [HSz]; · iexact HSz
          iexact HSw
  · ihave ⟨HL, HT⟩ := (slots_split (a := x 2 - 1072) (b := x 2 - 944) 16 105 (by bv_omega)).1 $$ HL
    ihave ⟨⟨%wp, Hpv⟩, HT⟩ := slots_succ.1 $$ HT
    ihave ⟨H8w, HT⟩ := slots_succ.1 $$ HT
    ihave ⟨HW, HT⟩ := (slots_split (a := x 2 - 944 + 8 + 8) (b := x 2 - 904) 3 100 (by bv_omega)).1 $$ HT
    ihave HW := slots_any 3 _ $$ HW
    unfold anyBytes
    icases HW with ⟨%w16, %hw, HW⟩
    rw [show x 2 - 944 + 8 = x 2 - 936 by bv_omega, show x 2 - 936 + 8 = x 2 - 928 by bv_omega]
    icases H8 with ⟨%v8, H8⟩
    icases H9 with ⟨%v9, H9⟩
    icases H18 with ⟨%v18, H18⟩
    icases H19 with ⟨%v19, H19⟩
    icases H22 with ⟨%v22, H22⟩
    sl_step Hc with H8
    sl_step Hc with Hp
    sl_step Hc with H9
    sl_step Hc with H18
    sl_step Hc with H19
    sl_step Hc with H22
    sl_step Hc with Hpv
    sl_regs y hy
    ihave K := e_exit hx0 hsp $$ Hc K
    iapply e_b654 hx0 hsp hsa pm hpm (f 10 >>> 63#6).toNat w16 _ hneg hw $$ Hc HM HN %y %os %acc %r
      %(eMax width prec) [] [HL Hpv H8w HW HT HS2 H25 H24 H23 H22 H21 H20 H19 H18 H9 H8 Hra Hp Hbn Hd] Hos Hk
      [HSl HSz HSw] K
    · ipureintro
      refine ⟨by subst hy; clobbers, by subst hy; sl_simp; bv_omega, by subst hy; sl_simp, by subst hy; sl_simp,
        by subst hy; sl_simp, by subst hy; sl_simp; exact hn23, by subst hy; sl_simp, le_refl _, hr, hr64⟩
    · isplitl [HL]; · iexact HL
      isplitl [Hpv]; · iexact Hpv
      isplitl [H8w]; · iexact H8w
      isplitl [HW]; · iexact HW
      isplitl [HT]; · iexact HT
      isplitl [HS2 H25 H24 H23 H22 H21 H20 H19 H18 H9 H8 Hra]
      · isplitl [HS2]; · iexact HS2
        isplitl [H25]; · iexact H25
        isplitl [H24]; · iexact H24
        isplitl [H23]; · iexact H23
        isplitl [H22]; · iexact H22
        isplitl [H21]; · iexact H21
        isplitl [H20]; · iexact H20
        isplitl [H19]; · iexact H19
        isplitl [H18]; · iexact H18
        isplitl [H9]; · iexact H9
        isplitl [H8]; · iexact H8
        iexact Hra
      isplitl [Hp]; · iexact Hp
      isplitl [Hbn]; · iexact Hbn
      unfold anyBytes; iexact Hd
    · isplitl [HSl]; · iexact HSl
      isplitl [HSz]; · iexact HSz
      iexact HSw

end efmt


end JuicySteak.Sep
