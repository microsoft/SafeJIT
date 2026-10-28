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
theorem sinkAt_file {os : OS} {o : Addr} {acc : List Byte} {r : Nat} {fp : BitVec 64} {fd : Nat} {u af : BitVec 64}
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


end JuicySteak.Sep
