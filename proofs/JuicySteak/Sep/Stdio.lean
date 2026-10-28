/-
The `FILE` streams of `src/libc/stdio.c` in separation logic.  A stream is
owned through `fileAt`; whenever bytes are pending, its descriptor must be an
output stream of the OS.  Only safety is specified: what is written is not.
-/
import JuicySteak.Sep.Strtol

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

set_option linter.unusedSectionVars false

/-- A `FILE` at `fp`: descriptor `fd`, `used` flag `u`, `autoflush` flag `af`, the error flag,
`pos ≤ 4096` pending bytes, and the 4096-byte buffer. -/
abbrev fileAt (fp : Addr) (fd u af : BitVec 32) (pos : Nat) : IP :=
  iprop(⌜fp.toNat % 8 = 0 ∧ fp.toNat + 4120 < 2 ^ 64 ∧ pos ≤ 4096⌝ ∗
    ptsN fp (.own 1) rwPerm 4 fd ∗ ptsN (fp + 4) (.own 1) rwPerm 4 u ∗
    ptsN (fp + 8) (.own 1) rwPerm 4 af ∗ word4 (fp + 12) ∗
    ptsN (fp + 16) (.own 1) rwPerm 8 (BitVec.ofNat 64 pos) ∗ anyBytes (fp + 24) 4096)

/-- `fd` (as loaded by `lw`) is an output stream of `os`. -/
def OutFd (os : OS) (fd : BitVec 32) : Prop := ∃ s, os.fds (fd.signExtend 64).toNat = some (.out s)

/-- `os'` only differs from `os` in what was written. -/
def SameFds (os os' : OS) : Prop := os'.fds = os.fds ∧ os'.fs = os.fs

omit G in
theorem SameFds.refl (os : OS) : SameFds os os := ⟨rfl, rfl⟩

omit G in
theorem SameFds.trans {a b c : OS} (h : SameFds a b) (h' : SameFds b c) : SameFds a c :=
  ⟨h'.1.trans h.1, h'.2.trans h.2⟩

omit G in
theorem OutFd.of_same {os os' : OS} {fd : BitVec 32} (h : OutFd os fd) (hs : SameFds os os') :
    OutFd os' fd := by
  obtain ⟨s, hs'⟩ := h; exact ⟨s, hs.1 ▸ hs'⟩

set_option hygiene false in
/-- `Clobbers x z callerSaved` after an epilogue restoring registers of `z` (an `updX` chain over
`y`) from `x`, given `hy : Clobbers x y rs`. -/
macro "restore_clob" hy:ident : tactic => `(tactic| (
  intro j hj
  simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
  simp only [updX]
  repeat' split
  all_goals first
    | (next h => obtain ⟨rfl, -⟩ := h; first | with_reducible rfl | bv_omega | (exfalso; omega))
    | with_reducible rfl
    | (apply $hy; simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or]
       omega)))

set_option hygiene false in
/-- Reassemble `fileAt` from `hfp`, `Hfd`, `Hu`, `Haf`, `Herr`, `Hpos`, `Hbuf` (possibly opened). -/
macro "file_close" : tactic => `(tactic| (
  isplitr
  · ipureintro; exact ⟨hfp.1, hfp.2.1, by omega⟩
  isplitl [Hfd]; · iexact Hfd
  isplitl [Hu]; · iexact Hu
  isplitl [Haf]; · iexact Haf
  isplitl [Herr]; · first | iexact Herr | (iexists _; iexact Herr)
  isplitl [Hpos]; · iexact Hpos
  first | iexact Hbuf | (unfold anyBytes; iexists _; isplitr; (· ipureintro; assumption); iexact Hbuf)))

omit G in
theorem WriteRes.same {os os' : OS} {s : Nat} {bs : List Byte} {v : BitVec 64}
    (h : WriteRes os s bs v os') : SameFds os os' := by
  rcases h with ⟨-, rfl⟩ | ⟨k, -, -, -, rfl⟩
  · exact SameFds.refl _
  · exact ⟨rfl, rfl⟩

omit G in
theorem isErr_not_pos {v : BitVec 64} (h : Sys.isErr v) : ¬ BitVec.slt 0 v := by
  obtain ⟨e, h1, h2, rfl⟩ := h
  have h1' : 1#64 ≤ BitVec.ofNat 64 e := by bv_omega
  have h2' : BitVec.ofNat 64 e ≤ 4095#64 := by bv_omega
  generalize BitVec.ofNat 64 e = w at h1' h2'
  bv_decide

omit G in
/-- A successful (positive) `write` result: `k` bytes. -/
theorem WriteRes.pos {os os' : OS} {s : Nat} {bs : List Byte} {v : BitVec 64}
    (h : WriteRes os s bs v os') (hv : BitVec.slt 0 v) :
    ∃ k, 0 < k ∧ k ≤ bs.length ∧ v = BitVec.ofNat 64 k := by
  rcases h with ⟨he, -⟩ | ⟨k, hk, -, rfl, -⟩
  · exact absurd hv (isErr_not_pos he)
  · refine ⟨k, ?_, hk, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact absurd hv (by decide)
    · exact h

set_option hygiene false in
/-- Reassemble `slots _ 6` from `H0` … `H5`. -/
macro "slots_close6" : tactic => `(tactic| (
  simp only [slots]
  isplitl [H0]; first | iexact H0 | (iexists _; iexact H0)
  isplitl [H1]; first | iexact H1 | (iexists _; iexact H1)
  isplitl [H2]; first | iexact H2 | (iexists _; iexact H2)
  isplitl [H3]; first | iexact H3 | (iexists _; iexact H3)
  isplitl [H4]; first | iexact H4 | (iexists _; iexact H4)
  isplitl [H5]; first | iexact H5 | (iexists _; iexact H5)
  iempintro))

/-! ## `flush_buf` -/

section flush
variable (x f : Nat → BitVec 64) (os : OS) (fd u af : BitVec 32) (pos : Nat) (Φ : Byte → IP)

/-- `flush_buf`'s saved registers. -/
abbrev flFrame : IP :=
  iprop(ptsN (x 2 - 48) (.own 1) rwPerm 8 (x 20) ∗ ptsN (x 2 - 48 + 8) (.own 1) rwPerm 8 (x 19) ∗
    ptsN (x 2 - 48 + 8 + 8) (.own 1) rwPerm 8 (x 18) ∗
    ptsN (x 2 - 48 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 9) ∗
    ptsN (x 2 - 48 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 8) ∗
    ptsN (x 2 - 48 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1))

/-- The return continuation of `flush_buf`. -/
abbrev flK : IP :=
  iprop(∀ os' x', ⌜Clobbers x x' callerSaved ∧ SameFds os os'⌝ -∗ slots (x 2 - 48) 6 -∗
    osIs os' -∗ fileAt (x 10) fd u af 0 -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

/-- The registers inside `flush_buf`'s loop. -/
def flRegs (y : Nat → BitVec 64) : Prop :=
  Clobbers x y (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: callerSaved) ∧ y 2 = x 2 - 48 ∧
    y 9 = x 10 ∧ y 18 = x 10 + 24 ∧ y 19 = 18446744073709551612#64 ∧ y 20 = 1#64

/-- `flush_buf`'s loop at `4000ca34`, with `done < pos` bytes written. -/
abbrev flLoop : IP :=
  iprop(flK x f os fd u af Φ -∗ ∀ y os' done, ⌜flRegs x y ∧ SameFds os os' ∧
      y 8 = BitVec.ofNat 64 done ∧ y 13 = BitVec.ofNat 64 pos ∧ done < pos⌝ -∗
    flFrame x -∗ osIs os' -∗ fileAt (x 10) fd u af pos -∗ WP (AExpr.run ⟨0x4000ca34#64, y, f⟩) {{ Φ }})

variable {x f os fd u af pos Φ}

theorem flRegs.zero {y : Nat → BitVec 64} (hx0 : x 0 = 0) (h : flRegs x y) : y 0 = 0 :=
  (h.1 0 (by decide)).trans hx0

/-- `4000ca70`: restore the saved registers, clear `pos`, return. -/
theorem fl_exit (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) :
    ⊢ textCode -∗ flK x f os fd u af Φ -∗ ∀ y os' p, ⌜flRegs x y ∧ SameFds os os'⌝ -∗
      flFrame x -∗ osIs os' -∗ fileAt (x 10) fd u af p -∗
      WP (AExpr.run ⟨0x4000ca70#64, y, f⟩) {{ Φ }} := by
  iintro #Hc K %y %os' %p %⟨⟨hy, h2, h9, -, -, -⟩, hs⟩ ⟨H0, H1, H2, H3, H4, H5⟩ Hos
    ⟨%hfp, Hfd, Hu, Haf, Herr, Hpos, Hbuf⟩
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc with H4
  sl_step Hc with H2
  sl_step Hc with H1
  sl_step Hc with H0
  sl_step Hc with H5
  sl_step Hc with Hpos
  sl_step Hc with H3
  sl_step Hc
  sl_step Hc
  iapply K $$ %os' %_ [] [H0 H1 H2 H3 H4 H5] Hos [Hfd Hu Haf Herr Hpos Hbuf]
  · ipureintro
    refine ⟨?_, hs⟩
    restore_clob hy
  · simp only [slots]; iframe H0 H1 H2 H3 H4 H5
  · file_close

theorem flRegs.trans {y z : Nat → BitVec 64} (h : flRegs x y) (hc : Clobbers y z (1 :: 8 :: callerSaved)) :
    flRegs x z := by
  obtain ⟨hy, h2, h9, h18, h19, h20⟩ := h
  refine ⟨fun j hj => (hc j fun h => hj ?_).trans (hy j hj), (hc 2 (by decide)).trans h2,
    (hc 9 (by decide)).trans h9, (hc 18 (by decide)).trans h18, (hc 19 (by decide)).trans h19,
    (hc 20 (by decide)).trans h20⟩
  simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢
  omega

variable (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0)
include hx0 hsp

/-- `4000ca2c`: reload `pos`; loop while `done < pos`. -/
theorem fl_next :
    ⊢ textCode -∗ □ flLoop x f os fd u af pos Φ -∗ flK x f os fd u af Φ -∗ ∀ y os' done,
      ⌜flRegs x y ∧ SameFds os os' ∧ y 8 = BitVec.ofNat 64 done ∧ done ≤ pos⌝ -∗
      flFrame x -∗ osIs os' -∗ fileAt (x 10) fd u af pos -∗
      WP (AExpr.run ⟨0x4000ca2c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #L K %y %os' %done %⟨hr, hs, h8, hd⟩ HF Hos ⟨%hfp, Hfd, Hu, Haf, Herr, Hpos, Hbuf⟩
  have hy0 := hr.zero hx0
  have h9 := hr.2.2.1
  sl_step Hc with Hpos
  sl_step Hc
  sl_cases hb
  · iapply (fl_exit hx0 hsp) $$ Hc K %_ %os' %pos [] HF Hos [Hfd Hu Haf Herr Hpos Hbuf]
    · ipureintro; exact ⟨hr.trans (by unfold callerSaved; clobbers), hs⟩
    · file_close
  · iapply L $$ K %_ %os' %done [] HF Hos [Hfd Hu Haf Herr Hpos Hbuf]
    · ipureintro
      refine ⟨hr.trans (by unfold callerSaved; clobbers), hs, by sl_simp; exact h8, by sl_simp, ?_⟩
      rw [h8] at hb; have := hfp.2.2; bv_omega
    · file_close

set_option maxHeartbeats 4000000 in
/-- The loop at `4000ca34`: stop on the error flag, else `write` the pending bytes. -/
theorem fl_loop (hout : OutFd os fd) : ⊢ textCode -∗ flLoop x f os fd u af pos Φ := by
  iintro #Hc
  iloeb as IH
  iintro K %y %os' %done %⟨hr, hs, h8, h13, hd⟩ HF Hos
    ⟨%hfp, Hfd, Hu, Haf, ⟨%e, Herr⟩, Hpos, Hbuf⟩
  unfold anyBytes
  icases Hbuf with ⟨%buf, %hbl, Hbuf⟩
  have hy0 := hr.zero hx0
  have ⟨_, h2, h9, h18, h19, h20⟩ := hr
  sl_step Hc with Herr
  iterate 7 sl_step Hc
  sl_cases he
  · iapply (fl_exit hx0 hsp) $$ Hc K %_ %os' %pos [] HF Hos [Hfd Hu Haf Herr Hpos Hbuf]
    · ipureintro; exact ⟨hr.trans (by unfold callerSaved; clobbers), hs⟩
    · file_close
  sl_step Hc with Hfd
  sl_step Hc
  iapply (syscall_spec _ f Φ) $$ Hc
  unfold syscallRegs
  sl_simp
  obtain ⟨st, hst⟩ := hout.of_same hs
  ihave ⟨Hb0, Hb1⟩ := (bytesQ_split buf done (x 10 + 24)).1 $$ Hbuf
  ihave ⟨Hb1, Hb2⟩ := (bytesQ_split (buf.drop done) (pos - done) _).1 $$ Hb1
  sl_ecall Hc as Hi htx
  have hp4 := hfp.2.2
  iapply (wp_sys_write htx (by sl_simp; rw [h18, h8, hbl, Nat.min_eq_left (by omega)])
    (by sl_simp) (by sl_simp; exact hst)
    (by sl_simp; rw [h13, h8]; simp only [List.length_take, List.length_drop, hbl]; bv_omega) rfl)
    $$ Hi Hos Hb1
  iintro %v %os'' %hw Hos Hb1
  ihave Hb1 := (bytesQ_split (buf.drop done) (pos - done) _).2 $$ [Hb1 Hb2]
  · isplitl [Hb1]; iexact Hb1; iexact Hb2
  ihave Hbuf := (bytesQ_split buf done (x 10 + 24)).2 $$ [Hb0 Hb1]
  · isplitl [Hb0]; iexact Hb0; iexact Hb1
  dsimp only
  sl_simp
  sl_step Hc
  sl_step Hc
  have hs' := hs.trans hw.same
  sl_cases hm
  · iapply (fl_next hx0 hsp) $$ Hc IH K %_ %os'' %done [] HF Hos [Hfd Hu Haf Herr Hpos Hbuf]
    · ipureintro
      exact ⟨hr.trans (by unfold callerSaved; clobbers), hs', by sl_simp; exact h8, by omega⟩
    · file_close
  sl_step Hc
  sl_cases hg
  · obtain ⟨k, hk, hkl, rfl⟩ := hw.pos (by simpa using hg)
    simp only [List.length_take, List.length_drop, hbl] at hkl
    sl_step Hc
    iapply (fl_next hx0 hsp) $$ Hc IH K %_ %os'' %(done + k) [] HF Hos [Hfd Hu Haf Herr Hpos Hbuf]
    · ipureintro
      refine ⟨hr.trans (by unfold callerSaved; clobbers), hs', ?_, by omega⟩
      sl_simp; rw [h8]; bv_omega
    · file_close
  sl_step Hc with Hpos
  sl_step Hc with Herr
  sl_step Hc
  sl_cases hl
  · iapply IH $$ K %_ %os'' %done [] HF Hos [Hfd Hu Haf Herr Hpos Hbuf]
    · ipureintro
      exact ⟨hr.trans (by unfold callerSaved; clobbers), hs', by sl_simp; exact h8, by sl_simp, hd⟩
    · file_close
  iapply (fl_exit hx0 hsp) $$ Hc K %_ %os'' %pos [] HF Hos [Hfd Hu Haf Herr Hpos Hbuf]
  · ipureintro; exact ⟨hr.trans (by unfold callerSaved; clobbers), hs'⟩
  · file_close

/-- `flush_buf(f)` (`4000c9ec`): write out the pending bytes (giving up on an error), `pos = 0`. -/
theorem flush_buf_spec (hout : pos ≠ 0 → OutFd os fd) :
    ⊢ textCode -∗ slots (x 2 - 48) 6 -∗ osIs os -∗ fileAt (x 10) fd u af pos -∗
      flK x f os fd u af Φ -∗ WP (AExpr.run ⟨0x4000c9ec#64, x, f⟩) {{ Φ }} := by
  iintro #Hc Hs Hos ⟨%hfp, Hfd, Hu, Haf, Herr, Hpos, Hbuf⟩ K
  simp only [slots]
  icases Hs with ⟨⟨%w0, H0⟩, ⟨%w1, H1⟩, ⟨%w2, H2⟩, ⟨%w3, H3⟩, ⟨%w4, H4⟩, ⟨%w5, H5⟩, -⟩
  sl_step Hc with Hpos
  sl_step Hc
  sl_step Hc with H3
  sl_step Hc with H5
  sl_step Hc
  sl_step Hc
  sl_cases hp
  · sl_step Hc with H5
    sl_step Hc with Hpos
    sl_step Hc with H3
    sl_step Hc
    sl_step Hc
    have hc0 : Clobbers x x [] := fun _ _ => rfl
    iapply K $$ %os %_ [] [H0 H1 H2 H3 H4 H5] Hos [Hfd Hu Haf Herr Hpos Hbuf]
    · ipureintro; exact ⟨by restore_clob hc0, SameFds.refl _⟩
    · slots_close6
    · file_close
  have hp0 : pos ≠ 0 := by intro h; subst h; exact hp rfl
  sl_step Hc with H4
  sl_step Hc with H2
  sl_step Hc with H1
  sl_step Hc with H0
  iterate 5 sl_step Hc
  iapply (fl_loop (pos := pos) hx0 hsp (hout hp0)) $$ Hc K %_ %os %0 [] [H0 H1 H2 H3 H4 H5] Hos [Hfd Hu Haf Herr Hpos Hbuf]
  · ipureintro
    refine ⟨⟨by unfold callerSaved; clobbers, ?_, ?_, ?_, ?_, ?_⟩, SameFds.refl _, ?_, ?_, by omega⟩
    all_goals sl_simp
    all_goals bv_omega
  · isplitl [H0]; iexact H0
    isplitl [H1]; iexact H1
    isplitl [H2]; iexact H2
    isplitl [H3]; iexact H3
    isplitl [H4]; iexact H4
    iexact H5
  · file_close

end flush

theorem ptsN_val {a : Addr} {dq : DFrac} {p : Perm} {n : Nat} {w w' : BitVec (8 * n)} (h : w = w') :
    ptsN a dq p n w ⊢ ptsN a dq p n w' := h ▸ .rfl

theorem fileAt_mv {a b : Addr} {fd u af : BitVec 32} {pos : Nat} (h : a = b) :
    fileAt a fd u af pos ⊢ fileAt b fd u af pos := h ▸ .rfl

/-! ## `__stdio_write` -/

section write
variable (x f : Nat → BitVec 64) (os : OS) (fd u af : BitVec 32) (dq : DFrac) (p : Perm)
  (bs : List Byte) (Φ : Byte → IP)

/-- The return continuation of `__stdio_write`. -/
abbrev swK : IP :=
  iprop(∀ os' x' pos', ⌜Clobbers x x' callerSaved ∧ SameFds os os'⌝ -∗ slots (x 2 - 96) 12 -∗
    osIs os' -∗ fileAt (x 10) fd u af pos' -∗ bytesQ (x 11) dq p bs -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

/-- The registers inside `__stdio_write`'s loop. -/
def swRegs (y : Nat → BitVec 64) : Prop :=
  Clobbers x y (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: callerSaved) ∧ y 2 = x 2 - 48 ∧
    y 9 = x 10 ∧ y 18 = x 11 + x 12 ∧ y 19 = 4096#64

/-- `__stdio_write`'s saved registers and `flush_buf`'s frame below. -/
abbrev swFrame : IP :=
  iprop(word8 (x 2 - 48) ∗ ptsN (x 2 - 48 + 8) (.own 1) rwPerm 8 (x 19) ∗
    ptsN (x 2 - 48 + 8 + 8) (.own 1) rwPerm 8 (x 18) ∗
    ptsN (x 2 - 48 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 9) ∗
    ptsN (x 2 - 48 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 8) ∗
    ptsN (x 2 - 48 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1) ∗ slots (x 2 - 96) 6)

/-- `__stdio_write`'s loop at `4000cae4`, before copying byte `i` with `q` bytes pending. -/
abbrev swLoop : IP :=
  iprop(swK x f os fd u af dq p bs Φ -∗ ∀ y os' i q, ⌜swRegs x y ∧ SameFds os os' ∧
      y 8 = x 11 + BitVec.ofNat 64 i ∧ y 14 = BitVec.ofNat 64 q ∧ i < bs.length⌝ -∗
    swFrame x -∗ osIs os' -∗ fileAt (x 10) fd u af q -∗ bytesQ (x 11) dq p bs -∗
    WP (AExpr.run ⟨0x4000cae4#64, y, f⟩) {{ Φ }})

variable {x f os fd u af dq p bs Φ}

theorem swRegs.trans {y z : Nat → BitVec 64} (h : swRegs x y) (hc : Clobbers y z (1 :: 8 :: callerSaved)) :
    swRegs x z := by
  obtain ⟨hy, h2, h9, h18, h19⟩ := h
  refine ⟨fun j hj => (hc j fun h => hj ?_).trans (hy j hj), (hc 2 (by decide)).trans h2,
    (hc 9 (by decide)).trans h9, (hc 18 (by decide)).trans h18, (hc 19 (by decide)).trans h19⟩
  simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢
  omega

variable (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hlen : bs.length = (x 12).toNat)
  (hr : p.r = true)
include hx0 hsp hlen hr

set_option hygiene false in
/-- Reassemble `slots (x 2 - 96) 12` from `HL` and `H0` … `H5`. -/
macro "sw_slots" : tactic => `(tactic| (
  iapply (slots_split (a := x 2 - 96) (b := x 2 - 48) 6 6 (by bv_omega)).2
  isplitl [HL]; · iexact HL
  slots_close6))

set_option hygiene false in
/-- Reassemble `swFrame` from `H0` … `H5` and `HL`. -/
macro "sw_frame" : tactic => `(tactic| (
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexact H1
  isplitl [H2]; · iexact H2
  isplitl [H3]; · iexact H3
  isplitl [H4]; · iexact H4
  isplitl [H5]; · iexact H5
  iexact HL))

/-- `4000cb14`: restore the saved registers and return. -/
theorem sw_exit :
    ⊢ textCode -∗ swK x f os fd u af dq p bs Φ -∗ ∀ y os' q, ⌜swRegs x y ∧ SameFds os os'⌝ -∗
      swFrame x -∗ osIs os' -∗ fileAt (x 10) fd u af q -∗ bytesQ (x 11) dq p bs -∗
      WP (AExpr.run ⟨0x4000cb14#64, y, f⟩) {{ Φ }} := by
  iintro #Hc K %y %os' %q %⟨⟨hy, h2, -, -, -⟩, hs⟩ ⟨H0, H1, H2, H3, H4, H5, HL⟩ Hos HF HS
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc with H5
  sl_step Hc with H4
  sl_step Hc with H3
  sl_step Hc with H2
  sl_step Hc with H1
  sl_step Hc
  sl_step Hc
  iapply K $$ %os' %_ %q [] [HL H0 H1 H2 H3 H4 H5] Hos HF HS
  · ipureintro; exact ⟨by restore_clob hy, hs⟩
  · sw_slots

set_option maxHeartbeats 4000000 in
/-- The copy loop at `4000cae4`, flushing whenever the buffer is full. -/
theorem sw_loop (hout : OutFd os fd) : ⊢ textCode -∗ swLoop x f os fd u af dq p bs Φ := by
  iintro #Hc
  iloeb as IH
  iintro K %y %os' %i %q %⟨hw, hs, h8, h14, hi⟩ HFr Hos ⟨%hfp, Hfd, Hu, Haf, Herr, Hpos, Hbuf⟩ HS
  unfold anyBytes
  icases Hbuf with ⟨%buf, %hbl, Hbuf⟩
  have hy0 : y 0 = 0 := (hw.1 0 (by decide)).trans hx0
  have ⟨_, h2, h9, h18, h19⟩ := hw
  have hq4 := hfp.2.2
  sl_step Hc
  sl_step Hc
  sl_cases hq
  · have hq' : q < 4096 := by
      rcases Nat.lt_or_ge q 4096 with h | h
      · exact h
      · exfalso; apply hq; rw [h14, h19]; congr 1; omega
    sl_step Hc
    sl_step Hc with Hpos
    ihave ⟨Hc0, Hcw⟩ := bytesQ_read bs i (x 11) hi $$ HS
    sl_step Hc with Hc0
    ihave HS := Hcw $$ Hc0
    sl_step Hc
    sl_step Hc
    ihave ⟨Hb, Hw⟩ := bytesQ_write buf q (x 10 + 24) (by omega) $$ Hbuf
    sl_step Hc with Hb
    ihave Hbuf := Hw $$ %_ Hb
    ihave Hpos := ptsN_val (w' := BitVec.ofNat (8 * 8) (q + 1)) (by rw [h14]; bv_omega) $$ Hpos
    have hbl' : (buf.set q (bs.getD i 0)).length = 4096 := by simp [hbl]
    sl_step Hc
    sl_cases he
    · iapply (sw_exit hx0 hsp hlen hr) $$ Hc K %_ %os' %(q + 1) [] HFr Hos [Hfd Hu Haf Herr Hpos Hbuf] HS
      · ipureintro; exact ⟨hw.trans (by unfold callerSaved; clobbers), hs⟩
      · file_close
    · iapply IH $$ K %_ %os' %(i + 1) %(q + 1) [] HFr Hos [Hfd Hu Haf Herr Hpos Hbuf] HS
      · ipureintro
        refine ⟨hw.trans (by unfold callerSaved; clobbers), hs, ?_, ?_, ?_⟩
        · sl_simp; rw [h8]; bv_omega
        · sl_simp; rw [h14]; bv_omega
        · rcases Nat.lt_or_ge (i + 1) bs.length with h | h
          · exact h
          · exfalso; apply he; sl_simp; rw [h8, h18]; bv_omega
      · file_close
  have hq' : q = 4096 := by
    have := congrArg BitVec.toNat (Classical.not_not.1 hq); rw [h14, h19] at this; simp at this; omega
  subst hq'
  sl_step Hc
  sl_step Hc
  icases HFr with ⟨H0, H1, H2, H3, H4, H5, HL⟩
  sl_regs z hz
  have P := flush_buf_spec (x := z) (f := f) (os := os') (fd := fd) (u := u) (af := af) (pos := 4096)
    (Φ := Φ) (by subst hz; sl_simp <;> exact hy0) (by subst hz; sl_simp; rw [h2]; bv_omega)
    (fun _ => hout.of_same hs)
  subst hz
  simp (disch := decide) only [flK, updX_same, updX_ne, BitVec.reduceAnd] at P
  ihave HL := slots_mv (b := y 2 - 48) (by rw [h2]; bv_omega) $$ HL
  ihave HF : fileAt (x 10) fd u af 4096 $$ [Hfd Hu Haf Herr Hpos Hbuf]
  · file_close
  ihave HF := fileAt_mv h9.symm $$ HF
  iapply P $$ Hc HL Hos HF
  iintro %os'' %x' %⟨hcl, hs'⟩ HL Hos HF
  ihave HF := fileAt_mv h9 $$ HF
  icases HF with ⟨%hfp, Hfd, Hu, Haf, Herr, Hpos, Hbuf⟩
  unfold anyBytes
  icases Hbuf with ⟨%buf, %hbl, Hbuf⟩
  have hw1 : swRegs x x' := hw.trans (Clobbers.trans (by unfold callerSaved; clobbers)
    (hcl.mono fun j h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
  have e0 : x' 0 = 0 := (hw1.1 0 (by decide)).trans hx0
  have e8 : x' 8 = y 8 := (hcl 8 (by decide)).trans (by sl_simp)
  have ⟨_, e2, e9, e18, e19⟩ := hw1
  ihave HL := slots_mv (b := x 2 - 96) (by rw [h2]; bv_omega) $$ HL
  clear P hcl
  sl_step Hc with Hpos
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hpos
  ihave ⟨Hc0, Hcw⟩ := bytesQ_read bs i (x 11) hi $$ HS
  sl_step Hc with Hc0
  ihave HS := Hcw $$ Hc0
  sl_step Hc
  ihave ⟨Hb, Hw⟩ := bytesQ_write buf 0 (x 10 + 24) (by omega) $$ Hbuf
  sl_step Hc with Hb
  ihave Hbuf := Hw $$ %_ Hb
  ihave Hpos := ptsN_val (w' := BitVec.ofNat (8 * 8) 1) (by rfl) $$ Hpos
  have hbl' : (buf.set 0 (bs.getD i 0)).length = 4096 := by simp [hbl]
  sl_step Hc
  sl_cases he
  · iapply IH $$ K %_ %os'' %(i + 1) %1 [] [H0 H1 H2 H3 H4 H5 HL] Hos [Hfd Hu Haf Herr Hpos Hbuf] HS
    · ipureintro
      refine ⟨hw1.trans (by unfold callerSaved; clobbers), hs.trans hs', ?_, by sl_simp, ?_⟩
      · sl_simp; rw [e8, h8]; bv_omega
      · rcases Nat.lt_or_ge (i + 1) bs.length with h | h
        · exact h
        · exfalso; apply he; sl_simp; rw [e8, e18, h8]; bv_omega
    · sw_frame
    · file_close
  iapply (sw_exit hx0 hsp hlen hr) $$ Hc K %_ %os'' %1 [] [H0 H1 H2 H3 H4 H5 HL] Hos [Hfd Hu Haf Herr Hpos Hbuf] HS
  · ipureintro; exact ⟨hw1.trans (by unfold callerSaved; clobbers), hs.trans hs'⟩
  · sw_frame
  · file_close

/-- `__stdio_write(f, p, n)` (`4000ca94`): append `p[0..n)` to `f`'s buffer, flushing it when full. -/
theorem stdio_write_spec (hout : OutFd os fd) {pos : Nat} :
    ⊢ textCode -∗ slots (x 2 - 96) 12 -∗ osIs os -∗ fileAt (x 10) fd u af pos -∗
      bytesQ (x 11) dq p bs -∗ swK x f os fd u af dq p bs Φ -∗
      WP (AExpr.run ⟨0x4000ca94#64, x, f⟩) {{ Φ }} := by
  iintro #Hc Hs Hos HF HS K
  sl_step Hc
  sl_cases hn
  · sl_step Hc
    have hc0 : Clobbers x x [] := fun _ _ => rfl
    iapply K $$ %os %_ %pos [] Hs Hos HF HS
    ipureintro; exact ⟨by restore_clob hc0, SameFds.refl _⟩
  ihave ⟨HL, Hs⟩ := (slots_split (a := x 2 - 96) (b := x 2 - 48) 6 6 (by bv_omega)).1 $$ Hs
  simp only [slots]
  icases Hs with ⟨H0, ⟨%w1, H1⟩, ⟨%w2, H2⟩, ⟨%w3, H3⟩, ⟨%w4, H4⟩, ⟨%w5, H5⟩, -⟩
  icases HF with ⟨%hfp, Hfd, Hu, Haf, Herr, Hpos, Hbuf⟩
  sl_step Hc
  sl_step Hc with H4
  sl_step Hc with H3
  sl_step Hc with H2
  sl_step Hc with H1
  sl_step Hc with Hpos
  sl_step Hc with H5
  iterate 5 sl_step Hc
  have hn0 : 0 < bs.length := by
    rw [hlen]; have : x 12 ≠ 0 := by intro h; apply hn; sl_simp; exact h
    bv_omega
  iapply (sw_loop hx0 hsp hlen hr hout) $$ Hc K %_ %os %0 %pos [] [H0 H1 H2 H3 H4 H5 HL] Hos [Hfd Hu Haf Herr Hpos Hbuf] HS
  · ipureintro
    refine ⟨⟨by unfold callerSaved; clobbers, ?_, ?_, ?_, ?_⟩, SameFds.refl _, ?_, ?_, hn0⟩
    all_goals sl_simp
    all_goals bv_omega
  · simp only [swFrame, slots]; sw_frame
  · file_close

end write

end JuicySteak.Sep
