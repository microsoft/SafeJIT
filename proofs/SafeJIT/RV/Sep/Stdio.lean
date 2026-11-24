/-
The `FILE` streams of `src/libc/stdio.c` in separation logic.  A stream is
owned through `fileAt`; whenever bytes are pending, its descriptor must be an
output stream of the OS.  Only safety is specified: what is written is not.
-/
import SafeJIT.RV.Sep.Intf.Stdio
import SafeJIT.RV.Sep.Intf.Strtol

set_option linter.unusedSectionVars false

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

variable [Holds SafeJIT.Sep.exit_spec.Stmt]
variable [Holds SafeJIT.Sep.strcmp_spec.Stmt]
variable [Holds SafeJIT.Sep.syscall_ret_spec.Stmt]
variable [Holds SafeJIT.Sep.syscall_spec.Stmt]
set_option linter.unusedSectionVars false

omit G in
theorem WriteRes.same {os os' : OS} {s : Nat} {bs : List Byte} {v : BitVec 64}
    (h : WriteRes os s bs v os') : SameFds os os' := by
  rcases h with ⟨-, rfl⟩ | ⟨k, -, -, -, rfl⟩
  · exact SameFds.refl _
  · exact ⟨rfl, rfl⟩

/-! ## `flush_buf` -/

section flush
variable (x f : Nat → BitVec 64) (os : OS) (fd u af : BitVec 32) (pos : Nat) (Φ : Byte → IP)

/-- The registers inside `flush_buf`'s loop. -/
def flRegs (y : Nat → BitVec 64) : Prop :=
  Clobbers x y (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: callerSaved) ∧ y 2 = x 2 - 48 ∧
    y 9 = x 10 ∧ y 18 = x 10 + 24 ∧ y 19 = 18446744073709551612#64 ∧ y 20 = 1#64

/-- `flush_buf`'s loop at `4000ca34`, with `done < pos` bytes written. -/
abbrev flLoop : IP :=
  iprop(flK x f os fd u af Φ -∗ ∀ y os' done, ⌜flRegs x y ∧ SameFds os os' ∧
      y 8 = BitVec.ofNat 64 done ∧ y 13 = BitVec.ofNat 64 pos ∧ done < pos⌝ -∗
    flFrame x -∗ osIs os' -∗ fileAt (x 10) fd u af pos -∗ WP (AExpr.run ⟨&flush_buf+0x48#64, y, f⟩) {{ Φ }})

variable {x f os fd u af pos Φ}

theorem flRegs.zero {y : Nat → BitVec 64} (hx0 : x 0 = 0) (h : flRegs x y) : y 0 = 0 :=
  (h.1 0 (by decide)).trans hx0

/-- `4000ca70`: restore the saved registers, clear `pos`, return. -/
theorem fl_exit (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) :
    ⊢ textCode -∗ flK x f os fd u af Φ -∗ ∀ y os' p, ⌜flRegs x y ∧ SameFds os os'⌝ -∗
      flFrame x -∗ osIs os' -∗ fileAt (x 10) fd u af p -∗
      WP (AExpr.run ⟨&flush_buf+0x84#64, y, f⟩) {{ Φ }} := by
  iintro #Hc K %y %os' %p %⟨⟨hy, h2, h9, -, -, -⟩, hs⟩ ⟨H0, H1, H2, H3, H4, H5⟩ Hos
    ⟨%hfp, Hfd, Hu, Haf, Herr, Hpos, Hbuf⟩
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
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
      WP (AExpr.run ⟨&flush_buf+0x40#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #L K %y %os' %done %⟨hr, hs, h8, hd⟩ HF Hos ⟨%hfp, Hfd, Hu, Haf, Herr, Hpos, Hbuf⟩
  have hy0 := hr.zero hx0
  have h9 := hr.2.2.1
  sl_step Hc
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
  sl_step Hc
  iterate 7 sl_step Hc
  sl_cases he
  · iapply (fl_exit hx0 hsp) $$ Hc K %_ %os' %pos [] HF Hos [Hfd Hu Haf Herr Hpos Hbuf]
    · ipureintro; exact ⟨hr.trans (by unfold callerSaved; clobbers), hs⟩
    · file_close
  sl_step Hc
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
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hl
  · iapply IH $$ K %_ %os'' %done [] HF Hos [Hfd Hu Haf Herr Hpos Hbuf]
    · ipureintro
      exact ⟨hr.trans (by unfold callerSaved; clobbers), hs', by sl_simp; exact h8, by sl_simp, hd⟩
    · file_close
  iapply (fl_exit hx0 hsp) $$ Hc K %_ %os'' %pos [] HF Hos [Hfd Hu Haf Herr Hpos Hbuf]
  · ipureintro; exact ⟨hr.trans (by unfold callerSaved; clobbers), hs'⟩
  · file_close

spec_holds flush_buf_spec := by
  iintro #Hc Hs Hos ⟨%hfp, Hfd, Hu, Haf, Herr, Hpos, Hbuf⟩ K
  simp only [slots]
  icases Hs with ⟨⟨%w0, H0⟩, ⟨%w1, H1⟩, ⟨%w2, H2⟩, ⟨%w3, H3⟩, ⟨%w4, H4⟩, ⟨%w5, H5⟩, -⟩
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hp
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    have hc0 : Clobbers x x [] := fun _ _ => rfl
    iapply K $$ %os %_ [] [H0 H1 H2 H3 H4 H5] Hos [Hfd Hu Haf Herr Hpos Hbuf]
    · ipureintro; exact ⟨by restore_clob hc0, SameFds.refl _⟩
    · slots_close6
    · file_close
  have hp0 : pos ≠ 0 := by intro h; subst h; exact hp rfl
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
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

/-! ## `__stdio_write` -/

section write
variable (x f : Nat → BitVec 64) (os : OS) (fd u af : BitVec 32) (dq : DFrac) (p : Perm)
  (bs : List Byte) (Φ : Byte → IP)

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
    WP (AExpr.run ⟨&__stdio_write+0x50#64, y, f⟩) {{ Φ }})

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

/-- `4000cb14`: restore the saved registers and return. -/
theorem sw_exit :
    ⊢ textCode -∗ swK x f os fd u af dq p bs Φ -∗ ∀ y os' q, ⌜swRegs x y ∧ SameFds os os'⌝ -∗
      swFrame x -∗ osIs os' -∗ fileAt (x 10) fd u af q -∗ bytesQ (x 11) dq p bs -∗
      WP (AExpr.run ⟨&__stdio_write+0x80#64, y, f⟩) {{ Φ }} := by
  iintro #Hc K %y %os' %q %⟨⟨hy, h2, -, -, -⟩, hs⟩ ⟨H0, H1, H2, H3, H4, H5, HL⟩ Hos HF HS
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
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
    sl_step Hc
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
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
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

spec_holds stdio_write_spec := by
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
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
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

section fflush
variable {x f : Nat → BitVec 64} {os : OS} {fd u af : BitVec 32} {pos : Nat} {Φ : Byte → IP}

set_option maxHeartbeats 4000000 in

spec_holds fflush_spec := by
  iintro #Hc Hs Hos HF K
  ihave ⟨HL, Hs⟩ := (slots_split (a := x 2 - 64) (b := x 2 - 16) 6 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ Hs
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hn
  · exfalso; apply hf; sl_simp at hn; exact hn
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have P := flush_buf_spec (x := z) (f := f) (os := os) (fd := fd) (u := u) (af := af) (pos := pos)
    (Φ := Φ) (by subst hz; sl_simp <;> exact hx0) (by subst hz; sl_simp; bv_omega) hout
  subst hz
  simp (disch := decide) only [flK, updX_same, updX_ne, BitVec.reduceAnd] at P
  ihave HL := slots_mv (b := x 2 + 18446744073709551600#64 - 48) (by bv_omega) $$ HL
  iapply P $$ Hc HL Hos HF
  iintro %os' %x' %⟨hcl, hs'⟩ HL Hos HF
  have hy : Clobbers x x' (1 :: 2 :: 8 :: callerSaved) :=
    Clobbers.trans (by unfold callerSaved; clobbers) (hcl.mono fun j h => by
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega)
  have e0 : x' 0 = 0 := (hy 0 (by decide)).trans hx0
  have e2 : x' 2 = x 2 - 16 := (hcl 2 (by decide)).trans (by sl_simp; bv_omega)
  have e8 : x' 8 = x 10 := (hcl 8 (by decide)).trans (by sl_simp)
  ihave HL := slots_mv (b := x 2 - 64) (by bv_omega) $$ HL
  icases HF with ⟨%hfp, Hfd, Hu, Haf, ⟨%we, Herr⟩, Hpos, Hbuf⟩
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iterate 4 sl_step Hc
  iapply K $$ %os' %_ [] [HL H0 H1] Hos [Hfd Hu Haf Herr Hpos Hbuf]
  · ipureintro; exact ⟨by restore_clob hy, hs'⟩
  · iapply (slots_split (a := x 2 - 64) (b := x 2 - 16) 6 2 (by bv_omega)).2
    isplitl [HL]; · iexact HL
    iapply slots_succ.2
    isplitl [H0]; · iexists _; iexact H0
    iapply slots_succ.2
    isplitl [H1]; · iexists _; iexact H1
    iempintro
  · file_close

set_option maxHeartbeats 8000000 in
/-- `fflush(NULL)` (`4000cb34`): flush `stdout` and `stderr`. -/
theorem fflush_null_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hgp : x 3 = gpAddr)
    (h10 : x 10 = 0) :
    ⊢ textCode -∗ slots (x 2 - 64) 8 -∗ osIs os -∗ stdStreams os -∗
      (∀ os' x', ⌜Clobbers x x' callerSaved ∧ SameFds os os'⌝ -∗ slots (x 2 - 64) 8 -∗ osIs os' -∗
        stdStreams os' -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&fflush#64, x, f⟩) {{ Φ }} := by
  iintro #Hc Hs Hos ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %⟨ho, he, hnz⟩⟩ K
  ihave ⟨HL, Hs⟩ := (slots_split (a := x 2 - 64) (b := x 2 - 16) 6 2 (by bv_omega)).1 $$ Hs
  ihave ⟨H0, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ Hs
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hn
  · sl_step Hc with Hpo
    sl_step Hc
    sl_regs z hz
    have P := flush_buf_spec (x := z) (f := f) (os := os) (fd := fo) (u := uo) (af := ao)
      (pos := qo) (Φ := Φ) (by subst hz; sl_simp <;> exact hx0) (by subst hz; sl_simp; bv_omega)
      (fun _ => ho)
    subst hz
    simp (disch := decide) only [flK, updX_same, updX_ne, BitVec.reduceAnd] at P
    ihave HL := slots_mv (b := x 2 + 18446744073709551600#64 - 48) (by bv_omega) $$ HL
    iapply P $$ Hc HL Hos HFo
    iintro %os1 %x1 %⟨hc1, hs1⟩ HL Hos HFo
    have g0 : x1 0 = 0 := (hc1 0 (by decide)).trans (by sl_simp <;> exact hx0)
    have g2 : x1 2 = x 2 - 16 := (hc1 2 (by decide)).trans (by sl_simp; bv_omega)
    have g3 : x1 3 = gpAddr := (hc1 3 (by decide)).trans (by sl_simp; exact hgp)
    clear P
    sl_step Hc with Hpe
    sl_step Hc
    sl_regs z hz
    have P := flush_buf_spec (x := z) (f := f) (os := os1) (fd := fe) (u := ue) (af := ae)
      (pos := qe) (Φ := Φ) (by subst hz; sl_simp <;> exact g0) (by subst hz; sl_simp; rw [g2]; bv_omega)
      (fun _ => he.of_same hs1)
    subst hz
    simp (disch := decide) only [flK, updX_same, updX_ne, BitVec.reduceAnd] at P
    ihave HL := slots_mv (b := x1 2 - 48) (by rw [g2]; bv_omega) $$ HL
    iapply P $$ Hc HL Hos HFe
    iintro %os2 %x2 %⟨hc2, hs2⟩ HL Hos HFe
    have hy : Clobbers x x2 (1 :: 2 :: callerSaved) :=
      Clobbers.trans (Clobbers.trans (by unfold callerSaved; clobbers) (hc1.mono fun j h => by
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega))
        (Clobbers.trans (by unfold callerSaved; clobbers) (hc2.mono fun j h => by
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega))
    have e2 : x2 2 = x 2 - 16 := (hc2 2 (by decide)).trans (by sl_simp; exact g2)
    clear P
    ihave HL := slots_mv (b := x 2 - 64) (by rw [g2]; bv_omega) $$ HL
    sl_step Hc
    iterate 3 sl_step Hc
    iapply K $$ %os2 %_ [] [HL H0 H1] Hos [Hpo Hpe HFo HFe]
    · ipureintro; exact ⟨by restore_clob hy, hs1.trans hs2⟩
    · iapply (slots_split (a := x 2 - 64) (b := x 2 - 16) 6 2 (by bv_omega)).2
      isplitl [HL]; · iexact HL
      iapply slots_succ.2
      isplitl [H0]; · iexact H0
      iapply slots_succ.2
      isplitl [H1]; · iexists _; iexact H1
      iempintro
    · iexists po, pe, fo, uo, ao, fe, ue, ae, 0, 0
      isplitl [Hpo]; · iexact Hpo
      isplitl [Hpe]; · iexact Hpe
      isplitl [HFo]; · iexact HFo
      isplitl [HFe]; · iexact HFe
      ipureintro; exact ⟨ho.of_same (hs1.trans hs2), he.of_same (hs1.trans hs2), hnz⟩
  exfalso; apply hn; sl_simp; exact h10

set_option maxHeartbeats 4000000 in

spec_holds libc_exit_spec := by
  iintro #Hc Hs Hos HS HΦ
  ihave ⟨HL, Hs⟩ := (slots_split (a := x 2 - 80) (b := x 2 - 16) 8 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ Hs
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have P := fflush_null_spec (x := z) (f := f) (os := os) (Φ := Φ) (by subst hz; sl_simp <;> exact hx0)
    (by subst hz; sl_simp; bv_omega) (by subst hz; sl_simp; exact hgp) (by subst hz; sl_simp)
  subst hz
  simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot, BitVec.reduceAnd] at P
  ihave HL := slots_mv (b := x 2 + 18446744073709551600#64 - 64) (by bv_omega) $$ HL
  iapply P $$ Hc HL Hos HS
  iintro %os' %x' %⟨hcl, -⟩ - - -
  have e0 : x' 0 = 0 := (hcl 0 (by decide)).trans (by sl_simp <;> exact hx0)
  have e8 : x' 8 = x 10 := (hcl 8 (by decide)).trans (by sl_simp)
  sl_step Hc
  sl_step Hc
  iapply (exit_spec _ f (by sl_simp <;> exact e0) Φ) $$ Hc
  sl_simp; rw [e8]; iexact HΦ

set_option maxHeartbeats 4000000 in
/-- `abort()` (`4000e020`): flush `stdout` and `stderr` and terminate with status 134. -/
theorem abort_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hgp : x 3 = gpAddr) :
    ⊢ textCode -∗ slots (x 2 - 80) 10 -∗ osIs os -∗ stdStreams os -∗ Φ 134#8 -∗
      WP (AExpr.run ⟨&abort#64, x, f⟩) {{ Φ }} := by
  iintro #Hc Hs Hos HS HΦ
  ihave ⟨HL, Hs⟩ := (slots_split (a := x 2 - 80) (b := x 2 - 16) 8 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ Hs
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have P := fflush_null_spec (x := z) (f := f) (os := os) (Φ := Φ) (by subst hz; sl_simp <;> exact hx0)
    (by subst hz; sl_simp; bv_omega) (by subst hz; sl_simp; exact hgp) (by subst hz; sl_simp)
  subst hz
  simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot, BitVec.reduceAnd] at P
  ihave HL := slots_mv (b := x 2 + 18446744073709551600#64 - 64) (by bv_omega) $$ HL
  iapply P $$ Hc HL Hos HS
  iintro %os' %x' %⟨hcl, -⟩ - - -
  have e0 : x' 0 = 0 := (hcl 0 (by decide)).trans (by sl_simp <;> exact hx0)
  sl_step Hc
  sl_step Hc
  iapply (exit_spec _ f (by sl_simp <;> exact e0) Φ) $$ Hc
  sl_simp; iexact HΦ

end fflush

section fputc
variable (x f : Nat → BitVec 64) (os : OS) (fd u af : BitVec 32) (Φ : Byte → IP)

/-- `fputc`'s saved registers and its spare slots. -/
abbrev fpFrame : IP :=
  iprop(word8 (x 2 - 48) ∗ word8 (x 2 - 48 + 8) ∗ word8 (x 2 - 48 + 8 + 8) ∗
    ptsN (x 2 - 48 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 9) ∗
    ptsN (x 2 - 48 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 8) ∗
    ptsN (x 2 - 48 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1))

variable {x f os fd u af Φ}

set_option maxHeartbeats 4000000 in
/-- `fputc`'s exit at `4000ccb4`: check the error flag and return. -/
theorem fp_tail (hsp : (x 2).toNat % 16 = 0) {y : Nat → BitVec 64} {os' : OS} {pos' : Nat}
    (hy : Clobbers x y (1 :: 2 :: 8 :: 9 :: callerSaved)) (h2 : y 2 = x 2 - 48) (h9 : y 9 = x 11)
    (hs : SameFds os os') :
    ⊢ textCode -∗ fpFrame x -∗ slots (x 2 - 144) 12 -∗ osIs os' -∗ fileAt (x 11) fd u af pos' -∗
      ioK x f os fd u af Φ 18 (x 11) -∗ WP (AExpr.run ⟨&fputc+0x34#64, y, f⟩) {{ Φ }} := by
  iintro #Hc ⟨H0, H1, H2, H3, H4, H5⟩ HL Hos HF K
  ihave HF := fileAt_mv h9.symm $$ HF
  icases HF with ⟨%hfp, Hfd, Hu, Haf, ⟨%we, Herr⟩, Hpos, Hbuf⟩
  sl_step Hc
  sl_step Hc
  sl_cases he
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    iapply K $$ %os' %_ %pos' [] [HL H0 H1 H2 H3 H4 H5] Hos [Hfd Hu Haf Herr Hpos Hbuf]
    · ipureintro; exact ⟨by restore_clob hy, hs⟩
    · fp_slots
    · ihave HF : fileAt (y 9) fd u af pos' $$ [Hfd Hu Haf Herr Hpos Hbuf]
      · file_close
      iapply fileAt_mv h9 $$ HF
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iapply K $$ %os' %_ %pos' [] [HL H0 H1 H2 H3 H4 H5] Hos [Hfd Hu Haf Herr Hpos Hbuf]
  · ipureintro; exact ⟨by restore_clob hy, hs⟩
  · fp_slots
  · ihave HF : fileAt (y 9) fd u af pos' $$ [Hfd Hu Haf Herr Hpos Hbuf]
    · file_close
    iapply fileAt_mv h9 $$ HF

set_option maxHeartbeats 8000000 in

spec_holds fputc_spec := by
  iintro #Hc Hs Hos HF K
  ihave ⟨HL, Hs⟩ := (slots_split (a := x 2 - 144) (b := x 2 - 48) 12 6 (by bv_omega)).1 $$ Hs
  ihave ⟨H0, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨H1, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨H2, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w4, H4⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w5, H5⟩, -⟩ := slots_succ.1 $$ Hs
  ihave ⟨H1, ⟨%b, Hb⟩⟩ := (word8_last _).1 $$ H1
  ihave Hb := bytesAt_one.1 $$ Hb
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iterate 4 sl_step Hc
  sl_step Hc
  sl_step Hc with Hb
  ihave Hb := bytesAt_one.2 $$ Hb
  sl_step Hc
  sl_regs z hz
  have P := stdio_write_spec (x := z) (f := f) (os := os) (fd := fd) (u := u) (af := af)
    (dq := .own 1) (p := rwPerm) (bs := [BitVec.extractLsb' 0 8 (x 10)]) (Φ := Φ)
    (by subst hz; sl_simp <;> exact hx0) (by subst hz; sl_simp; bv_omega) (by subst hz; sl_simp; rfl)
    rfl hout (pos := pos)
  subst hz
  simp (disch := decide) only [swK, updX_same, updX_ne, BitVec.reduceAnd] at P
  ihave HL := slots_mv (b := x 2 + 18446744073709551568#64 - 96) (by bv_omega) $$ HL
  ihave Hb := bytesAt_mv (b := x 2 + 18446744073709551568#64 + 15#64) (by bv_omega) $$ Hb
  iapply P $$ Hc HL Hos HF Hb
  iintro %os' %x' %pos' %⟨hcl, hs'⟩ HL Hos HF Hb
  have hy : Clobbers x x' (1 :: 2 :: 8 :: 9 :: callerSaved) :=
    Clobbers.trans (by unfold callerSaved; clobbers) (hcl.mono fun j h => by
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega)
  have e0 : x' 0 = 0 := (hy 0 (by decide)).trans hx0
  have e2 : x' 2 = x 2 - 48 := (hcl 2 (by decide)).trans (by sl_simp; bv_omega)
  have e9 : x' 9 = x 11 := (hcl 9 (by decide)).trans (by sl_simp)
  clear P
  ihave Hb := bytesAt_mv (b := x 2 - 48 + 8 + 7) (by bv_omega) $$ Hb
  ihave H1 : word8 (x 2 - 48 + 8) $$ [H1 Hb]
  · iapply (word8_last _).2
    isplitl [H1]
    · iexact H1
    · iexists _; iexact Hb
  ihave HL := slots_mv (b := x 2 - 144) (by bv_omega) $$ HL
  ihave HF := fileAt_mv e9.symm $$ HF
  icases HF with ⟨%hfp, Hfd, Hu, Haf, Herr, Hpos, Hbuf⟩
  sl_step Hc
  sl_step Hc
  sl_cases ha
  · sl_step Hc
    sl_step Hc
    sl_regs z hz
    have P := flush_buf_spec (x := z) (f := f) (os := os') (fd := fd) (u := u) (af := af)
      (pos := pos') (Φ := Φ) (by subst hz; sl_simp <;> exact e0) (by subst hz; sl_simp; rw [e2]; bv_omega)
      (fun _ => hout.of_same hs')
    subst hz
    simp (disch := decide) only [flK, updX_same, updX_ne, BitVec.reduceAnd] at P
    ihave ⟨HL1, HL2⟩ := (slots_split (a := x 2 - 144) (b := x 2 - 96) 6 6 (by bv_omega)).1 $$ HL
    ihave HL2 := slots_mv (b := x' 2 - 48) (by rw [e2]; bv_omega) $$ HL2
    ihave HF : fileAt (x' 9) fd u af pos' $$ [Hfd Hu Haf Herr Hpos Hbuf]
    · file_close
    iapply P $$ Hc HL2 Hos HF
    iintro %os'' %x'' %⟨hcl', hs''⟩ HL2 Hos HF
    have hy' : Clobbers x x'' (1 :: 2 :: 8 :: 9 :: callerSaved) :=
      Clobbers.trans hy (Clobbers.trans (by unfold callerSaved; clobbers) (hcl'.mono fun j h => by
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega))
    have e2' : x'' 2 = x 2 - 48 := (hcl' 2 (by decide)).trans (by sl_simp; exact e2)
    have e9' : x'' 9 = x 11 := (hcl' 9 (by decide)).trans (by sl_simp; exact e9)
    clear P
    ihave HL2 := slots_mv (b := x 2 - 96) (by rw [e2]; bv_omega) $$ HL2
    ihave HL : slots (x 2 - 144) 12 $$ [HL1 HL2]
    · iapply (slots_split (a := x 2 - 144) (b := x 2 - 96) 6 6 (by bv_omega)).2
      isplitl [HL1]
      · iexact HL1
      · iexact HL2
    ihave HF := fileAt_mv (b := x 11) (by sl_simp; exact e9) $$ HF
    sl_step Hc
    iapply (fp_tail hsp hy' e2' e9' (hs'.trans hs'')) $$ Hc [H0 H1 H2 H3 H4 H5] HL Hos HF K
    isplitl [H0]; · iexact H0
    isplitl [H1]; · iexact H1
    isplitl [H2]; · iexact H2
    isplitl [H3]; · iexact H3
    isplitl [H4]; · iexact H4
    iexact H5
  ihave HF : fileAt (x 11) fd u af pos' $$ [Hfd Hu Haf Herr Hpos Hbuf]
  · ihave HF : fileAt (x' 9) fd u af pos' $$ [Hfd Hu Haf Herr Hpos Hbuf]
    · file_close
    iapply fileAt_mv e9 $$ HF
  iapply (fp_tail hsp (y := updX x' 15 _) (Clobbers.trans hy (by unfold callerSaved; clobbers)) (by sl_simp; exact e2)
    (by sl_simp; exact e9) (hs'.trans (SameFds.refl _))) $$ Hc [H0 H1 H2 H3 H4 H5] HL Hos HF K
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexact H1
  isplitl [H2]; · iexact H2
  isplitl [H3]; · iexact H3
  isplitl [H4]; · iexact H4
  iexact H5

end fputc

section fwrite
variable (x f : Nat → BitVec 64) (os : OS) (fd u af : BitVec 32) (dq : DFrac) (p : Perm)
  (bs : List Byte) (Φ : Byte → IP)

variable {x f os fd u af dq p bs Φ}

variable (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0)
include hx0 hsp

set_option maxHeartbeats 4000000 in
/-- `4000cf18`: return 0. -/
theorem fw_exit {y : Nat → BitVec 64} {os' : OS} {pos' : Nat}
    (hy : Clobbers x y (1 :: 2 :: 8 :: callerSaved)) (h2 : y 2 = x 2 - 32) (hs : SameFds os os') :
    ⊢ textCode -∗ word8 (x 2 - 32) -∗ word8 (x 2 - 32 + 8) -∗
      ptsN (x 2 - 32 + 8 + 8) (.own 1) rwPerm 8 (x 8) -∗ ptsN (x 2 - 32 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1) -∗
      slots (x 2 - 128) 12 -∗ osIs os' -∗ fileAt (x 13) fd u af pos' -∗ bytesQ (x 10) dq p bs -∗
      fwK x f os fd u af dq p bs Φ -∗ WP (AExpr.run ⟨&fwrite+0x64#64, y, f⟩) {{ Φ }} := by
  iintro #Hc H0 H1 H2 H3 HL Hos HF HS K
  sl_step Hc
  sl_step Hc
  iterate 3 sl_step Hc
  iapply K $$ %os' %_ %pos' [] [HL H0 H1 H2 H3] Hos HF HS
  · ipureintro; exact ⟨by restore_clob hy, hs⟩
  · fw_slots

set_option maxHeartbeats 4000000 in
/-- `fwrite`'s exit at `4000cef4`: check the error flag and return. -/
theorem fw_tail {y : Nat → BitVec 64} {os' : OS} {pos' : Nat}
    (hy : Clobbers x y (1 :: 2 :: 8 :: 9 :: callerSaved)) (h2 : y 2 = x 2 - 32) (h9 : y 9 = x 13)
    (hs : SameFds os os') :
    ⊢ textCode -∗ word8 (x 2 - 32) -∗ ptsN (x 2 - 32 + 8) (.own 1) rwPerm 8 (x 9) -∗
      ptsN (x 2 - 32 + 8 + 8) (.own 1) rwPerm 8 (x 8) -∗ ptsN (x 2 - 32 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1) -∗
      slots (x 2 - 128) 12 -∗ osIs os' -∗ fileAt (x 13) fd u af pos' -∗ bytesQ (x 10) dq p bs -∗
      fwK x f os fd u af dq p bs Φ -∗ WP (AExpr.run ⟨&fwrite+0x40#64, y, f⟩) {{ Φ }} := by
  iintro #Hc H0 H1 H2 H3 HL Hos HF HS K
  ihave HF := fileAt_mv h9.symm $$ HF
  icases HF with ⟨%hfp, Hfd, Hu, Haf, ⟨%we, Herr⟩, Hpos, Hbuf⟩
  sl_step Hc
  sl_step Hc
  ihave HF : fileAt (x 13) fd u af pos' $$ [Hfd Hu Haf Herr Hpos Hbuf]
  · ihave HF : fileAt (y 9) fd u af pos' $$ [Hfd Hu Haf Herr Hpos Hbuf]
    · file_close
    iapply fileAt_mv h9 $$ HF
  sl_cases he
  · sl_step Hc
    iapply (fw_exit hx0 hsp (Clobbers.restore (B := 1 :: 2 :: 8 :: callerSaved)
      (Clobbers.trans hy (by unfold callerSaved; clobbers)) rfl (by decide) (by
        intro i hi hne; simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi ⊢
        omega)) (by sl_simp; exact h2) hs) $$
      Hc H0 [H1] H2 H3 HL Hos HF HS K
    iexists _; iexact H1
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iapply K $$ %os' %_ %pos' [] [HL H0 H1 H2 H3] Hos HF HS
  · ipureintro; exact ⟨by restore_clob hy, hs⟩
  · fw_slots

set_option maxHeartbeats 8000000 in

spec_holds fwrite_spec := by
  iintro #Hc Hs Hos HF HS K
  sl_step Hc
  sl_cases h11
  · sl_step Hc
    sl_step Hc
    have hc0 : Clobbers x x [] := fun _ _ => rfl
    iapply K $$ %os %_ %pos [] Hs Hos HF HS
    ipureintro; exact ⟨by restore_clob hc0, SameFds.refl _⟩
  ihave ⟨HL, Hs⟩ := (slots_split (a := x 2 - 128) (b := x 2 - 32) 12 4 (by bv_omega)).1 $$ Hs
  ihave ⟨H0, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨H1, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w2, H2⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ Hs
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases h12
  · iapply (fw_exit hx0 hsp (by unfold callerSaved; clobbers) (by sl_simp; bv_omega) (SameFds.refl _))
      $$ Hc H0 H1 H2 H3 HL Hos HF HS K
  sl_step Hc
  sl_step Hc
  sl_cases hm
  · iapply (fw_exit hx0 hsp (by unfold callerSaved; clobbers) (by sl_simp; bv_omega) (SameFds.refl _))
      $$ Hc H0 H1 H2 H3 HL Hos HF HS K
  icases H1 with ⟨%w1, H1⟩
  iterate 3 sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have P := stdio_write_spec (x := z) (f := f) (os := os) (fd := fd) (u := u) (af := af)
    (dq := dq) (p := p) (bs := bs) (Φ := Φ)
    (by subst hz; sl_simp <;> exact hx0) (by subst hz; sl_simp; bv_omega)
    (by subst hz; sl_simp; rw [hlen, mulhu_zero (Classical.not_not.1 (by sl_simp at hm; exact hm))])
    hr hout (pos := pos)
  subst hz
  simp (disch := decide) only [swK, updX_same, updX_ne, BitVec.reduceAnd] at P
  ihave HL := slots_mv (b := x 2 + 18446744073709551584#64 - 96) (by bv_omega) $$ HL
  iapply P $$ Hc HL Hos HF HS
  iintro %os' %x' %pos' %⟨hcl, hs'⟩ HL Hos HF HS
  have hy : Clobbers x x' (1 :: 2 :: 8 :: 9 :: callerSaved) :=
    Clobbers.trans (by unfold callerSaved; clobbers) (hcl.mono fun j h => by
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega)
  have e0 : x' 0 = 0 := (hy 0 (by decide)).trans hx0
  have e2 : x' 2 = x 2 - 32 := (hcl 2 (by decide)).trans (by sl_simp; bv_omega)
  have e9 : x' 9 = x 13 := (hcl 9 (by decide)).trans (by sl_simp)
  clear P
  ihave HL := slots_mv (b := x 2 - 128) (by bv_omega) $$ HL
  ihave HF := fileAt_mv e9.symm $$ HF
  icases HF with ⟨%hfp, Hfd, Hu, Haf, Herr, Hpos, Hbuf⟩
  sl_step Hc
  sl_step Hc
  sl_cases ha
  · sl_step Hc
    sl_step Hc
    sl_regs z hz
    have P := flush_buf_spec (x := z) (f := f) (os := os') (fd := fd) (u := u) (af := af)
      (pos := pos') (Φ := Φ) (by subst hz; sl_simp <;> exact e0) (by subst hz; sl_simp; rw [e2]; bv_omega)
      (fun _ => hout.of_same hs')
    subst hz
    simp (disch := decide) only [flK, updX_same, updX_ne, BitVec.reduceAnd] at P
    ihave ⟨HL1, HL2⟩ := (slots_split (a := x 2 - 128) (b := x 2 - 80) 6 6 (by bv_omega)).1 $$ HL
    ihave HL2 := slots_mv (b := x' 2 - 48) (by rw [e2]; bv_omega) $$ HL2
    ihave HF : fileAt (x' 9) fd u af pos' $$ [Hfd Hu Haf Herr Hpos Hbuf]
    · file_close
    iapply P $$ Hc HL2 Hos HF
    iintro %os'' %x'' %⟨hcl', hs''⟩ HL2 Hos HF
    have hy' : Clobbers x x'' (1 :: 2 :: 8 :: 9 :: callerSaved) :=
      Clobbers.trans hy (Clobbers.trans (by unfold callerSaved; clobbers) (hcl'.mono fun j h => by
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega))
    have e2' : x'' 2 = x 2 - 32 := (hcl' 2 (by decide)).trans (by sl_simp; exact e2)
    have e9' : x'' 9 = x 13 := (hcl' 9 (by decide)).trans (by sl_simp; exact e9)
    clear P
    ihave HL2 := slots_mv (b := x 2 - 80) (by rw [e2]; bv_omega) $$ HL2
    ihave HL : slots (x 2 - 128) 12 $$ [HL1 HL2]
    · iapply (slots_split (a := x 2 - 128) (b := x 2 - 80) 6 6 (by bv_omega)).2
      isplitl [HL1]
      · iexact HL1
      · iexact HL2
    ihave HF := fileAt_mv (b := x 13) (by sl_simp; exact e9) $$ HF
    sl_step Hc
    iapply (fw_tail hx0 hsp hy' e2' e9' (hs'.trans hs'')) $$ Hc H0 H1 H2 H3 HL Hos HF HS K
  ihave HF : fileAt (x 13) fd u af pos' $$ [Hfd Hu Haf Herr Hpos Hbuf]
  · ihave HF : fileAt (x' 9) fd u af pos' $$ [Hfd Hu Haf Herr Hpos Hbuf]
    · file_close
    iapply fileAt_mv e9 $$ HF
  iapply (fw_tail hx0 hsp (y := updX x' 15 _) (Clobbers.trans hy (by unfold callerSaved; clobbers))
    (by sl_simp; exact e2) (by sl_simp; exact e9) hs') $$ Hc H0 H1 H2 H3 HL Hos HF HS K

end fwrite

/-! ## Reading regular files -/

omit G in
theorem OnlyFd.refl (os : OS) (fd : BitVec 32) : OnlyFd os os fd := ⟨rfl, fun _ _ => rfl⟩

omit G in
theorem OnlyFd.trans {os os' os'' : OS} {fd : BitVec 32} (h : OnlyFd os os' fd) (h' : OnlyFd os' os'' fd) :
    OnlyFd os os'' fd :=
  ⟨h'.1.trans h.1, fun j hj => (h'.2 j hj).trans (h.2 j hj)⟩

omit G in
theorem SameFds.seeked {os os' : OS} {fd : BitVec 32} (h : SameFds os os') (hf : FileFd os fd) :
    SeekedFd os os' fd := by
  obtain ⟨cs, off, hf⟩ := hf
  exact ⟨⟨h.2, fun j _ => by rw [h.1]⟩, cs, off, by rw [h.1]; exact hf⟩

omit G in
theorem SameFds.seeked' {os os' : OS} {fd : BitVec 32} (h : SameFds os os') : OnlyFd os os' fd :=
  ⟨h.2, fun j _ => by rw [h.1]⟩

omit G in
theorem SeekedFd.trans {os os' os'' : OS} {fd : BitVec 32} (h : SeekedFd os os' fd)
    (h' : SeekedFd os' os'' fd) : SeekedFd os os'' fd := ⟨h.1.trans h'.1, h'.2⟩

omit G in
theorem SeekedFd.refl {os : OS} {fd : BitVec 32} (h : FileFd os fd) : SeekedFd os os fd :=
  ⟨OnlyFd.refl _ _, h⟩

omit G in
theorem LseekRes.seeked {os os' : OS} {fd : BitVec 32} {wh : Nat} {o v : BitVec 64}
    (hf : FileFd os fd) (h : LseekRes os (fd.signExtend 64).toNat wh o v os') : SeekedFd os os' fd := by
  rcases h with ⟨_, rfl⟩ | ⟨cs, off, _, base, _, _, _, rfl⟩
  · exact SeekedFd.refl hf
  · exact ⟨⟨rfl, fun j hj => by simp [Sys.updFd, hj]⟩, cs, (base + o.toInt).toNat, by simp [Sys.updFd]⟩

section ftell
variable {x f : Nat → BitVec 64} {os : OS} {fd u af : BitVec 32} {Φ : Byte → IP}

set_option maxHeartbeats 4000000 in

spec_holds ftell_spec := by
  iintro #Hc Hs Hos He ⟨%hfp, Hfd, Hu, Haf, Herr, Hpos, Hbuf⟩ K
  ihave ⟨⟨%w0, H0⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ Hs
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iterate 7 sl_step Hc
  sl_step Hc
  sl_step Hc
  iapply (syscall_spec _ f Φ) $$ Hc
  unfold syscallRegs
  sl_simp
  obtain ⟨cs, off, hcs⟩ := hfd
  sl_ecall Hc as Hi htx
  iapply (wp_sys_lseek htx (by sl_simp) (by sl_simp; exact hcs)) $$ Hi Hos
  iintro %v %os' %hv Hos
  sl_simp at hv
  have hs : SeekedFd os os' fd := hv.seeked ⟨cs, off, hcs⟩
  sl_simp
  sl_step Hc
  sl_simp
  sl_step Hc
  sl_regs z hz
  have P := syscall_ret_spec z f (by subst hz; sl_simp <;> exact hx0) (by subst hz; sl_simp; exact hgp) Φ
  subst hz
  simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot, BitVec.reduceAnd] at P
  iapply P $$ Hc He
  iintro He %x' %⟨hcl, -⟩
  clear P
  have hy : Clobbers x x' (1 :: 2 :: 8 :: callerSaved) :=
    Clobbers.trans (by unfold callerSaved; clobbers) (hcl.mono fun j h => by
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega)
  have e0 : x' 0 = 0 := (hy 0 (by decide)).trans hx0
  have e2 : x' 2 = x 2 - 16 := (hcl 2 (by decide)).trans (by sl_simp; bv_omega)
  have e8 : x' 8 = x 10 := (hcl 8 (by decide)).trans (by sl_simp)
  sl_step Hc
  sl_cases hn
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    iapply K $$ %os' %_ [] [H0 H1] Hos He [Hfd Hu Haf Herr Hpos Hbuf]
    · ipureintro; exact ⟨by restore_clob hy, hs⟩
    · iapply slots_succ.2; isplitl [H0]; · iexists _; iexact H0
      iapply slots_succ.2; isplitl [H1]; · iexists _; iexact H1
      iempintro
    · file_close
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iapply K $$ %os' %_ [] [H0 H1] Hos He [Hfd Hu Haf Herr Hpos Hbuf]
  · ipureintro; exact ⟨by restore_clob hy, hs⟩
  · iapply slots_succ.2; isplitl [H0]; · iexists _; iexact H0
    iapply slots_succ.2; isplitl [H1]; · iexists _; iexact H1
    iempintro
  · file_close

end ftell

omit G in
theorem CloseRes.onlyFd {os os' : OS} {fd : BitVec 32} {v : BitVec 64}
    (h : CloseRes os (fd.signExtend 64).toNat v os') : OnlyFd os os' fd := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact OnlyFd.refl _ _
  · exact ⟨rfl, fun j hj => by simp [Sys.updFd, hj]⟩

section fseek
variable {x f : Nat → BitVec 64} {os : OS} {fd u af : BitVec 32} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in

spec_holds fseek_spec := by
  iintro #Hc Hs Hos He HF K
  ihave ⟨HL, Hs⟩ := (slots_split (a := x 2 - 80) (b := x 2 - 32) 6 4 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w2, H2⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ Hs
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iterate 4 sl_step Hc
  sl_regs z hz
  have P := flush_buf_spec (x := z) (f := f) (os := os) (fd := fd) (u := u) (af := af) (pos := 0)
    (Φ := Φ) (by subst hz; sl_simp <;> exact hx0) (by subst hz; sl_simp; bv_omega) (fun h => absurd rfl h)
  subst hz
  simp (disch := decide) only [flK, updX_same, updX_ne, BitVec.reduceAnd] at P
  ihave HL := slots_mv (b := x 2 + 18446744073709551584#64 - 48) (by bv_omega) $$ HL
  iapply P $$ Hc HL Hos HF
  iintro %os1 %x1 %⟨hc1, hs1⟩ HL Hos HF
  have g0 : x1 0 = 0 := (hc1 0 (by decide)).trans (by sl_simp <;> exact hx0)
  have g2 : x1 2 = x 2 - 32 := (hc1 2 (by decide)).trans (by sl_simp; bv_omega)
  have g18 : x1 18 = x 10 := (hc1 18 (by decide)).trans (by sl_simp)
  have hs1' : SeekedFd os os1 fd := hs1.seeked hfd
  clear P
  ihave HL := slots_mv (b := x 2 - 80) (by bv_omega) $$ HL
  ihave HF := fileAt_mv g18.symm $$ HF
  icases HF with ⟨%hfp, Hfd, Hu, Haf, Herr, Hpos, Hbuf⟩
  sl_step Hc
  iterate 7 sl_step Hc
  iapply (syscall_spec _ f Φ) $$ Hc
  unfold syscallRegs
  sl_simp
  obtain ⟨cs, off, hcs⟩ := hs1'.2
  sl_ecall Hc as Hi htx
  iapply (wp_sys_lseek htx (by sl_simp) (by sl_simp; exact hcs)) $$ Hi Hos
  iintro %v %os' %hv Hos
  sl_simp at hv
  have hs : SeekedFd os os' fd := hs1'.trans (hv.seeked hs1'.2)
  sl_simp
  sl_step Hc
  sl_simp
  sl_step Hc
  sl_regs z hz
  have P := syscall_ret_spec z f (by subst hz; sl_simp <;> exact g0)
    (by subst hz; sl_simp; exact (hc1 3 (by decide)).trans (by sl_simp; exact hgp)) Φ
  subst hz
  simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot, BitVec.reduceAnd] at P
  iapply P $$ Hc He
  iintro He %x' %⟨hcl, -⟩
  clear P
  have hy : Clobbers x x' (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) :=
    Clobbers.trans (Clobbers.trans (by unfold callerSaved; clobbers) (hc1.mono fun j h => by
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega))
      (Clobbers.trans (by unfold callerSaved; clobbers) (hcl.mono fun j h => by
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega))
  have e2 : x' 2 = x 2 - 32 := (hcl 2 (by decide)).trans (by sl_simp; exact g2)
  have e18 : x' 18 = x 10 := (hcl 18 (by decide)).trans (by sl_simp; exact g18)
  ihave HF : fileAt (x 10) fd u af 0 $$ [Hfd Hu Haf Herr Hpos Hbuf]
  · ihave HF : fileAt (x1 18) fd u af 0 $$ [Hfd Hu Haf Herr Hpos Hbuf]
    · file_close
    iapply fileAt_mv g18 $$ HF
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iterate 3 sl_step Hc
  iapply K $$ %os' %_ [] [HL H0 H1 H2 H3] Hos He HF
  · ipureintro; exact ⟨by restore_clob hy, hs⟩
  · iapply (slots_split (a := x 2 - 80) (b := x 2 - 32) 6 4 (by bv_omega)).2
    isplitl [HL]; · iexact HL
    iapply slots_succ.2; isplitl [H0]; · iexists _; iexact H0
    iapply slots_succ.2; isplitl [H1]; · iexists _; iexact H1
    iapply slots_succ.2; isplitl [H2]; · iexists _; iexact H2
    iapply slots_succ.2; isplitl [H3]; · iexists _; iexact H3
    iempintro

end fseek

section fclose
variable {x f : Nat → BitVec 64} {os : OS} {fd u af : BitVec 32} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in

spec_holds fclose_spec := by
  iintro #Hc Hs Hos He HF K
  ihave ⟨HL, Hs⟩ := (slots_split (a := x 2 - 64) (b := x 2 - 16) 6 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ Hs
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have P := flush_buf_spec (x := z) (f := f) (os := os) (fd := fd) (u := u) (af := af) (pos := 0)
    (Φ := Φ) (by subst hz; sl_simp <;> exact hx0) (by subst hz; sl_simp; bv_omega) (fun h => absurd rfl h)
  subst hz
  simp (disch := decide) only [flK, updX_same, updX_ne, BitVec.reduceAnd] at P
  ihave HL := slots_mv (b := x 2 + 18446744073709551600#64 - 48) (by bv_omega) $$ HL
  iapply P $$ Hc HL Hos HF
  iintro %os1 %x1 %⟨hc1, hs1⟩ HL Hos HF
  have g0 : x1 0 = 0 := (hc1 0 (by decide)).trans (by sl_simp <;> exact hx0)
  have g8 : x1 8 = x 10 := (hc1 8 (by decide)).trans (by sl_simp)
  clear P
  ihave HL := slots_mv (b := x 2 - 64) (by bv_omega) $$ HL
  ihave HF := fileAt_mv g8.symm $$ HF
  icases HF with ⟨%hfp, Hfd, Hu, Haf, ⟨%we, Herr⟩, Hpos, Hbuf⟩
  sl_step Hc
  iterate 7 sl_step Hc
  iapply (syscall_spec _ f Φ) $$ Hc
  unfold syscallRegs
  sl_simp
  sl_ecall Hc as Hi htx
  iapply (wp_sys_close htx (by sl_simp)) $$ Hi Hos
  iintro %v %os' %hv Hos
  sl_simp at hv
  have hs : OnlyFd os os' fd := (hs1.seeked' : OnlyFd os os1 fd).trans hv.onlyFd
  sl_simp
  sl_step Hc
  sl_simp
  sl_step Hc
  sl_regs z hz
  have P := syscall_ret_spec z f (by subst hz; sl_simp <;> exact g0)
    (by subst hz; sl_simp; exact (hc1 3 (by decide)).trans (by sl_simp; exact hgp)) Φ
  subst hz
  simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot, BitVec.reduceAnd] at P
  iapply P $$ Hc He
  iintro He %x' %⟨hcl, -⟩
  clear P
  have hy : Clobbers x x' (1 :: 2 :: 8 :: callerSaved) :=
    Clobbers.trans (Clobbers.trans (by unfold callerSaved; clobbers) (hc1.mono fun j h => by
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega))
      (Clobbers.trans (by unfold callerSaved; clobbers) (hcl.mono fun j h => by
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega))
  have e2 : x' 2 = x 2 - 16 := (hcl 2 (by decide)).trans (by sl_simp; exact (hc1 2 (by decide)).trans (by sl_simp; bv_omega))
  have e8 : x' 8 = x1 8 := (hcl 8 (by decide)).trans (by sl_simp)
  iterate 4 sl_step Hc
  sl_cases hb
  · sl_step Hc
    sl_cases hn
    · sl_step Hc
      sl_step Hc
      fc_ret
    sl_step Hc
    sl_step Hc
    sl_step Hc
    fc_ret
  sl_step Hc
  sl_step Hc
  sl_cases hn
  · sl_step Hc
    sl_step Hc
    fc_ret
  sl_step Hc
  sl_step Hc
  sl_step Hc
  fc_ret

end fclose

omit G in
theorem mulhu_of_lt {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) :
    BitVec.extractLsb' 64 64 (BitVec.setWidth 128 a * BitVec.setWidth 128 b) = 0 := by
  have ha := a.isLt; have hb := b.isLt
  have hp : a.toNat * b.toNat < 2 ^ 128 := Nat.lt_trans h (by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_mul, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans ha (by decide : 2^64 < 2^128)),
    Nat.mod_eq_of_lt (Nat.lt_trans hb (by decide : 2^64 < 2^128)), Nat.mod_eq_of_lt hp,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.div_eq_of_lt h, Nat.zero_mod]; rfl

theorem bytes_split3 {a : Addr} {p : Perm} (bs : List Byte) (g c : Nat) (hgc : g + c ≤ bs.length) :
    bytesAt a p bs ⊢ bytesAt a p (bs.take g) ∗ bytesAt (a + BitVec.ofNat 64 g) p ((bs.drop g).take c) ∗
      bytesAt (a + BitVec.ofNat 64 g + BitVec.ofNat 64 c) p ((bs.drop g).drop c) := by
  have e : bs = bs.take g ++ ((bs.drop g).take c ++ (bs.drop g).drop c) := by
    rw [List.take_append_drop, List.take_append_drop]
  have l1 : (bs.take g).length = g := by simp; omega
  have l2 : ((bs.drop g).take c).length = c := by simp; omega
  conv => lhs; rw [e]
  refine (bytesQ_append _ _ a).1.trans ?_
  rw [l1]
  refine sep_mono .rfl ((bytesQ_append _ _ _).1.trans ?_)
  rw [l2]

theorem bytes_join3 {a : Addr} {p : Perm} (A M B : List Byte) (g c : Nat) (hA : A.length = g)
    (hM : M.length = c) :
    bytesAt a p A ∗ bytesAt (a + BitVec.ofNat 64 g) p M ∗ bytesAt (a + BitVec.ofNat 64 g + BitVec.ofNat 64 c) p B ⊢
      bytesAt a p (A ++ (M ++ B)) := by
  subst hA hM
  refine .trans ?_ (bytesQ_append _ _ a).2
  exact sep_mono .rfl (bytesQ_append _ _ _).2

section fread
variable (x f : Nat → BitVec 64) (os : OS) (fd u af : BitVec 32) (p : Perm) (bs : List Byte)
  (Φ : Byte → IP)

/-- The registers inside `fread`'s loop. -/
def frRegs (y : Nat → BitVec 64) : Prop :=
  Clobbers x y (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: 22 :: callerSaved) ∧ y 2 = x 2 - 64 ∧
    y 9 = BitVec.ofNat 64 bs.length ∧ y 18 = x 13 ∧ y 19 = x 10 ∧ y 20 = x 11 ∧
    y 21 = 18446744073709551612#64 ∧ y 22 = 1073741824#64

/-- `fread`'s saved registers. -/
abbrev frFrame : IP :=
  iprop(ptsN (x 2 - 64) (.own 1) rwPerm 8 (x 22) ∗ ptsN (x 2 - 64 + 8) (.own 1) rwPerm 8 (x 21) ∗
    ptsN (x 2 - 64 + 8 + 8) (.own 1) rwPerm 8 (x 20) ∗
    ptsN (x 2 - 64 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 19) ∗
    ptsN (x 2 - 64 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 18) ∗
    ptsN (x 2 - 64 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 9) ∗
    ptsN (x 2 - 64 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 8) ∗
    ptsN (x 2 - 64 + 8 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1))

/-- `fread`'s loop at `4000cfa0`, having read `g < bs.length` bytes. -/
abbrev frLoop : IP :=
  iprop(frK x f os fd u af p bs Φ -∗ ∀ y os' bs' g, ⌜frRegs x bs y ∧ SeekedFd os os' fd ∧
      y 8 = BitVec.ofNat 64 g ∧ g < bs.length ∧ bs'.length = bs.length⌝ -∗
    frFrame x -∗ osIs os' -∗ errno -∗ fileAt (x 13) fd u af 0 -∗ bytesAt (x 10) p bs' -∗
    WP (AExpr.run ⟨&fread+0x60#64, y, f⟩) {{ Φ }})

variable {x f os fd u af p bs Φ}

theorem frRegs.trans {y z : Nat → BitVec 64} (h : frRegs x bs y) (hc : Clobbers y z (1 :: 8 :: callerSaved)) :
    frRegs x bs z := by
  obtain ⟨hy, h2, h9, h18, h19, h20, h21, h22⟩ := h
  refine ⟨fun j hj => (hc j fun h => hj ?_).trans (hy j hj), (hc 2 (by decide)).trans h2,
    (hc 9 (by decide)).trans h9, (hc 18 (by decide)).trans h18, (hc 19 (by decide)).trans h19,
    (hc 20 (by decide)).trans h20, (hc 21 (by decide)).trans h21, (hc 22 (by decide)).trans h22⟩
  simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢
  omega

variable (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hgp : x 3 = gpAddr) (hpw : p.w = true)
  (hlen : bs.length = (x 11).toNat * (x 12).toNat) (hov : (x 11).toNat * (x 12).toNat < 2 ^ 64)
include hx0 hsp hgp hpw hlen hov

set_option maxHeartbeats 4000000 in
/-- `4000cfe0`: restore the saved registers and return `s1`. -/
theorem fr_exit :
    ⊢ textCode -∗ frK x f os fd u af p bs Φ -∗ ∀ y os' bs', ⌜Clobbers x y
        (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: 22 :: callerSaved) ∧ y 2 = x 2 - 64 ∧
        SeekedFd os os' fd ∧ bs'.length = bs.length⌝ -∗
      frFrame x -∗ osIs os' -∗ errno -∗ fileAt (x 13) fd u af 0 -∗ bytesAt (x 10) p bs' -∗
      WP (AExpr.run ⟨&fread+0xa0#64, y, f⟩) {{ Φ }} := by
  iintro #Hc K %y %os' %bs' %⟨hy, h2, hs, hbl⟩ ⟨H0, H1, H2, H3, H4, H5, H6, H7⟩ Hos He HF HB
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iapply K $$ %os' %_ %bs' [] [H0 H1 H2 H3 H4 H5 H6 H7] Hos He HF HB
  · ipureintro; exact ⟨by restore_clob hy, hs, hbl⟩
  · fr_slots

set_option maxHeartbeats 8000000 in
/-- `4000cfc0`: one `read` of `c` bytes at offset `g`. -/
theorem fr_read :
    ⊢ textCode -∗ frLoop x f os fd u af p bs Φ -∗ frK x f os fd u af p bs Φ -∗
      ∀ y os' bs' g c, ⌜frRegs x bs y ∧ SeekedFd os os' fd ∧ y 8 = BitVec.ofNat 64 g ∧ g < bs.length ∧
        bs'.length = bs.length ∧ y 10 = 63#64 ∧ y 12 = x 10 + BitVec.ofNat 64 g ∧
        y 13 = BitVec.ofNat 64 c ∧ 0 < c ∧ c ≤ 1073741824 ∧ g + c ≤ bs.length⌝ -∗
      frFrame x -∗ osIs os' -∗ errno -∗ fileAt (x 13) fd u af 0 -∗ bytesAt (x 10) p bs' -∗
      WP (AExpr.run ⟨&fread+0x80#64, y, f⟩) {{ Φ }} := by
  iintro #Hc IH K %y %os' %bs' %g %c %⟨hr, hs, h8, hg, hbl, h10, h12, h13, hc0, hc1, hgc⟩
    HFr Hos He HF HB
  have ⟨hy, h2, h9, h18, h19, h20, h21, h22⟩ := hr
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy 3 (by decide)).trans hgp
  have hc' : (y 13).toNat = c := by rw [h13]; simp; omega
  ihave HF := fileAt_mv h18.symm $$ HF
  icases HF with ⟨%hfp, Hfd, Hu, Haf, Herr, Hpos, Hbuf⟩
  sl_step Hc
  sl_step Hc
  iapply (syscall_spec _ f Φ) $$ Hc
  unfold syscallRegs
  sl_simp
  ihave ⟨HB0, HB1, HB2⟩ := bytes_split3 bs' g c (by omega) $$ HB
  obtain ⟨cs, off, hcs⟩ := hs.2
  sl_ecall Hc as Hi htx
  iapply (wp_sys_read (a := x 10 + BitVec.ofNat 64 g) htx (by sl_simp; exact h12) (by sl_simp; exact h10)
    (by sl_simp; exact hcs) (by simp) (by simp) (by sl_simp; simp; omega) hpw) $$ Hi Hos HB1
  iintro %v %data %os'' %hv Hos HB1
  sl_simp at hv
  have hdl : data.length ≤ c := by
    rcases hv.file hs.2 with ⟨_, h, _⟩ | ⟨h, _, _⟩
    · simp [h]
    · omega
  ihave HB := bytes_join3 (a := x 10) (p := p) (bs'.take g) (data ++ ((bs'.drop g).take c).drop data.length)
    ((bs'.drop g).drop c) g c (by simp; omega) (by simp; omega) $$ [HB0 HB1 HB2]
  · isplitl [HB0]; · iexact HB0
    isplitl [HB1]; · iexact HB1
    iexact HB2
  have hbl' : (bs'.take g ++ ((data ++ ((bs'.drop g).take c).drop data.length) ++ (bs'.drop g).drop c)).length =
      bs.length := by simp; omega
  sl_simp
  sl_step Hc
  sl_simp
  sl_step Hc
  rcases hv.file hs.2 with ⟨herr, -, rfl⟩ | ⟨-, rfl, hs'⟩
  · sl_cases h4
    · sl_step Hc
      sl_cases hl
      · fr_close
        iapply IH $$ K %_ %_ %_ %g [] HFr Hos He HF HB
        ipureintro
        exact ⟨hr.trans (by unfold callerSaved; clobbers), hs, by sl_simp; exact h8, hg, hbl'⟩
      · exfalso; apply hl; sl_simp; rw [h8, h9]; bv_omega
    sl_step Hc
    sl_cases hn
    · ihave He := errno_open $$ He
      icases He with ⟨%w, He⟩
      icases Herr with ⟨%we, Herr⟩
      sl_step Hc
      sl_step Hc with He
      ihave He := errno_intro $$ He
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      fr_close
      iapply (fr_exit hx0 hsp hgp hpw hlen hov) $$ Hc K %_ %_ %_ [] HFr Hos He HF HB
      ipureintro
      exact ⟨Clobbers.trans hy (by unfold callerSaved; clobbers), by sl_simp; exact h2, hs, hbl'⟩
    · exfalso; apply hn
      have hf := (sysFailed_iff v).2 herr
      unfold sysFailed at hf
      sl_simp
      generalize v = V at hf
      bv_decide
  sl_cases h4
  · exfalso; sl_simp at h4; rw [h21] at h4
    have := congrArg BitVec.toNat h4; simp at this; omega
  sl_step Hc
  sl_cases hn
  · exfalso; sl_simp at hn
    have hK : BitVec.ofNat 64 data.length ≤ 1073741824#64 := by
      rw [BitVec.le_def]; simp; omega
    generalize BitVec.ofNat 64 data.length = K at hK hn
    bv_decide
  sl_step Hc
  fr_close
  sl_cases hz
  · sl_step Hc
    iapply (fr_exit hx0 hsp hgp hpw hlen hov) $$ Hc K %_ %os'' %_ [] HFr Hos He HF HB
    ipureintro
    exact ⟨Clobbers.trans hy (by unfold callerSaved; clobbers), by sl_simp; exact h2, hs.trans hs', hbl'⟩
  sl_step Hc
  sl_step Hc
  sl_cases hl
  · iapply IH $$ K %_ %os'' %_ %(g + data.length) [] HFr Hos He HF HB
    ipureintro
    refine ⟨hr.trans (by unfold callerSaved; clobbers), hs.trans hs', by sl_simp; rw [h8]; bv_omega, ?_, hbl'⟩
    sl_simp at hl; rw [h8, h9] at hl; bv_omega
  sl_step Hc
  iapply (fr_exit hx0 hsp hgp hpw hlen hov) $$ Hc K %_ %os'' %_ [] HFr Hos He HF HB
  ipureintro
  exact ⟨Clobbers.trans hy (by unfold callerSaved; clobbers), by sl_simp; exact h2, hs.trans hs', hbl'⟩

set_option maxHeartbeats 4000000 in
/-- The read loop at `4000cfa0`. -/
theorem fr_loop : ⊢ textCode -∗ frLoop x f os fd u af p bs Φ := by
  iintro #Hc
  iloeb as IH
  iintro K %y %os' %bs' %g %⟨hr, hs, h8, hg, hbl⟩ HFr Hos He HF HB
  have hy0 : y 0 = 0 := (hr.1 0 (by decide)).trans hx0
  have ⟨_, h2, h9, h18, h19, h20, h21, h22⟩ := hr
  have hbs : bs.length < 2 ^ 64 := by omega
  iterate 7 sl_step Hc
  sl_cases hb
  · iapply (fr_read hx0 hsp hgp hpw hlen hov) $$ Hc IH K %_ %os' %bs' %g %(bs.length - g) [] HFr Hos He HF HB
    ipureintro
    refine ⟨hr.trans (by unfold callerSaved; clobbers), hs, by sl_simp; exact h8, hg, hbl, by sl_simp,
      by sl_simp; rw [h19, h8], ?_, by omega, ?_, by omega⟩
    · sl_simp; rw [h9, h8]; bv_omega
    · sl_simp at hb; rw [h9, h8, h22] at hb; bv_omega
  sl_step Hc
  iapply (fr_read hx0 hsp hgp hpw hlen hov) $$ Hc IH K %_ %os' %bs' %g %1073741824 [] HFr Hos He HF HB
  ipureintro
  refine ⟨hr.trans (by unfold callerSaved; clobbers), hs, by sl_simp; exact h8, hg, hbl, by sl_simp,
    by sl_simp; rw [h19, h8], by sl_simp, by omega, by omega, ?_⟩
  sl_simp at hb; rw [h9, h8, h22] at hb; bv_omega

set_option maxHeartbeats 8000000 in

spec_holds fread_spec := by
  iintro #Hc Hs Hos He HF HB K
  ihave ⟨⟨%w0, H0⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w2, H2⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w4, H4⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w5, H5⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w6, H6⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w7, H7⟩, -⟩ := slots_succ.1 $$ Hs
  have hc0 : Clobbers x x [] := fun _ _ => rfl
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases h11
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    iapply K $$ %os %_ %bs [] [H0 H1 H2 H3 H4 H5 H6 H7] Hos He HF HB
    · ipureintro; exact ⟨by restore_clob hc0, SeekedFd.refl hfd, rfl⟩
    · fr_slots
  sl_step Hc
  sl_cases h12
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    iapply K $$ %os %_ %bs [] [H0 H1 H2 H3 H4 H5 H6 H7] Hos He HF HB
    · ipureintro; exact ⟨by restore_clob hc0, SeekedFd.refl hfd, rfl⟩
    · fr_slots
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iterate 4 sl_step Hc
  sl_cases hm
  rotate_left
  · exfalso; apply hm; sl_simp; exact mulhu_of_lt hov
  have hpos : 0 < bs.length := by
    rw [hlen]
    have a : (x 11).toNat ≠ 0 := fun h => h11 (by sl_simp; exact BitVec.eq_of_toNat_eq h)
    have b : (x 12).toNat ≠ 0 := fun h => h12 (by sl_simp; exact BitVec.eq_of_toNat_eq h)
    exact Nat.mul_pos (Nat.pos_of_ne_zero a) (Nat.pos_of_ne_zero b)
  have hmul : x 12 * x 11 = BitVec.ofNat 64 bs.length := by
    rw [hlen]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm (x 12).toNat]
  sl_step Hc
  sl_step Hc
  sl_cases hz
  · exfalso; sl_simp at hz; rw [hmul] at hz
    have := congrArg BitVec.toNat hz; simp at this; omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iterate 3 sl_step Hc
  iapply (fr_loop hx0 hsp hgp hpw hlen hov) $$ Hc K %_ %os %bs %0 [] [H0 H1 H2 H3 H4 H5 H6 H7] Hos He HF HB
  · ipureintro
    refine ⟨⟨by unfold callerSaved; clobbers, by sl_simp; bv_omega, by sl_simp; exact hmul, by sl_simp,
      by sl_simp, by sl_simp, by sl_simp, by sl_simp⟩, SeekedFd.refl hfd, by sl_simp; rfl, hpos, rfl⟩
  · isplitl [H0]; · iexact H0
    isplitl [H1]; · iexact H1
    isplitl [H2]; · iexact H2
    isplitl [H3]; · iexact H3
    isplitl [H4]; · iexact H4
    isplitl [H5]; · iexact H5
    isplitl [H6]; · iexact H6
    iexact H7

end fread

omit G in
theorem sext_ofNat_fd {fd : Nat} (h : fd < 2 ^ 31) :
    (((BitVec.ofNat 64 fd).extractLsb' 0 32).signExtend 64).toNat = fd := by
  have hb : BitVec.ofNat 64 fd < 0x80000000#64 := by bv_omega
  have : ((BitVec.ofNat 64 fd).extractLsb' 0 32).signExtend 64 = BitVec.ofNat 64 fd := by
    generalize BitVec.ofNat 64 fd = V at hb; bv_decide
  rw [this]; simp; omega

section fopen
variable (x f : Nat → BitVec 64) (os : OS) (fd0 af0 : BitVec 32) (pos0 : Nat)
  (dqp dqm : DFrac) (pp pm : Perm) (sp sm : List Byte) (Φ : Byte → IP)

/-- `fopen`'s frame with `s1`/`s3` not yet saved. -/
abbrev foFr : IP :=
  iprop((∃ w : BitVec (8 * 8), ptsN (x 2 - 48) (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec (8 * 8), ptsN (x 2 - 48 + 8) (.own 1) rwPerm 8 w) ∗
    ptsN (x 2 - 48 + 8 + 8) (.own 1) rwPerm 8 (x 18) ∗
    (∃ w : BitVec (8 * 8), ptsN (x 2 - 48 + 8 + 8 + 8) (.own 1) rwPerm 8 w) ∗
    ptsN (x 2 - 48 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 8) ∗
    ptsN (x 2 - 48 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1))

/-- `fopen`'s full frame. -/
abbrev foLp : IP :=
  iprop((∃ w : BitVec (8 * 8), ptsN (x 2 - 48) (.own 1) rwPerm 8 w) ∗
    ptsN (x 2 - 48 + 8) (.own 1) rwPerm 8 (x 19) ∗
    ptsN (x 2 - 48 + 8 + 8) (.own 1) rwPerm 8 (x 18) ∗
    ptsN (x 2 - 48 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 9) ∗
    ptsN (x 2 - 48 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 8) ∗
    ptsN (x 2 - 48 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1))

/-- The `openat` retry loop at `4000d0b0`. -/
abbrev foLoop : IP :=
  iprop(foK x f os fd0 af0 pos0 dqp dqm pp pm sp sm Φ -∗ ∀ y,
    ⌜Clobbers x y (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: callerSaved) ∧ y 2 = x 2 - 48 ∧ y 9 = 3#64 ∧
      y 18 = x 10 ∧ y 19 = 18446744073709551612#64⌝ -∗
    foLp x -∗ osIs os -∗ errno -∗ cstrQ (x 10) dqp pp sp -∗ cstrQ (x 11) dqm pm sm -∗
    fileAt fopenSlot fd0 0 af0 pos0 -∗ WP (AExpr.run ⟨&fopen+0x7c#64, y, f⟩) {{ Φ }})

variable {x f os fd0 af0 pos0 dqp dqm pp pm sp sm Φ}

theorem foLp_fr : foLp x ⊢ foFr x := by
  iintro ⟨H0, H1, H2, H3, H4, H5⟩
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexists _; iexact H1
  isplitl [H2]; · iexact H2
  isplitl [H3]; · iexists _; iexact H3
  isplitl [H4]; · iexact H4
  iexact H5

variable (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hgp : x 3 = gpAddr) (hpp : pp.r = true)
  (hpm : pm.r = true)
include hx0 hsp hgp hpp hpm

set_option maxHeartbeats 4000000 in
/-- `4000d114`: `fopen`'s epilogue. -/
theorem fo_ret :
    ⊢ textCode -∗ foK x f os fd0 af0 pos0 dqp dqm pp pm sp sm Φ -∗ ∀ y os',
      ⌜Clobbers x y (1 :: 2 :: 8 :: 18 :: callerSaved) ∧ y 2 = x 2 - 48⌝ -∗
      foFr x -∗ osIs os' -∗ errno -∗ cstrQ (x 10) dqp pp sp -∗ cstrQ (x 11) dqm pm sm -∗
      foRes os fd0 af0 pos0 (y 10) os' -∗ WP (AExpr.run ⟨&fopen+0xe0#64, y, f⟩) {{ Φ }} := by
  iintro #Hc K %y %os' %⟨hy, h2⟩ ⟨⟨%w0, H0⟩, ⟨%w1, H1⟩, H2, ⟨%w3, H3⟩, H4, H5⟩ Hos He HP HM HR
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  rw [show y 10 = z 10 by subst hz; sl_simp]
  iapply K $$ %os' %z [] [H0 H1 H2 H3 H4 H5] Hos He HP HM HR
  · ipureintro; subst hz; restore_clob hy
  · simp only [slots]
    isplitl [H0]; · iexists _; iexact H0
    isplitl [H1]; · iexists _; iexact H1
    isplitl [H2]; · iexists _; iexact H2
    isplitl [H3]; · iexists _; iexact H3
    isplitl [H4]; · iexists _; iexact H4
    isplitl [H5]; · iexists _; iexact H5
    iempintro

set_option maxHeartbeats 8000000 in
/-- The `openat` retry loop at `4000d0b0`. -/
theorem fo_loop : ⊢ textCode -∗ foLoop x f os fd0 af0 pos0 dqp dqm pp pm sp sm Φ := by
  iintro #Hc
  iloeb as IH
  iintro K %y %⟨hy, h2, h9, h18, h19⟩ ⟨H0, H1, H2, H3, H4, H5⟩ Hos He HP HM HF
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy 3 (by decide)).trans hgp
  iterate 8 sl_step Hc
  iapply (syscall_spec _ f Φ) $$ Hc
  unfold syscallRegs
  sl_simp
  sl_ecall Hc as Hi htx
  iapply (wp_sys_openat (a := x 10) htx (by sl_simp; exact h18) (by sl_simp) (by sl_simp; rfl)
    (by sl_simp; rfl) hpp) $$ Hi Hos HP
  iintro %v %os' %hv Hos HP
  sl_simp
  sl_step Hc
  sl_simp
  sl_step Hc
  sl_step Hc
  rcases hv with ⟨herr, rfl⟩ | ⟨cs, fd, hfs, hfd, hlt, rfl, rfl⟩
  · sl_cases hb
    · iapply IH $$ K %_ [] [H0 H1 H2 H3 H4 H5] Hos He HP HM HF
      · ipureintro
        exact ⟨hy.trans (by unfold callerSaved; clobbers), by sl_simp; exact h2, by sl_simp; exact h9,
          by sl_simp; exact h18, by sl_simp; exact h19⟩
      · isplitl [H0]; · iexact H0
        isplitl [H1]; · iexact H1
        isplitl [H2]; · iexact H2
        isplitl [H3]; · iexact H3
        isplitl [H4]; · iexact H4
        iexact H5
    sl_step Hc
    sl_regs z hz
    have P := syscall_ret_spec z f (by subst hz; sl_simp <;> exact hy0) (by subst hz; sl_simp; exact hy3) Φ
    subst hz
    simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot, BitVec.reduceAnd] at P
    iapply P $$ Hc He
    iintro He %x' %⟨hcl, hrv⟩
    clear P
    have hrv' : x' 10 = -1 := by
      rw [hrv]; sl_simp; simp [sysRetVal, (sysFailed_iff v).2 herr]
    have hx'0 : x' 0 = 0 := (hcl 0 (by decide)).trans (by sl_simp <;> exact hy0)
    sl_step Hc
    have hx'2 : x' 2 = x 2 - 48 := (hcl 2 (by decide)).trans (by sl_simp; exact h2)
    sl_cases hn
    · sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      have hy' : Clobbers x x' (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: callerSaved) :=
        Clobbers.trans (Clobbers.trans hy (by unfold callerSaved; clobbers)) (hcl.mono fun j h => by
          simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega)
      iapply (fo_ret hx0 hsp hgp hpp hpm) $$ Hc K %_ %_ [] [H0 H1 H2 H3 H4 H5] Hos He HP HM [HF]
      · ipureintro
        refine ⟨by restore_clob hy', ?_⟩
        sl_simp; exact hx'2
      · iapply foLp_fr
        isplitl [H0]; · iexact H0
        isplitl [H1]; · iexact H1
        isplitl [H2]; · iexact H2
        isplitl [H3]; · iexact H3
        isplitl [H4]; · iexact H4
        iexact H5
      · ileft; isplitr
        · ipureintro; exact ⟨by sl_simp, rfl⟩
        iexact HF
    · exfalso; apply hn; rw [hrv']; decide
  have hb31 : BitVec.ofNat 64 fd < 0x80000000#64 := by bv_omega
  sl_cases hb
  · exfalso; sl_simp at hb; rw [h19] at hb
    generalize BitVec.ofNat 64 fd = V at hb hb31; bv_decide
  sl_step Hc
  sl_regs z hz
  have P := syscall_ret_spec z f (by subst hz; sl_simp <;> exact hy0) (by subst hz; sl_simp; exact hy3) Φ
  subst hz
  simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot, BitVec.reduceAnd] at P
  iapply P $$ Hc He
  iintro He %x' %⟨hcl, hrv⟩
  clear P
  have hnf : ¬ sysFailed (BitVec.ofNat 64 fd) := by
    unfold sysFailed; generalize BitVec.ofNat 64 fd = V at hb31; bv_decide
  have hrv' : x' 10 = BitVec.ofNat 64 fd := by
    rw [hrv]; sl_simp; simp [sysRetVal, hnf]
  have hx'0 : x' 0 = 0 := (hcl 0 (by decide)).trans (by sl_simp <;> exact hy0)
  have hx'2 : x' 2 = x 2 - 48 := (hcl 2 (by decide)).trans (by sl_simp; exact h2)
  have hx'8 : x' 8 = BitVec.ofNat 64 fd := (hcl 8 (by decide)).trans (by sl_simp)
  have hx'9 : x' 9 = 3#64 := (hcl 9 (by decide)).trans (by sl_simp; exact h9)
  sl_step Hc
  sl_cases hn
  · exfalso; rw [hrv'] at hn; generalize BitVec.ofNat 64 fd = V at hn hb31; bv_decide
  icases HF with ⟨%hfp, Hfd, Hu, Haf, ⟨%we, Herr⟩, Hpos, Hbuf⟩
  ihave Herr := ptsN_mv (b := fopenSlot + 8 + 4) (by decide) $$ Herr
  ihave H8 := ptsN_4_4 af0 we $$ [Haf Herr]
  · isplitl [Haf]; · iexact Haf
    iexact Herr
  iterate 5 sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hfd
  sl_step Hc with Hu
  sl_step Hc with H8
  sl_step Hc with Hpos
  ihave ⟨Haf, Herr⟩ := (ptsN_8_split _).1 $$ H8
  ihave Haf := ptsN_val (n := 4) (w' := 0) (by decide) $$ Haf
  ihave Herr := ptsN_mv (b := fopenSlot + 12) (by decide) $$ Herr
  have hy' : Clobbers x x' (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: callerSaved) :=
    Clobbers.trans (Clobbers.trans hy (by unfold callerSaved; clobbers)) (hcl.mono fun j h => by
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega)
  have hfp' : fopenSlot.toNat % 8 = 0 ∧ fopenSlot.toNat + 4120 < 2 ^ 64 ∧ 0 ≤ 4096 := by decide
  iapply (fo_ret hx0 hsp hgp hpp hpm) $$ Hc K %_ %_ [] [H0 H1 H2 H3 H4 H5] Hos He HP HM
    [Hfd Hu Haf Herr Hpos Hbuf]
  · ipureintro
    refine ⟨by restore_clob hy', ?_⟩
    sl_simp; exact hx'2
  · iapply foLp_fr
    isplitl [H0]; · iexact H0
    isplitl [H1]; · iexact H1
    isplitl [H2]; · iexact H2
    isplitl [H3]; · iexact H3
    isplitl [H4]; · iexact H4
    iexact H5
  · iright
    iexists (BitVec.ofNat 64 fd).extractLsb' 0 32
    isplitr
    · ipureintro
      refine ⟨by sl_simp; rw [hx'9]; decide, ⟨⟨rfl, fun j hj => ?_⟩, cs, 0, ?_⟩, ?_⟩ <;> rw [sext_ofNat_fd hlt] at *
      · simp [Sys.updFd, hj]
      · simp [Sys.updFd]
      · exact hfd
    isplitr
    · ipureintro; exact hfp'
    isplitl [Hfd]; · rw [← hx'8]; iexact Hfd
    isplitl [Hu]; · iexact Hu
    isplitl [Haf]; · iexact Haf
    isplitl [Herr]; · iexists _; iexact Herr
    isplitl [Hpos]; · iexact Hpos
    iexact Hbuf

set_option maxHeartbeats 4000000 in
/-- `4000d060`: `files[3]` is free, so take it. -/
theorem fo_scan :
    ⊢ textCode -∗ foK x f os fd0 af0 pos0 dqp dqm pp pm sp sm Φ -∗ ∀ y,
      ⌜Clobbers x y (1 :: 2 :: 8 :: 18 :: callerSaved) ∧ y 2 = x 2 - 48 ∧ y 18 = x 10⌝ -∗
      foFr x -∗ osIs os -∗ errno -∗ cstrQ (x 10) dqp pp sp -∗ cstrQ (x 11) dqm pm sm -∗
      fileAt fopenSlot fd0 0 af0 pos0 -∗ WP (AExpr.run ⟨&fopen+0x2c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc K %y %⟨hy, h2, h18⟩ ⟨H0, ⟨%w1, H1⟩, H2, ⟨%w3, H3⟩, H4, H5⟩ Hos He HP HM HF
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have e9 : y 9 = x 9 := hy 9 (by decide)
  have e19 : y 19 = x 19 := hy 19 (by decide)
  icases HF with ⟨%hfp, Hfd, Hu, Haf, Herr, Hpos, Hbuf⟩
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iterate 4 sl_step Hc
  sl_step Hc with Hu
  sl_step Hc
  sl_step Hc
  sl_cases hb
  · sl_step Hc
    ihave HF : fileAt fopenSlot fd0 0 af0 pos0 $$ [Hfd Hu Haf Herr Hpos Hbuf]
    · file_close
    ihave H1 := ptsN_val e19 $$ H1
    ihave H3 := ptsN_val e9 $$ H3
    iapply (fo_loop hx0 hsp hgp hpp hpm) $$ Hc K %_ [] [H0 H1 H2 H3 H4 H5] Hos He HP HM HF
    · ipureintro
      refine ⟨(hy.mono fun j h => by
          simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega).trans
        (by unfold callerSaved; clobbers), by sl_simp; exact h2, by sl_simp, by sl_simp; exact h18, by sl_simp⟩
    · isplitl [H0]; · iexact H0
      isplitl [H1]; · iexact H1
      isplitl [H2]; · iexact H2
      isplitl [H3]; · iexact H3
      isplitl [H4]; · iexact H4
      iexact H5
  · exfalso; apply hb; decide

set_option maxHeartbeats 8000000 in

spec_holds fopen_spec := by
  iintro #Hc #Hr #Hrb Hs Hos He HP HM HF K
  ihave ⟨H0, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨H1, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w2, H2⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨H3, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w4, H4⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w5, H5⟩, -⟩ := slots_succ.1 $$ Hs
  sl_step Hc
  sl_step Hc
  iterate 2 sl_step Hc
  sl_step Hc
  iterate 3 sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have P := strcmp_spec z f dqm .discard pm p1 hpm hp1 sm r1 (by subst hz; sl_simp <;> exact hx0) Φ
  subst hz
  simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot, BitVec.reduceAnd] at P
  iapply P $$ Hc HM Hr
  iintro HM - %x1 %hc1
  clear P
  have hy1 : Clobbers x x1 (1 :: 2 :: 8 :: 18 :: callerSaved) :=
    Clobbers.trans (by unfold callerSaved; clobbers) (hc1.mono fun j h => by
      simp only [cmpRegs, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega)
  have g0 : x1 0 = 0 := hy1 0 (by decide) |>.trans hx0
  have g2 : x1 2 = x 2 - 48 := (hc1 2 (by decide)).trans (by sl_simp <;> bv_omega)
  have g8 : x1 8 = x 11 := (hc1 8 (by decide)).trans (by sl_simp)
  have g18 : x1 18 = x 10 := (hc1 18 (by decide)).trans (by sl_simp)
  sl_step Hc
  sl_cases hb
  · iterate 4 sl_step Hc
    ihave HM := cstrQ_mv g8.symm $$ HM
    sl_regs z hz
    have P := strcmp_spec z f dqm .discard pm p2 hpm hp2 sm r2 (by subst hz; sl_simp <;> exact g0) Φ
    subst hz
    simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot, BitVec.reduceAnd] at P
    iapply P $$ Hc HM Hrb
    iintro HM - %x2 %hc2
    clear P
    ihave HM := cstrQ_mv g8 $$ HM
    have hy2 : Clobbers x x2 (1 :: 2 :: 8 :: 18 :: callerSaved) :=
      hy1.trans (Clobbers.trans (by unfold callerSaved; clobbers) (hc2.mono fun j h => by
        simp only [cmpRegs, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega))
    have g2' : x2 2 = x 2 - 48 := (hc2 2 (by decide)).trans (by sl_simp; exact g2)
    have g18' : x2 18 = x 10 := (hc2 18 (by decide)).trans (by sl_simp; exact g18)
    have g0' : x2 0 = 0 := hy2 0 (by decide) |>.trans hx0
    have g3' : x2 3 = gpAddr := hy2 3 (by decide) |>.trans hgp
    sl_step Hc
    sl_cases hb2
    · iapply (fo_scan hx0 hsp hgp hpp hpm) $$ Hc K %_ [] [H0 H1 H2 H3 H4 H5] Hos He HP HM HF
      · ipureintro; exact ⟨hy2, g2', g18'⟩
      · isplitl [H0]; · iexact H0
        isplitl [H1]; · iexact H1
        isplitl [H2]; · iexact H2
        isplitl [H3]; · iexact H3
        isplitl [H4]; · iexact H4
        iexact H5
    ihave He := errno_open $$ He
    icases He with ⟨%w, He⟩
    sl_step Hc
    sl_step Hc with He
    ihave He := errno_intro $$ He
    sl_step Hc
    sl_step Hc
    iapply (fo_ret hx0 hsp hgp hpp hpm) $$ Hc K %_ %_ [] [H0 H1 H2 H3 H4 H5] Hos He HP HM [HF]
    · ipureintro
      exact ⟨hy2.trans (by unfold callerSaved; clobbers), by sl_simp; exact g2'⟩
    · isplitl [H0]; · iexact H0
      isplitl [H1]; · iexact H1
      isplitl [H2]; · iexact H2
      isplitl [H3]; · iexact H3
      isplitl [H4]; · iexact H4
      iexact H5
    · ileft; isplitr
      · ipureintro; exact ⟨by sl_simp, rfl⟩
      iexact HF
  iapply (fo_scan hx0 hsp hgp hpp hpm) $$ Hc K %_ [] [H0 H1 H2 H3 H4 H5] Hos He HP HM HF
  · ipureintro; exact ⟨hy1, g2, g18⟩
  · isplitl [H0]; · iexact H0
    isplitl [H1]; · iexact H1
    isplitl [H2]; · iexact H2
    isplitl [H3]; · iexact H3
    isplitl [H4]; · iexact H4
    iexact H5

end fopen

end SafeJIT.Sep
