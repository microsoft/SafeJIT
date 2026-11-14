import SafeJIT.Holds
import SafeJIT.Sep.Intf.Strtol

/-! The interface of `SafeJIT.Sep.Stdio`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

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
    | (exfalso; omega)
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
variable {x f os fd u af pos Φ}

variable (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0)
include hx0 hsp

/-- `flush_buf(f)` (`4000c9ec`): write out the pending bytes (giving up on an error), `pos = 0`. -/
spec_theorem flush_buf_spec (hout : pos ≠ 0 → OutFd os fd) :
    ⊢ textCode -∗ slots (x 2 - 48) 6 -∗ osIs os -∗ fileAt (x 10) fd u af pos -∗
      flK x f os fd u af Φ -∗ WP (AExpr.run ⟨&flush_buf#64, x, f⟩) {{ Φ }}

end flush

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
variable {x f os fd u af dq p bs Φ}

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
/-- `__stdio_write(f, p, n)` (`4000ca94`): append `p[0..n)` to `f`'s buffer, flushing it when full. -/
spec_theorem stdio_write_spec (hout : OutFd os fd) {pos : Nat} :
    ⊢ textCode -∗ slots (x 2 - 96) 12 -∗ osIs os -∗ fileAt (x 10) fd u af pos -∗
      bytesQ (x 11) dq p bs -∗ swK x f os fd u af dq p bs Φ -∗
      WP (AExpr.run ⟨&__stdio_write#64, x, f⟩) {{ Φ }}

end write

section fflush
variable {x f : Nat → BitVec 64} {os : OS} {fd u af : BitVec 32} {pos : Nat} {Φ : Byte → IP}

/-- `fflush(f)` (`4000cb34`) for `f ≠ NULL`: write out the pending bytes. -/
spec_theorem fflush_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hf : x 10 ≠ 0)
    (hout : pos ≠ 0 → OutFd os fd) :
    ⊢ textCode -∗ slots (x 2 - 64) 8 -∗ osIs os -∗ fileAt (x 10) fd u af pos -∗
      (∀ os' x', ⌜Clobbers x x' callerSaved ∧ SameFds os os'⌝ -∗ slots (x 2 - 64) 8 -∗ osIs os' -∗
        fileAt (x 10) fd u af 0 -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&fflush#64, x, f⟩) {{ Φ }}

/-- libc's `stdout` and `stderr` pointers and the two output streams they point to. -/
abbrev stdStreams (os : OS) : IP :=
  iprop(∃ (po pe : Addr) (fo uo ao fe ue ae : BitVec 32) (qo qe : Nat),
    ptsN &stdout#64 (.own 1) rwPerm 8 po ∗ ptsN &stderr#64 (.own 1) rwPerm 8 pe ∗
    fileAt po fo uo ao qo ∗ fileAt pe fe ue ae qe ∗ ⌜OutFd os fo ∧ OutFd os fe ∧ po ≠ 0 ∧ pe ≠ 0⌝)
/-- `exit(status)` (`4000e000`): flush `stdout` and `stderr` and terminate with `status`. -/
spec_theorem libc_exit_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hgp : x 3 = gpAddr) :
    ⊢ textCode -∗ slots (x 2 - 80) 10 -∗ osIs os -∗ stdStreams os -∗ Φ ((x 10).setWidth 8) -∗
      WP (AExpr.run ⟨&exit#64, x, f⟩) {{ Φ }}

end fflush

/-- An 8-byte cell is seven bytes followed by one more. -/
theorem word8_last (a : Addr) : word8 a ⊣⊢
    (∃ bs : List Byte, ⌜bs.length = 7⌝ ∗ bytesAt a rwPerm bs) ∗ ∃ b, bytesAt (a + 7) rwPerm [b] := by
  constructor
  · iintro ⟨%w, H⟩
    rw [ptsN_eq_bytes]
    ihave ⟨H1, H2⟩ := (bytesQ_split (bytesOf 8 w) 7 a).1 $$ H
    have hl : ((bytesOf 8 w).drop 7).length = 1 := by simp
    obtain ⟨b, hb⟩ : ∃ b, (bytesOf 8 w).drop 7 = [b] := by
      match h : (bytesOf 8 w).drop 7, hl with
      | [b], _ => exact ⟨b, rfl⟩
    rw [hb]
    isplitl [H1]
    · iexists ((bytesOf 8 w).take 7); isplitr
      · ipureintro; simp
      · iexact H1
    · iexists b
      ihave H2 := bytesAt_mv (b := a + 7) (by simp only [bytesOf_length]; rfl) $$ H2
      iexact H2
  · iintro ⟨⟨%bs, %hl, H1⟩, ⟨%b, H2⟩⟩
    obtain ⟨w, h⟩ := bytesOf_surj (n := 8) (bs := bs ++ [b]) (by simp [hl])
    iexists w
    rw [ptsN_eq_bytes 8 a w, h]
    iapply (bytesQ_append _ _ a).2
    isplitl [H1]
    · iexact H1
    · ihave H2 := bytesAt_mv (b := a + BitVec.ofNat 64 bs.length) (by rw [hl]; rfl) $$ H2
      iexact H2
theorem bytesAt_one {a : Addr} {p : Perm} {b : Byte} : bytesAt a p [b] ⊣⊢ a ↦ₘ ⟨p, b⟩ := sep_emp
section fputc
variable (x f : Nat → BitVec 64) (os : OS) (fd u af : BitVec 32) (Φ : Byte → IP)

/-- The continuation of `fputc` (and `fwrite`) on the stream `fp`, using `k` stack slots. -/
abbrev ioK (k : Nat) (fp : Addr) : IP :=
  iprop(∀ os' x' pos', ⌜Clobbers x x' callerSaved ∧ SameFds os os'⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * k)) k -∗ osIs os' -∗ fileAt fp fd u af pos' -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
variable {x f os fd u af Φ}

set_option hygiene false in
/-- Reassemble `fputc`'s `slots (x 2 - 144) 18` from `HL` and `H0` … `H5`. -/
macro "fp_slots" : tactic => `(tactic| (
  iapply (slots_split (a := x 2 - 144) (b := x 2 - 48) 12 6 (by bv_omega)).2
  isplitl [HL]; · iexact HL
  iapply slots_succ.2; isplitl [H0]; · iexact H0
  iapply slots_succ.2; isplitl [H1]; · iexact H1
  iapply slots_succ.2; isplitl [H2]; · iexact H2
  iapply slots_succ.2; isplitl [H3]; · iexists _; iexact H3
  iapply slots_succ.2; isplitl [H4]; · iexists _; iexact H4
  iapply slots_succ.2; isplitl [H5]; · iexists _; iexact H5
  iempintro))
/-- `fputc(c, f)` (`4000cc80`): append the byte `c` to `f`, flushing if needed. -/
spec_theorem fputc_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hout : OutFd os fd) {pos : Nat} :
    ⊢ textCode -∗ slots (x 2 - 144) 18 -∗ osIs os -∗ fileAt (x 11) fd u af pos -∗
      ioK x f os fd u af Φ 18 (x 11) -∗ WP (AExpr.run ⟨&fputc#64, x, f⟩) {{ Φ }}

end fputc

omit G in
/-- Restoring register `j` to its original value takes it off the clobber list. -/
theorem Clobbers.restore {x y : Nat → BitVec 64} {A B : List Nat} {j : Nat} {v : BitVec 64}
    (hy : Clobbers x y A) (hv : v = x j) (hj : j ≠ 0) (hA : ∀ i ∈ A, i ≠ j → i ∈ B) :
    Clobbers x (updX y j v) B := by
  intro i hi
  simp only [updX]
  split
  · next h => obtain ⟨rfl, -⟩ := h; exact hv
  · next h => exact hy i fun hm => hi (hA i hm fun e => h ⟨e, hj⟩)
section fwrite
variable (x f : Nat → BitVec 64) (os : OS) (fd u af : BitVec 32) (dq : DFrac) (p : Perm)
  (bs : List Byte) (Φ : Byte → IP)

/-- The continuation of `fwrite(p, size, n, f)`. -/
abbrev fwK : IP :=
  iprop(∀ os' x' pos', ⌜Clobbers x x' callerSaved ∧ SameFds os os'⌝ -∗ slots (x 2 - 128) 16 -∗
    osIs os' -∗ fileAt (x 13) fd u af pos' -∗ bytesQ (x 10) dq p bs -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
variable {x f os fd u af dq p bs Φ}

set_option hygiene false in
/-- Reassemble `fwrite`'s `slots (x 2 - 128) 16` from `HL` and `H0` … `H3`. -/
macro "fw_slots" : tactic => `(tactic| (
  iapply (slots_split (a := x 2 - 128) (b := x 2 - 32) 12 4 (by bv_omega)).2
  isplitl [HL]; · iexact HL
  iapply slots_succ.2; isplitl [H0]; · iexact H0
  iapply slots_succ.2; isplitl [H1]; · first | iexact H1 | (iexists _; iexact H1)
  iapply slots_succ.2; isplitl [H2]; · iexists _; iexact H2
  iapply slots_succ.2; isplitl [H3]; · iexists _; iexact H3
  iempintro))
variable (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0)
include hx0 hsp

/-- `fwrite(p, size, n, f)` (`4000ceb4`): append the `size * n` bytes at `p` to `f`. -/
spec_theorem fwrite_spec (hout : OutFd os fd) (hlen : bs.length = (x 11).toNat * (x 12).toNat)
    (hr : p.r = true) {pos : Nat} :
    ⊢ textCode -∗ slots (x 2 - 128) 16 -∗ osIs os -∗ fileAt (x 13) fd u af pos -∗
      bytesQ (x 10) dq p bs -∗ fwK x f os fd u af dq p bs Φ -∗
      WP (AExpr.run ⟨&fwrite#64, x, f⟩) {{ Φ }}

end fwrite

/-! ## Reading regular files -/

/-- `fd` (as loaded by `lw`) is a regular file of `os`. -/
def FileFd (os : OS) (fd : BitVec 32) : Prop :=
  ∃ cs off, os.fds (fd.signExtend 64).toNat = some (.file cs off)
/-- `os'` only differs from `os` in the state of descriptor `fd`. -/
def OnlyFd (os os' : OS) (fd : BitVec 32) : Prop :=
  os'.fs = os.fs ∧ ∀ j, j ≠ (fd.signExtend 64).toNat → os'.fds j = os.fds j
/-- `os'` only differs from `os` in the offset of the regular file `fd`. -/
def SeekedFd (os os' : OS) (fd : BitVec 32) : Prop := OnlyFd os os' fd ∧ FileFd os' fd
omit G in
theorem FileFd.not_out {os : OS} {fd : BitVec 32} (h : FileFd os fd) {s : Nat} :
    os.fds (fd.signExtend 64).toNat ≠ some (.out s) := by
  obtain ⟨cs, off, h⟩ := h; rw [h]; simp
section ftell
variable {x f : Nat → BitVec 64} {os : OS} {fd u af : BitVec 32} {Φ : Byte → IP}

/-- `ftell(f)` (`4000d238`) on a regular-file stream with nothing pending. -/
spec_theorem ftell_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hgp : x 3 = gpAddr)
    (hfd : FileFd os fd) :
    ⊢ textCode -∗ slots (x 2 - 16) 2 -∗ osIs os -∗ errno -∗ fileAt (x 10) fd u af 0 -∗
      (∀ os' x', ⌜Clobbers x x' callerSaved ∧ SeekedFd os os' fd⌝ -∗ slots (x 2 - 16) 2 -∗
        osIs os' -∗ errno -∗ fileAt (x 10) fd u af 0 -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&ftell#64, x, f⟩) {{ Φ }}

end ftell

section fseek
variable {x f : Nat → BitVec 64} {os : OS} {fd u af : BitVec 32} {Φ : Byte → IP}

/-- `fseek(f, off, whence)` (`4000d1d0`) on a regular-file stream with nothing pending. -/
spec_theorem fseek_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hgp : x 3 = gpAddr)
    (hfd : FileFd os fd) :
    ⊢ textCode -∗ slots (x 2 - 80) 10 -∗ osIs os -∗ errno -∗ fileAt (x 10) fd u af 0 -∗
      (∀ os' x', ⌜Clobbers x x' callerSaved ∧ SeekedFd os os' fd⌝ -∗ slots (x 2 - 80) 10 -∗
        osIs os' -∗ errno -∗ fileAt (x 10) fd u af 0 -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&fseek#64, x, f⟩) {{ Φ }}

end fseek

section fclose
variable {x f : Nat → BitVec 64} {os : OS} {fd u af : BitVec 32} {Φ : Byte → IP}

set_option hygiene false in
/-- `fclose`'s epilogue at `4000d1b8`, handing the stream back to `K`. -/
macro "fc_ret" : tactic => `(tactic| (
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iapply K $$ %os' %_ [] [HL H0 H1] Hos He [Hfd Hu Haf Herr Hpos Hbuf]
  · ipureintro; exact ⟨by restore_clob hy, hs⟩
  · iapply slots_split (a := x 2 - 64) (b := x 2 - 16) 6 2 (by bv_omega) |>.2
    isplitl [HL]; · iexact HL
    iapply slots_succ.2; isplitl [H0]; · iexists _; iexact H0
    iapply slots_succ.2; isplitl [H1]; · iexists _; iexact H1
    iempintro
  · iexists _
    ihave HF : fileAt (x1 8) fd _ af 0 $$ [Hfd Hu Haf Herr Hpos Hbuf]
    · file_close
    iapply fileAt_mv g8 $$ HF))
/-- `fclose(f)` (`4000d15c`) on a stream with nothing pending: close its descriptor. -/
spec_theorem fclose_spec (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hgp : x 3 = gpAddr) :
    ⊢ textCode -∗ slots (x 2 - 64) 8 -∗ osIs os -∗ errno -∗ fileAt (x 10) fd u af 0 -∗
      (∀ os' x', ⌜Clobbers x x' callerSaved ∧ OnlyFd os os' fd⌝ -∗ slots (x 2 - 64) 8 -∗
        osIs os' -∗ errno -∗ (∃ u', fileAt (x 10) fd u' af 0) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&fclose#64, x, f⟩) {{ Φ }}

end fclose

omit G in
/-- A `read` on the regular file `fd`: an error, or `data.length ≤ len` bytes with only `fd`'s
offset changed. -/
theorem ReadRes.file {os os' : OS} {fd : BitVec 32} {len : Nat} {v : BitVec 64} {data : List Byte}
    (hf : FileFd os fd) (h : ReadRes os (fd.signExtend 64).toNat len v data os') :
    (Sys.isErr v ∧ data = [] ∧ os' = os) ∨
      (data.length ≤ len ∧ v = BitVec.ofNat 64 data.length ∧ SeekedFd os os' fd) := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨hin, -⟩ | ⟨cs, off, hcs, k, hk, hk2, -, rfl, rfl, rfl⟩
  · exact .inl ⟨h1, h2, h3⟩
  · obtain ⟨cs, off, h⟩ := hf; rw [h] at hin; cases hin
  · refine .inr ⟨by simp; omega, by simp; congr 1; omega,
      ⟨rfl, fun j hj => by simp [Sys.updFd, hj]⟩, cs, off + k, by simp [Sys.updFd]⟩
section fread
variable (x f : Nat → BitVec 64) (os : OS) (fd u af : BitVec 32) (p : Perm) (bs : List Byte)
  (Φ : Byte → IP)

/-- The continuation of `fread(p, size, n, f)`. -/
abbrev frK : IP :=
  iprop(∀ os' x' bs', ⌜Clobbers x x' callerSaved ∧ SeekedFd os os' fd ∧ bs'.length = bs.length⌝ -∗
    slots (x 2 - 64) 8 -∗ osIs os' -∗ errno -∗ fileAt (x 13) fd u af 0 -∗ bytesAt (x 10) p bs' -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
variable {x f os fd u af p bs Φ}

set_option hygiene false in
/-- Reassemble `slots (x 2 - 64) 8` from `H0` … `H7`. -/
macro "fr_slots" : tactic => `(tactic| (
  iapply slots_succ.2; isplitl [H0]; · first | iexact H0 | (iexists _; iexact H0)
  iapply slots_succ.2; isplitl [H1]; · first | iexact H1 | (iexists _; iexact H1)
  iapply slots_succ.2; isplitl [H2]; · first | iexact H2 | (iexists _; iexact H2)
  iapply slots_succ.2; isplitl [H3]; · first | iexact H3 | (iexists _; iexact H3)
  iapply slots_succ.2; isplitl [H4]; · first | iexact H4 | (iexists _; iexact H4)
  iapply slots_succ.2; isplitl [H5]; · first | iexact H5 | (iexists _; iexact H5)
  iapply slots_succ.2; isplitl [H6]; · first | iexact H6 | (iexists _; iexact H6)
  iapply slots_succ.2; isplitl [H7]; · first | iexact H7 | (iexists _; iexact H7)
  iempintro))
variable (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hgp : x 3 = gpAddr) (hpw : p.w = true)
  (hlen : bs.length = (x 11).toNat * (x 12).toNat) (hov : (x 11).toNat * (x 12).toNat < 2 ^ 64)
include hx0 hsp hgp hpw hlen hov

set_option hygiene false in
/-- `fileAt (x 13)` from its pieces at `y 18`. -/
macro "fr_close" : tactic => `(tactic| (
  ihave HF : fileAt (x 13) fd u af 0 $$ [Hfd Hu Haf Herr Hpos Hbuf]
  · ihave HF : fileAt (y 18) fd u af 0 $$ [Hfd Hu Haf Herr Hpos Hbuf]
    · file_close
    iapply fileAt_mv h18 $$ HF))
/-- `fread(p, size, n, f)` (`4000cf40`) into the `size * n` bytes at `p` (no overflow), from a
regular-file stream with nothing pending. -/
spec_theorem fread_spec (hfd : FileFd os fd) :
    ⊢ textCode -∗ slots (x 2 - 64) 8 -∗ osIs os -∗ errno -∗ fileAt (x 13) fd u af 0 -∗
      bytesAt (x 10) p bs -∗ frK x f os fd u af p bs Φ -∗
      WP (AExpr.run ⟨&fread#64, x, f⟩) {{ Φ }}

end fread

/-- An 8-byte word is two 4-byte words. -/
theorem ptsN_8_split {a : Addr} {dq : DFrac} {p : Perm} (w : BitVec 64) :
    ptsN a dq p 8 w ⊣⊢ ptsN a dq p 4 (w.extractLsb' 0 32) ∗ ptsN (a + 4) dq p 4 (w.extractLsb' 32 32) := by
  rw [ptsN_eq_bytes, ptsN_eq_bytes, ptsN_eq_bytes]
  have : bytesOf 8 w = bytesOf 4 (w.extractLsb' 0 32) ++ bytesOf 4 (w.extractLsb' 32 32) := by
    simp only [bytesOf, Nat.reduceMul, List.cons_append, List.nil_append, List.cons.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> bv_decide
  rw [this]
  exact (bytesQ_append _ _ _).trans (by simp only [bytesOf_length]; exact .rfl)
/-- Two adjacent 4-byte words are one 8-byte word. -/
theorem ptsN_4_4 {a : Addr} {dq : DFrac} {p : Perm} (w1 w2 : BitVec 32) :
    ptsN a dq p 4 w1 ∗ ptsN (a + 4) dq p 4 w2 ⊢ ptsN a dq p 8 (w2 ++ w1) := by
  refine .trans ?_ (ptsN_8_split (w2 ++ w1)).2
  rw [show (w2 ++ w1).extractLsb' 0 32 = w1 by bv_decide,
    show (w2 ++ w1).extractLsb' 32 32 = w2 by bv_decide]
theorem cstrQ_mv {a b : Addr} {dq : DFrac} {p : Perm} {s : List Byte} (h : a = b) :
    cstrQ a dq p s ⊢ cstrQ b dq p s := by subst h; exact .rfl
/-- `files[3]`, the stream `fopen` hands out first. -/
abbrev fopenSlot : Addr := &files+0x3048#64
/-- `fd` was free in `os` and is now a regular file of `os'`; nothing else changed. -/
def OpenedFd (os os' : OS) (fd : BitVec 32) : Prop :=
  SeekedFd os os' fd ∧ os.fds (fd.signExtend 64).toNat = none
section fopen
variable (x f : Nat → BitVec 64) (os : OS) (fd0 af0 : BitVec 32) (pos0 : Nat)
  (dqp dqm : DFrac) (pp pm : Perm) (sp sm : List Byte) (Φ : Byte → IP)

/-- `fopen`'s result `v`: `NULL` with the slot untouched, or the opened slot. -/
abbrev foRes (v : BitVec 64) (os' : OS) : IP :=
  iprop((⌜v = 0 ∧ os' = os⌝ ∗ fileAt fopenSlot fd0 0 af0 pos0) ∨
    (∃ fd, ⌜v = fopenSlot ∧ OpenedFd os os' fd⌝ ∗ fileAt fopenSlot fd 1 0 0))
/-- The continuation of `fopen(path, mode)`. -/
abbrev foK : IP :=
  iprop(∀ os' x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 48) 6 -∗ osIs os' -∗ errno -∗
    cstrQ (x 10) dqp pp sp -∗ cstrQ (x 11) dqm pm sm -∗ foRes os fd0 af0 pos0 (x' 10) os' -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
variable {x f os fd0 af0 pos0 dqp dqm pp pm sp sm Φ}

variable (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hgp : x 3 = gpAddr) (hpp : pp.r = true)
  (hpm : pm.r = true)
include hx0 hsp hgp hpp hpm

/-- `fopen(path, mode)` (`4000d034`), handing out `files[3]`.  The literals `"r"` and `"rb"` it
compares `mode` against are read-only data. -/
spec_theorem fopen_spec {p1 p2 : Perm} {r1 r2 : List Byte} (hp1 : p1.r = true) (hp2 : p2.r = true) :
    ⊢ textCode -∗ cstrQ &"r"#64 .discard p1 r1 -∗ cstrQ &"rb"#64 .discard p2 r2 -∗
      slots (x 2 - 48) 6 -∗ osIs os -∗ errno -∗ cstrQ (x 10) dqp pp sp -∗ cstrQ (x 11) dqm pm sm -∗
      fileAt fopenSlot fd0 0 af0 pos0 -∗ foK x f os fd0 af0 pos0 dqp dqm pp pm sp sm Φ -∗
      WP (AExpr.run ⟨&fopen#64, x, f⟩) {{ Φ }}

end fopen

end SafeJIT.Sep
