import SafeJITX86.Jit.XJcFix
import SafeJITX86.Jit.Intf.XJcDbg
import SafeJITX86.Sep.Intf.Free
import SafeJITX86.Sep.Intf.Memcpy
import SafeJIT.Sep.Model.Alloc
import SafeJIT.Sep.Model.Fmt

/-! # The end of `jit_compile` (`0x40fece` / `0x40ed26` → return)

`mmap` the code, copy it in, make it executable, build the `JitCode` (with a copy of
`pc_map`), or return `NULL` on failure; then free the compiler's buffers and return. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- `0x40ed26` … `0x40ed8c`: the failure path, the frees and the return. -/
def xjcOutCode : List Byte := [0x80, 0x3d, 0x4f, 0x34, 0x01, 0x00, 0x00, 0x0f, 0x85, 0x05, 0x06, 0x00, 0x00, 0x45, 0x31, 0xe4,
   0x48, 0x89, 0xef, 0xe8, 0xf2, 0xb2, 0xff, 0xff, 0x48, 0x8b, 0x7c, 0x24, 0x10, 0xe8, 0xe8, 0xb2,
   0xff, 0xff, 0x4c, 0x89, 0xff, 0xe8, 0xe0, 0xb2, 0xff, 0xff, 0x48, 0x8b, 0xbc, 0x24, 0xa0, 0x01,
   0x00, 0x00, 0xe8, 0xd3, 0xb2, 0xff, 0xff, 0x48, 0x8b, 0xbc, 0x24, 0xa8, 0x01, 0x00, 0x00, 0xe8,
   0xc6, 0xb2, 0xff, 0xff, 0x48, 0x8b, 0xbc, 0x24, 0xb0, 0x01, 0x00, 0x00, 0xe8, 0xb9, 0xb2, 0xff,
   0xff, 0x48, 0x81, 0xc4, 0xc8, 0x01, 0x00, 0x00, 0x4c, 0x89, 0xe0, 0x5b, 0x5d, 0x41, 0x5c, 0x41,
   0x5d, 0x41, 0x5e, 0x41, 0x5f, 0xc3]

/-- `0x40fece` … `0x40ffbb`: `mmap`, `memcpy`, `mprotect`, the `JitCode`. -/
def xjcMapCode : List Byte := [0x0f, 0xb6, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x84, 0xc0, 0x0f, 0x85, 0x48, 0xee, 0xff, 0xff,
   0x4c, 0x63, 0x64, 0x24, 0x70, 0x45, 0x31, 0xc9, 0x41, 0xb8, 0xff, 0xff, 0xff, 0xff, 0x31, 0xff,
   0xb9, 0x22, 0x00, 0x00, 0x00, 0xba, 0x03, 0x00, 0x00, 0x00, 0x4d, 0x8d, 0xac, 0x24, 0xff, 0x0f,
   0x00, 0x00, 0x44, 0x89, 0x64, 0x24, 0x3c, 0x49, 0x81, 0xe5, 0x00, 0xf0, 0xff, 0xff, 0x4c, 0x89,
   0xee, 0xe8, 0xcc, 0xb7, 0xff, 0xff, 0x48, 0x89, 0xc3, 0x48, 0x83, 0xf8, 0xff, 0x0f, 0x84, 0x05,
   0xee, 0xff, 0xff, 0x48, 0x8b, 0x74, 0x24, 0x10, 0x4c, 0x89, 0xe2, 0x48, 0x89, 0xc7, 0xe8, 0x8f,
   0xad, 0xff, 0xff, 0xba, 0x05, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xee, 0x48, 0x89, 0xdf, 0xe8, 0x4f,
   0xb8, 0xff, 0xff, 0x85, 0xc0, 0x0f, 0x85, 0x3f, 0x0b, 0x00, 0x00, 0xbf, 0x20, 0x00, 0x00, 0x00,
   0x89, 0x04, 0x24, 0xe8, 0x0a, 0x62, 0xff, 0xff, 0x49, 0x63, 0x7e, 0x28, 0x48, 0x89, 0x18, 0x49,
   0x89, 0xc4, 0x4c, 0x89, 0x68, 0x08, 0x8b, 0x44, 0x24, 0x3c, 0x48, 0xc1, 0xe7, 0x02, 0x41, 0x89,
   0x44, 0x24, 0x18, 0xe8, 0xea, 0x61, 0xff, 0xff, 0x41, 0x8b, 0x4e, 0x28, 0x31, 0xd2, 0x44, 0x8b,
   0x14, 0x24, 0x49, 0x89, 0x44, 0x24, 0x10, 0x85, 0xc9, 0x7e, 0x18, 0x0f, 0x1f, 0x80, 0x00, 0x00,
   0x00, 0x00, 0x8b, 0x4c, 0x95, 0x00, 0x89, 0x0c, 0x90, 0x48, 0x83, 0xc2, 0x01, 0x41, 0x39, 0x56,
   0x28, 0x7f, 0xef, 0x80, 0x3d, 0xd4, 0x21, 0x01, 0x00, 0x00, 0x0f, 0x85, 0x36, 0x01, 0x00, 0x00,
   0x80, 0x3d, 0xc8, 0x21, 0x01, 0x00, 0x00, 0x0f, 0x84, 0x7b, 0xed, 0xff, 0xff]

/-- `0x410a88` … `0x410a98`: `munmap` when `mprotect` failed. -/
def xjcUnmapCode : List Byte := [0x4c, 0x89, 0xee, 0x48, 0x89, 0xdf, 0xe8, 0xbd, 0xac, 0xff, 0xff, 0xe9, 0x8e, 0xe2, 0xff, 0xff]

variable [G : EngineGS]

theorem xjn_out_code : textCode ⊢ codeAt 0x40ed26#64 xjcOutCode := textCode_code (by decide +kernel)
theorem xjn_map_code : textCode ⊢ codeAt 0x40fece#64 xjcMapCode := textCode_code (by decide +kernel)
theorem xjn_unmap_code : textCode ⊢ codeAt 0x410a88#64 xjcUnmapCode := textCode_code (by decide +kernel)

theorem xjn_pa {a : Addr} {n : Nat} {w : BitVec (8 * n)} : ptsN a (.own 1) rwPerm n w ⊢ anyBytes a n := by
  rw [ptsN_eq_bytes]; exact anyBytes_of (bytesOf_length _ _)

theorem xjn_aa {a b : Addr} (n m : Nat) (hb : b = a + BitVec.ofNat 64 n) :
    ⊢ anyBytes a n -∗ anyBytes b m -∗ anyBytes a (n + m) := by
  unfold anyBytes
  iintro ⟨%bs, %h1, H1⟩ ⟨%cs, %h2, H2⟩
  iexists bs ++ cs
  isplitr; · ipureintro; simp [h1, h2]
  iapply (bytesQ_append bs cs a).2
  iframe H1; rw [h1, ← hb]; iexact H2

theorem xjn_as {a : Addr} {k : Nat} : anyBytes a (8 * k) ⊢ slots a k := by
  unfold anyBytes
  iintro ⟨%bs, %hbs, H⟩
  iapply bytes_slots k a bs hbs $$ H

/-- The `struct J`'s 352 bytes are 44 slots again. -/
theorem xjn_J {j : Addr} :
    ⊢ anyBytes j 8 -∗ anyBytes (j + 8#64) 8 -∗ anyBytes (j + 16#64) 4 -∗ anyBytes (j + 20#64) 4 -∗
      anyBytes (j + 24#64) 8 -∗ anyBytes (j + 32#64) 8 -∗ anyBytes (j + 40#64) 4 -∗
      anyBytes (j + 44#64) 4 -∗ anyBytes (j + 48#64) 4 -∗ anyBytes (j + 52#64) 4 -∗
      anyBytes (j + 56#64) 256 -∗ anyBytes (j + 312#64) 4 -∗ anyBytes (j + 316#64) 4 -∗
      anyBytes (j + 320#64) 8 -∗ anyBytes (j + 328#64) 8 -∗ anyBytes (j + 336#64) 8 -∗
      anyBytes (j + 344#64) 1 -∗ anyBytes (j + 345#64) 7 -∗ slots j 44 := by
  iintro H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  ihave H := xjn_aa 8 8 rfl $$ H0 H1
  ihave H := xjn_aa 16 4 rfl $$ H H2
  ihave H := xjn_aa 20 4 rfl $$ H H3
  ihave H := xjn_aa 24 8 rfl $$ H H4
  ihave H := xjn_aa 32 8 rfl $$ H H5
  ihave H := xjn_aa 40 4 rfl $$ H H6
  ihave H := xjn_aa 44 4 rfl $$ H H7
  ihave H := xjn_aa 48 4 rfl $$ H H8
  ihave H := xjn_aa 52 4 rfl $$ H H9
  ihave H := xjn_aa 56 256 rfl $$ H H10
  ihave H := xjn_aa 312 4 rfl $$ H H11
  ihave H := xjn_aa 316 4 rfl $$ H H12
  ihave H := xjn_aa 320 8 rfl $$ H H13
  ihave H := xjn_aa 328 8 rfl $$ H H14
  ihave H := xjn_aa 336 8 rfl $$ H H15
  ihave H := xjn_aa 344 1 rfl $$ H H16
  ihave H := xjn_aa 345 7 rfl $$ H H17
  iapply xjn_as (k := 44) $$ H

/-- `jit_compile`'s whole frame. -/
theorem xjn_frame {S : Addr} :
    ⊢ slots (S - 2056#64) 257 -∗ slots S 12 -∗ slots (S + 0x60#64) 44 -∗ slots (S + 0x1c0#64) 1 -∗
      slots (S + 0x1c8#64) 6 -∗ slots (S - 2056#64) 320 := by
  iintro H0 H1 H2 H3 H4
  ihave H := slots_cat 257 12 (by bv_omega) $$ H0 H1
  ihave H := slots_cat 269 44 (by bv_omega) $$ H H2
  ihave H := slots_cat 313 1 (by bv_omega) $$ H H3
  iapply slots_cat 314 6 (by bv_omega) $$ H H4

theorem xjn_ps {a : Addr} {w : BitVec (8 * 8)} : ptsN a (.own 1) rwPerm 8 w ⊢ slots a 1 :=
  xjn_pa.trans (xjn_as (k := 1))

theorem xjn_s12 {S b : Addr} :
    ⊢ slots S 1 -∗ slots (S + 8#64) 1 -∗ ptsN (S + 0x10#64) (.own 1) rwPerm 8 b -∗ slots (S + 0x18#64) 9 -∗
      slots S 12 := by
  iintro H0 H1 H2 H3
  ihave H2 := xjn_ps $$ H2
  ihave H := slots_cat 1 1 (by bv_omega) $$ H0 H1
  ihave H := slots_cat 2 1 (by bv_omega) $$ H H2
  iapply slots_cat 3 9 (by bv_omega) $$ H H3

theorem xjn_sv {S : Addr} {w3 w5 w12 w13 w14 w15 : BitVec (8 * 8)} :
    ⊢ ptsN (S + 0x1c8#64) (.own 1) rwPerm 8 w3 -∗ ptsN (S + 0x1d0#64) (.own 1) rwPerm 8 w5 -∗
      ptsN (S + 0x1d8#64) (.own 1) rwPerm 8 w12 -∗ ptsN (S + 0x1e0#64) (.own 1) rwPerm 8 w13 -∗
      ptsN (S + 0x1e8#64) (.own 1) rwPerm 8 w14 -∗ ptsN (S + 0x1f0#64) (.own 1) rwPerm 8 w15 -∗
      slots (S + 0x1c8#64) 6 := by
  iintro H0 H1 H2 H3 H4 H5
  ihave H0 := xjn_ps $$ H0
  ihave H1 := xjn_ps $$ H1
  ihave H2 := xjn_ps $$ H2
  ihave H3 := xjn_ps $$ H3
  ihave H4 := xjn_ps $$ H4
  ihave H5 := xjn_ps $$ H5
  ihave H := slots_cat 1 1 (by bv_omega) $$ H0 H1
  ihave H := slots_cat 2 1 (by bv_omega) $$ H H2
  ihave H := slots_cat 3 1 (by bv_omega) $$ H H3
  ihave H := slots_cat 4 1 (by bv_omega) $$ H H4
  iapply slots_cat 5 1 (by bv_omega) $$ H H5

theorem xjn_Jc {j : Addr} {w0 w8 w24 w32 w320 w328 w336 : BitVec (8 * 8)}
    {w16 w20 w40 w44 w48 w52 w312 w316 : BitVec (8 * 4)} {w344 : BitVec (8 * 1)} {vs : List (BitVec 32)}
    (hvs : vs.length = 64) :
    ⊢ ptsN j (.own 1) rwPerm 8 w0 -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 w8 -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 w16 -∗ ptsN (j + 20#64) (.own 1) rwPerm 4 w20 -∗
      ptsN (j + 24#64) (.own 1) rwPerm 8 w24 -∗ ptsN (j + 32#64) (.own 1) rwPerm 8 w32 -∗
      ptsN (j + 40#64) (.own 1) rwPerm 4 w40 -∗ ptsN (j + 44#64) (.own 1) rwPerm 4 w44 -∗
      ptsN (j + 48#64) (.own 1) rwPerm 4 w48 -∗ ptsN (j + 52#64) (.own 1) rwPerm 4 w52 -∗
      bytesAt (j + 56#64) rwPerm (xjI32 vs) -∗ ptsN (j + 312#64) (.own 1) rwPerm 4 w312 -∗
      ptsN (j + 316#64) (.own 1) rwPerm 4 w316 -∗ ptsN (j + 320#64) (.own 1) rwPerm 8 w320 -∗
      ptsN (j + 328#64) (.own 1) rwPerm 8 w328 -∗ ptsN (j + 336#64) (.own 1) rwPerm 8 w336 -∗
      ptsN (j + 344#64) (.own 1) rwPerm 1 w344 -∗ anyBytes (j + 345#64) 7 -∗ slots j 44 := by
  iintro H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  ihave H0 := xjn_pa $$ H0
  ihave H1 := xjn_pa $$ H1
  ihave H2 := xjn_pa $$ H2
  ihave H3 := xjn_pa $$ H3
  ihave H4 := xjn_pa $$ H4
  ihave H5 := xjn_pa $$ H5
  ihave H6 := xjn_pa $$ H6
  ihave H7 := xjn_pa $$ H7
  ihave H8 := xjn_pa $$ H8
  ihave H9 := xjn_pa $$ H9
  ihave H10 := anyBytes_of (n := 256) (by rw [xjf_I32_length, hvs]) $$ H10
  ihave H11 := xjn_pa $$ H11
  ihave H12 := xjn_pa $$ H12
  ihave H13 := xjn_pa $$ H13
  ihave H14 := xjn_pa $$ H14
  ihave H15 := xjn_pa $$ H15
  ihave H16 := xjn_pa $$ H16
  iapply xjn_J $$ H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17

/-- Entry `i` of an array of `int`s, to be overwritten. -/
theorem xjn_ints_set {p : Addr} {ws : List (BitVec 32)} (i : Nat) (h : i < ws.length) :
    bytesAt p rwPerm (xjI32 ws) ⊢ bytesAt (p + BitVec.ofNat 64 (4 * i)) rwPerm (bytesOf 4 ws[i]) ∗
      (∀ w : BitVec 32, bytesAt (p + BitVec.ofNat 64 (4 * i)) rwPerm (bytesOf 4 w) -∗
        bytesAt p rwPerm (xjI32 (ws.set i w))) := by
  have hA : (xjI32 (ws.take i)).length = 4 * i := by rw [xjf_I32_length]; simp; omega
  rw [xjf_I32_split ws i h]
  iintro H
  ihave ⟨HA, HC⟩ := (bytesQ_append _ _ p).1 $$ H
  ihave ⟨HA, HB⟩ := (bytesQ_append _ _ p).1 $$ HA
  rw [hA]
  iframe HB
  iintro %w HB
  have hs : i < (ws.set i w).length := by simp; exact h
  rw [xjf_I32_split (ws.set i w) i hs, List.take_set_of_le (le_refl _), List.drop_set_of_lt (by omega),
    List.getElem_set_self]
  iapply (bytesQ_append _ _ p).2
  have e1 : ∀ x y : BitVec 32, (xjI32 (List.take i ws) ++ bytesOf 4 x).length =
      (xjI32 (List.take i ws) ++ bytesOf 4 y).length := by intro x y; simp
  rw [e1 w ws[i]]
  iframe HC
  iapply (bytesQ_append _ _ p).2
  rw [hA]
  iframe

omit G in
theorem xjn_shl2 (a : Addr) (k : Nat) (hk : k < 2 ^ 60) :
    a + BitVec.ofNat 64 k <<< 2#2 + 0#64 = a + BitVec.ofNat 64 (4 * k) := by
  have : BitVec.ofNat 64 k <<< 2#2 = BitVec.ofNat 64 (4 * k) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
    omega
  rw [this]; simp

omit G in
theorem xjn_jgb (a b : BitVec 32) (ha : a < 0x80000000#32) (hb : b < 0x80000000#32) :
    (BitVec.ofBool (a - b == 0) = 0#1 ∧ BitVec.ofBool (a - b).msb = BitVec.ofBool (a.ssubOverflow b)) ↔
      b < a := by
  bv_decide

omit G in
theorem xjn_jg (n k : Nat) (hn : n < 2 ^ 31) (hk : k < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 n - BitVec.ofNat 32 k == 0) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 n - BitVec.ofNat 32 k).msb =
        BitVec.ofBool ((BitVec.ofNat 32 n).ssubOverflow (BitVec.ofNat 32 k))) ↔ k < n := by
  rw [xjn_jgb _ _ (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega), BitVec.lt_def]
  simp only [BitVec.toNat_ofNat]; omega

omit G in
theorem xjn_shl2' (a : Addr) (k : Nat) (hk : k < 2 ^ 60) :
    a + BitVec.ofNat 64 k <<< 2#2 = a + BitVec.ofNat 64 (4 * k) := by
  have := xjn_shl2 a k hk; simpa using this

/-- Entry `i` of a read-only array of `int`s. -/
theorem xjn_ints_disc {p : Addr} {ws : List (BitVec 32)} (i : Nat) (h : i < ws.length) :
    bytesQ p .discard rwPerm (xjI32 ws) ⊢ ptsN (p + BitVec.ofNat 64 (4 * i)) .discard rwPerm 4 ws[i] := by
  have hA : (xjI32 (ws.take i)).length = 4 * i := by rw [xjf_I32_length]; simp; omega
  rw [xjf_I32_split ws i h]
  iintro H
  ihave ⟨HA, -⟩ := (bytesQ_append _ _ p).1 $$ H
  ihave ⟨-, HB⟩ := (bytesQ_append _ _ p).1 $$ HA
  rw [hA, ptsN_eq_bytes]
  iexact HB

omit G in
theorem xjn_zeros (n : Nat) : List.replicate (4 * n) (0 : Byte) = xjI32 (List.replicate n 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 + 4 * n by omega, ← List.replicate_append_replicate, ih, List.replicate_succ]
    simp only [xjI32, List.flatMap_cons]
    rfl

/-- A byte of `opt` (`trace_jit` at `+12`, `dump_jit` at `+13`). -/
theorem xjn_ro {E : Addr} {ob : List Byte} (k : Nat) (hk : k < 16) :
    vmRo E ob ⊢ ptsN (&opt#64 + BitVec.ofNat 64 k) .discard rwPerm 1 (ob.getD k 0) := by
  iintro #H
  ihave Hb := (show vmRo E ob ⊢ (&opt#64 + BitVec.ofNat 64 k) ↦ₘ{.discard} ⟨rwPerm, ob.getD k 0⟩ by
    unfold vmRo; iintro ⟨%h', -, Hb, -⟩
    ihave ⟨Hb, -⟩ := bytesQ_read _ k _ (by omega) $$ Hb
    iexact Hb) $$ H
  iapply cell_ptsN1 $$ Hb

theorem xjn_rtWorld_alloc [HeapGS] : rtWorld ⊢ allocInv ∗ (allocInv -∗ rtWorld) := by
  unfold rtWorld
  iintro ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
  iframe HA; iintro HA; iexists os; iframe

theorem xjn_rtWorld_os [HeapGS] : rtWorld ⊢ ∃ os, xjOs os ∗ (xjOs os -∗ rtWorld) := by
  unfold rtWorld xjOs
  iintro ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
  iexists os; iframe Hos HS He HA
  iintro ⟨Hos, HS, He, HA⟩; iexists os; iframe

/-- The native stack below the frame. -/
theorem xjn_frE_low {S : Addr} {f : Regs} {p b : Addr} :
    xjcFrE S f p b ⊢ slots (S - 2056#64) 257 ∗ (slots (S - 2056#64) 257 -∗ xjcFrE S f p b) := by
  unfold xjcFrE xjcFr1
  iintro ⟨HS0, HS8, H10, HS18, Hsl, Hfp, Hpad, HS1c0, Hsv⟩
  iframe Hsl; iintro Hsl; iframe

variable [HG : HeapGS] [SafeJIT.Holds free_spec.Stmt]

theorem xjn_free {E : CoPset} {Φ : Byte → IP} {f : Regs} {ra : Addr} (hcfg : Cfg f)
    (hrip : f .RIP = 0x40a030#64) :
    ⊢ textCode -∗ allocInv -∗ freeable (f .GPR)[7]! -∗ bytesAt (f .GPR)[4]! rwPerm (qword ra) -∗
      (∀ f', ⌜FRet (f .GPR) ra f'⌝ -∗ allocInv -∗ bytesAt (f .GPR)[4]! rwPerm (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Ht HA ⟨%n, %bs, Hb⟩ Hr K
  have Fx := free_spec (E := E) (Φ := Φ) (n := n) (bs := bs) (ra := ra) (dq' := .own 1)
    (pm' := rwPerm) rfl hcfg (by rw [hrip]; try rfl)
  iapply Fx $$ Ht HA Hb Hr K

theorem xjn_gbuf_fr {p : Addr} {cap : Nat} {bs : List Byte} : gbuf p cap bs ⊢ freeable p := by
  unfold gbuf
  iintro ⟨%rest, -, (%h | Hm)⟩
  · iexists 0, []; ileft; ipureintro; exact h.1
  · iapply mblock_freeable $$ Hm

theorem xjn_fr {E : CoPset} {Φ : Byte → IP} {f : Regs} {ra S x : Addr} {G0 : Vector (BitVec 64) 16}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40a030#64) (h4 : (f .GPR)[4]! = S - 8#64) (h7 : (f .GPR)[7]! = x)
    (hG : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 7 → (f .GPR)[i]! = G0[i]!) :
    ⊢ textCode -∗ allocInv -∗ freeable x -∗ bytesAt (S - 8#64) rwPerm (bytesOf 8 ra) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = ra ∧ (f' .GPR)[4]! = S ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 7 → (f' .GPR)[i]! = G0[i]!⌝ -∗ allocInv -∗
        bytesAt (S - 8#64) rwPerm (bytesOf 8 ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Ht HA Hb Hr K
  rw [bytesOf_qword, ← h4, ← h7]
  iapply xjn_free hcfg hrip $$ Ht HA Hb Hr
  iintro %f' %⟨hc', hr', h4', hk⟩ HA Hr
  iapply K $$ %f' %⟨hc', hr', by rw [h4', h4]; bv_omega, fun i h0 h1 h2 h4 h7 => by
    rw [hk i h0 h1 h2 h4]; exact hG i h0 h1 h2 h4 h7⟩ HA Hr

set_option hygiene false in
macro "xjnr" : tactic => `(tactic| (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]))

set_option maxHeartbeats 4000000 in
/-- `0x40ed77`: pop the frame and return `R` (in `r12`). -/
theorem xjn_pops {E : CoPset} {Φ : Byte → IP} {g f0 : Regs} {S R ra : Addr} {dq' : DFrac} {pm' : Perm}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40ed77#64) (hS : (g .GPR)[4]! = S) (hT : S = xjcS (f0 .GPR)[4]!)
    (h12 : (g .GPR)[12]! = R) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x40ed26#64 xjcOutCode -∗ xjcSv S f0 -∗ bytesQ (f0 .GPR)[4]! dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet (f0 .GPR) (f0 .GPR)[4]! ra f' ∧ (f' .GPR)[0]! = R⌝ -∗ slots (S + 0x1c8#64) 6 -∗
        bytesQ (f0 .GPR)[4]! dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hsv Hra K
  unfold xjcSv
  icases Hsv with ⟨Hv3, Hv5, Hv12, Hv13, Hv14, Hv15⟩
  generalize hG : g .GPR = G0 at *
  xstep Hc
  have h4 : (f .GPR)[4]! = S + 0x1c8#64 := by xjnr; rw [hS]
  clear hzf hsf hpf hcf hof hzmm
  generalize hGa : f .GPR = Ga at *
  have hgpra := hgpr
  xstep Hc
  have h4 : (f .GPR)[4]! = S + 0x1c8#64 := by xjnr; exact h4
  clear hzf hsf hpf hcf hof hzmm
  generalize hGb : f .GPR = Gb at *
  have hgprb := hgpr
  rw [ptsN_eq_bytes 8 (S + 0x1c8#64) (f0 .GPR)[3]!]
  xstep Hc with Hv3 (v := (f0 .GPR)[3]!)
  all_goals try rw [h4]
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf_qword, Sep.qword]))
  all_goals try (simp only [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit)
  have h4 : (f .GPR)[4]! = S + 0x1d0#64 := by xjnr; rw [h4]; bv_omega
  clear hzf hsf hpf hcf hof hzmm
  generalize hGp0 : f .GPR = Gp0 at *
  have hgprp0 := hgpr
  rw [ptsN_eq_bytes 8 (S + 0x1d0#64) (f0 .GPR)[5]!]
  xstep Hc with Hv5 (v := (f0 .GPR)[5]!)
  all_goals try rw [h4]
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf_qword, Sep.qword]))
  all_goals try (simp only [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit)
  have h4 : (f .GPR)[4]! = S + 0x1d8#64 := by xjnr; rw [h4]; bv_omega
  clear hzf hsf hpf hcf hof hzmm
  generalize hGp1 : f .GPR = Gp1 at *
  have hgprp1 := hgpr
  rw [ptsN_eq_bytes 8 (S + 0x1d8#64) (f0 .GPR)[12]!]
  xstep Hc with Hv12 (v := (f0 .GPR)[12]!)
  all_goals try rw [h4]
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf_qword, Sep.qword]))
  all_goals try (simp only [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit)
  have h4 : (f .GPR)[4]! = S + 0x1e0#64 := by xjnr; rw [h4]; bv_omega
  clear hzf hsf hpf hcf hof hzmm
  generalize hGp2 : f .GPR = Gp2 at *
  have hgprp2 := hgpr
  rw [ptsN_eq_bytes 8 (S + 0x1e0#64) (f0 .GPR)[13]!]
  xstep Hc with Hv13 (v := (f0 .GPR)[13]!)
  all_goals try rw [h4]
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf_qword, Sep.qword]))
  all_goals try (simp only [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit)
  have h4 : (f .GPR)[4]! = S + 0x1e8#64 := by xjnr; rw [h4]; bv_omega
  clear hzf hsf hpf hcf hof hzmm
  generalize hGp3 : f .GPR = Gp3 at *
  have hgprp3 := hgpr
  rw [ptsN_eq_bytes 8 (S + 0x1e8#64) (f0 .GPR)[14]!]
  xstep Hc with Hv14 (v := (f0 .GPR)[14]!)
  all_goals try rw [h4]
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf_qword, Sep.qword]))
  all_goals try (simp only [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit)
  have h4 : (f .GPR)[4]! = S + 0x1f0#64 := by xjnr; rw [h4]; bv_omega
  clear hzf hsf hpf hcf hof hzmm
  generalize hGp4 : f .GPR = Gp4 at *
  have hgprp4 := hgpr
  rw [ptsN_eq_bytes 8 (S + 0x1f0#64) (f0 .GPR)[15]!]
  xstep Hc with Hv15 (v := (f0 .GPR)[15]!)
  all_goals try rw [h4]
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf_qword, Sep.qword]))
  all_goals try (simp only [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit)
  have h4 : (f .GPR)[4]! = S + 0x1f8#64 := by xjnr; rw [h4]; bv_omega
  clear hzf hsf hpf hcf hof hzmm
  generalize hGp5 : f .GPR = Gp5 at *
  have hgprp5 := hgpr
  have hT' : (f0 .GPR)[4]! = S + 0x1f8#64 := by rw [hT]; unfold xjcS; bv_omega
  rw [hT']
  xstep Hc with Hra (v := ra)
  all_goals try rw [h4]
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [Sep.qword]))
  have hx : XRet (f0 .GPR) (S + 0x1f8#64) ra f ∧ (f .GPR)[0]! = R := by
    refine ⟨⟨hcfg, hrip, ?_, fun j hj => ?_⟩, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]
    · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [hgpr, hgprp5, hgprp4, hgprp3, hgprp2, hgprp1, hgprp0,
          vector_set!_getElem!_self, vector_set!_getElem!_ne] <;> rfl
    · simp (disch := decide) only [hgpr, hgprp5, hgprp4, hgprp3, hgprp2, hgprp1, hgprp0, hgprb, hgpra,
          vector_set!_getElem!_ne, vector_set!_getElem!_self]
      exact h12
  rw [← ptsN_eq_bytes 8 (S + 0x1c8#64) (f0 .GPR)[3]!, ← ptsN_eq_bytes 8 (S + 0x1d0#64) (f0 .GPR)[5]!,
    ← ptsN_eq_bytes 8 (S + 0x1d8#64) (f0 .GPR)[12]!, ← ptsN_eq_bytes 8 (S + 0x1e0#64) (f0 .GPR)[13]!,
    ← ptsN_eq_bytes 8 (S + 0x1e8#64) (f0 .GPR)[14]!, ← ptsN_eq_bytes 8 (S + 0x1f0#64) (f0 .GPR)[15]!]
  iapply K $$ %f %hx [Hv3 Hv5 Hv12 Hv13 Hv14 Hv15] Hra
  iapply xjn_sv $$ Hv3 Hv5 Hv12 Hv13 Hv14 Hv15

set_option maxHeartbeats 4000000 in
/-- `0x40ed36` → return: free `pc_map`, the code buffer, the fixups and the type arrays, pop
the frame and return `R` (in `r12`). -/
theorem xjn_out {E : CoPset} {Φ : Byte → IP} {g f0 : Regs} {S p pmp b fx R ra : Addr} {s : Jit.JS}
    {dq' : DFrac} {pm' : Perm}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40ed36#64) (hS : (g .GPR)[4]! = S) (hT : S = xjcS (f0 .GPR)[4]!)
    (h5 : (g .GPR)[5]! = pmp) (h12 : (g .GPR)[12]! = R) (h15 : (g .GPR)[15]! = fx) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x40ed26#64 xjcOutCode -∗ textCode -∗ allocInv -∗ xjcFrE S f0 p b -∗
      xjStP (S + 0x60#64) pmp b fx s -∗ bytesQ (f0 .GPR)[4]! dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet (f0 .GPR) (f0 .GPR)[4]! ra f' ∧ (f' .GPR)[0]! = R⌝ -∗
        slots ((f0 .GPR)[4]! - BitVec.ofNat 64 (8 * xjcN)) xjcN -∗ allocInv -∗
        bytesQ (f0 .GPR)[4]! dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Ht HA Hfr Hst Hra K
  unfold xjcFrE xjcFr1
  icases Hfr with ⟨HS0, HS8, H10, HS18, HC, Hfn, Hpad, HS1c0, Hsv⟩
  unfold xjStP xjBufAt xjPcMap xjFixAt xjDE xjGuards xjTypes xjFailed
  icases Hst with ⟨⟨%cap, %hbc, Hb8, Hb16, Hb20, Hgb⟩, ⟨Hpp, Hpm⟩, ⟨%fcap, %hfc, Hf32, Hf40, Hf44, Hfg⟩,
    ⟨Hde, Hep⟩, ⟨%vs, %hvs, Hgv, Hgn, Hgt⟩, ⟨%ps, %pq, %pl, %hty, Hps, Hpq, Hpl, Hms, Hmq, Hml⟩, Hfl⟩
  ihave ⟨HC, HW⟩ := (slots_split (b := S - 8#64) 256 1 (by bv_omega)).1 $$ HC
  ihave ⟨⟨%w, HW⟩, -⟩ := slots_succ.1 $$ HW
  generalize hG : g .GPR = G0 at *
  xstep Hc
  rw [ptsN_eq_bytes 8 (S - 8#64) w]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ed3e#64 := ⟨_, rfl⟩
  xstep Hc with HW writes (bytesOf 8 ra1)
  all_goals try (rw [hS])
  all_goals try (rw [show G0[4]! - 8 = S - 8#64 by rw [hS]; rfl])
  all_goals try (subst hra1; mside)
  ihave Hx := mblock_freeable $$ Hpm
  iapply xjn_fr (S := S) (ra := ra1) hcfg hrip (by xjnr; rw [hS]; rfl) (by xjnr; exact h5) (G0 := G0)
    (fun i h0 h1 h2 h4 h7 => by
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h7)]) $$ Ht HA Hx HW
  clear hgpr hrip hcfg
  iintro %f1 %⟨hcfg, hrip, h41, hk1⟩ HA HW
  rw [hra1] at hrip
  generalize hG1 : f1 .GPR = G1 at *
  rw [ptsN_eq_bytes 8 (S + 0x10#64) b]
  xstep Hc with H10 (v := b)
  all_goals try (rw [h41])
  all_goals try mside
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40ed48#64 := ⟨_, rfl⟩
  xstep Hc with HW writes (bytesOf 8 ra2)
  all_goals try (rw [h41])
  all_goals try (rw [show G1[4]! - 8 = S - 8#64 by rw [h41]; rfl])
  all_goals try (subst hra2; mside)
  ihave Hx := xjn_gbuf_fr $$ Hgb
  iapply xjn_fr (S := S) (ra := ra2) hcfg hrip (by xjnr; rw [h41]; rfl) (by xjnr) (G0 := G0)
    (fun i h0 h1 h2 h4 h7 => by
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h7)]; exact hk1 i h0 h1 h2 h4 h7) $$ Ht HA Hx HW
  clear hgpr hrip hcfg
  iintro %f2 %⟨hcfg, hrip, h42, hk2⟩ HA HW
  rw [hra2] at hrip
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40ed50#64 := ⟨_, rfl⟩
  xstep Hc with HW writes (bytesOf 8 ra3)
  all_goals try (rw [h42])
  all_goals try (rw [show G2[4]! - 8 = S - 8#64 by rw [h42]; rfl])
  all_goals try (subst hra3; mside)
  ihave Hx := xjn_gbuf_fr $$ Hfg
  iapply xjn_fr (S := S) (ra := ra3) hcfg hrip (by xjnr; rw [h42]; rfl) (by xjnr; rw [hk2 15 (by decide) (by decide) (by decide) (by decide) (by decide), h15]) (G0 := G0)
    (fun i h0 h1 h2 h4 h7 => by
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h7)]; exact hk2 i h0 h1 h2 h4 h7) $$ Ht HA Hx HW
  clear hgpr hrip hcfg
  iintro %f3 %⟨hcfg, hrip, h43, hk3⟩ HA HW
  rw [hra3] at hrip
  generalize hG3 : f3 .GPR = G3 at *
  rw [ptsN_eq_bytes 8 (S + 0x60#64 + 320#64) ps]
  xstep Hc with Hps (v := ps)
  all_goals try (rw [h43])
  all_goals try mside
  all_goals try (rw [show S + 416#64 = S + 0x60#64 + 320#64 by bv_omega]; mside)
  obtain ⟨ra4, hra4⟩ : ∃ v : BitVec 64, v = 0x40ed5d#64 := ⟨_, rfl⟩
  xstep Hc with HW writes (bytesOf 8 ra4)
  all_goals try (rw [h43])
  all_goals try (rw [show G3[4]! - 8 = S - 8#64 by rw [h43]; rfl])
  all_goals try (subst hra4; mside)
  ihave Hx := mblock_freeable $$ Hms
  iapply xjn_fr (S := S) (ra := ra4) hcfg hrip (by xjnr; rw [h43]; rfl) (by xjnr) (G0 := G0)
    (fun i h0 h1 h2 h4 h7 => by
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h7)]; exact hk3 i h0 h1 h2 h4 h7) $$ Ht HA Hx HW
  clear hgpr hrip hcfg
  iintro %f4 %⟨hcfg, hrip, h44, hk4⟩ HA HW
  rw [hra4] at hrip
  generalize hG4 : f4 .GPR = G4 at *
  rw [ptsN_eq_bytes 8 (S + 0x60#64 + 328#64) pq]
  xstep Hc with Hpq (v := pq)
  all_goals try (rw [h44])
  all_goals try mside
  all_goals try (rw [show S + 424#64 = S + 0x60#64 + 328#64 by bv_omega]; mside)
  obtain ⟨ra5, hra5⟩ : ∃ v : BitVec 64, v = 0x40ed6a#64 := ⟨_, rfl⟩
  xstep Hc with HW writes (bytesOf 8 ra5)
  all_goals try (rw [h44])
  all_goals try (rw [show G4[4]! - 8 = S - 8#64 by rw [h44]; rfl])
  all_goals try (subst hra5; mside)
  ihave Hx := mblock_freeable $$ Hmq
  iapply xjn_fr (S := S) (ra := ra5) hcfg hrip (by xjnr; rw [h44]; rfl) (by xjnr) (G0 := G0)
    (fun i h0 h1 h2 h4 h7 => by
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h7)]; exact hk4 i h0 h1 h2 h4 h7) $$ Ht HA Hx HW
  clear hgpr hrip hcfg
  iintro %f5 %⟨hcfg, hrip, h45, hk5⟩ HA HW
  rw [hra5] at hrip
  generalize hG5 : f5 .GPR = G5 at *
  rw [ptsN_eq_bytes 8 (S + 0x60#64 + 336#64) pl]
  xstep Hc with Hpl (v := pl)
  all_goals try (rw [h45])
  all_goals try mside
  all_goals try (rw [show S + 432#64 = S + 0x60#64 + 336#64 by bv_omega]; mside)
  obtain ⟨ra6, hra6⟩ : ∃ v : BitVec 64, v = 0x40ed77#64 := ⟨_, rfl⟩
  xstep Hc with HW writes (bytesOf 8 ra6)
  all_goals try (rw [h45])
  all_goals try (rw [show G5[4]! - 8 = S - 8#64 by rw [h45]; rfl])
  all_goals try (subst hra6; mside)
  ihave Hx := mblock_freeable $$ Hml
  iapply xjn_fr (S := S) (ra := ra6) hcfg hrip (by xjnr; rw [h45]; rfl) (by xjnr) (G0 := G0)
    (fun i h0 h1 h2 h4 h7 => by
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h7)]; exact hk5 i h0 h1 h2 h4 h7) $$ Ht HA Hx HW
  clear hgpr hrip hcfg
  iintro %f6 %⟨hcfg, hrip, h46, hk6⟩ HA HW
  rw [hra6] at hrip
  iapply xjn_pops (S := S) (R := R) hcfg hrip h46 hT
    (by rw [hk6 12 (by decide) (by decide) (by decide) (by decide) (by decide), h12]) hpr' $$ Hc Hsv Hra
  iintro %f %hx HSv Hra
  iapply K $$ %f %hx [-HA Hra] HA Hra
  rw [← ptsN_eq_bytes 8 (S + 0x60#64 + 320#64) ps, ← ptsN_eq_bytes 8 (S + 0x60#64 + 328#64) pq,
    ← ptsN_eq_bytes 8 (S + 0x60#64 + 336#64) pl, ← ptsN_eq_bytes 8 (S + 0x10#64) b]
  ihave HJ := xjn_Jc (j := S + 0x60#64) hvs.2.1 $$ Hfn Hb8 Hb16 Hb20 Hpp Hf32 Hf40 Hf44 Hde Hep Hgv Hgn Hgt
    Hps Hpq Hpl Hfl Hpad
  ihave H12 := xjn_s12 $$ HS0 HS8 H10 HS18
  ihave HW := anyBytes_of (n := 8) (by simp) $$ HW
  ihave HW := xjn_as (k := 1) $$ HW
  ihave HC := slots_cat 256 1 (by bv_omega) $$ HC HW
  ihave H := xjn_frame $$ HC H12 HJ HS1c0 HSv
  have e : (f0 .GPR)[4]! - BitVec.ofNat 64 (8 * xjcN) = S - 2056#64 := by
    subst hT; unfold xjcS xjcN; bv_omega
  rw [e, show xjcN = 320 from rfl]
  iexact H


section
variable [SafeJIT.Holds xjc_ftr.Stmt]

set_option maxHeartbeats 4000000 in
/-- The failure path `0x40ed26`: the `trace_jit` line, return `NULL`. -/
theorem xjn_fail {E : CoPset} {Φ : Byte → IP} {g f0 : Regs} {pm : Perm} {S p pmp b fx ra Ee : Addr}
    {ob : List Byte} {fi : FnInfo} {s : Jit.JS} {dq' : DFrac} {pm' : Perm}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40ed26#64) (hS : (g .GPR)[4]! = S) (hT : S = xjcS (f0 .GPR)[4]!)
    (hal : (f0 .GPR)[4]!.toNat % 16 = 8) (hsl : 8 * xjcN ≤ (f0 .GPR)[4]!.toNat)
    (h5 : (g .GPR)[5]! = pmp) (h14 : (g .GPR)[14]! = p) (h15 : (g .GPR)[15]! = fx) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x40ed26#64 xjcOutCode -∗ textCode -∗ □ rtCtx pm -∗ □ vmRo Ee ob -∗ □ objAt p (.fn fi) -∗
      rtWorld -∗ xjcFrE S f0 p b -∗
      xjStP (S + 0x60#64) pmp b fx s -∗ bytesQ (f0 .GPR)[4]! dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet (f0 .GPR) (f0 .GPR)[4]! ra f' ∧ (f' .GPR)[0]! = 0⌝ -∗
        slots ((f0 .GPR)[4]! - BitVec.ofNat 64 (8 * xjcN)) xjcN -∗ rtWorld -∗
        bytesQ (f0 .GPR)[4]! dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Ht #HC #Hro #Hob HW Hfr Hst Hra K
  ihave ⟨Hsl, Kf⟩ := xjn_frE_low $$ Hfr
  have hS16 : S.toNat % 16 = 0 := by subst hT; unfold xjcS; unfold xjcN at hsl; bv_omega
  have hS2 : 2056 ≤ S.toNat := by subst hT; unfold xjcS; unfold xjcN at hsl; bv_omega
  iapply xjc_ftr hcfg hrip hS h14 hS16 hS2 $$ HC Hro Hob Hsl HW
  iintro %g1 %⟨hc1, hr1, k4, k5, k12, k15⟩ Hsl HW
  ihave Hfr := Kf $$ Hsl
  ihave ⟨HA, KW⟩ := xjn_rtWorld_alloc $$ HW
  clear hcfg hrip
  generalize hG : g1 .GPR = G0 at *
  xstep Hc
  iapply xjn_out (S := S) (pmp := pmp) (fx := fx) (R := 0) hcfg hrip (by xjnr <;> simp_all) hT
    (by xjnr <;> simp_all) (by xjnr <;> simp_all) (by xjnr <;> simp_all) hpr' $$ Hc Ht HA Hfr Hst Hra
  iintro %f' %hx HS HA Hra
  ihave HW := KW $$ HA
  iapply K $$ %f' %hx HS HW Hra

end

omit G in
theorem xjn_set_step {ws : List (BitVec 32)} {k n : Nat} (hk : k < n) (hn : ws.length = n) :
    (ws.take k ++ List.replicate (n - k) 0).set k ws[k] = ws.take (k + 1) ++ List.replicate (n - (k + 1)) 0 := by
  apply List.ext_getElem (by first | omega | (simp; omega))
  intro t h1 h2
  simp only [List.getElem_set, List.getElem_append, List.length_take, List.getElem_take,
    List.getElem_replicate]
  by_cases ht : t = k
  · subst ht; simp; omega
  · rw [if_neg (Ne.symm ht)]
    simp only [List.length_append, List.length_take, List.length_replicate] at h1 h2
    by_cases h3 : t < k
    · rw [dif_pos (by first | omega | (simp; omega)), dif_pos (by first | omega | (simp; omega))]
    · rw [dif_neg (by first | omega | (simp; omega)), dif_neg (by first | omega | (simp; omega))]

set_option maxHeartbeats 4000000 in
/-- The `pc_map` copy loop at `0x40ff90`, from entry `k`. -/
theorem xjn_loop {E : CoPset} {Φ : Byte → IP} {p pmp dst : Addr} {ws : List (BitVec 32)} {n : Nat}
    (hn : ws.length = n) (hn' : n ≤ 65535) :
    ∀ m k g, n - k ≤ m → k < n → Cfg g → g .RIP = 0x40ff90#64 → (g .GPR)[5]! = pmp → (g .GPR)[0]! = dst →
      (g .GPR)[2]! = BitVec.ofNat 64 k → (g .GPR)[14]! = p →
    ⊢ codeAt 0x40fece#64 xjcMapCode -∗ ptsN (p + 40#64) .discard rwPerm 4 (BitVec.ofNat 32 n) -∗
      bytesAt pmp rwPerm (xjI32 ws) -∗ bytesAt dst rwPerm (xjI32 (ws.take k ++ List.replicate (n - k) 0)) -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40ffa1#64 ∧ ∀ i, i ≠ 1 → i ≠ 2 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        bytesAt pmp rwPerm (xjI32 ws) -∗ bytesAt dst rwPerm (xjI32 ws) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro m
  induction m with
  | zero => intro k g hm hk; omega
  | succ m ih =>
  intro k g hm hk hcfg hrip h5 h0 h2 h14
  iintro #Hc #Hl Hp Hd K
  have hkw : k < ws.length := by omega
  ihave ⟨Hx, Hpc⟩ := xjf_ints_get k hkw $$ Hp
  ihave ⟨Hy, Hdc⟩ := xjn_ints_set k (by simp; omega) $$ Hd
  generalize hG : g .GPR = G0 at *
  rw [ptsN_eq_bytes 4 (pmp + BitVec.ofNat 64 (4 * k)) ws[k]]
  xstep Hc with Hx (v := ws[k])
  all_goals try (rw [h5, h2, xjn_shl2 _ _ (by omega)])
  all_goals try pside
  have t1 : gpr32 f 1 = ws[k] := by simp [gpr32, hgpr]
  xstep Hc with Hy writes (bytesOf 4 ws[k])
  all_goals try (rw [h0, h2, xjn_shl2' _ _ (by omega)])
  all_goals try (rw [t1])
  all_goals try pside
  xstep Hc
  have t2 : gpr32 f 2 = BitVec.ofNat 32 (k + 1) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h2]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  have r2 : (f .GPR)[2]! = BitVec.ofNat 64 (k + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h2]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  have rk : ∀ i, i ≠ 1 → i ≠ 2 → (f .GPR)[i]! = G0[i]! := by
    intro i h1 h2; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr hzf hsf hpf hcf hof hzmm
  generalize hG1 : f .GPR = G1 at *
  rw [ptsN_eq_bytes 4 (p + 40#64) (BitVec.ofNat 32 n)]
  xstep Hc with Hl (v := BitVec.ofNat 32 n)
  all_goals try (rw [rk 14 (by decide) (by decide), h14]; pside)
  xstep Hc
  rw [t2] at hrip
  rw [← ptsN_eq_bytes 4 (p + 40#64) (BitVec.ofNat 32 n)]
  have rk' : ∀ i, i ≠ 1 → i ≠ 2 → (f .GPR)[i]! = G0[i]! := by
    intro i h1 h2; rw [hgpr, ← rk i h1 h2]
  ihave Hp := Hpc $$ Hx
  ihave Hd := Hdc $$ %ws[k] Hy
  rw [xjn_set_step hk hn]
  by_cases hc : k + 1 < n
  · rw [if_pos ((xjn_jg _ _ (by omega) (by omega)).2 hc)] at hrip
    iapply ih (k + 1) f (by omega) hc hcfg hrip (by rw [rk' 5 (by decide) (by decide), h5])
      (by rw [rk' 0 (by decide) (by decide), h0]) (by rw [hgpr, r2]) (by rw [rk' 14 (by decide) (by decide), h14])
      $$ Hc Hl Hp Hd
    iintro %g' %⟨hc', hr', hk'⟩ Hp Hd
    iapply K $$ %g' %⟨hc', hr', fun i h1 h2 => by rw [hk' i h1 h2, rk' i h1 h2]⟩ Hp Hd
  · rw [if_neg (fun h => hc ((xjn_jg _ _ (by omega) (by omega)).1 h))] at hrip
    rw [show ws.take (k + 1) ++ List.replicate (n - (k + 1)) 0 = ws by
      rw [List.take_of_length_le (by omega), show n - (k + 1) = 0 by omega]; simp]
    iapply K $$ %f %⟨hcfg, hrip, rk'⟩ Hp Hd

end SafeJIT.X86.Sep
