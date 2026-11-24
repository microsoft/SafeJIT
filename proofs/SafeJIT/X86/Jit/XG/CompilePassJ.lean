import SafeJIT.X86.Jit.XG.JitCompileC
import SafeJIT.X86.Jit.XG.Arr
import SafeJIT.X86.Jit.Intf.XCpDbg
import SafeJIT.Sep.Model.CompFs

/-! # `compile_pass`: the frame and its `struct J`

`compile_pass`'s `struct J` lives at `J = rsp + 0x30` (55 stack slots, zeroed by `rep stos`).
This file has the lemmas between those slots and the generators' state `xgR` (`Intf/XGenW`):
initialisation (`xcp_zsplit`, `xcp_st_init`, `xcp_lp_init`), the view of the final state
for the tail (`xcp_open`) and back to slots (`xcp_jslots`), and the world split
(`xcp_rtW`: the allocator part and the function's type feedback). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep.XCp
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xcp_zeros (n : Nat) : List.replicate (4 * n) (0 : Byte) = xjI32 (List.replicate n 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 + 4 * n by omega, ← List.replicate_append_replicate, ih, List.replicate_succ]
    simp only [xjI32, List.flatMap_cons]
    rfl

theorem xcp_i32z (n : Nat) : xjI32 ((List.replicate n (0 : Int)).map (BitVec.ofInt 32)) = List.replicate (4 * n) 0 := by
  rw [xcp_zeros, List.map_replicate]; rfl

theorem xcp_i32m (n : Nat) :
    xjI32 ((List.replicate n (-1 : Int)).map (BitVec.ofInt 32)) = List.replicate (4 * n) (0xff : Byte) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.map_cons, show 4 * (n + 1) = 4 + 4 * n by omega,
      ← List.replicate_append_replicate, ← ih]
    simp only [xjI32, List.flatMap_cons]
    rfl

theorem xcp_b8z (n : Nat) : (List.replicate n (0 : Nat)).map (BitVec.ofNat 8) = List.replicate n (0 : Byte) := by
  rw [List.map_replicate]; rfl

theorem xcp_XTL (i : Jit.JIn) : XTL i (Jit.initState i) := by
  refine ⟨by simp [Jit.initState], by simp [Jit.initState], by simp [Jit.initState], by simp [Jit.initState],
    by simp [Jit.initState], ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Jit.initState]

variable [G : EngineGS]

theorem xcp_mv {a b : Addr} {dq : DFrac} {pr : Perm} {n : Nat} {w : BitVec (8 * n)} (h : a = b) :
    ptsN a dq pr n w ⊢ ptsN b dq pr n w := h ▸ .rfl

theorem xcp_mvb {a b : Addr} {bs : List Byte} (h : a = b) : bytesAt a rwPerm bs ⊢ bytesAt b rwPerm bs :=
  h ▸ .rfl

theorem xcp_zp {a b : Addr} (n k : Nat) (hb : a + BitVec.ofNat 64 n = b)
    (hz : List.replicate n (0 : Byte) = bytesOf n (0 : BitVec (8 * n))) :
    bytesAt a rwPerm (List.replicate (n + k) 0) ⊢ ptsN a (.own 1) rwPerm n 0 ∗ bytesAt b rwPerm (List.replicate k 0) := by
  subst hb; rw [ptsN_eq_bytes, ← hz]; exact (bytesAt_replicate_add a n k).1

/-- The zeroed `struct J` at `J`, field by field. -/
theorem xcp_zsplit {J : Addr} : bytesAt J rwPerm (List.replicate 440 0) ⊢
    ptsN J (.own 1) rwPerm 8 0 ∗ ptsN (J + 8#64) (.own 1) rwPerm 8 0 ∗
    ptsN (J + 16#64) (.own 1) rwPerm 4 0 ∗ ptsN (J + 20#64) (.own 1) rwPerm 4 0 ∗
    ptsN (J + 24#64) (.own 1) rwPerm 8 0 ∗ ptsN (J + 32#64) (.own 1) rwPerm 8 0 ∗
    ptsN (J + 40#64) (.own 1) rwPerm 4 0 ∗ ptsN (J + 44#64) (.own 1) rwPerm 4 0 ∗
    ptsN (J + 48#64) (.own 1) rwPerm 4 0 ∗ ptsN (J + 52#64) (.own 1) rwPerm 4 0 ∗
    bytesAt (J + 56#64) rwPerm (List.replicate 256 0) ∗
    ptsN (J + 312#64) (.own 1) rwPerm 4 0 ∗ ptsN (J + 316#64) (.own 1) rwPerm 4 0 ∗
    ptsN (J + 320#64) (.own 1) rwPerm 8 0 ∗ ptsN (J + 328#64) (.own 1) rwPerm 8 0 ∗
    ptsN (J + 336#64) (.own 1) rwPerm 8 0 ∗ ptsN (J + 344#64) (.own 1) rwPerm 1 0 ∗
    anyBytes (J + 345#64) 7 ∗ ptsN (J + 352#64) (.own 1) rwPerm 8 0 ∗
    ptsN (J + 360#64) (.own 1) rwPerm 8 0 ∗ ptsN (J + 368#64) (.own 1) rwPerm 8 0 ∗
    ptsN (J + 376#64) (.own 1) rwPerm 1 0 ∗ ptsN (J + 377#64) (.own 1) rwPerm 1 0 ∗ anyBytes (J + 378#64) 2 ∗
    ptsN (J + 380#64) (.own 1) rwPerm 4 0 ∗ ptsN (J + 384#64) (.own 1) rwPerm 8 0 ∗
    ptsN (J + 392#64) (.own 1) rwPerm 8 0 ∗ ptsN (J + 400#64) (.own 1) rwPerm 4 0 ∗
    bytesAt (J + 404#64) rwPerm (List.replicate 4 0) ∗ bytesAt (J + 408#64) rwPerm (List.replicate 32 0) := by
  iintro H
  ihave ⟨H0, H⟩ := xcp_zp (b := J + 8#64) 8 432 (by bv_omega) (by decide) $$ H
  ihave ⟨H1, H⟩ := xcp_zp (b := J + 16#64) 8 424 (by bv_omega) (by decide) $$ H
  ihave ⟨H2, H⟩ := xcp_zp (b := J + 20#64) 4 420 (by bv_omega) (by decide) $$ H
  ihave ⟨H3, H⟩ := xcp_zp (b := J + 24#64) 4 416 (by bv_omega) (by decide) $$ H
  ihave ⟨H4, H⟩ := xcp_zp (b := J + 32#64) 8 408 (by bv_omega) (by decide) $$ H
  ihave ⟨H5, H⟩ := xcp_zp (b := J + 40#64) 8 400 (by bv_omega) (by decide) $$ H
  ihave ⟨H6, H⟩ := xcp_zp (b := J + 44#64) 4 396 (by bv_omega) (by decide) $$ H
  ihave ⟨H7, H⟩ := xcp_zp (b := J + 48#64) 4 392 (by bv_omega) (by decide) $$ H
  ihave ⟨H8, H⟩ := xcp_zp (b := J + 52#64) 4 388 (by bv_omega) (by decide) $$ H
  ihave ⟨H9, H⟩ := xcp_zp (b := J + 56#64) 4 384 (by bv_omega) (by decide) $$ H
  ihave ⟨HG, H⟩ := (bytesAt_replicate_add _ 256 128).1 $$ H
  ihave H := bytesAt_mv (b := J + 312#64) (by bv_omega) $$ H
  ihave ⟨H10, H⟩ := xcp_zp (b := J + 316#64) 4 124 (by bv_omega) (by decide) $$ H
  ihave ⟨H11, H⟩ := xcp_zp (b := J + 320#64) 4 120 (by bv_omega) (by decide) $$ H
  ihave ⟨H12, H⟩ := xcp_zp (b := J + 328#64) 8 112 (by bv_omega) (by decide) $$ H
  ihave ⟨H13, H⟩ := xcp_zp (b := J + 336#64) 8 104 (by bv_omega) (by decide) $$ H
  ihave ⟨H14, H⟩ := xcp_zp (b := J + 344#64) 8 96 (by bv_omega) (by decide) $$ H
  ihave ⟨H15, H⟩ := xcp_zp (b := J + 345#64) 1 95 (by bv_omega) (by decide) $$ H
  ihave ⟨HP, H⟩ := (bytesAt_replicate_add _ 7 88).1 $$ H
  ihave HP := anyBytes_of (n := 7) (by simp) $$ HP
  ihave H := bytesAt_mv (b := J + 352#64) (by bv_omega) $$ H
  ihave ⟨H16, H⟩ := xcp_zp (b := J + 360#64) 8 80 (by bv_omega) (by decide) $$ H
  ihave ⟨H17, H⟩ := xcp_zp (b := J + 368#64) 8 72 (by bv_omega) (by decide) $$ H
  ihave ⟨H18, H⟩ := xcp_zp (b := J + 376#64) 8 64 (by bv_omega) (by decide) $$ H
  ihave ⟨H19, H⟩ := xcp_zp (b := J + 377#64) 1 63 (by bv_omega) (by decide) $$ H
  ihave ⟨H20, H⟩ := xcp_zp (b := J + 378#64) 1 62 (by bv_omega) (by decide) $$ H
  ihave ⟨HQ, H⟩ := (bytesAt_replicate_add _ 2 60).1 $$ H
  ihave HQ := anyBytes_of (n := 2) (by simp) $$ HQ
  ihave H := bytesAt_mv (b := J + 380#64) (by bv_omega) $$ H
  ihave ⟨H21, H⟩ := xcp_zp (b := J + 384#64) 4 56 (by bv_omega) (by decide) $$ H
  ihave ⟨H22, H⟩ := xcp_zp (b := J + 392#64) 8 48 (by bv_omega) (by decide) $$ H
  ihave ⟨H23, H⟩ := xcp_zp (b := J + 400#64) 8 40 (by bv_omega) (by decide) $$ H
  ihave ⟨H24, H⟩ := xcp_zp (b := J + 404#64) 4 36 (by bv_omega) (by decide) $$ H
  ihave ⟨H25, H⟩ := (bytesAt_replicate_add _ 4 32).1 $$ H
  ihave H := bytesAt_mv (b := J + 408#64) (by bv_omega) $$ H
  iframe

/-- The `struct J` at `J` after the `xmalloc`s holds `initState i`. -/
theorem xcp_st_init {J pmp ps pq pl : Addr} {i : Jit.JIn} (hms : i.fc.maxStack ≤ 30001)
    (hnl : i.fc.nlocals ≤ 65535) :
    ptsN (J + 8#64) (.own 1) rwPerm 8 0 ∗ ptsN (J + 16#64) (.own 1) rwPerm 4 0 ∗
    ptsN (J + 20#64) (.own 1) rwPerm 4 0 ∗ ptsN (J + 24#64) (.own 1) rwPerm 8 pmp ∗
    mblock pmp (4 * i.fc.len) (List.replicate (4 * i.fc.len) 0) ∗
    ptsN (J + 32#64) (.own 1) rwPerm 8 0 ∗ ptsN (J + 40#64) (.own 1) rwPerm 4 0 ∗
    ptsN (J + 44#64) (.own 1) rwPerm 4 0 ∗ ptsN (J + 48#64) (.own 1) rwPerm 4 0 ∗
    ptsN (J + 52#64) (.own 1) rwPerm 4 0 ∗ bytesAt (J + 56#64) rwPerm (List.replicate 256 0) ∗
    ptsN (J + 312#64) (.own 1) rwPerm 4 0 ∗ ptsN (J + 316#64) (.own 1) rwPerm 4 0 ∗
    ptsN (J + 320#64) (.own 1) rwPerm 8 ps ∗ ptsN (J + 328#64) (.own 1) rwPerm 8 pq ∗
    ptsN (J + 336#64) (.own 1) rwPerm 8 pl ∗
    mblock ps i.fc.maxStack (List.replicate i.fc.maxStack 0) ∗
    mblock pq (4 * i.fc.maxStack) (List.replicate (4 * i.fc.maxStack) 0) ∗
    mblock pl (max i.fc.nlocals 1) (List.replicate (max i.fc.nlocals 1) 0) ∗
    ptsN (J + 344#64) (.own 1) rwPerm 1 0 ⊢ xjSt J pmp (Jit.initState i) := by
  iintro ⟨B8, B16, B20, P24, Mp, F32, F40, F44, D48, D52, Gs, G312, G316, T320, T328, T336, Ms, Mq, Ml, Fl⟩
  unfold xjSt
  simp only [Jit.initState]
  isplitr
  · ipureintro; simp
  isplitl [B8 B16 B20]
  · unfold xjBuf
    iexists 0, 0
    isplitr
    · ipureintro; simp
    iframe B8; iframe B16; iframe B20; iapply gbuf_nil0
  isplitl [P24 Mp]
  · unfold xjPcMap
    iframe P24
    rw [List.length_replicate, xcp_i32z]
    iexact Mp
  isplitl [F32 F40 F44]
  · unfold xjFix
    iexists 0, 0
    isplitr
    · ipureintro; simp
    iframe F32; iframe F40; iframe F44
    simp only [Nat.mul_zero, xjFixW, List.flatMap_nil, xjI32, List.flatMap_nil, List.map_nil]
    iapply gbuf_nil0
  isplitl [D48 D52]
  · unfold xjDE
    iframe D48; iexact D52
  isplitl [Gs G312 G316]
  · unfold xjGuards
    iexists List.replicate 64 0
    isplitr
    · ipureintro; simp
    rw [← xcp_zeros 64]
    iframe Gs; iframe G312; iexact G316
  isplitl [T320 T328 T336 Ms Mq Ml]
  · unfold xjTypes
    iexists ps, pq, pl
    isplitr
    · ipureintro
      have h1 : 1 ≤ max i.fc.nlocals 1 := Nat.le_max_right _ _
      have h2 : max i.fc.nlocals 1 ≤ 65535 := Nat.max_le.2 ⟨hnl, by omega⟩
      refine ⟨by simp, by simp; omega, by simpa using h1, by simp; omega, ?_, ?_, ?_⟩ <;> intro t ht <;>
        simp only [List.length_replicate, List.mem_replicate] at ht ⊢ <;> omega
    iframe T320; iframe T328; iframe T336
    rw [List.length_replicate, List.length_replicate, List.length_replicate, xcp_b8z, xcp_b8z, xcp_i32z]
    iframe Ms; iframe Mq; iexact Ml
  · unfold xjFailed
    simp only [Bool.false_eq_true, if_false]
    iexact Fl

/-- The loop-fact fields after the `memset` of `head`. -/
theorem xcp_lp_init {e : XGEnv} {nf : List (BitVec 64)} {fl : BitVec 8} (hnf : nf.length = e.fi.fc.len)
    (hhl : e.i.fc.len = e.fi.fc.len) :
    ptsN (e.j + 352#64) (.own 1) rwPerm 8 e.lfp ∗ mblock e.lfp (8 * e.i.lf.length) (wordsBytes e.i.lf) ∗
    ptsN (e.j + 360#64) (.own 1) rwPerm 8 e.nfp ∗ mblock e.nfp (8 * nf.length) (wordsBytes nf) ∗
    ptsN (e.j + 368#64) (.own 1) rwPerm 8 e.hdp ∗
    mblock e.hdp (4 * e.i.fc.len) (List.replicate (4 * e.i.fc.len) 0xff) ∗
    ptsN (e.j + 376#64) (.own 1) rwPerm 1 fl ⊢ xjLoop e (Jit.initState e.i).head := by
  iintro ⟨L, Lm, N, Nm, H, Hm, F⟩
  unfold xjLoop
  iexists nf, fl
  isplitr
  · ipureintro
    refine ⟨hnf, fun v hv => ?_⟩
    simp only [Jit.initState, List.mem_replicate] at hv; omega
  simp only [Jit.initState, List.length_replicate, xcp_i32m]
  iframe

/-- The virtual operand stack fields after the `xmalloc`s and `memset`s of `pkind`/`parg`. -/
theorem xcp_virt_init {e : XGEnv} {pk pa : Addr} :
    ptsN (e.j + 377#64) (.own 1) rwPerm 1 0 ∗ ptsN (e.j + 380#64) (.own 1) rwPerm 4 0 ∗
    ptsN (e.j + 384#64) (.own 1) rwPerm 8 pk ∗
    mblock pk (max e.i.fc.maxStack 1) (List.replicate (max e.i.fc.maxStack 1) 0) ∗
    ptsN (e.j + 392#64) (.own 1) rwPerm 8 pa ∗
    mblock pa (8 * max e.i.fc.maxStack 1) (List.replicate (8 * max e.i.fc.maxStack 1) 0) ∗
    ptsN (e.j + 400#64) (.own 1) rwPerm 4 0 ∗ bytesAt (e.j + 404#64) rwPerm (List.replicate 4 0) ∗
    bytesAt (e.j + 408#64) rwPerm (List.replicate 32 0) ⊢ xjVirt e (Jit.initState e.i) := by
  iintro ⟨V377, V380, V384, Vpk, V392, Vpa, V400, V404, V408⟩
  iexists pk, pa
  simp only [Jit.initState, List.length_replicate, xcp_b8z, Bool.false_eq_true, if_false]
  rw [← xjt_rep_words _ 0 0 (by decide), show Jit.NPOOL = 4 from rfl,
    ← xjt_rep_words 4 0 0 (by decide)]
  iframe
  ipureintro
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [List.mem_replicate, List.getD_eq_getElem?_getD, List.getElem?_replicate, Jit.P_LOCAL, Jit.NPOOL]
  · intro k; split <;> simp
  · intro k; rcases k with _ | _ | _ | _ | k <;> simp

/-- The part of the runtime's world `compile_pass` uses while compiling (`xjOs`) and the type
feedback of the function, out of the world. -/
theorem xcp_rtW [HG : HeapGS] {p : Addr} {fi : FnInfo} :
    ⊢ □ objAt p (.fn fi) -∗ rtWorld -∗ ∃ (os : OS) (fb : List Byte), ⌜fb.length = fi.fc.len⌝ ∗ xjOs os ∗
      bytesQ fi.fbP (.own 1) rwPerm fb ∗
      (∀ os', xjOs os' -∗ bytesQ fi.fbP (.own 1) rwPerm fb -∗ rtWorld) := by
  iintro #Ho HW
  unfold objAt
  icases Ho with ⟨-, #Hty, -⟩
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
  ihave ⟨Hb, Hcl⟩ := heap_open $$ HH Hty
  simp only [objBody]
  icases Hb with ⟨Hb, Hi⟩
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j, %nj, %hfb, Hfb, Hc, Hl, Hd', Hj, #Hjo, Hn, #Hcs⟩
  iexists os, fb
  iframe Hfb
  isplitr
  · ipureintro; exact hfb
  unfold xjOs
  iframe Hos HS He HA
  iintro %os' ⟨Hos, HS, He, HA⟩ Hfb
  ihave HH := Hcl $$ [Hfb Hc Hl Hd' Hj Hn Hi]
  · iframe Hi
    iexists fb, calls, loops, deopts, j, nj
    iframe; isplitr; · ipureintro; exact hfb
    isplitr; · iexact Hjo
    iexact Hcs
  iexists os'; iframe

/-- `failed`, read and given back. -/
theorem xcp_failed {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ xjFailed e.j s.failed ∗ (xjFailed e.j s.failed -∗ xgW e n sp s) := by
  unfold xgW xgR xjSt
  iintro ⟨%h, Hs, Hos, ⟨%hf, Hb, Hp, Hx, Hd, Hg, Ht, Hf⟩, Hrest⟩
  iframe Hf
  iintro Hf
  isplitr; · ipureintro; exact h
  iframe
  ipureintro; exact hf

/-- The `struct J`'s fields that `compile_pass`'s tail does not read or free (any contents). -/
def xcpJ (J : Addr) : IP := iprop(
  anyBytes (J + 20#64) 4 ∗ anyBytes (J + 40#64) 4 ∗ anyBytes (J + 44#64) 4 ∗ anyBytes (J + 48#64) 4 ∗
  anyBytes (J + 52#64) 4 ∗ anyBytes (J + 56#64) 256 ∗ anyBytes (J + 312#64) 4 ∗
  anyBytes (J + 376#64) 1 ∗ anyBytes (J + 377#64) 1 ∗ anyBytes (J + 380#64) 4 ∗ anyBytes (J + 400#64) 4 ∗
  anyBytes (J + 404#64) 4 ∗ anyBytes (J + 408#64) 32)

theorem xcp_pts_any {a : Addr} {n : Nat} {w : BitVec (8 * n)} : ptsN a (.own 1) rwPerm n w ⊢ anyBytes a n := by
  rw [ptsN_eq_bytes]; exact anyBytes_of (bytesOf_length _ _)

theorem xcp_ex_any {a : Addr} {n : Nat} : (∃ w : BitVec (8 * n), ptsN a (.own 1) rwPerm n w) ⊢ anyBytes a n := by
  iintro ⟨%w, H⟩; iapply xcp_pts_any $$ H

theorem xcp_any_app {a b : Addr} (n m : Nat) (hb : b = a + BitVec.ofNat 64 n) :
    anyBytes a n ∗ anyBytes b m ⊢ anyBytes a (n + m) := by
  unfold anyBytes
  iintro ⟨⟨%bs, %h1, H1⟩, ⟨%cs, %h2, H2⟩⟩
  iexists bs ++ cs
  isplitr; · ipureintro; simp [h1, h2]
  iapply (bytesQ_append bs cs a).2
  iframe H1; rw [h1, ← hb]; iexact H2

theorem xcp_gbuf_fr {p : Addr} {cap : Nat} {bs : List Byte} : gbuf p cap bs ⊢ freeable p := by
  unfold gbuf
  iintro ⟨%rest, -, (%h | Hm)⟩
  · iexists 0, []; ileft; ipureintro; exact h.1
  · iapply mblock_freeable $$ Hm

/-- The tail's view of the final state `s` (with the world `e.os`): the fields it reads and the
blocks it frees. -/
theorem xcp_open {e : XGEnv} {s : Jit.JS} :
    xgR e s ⊢ ⌜XTL e.i s ∧ s.buf.length < 2 ^ 29⌝ ∗ xjOs e.os ∗ bytesQ e.fi.fbP (.own 1) rwPerm e.i.fb ∗
      mblock e.lfp (8 * e.i.lf.length) (wordsBytes e.i.lf) ∗
      (∃ nf : List (BitVec 64), ⌜nf.length = e.fi.fc.len⌝ ∗ mblock e.nfp (8 * nf.length) (wordsBytes nf)) ∗
      xcpJ e.j ∗ ptsN e.j (.own 1) rwPerm 8 e.fp ∗
      (∃ b : Addr, ptsN (e.j + 8#64) (.own 1) rwPerm 8 b ∗ freeable b) ∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) ∗
      ptsN (e.j + 24#64) (.own 1) rwPerm 8 e.pmp ∗
      mblock e.pmp (4 * s.pcMap.length) (xjI32 (s.pcMap.map (BitVec.ofInt 32))) ∗
      (∃ x : Addr, ptsN (e.j + 32#64) (.own 1) rwPerm 8 x ∗ freeable x) ∗
      ptsN (e.j + 316#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.nguardsTotal) ∗
      (∃ x : Addr, ptsN (e.j + 320#64) (.own 1) rwPerm 8 x ∗ freeable x) ∗
      (∃ x : Addr, ptsN (e.j + 328#64) (.own 1) rwPerm 8 x ∗ freeable x) ∗
      (∃ x : Addr, ptsN (e.j + 336#64) (.own 1) rwPerm 8 x ∗ freeable x) ∗
      xjFailed e.j s.failed ∗ ptsN (e.j + 352#64) (.own 1) rwPerm 8 e.lfp ∗
      ptsN (e.j + 360#64) (.own 1) rwPerm 8 e.nfp ∗ ptsN (e.j + 368#64) (.own 1) rwPerm 8 e.hdp ∗
      freeable e.hdp ∗ (∃ x : Addr, ptsN (e.j + 384#64) (.own 1) rwPerm 8 x ∗ freeable x) ∗
      (∃ x : Addr, ptsN (e.j + 392#64) (.own 1) rwPerm 8 x ∗ freeable x) := by
  unfold xgR xjSt xjBuf xjPcMap xjFix xjDE xjGuards xjTypes xjLoop xjVirt
  iintro ⟨Hos, ⟨-, ⟨%b, %cap, %⟨-, hbl⟩, B8, B16, B20, Bg⟩, ⟨P24, Pm⟩, ⟨%x, %cx, -, F32, F40, F44, Fg⟩,
    ⟨D48, D52⟩, ⟨%vs, %⟨-, hvs, -⟩, G56, G312, G316⟩, ⟨%ps, %pq, %pl, -, T320, T328, T336, Ms, Mq, Ml⟩, Hf⟩,
    Hfn, ⟨%nf, %fl, %⟨hnf, -⟩, L352, Lm, L360, Nm, L368, Hm, L376⟩, Hfb,
    ⟨%pk, %pa, %⟨-, -, -, -, hspk, hspa, -⟩, V377, V380, V384, Vpk, V392, Vpa, V400, V404, V408⟩, %hx⟩
  isplitr; · ipureintro; exact ⟨hx, hbl⟩
  iframe Hos Hfb Lm Hfn B16 P24 Pm G316 Hf L352 L360 L368
  isplitl [Nm]
  · iexists nf; iframe; ipureintro; exact hnf
  isplitl [B20 F40 F44 D48 D52 G56 G312 L376 V377 V380 V400 V404 V408]
  · unfold xcpJ
    ihave B20 := xcp_pts_any $$ B20
    ihave F40 := xcp_pts_any $$ F40
    ihave F44 := xcp_pts_any $$ F44
    ihave D48 := xcp_pts_any $$ D48
    ihave D52 := xcp_pts_any $$ D52
    ihave G312 := xcp_pts_any $$ G312
    ihave L376 := xcp_pts_any $$ L376
    ihave G56 := anyBytes_of (n := 256) (by rw [xg_i32_len, hvs]) $$ G56
    ihave V377 := xcp_pts_any $$ V377
    ihave V380 := xcp_pts_any $$ V380
    ihave V400 := xcp_pts_any $$ V400
    ihave V404 := anyBytes_of (n := 4) (by rw [List.length_map, hspk]; rfl) $$ V404
    ihave V408 := anyBytes_of (n := 32) (by rw [wordsBytes_length, hspa]; rfl) $$ V408
    iframe
  ihave Bg := xcp_gbuf_fr $$ Bg
  ihave Fg := xcp_gbuf_fr $$ Fg
  ihave Ms := mblock_freeable $$ Ms
  ihave Mq := mblock_freeable $$ Mq
  ihave Ml := mblock_freeable $$ Ml
  ihave Hm := mblock_freeable $$ Hm
  ihave Vpk := mblock_freeable $$ Vpk
  ihave Vpa := mblock_freeable $$ Vpa
  isplitl [B8 Bg]; · iexists b; iframe
  isplitl [F32 Fg]; · iexists x; iframe
  isplitl [T320 Ms]; · iexists ps; iframe
  isplitl [T328 Mq]; · iexists pq; iframe
  isplitl [T336 Ml]; · iexists pl; iframe
  isplitl [Hm]; · iexact Hm
  isplitl [V384 Vpk]; · iexists pk; iframe
  iexists pa; iframe

theorem xcp_any_slots {a : Addr} {k : Nat} : anyBytes a (8 * k) ⊢ slots a k := by
  unfold anyBytes
  iintro ⟨%bs, %hbs, H⟩
  iapply bytes_slots k a bs hbs $$ H

set_option maxHeartbeats 8000000 in
/-- The `struct J` is 55 stack slots again. -/
theorem xcp_jslots {J : Addr} :
    xcpJ J ∗ anyBytes (J + 345#64) 7 ∗ anyBytes (J + 378#64) 2 ∗ anyBytes J 8 ∗ anyBytes (J + 8#64) 8 ∗
    anyBytes (J + 16#64) 4 ∗ anyBytes (J + 24#64) 8 ∗ anyBytes (J + 32#64) 8 ∗ anyBytes (J + 316#64) 4 ∗
    anyBytes (J + 320#64) 8 ∗ anyBytes (J + 328#64) 8 ∗ anyBytes (J + 336#64) 8 ∗ anyBytes (J + 344#64) 1 ∗
    anyBytes (J + 352#64) 8 ∗ anyBytes (J + 360#64) 8 ∗ anyBytes (J + 368#64) 8 ∗ anyBytes (J + 384#64) 8 ∗
    anyBytes (J + 392#64) 8 ⊢ slots J 55 := by
  unfold xcpJ
  iintro ⟨⟨H20, H40, H44, H48, H52, H56, H312, H376, H377, H380, H400, H404, H408⟩, H345, H378, H, H8, H16, H24,
    H32, H316, H320, H328, H336, H344, H352, H360, H368, H384, H392⟩
  ihave H := xcp_any_app (a := J) (b := J + 8#64) 8 8 (by bv_omega) $$ [H H8]; · iframe H H8
  ihave H := xcp_any_app (a := J) (b := J + 16#64) 16 4 (by bv_omega) $$ [H H16]; · iframe H H16
  ihave H := xcp_any_app (a := J) (b := J + 20#64) 20 4 (by bv_omega) $$ [H H20]; · iframe H H20
  ihave H := xcp_any_app (a := J) (b := J + 24#64) 24 8 (by bv_omega) $$ [H H24]; · iframe H H24
  ihave H := xcp_any_app (a := J) (b := J + 32#64) 32 8 (by bv_omega) $$ [H H32]; · iframe H H32
  ihave H := xcp_any_app (a := J) (b := J + 40#64) 40 4 (by bv_omega) $$ [H H40]; · iframe H H40
  ihave H := xcp_any_app (a := J) (b := J + 44#64) 44 4 (by bv_omega) $$ [H H44]; · iframe H H44
  ihave H := xcp_any_app (a := J) (b := J + 48#64) 48 4 (by bv_omega) $$ [H H48]; · iframe H H48
  ihave H := xcp_any_app (a := J) (b := J + 52#64) 52 4 (by bv_omega) $$ [H H52]; · iframe H H52
  ihave H := xcp_any_app (a := J) (b := J + 56#64) 56 256 (by bv_omega) $$ [H H56]; · iframe H H56
  ihave H := xcp_any_app (a := J) (b := J + 312#64) 312 4 (by bv_omega) $$ [H H312]; · iframe H H312
  ihave H := xcp_any_app (a := J) (b := J + 316#64) 316 4 (by bv_omega) $$ [H H316]; · iframe H H316
  ihave H := xcp_any_app (a := J) (b := J + 320#64) 320 8 (by bv_omega) $$ [H H320]; · iframe H H320
  ihave H := xcp_any_app (a := J) (b := J + 328#64) 328 8 (by bv_omega) $$ [H H328]; · iframe H H328
  ihave H := xcp_any_app (a := J) (b := J + 336#64) 336 8 (by bv_omega) $$ [H H336]; · iframe H H336
  ihave H := xcp_any_app (a := J) (b := J + 344#64) 344 1 (by bv_omega) $$ [H H344]; · iframe H H344
  ihave H := xcp_any_app (a := J) (b := J + 345#64) 345 7 (by bv_omega) $$ [H H345]; · iframe H H345
  ihave H := xcp_any_app (a := J) (b := J + 352#64) 352 8 (by bv_omega) $$ [H H352]; · iframe H H352
  ihave H := xcp_any_app (a := J) (b := J + 360#64) 360 8 (by bv_omega) $$ [H H360]; · iframe H H360
  ihave H := xcp_any_app (a := J) (b := J + 368#64) 368 8 (by bv_omega) $$ [H H368]; · iframe H H368
  ihave H := xcp_any_app (a := J) (b := J + 376#64) 376 1 (by bv_omega) $$ [H H376]; · iframe H H376
  ihave H := xcp_any_app (a := J) (b := J + 377#64) 377 1 (by bv_omega) $$ [H H377]; · iframe H H377
  ihave H := xcp_any_app (a := J) (b := J + 378#64) 378 2 (by bv_omega) $$ [H H378]; · iframe H H378
  ihave H := xcp_any_app (a := J) (b := J + 380#64) 380 4 (by bv_omega) $$ [H H380]; · iframe H H380
  ihave H := xcp_any_app (a := J) (b := J + 384#64) 384 8 (by bv_omega) $$ [H H384]; · iframe H H384
  ihave H := xcp_any_app (a := J) (b := J + 392#64) 392 8 (by bv_omega) $$ [H H392]; · iframe H H392
  ihave H := xcp_any_app (a := J) (b := J + 400#64) 400 4 (by bv_omega) $$ [H H400]; · iframe H H400
  ihave H := xcp_any_app (a := J) (b := J + 404#64) 404 4 (by bv_omega) $$ [H H404]; · iframe H H404
  ihave H := xcp_any_app (a := J) (b := J + 408#64) 408 32 (by bv_omega) $$ [H H408]; · iframe H H408
  iapply xcp_any_slots (k := 55) $$ H

section
variable [HG : HeapGS] [SafeJIT.Holds memset_spec.Stmt]

/-- `memset` on a `malloc`ed block of `n` bytes, the return address at `T`. -/
theorem xcp_ms {E : CoPset} {Φ : Byte → IP} {f : Regs} {T ra : Addr} {q : Addr} {n : Nat} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40ad30#64) (h4 : (f .GPR)[4]! = T) (h7 : (f .GPR)[7]! = q)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    ⊢ textCode -∗ mblock q n bs -∗ bytesAt T rwPerm (bytesOf 8 ra) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = ra ∧ ∃ r1 r2 r7 r8 : BitVec 64,
          f' .GPR = (((((((f .GPR).set! 0 q).set! 1 r1).set! 2 r2).set! 7 r7).set! 8 r8).set! 4 (T + 8))⌝ -∗
        mblock q n (List.replicate n ((f .GPR)[6]!.extractLsb' 0 8)) -∗
        ptsN T (.own 1) rwPerm 8 ra -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Ht Hm H0 K
  ihave ⟨%hl, Hb, Kb⟩ := xjt_mb $$ Hm
  rw [bytesOf_qword]
  have M := memset_spec (E := E) (Φ := Φ) (bs := bs) (ra := ra) (dq' := .own 1) (pd := rwPerm) (pm' := rwPerm)
    hcfg (by rw [hrip]; try rfl) (by rw [h2, hl]; simp; omega) ⟨rfl, rfl⟩ rfl
  unfold memsetK at M
  rw [h7, h4, hl] at M
  iapply M $$ Ht Hb H0
  iintro %f2 %⟨hc2, hr2, r1, r2, r7, r8, hg2⟩ Hb H0
  ihave Hm := Kb $$ %_ %(by simp) Hb
  rw [← bytesOf_qword, ← ptsN_eq_bytes]
  iapply K $$ %f2 %⟨hc2, hr2, r1, r2, r7, r8, by rw [hg2]⟩ Hm H0

end

end SafeJIT.X86.Sep.XCp
