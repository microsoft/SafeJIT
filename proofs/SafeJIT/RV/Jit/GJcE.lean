import SafeJIT.RV.Jit.GJc

/-! # `jit_compile`: the entry (frame, `memset` of `struct J`, the allocations, `forget_all`, the
prologue) and the whole function -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS] [GDeps]

theorem zsplit (a b : Addr) (m k : Nat) (hb : b = a + BitVec.ofNat 64 m) :
    bytesAt a rwPerm (List.replicate (m + k) 0) ⊢
      bytesAt a rwPerm (List.replicate m 0) ∗ bytesAt b rwPerm (List.replicate k 0) :=
  hb ▸ (bytesAt_replicate_add a m k).1

theorem z8 (a : Addr) : bytesAt a rwPerm (List.replicate 8 0) ⊢ ptsN a (.own 1) rwPerm 8 0 := by
  rw [ptsN_eq_bytes]; exact .rfl

theorem z4 (a : Addr) : bytesAt a rwPerm (List.replicate 4 0) ⊢ ptsN a (.own 1) rwPerm 4 0 := by
  rw [ptsN_eq_bytes]; exact .rfl

theorem z1 (a : Addr) : bytesAt a rwPerm (List.replicate 1 0) ⊢ ptsN a (.own 1) rwPerm 1 0 := by
  rw [ptsN_eq_bytes]; exact .rfl

/-- The `struct J` at `j` after `memset(j, 0, sizeof *j)`: an empty buffer, no fixups and
guards, `failed` clear, the virtual stack empty, and the pointer fields (`fn`, `pc_map`, `stype`,
`ssrc`, `ltype`, `pkind`, `parg`) still to be set. -/
theorem jz_split (j : Addr) :
    bytesAt j rwPerm (List.replicate 480 0) ⊢
      ptsN j (.own 1) rwPerm 8 0 ∗ jBuf j [] ∗ ptsN (j + 24#64) (.own 1) rwPerm 8 0 ∗ jFix j [] ∗
      jDE j 0 0 ∗ jGuards j [] 0 ∗ ptsN (j + 320#64) (.own 1) rwPerm 8 0 ∗
      ptsN (j + 328#64) (.own 1) rwPerm 8 0 ∗ ptsN (j + 336#64) (.own 1) rwPerm 8 0 ∗
      jFailed j false ∗ ptsN (j + 345#64) (.own 1) rwPerm 1 0 ∗ anyBytes (j + 346#64) 2 ∗
      ptsN (j + 348#64) (.own 1) rwPerm 4 0 ∗ ptsN (j + 352#64) (.own 1) rwPerm 8 0 ∗
      ptsN (j + 360#64) (.own 1) rwPerm 8 0 ∗ ptsN (j + 368#64) (.own 1) rwPerm 4 0 ∗
      bytesAt (j + 372#64) rwPerm (List.replicate 8 0) ∗ anyBytes (j + 380#64) 4 ∗
      bytesAt (j + 384#64) rwPerm (List.replicate 64 0) ∗ ptsN (j + 448#64) (.own 1) rwPerm 8 0 ∗
      ptsN (j + 456#64) (.own 1) rwPerm 8 0 ∗ ptsN (j + 464#64) (.own 1) rwPerm 8 0 ∗
      ptsN (j + 472#64) (.own 1) rwPerm 1 0 ∗ anyBytes (j + 473#64) 7 := by
  iintro H
  ihave ⟨H0, H⟩ := zsplit j (j + 8#64) 8 472 rfl $$ H
  ihave ⟨H8, H⟩ := zsplit _ (j + 16#64) 8 464 (by bv_omega) $$ H
  ihave ⟨H16, H⟩ := zsplit _ (j + 20#64) 4 460 (by bv_omega) $$ H
  ihave ⟨H20, H⟩ := zsplit _ (j + 24#64) 4 456 (by bv_omega) $$ H
  ihave ⟨H24, H⟩ := zsplit _ (j + 32#64) 8 448 (by bv_omega) $$ H
  ihave ⟨H32, H⟩ := zsplit _ (j + 40#64) 8 440 (by bv_omega) $$ H
  ihave ⟨H40, H⟩ := zsplit _ (j + 44#64) 4 436 (by bv_omega) $$ H
  ihave ⟨H44, H⟩ := zsplit _ (j + 48#64) 4 432 (by bv_omega) $$ H
  ihave ⟨H48, H⟩ := zsplit _ (j + 52#64) 4 428 (by bv_omega) $$ H
  ihave ⟨H52, H⟩ := zsplit _ (j + 56#64) 4 424 (by bv_omega) $$ H
  ihave ⟨H56, H⟩ := zsplit _ (j + 312#64) 256 168 (by bv_omega) $$ H
  ihave ⟨H312, H⟩ := zsplit _ (j + 316#64) 4 164 (by bv_omega) $$ H
  ihave ⟨H316, H⟩ := zsplit _ (j + 320#64) 4 160 (by bv_omega) $$ H
  ihave ⟨H320, H⟩ := zsplit _ (j + 328#64) 8 152 (by bv_omega) $$ H
  ihave ⟨H328, H⟩ := zsplit _ (j + 336#64) 8 144 (by bv_omega) $$ H
  ihave ⟨H336, H⟩ := zsplit _ (j + 344#64) 8 136 (by bv_omega) $$ H
  ihave ⟨H344, H⟩ := zsplit _ (j + 345#64) 1 135 (by bv_omega) $$ H
  ihave ⟨H345, H⟩ := zsplit _ (j + 346#64) 1 134 (by bv_omega) $$ H
  ihave ⟨H346, H⟩ := zsplit _ (j + 348#64) 2 132 (by bv_omega) $$ H
  ihave ⟨H348, H⟩ := zsplit _ (j + 352#64) 4 128 (by bv_omega) $$ H
  ihave ⟨H352, H⟩ := zsplit _ (j + 360#64) 8 120 (by bv_omega) $$ H
  ihave ⟨H360, H⟩ := zsplit _ (j + 368#64) 8 112 (by bv_omega) $$ H
  ihave ⟨H368, H⟩ := zsplit _ (j + 372#64) 4 108 (by bv_omega) $$ H
  ihave ⟨H372, H⟩ := zsplit _ (j + 380#64) 8 100 (by bv_omega) $$ H
  ihave ⟨H380, H⟩ := zsplit _ (j + 384#64) 4 96 (by bv_omega) $$ H
  ihave ⟨H384, H⟩ := zsplit _ (j + 448#64) 64 32 (by bv_omega) $$ H
  ihave ⟨H448, H⟩ := zsplit _ (j + 456#64) 8 24 (by bv_omega) $$ H
  ihave ⟨H456, H⟩ := zsplit _ (j + 464#64) 8 16 (by bv_omega) $$ H
  ihave ⟨H464, H⟩ := zsplit _ (j + 472#64) 8 8 (by bv_omega) $$ H
  ihave ⟨H472, H⟩ := zsplit _ (j + 473#64) 1 7 (by bv_omega) $$ H
  ihave H448 := z8 _ $$ H448
  ihave H456 := z8 _ $$ H456
  ihave H464 := z8 _ $$ H464
  ihave H472 := z1 _ $$ H472
  ihave H0 := z8 _ $$ H0
  ihave H8 := z8 _ $$ H8
  ihave H16 := z4 _ $$ H16
  ihave H20 := z4 _ $$ H20
  ihave H24 := z8 _ $$ H24
  ihave H32 := z8 _ $$ H32
  ihave H40 := z4 _ $$ H40
  ihave H44 := z4 _ $$ H44
  ihave H48 := z4 _ $$ H48
  ihave H52 := z4 _ $$ H52
  ihave H312 := z4 _ $$ H312
  ihave H316 := z4 _ $$ H316
  ihave H320 := z8 _ $$ H320
  ihave H328 := z8 _ $$ H328
  ihave H336 := z8 _ $$ H336
  ihave H344 := z1 _ $$ H344
  ihave H345 := z1 _ $$ H345
  ihave H348 := z4 _ $$ H348
  ihave H352 := z8 _ $$ H352
  ihave H360 := z8 _ $$ H360
  ihave H368 := z4 _ $$ H368
  iframe H0 H24 H320 H328 H336 H345 H348 H352 H360 H368 H372 H384 H448 H456 H464 H472
  isplitl [H8 H16 H20]
  · unfold jBuf; iexists 0#64, 0, []
    isplitr
    · ipureintro; simp [codeBytes]
    iframe H8 H16 H20; ileft; ipureintro; exact ⟨rfl, rfl⟩
  isplitl [H32 H40 H44]
  · unfold jFix; iexists 0#64, 0, []
    isplitr
    · ipureintro; simp [codeBytes, fixWords]
    iframe H32 H40 H44; ileft; ipureintro; exact ⟨rfl, by simp [codeBytes, fixWords]⟩
  isplitl [H48 H52]
  · unfold jDE; iframe H48 H52
  isplitl [H56 H312 H316]
  · unfold jGuards; iexists List.replicate 64 0
    isplitr
    · ipureintro; simp
    rw [codeBytes_zeros]; iframe H56 H312 H316
  isplitl [H344]
  · unfold jFailed; simp only [Bool.false_eq_true, if_false]; iexact H344
  isplitl [H346]
  · iapply anyBytes_of (ws := List.replicate 2 0) (by simp); iexact H346
  isplitl [H380]
  · iapply anyBytes_of (ws := List.replicate 4 0) (by simp); iexact H380
  iapply anyBytes_of (ws := List.replicate 7 0) (by simp); iexact H

omit G in
theorem wb_zero : ∀ k, wordsBytes (List.replicate k (0 : BitVec 64)) = List.replicate (8 * k) 0
  | 0 => rfl
  | k + 1 => by
    rw [wordsBytes_replicate_succ, wb_zero k, show bytesOf 8 (0 : BitVec 64) = List.replicate 8 0 by rfl,
      List.replicate_append_replicate]; congr 1; omega

/-- The virtual stack of `initState`, from the zeroed fields and the fresh `pkind`/`parg` blocks. -/
theorem jVirt_init {j pk pa : Addr} {ms : Nat} (h0 : 1 ≤ ms) (h1 : ms < 2 ^ 28) :
    ptsN (j + 345#64) (.own 1) rwPerm 1 0 ∗ ptsN (j + 348#64) (.own 1) rwPerm 4 0 ∗
    ptsN (j + 352#64) (.own 1) rwPerm 8 pk ∗ ptsN (j + 360#64) (.own 1) rwPerm 8 pa ∗
    mblock pk ms (List.replicate ms 0) ∗ mblock pa (8 * ms) (List.replicate (8 * ms) 0) ∗
    ptsN (j + 368#64) (.own 1) rwPerm 4 0 ∗ bytesAt (j + 372#64) rwPerm (List.replicate 8 0) ∗
    bytesAt (j + 384#64) rwPerm (List.replicate 64 0) ⊢
      jVirt j false 0 (List.replicate (max ms 1) 0) (List.replicate (max ms 1) 0) 0 (List.replicate 8 0)
        (List.replicate 8 0) := by
  iintro ⟨H345, H348, H352, H360, Mk, Ma, H368, H372, H384⟩
  rw [show max ms 1 = ms by omega]
  unfold jVirt
  iexists pk, pa
  simp only [List.length_replicate, List.map_replicate, wb_zero, Bool.false_eq_true, if_false,
    show BitVec.ofNat 8 0 = (0 : Byte) from rfl]
  isplitr
  · ipureintro
    refine ⟨by simp, by simp; omega, by simp, by simp, by decide, by decide, ?_, ?_, ?_, ?_⟩
    · intro t ht; simp [List.mem_replicate] at ht; omega
    · intro t ht; simp [List.mem_replicate] at ht; omega
    · intro k _; rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> decide
    · intro k _; rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> decide
  iframe H345 H352 H360 Mk Ma H372 H384
  isplitl [H348]
  · iexact H348
  iexact H368

omit G [GDeps] in
theorem sh3 {n : Nat} (h2 : n < 2 ^ 28) :
    BitVec.signExtend 64 (BitVec.ofNat 32 n) <<< 3#6 = BitVec.ofNat 64 (8 * n) := by
  rw [sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega

omit G [GDeps] in
theorem xm_ofNat {n : Nat} (h1 : 1 ≤ n) (h2 : n < 2 ^ 60) : xmSize (BitVec.ofNat 64 n) = n := by
  unfold xmSize; rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]; simp; omega

theorem fnRo_ww {fp : Addr} {fi : FnInfo} : fnRo fp fi ⊢ ⌜fi.fc.CodeWF ∧ fi.fc.WalkWF⌝ := by
  unfold fnRo
  iintro ⟨%h, -⟩
  ipureintro; exact ⟨h.1, h.2.2.2.2.2.2.1⟩


theorem jTypes_init' {j : Addr} {ms nl : Nat} (h1 : ms < 2 ^ 28) (h2 : nl < 2 ^ 28) :
    (∃ p : Addr, ptsN (j + 320#64) (.own 1) rwPerm 8 p ∗ mblock p ms (List.replicate ms 0)) ∗
    (∃ p : Addr, ptsN (j + 328#64) (.own 1) rwPerm 8 p ∗ mblock p (4 * ms) (List.replicate (4 * ms) 0)) ∗
    (∃ p : Addr, ptsN (j + 336#64) (.own 1) rwPerm 8 p ∗ mblock p (max nl 1) (List.replicate (max nl 1) 0)) ⊢
      jTypes j (List.replicate ms 0) (List.replicate ms 0) (List.replicate (max nl 1) 0) := by
  iintro ⟨⟨%a, Ha, Ma⟩, ⟨%b, Hb, Mb⟩, ⟨%c, Hc, Mc⟩⟩
  unfold jTypes
  iexists a, b, c
  simp only [List.length_replicate, List.map_replicate]
  rw [show BitVec.ofInt 32 0 = (0 : W) from rfl, codeBytes_zeros, show BitVec.ofNat 8 0 = (0 : Byte) from rfl]
  iframe Ha Hb Hc Ma Mb Mc
  ipureintro
  refine ⟨by simp, by simp; omega, by simp; omega, by simp; omega, ?_, ?_, ?_⟩
  · intro t ht; simp [List.mem_replicate] at ht; omega
  · intro t ht; simp [List.mem_replicate] at ht; omega
  · intro t ht; simp [List.mem_replicate] at ht; obtain ⟨-, rfl⟩ := ht; simp; omega

theorem jPcMap_init' {j : Addr} {n : Nat} :
    (∃ p : Addr, ptsN (j + 24#64) (.own 1) rwPerm 8 p ∗ mblock p (4 * n) (List.replicate (4 * n) 0)) ⊢
      jPcMap j (List.replicate n 0) := by
  iintro ⟨%a, Ha, Ma⟩
  unfold jPcMap
  iexists a
  simp only [List.length_replicate, List.map_replicate]
  rw [show BitVec.ofInt 32 0 = (0 : W) from rfl, codeBytes_zeros]
  iframe Ha Ma

omit G [GDeps] in
theorem codeBytes_ones (n : Nat) :
    codeBytes ((List.replicate n (-1 : Int)).map (BitVec.ofInt 32)) = List.replicate (4 * n) 255 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.map_cons, codeBytes, List.flatMap_cons, ← codeBytes, ih,
      show 4 * (n + 1) = 4 + 4 * n by omega, ← List.replicate_append_replicate]
    rfl

/-- The loop-fact fields after the entry of `compile_pass`: `lf`, `nf` from the caller, `head`
all `-1`. -/
theorem jLoop_init' {j pl pn ph : Addr} {i : JIn} {nf : List (BitVec 64)} {fl : BitVec 8}
    (hl : i.lf.length = i.fc.len) (hn : nf.length = i.fc.len) :
    ptsN (j + 448#64) (.own 1) rwPerm 8 pl ∗ mblock pl (8 * i.lf.length) (wordsBytes i.lf) ∗
    ptsN (j + 456#64) (.own 1) rwPerm 8 pn ∗ mblock pn (8 * nf.length) (wordsBytes nf) ∗
    ptsN (j + 464#64) (.own 1) rwPerm 8 ph ∗ mblock ph (4 * i.fc.len) (List.replicate (4 * i.fc.len) 255) ∗
    ptsN (j + 472#64) (.own 1) rwPerm 1 fl ⊢ jLoop j i pl pn (List.replicate i.fc.len (-1)) := by
  iintro ⟨H448, Ml, H456, Mn, H464, Mh, H472⟩
  unfold jLoop
  iexists ph, nf, fl
  rw [codeBytes_ones, List.length_replicate]
  iframe H448 Ml H456 Mn H464 Mh H472
  ipureintro
  refine ⟨hl, hn, by simp, ?_⟩
  intro v hv; simp [List.mem_replicate] at hv; omega

/-- The input of the compiler for `fi` with feedback `fb` and loop facts `lf`. -/
abbrev jcIn (fi : FnInfo) (fb : List Byte) (lf : List (BitVec 64)) : JIn :=
  { fc := fi.fc, consts := fi.consts, tgts := fi.tgts, fb := fb, ics := fi.icsP, lf := lf }

/-- The generator environment of `compile_pass` (`struct J` at `S + 32`). -/
def jcEnv (os : OS) (pm : Perm) (fi : FnInfo) (fb : List Byte) (lf : List (BitVec 64)) (S p lfp nfp : Addr)
    (hpm : pm.r = true) (hS : S.toNat % 16 = 0) (hfp : p.toNat % 8 = 0) (hfb : fb.length = fi.fc.len)
    (hnl : fi.fc.nlocals ≤ 65535) : GEnv :=
  { os := os, pm := pm, fi := fi, i := jcIn fi fb lf, j := S + 32#64, fp := p, fbp := fi.fbP,
    lfp := lfp, nfp := nfp,
    hfc := rfl, hpm := hpm, hj := by bv_omega, hfp := hfp, hfb := rfl, hfbl := hfb, hnl := hnl }

variable [HG : HeapGS] [Holds SafeJIT.Jit.jc_dbg.Stmt] [Holds SafeJIT.Jit.jc_fail.Stmt]

/-- The continuation of `compile_pass` called at `x` (with `k` more slots below its 174): the
loop facts `lf` and the next facts (any) are given back. -/
abbrev cpK (Φ : Byte → IP) (x f : Nat → BitVec 64) (p : Addr) (fi : FnInfo) (lf : List (BitVec 64))
    (lfp nfp : Addr) (k nj : Nat) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FAgS f f'⌝ -∗ jitOk p fi (x' 10) -∗
    mblock lfp (8 * lf.length) (wordsBytes lf) -∗
    (∃ nf : List (BitVec 64), ⌜nf.length = fi.fc.len⌝ ∗ mblock nfp (8 * nf.length) (wordsBytes nf)) -∗
    slots (x 2 - 1392#64) 174 -∗ slots (x 2 - BitVec.ofNat 64 (8 * (174 + k))) k -∗ rtWorld -∗
    globalsInv -∗ joinSt nj -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

omit G [GDeps] in
theorem sh2 {n : Nat} (h : n < 2 ^ 31) :
    (BitVec.signExtend 64 (BitVec.ofNat 32 n) <<< 2#6).toNat = 4 * n := by
  rw [sext_ofNat h]
  have : BitVec.ofNat 64 n <<< 2#6 = BitVec.ofNat 64 (4 * n) := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega
  rw [this]; simp; omega

/-- Introduces `gP e Φ` without unfolding `e` (`dsimp only [e]` there makes the kernel check slow). -/
theorem gP_intro' {e : GEnv} {Φ : Byte → IP} {pm : Perm} {p : Addr} {fi : FnInfo}
    (h1 : e.pm = pm) (h2 : e.fp = p) (h3 : e.fi = fi) :
    textCode ∗ □ rtRo pm ∗ □ Φ 1 ∗ □ (fnRo p fi ∗ roImg pm) ⊢ gP e Φ := by
  subst h1 h2 h3; exact .rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- `compile_pass` from `+0xa8` (the allocation of `ltype`) to the return (`xb` the registers
after the entry, `ins` the `install` flag in `s2`). -/
theorem gjc_tail {x xb y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {fi : FnInfo} {fb : List Byte}
    {lf : List (BitVec 64)} {p S lfp nfp : Addr} {ins : BitVec 64} {k nj : Nat} {b12 b13 : BitVec 8}
    (hx0 : y 0 = 0) (hgp : y 3 = gpAddr) (r2' : y 2 = S) (r9 : y 9 = p)
    (hxb : Clobbers x xb jcL1) (hb18 : xb 18 = ins) (hclT : Clobbers xb y jcL) (hSx : S = x 2 - 624#64) (hS : S.toNat % 16 = 0) (hSl : 768 ≤ S.toNat)
    (hfp : p.toNat % 8 = 0) (hpm : pm.r = true) (hfb : fb.length = fi.fc.len)
    (hww : fi.fc.CodeWF ∧ fi.fc.WalkWF) (b3 : fi.fc.nlocals ≤ 65535) (b4 : 1 ≤ fi.fc.maxStack)
    (b5 : fi.fc.maxStack ≤ 30001) (h15 : xmSize (y 15) = max fi.fc.nlocals 1)
    (hsk : 8 * (174 + k) ≤ (x 2).toNat) (hkd : diW nj ≤ 96 + k) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ □ roImg pm -∗
      □ ((&opt#64 + 12#64) ↦ₘ{.discard} ⟨rwPerm, b12⟩) -∗ □ ((&opt#64 + 13#64) ↦ₘ{.discard} ⟨rwPerm, b13⟩) -∗
      □ rtCtx pm -∗ □ objAt p (.fn fi) -∗
      (osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ bytesQ fi.fbP (.own 1) rwPerm fb -∗ rtWorld) -∗
      globalsInv -∗ joinSt nj -∗ slots (x 2 - BitVec.ofNat 64 (8 * (174 + k))) k -∗
      slots (S - 768#64) 96 -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
      bytesQ fi.fbP (.own 1) rwPerm fb -∗
      slots S 4 -∗ slots (S + 512#64) 6 -∗ ptsN (S + 560#64) (.own 1) rwPerm 8 (x 22) -∗
      slots (S + 568#64) 2 -∗ ptsN (S + 584#64) (.own 1) rwPerm 8 (x 19) -∗
      ptsN (S + 592#64) (.own 1) rwPerm 8 (x 18) -∗ ptsN (S + 600#64) (.own 1) rwPerm 8 (x 9) -∗
      ptsN (S + 608#64) (.own 1) rwPerm 8 (x 8) -∗ ptsN (S + 616#64) (.own 1) rwPerm 8 (x 1) -∗
      ptsN (S + 32#64) (.own 1) rwPerm 8 p -∗ jBuf (S + 32#64) [] -∗ jFix (S + 32#64) [] -∗
      jDE (S + 32#64) 0 0 -∗ jGuards (S + 32#64) [] 0 -∗ jFailed (S + 32#64) false -∗
      ptsN (S + 32#64 + 345#64) (.own 1) rwPerm 1 0 -∗ anyBytes (S + 32#64 + 346#64) 2 -∗
      ptsN (S + 32#64 + 348#64) (.own 1) rwPerm 4 0 -∗ ptsN (S + 32#64 + 352#64) (.own 1) rwPerm 8 0 -∗
      ptsN (S + 32#64 + 360#64) (.own 1) rwPerm 8 0 -∗ ptsN (S + 32#64 + 368#64) (.own 1) rwPerm 4 0 -∗
      bytesAt (S + 32#64 + 372#64) rwPerm (List.replicate 8 0) -∗ anyBytes (S + 32#64 + 380#64) 4 -∗
      bytesAt (S + 32#64 + 384#64) rwPerm (List.replicate 64 0) -∗
      jPcMap (S + 32#64) (List.replicate fi.fc.len 0) -∗
      (∃ a : Addr, ptsN (S + 32#64 + 320#64) (.own 1) rwPerm 8 a ∗
        mblock a fi.fc.maxStack (List.replicate fi.fc.maxStack 0)) -∗
      (∃ a : Addr, ptsN (S + 32#64 + 328#64) (.own 1) rwPerm 8 a ∗
        mblock a (4 * fi.fc.maxStack) (List.replicate (4 * fi.fc.maxStack) 0)) -∗
      ptsN (S + 32#64 + 336#64) (.own 1) rwPerm 8 0 -∗
      jLoop (S + 32#64) (jcIn fi fb lf) lfp nfp (List.replicate fi.fc.len (-1)) -∗
      anyBytes (S + 32#64 + 473#64) 7 -∗ cpK Φ x f p fi lf lfp nfp k nj -∗
      WP (AExpr.run ⟨&compile_pass+0xa8#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hfn #HI #O12 #O13 #HC #Ho Hcl Hg Hjn Hk Hlo Hos HS He HA Hfb Fs0 Fs512 F560 Fs568 F584
    F592 F600 F608 F616 HJ0 HJb HJf HJde HJg HJF H345 HP1 H348 H352 H360 H368 H372 HP2 H384 HPc HT0 HT1 HJ336
    HL HP3 K
  have hka : x 2 - BitVec.ofNat 64 (8 * (174 + k)) = S - BitVec.ofNat 64 (8 * (96 + k)) := by
    rw [hSx]; first | bv_omega | (apply BitVec.eq_of_toNat_eq; simp; omega)
  have hsl' : 8 * (96 + k) ≤ S.toNat := by rw [hSx]; first | bv_omega | (simp; omega)
  ihave Hk := slots_mv hka $$ Hk
  ihave #Hm := fnRo_ms $$ Hfn
  have hms := sext_ofNat (a := fi.fc.maxStack) (by omega)
  have hsh := sh3 (n := fi.fc.maxStack) (by omega)
  ihave ⟨Hlo, Hx18⟩ := (slots_split (a := S - 768#64) (b := S - 144#64) 78 18 (by bv_omega)).1 $$ Hlo
  -- ltype
  sl_step Hc
  sl_step Hc
  sl_regs v1 hv1
  rcarry hv1
  iapply xmalloc_spec (x := v1) (f := f) (os := os) (Φ := Φ) (pm := pm) hx0 hgp
    (by rw [r2']; exact hS) hpm $$ Hc HR HΦ [Hx18] Hos HS He HA
  · rw [r2']; iexact Hx18
  unfold xmK
  rfacts; rw [h15]
  simp only [BitVec.reduceAnd]
  iintro %y2 %hc2 Hm0 HA Hx18 Hos HS He
  rcarry hc2
  sl_step Hc with Hm
  all_goals try (rfacts; done)
  sl_step Hc with HJ336
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  sl_cases c
  all_goals try (exfalso; first
    | (rw [hms] at c; have := congrArg BitVec.toNat c; simp at this; omega)
    | (rw [hms] at c; apply c; intro h; have := congrArg BitVec.toNat h; simp at this; omega))
  -- pkind
  sl_step Hc
  sl_step Hc
  sl_regs v2 hv2
  rcarry hv2
  iapply xmalloc_spec (x := v2) (f := f) (os := os) (Φ := Φ) (pm := pm) hx0 hgp
    (by rw [r2']; exact hS) hpm $$ Hc HR HΦ [Hx18] Hos HS He HA
  · rw [r2']; iexact Hx18
  unfold xmK
  rfacts; rw [hms, xm_ofNat b4 (by omega)]
  simp only [BitVec.reduceAnd]
  iintro %y3 %hc3 Mk HA Hx18 Hos HS He
  rcarry hc3
  sl_step Hc with Hm
  all_goals try (rfacts; done)
  sl_step Hc with H352
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_cases c
  all_goals try (exfalso; first
    | (rw [hms] at c; have := congrArg BitVec.toNat c; simp at this; omega)
    | (rw [hms] at c; apply c; intro h; have := congrArg BitVec.toNat h; simp at this; omega))
  -- parg
  sl_step Hc
  sl_step Hc
  sl_regs v3 hv3
  rcarry hv3
  iapply xmalloc_spec (x := v3) (f := f) (os := os) (Φ := Φ) (pm := pm) hx0 hgp
    (by rw [r2']; exact hS) hpm $$ Hc HR HΦ [Hx18] Hos HS He HA
  · rw [r2']; iexact Hx18
  unfold xmK
  rfacts; rw [hsh, xm_ofNat (by omega) (by omega)]
  simp only [BitVec.reduceAnd]
  iintro %y4 %hc4 Ma HA Hx18 Hos HS He
  rcarry hc4
  sl_step Hc with Hm
  all_goals try (rfacts; done)
  sl_step Hc with H360
  all_goals try (rfacts; bv_omega)
  sl_step Hc with H352
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  sl_cases c
  all_goals try (exfalso; first
    | (rw [hms] at c; have := congrArg BitVec.toNat c; simp at this; omega)
    | (rw [hms] at c; apply c; intro h; have := congrArg BitVec.toNat h; simp at this; omega))
  -- memset(pkind, 0, ms)
  sl_step Hc
  sl_step Hc
  sl_regs v5 hv5
  rcarry hv5
  icases mblock_eq.1 $$ Mk with ⟨%hk, Kh, Kp, Kb⟩
  iapply memset_spec v5 f rwPerm rfl rfl (List.replicate fi.fc.maxStack 0)
    (by rw [r12, hms]; simp; omega) hx0 $$ Hc [Kb]
  · rfacts; iexact Kb
  iintro Kb %y6 %hc6
  rw [r11, show BitVec.extractLsb' 0 8 (0 : BitVec 64) = (0 : Byte) from rfl, List.length_replicate]
  rcarry hc6
  simp only [BitVec.reduceNot, BitVec.reduceAnd]
  -- memset(parg, 0, 8 ms)
  sl_step Hc with Hm
  all_goals try (rfacts; done)
  sl_step Hc with H360
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_cases c
  all_goals try (exfalso; first
    | (rw [hms] at c; have := congrArg BitVec.toNat c; simp at this; omega)
    | (rw [hms] at c; apply c; intro h; have := congrArg BitVec.toNat h; simp at this; omega))
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs v7 hv7
  rcarry hv7
  icases mblock_eq.1 $$ Ma with ⟨%ha, Ah, Ap, Ab⟩
  iapply memset_spec v7 f rwPerm rfl rfl (List.replicate (8 * fi.fc.maxStack) 0)
    (by rw [r12, hsh]; simp; omega) hx0 $$ Hc [Ab]
  · rfacts; iexact Ab
  iintro Ab %y8 %hc8
  rw [r11, show BitVec.extractLsb' 0 8 (0 : BitVec 64) = (0 : Byte) from rfl, List.length_replicate]
  rcarry hc8
  simp only [BitVec.reduceNot, BitVec.reduceAnd]
  ihave Mk := mblock_eq.2 $$ [Kh Kp Kb]
  · isplitr; · ipureintro; exact hk
    isplitl [Kh]; iexact Kh; isplitl [Kp]; iexact Kp; iexact Kb
  ihave Ma := mblock_eq.2 $$ [Ah Ap Ab]
  · isplitr; · ipureintro; exact ha
    isplitl [Ah]; iexact Ah; isplitl [Ap]; iexact Ap; iexact Ab
  ihave HV := jVirt_init (j := S + 32#64) (ms := fi.fc.maxStack) b4 (by omega)
    $$ [H345 H348 H352 H360 Mk Ma H368 H372 H384]
  · iframe H345 H348 H352 H360 Mk Ma H368 H372 H384
  -- forget_all
  sl_step Hc
  sl_step Hc
  sl_regs v9 hv9
  rcarry hv9
  ihave HT := jTypes_init' (j := S + 32#64) (ms := fi.fc.maxStack) (nl := fi.fc.nlocals) (by omega) (by omega)
    $$ [HT0 HT1 HJ336 Hm0]
  · iframe HT0 HT1; iexists _; iframe HJ336 Hm0
  ihave Hlo := (slots_split (a := S - 768#64) (b := S - 144#64) 78 18 (by bv_omega)).2 $$ [Hlo Hx18]
  · iframe Hlo Hx18
  let e := jcEnv os pm fi fb lf S p lfp nfp hpm hS hfp hfb b3
  -- `e`'s projections as equations: rewriting with these (not `dsimp only [e, jcEnv]`) keeps the
  -- kernel from unfolding the separation-logic definitions before reducing the projections.
  have ee : e.pm = pm ∧ e.fp = p ∧ e.fi = fi ∧ e.os = os ∧ e.fbp = fi.fbP ∧ e.j = S + 32#64 ∧
      e.lfp = lfp ∧ e.nfp = nfp ∧ e.i.fb = fb ∧ e.i.lf = lf ∧ e.i.fc = fi.fc :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := ee
  have hc : GC e v9 := ⟨hx0, hgp, by rw [r2']; exact hS, by rw [r10]; rfl⟩
  have hTL : TL e.i (initState e.i) := by simp [TL, initState, e, jcEnv, NPOOL]
  ihave HW : gW e 96 S (initState e.i) $$ [Hlo Hos HS He HA HJb HJF HJg HT HV HJf HJ0 HPc HL HJde Hfb]
  · unfold gW gR jCore initState jMaps
    dsimp only [e, jcEnv, jcIn]
    iframe Hlo Hos HS He HA HJb HJF HJg HT HV HJf HJ0 HPc HL HJde Hfb
    ipureintro; exact hTL
  ihave #HP : gP e Φ $$ []
  · iapply gP_intro' (pm := pm) (p := p) (fi := fi) rfl rfl rfl
    isplit; iexact Hc; isplit; iexact HR; isplit; iexact HΦ
    imodintro; isplit; iexact Hfn; iexact HI
  have W := w_forgetAll (e := e) (Φ := Φ) (n := 96) (y := v9) (f := f) (s := initState e.i) (by omega)
    (by omega) hc hTL
  unfold GSpec at W
  iapply W $$ [] [HW]
  · iexact HP
  · rw [r2']; iexact HW
  iintro %y3 %⟨hcl3, -⟩ HW
  rw [r1, r2']
  rcarry hcl3
  try simp only [exec_forgetAll]
  try simp only [BitVec.reduceAnd]
  sl_step Hc
  sl_step Hc
  sl_regs v4 hv4
  rcarry hv4
  have hc4 : GC e v4 := ⟨hx0, hgp, by rw [r2']; exact hS, by rw [r10]; rfl⟩
  have W := w_prologue (e := e) (Φ := Φ) (n := 96) (y := v4) (f := f) (s := faState e.i (initState e.i))
    (by omega) (by omega) hc4 rfl rfl (by simp [faState, initState])
  unfold GSpec at W
  iapply W $$ [] [HW]
  · iexact HP
  · rw [r2']; iexact HW
  iintro %y5 %⟨hcl5, -⟩ HW
  rw [r1, r2']
  rcarry hcl5
  try simp only [BitVec.reduceAnd]
  iapply gjc_loop (e := e) (Φ := Φ) (n := 96) (x := xb) (y := y5) (f := f) (S := S) (by omega) (by omega) rfl hS
    rfl rfl rfl hww.2 hx0 hgp r2' r9 hclT $$ HP [HW]
  · unfold startState; iexact HW
  iintro %y6 %⟨y60, y63, y62, y69, hcl6⟩ HW
  have y618 : y6 18 = ins := by rw [hcl6 18 (by decide), hb18]
  have hcl1 : Clobbers x y6 jcL1 := fun r hr => (hcl6 r (by
    intro h; apply hr; simp only [jcL, jcL1, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega)).trans (hxb r hr)
  have Wf := gjc_fin (e := e) (Φ := Φ) (n := 96) (k := k) (nj := nj) (x := x) (y := y6) (f := f) (S := S) (p := p)
    (b12 := b12) (b13 := b13) (by omega) (by omega) rfl hS hSx hsl' hkd y60 y63 y62 y69 y618 hcl1 hww.1
    (fun a b => ⟨rfl, rfl, rfl, rfl, rfl, rfl, a, b⟩)
  simp only [BitVec.reduceAdd] at Wf
  iapply Wf $$ HP O12 O13 [Hcl Hg Hjn Hk] HW Fs0 [HP1] [HP2] [HP3] Fs512 F560 Fs568 F584 F592 F600 F608 F616
  · unfold jcD; simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
    isplitr; · iexact HC
    isplitr; · iexact Ho
    isplitl [Hcl]; · iexact Hcl
    isplitl [Hg]; · iexact Hg
    isplitl [Hjn]; · iexact Hjn
    iexact Hk
  · simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]; iexact HP1
  · simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]; iexact HP2
  · simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]; iexact HP3
  unfold jcK
  simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
  iintro %x' %f' %hx' Hok Ml HNF Hs Hk HW Hg Hjn
  iapply K $$ %x' %f' %hx' Hok Ml HNF [Hs] [Hk] HW Hg Hjn
  · iapply slots_mvk (by rw [hSx]; bv_omega) rfl $$ Hs
  iapply slots_mv hka.symm $$ Hk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- `compile_pass(fn, lf, nf, install)`. -/
theorem gjc_main {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {fi : FnInfo} {fb : List Byte}
    {lf nf : List (BitVec 64)} {p lfp nfp : Addr} {k nj : Nat} {b12 b13 : BitVec 8}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
    (h10 : x 10 = p) (h11 : x 11 = lfp) (h12 : x 12 = nfp) (hfp : p.toNat % 8 = 0) (hpm : pm.r = true)
    (hfb : fb.length = fi.fc.len) (hlf : lf.length = fi.fc.len) (hnf : nf.length = fi.fc.len)
    (hsk : 8 * (174 + k) ≤ (x 2).toNat) (hkd : diW nj ≤ 96 + k) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ □ roImg pm -∗
      □ ((&opt#64 + 12#64) ↦ₘ{.discard} ⟨rwPerm, b12⟩) -∗ □ ((&opt#64 + 13#64) ↦ₘ{.discard} ⟨rwPerm, b13⟩) -∗
      □ rtCtx pm -∗ □ objAt p (.fn fi) -∗
      (osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ bytesQ fi.fbP (.own 1) rwPerm fb -∗ rtWorld) -∗
      globalsInv -∗ joinSt nj -∗ slots (x 2 - BitVec.ofNat 64 (8 * (174 + k))) k -∗
      slots (x 2 - 1392#64) 174 -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
      bytesQ fi.fbP (.own 1) rwPerm fb -∗
      mblock lfp (8 * lf.length) (wordsBytes lf) -∗ mblock nfp (8 * nf.length) (wordsBytes nf) -∗
      cpK Φ x f p fi lf lfp nfp k nj -∗
      WP (AExpr.run ⟨&compile_pass#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hfn #HI #O12 #O13 #HC #Ho Hcl Hg Hjn Hk Hs Hos HS He HA Hfb Ml Mn K
  ihave %hb := fnRo_bnd $$ Hfn
  obtain ⟨b1, b2, b3, b4, b5⟩ := hb
  ihave %hww := fnRo_ww $$ Hfn
  obtain ⟨S, hSx⟩ : ∃ S, S = x 2 - 624#64 := ⟨_, rfl⟩
  have hS : S.toNat % 16 = 0 := by rw [hSx]; bv_omega
  have hSl : 768 ≤ S.toNat := by rw [hSx]; bv_omega
  ihave ⟨Hlo, Hs⟩ := (slots_split (a := x 2 - 1392#64) (b := S) 96 78 (by rw [hSx]; bv_omega)).1 $$ Hs
  ihave ⟨Fs0, Hs⟩ := (slots_split (a := S) (b := S + 32#64) 4 74 (by bv_omega)).1 $$ Hs
  ihave ⟨HJs, Hs⟩ := (slots_split (a := S + 32#64) (b := S + 512#64) 60 14 (by bv_omega)).1 $$ Hs
  ihave ⟨Fs512, Hs⟩ := (slots_split (a := S + 512#64) (b := S + 560#64) 6 8 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, F560⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨Fs568, Hs⟩ := (slots_split (a := S + 560#64 + 8) (b := S + 584#64) 2 5 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, F584⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w2, F592⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w3, F600⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w4, F608⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w5, F616⟩, -⟩ := slots_succ.1 $$ Hs
  ihave Fs568 := slots_mv (b := S + 568#64) (by bv_omega) $$ Fs568
  ihave F592 := ptsN_mv (b := S + 592#64) (by bv_omega) $$ F592
  ihave F600 := ptsN_mv (b := S + 600#64) (by bv_omega) $$ F600
  ihave F608 := ptsN_mv (b := S + 608#64) (by bv_omega) $$ F608
  ihave F616 := ptsN_mv (b := S + 616#64) (by bv_omega) $$ F616
  rinit x
  sl_steps Hc
  all_goals try (rfacts; rw [hSx]; bv_omega)
  sl_step Hc
  sl_regs y hy
  rcarry hy
  have r2' : y 2 = S := by rw [r2, hSx]; bv_omega
  have r10' : y 10 = S + 32#64 := by first | (rw [r10, hSx]; bv_omega) | (rw [hSx]; rfacts; bv_omega)
  clear r2
  ihave Hb := slots_any 60 _ $$ HJs
  ihave ⟨%bs, %hbs, Hb⟩ := anyBytes_open _ _ $$ Hb
  iapply memset_spec y f rwPerm rfl rfl bs (by rw [hbs]; rfacts; rfl) hx0 $$ Hc [Hb]
  · rw [r10']; iexact Hb
  iintro Hb %y1 %hc1
  rw [hbs, r10']
  rfacts
  rw [show BitVec.extractLsb' 0 8 (0 : BitVec 64) = (0 : Byte) from rfl]
  ihave ⟨HJ0, HJb, HJ24, HJf, HJde, HJg, HJ320, HJ328, HJ336, HJF, H345, HP1, H348, H352, H360, H368, H372,
    HP2, H384, H448, H456, H464, H472, HP3⟩ := jz_split _ $$ Hb
  rcarry hc1
  simp only [BitVec.reduceNot, BitVec.reduceAnd]
  have z1 := xm_sz (n := fi.fc.len) b1 (by omega)
  have z2 := xm_sz (n := fi.fc.maxStack) b4 (by omega)
  ihave #Hl := fnRo_len $$ Hfn
  ihave #Hm := fnRo_ms $$ Hfn
  ihave #Hn := fnRo_nl $$ Hfn
  ihave ⟨Hlo, Hx18⟩ := (slots_split (a := x 2 - 1392#64) (b := S - 144#64) 78 18 (by rw [hSx]; bv_omega)).1 $$ Hlo
  sl_step Hc with Hl
  all_goals try (rfacts; done)
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  sl_regs v1 hv1
  rcarry hv1
  iapply xmalloc_spec (x := v1) (f := f) (os := os) (Φ := Φ) (pm := pm) hx0 hgp
    (by rw [r2']; exact hS) hpm $$ Hc HR HΦ [Hx18] Hos HS He HA
  · rw [r2']; iexact Hx18
  unfold xmK
  rfacts; rw [z1.1]
  simp only [BitVec.reduceAnd]
  iintro %y2 %hc2 Hm1 HA Hx18 Hos HS He
  rcarry hc2
  sl_step Hc with Hl
  all_goals try (rfacts; done)
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  sl_regs v2 hv2
  rcarry hv2
  iapply xmalloc_spec (x := v2) (f := f) (os := os) (Φ := Φ) (pm := pm) hx0 hgp
    (by rw [r2']; exact hS) hpm $$ Hc HR HΦ [Hx18] Hos HS He HA
  · rw [r2']; iexact Hx18
  unfold xmK
  rfacts; rw [z1.1]
  simp only [BitVec.reduceAnd]
  iintro %y3 %hc3 Mh HA Hx18 Hos HS He
  rcarry hc3
  sl_step Hc with Hl
  all_goals try (rfacts; done)
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  sl_regs v3 hv3
  rcarry hv3
  ihave ⟨%hmh, Hh16, Hhp, Hhb⟩ := mblock_eq.1 $$ Mh
  have e10 : v3 10 = y3 10 := by rw [← hv3]; simp [updX]
  iapply memset_spec v3 f rwPerm rfl rfl (List.replicate (4 * fi.fc.len) 0) (by
    rw [List.length_replicate]; rfacts; rw [sh2 (by omega)]) hx0 $$ Hc [Hhb]
  · rw [e10]; iexact Hhb
  try rfacts
  try simp only [List.length_replicate, show BitVec.extractLsb' 0 8 (255#64 : BitVec 64) = (255 : Byte) from rfl]
  iintro Hhb %y4 %hc4
  ihave Hhb : bytesAt (y3 10) rwPerm (List.replicate (4 * fi.fc.len) 255) $$ [Hhb]
  · rw [← e10]; iexact Hhb
  ihave Mh : mblock (y3 10) (4 * fi.fc.len) (List.replicate (4 * fi.fc.len) 255) $$ [Hh16 Hhp Hhb]
  · iapply mblock_eq.2
    iframe Hh16 Hhp Hhb
    ipureintro; simpa using hmh
  rcarry hc4
  simp only [BitVec.reduceNot, BitVec.reduceAnd]
  sl_step Hc with Hm
  all_goals try (rfacts; done)
  sl_step Hc
  sl_regs v4 hv4
  rcarry hv4
  iapply xmalloc_spec (x := v4) (f := f) (os := os) (Φ := Φ) (pm := pm) hx0 hgp
    (by rw [r2']; exact hS) hpm $$ Hc HR HΦ [Hx18] Hos HS He HA
  · rw [r2']; iexact Hx18
  unfold xmK
  rfacts; rw [z2.2]
  simp only [BitVec.reduceAnd]
  iintro %y5 %hc5 Hm2 HA Hx18 Hos HS He
  rcarry hc5
  sl_step Hc with Hm
  all_goals try (rfacts; done)
  sl_step Hc with HJ320
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs v5 hv5
  rcarry hv5
  iapply xmalloc_spec (x := v5) (f := f) (os := os) (Φ := Φ) (pm := pm) hx0 hgp
    (by rw [r2']; exact hS) hpm $$ Hc HR HΦ [Hx18] Hos HS He HA
  · rw [r2']; iexact Hx18
  unfold xmK
  rfacts; rw [z2.1]
  simp only [BitVec.reduceAnd]
  iintro %y6 %hc6 Hm3 HA Hx18 Hos HS He
  rcarry hc6
  sl_step Hc with Hn
  all_goals try (rfacts; done)
  sl_step Hc with HJ328
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  ihave HPc := jPcMap_init' (j := S + 32#64) (n := fi.fc.len) $$ [HJ24 Hm1]
  · iexists _; iframe HJ24 Hm1
  ihave HT0 : (∃ a : Addr, ptsN (S + 32#64 + 320#64) (.own 1) rwPerm 8 a ∗
      mblock a fi.fc.maxStack (List.replicate fi.fc.maxStack 0)) $$ [HJ320 Hm2]
  · iexists _; iframe HJ320 Hm2
  ihave HT1 : (∃ a : Addr, ptsN (S + 32#64 + 328#64) (.own 1) rwPerm 8 a ∗
      mblock a (4 * fi.fc.maxStack) (List.replicate (4 * fi.fc.maxStack) 0)) $$ [HJ328 Hm3]
  · iexists _; iframe HJ328 Hm3
  have J := jLoop_init' (j := S + 32#64) (i := jcIn fi fb lf) (pl := lfp) (pn := nfp) (nf := nf)
    (ph := y3 10) (fl := 1#8) hlf hnf
  simp only [show (jcIn fi fb lf).lf = lf from rfl, show (jcIn fi fb lf).fc.len = fi.fc.len from rfl] at J
  ihave HL := J $$ [H448 Ml H456 Mn H464 Mh H472]
  · iframe
  ihave Hlo := (slots_split (a := S - 768#64) (b := S - 144#64) 78 18 (by bv_omega)).2 $$ [Hlo Hx18]
  · iframe Hx18; iapply slots_mv (by rw [hSx]; bv_omega) $$ Hlo
  have hnl := sext_ofNat (a := fi.fc.nlocals) (by omega)
  rw [hnl]
  sl_cases c
  · sl_regs w hw
    rcarry hw
    have hnz : fi.fc.nlocals ≠ 0 := by rintro h; apply c; rw [h]; rfl
    have Wt := gjc_tail (x := x) (xb := w) (y := w) (f := f) (os := os) (Φ := Φ) (k := k) (nj := nj)
      (b12 := b12) (b13 := b13) (lf := lf) (lfp := lfp) (nfp := nfp) hx0 hgp r2' r9
      (hclT.mono (by intro j hj; simp at hj ⊢; omega)) r18 (fun _ _ => rfl)
      hSx hS hSl hfp hpm hfb hww b3 b4 b5 (by
        rw [r15]; unfold xmSize; rw [if_neg c, BitVec.toNat_ofNat]; omega) hsk hkd
    simp only [BitVec.reduceAdd] at Wt
    iapply Wt $$ Hc HR HΦ Hfn HI O12 O13 HC Ho Hcl Hg Hjn Hk Hlo Hos HS He HA Hfb Fs0 Fs512 F560 Fs568
        F584 F592 F600 F608 F616 HJ0 HJb HJf HJde HJg HJF H345 HP1 H348 H352 H360 H368 H372 HP2 H384 HPc
        HT0 HT1 HJ336 HL HP3 K
  · sl_step Hc
    sl_regs w hw
    rcarry hw
    have e0 : fi.fc.nlocals = 0 := by
      have := congrArg BitVec.toNat (Classical.not_not.mp c); simp at this; omega
    have Wt := gjc_tail (x := x) (xb := w) (y := w) (f := f) (os := os) (Φ := Φ) (k := k) (nj := nj)
      (b12 := b12) (b13 := b13) (lf := lf) (lfp := lfp) (nfp := nfp) hx0 hgp r2' r9
      (hclT.mono (by intro j hj; simp at hj ⊢; omega)) r18 (fun _ _ => rfl)
      hSx hS hSl hfp hpm hfb hww b3 b4 b5 (by rw [r15, e0]; decide) hsk hkd
    simp only [BitVec.reduceAdd] at Wt
    iapply Wt $$ Hc HR HΦ Hfn HI O12 O13 HC Ho Hcl Hg Hjn Hk Hlo Hos HS He HA Hfb Fs0 Fs512 F560 Fs568
        F584 F592 F600 F608 F616 HJ0 HJb HJf HJde HJg HJF H345 HP1 H348 H352 H360 H368 H372 HP2 H384 HPc
        HT0 HT1 HJ336 HL HP3 K


end
end SafeJIT.Jit
