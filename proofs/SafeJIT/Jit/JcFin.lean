import SafeJIT.Jit.Intf.JcFin
import SafeJIT.Jit.Intf.JcExit
import SafeJIT.Jit.Intf.JcEntry

set_option linter.unusedSectionVars false

/-! `jit_compile`: from the fixups to the return (`mmap`, the `struct JitCode`, the frees). -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS]

variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Sep.flush_icache_spec.Stmt]
variable [Holds SafeJIT.Sep.free_any.Stmt]
variable [Holds SafeJIT.Sep.memcpy_spec.Stmt]
variable [Holds SafeJIT.Sep.mmap_spec.Stmt]
variable [Holds SafeJIT.Sep.mprotect_spec.Stmt]
variable [Holds SafeJIT.Sep.munmap_spec.Stmt]
variable [Holds SafeJIT.Sep.xmalloc_spec.Stmt]
theorem pts_any {a : Addr} {n : Nat} {w : BitVec (8 * n)} : ptsN a (.own 1) rwPerm n w ⊢ anyBytes a n := by
  rw [ptsN_eq_bytes]; exact anyBytes_of (bytesOf_length _ _)

theorem any_app {a b : Addr} (n m : Nat) (hb : b = a + BitVec.ofNat 64 n) :
    anyBytes a n ∗ anyBytes b m ⊢ anyBytes a (n + m) := by
  unfold anyBytes
  iintro ⟨⟨%bs, %h1, H1⟩, ⟨%cs, %h2, H2⟩⟩
  iexists bs ++ cs
  isplitr; · ipureintro; simp [h1, h2]
  iapply (bytesQ_append bs cs a).2
  iframe H1; rw [h1, ← hb]; iexact H2

theorem pts_app {a b : Addr} (n m : Nat) {w : BitVec (8 * m)} (hb : b = a + BitVec.ofNat 64 n) :
    anyBytes a n ∗ ptsN b (.own 1) rwPerm m w ⊢ anyBytes a (n + m) := by
  iintro ⟨H1, H2⟩
  ihave H2 := pts_any $$ H2
  iapply any_app n m hb $$ [H1 H2]; iframe H1 H2

set_option maxHeartbeats 4000000 in
/-- A `struct J` is 44 stack slots again. -/
theorem jJ_slots {j fp : Addr} {ws : List W} {P : List Int} {F : List (Nat × Nat)} {de ep : Nat}
    {gs : List Nat} {t : Nat} {st : List Nat} {ss : List Int} {lt : List Nat} {fl : Bool} :
    ptsN j (.own 1) rwPerm 8 fp ∗ jBuf j ws ∗ jPcMap j P ∗ jFix j F ∗ jDE j de ep ∗ jGuards j gs t ∗
      jTypes j st ss lt ∗ jFailed j fl ∗ anyBytes (j + 345#64) 7 ⊢ slots j 44 := by
  unfold jBuf jPcMap jFix jDE jGuards jTypes jFailed
  iintro ⟨H0, ⟨%b, %cap, %rest, -, H8, H16, H20, -⟩, ⟨%pm, H24, -⟩, ⟨%fx, %cf, %rf, -, H32, H40, H44, -⟩,
    ⟨H48, H52⟩, ⟨%vs, %hv, H56, H312, H316⟩, ⟨%ps, %pq, %pl, -, H320, H328, H336, -, -, -⟩, H344, H345⟩
  ihave H := pts_any $$ H0
  ihave H := pts_app (a := j) (b := j + 8#64) 8 8 (by bv_omega) $$ [H H8]; · iframe H H8
  ihave H := pts_app (a := j) (b := j + 16#64) 16 4 (by bv_omega) $$ [H H16]; · iframe H H16
  ihave H := pts_app (a := j) (b := j + 20#64) 20 4 (by bv_omega) $$ [H H20]; · iframe H H20
  ihave H := pts_app (a := j) (b := j + 24#64) 24 8 (by bv_omega) $$ [H H24]; · iframe H H24
  ihave H := pts_app (a := j) (b := j + 32#64) 32 8 (by bv_omega) $$ [H H32]; · iframe H H32
  ihave H := pts_app (a := j) (b := j + 40#64) 40 4 (by bv_omega) $$ [H H40]; · iframe H H40
  ihave H := pts_app (a := j) (b := j + 44#64) 44 4 (by bv_omega) $$ [H H44]; · iframe H H44
  ihave H := pts_app (a := j) (b := j + 48#64) 48 4 (by bv_omega) $$ [H H48]; · iframe H H48
  ihave H := pts_app (a := j) (b := j + 52#64) 52 4 (by bv_omega) $$ [H H52]; · iframe H H52
  ihave H56 := anyBytes_of (n := 256) (by rw [codeBytes_length, hv.2.1]) $$ H56
  ihave H := any_app (a := j) (b := j + 56#64) 56 256 (by bv_omega) $$ [H H56]; · iframe H H56
  ihave H := pts_app (a := j) (b := j + 312#64) 312 4 (by bv_omega) $$ [H H312]; · iframe H H312
  ihave H := pts_app (a := j) (b := j + 316#64) 316 4 (by bv_omega) $$ [H H316]; · iframe H H316
  ihave H := pts_app (a := j) (b := j + 320#64) 320 8 (by bv_omega) $$ [H H320]; · iframe H H320
  ihave H := pts_app (a := j) (b := j + 328#64) 328 8 (by bv_omega) $$ [H H328]; · iframe H H328
  ihave H := pts_app (a := j) (b := j + 336#64) 336 8 (by bv_omega) $$ [H H336]; · iframe H H336
  ihave H := pts_app (a := j) (b := j + 344#64) 344 1 (by bv_omega) $$ [H H344]; · iframe H H344
  ihave H := any_app (a := j) (b := j + 345#64) 345 7 (by bv_omega) $$ [H H345]; · iframe H H345
  unfold anyBytes
  icases H with ⟨%bs, %hbs, H⟩
  iapply bytes_slots 44 j bs (by simp at hbs; omega) $$ H

theorem zpts (a : Addr) (n : Nat) :
    bytesAt a rwPerm (List.replicate n 0) ⊢ ∃ w : BitVec (8 * n), ptsN a (.own 1) rwPerm n w := by
  obtain ⟨w, hw⟩ := bytesOf_surj (n := n) (bs := List.replicate n 0) (by simp)
  iintro H; iexists w; rw [ptsN_eq_bytes, hw]; iexact H

theorem code_ptsQ {p : Perm} : ∀ (ws : List W) (b : Addr),
    bytesQ b .discard p (codeBytes ws) ⊢
      □ ∀ k, ⌜k < ws.length⌝ → ptsN (b + BitVec.ofNat 64 (4 * k)) .discard p 4 (ws.getD k 0)
  | [], _ => by
    iintro _; imodintro; iintro %k %h; simp at h
  | w :: ws, b => by
    rw [show codeBytes (w :: ws) = bytesOf 4 w ++ codeBytes ws by simp [codeBytes]]
    iintro H
    ihave ⟨#H1, #H2⟩ := (bytesQ_append _ _ b).1 $$ H
    rw [bytesOf_length]
    ihave #IH := code_ptsQ ws _ $$ H2
    imodintro; iintro %k %h
    cases k with
    | zero => rw [ptsN_eq_bytes, show b + BitVec.ofNat 64 (4 * 0) = b by simp, List.getD_cons_zero]; iexact H1
    | succ k =>
      rw [show b + BitVec.ofNat 64 (4 * (k + 1)) = b + BitVec.ofNat 64 4 + BitVec.ofNat 64 (4 * k) by
        apply BitVec.eq_of_toNat_eq; simp; omega]
      simp only [List.getD_cons_succ]
      iapply IH; ipureintro; simp at h; omega

end

/-- The `pc_map` entry `jit_compile` stores for the model offset `v`. -/
def offW (v : Int) : BitVec 32 := BitVec.ofInt 32 (if 0 ≤ v then 4 * v else -1)

/-- The first `k` entries of the `pc_map` of the `JitCode`. -/
def offs (P : List Int) (k : Nat) : List W := (List.range k).map fun t => offW (P.getD t (-1))

theorem offs_succ (P : List Int) (k : Nat) : offs P (k + 1) = offs P k ++ [offW (P.getD k (-1))] := by
  simp [offs, List.range_succ]

theorem offs_length (P : List Int) (k : Nat) : (offs P k).length = k := by simp [offs]

theorem offs_getD (P : List Int) {k t : Nat} (h : t < k) : (offs P k).getD t 0 = offW (P.getD t (-1)) := by
  simp [offs, List.getD_eq_getElem?_getD, h]

section
variable [G : EngineGS] [HG : HeapGS]

variable [Holds SafeJIT.Jit.jc_dbg.Stmt]
variable [Holds SafeJIT.Jit.jc_fail.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Sep.flush_icache_spec.Stmt]
variable [Holds SafeJIT.Sep.free_any.Stmt]
variable [Holds SafeJIT.Sep.memcpy_spec.Stmt]
variable [Holds SafeJIT.Sep.mmap_spec.Stmt]
variable [Holds SafeJIT.Sep.mprotect_spec.Stmt]
variable [Holds SafeJIT.Sep.munmap_spec.Stmt]
variable [Holds SafeJIT.Sep.xmalloc_spec.Stmt]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `40006f3c`–`40006fa8`: the frees, the restores, the return of `s6`. -/
theorem jc_frees {x y f : Nat → BitVec 64} {Φ : Byte → IP} {fp : Addr} {w1 w2 w3 w4 w5 w6 : BitVec 64}
    (hE : JcE x y (x 2 - 496) fp) (hsp : (x 2).toNat % 16 = 0) :
    ⊢ textCode -∗ jcSv (x 2 - 496) x -∗
      ptsN (x 2 - 496 + 56) (.own 1) rwPerm 8 w1 -∗ ptsN (x 2 - 496 + 40) (.own 1) rwPerm 8 w2 -∗
      ptsN (x 2 - 496 + 64) (.own 1) rwPerm 8 w3 -∗ ptsN (x 2 - 496 + 352) (.own 1) rwPerm 8 w4 -∗
      ptsN (x 2 - 496 + 360) (.own 1) rwPerm 8 w5 -∗ ptsN (x 2 - 496 + 368) (.own 1) rwPerm 8 w6 -∗
      allocInv -∗ freeable w1 -∗ freeable w2 -∗ freeable w3 -∗ freeable w4 -∗ freeable w5 -∗
      freeable w6 -∗
      (∀ x', ⌜Clobbers x x' callerSaved ∧ x' 10 = y 22⌝ -∗ jcSv (x 2 - 496) x -∗
        ptsN (x 2 - 496 + 56) (.own 1) rwPerm 8 w1 -∗ ptsN (x 2 - 496 + 40) (.own 1) rwPerm 8 w2 -∗
        ptsN (x 2 - 496 + 64) (.own 1) rwPerm 8 w3 -∗ ptsN (x 2 - 496 + 352) (.own 1) rwPerm 8 w4 -∗
        ptsN (x 2 - 496 + 360) (.own 1) rwPerm 8 w5 -∗ ptsN (x 2 - 496 + 368) (.own 1) rwPerm 8 w6 -∗
        allocInv -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x800#64, y, f⟩) {{ Φ }} := by
  iintro #Hc Hsv H1 H2 H3 H4 H5 H6 HA F1 F2 F3 F4 F5 F6 K
  have h2 := hE.r2
  unfold jcSv
  sl_unsave Hsv
  have i0 : ∀ k, k ∉ callerSaved → k ≠ 1 → y k = y k := fun _ _ _ => rfl
  sl_step Hc
  all_goals try (simp [i0 2 (by decide) (by decide), hE.r2]; bv_omega)
  sl_step Hc
  iapply free_any (by sl_simp; exact (i0 0 (by decide) (by decide)).trans hE.r0) $$ Hc HA [F1]
  · sl_simp; iexact F1
  iintro %u1 %hc1 HA
  sl_simp
  have i1 : ∀ k, k ∉ callerSaved → k ≠ 1 → u1 k = y k := fun k hk h1 => by
    rw [hc1 k hk]
    simp [updX, h1, show k ≠ 10 by rintro rfl; exact hk (by decide)]
    try exact i0 k hk h1
  have e1 : u1 2 = x 2 - 496 := (i1 2 (by decide) (by decide)).trans h2
  sl_step Hc
  all_goals try (simp [i1 2 (by decide) (by decide), hE.r2]; bv_omega)
  sl_step Hc
  iapply free_any (by sl_simp; exact (i1 0 (by decide) (by decide)).trans hE.r0) $$ Hc HA [F2]
  · sl_simp; iexact F2
  iintro %u2 %hc2 HA
  sl_simp
  have i2 : ∀ k, k ∉ callerSaved → k ≠ 1 → u2 k = y k := fun k hk h1 => by
    rw [hc2 k hk]
    simp [updX, h1, show k ≠ 10 by rintro rfl; exact hk (by decide)]
    exact i1 k hk h1
  have e2 : u2 2 = x 2 - 496 := (i2 2 (by decide) (by decide)).trans h2
  sl_step Hc
  all_goals try (simp [i2 2 (by decide) (by decide), hE.r2]; bv_omega)
  sl_step Hc
  iapply free_any (by sl_simp; exact (i2 0 (by decide) (by decide)).trans hE.r0) $$ Hc HA [F3]
  · sl_simp; iexact F3
  iintro %u3 %hc3 HA
  sl_simp
  have i3 : ∀ k, k ∉ callerSaved → k ≠ 1 → u3 k = y k := fun k hk h1 => by
    rw [hc3 k hk]
    simp [updX, h1, show k ≠ 10 by rintro rfl; exact hk (by decide)]
    exact i2 k hk h1
  have e3 : u3 2 = x 2 - 496 := (i3 2 (by decide) (by decide)).trans h2
  sl_step Hc
  all_goals try (simp [i3 2 (by decide) (by decide), hE.r2]; bv_omega)
  sl_step Hc
  iapply free_any (by sl_simp; exact (i3 0 (by decide) (by decide)).trans hE.r0) $$ Hc HA [F4]
  · sl_simp; iexact F4
  iintro %u4 %hc4 HA
  sl_simp
  have i4 : ∀ k, k ∉ callerSaved → k ≠ 1 → u4 k = y k := fun k hk h1 => by
    rw [hc4 k hk]
    simp [updX, h1, show k ≠ 10 by rintro rfl; exact hk (by decide)]
    exact i3 k hk h1
  have e4 : u4 2 = x 2 - 496 := (i4 2 (by decide) (by decide)).trans h2
  sl_step Hc
  all_goals try (simp [i4 2 (by decide) (by decide), hE.r2]; bv_omega)
  sl_step Hc
  iapply free_any (by sl_simp; exact (i4 0 (by decide) (by decide)).trans hE.r0) $$ Hc HA [F5]
  · sl_simp; iexact F5
  iintro %u5 %hc5 HA
  sl_simp
  have i5 : ∀ k, k ∉ callerSaved → k ≠ 1 → u5 k = y k := fun k hk h1 => by
    rw [hc5 k hk]
    simp [updX, h1, show k ≠ 10 by rintro rfl; exact hk (by decide)]
    exact i4 k hk h1
  have e5 : u5 2 = x 2 - 496 := (i5 2 (by decide) (by decide)).trans h2
  sl_step Hc
  all_goals try (simp [i5 2 (by decide) (by decide), hE.r2]; bv_omega)
  sl_step Hc
  iapply free_any (by sl_simp; exact (i5 0 (by decide) (by decide)).trans hE.r0) $$ Hc HA [F6]
  · sl_simp; iexact F6
  iintro %u6 %hc6 HA
  sl_simp
  have i6 : ∀ k, k ∉ callerSaved → k ≠ 1 → u6 k = y k := fun k hk h1 => by
    rw [hc6 k hk]
    simp [updX, h1, show k ≠ 10 by rintro rfl; exact hk (by decide)]
    exact i5 k hk h1
  have e2 : u6 2 = y 2 := i6 2 (by decide) (by decide)
  sl_step Hc
  all_goals try (simp [e2, hE.r2]; bv_omega)
  sl_step Hc
  all_goals try (simp [e2, hE.r2]; bv_omega)
  sl_step Hc
  all_goals try (simp [e2, hE.r2]; bv_omega)
  sl_step Hc
  all_goals try (simp [e2, hE.r2]; bv_omega)
  sl_step Hc
  all_goals try (simp [e2, hE.r2]; bv_omega)
  sl_step Hc
  all_goals try (simp [e2, hE.r2]; bv_omega)
  sl_step Hc
  all_goals try (simp [e2, hE.r2]; bv_omega)
  sl_step Hc
  all_goals try (simp [e2, hE.r2]; bv_omega)
  sl_step Hc
  all_goals try (simp [e2, hE.r2]; bv_omega)
  sl_step Hc
  all_goals try (simp [e2, hE.r2]; bv_omega)
  sl_step Hc
  all_goals try (simp [e2, hE.r2]; bv_omega)
  sl_step Hc
  all_goals try (simp [e2, hE.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  all_goals try (simp [e2, hE.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hcl : Clobbers x z callerSaved := by
    intro k hk
    rw [← hz]
    by_cases h : k ∈ jcSaved
    · simp only [jcSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | (simp [updX, e2, hE.r2]; done) | (simp [updX, e2, hE.r2]; bv_omega)
    · have e := hE.ro k hk h
      have : k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 8 ∧ k ≠ 9 ∧ k ≠ 10 ∧ k ≠ 18 ∧ k ≠ 19 ∧ k ≠ 20 ∧ k ≠ 21 ∧ k ≠ 22 ∧
          k ≠ 23 ∧ k ≠ 24 ∧ k ≠ 25 ∧ k ≠ 26 ∧ k ≠ 27 := by
        simp only [jcSaved, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h hk; omega
      simp [updX, this]
      rw [i6 k hk this.1, e]
  have h10 : z 10 = y 22 := by rw [← hz]; simp [updX]; exact i6 22 (by decide) (by decide)
  sl_saved Sv : savedAt (x 2 - 496) x (frameSaves &jit_compile)
  iapply K $$ %z %⟨hcl, h10⟩ Sv H1 H2 H3 H4 H5 H6 HA
  all_goals (rw [hE.r2]; try bv_omega)

omit G HG in
theorem pg_bv {n : Nat} (h : n < 2 ^ 28) :
    (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.ofNat 32 n)) <<< 2#5)) + 4095#32) &&& 18446744073709547520#64) =
      BitVec.ofNat 64 (pageUp (4 * n)) := by
  have hw : BitVec.ofNat 32 n < 0x10000000#32 := by
    rw [BitVec.lt_def]; simp; omega
  have e : (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.ofNat 32 n)) <<< 2#5)) + 4095#32) &&& 18446744073709547520#64) =
      ((BitVec.setWidth 64 (BitVec.ofNat 32 n) <<< 2) + 4095#64) >>> 12 <<< 12 := by
    generalize BitVec.ofNat 32 n = w at *; bv_decide
  rw [e]; apply BitVec.eq_of_toNat_eq
  simp [pageUp, pageSize, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

omit G HG in
theorem sl4_bv {n : Nat} (h : n < 2 ^ 28) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 n)) <<< 2#5) =
      BitVec.ofNat 64 (4 * n) := by
  have hw : BitVec.ofNat 32 n < 0x10000000#32 := by
    rw [BitVec.lt_def]; simp; omega
  have e : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 n)) <<< 2#5) =
      BitVec.setWidth 64 (BitVec.ofNat 32 n) <<< 2 := by
    generalize BitVec.ofNat 32 n = w at *; bv_decide
  rw [e]; apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq]
  omega

set_option maxHeartbeats 16000000 in
/-- `40006adc`–`40006b58`: `mmap` the code, copy it in, make it executable, flush the icache. -/
theorem jc_map {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {S fp b : Addr} {C : List W}
    {rest : List Byte} (hE : JcE x y S fp) (hS : S.toNat % 16 = 0) (hC : 0 < C.length)
    (hC2 : C.length < 2 ^ 28) :
    ⊢ textCode -∗ osIs os -∗ errno -∗ ptsN (S + 48) (.own 1) rwPerm 4 (BitVec.ofNat 32 C.length) -∗
      ptsN (S + 40) (.own 1) rwPerm 8 b -∗ bytesAt b rwPerm (codeBytes C ++ rest) -∗
      (∀ y', ⌜JcE x y' S fp⌝ -∗ osIs os -∗ errno -∗ ptsN (S + 48) (.own 1) rwPerm 4 (BitVec.ofNat 32 C.length) -∗
        ptsN (S + 40) (.own 1) rwPerm 8 b -∗ bytesAt b rwPerm (codeBytes C ++ rest) -∗
        WP (AExpr.run ⟨&jit_compile+0x7f0#64, y', f⟩) {{ Φ }}) ∧
      (∀ y' mem, ⌜JcE x y' S fp ∧ y' 18 = mem ∧ y' 9 = BitVec.ofNat 64 (pageUp (4 * C.length)) ∧
          mem.toNat % 4 = 0⌝ -∗ codeAt mem C -∗ codeRd mem C -∗ osIs os -∗ errno -∗ ptsN (S + 48) (.own 1) rwPerm 4 (BitVec.ofNat 32 C.length) -∗
        ptsN (S + 40) (.own 1) rwPerm 8 b -∗ bytesAt b rwPerm (codeBytes C ++ rest) -∗
        WP (AExpr.run ⟨&jit_compile+0x498#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x414#64, y, f⟩) {{ Φ }} := by
  iintro #Hc Hos He H48 H40 Hb K
  sl_step Hc with H48
  all_goals try (simp [hE.r2]; bv_omega)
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
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcE x y1 S fp := by subst hy1; jce hE
  have e11 : y1 11 = BitVec.ofNat 64 (pageUp (4 * C.length)) := by
    rw [← hy1]; exact pg_bv hC2
  have hpg : 4096 ≤ pageUp (4 * C.length) ∧ 4 * C.length ≤ pageUp (4 * C.length) ∧
      pageUp (4 * C.length) < 2 ^ 31 ∧ pageUp (4 * C.length) % 4096 = 0 := by
    simp only [pageUp, pageSize]; omega
  iapply mmap_spec y1 f os g1.r0 g1.r3 (by subst hy1; simp [updX, hE.r0])
    (by rw [e11]; simp; omega) (by subst hy1; simp [updX, Sys.MAP_PRIVATE_ANON, hE.r0])
    (by subst hy1; simp [updX, hE.r0]) (by subst hy1; simp [updX, hE.r0]) Φ $$ Hc Hos He
  iintro %v %L %y2 %⟨hcl2, h2v, hv⟩ Hm Hos He
  have g2 : JcE x y2 S fp := g1.clob (hcl2.mono (by simp [callerSaved]))
  have e1 : y1 1 &&& ~~~1#64 = &jit_compile+0x44c#64 := by subst hy1; simp [updX]
  rw [e1]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rcases hv with ⟨rfl, rfl⟩ | ⟨hok, hL⟩
  · rw [if_pos (by rw [h2v, g2.r0]; rfl)]
    icases K with ⟨K, -⟩
    iapply K $$ %_ %(by jce g2) Hos He H48 H40 Hb
  have hvL : v.toNat % 4096 = 0 ∧ v.toNat + L ≤ 2 ^ 47 ∧
      (v.toNat + L ≤ 0x2000000 ∨ 0x20C0000 ≤ v.toNat) := by
    obtain ⟨h1, h2, h3⟩ := hok
    simp [Sys.pageAligned, pageSize, Sys.userTop, Mem.clintBase, Mem.clintSize] at h1 h2 h3
    exact ⟨h1, h2, by omega⟩
  rw [e11] at hL; simp at hL
  rw [Nat.mod_eq_of_lt (by omega), pageUp_of_aligned (by simp only [pageSize]; exact hpg.2.2.2)] at hL
  subst hL
  have e12 : y1 12 = 3#64 := by rw [← hy1]; simp [updX, hE.r0]
  rw [e12, ofProt_rw]
  rw [if_neg (by rw [h2v, g2.r0]; intro h; have := congrArg BitVec.toNat h; simp at this; omega)]
  ihave ⟨Hm1, Hm2⟩ := bytesAt_zeros_split v (m := 4 * C.length) (n := pageUp (4 * C.length)) (by omega) $$ Hm
  ihave ⟨Hb1, Hb2⟩ := (bytesQ_append (codeBytes C) rest b).1 $$ Hb
  sl_step Hc with H48
  all_goals try (simp [updX, g2.r2]; bv_omega)
  sl_step Hc with H40
  all_goals try (simp [updX, g2.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have g3 : JcE x y3 S fp := by subst hy3; jce g2
  have e3 : y3 10 = v ∧ y3 11 = b ∧ y3 12 = BitVec.ofNat 64 (codeBytes C).length ∧ y3 18 = v ∧
      y3 1 = &jit_compile+0x468#64 := by
    subst hy3; simp [updX, h2v, codeBytes_length]; exact sl4_bv hC2
  ihave Hb1 := bytesAt_mv (b := y3 11) e3.2.1.symm $$ Hb1
  ihave Hm1 := bytesAt_mv (b := y3 10) e3.1.symm $$ Hm1
  iapply memcpy_spec y3 f (.own 1) rwPerm rwPerm rfl rfl rfl (codeBytes C) _ (by simp [codeBytes_length])
    (by rw [codeBytes_length]; omega) e3.2.2.1 g3.r0 Φ $$ Hc Hb1 Hm1
  iintro Hb1 Hm1 %y4 %hcl4
  have g4 : JcE x y4 S fp := g3.clob (hcl4.mono (by simp [callerSaved]))
  rw [e3.2.2.2.2]
  have e9 : y4 9 = BitVec.ofNat 64 (pageUp (4 * C.length)) ∧ y4 18 = v := by
    rw [hcl4 9 (by decide), hcl4 18 (by decide), e3.2.2.2.1, ← hy3]
    simp [updX]; rw [hcl2 9 (by decide), ← hy1]; exact pg_bv hC2
  ihave Hm := (bytesQ_append (codeBytes C) (List.replicate (pageUp (4 * C.length) - 4 * C.length) 0) v).2
    $$ [Hm1 Hm2]
  · rw [e3.1, codeBytes_length]; iframe Hm1 Hm2
  rw [show (&jit_compile+0x468#64 : BitVec 64) &&& ~~~1#64 = &jit_compile+0x468#64 from rfl]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y5 hy5
  have e5 : y5 10 = v ∧ y5 11 = BitVec.ofNat 64 (pageUp (4 * C.length)) ∧ y5 12 = 5#64 ∧ y5 0 = 0 ∧
      y5 3 = gpAddr ∧ y5 1 = &jit_compile+0x478#64 := by
    subst hy5; simp [updX, e9, g4.r0, g4.r3]
  have g5 : JcE x y5 S fp := by subst hy5; jce g4
  ihave Hm := bytesAt_mv (b := y5 10) e5.1.symm $$ Hm
  iapply mprotect_spec y5 f os rwPerm _ e5.2.2.2.1 e5.2.2.2.2.1
    (by rw [e5.1]; simp [Sys.pageAligned, pageSize]; exact hvL.1)
    (by rw [e5.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp [codeBytes_length]; omega)
    (by simp [codeBytes_length, pageSize]; rw [show 4 * C.length + (pageUp (4 * C.length) - 4 * C.length) =
      pageUp (4 * C.length) by omega]; exact hpg.2.2.2) Φ $$ Hc Hos He Hm
  iintro %p' %y6 %⟨hcl6, h6⟩ Hm Hos He
  have g6 : JcE x y6 S fp := g5.clob (hcl6.mono (by simp [callerSaved]))
  rw [e5.2.2.2.2.2, show (&jit_compile+0x478#64 : BitVec 64) &&& ~~~1#64 = &jit_compile+0x478#64 from rfl]
  sl_step Hc
  rcases h6 with ⟨h6, rfl⟩ | ⟨h6, rfl⟩
  · rw [if_pos (by rw [h6, g6.r0]; decide)]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y7 hy7
    have e7 : y7 10 = y5 10 ∧ y7 11 = y5 11 ∧ y7 1 = &jit_compile+0x7f0#64 := by
      subst hy7; simp [updX]; rw [hcl6 18 (by decide), hcl6 9 (by decide)]
      exact ⟨by rw [← hy5]; simp [updX, e9], by rw [← hy5]; simp [updX, e9]⟩
    have g7 : JcE x y7 S fp := by subst hy7; jce g6
    ihave Hm := bytesAt_mv (b := y7 10) e7.1.symm $$ Hm
    iapply munmap_spec y7 f os rwPerm _ g7.r0 g7.r3
      (by rw [e7.1, e5.1]; simp [Sys.pageAligned, pageSize]; exact hvL.1)
      (by rw [e7.2.1, e5.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp [codeBytes_length]; omega)
      (by simp [codeBytes_length, pageSize]; rw [show 4 * C.length + (pageUp (4 * C.length) - 4 * C.length) =
        pageUp (4 * C.length) by omega]; exact hpg.2.2.2) Φ $$ Hc Hos He Hm
    iintro %bs' %y8 %⟨hcl8, -⟩ - Hos He
    have g8 : JcE x y8 S fp := g7.clob (hcl8.mono (by simp [callerSaved]))
    rw [e7.2.2, show (&jit_compile+0x7f0#64 : BitVec 64) &&& ~~~1#64 = &jit_compile+0x7f0#64 from rfl]
    icases K with ⟨K, -⟩
    iapply K $$ %_ %g8 Hos He H48 H40 [Hb1 Hb2]
    iapply (bytesQ_append (codeBytes C) rest b).2
    rw [e3.2.1]; iframe Hb1 Hb2
  rw [if_neg (by rw [h6, g6.r0]; decide)]
  rw [e5.2.2.1, e5.1]
  sl_step Hc with H48
  all_goals try (simp [updX, g6.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y7 hy7
  have g7 : JcE x y7 S fp := by subst hy7; jce g6
  iapply flush_icache_spec y7 f os g7.r0 g7.r3 (by decide) Φ $$ Hc Hos He Hm
  iintro %y8 %hcl8 Hr Hos He
  have g8 : JcE x y8 S fp := g7.clob (hcl8.mono (by simp [callerSaved]))
  have e8 : y8 18 = v ∧ y8 9 = BitVec.ofNat 64 (pageUp (4 * C.length)) ∧ y7 1 = &jit_compile+0x494#64 := by
    rw [hcl8 18 (by decide), hcl8 9 (by decide), ← hy7]; simp [updX]
    rw [hcl6 18 (by decide), hcl6 9 (by decide), ← hy5]; simp [updX, e9]
  rw [e8.2.2, show (&jit_compile+0x494#64 : BitVec 64) &&& ~~~1#64 = &jit_compile+0x494#64 from rfl]
  sl_step Hc
  icases Hr with (⟨%h8, Hm⟩ | ⟨%h8, #Hm, #Hk⟩)
  · -- the kernel did not flush the instruction cache: give the code up
    rw [if_pos (by rw [h8, g8.r0]; decide)]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y9 hy9
    have e9' : y9 10 = v ∧ y9 11 = BitVec.ofNat 64 (pageUp (4 * C.length)) ∧ y9 1 = &jit_compile+0x7f0#64 := by
      subst hy9; simp [updX]; exact ⟨e8.1, e8.2.1⟩
    have g9 : JcE x y9 S fp := by subst hy9; jce g8
    ihave Hm := bytesAt_mv (b := y9 10) e9'.1.symm $$ Hm
    iapply munmap_spec y9 f os _ _ g9.r0 g9.r3
      (by rw [e9'.1]; simp [Sys.pageAligned, pageSize]; exact hvL.1)
      (by rw [e9'.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp [codeBytes_length]; omega)
      (by simp [codeBytes_length, pageSize]; rw [show 4 * C.length + (pageUp (4 * C.length) - 4 * C.length) =
        pageUp (4 * C.length) by omega]; exact hpg.2.2.2) Φ $$ Hc Hos He Hm
    iintro %bs' %y10 %⟨hcl10, -⟩ - Hos He
    have g10 : JcE x y10 S fp := g9.clob (hcl10.mono (by simp [callerSaved]))
    rw [e9'.2.2, show (&jit_compile+0x7f0#64 : BitVec 64) &&& ~~~1#64 = &jit_compile+0x7f0#64 from rfl]
    icases K with ⟨K, -⟩
    iapply K $$ %_ %g10 Hos He H48 H40 [Hb1 Hb2]
    iapply (bytesQ_append (codeBytes C) rest b).2
    rw [e3.2.1]; iframe Hb1 Hb2
  rw [if_neg (by rw [h8, g8.r0]; decide)]
  ihave #Hcode := codeAt_intro (p := Perm.ofProt 5#64) (B := v) (by decide) C
    (List.replicate (pageUp (4 * C.length) - 4 * C.length) 0) (by omega) (by omega) (by omega)
    $$ [Hm Hk]
  · iframe Hm Hk
  ihave ⟨#Hm1, -⟩ := (bytesQ_append (codeBytes C) _ v).1 $$ Hm
  ihave #Hrd := code_ptsQ C v $$ Hm1
  icases K with ⟨-, K⟩
  iapply K $$ %_ %v %⟨g8, e8.1, e8.2.1, by omega⟩ Hcode [] Hos He H48 H40 [Hb1 Hb2]
  · unfold codeRd; iexact Hrd
  iapply (bytesQ_append (codeBytes C) rest b).2
  rw [e3.2.1]; iframe Hb1 Hb2
  all_goals first | (simp only [g6.r2]; bv_omega) | (simp only [g2.r2]; bv_omega) |
    (simp only [hE.r2]; bv_omega) | bv_omega

omit G HG in
theorem sext_ofInt {v : Int} (h1 : -2 ^ 31 ≤ v) (h2 : v < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 v) = BitVec.ofInt 64 v := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt, BitVec.toInt_ofInt,
    Int.bmod_eq_of_le_mul_two (by omega) (by omega), Int.bmod_eq_of_le_mul_two (by omega) (by omega)]

omit G HG in
theorem offW_pos {v : Int} (h : 0 ≤ v) (h2 : v < 2 ^ 28) :
    BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofInt 64 v) <<< 2#5)) =
      offW v := by
  unfold offW; rw [if_pos h]
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
  rw [show (4 : Int) * (m : Int) = ((4 * m : Nat) : Int) by push_cast; rfl, BitVec.ofInt_natCast,
    BitVec.ofInt_natCast]
  have e2 : ∀ w : BitVec 64, BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 w <<< 2#5)) =
      BitVec.extractLsb' 0 32 w <<< 2 := by
    intro w; bv_decide
  rw [e2]; apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq]; omega

omit G HG in
theorem offW_neg {v : Int} (h : v < 0) : BitVec.extractLsb' 0 32 (0#64 + 18446744073709551615#64) = offW v := by
  unfold offW; rw [if_neg (by omega)]; decide

omit G HG in
theorem inc_bv {k : Nat} (h : k + 1 < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 k + 1#64)) = BitVec.ofNat 64 (k + 1) := by
  rw [show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 k + 1#64) = BitVec.ofNat 32 (k + 1) by
    apply BitVec.eq_of_toNat_eq; simp; try omega]
  exact sext_ofNat h

set_option maxHeartbeats 16000000 in
/-- `40006b9c`–`40006bc0`: the loop filling the `pc_map` of the `JitCode`. -/
theorem jc_offs {x f : Nat → BitVec 64} {Φ : Byte → IP} {S fp pm tab : Addr} {P : List Int} {n : Nat}
    (hP : P.length = n) (hn : n < 2 ^ 28) (hv : ∀ v ∈ P, -2 ^ 31 ≤ v ∧ v < 2 ^ 28)
    (hpm : pm.toNat % 4 = 0) (htab : tab.toNat % 4 = 0) (hfp : fp.toNat % 4 = 0) :
    ∀ (k : Nat) (y : Nat → BitVec 64), k < n → JcE x y S fp →
      y 11 = pm + BitVec.ofNat 64 (4 * k) → y 12 = BitVec.ofNat 64 k → y 14 = tab + BitVec.ofNat 64 (4 * k) →
      ⊢ textCode -∗ □ ptsN (fp + 40#64) .discard rwPerm 4 (BitVec.ofNat 32 n) -∗
        bytesAt pm rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗
        bytesAt tab rwPerm (codeBytes (offs P k) ++ List.replicate (4 * (n - k)) 0) -∗
        (∀ y', ⌜JcE x y' S fp ∧ y' 22 = y 22⌝ -∗ bytesAt pm rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗
          bytesAt tab rwPerm (codeBytes (offs P n)) -∗ WP (AExpr.run ⟨&jit_compile+0x500#64, y', f⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&jit_compile+0x4d8#64, y, f⟩) {{ Φ }}
  | k, y, hk, hE, h11, h12, h14 => by
    iintro #Hc #Hn Hpm Htab K
    have hkP : k < P.length := by omega
    have hg : P.getD k (-1) = P[k] := by simp [List.getD_eq_getElem?_getD, hkP]
    have hvk : -2 ^ 31 ≤ P.getD k (-1) ∧ P.getD k (-1) < 2 ^ 28 := by rw [hg]; exact hv _ (List.getElem_mem hkP)
    ihave ⟨Hw, Hpb⟩ := code_rd0 (P.map (BitVec.ofInt 32)) pm k (BitVec.ofInt 32 (P.getD k (-1)))
      (by simp [List.getD_eq_getElem?_getD, hkP]) $$ Hpm
    ihave ⟨⟨%v0, Ho⟩, Htb⟩ := code_ext (offs P k) (List.replicate (4 * (n - k)) 0) tab (by simp; omega) $$ Htab
    sl_step Hc
    all_goals try (rw [h11]; done)
    rw [sext_ofInt (by omega) (by omega)]
    sl_step Hc
    sl_step Hc
    rw [hE.r0]
    by_cases hneg : P.getD k (-1) < 0
    · rw [if_pos (show (BitVec.ofInt 64 (P.getD k (-1))).slt 0 = true from (slt_ofInt0 hvk.1 (by omega)).2 hneg)]
      sl_step Hc with Ho
      all_goals try (simp [updX, h14, offs_length]; done)
      ihave Hn1 := Hn
      sl_step Hc with Hn1
      all_goals try (simp [updX, hE.r8]; done)
      all_goals try (simp [updX, hE.r8]; bv_omega)
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      rw [h12, inc_bv (by omega), sext_ofNat (show n < 2 ^ 31 by omega),
        slt_ofNat64 (a := k + 1) (b := n) (by omega) (by omega)]
      ihave Htab := Htb $$ Ho
      ihave Hpm := Hpb $$ Hw
      rw [show (4294967295#32 : BitVec 32) = offW (P.getD k (-1)) by unfold offW; rw [if_neg (by omega)]; decide,
        ← offs_succ, show List.drop 4 (List.replicate (4 * (n - k)) 0) = List.replicate (4 * (n - (k + 1))) (0 : Byte)
          by simp; omega]
      sl_regs z hz
      by_cases hk1 : k + 1 < n
      · rw [if_pos (by simp [hk1])]
        iapply jc_offs (x := x) (S := S) (f := f) (Φ := Φ) hP hn hv hpm htab hfp (k + 1) z hk1 (by subst hz; jce hE)
          (by subst hz; simp [updX, h11]; bv_omega) (by subst hz; simp [updX]) (by subst hz; simp [updX, h14]; bv_omega)
          $$ Hc Hn Hpm Htab
        iintro %y' %⟨g', h22⟩
        iapply K $$ %y' %⟨g', by rw [h22, ← hz]; simp [updX]⟩
      · rw [if_neg (by simp [hk1])]
        iapply K $$ %z %⟨by subst hz; jce hE, by rw [← hz]; simp [updX]⟩ Hpm
        rw [show k + 1 = n by omega]; simp; iexact Htab
    · rw [if_neg (show ¬(BitVec.ofInt 64 (P.getD k (-1))).slt 0 = true from fun h => hneg ((slt_ofInt0 hvk.1 (by omega)).1 h))]
      sl_step Hc
      sl_step Hc with Ho
      all_goals try (simp [updX, h14, offs_length]; done)
      ihave Hn1 := Hn
      sl_step Hc with Hn1
      all_goals try (simp [updX, hE.r8]; done)
      all_goals try (simp [updX, hE.r8]; bv_omega)
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      rw [h12, inc_bv (by omega), sext_ofNat (show n < 2 ^ 31 by omega),
        slt_ofNat64 (a := k + 1) (b := n) (by omega) (by omega)]
      ihave Htab := Htb $$ Ho
      ihave Hpm := Hpb $$ Hw
      rw [offW_pos (by omega) hvk.2,
        ← offs_succ, show List.drop 4 (List.replicate (4 * (n - k)) 0) = List.replicate (4 * (n - (k + 1))) (0 : Byte)
          by simp; omega]
      sl_regs z hz
      by_cases hk1 : k + 1 < n
      · rw [if_pos (by simp [hk1])]
        iapply jc_offs (x := x) (S := S) (f := f) (Φ := Φ) hP hn hv hpm htab hfp (k + 1) z hk1 (by subst hz; jce hE)
          (by subst hz; simp [updX, h11]; bv_omega) (by subst hz; simp [updX]) (by subst hz; simp [updX, h14]; bv_omega)
          $$ Hc Hn Hpm Htab
        iintro %y' %⟨g', h22⟩
        iapply K $$ %y' %⟨g', by rw [h22, ← hz]; simp [updX]⟩
      · rw [if_neg (by simp [hk1])]
        iapply K $$ %z %⟨by subst hz; jce hE, by rw [← hz]; simp [updX]⟩ Hpm
        rw [show k + 1 = n by omega]; simp; iexact Htab
  termination_by k _ _ _ _ _ _ => n - k

set_option maxHeartbeats 16000000 in
/-- `40006b5c`–`40006bc0`: allocate the `JitCode` and its `pc_map`, and fill the latter. -/
theorem jc_tab {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pr : Perm} {S fp pmA mem sz : Addr}
    {P : List Int} {n : Nat} {lw : BitVec 32} (g : JcE x y S fp) (hS : S.toNat % 16 = 0) (hpr : pr.r = true)
    (hfp : fp.toNat % 4 = 0) (hpm : pmA.toNat % 4 = 0) (h18 : y 18 = mem) (h9 : y 9 = sz)
    (hP : P.length = n) (h1 : 1 ≤ n) (hn : n < 2 ^ 28) (hv : ∀ v ∈ P, -2 ^ 31 ≤ v ∧ v < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pr -∗ □ Φ 1 -∗ □ ptsN (fp + 40#64) .discard rwPerm 4 (BitVec.ofNat 32 n) -∗
      slots (S - 144) 18 -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
      ptsN (S + 48) (.own 1) rwPerm 4 lw -∗ ptsN (S + 56) (.own 1) rwPerm 8 pmA -∗
      bytesAt pmA rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗
      (∀ y' jc tab, ⌜JcE x y' S fp ∧ y' 22 = jc ∧ jc.toNat % 8 = 0 ∧ tab.toNat % 4 = 0⌝ -∗
        slots (S - 144) 18 -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
        ptsN (S + 48) (.own 1) rwPerm 4 lw -∗ ptsN (S + 56) (.own 1) rwPerm 8 pmA -∗
        bytesAt pmA rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗
        ptsN jc (.own 1) rwPerm 8 mem -∗ ptsN (jc + 16#64) (.own 1) rwPerm 8 tab -∗
        bytesAt tab rwPerm (codeBytes (offs P n)) -∗
        WP (AExpr.run ⟨&jit_compile+0x500#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x498#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hn Hs Hos HS He HA H48 H56 Hpm K
  sl_step Hc
  sl_step Hc
  sl_regs v1 hv1
  iapply xmalloc_spec (x := v1) (f := f) (os := os) (Φ := Φ) (pm := pr)
    (by subst hv1; simp [updX, g.r0]) (by subst hv1; simp [updX, g.r3])
    (by subst hv1; simp [updX, g.r2]; exact hS) hpr $$ Hc HR HΦ [Hs] Hos HS He HA
  · subst hv1; simp [updX, g.r2]; iexact Hs
  have e1 : v1 1 &&& 18446744073709551614#64 = &jit_compile+0x4a0#64 := by subst hv1; simp [updX]
  have e2 : v1 2 = S := by subst hv1; simp [updX, g.r2]
  have e10 : xmSize (v1 10) = 32 := by subst hv1; simp [updX, xmSize, g.r0]
  unfold xmK; rw [e1, e2, e10]
  iintro %y1 %hc1 Hm1 HA Hs Hos HS He
  have g1 : JcE x y1 S fp := by
    apply JcE.clob _ hc1; subst hv1; jce; exact g
  have m18 : y1 18 = mem := by rw [hc1 18 (by decide), ← h18, ← hv1]; simp [updX]
  have m9 : y1 9 = sz := by rw [hc1 9 (by decide), ← h9, ← hv1]; simp [updX]
  ihave ⟨%hm, -, -, Hj⟩ := mblock_eq.1 $$ Hm1
  ihave ⟨Hj0, Hj⟩ := bytesAt_zeros_split (y1 10) (m := 8) (n := 32) (by omega) $$ Hj
  ihave ⟨Hj8, Hj⟩ := bytesAt_zeros_split _ (m := 8) (n := 32 - 8) (by omega) $$ Hj
  ihave ⟨Hj16, Hj⟩ := bytesAt_zeros_split _ (m := 8) (n := 32 - 8 - 8) (by omega) $$ Hj
  ihave ⟨Hj24, -⟩ := bytesAt_zeros_split _ (m := 4) (n := 32 - 8 - 8 - 8) (by omega) $$ Hj
  ihave ⟨%w0, Hj0⟩ := zpts _ _ $$ Hj0
  ihave ⟨%w8, Hj8⟩ := zpts _ _ $$ Hj8
  ihave ⟨%w16, Hj16⟩ := zpts _ _ $$ Hj16
  ihave ⟨%w24, Hj24⟩ := zpts _ _ $$ Hj24
  sl_step Hc with H48
  all_goals try (simp [g1.r2]; done)
  all_goals try (simp [g1.r2]; bv_omega)
  ihave Hn1 := Hn
  sl_step Hc with Hn1
  all_goals try (simp [updX, g1.r8]; done)
  all_goals try (simp [updX, g1.r8]; bv_omega)
  sl_step Hc
  sl_step Hc
  all_goals try (simp [updX]; bv_omega)
  sl_step Hc
  all_goals try (simp [updX]; bv_omega)
  sl_step Hc
  all_goals try (simp [updX]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs v2 hv2
  have z1 := xm_sz (n := n) h1 (by omega)
  iapply xmalloc_spec (x := v2) (f := f) (os := os) (Φ := Φ) (pm := pr)
    (by subst hv2; simp [updX, g1.r0]) (by subst hv2; simp [updX, g1.r3])
    (by subst hv2; simp [updX, g1.r2]; exact hS) hpr $$ Hc HR HΦ [Hs] Hos HS He HA
  · subst hv2; simp [updX, g1.r2]; iexact Hs
  have f1 : v2 1 &&& 18446744073709551614#64 = &jit_compile+0x4c0#64 := by subst hv2; simp [updX]
  have f2 : v2 2 = S := by subst hv2; simp [updX, g1.r2]
  have f10 : xmSize (v2 10) = 4 * n := by subst hv2; simp only [updX]; simp; exact z1.1
  unfold xmK; rw [f1, f2, f10]
  iintro %y2 %hc2 Hm2 HA Hs Hos HS He
  have g2 : JcE x y2 S fp := by
    apply JcE.clob _ hc2; subst hv2; jce; exact g1
  have n22 : y2 22 = y1 10 := by rw [hc2 22 (by decide), ← hv2]; simp [updX]
  have n18 : y2 18 = mem := by rw [hc2 18 (by decide), ← hv2]; simp [updX, m18]
  have n9 : y2 9 = sz := by rw [hc2 9 (by decide), ← hv2]; simp [updX, m9]
  ihave ⟨%hm2, -, -, Ht⟩ := mblock_eq.1 $$ Hm2
  ihave Hn2 := Hn
  sl_step Hc with Hn2
  all_goals try (simp [updX, g2.r8]; done)
  all_goals try (simp [updX, g2.r8]; bv_omega)
  sl_step Hc
  all_goals try (simp [updX, n22]; bv_omega)
  sl_step Hc
  sl_step Hc
  rw [g2.r0, sext_ofNat (show n < 2 ^ 31 by omega), show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
    slt_ofNat64 (a := 0) (b := n) (by omega) (by omega), if_neg (by simp; omega)]
  sl_step Hc with H56
  all_goals try (simp [updX, g2.r2]; done)
  all_goals try (simp [updX, g2.r2]; bv_omega)
  sl_step Hc
  sl_regs z hz
  have ht0 : (y2 10).toNat % 4 = 0 := by omega
  iapply jc_offs (x := x) (S := S) (f := f) (Φ := Φ) (pm := pmA) (tab := y2 10) hP hn hv hpm ht0 hfp 0 z
    (by omega) (by subst hz; jce g2) (by subst hz; simp [updX]) (by subst hz; simp [updX, g2.r0])
    (by subst hz; simp [updX]) $$ Hc Hn Hpm [Ht]
  · simp [offs, codeBytes]; iexact Ht
  iintro %y' %⟨g', h22⟩ Hpm Ht
  iapply K $$ %y' %(y1 10) %(y2 10) %⟨g', by rw [h22, ← hz]; simp [updX, n22], by omega, ht0⟩ Hs Hos HS He HA
    H48 H56 Hpm [Hj0] [Hj16] Ht
  · simp [updX]; rw [← m18]; iexact Hj0
  · rw [show y1 10 + 16#64 = y1 10 + 8#64 + 8#64 by bv_omega]; iexact Hj16

omit G HG in
theorem compile_buf_pos (i : JIn) : 0 < (compile i).buf.length := by
  rw [compile_eq, genFixups_len]
  have h := (loopEnd_fixC i 0).2.1.length_le
  have e : (traj i 0).2 = proState i (faState i (initState i)) := by
    show startState i = _; exact startState_pro i
  rw [e] at h
  simp [proState, proCode_eq] at h; omega

theorem jJ_raw {j : Addr} {de ep t : Nat} {gs : List Nat} {fl : Bool} :
    (∃ w : BitVec (8 * 8), ptsN j (.own 1) rwPerm 8 w) ∗ (∃ w : BitVec (8 * 8), ptsN (j + 8#64) (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec (8 * 4), ptsN (j + 16#64) (.own 1) rwPerm 4 w) ∗
    (∃ w : BitVec (8 * 4), ptsN (j + 20#64) (.own 1) rwPerm 4 w) ∗
    (∃ w : BitVec (8 * 8), ptsN (j + 24#64) (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec (8 * 8), ptsN (j + 32#64) (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec (8 * 4), ptsN (j + 40#64) (.own 1) rwPerm 4 w) ∗
    (∃ w : BitVec (8 * 4), ptsN (j + 44#64) (.own 1) rwPerm 4 w) ∗ jDE j de ep ∗ jGuards j gs t ∗
    (∃ w : BitVec (8 * 8), ptsN (j + 320#64) (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec (8 * 8), ptsN (j + 328#64) (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec (8 * 8), ptsN (j + 336#64) (.own 1) rwPerm 8 w) ∗ jFailed j fl ∗ anyBytes (j + 345#64) 7 ⊢
      slots j 44 := by
  unfold jDE jGuards jFailed
  iintro ⟨⟨%a0, H0⟩, ⟨%a8, H8⟩, ⟨%a16, H16⟩, ⟨%a20, H20⟩, ⟨%a24, H24⟩, ⟨%a32, H32⟩, ⟨%a40, H40⟩, ⟨%a44, H44⟩,
    ⟨H48, H52⟩, ⟨%vs, %hv, H56, H312, H316⟩, ⟨%a320, H320⟩, ⟨%a328, H328⟩, ⟨%a336, H336⟩, H344, H345⟩
  ihave H := pts_any $$ H0
  ihave H := pts_app (a := j) (b := j + 8#64) 8 8 (by bv_omega) $$ [H H8]; · iframe H H8
  ihave H := pts_app (a := j) (b := j + 16#64) 16 4 (by bv_omega) $$ [H H16]; · iframe H H16
  ihave H := pts_app (a := j) (b := j + 20#64) 20 4 (by bv_omega) $$ [H H20]; · iframe H H20
  ihave H := pts_app (a := j) (b := j + 24#64) 24 8 (by bv_omega) $$ [H H24]; · iframe H H24
  ihave H := pts_app (a := j) (b := j + 32#64) 32 8 (by bv_omega) $$ [H H32]; · iframe H H32
  ihave H := pts_app (a := j) (b := j + 40#64) 40 4 (by bv_omega) $$ [H H40]; · iframe H H40
  ihave H := pts_app (a := j) (b := j + 44#64) 44 4 (by bv_omega) $$ [H H44]; · iframe H H44
  ihave H := pts_app (a := j) (b := j + 48#64) 48 4 (by bv_omega) $$ [H H48]; · iframe H H48
  ihave H := pts_app (a := j) (b := j + 52#64) 52 4 (by bv_omega) $$ [H H52]; · iframe H H52
  ihave H56 := anyBytes_of (n := 256) (by rw [codeBytes_length, hv.2.1]) $$ H56
  ihave H := any_app (a := j) (b := j + 56#64) 56 256 (by bv_omega) $$ [H H56]; · iframe H H56
  ihave H := pts_app (a := j) (b := j + 312#64) 312 4 (by bv_omega) $$ [H H312]; · iframe H H312
  ihave H := pts_app (a := j) (b := j + 316#64) 316 4 (by bv_omega) $$ [H H316]; · iframe H H316
  ihave H := pts_app (a := j) (b := j + 320#64) 320 8 (by bv_omega) $$ [H H320]; · iframe H H320
  ihave H := pts_app (a := j) (b := j + 328#64) 328 8 (by bv_omega) $$ [H H328]; · iframe H H328
  ihave H := pts_app (a := j) (b := j + 336#64) 336 8 (by bv_omega) $$ [H H336]; · iframe H H336
  ihave H := pts_app (a := j) (b := j + 344#64) 344 1 (by bv_omega) $$ [H H344]; · iframe H H344
  ihave H := any_app (a := j) (b := j + 345#64) 345 7 (by bv_omega) $$ [H H345]; · iframe H H345
  unfold anyBytes
  icases H with ⟨%bs, %hbs, H⟩
  iapply bytes_slots 44 j bs (by simp at hbs; omega) $$ H

theorem any_slots {a : Addr} {k : Nat} : anyBytes a (8 * k) ⊢ slots a k := by
  unfold anyBytes
  iintro ⟨%bs, %hbs, H⟩
  iapply bytes_slots k a bs hbs $$ H

/-- Reassemble the frame of `jit_compile` (stack pointer `S`). -/
theorem jc_frame {S : Addr} {x : Nat → BitVec 64} :
    slots (S - 464) 12 ∗ slots (S - 368) 46 ∗ (∃ w : BitVec (8 * 8), ptsN S (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec (8 * 8), ptsN (S + 8) (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec (8 * 8), ptsN (S + 16) (.own 1) rwPerm 8 w) ∗ jS24 S ∗ slots (S + 32) 44 ∗ slots (S + 384) 1 ∗
    jcSv S x ⊢ slots (S - 464) 120 := by
  unfold jcSv
  iintro ⟨H1, H2, ⟨%a, H3⟩, ⟨%b, H4⟩, ⟨%c, H5⟩, ⟨%d, H6⟩, H7, H8, Sv⟩
  sl_unsave Sv
  ihave H := slots_any 12 _ $$ H1
  ihave H2 := slots_any 46 _ $$ H2
  ihave H := any_app (a := S - 464) (b := S - 368) 96 368 (by bv_omega) $$ [H H2]; · iframe H H2
  ihave H := pts_app (a := S - 464) (b := S) 464 8 (by bv_omega) $$ [H H3]; · iframe H H3
  ihave H := pts_app (a := S - 464) (b := S + 8) 472 8 (by bv_omega) $$ [H H4]; · iframe H H4
  ihave H := pts_app (a := S - 464) (b := S + 16) 480 8 (by bv_omega) $$ [H H5]; · iframe H H5
  ihave H := pts_app (a := S - 464) (b := S + 24#64) 488 8 (by bv_omega) $$ [H H6]; · iframe H H6
  ihave H7 := slots_any 44 _ $$ H7
  ihave H := any_app (a := S - 464) (b := S + 32) 496 352 (by bv_omega) $$ [H H7]; · iframe H H7
  ihave H8 := slots_any 1 _ $$ H8
  ihave H := any_app (a := S - 464) (b := S + 384) 848 8 (by bv_omega) $$ [H H8]; · iframe H H8
  sl_slots T : slots (S + 392) 13
  ihave T := slots_any 13 _ $$ T
  ihave H := any_app (a := S - 464) (b := S + 392) 856 104 (by bv_omega) $$ [H T]; · iframe H T
  iapply any_slots (k := 120) $$ H

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `40006f3c` to the return: free the buffers and reassemble the frame. -/
theorem jc_out {x y f : Nat → BitVec 64} {Φ : Byte → IP} {fp : Addr} {de ep t : Nat} {gs : List Nat} {fl : Bool}
    (R : Addr → IP) (hE : JcE x y (x 2 - 496) fp) (hsp : (x 2).toNat % 16 = 0) :
    ⊢ textCode -∗ R (y 22) -∗ jcSv (x 2 - 496) x -∗ slots (x 2 - 496 - 464) 12 -∗ slots (x 2 - 496 - 368) 46 -∗
      (∃ w : BitVec (8 * 8), ptsN (x 2 - 496) (.own 1) rwPerm 8 w) -∗
      (∃ w : BitVec (8 * 8), ptsN (x 2 - 496 + 8) (.own 1) rwPerm 8 w) -∗
      (∃ w : BitVec (8 * 8), ptsN (x 2 - 496 + 16) (.own 1) rwPerm 8 w) -∗ jS24 (x 2 - 496) -∗
      slots (x 2 - 496 + 384) 1 -∗
      (∃ w : BitVec (8 * 8), ptsN (x 2 - 496 + 32) (.own 1) rwPerm 8 w) -∗
      (∃ w : BitVec (8 * 8), ptsN (x 2 - 496 + 40) (.own 1) rwPerm 8 w ∗ freeable w) -∗
      (∃ w : BitVec (8 * 4), ptsN (x 2 - 496 + 32 + 16#64) (.own 1) rwPerm 4 w) -∗
      (∃ w : BitVec (8 * 4), ptsN (x 2 - 496 + 32 + 20#64) (.own 1) rwPerm 4 w) -∗
      (∃ w : BitVec (8 * 8), ptsN (x 2 - 496 + 56) (.own 1) rwPerm 8 w ∗ freeable w) -∗
      (∃ w : BitVec (8 * 8), ptsN (x 2 - 496 + 64) (.own 1) rwPerm 8 w ∗ freeable w) -∗
      (∃ w : BitVec (8 * 4), ptsN (x 2 - 496 + 32 + 40#64) (.own 1) rwPerm 4 w) -∗
      (∃ w : BitVec (8 * 4), ptsN (x 2 - 496 + 32 + 44#64) (.own 1) rwPerm 4 w) -∗
      jDE (x 2 - 496 + 32) de ep -∗ jGuards (x 2 - 496 + 32) gs t -∗
      (∃ w : BitVec (8 * 8), ptsN (x 2 - 496 + 352) (.own 1) rwPerm 8 w ∗ freeable w) -∗
      (∃ w : BitVec (8 * 8), ptsN (x 2 - 496 + 360) (.own 1) rwPerm 8 w ∗ freeable w) -∗
      (∃ w : BitVec (8 * 8), ptsN (x 2 - 496 + 368) (.own 1) rwPerm 8 w ∗ freeable w) -∗
      jFailed (x 2 - 496 + 32) fl -∗ anyBytes (x 2 - 496 + 32 + 345#64) 7 -∗ allocInv -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ R (x' 10) -∗ slots (x 2 - 960) 120 -∗ allocInv -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x800#64, y, f⟩) {{ Φ }} := by
  iintro #Hc HR Hsv H12 H46 H0 H8 H16 H24 H384 HJ0 ⟨%w2, HJ8, F2⟩ HJ16 HJ20 ⟨%w1, HJ24, F1⟩ ⟨%w3, HJ32, F3⟩
    HJ40 HJ44 HDE HG ⟨%w4, H352, F4⟩ ⟨%w5, H360, F5⟩ ⟨%w6, H368, F6⟩ HF HJr HA K
  iapply jc_frees hE hsp $$ Hc Hsv HJ24 HJ8 HJ32 H352 H360 H368 HA F1 F2 F3 F4 F5 F6
  iintro %x' %⟨hc, h10⟩ Hsv HJ24 HJ8 HJ32 H352 H360 H368 HA
  iapply K $$ %x' %hc [HR] [Hsv HJ24 HJ8 HJ32 H352 H360 H368 H12 H46 H0 H8 H16 H24 H384 HJ0 HJ16 HJ20 HJ40
    HJ44 HDE HG HF HJr] HA
  · rw [h10]; iexact HR
  rw [show x 2 - 960 = x 2 - 496 - 464 by bv_omega]
  iapply jc_frame (x := x)
  iframe H12 H46 H0 H8 H16 H24 H384 Hsv
  iapply jJ_raw (de := de) (ep := ep) (t := t) (gs := gs) (fl := fl)
  iframe HJ0 HJ16 HJ20 HJ40 HJ44 HDE HG HF HJr
  isplitl [HJ8]; · iexists w2; iapply ptsN_mv (by bv_omega) $$ HJ8
  isplitl [HJ24]; · iexists w1; iapply ptsN_mv (by bv_omega) $$ HJ24
  isplitl [HJ32]; · iexists w3; iapply ptsN_mv (by bv_omega) $$ HJ32
  isplitl [H352]; · iexists w4; iapply ptsN_mv (by bv_omega) $$ H352
  isplitl [H360]; · iexists w5; iapply ptsN_mv (by bv_omega) $$ H360
  iexists w6; iapply ptsN_mv (by bv_omega) $$ H368

theorem ex_ptsF {a : Addr} {dq : DFrac} {p : Perm} {w : BitVec 64} :
    ptsN a dq p 8 w ∗ freeable w ⊢ ∃ w : BitVec (8 * 8), ptsN a dq p 8 w ∗ freeable w := by
  iintro ⟨H, F⟩; iexists w; isplitl [H]; iexact H; iexact F

theorem ex_pts {a : Addr} {dq : DFrac} {p : Perm} {n : Nat} {w : BitVec (8 * n)} :
    ptsN a dq p n w ⊢ ∃ w : BitVec (8 * n), ptsN a dq p n w := by
  iintro H; iexists w; iexact H

omit HG in
/-- The dump's stack: the `K` words below the frame and the 58 words below `sp` (`x 2 - 496`). -/
theorem jc_stk {X : Addr} {K : Nat} (h : 8 * (K + 120) ≤ X.toNat) :
    slots (X - 496 - BitVec.ofNat 64 (8 * (K + 58))) (K + 58) ⊣⊢
      slots (X - 960 - BitVec.ofNat 64 (8 * K)) K ∗ slots (X - 496 - 464) 12 ∗ slots (X - 496 - 368) 46 := by
  have h1 := slots_split (a := X - 960 - BitVec.ofNat 64 (8 * K)) (b := X - 496 - 464) K 58 (by bv_omega)
  have h2 := slots_split (a := X - 496 - 464) (b := X - 496 - 368) 12 46 (by bv_omega)
  rw [show X - 496 - BitVec.ofNat 64 (8 * (K + 58)) = X - 960 - BitVec.ofNat 64 (8 * K) by bv_omega]
  constructor
  · iintro H
    ihave ⟨A, B⟩ := h1.1 $$ H
    ihave ⟨B1, B2⟩ := h2.1 $$ B
    iframe A B1 B2
  · iintro ⟨A, B1, B2⟩
    iapply h1.2
    isplitl [A]; iexact A
    iapply h2.2; iframe B1 B2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `+0x800` to the return, with the world closed: reopen it for the frees (`jc_out`). -/
theorem jc_fend {x y f : Nat → BitVec 64} {Φ : Byte → IP} {fi : FnInfo} {fp fq : Addr} {K de ep t : Nat}
    {gs : List Nat} {fl : Bool} (R : Addr → IP) (hE : JcE x y (x 2 - 496) fq) (hsp : (x 2).toNat % 16 = 0)
    (hsl : 8 * (K + 120) ≤ (x 2).toNat) :
    ⊢ textCode -∗ □ objAt fp (.fn fi) -∗ R (y 22) -∗ jcSv (x 2 - 496) x -∗
      slots (x 2 - 496 - BitVec.ofNat 64 (8 * (K + 58))) (K + 58) -∗
      (∃ w : BitVec (8 * 8), ptsN (x 2 - 496) (.own 1) rwPerm 8 w) -∗
      (∃ w : BitVec (8 * 8), ptsN (x 2 - 496 + 8) (.own 1) rwPerm 8 w) -∗
      (∃ w : BitVec (8 * 8), ptsN (x 2 - 496 + 16) (.own 1) rwPerm 8 w) -∗ jS24 (x 2 - 496) -∗
      slots (x 2 - 496 + 384) 1 -∗
      (∃ w : BitVec (8 * 8), ptsN (x 2 - 496 + 32) (.own 1) rwPerm 8 w) -∗
      (∃ w : BitVec (8 * 8), ptsN (x 2 - 496 + 40) (.own 1) rwPerm 8 w ∗ freeable w) -∗
      (∃ w : BitVec (8 * 4), ptsN (x 2 - 496 + 32 + 16#64) (.own 1) rwPerm 4 w) -∗
      (∃ w : BitVec (8 * 4), ptsN (x 2 - 496 + 32 + 20#64) (.own 1) rwPerm 4 w) -∗
      (∃ w : BitVec (8 * 8), ptsN (x 2 - 496 + 56) (.own 1) rwPerm 8 w ∗ freeable w) -∗
      (∃ w : BitVec (8 * 8), ptsN (x 2 - 496 + 64) (.own 1) rwPerm 8 w ∗ freeable w) -∗
      (∃ w : BitVec (8 * 4), ptsN (x 2 - 496 + 32 + 40#64) (.own 1) rwPerm 4 w) -∗
      (∃ w : BitVec (8 * 4), ptsN (x 2 - 496 + 32 + 44#64) (.own 1) rwPerm 4 w) -∗
      jDE (x 2 - 496 + 32) de ep -∗ jGuards (x 2 - 496 + 32) gs t -∗
      (∃ w : BitVec (8 * 8), ptsN (x 2 - 496 + 352) (.own 1) rwPerm 8 w ∗ freeable w) -∗
      (∃ w : BitVec (8 * 8), ptsN (x 2 - 496 + 360) (.own 1) rwPerm 8 w ∗ freeable w) -∗
      (∃ w : BitVec (8 * 8), ptsN (x 2 - 496 + 368) (.own 1) rwPerm 8 w ∗ freeable w) -∗
      jFailed (x 2 - 496 + 32) fl -∗ anyBytes (x 2 - 496 + 32 + 345#64) 7 -∗ rtWorld -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ R (x' 10) -∗ slots (x 2 - 960) 120 -∗
        slots (x 2 - 960 - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x800#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #Ho HR Hsv Hst H0 H8 H16 H24 H384 HJ0 HJ8 HJ16 HJ20 HJ24 HJ32 HJ40 HJ44 HDE HG H352 H360 H368
    HF HJr HW K
  ihave ⟨Hlo, H12, H46⟩ := (jc_stk hsl).1 $$ Hst
  ihave ⟨%os, Hos, HS, He, HA, Hb, Hcl⟩ := rtWorld_fnOs $$ Ho HW
  iapply jc_out (de := de) (ep := ep) (t := t) (gs := gs) (fl := fl) R hE hsp $$ Hc HR Hsv H12 H46 H0 H8 H16
    H24 H384 HJ0 HJ8 HJ16 HJ20 HJ24 HJ32 HJ40 HJ44 HDE HG H352 H360 H368 HF HJr HA
  iintro %x' %hc HR Hs HA
  iapply K $$ %x' %hc HR Hs Hlo [Hcl Hos HS He HA Hb]
  iapply Hcl $$ Hos HS He HA Hb

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
spec_holds jc_fin := by
  iintro #Hc #HC #HΦ #Ho #O12 #O13 Hsv H8 H16 H24 H384 HJr HW Hlo Cl Hgl HJn K
  ihave #HR := rtCtx_rt $$ HC
  ihave #Hfn := objAt_fnRo $$ Ho
  ihave %hb := fnRo_bnd $$ Hfn
  obtain ⟨b1, b2, -, -, -⟩ := hb
  have hS : (x 2 - 496).toNat % 16 = 0 := by bv_omega
  have hK : 8 * (K + 58) ≤ (x 2 - 496).toNat := by bv_omega
  ihave ⟨Hsl, Hos, HS, He, HA, HJ, HF, HGd, HT, Hfix, Hfn0, Hs12, Hw, Hpm, HDE, Hfb⟩ := jcW_open $$ HW
  unfold jFix jTypes jPcMap jBuf
  icases Hfix with ⟨%fxP, %fcap, %frest, -, Hf32, Hf40, Hf44, Hfo⟩
  icases HT with ⟨%ps, %pq, %pl, -, H320, H328, H336, Hm1, Hm2, Hm3⟩
  ihave F3 := oldBlk_freeable $$ Hfo
  ihave F4 := mblock_freeable $$ Hm1
  ihave F5 := mblock_freeable $$ Hm2
  ihave F6 := mblock_freeable $$ Hm3
  icases Hpm with ⟨%pmA, Hp24, Hpmb⟩
  icases HJ with ⟨%b, %cap, %rest, %hbuf, Hb8, Hb16, Hb20, Hbob⟩
  ihave Hf32 := ptsN_mv (b := x 2 - 496 + 64) (by bv_omega) $$ Hf32
  ihave H320 := ptsN_mv (b := x 2 - 496 + 352) (by bv_omega) $$ H320
  ihave H328 := ptsN_mv (b := x 2 - 496 + 360) (by bv_omega) $$ H328
  ihave H336 := ptsN_mv (b := x 2 - 496 + 368) (by bv_omega) $$ H336
  ihave Hp24 := ptsN_mv (b := x 2 - 496 + 56) (by bv_omega) $$ Hp24
  ihave Hb8 := ptsN_mv (b := x 2 - 496 + 40) (by bv_omega) $$ Hb8
  ihave Hb16 := ptsN_mv (b := x 2 - 496 + 48) (by bv_omega) $$ Hb16
  unfold jFailed
  sl_step Hc with HF
  all_goals try (simp [hE.r2]; bv_omega)
  sl_step Hc
  ihave Hb20 := ex_pts $$ Hb20
  ihave Hf32 := ex_ptsF $$ [Hf32 F3]
  · isplitl [Hf32]; iexact Hf32; iexact F3
  ihave Hf40 := ex_pts $$ Hf40
  ihave Hf44 := ex_pts $$ Hf44
  ihave H320 := ex_ptsF $$ [H320 F4]
  · isplitl [H320]; iexact H320; iexact F4
  ihave H328 := ex_ptsF $$ [H328 F5]
  · isplitl [H328]; iexact H328; iexact F5
  ihave H336 := ex_ptsF $$ [H336 F6]
  · isplitl [H336]; iexact H336; iexact F6
  cases hfl : (compile i).failed
  · rw [if_neg (by simp), if_neg (by simp [hE.r0])]
    have hC := compile_buf_pos i
    icases Hbob with (%hb0 | Hbob)
    · obtain ⟨-, h0⟩ := hb0
      have := hbuf.2.2.2; rw [h0] at this; simp at this; omega
    icases mblock_eq.1 $$ Hbob with ⟨%hbm, Hbh, Hbp, Hbytes⟩
    iapply jc_map (x := x) (fp := fp) (f := f) (Φ := Φ) (C := (compile i).buf) (rest := rest) (by jce hE) hS hC
      hbuf.2.2.1 $$ Hc Hos He Hb16 Hb8 Hbytes
    isplit
    · iintro %y' %g' Hos He Hb16 Hb8 Hbytes
      ihave F1 := mblock_freeable $$ Hpmb
      ihave F2 := mblock_freeable $$ [Hbh Hbp Hbytes]
      · iapply mblock_eq.2; isplitr; · ipureintro; exact hbm
        isplitl [Hbh]; iexact Hbh; isplitl [Hbp]; iexact Hbp; iexact Hbytes
      ihave Hp24 := ex_ptsF $$ [Hp24 F1]
      · isplitl [Hp24]; iexact Hp24; iexact F1
      ihave Hb8 := ex_ptsF $$ [Hb8 F2]
      · isplitl [Hb8]; iexact Hb8; iexact F2
      ihave Hb16 := ptsN_mv (b := x 2 - 496 + 32 + 16#64) (by bv_omega) $$ Hb16
      ihave Hb16 := ex_pts $$ Hb16
      ihave Hfn0 := ex_pts $$ Hfn0
      ihave HW := Cl $$ Hos HS He HA Hfb
      ihave Hst := (jc_stk hsl).2 $$ [Hlo Hs12 Hsl]
      · iframe Hlo Hs12 Hsl
      iapply jc_fail (x := x) (fi := fi) (K := K + 58) g' hS hK (by unfold diW tsW at hKd; omega) hpr $$ Hc HC Ho [] Hst HW
      · rw [show (1073828200#64 + 12#64 : BitVec 64) = 1073828212#64 by decide]; imodintro; iexact O12
      iintro %y2 %f2 %⟨g2, h22, hf2⟩ Hst HW
      iapply jc_fend (fl := false) (fun a => iprop(jitOk p fi a)) g2 hsp hsl $$ Hc Ho [] Hsv Hst Hw H8 H16 H24
        H384 Hfn0 Hb8 Hb16 Hb20 Hp24 Hf32 Hf40 Hf44 HDE HGd H320 H328 H336 [HF] HJr HW
      · rw [h22]; unfold jitOk; ileft; ipureintro; rfl
      · unfold jFailed; simp; iexact HF
      iintro %x' %hc HR' Hs Hlo HW
      iapply K $$ %x' %f2 %⟨hc, hf2⟩ HR' Hs Hlo HW Hgl HJn
    · iintro %y' %mem %⟨g', h18, h9, hm⟩ #Hcode #HCd Hos He Hb16 Hb8 Hbytes
      ihave Hsl := (slots_split (a := x 2 - 496 - 368) (b := x 2 - 496 - 144) 28 18 (by bv_omega)).1 $$ Hsl
      icases Hsl with ⟨Hsa, Hs18⟩
      ihave #Hl := fnRo_len $$ Hfn
      icases mblock_eq.1 $$ Hpmb with ⟨%hpm, Hph, Hpp, Hpmbytes⟩
      obtain ⟨bb, fl, hge⟩ := genFixups_eq (loopEnd i).fix i (loopEnd i)
      have hPM : (compile i).pcMap = (loopEnd i).pcMap := by rw [compile_eq, hge]
      have hlen : (loopEnd i).pcMap.length = i.fc.len := by rw [loopEnd_eq]; exact (traj_pcMapOK i _).1
      have hx := loopEnd_exit hw
      have hP : (compile i).pcMap.length = fi.fc.len := by rw [hPM, hlen, hfc]
      iapply jc_tab (P := (compile i).pcMap) (n := fi.fc.len) g' hS hpr (by omega) (by omega) h18 h9 hP b1
        (by omega) (by rw [hPM]; exact hx.1) $$ Hc HR HΦ Hl Hs18 Hos HS He HA Hb16 Hp24 Hpmbytes
      iintro %y2 %jc %tab %⟨g2, h22, hj8, ht4⟩ Hs18 Hos HS He HA Hb16 Hp24 Hpmbytes Hj Htab Hoffs
      imod ptsN_persist _ _ _ _ $$ Hj with #Hj
      imod ptsN_persist _ _ _ _ $$ Htab with #Htab
      imod bytesQ_persist _ _ _ $$ Hoffs with #Hoffs
      ihave #Hpc := code_ptsQ _ _ $$ Hoffs
      ihave Hsl := (slots_split (a := x 2 - 496 - 368) (b := x 2 - 496 - 144) 28 18 (by bv_omega)).2 $$ [Hsa Hs18]
      · isplitl [Hsa]; iexact Hsa; iexact Hs18
      ihave HW := Cl $$ Hos HS He HA Hfb
      ihave Hst := (jc_stk hsl).2 $$ [Hlo Hs12 Hsl]
      · iframe Hlo Hs12 Hsl
      unfold jGuards
      icases HGd with ⟨%vs, %hv, Hg56, Hg312, Hg316⟩
      have hPv : ∀ (t : Nat) (v : Int), (compile i).pcMap[t]? = some v → 0 ≤ v →
          v ≤ (compile i).buf.length ∧ 0 ≤ fi.fc.depthAt t := fun t v ht h0 => by
        have htl : t < i.fc.len := by rw [hfc, ← hP]; exact (List.getElem?_eq_some_iff.1 ht).1
        rw [← hfc]; exact compile_pcMap_le i htl ht h0
      iapply jc_dbg (x := x) (fi := fi) (C := (compile i).buf) (P := (compile i).pcMap) (K := K + 58) (nj := nj)
        g2 h22 hj8 hS hK hKd hpr hbuf.2.2.1 hm (by omega) hP hPv (by rw [hPM]; exact hx.1) $$ Hc HC HΦ Ho [] []
        Hj HCd Hw H8 H16 Hfn0 Hb16 Hp24 Hpmbytes Hg316 Hst HW Hgl HJn
      · rw [show (1073828200#64 + 12#64 : BitVec 64) = 1073828212#64 by decide]; imodintro; iexact O12
      · rw [show (1073828200#64 + 13#64 : BitVec 64) = 1073828213#64 by decide]; imodintro; iexact O13
      iintro %y3 %f3 %fp3 %⟨g3, h33, hf3⟩ Hw H8 H16 Hfn0 Hb16 Hp24 Hpmbytes Hg316 Hst HW Hgl HJn
      ihave F1 := mblock_freeable $$ [Hph Hpp Hpmbytes]
      · iapply mblock_eq.2; isplitr; · ipureintro; exact hpm
        isplitl [Hph]; iexact Hph; isplitl [Hpp]; iexact Hpp; iexact Hpmbytes
      ihave F2 := mblock_freeable $$ [Hbh Hbp Hbytes]
      · iapply mblock_eq.2; isplitr; · ipureintro; exact hbm
        isplitl [Hbh]; iexact Hbh; isplitl [Hbp]; iexact Hbp; iexact Hbytes
      ihave Hp24 := ex_ptsF $$ [Hp24 F1]
      · isplitl [Hp24]; iexact Hp24; iexact F1
      ihave Hb8 := ex_ptsF $$ [Hb8 F2]
      · isplitl [Hb8]; iexact Hb8; iexact F2
      ihave Hb16 := ptsN_mv (b := x 2 - 496 + 32 + 16#64) (by bv_omega) $$ Hb16
      ihave Hb16 := ex_pts $$ Hb16
      ihave Hfn0 := ex_pts $$ Hfn0
      iapply jc_fend (fl := false) (fun a => iprop(jitOk p fi a)) g3 hsp hsl $$ Hc Ho [] Hsv Hst Hw H8 H16 H24
        H384 Hfn0 Hb8 Hb16 Hb20 Hp24 Hf32 Hf40 Hf44 HDE [Hg56 Hg312 Hg316] H320 H328 H336 [HF] HJr HW
      · rw [h33]; unfold jitOk; iright; unfold jitCode; iexists i, mem, tab
        isplit
        · ipureintro; exact ⟨hji hfl (by omega), hj8, ht4⟩
        isplit; · iexact Hj
        isplit; · iexact Htab
        isplit; · iexact Hcode
        imodintro; iintro %pc %hpc
        ihave H := Hpc $$ %pc %(by rw [offs_length]; exact hpc)
        rw [offs_getD _ hpc]
        unfold offW at *; unfold jcMap
        iexact H
      · unfold jGuards; iexists vs; iframe Hg56 Hg312 Hg316; ipureintro; exact hv
      · unfold jFailed; simp; iexact HF
      iintro %x' %hc HR' Hs Hlo HW
      iapply K $$ %x' %f3 %⟨hc, hf3⟩ HR' Hs Hlo HW Hgl HJn
  · rw [if_pos (by simp), if_pos (by simp [hE.r0])]
    ihave F1 := mblock_freeable $$ Hpmb
    ihave F2 := oldBlk_freeable $$ Hbob
    ihave Hp24 := ex_ptsF $$ [Hp24 F1]
    · isplitl [Hp24]; iexact Hp24; iexact F1
    ihave Hb8 := ex_ptsF $$ [Hb8 F2]
    · isplitl [Hb8]; iexact Hb8; iexact F2
    ihave Hb16 := ptsN_mv (b := x 2 - 496 + 32 + 16#64) (by bv_omega) $$ Hb16
    ihave Hb16 := ex_pts $$ Hb16
    ihave Hfn0 := ex_pts $$ Hfn0
    ihave HW := Cl $$ Hos HS He HA Hfb
    ihave Hst := (jc_stk hsl).2 $$ [Hlo Hs12 Hsl]
    · iframe Hlo Hs12 Hsl
    iapply jc_fail (x := x) (fi := fi) (K := K + 58) (by jce hE) hS hK (by unfold diW tsW at hKd; omega) hpr $$ Hc HC Ho [] Hst HW
    · rw [show (1073828200#64 + 12#64 : BitVec 64) = 1073828212#64 by decide]; imodintro; iexact O12
    iintro %y2 %f2 %⟨g2, h22, hf2⟩ Hst HW
    iapply jc_fend (fl := true) (fun a => iprop(jitOk p fi a)) g2 hsp hsl $$ Hc Ho [] Hsv Hst Hw H8 H16 H24
      H384 Hfn0 Hb8 Hb16 Hb20 Hp24 Hf32 Hf40 Hf44 HDE HGd H320 H328 H336 [HF] HJr HW
    · rw [h22]; unfold jitOk; ileft; ipureintro; rfl
    · unfold jFailed; simp; iexact HF
    iintro %x' %hc HR' Hs Hlo HW
    iapply K $$ %x' %f2 %⟨hc, hf2⟩ HR' Hs Hlo HW Hgl HJn

end
end SafeJIT.Jit
