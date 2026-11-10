/-
`strlen`, `memcpy` and `_Exit` (`src/libc`) in the separation logic.
-/
import JuicySteak.Sep.Tactic
import JuicySteak.Sep.Sys
import JuicySteak.Prog.Spec

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

/-! ## `strlen`

```
4000d480: lbu  a5,0(a0)       4000d490: addi a0,a0,1
          addi a4,a0,0                  add  a5,a4,a0
          addi a0,zero,0                lbu  a5,0(a5)
          beq  a5,zero,4000d4a4         bne  a5,zero,4000d490
                                        jalr zero,0(ra)
                              4000d4a4: jalr zero,0(ra)
```
-/

theorem strlen_loop (f : Nat → BitVec 64) (dq : DFrac) (p : Perm) (hpr : p.r = true)
    (Φ : Byte → IP) : ∀ (t : List Byte) (q : Addr) (x : Nat → BitVec 64), 0 ∉ t → x 0 = 0 →
    x 14 + (x 10 + 1#64) = q →
    ⊢ textCode -∗ bytesQ q dq p (t ++ [0]) -∗
      (bytesQ q dq p (t ++ [0]) -∗ ∀ x', ⌜Clobbers x x' [10, 15] ∧
          x' 10 = x 10 + 1#64 + BitVec.ofNat 64 t.length⌝ -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&strlen+0x10#64, x, f⟩) {{ Φ }}
  | [], q, x, _, hx0, hq => by
    simp only [List.nil_append, bytesQ]
    iintro #Hc ⟨Hb, Hr⟩ K
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hb
    sl_step Hc
    rw [if_neg (by simp)]
    sl_step Hc
    iapply K $$ [Hb Hr]
    · iframe Hb Hr
    ipureintro
    exact ⟨by clobbers, by simp⟩
  | b :: t, q, x, h0, hx0, hq => by
    simp only [List.cons_append, bytesQ]
    iintro #Hc ⟨Hb, Hr⟩ K
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hb
    sl_step Hc
    have hb : b ≠ 0 := fun h => h0 (h ▸ List.mem_cons_self)
    rw [if_pos (by rw [setWidth_byte_eq_zero]; exact hb)]
    have IH := strlen_loop f dq p hpr Φ t (q + 1)
      (updX (updX x 10 (x 10 + 1#64)) 15 (BitVec.setWidth 64 b))
      (fun h => h0 (.tail _ h)) (by simpa using hx0) (by simp; rw [← hq]; bv_omega)
    simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot] at IH
    iapply IH $$ Hc Hr
    iintro Hr %x' %⟨hx', h10⟩
    iapply K $$ [Hb Hr]
    · iframe Hb Hr
    ipureintro
    refine ⟨Clobbers.trans (by clobbers) hx', ?_⟩
    rw [h10]; simp; bv_omega

/-- `strlen(s)`: the length of the C string `s`. -/
theorem strlen_spec (x f : Nat → BitVec 64) (dq : DFrac) (p : Perm) (hpr : p.r = true)
    (s : List Byte) (hx0 : x 0 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ cstrQ (x 10) dq p s -∗
      (cstrQ (x 10) dq p s -∗ ∀ x', ⌜Clobbers x x' [10, 14, 15] ∧
          x' 10 = BitVec.ofNat 64 s.length⌝ -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&strlen#64, x, f⟩) {{ Φ }} := by
  simp only [cstrQ]
  iintro #Hc ⟨%h0, Hs⟩ K
  rcases s with _ | ⟨b, t⟩
  · simp only [List.nil_append, bytesQ]
    icases Hs with ⟨Hb, Hr⟩
    sl_step Hc with Hb
    sl_step Hc
    sl_step Hc
    sl_step Hc
    rw [if_pos (by simp)]
    sl_step Hc
    iapply K $$ [Hb Hr]
    · isplitr
      · ipureintro; exact h0
      iframe Hb Hr
    ipureintro
    exact ⟨by clobbers, by simp⟩
  · simp only [List.cons_append, bytesQ]
    icases Hs with ⟨Hb, Hr⟩
    sl_step Hc with Hb
    sl_step Hc
    sl_step Hc
    sl_step Hc
    have hb : b ≠ 0 := fun h => h0 (h ▸ List.mem_cons_self)
    rw [if_neg (by rw [setWidth_byte_eq_zero]; exact hb)]
    have L := strlen_loop f dq p hpr Φ t (x 10 + 1)
      (updX (updX (updX x 15 (BitVec.setWidth 64 b)) 14 (x 10)) 10 0)
      (fun h => h0 (.tail _ h)) (by simpa using hx0) (by simp)
    simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot] at L
    iapply L $$ Hc Hr
    iintro Hr %x' %⟨hx', h10⟩
    iapply K $$ [Hb Hr]
    · isplitr
      · ipureintro; exact h0
      iframe Hb Hr
    ipureintro
    refine ⟨Clobbers.trans (by clobbers) (hx'.mono (by simp)), ?_⟩
    rw [h10]; simp; bv_omega

/-! ## `memcpy`

```
4000d3b4: beq  a2,zero,4000d3d4   4000d3c0: lbu  a4,0(a1)
          addi a5,a0,0                      addi a1,a1,1
          add  a2,a1,a2                     addi a5,a5,1
                                            sb   a4,-1(a5)
                                            bne  a1,a2,4000d3c0
                                  4000d3d4: jalr zero,0(ra)
```

The source and destination are separate resources, so they cannot overlap.
-/

theorem memcpy_loop (f : Nat → BitVec 64) (dq : DFrac) (ps pd : Perm) (hsr : ps.r = true)
    (hdr : pd.r = true) (hdw : pd.w = true) (Φ : Byte → IP) :
    ∀ (s d : List Byte) (x : Nat → BitVec 64), s.length = d.length → s ≠ [] →
    s.length < 2 ^ 64 → x 0 = 0 → x 12 = x 11 + BitVec.ofNat 64 s.length →
    ⊢ textCode -∗ bytesQ (x 11) dq ps s -∗ bytesAt (x 15) pd d -∗
      (bytesQ (x 11) dq ps s -∗ bytesAt (x 15) pd s -∗ ∀ x', ⌜Clobbers x x' [11, 14, 15]⌝ -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&memcpy+0xc#64, x, f⟩) {{ Φ }}
  | [], _, _, _, hne, _, _, _ => absurd rfl hne
  | _ :: _, [], _, hl, _, _, _, _ => by simp at hl
  | b :: s, c :: d, x, hl, _, hlen, hx0, h12 => by
    simp only [bytesQ]
    iintro #Hc ⟨Hs, Hsr⟩ ⟨Hd, Hdr⟩ K
    sl_step Hc with Hs
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hd
    sl_step Hc
    rcases s with _ | ⟨b', s⟩
    · rcases d with _ | ⟨c', d⟩
      rotate_left; · simp at hl
      rw [if_neg (by simp only [Decidable.not_not]; rw [h12]; simp)]
      sl_step Hc
      iapply K $$ [Hs Hsr] [Hd Hdr]
      · iframe Hs Hsr
      · iframe Hd Hdr
      ipureintro
      clobbers
    · rcases d with _ | ⟨c', d⟩
      · simp at hl
      simp only [List.length_cons] at hl hlen h12
      rw [if_pos (by rw [h12]; bv_omega)]
      have IH := memcpy_loop f dq ps pd hsr hdr hdw Φ (b' :: s) (c' :: d)
        (updX (updX (updX x 14 (BitVec.setWidth 64 b)) 11 (x 11 + 1#64)) 15 (x 15 + 1#64))
        (by simpa using hl) (by simp) (by simp; omega) (by simpa using hx0)
        (by simp [h12]; bv_omega)
      simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot] at IH
      iapply IH $$ Hc Hsr Hdr
      iintro Hsr Hdr %x' %hx'
      iapply K $$ [Hs Hsr] [Hd Hdr]
      · iframe Hs Hsr
      · iframe Hd Hdr
      ipureintro
      exact Clobbers.trans (by clobbers) (hx'.mono (by simp))

/-- `memcpy(dst, src, n)`: the `n` source bytes are copied into the
destination, which is separate from the source. -/
theorem memcpy_spec (x f : Nat → BitVec 64) (dq : DFrac) (ps pd : Perm) (hsr : ps.r = true)
    (hdr : pd.r = true) (hdw : pd.w = true) (bs ds : List Byte) (hl : bs.length = ds.length)
    (hlen : bs.length < 2 ^ 64) (h12 : x 12 = BitVec.ofNat 64 bs.length) (hx0 : x 0 = 0)
    (Φ : Byte → IP) :
    ⊢ textCode -∗ bytesQ (x 11) dq ps bs -∗ bytesAt (x 10) pd ds -∗
      (bytesQ (x 11) dq ps bs -∗ bytesAt (x 10) pd bs -∗ ∀ x', ⌜Clobbers x x' [11, 12, 14, 15]⌝ -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&memcpy#64, x, f⟩) {{ Φ }} := by
  iintro #Hc Hs Hd K
  sl_step Hc
  rcases bs with _ | ⟨b, bs⟩
  · rcases ds with _ | ⟨c, ds⟩
    rotate_left; · simp at hl
    rw [if_pos (by rw [h12]; rfl)]
    sl_step Hc
    iapply K $$ Hs Hd
    ipureintro
    clobbers
  · rw [if_neg (by rw [h12]; simp only [List.length_cons] at hlen ⊢; bv_omega)]
    sl_step Hc
    sl_step Hc
    have L := memcpy_loop f dq ps pd hsr hdr hdw Φ (b :: bs) ds
      (updX (updX x 15 (x 10)) 12 (x 11 + x 12)) hl (by simp) hlen (by simpa using hx0)
      (by simp [h12])
    simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot] at L
    iapply L $$ Hc Hs Hd
    iintro Hs Hd %x' %hx'
    iapply K $$ Hs Hd
    ipureintro
    exact Clobbers.trans (by clobbers) (hx'.mono (by simp))

/-! ## `_Exit`

```
4000dfd8: addi a6,a0,0     li a2,0; li a3,0; li a4,0; li a5,0
          li   a7,94       ecall
          addi a0,a6,0     jal zero,4000dfdc
          li   a1,0
```
-/

/-- The text index of `_Exit`'s `ecall`. -/
abbrev exitK : Nat := (&_Exit + 0x20 - &main) / 4

/-- `_Exit(code)` terminates the process with `code`. -/
theorem exit_spec (x f : Nat → BitVec 64) (hx0 : x 0 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ Φ ((x 10).setWidth 8) -∗ WP (AExpr.run ⟨&_Exit#64, x, f⟩) {{ Φ }} := by
  iintro #Hc HΦ
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  ihave Hi := (textCode_ecall (k := exitK) (pc := &_Exit+0x20#64) (by decide) rfl (by decide)) $$ Hc
  iapply (wp_ecall_exit (r := ⟨&_Exit+0x20#64, _, f⟩)
    (by rw [show (&_Exit+0x20#64 : Addr) = textAddr exitK by decide]
        exact textAddr_textPC exitK (by decide)) ?hx) $$ Hi
  · left; rfl
  · simp (disch := decide) only [updX_same, updX_ne]
    iexact HΦ

end JuicySteak.Sep
