/-
The bump allocator of `src/libc/malloc.c` in separation logic.

`malloc` hands out 16-byte-aligned blocks with a 16-byte header holding the
requested size, carved from an arena `[cur, end)` obtained by `mmap`; requests
above 64 MiB get their own mapping.  `free` is a no-op.

`allocInv` owns the globals `cur`, `end` and the zero-filled arena; a block is
carved off the arena (or a fresh mapping), so disjointness from everything
else is by separation.
-/
import JuicySteak.Sep.LibcSys

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

/-- Registers a call may change. -/
def callerSaved : List Nat := [5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31]

omit G in
/-- After a call that clobbers `rs`, the register file as updates of the old one. -/
theorem clobbers_eq {x x' : Nat → BitVec 64} {rs : List Nat} (h : Clobbers x x' rs) (h0 : 0 ∉ rs) :
    x' = rs.foldl (fun y j => updX y j (x' j)) x := by
  have key : ∀ (l : List Nat) (y : Nat → BitVec 64) i, 0 ∉ l →
      l.foldl (fun y j => updX y j (x' j)) y i = if i ∈ l then x' i else y i := by
    intro l; induction l with
    | nil => intro y i _; simp
    | cons j l ih =>
      intro y i hl
      simp only [List.mem_cons, not_or] at hl
      simp only [List.foldl, ih _ _ hl.2, List.mem_cons]
      by_cases hi : i ∈ l
      · simp [hi]
      · by_cases hj : i = j
        · subst hj; simp [updX, Ne.symm hl.1]
        · simp [hi, hj, updX]
  funext i
  rw [key _ _ _ h0]
  split
  · rfl
  · exact h i ‹_›

/-- `k` owned 8-byte stack slots from `a` up. -/
def slots : Addr → Nat → IP
  | _, 0 => emp
  | a, k + 1 => iprop((∃ w : BitVec (8 * 8), ptsN a (.own 1) rwPerm 8 w) ∗ slots (a + 8) k)

abbrev curAddr : Addr := 0x4001e318#64
abbrev endAddr : Addr := 0x4001e310#64

/-- The allocator: globals `cur = c`, `end = e` and the free arena `[c, e)`. -/
def allocInv : IP := iprop(∃ c e : Addr,
  ptsN curAddr (.own 1) rwPerm 8 c ∗ ptsN endAddr (.own 1) rwPerm 8 e ∗
  ⌜c.toNat ≤ e.toNat ∧ c.toNat % 16 = 0⌝ ∗
  bytesAt c rwPerm (List.replicate (e.toNat - c.toNat) 0))

/-- A `malloc` block at `p` of `n` bytes holding `bs`, with its 16-byte header. -/
def mblock (p : Addr) (n : Nat) (bs : List Byte) : IP :=
  iprop(⌜p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat + n < 2 ^ 64 ∧ bs.length = n⌝ ∗
    ptsN (p - 16) (.own 1) rwPerm 8 (BitVec.ofNat _ n) ∗ anyBytes (p - 8) 8 ∗ bytesAt p rwPerm bs)

omit G in
theorem ofProt_rw : Perm.ofProt 3#64 = rwPerm := rfl

theorem bytesAt_mv {a b : Addr} {p : Perm} {bs : List Byte} (h : a = b) :
    bytesAt a p bs ⊢ bytesAt b p bs := h ▸ .rfl

theorem bytesAt_replicate_add (a : Addr) (m k : Nat) :
    bytesAt a rwPerm (List.replicate (m + k) 0) ⊣⊢
      bytesAt a rwPerm (List.replicate m 0) ∗
      bytesAt (a + BitVec.ofNat 64 m) rwPerm (List.replicate k 0) := by
  rw [← List.replicate_append_replicate]
  have := bytesQ_append (dq := .own 1) (p := rwPerm) (List.replicate m 0) (List.replicate k 0) a
  simp only [List.length_replicate] at this
  exact this

/-- Carve a block of `need = r + 16 ≥ n + 16` bytes off the front of `L` zero bytes. -/
theorem carve (c : Addr) (n r L : Nat) (hn : n ≤ r) (hL : r + 16 ≤ L) :
    bytesAt c rwPerm (List.replicate L 0) ⊢
      ptsN c (.own 1) rwPerm 8 0 ∗ anyBytes (c + 8) 8 ∗
      bytesAt (c + 16) rwPerm (List.replicate n 0) ∗
      bytesAt (c + BitVec.ofNat 64 (r + 16)) rwPerm (List.replicate (L - (r + 16)) 0) := by
  rw [show L = 8 + (8 + (n + ((r - n) + (L - (r + 16))))) by omega]
  refine (bytesAt_replicate_add _ _ _).1.trans (sep_mono ?_ ?_)
  · rw [ptsN_eq_bytes]; exact .rfl
  refine (bytesAt_replicate_add _ _ _).1.trans (sep_mono ?_ ?_)
  · unfold anyBytes; iintro H; iexists _; iframe H; ipureintro; rfl
  refine (bytesAt_replicate_add _ _ _).1.trans (sep_mono ?_ ?_)
  · exact bytesAt_mv (by bv_omega)
  refine (bytesAt_replicate_add _ _ _).1.trans ?_
  rw [show 8 + (8 + (n + (r - n + (L - (r + 16))))) - (r + 16) = L - (r + 16) by omega]
  refine sep_elim_right.trans (bytesAt_mv ?_)
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

theorem allocInv_open : allocInv ⊢ ∃ c e : Addr,
    ptsN curAddr (.own 1) rwPerm 8 c ∗ ptsN endAddr (.own 1) rwPerm 8 e ∗
    ⌜c.toNat ≤ e.toNat ∧ c.toNat % 16 = 0⌝ ∗
    bytesAt c rwPerm (List.replicate (e.toNat - c.toNat) 0) := .rfl

theorem allocInv_intro {c e a : Addr} {L : Nat} (ha : a = c) (hL : L = e.toNat - c.toNat)
    (hle : c.toNat ≤ e.toNat) (hal : c.toNat % 16 = 0) :
    ptsN curAddr (.own 1) rwPerm 8 c ∗ ptsN endAddr (.own 1) rwPerm 8 e ∗
      bytesAt a rwPerm (List.replicate L 0) ⊢ allocInv := by
  rw [ha, hL]
  iintro ⟨Hc, He, Hb⟩
  unfold allocInv
  iexists c, e
  iframe Hc He Hb
  ipureintro; exact ⟨hle, hal⟩

theorem mblock_intro {p a b q : Addr} {n : Nat} {w : BitVec (8 * 8)}
    (hp : p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat + n < 2 ^ 64) (ha : a = p - 16)
    (hb : b = p - 8) (hq : q = p) (hw : w = BitVec.ofNat _ n) :
    ptsN a (.own 1) rwPerm 8 w ∗ anyBytes b 8 ∗ bytesAt q rwPerm (List.replicate n 0) ⊢
      mblock p n (List.replicate n 0) := by
  subst ha hb hq hw
  iintro ⟨Hh, Ha, Hb⟩
  unfold mblock
  iframe Hh Ha Hb
  ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2, by simp⟩

set_option maxHeartbeats 4000000 in
/-- `malloc(n)` returns `0` or a fresh zeroed block of `n` bytes. -/
theorem malloc_spec (x f : Nat → BitVec 64) (os : OS) (hx0 : x 0 = 0) (hgp : x 3 = gpAddr)
    (hsp : (x 2).toNat % 16 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ osIs os -∗ errno -∗ allocInv -∗ slots (x 2 - 48) 6 -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗
        (⌜x' 10 = 0⌝ ∨ mblock (x' 10) (x 10).toNat (List.replicate (x 10).toNat 0)) -∗
        allocInv -∗ slots (x 2 - 48) 6 -∗ osIs os -∗ errno -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x4000c5e0#64, x, f⟩) {{ Φ }} := by
  iintro #Hc Hos He HA Hs K
  sl_step Hc; sl_step Hc; sl_step Hc
  by_cases hsz : 18446744073709547503#64 < x 10
  · rw [if_pos hsz]
    sl_step Hc; sl_step Hc
    iapply K $$ %_ [] [] HA Hs Hos He
    · ipureintro; unfold callerSaved; clobbers
    · ileft; ipureintro; rfl
  rw [if_neg hsz]
  have hr : x 10 ≤ (x 10 + 15#64 &&& 18446744073709551600#64) ∧
      (x 10 + 15#64 &&& 18446744073709551600#64) ≤ 18446744073709547504#64 ∧
      (x 10 + 15#64 &&& 18446744073709551600#64) % 16#64 = 0 := by bv_decide
  simp only [slots]
  icases Hs with ⟨⟨%w0, H0⟩, ⟨%w1, H1⟩, ⟨%w2, H2⟩, ⟨%w3, H3⟩, ⟨%w4, H4⟩, ⟨%w5, H5⟩, -⟩
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_step Hc with H4; sl_step Hc with H3; sl_step Hc with H2; sl_step Hc with H5
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  generalize x 10 + 15#64 &&& 18446744073709551600#64 = r at *
  have h16 : r.toNat % 16 = 0 := by have h := congrArg BitVec.toNat hr.2.2; simpa using h
  by_cases hbig : 67108864#64 < r + 16#64
  · rw [if_pos hbig]
    have ha1 : 0#64 < (r + 4111#64 &&& 18446744073709547520#64) ∧
        r + 16#64 ≤ (r + 4111#64 &&& 18446744073709547520#64) ∧
        (r + 4111#64 &&& 18446744073709547520#64) % 4096#64 = 0 := by bv_decide
    iterate 11 sl_step Hc
    generalize r + 4111#64 &&& 18446744073709547520#64 = a1 at *
    have ha1' : a1.toNat % 4096 = 0 := by have h := congrArg BitVec.toNat ha1.2.2; simpa using h
    iapply (mmap_spec _ f os (by sl_simp) (by sl_simp; exact hgp) (by sl_simp)
      (by sl_simp; exact ha1.1) (by sl_simp; rfl) (by sl_simp; rfl) (by sl_simp)) $$ Hc Hos He
    iintro %v %L %x' %hv Hm Hos He
    obtain ⟨hcl, h10, hv⟩ := hv
    rw [clobbers_eq hcl (by decide)]
    simp only [List.foldl, h10]
    sl_simp at hv
    sl_simp
    rcases hv with ⟨rfl, rfl⟩ | ⟨hok, hL⟩
    · sl_step Hc; sl_step Hc
      rw [if_pos (by decide)]
      sl_step Hc
      sl_step Hc with H5; sl_step Hc with H4; sl_step Hc with H3; sl_step Hc with H2
      sl_step Hc; sl_step Hc
      iapply K $$ %_ [] [] HA [H0 H1 H2 H3 H4 H5] Hos He
      · ipureintro; unfold callerSaved; clobbers
      · ileft; ipureintro; sl_simp
      · iframe H0 H1 H2 H3 H4 H5
    rw [pageUp_of_aligned (by simpa [pageSize] using ha1')] at hL
    subst hL
    have hvt := hok.2.1
    have hva : v.toNat % 4096 = 0 := by have := hok.1; simpa [Sys.pageAligned, pageSize] using this
    simp only [Sys.userTop] at hvt
    sl_step Hc; sl_step Hc
    rw [if_neg (by intro h; subst h; simp at hvt; omega)]
    sl_step Hc; sl_step Hc
    by_cases hv0 : v = 0
    · subst hv0
      rw [if_neg (by simp)]
      sl_step Hc
      sl_step Hc with H5; sl_step Hc with H4; sl_step Hc with H3; sl_step Hc with H2
      sl_step Hc; sl_step Hc
      iapply K $$ %_ [] [] HA [H0 H1 H2 H3 H4 H5] Hos He
      · ipureintro; unfold callerSaved; clobbers
      · ileft; ipureintro; sl_simp
      · iframe H0 H1 H2 H3 H4 H5
    rw [if_pos hv0]
    have hn : (x 10).toNat ≤ r.toNat := by bv_omega
    rw [ofProt_rw]
    ihave Hm := carve v (x 10).toNat r.toNat _ hn (by bv_omega) $$ Hm
    icases Hm with ⟨Hh, H8, Hb, -⟩
    sl_step Hc with Hh
    sl_step Hc with H5; sl_step Hc with H4; sl_step Hc with H3; sl_step Hc with H2
    sl_step Hc; sl_step Hc; sl_step Hc
    iapply K $$ %_ [] [Hh H8 Hb] HA [H0 H1 H2 H3 H4 H5] Hos He
    · ipureintro; unfold callerSaved; clobbers
    · iright
      sl_simp
      iapply (mblock_intro (p := v + 16) (a := v) (b := v + 8) (q := v + 16) (w := x 10)
        (by bv_omega) (by bv_omega) (by bv_omega) rfl (by simp))
      iframe Hh H8 Hb
    · iframe H0 H1 H2 H3 H4 H5
  rw [if_neg hbig]
  ihave HA := allocInv_open $$ HA
  icases HA with ⟨%c, %e, Hcur, Hend, %hce, Har⟩
  sl_step Hc with H1; sl_step Hc with H0
  sl_step Hc with Hcur; sl_step Hc with Hend
  sl_step Hc; sl_step Hc; sl_step Hc
  by_cases hfit : e - c < r + 16#64
  · rw [if_pos hfit]
    iterate 7 sl_step Hc
    iapply (mmap_spec _ f os (by sl_simp) (by sl_simp; exact hgp) (by sl_simp) (by sl_simp; decide)
      (by sl_simp; rfl) (by sl_simp; rfl) (by sl_simp)) $$ Hc Hos He
    iintro %v %L %x' %hv Hm Hos He
    obtain ⟨hcl, h10, hv⟩ := hv
    rw [clobbers_eq hcl (by decide)]
    simp only [List.foldl, h10]
    sl_simp at hv
    sl_simp
    rcases hv with ⟨rfl, rfl⟩ | ⟨hok, hL⟩
    · sl_step Hc; sl_step Hc
      rw [if_pos (by decide)]
      sl_step Hc with H1; sl_step Hc with H0
      sl_step Hc; sl_step Hc
      sl_step Hc with H5; sl_step Hc with H4; sl_step Hc with H3; sl_step Hc with H2
      sl_step Hc; sl_step Hc
      iapply K $$ %_ [] [] [Hcur Hend Har] [H0 H1 H2 H3 H4 H5] Hos He
      · ipureintro; unfold callerSaved; clobbers
      · ileft; ipureintro; sl_simp
      · iapply (allocInv_intro (c := c) (e := e) rfl rfl hce.1 hce.2)
        iframe Hcur Hend Har
      · iframe H0 H1 H2 H3 H4 H5
    have hL' : L = 67108864 := by rw [hL]; rfl
    subst hL'
    have hvt := hok.2.1
    have hva : v.toNat % 4096 = 0 := by have := hok.1; simpa [Sys.pageAligned, pageSize] using this
    simp only [Sys.userTop] at hvt
    sl_step Hc; sl_step Hc
    rw [if_neg (by intro h; subst h; simp at hvt)]
    sl_step Hc; sl_step Hc
    by_cases hv0 : v = 0
    · subst hv0
      rw [if_pos rfl]
      sl_step Hc with H1; sl_step Hc with H0
      sl_step Hc; sl_step Hc
      sl_step Hc with H5; sl_step Hc with H4; sl_step Hc with H3; sl_step Hc with H2
      sl_step Hc; sl_step Hc
      iapply K $$ %_ [] [] [Hcur Hend Har] [H0 H1 H2 H3 H4 H5] Hos He
      · ipureintro; unfold callerSaved; clobbers
      · ileft; ipureintro; sl_simp
      · iapply (allocInv_intro (c := c) (e := e) rfl rfl hce.1 hce.2)
        iframe Hcur Hend Har
      · iframe H0 H1 H2 H3 H4 H5
    rw [if_neg hv0]
    have hn : (x 10).toNat ≤ r.toNat := by bv_omega
    rw [ofProt_rw]
    ihave Hm := carve v (x 10).toNat r.toNat _ hn (by bv_omega) $$ Hm
    icases Hm with ⟨Hh, H8, Hb, Hm⟩
    sl_step Hc; sl_step Hc with Hend; sl_step Hc
    sl_step Hc; sl_step Hc with Hcur; sl_step Hc with H0; sl_step Hc with H1
    sl_step Hc with Hh
    sl_step Hc with H5; sl_step Hc with H4; sl_step Hc with H3; sl_step Hc with H2
    sl_step Hc; sl_step Hc; sl_step Hc
    iapply K $$ %_ [] [Hh H8 Hb] [Hcur Hend Hm] [H0 H1 H2 H3 H4 H5] Hos He
    · ipureintro; unfold callerSaved; clobbers
    · iright
      sl_simp
      iapply (mblock_intro (p := v + 16) (a := v) (b := v + 8) (q := v + 16) (w := x 10)
        (by bv_omega) (by bv_omega) (by bv_omega) rfl (by simp))
      iframe Hh H8 Hb
    · iapply (allocInv_intro (c := r + 16#64 + v) (e := v + 67108864#64)
        (a := v + BitVec.ofNat 64 (r.toNat + 16)) (L := 67108864 - (r.toNat + 16)) (by bv_omega)
        (by bv_omega) (by bv_omega) (by bv_omega))
      iframe Hcur Hend Hm
    · iframe H0 H1 H2 H3 H4 H5
  rw [if_neg hfit]
  have hn : (x 10).toNat ≤ r.toNat := by bv_omega
  have hL : r.toNat + 16 ≤ e.toNat - c.toNat := by bv_omega
  ihave Har := carve c (x 10).toNat r.toNat _ hn hL $$ Har
  icases Har with ⟨Hh, H8, Hb, Har⟩
  sl_step Hc; sl_step Hc with Hcur; sl_step Hc with H0; sl_step Hc with H1
  sl_step Hc with Hh
  sl_step Hc with H5; sl_step Hc with H4; sl_step Hc with H3; sl_step Hc with H2
  sl_step Hc; sl_step Hc; sl_step Hc
  iapply K $$ %_ [] [Hh H8 Hb] [Hcur Hend Har] [H0 H1 H2 H3 H4 H5] Hos He
  · ipureintro; unfold callerSaved; clobbers
  · iright
    sl_simp
    iapply (mblock_intro (p := c + 16) (a := c) (b := c + 8) (q := c + 16) (w := x 10)
      (by bv_omega) (by bv_omega) (by bv_omega) rfl (by simp))
    iframe Hh H8 Hb
  · iapply (allocInv_intro (c := r + 16#64 + c) (e := e)
      (a := c + BitVec.ofNat 64 (r.toNat + 16)) (L := e.toNat - c.toNat - (r.toNat + 16)) (by bv_omega) (by bv_omega) (by bv_omega)
      (by bv_omega))
    iframe Hcur Hend Har
  · iframe H0 H1 H2 H3 H4 H5

end JuicySteak.Sep
