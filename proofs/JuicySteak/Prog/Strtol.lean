/-
`parse_int` (`src/libc/strtod.c`), the integer parser behind `atoi`, `strtol`
and `strtoull`, proven safe on the binary: it reads only the bytes of its C
string argument (each read is guarded by the previous byte being non-zero) and
writes only `*neg`, `*ovf`, `*end` and `errno`. `atoi` adds its stack frame.
-/
import JuicySteak.Prog.Alloc
import JuicySteak.Prog.String

namespace JuicySteak.Image
open JuicySteak.Proc Mem

theorem Frame.cstring {μ μ' : Mem} {S : Addr → Prop} (hf : Frame μ μ' S) {a : Addr} {s : List Byte}
    (h : μ.cstring a s) (hS : ∀ i < s.length + 1, ¬ S (a + BitVec.ofNat 64 i)) : μ'.cstring a s :=
  ⟨hf.can h.1 hS, hf.loadList h.2.1 hS, h.2.2⟩

/-- The bytes `parse_int` may write: `*neg`, `*ovf`, `*end` and `errno`. -/
def parseFoot (x₀ : Nat → BitVec 64) (a : Addr) : Prop :=
  InR (x₀ 13) 4 a ∨ InR (x₀ 15) 4 a ∨ (x₀ 11 ≠ 0 ∧ InR (x₀ 11) 8 a) ∨ InR errnoAddr 4 a

/-- `parse_int`'s out-pointers. -/
structure ParseOut (x₀ : Nat → BitVec 64) (μ : Mem) : Prop where
  neg : RW μ (x₀ 13) 4
  negal : (x₀ 13).toNat % 4 = 0
  ovf : RW μ (x₀ 15) 4
  ovfal : (x₀ 15).toNat % 4 = 0
  fin : x₀ 11 = 0 ∨ RW μ (x₀ 11) 8 ∧ (x₀ 11).toNat % 8 = 0
  errno : RW μ errnoAddr 4

theorem ParseOut.keep {x₀ : Nat → BitVec 64} {μ μ' : Mem} (h : ParseOut x₀ μ) (hk : KeepPerm μ μ') :
    ParseOut x₀ μ' :=
  ⟨h.neg.keep hk, h.negal, h.ovf.keep hk, h.ovfal, h.fin.imp id fun h => ⟨h.1.keep hk, h.2⟩,
    h.errno.keep hk⟩

/-- The exit path `4000d8b8`: store `*end`, report overflow. -/
theorem parse_exit (n : Nat) (f : Nat → BitVec 64) (os : OS) (x₀ : Nat → BitVec 64) (μ₀ : Mem)
    (x : Nat → BitVec 64) (μ : Mem) (hx0 : x 0 = 0) (hc : Clobbers x₀ x callerSaved)
    (hgp : x 3 = gpAddr) (h11 : x 11 = x₀ 11) (h15 : x 15 = x₀ 15) (hP : ParseOut x₀ μ₀) (hF : Frame μ₀ μ (parseFoot x₀)) (hK : KeepPerm μ₀ μ)
    (k : ∀ x' μ', Clobbers x₀ x' callerSaved → Frame μ₀ μ' (parseFoot x₀) → KeepPerm μ₀ μ' →
      Wp n ⟨x₀ 1 &&& ~~~1#64, x', f, μ', os⟩) :
    Wp n ⟨&parse_int+0x7c#64, x, f, μ, os⟩ := by
  have h1 : x 1 = x₀ 1 := hc 1 (by decide)
  simp only [BitVec.reduceNot] at k
  have hP' := hP.keep hK
  have hfin := hP'.fin
  have hfinal := hP.fin
  rw [← h11] at hfin
  -- the tail at 4000d8c4: load `*ovf`, maybe set `errno`, return
  have tail : ∀ (y : Nat → BitVec 64) (ν : Mem), y 0 = 0 → y 3 = gpAddr → y 1 = x₀ 1 →
      y 15 = x₀ 15 → Clobbers x₀ y callerSaved → Frame μ₀ ν (parseFoot x₀) → KeepPerm μ₀ ν →
      Wp n ⟨&parse_int+0x88#64, y, f, ν, os⟩ := by
    intro y ν hy0 hy3 hy1 hy15 hyc hyF hyK
    have hO := (hP.keep hyK).ovf
    have hOal := hP.ovfal
    have hE := (hP.keep hyK).errno
    rw [← hy15] at hO hOal
    wps hO
    wp_step
    by_cases hz : ((ν.load (y 15) 4).getD 0).signExtend 64 = 0
    · rw [if_neg (by simpa using hz)]
      wp_step
      rw [hy1]
      exact k _ _ (hyc.trans (by unfold callerSaved; clobbers)) hyF hyK
    · rw [if_pos (by simpa using hz)]
      wp_step; wp_step
      · rw [show y 3 + 18446744073709549752#64 = errnoAddr by rw [hy3]; rfl]
        wp_step; wp_step
        rw [hy1]
        refine k _ _ (hyc.trans (by unfold callerSaved; clobbers)) ?_ (by keep_perm)
        exact hyF.trans (frame_store _ _ _ fun a h => by
          simp only [inRange, decide_eq_true_eq] at h; unfold parseFoot InR; right; right; right; unfold errnoAddr at *; bv_omega)
      · rw [hy3]; exact hE.dataAddr (by decide) (by decide) (by decide)
  have h1' : x 1 = x₀ 1 := h1
  wp_step
  by_cases hz : x 11 = 0
  · rw [if_pos hz]
    exact tail x μ hx0 hgp h1 h15 hc hF hK
  rw [if_neg hz]
  have hz' : x₀ 11 ≠ 0 := h11 ▸ hz
  obtain ⟨hE, hEal⟩ := hfinal.resolve_left hz'
  have hE' := hE.keep hK
  rw [← h11] at hE' hEal
  have hst : ∀ v : BitVec 64, Frame μ₀ (μ.store (x 11) 8 v) (parseFoot x₀) := fun v =>
    hF.trans (frame_store _ _ _ fun a h => by
      simp only [inRange, decide_eq_true_eq] at h; unfold parseFoot InR; right; right; left
      exact ⟨hz', by rw [← h11]; have := hE.1.lt; bv_omega⟩)
  wp_step
  by_cases he : x 17 = x 6
  · rw [if_pos he]
    wp_step; wps hE'; wp_step
    exact tail _ _ (by simpa using hx0) (by simpa using hgp) (by simpa using h1) (by simpa using h15)
      (hc.trans (by unfold callerSaved; clobbers)) (hst _) (by keep_perm)
  · rw [if_neg he]
    wps hE'
    exact tail _ _ (by simpa using hx0) (by simpa using hgp) (by simpa using h1) (by simpa using h15)
      (hc.trans (by unfold callerSaved; clobbers)) (hst _) (by keep_perm)

theorem parse_loop (n : Nat) (f : Nat → BitVec 64) (os : OS) (x₀ : Nat → BitVec 64) (μ₀ : Mem)
    (str : List Byte) (hs : μ₀.cstring (x₀ 10) str) (hr : DataRange (x₀ 10) (str.length + 1))
    (hdis : ∀ i < str.length + 1, ¬ parseFoot x₀ (x₀ 10 + BitVec.ofNat 64 i)) (hP : ParseOut x₀ μ₀)
    (k : ∀ x' μ', Clobbers x₀ x' callerSaved → Frame μ₀ μ' (parseFoot x₀) → KeepPerm μ₀ μ' →
      Wp n ⟨x₀ 1 &&& ~~~1#64, x', f, μ', os⟩) (m : Nat) :
    ∀ j x μ, str.length - j = m → j ≤ str.length → x 0 = 0 → Clobbers x₀ x callerSaved →
      x 3 = gpAddr → x 11 = x₀ 11 → x 15 = x₀ 15 → x 17 = x₀ 10 + BitVec.ofNat 64 j →
      x 28 = 25#64 → x 29 = 9#64 → Frame μ₀ μ (parseFoot x₀) → KeepPerm μ₀ μ →
      Wp n ⟨&parse_int+0x60#64, x, f, μ, os⟩ := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
  intro j x μ hm hj hx0 hc hgp h11 h15 h17 h28 h29 hF hK
  have hs' := hF.cstring hs hdis
  obtain ⟨c, hcj, hc0⟩ := cstring_byte hs' j hj
  wp_step
  rotate_left
  · rw [h17]; exact cstring_pre hs' hr hj hcj
  rw [h17, load_one hcj]
  wp_step; wp_step
  have hexit : ∀ (y : Nat → BitVec 64), y 0 = 0 → y 3 = gpAddr → y 11 = x₀ 11 → y 15 = x₀ 15 →
      (∀ j, j ∉ callerSaved → y j = x j) → Wp n ⟨&parse_int+0x7c#64, y, f, μ, os⟩ := fun y h0 h3 h11' h15' hy =>
    parse_exit n f os x₀ μ₀ y μ h0 (fun j hj => (hy j hj).trans (hc j hj)) h3 h11' h15' hP hF hK k
  by_cases hz : c.val = 0
  · rw [if_neg (by rw [hz]; decide)]
    wp_step; wp_step
    rw [if_neg (by rw [hz]; decide)]
    wp_step; wp_step
    rw [if_neg (by rw [hz]; decide)]
    exact hexit _ (by simpa using hx0) (by simpa using hgp) (by simpa using h11) (by simpa using h15)
      (by intro j hj; unfold callerSaved at hj; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj; simp [updX, hj])
  have hjl : j < str.length := by have := mt hc0.mpr hz; omega
  have hcont : ∀ (y : Nat → BitVec 64) (ν : Mem), y 0 = 0 → y 3 = gpAddr → y 11 = x₀ 11 →
      y 15 = x₀ 15 → y 17 = x₀ 10 + BitVec.ofNat 64 j → y 28 = 25#64 → y 29 = 9#64 →
      Clobbers x₀ y callerSaved → Frame μ₀ ν (parseFoot x₀) → KeepPerm μ₀ ν →
      Wp n ⟨&parse_int+0xd8#64, y, f, ν, os⟩ := by
    intro y ν hy0 hy3 hy11 hy15 hy17 hy28 hy29 hyc hyF hyK
    have hO := (hP.keep hyK).ovf
    have hOal := hP.ovfal
    rw [← hy15] at hO hOal
    wp_step
    pc_cases
    · exact parse_exit n f os x₀ μ₀ y ν hy0 hyc hy3 hy11 hy15 hP hyF hyK k
    wp_step; wp_step; wp_step
    pc_cases
    · wp_step; wp_step; wp_step; wp_step
      refine ih (m - 1) (by omega) (j + 1) _ ν (by omega) (by omega) (by simpa using hy0)
        (hyc.trans (by unfold callerSaved; clobbers)) (by simpa using hy3) (by simpa using hy11)
        (by simpa using hy15) (by simp [hy17, add_ofNat_add_one]) (by simpa using hy28)
        (by simpa using hy29) hyF hyK
    · wps hO
      wp_step; wp_step
      refine ih (m - 1) (by omega) (j + 1) _ _ (by omega) (by omega) (by simpa using hy0)
        (hyc.trans (by unfold callerSaved; clobbers)) (by simpa using hy3) (by simpa using hy11)
        (by simpa using hy15) (by simp [hy17, add_ofNat_add_one]) (by simpa using hy28)
        (by simpa using hy29) ?_ (by keep_perm)
      exact hyF.trans (frame_store _ _ _ fun a h => by
        simp only [inRange, decide_eq_true_eq] at h; unfold parseFoot InR; right; left
        rw [← hy15]; have := hO.1.lt; bv_omega)
  pc_cases
  · exact hcont _ _ (by simpa using hx0) (by simpa using hgp) (by simpa using h11) (by simpa using h15)
      (by simpa using h17) (by simpa using h28) (by simpa using h29)
      (hc.trans (by unfold callerSaved; clobbers)) hF hK
  wp_step; wp_step
  pc_cases
  · wp_step; wp_step
    exact hcont _ _ (by simpa using hx0) (by simpa using hgp) (by simpa using h11) (by simpa using h15)
      (by simpa using h17) (by simpa using h28) (by simpa using h29)
      (hc.trans (by unfold callerSaved; clobbers)) hF hK
  wp_step; wp_step
  pc_cases
  · wp_step
    exact hcont _ _ (by simpa using hx0) (by simpa using hgp) (by simpa using h11) (by simpa using h15)
      (by simpa using h17) (by simpa using h28) (by simpa using h29)
      (hc.trans (by unfold callerSaved; clobbers)) hF hK
  exact parse_exit n f os x₀ μ₀ _ μ (by simpa using hx0) (hc.trans (by unfold callerSaved; clobbers))
    (by simpa using hgp) (by simpa using h11) (by simpa using h15) hP hF hK k

/-- Entry to the digit loop at `4000d888`, with `t1` at index `j` of the string. -/
theorem parse_digits (n : Nat) (f : Nat → BitVec 64) (os : OS) (x₀ : Nat → BitVec 64) (μ₀ : Mem)
    (str : List Byte) (hs : μ₀.cstring (x₀ 10) str) (hr : DataRange (x₀ 10) (str.length + 1))
    (hdis : ∀ i < str.length + 1, ¬ parseFoot x₀ (x₀ 10 + BitVec.ofNat 64 i)) (hP : ParseOut x₀ μ₀)
    (k : ∀ x' μ', Clobbers x₀ x' callerSaved → Frame μ₀ μ' (parseFoot x₀) → KeepPerm μ₀ μ' →
      Wp n ⟨x₀ 1 &&& ~~~1#64, x', f, μ', os⟩)
    (j : Nat) (x : Nat → BitVec 64) (μ : Mem) (hj : j ≤ str.length) (hx0 : x 0 = 0)
    (hc : Clobbers x₀ x callerSaved) (hgp : x 3 = gpAddr) (h11 : x 11 = x₀ 11) (h15 : x 15 = x₀ 15)
    (h6 : x 6 = x₀ 10 + BitVec.ofNat 64 j) (hF : Frame μ₀ μ (parseFoot x₀)) (hK : KeepPerm μ₀ μ) :
    Wp n ⟨&parse_int+0x4c#64, x, f, μ, os⟩ := by
  wp_step; wp_step; wp_step; wp_step; wp_step
  exact parse_loop n f os x₀ μ₀ str hs hr hdis hP k _ j _ μ rfl hj (by simpa using hx0)
    (hc.trans (by unfold callerSaved; clobbers)) (by simpa using hgp) (by simpa using h11)
    (by simpa using h15) (by simpa using h6) (by simp) (by simp) hF hK

/-- The whitespace loop at `4000d84c`. -/
theorem parse_ws (n : Nat) (f : Nat → BitVec 64) (os : OS) (μ : Mem) (a : Addr)
    (str : List Byte) (hs : μ.cstring a str) (hr : DataRange a (str.length + 1))
    (P : (Nat → BitVec 64) → Prop)
    (k : ∀ i y, i ≤ str.length → y 6 = a + BitVec.ofNat 64 i → P y → Wp n ⟨&parse_int+0x20#64, y, f, μ, os⟩)
    (hP : ∀ y v w, P y → P (updX (updX y 16 v) 17 w))
    (hP' : ∀ y v, P y → P (updX y 6 v)) (m : Nat) :
    ∀ i x, str.length - i = m → i ≤ str.length → x 0 = 0 → x 6 = a + BitVec.ofNat 64 i →
      x 10 = 32#64 → x 28 = 4#64 → P x → Wp n ⟨&parse_int+0x10#64, x, f, μ, os⟩ := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
  intro i x hm hi hx0 h6 h10 h28 hPx
  obtain ⟨c, hci, hc0⟩ := cstring_byte hs i hi
  wp_step
  rotate_left
  · rw [h6]; exact cstring_pre hs hr hi hci
  rw [h6, load_one hci]
  wp_step; wp_step
  have back : ∀ y, i < str.length → y 0 = 0 → y 6 = a + BitVec.ofNat 64 i → y 10 = 32#64 →
      y 28 = 4#64 → P y → Wp n ⟨&parse_int+0x104#64, y, f, μ, os⟩ := by
    intro y hil hy0 hy6 hy10 hy28 hPy
    wp_step; wp_step
    exact ih (m - 1) (by omega) (i + 1) _ (by omega) (by omega) (by simpa using hy0)
      (by simp [hy6, add_ofNat_add_one]) (by simpa using hy10) (by simpa using hy28) (hP' _ _ hPy)
  by_cases hz : c.val = 0
  · rw [if_neg (by rw [hz]; decide)]
    wp_step
    rw [if_neg (by rw [hz]; decide)]
    exact k i _ hi (by simpa using h6) (hP x _ _ hPx)
  have hil : i < str.length := by have := mt hc0.mpr hz; omega
  pc_cases
  · exact back _ hil (by simpa using hx0) (by simpa using h6) (by simpa using h10) (by simpa using h28) (hP x _ _ hPx)
  wp_step
  pc_cases
  · exact back _ hil (by simpa using hx0) (by simpa using h6) (by simpa using h10) (by simpa using h28) (hP x _ _ hPx)
  exact k i _ hi (by simpa using h6) (hP x _ _ hPx)

def parseIntAddr : Addr := &parse_int#64

set_option maxHeartbeats 1000000 in
theorem parse_int_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (hgp : x 3 = gpAddr) (str : List Byte) (hs : μ.cstring (x 10) str)
    (hr : DataRange (x 10) (str.length + 1))
    (hdis : ∀ i < str.length + 1, ¬ parseFoot x (x 10 + BitVec.ofNat 64 i)) (hP : ParseOut x μ)
    (k : ∀ x' μ', Clobbers x x' callerSaved → Frame μ μ' (parseFoot x) → KeepPerm μ μ' →
      Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os⟩) :
    Wp n ⟨parseIntAddr, x, f, μ, os⟩ := by
  have digits := parse_digits n f os x μ str hs hr hdis hP k
  -- base 0: `0x` prefix (hex), leading `0` (octal) or decimal
  have h878 : ∀ j (y : Nat → BitVec 64) (ν : Mem), j ≤ str.length → y 0 = 0 → y 3 = gpAddr →
      y 11 = x 11 → y 15 = x 15 → y 6 = x 10 + BitVec.ofNat 64 j → Clobbers x y callerSaved →
      Frame μ ν (parseFoot x) → KeepPerm μ ν → Wp n ⟨&parse_int+0x3c#64, y, f, ν, os⟩ := by
    intro j y ν hj hy0 hy3 hy11 hy15 hy6 hyc hyF hyK
    have hs' := hyF.cstring hs hdis
    obtain ⟨c, hcj, hc0⟩ := cstring_byte hs' j hj
    wp_step
    rotate_left
    · rw [hy6]; exact cstring_pre hs' hr hj hcj
    rw [hy6, load_one hcj]
    wp_step; wp_step; wp_step
    pc_cases
    case neg =>
      exact digits j _ ν hj (by simpa using hy0) (hyc.trans (by unfold callerSaved; clobbers))
          (by simpa using hy3) (by simpa using hy11) (by simpa using hy15) (by simpa using hy6) hyF hyK
    have hz : c.val ≠ 0 := fun h => by rw [h] at hpc; exact absurd hpc (by decide)
    have hjl : j < str.length := by have := mt hc0.mpr hz; omega
    obtain ⟨c1, hc1, hc10⟩ := cstring_byte hs' (j + 1) (by omega)
    wp_step
    rotate_left
    · rw [hy6, add_ofNat_add_one]; exact cstring_pre hs' hr (by omega) hc1
    rw [hy6, add_ofNat_add_one, load_one hc1]
    wp_step; wp_step; wp_step
    pc_cases
    case neg =>
      wp_step; wp_step
      exact digits j _ ν hj (by simpa using hy0) (hyc.trans (by unfold callerSaved; clobbers))
        (by simpa using hy3) (by simpa using hy11) (by simpa using hy15) (by simpa using hy6) hyF hyK
    have hz1 : c1.val ≠ 0 := fun h => by rw [h] at hpc; exact absurd hpc (by decide)
    have hjl1 : j + 1 < str.length := by have := mt hc10.mpr hz1; omega
    obtain ⟨c2, hc2, -⟩ := cstring_byte hs' (j + 2) (by omega)
    wp_step
    rotate_left
    · rw [hy6, ofNat_add_ofNat]; exact cstring_pre hs' hr (by omega) hc2
    rw [hy6, ofNat_add_ofNat, load_one hc2]
    wp_step; wp_step; wp_step; wp_step
    have da18 : ∀ z : Nat → BitVec 64, z 0 = 0 → z 3 = gpAddr → z 11 = x 11 → z 15 = x 15 →
        z 6 = x 10 + BitVec.ofNat 64 j → Clobbers x z callerSaved →
        Wp n ⟨&parse_int+0x1dc#64, z, f, ν, os⟩ := by
      intro z hz0 hz3 hz11 hz15 hz6 hzc
      wp_step; wp_step; wp_step
      pc_cases
      · exact digits j _ ν hj (by reg_eq hz0) (hzc.trans (by unfold callerSaved; clobbers))
          (by reg_eq hz3) (by reg_eq hz11) (by reg_eq hz15) (by reg_eq hz6) hyF hyK
      wp_step; wp_step
      exact digits j _ ν hj (by reg_eq hz0) (hzc.trans (by unfold callerSaved; clobbers))
          (by reg_eq hz3) (by reg_eq hz11) (by reg_eq hz15) (by reg_eq hz6) hyF hyK
    pc_cases
    · exact da18 _ (by reg_eq hy0) (by reg_eq hy3) (by reg_eq hy11) (by reg_eq hy15)
        (by reg_eq hy6) (hyc.trans (by unfold callerSaved; clobbers))
    iterate 8 wp_step
    pc_cases
    · exact da18 _ (by reg_eq hy0) (by reg_eq hy3) (by reg_eq hy11) (by reg_eq hy15)
        (by reg_eq hy6) (hyc.trans (by unfold callerSaved; clobbers))
    wp_step; wp_step; wp_step
    exact digits (j + 2) _ ν (by omega) (by reg_eq hy0) (hyc.trans (by unfold callerSaved; clobbers))
      (by reg_eq hy3) (by reg_eq hy11) (by reg_eq hy15)
      (by reg_simp; rw [hy6]; exact ofNat_add_ofNat _ _ 2) hyF hyK
  -- base 16: skip an optional `0x` prefix
  have h978 : ∀ j (y : Nat → BitVec 64) (ν : Mem), j ≤ str.length → y 0 = 0 → y 3 = gpAddr →
      y 11 = x 11 → y 15 = x 15 → y 6 = x 10 + BitVec.ofNat 64 j → Clobbers x y callerSaved →
      Frame μ ν (parseFoot x) → KeepPerm μ ν → Wp n ⟨&parse_int+0x13c#64, y, f, ν, os⟩ := by
    intro j y ν hj hy0 hy3 hy11 hy15 hy6 hyc hyF hyK
    have hs' := hyF.cstring hs hdis
    obtain ⟨c, hcj, hc0⟩ := cstring_byte hs' j hj
    wp_step
    rotate_left
    · rw [hy6]; exact cstring_pre hs' hr hj hcj
    rw [hy6, load_one hcj]
    wp_step; wp_step
    pc_cases
    · exact digits j _ ν hj (by reg_eq hy0) (hyc.trans (by unfold callerSaved; clobbers))
          (by reg_eq hy3) (by reg_eq hy11) (by reg_eq hy15) (by reg_eq hy6) hyF hyK
    have hz : c.val ≠ 0 := fun h => by rw [h] at hpc; exact hpc (by decide)
    have hjl : j < str.length := by have := mt hc0.mpr hz; omega
    obtain ⟨c1, hc1, hc10⟩ := cstring_byte hs' (j + 1) (by omega)
    wp_step
    rotate_left
    · rw [hy6, add_ofNat_add_one]; exact cstring_pre hs' hr (by omega) hc1
    rw [hy6, add_ofNat_add_one, load_one hc1]
    wp_step; wp_step; wp_step
    pc_cases
    · exact digits j _ ν hj (by reg_eq hy0) (hyc.trans (by unfold callerSaved; clobbers))
          (by reg_eq hy3) (by reg_eq hy11) (by reg_eq hy15) (by reg_eq hy6) hyF hyK
    have hz1 : c1.val ≠ 0 := fun h => by rw [h] at hpc; exact hpc (by decide)
    have hjl1 : j + 1 < str.length := by have := mt hc10.mpr hz1; omega
    obtain ⟨c2, hc2, -⟩ := cstring_byte hs' (j + 2) (by omega)
    wp_step
    rotate_left
    · rw [hy6, ofNat_add_ofNat]; exact cstring_pre hs' hr (by omega) hc2
    rw [hy6, ofNat_add_ofNat, load_one hc2]
    wp_step; wp_step; wp_step; wp_step
    pc_cases
    · exact digits j _ ν hj (by reg_eq hy0) (hyc.trans (by unfold callerSaved; clobbers))
          (by reg_eq hy3) (by reg_eq hy11) (by reg_eq hy15) (by reg_eq hy6) hyF hyK
    iterate 8 wp_step
    pc_cases
    · wp_step; wp_step; wp_step
      exact digits (j + 2) _ ν (by omega) (by reg_eq hy0) (hyc.trans (by unfold callerSaved; clobbers))
          (by reg_eq hy3) (by reg_eq hy11) (by reg_eq hy15) (by reg_simp; rw [hy6]; exact ofNat_add_ofNat _ _ 2) hyF hyK
    wp_step
    exact digits j _ ν hj (by reg_eq hy0) (hyc.trans (by unfold callerSaved; clobbers))
        (by reg_eq hy3) (by reg_eq hy11) (by reg_eq hy15) (by reg_eq hy6) hyF hyK
  -- explicit base: validate it, then digits (or `EINVAL`)
  have h8e4 : ∀ j (y : Nat → BitVec 64) (ν : Mem), j ≤ str.length → y 0 = 0 → y 3 = gpAddr →
      y 11 = x 11 → y 15 = x 15 → y 6 = x 10 + BitVec.ofNat 64 j → Clobbers x y callerSaved →
      Frame μ ν (parseFoot x) → KeepPerm μ ν → Wp n ⟨&parse_int+0xa8#64, y, f, ν, os⟩ := by
    intro j y ν hj hy0 hy3 hy11 hy15 hy6 hyc hyF hyK
    have hy1 : y 1 = x 1 := hyc 1 (by decide)
    simp only [BitVec.reduceNot] at k
    wp_step; wp_step
    pc_cases
    · exact h978 j _ ν hj (by reg_eq hy0) (by reg_eq hy3) (by reg_eq hy11) (by reg_eq hy15)
        (by reg_eq hy6) (hyc.trans (by unfold callerSaved; clobbers)) hyF hyK
    wp_step; wp_step; wp_step
    pc_cases
    · exact digits j _ ν hj (by reg_eq hy0) (hyc.trans (by unfold callerSaved; clobbers))
          (by reg_eq hy3) (by reg_eq hy11) (by reg_eq hy15) (by reg_eq hy6) hyF hyK
    have hE := (hP.keep hyK).errno
    wp_step; wp_step
    rotate_left
    · rw [hy3]; exact hE.dataAddr (by decide) (by decide) (by decide)
    rw [show y 3 + 18446744073709549752#64 = errnoAddr by rw [hy3]; rfl]
    have hF1 : ∀ v, Frame μ (ν.store errnoAddr 4 v) (parseFoot x) := fun v =>
      hyF.trans (frame_store _ _ _ fun a h => by
        simp only [inRange, decide_eq_true_eq] at h; unfold parseFoot InR; right; right; right
        unfold errnoAddr at *; bv_omega)
    wp_step
    pc_cases
    · wp_step; wp_step
      rw [hy1]
      exact k _ _ (hyc.trans (by unfold callerSaved; clobbers)) (hF1 _) (by keep_perm)
    have hz : ¬ x 11 = 0 := by rw [← hy11]; simpa using hpc
    obtain ⟨hO, hOal⟩ := (hP.keep hyK).fin.resolve_left hz
    have hO' := hO.keep (μ' := ν.store errnoAddr 4 22#64) (by keep_perm)
    rw [← hy11] at hO' hOal
    wps hO'
    wp_step; wp_step
    rw [hy1]
    refine k _ _ (hyc.trans (by unfold callerSaved; clobbers)) ((hF1 _).trans (frame_store _ _ _ fun a h => ?_))
      (by keep_perm)
    simp only [inRange, decide_eq_true_eq] at h; unfold parseFoot InR; right; right; left
    exact ⟨hz, by rw [← hy11]; have := hO.1.lt; bv_omega⟩
  have hst : ∀ (r : Nat) (ν : Mem) (v : BitVec (8 * 4)), (r = 13 ∨ r = 15) → Frame μ ν (parseFoot x) →
      Frame μ (ν.store (x r) 4 v) (parseFoot x) := fun r ν v hr hF =>
    hF.trans (frame_store _ _ _ fun a h => by
      simp only [inRange, decide_eq_true_eq] at h; unfold parseFoot InR
      rcases hr with rfl | rfl
      · left; have := hP.neg.1.lt; bv_omega
      · right; left; have := hP.ovf.1.lt; bv_omega)
  simp only [BitVec.reduceNot] at k
  unfold parseIntAddr
  wp_step; wp_step; wp_step; wp_step
  refine parse_ws n f os μ (x 10) str hs hr
    (fun y => y 0 = 0 ∧ y 3 = gpAddr ∧ y 11 = x 11 ∧ y 12 = x 12 ∧ y 13 = x 13 ∧ y 15 = x 15 ∧
      Clobbers x y callerSaved) ?_
    (fun y v w ⟨h0, h3, h11, h12, h13, h15, hc⟩ => ⟨by reg_eq h0, by reg_eq h3, by reg_eq h11,
      by reg_eq h12, by reg_eq h13, by reg_eq h15, hc.trans (by unfold callerSaved; clobbers)⟩)
    (fun y v ⟨h0, h3, h11, h12, h13, h15, hc⟩ => ⟨by reg_eq h0, by reg_eq h3, by reg_eq h11,
      by reg_eq h12, by reg_eq h13, by reg_eq h15, hc.trans (by unfold callerSaved; clobbers)⟩)
    _ 0 _ rfl (Nat.zero_le _) (by reg_eq hx0) (by reg_simp; simp) (by reg_simp; rfl) (by reg_simp)
    ⟨by reg_eq hx0, by reg_eq hgp, by reg_simp, by reg_simp, by reg_simp, by reg_simp,
      by unfold callerSaved; clobbers⟩
  intro i y hi hy6 ⟨hy0, hy3, hy11, hy12, hy13, hy15, hyc⟩
  have hN := hP.neg; have hNal := hP.negal; have hO := hP.ovf; have hOal := hP.ovfal
  rw [← hy13] at hN hNal; rw [← hy15] at hO hOal
  wps hN
  have hO' := hO.keep (μ' := μ.store (y 13) 4 0) (by keep_perm)
  wps hO'
  generalize hν : (μ.store (y 13) 4 0#32).store (y 15) 4 (BitVec.extractLsb' 0 32 0) = ν
  have hF2 : Frame μ ν (parseFoot x) := by
    rw [← hν, hy13, hy15]; exact hst 15 _ 0 (Or.inr rfl) (hst 13 μ 0 (Or.inl rfl) (Frame.refl _ _))
  have hK2 : KeepPerm μ ν := by rw [← hν]; keep_perm
  have hs' := hF2.cstring hs hdis
  obtain ⟨c, hci, hc0⟩ := cstring_byte hs' i hi
  wp_step
  rotate_left
  · rw [hy6]; exact cstring_pre hs' hr hi hci
  rw [hy6, load_one hci]
  wp_step; wp_step; wp_step
  pc_cases
  · have hz : c.val ≠ 0 := fun h => by rw [h] at hpc; exact absurd hpc (by decide)
    have hil : i < str.length := by have := mt hc0.mpr hz; omega
    have hN2 := hN.keep hK2
    wp_step; wp_step
    wps hN2
    have hF3 : ∀ v, Frame μ (ν.store (y 13) 4 v) (parseFoot x) := fun v => by
      rw [hy13]; exact hst 13 ν _ (Or.inl rfl) hF2
    wp_step; wp_step
    pc_cases
    · exact h878 (i + 1) _ _ hil (by reg_eq hy0) (by reg_eq hy3) (by reg_eq hy11) (by reg_eq hy15)
        (by reg_simp; rw [hy6]; exact add_ofNat_add_one _ _) (hyc.trans (by unfold callerSaved; clobbers))
        (hF3 _) (by keep_perm)
    · exact h8e4 (i + 1) _ _ hil (by reg_eq hy0) (by reg_eq hy3) (by reg_eq hy11) (by reg_eq hy15)
        (by reg_simp; rw [hy6]; exact add_ofNat_add_one _ _) (hyc.trans (by unfold callerSaved; clobbers))
        (hF3 _) (by keep_perm)
  wp_step
  pc_cases
  · exact h8e4 i _ _ hi (by reg_eq hy0) (by reg_eq hy3) (by reg_eq hy11) (by reg_eq hy15)
      (by reg_eq hy6) (hyc.trans (by unfold callerSaved; clobbers)) hF2 hK2
  · exact h878 i _ _ hi (by reg_eq hy0) (by reg_eq hy3) (by reg_eq hy11) (by reg_eq hy15)
      (by reg_eq hy6) (hyc.trans (by unfold callerSaved; clobbers)) hF2 hK2

/-- `atoi(s)` is `(int) strtol(s, NULL, 10)`, inlined into a call of `parse_int`. -/
def atoiAddr : Addr := &atoi#64

/-- The bytes `atoi` may write: its stack frame and `errno`. -/
def atoiFoot (sp a : Addr) : Prop := InR (sp - 32) 32 a ∨ InR errnoAddr 4 a

set_option maxHeartbeats 1000000 in
theorem atoi_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (hgp : x 3 = gpAddr) (hD : RW μ dataLo dataLen)
    (hsp : stackLo.toNat + 32 ≤ (x 2).toNat ∧ (x 2).toNat ≤ stackTop.toNat ∧ (x 2).toNat % 16 = 0)
    (str : List Byte) (hs : μ.cstring (x 10) str) (hr : DataRange (x 10) (str.length + 1))
    (hdis : ∀ i < str.length + 1, ¬ atoiFoot (x 2) (x 10 + BitVec.ofNat 64 i))
    (k : ∀ x' μ', Clobbers x x' callerSaved → Frame μ μ' (atoiFoot (x 2)) → KeepPerm μ μ' →
      Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os⟩) :
    Wp n ⟨atoiAddr, x, f, μ, os⟩ := by
  have hsp' := hsp
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hD
  unfold dataLo dataLen at hD'
  unfold atoiAddr
  simp only [BitVec.reduceNot] at k
  wp_step
  wps hD'
  iterate 6 wp_step
  wps hD'
  wp_step
  mem_let μ1
  have hK1 : KeepPerm μ μ1 := by keep_perm
  have hF1 : Frame μ μ1 (InR (x 2 - 32) 32) := by stack_frame
  have hl16 : μ1.load (x 2 + 18446744073709551584#64 + 16#64) 8 = some (x 8) := by simp only [μ1]; mem_simp hD'
  have hl24 : μ1.load (x 2 + 18446744073709551584#64 + 24#64) 8 = some (x 1) := by simp only [μ1]; mem_simp hD'
  have hD1 := hD'.keep hK1
  have hs32 : x 2 + 18446744073709551584#64 = x 2 - 32 := by bv_omega
  refine parse_int_spec n _ f μ1 os (by reg_eq hx0) (by reg_eq hgp) str
    (by reg_simp; exact hF1.cstring hs fun i hi h => hdis i hi (.inl h)) (by reg_eq hr) ?_ ?_ ?_
  · intro i hi h
    unfold parseFoot InR at h
    reg_simp at h
    have := hdis i hi
    unfold atoiFoot InR errnoAddr at *
    rcases h with h | h | ⟨h0, -⟩ | h
    · bv_omega
    · bv_omega
    · exact h0 trivial
    · bv_omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try reg_simp)
    · exact hD1.sub (by bv_omega) (by bv_omega)
    · bv_omega
    · exact hD1.sub (by bv_omega) (by bv_omega)
    · bv_omega
    · exact .inl trivial
    · exact hD1.sub (by decide) (by decide)
  intro x' μ2 hc hF2 hK2
  have hout : ∀ a, parseFoot (updX (updX (updX (updX (updX (updX (updX (updX x 2
      (x 2 + 18446744073709551584#64)) 8 18446744073709551615#64) 15
      (x 2 + 18446744073709551584#64 + 12#64)) 14 (18446744073709551615#64 <<< 63#6))
      13 (x 2 + 18446744073709551584#64 + 8#64)) 12 10#64) 11 0) 1 1073799340#64) a →
      InR (x 2 - 24) 8 a ∨ InR errnoAddr 4 a := fun a h => by
    unfold parseFoot at h; reg_simp at h
    rcases h with h | h | ⟨h0, -⟩ | h
    · left; unfold InR at *; bv_omega
    · left; unfold InR at *; bv_omega
    · exact absurd trivial h0
    · right; exact h
  have hF : Frame μ μ2 (atoiFoot (x 2)) :=
    (hF1.mono fun a h => .inl h).trans (hF2.mono fun a h => (hout a h).imp_left fun h => by unfold InR at *; bv_omega)
  have hK := hK1.trans hK2
  have hm16 : μ2.load (x 2 + 18446744073709551584#64 + 16#64) 8 = some (x 8) :=
    hF2.load hl16 fun i hi h => by
      rcases hout _ h with h | h <;> unfold InR at h <;> (try unfold errnoAddr at h) <;> bv_omega
  have hm24 : μ2.load (x 2 + 18446744073709551584#64 + 24#64) 8 = some (x 1) :=
    hF2.load hl24 fun i hi h => by
      rcases hout _ h with h | h <;> unfold InR at h <;> (try unfold errnoAddr at h) <;> bv_omega
  have hD2 := hD1.keep hK2
  rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
  reg_simp
  simp only [BitVec.reduceAnd, BitVec.reduceNot]
  wps hD2
  wp_step
  pc_cases
  · wp_step; wp_step
    pc_cases
    · wp_step; wp_step
      wps hD2; wps hD2; wp_step; wp_step
      simp only [hm16, hm24, Option.getD_some]
      exact k _ _ (by saved_regs) hF hK
    · wp_step
      wps hD2; wps hD2; wp_step; wp_step
      simp only [hm16, hm24, Option.getD_some]
      exact k _ _ (by saved_regs) hF hK
  · wp_step
    pc_cases
    · have hE : RW μ2 errnoAddr 4 := hD2.sub (by decide) (by decide)
      wps hD2; wps hD2; wp_step
      wp_step
      · rw [show x 3 + 18446744073709549752#64 = errnoAddr by rw [hgp]; rfl]
        wp_step; wp_step; wp_step
        simp only [hm16, hm24, Option.getD_some]
        refine k _ _ (by saved_regs) (hF.trans (frame_store _ _ _ fun a h => ?_)) (hK.trans (keepPerm_store _ _ _ _))
        simp only [inRange, decide_eq_true_eq] at h; unfold atoiFoot InR; right; unfold errnoAddr at *; bv_omega
      · rw [hgp]; exact hE.dataAddr (by decide) (by decide) (by decide)
    · wps hD2; wps hD2; wp_step; wp_step; wp_step
      simp only [hm16, hm24, Option.getD_some]
      exact k _ _ (by saved_regs) hF hK

/-- `strtoull(s, end, base)`: a call of `parse_int` and a conditional negation. -/
def strtoullAddr : Addr := &strtoull#64

/-- The bytes `strtoull` may write: its stack frame, `*end` and `errno`. -/
def strtoullFoot (x₀ : Nat → BitVec 64) (a : Addr) : Prop :=
  InR (x₀ 2 - 32) 32 a ∨ (x₀ 11 ≠ 0 ∧ InR (x₀ 11) 8 a) ∨ InR errnoAddr 4 a

set_option maxHeartbeats 1000000 in
theorem strtoull_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (hgp : x 3 = gpAddr) (hD : RW μ dataLo dataLen)
    (hsp : stackLo.toNat + 32 ≤ (x 2).toNat ∧ (x 2).toNat ≤ stackTop.toNat ∧ (x 2).toNat % 16 = 0)
    (str : List Byte) (hs : μ.cstring (x 10) str) (hr : DataRange (x 10) (str.length + 1))
    (hdis : ∀ i < str.length + 1, ¬ strtoullFoot x (x 10 + BitVec.ofNat 64 i))
    (hend : x 11 = 0 ∨ RW μ (x 11) 8 ∧ (x 11).toNat % 8 = 0 ∧ ¬ InR (x 2 - 40) 40 (x 11))
    (k : ∀ x' μ', Clobbers x x' callerSaved → Frame μ μ' (strtoullFoot x) → KeepPerm μ μ' →
      Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os⟩) :
    Wp n ⟨strtoullAddr, x, f, μ, os⟩ := by
  have hsp' := hsp
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hD
  unfold dataLo dataLen at hD'
  unfold strtoullAddr
  simp only [BitVec.reduceNot] at k
  iterate 4 wp_step
  wps hD'
  wp_step
  mem_let μ1
  have hK1 : KeepPerm μ μ1 := by keep_perm
  have hF1 : Frame μ μ1 (InR (x 2 - 32) 32) := by stack_frame
  have hl24 : μ1.load (x 2 + 18446744073709551584#64 + 24#64) 8 = some (x 1) := by simp only [μ1]; mem_simp hD'
  have hD1 := hD'.keep hK1
  refine parse_int_spec n _ f μ1 os (by reg_eq hx0) (by reg_eq hgp) str
    (by reg_simp; exact hF1.cstring hs fun i hi h => hdis i hi (.inl h)) (by reg_eq hr) ?_ ?_ ?_
  · intro i hi h
    unfold parseFoot InR at h
    reg_simp at h
    have := hdis i hi
    unfold strtoullFoot InR errnoAddr at *
    rcases h with h | h | ⟨h0, h⟩ | h
    · bv_omega
    · bv_omega
    · exact this (.inr (.inl ⟨h0, h⟩))
    · bv_omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try reg_simp)
    · exact hD1.sub (by bv_omega) (by bv_omega)
    · bv_omega
    · exact hD1.sub (by bv_omega) (by bv_omega)
    · bv_omega
    · exact hend.imp id fun h => ⟨h.1.keep hK1, h.2.1⟩
    · exact hD1.sub (by decide) (by decide)
  intro x' μ2 hc hF2 hK2
  have hend' : x 11 ≠ 0 → ¬ InR (x 2 - 40) 40 (x 11) := fun h => (hend.resolve_left h).2.2
  have hout : ∀ a, parseFoot (updX (updX (updX (updX (updX x 2
      (x 2 + 18446744073709551584#64)) 15 (x 2 + 18446744073709551584#64 + 12#64))
      14 18446744073709551615#64) 13 (x 2 + 18446744073709551584#64 + 8#64)) 1 1073798428#64) a →
      InR (x 2 - 24) 8 a ∨ (x 11 ≠ 0 ∧ InR (x 11) 8 a) ∨ InR errnoAddr 4 a := fun a h => by
    unfold parseFoot at h; reg_simp at h
    rcases h with h | h | h | h
    · left; unfold InR at *; bv_omega
    · left; unfold InR at *; bv_omega
    · right; left; exact h
    · right; right; exact h
  have hF : Frame μ μ2 (strtoullFoot x) :=
    (hF1.mono fun a h => .inl h).trans (hF2.mono fun a h => by
      rcases hout a h with h | h | h
      · left; unfold InR at *; bv_omega
      · right; left; exact h
      · right; right; exact h)
  have hK := hK1.trans hK2
  have hm24 : μ2.load (x 2 + 18446744073709551584#64 + 24#64) 8 = some (x 1) :=
    hF2.load hl24 fun i hi h => by
      rcases hout _ h with h | ⟨h0, h⟩ | h
      · unfold InR at h; bv_omega
      · have := hend' h0; unfold InR at *; bv_omega
      · unfold InR errnoAddr at h; bv_omega
  have hD2 := hD1.keep hK2
  rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
  reg_simp
  simp only [BitVec.reduceAnd, BitVec.reduceNot]
  wps hD2
  wp_step
  pc_cases
  · wps hD2; wp_step; wp_step
    simp only [hm24, Option.getD_some]
    exact k _ _ (by saved_regs) hF hK
  · wps hD2
    wp_step
    pc_cases
    · wps hD2; wp_step; wp_step
      simp only [hm24, Option.getD_some]
      exact k _ _ (by saved_regs) hF hK
    · wp_step; wps hD2; wp_step; wp_step
      simp only [hm24, Option.getD_some]
      exact k _ _ (by saved_regs) hF hK

end JuicySteak.Image
