/-
Multi-byte points-to: `ptsN a dq p n w` owns the `n` cells at `a, a+1, …`
with protection `p` holding the little-endian bytes of `w`.  Its recursion
mirrors `Mem.load`.
-/
import SafeJIT.Sep.Res
import SafeJIT.Proc.MemFacts

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## Pure facts -/

/-- The owned map `h` holds `w` with protection `p` at `[a, a+n)`. -/
def HasN (h : MemF Cell) (a : Addr) (p : Perm) (n : Nat) (w : BitVec (8 * n)) : Prop :=
  ∀ x, Mem.inRange a n x = true → get? h x = some ⟨p, w.extractLsb' (8 * (x - a).toNat) 8⟩

theorem inRange_succ {a x : Addr} {n : Nat} (hn : n + 1 < 2 ^ 64) :
    Mem.inRange a (n + 1) x = true ↔ x = a ∨ (x ≠ a ∧ Mem.inRange (a + 1) n x = true) := by
  simp only [Mem.inRange, decide_eq_true_eq]
  constructor
  · intro h; by_cases hx : x = a
    · exact .inl hx
    · exact .inr ⟨hx, by bv_omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · subst h; simp
    · bv_omega

theorem sub_succ {a x : Addr} (hx : x ≠ a) : (x - a).toNat = (x - (a + 1)).toNat + 1 := by
  bv_omega

theorem extract_succ {n k : Nat} (w : BitVec (8 * (n + 1))) (hk : k < n) :
    w.extractLsb' (8 * (k + 1)) 8 = (w.extractLsb' 8 (8 * n)).extractLsb' (8 * k) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [hj, show 8 * k + j < 8 * n by omega,
    show 8 * (k + 1) + j = 8 + (8 * k + j) by omega]

theorem HasN.cons {h : MemF Cell} {a : Addr} {p : Perm} {n : Nat} {w : BitVec (8 * (n + 1))}
    (hn : n + 1 < 2 ^ 64) (h0 : get? h a = some ⟨p, w.extractLsb' 0 8⟩)
    (h1 : HasN h (a + 1) p n (w.extractLsb' 8 (8 * n))) : HasN h a p (n + 1) w := by
  intro x hx
  rcases (inRange_succ hn).1 hx with rfl | ⟨hne, hr⟩
  · simpa using h0
  · rw [h1 x hr, sub_succ hne, extract_succ]
    simp only [Mem.inRange, decide_eq_true_eq] at hr; exact hr

theorem HasN.at {h : MemF Cell} {a : Addr} {p : Perm} {n : Nat} {w : BitVec (8 * n)}
    (hh : HasN h a p n w) (hn : n < 2 ^ 64) {i : Nat} (hi : i < n) :
    get? h (a + BitVec.ofNat 64 i) = some ⟨p, w.extractLsb' (8 * i) 8⟩ := by
  have hr : (a + BitVec.ofNat 64 i - a).toNat = i := Mem.sub_add_ofNat a (by omega)
  rw [hh _ (by simp [Mem.inRange, hr, hi]), hr]

theorem HasN.load {h : MemF Cell} {μ : Mem} {a : Addr} {p : Perm} {n : Nat} {w : BitVec (8 * n)}
    (hh : HasN h a p n w) (hok : MemOK h μ) (hn : n < 2 ^ 64) : μ.load a n = some w :=
  Mem.load_of_bytes w fun _ hi => ⟨_, hok.sub _ _ (hh.at hn hi), rfl⟩

theorem HasN.user {h : MemF Cell} {μ : Mem} {a : Addr} {p : Perm} {n : Nat} {w : BitVec (8 * n)}
    (hh : HasN h a p n w) (hok : MemOK h μ) (hn : 0 < n) : UserAddr a :=
  hok.user _ _ (hh a (by simp [Mem.inRange, hn]))

theorem HasN.can {h : MemF Cell} {μ : Mem} {a : Addr} {p : Perm} {n : Nat} {w : BitVec (8 * n)}
    (hh : HasN h a p n w) (hok : MemOK h μ) (hn : 0 < n) (hn8 : n ≤ 8) (q : Perm → Bool)
    (hq : q p = true) : μ.can q a n := by
  have hu := hh.user hok hn
  refine ⟨by have := hu.1; simp [Sys.userTop] at this; omega, fun i hi => ?_⟩
  exact ⟨_, hok.sub _ _ (hh.at (by omega) hi), hq⟩

/-- An aligned user address is a valid data address. -/
theorem dataAddr_of_user {a : Addr} {n : Nat} (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (hal : a.toNat % n = 0) (hu : UserAddr a) : DataAddr a n := by
  obtain ⟨hlt, hcl⟩ := hu
  simp only [Sys.userTop, Mem.inClint, Mem.clintBase, Mem.clintSize] at hlt hcl
  simp only [DataAddr]
  rcases hn with rfl | rfl | rfl | rfl <;>
    refine ⟨by bv_omega, ?_⟩ <;>
    by_cases h : a.toNat < 0x2000000 <;>
      first | (left; constructor <;> bv_omega) | (right; constructor <;> bv_omega)

/-- The ownership update of a store, pointwise. -/
theorem memOK_store {h h' : MemF Cell} {μ : Mem} {a : Addr} {p : Perm} {n : Nat}
    {w w' : BitVec (8 * n)} (hok : MemOK h μ) (hh : HasN h a p n w)
    (hh' : ∀ x, get? h' x = if Mem.inRange a n x then
      some ⟨p, w'.extractLsb' (8 * (x - a).toNat) 8⟩ else get? h x) :
    MemOK h' (μ.store a n w') where
  sub x c hx := by
    rw [hh'] at hx
    simp only [Mem.store]
    split at hx
    · rename_i hr; rw [if_pos hr, hok.sub _ _ (hh x hr)]; simp at hx; simp [← hx]
    · rename_i hr; rw [if_neg hr]; exact hok.sub _ _ hx
  user x c hx := by
    rw [hh'] at hx
    split at hx
    · rename_i hr; exact hok.user _ _ (hh x hr)
    · exact hok.user _ _ hx

/-! ## Points-to -/

variable [G : EngineGS]

/-- Ownership of `n` cells at `a` with protection `p` holding `w`. -/
def ptsN (a : Addr) (dq : DFrac) (p : Perm) : (n : Nat) → BitVec (8 * n) → IP
  | 0, _ => iprop(emp)
  | n + 1, w => iprop(a ↦ₘ{dq} ⟨p, w.extractLsb' 0 8⟩ ∗ ptsN (a + 1) dq p n (w.extractLsb' 8 (8 * n)))

theorem ptsN_lookup {h : MemF Cell} {dq : DFrac} {p : Perm} :
    ∀ (n : Nat) (a : Addr) (w : BitVec (8 * n)), n < 2 ^ 64 →
    ⊢ (G.γm ↪●MAP h) -∗ ptsN a dq p n w -∗ ⌜HasN h a p n w⌝
  | 0, a, w, _ => by
    iintro _ _; ipureintro; intro x hx; simp [Mem.inRange] at hx
  | n + 1, a, w, hn => by
    simp only [ptsN, ptsC]
    iintro Hauth ⟨H0, Hrest⟩
    ihave %h0 := ghost_map_lookup $$ Hauth H0
    ihave %h1 := ptsN_lookup n (a + 1) _ (by omega) $$ Hauth Hrest
    ipureintro
    exact HasN.cons hn h0 h1

theorem ptsN_update {h : MemF Cell} {p : Perm} :
    ∀ (n : Nat) (a : Addr) (w w' : BitVec (8 * n)), n < 2 ^ 64 →
    ⊢ (G.γm ↪●MAP h) -∗ ptsN a (DFrac.own 1) p n w ==∗ ∃ h' : MemF Cell, (G.γm ↪●MAP h') ∗
      ptsN a (DFrac.own 1) p n w' ∗
      ⌜∀ x, get? h' x = if Mem.inRange a n x then
        some ⟨p, w'.extractLsb' (8 * (x - a).toNat) 8⟩ else get? h x⌝
  | 0, a, w, w', _ => by
    iintro Hauth _
    imodintro
    iexists h
    iframe Hauth
    isplit
    · simp only [ptsN]; iempintro
    · ipureintro; intro x; simp [Mem.inRange]
  | n + 1, a, w, w', hn => by
    simp only [ptsN, ptsC]
    iintro Hauth ⟨H0, Hrest⟩
    imod (ghost_map_update (H := MemF) ⟨p, w'.extractLsb' 0 8⟩) $$ Hauth H0 with ⟨Hauth, H0⟩
    imod (ptsN_update n (a + 1) _ (w'.extractLsb' 8 (8 * n)) (by omega)) $$ Hauth Hrest
      with ⟨%h', Hauth, Hrest, %hh'⟩
    imodintro
    iexists h'
    iframe Hauth
    isplitl [H0 Hrest]
    · iframe H0 Hrest
    · ipureintro
      intro x
      rw [hh' x, LawfulPartialMap.get?_insert]
      by_cases hx : x = a
      · subst hx
        have : Mem.inRange (x + 1) n x = false := by
          simp only [Mem.inRange, decide_eq_false_iff_not, Nat.not_lt]; bv_omega
        rw [this]; simp [Mem.inRange]
      · have he : ¬ a = x := fun h => hx h.symm
        by_cases hr : Mem.inRange (a + 1) n x = true
        · have hr' : Mem.inRange a (n + 1) x = true := (inRange_succ hn).2 (.inr ⟨hx, hr⟩)
          rw [if_pos hr, if_pos hr', sub_succ hx, extract_succ]
          simp only [Mem.inRange, decide_eq_true_eq] at hr; exact hr
        · have hr' : ¬ Mem.inRange a (n + 1) x = true := fun h =>
            ((inRange_succ hn).1 h).elim hx (fun h => hr h.2)
          rw [if_neg hr, if_neg hr', if_neg he]

/-! ## Clean addresses -/

/-- Clean tokens for the `n` addresses from `a`. -/
def cleanN (a : Addr) : Nat → IP
  | 0 => iprop(emp)
  | n + 1 => iprop(cleanAt a ∗ cleanN (a + 1) n)

instance cleanN_persistent : ∀ {n a}, Persistent (cleanN a n)
  | 0, _ => by simp only [cleanN]; infer_instance
  | n + 1, a => by
    have := @cleanN_persistent n (a + 1)
    simp only [cleanN]; infer_instance

theorem cleanN_lookup {K : MemF Unit} : ∀ (n : Nat) (a : Addr),
    ⊢ (G.γk ↪●MAP K) -∗ cleanN a n -∗ ⌜∀ i < n, get? K (a + BitVec.ofNat 64 i) = some ()⌝
  | 0, a => by iintro _ _; ipureintro; intro i hi; omega
  | n + 1, a => by
    simp only [cleanN, cleanAt]
    iintro HK ⟨#H0, #Hr⟩
    ihave %h0 := ghost_map_lookup $$ HK H0
    ihave %h1 := cleanN_lookup n (a + 1) $$ HK Hr
    ipureintro
    intro i hi
    cases i with
    | zero => simpa using h0
    | succ i =>
      have := h1 i (by omega)
      rwa [show a + 1 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega] at this

/-- Clean tokens show that memory is coherent with the instruction cache. -/
theorem cleanI_clean {h : MemF Cell} {μ : Mem} (n : Nat) (a : Addr) :
    ⊢ cleanI h μ -∗ cleanN a n -∗ ⌜μ.clean a n⌝ := by
  unfold cleanI cleanK
  iintro ⟨%K, HK, -, %hK⟩ #Hn
  ihave %hk := cleanN_lookup n a $$ HK Hn
  ipureintro
  intro i hi
  obtain ⟨c, -, -, hd⟩ := hK _ (hk i hi)
  exact hd

omit G in
theorem cleanK_pure {K : MemF Unit} {h h' : MemF Cell} {μ μ' : Mem}
    (H : ∀ a c, get? K a = some () → get? h a = some c → c.perm.w = false → μ.dirty a = false →
      get? h' a = some c ∧ μ'.dirty a = false)
    (hK : ∀ a, get? K a = some () → ∃ c, get? h a = some c ∧ c.perm.w = false ∧ μ.dirty a = false) :
    ∀ a, get? K a = some () → ∃ c, get? h' a = some c ∧ c.perm.w = false ∧ μ'.dirty a = false := by
  intro a ha
  obtain ⟨c, hc, hw, hd⟩ := hK a ha
  obtain ⟨hc', hd'⟩ := H a c ha hc hw hd
  exact ⟨c, hc', hw, hd'⟩

/-- A change of memory that keeps every clean read-only cell keeps the clean set. -/
theorem cleanI_mono {h h' : MemF Cell} {μ μ' : Mem}
    (H : ∀ a c, get? h a = some c → c.perm.w = false → μ.dirty a = false →
      get? h' a = some c ∧ μ'.dirty a = false) : cleanI h μ ⊢ cleanI h' μ' := by
  unfold cleanI cleanK
  iintro ⟨%K, HK, Hm, %hK⟩
  iexists K
  iframe HK Hm
  ipureintro
  exact cleanK_pure (fun a c _ => H a c) hK

omit G in
/-- Writing `n` writable bytes at `a` keeps clean read-only cells. -/
theorem write_keeps {h h' : MemF Cell} {μ μ' : Mem} {a : Addr} {n : Nat}
    (hw : ∀ x c, Mem.inRange a n x = true → get? h x = some c → c.perm.w = true)
    (hh : ∀ x, Mem.inRange a n x = false → get? h' x = get? h x)
    (hd : ∀ x, Mem.inRange a n x = false → μ'.dirty x = μ.dirty x) :
    ∀ x c, get? h x = some c → c.perm.w = false → μ.dirty x = false →
      get? h' x = some c ∧ μ'.dirty x = false := by
  intro x c hc hcw hcd
  have hr : Mem.inRange a n x = false := by
    cases hr : Mem.inRange a n x
    · rfl
    · rw [hw x c hr hc] at hcw; cases hcw
  exact ⟨(hh x hr).trans hc, (hd x hr).trans hcd⟩

/-- A store of `n` owned, writable bytes keeps the clean set. -/
theorem cleanI_store {h h' : MemF Cell} {μ : Mem} {a : Addr} {p : Perm} {n : Nat}
    {w w' : BitVec (8 * n)} (hh : HasN h a p n w) (hpw : p.w = true)
    (hh' : ∀ x, get? h' x = if Mem.inRange a n x then
        some ⟨p, w'.extractLsb' (8 * (x - a).toNat) 8⟩ else get? h x) :
    cleanI h μ ⊢ cleanI h' (μ.store a n w') := by
  refine cleanI_mono (write_keeps (a := a) (n := n) (fun x c hx hc => ?_) (fun x hx => ?_)
    (fun x hx => ?_))
  · rw [hh x hx] at hc; cases hc; exact hpw
  · rw [hh', hx]; rfl
  · simp [hx]

end SafeJIT.Sep
