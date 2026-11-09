/-
The engine's heap invariant.

There is no garbage collector and `free` is a no-op, so heap objects live forever.
Ghost state `G` records the kind of every object (`G.ty`) and, for every heap byte,
the object owning it (`G.own`).  Ownership is a function, so the footprints of
distinct objects are disjoint by construction.  `HeapOk μ c e G` says that owned
bytes are mapped read-write heap memory outside the allocator's free space and the
image, and that every object is well-formed; the ghost state only grows.
-/
import JuicySteak.Prog.Runtime

namespace JuicySteak.Image
open JuicySteak.Proc Mem

inductive Kind where
  /-- an immutable string with contents `cs` -/
  | str (cs : List Byte)
  | arr
  | fn
  | nat
  deriving DecidableEq

structure Ghost where
  ty : Addr → Option Kind
  own : Addr → Option Addr

structure Ghost.le (G G' : Ghost) : Prop where
  ty : ∀ p k, G.ty p = some k → G'.ty p = some k
  own : ∀ a p, G.own a = some p → G'.own a = some p

theorem Ghost.le.refl (G : Ghost) : G.le G := ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem Ghost.le.trans {G G' G'' : Ghost} (h : G.le G') (h' : G'.le G'') : G.le G'' :=
  ⟨fun p k hp => h'.ty p k (h.ty p k hp), fun a p ha => h'.own a p (h.own a p ha)⟩

/-! ## Values -/

def ptrMask : BitVec 64 := 0x0000FFFFFFFFFFFF#64

/-- `false`, `true`, `null` or `undefined`. -/
def IsSpecial (v : BitVec 64) : Prop := v >>> 48 = 0xFFFA#64 ∧ (v &&& ptrMask).toNat ≤ 3

/-- A pointer to a live object of kind `k`. -/
def IsObjK (G : Ghost) (v : BitVec 64) (k : Kind) : Prop := v >>> 48 = 0xFFFC#64 ∧ G.ty (v &&& ptrMask) = some k

def ValOk (G : Ghost) (v : BitVec 64) : Prop := IsNum v ∨ IsSpecial v ∨ ∃ k, IsObjK G v k

theorem ValOk.mono {G G' : Ghost} (h : G.le G') {v : BitVec 64} (hv : ValOk G v) : ValOk G' v := by
  rcases hv with hv | hv | ⟨k, h1, h2⟩
  · exact .inl hv
  · exact .inr (.inl hv)
  · exact .inr (.inr ⟨k, h1, h.ty _ _ h2⟩)

/-! ## Objects -/

/-- A heap byte: mapped read-write, outside the free space `[c, e)` and the image, and
in the user address space (so pointers fit the 48-bit payload of a tagged value). -/
def HeapByte (μ : Mem) (c e a : Addr) : Prop :=
  (∃ cl, μ a = some cl ∧ cl.perm.r = true ∧ cl.perm.w = true) ∧ DataRange a 1 ∧ ¬ (c.toNat ≤ a.toNat ∧ a.toNat < e.toNat) ∧
  (a.toNat < &__ehdr_start ∨ stackTop.toNat ≤ a.toNat) ∧ a.toNat < 2 ^ 38

/-- `[a, a+n)` is owned by `p`. -/
def Owns (G : Ghost) (p a : Addr) (n : Nat) : Prop := ∀ i < n, G.own (a + BitVec.ofNat 64 i) = some p

theorem Owns.mono {G G' : Ghost} (h : G.le G') {p a : Addr} {n : Nat} (ho : Owns G p a n) :
    Owns G' p a n := fun i hi => h.own _ _ (ho i hi)

def maxStrLen : Nat := 2 ^ 30 - 25

/-- `String { u32 type = 0; u32 len; char chars[len + 1]; }` with `chars = cs ++ [0]`. -/
structure StrAt (μ : Mem) (G : Ghost) (p : Addr) (cs : List Byte) : Prop where
  al : p.toNat % 16 = 0
  len : cs.length ≤ maxStrLen
  range : DataRange p (cs.length + 9)
  own : Owns G p p (cs.length + 9)
  ty : μ.load p 4 = some (0 : BitVec 32)
  hlen : μ.load (p + 4#64) 4 = some (BitVec.ofNat 32 cs.length)
  chars : μ.loadList (p + 8#64) cs.length = some cs
  nul : μ.load (p + BitVec.ofNat 64 (8 + cs.length)) 1 = some (0 : BitVec 8)

/-- `Array { u32 type = 1; u32 len; u32 cap; Value *data; }`; `data` is a `malloc`
block of `8 * cap` bytes (with its header at `d - 16`) holding `len` valid values. -/
structure ArrAt (μ : Mem) (G : Ghost) (p : Addr) (len cap : Nat) (d : Addr) : Prop where
  al : p.toNat % 16 = 0
  range : DataRange p 24
  own : Owns G p p 24
  ty : μ.load p 4 = some (1 : BitVec 32)
  hlen : μ.load (p + 4#64) 4 = some (BitVec.ofNat 32 len)
  hcap : μ.load (p + 8#64) 4 = some (BitVec.ofNat 32 cap)
  hd : μ.load (p + 16#64) 8 = some d
  le : len ≤ cap
  cap_pos : 0 < cap
  cap_lt : cap < 2 ^ 28
  dal : d.toNat % 16 = 0
  dlo : 16 ≤ d.toNat
  drange : DataRange (d - 16#64) (8 * cap + 16)
  down : Owns G p (d - 16#64) (8 * cap + 16)
  sep : ∀ a, InR p 24 a → ¬ InR (d - 16#64) (8 * cap + 16) a
  dhdr : μ.load (d - 16#64) 8 = some (BitVec.ofNat 64 (8 * cap))
  elems : ∀ i < len, ∃ v, μ.load (d + BitVec.ofNat 64 (8 * i)) 8 = some v ∧ ValOk G v

/-- The NUL-free string `s` is at `a` in `.rodata`. -/
def RoStr (a : Addr) (s : List Byte) : Prop :=
  ∃ j, a = &_etext#64 + BitVec.ofNat 64 j ∧ j + s.length + 1 ≤ 18560 ∧
    (∀ i < s.length + 1, (s ++ [0])[i]? = some (postText.getD (j + i) 0)) ∧ 0 ∉ s

/-- The name of the object `p`: a C string owned by `p`, or a constant. -/
def NameOk (μ : Mem) (G : Ghost) (p nm : Addr) : Prop :=
  ∃ s : List Byte, (Owns G p nm (s.length + 1) ∧ μ.cstring nm s) ∨
    RoStr nm s

/-- The header of a function object (its body is specified with the interpreter). -/
structure FnAt (μ : Mem) (G : Ghost) (p : Addr) : Prop where
  al : p.toNat % 16 = 0
  range : DataRange p 120
  own : Owns G p p 120
  ty : μ.load p 4 = some (2 : BitVec 32)
  name : ∃ nm, μ.load (p + 8#64) 8 = some nm ∧ NameOk μ G p nm

/-- The header of a native function object (its body is specified with the natives). -/
structure NatAt (μ : Mem) (G : Ghost) (p : Addr) : Prop where
  al : p.toNat % 16 = 0
  range : DataRange p 24
  own : Owns G p p 24
  ty : μ.load p 4 = some (3 : BitVec 32)
  name : ∃ nm, μ.load (p + 8#64) 8 = some nm ∧ NameOk μ G p nm

def ObjOk (μ : Mem) (G : Ghost) (p : Addr) : Kind → Prop
  | .str cs => StrAt μ G p cs
  | .arr => ∃ len cap d, ArrAt μ G p len cap d
  | .fn => FnAt μ G p
  | .nat => NatAt μ G p

structure HeapOk (μ : Mem) (c e : Addr) (G : Ghost) : Prop where
  own : ∀ a p, G.own a = some p → HeapByte μ c e a
  obj : ∀ p k, G.ty p = some k → ObjOk μ G p k

/-! ## Monotonicity and framing -/

theorem ArrAt.mono {μ : Mem} {G G' : Ghost} (h : G.le G') {p : Addr} {len cap : Nat} {d : Addr}
    (o : ArrAt μ G p len cap d) : ArrAt μ G' p len cap d :=
  { o with
    own := o.own.mono h
    down := o.down.mono h
    elems := fun i hi => (o.elems i hi).imp (fun _ hv => ⟨hv.1, hv.2.mono h⟩) }

theorem NameOk.mono {μ : Mem} {G G' : Ghost} (h : G.le G') {p nm : Addr} :
    NameOk μ G p nm → NameOk μ G' p nm
  | ⟨s, .inl ⟨ho, hs⟩⟩ => ⟨s, .inl ⟨ho.mono h, hs⟩⟩
  | ⟨s, .inr hr⟩ => ⟨s, .inr hr⟩

theorem ObjOk.mono {μ : Mem} {G G' : Ghost} (h : G.le G') {p : Addr} :
    ∀ {k : Kind}, ObjOk μ G p k → ObjOk μ G' p k
  | .str _, o => { o with own := o.own.mono h }
  | .arr, ⟨len, cap, d, o⟩ => ⟨len, cap, d, o.mono h⟩
  | .fn, o => { o with own := o.own.mono h, name := o.name.imp fun _ ⟨h1, h2⟩ => ⟨h1, h2.mono h⟩ }
  | .nat, o => { o with own := o.own.mono h, name := o.name.imp fun _ ⟨h1, h2⟩ => ⟨h1, h2.mono h⟩ }

/-- Bytes owned by `p` are the same in `μ` and `μ'`. -/
def Same (G : Ghost) (p : Addr) (μ μ' : Mem) : Prop := ∀ a, G.own a = some p → μ' a = μ a

theorem Same.load {G : Ghost} {p a : Addr} {μ μ' : Mem} {n m : Nat} (h : Same G p μ μ')
    (ho : Owns G p a n) {j : Nat} (hj : j + m ≤ n) :
    μ'.load (a + BitVec.ofNat 64 j) m = μ.load (a + BitVec.ofNat 64 j) m :=
  load_congr fun i hi => by
    rw [ofNat_add_ofNat]; exact h _ (ho (j + i) (by omega))

theorem Same.loadList {G : Ghost} {p a : Addr} {μ μ' : Mem} {n m : Nat} (h : Same G p μ μ')
    (ho : Owns G p a n) {j : Nat} (hj : j + m ≤ n) :
    μ'.loadList (a + BitVec.ofNat 64 j) m = μ.loadList (a + BitVec.ofNat 64 j) m :=
  loadList_congr fun i hi => by
    rw [ofNat_add_ofNat]; exact h _ (ho (j + i) (by omega))

theorem Same.cstring {G : Ghost} {p a : Addr} {μ μ' : Mem} {s : List Byte} (h : Same G p μ μ')
    (ho : Owns G p a (s.length + 1)) (hs : μ.cstring a s) : μ'.cstring a s := by
  refine ⟨⟨hs.1.1, fun i hi => ?_⟩, ?_, hs.2.2⟩
  · rw [h _ (ho i hi)]; exact hs.1.2 i hi
  · have := h.loadList ho (a := a) (j := 0) (m := s.length + 1) (by omega)
    simp only [BitVec.add_zero] at this; rw [this]; exact hs.2.1

theorem NameOk.frame {μ μ' : Mem} {G : Ghost} {p nm : Addr} (h : Same G p μ μ') :
    NameOk μ G p nm → NameOk μ' G p nm
  | ⟨s, .inl ⟨ho, hs⟩⟩ => ⟨s, .inl ⟨ho, h.cstring ho hs⟩⟩
  | ⟨s, .inr hr⟩ => ⟨s, .inr hr⟩

theorem ObjOk.frame {μ μ' : Mem} {G : Ghost} {p : Addr} (h : Same G p μ μ') :
    ∀ {k : Kind}, ObjOk μ G p k → ObjOk μ' G p k
  | .str cs, o => by
    refine { o with ty := ?_, hlen := ?_, chars := ?_, nul := ?_ }
    · have := h.load o.own (a := p) (j := 0) (m := 4) (by omega)
      simp only [BitVec.add_zero] at this; rw [this]; exact o.ty
    · rw [← o.hlen]; exact h.load o.own (j := 4) (by omega)
    · rw [← o.chars]; exact h.loadList o.own (j := 8) (by omega)
    · rw [← o.nul]; exact h.load o.own (j := 8 + cs.length) (by omega)
  | .arr, ⟨len, cap, d, o⟩ => by
    refine ⟨len, cap, d, { o with ty := ?_, hlen := ?_, hcap := ?_, hd := ?_, dhdr := ?_, elems := ?_ }⟩
    · have := h.load o.own (a := p) (j := 0) (m := 4) (by omega)
      simp only [BitVec.add_zero] at this; rw [this]; exact o.ty
    · rw [← o.hlen]; exact h.load o.own (j := 4) (by omega)
    · rw [← o.hcap]; exact h.load o.own (j := 8) (by omega)
    · rw [← o.hd]; exact h.load o.own (j := 16) (by omega)
    · have := h.load o.down (j := 0) (m := 8) (by omega)
      simp only [BitVec.add_zero] at this; rw [this]; exact o.dhdr
    · intro i hi
      obtain ⟨v, hv, hok⟩ := o.elems i hi
      refine ⟨v, ?_, hok⟩
      have := h.load o.down (j := 16 + 8 * i) (m := 8) (by have := o.le; omega)
      have e : d - 16#64 + BitVec.ofNat 64 (16 + 8 * i) = d + BitVec.ofNat 64 (8 * i) := by
        rw [← ofNat_add_ofNat]; bv_omega
      rw [e] at this; rw [this]; exact hv
  | .fn, o => by
    refine { o with ty := ?_, name := ?_ }
    · have := h.load o.own (a := p) (j := 0) (m := 4) (by omega)
      simp only [BitVec.add_zero] at this; rw [this]; exact o.ty
    · obtain ⟨nm, h1, h2⟩ := o.name
      exact ⟨nm, by rw [← h1]; exact h.load o.own (j := 8) (by omega), h2.frame h⟩
  | .nat, o => by
    refine { o with ty := ?_, name := ?_ }
    · have := h.load o.own (a := p) (j := 0) (m := 4) (by omega)
      simp only [BitVec.add_zero] at this; rw [this]; exact o.ty
    · obtain ⟨nm, h1, h2⟩ := o.name
      exact ⟨nm, by rw [← h1]; exact h.load o.own (j := 8) (by omega), h2.frame h⟩

/-- A memory change touching only bytes outside the heap (and possibly shrinking the
free space to fresh-or-free bytes) keeps `HeapOk`. -/
theorem HeapOk.frame {μ μ' : Mem} {c e c' e' : Addr} {G : Ghost} {S : Addr → Prop}
    (h : HeapOk μ c e G) (hF : Frame μ μ' S)
    (hS : ∀ a, S a → (c.toNat ≤ a.toNat ∧ a.toNat < e.toNat) ∨
      (&__ehdr_start ≤ a.toNat ∧ a.toNat < stackTop.toNat))
    (hsh : ∀ a, c'.toNat ≤ a.toNat → a.toNat < e'.toNat → μ a = none ∨
      (c.toNat ≤ a.toNat ∧ a.toNat < e.toNat)) :
    HeapOk μ' c' e' G := by
  have keep : ∀ a p, G.own a = some p → μ' a = μ a := by
    intro a p ha
    obtain ⟨⟨b, hb, -⟩, -, hce, hout⟩ := h.own a p ha
    rw [hb]; refine hF a _ hb fun hs => ?_
    rcases hS a hs with h1 | h1
    · exact hce h1
    · omega
  refine ⟨fun a p ha => ?_, fun p k hk => (h.obj p k hk).frame fun a ha => keep a p ha⟩
  obtain ⟨⟨b, hb, hbp⟩, hr, hce, hout⟩ := h.own a p ha
  refine ⟨⟨b, by rw [keep a p ha, hb], hbp⟩, hr, fun hc => ?_, hout⟩
  rcases hsh a hc.1 hc.2 with h1 | h1
  · rw [hb] at h1; cases h1
  · exact hce h1

open Classical in
/-- Record a new object of kind `k` at `p`. -/
noncomputable def Ghost.setTy (G : Ghost) (p : Addr) (k : Kind) : Ghost :=
  { G with ty := fun q => if q = p then some k else G.ty q }

open Classical in
theorem Ghost.setTy_self (G : Ghost) (p : Addr) (k : Kind) : (G.setTy p k).ty p = some k := by
  simp [Ghost.setTy]

open Classical in
theorem Ghost.le_setTy {G : Ghost} {p : Addr} (k : Kind) (hp : G.ty p = none) : G.le (G.setTy p k) :=
  ⟨fun q k' hq => by
    show (if q = p then some k else G.ty q) = some k'
    rw [if_neg (by rintro rfl; rw [hp] at hq; cases hq)]; exact hq, fun _ _ h => h⟩

open Classical in
theorem HeapOk.mono_ty {μ : Mem} {c e : Addr} {G : Ghost} (h : HeapOk μ c e G) {p : Addr} {k : Kind}
    (hp : G.ty p = none) (ho : ObjOk μ G p k) : HeapOk μ c e (G.setTy p k) := by
  have hle := Ghost.le_setTy k hp
  refine ⟨h.own, fun q k' hq => ?_⟩
  by_cases e : q = p
  · subst e; simp only [Ghost.setTy, if_true, Option.some.injEq] at hq; subst hq; exact ho.mono hle
  · simp only [Ghost.setTy, if_neg e] at hq; exact (h.obj q k' hq).mono hle

/-- An object owns its first byte. -/
theorem ObjOk.self {μ : Mem} {G : Ghost} {p : Addr} : ∀ {k : Kind}, ObjOk μ G p k → G.own p = some p
  | .str _, o => by simpa using o.own 0 (by omega)
  | .arr, ⟨_, _, _, o⟩ => by simpa using o.own 0 (by omega)
  | .fn, o => by simpa using o.own 0 (by omega)
  | .nat, o => by simpa using o.own 0 (by omega)

/-- Fresh or free memory holds no object. -/
theorem HeapOk.ty_fresh {μ : Mem} {c e : Addr} {G : Ghost} (h : HeapOk μ c e G) {p : Addr}
    (hp : μ p = none ∨ (c.toNat ≤ p.toNat ∧ p.toNat < e.toNat)) : G.ty p = none := by
  cases hk : G.ty p with
  | none => rfl
  | some k =>
    obtain ⟨⟨cl, hcl, -⟩, -, hce, -⟩ := h.own p p (h.obj p k hk).self
    rcases hp with h1 | h1
    · rw [h1] at hcl; cases hcl
    · exact absurd h1 hce

/-- Owned bytes lie outside the image and the stack. -/
theorem HeapOk.unowned {μ : Mem} {c e : Addr} {G : Ghost} (h : HeapOk μ c e G) {a : Addr}
    (h1 : &__ehdr_start ≤ a.toNat) (h2 : a.toNat < stackTop.toNat) : G.own a = none := by
  cases ho : G.own a with
  | none => rfl
  | some p => have := (h.own a p ho).2.2.2; omega

/-- Bytes in the free space are unowned. -/
theorem HeapOk.unowned_free {μ : Mem} {c e : Addr} {G : Ghost} (h : HeapOk μ c e G) {a : Addr}
    (h1 : c.toNat ≤ a.toNat) (h2 : a.toNat < e.toNat) : G.own a = none := by
  cases ho : G.own a with
  | none => rfl
  | some p => exact absurd ⟨h1, h2⟩ (h.own a p ho).2.2.1

/-- Unmapped bytes are unowned. -/
theorem HeapOk.unowned_none {μ : Mem} {c e : Addr} {G : Ghost} (h : HeapOk μ c e G) {a : Addr}
    (h1 : μ a = none) : G.own a = none := by
  cases ho : G.own a with
  | none => rfl
  | some p => obtain ⟨⟨b, hb, -⟩, -⟩ := h.own a p ho; rw [h1] at hb; cases hb

/-- Writes to bytes that are unowned or owned by the untyped `r` keep `HeapOk`. -/
theorem HeapOk.write {μ μ' : Mem} {c e : Addr} {G : Ghost} {S : Addr → Prop} {r : Addr}
    (h : HeapOk μ c e G) (hF : Frame μ μ' S) (hK : KeepPerm μ μ')
    (hS : ∀ a, S a → G.own a = some r ∨ G.own a = none) (hr : G.ty r = none) : HeapOk μ' c e G := by
  refine ⟨fun a p ha => ?_, fun p k hk => (h.obj p k hk).frame fun a ha => ?_⟩
  · obtain ⟨⟨b, hb, hp⟩, hrg, hce, hout⟩ := h.own a p ha
    obtain ⟨b', hb', hp'⟩ := hK a b hb
    exact ⟨⟨b', hb', hp' ▸ hp⟩, hrg, hce, hout⟩
  · have hpr : p ≠ r := by rintro rfl; rw [hr] at hk; cases hk
    obtain ⟨⟨b, hb, -⟩, -⟩ := h.own a p ha
    rw [hb]; refine hF a b hb fun hs => ?_
    rcases hS a hs with h1 | h1 <;> rw [ha] at h1
    · exact hpr (Option.some.inj h1)
    · cases h1

/-- Writes to bytes owned by the object `p` keep `HeapOk` once `p` is well-formed again. -/
theorem HeapOk.update {μ μ' : Mem} {c e : Addr} {G : Ghost} {S : Addr → Prop} {r : Addr} {kr : Kind}
    (h : HeapOk μ c e G) (hF : Frame μ μ' S) (hK : KeepPerm μ μ')
    (hS : ∀ a, S a → G.own a = some r) (hr : G.ty r = some kr) (ho : ObjOk μ' G r kr) :
    HeapOk μ' c e G := by
  refine ⟨fun a p ha => ?_, fun p k hk => ?_⟩
  · obtain ⟨⟨b, hb, hp⟩, hrg, hce, hout⟩ := h.own a p ha
    obtain ⟨b', hb', hp'⟩ := hK a b hb
    exact ⟨⟨b', hb', hp' ▸ hp⟩, hrg, hce, hout⟩
  · by_cases hpr : p = r
    · subst hpr; rw [hr] at hk; cases hk; exact ho
    refine (h.obj p k hk).frame fun a ha => ?_
    obtain ⟨⟨b, hb, -⟩, -⟩ := h.own a p ha
    rw [hb]; refine hF a b hb fun hs => ?_
    have := hS a hs; rw [ha] at this; exact hpr (Option.some.inj this)

open Classical in
noncomputable def Ghost.claim (G : Ghost) (a : Addr) (m : Nat) (r : Addr) : Ghost :=
  { G with own := fun b => if InR a m b then some r else G.own b }

open Classical in
/-- Unowned heap bytes `[a, a+m)` can be given to `r`. -/
theorem HeapOk.claim {μ : Mem} {c e : Addr} {G : Ghost} (h : HeapOk μ c e G) {a r : Addr} {m : Nat}
    (hm : a.toNat + m ≤ 2 ^ 64)
    (hfree : ∀ i < m, G.own (a + BitVec.ofNat 64 i) = none)
    (hb : ∀ i < m, HeapByte μ c e (a + BitVec.ofNat 64 i)) :
    HeapOk μ c e (G.claim a m r) ∧ G.le (G.claim a m r) ∧ Owns (G.claim a m r) r a m := by
  have idx : ∀ b, InR a m b → ∃ i < m, b = a + BitVec.ofNat 64 i := fun b hb' =>
    ⟨b.toNat - a.toNat, by unfold InR at hb'; omega, by unfold InR at hb'; bv_omega⟩
  have hle : G.le (G.claim a m r) := ⟨fun _ _ h => h, fun b p hbp => by
    show (if InR a m b then some r else G.own b) = some p
    rw [if_neg]; · exact hbp
    intro hin; obtain ⟨i, hi, rfl⟩ := idx b hin; rw [hfree i hi] at hbp; cases hbp⟩
  refine ⟨⟨fun b p hbp => ?_, fun p k hk => (h.obj p k hk).mono hle⟩, hle, fun i hi => ?_⟩
  · by_cases hin : InR a m b
    · obtain ⟨i, hi, rfl⟩ := idx b hin; exact hb i hi
    · exact h.own b p (by simpa [Ghost.claim, hin] using hbp)
  · show (if InR a m (a + BitVec.ofNat 64 i) then some r else _) = some r
    rw [if_pos]; unfold InR; bv_omega

/-- After an allocation, the heap is intact in the new memory and the fresh block,
header included, can be claimed for `r`. -/
theorem HeapOk.alloc {μ μ' : Mem} {sp : Addr} {d : Nat} {c e c' e' p : Addr} {n : Nat} {G : Ghost}
    (h : HeapOk μ c e G) (hsp : SpOk d sp) (hA : APost μ μ' sp d c e c' e' n p) (r : Addr) :
    HeapOk μ' c' e' (G.claim (p - 16#64) (n + 16) r) ∧ G.le (G.claim (p - 16#64) (n + 16) r) ∧
      Owns (G.claim (p - 16#64) (n + 16) r) r (p - 16#64) (n + 16) := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hB := hA.block
  have h' : HeapOk μ' c' e' G := by
    refine h.frame hA.frame (fun a ha => ?_) (fun a h1 h2 => ?_)
    · unfold AFoot InR endAddr at ha
      rw [show stackTop.toNat = &__libc_stack_top from rfl]
      rcases ha with ha | ha | ha
      · right; bv_omega
      · right; bv_omega
      · left; exact ha
    · have := hA.shrink (a.toNat - c'.toNat) (by omega)
      rwa [show c' + BitVec.ofNat 64 (a.toNat - c'.toNat) = a by bv_omega] at this
  have hrange := hB.range; unfold DataRange at hrange
  refine h'.claim (by have := hB.range.lt; exact Nat.le_of_lt this) (fun i hi => ?_) (fun i hi => ?_)
  · rcases hB.fresh i hi with h1 | h1
    · exact h.unowned_none h1
    · exact h.unowned_free h1.1 h1.2
  · refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases h16 : i < 16
      · obtain ⟨cl, hcl, hr⟩ := hB.hdrRW.2.1.2 i h16
        obtain ⟨cl', hcl', hw⟩ := hB.hdrRW.2.2.2 i h16
        rw [hcl] at hcl'; cases hcl'
        exact ⟨cl, hcl, hr, hw⟩
      · have := hB.zero (i - 16) (by omega)
        rw [show p + BitVec.ofNat 64 (i - 16) = p - 16#64 + BitVec.ofNat 64 i by
          have := hB.lo; bv_omega] at this
        exact ⟨_, this, rfl, rfl⟩
    · have hlo := hB.lo
      unfold DataRange
      rcases hrange with h1 | h1
      · left; bv_omega
      · right; bv_omega
    · have hap := hB.apart; have hlo := hB.lo
      intro hc; rcases hap with h1 | h1 | h1
      · subst h1; omega
      · bv_omega
      · bv_omega
    · have ho := hB.out; have hlo := hB.lo; have ht := hB.top
      rw [show stackTop.toNat = &__libc_stack_top from rfl] at ho ⊢
      constructor <;> bv_omega

/-! ## Writing fresh blocks -/

theorem Block.fresh' {μ μ' : Mem} {c e c' e' p : Addr} {n : Nat} (hB : Block μ μ' c e c' e' p n)
    {a : Addr} (ha : InR (p - 16) (n + 16) a) :
    μ a = none ∨ (c.toNat ≤ a.toNat ∧ a.toNat < e.toNat) := by
  have := hB.fresh (a.toNat - (p - 16).toNat) (by unfold InR at ha; omega)
  rwa [show p - 16 + BitVec.ofNat 64 (a.toNat - (p - 16).toNat) = a by unfold InR at ha; bv_omega] at this

/-- The engine may write a fresh block without disturbing `World`. -/
theorem Block.engineSafe {μ μ' : Mem} {c e c' e' p : Addr} {n : Nat} (hB : Block μ μ' c e c' e' p n)
    {a : Addr} (ha : InR (p - 16) (n + 16) a) : EngineSafe c' e' a := by
  have ho := hB.out; have hap := hB.apart; have hlo := hB.lo; have hr := hB.range.lt
  unfold InR at ha
  rw [show stackTop.toNat = &__libc_stack_top from rfl] at ho
  right; right; right; right
  refine ⟨?_, fun hc => ?_⟩
  · rw [show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  · rcases hap with h1 | h1 | h1
    · subst h1; omega
    · bv_omega
    · bv_omega

/-- Writes to a freshly allocated block stay within the allocation footprint. -/
theorem APost.frame_block {μ μ' μ'' : Mem} {sp : Addr} {d : Nat} {c e c' e' p : Addr} {n : Nat}
    (hA : APost μ μ' sp d c e c' e' n p) (hF : Frame μ' μ'' (InR (p - 16) (n + 16))) :
    Frame μ μ'' (AFoot sp d c e) := by
  intro a cl ha hS
  refine hF a cl (hA.frame a cl ha hS) fun hb => ?_
  rcases hA.block.fresh' hb with h1 | h1
  · rw [ha] at h1; cases h1
  · exact hS (.inr (.inr h1))

theorem disjoint_of_ne {a b : Addr} {n : Nat} (ha : DataRange a n) (hb : DataRange b n)
    (h : ∀ i < n, ∀ j < n, a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) : Disjoint a n b n := by
  have h1 := ha.lt; have h2 := hb.lt
  unfold Disjoint
  by_cases hn : n = 0
  · omega
  by_cases hab : a.toNat ≤ b.toNat
  · by_cases hlt : b.toNat < a.toNat + n
    · exact absurd (by bv_omega) (h (b.toNat - a.toNat) (by omega) 0 (by omega))
    · omega
  · by_cases hlt : a.toNat < b.toNat + n
    · exact absurd (by bv_omega) (h 0 (by omega) (a.toNat - b.toNat) (by omega))
    · omega

def objTag : BitVec 64 := 0xFFFC000000000000#64

/-- Objects live below `2^38`. -/
theorem HeapOk.ptr_lt {μ : Mem} {c e : Addr} {G : Ghost} (h : HeapOk μ c e G) {p : Addr} {k : Kind}
    (hk : G.ty p = some k) : p.toNat < 2 ^ 38 :=
  (h.own p p (h.obj p k hk).self).2.2.2.2

theorem objTag_shr {p : BitVec 64} (hp : p < 0x4000000000#64) : (p ||| objTag) >>> 48 = 0xFFFC#64 := by
  unfold objTag; bv_decide

theorem objTag_mask {p : BitVec 64} (hp : p < 0x4000000000#64) : (p ||| objTag) &&& ptrMask = p := by
  unfold objTag ptrMask; bv_decide

/-- Tagging an object pointer gives a valid object value. -/
theorem IsObjK.tag {μ : Mem} {c e : Addr} {G : Ghost} (h : HeapOk μ c e G) {p : Addr} {k : Kind}
    (hk : G.ty p = some k) : IsObjK G (p ||| objTag) k := by
  have hp : p < 0x4000000000#64 := by have := h.ptr_lt hk; bv_omega
  exact ⟨objTag_shr hp, by rw [objTag_mask hp]; exact hk⟩

end JuicySteak.Image
