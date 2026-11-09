/-
`to_string` of an array (`src/runtime.c`): cycle detection through `joining`, then the
join of the elements' strings with `,` into a growing `malloc` buffer.
-/
import JuicySteak.Prog.Str
import JuicySteak.Prog.ToString

namespace JuicySteak.Image
open JuicySteak.Proc Mem

/-- `njoining`, the depth of the array joins in progress. -/
abbrev njA : Addr := &njoining#64

/-- "RangeError: Maximum call stack size exceeded" -/
def stackMsg : List Byte :=
  "RangeError: Maximum call stack size exceeded".toList.map fun ch => BitVec.ofNat 8 ch.toNat

theorem stackMsg_ok : (∀ i < stackMsg.length + 1, (stackMsg ++ [0])[i]? = some (postText.getD (1780 + i) 0)) ∧
    0 ∉ stackMsg ∧ 37 ∉ stackMsg ∧ 1780 + stackMsg.length + 1 ≤ 18560 := by
  decide +kernel

/-! ## Ghost facts -/

theorem ObjOk.al {μ : Mem} {G : Ghost} {p : Addr} {k : Kind} (o : ObjOk μ G p k) : p.toNat % 16 = 0 := by
  cases k with
  | str cs => exact StrAt.al o
  | arr => obtain ⟨_, _, _, o⟩ := o; exact ArrAt.al o
  | fn => exact FnAt.al o
  | nat => exact NatAt.al o

/-- No object lives at an unaligned address. -/
theorem HeapOk.ty_unal {μ : Mem} {c e : Addr} {G : Ghost} (h : HeapOk μ c e G) {r : Addr}
    (hr : r.toNat % 16 ≠ 0) : G.ty r = none := by
  cases hk : G.ty r with
  | none => rfl
  | some k => exact absurd (h.obj r k hk).al hr

/-! ## The state of the join -/

/-- The cells of `njoining` keep their permissions. -/
def NjSame (μ ν : Mem) : Prop :=
  ∀ a, InR njA 4 a → ∃ cl cl', μ a = some cl ∧ ν a = some cl' ∧ cl'.perm = cl.perm

/-- The registers `sv` are saved at the given offsets from `sp`. -/
def Saved (ν : Mem) (sp : Addr) (x : Nat → BitVec 64) (sv : List (Nat × Nat)) : Prop :=
  ∀ q ∈ sv, ν.load (sp + BitVec.ofNat 64 q.2) 8 = some (x q.1)

/-- The registers saved on entry to `to_string`. -/
def svBase : List (Nat × Nat) := [(1, 248), (8, 240), (9, 232), (18, 224)]

/-- Inside `to_string`'s frame, with the allocator at `c1, e1` and ghost heap `G1`;
`njoining` may differ from its value on entry. -/
structure AjSt (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (sv : List (Nat × Nat)) (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (c1 e1 : Addr) (G1 : Ghost) :
    Prop where
  hy : Clobbers x y (callerSaved ++ 2 :: sv.map Prod.fst)
  y2 : y 2 = x 2 - 256#64
  hg : FKeep f g
  sl : Saved ν (x 2 - 256#64) x sv
  svr : ∀ q ∈ sv, 136 ≤ q.2 ∧ q.2 + 8 ≤ 256
  W : World ν os1 c1 e1
  H : HeapOk ν c1 e1 G1
  H0 : HeapOk μ c e G
  W0 : World μ os c e
  le : G.le G1
  F : Frame μ ν fun a => TFoot (x 2) D c e a ∨ InR njA 4 a
  P : NjSame μ ν
  sh : ∀ i < e1.toNat - c1.toNat, μ (c1 + BitVec.ofNat 64 i) = none ∨
    (c.toNat ≤ (c1 + BitVec.ofNat 64 i).toNat ∧ (c1 + BitVec.ofNat 64 i).toNat < e.toNat)
  fs : os1.fs = os.fs
  fds : os1.fds = os.fds

variable {x f : Nat → BitVec 64} {μ : Mem} {os : OS} {c e : Addr} {G : Ghost} {D : Nat}
  {sv : List (Nat × Nat)} {y g : Nat → BitVec 64} {ν : Mem} {os1 : OS} {c1 e1 : Addr} {G1 : Ghost}

theorem AjSt.upd (I : AjSt x f μ os c e G D sv y g ν os1 c1 e1 G1) {j : Nat} {v : BitVec 64}
    (hj : j ∈ callerSaved ++ sv.map Prod.fst) (hj2 : j ≠ 2 := by decide) :
    AjSt x f μ os c e G D sv (updX y j v) g ν os1 c1 e1 G1 :=
  { I with
    hy := fun i hi => by
      have : ¬ (i = j ∧ j ≠ 0) := fun h => hi (by
        rw [h.1]; simp only [List.mem_append, List.mem_cons] at hj ⊢
        rcases hj with h | h
        · exact .inl h
        · exact .inr (.inr h))
      simp only [updX, this, if_false]; exact I.hy i hi
    y2 := by simp only [updX, Ne.symm hj2, false_and, if_false]; exact I.y2 }

/-- Setting a register back to its value on entry. -/
theorem AjSt.reset (I : AjSt x f μ os c e G D sv y g ν os1 c1 e1 G1) {j : Nat} {v : BitVec 64}
    (hv : v = x j) (hj2 : j ≠ 2 := by decide) :
    AjSt x f μ os c e G D sv (updX y j v) g ν os1 c1 e1 G1 :=
  { I with
    hy := fun i hi => by
      by_cases h : i = j ∧ j ≠ 0
      · obtain ⟨rfl, h2⟩ := h; simp [updX, h2, hv]
      · simp only [updX, h, if_false]; exact I.hy i hi
    y2 := by simp only [updX, Ne.symm hj2, false_and, if_false]; exact I.y2 }

/-- Forgetting saved registers that hold their entry values again. -/
theorem AjSt.drop (I : AjSt x f μ os c e G D sv y g ν os1 c1 e1 G1) {sv' : List (Nat × Nat)}
    (hsub : ∀ q ∈ sv', q ∈ sv) (hreg : ∀ j ∈ sv.map Prod.fst, j ∉ sv'.map Prod.fst → y j = x j) :
    AjSt x f μ os c e G D sv' y g ν os1 c1 e1 G1 :=
  { I with
    hy := fun j hj => by
      by_cases h : j ∈ sv.map Prod.fst
      · exact hreg j h fun h' => hj (List.mem_append_right _ (List.mem_cons_of_mem _ h'))
      · exact I.hy j fun h' => by
          simp only [List.mem_append, List.mem_cons] at h' hj
          rcases h' with h' | h' | h'
          · exact hj (.inl h')
          · exact hj (.inr (.inl h'))
          · exact h h'
    sl := fun q hq => I.sl q (hsub q hq)
    svr := fun q hq => I.svr q (hsub q hq) }

theorem AjSt.load (I : AjSt x f μ os c e G D sv y g ν os1 c1 e1 G1) {j o : Nat} (h : (j, o) ∈ sv) :
    ν.load (y 2 + BitVec.ofNat 64 o) 8 = some (x j) := by
  rw [I.y2]; exact I.sl _ h

theorem AjSt.reg (I : AjSt x f μ os c e G D sv y g ν os1 c1 e1 G1) {j : Nat}
    (hj : j ∉ callerSaved ++ 2 :: sv.map Prod.fst := by decide) : y j = x j := I.hy j hj

/-- Bytes that were unmapped or free in `ν` were so in `μ`. -/
theorem AjSt.back (I : AjSt x f μ os c e G D sv y g ν os1 c1 e1 G1) (hsp : SpOk D (x 2)) {a : Addr}
    (h : ν a = none ∨ (c1.toNat ≤ a.toNat ∧ a.toNat < e1.toNat)) :
    μ a = none ∨ (c.toNat ≤ a.toNat ∧ a.toNat < e.toNat) := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  rcases h with h | h
  · cases hm : μ a with
    | none => exact .inl rfl
    | some cl =>
      by_cases hS : TFoot (x 2) D c e a ∨ InR njA 4 a
      · have hd : ∀ (_ : &op_names ≤ a.toNat) (_ : a.toNat < &__libc_stack_top), False := fun h1 h2 => by
          obtain ⟨b, hb⟩ := I.W.some_of_data h1 h2; rw [h] at hb; cases hb
        rcases hS with ((h1 | h1 | h1) | h1 | h1) | h1
        · unfold InR at h1; exact (hd (by bv_omega) (by bv_omega)).elim
        · unfold InR endAddr at h1; exact (hd (by bv_omega) (by bv_omega)).elim
        · exact .inr h1
        · unfold InR at h1; exact (hd (by bv_omega) (by bv_omega)).elim
        · unfold InR at h1; exact (hd (by bv_omega) (by bv_omega)).elim
        · unfold InR at h1; exact (hd (by bv_omega) (by bv_omega)).elim
      · rw [I.F a cl hm hS] at h; cases h
  · have := I.sh (a.toNat - c1.toNat) (by omega)
    rwa [show c1 + BitVec.ofNat 64 (a.toNat - c1.toNat) = a by bv_omega] at this

/-- Bytes owned in `G` are as on entry. -/
theorem AjSt.keepG (I : AjSt x f μ os c e G D sv y g ν os1 c1 e1 G1) (hsp : SpOk D (x 2)) {a q : Addr}
    (h : G.own a = some q) : ν a = μ a := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  obtain ⟨⟨cl, hcl, -⟩, -, hce, hout, -⟩ := I.H0.own a q h
  rw [show stackTop.toNat = &__libc_stack_top from rfl] at hout
  rw [hcl]; refine I.F a cl hcl fun hS => ?_
  rcases hS with ((h1 | h1 | h1) | h1 | h1) | h1
  · unfold InR at h1; bv_omega
  · unfold InR endAddr at h1; bv_omega
  · exact hce h1
  · unfold InR at h1; bv_omega
  · unfold InR at h1; bv_omega
  · unfold InR at h1; bv_omega

theorem AjSt.keepG_load (I : AjSt x f μ os c e G D sv y g ν os1 c1 e1 G1) (hsp : SpOk D (x 2))
    {a q : Addr} {m : Nat} (ho : ∀ i < m, G.own (a + BitVec.ofNat 64 i) = some q) {v : BitVec (8 * m)}
    (h : μ.load a m = some v) : ν.load a m = some v := by
  rw [← h]; exact load_congr fun i hi => I.keepG hsp (ho i hi)

/-- The footprint of a step of the join: the frame below the saved registers, the
engine's and libc's globals, and the free space. -/
def AjFoot (sp : Addr) (D : Nat) (c1 e1 : Addr) (a : Addr) : Prop :=
  InR (sp - BitVec.ofNat 64 D) (D - 120) a ∨ InR &cur_line#64 0x2c a ∨ InR &errno#64 0x12ba0 a ∨
    InR endAddr 20 a ∨ (c1.toNat ≤ a.toNat ∧ a.toNat < e1.toNat)

/-- After a step that writes the frame below the saved registers, globals, the free
space, and bytes that were fresh on entry. -/
theorem AjSt.step (I : AjSt x f μ os c e G D sv y g ν os1 c1 e1 G1) (hsp : SpOk D (x 2)) (hD : 256 ≤ D)
    {y' g' : Nat → BitVec 64} {ν' : Mem} {os2 : OS} {c2 e2 : Addr} {G2 : Ghost} {S : Addr → Prop}
    (hc : Clobbers y y' callerSaved) (hfa : FKeep g g') (hF : Frame ν ν' S)
    (hS : ∀ a, S a → AjFoot (x 2) D c1 e1 a ∨ μ a = none ∨ (c.toNat ≤ a.toNat ∧ a.toNat < e.toNat))
    (hW : World ν' os2 c2 e2) (hH : HeapOk ν' c2 e2 G2) (hle : G1.le G2)
    (hsh : ∀ i < e2.toNat - c2.toNat, ν (c2 + BitVec.ofNat 64 i) = none ∨
      (c1.toNat ≤ (c2 + BitVec.ofNat 64 i).toNat ∧ (c2 + BitVec.ofNat 64 i).toNat < e1.toNat))
    (hfs : os2.fs = os1.fs) (hfds : os2.fds = os1.fds) :
    AjSt x f μ os c e G D sv y' g' ν' os2 c2 e2 G2 := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hce := I.W0.alloc.out; rw [show stackTop.toNat = &__libc_stack_top from rfl] at hce
  have hA1 := I.W.alloc; have hA1o := hA1.out; have hA1l := hA1.le
  rw [show stackTop.toNat = &__libc_stack_top from rfl] at hA1o
  -- what `S` can touch
  have hSf : ∀ a, S a → (InR (x 2 - BitVec.ofNat 64 D) (D - 120) a ∨ InR &cur_line#64 0x2c a ∨
      InR &errno#64 0x12ba0 a ∨ InR endAddr 20 a) ∨ μ a = none ∨
      (c.toNat ≤ a.toNat ∧ a.toNat < e.toNat) := fun a ha => by
    rcases hS a ha with (h | h | h | h | h) | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr (.inl h)))
    · exact .inl (.inr (.inr (.inr h)))
    · exact .inr (I.back hsp (.inr h))
    · exact .inr h
  have hd0 : ∀ a, &op_names ≤ a.toNat → a.toNat < &__libc_stack_top → μ a ≠ none := fun a h1 h2 h => by
    obtain ⟨b, hb⟩ := I.W0.some_of_data h1 h2; rw [h] at hb; cases hb
  have hnj : ∀ a, S a → ¬ InR njA 4 a := fun a ha hn => by
    unfold InR at hn
    rcases hSf a ha with (h | h | h | h) | h | h
    · unfold InR at h; bv_omega
    · unfold InR at h; bv_omega
    · unfold InR at h; bv_omega
    · unfold InR endAddr at h; bv_omega
    · exact hd0 a (by bv_omega) (by bv_omega) h
    · bv_omega
  have hslot : ∀ a, S a → ¬ InR (x 2 - 256#64 + 136#64) 120 a := fun a ha hn => by
    unfold InR at hn
    rcases hSf a ha with (h | h | h | h) | h | h
    · unfold InR at h; bv_omega
    · unfold InR at h; bv_omega
    · unfold InR at h; bv_omega
    · unfold InR endAddr at h; bv_omega
    · exact hd0 a (by bv_omega) (by bv_omega) h
    · bv_omega
  exact {
    hy := fun j hj => (hc j fun h => hj (List.mem_append_left _ h)).trans (I.hy j hj)
    y2 := (hc 2 (by decide)).trans I.y2
    hg := fun r hr => (hfa r hr).trans (I.hg r hr)
    sl := fun q hq => by
      have := I.svr q hq
      exact hF.load (I.sl q hq) fun i hi h => hslot _ h (by unfold InR; bv_omega)
    svr := I.svr
    W := hW
    H := hH
    H0 := I.H0
    W0 := I.W0
    le := I.le.trans hle
    F := fun a cl hcl hT => hF a cl (I.F a cl hcl hT) fun hs => hT (by
      rcases hSf a hs with (h | h | h | h) | h | h
      · left; left; left; unfold InR at *; bv_omega
      · left; right; left; exact h
      · left; right; right; exact h
      · left; left; right; left; exact h
      · rw [hcl] at h; cases h
      · left; left; right; right; exact h)
    P := fun a ha => by
      obtain ⟨cl, cl', h1, h2, h3⟩ := I.P a ha
      exact ⟨cl, cl', h1, hF a cl' h2 fun hs => hnj a hs ha, h3⟩
    sh := fun i hi => by
      have := hsh i hi
      exact I.back hsp this
    fs := hfs.trans I.fs
    fds := hfds.trans I.fds }

/-- After stores to the frame's scratch area and spill slots `[sp, sp+224)`. -/
theorem AjSt.stack (I : AjSt x f μ os c e G D sv y g ν os1 c1 e1 G1) (hsp : SpOk D (x 2)) (hD : 256 ≤ D)
    {ν' : Mem} {sv' : List (Nat × Nat)} (hF : Frame ν ν' (InR (x 2 - 256#64) 224)) (hK : KeepPerm ν ν')
    (hsl : Saved ν' (x 2 - 256#64) x sv') (hsvr : ∀ q ∈ sv', 136 ≤ q.2 ∧ q.2 + 8 ≤ 256)
    (hy : Clobbers x y (callerSaved ++ 2 :: sv'.map Prod.fst)) :
    AjSt x f μ os c e G D sv' y g ν' os1 c1 e1 G1 := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hce := I.W0.alloc.out; rw [show stackTop.toNat = &__libc_stack_top from rfl] at hce
  exact {
    hy := hy
    y2 := I.y2
    hg := I.hg
    sl := hsl
    svr := hsvr
    W := I.W.stack (d := 256) (hsp.mono hD) (hF.mono fun a h => by unfold InR at *; bv_omega) hK
    H := I.H.frame hF (fun a ha => by
      right; unfold InR at ha; rw [show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega)
      (fun a h1 h2 => .inr ⟨h1, h2⟩)
    H0 := I.H0
    W0 := I.W0
    le := I.le
    F := I.F.trans (hF.mono fun a h => .inl (.inl (.inl (by unfold InR at *; bv_omega))))
    P := fun a ha => by
      obtain ⟨cl, cl', h1, h2, h3⟩ := I.P a ha
      exact ⟨cl, cl', h1, hF a cl' h2 fun h => by unfold InR at h ha; bv_omega, h3⟩
    sh := I.sh
    fs := I.fs
    fds := I.fds }

/-- `sd sj, o(sp)`: spill a callee-saved register. -/
theorem AjSt.save (I : AjSt x f μ os c e G D sv y g ν os1 c1 e1 G1) (hsp : SpOk D (x 2)) (hD : 256 ≤ D)
    (j o : Nat) (hj : j ∉ callerSaved ++ 2 :: sv.map Prod.fst := by decide)
    (ho : 136 ≤ o ∧ o + 8 ≤ 224 := by decide)
    (hdis : ∀ q ∈ sv, q.2 + 8 ≤ o ∨ o + 8 ≤ q.2 := by decide) :
    AjSt x f μ os c e G D ((j, o) :: sv) y g (ν.store (y 2 + BitVec.ofNat 64 o) 8 (y j)) os1 c1 e1 G1 := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hrd : ν.readable (x 2 - 256#64 + BitVec.ofNat 64 o) 8 :=
    can_in I.W.data.2.1 (by unfold dataLo; bv_omega) (by unfold dataLo dataLen; bv_omega)
  rw [I.y2, I.reg hj]
  refine I.stack hsp hD (frame_store _ _ _ fun a h => ?_) (keepPerm_store _ _ _ _) (fun q hq => ?_)
    (fun q hq => ?_) (fun i hi => ?_)
  · have := inRange_InR (by bv_omega) h; unfold InR at *; bv_omega
  · rcases List.mem_cons.1 hq with rfl | hq
    · exact load_store_eq _ rfl hrd
    · have h1 := I.svr q hq; have h2 := hdis q hq
      rw [load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega)]; exact I.sl q hq
  · rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨ho.1, by omega⟩
    · exact I.svr q hq
  · by_cases h : i = j
    · subst h; simp at hi
    · exact I.hy i fun h' => hi (by
        simp only [List.mem_append, List.mem_cons, List.map_cons] at h' ⊢
        rcases h' with h' | h' | h'
        · exact .inl h'
        · exact .inr (.inl h')
        · exact .inr (.inr (.inr h')))

/-- Entering the join from `to_string`'s dispatcher. -/
theorem AjSt.of_ts {y g : Nat → BitVec 64} {ν : Mem} {os1 : OS} (I : TsSt x f μ os c e G D y g ν os1)
    (hW : World μ os c e) (hH : HeapOk μ c e G) (hsp : SpOk D (x 2)) :
    AjSt x f μ os c e G D svBase y g ν os1 c e G := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hce := hW.alloc.out; rw [show stackTop.toNat = &__libc_stack_top from rfl] at hce
  have hc := I.hy
  exact {
    hy := fun j hj => hc j fun h => hj (by
      simp only [svBase, callerSaved, List.mem_append, List.mem_cons, List.map_cons, List.map_nil,
        List.not_mem_nil, or_false] at h ⊢; omega)
    y2 := I.y2
    hg := I.hg
    sl := fun q hq => by
      simp only [svBase, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact I.ra
      · exact I.s0
      · exact I.s1
      · exact I.s2
    svr := by decide
    W := I.W
    H := I.H
    H0 := hH
    W0 := hW
    le := Ghost.le.refl G
    F := I.F.mono fun a h => .inl h
    P := fun a ha => by
      obtain ⟨cl, hcl⟩ := hW.some_of_data (a := a) (by unfold InR at ha; bv_omega) (by unfold InR at ha; bv_omega)
      refine ⟨cl, cl, hcl, I.F a cl hcl fun h => ?_, rfl⟩
      rcases h with (h | h | h) | h | h <;> unfold InR at * <;> (try unfold endAddr at h) <;> bv_omega
    sh := fun i hi => .inr (by bv_omega)
    fs := I.fs
    fds := I.fds }

theorem bytes_of_load {μ : Mem} : ∀ {n : Nat} {a : Addr} {w : BitVec (8 * n)}, μ.load a n = some w →
    ∀ i < n, ∃ c, μ (a + BitVec.ofNat 64 i) = some c ∧ c.val = w.extractLsb' (8 * i) 8
  | 0, _, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, a, w, h, i, hi => by
    simp only [load] at h
    cases hc : μ a with
    | none => simp [hc] at h
    | some c =>
      cases hr : μ.load (a + 1) n with
      | none => simp only [hc, hr, Option.bind_eq_bind, Option.bind_some, Option.bind_none] at h; simp at h
      | some r =>
        simp only [hc, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        cases i with
        | zero =>
          refine ⟨c, by simpa using hc, ?_⟩
          apply BitVec.eq_of_getLsbD_eq; intro j hj
          simp [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hj]
        | succ i =>
          obtain ⟨c', hc', hv'⟩ := bytes_of_load hr i (by omega)
          refine ⟨c', ?_, ?_⟩
          · rw [show a + BitVec.ofNat 64 (i + 1) = a + 1 + BitVec.ofNat 64 i by bv_omega]
            exact hc'
          · rw [hv']; apply BitVec.eq_of_getLsbD_eq; intro j hj
            simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and,
              BitVec.getLsbD_cast, BitVec.getLsbD_append, show ¬ (8 * (i + 1) + j < 8) by omega,
              show 8 * (i + 1) + j - 8 = 8 * i + j by omega, show 8 * i + j < 8 * n by omega,
              show 8 * (i + 1) + j < 8 * (n + 1) by omega, decide_false, Bool.false_eq_true, if_false]

/-- Once `njoining` holds its entry value again, the frame excludes it. -/
theorem AjSt.frame_tfoot (I : AjSt x f μ os c e G D sv y g ν os1 c1 e1 G1) {v : BitVec 32}
    (hJ0 : μ.load njA 4 = some v) (hJ : ν.load njA 4 = some v) : Frame μ ν (TFoot (x 2) D c e) := by
  intro a cl hcl hT
  by_cases hn : InR njA 4 a
  · obtain ⟨cl0, cl', h1, h2, h3⟩ := I.P a hn
    have ha : a = njA + BitVec.ofNat 64 (a - njA).toNat := by unfold InR at hn; bv_omega
    have hi : (a - njA).toNat < 4 := by unfold InR at hn; bv_omega
    obtain ⟨c0, e0, v0⟩ := bytes_of_load hJ0 _ hi
    obtain ⟨c2, e2, v2⟩ := bytes_of_load hJ _ hi
    rw [← ha] at e0 e2
    rw [hcl] at h1 e0; cases h1; cases e0
    rw [h2] at e2; cases e2
    rw [h2]; congr 1
    obtain ⟨p1, b1⟩ := cl'; obtain ⟨p0, b0⟩ := cl
    simp only at h3 v0 v2; subst h3; rw [v0, v2]
  · exact I.F a cl hcl fun h => h.elim hT hn

/-- `to_string`'s epilogue at `&to_string+0x214`, returning the string `s0`. -/
theorem aj_ret (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (c1 e1 : Addr) (G1 : Ghost)
    (I : AjSt x f μ os c e G D svBase y g ν os1 c1 e1 G1) (v : BitVec 32)
    (hJ0 : μ.load njA 4 = some v) (hJ : ν.load njA 4 = some v)
    (hsp : SpOk D (x 2)) (hD : 256 ≤ D)
    (cs : List Byte) (hk : G1.ty (y 8) = some (.str cs)) (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x214#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := I.W.data
  unfold dataLo dataLen at hD'
  have hra := I.load (j := 1) (o := 248) (by decide)
  have hs0 := I.load (j := 8) (o := 240) (by decide)
  have hs1 := I.load (j := 9) (o := 232) (by decide)
  have hs2 := I.load (j := 18) (o := 224) (by decide)
  have hy2 := I.y2
  wps hD'; wp_step; wps hD'; wps hD'; wps hD'; wp_step; wp_step
  rw [hra, hs0, hs1, hs2]; simp only [Option.getD_some]
  refine k _ g ν os1 c1 e1 G1 cs ?_ I.hg I.W I.H I.le (by reg_simp; exact hk) (I.frame_tfoot hJ0 hJ)
    I.sh I.fs I.fds
  intro j hj
  simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  by_cases a2 : j = 2
  · subst a2; reg_simp; rw [hy2]; bv_omega
  by_cases a8 : j = 8
  · subst a8; reg_simp
  by_cases a9 : j = 9
  · subst a9; reg_simp
  by_cases a18 : j = 18
  · subst a18; reg_simp
  by_cases a1 : j = 1
  · subst a1; reg_simp
  simp [updX, a1, a2, a8, a9, a18, hj]
  exact I.hy j (by simp [callerSaved, svBase]; omega)

/-- A store to `njoining`. -/
theorem AjSt.njStore (I : AjSt x f μ os c e G D sv y g ν os1 c1 e1 G1) (hsp : SpOk D (x 2))
    (w : BitVec 32) : AjSt x f μ os c e G D sv y g (ν.store njA 4 w) os1 c1 e1 G1 := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hF : Frame ν (ν.store njA 4 w) (InR njA 4) :=
    frame_store _ _ _ fun a h => inRange_InR (by unfold njA; decide) h
  have hK := keepPerm_store ν njA 4 w
  exact {
    hy := I.hy, y2 := I.y2, hg := I.hg
    sl := fun q hq => by
      have := I.svr q hq
      exact hF.load (I.sl q hq) fun i hi h => by unfold InR njA at h; bv_omega
    svr := I.svr
    W := I.W.frame hF hK (fun a ha => by unfold EngineSafe; right; left; unfold InR njA at *; bv_omega) rfl
    H := I.H.frame hF (fun a ha => by
      right; unfold InR njA at ha; rw [show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega)
      (fun a h1 h2 => .inr ⟨h1, h2⟩)
    H0 := I.H0, W0 := I.W0, le := I.le
    F := I.F.trans (hF.mono fun a h => .inr h)
    P := fun a ha => by
      obtain ⟨cl, cl', h1, h2, h3⟩ := I.P a ha
      obtain ⟨cl'', h4, h5⟩ := hK a cl' h2
      exact ⟨cl, cl'', h1, h4, h5.trans h3⟩
    sh := I.sh, fs := I.fs, fds := I.fds }

theorem AjSt.njLoad (I : AjSt x f μ os c e G D sv y g ν os1 c1 e1 G1) (w : BitVec 32) :
    (ν.store njA 4 w).load njA 4 = some w := by
  refine load_store_eq _ rfl (can_in I.W.data.2.1 (by unfold dataLo njA; decide) (by unfold dataLo dataLen njA; decide))

/-- The join buffer `[b, b+cap)`: a `malloc` block owned, header included, by the
untyped ghost owner `1`. -/
structure Buf (G : Ghost) (ν : Mem) (b : Addr) (cap : Nat) : Prop where
  own : Owns G 1#64 (b - 16#64) (cap + 16)
  al : b.toNat % 16 = 0
  lo : 16 ≤ b.toNat
  hdr : ν.load (b - 16#64) 8 = some (BitVec.ofNat 64 cap)
  top : b.toNat + cap ≤ 2 ^ 38
  range : DataRange (b - 16#64) (cap + 16)
  out : b.toNat + cap ≤ &__ehdr_start ∨ &__libc_stack_top ≤ (b - 16#64).toNat

theorem Buf.byte {G : Ghost} {ν : Mem} {b c e : Addr} {cap : Nat} (B : Buf G ν b cap) (H : HeapOk ν c e G)
    {i : Nat} (hi : i < cap + 16) : HeapByte ν c e (b - 16#64 + BitVec.ofNat 64 i) :=
  H.own _ _ (B.own i hi)

theorem Buf.rw {G : Ghost} {ν : Mem} {b c e : Addr} {cap : Nat} (B : Buf G ν b cap) (H : HeapOk ν c e G) :
    RW ν (b - 16#64) (cap + 16) := by
  have hr := B.range.lt
  refine ⟨B.range, ⟨by omega, fun i hi => ?_⟩, ⟨by omega, fun i hi => ?_⟩⟩
  · obtain ⟨⟨cl, hcl, hr, -⟩, -⟩ := B.byte H hi; exact ⟨cl, hcl, hr⟩
  · obtain ⟨⟨cl, hcl, -, hw⟩, -⟩ := B.byte H hi; exact ⟨cl, hcl, hw⟩

theorem Buf.free {G : Ghost} {ν : Mem} {b c e : Addr} {cap : Nat} (B : Buf G ν b cap) (H : HeapOk ν c e G)
    {a : Addr} (ha : InR (b - 16#64) (cap + 16) a) : ¬ (c.toNat ≤ a.toNat ∧ a.toNat < e.toNat) := by
  have hr := B.range.lt
  unfold InR at ha
  have := (B.byte H (i := a.toNat - (b - 16#64).toNat) (by omega)).2.2.1
  rwa [show b - 16#64 + BitVec.ofNat 64 (a.toNat - (b - 16#64).toNat) = a by bv_omega] at this

theorem Buf.old {G : Ghost} {ν : Mem} {b c e : Addr} {cap : Nat} (B : Buf G ν b cap) (H : HeapOk ν c e G) :
    OldBlock ν c e b cap where
  al := B.al
  hdr := B.hdr
  rw := B.rw H
  lo := B.lo
  out := by rw [show stackTop.toNat = &__libc_stack_top from rfl]; exact B.out
  apart := fun a ha => B.free H ha

theorem Buf.mono {G G' : Ghost} {ν ν' : Mem} {b : Addr} {cap : Nat} {S : Addr → Prop} (B : Buf G ν b cap)
    (hle : G.le G') (hF : Frame ν ν' S) (hS : ∀ i < 8, ¬ S (b - 16#64 + BitVec.ofNat 64 i)) : Buf G' ν' b cap :=
  { B with own := B.own.mono hle, hdr := hF.load B.hdr hS }

/-- The registers saved once the buffer exists. -/
def svAbc : List (Nat × Nat) := [(27, 152), (21, 200), (20, 208), (26, 160)] ++ svBase

/-- `&to_string+0x5f4`: make the string from the buffer, restore `njoining`, and return. -/
theorem aj_abc (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 1648 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (c1 e1 : Addr) (G1 : Ghost)
    (I : AjSt x f μ os c e G D svAbc y g ν os1 c1 e1 G1) (nj : BitVec 32)
    (hJ0 : μ.load njA 4 = some nj) (h18 : BitVec.extractLsb' 0 32 (y 18) = nj)
    (cap : Nat) (B : Buf G1 ν (y 9) cap) (bs : List Byte) (hlen : bs.length = (y 20).toNat)
    (hcap : bs.length ≤ cap) (hbs : ν.loadList (y 9) bs.length = some bs)
    (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x5f4#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := I.W.data
  unfold dataLo dataLen at hD'
  have hy3 : y 3 = &vm_global_names+0x738#64 := by rw [I.reg]; exact hgp
  wp_step; wp_step
  wps hD'
  rw [show (1073867368#64 : Addr) + 18446744073709549732#64 = njA from rfl, h18]
  wp_step
  have I2 := ((I.upd (j := 11) (v := y 20) (by decide)).upd (j := 10) (v := y 9) (by decide)).upd
    (j := 1) (v := &to_string+0x604#64) (by decide) |>.njStore hsp nj
  have hrng := B.range; unfold DataRange at hrng
  have hlo := B.lo
  have hbuf : ∀ i < bs.length, InR (y 9 - 16#64) (cap + 16) (y 9 + BitVec.ofNat 64 i) :=
    fun i hi => by unfold InR; bv_omega
  have hy2 := I.y2
  have hbo := B.out
  have hFn : Frame ν (ν.store njA 4 nj) (InR njA 4) :=
    frame_store _ _ _ fun a h => inRange_InR (by unfold njA; decide) h
  have hbs2 : (ν.store njA 4 nj).loadList (y 9) bs.length = some bs :=
    hFn.loadList hbs fun i hi h => by have := hbuf i hi; unfold InR njA at *; bv_omega
  apply str_new_spec n _ g _ os1 c1 e1 G1 (by reg_simp; rw [I.reg]; exact hx0) (by reg_simp; exact hy3) I2.W I2.H
    (by unfold SpOk; reg_simp; rw [hy2, show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega) bs (by reg_simp; exact hlen)
    (by reg_simp; exact hbs2)
    (by reg_simp; unfold DataRange; bv_omega)
    (by reg_simp; exact (samePerm_store ν njA 4 nj).can (can_in (B.rw I.H).2.1 (by bv_omega) (by bv_omega)))
    (fun i hi h => by
      have hf := B.free I.H (hbuf i hi)
      revert h; reg_simp; rw [hy2]; intro h
      unfold AFoot InR endAddr at h; bv_omega)
  intro y' ν3 c3 e3 G3 hc hW3 hH3 hle3 hty3 hF3 hsh3
  simp only [BitVec.reduceNot]
  reg_simp at hF3
  rw [hy2] at hF3
  have I3 := I2.step hsp (by omega) hc (fun _ _ => rfl) hF3 (fun a ha => by
    unfold AFoot at ha; unfold AjFoot
    rcases ha with h | h | h
    · left; left; unfold InR at *; bv_omega
    · left; right; right; right; left; exact h
    · left; right; right; right; right; exact h) hW3 hH3 hle3 hsh3 rfl rfl
  have hJ3 : ν3.load njA 4 = some nj := hF3.load (I.njLoad nj) fun i hi h => by
    have hA := I.W.alloc.out; rw [show stackTop.toNat = &__libc_stack_top from rfl] at hA
    have hA' := I.W.alloc.le
    unfold AFoot InR njA endAddr at h; bv_omega
  rw [show updX (updX (updX y 11 (y 20)) 10 (y 9)) 1 (1073777356#64) 1 &&& 18446744073709551614#64
    = &to_string+0x604#64 by reg_simp; rfl]
  wp_step; wp_step; wp_step
  apply free_spec
  simp only [BitVec.reduceNot]
  pc_simp
  have hD3 := hW3.data
  unfold dataLo dataLen at hD3
  have hy2' := I3.y2
  wps hD3; wps hD3; wps hD3; wps hD3
  rw [I3.load (j := 20) (o := 208) (by decide), I3.load (j := 21) (o := 200) (by decide),
    I3.load (j := 26) (o := 160) (by decide), I3.load (j := 27) (o := 152) (by decide)]
  simp only [Option.getD_some]
  wp_step
  have I4 := (((((((I3.upd (j := 8) (v := y' 10) (by decide)).upd (j := 10) (v := y' 9) (by decide)).upd
    (j := 1) (v := 1073777368#64) (by decide)).reset (j := 20) rfl).reset (j := 21) rfl).reset
    (j := 26) rfl).reset (j := 27) rfl).drop (sv' := svBase) (by decide) (by
      intro j hj hj'
      simp only [svAbc, svBase, List.map, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hj hj'
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | (simp at hj'; done) | simp [updX])
  exact aj_ret n x f μ os c e G D _ g ν3 os1 c3 e3 G3 I4 nj hJ0 hJ3 hsp (by omega) bs
    (by reg_simp; exact hty3) k


/-- After `realloc` returned a fresh block, the heap is intact in the new memory and the
fresh block, header included, can be claimed for `q`. -/
theorem HeapOk.realloc {μ μ' : Mem} {sp c e c' e' p r : Addr} {m n : Nat} {G : Ghost}
    (h : HeapOk μ c e G) (hsp : ReallocSp sp) (hR : ReallocPost μ μ' sp c e c' e' p m n r)
    (hB : NewBlock μ μ' c e c' e' p m n r) (q : Addr) :
    HeapOk μ' c' e' (G.claim (r - 16#64) (n + 16) q) ∧ G.le (G.claim (r - 16#64) (n + 16) q) ∧
      Owns (G.claim (r - 16#64) (n + 16) q) q (r - 16#64) (n + 16) := by
  unfold ReallocSp at hsp
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
  have h' : HeapOk μ' c' e' G := by
    refine h.frame hR.frame (fun a ha => ?_) (fun a h1 h2 => ?_)
    · unfold reallocFoot InR endAddr at ha
      rw [show stackTop.toNat = &__libc_stack_top from rfl]
      rcases ha with ha | ha | ha
      · right; bv_omega
      · right; bv_omega
      · left; exact ha
    · have := hR.shrink (a.toNat - c'.toNat) (by omega)
      rwa [show c' + BitVec.ofNat 64 (a.toNat - c'.toNat) = a by bv_omega] at this
  have hrange := hB.rw.1; unfold DataRange at hrange
  refine h'.claim (by have := hB.rw.1.lt; exact Nat.le_of_lt this) (fun i hi => ?_) (fun i hi => ?_)
  · rcases hB.fresh i hi with h1 | h1
    · exact h.unowned_none h1
    · exact h.unowned_free h1.1 h1.2
  · refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨cl, hcl, hr⟩ := hB.rw.2.1.2 i hi
      obtain ⟨cl', hcl', hw⟩ := hB.rw.2.2.2 i hi
      rw [hcl] at hcl'; cases hcl'
      exact ⟨cl, hcl, hr, hw⟩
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

/-- The fresh block of a `realloc` is a join buffer once claimed. -/
theorem Buf.of_new {μ μ' : Mem} {c e c' e' p r : Addr} {m n : Nat} {G : Ghost}
    (hB : NewBlock μ μ' c e c' e' p m n r) (ho : Owns G 1#64 (r - 16#64) (n + 16)) : Buf G μ' r n where
  own := ho
  al := hB.al
  lo := hB.lo
  hdr := hB.hdr
  top := hB.top
  range := hB.rw.1
  out := by have := hB.out; rwa [show stackTop.toNat = &__libc_stack_top from rfl] at this

/-- After a `malloc` call from inside the frame that returned the block `p`, claimed for `r`. -/
theorem AjSt.malloc (I : AjSt x f μ os c e G D sv y g ν os1 c1 e1 G1) (hsp : SpOk D (x 2)) (hD : 304 ≤ D)
    {y' : Nat → BitVec 64} {ν' : Mem} {c2 e2 p : Addr} {m : Nat}
    (hc : Clobbers y y' callerSaved) (hM : MallocPost ν ν' (y 2) c1 e1 c2 e2 m p) (hp : p ≠ 0) (r : Addr) :
    AjSt x f μ os c e G D sv y' g ν' os1 c2 e2 (G1.claim (p - 16#64) (m + 16) r) ∧
      Owns (G1.claim (p - 16#64) (m + 16) r) r (p - 16#64) (m + 16) ∧ Block ν ν' c1 e1 c2 e2 p m ∧
      (∀ a, InR (p - 16#64) (m + 16) a → μ a = none ∨ (c.toNat ≤ a.toNat ∧ a.toNat < e.toNat)) := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hy2 := I.y2
  have hs48 : SpOk 48 (y 2) := by
    unfold SpOk; rw [hy2, show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  have hA : APost ν ν' (y 2) 48 c1 e1 c2 e2 m p :=
    APost.of_malloc hs48 (Nat.le_refl _) (by bv_omega) (Frame.refl _ _) (fun _ h => h) I.W.alloc hM hp
  obtain ⟨hH, hle, ho⟩ := I.H.alloc hs48 hA r
  have hW := I.W.malloc (by unfold MallocSp; unfold SpOk at hs48; omega) hM
  refine ⟨I.step hsp (by omega) hc (fun _ _ => rfl) hA.frame (fun a ha => ?_) hW hH hle hA.shrink rfl rfl,
    ho, hA.block, fun a ha => I.back hsp (hA.block.fresh' ha)⟩
  unfold AFoot at ha; unfold AjFoot
  rcases ha with h | h | h
  · left; left; unfold InR at *; rw [hy2] at h; bv_omega
  · left; right; right; right; left; exact h
  · left; right; right; right; right; exact h

/-- After a `realloc` call from inside the frame that returned the fresh block `r`, claimed for `q`. -/
theorem AjSt.realloc (I : AjSt x f μ os c e G D sv y g ν os1 c1 e1 G1) (hsp : SpOk D (x 2)) (hD : 336 ≤ D)
    {y' : Nat → BitVec 64} {ν' : Mem} {c2 e2 p r : Addr} {m n : Nat}
    (hc : Clobbers y y' callerSaved) (hR : ReallocPost ν ν' (y 2) c1 e1 c2 e2 p m n r)
    (hB : NewBlock ν ν' c1 e1 c2 e2 p m n r) (q : Addr) :
    AjSt x f μ os c e G D sv y' g ν' os1 c2 e2 (G1.claim (r - 16#64) (n + 16) q) ∧
      Owns (G1.claim (r - 16#64) (n + 16) q) q (r - 16#64) (n + 16) ∧
      (∀ a, InR (r - 16#64) (n + 16) a → μ a = none ∨ (c.toNat ≤ a.toNat ∧ a.toNat < e.toNat)) := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hy2 := I.y2
  have hrs : ReallocSp (y 2) := by
    unfold ReallocSp; rw [hy2, show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  obtain ⟨hH, hle, ho⟩ := I.H.realloc hrs hR hB q
  have hW := I.W.realloc hrs hR
  refine ⟨I.step hsp (by omega) hc (fun _ _ => rfl) hR.frame (fun a ha => ?_) hW hH hle hR.shrink rfl rfl,
    ho, fun a ha => I.back hsp ?_⟩
  · unfold reallocFoot at ha; unfold AjFoot
    rcases ha with h | h | h
    · left; left; unfold InR at *; rw [hy2] at h; bv_omega
    · left; right; right; right; left; exact h
    · left; right; right; right; right; exact h
  · have := hB.fresh (a.toNat - (r - 16#64).toNat) (by unfold InR at ha; omega)
    rwa [show (r - 16 : Addr) + BitVec.ofNat 64 (a.toNat - (r - 16#64).toNat) = a by unfold InR at ha; bv_omega] at this

/-! ## The elements' strings -/

/-- A joined element: a string header and characters at `s`, owned by someone other than the
buffer's owner `1`. -/
structure Elem (G : Ghost) (ν : Mem) (s : Addr) (cs : List Byte) : Prop where
  own : ∃ q, q ≠ 1#64 ∧ Owns G q s (cs.length + 8)
  len : ν.load (s + 4#64) 4 = some (BitVec.ofNat 32 cs.length)
  chars : ν.loadList (s + 8#64) cs.length = some cs
  top : s.toNat + cs.length + 8 ≤ 2 ^ 38
  short : cs.length ≤ maxStrLen
  range : DataRange s (cs.length + 8)
  al : s.toNat % 16 = 0

theorem Elem.byte {G : Ghost} {ν : Mem} {s c e : Addr} {cs : List Byte} (E : Elem G ν s cs)
    (H : HeapOk ν c e G) {i : Nat} (hi : i < cs.length + 8) :
    HeapByte ν c e (s + BitVec.ofNat 64 i) ∧ G.own (s + BitVec.ofNat 64 i) ≠ some 1#64 := by
  obtain ⟨q, hq, ho⟩ := E.own
  refine ⟨H.own _ q (ho i hi), fun h => hq ?_⟩
  rw [ho i hi] at h; exact Option.some.inj h

/-- Elements survive steps that write only the free space, the image and stack, and bytes
owned by `1`. -/
theorem Elem.frame {G G' : Ghost} {ν ν' : Mem} {s c e : Addr} {cs : List Byte} {S : Addr → Prop}
    (E : Elem G ν s cs) (H : HeapOk ν c e G) (hF : Frame ν ν' S)
    (hS : ∀ a, S a → (c.toNat ≤ a.toNat ∧ a.toNat < e.toNat) ∨
      (&__ehdr_start ≤ a.toNat ∧ a.toNat < &__libc_stack_top) ∨ G.own a = some 1#64)
    (hle : G.le G') : Elem G' ν' s cs := by
  have ht := E.top
  have nS : ∀ i < cs.length + 8, ¬ S (s + BitVec.ofNat 64 i) := fun i hi hs => by
    obtain ⟨⟨-, -, hce, hout, -⟩, h1⟩ := E.byte H hi
    rw [show stackTop.toNat = &__libc_stack_top from rfl] at hout
    rcases hS _ hs with h | h | h
    · exact hce h
    · omega
    · exact h1 h
  refine ⟨?_, hF.load E.len fun i hi => ?_, hF.loadList E.chars fun i hi => ?_, ht, E.short, E.range, E.al⟩
  · obtain ⟨q, hq, ho⟩ := E.own; exact ⟨q, hq, ho.mono hle⟩
  · rw [show s + 4#64 + BitVec.ofNat 64 i = s + BitVec.ofNat 64 (4 + i) by bv_omega]
    exact nS _ (by omega)
  · rw [show s + 8#64 + BitVec.ofNat 64 i = s + BitVec.ofNat 64 (8 + i) by bv_omega]
    exact nS _ (by omega)

/-- A string object is an element. -/
theorem Elem.of_str {G : Ghost} {ν : Mem} {s c e : Addr} {cs : List Byte} (H : HeapOk ν c e G)
    (h : G.ty s = some (.str cs)) : Elem G ν s cs := by
  have S : StrAt ν G s cs := H.obj s _ h
  have hr := S.range.lt
  have hb := (H.own _ s (S.own (cs.length + 8) (by omega))).2.2.2.2
  have hrg := S.range; unfold DataRange at hrg
  refine ⟨⟨s, fun h => ?_, fun i hi => S.own i (by omega)⟩, S.hlen, S.chars, ?_, S.len, ?_, S.al⟩
  · have := S.al; rw [h] at this; simp at this
  · bv_omega
  · unfold DataRange; omega

/-- Writes into the join buffer. -/
theorem AjSt.bufWrite (I : AjSt x f μ os c e G D sv y g ν os1 c1 e1 G1) (hsp : SpOk D (x 2)) (hD : 256 ≤ D)
    {b : Addr} {cap : Nat} (B : Buf G1 ν b cap)
    (hfr : ∀ a, InR (b - 16#64) (cap + 16) a → μ a = none ∨ (c.toNat ≤ a.toNat ∧ a.toNat < e.toNat))
    {ν' : Mem} {S : Addr → Prop} (hF : Frame ν ν' S) (hK : KeepPerm ν ν') (hS : ∀ a, S a → InR b cap a) :
    AjSt x f μ os c e G D sv y g ν' os1 c1 e1 G1 ∧ Buf G1 ν' b cap := by
  have hr := B.range.lt; have hlo := B.lo; have hout := B.out
  have hidx : ∀ a, InR b cap a → InR (b - 16#64) (cap + 16) a := fun a ha => by unfold InR at *; bv_omega
  have hown : ∀ a, InR b cap a → G1.own a = some 1#64 := fun a ha => by
    have := B.own (a.toNat - (b - 16#64).toNat) (by unfold InR at ha; bv_omega)
    rwa [show b - 16#64 + BitVec.ofNat 64 (a.toNat - (b - 16#64).toNat) = a by unfold InR at ha; bv_omega] at this
  have hH := I.H.write hF hK (fun a ha => .inl (hown a (hS a ha))) (I.H.ty_unal (by decide))
  have hW := I.W.frame hF hK (fun a ha => by
    have h1 := hS a ha
    have h2 := B.free I.H (hidx a h1)
    unfold EngineSafe; right; right; right; right
    rw [show stackTop.toNat = &__libc_stack_top from rfl]
    refine ⟨?_, h2⟩
    unfold InR at h1; bv_omega) rfl
  refine ⟨I.step hsp hD (fun _ _ => rfl) (fun _ _ => rfl) hF (fun a ha => .inr (hfr a (hidx a (hS a ha))))
    hW hH (Ghost.le.refl _) (fun i hi => .inr (by bv_omega)) rfl rfl,
    B.mono (Ghost.le.refl _) hF fun i hi h => ?_⟩
  have := hS _ h; unfold InR at this; bv_omega

theorem Owns.rw {G : Ghost} {ν : Mem} {c e q a : Addr} {m : Nat} (H : HeapOk ν c e G)
    (ho : Owns G q a m) (hr : DataRange a m) : RW ν a m := by
  have hl := hr.lt
  refine ⟨hr, ⟨by omega, fun i hi => ?_⟩, ⟨by omega, fun i hi => ?_⟩⟩
  · obtain ⟨⟨cl, hcl, hr, -⟩, -⟩ := H.own _ _ (ho i hi); exact ⟨cl, hcl, hr⟩
  · obtain ⟨⟨cl, hcl, -, hw⟩, -⟩ := H.own _ _ (ho i hi); exact ⟨cl, hcl, hw⟩

theorem Elem.rw {G : Ghost} {ν : Mem} {s c e : Addr} {cs : List Byte} (E : Elem G ν s cs)
    (H : HeapOk ν c e G) : RW ν s (cs.length + 8) := by
  obtain ⟨q, -, ho⟩ := E.own; exact Owns.rw H ho E.range

theorem Elem.readable {G : Ghost} {ν : Mem} {s c e : Addr} {cs : List Byte} (E : Elem G ν s cs)
    (H : HeapOk ν c e G) : ν.readable (s + 8#64) cs.length := by
  have ht := E.top
  refine ⟨by bv_omega, fun i hi => ?_⟩
  obtain ⟨⟨⟨cl, hcl, hr, -⟩, -⟩, -⟩ := E.byte H (i := 8 + i) (by omega)
  refine ⟨cl, ?_, hr⟩
  rwa [show s + 8#64 + BitVec.ofNat 64 i = s + BitVec.ofNat 64 (8 + i) by bv_omega]

theorem sext_ofNat32 (L : Nat) (h : L < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 L) = BitVec.ofNat 64 L := by
  apply BitVec.eq_of_toNat_eq
  rw [sext32_nonneg _ (by
    simp only [BitVec.slt, BitVec.toInt, BitVec.toNat_ofNat]; split <;> simp_all <;> omega)]
  simp; omega

/-! ## The join loop -/

/-- The registers saved in the join loop. -/
def svLoop : List (Nat × Nat) := [(22, 192), (19, 216), (25, 168), (24, 176), (23, 184)] ++ svAbc

/-- The state at the head of the join loop `&to_string+0x524`, joining element `i` of the array
`s0` (with `len` elements in `d`) into the buffer `s1` of capacity `s11`, filled to `s4`. -/
structure LpSt (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (nj len capA : Nat) (d : Addr) (i capB pos : Nat)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (c1 e1 : Addr) (G1 : Ghost) : Prop where
  I : AjSt x f μ os c e G D svLoop y g ν os1 c1 e1 G1
  hJ0 : μ.load njA 4 = some (BitVec.ofNat 32 nj)
  hJ : ν.load njA 4 = some (BitVec.ofNat 32 (nj + 1))
  njlt : nj < 1000
  arr : ArrAt μ G (y 8) len capA d
  hi : y 21 = BitVec.ofNat 64 i
  ilt : i < len
  B : Buf G1 ν (y 9) capB
  fresh : ∀ a, InR (y 9 - 16#64) (capB + 16) a → μ a = none ∨ (c.toNat ≤ a.toNat ∧ a.toNat < e.toNat)
  hcap : y 27 = BitVec.ofNat 64 capB
  cpos : 0 < capB
  clt : capB < 2 ^ 31
  hpos : y 20 = BitVec.ofNat 64 pos
  ple : pos ≤ capB
  plt : pos ≤ 0x3fffffe7
  h23 : y 23 = 0x5fffffffffffe#64
  h24 : y 24 = 0x3fffffe7#64
  h25 : y 25 = 1#64

/-- `&to_string+0x5d8`: after the loop, restore the loop's registers and `njoining`'s old value. -/
theorem aj_aa0 (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 1648 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (c1 e1 : Addr) (G1 : Ghost)
    (I : AjSt x f μ os c e G D svLoop y g ν os1 c1 e1 G1) (nj : Nat) (njlt : nj < 1000)
    (hJ0 : μ.load njA 4 = some (BitVec.ofNat 32 nj)) (hJ : ν.load njA 4 = some (BitVec.ofNat 32 (nj + 1)))
    (capB pos : Nat) (B : Buf G1 ν (y 9) capB) (hpos : y 20 = BitVec.ofNat 64 pos) (ple : pos ≤ capB)
    (plt : pos ≤ 0x3fffffe7) (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x5d8#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := I.W.data
  unfold dataLo dataLen at hD'
  have hy3 : y 3 = &vm_global_names+0x738#64 := by rw [I.reg]; exact hgp
  have hy2' := I.y2
  wps hD'
  rw [show (1073867368#64 : Addr) + 18446744073709549732#64 = njA from rfl, hJ]
  simp only [Option.getD_some]
  wps hD'; wps hD'; wps hD'; wps hD'; wps hD'
  rw [I.load (j := 19) (o := 216) (by decide), I.load (j := 22) (o := 192) (by decide),
    I.load (j := 23) (o := 184) (by decide), I.load (j := 24) (o := 176) (by decide),
    I.load (j := 25) (o := 168) (by decide)]
  simp only [Option.getD_some]
  wp_step
  have h18 : BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.ofNat 32 (nj + 1)) + 18446744073709551615#64))) = BitVec.ofNat 32 nj := by
    have e : BitVec.ofNat 32 nj = BitVec.ofNat 32 (nj + 1) - 1 := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [e]; generalize BitVec.ofNat 32 (nj + 1) = v; bv_decide
  have I' := ((((((I.upd (j := 18) (v := BitVec.signExtend 64 (BitVec.ofNat 32 (nj + 1))) (by decide)).reset
    (j := 19) rfl).reset (j := 22) rfl).reset (j := 23) rfl).reset (j := 24) rfl).reset (j := 25) rfl).upd
    (j := 18) (v := BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.ofNat 32 (nj + 1)) + 18446744073709551615#64))) (by decide)
    |>.drop (sv' := svAbc) (by decide) (by
      intro j hj hj'
      simp only [svLoop, svAbc, svBase, List.map, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hj hj'
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | (simp at hj'; done) | simp [updX])
  have hrw := B.rw I.H
  have hrng := B.range; unfold DataRange at hrng
  have hlo := B.lo
  obtain ⟨bs, hbl, hbs⟩ := loadList_of_readable (can_in hrw.2.1 (b := y 9) (m := pos) (by bv_omega) (by bv_omega))
  refine aj_abc n x f μ os c e G D hx0 hgp hsp hD _ g ν os1 c1 e1 G1 I' _ hJ0 (by reg_simp; exact h18) capB
    (by reg_simp; exact B) bs (by reg_simp; rw [hbl, hpos]; simp; omega) (by omega) (by reg_simp; rwa [hbl]) k

theorem AjSt.clob (I : AjSt x f μ os c e G D sv y g ν os1 c1 e1 G1) {y' : Nat → BitVec 64}
    (hc : Clobbers y y' callerSaved) : AjSt x f μ os c e G D sv y' g ν os1 c1 e1 G1 :=
  { I with
    hy := fun j hj => (hc j fun h => hj (List.mem_append_left _ h)).trans (I.hy j hj)
    y2 := (hc 2 (by decide)).trans I.y2 }

theorem sext_lo (b : BitVec 64) (h : b < 2147483648#64) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 b) = b := by bv_decide

theorem ArrAt.len_load {μ ν : Mem} {G : Ghost} {p : Addr} {len cap : Nat} {d : Addr}
    (A : ArrAt μ G p len cap d) (I : AjSt x f μ os c e G D sv y g ν os1 c1 e1 G1) (hsp : SpOk D (x 2)) :
    ν.load (p + 4#64) 4 = some (BitVec.ofNat 32 len) := by
  have hr := A.range.lt
  refine I.keepG_load hsp (q := p) (fun i hi => ?_) A.hlen
  rw [show p + 4#64 + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (4 + i) by bv_omega]
  exact A.own _ (by omega)

set_option maxHeartbeats 1000000 in
/-- `&to_string+0x5b4`: copy the element's characters to the buffer at `s4`, then loop or finish. -/
theorem aj_a7c (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2))
    (nj len capA : Nat) (d : Addr) (hD : 1616 + 256 * (1000 - nj) ≤ D) (i : Nat)
    (k : TsK n x f μ os c e G D)
    (NEXT : ∀ y g ν os1 c1 e1 G1 capB pos,
      LpSt x f μ os c e G D nj len capA d (i + 1) capB pos y g ν os1 c1 e1 G1 → Wp n ⟨&to_string+0x524#64, y, g, ν, os1⟩)
    (capB pos : Nat) (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (c1 e1 : Addr) (G1 : Ghost)
    (L : LpSt x f μ os c e G D nj len capA d i capB pos y g ν os1 c1 e1 G1)
    (s : Addr) (cs : List Byte) (h18 : y 18 = s) (E : Elem G1 ν s cs) (h12 : y 12 = BitVec.ofNat 64 cs.length)
    (hfit : pos + cs.length + 1 ≤ capB) (hlim : pos + cs.length ≤ 0x3fffffe7) :
    Wp n ⟨&to_string+0x5b4#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have I := L.I
  have B := L.B
  have hrng := B.range; unfold DataRange at hrng
  have hlo := B.lo
  have hEt := E.top; have hEs := E.short; unfold maxStrLen at hEs
  have hpos := L.hpos; have hi := L.hi; have hilt := L.ilt; have hcl := L.clt
  have hal := L.arr.cap_lt; have hle := L.arr.le
  wp_step; wp_step; wp_step
  -- memcpy(s1 + s4, s2 + 8, a2)
  have hwr : ∀ a, (a - (y 9 + y 20)).toNat < cs.length → InR (y 9) capB a := fun a ha => by
    rw [hpos] at ha; unfold InR; bv_omega
  refine memcpy_spec n _ g ν os1 (by reg_simp; rw [I.reg]; exact hx0) cs (by reg_simp; rw [h12]; simp; omega)
    (by reg_simp; rw [h18]; exact E.chars) (by reg_simp; rw [h18]; have := E.range; unfold DataRange at *; bv_omega)
    (by reg_simp; rw [h18]; exact E.readable I.H)
    (by reg_simp; exact (B.rw I.H).sub (by rw [hpos]; bv_omega) (by rw [hpos]; bv_omega)) ?_ ?_
  · reg_simp; rw [h18]
    have hd := (B.rw I.H).sub (b := y 9 + y 20) (m := cs.length) (by rw [hpos]; bv_omega) (by rw [hpos]; bv_omega)
    have hs := E.range
    refine disjoint_of_ne hd.1 (by unfold DataRange at *; bv_omega) fun i hi j hj heq => ?_
    have h1 := (E.byte I.H (i := 8 + j) (by omega)).2
    have h2 := B.own ((y 20).toNat + 16 + i) (by rw [hpos]; simp; omega)
    have e : y 9 - 16#64 + BitVec.ofNat 64 ((y 20).toNat + 16 + i) = s + BitVec.ofNat 64 (8 + j) := by
      rw [hpos] at heq ⊢; bv_omega
    rw [e] at h2; exact h1 h2
  intro y' hc
  simp only [BitVec.reduceNot]; pc_simp
  have hwr' : ∀ a, (a - (y 9 + y 20)).toNat < cs.length → InR (y 9) capB a := hwr
  have hF2 := frame_storeList (μ := ν) (S := fun a => (a - (y 9 + y 20)).toNat < cs.length) (y 9 + y 20) cs
    (fun a h => h)
  obtain ⟨I2, B2⟩ := I.bufWrite hsp (by omega) B L.fresh hF2 (keepPerm_storeList _ _ _) hwr'
  have E2 := E.frame I.H hF2 (fun a ha => by
    right; right
    have := hwr' a ha; unfold InR at this
    have h2 := B.own (a.toNat - (y 9 - 16#64).toNat) (by bv_omega)
    rwa [show y 9 - 16#64 + BitVec.ofNat 64 (a.toNat - (y 9 - 16#64).toNat) = a by bv_omega] at h2)
    (Ghost.le.refl _)
  have I3 := ((((I2.upd (j := 10) (v := y 9 + y 20) (by decide)).upd (j := 11) (v := y 18 + 8#64) (by decide)).upd
    (j := 1) (v := &to_string+0x5c0#64) (by decide))).clob (y' := y') (fun j hj => hc j fun h => hj (by
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega))
  have hEr := E2.rw I2.H
  have hAr := Owns.rw I2.H (L.arr.own.mono I2.le) L.arr.range
  have hD2 := I2.W.data
  unfold dataLo dataLen at hD2
  have e18 : y' 18 = s := by rw [hc 18 (by decide)]; reg_simp; exact h18
  have e8 : y' 8 = y 8 := by rw [hc 8 (by decide)]; reg_simp
  have e20 : y' 20 = y 20 := by rw [hc 20 (by decide)]; reg_simp
  have e21 : y' 21 = y 21 := by rw [hc 21 (by decide)]; reg_simp
  have hLl := L.arr.len_load I2 hsp
  have hal8 := L.arr.range; unfold DataRange at hal8
  have hEg := E2.range; unfold DataRange at hEg
  have hEa := E2.al; have hAa := L.arr.al
  wp_step
  all_goals try (rw [e18]; rw_pre1 hEr)
  rw [e18, E2.len]
  simp only [Option.getD_some]
  wp_step
  all_goals try (rw [e8]; rw_pre1 hAr)
  rw [e8, hLl]
  simp only [Option.getD_some]
  wp_step; wp_step; wp_step
  have hcs : BitVec.setWidth 64 (BitVec.ofNat 32 cs.length) = BitVec.ofNat 64 cs.length := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hi1 : y' 21 + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [e21, hi]; bv_omega
  rw [hcs, hi1, sext_ofNat32 len (by omega), sext_lo _ (by bv_omega), e20, hpos]
  wp_step
  have hy : ∀ j, j ∉ 1 :: callerSaved → y' j = y j := fun j hj => by
    rw [hc j (fun h => hj (by simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega))]
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false] at hj
    simp only [updX]; repeat' split
    all_goals first | omega | rfl
  have I4 := ((((I3.upd (j := 12) (v := BitVec.ofNat 64 cs.length) (by decide)).upd (j := 13)
    (v := BitVec.ofNat 64 len) (by decide)).upd (j := 21) (v := BitVec.ofNat 64 (i + 1)) (by decide)).upd
    (j := 15) (v := BitVec.ofNat 64 (i + 1)) (by decide)).upd (j := 20)
    (v := BitVec.ofNat 64 pos + BitVec.ofNat 64 cs.length) (by decide)
  rw [← hpos] at I4 ⊢
  have hJ' : (ν.storeList (y 9 + y 20) cs).load njA 4 = some (BitVec.ofNat 32 (nj + 1)) :=
    hF2.load L.hJ fun j hj h => by
      have := hwr' _ h; have := B.out; unfold InR at *; bv_omega
  have hp' : BitVec.ofNat 64 pos + BitVec.ofNat 64 cs.length = BitVec.ofNat 64 (pos + cs.length) := by
    bv_omega
  have e9 := hy 9 (by decide)
  by_cases hlt : i + 1 < len
  · rw [if_pos (by bv_omega)]
    refine NEXT _ g _ os1 c1 e1 G1 capB (pos + cs.length)
      { I := I4, hJ0 := L.hJ0, hJ := hJ', njlt := L.njlt, ilt := hlt, cpos := L.cpos, clt := hcl,
        arr := by reg_simp; rw [hy 8 (by decide)]; exact L.arr
        hi := by reg_simp
        B := by reg_simp; rw [e9]; exact B2
        fresh := by reg_simp; rw [e9]; exact L.fresh
        hcap := by reg_simp; rw [hy 27 (by decide)]; exact L.hcap
        hpos := by reg_simp; rw [hpos]; exact hp'
        ple := by omega
        plt := by omega
        h23 := by reg_simp; rw [hy 23 (by decide)]; exact L.h23
        h24 := by reg_simp; rw [hy 24 (by decide)]; exact L.h24
        h25 := by reg_simp; rw [hy 25 (by decide)]; exact L.h25 }
  · rw [if_neg (by bv_omega)]
    have hnj := L.njlt
    exact aj_aa0 n x f μ os c e G D hx0 hgp hsp (by omega) _ g _ os1 c1 e1 G1 I4 nj L.njlt L.hJ0 hJ' capB
      (pos + cs.length) (by reg_simp; rw [e9]; exact B2) (by reg_simp; rw [hpos]; exact hp') (by omega) (by omega) k

set_option maxHeartbeats 1000000 in
/-- `&to_string+0x598`: store the separating comma (unless this is the first element). -/
theorem aj_a60 (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2))
    (nj len capA : Nat) (d : Addr) (hD : 1616 + 256 * (1000 - nj) ≤ D) (i : Nat)
    (k : TsK n x f μ os c e G D)
    (NEXT : ∀ y g ν os1 c1 e1 G1 capB pos,
      LpSt x f μ os c e G D nj len capA d (i + 1) capB pos y g ν os1 c1 e1 G1 → Wp n ⟨&to_string+0x524#64, y, g, ν, os1⟩)
    (capB pos : Nat) (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (c1 e1 : Addr) (G1 : Ghost)
    (L : LpSt x f μ os c e G D nj len capA d i capB pos y g ν os1 c1 e1 G1)
    (s : Addr) (cs : List Byte) (h18 : y 18 = s) (E : Elem G1 ν s cs) (h12 : y 12 = BitVec.ofNat 64 cs.length)
    (h22 : y 22 = BitVec.ofNat 64 (pos + 1))
    (hfit : pos + cs.length + 2 ≤ capB) (hlim : pos + 1 + cs.length ≤ 0x3fffffe7) :
    Wp n ⟨&to_string+0x598#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have I := L.I
  have B := L.B
  have hrng := B.range; unfold DataRange at hrng
  have hlo := B.lo; have hout := B.out
  have hEt := E.top; have hEs := E.short; unfold maxStrLen at hEs
  have hpos := L.hpos; have hi := L.hi; have hilt := L.ilt; have hcl := L.clt
  have hal := L.arr.cap_lt; have hle := L.arr.le
  have hy0 : y 0 = 0 := by rw [I.reg]; exact hx0
  wp_step
  rw [hi, sext_lo _ (by bv_omega)]
  wp_step
  by_cases h0 : i = 0
  · rw [if_pos (by subst h0; rfl)]
    exact aj_a7c n x f μ os c e G D hx0 hgp hsp nj len capA d hD i k NEXT capB pos _ g ν os1 c1 e1 G1
      { L with I := L.I.upd (j := 15) (v := BitVec.ofNat 64 i) (by decide) } s cs (by reg_simp; exact h18)
      E (by reg_simp; exact h12) (by omega) (by omega)
  rw [if_neg (by bv_omega)]
  have hrw := B.rw I.H
  wp_step; wp_step
  wps hrw
  have hwr : ∀ a, inRange (y 9 + y 20) 1 a = true → InR (y 9) capB a := fun a ha => by
    simp only [inRange, decide_eq_true_eq] at ha; rw [hpos] at ha; unfold InR; bv_omega
  have hF2 := frame_store (μ := ν) (S := fun a => inRange (y 9 + y 20) 1 a = true) (y 9 + y 20) 1
    (44#8 : BitVec (8 * 1)) (fun a h => h)
  obtain ⟨I2, B2⟩ := I.bufWrite hsp (by omega) B L.fresh hF2 (keepPerm_store _ _ _ _) hwr
  have E2 := E.frame I.H hF2 (fun a ha => by
    right; right
    have := hwr a ha; unfold InR at this
    have h2 := B.own (a.toNat - (y 9 - 16#64).toNat) (by bv_omega)
    rwa [show y 9 - 16#64 + BitVec.ofNat 64 (a.toNat - (y 9 - 16#64).toNat) = a by bv_omega] at h2)
    (Ghost.le.refl _)
  have hEr := E2.rw I2.H
  have hEg := E2.range; unfold DataRange at hEg
  have hEa := E2.al
  wp_step
  all_goals try (rw [h18]; rw_pre1 hEr)
  rw [h18, E2.len]
  simp only [Option.getD_some]
  wp_step
  have hJ' := hF2.load L.hJ fun j hj h => by
    have := hwr _ h; unfold InR at *; bv_omega
  have I3 := (((((I2.upd (j := 15) (v := BitVec.ofNat 64 i) (by decide)).upd (j := 20)
    (v := y 9 + y 20) (by decide)).upd (j := 15) (v := 44#64) (by decide)).upd (j := 12)
    (v := BitVec.setWidth 64 (BitVec.ofNat 32 cs.length)) (by decide)).upd (j := 20) (v := y 22) (by decide))
  have hcs : BitVec.setWidth 64 (BitVec.ofNat 32 cs.length) = BitVec.ofNat 64 cs.length := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  exact aj_a7c n x f μ os c e G D hx0 hgp hsp nj len capA d hD i k NEXT capB (pos + 1) _ g _ os1 c1 e1 G1
    { I := I3, hJ0 := L.hJ0, hJ := hJ', njlt := L.njlt, ilt := hilt, cpos := L.cpos, clt := hcl,
      arr := by reg_simp; exact L.arr
      hi := by reg_simp; exact hi
      B := by reg_simp; exact B2
      fresh := by reg_simp; exact L.fresh
      hcap := by reg_simp; exact L.hcap
      hpos := by reg_simp; exact h22
      ple := by omega
      plt := by omega
      h23 := by reg_simp; exact L.h23
      h24 := by reg_simp; exact L.h24
      h25 := by reg_simp; exact L.h25 }
    s cs (by reg_simp; exact h18) E2 (by reg_simp; exact hcs) (by omega) (by omega)

/-- `&to_string+0x710`: `realloc` failed; spill `fs0` and report out of memory. -/
theorem aj_bd8 (n : Nat) (y g : Nat → BitVec 64) (ν : Mem) (os : OS) (c e : Addr)
    (hx0 : y 0 = 0) (hgp : y 3 = gpAddr) (hW : World ν os c e) (hsp : SpOk 144 (y 2))
    (hup : (y 2).toNat + 256 ≤ &__libc_stack_top) :
    Wp n ⟨&to_string+0x710#64, y, g, ν, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hW.data
  unfold dataLo dataLen at hD'
  wps hD'
  mem_let ν1
  have hK1 : KeepPerm ν ν1 := by keep_perm
  have hF1 : Frame ν ν1 (InR (y 2) 256) := by stack_frame
  wp_step
  exact oom_part n _ g ν1 os c e (by reg_simp; exact hx0) (by reg_simp; exact hgp)
    (hW.frame hF1 hK1 (fun a ha => by
      unfold EngineSafe; right; right; right; left; unfold InR at *
      rw [show stackLo = &__libc_stack#64 from rfl]; bv_omega) rfl) (by reg_simp; exact hsp)

set_option maxHeartbeats 2000000 in
/-- `&to_string+0x588`: grow the buffer (doubling with `realloc`) until the element and a comma
fit, then store them. -/
theorem aj_a50 (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2))
    (nj len capA : Nat) (d : Addr) (hD : 1616 + 256 * (1000 - nj) ≤ D) (i : Nat)
    (k : TsK n x f μ os c e G D)
    (NEXT : ∀ y g ν os1 c1 e1 G1 capB pos,
      LpSt x f μ os c e G D nj len capA d (i + 1) capB pos y g ν os1 c1 e1 G1 → Wp n ⟨&to_string+0x524#64, y, g, ν, os1⟩)
    (t capB pos : Nat) (ht : 2 ^ 31 ≤ capB + t) (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (c1 e1 : Addr)
    (G1 : Ghost) (L : LpSt x f μ os c e G D nj len capA d i capB pos y g ν os1 c1 e1 G1)
    (s : Addr) (cs : List Byte) (h18 : y 18 = s) (E : Elem G1 ν s cs) (h12 : y 12 = BitVec.ofNat 64 cs.length)
    (h19 : y 19 = BitVec.ofNat 64 (pos + 2)) (h22 : y 22 = BitVec.ofNat 64 (pos + 1))
    (hlim : pos + 1 + cs.length ≤ 0x3fffffe7) :
    Wp n ⟨&to_string+0x588#64, y, g, ν, os1⟩ := by
  induction t generalizing capB y g ν os1 c1 e1 G1 with
  | zero => have := L.clt; omega
  | succ t IH =>
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have I := L.I
  have B := L.B
  have hrng := B.range; unfold DataRange at hrng
  have hlo := B.lo; have hout := B.out
  have hEt := E.top; have hEs := E.short; unfold maxStrLen at hEs
  have hpos := L.hpos; have hcl := L.clt; have hcp := L.cpos; have hcap := L.hcap
  have hy0 : y 0 = 0 := by rw [I.reg]; exact hx0
  wp_step; wp_step; wp_step
  have hz : (y 12 <<< 32#6) >>> 32#6 = BitVec.ofNat 64 cs.length := by
    have hl : BitVec.ofNat 64 cs.length < 0x100000000#64 := by bv_omega
    rw [h12]; generalize BitVec.ofNat 64 cs.length = v at *; bv_decide
  rw [hz, h19]
  wp_step
  by_cases hfit : pos + cs.length + 2 ≤ capB
  · rw [if_neg (by rw [hcap]; bv_omega)]
    have I' := ((L.I.upd (j := 12) (v := y 12 <<< 32#6) (by decide)).upd (j := 12)
      (v := BitVec.ofNat 64 cs.length) (by decide)).upd (j := 15)
      (v := BitVec.ofNat 64 cs.length + BitVec.ofNat 64 (pos + 2)) (by decide)
    exact aj_a60 n x f μ os c e G D hx0 hgp hsp nj len capA d hD i k NEXT capB pos _ g ν os1 c1 e1 G1
      { L with I := I' } s cs
      (by reg_simp; exact h18) E (by reg_simp) (by reg_simp; exact h22) hfit hlim
  rw [if_pos (by rw [hcap]; bv_omega)]
  wp_step; wp_step
  have h2c : y 27 <<< 1#6 = BitVec.ofNat 64 (2 * capB) := by
    have hl : y 27 < 0x80000000#64 := by rw [hcap]; bv_omega
    have e : BitVec.ofNat 64 (2 * capB) = y 27 + y 27 := by rw [hcap]; bv_omega
    rw [e]; generalize y 27 = v at *; bv_decide
  rw [h2c]
  wp_step
  rw [if_pos (by bv_omega)]
  wp_step; wp_step
  have hy2 := I.y2
  have hy3 : y 3 = gpAddr := by rw [I.reg]; exact hgp
  have hrs : ReallocSp (y 2) := by
    unfold ReallocSp; rw [hy2, show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  have I1 := ((((((I.upd (j := 12) (v := y 12 <<< 32#6) (by decide)).upd (j := 12)
    (v := BitVec.ofNat 64 cs.length) (by decide)).upd (j := 15)
    (v := BitVec.ofNat 64 cs.length + BitVec.ofNat 64 (pos + 2)) (by decide)).upd (j := 27)
    (v := BitVec.ofNat 64 (2 * capB)) (by decide)).upd (j := 11) (v := BitVec.ofNat 64 (2 * capB)) (by decide)).upd
    (j := 10) (v := y 9) (by decide)).upd (j := 1) (v := 1073777220#64) (by decide)
  have h9 : y 9 ≠ 0 := by intro h; rw [h] at hlo; simp at hlo
  refine realloc_spec n _ g ν os1 (by reg_simp; exact hy0) (by reg_simp; exact hy3) I.W.data I.W.text
    (by reg_simp; exact hrs) c1 e1 I.W.alloc capB (.inr ⟨by reg_simp; exact h9, by reg_simp; exact B.old I.H⟩) ?_
  intro y' ν' c' e' hc hR
  simp only [BitVec.reduceNot]; pc_simp
  reg_simp at hR
  have h2n : (BitVec.ofNat 64 (2 * capB)).toNat = 2 * capB := by simp; omega
  rw [h2n] at hR
  rcases hR.res with ⟨-, -, h3, -⟩ | h0 | hB
  · omega
  · have hy0' : y' 0 = 0 := by rw [hc 0 (by decide)]; reg_simp; exact hy0
    wp_step; wp_step
    rw [if_pos (by first | (reg_simp; done) | (reg_simp; rw [hy0']))]
    have hW' := I.W.realloc hrs hR
    exact aj_bd8 n _ g ν' os1 c' e' (by reg_simp; rw [hc 0 (by decide)]; reg_simp; exact hy0)
      (by reg_simp; rw [hc 3 (by decide)]; reg_simp; exact hy3) hW'
      (by reg_simp; rw [hc 2 (by decide)]; reg_simp; unfold SpOk; rw [hy2, show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega)
      (by reg_simp; rw [hc 2 (by decide)]; reg_simp; rw [hy2]; bv_omega)
  have hle1 := (I1.H.realloc hrs hR hB 1#64).2.1
  obtain ⟨I2, ho, hfr⟩ := I1.realloc hsp (by omega) hc hR hB 1#64
  have B2 := Buf.of_new hB ho
  have E2 := E.frame I1.H hR.frame (fun a ha => by
    unfold reallocFoot InR endAddr at ha
    rcases ha with h | h | h
    · right; left; bv_omega
    · right; left; bv_omega
    · left; exact h) hle1
  have hrlo := hB.lo
  have hy0' : y' 0 = 0 := by rw [hc 0 (by decide)]; reg_simp; exact hy0
  have e18 : y' 18 = s := by rw [hc 18 (by decide)]; reg_simp; exact h18
  have hEr := E2.rw I2.H
  have hEg := E2.range; unfold DataRange at hEg
  have hEa := E2.al
  wp_step; wp_step
  rw [if_neg (by intro h; rw [h] at hrlo; simp at hrlo)]
  wp_step
  all_goals try (rw [e18]; rw_pre1 hEr)
  rw [e18, E2.len]
  simp only [Option.getD_some]
  rw [sext_ofNat32 _ (by omega)]
  have hy : ∀ j, j ∉ 1 :: 27 :: callerSaved → y' j = y j := fun j hj => by
    rw [hc j (fun h => hj (by simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega))]
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false] at hj
    simp only [updX]; repeat' split
    all_goals first | omega | rfl
  have hA := I.W.alloc.out; rw [show stackTop.toNat = &__libc_stack_top from rfl] at hA
  have hA' := I.W.alloc.le
  have hJ' : ν'.load njA 4 = some (BitVec.ofNat 32 (nj + 1)) := hR.frame.load L.hJ fun j hj h => by
    unfold reallocFoot InR njA endAddr at h; bv_omega
  have I3 := (I2.upd (j := 9) (v := y' 10) (by decide)).upd (j := 12) (v := BitVec.ofNat 64 cs.length) (by decide)
  have h27 : y' 27 = BitVec.ofNat 64 (2 * capB) := by rw [hc 27 (by decide)]; reg_simp
  refine IH (2 * capB) (by omega) _ g ν' os1 c' e' _
    { I := I3, hJ0 := L.hJ0, hJ := hJ', njlt := L.njlt, ilt := L.ilt, cpos := by omega, clt := by omega,
      arr := by reg_simp; rw [hy 8 (by decide)]; exact L.arr
      hi := by reg_simp; rw [hy 21 (by decide)]; exact L.hi
      B := by reg_simp; exact B2
      fresh := by reg_simp; exact hfr
      hcap := by reg_simp; exact h27
      hpos := by reg_simp; rw [hy 20 (by decide)]; exact hpos
      ple := by have := L.ple; omega
      plt := L.plt
      h23 := by reg_simp; rw [hy 23 (by decide)]; exact L.h23
      h24 := by reg_simp; rw [hy 24 (by decide)]; exact L.h24
      h25 := by reg_simp; rw [hy 25 (by decide)]; exact L.h25 }
    (by reg_simp; exact e18) E2 (by reg_simp) (by reg_simp; rw [hy 19 (by decide)]; exact h19)
    (by reg_simp; rw [hy 22 (by decide)]; exact h22)

/-- `&to_string+0x784`: the joined string would be too long; spill `fs0` and throw. -/
theorem aj_c4c (n : Nat) (y g : Nat → BitVec 64) (ν : Mem) (os : OS) (c e : Addr)
    (hx0 : y 0 = 0) (hgp : y 3 = gpAddr) (hW : World ν os c e) (hsp : SpOk 1360 (y 2))
    (hup : (y 2).toNat + 256 ≤ &__libc_stack_top) :
    Wp n ⟨&to_string+0x784#64, y, g, ν, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hW.data
  unfold dataLo dataLen at hD'
  wp_step; wp_step
  wps hD'
  mem_let ν1
  have hK1 : KeepPerm ν ν1 := by keep_perm
  have hF1 : Frame ν ν1 (InR (y 2) 256) := by stack_frame
  wp_step
  obtain ⟨hd, h0, hp, hj⟩ := strLenMsg_ok
  exact js_error_lit n _ g ν1 os c e (by reg_simp; exact hx0) (by reg_simp; exact hgp)
    (hW.frame hF1 hK1 (fun a ha => by
      unfold EngineSafe; right; right; right; left; unfold InR at *
      rw [show stackLo = &__libc_stack#64 from rfl]; bv_omega) rfl) (by reg_simp; exact hsp)
    2820 strLenMsg hj hd h0 hp (by reg_simp; rfl)

/-- Writes to a block owned by the untyped `r`, fresh since entry. -/
theorem AjSt.ownWrite (I : AjSt x f μ os c e G D sv y g ν os1 c1 e1 G1) (hsp : SpOk D (x 2)) (hD : 256 ≤ D)
    {r : Addr} (hr : G1.ty r = none) {ν' : Mem} {S : Addr → Prop} (hF : Frame ν ν' S) (hK : KeepPerm ν ν')
    (hS : ∀ a, S a → G1.own a = some r)
    (hfr : ∀ a, S a → μ a = none ∨ (c.toNat ≤ a.toNat ∧ a.toNat < e.toNat)) :
    AjSt x f μ os c e G D sv y g ν' os1 c1 e1 G1 := by
  have hH := I.H.write hF hK (fun a ha => .inl (hS a ha)) hr
  have hW := I.W.frame hF hK (fun a ha => by
    obtain ⟨-, -, hce, hout, -⟩ := I.H.own a r (hS a ha)
    unfold EngineSafe; right; right; right; right; exact ⟨hout, hce⟩) rfl
  exact I.step hsp hD (fun _ _ => rfl) (fun _ _ => rfl) hF (fun a ha => .inr (hfr a ha)) hW hH
    (Ghost.le.refl _) (fun i hi => .inr (by bv_omega)) rfl rfl

theorem ArrAt.d_load {μ ν : Mem} {G : Ghost} {p : Addr} {len cap : Nat} {d : Addr}
    (A : ArrAt μ G p len cap d) (I : AjSt x f μ os c e G D sv y g ν os1 c1 e1 G1) (hsp : SpOk D (x 2)) :
    ν.load (p + 16#64) 8 = some d := by
  have hr := A.range.lt
  refine I.keepG_load hsp (q := p) (fun i hi => ?_) A.hd
  rw [show p + 16#64 + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (16 + i) by bv_omega]
  exact A.own _ (by omega)

theorem ArrAt.elem_load {μ ν : Mem} {G : Ghost} {p : Addr} {len cap : Nat} {d : Addr}
    (A : ArrAt μ G p len cap d) (I : AjSt x f μ os c e G D sv y g ν os1 c1 e1 G1) (hsp : SpOk D (x 2))
    {i : Nat} (hi : i < len) :
    ∃ v, ν.load (d + BitVec.ofNat 64 (8 * i)) 8 = some v ∧ ValOk G v := by
  have hr := A.drange.lt; have hl := A.le; have hdl := A.dlo
  obtain ⟨v, hv, hok⟩ := A.elems i hi
  refine ⟨v, I.keepG_load hsp (q := p) (fun j hj => ?_) hv, hok⟩
  rw [show d + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j = d - 16#64 + BitVec.ofNat 64 (16 + 8 * i + j) by
    bv_omega]
  exact A.down _ (by omega)

set_option maxHeartbeats 1000000 in
/-- `&to_string+0x550`: check the joined length, then grow the buffer. -/
theorem aj_a18 (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2))
    (nj len capA : Nat) (d : Addr) (hD : 1616 + 256 * (1000 - nj) ≤ D) (i : Nat)
    (k : TsK n x f μ os c e G D)
    (NEXT : ∀ y g ν os1 c1 e1 G1 capB pos,
      LpSt x f μ os c e G D nj len capA d (i + 1) capB pos y g ν os1 c1 e1 G1 → Wp n ⟨&to_string+0x524#64, y, g, ν, os1⟩)
    (capB pos : Nat) (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (c1 e1 : Addr)
    (G1 : Ghost) (L : LpSt x f μ os c e G D nj len capA d i capB pos y g ν os1 c1 e1 G1)
    (s : Addr) (cs : List Byte) (h18 : y 18 = s) (E : Elem G1 ν s cs) (h12 : y 12 = BitVec.ofNat 64 cs.length)
    (h15 : y 15 = BitVec.ofNat 64 cs.length) :
    Wp n ⟨&to_string+0x550#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have I := L.I
  have hEs := E.short; unfold maxStrLen at hEs
  have hpos := L.hpos; have hnj := L.njlt; have plt := L.plt
  have hy0 : y 0 = 0 := by rw [I.reg]; exact hx0
  have hy3 : y 3 = gpAddr := by rw [I.reg]; exact hgp
  have hy2 := I.y2
  wp_step; wp_step
  rw [hpos, h15]
  wp_step
  rw [L.h24]
  by_cases hlim : pos + 1 + cs.length ≤ 0x3fffffe7
  · rw [if_neg (by bv_omega)]
    wp_step; wp_step
    have I' := ((I.upd (j := 22) (v := BitVec.ofNat 64 pos + 1#64) (by decide)).upd (j := 15)
      (v := BitVec.ofNat 64 pos + 1#64 + BitVec.ofNat 64 cs.length) (by decide)).upd (j := 19)
      (v := y 20 + 2#64) (by decide)
    exact aj_a50 n x f μ os c e G D hx0 hgp hsp nj len capA d hD i k NEXT (2 ^ 31) capB pos
      (by omega) _ g ν os1 c1 e1 G1 { L with I := I' } s cs (by reg_simp; exact h18) E
      (by reg_simp; exact h12) (by reg_simp; rw [hpos]; bv_omega) (by reg_simp; bv_omega) hlim
  · rw [if_pos (by bv_omega)]
    exact aj_c4c n _ g ν os1 c1 e1 (by reg_simp; exact hy0) (by reg_simp; exact hy3) I.W
      (by reg_simp; unfold SpOk; rw [hy2, show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega)
      (by reg_simp; rw [hy2]; bv_omega)

theorem store_zero_keep {μ : Mem} {a b : Addr} {n : Nat} (h : ∃ c, μ b = some c ∧ c.val = 0) :
    ∃ c, (μ.store a n 0) b = some c ∧ c.val = 0 := by
  obtain ⟨c, hc, hv⟩ := h
  unfold Mem.store; split
  · exact ⟨_, by rw [hc]; rfl, by simp⟩
  · exact ⟨c, hc, hv⟩

set_option maxHeartbeats 2000000 in
/-- `&to_string+0x624`: a `null` or `undefined` element joins as the empty string `malloc(9)`. -/
theorem aj_aec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2))
    (nj len capA : Nat) (d : Addr) (hD : 1616 + 256 * (1000 - nj) ≤ D) (i : Nat)
    (k : TsK n x f μ os c e G D)
    (NEXT : ∀ y g ν os1 c1 e1 G1 capB pos,
      LpSt x f μ os c e G D nj len capA d (i + 1) capB pos y g ν os1 c1 e1 G1 → Wp n ⟨&to_string+0x524#64, y, g, ν, os1⟩)
    (capB pos : Nat) (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (c1 e1 : Addr)
    (G1 : Ghost) (L : LpSt x f μ os c e G D nj len capA d i capB pos y g ν os1 c1 e1 G1) :
    Wp n ⟨&to_string+0x624#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have I := L.I
  have hnj := L.njlt
  have hy0 : y 0 = 0 := by rw [I.reg]; exact hx0
  have hy3 : y 3 = gpAddr := by rw [I.reg]; exact hgp
  have hy2 := I.y2
  have hms : MallocSp (y 2) := by
    unfold MallocSp; rw [hy2, show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  wp_step; wp_step
  have I1 := (I.upd (j := 10) (v := 9#64) (by decide)).upd (j := 1) (v := &to_string+0x62c#64) (by decide)
  refine malloc_spec n _ g ν os1 (by reg_simp; exact hy0) (by reg_simp; exact hy3) I.W.data I.W.text
    (by reg_simp; exact hms) c1 e1 I.W.alloc ?_
  intro y' ν' c' e' hc hM
  simp only [BitVec.reduceNot]; pc_simp
  have hy0' : y' 0 = 0 := by rw [hc 0 (by decide)]; reg_simp; exact hy0
  rcases hM.block with h0 | hB
  · wp_step; wp_step
    rw [if_pos (by first | (reg_simp; done) | (reg_simp; rw [hy0']))]
    exact ts_c04 n _ g ν' os1 c' e' (by reg_simp; exact hy0')
      (by reg_simp; rw [hc 3 (by decide)]; reg_simp; exact hy3) (I.W.malloc (by reg_simp; exact hms) hM)
      (by reg_simp; rw [hc 2 (by decide)]; reg_simp; unfold SpOk; rw [hy2, show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega)
      (by reg_simp; rw [hc 2 (by decide)]; reg_simp; rw [hy2]; bv_omega)
  rw [show (updX (updX y 10 9#64) 1 (&to_string+0x62c#64) 10).toNat = 9 by simp [updX]] at hM hB
  have hp : y' 10 ≠ 0 := by have := hB.lo; bv_omega
  have hs48 : SpOk 48 (updX (updX y 10 9#64) 1 (&to_string+0x62c#64) 2) := by
    unfold SpOk; rw [show (updX (updX y 10 9#64) 1 (&to_string+0x62c#64) 2) = y 2 by simp [updX],
      hy2, show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  have hle2 := (I1.H.alloc hs48 (APost.of_malloc hs48 (Nat.le_refl _) (by reg_simp; rw [hy2]; bv_omega)
    (Frame.refl _ _) (fun _ h => h) I1.W.alloc hM hp) 2#64).2.1
  obtain ⟨I2, ho, hB2, hfr⟩ := I1.malloc hsp (by omega) hc hM hp (2#64)
  have hal := hB.al; have hrg := hB.range; unfold DataRange at hrg; have hlo := hB.lo; have htop := hB.top
  have ho9 : Owns (G1.claim (y' 10 - 16#64) (9 + 16) 2#64) 2#64 (y' 10) 9 := fun i hi => by
    have := ho (16 + i) (by omega)
    rwa [show y' 10 - 16#64 + BitVec.ofNat 64 (16 + i) = y' 10 + BitVec.ofNat 64 i by bv_omega] at this
  have hrw : RW ν' (y' 10) 9 := I2.H.rw ho9 (by unfold DataRange; bv_omega)
  wp_step; wp_step
  rw [if_neg (by first | exact hp | (rw [hy0']; exact hp) | (reg_simp; rw [hy0']; exact hp) | bv_omega)]
  wps hrw
  have hK1 := keepPerm_store ν' (y' 10) 8 0
  wps (hrw.keep hK1)
  have hK2 := keepPerm_store (ν'.store (y' 10) 8 0) (y' 10 + 8#64) 1 (0#8 : BitVec (8 * 1))
  wp_step; wp_step; wp_step
  have hown9 : ∀ a, InR (y' 10) 9 a → (G1.claim (y' 10 - 16#64) (9 + 16) 2#64).own a = some 2#64 := fun a ha => by
    have := ho9 (a.toNat - (y' 10).toNat) (by unfold InR at ha; omega)
    rwa [show y' 10 + BitVec.ofNat 64 (a.toNat - (y' 10).toNat) = a by unfold InR at ha; bv_omega] at this
  have hfr9 : ∀ a, InR (y' 10) 9 a → μ a = none ∨ (c.toNat ≤ a.toNat ∧ a.toNat < e.toNat) := fun a ha =>
    hfr a (by unfold InR at *; bv_omega)
  have hF1 := frame_store (μ := ν') (S := InR (y' 10) 9) (y' 10) 8 0 (fun a h => by
    simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega)
  have hF2 := frame_store (μ := ν'.store (y' 10) 8 0) (S := InR (y' 10) 9) (y' 10 + 8#64) 1 (0#8 : BitVec (8 * 1)) (fun a h => by
    simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega)
  have hty2 := I2.H.ty_unal (r := 2#64) (by decide)
  have I3 := I2.ownWrite hsp (by omega) hty2 hF1 hK1 hown9 hfr9
  have I4 := I3.ownWrite hsp (by omega) hty2 hF2 hK2 hown9 hfr9
  have hA := I.W.alloc.out; rw [show stackTop.toNat = &__libc_stack_top from rfl] at hA
  have hA' := I.W.alloc.le
  have hBo := hB.out; rw [show stackTop.toNat = &__libc_stack_top from rfl] at hBo
  have hJ1 : ν'.load njA 4 = some (BitVec.ofNat 32 (nj + 1)) := hM.frame.load L.hJ fun j hj h => by
    unfold mallocFoot InR njA endAddr at h; reg_simp at h; rw [hy2] at h; bv_omega
  have hJ' := hF2.load (hF1.load hJ1 fun j hj h => by unfold InR njA at h; bv_omega) fun j hj h => by
    unfold InR njA at h; bv_omega
  have e9 : y' 9 = y 9 := by rw [hc 9 (by decide)]; reg_simp
  have hy : ∀ j, j ∉ 1 :: callerSaved → y' j = y j := fun j hj => by
    rw [hc j (fun h => hj (by simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega))]
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false] at hj
    simp only [updX]; repeat' split
    all_goals first | omega | rfl
  have LB := L.B; have hBr := LB.range.lt; have hBo' := LB.out
  have hB9 : ∀ i < 8, ¬ InR (y' 10) 9 (y 9 - 16#64 + BitVec.ofNat 64 i) := fun i hi h => by
    have h1 := hown9 _ h
    have h2 := LB.own.mono hle2 i (by omega)
    rw [h1] at h2; simp at h2
  have B3 : Buf (G1.claim (y' 10 - 16#64) (9 + 16) 2#64) _ (y 9) capB :=
    ((LB.mono hle2 hM.frame fun i hi h => by
      have hf := LB.free I.H (a := y 9 - 16#64 + BitVec.ofNat 64 i) (by unfold InR; bv_omega)
      unfold mallocFoot InR endAddr at h; reg_simp at h; rw [hy2] at h
      rcases h with h | h | h
      · bv_omega
      · bv_omega
      · exact hf h).mono (Ghost.le.refl _) hF1 hB9).mono (Ghost.le.refl _) hF2 hB9
  have hz : ∀ j < 9, ∃ cl, ((ν'.store (y' 10) 8 0).store (y' 10 + 8#64) 1 (0#8 : BitVec (8 * 1)))
      (y' 10 + BitVec.ofNat 64 j) = some cl ∧ cl.val = 0 := fun j hj =>
    store_zero_keep (store_zero_keep ⟨_, hB2.zero j hj, rfl⟩)
  have E : Elem (G1.claim (y' 10 - 16#64) (9 + 16) 2#64) ((ν'.store (y' 10) 8 0).store (y' 10 + 8#64) 1 0#8)
      (y' 10) [] := by
    refine ⟨⟨2#64, by decide, fun j hj => ho9 j (by simp at hj; omega)⟩, ?_, rfl, ?_, ?_, ?_, hal⟩
    · refine load_of_bytes _ fun j hj => ?_
      obtain ⟨cl, h1, h2⟩ := hz (4 + j) (by omega)
      refine ⟨cl, ?_, ?_⟩
      · rw [show y' 10 + 4#64 + BitVec.ofNat 64 j = y' 10 + BitVec.ofNat 64 (4 + j) by bv_omega]; exact h1
      · rw [h2]; simp
    · simp; bv_omega
    · simp [maxStrLen]
    · unfold DataRange; simp; bv_omega
  have I5 := ((I4.upd (j := 18) (v := y' 10) (by decide)).upd (j := 15) (v := 0) (by decide)).upd
    (j := 12) (v := 0) (by decide)
  exact aj_a18 n x f μ os c e G D hx0 hgp hsp nj len capA d hD i k NEXT capB pos _ g _ os1 c' e' _
    { I := I5, hJ0 := L.hJ0, hJ := hJ', njlt := L.njlt, ilt := L.ilt, cpos := L.cpos, clt := L.clt,
      arr := by reg_simp; rw [hy 8 (by decide)]; exact L.arr
      hi := by reg_simp; rw [hy 21 (by decide)]; exact L.hi
      B := by reg_simp; rw [e9]; exact B3
      fresh := by reg_simp; rw [e9]; exact L.fresh
      hcap := by reg_simp; rw [hy 27 (by decide)]; exact L.hcap
      hpos := by reg_simp; rw [hy 20 (by decide)]; exact L.hpos
      ple := L.ple
      plt := L.plt
      h23 := by reg_simp; rw [hy 23 (by decide)]; exact L.h23
      h24 := by reg_simp; rw [hy 24 (by decide)]; exact L.h24
      h25 := by reg_simp; rw [hy 25 (by decide)]; exact L.h25 }
    (y' 10) [] (by reg_simp) E (by reg_simp; rfl) (by reg_simp; rfl)

/-- `to_string`'s specification for `njoining = nj`, used for the recursive call. -/
def TsSpec (n nj : Nat) : Prop :=
  ∀ (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat),
    x 0 = 0 → x 3 = gpAddr → SpOk D (x 2) → 1616 + 256 * (1000 - nj) ≤ D →
    World μ os c e → HeapOk μ c e G → ValOk G (x 10) →
    μ.load njA 4 = some (BitVec.ofNat 32 nj) → nj ≤ 1000 →
    TsK n x f μ os c e G D → Wp n ⟨toStringAddr, x, f, μ, os⟩

set_option maxHeartbeats 4000000 in
/-- `&to_string+0x524`: the loop head: load element `i`, join `""` for `null`/`undefined`, else
convert it with a recursive `to_string`. -/
theorem aj_9ec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2))
    (nj len capA : Nat) (d : Addr) (hD : 1616 + 256 * (1000 - nj) ≤ D) (i : Nat)
    (k : TsK n x f μ os c e G D) (REC : TsSpec n (nj + 1))
    (NEXT : ∀ y g ν os1 c1 e1 G1 capB pos,
      LpSt x f μ os c e G D nj len capA d (i + 1) capB pos y g ν os1 c1 e1 G1 → Wp n ⟨&to_string+0x524#64, y, g, ν, os1⟩)
    (capB pos : Nat) (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (c1 e1 : Addr)
    (G1 : Ghost) (L : LpSt x f μ os c e G D nj len capA d i capB pos y g ν os1 c1 e1 G1) :
    Wp n ⟨&to_string+0x524#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have I := L.I
  have hnj := L.njlt; have hil := L.ilt
  have hy0 : y 0 = 0 := by rw [I.reg]; exact hx0
  have hy3 : y 3 = gpAddr := by rw [I.reg]; exact hgp
  have hy2 := I.y2
  have A := L.arr
  have hAr := Owns.rw I.H (A.own.mono I.le) A.range
  have hal8 := A.range; unfold DataRange at hal8
  have hAa := A.al; have hAl := A.le; have hAc := A.cap_lt; have hdal := A.dal; have hdlo := A.dlo
  have hdr := A.drange; unfold DataRange at hdr
  have hDr := Owns.rw I.H (A.down.mono I.le) A.drange
  have hdl := A.d_load I hsp
  obtain ⟨v, hv, hvok⟩ := A.elem_load I hsp hil
  have h21 := L.hi
  wps hAr
  rw [hdl]; simp only [Option.getD_some]
  wp_step; wp_step
  have h8i : y 21 <<< 3#6 = BitVec.ofNat 64 (8 * i) := by
    have hl : y 21 < 0x10000000#64 := by rw [h21]; bv_omega
    have e : BitVec.ofNat 64 (8 * i) = y 21 + y 21 + y 21 + y 21 + y 21 + y 21 + y 21 + y 21 := by
      rw [h21]; bv_omega
    rw [e]; generalize y 21 = w at *; bv_decide
  rw [h8i]
  wps hDr
  rw [hv]; simp only [Option.getD_some]
  wp_step; wp_step
  pc_cases hb
  · have I' := (((I.upd (j := 15) (v := d) (by decide)).upd (j := 13) (v := BitVec.ofNat 64 (8 * i)) (by decide)).upd
      (j := 15) (v := d + BitVec.ofNat 64 (8 * i)) (by decide)).upd (j := 10) (v := v) (by decide)
    have I'' := I'.upd (j := 15) (v := v + y 23) (by decide)
    exact aj_aec n x f μ os c e G D hx0 hgp hsp nj len capA d hD i k NEXT capB pos _ g ν os1 c1 e1 G1
      { L with I := I'' }
  wp_step
  have I1 := ((((I.upd (j := 15) (v := d) (by decide)).upd (j := 13) (v := BitVec.ofNat 64 (8 * i)) (by decide)).upd
      (j := 15) (v := d + BitVec.ofNat 64 (8 * i)) (by decide)).upd (j := 10) (v := v) (by decide)).upd
      (j := 15) (v := v + y 23) (by decide)
  have I2 := I1.upd (j := 1) (v := &to_string+0x540#64) (by decide)
  have hA := I.W.alloc.out; rw [show stackTop.toNat = &__libc_stack_top from rfl] at hA
  have hA' := I.W.alloc.le
  refine REC _ g ν os1 c1 e1 G1 (D - 256) (by reg_simp; exact hy0) (by reg_simp; exact hy3)
    (by reg_simp; unfold SpOk; rw [hy2, show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega) (by omega) I.W I.H
    (by reg_simp; exact hvok.mono I.le) L.hJ (by omega) ?_
  intro y' g' ν' os' c' e' G' cs hc hf hW hH hle hty hF hsh hfs hfds
  reg_simp
  rw [show (1073777160#64 &&& ~~~1#64 : BitVec 64) = &to_string+0x540#64 by decide]
  have hS : ∀ a, TFoot (updX (updX (updX (updX (updX (updX y 15 d) 13 (BitVec.ofNat 64 (8 * i))) 15
      (d + BitVec.ofNat 64 (8 * i))) 10 v) 15 (v + y 23)) 1 &to_string+0x540#64 2) (D - 256) c1 e1 a →
      AjFoot (x 2) D c1 e1 a ∨ μ a = none ∨ (c.toNat ≤ a.toNat ∧ a.toNat < e.toNat) := fun a h => by
    left; unfold TFoot AFoot at h; unfold AjFoot; reg_simp at h; rw [hy2] at h
    rcases h with (h | h | h) | h | h
    · left; unfold InR at *; bv_omega
    · right; right; right; left; exact h
    · right; right; right; right; exact h
    · right; left; exact h
    · right; right; left; exact h
  have I3 := I2.step hsp (by omega) hc hf hF hS hW hH hle hsh hfs hfds
  have hy : ∀ j, j ∉ 1 :: callerSaved → y' j = y j := fun j hj => by
    rw [hc j (fun h => hj (by simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega))]
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false] at hj
    simp only [updX]; repeat' split
    all_goals first | omega | rfl
  have hy0' : y' 0 = 0 := by rw [hy 0 (by decide)]; exact hy0
  have hnF : ∀ j < 4, ¬ TFoot (updX (updX (updX (updX (updX (updX y 15 d) 13 (BitVec.ofNat 64 (8 * i))) 15
      (d + BitVec.ofNat 64 (8 * i))) 10 v) 15 (v + y 23)) 1 &to_string+0x540#64 2) (D - 256) c1 e1
      (njA + BitVec.ofNat 64 j) := fun j hj h => by
    unfold TFoot AFoot at h; reg_simp at h; rw [hy2] at h
    unfold InR njA endAddr at h; bv_omega
  have hJ' := hF.load L.hJ hnF
  have LB := L.B; have hBr := LB.range.lt; have hBo := LB.out
  have B2 : Buf G' ν' (y 9) capB := LB.mono hle hF fun j hj h => by
    have hf := LB.free I.H (a := y 9 - 16#64 + BitVec.ofNat 64 j) (by unfold InR; bv_omega)
    unfold TFoot AFoot at h; reg_simp at h; rw [hy2] at h
    rcases h with (h | h | h) | h | h
    · unfold InR at h; bv_omega
    · unfold InR endAddr at h; bv_omega
    · exact hf h
    · unfold InR at h; bv_omega
    · unfold InR at h; bv_omega
  have E := Elem.of_str hH hty
  have hEr := E.rw hH
  have hEg := E.range; unfold DataRange at hEg
  have hEa := E.al; have hEs := E.short; unfold maxStrLen at hEs
  wp_step
  all_goals try rw_pre1 hEr
  rw [E.len]; simp only [Option.getD_some]
  rw [sext_ofNat32 _ (by omega)]
  wp_step; wp_step; wp_step
  have hz : BitVec.ofNat 64 cs.length <<< 32#6 >>> 32#6 = BitVec.ofNat 64 cs.length := by
    have hl : BitVec.ofNat 64 cs.length < 0x100000000#64 := by bv_omega
    generalize BitVec.ofNat 64 cs.length = w at *; bv_decide
  rw [hz]
  have I4 := (((I3.upd (j := 12) (v := BitVec.ofNat 64 cs.length) (by decide)).upd (j := 18) (v := y' 10)
    (by decide)).upd (j := 15) (v := BitVec.ofNat 64 cs.length <<< 32#6) (by decide)).upd (j := 15)
    (v := BitVec.ofNat 64 cs.length) (by decide)
  exact aj_a18 n x f μ os c e G D hx0 hgp hsp nj len capA d hD i k NEXT capB pos _ g' ν' os' c' e' G'
    { I := I4, hJ0 := L.hJ0, hJ := hJ', njlt := L.njlt, ilt := L.ilt, cpos := L.cpos, clt := L.clt,
      arr := by reg_simp; rw [hy 8 (by decide)]; exact L.arr
      hi := by reg_simp; rw [hy 21 (by decide)]; exact L.hi
      B := by reg_simp; rw [hy 9 (by decide)]; exact B2
      fresh := by reg_simp; rw [hy 9 (by decide)]; exact L.fresh
      hcap := by reg_simp; rw [hy 27 (by decide)]; exact L.hcap
      hpos := by reg_simp; rw [hy 20 (by decide)]; exact L.hpos
      ple := L.ple
      plt := L.plt
      h23 := by reg_simp; rw [hy 23 (by decide)]; exact L.h23
      h24 := by reg_simp; rw [hy 24 (by decide)]; exact L.h24
      h25 := by reg_simp; rw [hy 25 (by decide)]; exact L.h25 }
    (y' 10) cs (by reg_simp) E (by reg_simp) (by reg_simp)

/-- The join loop. -/
theorem aj_loop (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2))
    (nj len capA : Nat) (d : Addr) (hD : 1616 + 256 * (1000 - nj) ≤ D)
    (k : TsK n x f μ os c e G D) (REC : TsSpec n (nj + 1)) :
    ∀ t i, len ≤ i + t → ∀ capB pos y g ν os1 c1 e1 G1,
      LpSt x f μ os c e G D nj len capA d i capB pos y g ν os1 c1 e1 G1 → Wp n ⟨&to_string+0x524#64, y, g, ν, os1⟩ := by
  intro t
  induction t with
  | zero => intro i h _ _ _ _ _ _ _ _ _ L; have := L.ilt; omega
  | succ t IH =>
    intro i h capB pos y g ν os1 c1 e1 G1 L
    exact aj_9ec n x f μ os c e G D hx0 hgp hsp nj len capA d hD i k REC
      (fun y g ν os1 c1 e1 G1 capB pos L' => IH (i + 1) (by omega) capB pos y g ν os1 c1 e1 G1 L')
      capB pos y g ν os1 c1 e1 G1 L

theorem Buf.stk {G : Ghost} {ν : Mem} {b : Addr} {cap : Nat} (B : Buf G ν b cap) {a : Addr}
    (ha : &__libc_stack ≤ a.toNat ∧ a.toNat + 8 ≤ &__libc_stack_top) (w : BitVec 64) : Buf G (ν.store a 8 w) b cap := by
  have := B.out; have := B.lo; have := B.range.lt
  have h : (ν.store a 8 w).load (b - 16#64) 8 = some (BitVec.ofNat 64 cap) := by
    rw [load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega)]; exact B.hdr
  exact { B with hdr := h }

theorem njA_stk {ν : Mem} {v : BitVec 32} (h : ν.load njA 4 = some v) {a : Addr}
    (ha : &__libc_stack ≤ a.toNat ∧ a.toNat + 8 ≤ &__libc_stack_top) (w : BitVec 64) : (ν.store a 8 w).load njA 4 = some v := by
  rw [load_store_disjoint _ (by unfold njA; decide) (by omega) (by unfold njA; bv_omega)]; exact h

/-- A store to the engine's `.bss` globals past `njoining` (e.g. `joining[nj]`). -/
theorem AjSt.globStore (I : AjSt x f μ os c e G D sv y g ν os1 c1 e1 G1) (hsp : SpOk D (x 2)) (hD : 256 ≤ D)
    (a : Addr) (ha : &errno ≤ a.toNat ∧ a.toNat + 8 ≤ &__libc_stack) (w : BitVec 64) :
    AjSt x f μ os c e G D sv y g (ν.store a 8 w) os1 c1 e1 G1 := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hF : Frame ν (ν.store a 8 w) (InR a 8) :=
    frame_store _ _ _ fun b h => inRange_InR (by omega) h
  have hK := keepPerm_store ν a 8 w
  exact {
    hy := I.hy, y2 := I.y2, hg := I.hg
    sl := fun q hq => by
      have := I.svr q hq
      exact hF.load (I.sl q hq) fun i hi h => by unfold InR at h; bv_omega
    svr := I.svr
    W := I.W.frame hF hK (fun b hb => by unfold EngineSafe; right; right; left; unfold InR at *; bv_omega) rfl
    H := I.H.frame hF (fun b hb => by
      right; unfold InR at hb; rw [show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega)
      (fun a h1 h2 => .inr ⟨h1, h2⟩)
    H0 := I.H0, W0 := I.W0, le := I.le
    F := I.F.trans (hF.mono fun b h => .inl (.inr (.inr (by unfold InR at *; bv_omega))))
    P := fun b hb => by
      obtain ⟨cl, cl', h1, h2, h3⟩ := I.P b hb
      have hn : ¬ InR a 8 b := fun h => by unfold InR njA at *; bv_omega
      exact ⟨cl, cl', h1, hF b cl' h2 hn ▸ h2 |> fun _ => by rw [hF b cl' h2 hn], h3⟩
    sh := I.sh, fs := I.fs, fds := I.fds }

/-- The registers saved at `&to_string+0x4b8`. -/
def sv980 : List (Nat × Nat) := (26, 160) :: svBase

set_option maxHeartbeats 4000000 in
/-- `&to_string+0x4b8`: push the array on `joining`, allocate the buffer, and run the loop. -/
theorem aj_980 (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2))
    (nj : Nat) (hnj : nj < 1000) (hD : 1616 + 256 * (1000 - nj) ≤ D)
    (k : TsK n x f μ os c e G D) (REC : TsSpec n (nj + 1))
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (c1 e1 : Addr) (G1 : Ghost)
    (I : AjSt x f μ os c e G D sv980 y g ν os1 c1 e1 G1)
    (hJ0 : μ.load njA 4 = some (BitVec.ofNat 32 nj)) (hJ : ν.load njA 4 = some (BitVec.ofNat 32 nj))
    (hty : G.ty (y 8) = some .arr)
    (h18 : y 18 = BitVec.ofNat 64 nj) (h12 : y 12 = &joining#64) (h11 : y 11 = BitVec.ofNat 64 (8 * nj)) :
    Wp n ⟨&to_string+0x4b8#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hy0 : y 0 = 0 := by rw [I.reg]; exact hx0
  have hy3 : y 3 = gpAddr := by rw [I.reg]; exact hgp
  have hy2 := I.y2
  obtain ⟨len, capA, d, A⟩ : ∃ len cap d, ArrAt μ G (y 8) len cap d := I.H0.obj _ _ hty
  have hD' := I.W.data
  unfold dataLo dataLen at hD'
  wp_step; wp_step; wp_step
  wps hD'
  wps hD'
  have hv1 : BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 18 + 1#64))) =
      BitVec.ofNat 32 (nj + 1) := by
    have e1 : y 18 + 1#64 = BitVec.ofNat 64 (nj + 1) := by rw [h18]; bv_omega
    have e2 : ∀ z : BitVec 32, BitVec.extractLsb' 0 32 (BitVec.signExtend 64 z) = z := fun z => by bv_decide
    rw [e2, e1]; apply BitVec.eq_of_toNat_eq; first | (simp; done) | (simp; omega)
  rw [hv1, hy3, show gpAddr + 18446744073709549732#64 = njA from rfl, h11]
  have I1 := ((((I.njStore hsp (BitVec.ofNat 32 (nj + 1))).globStore hsp (by omega)
    (&joining#64 + BitVec.ofNat 64 (8 * nj)) (by bv_omega) (y 8)).upd (j := 15)
    (v := BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 18 + 1#64))) (by decide)).upd (j := 12)
    (v := &joining#64 + BitVec.ofNat 64 (8 * nj)) (by decide)).upd (j := 10) (v := 64#64) (by decide)
  have hJ1 : ((ν.store njA 4 (BitVec.ofNat 32 (nj + 1))).store (&joining#64 + BitVec.ofNat 64 (8 * nj)) 8
      (y 8)).load njA 4 = some (BitVec.ofNat 32 (nj + 1)) := by
    rw [load_store_disjoint _ (by first | (unfold njA; bv_omega) | bv_omega) (by first | (unfold njA; bv_omega) | bv_omega)
      (by first | (unfold njA; bv_omega) | bv_omega)]
    exact I.njLoad _
  wp_step
  have I2 := I1.upd (j := 1) (v := &to_string+0x4d0#64) (by decide)
  have hms : MallocSp (y 2) := by
    unfold MallocSp; rw [hy2, show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  refine malloc_spec n _ g _ os1 (by reg_simp; exact hy0) (by reg_simp; exact hy3) I2.W.data I2.W.text
    (by reg_simp; exact hms) c1 e1 I2.W.alloc ?_
  intro y' ν' c' e' hc hM
  simp only [BitVec.reduceNot]; pc_simp
  have hy0' : y' 0 = 0 := by rw [hc 0 (by decide)]; reg_simp; exact hy0
  rw [show (updX (updX (updX (updX y 15 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 18 + 1#64)))) 12
    (&joining#64 + BitVec.ofNat 64 (8 * nj))) 10 64#64) 1 &to_string+0x4d0#64 10).toNat = 64 by simp [updX]] at hM
  rcases hM.block with h0 | hB
  · wp_step; wp_step
    rw [if_pos (by first | (reg_simp; done) | (reg_simp; rw [hy0']) | rw [hy0', h0])]
    exact ts_oom n _ _ g ν' os1 c' e' (by reg_simp; exact hy0')
      (by reg_simp; rw [hc 3 (by decide)]; reg_simp; exact hy3) (I2.W.malloc (by reg_simp; exact hms) hM)
      (by reg_simp; rw [hc 2 (by decide)]; reg_simp; unfold SpOk; rw [hy2, show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega)
      (by reg_simp; rw [hc 2 (by decide)]; reg_simp; rw [hy2, show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega)
      (.inr rfl)
  have hp : y' 10 ≠ 0 := by have := hB.lo; bv_omega
  obtain ⟨I3, ho, hB2, hfr⟩ := I2.malloc hsp (by omega) hc hM hp (1#64)
  have hBo := hB.out; rw [show stackTop.toNat = &__libc_stack_top from rfl] at hBo
  have B : Buf (G1.claim (y' 10 - 16#64) (64 + 16) 1#64) ν' (y' 10) 64 :=
    { own := ho, al := hB.al, lo := hB.lo, hdr := hB.hdr, top := hB.top, range := hB.range, out := hBo }
  have hy : ∀ j, j ∉ 1 :: callerSaved → y' j = y j := fun j hj => by
    rw [hc j (fun h => hj (by simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega))]
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false] at hj
    simp only [updX]; repeat' split
    all_goals first | omega | rfl
  have e8 := hy 8 (by decide)
  have hAr := Owns.rw I3.H (A.own.mono I3.le) A.range
  have hal8 := A.range; unfold DataRange at hal8
  have hAa := A.al; have hAl := A.le; have hAc := A.cap_lt
  have hLl := A.len_load I3 hsp
  wp_step; wp_step
  rw [if_neg (by first | exact hp | (rw [hy0']; exact hp) | (reg_simp; rw [hy0']; exact hp) | bv_omega)]
  wp_step
  all_goals try (rw [e8]; rw_pre1 hAr)
  rw [e8, hLl]; simp only [Option.getD_some]
  rw [sext_ofNat32 _ (by omega)]
  have e2 : y' 2 = x 2 - 256#64 := by rw [hy 2 (by decide)]; exact hy2
  have hD3 := I3.W.data
  unfold dataLo dataLen at hD3
  wps hD3; wps hD3; wps hD3
  have I4 := ((I3.save hsp (by omega) 20 208).save hsp (by omega) 21 200).save hsp (by omega) 27 152
  wp_step; wp_step; wp_step; wp_step
  have hst : ∀ o, 136 ≤ o → o + 8 ≤ 256 → &__libc_stack ≤ (y' 2 + BitVec.ofNat 64 o).toNat ∧
      (y' 2 + BitVec.ofNat 64 o).toNat + 8 ≤ &__libc_stack_top := fun o h1 h2 => by
    rw [e2]; constructor <;> bv_omega
  have hA := I.W.alloc.out; rw [show stackTop.toNat = &__libc_stack_top from rfl] at hA
  have hA' := I.W.alloc.le
  have hJ2 : ν'.load njA 4 = some (BitVec.ofNat 32 (nj + 1)) := hM.frame.load hJ1 fun j hj h => by
    unfold mallocFoot InR njA endAddr at h; reg_simp at h; rw [hy2] at h; bv_omega
  have B3 := ((B.stk (hst 208 (by omega) (by omega)) (y' 20)).stk (hst 200 (by omega) (by omega)) (y' 21)).stk
    (hst 152 (by omega) (by omega)) (y' 27)
  have hJ3 := njA_stk (njA_stk (njA_stk hJ2 (hst 208 (by omega) (by omega)) (y' 20))
    (hst 200 (by omega) (by omega)) (y' 21)) (hst 152 (by omega) (by omega)) (y' 27)
  have e18 : y' 18 = BitVec.ofNat 64 nj := by rw [hy 18 (by decide)]; exact h18
  by_cases hl0 : len = 0
  · rw [if_pos (by rw [hl0]; rfl)]
    have I5 := ((((I4.upd (j := 9) (v := y' 10) (by decide)).upd (j := 15) (v := BitVec.ofNat 64 len) (by decide)).upd
      (j := 21) (v := 0) (by decide)).upd (j := 20) (v := 0) (by decide)).upd (j := 27) (v := 64#64) (by decide)
    exact aj_abc n x f μ os c e G D hx0 hgp hsp (by omega) _ g _ os1 c' e' _ I5 (BitVec.ofNat 32 nj) hJ0
      (by reg_simp; rw [e18]; apply BitVec.eq_of_toNat_eq; first | (simp; done) | (simp; omega)) 64 (by reg_simp; exact B3) []
      (by reg_simp; rfl) (by simp) rfl k
  rw [if_neg (by bv_omega)]
  wps hD3; wp_step; wps hD3; wp_step; wp_step; wps hD3; wps hD3; wps hD3; wp_step; wp_step; wp_step
  have I5 := ((((I4.upd (j := 9) (v := y' 10) (by decide)).upd (j := 15) (v := BitVec.ofNat 64 len) (by decide)).upd
    (j := 21) (v := 0) (by decide)).upd (j := 20) (v := 0) (by decide)).upd (j := 27) (v := 64#64) (by decide)
  have I6 := ((I5.save hsp (by omega) 23 184).upd (j := 23) (v := 3#64) (by decide)).save hsp (by omega) 24 176
  have I7 := (((I6.upd (j := 23) (v := 3#64 <<< 49#6) (by decide)).upd (j := 24) (v := 1073741824#64)
    (by decide)).save hsp (by omega) 25 168).save hsp (by omega) 19 216
  have I8 := ((((I7.save hsp (by omega) 22 192).upd (j := 23) (v := 3#64 <<< 49#6 + 18446744073709551614#64)
    (by decide)).upd (j := 25) (v := 1#64) (by decide)).upd (j := 24) (v := 1073741799#64) (by decide))
  have B4 := ((((B3.stk (hst 184 (by omega) (by omega)) (y' 23)).stk (hst 176 (by omega) (by omega)) (y' 24)).stk
    (hst 168 (by omega) (by omega)) (y' 25)).stk (hst 216 (by omega) (by omega)) (y' 19)).stk
    (hst 192 (by omega) (by omega)) (y' 22)
  have hJ4 := njA_stk (njA_stk (njA_stk (njA_stk (njA_stk hJ3 (hst 184 (by omega) (by omega)) (y' 23))
    (hst 176 (by omega) (by omega)) (y' 24)) (hst 168 (by omega) (by omega)) (y' 25))
    (hst 216 (by omega) (by omega)) (y' 19)) (hst 192 (by omega) (by omega)) (y' 22)
  exact aj_loop n x f μ os c e G D hx0 hgp hsp nj len capA d hD k REC len 0 (by omega) 64 0 _ g _ os1 c' e' _
    { I := I8, hJ0 := hJ0, hJ := hJ4, njlt := hnj, ilt := by omega, cpos := by omega, clt := by omega,
      arr := by reg_simp; rw [e8]; exact A
      hi := by reg_simp; rfl
      B := by reg_simp; exact B4
      fresh := by reg_simp; exact hfr
      hcap := by reg_simp
      hpos := by reg_simp; rfl
      ple := by omega
      plt := by omega
      h23 := by reg_simp; decide
      h24 := by reg_simp
      h25 := by reg_simp }

end JuicySteak.Image
