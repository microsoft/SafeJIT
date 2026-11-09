import JuicySteak.Prog.Printf
namespace JuicySteak.Image
open JuicySteak.Proc Mem

/-! # `__fmt`: a directive

Parsing a directive (`be68`–`bf1c`) writes the spec `{left, zero, width, prec}` at
`psp + 8`; the dispatch on the length modifier and conversion then calls the handlers. -/

/-- The width part of a directive: `*`, or the digits. -/
def pw (t : List Byte) : Bool × Nat × List Byte :=
  match (pflags t false false).2.2 with
  | c :: r => if c = 42 then (true, 0, r) else (false, pnum (c :: r) 0)
  | [] => (false, 0, [])

/-- `parseDir` from its parts. -/
def Dir.mk' (f : Bool × Bool × List Byte) (w : Bool × Nat × List Byte) (p : Option (Option Nat) × List Byte)
    (l : Nat × List Byte) : Dir :=
  match l.2 with
  | c :: r => ⟨f.1, f.2.1, w.1, w.2.1, p.1, l.1, c, r⟩
  | [] => ⟨f.1, f.2.1, w.1, w.2.1, p.1, l.1, 0, []⟩

theorem parseDir_eq (t : List Byte) : parseDir t =
    Dir.mk' (pflags t false false) (pw t) (pprec (pw t).2.2) (plen (pprec (pw t).2.2).2) := rfl

theorem pd_wstar (t : List Byte) : (parseDir t).wstar = (pw t).1 := by
  rw [parseDir_eq]; unfold Dir.mk'; split <;> rfl

theorem pd_wlit (t : List Byte) : (parseDir t).wlit = (pw t).2.1 := by
  rw [parseDir_eq]; unfold Dir.mk'; split <;> rfl

theorem pd_prec (t : List Byte) : (parseDir t).prec = (pprec (pw t).2.2).1 := by
  rw [parseDir_eq]; unfold Dir.mk'; split <;> rfl


theorem pw_of {t fs : List Byte} {q : Nat} (h : (pflags t false false).2.2 = fs.drop q) (hq : q ≤ fs.length) :
    pw t = if fs.getD q 0 = 42 then (true, 0, fs.drop (q + 1)) else (false, pnum (fs.drop q) 0) := by
  unfold pw; rw [h]
  rcases Nat.eq_or_lt_of_le hq with rfl | hq
  · rw [getD_end (Nat.le_refl _)]; simp [pnum]
  · rw [drop_getD hq]

theorem pprec_step {fs : List Byte} {q : Nat} (hq : q ≤ fs.length) :
    pprec (fs.drop q) = if fs.getD q 0 = 46 then
      (if fs.getD (q + 1) 0 = 42 then (some none, fs.drop (q + 2))
       else (some (some (pnum (fs.drop (q + 1)) 0).1), (pnum (fs.drop (q + 1)) 0).2))
      else (none, fs.drop q) := by
  rcases Nat.eq_or_lt_of_le hq with rfl | hq
  · rw [getD_end (Nat.le_refl _)]; simp [pprec]
  · rw [drop_getD hq]
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hq) with e | hq1
    · have e1 : fs.drop (q + 1) = [] := by simp; omega
      rw [e1, getD_end (by omega : fs.length ≤ q + 1)]
      by_cases h : fs.getD q 0 = 46 <;> simp [pprec, pnum]
    · rw [drop_getD hq1, show q + 1 + 1 = q + 2 from rfl]
      by_cases h : fs.getD q 0 = 46 <;> by_cases h' : fs.getD (q + 1) 0 = 42 <;> simp [pprec]

theorem FmtV.dir_inv {s : Sink} {μ : Mem} {sp : Addr} {t : List Byte} {ap : Addr} {m : Nat}
    (h : FmtV s μ sp (37 :: t) ap m) : ∃ b m', m = b + m' ∧ DirOk s μ sp t ap b ∧
      FmtV s μ sp (parseDir t).rest (ap + BitVec.ofNat 64 (8 * (parseDir t).nargs)) m' := by
  cases h with
  | lit _ _ _ _ h _ => exact absurd rfl h
  | dir _ _ b m' hd hv => exact ⟨b, m', rfl, hd, hv⟩

theorem Sink.Rd.slot {s : Sink} {μ ν : Mem} {ap sp : Addr} {N : Nat} (h : s.Rd μ ap (8 * N) sp)
    (hal : ap.toNat % 8 = 0) (hsp : SpOk 1200 sp) (hOl : s.o.toNat + 32 < 2 ^ 64) (hf : s.fp ≠ 0 → FilePtr s.fp)
    (hB : s.fp = 0 → s.buf.toNat + s.lim < 2 ^ 64) (hF : Frame μ ν (fmtFoot sp s)) (hK : KeepPerm μ ν)
    {j k : Nat} (hj : j < N) (hk : k = 4 ∨ k = 8) :
    ν.load (ap + BitVec.ofNat 64 (8 * j)) k = some ((μ.load (ap + BitVec.ofNat 64 (8 * j)) k).getD 0) ∧
      DataAddr (ap + BitVec.ofNat 64 (8 * j)) k ∧ ν.readable (ap + BitVec.ofNat 64 (8 * j)) k := by
  have hl := h.1.lt
  have ha : (ap + BitVec.ofNat 64 (8 * j)).toNat = ap.toNat + 8 * j := by
    simp [BitVec.toNat_add]; omega
  obtain ⟨v, hv⟩ := load_isSome (can_in h.2.1 (a := ap) (b := ap + BitVec.ofNat 64 (8 * j)) (m := k)
    (by omega) (by rcases hk with rfl | rfl <;> omega))
  rw [hv, Option.getD_some]
  refine ⟨h.load hsp hOl hf hB hF (j := 8 * j) (m := k) (by rcases hk with rfl | rfl <;> omega) hv, ?_⟩
  refine h.access hK (by omega) (by rcases hk with rfl | rfl <;> omega) (by rcases hk with rfl | rfl <;> omega) ?_
  rcases hk with rfl | rfl <;> bvo

/-- The spec `{left, zero, width, prec}` of the directive being parsed. -/
abbrev pspec (x : Nat → BitVec 64) : Addr := psp x + 8#64

section
variable {x : Nat → BitVec 64} {s : Sink} {μ : Mem} {os0 : OS} {fs acc : List Byte} {m : Nat}
  {y : Nat → BitVec 64} {ν : Mem} {os : OS} {i : Nat} {out : List Byte}

theorem p_spec_away (hsp : SpOk 1200 (x 2)) (hs : s.Ok (x 2)) (hf : s.fp ≠ 0 → FilePtr s.fp) :
    s.Away (pspec x) 24 (psp x) := by
  unfold SpOk at hsp
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
  obtain ⟨-, ho, -, hb⟩ := hs
  unfold AboveSp at ho
  refine ⟨by unfold AboveSp pspec psp; bv_omega, by unfold Disj pspec psp; bv_omega, fun h0 => ?_, fun h0 => ?_⟩
  · have := hf h0; unfold FilePtr at this; unfold Disj pspec psp; bv_omega
  · have := (hb h0).1; unfold AboveSp at this; unfold Disj pspec psp; bv_omega

/-- A store into the spec keeps the loop state. -/
theorem PLoop.st (C : PCtx x s μ fs) (L : PLoop x s μ os0 fs acc m y ν os i out) (a : Addr) (k : Nat)
    (w : BitVec (8 * k)) (h1 : (pspec x).toNat ≤ a.toNat) (h2 : a.toNat + k ≤ (pspec x).toNat + 24) :
    PLoop x s μ os0 fs acc m y (ν.store a k w) os i out := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hOl := L.so.1.1.1.lt
  have hf : s.fp ≠ 0 → FilePtr s.fp := fun h0 => (L.so.1.2.2.1 h0).1
  have hA := p_spec_away C.sp C.ok hf
  have hFs : Frame ν (ν.store a k w) (InR (pspec x) 24) := frame_store _ _ _ fun b h => by
    simp only [inRange, decide_eq_true_eq] at h; unfold InR pspec psp at *; bv_omega
  exact { L with
    F := L.F.trans (hFs.mono fun b h => .inl (by unfold InR pspec psp at *; bv_omega))
    K := L.K.trans (keepPerm_store _ _ _ _)
    text := Frame.text L.text hFs fun b h => by unfold InR pspec psp at h; bv_omega
    sv := p_sv_keep C.sp L.sv hFs fun b h h1 h2 => by unfold InR pspec psp at h; bv_omega
    so := L.so.frame' hFs (keepPerm_store _ _ _ _) fun b h =>
      let k := hA.keep (by unfold pspec psp; bv_omega) hOl hf h; ⟨k.1, k.2.1⟩ }

/-- Registers that the directive code uses as temporaries. -/
abbrev pTmp : List Nat := [5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 25, 28, 29, 30, 31]

theorem PLoop.clob (L : PLoop x s μ os0 fs acc m y ν os i out) {y' : Nat → BitVec 64}
    (h : Clobbers y y' pTmp) : PLoop x s μ os0 fs acc m y' ν os i out :=
  { L with
    cl := L.cl.trans (h.mono fun j hj => by
      simp only [pTmp, fClob, callerSaved, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at *; omega)
    y0 := (h 0 (by decide)).trans L.y0, y2 := (h 2 (by decide)).trans L.y2
    y9 := (h 9 (by decide)).trans L.y9, y19 := (h 19 (by decide)).trans L.y19
    y20 := (h 20 (by decide)).trans L.y20, y21 := (h 21 (by decide)).trans L.y21
    y22 := (h 22 (by decide)).trans L.y22, y23 := (h 23 (by decide)).trans L.y23
    y24 := (h 24 (by decide)).trans L.y24
    V := by rw [h 18 (by decide)]; exact L.V
    eo := by rw [h 18 (by decide)]; exact L.eo }

/-- The loop state with the spec's `width` and `prec`. -/
structure PA (x : Nat → BitVec 64) (s : Sink) (μ : Mem) (os0 : OS) (fs acc : List Byte) (m : Nat)
    (y : Nat → BitVec 64) (ν : Mem) (os : OS) (i : Nat) (out : List Byte) (w : BitVec 64) (p : BitVec 32) :
    Prop where
  L : PLoop x s μ os0 fs acc m y ν os i out
  w : ν.load (pspec x + 8#64) 8 = some w
  p : ν.load (pspec x + 16#64) 4 = some p

theorem PA.cast_p {w : BitVec 64} {p p' : BitVec 32} (A : PA x s μ os0 fs acc m y ν os i out w p) (h : p = p') :
    PA x s μ os0 fs acc m y ν os i out w p' := h ▸ A

theorem PA.clob {w : BitVec 64} {p : BitVec 32} (A : PA x s μ os0 fs acc m y ν os i out w p)
    {y' : Nat → BitVec 64} (h : Clobbers y y' pTmp) : PA x s μ os0 fs acc m y' ν os i out w p :=
  ⟨A.L.clob h, A.w, A.p⟩

theorem PLoop.rd (C : PCtx x s μ fs) (L : PLoop x s μ os0 fs acc m y ν os i out) {a : Addr} {k : Nat}
    (h1 : (pspec x).toNat ≤ a.toNat) (h2 : a.toNat + k ≤ (pspec x).toNat + 24) : ν.readable a k := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := C.D.keep L.K; unfold dataLo dataLen at hD'
  exact can_in hD'.2.1 (by unfold pspec psp at *; bv_omega) (by unfold pspec psp at *; bv_omega)

/-- A store to `left`/`zero`. -/
theorem PA.st_lz (C : PCtx x s μ fs) {w : BitVec 64} {p : BitVec 32} (A : PA x s μ os0 fs acc m y ν os i out w p)
    (a : Addr) (k : Nat) (v : BitVec (8 * k)) (h1 : (pspec x).toNat ≤ a.toNat) (h2 : a.toNat + k ≤ (pspec x).toNat + 8) :
    PA x s μ os0 fs acc m y (ν.store a k v) os i out w p := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  refine ⟨A.L.st C a k v h1 (by omega), ?_, ?_⟩
  · rw [load_store_disjoint _ (by unfold pspec psp; bv_omega) (by unfold pspec psp at *; bv_omega)
      (by unfold pspec psp at *; bv_omega)]; exact A.w
  · rw [load_store_disjoint _ (by unfold pspec psp; bv_omega) (by unfold pspec psp at *; bv_omega)
      (by unfold pspec psp at *; bv_omega)]; exact A.p

/-- A store to `width`. -/
theorem PA.st_w (C : PCtx x s μ fs) {w : BitVec 64} {p : BitVec 32} (A : PA x s μ os0 fs acc m y ν os i out w p)
    (a : Addr) (v : BitVec (8 * 8)) (ha : a = pspec x + 8#64) :
    PA x s μ os0 fs acc m y (ν.store a 8 v) os i out v p := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  subst ha
  refine ⟨A.L.st C _ 8 v (by unfold pspec psp; bv_omega) (by unfold pspec psp; bv_omega), ?_, ?_⟩
  · exact load_store_eq _ rfl (A.L.rd C (by unfold pspec psp; bv_omega) (by unfold pspec psp; bv_omega))
  · rw [load_store_disjoint _ (by unfold pspec psp; bv_omega) (by unfold pspec psp at *; bv_omega)
      (by unfold pspec psp at *; bv_omega)]; exact A.p

/-- A store to `prec`. -/
theorem PA.st_p (C : PCtx x s μ fs) {w : BitVec 64} {p : BitVec 32} (A : PA x s μ os0 fs acc m y ν os i out w p)
    (a : Addr) (v : BitVec (8 * 4)) (ha : a = pspec x + 16#64) :
    PA x s μ os0 fs acc m y (ν.store a 4 v) os i out w v := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  subst ha
  refine ⟨A.L.st C _ 4 v (by unfold pspec psp; bv_omega) (by unfold pspec psp; bv_omega), ?_, ?_⟩
  · rw [load_store_disjoint _ (by unfold pspec psp; bv_omega) (by unfold pspec psp at *; bv_omega)
      (by unfold pspec psp at *; bv_omega)]; exact A.w
  · exact load_store_eq _ rfl (A.L.rd C (by unfold pspec psp; bv_omega) (by unfold pspec psp; bv_omega))

/-- The state at `bf24`, after parsing flags, width and precision of the directive at `i`;
the length modifier and conversion start at `q`. -/
structure PPre (x : Nat → BitVec 64) (s : Sink) (μ : Mem) (os0 : OS) (fs acc : List Byte) (m : Nat)
    (y : Nat → BitVec 64) (ν : Mem) (os : OS) (i : Nat) (out : List Byte) (q : Nat) : Prop where
  A : PA x s μ os0 fs acc m y ν os i out ((parseDir (fs.drop (i + 1))).width μ (y 18))
    ((parseDir (fs.drop (i + 1))).precV μ (y 18))
  hi : i < fs.length
  h37 : fs.getD i 0 = 37
  hq : q ≤ fs.length
  y25 : y 25 = x 11 + BitVec.ofNat 64 q
  y13 : y 13 = (fs.getD q 0).setWidth 64
  y8 : y 8 = y 18 + BitVec.ofNat 64 (8 * (parseDir (fs.drop (i + 1))).valSlot)
  rest : fs.drop q = (pprec (pw (fs.drop (i + 1))).2.2).2

theorem PPre.of {ap : Addr} {q : Nat}
    (A : PA x s μ os0 fs acc m y ν os i out ((parseDir (fs.drop (i + 1))).width μ ap)
      ((parseDir (fs.drop (i + 1))).precV μ ap)) (e : y 18 = ap)
    (hi : i < fs.length) (h37 : fs.getD i 0 = 37) (hq : q ≤ fs.length) (y25 : y 25 = x 11 + BitVec.ofNat 64 q)
    (y13 : y 13 = (fs.getD q 0).setWidth 64)
    (y8 : y 8 = ap + BitVec.ofNat 64 (8 * (parseDir (fs.drop (i + 1))).valSlot))
    (rest : fs.drop q = (pprec (pw (fs.drop (i + 1))).2.2).2) : PPre x s μ os0 fs acc m y ν os i out q := by
  subst e; exact ⟨A, hi, h37, hq, y25, y13, y8, rest⟩

set_option maxHeartbeats 4000000 in
/-- `bf1c`: `if (left) zero = 0`. -/
theorem pA_bf1c (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) (q : Nat)
    (P : PPre x s μ os0 fs acc m y ν os i out q)
    (K : ∀ y' ν' q', PPre x s μ os0 fs acc m y' ν' os i out q' → Wp n ⟨&__fmt+0x18c#64, y', f, ν', os⟩) :
    Wp n ⟨&__fmt+0x184#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hy2 := P.A.L.y2
  have hy0 := P.A.L.y0
  have hD' := C.D.keep P.A.L.K; unfold dataLo dataLen at hD'
  wp_step
  split
  · exact K y ν q P
  · wps hD'
    exact K y _ q { P with A := P.A.st_lz C _ 4 _ (by unfold pspec psp; bv_omega) (by unfold pspec psp; bv_omega) }

set_option maxHeartbeats 4000000 in
/-- `bfdc`: store a literal precision. -/
theorem pA_bfdc (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) (hi : i < fs.length) (h37 : fs.getD i 0 = 37)
    {ap : Addr} {q v : Nat} (hq : q ≤ fs.length)
    (A : PA x s μ os0 fs acc m y ν os i out ((parseDir (fs.drop (i + 1))).width μ ap) 0xffffffff#32)
    (e18 : y 18 = ap) (hy25 : y 25 = x 11 + BitVec.ofNat 64 q) (hy13 : y 13 = (fs.getD q 0).setWidth 64)
    (hy12 : y 12 = BitVec.ofNat 64 v)
    (hy8 : y 8 = ap + BitVec.ofNat 64 (8 * if (pw (fs.drop (i + 1))).1 then 1 else 0))
    (hpp : pprec (pw (fs.drop (i + 1))).2.2 = (some (some v), fs.drop q))
    (K : ∀ y' ν' q', PPre x s μ os0 fs acc m y' ν' os i out q' → Wp n ⟨&__fmt+0x18c#64, y', f, ν', os⟩) :
    Wp n ⟨&__fmt+0x244#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hy2 := A.L.y2
  have hy0 := A.L.y0
  have hD' := C.D.keep A.L.K; unfold dataLo dataLen at hD'
  have hpr : (parseDir (fs.drop (i + 1))).prec = some (some v) := by rw [pd_prec, hpp]
  wps hD'; wp_step
  refine pA_bf1c n f C q (PPre.of (ap := ap)
    ((A.st_p C _ _ (by unfold pspec psp; bv_omega)).cast_p ?_) e18 hi h37 hq hy25 hy13 ?_ (by rw [hpp])) K
  · unfold Dir.precV; rw [hpr, hy12]; apply BitVec.eq_of_toNat_eq; simp
  · rw [hy8]; unfold Dir.valSlot; rw [pd_wstar, hpr]; simp

set_option maxHeartbeats 8000000 in
/-- `bf18`–`bf20`: the precision. -/
theorem pA_bf14 (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) (hi : i < fs.length) (h37 : fs.getD i 0 = 37)
    {b : Nat} (hDO : DirOk s μ (x 2) (fs.drop (i + 1)) (y 18) b)
    (A : PA x s μ os0 fs acc m y ν os i out ((parseDir (fs.drop (i + 1))).width μ (y 18)) 0xffffffff#32)
    (q : Nat) (hq : q ≤ fs.length) (hy25 : y 25 = x 11 + BitVec.ofNat 64 q)
    (hy13 : y 13 = (fs.getD q 0).setWidth 64)
    (hy8 : y 8 = y 18 + BitVec.ofNat 64 (8 * if (pw (fs.drop (i + 1))).1 then 1 else 0))
    (hr : (pw (fs.drop (i + 1))).2.2 = fs.drop q)
    (hy14 : y 14 = 46#64)
    (K : ∀ y' ν' q', PPre x s μ os0 fs acc m y' ν' os i out q' → Wp n ⟨&__fmt+0x18c#64, y', f, ν', os⟩) :
    Wp n ⟨&__fmt+0x180#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have L := A.L
  have hy2 := L.y2
  have hB := PLoop.bytes C L
  have hp := pprec_step hq (fs := fs)
  rw [← hr] at hp
  have hy0 := L.y0
  wp_step
  split
  · rename_i h46
    have h46' : fs.getD q 0 = 46 := by rw [hy13] at h46; bv_decide
    rw [if_pos h46'] at hp
    have hq1 : q < fs.length := by
      rcases Nat.lt_or_ge q fs.length with h | h
      · exact h
      · rw [getD_end h] at h46'; exact absurd h46' (by decide)
    obtain ⟨hb, hA, hR⟩ := hB (q + 1) (by omega)
    wp_step
    rotate_left
    · rw [hy25, add_ofNat_add_one]; exact ⟨hA, ⟨_, hb⟩, hR⟩
    rw [hy25, add_ofNat_add_one, hb]; simp only [Option.getD_some]
    wp_step; wp_step
    split
    · rename_i h42
      have h42' : fs.getD (q + 1) 0 = 42 := by bv_decide
      rw [if_pos h42'] at hp
      have hq2 : q + 1 < fs.length := by
        rcases Nat.lt_or_ge (q + 1) fs.length with h | h
        · exact h
        · rw [getD_end h] at h42'; exact absurd h42' (by decide)
      have hpr : (parseDir (fs.drop (i + 1))).prec = some none := by rw [pd_prec, hp]
      obtain ⟨hal, hRd, -⟩ := hDO
      have hns : (if (pw (fs.drop (i + 1))).1 then 1 else 0) < (parseDir (fs.drop (i + 1))).nargs := by
        unfold Dir.nargs; rw [pd_wstar, hpr]; split <;> simp <;> omega
      have hOl := L.so.1.1.1.lt
      have hf : s.fp ≠ 0 → FilePtr s.fp := fun h0 => (L.so.1.2.2.1 h0).1
      have hB0 : s.fp = 0 → s.buf.toNat + s.lim < 2 ^ 64 := fun h0 => (L.so.1.2.2.2 h0).2.2.1.1.lt
      obtain ⟨hl, hA2, hR2⟩ := hRd.slot hal C.sp hOl hf hB0 L.F L.K (k := 4) hns (.inl rfl)
      obtain ⟨hb2, hA3, hR3⟩ := hB (q + 2) (by omega)
      have hD' := C.D.keep L.K; unfold dataLo dataLen at hD'
      wp_step
      rotate_left
      · rw [hy8]; exact ⟨hA2, ⟨_, hl⟩, hR2⟩
      rw [hy8, hl]; simp only [Option.getD_some]
      wp_step; wp_step; wp_step
      pc_cases hneg
      · wp_step; wp_step
        all_goals try (rw [hy25, ofNat_add_ofNat]; exact ⟨hA3, ⟨_, hb2⟩, hR3⟩)
        rw [hy25, ofNat_add_ofNat, hb2]; simp only [Option.getD_some]
        wps hD'; wp_step; wp_step
        refine pA_bf1c n f C (q + 2) (PPre.of (ap := y 18)
          (((A.clob (by clobbers)).st_p C _ _ (by unfold pspec psp; bv_omega)).cast_p ?_) (by reg_simp) hi h37
          (by omega) (by reg_simp; rw [hy25, ofNat_add_ofNat]) (by reg_simp) ?_ (by rw [hp])) K
        · unfold Dir.precV; rw [hpr]; simp only [pd_wstar]; unfold Dir.arg32
          generalize (μ.load _ 4).getD 0 = a32 at hneg ⊢
          split <;> bv_decide
        · reg_simp; rw [hy8]; unfold Dir.valSlot; rw [pd_wstar, hpr]; split <;> simp <;> bv_omega
      · wp_step
        all_goals try (rw [hy25, ofNat_add_ofNat]; exact ⟨hA3, ⟨_, hb2⟩, hR3⟩)
        rw [hy25, ofNat_add_ofNat, hb2]; simp only [Option.getD_some]
        wps hD'; wp_step; wp_step
        refine pA_bf1c n f C (q + 2) (PPre.of (ap := y 18)
          (((A.clob (by clobbers)).st_p C _ _ (by unfold pspec psp; bv_omega)).cast_p ?_) (by reg_simp) hi h37
          (by omega) (by reg_simp; rw [hy25, ofNat_add_ofNat]) (by reg_simp) ?_ (by rw [hp])) K
        · unfold Dir.precV; rw [hpr]; simp only [pd_wstar]; unfold Dir.arg32
          generalize (μ.load _ 4).getD 0 = a32 at hneg ⊢
          split <;> bv_decide
        · reg_simp; rw [hy8]; unfold Dir.valSlot; rw [pd_wstar, hpr]; split <;> simp <;> bv_omega
    · rename_i h42
      have h42' : fs.getD (q + 1) 0 ≠ 42 := fun e => h42 (by rw [e]; rfl)
      rw [if_neg h42'] at hp
      have hq1' : q + 1 ≤ fs.length := by omega
      wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
      pc_cases hnd
      · have hnd' : ¬ IsDig (fs.getD (q + 1) 0) := fun h => (dig_cond _).2 h hnd
        refine pA_bfdc n f C hi h37 (ap := y 18) (q := q + 1) (v := 0) hq1' (A.clob (by clobbers))
          (by reg_simp) (by reg_simp; rw [hy25, add_ofNat_add_one]) (by reg_simp) (by reg_simp; rfl) (by reg_simp; exact hy8)
          ?_ K
        rw [hp, pnum_step hq1', if_neg hnd']
      · have hd' : IsDig (fs.getD (q + 1) 0) := (dig_cond _).1 hnd
        have hq2 : q + 1 < fs.length := by
          rcases Nat.lt_or_ge (q + 1) fs.length with h | h
          · exact h
          · rw [getD_end h] at hd'; exact absurd hd' (by decide)
        refine p_pnum n x f fs ν os hB _ _ ?_ _ (q + 1) 0 _ rfl hq2 hd' (fun _ _ => rfl) (by reg_simp; exact hy0) (by reg_simp)
          (by reg_simp) (by reg_simp; rw [hy25, add_ofNat_add_one]) (by reg_simp; rw [dig_sub _ hd']) (by reg_simp; rfl)
          (by omega) rfl
        intro q' v y' hq' hc hy13' hy25' hy12' hv hT
        have hc' : Clobbers y y' pTmp := Clobbers.trans (by clobbers)
          (hc.mono (by intro j hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega))
        refine pA_bfdc n f C hi h37 (ap := y 18) (q := q') (v := v) hq' (A.clob hc')
          (by rw [hc' 18 (by decide)]) hy25' hy13' hy12' (by rw [hc 8 (by decide)]; reg_simp; exact hy8) ?_ K
        rw [hp, hT]
  · rename_i h46
    have h46' : fs.getD q 0 ≠ 46 := fun e => h46 (by rw [hy13, e]; rfl)
    rw [if_neg h46'] at hp
    have hpr : (parseDir (fs.drop (i + 1))).prec = none := by rw [pd_prec, hp]
    refine pA_bf1c n f C q ⟨A.clob (by clobbers) |>.cast_p ?_, hi, h37, hq, by simpa using hy25, by simpa using hy13,
      ?_, by rw [hp]; exact hr.symm⟩ K
    · unfold Dir.precV; rw [hpr]
    · rw [hy8]; unfold Dir.valSlot; rw [pd_wstar, hpr]; simp

theorem PA.cast_w {w w' : BitVec 64} {p : BitVec 32} (A : PA x s μ os0 fs acc m y ν os i out w p) (h : w = w') :
    PA x s μ os0 fs acc m y ν os i out w' p := h ▸ A

set_option maxHeartbeats 4000000 in
/-- `bf04`: store a literal width. -/
theorem pA_bf04 (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) (hi : i < fs.length) (h37 : fs.getD i 0 = 37)
    {b : Nat} (hDO : DirOk s μ (x 2) (fs.drop (i + 1)) (y 18) b) {w0 : BitVec 64}
    (A : PA x s μ os0 fs acc m y ν os i out w0 0xffffffff#32)
    {q v : Nat} (hq : q ≤ fs.length) (hy15 : y 15 = x 11 + BitVec.ofNat 64 q)
    (hy13 : y 13 = (fs.getD q 0).setWidth 64) (hy12 : y 12 = BitVec.ofNat 64 v)
    (hpw : pw (fs.drop (i + 1)) = (false, v, fs.drop q))
    (K : ∀ y' ν' q', PPre x s μ os0 fs acc m y' ν' os i out q' → Wp n ⟨&__fmt+0x18c#64, y', f, ν', os⟩) :
    Wp n ⟨&__fmt+0x16c#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hy2 := A.L.y2
  have hy0 := A.L.y0
  have hD' := C.D.keep A.L.K; unfold dataLo dataLen at hD'
  wps hD'
  wp_step; wp_step; wps hD'; wp_step
  refine pA_bf14 (b := b) n f C hi h37 ?_
    (((A.clob ?_).st_w C _ _ ?_).cast_w ?_) q hq ?_ ?_ ?_ (by rw [hpw]) (by reg_simp; exact BitVec.zero_add _) K
  · reg_simp; exact hDO
  · clobbers
  · unfold pspec psp; bv_omega
  · reg_simp; rw [hy12]; unfold Dir.width; rw [pd_wstar, pd_wlit, hpw]; rfl
  · reg_simp; exact hy15
  · reg_simp; exact hy13
  · reg_simp; rw [hpw]; simp

theorem wstar_min (w : BitVec 32) (h1 : (BitVec.signExtend 64 w).slt 0 = true)
    (h2 : BitVec.signExtend 64 w = 18446744071562067968#64) :
    BitVec.signExtend 64 w ^^^ 18446744073709551615#64 = BitVec.signExtend 64
      (if w.slt 0 then (if w = 0x80000000#32 then 0x7fffffff#32 else -w) else w) := by
  have : w = 0x80000000#32 := by bv_decide
  subst this; decide

theorem wstar_neg (w : BitVec 32) (h1 : (BitVec.signExtend 64 w).slt 0 = true)
    (h2 : ¬ BitVec.signExtend 64 w = 18446744071562067968#64) :
    BitVec.signExtend 64 (0#32 - BitVec.extractLsb' 0 32 (BitVec.signExtend 64 w)) = BitVec.signExtend 64
      (if w.slt 0 then (if w = 0x80000000#32 then 0x7fffffff#32 else -w) else w) := by
  have a : w.slt 0 = true := by bv_decide
  have b : ¬ w = 0x80000000#32 := fun e => h2 (by subst e; decide)
  rw [if_pos a, if_neg b]; bv_decide

theorem wstar_pos (w : BitVec 32) (h1 : ¬ (BitVec.signExtend 64 w).slt 0 = true) :
    BitVec.signExtend 64 w = BitVec.signExtend 64
      (if w.slt 0 then (if w = 0x80000000#32 then 0x7fffffff#32 else -w) else w) := by
  have a : ¬ w.slt 0 = true := by bv_decide
  rw [if_neg a]

set_option maxHeartbeats 4000000 in
/-- `bff4`: store a `*` width. -/
theorem pA_bff4 (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) (hi : i < fs.length) (h37 : fs.getD i 0 = 37)
    {b : Nat} (hDO : DirOk s μ (x 2) (fs.drop (i + 1)) (y 18) b) {w0 : BitVec 64}
    (A : PA x s μ os0 fs acc m y ν os i out w0 0xffffffff#32)
    {q : Nat} (hq1 : q < fs.length) (hy15 : y 15 = x 11 + BitVec.ofNat 64 q)
    (hpw : pw (fs.drop (i + 1)) = (true, 0, fs.drop (q + 1)))
    (hy14 : y 14 = (parseDir (fs.drop (i + 1))).width μ (y 18)) (hy8 : y 8 = y 18 + 8#64)
    (K : ∀ y' ν' q', PPre x s μ os0 fs acc m y' ν' os i out q' → Wp n ⟨&__fmt+0x18c#64, y', f, ν', os⟩) :
    Wp n ⟨&__fmt+0x25c#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hy2 := A.L.y2
  have hy0 := A.L.y0
  have hB := PLoop.bytes C A.L
  have hD' := C.D.keep A.L.K; unfold dataLo dataLen at hD'
  obtain ⟨hb, hA1, hR1⟩ := hB (q + 1) (by omega)
  wp_step
  all_goals try (rw [hy15, add_ofNat_add_one]; exact ⟨hA1, ⟨_, hb⟩, hR1⟩)
  rw [hy15, add_ofNat_add_one, hb]; simp only [Option.getD_some]
  wps hD'; wp_step; wp_step; wp_step
  refine pA_bf14 (b := b) n f C hi h37 ?_ (((A.clob ?_).st_w C _ _ ?_).cast_w ?_) (q + 1) hq1 ?_ ?_ ?_
    (by rw [hpw]) ?_ K
  · reg_simp; exact hDO
  · clobbers
  · unfold pspec psp; bv_omega
  · reg_simp; exact hy14
  · reg_simp; rw [hy15, add_ofNat_add_one]
  · reg_simp
  · reg_simp; rw [hy8, hpw]; simp
  · reg_simp; exact BitVec.zero_add _

set_option maxHeartbeats 8000000 in
/-- `bebc`: the width. -/
theorem pA_bebc (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) (hi : i < fs.length) (h37 : fs.getD i 0 = 37)
    {b : Nat} (hDO : DirOk s μ (x 2) (fs.drop (i + 1)) (y 18) b) {w0 : BitVec 64}
    (A : PA x s μ os0 fs acc m y ν os i out w0 0xffffffff#32)
    {q : Nat} (hq : q ≤ fs.length) (hy15 : y 15 = x 11 + BitVec.ofNat 64 q)
    (hy13 : y 13 = (fs.getD q 0).setWidth 64)
    (hfl : (pflags (fs.drop (i + 1)) false false).2.2 = fs.drop q)
    (K : ∀ y' ν' q', PPre x s μ os0 fs acc m y' ν' os i out q' → Wp n ⟨&__fmt+0x18c#64, y', f, ν', os⟩) :
    Wp n ⟨&__fmt+0x124#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have L := A.L
  have hy2 := L.y2
  have hy0 := L.y0
  have hy24 := L.y24
  have hB := PLoop.bytes C L
  have hpw := pw_of hfl hq
  wp_step; wp_step
  pc_cases h42
  · have h42' : fs.getD q 0 = 42 := by rw [hy13] at h42; bv_decide
    rw [if_pos h42'] at hpw
    have hq1 : q < fs.length := by
      rcases Nat.lt_or_ge q fs.length with h | h
      · exact h
      · rw [getD_end h] at h42'; exact absurd h42' (by decide)
    have hws : (pw (fs.drop (i + 1))).1 = true := by rw [hpw]
    have hns : 0 < (parseDir (fs.drop (i + 1))).nargs := by
      unfold Dir.nargs; rw [pd_wstar, hws]; simp only [if_true]; omega
    have hOl := L.so.1.1.1.lt
    have hf : s.fp ≠ 0 → FilePtr s.fp := fun h0 => (L.so.1.2.2.1 h0).1
    have hB0 : s.fp = 0 → s.buf.toNat + s.lim < 2 ^ 64 := fun h0 => (L.so.1.2.2.2 h0).2.2.1.1.lt
    obtain ⟨hl, hA2, hR2⟩ := hDO.2.1.slot hDO.1 C.sp hOl hf hB0 L.F L.K (k := 4) hns (.inl rfl)
    simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at hl hA2 hR2
    have hD' := C.D.keep L.K; unfold dataLo dataLen at hD'
    wp_step
    rotate_left
    · exact ⟨hA2, ⟨_, hl⟩, hR2⟩
    rw [hl]; simp only [Option.getD_some]
    wp_step; wp_step
    have hW : ∀ y' : Nat → BitVec 64, y' 18 = y 18 → (BitVec.signExtend 64 (if ((μ.load (y 18) 4).getD 0#(8 * 4)).slt 0
        then (if (μ.load (y 18) 4).getD 0#(8 * 4) = 0x80000000#32 then 0x7fffffff#32
          else -(μ.load (y 18) 4).getD 0#(8 * 4)) else (μ.load (y 18) 4).getD 0#(8 * 4)) : BitVec 64)
        = (parseDir (fs.drop (i + 1))).width μ (y' 18) := by
      intro y' e; rw [e]; unfold Dir.width Dir.arg32; rw [pd_wstar, hws]
      simp only [if_true, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
    pc_cases hneg
    · wp_step; wps hD'; wp_step; wp_step
      pc_cases hmin <;> (wp_step; wp_step; wp_step)
      all_goals
        refine pA_bff4 (b := b) n f C hi h37 ?_ ((A.clob ?_).st_lz C _ 4 _ ?_ ?_) hq1 ?_ hpw ?_ ?_ K
        · reg_simp; exact hDO
        · clobbers
        · unfold pspec psp; bv_omega
        · unfold pspec psp; bv_omega
        · reg_simp; exact hy15
        · rw [← hW _ (by reg_simp)]; reg_simp
          generalize (μ.load (y 18) 4).getD 0#(8 * 4) = w at hneg hmin ⊢
          first | exact wstar_min w hneg hmin | exact wstar_neg w hneg hmin
        · reg_simp
    · wps hD'
      refine pA_bff4 (b := b) n f C hi h37 ?_ (A.clob ?_) hq1 ?_ hpw ?_ ?_ K
      · reg_simp; exact hDO
      · clobbers
      · reg_simp; exact hy15
      · rw [← hW _ (by reg_simp)]; reg_simp
        generalize (μ.load (y 18) 4).getD 0#(8 * 4) = w at hneg ⊢
        exact wstar_pos w hneg
      · reg_simp
  · have h42' : fs.getD q 0 ≠ 42 := fun e => h42 (by rw [hy13, e]; rfl)
    rw [if_neg h42'] at hpw
    wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
    pc_cases hnd
    · rw [hy13] at hnd
      have hnd' : ¬ IsDig (fs.getD q 0) := fun h => (dig_cond _).2 h hnd
      refine pA_bf04 (b := b) n f C hi h37 ?_ (A.clob ?_) (q := q) (v := 0) hq ?_ ?_ ?_ ?_ K
      · reg_simp; exact hDO
      · clobbers
      · reg_simp; exact hy15
      · reg_simp; exact hy13
      · reg_simp; rfl
      · rw [hpw, pnum_step hq, if_neg hnd']
    · rw [hy13] at hnd
      have hd' : IsDig (fs.getD q 0) := (dig_cond _).1 hnd
      have hq1 : q < fs.length := by
        rcases Nat.lt_or_ge q fs.length with h | h
        · exact h
        · rw [getD_end h] at hd'; exact absurd hd' (by decide)
      refine p_wnum n x f fs ν os hB _ _ ?_ _ q 0 _ rfl hq1 hd' (fun _ _ => rfl) (by reg_simp; exact hy0) (by reg_simp)
        (by reg_simp; exact hy24) (by reg_simp; exact hy15) (by reg_simp; rw [hy13, dig_sub _ hd']) (by reg_simp; rfl)
        (by omega) rfl
      intro q' v y' hq' hc hy13' hy15' hy12' hv hT
      have hc' : Clobbers y y' pTmp := Clobbers.trans (by clobbers)
        (hc.mono (by intro j hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega))
      refine pA_bf04 (b := b) n f C hi h37 ?_ (A.clob hc') hq' hy15' hy13' hy12' ?_ K
      · rw [hc 18 (by decide)]; reg_simp; exact hDO
      · rw [hpw, hT]

set_option maxHeartbeats 4000000 in
/-- `beac`: store the flags. -/
theorem pA_beac (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) (hi : i < fs.length) (h37 : fs.getD i 0 = 37)
    {b : Nat} (hDO : DirOk s μ (x 2) (fs.drop (i + 1)) (y 18) b) {w0 : BitVec 64}
    (A : PA x s μ os0 fs acc m y ν os i out w0 0xffffffff#32)
    {q : Nat} (hq : q ≤ fs.length) (hy15 : y 15 = x 11 + BitVec.ofNat 64 q)
    (hy13 : y 13 = (fs.getD q 0).setWidth 64)
    (hfl : (pflags (fs.drop (i + 1)) false false).2.2 = fs.drop q)
    (K : ∀ y' ν' q', PPre x s μ os0 fs acc m y' ν' os i out q' → Wp n ⟨&__fmt+0x18c#64, y', f, ν', os⟩) :
    Wp n ⟨&__fmt+0x114#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hy2 := A.L.y2
  have hy0 := A.L.y0
  have fin : ∀ ν', PA x s μ os0 fs acc m y ν' os i out w0 0xffffffff#32 → Wp n ⟨&__fmt+0x124#64, y, f, ν', os⟩ :=
    fun ν' A' => pA_bebc (b := b) n f C hi h37 hDO A' hq hy15 hy13 hfl K
  have hD' := C.D.keep A.L.K; unfold dataLo dataLen at hD'
  wp_step
  pc_cases h1
  · wp_step
    pc_cases h2
    · exact fin ν A
    · wps hD'
      exact fin _ (A.st_lz C _ 4 _ (by unfold pspec psp; bv_omega) (by unfold pspec psp; bv_omega))
  · wps hD'
    have A1 := A.st_lz C (y 2 + 12#64) 4 (BitVec.setWidth (8 * 4) (y 19))
      (by unfold pspec psp; bv_omega) (by unfold pspec psp; bv_omega)
    have hD1 := C.D.keep A1.L.K; unfold dataLo dataLen at hD1
    wp_step
    pc_cases h2
    · exact fin _ A1
    · wps hD1
      exact fin _ (A1.st_lz C _ 4 _ (by unfold pspec psp; bv_omega) (by unfold pspec psp; bv_omega))

set_option maxHeartbeats 8000000 in
/-- `be68`: parse a directive's flags, width and precision. -/
theorem pA_be68 (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) (L : PLoop x s μ os0 fs acc m y ν os i out)
    (hi : i < fs.length) (h37 : fs.getD i 0 = 37)
    (K : ∀ y' ν' q', PPre x s μ os0 fs acc m y' ν' os i out q' → Wp n ⟨&__fmt+0x18c#64, y', f, ν', os⟩) :
    Wp n ⟨&__fmt+0xd0#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hy2 := L.y2
  have hy0 := L.y0
  have hy23 := L.y23
  have hB := PLoop.bytes C L
  obtain ⟨mr, hV, -⟩ := L.V
  rw [drop_getD hi, h37] at hV
  obtain ⟨b, -, -, hDO, -⟩ := hV.dir_inv
  obtain ⟨hb, hA1, hR1⟩ := hB (i + 1) (by omega)
  have hD' := C.D.keep L.K; unfold dataLo dataLen at hD'
  wp_step
  all_goals try (rw [hy23, add_ofNat_add_one]; exact ⟨hA1, ⟨_, hb⟩, hR1⟩)
  rw [hy23, add_ofNat_add_one, hb]; simp only [Option.getD_some]
  wps hD'
  have L1 := L.st C (y 2 + 8#64) 8 0 (by unfold pspec psp; bv_omega) (by unfold pspec psp; bv_omega)
  have hD1 := C.D.keep L1.K; unfold dataLo dataLen at hD1
  wps hD1
  have L2 := L1.st C (y 2 + 16#64) 8 0 (by unfold pspec psp; bv_omega) (by unfold pspec psp; bv_omega)
  have hD2 := C.D.keep L2.K; unfold dataLo dataLen at hD2
  wps hD2
  have A : PA x s μ os0 fs acc m y (((ν.store (y 2 + 8#64) 8 0).store (y 2 + 16#64) 8 0).store (y 2 + 24#64) 4
      (BitVec.extractLsb' 0 32 (y 20))) os i out 0 0xffffffff#32 := by
    refine ⟨L2.st C _ 4 _ (by unfold pspec psp; bv_omega) (by unfold pspec psp; bv_omega), ?_, ?_⟩
    · rw [load_store_disjoint _ (by unfold pspec psp; bv_omega) (by bv_omega) (by unfold pspec psp; bv_omega)]
      exact load_store_eq _ (by unfold pspec psp; bv_omega)
        (L1.rd C (by unfold pspec psp; bv_omega) (by unfold pspec psp; bv_omega))
    · rw [L.y20]
      exact load_store_eq _ (by unfold pspec psp; bv_omega)
        (L2.rd C (by unfold pspec psp; bv_omega) (by unfold pspec psp; bv_omega))
  generalize ((ν.store (y 2 + 8#64) 8 0).store (y 2 + 16#64) 8 0).store (y 2 + 24#64) 4
    (BitVec.extractLsb' 0 32 (y 20)) = ν3 at A ⊢
  have hy22 := L.y22
  have hB3 := PLoop.bytes C A.L
  have hfl := pflags_step (fs := fs) (q := i + 1) (by omega) false false
  have hQ : ∀ y1 : Nat → BitVec 64, Clobbers y y1 pTmp → ∀ q l z (y' : Nat → BitVec 64), q ≤ fs.length →
      Clobbers y1 y' [11, 12, 13, 15] → y' 13 = (fs.getD q 0).setWidth 64 → y' 15 = x 11 + BitVec.ofNat 64 q →
      y' 11 = bflag l → y' 12 = bflag z → pflags (fs.drop (i + 1)) false false = (l, z, fs.drop q) →
      Wp n ⟨&__fmt+0x114#64, y', f, ν3, os⟩ := by
    intro y1 h1 q l z y' hq hc hy13' hy15' _ _ hT
    have hc' : Clobbers y y' pTmp := h1.trans
      (hc.mono (by intro j hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega))
    exact pA_beac (b := b) n f C hi h37 (by rw [hc' 18 (by decide)]; exact hDO) (A.clob hc') hq hy15' hy13'
      (by rw [hT]) K
  have hne : ∀ c : Byte, fs.getD (i + 1) 0 = c → c ≠ 0 → i + 1 < fs.length := fun c e h0 => by
    rcases Nat.lt_or_ge (i + 1) fs.length with h | h
    · exact h
    · rw [getD_end h] at e; exact absurd e.symm h0
  wp_step; wp_step; wp_step; wp_step; wp_step
  pc_cases h45
  · have h45' : fs.getD (i + 1) 0 = 45 := by bv_decide
    have hi1 := hne _ h45' (by decide)
    rw [if_pos h45'] at hfl
    wp_step; wp_step; wp_step
    refine p_flags n x f fs _ os hB3 _ _ (hQ _ (by clobbers)) _ (i + 2) true false _ rfl (by omega) (fun _ _ => rfl)
      (by reg_simp; exact hy0) (by reg_simp) (by reg_simp; exact hy22) ?_ (by reg_simp; rfl) (by reg_simp; rfl) hfl.symm
    reg_simp; rw [hy23]; bv_omega
  · have h45' : fs.getD (i + 1) 0 ≠ 45 := fun e => h45 (by rw [e]; rfl)
    rw [if_neg h45'] at hfl
    wp_step
    pc_cases h48
    · have h48' : fs.getD (i + 1) 0 ≠ 48 := fun e => h48 (by rw [e]; rfl)
      rw [if_neg h48'] at hfl
      refine hQ _ (by clobbers) (i + 1) false false _ (by omega) (fun _ _ => rfl) (by reg_simp) ?_ (by reg_simp; rfl)
        (by reg_simp; rfl) hfl
      reg_simp; rw [hy23, add_ofNat_add_one]
    · have h48' : fs.getD (i + 1) 0 = 48 := by bv_decide
      have hi1 := hne _ h48' (by decide)
      rw [if_pos h48'] at hfl
      wp_step; wp_step
      refine p_flags n x f fs _ os hB3 _ _ (hQ _ (by clobbers)) _ (i + 2) false true _ rfl (by omega)
        (fun _ _ => rfl) (by reg_simp; exact hy0) (by reg_simp) (by reg_simp; exact hy22) ?_ (by reg_simp; rfl)
        (by reg_simp; rfl) hfl.symm
      reg_simp; rw [hy23]; bv_omega

end

end JuicySteak.Image
