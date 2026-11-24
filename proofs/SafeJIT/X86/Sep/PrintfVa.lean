/-
`__fmt`: pure directive-parsing lemmas, the directive context and `va_list` fetches.
-/
import SafeJIT.X86.Sep.PrintfLoop

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-! ## Suffixes of the parse -/

omit G in
theorem pflags_suffix : ∀ (t : List Byte) (l z : Bool), (pflags t l z).2.2 <:+ t
  | [], _, _ => List.suffix_refl _
  | c :: t, l, z => by
    unfold pflags
    split
    · exact (pflags_suffix t _ _).trans (List.suffix_cons _ _)
    · split
      · exact (pflags_suffix t _ _).trans (List.suffix_cons _ _)
      · exact List.suffix_refl _

omit G in
theorem pnum_suffix : ∀ (t : List Byte) (v : Nat), (pnum t v).2 <:+ t
  | [], _ => List.suffix_refl _
  | c :: t, v => by
    unfold pnum
    split
    · exact (pnum_suffix t _).trans (List.suffix_cons _ _)
    · exact List.suffix_refl _

omit G in
theorem pw_suffix (t : List Byte) : (pw t).2.2 <:+ t := by
  unfold pw
  have h := pflags_suffix t false false
  split
  · next c r he =>
    rw [he] at h
    split
    · exact (List.suffix_cons _ _).trans h
    · exact (pnum_suffix _ _).trans h
  · exact List.nil_suffix

omit G in
theorem pprec_suffix (t : List Byte) : (pprec t).2 <:+ t := by
  unfold pprec
  split
  · split
    · split
      · split
        · exact (List.suffix_cons _ _).trans (List.suffix_cons _ _)
        · exact (pnum_suffix _ _).trans (List.suffix_cons _ _)
      · exact List.suffix_cons _ _
    · exact List.suffix_refl _
  · exact List.suffix_refl _

omit G in
theorem plen_suffix (t : List Byte) : (plen t).2 <:+ t := by
  unfold plen
  split
  · split
    · split
      · exact (List.suffix_cons _ _).trans (List.suffix_cons _ _)
      · exact List.suffix_cons _ _
    · split
      · split
        · exact (List.suffix_cons _ _).trans (List.suffix_cons _ _)
        · exact List.suffix_cons _ _
      · split
        · exact List.suffix_cons _ _
        · exact List.suffix_refl _
  · split
    · exact List.nil_suffix
    · split
      · exact List.nil_suffix
      · split
        · exact List.nil_suffix
        · exact List.suffix_refl _
  · exact List.suffix_refl _

omit G in
theorem parseDir_suffix (t : List Byte) : (parseDir t).rest <:+ t := by
  have h := (plen_suffix _).trans ((pprec_suffix _).trans (pw_suffix t))
  unfold parseDir
  simp only
  split
  · next c r he => rw [he] at h; exact (List.suffix_cons _ _).trans h
  · exact List.nil_suffix

omit G in
theorem drop_of_suffix {l s : List Byte} (h : s <:+ l) : l.drop (l.length - s.length) = s :=
  (List.suffix_iff_eq_drop.1 h).symm

/-! ## Parsing steps on `fs.drop q` -/

omit G in
theorem drop_cons0 {fs : List Byte} {j : Nat} (h : j < fs.length) :
    fs.drop j = (fs ++ [0]).getD j 0 :: fs.drop (j + 1) := by
  rw [List.drop_eq_getElem_cons h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h, List.getElem?_eq_getElem h]

omit G in
theorem fz_lt {fs : List Byte} {j : Nat} (hj : j ≤ fs.length) (hz : (fs ++ [0]).getD j 0 ≠ 0) :
    j < fs.length := by
  rcases Nat.lt_or_eq_of_le hj with h | h
  · exact h
  · exact absurd (h ▸ cstr_getD_len fs) hz

omit G in
theorem pflags_rest : ∀ (s : List Byte) (l z : Bool), (pflags s l z).2.2 = (pflags s false false).2.2
  | [], _, _ => rfl
  | c :: t, l, z => by
    simp only [pflags]
    split
    · rw [pflags_rest t true z, pflags_rest t true false]
    · split
      · rw [pflags_rest t l true, pflags_rest t false true]
      · rfl

omit G in
theorem pflags_step {fs : List Byte} {q : Nat} (hq : q ≤ fs.length) :
    (pflags (fs.drop q) false false).2.2 = if (fs ++ [0]).getD q 0 = 45 ∨ (fs ++ [0]).getD q 0 = 48 then
      (pflags (fs.drop (q + 1)) false false).2.2 else fs.drop q := by
  rcases Nat.lt_or_eq_of_le hq with h | h
  · rw [drop_cons0 h]
    by_cases h45 : (fs ++ [0]).getD q 0 = 45
    · simp only [pflags, h45, if_true, true_or]; rw [pflags_rest]
    · by_cases h48 : (fs ++ [0]).getD q 0 = 48
      · simp only [pflags, h48, if_true, or_true]; rw [if_neg (by decide), pflags_rest]
      · simp only [pflags]; rw [if_neg h45, if_neg h48, if_neg (fun h => h.elim h45 h48)]
  · subst h; rw [cstr_getD_len]; simp [pflags]

abbrev IsDig (b : Byte) : Prop := 48 ≤ b.toNat ∧ b.toNat ≤ 57

omit G in
theorem pnum_step {fs : List Byte} {q : Nat} (hq : q ≤ fs.length) (v : Nat) :
    pnum (fs.drop q) v = if IsDig ((fs ++ [0]).getD q 0) then
      pnum (fs.drop (q + 1)) (if v < 214748354 then v * 10 + (((fs ++ [0]).getD q 0).toNat - 48) else v)
      else (v, fs.drop q) := by
  rcases Nat.lt_or_eq_of_le hq with h | h
  · rw [drop_cons0 h]; rfl
  · subst h; rw [cstr_getD_len]; simp [pnum]

omit G in
theorem pw_star {fs t : List Byte} {q : Nat} (hf : (pflags t false false).2.2 = fs.drop q) (hq : q < fs.length)
    (h : (fs ++ [0]).getD q 0 = 42) : pw t = (true, 0, fs.drop (q + 1)) := by
  simp only [pw]; rw [hf, drop_cons0 hq, h]; rfl

omit G in
theorem pw_num {fs t : List Byte} {q : Nat} (hf : (pflags t false false).2.2 = fs.drop q) (hq : q ≤ fs.length)
    (h : (fs ++ [0]).getD q 0 ≠ 42) : pw t = (false, pnum (fs.drop q) 0) := by
  simp only [pw]; rw [hf]
  rcases Nat.lt_or_eq_of_le hq with hl | hl
  · rw [drop_cons0 hl]; simp only; rw [if_neg h]
  · subst hl; simp [pnum]

omit G in
theorem pprec_none {fs : List Byte} {q : Nat} (hq : q ≤ fs.length) (h : (fs ++ [0]).getD q 0 ≠ 46) :
    pprec (fs.drop q) = (none, fs.drop q) := by
  rcases Nat.lt_or_eq_of_le hq with hl | hl
  · rw [drop_cons0 hl]; simp only [pprec]; rw [if_neg h]
  · subst hl; simp [pprec]

omit G in
theorem pprec_star {fs : List Byte} {q : Nat} (hq : q + 1 < fs.length) (h : (fs ++ [0]).getD q 0 = 46)
    (h1 : (fs ++ [0]).getD (q + 1) 0 = 42) : pprec (fs.drop q) = (some none, fs.drop (q + 2)) := by
  rw [drop_cons0 (by omega), drop_cons0 hq, h, h1]; rfl

omit G in
theorem pprec_num {fs : List Byte} {q : Nat} (hq : q < fs.length) (h : (fs ++ [0]).getD q 0 = 46)
    (h1 : (fs ++ [0]).getD (q + 1) 0 ≠ 42) :
    pprec (fs.drop q) = (some (some (pnum (fs.drop (q + 1)) 0).1), (pnum (fs.drop (q + 1)) 0).2) := by
  rw [drop_cons0 hq, h]
  rcases Nat.lt_or_eq_of_le (show q + 1 ≤ fs.length by omega) with hl | hl
  · rw [drop_cons0 hl]; simp only [pprec, if_true]; rw [if_neg h1]
  · rw [show fs.drop (q + 1) = [] by simp; omega]; rfl

omit G in
theorem pd_wstar (t : List Byte) : (parseDir t).wstar = (pw t).1 := by
  simp only [parseDir]; split <;> rfl

omit G in
theorem pd_wlit (t : List Byte) : (parseDir t).wlit = (pw t).2.1 := by
  simp only [parseDir]; split <;> rfl

omit G in
theorem pd_prec (t : List Byte) : (parseDir t).prec = (pprec (pw t).2.2).1 := by
  simp only [parseDir]; split <;> rfl

omit G in
theorem pd_len (t : List Byte) : (plen (pprec (pw t).2.2).2).2 = [] ∨
    (plen (pprec (pw t).2.2).2).2 = (parseDir t).conv :: (parseDir t).rest := by
  simp only [parseDir]; split
  · next c r he => exact .inr he
  · next he => exact .inl he

omit G in
theorem plen_other {c : Byte} (r : List Byte) (h1 : c ≠ 104) (h2 : c ≠ 108) (h3 : c ≠ 122) :
    (plen (c :: r)).2 = c :: r := by
  cases r <;> (simp only [plen]; rw [if_neg h1, if_neg h2, if_neg h3])

omit G in
theorem plen_h1 {c : Byte} (r : List Byte) (h : c ≠ 104) : (plen (104 :: c :: r)).2 = c :: r := by
  simp only [plen, if_true]; rw [if_neg h]

omit G in
theorem plen_l1 {c : Byte} (r : List Byte) (h : c ≠ 108) : (plen (108 :: c :: r)).2 = c :: r := by
  simp only [plen]; rw [if_neg (by decide)]; simp only [if_true]; rw [if_neg h]

omit G in
theorem plen_z1 (c : Byte) (r : List Byte) : (plen (122 :: c :: r)).2 = c :: r := by
  simp only [plen]; rw [if_neg (by decide), if_neg (by decide)]; simp only [if_true]

/-! ## The directive context -/

/-- A directive `%t` at `i`, `t = fs.drop (i + 1)`, read with the arguments `args.drop k`: its
fetches end at the cursor `c'`, it reads the strings `s1` and emits at most `b` bytes. -/
structure DS (P : FP) (i k js : Nat) (out : List Byte) (c c' : VaCur) (s1 ss' : List StrR) (b m' : Nat) : Prop where
  hi : i < P.fs.length
  ht : P.fs.drop i = 37 :: P.fs.drop (i + 1)
  hk : k ≤ P.args.length
  hj : js ≤ P.ss.length
  va : VaD P.R P.O (P.fs.drop (i + 1)) c (P.args.drop k) c'
  vaF : VaF P.R P.O (parseDir (P.fs.drop (i + 1))).rest c'
    ((P.args.drop k).drop (parseDir (P.fs.drop (i + 1))).nargs)
  hss : P.ss.drop js = s1 ++ ss'
  dirS : DirS (P.fs.drop (i + 1)) (P.args.drop k) s1 b
  fmtS : FmtS (parseDir (P.fs.drop (i + 1))).rest ((P.args.drop k).drop (parseDir (P.fs.drop (i + 1))).nargs) ss' m'
  hm : out.length + b + m' ≤ P.m
  heo : (101#8 : Byte) ∈ out ∨ EObA (37 :: P.fs.drop (i + 1)) (P.args.drop k) ∨ ¬ EObA P.fs P.args

omit G in
theorem DS.of {P : FP} {i k js : Nat} {out : List Byte} {c : VaCur} (h : FInv P i k js out c)
    (hi : i < P.fs.length) (h37 : (P.fs ++ [0]).getD i 0 = 37) :
    ∃ c' s1 ss' b m', DS P i k js out c c' s1 ss' b m' := by
  obtain ⟨_, hk, hj, hv, ⟨mr, hf, hm⟩, he⟩ := h
  have ht : P.fs.drop i = 37 :: P.fs.drop (i + 1) := by rw [drop_cons0 hi, h37]
  rw [ht] at hv hf he
  obtain ⟨c', h1, h2, h3, h4⟩ := VaF.dir_inv hv
  obtain ⟨s1, ss', b, m', hss, hD, hF, rfl⟩ := FmtS.dir_inv hf
  exact ⟨c', s1, ss', b, m', hi, ht, hk, hj, ⟨h1, h2, h3⟩, h4, hss, hD, hF, by omega, he⟩

omit G in
/-- After the directive, having emitted `o`: the loop invariant at the rest. -/
theorem DS.next {P : FP} {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR} {b m' : Nat}
    (h : DS P i k js out c c' s1 ss' b m') (o : List Byte) (ho : o.length ≤ b)
    (he : (parseDir (P.fs.drop (i + 1))).conv = 101 →
      (P.args.drop k).getD (parseDir (P.fs.drop (i + 1))).valSlot 0 >>> 52#6 &&& 2047#64 ≠ 2047#64 →
      (101#8 : Byte) ∈ o) :
    FInv P (P.fs.length - (parseDir (P.fs.drop (i + 1))).rest.length)
      (k + (parseDir (P.fs.drop (i + 1))).nargs) (js + s1.length) (out ++ o) c' ∧
      i < P.fs.length - (parseDir (P.fs.drop (i + 1))).rest.length := by
  have hsuf : (parseDir (P.fs.drop (i + 1))).rest <:+ P.fs :=
    (parseDir_suffix _).trans ((List.suffix_cons 37 _).trans (h.ht ▸ List.drop_suffix i P.fs))
  have hsl := (parseDir_suffix (P.fs.drop (i + 1))).length_le
  simp only [List.length_drop] at hsl
  have hdr := drop_of_suffix hsuf
  have hn : (parseDir (P.fs.drop (i + 1))).nargs ≤ (P.args.drop k).length := h.dirS.1
  have hsl2 := congrArg List.length h.hss
  simp only [List.length_drop, List.length_append] at hn hsl2
  have hss' : P.ss.drop (js + s1.length) = ss' := by
    rw [← List.drop_drop, h.hss]; simp
  have ha : P.args.drop (k + (parseDir (P.fs.drop (i + 1))).nargs) =
      (P.args.drop k).drop (parseDir (P.fs.drop (i + 1))).nargs := by rw [List.drop_drop]
  have hi := h.hi
  have hk1 : k + (parseDir (P.fs.drop (i + 1))).nargs ≤ P.args.length := by
    have := h.hk; omega
  have hj1 : js + s1.length ≤ P.ss.length := by
    have := h.hj; omega
  refine ⟨⟨Nat.sub_le _ _, hk1, hj1, ?_, ⟨m', ?_, ?_⟩, ?_⟩, by omega⟩
  · rw [hdr, ha]; exact h.vaF
  · rw [hdr, hss', ha]; exact h.fmtS
  · have := h.hm; simp only [List.length_append]; omega
  · rw [hdr, ha]
    rcases h.heo with h' | h' | h'
    · exact Or.inl (List.mem_append_left _ h')
    · cases h' with
      | lit _ _ _ h37 => exact absurd rfl h37
      | dir _ _ h' => exact Or.inr (Or.inl h')
      | here _ _ hc hf => exact Or.inl (List.mem_append_right _ (he hc hf))
    · exact Or.inr (Or.inr h')

/-! ## Argument cells -/

theorem argsAt_get {dq : DFrac} {p : Perm} : ∀ (args : List (BitVec 64)) (j : Nat) (ap : Addr), j < args.length →
    argsAt ap dq p args ⊢ ptsN (ap + BitVec.ofNat 64 (8 * j)) dq p 8 (args.getD j 0) ∗
      (ptsN (ap + BitVec.ofNat 64 (8 * j)) dq p 8 (args.getD j 0) -∗ argsAt ap dq p args)
  | [], _, _, h => absurd h (by simp)
  | v :: t, 0, ap, _ => by
    simp only [argsAt, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero, List.getD_cons_zero]
    iintro ⟨H, T⟩; isplitl [H]; · iexact H
    iintro H; isplitl [H]; · iexact H
    iexact T
  | v :: t, j + 1, ap, h => by
    have e : ap + 8 + BitVec.ofNat 64 (8 * j) = ap + BitVec.ofNat 64 (8 * (j + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    simp only [argsAt, List.getD_cons_succ]
    rw [← e]
    iintro ⟨H, T⟩
    ihave ⟨Hv, HW⟩ := argsAt_get t j (ap + 8) (by simp at h; omega) $$ T
    isplitl [Hv]; · iexact Hv
    iintro Hv; isplitl [H]; · iexact H
    iapply HW $$ Hv

theorem strsAt_get : ∀ (ss : List StrR) (js : Nat) (s : StrR) (ss' : List StrR), ss.drop js = s :: ss' →
    strsAt ss ⊢ bytesQ s.a s.dq s.p (s.bs ++ [0]) ∗ (bytesQ s.a s.dq s.p (s.bs ++ [0]) -∗ strsAt ss)
  | [], _, _, _, h => by simp at h
  | s0 :: t, 0, s, ss', h => by
    simp only [List.drop_zero, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [strsAt]
    iintro ⟨H, T⟩; isplitl [H]; · iexact H
    iintro H; isplitl [H]; · iexact H
    iexact T
  | s0 :: t, j + 1, s, ss', h => by
    simp only [List.drop_succ_cons] at h
    simp only [strsAt]
    iintro ⟨H, T⟩
    ihave ⟨Hs, HW⟩ := strsAt_get t j s ss' h $$ T
    isplitl [Hs]; · iexact Hs
    iintro Hs; isplitl [H]; · iexact H
    iapply HW $$ Hs

/-! ## `va_list` fetches -/

omit G in
theorem vaNext_gp {R O : List (BitVec 64)} {c : VaCur} (h : c.gp < 48) :
    vaNext R O false c = (R.getD (c.gp / 8) 0, ⟨c.gp + 8, c.fp, c.k⟩) := by
  simp [vaNext, h]

omit G in
theorem vaNext_gov {R O : List (BitVec 64)} {c : VaCur} (h : ¬ c.gp < 48) :
    vaNext R O false c = (O.getD c.k 0, ⟨c.gp, c.fp, c.k + 1⟩) := by
  simp [vaNext, h]

omit G in
theorem vaNext_fp {R O : List (BitVec 64)} {c : VaCur} (h : c.fp < 176) :
    vaNext R O true c = (R.getD (c.fp / 8) 0, ⟨c.gp, c.fp + 16, c.k⟩) := by
  simp [vaNext, h]

omit G in
theorem vaNext_fov {R O : List (BitVec 64)} {c : VaCur} (h : ¬ c.fp < 176) :
    vaNext R O true c = (O.getD c.k 0, ⟨c.gp, c.fp, c.k + 1⟩) := by
  simp [vaNext, h]

/-- A fetched argument cell and the way back to the `va_list`. -/
abbrev vaCell (a : Addr) (dq : DFrac) (p : Perm) (v : BitVec 64) (Q : IP) : IP :=
  iprop(ptsN a dq p 8 v ∗ (ptsN a dq p 8 v -∗ Q))

/-- Open the `gp_offset` and the register save area. -/
theorem va_gp {ap rsa ov : Addr} {c : VaCur} {dqr : DFrac} {pr : Perm} {dqa : DFrac} {pa : Perm}
    {R O : List (BitVec 64)} (hg : c.gp < 48) :
    vaAt ap rsa ov c dqr pr dqa pa R O ⊢ ⌜c.gp % 8 = 0⌝ ∗ ptsN ap (.own 1) rwPerm 4 (BitVec.ofNat _ c.gp) ∗
      ptsN (ap + 8 + 8) (.own 1) rwPerm 8 rsa ∗
      (ptsN ap (.own 1) rwPerm 4 (BitVec.ofNat _ (c.gp + 8)) -∗ ptsN (ap + 8 + 8) (.own 1) rwPerm 8 rsa -∗
        vaCell (rsa + BitVec.ofNat 64 c.gp) dqr pr (R.getD (c.gp / 8) 0)
          (vaAt ap rsa ov ⟨c.gp + 8, c.fp, c.k⟩ dqr pr dqa pa R O)) := by
  unfold vaAt
  iintro ⟨%hv, Hg, Hf, Ho, Hr, HR, HO⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hv
  ihave ⟨Hx, HW⟩ := argsAt_get R (c.gp / 8) rsa (by omega) $$ HR
  rw [show 8 * (c.gp / 8) = c.gp by omega]
  isplitr; · ipureintro; exact h1
  isplitl [Hg]; · iexact Hg
  isplitl [Hr]; · iexact Hr
  iintro Hg Hr
  isplitl [Hx]; · iexact Hx
  iintro Hx
  ihave HR := HW $$ Hx
  isplitr; · ipureintro; simp only; omega
  iframe

/-- Open the `fp_offset` and the register save area. -/
theorem va_fp {ap rsa ov : Addr} {c : VaCur} {dqr : DFrac} {pr : Perm} {dqa : DFrac} {pa : Perm}
    {R O : List (BitVec 64)} (hf : c.fp < 176) :
    vaAt ap rsa ov c dqr pr dqa pa R O ⊢ ⌜c.fp % 16 = 0⌝ ∗ ptsN (ap + 4) (.own 1) rwPerm 4 (BitVec.ofNat _ c.fp) ∗
      ptsN (ap + 8 + 8) (.own 1) rwPerm 8 rsa ∗
      (ptsN (ap + 4) (.own 1) rwPerm 4 (BitVec.ofNat _ (c.fp + 16)) -∗ ptsN (ap + 8 + 8) (.own 1) rwPerm 8 rsa -∗
        vaCell (rsa + BitVec.ofNat 64 c.fp) dqr pr (R.getD (c.fp / 8) 0)
          (vaAt ap rsa ov ⟨c.gp, c.fp + 16, c.k⟩ dqr pr dqa pa R O)) := by
  unfold vaAt
  iintro ⟨%hv, Hg, Hf, Ho, Hr, HR, HO⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hv
  ihave ⟨Hx, HW⟩ := argsAt_get R (c.fp / 8) rsa (by omega) $$ HR
  rw [show 8 * (c.fp / 8) = c.fp by omega]
  isplitr; · ipureintro; exact h3
  isplitl [Hf]; · iexact Hf
  isplitl [Hr]; · iexact Hr
  iintro Hf Hr
  isplitl [Hx]; · iexact Hx
  iintro Hx
  ihave HR := HW $$ Hx
  isplitr; · ipureintro; simp only; omega
  iframe

/-- Open the overflow area pointer (`gp_offset` / `fp_offset` exhausted). -/
theorem va_ov {ap rsa ov : Addr} {c : VaCur} {dqr : DFrac} {pr : Perm} {dqa : DFrac} {pa : Perm}
    {R O : List (BitVec 64)} (hk : c.k < O.length) :
    vaAt ap rsa ov c dqr pr dqa pa R O ⊢ ptsN (ap + 8) (.own 1) rwPerm 8 (ov + BitVec.ofNat 64 (8 * c.k)) ∗
      (ptsN (ap + 8) (.own 1) rwPerm 8 (ov + BitVec.ofNat 64 (8 * c.k) + 8) -∗
        vaCell (ov + BitVec.ofNat 64 (8 * c.k)) dqa pa (O.getD c.k 0)
          (vaAt ap rsa ov ⟨c.gp, c.fp, c.k + 1⟩ dqr pr dqa pa R O)) := by
  unfold vaAt
  iintro ⟨%hv, Hg, Hf, Ho, Hr, HR, HO⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hv
  ihave ⟨Hx, HW⟩ := argsAt_get O c.k ov hk $$ HO
  isplitl [Ho]; · iexact Ho
  iintro Ho
  isplitl [Hx]; · iexact Hx
  iintro Hx
  ihave HO := HW $$ Hx
  isplitr; · ipureintro; simp only; omega
  rw [show ov + BitVec.ofNat 64 (8 * c.k) + 8 = ov + BitVec.ofNat 64 (8 * (c.k + 1)) by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega]
  iframe

/-- The `va_list`'s cursor invariant. -/
theorem va_pure {ap rsa ov : Addr} {c : VaCur} {dqr : DFrac} {pr : Perm} {dqa : DFrac} {pa : Perm}
    {R O : List (BitVec 64)} :
    vaAt ap rsa ov c dqr pr dqa pa R O ⊢ ⌜c.gp % 8 = 0 ∧ c.gp ≤ 48 ∧ c.fp % 16 = 0 ∧ 48 ≤ c.fp ∧ c.fp ≤ 176 ∧
      R.length = 22 ∧ c.k ≤ O.length⌝ ∗ vaAt ap rsa ov c dqr pr dqa pa R O := by
  unfold vaAt
  iintro ⟨%hv, H⟩
  isplitr; · ipureintro; exact hv
  isplitr; · ipureintro; exact hv
  iexact H

end SafeJIT.X86.Sep
