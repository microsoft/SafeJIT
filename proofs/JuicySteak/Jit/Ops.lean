import JuicySteak.Jit.Em

/-!
# The resources of JIT code: frame access and type facts

Access to the VM frame (`vstk`, the free slots above it, the globals) through `jRes`, and how
the compiler's type facts (`tyOk`) follow the frame updates of the emitted code.
-/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem ofNat8_succ (n : Nat) : BitVec.ofNat 64 (8 * n) + 8 = BitVec.ofNat 64 (8 * (n + 1)) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

section
variable [G : JuicyGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP}

/-- Open the VM frame of `jRes`. -/
theorem jRes_frame {ls st : List (BitVec 64)} :
    jRes ε Φ ls st ⊢ ⌜ls.length + st.length ≤ ε.N⌝ ∗ vstk ε.a (ls ++ st) ∗
      slots (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (ε.N - (ls.length + st.length)) ∗
      (∀ ls' st', ⌜ls'.length + st'.length ≤ ε.N⌝ -∗ vstk ε.a (ls' ++ st') -∗
        slots (ε.a + BitVec.ofNat 64 (8 * (ls'.length + st'.length))) (ε.N - (ls'.length + st'.length)) -∗
        jRes ε Φ ls' st') := by
  unfold jRes
  iintro ⟨%h, Hw, Hs, F0, F8, F16, F24, Hv, Hsl, HW, HK⟩
  isplitl []; · ipureintro; exact h
  iframe Hv Hsl
  iintro %ls' %st' %h' Hv Hsl
  isplitl []; · ipureintro; exact h'
  iframe

/-- Open the globals of `jRes`. -/
theorem jRes_globals {ls st : List (BitVec 64)} :
    jRes ε Φ ls st ⊢ globalsInv ∗ (globalsInv -∗ jRes ε Φ ls st) := by
  unfold jRes vmWorld
  iintro ⟨%h, Hw, Hs, F0, F8, F16, F24, Hv, Hsl, ⟨HW, HG, HJ, HD⟩, HK⟩
  iframe HG
  iintro HG
  isplitl []; · ipureintro; exact h
  iframe

/-- Read entry `j` of the frame (locals, then the operand stack). -/
theorem jRes_get {ls st : List (BitVec 64)} (j : Nat) (h : j < (ls ++ st).length) :
    jRes ε Φ ls st ⊢ ptsN (ε.a + BitVec.ofNat 64 (8 * j)) (.own 1) rwPerm 8 (ls ++ st)[j] ∗
      □ valOk (ls ++ st)[j] ∗
      (ptsN (ε.a + BitVec.ofNat 64 (8 * j)) (.own 1) rwPerm 8 (ls ++ st)[j] -∗ jRes ε Φ ls st) := by
  iintro R
  ihave ⟨%hN, Hv, Hsl, Hcl⟩ := jRes_frame $$ R
  ihave ⟨Hp, #Hok, Hv⟩ := vstk_read (ls ++ st) j h $$ Hv
  iframe Hp; isplitr; · iexact Hok
  iintro Hp
  ihave Hv := Hv $$ Hp
  iapply Hcl $$ %ls %st %hN Hv Hsl

/-- Write entry `j` of the frame. -/
theorem jRes_set {ls st : List (BitVec 64)} (j : Nat) (h : j < (ls ++ st).length) :
    jRes ε Φ ls st ⊢ ptsN (ε.a + BitVec.ofNat 64 (8 * j)) (.own 1) rwPerm 8 (ls ++ st)[j] ∗
      (∀ w ls' st', ⌜ls' ++ st' = (ls ++ st).set j w ∧ ls'.length = ls.length⌝ -∗
        ptsN (ε.a + BitVec.ofNat 64 (8 * j)) (.own 1) rwPerm 8 w -∗ □ valOk w -∗ jRes ε Φ ls' st') := by
  iintro R
  ihave ⟨%hN, Hv, Hsl, Hcl⟩ := jRes_frame $$ R
  ihave ⟨Hp, -, Hv⟩ := vstk_get (ls ++ st) j ε.a h $$ Hv
  iframe Hp
  iintro %w %ls' %st' %he Hp #Hw
  ihave Hv := Hv $$ %w Hp Hw
  have hl : ls'.length + st'.length = ls.length + st.length := by
    have := congrArg List.length he.1; simp at this; omega
  have tv : vstk ε.a ((ls ++ st).set j w) ⊢ vstk ε.a (ls' ++ st') := by rw [he.1]
  have ts : slots (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (ε.N - (ls.length + st.length)) ⊢
      slots (ε.a + BitVec.ofNat 64 (8 * (ls'.length + st'.length))) (ε.N - (ls'.length + st'.length)) := by
    rw [hl]
  ihave Hv := tv $$ Hv
  ihave Hsl := ts $$ Hsl
  iapply Hcl $$ %ls' %st' %(by omega) Hv Hsl

/-- Write entry `k` of the operand stack. -/
theorem jRes_setS {ls st : List (BitVec 64)} (k : Nat) (h : k < st.length) :
    jRes ε Φ ls st ⊢ ptsN (ε.a + BitVec.ofNat 64 (8 * (ls.length + k))) (.own 1) rwPerm 8 st[k] ∗
      (∀ w, ptsN (ε.a + BitVec.ofNat 64 (8 * (ls.length + k))) (.own 1) rwPerm 8 w -∗ □ valOk w -∗
        jRes ε Φ ls (st.set k w)) := by
  have h' : ls.length + k < (ls ++ st).length := by simp; omega
  have e : (ls ++ st)[ls.length + k] = st[k] := by
    rw [List.getElem_append_right (by omega)]; simp
  iintro R
  ihave ⟨Hp, Hcl⟩ := jRes_set (ls.length + k) h' $$ R
  rw [e]
  iframe Hp
  iintro %w Hp #Hw
  iapply Hcl $$ %w %ls %(st.set k w) %⟨by rw [List.set_append_right _ _ (by omega)]; simp, rfl⟩ Hp Hw

/-- Write local `j`. -/
theorem jRes_setL {ls st : List (BitVec 64)} (j : Nat) (h : j < ls.length) :
    jRes ε Φ ls st ⊢ ptsN (ε.a + BitVec.ofNat 64 (8 * j)) (.own 1) rwPerm 8 ls[j] ∗
      (∀ w, ptsN (ε.a + BitVec.ofNat 64 (8 * j)) (.own 1) rwPerm 8 w -∗ □ valOk w -∗
        jRes ε Φ (ls.set j w) st) := by
  have h' : j < (ls ++ st).length := by simp; omega
  have e : (ls ++ st)[j] = ls[j] := List.getElem_append_left h
  iintro R
  ihave ⟨Hp, Hcl⟩ := jRes_set j h' $$ R
  rw [e]
  iframe Hp
  iintro %w Hp #Hw
  iapply Hcl $$ %w %(ls.set j w) %st %⟨by rw [List.set_append_left _ _ h], by simp⟩ Hp Hw

/-- Push onto the operand stack. -/
theorem jRes_push {ls st : List (BitVec 64)} (h : ls.length + st.length < ε.N) :
    jRes ε Φ ls st ⊢ (∃ w0 : BitVec 64, ptsN (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (.own 1) rwPerm 8 w0) ∗
      (∀ w, ptsN (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (.own 1) rwPerm 8 w -∗ □ valOk w -∗
        jRes ε Φ ls (st ++ [w])) := by
  iintro R
  ihave ⟨%hN, Hv, Hsl, Hcl⟩ := jRes_frame $$ R
  rw [show ε.N - (ls.length + st.length) = (ε.N - (ls.length + st.length + 1)) + 1 by omega]
  ihave ⟨Hp, Hsl⟩ := slots_succ.1 $$ Hsl
  iframe Hp
  iintro %w Hp #Hw
  ihave Hv := vstk_push (a := ε.a) (vs := ls ++ st) (v := w)
    (b := ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (by simp) $$ [Hv Hp]
  · iframe; iexact Hw
  have tv : vstk ε.a (ls ++ st ++ [w]) ⊢ vstk ε.a (ls ++ (st ++ [w])) := by rw [List.append_assoc]
  have ts : slots (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) + 8) (ε.N - (ls.length + st.length + 1)) ⊢
      slots (ε.a + BitVec.ofNat 64 (8 * (ls.length + (st ++ [w]).length))) (ε.N - (ls.length + (st ++ [w]).length)) := by
    simp only [List.length_append, List.length_singleton, ← Nat.add_assoc]
    rw [BitVec.add_assoc, ofNat8_succ]
  ihave Hv := tv $$ Hv
  ihave Hsl := ts $$ Hsl
  iapply Hcl $$ %ls %(st ++ [w]) %(by simp; omega) Hv Hsl

/-- Pop the operand stack. -/
theorem jRes_pop {ls st : List (BitVec 64)} {v : BitVec 64} :
    jRes ε Φ ls (st ++ [v]) ⊢ jRes ε Φ ls st := by
  iintro R
  ihave ⟨%hN, Hv, Hsl, Hcl⟩ := jRes_frame $$ R
  have tv : vstk ε.a (ls ++ (st ++ [v])) ⊢ vstk ε.a (ls ++ st ++ [v]) := by rw [List.append_assoc]
  ihave Hv := tv $$ Hv
  ihave ⟨Hv, Hp, -⟩ := vstk_pop (a := ε.a) (vs := ls ++ st) (v := v)
    (b := ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (by simp) $$ Hv
  simp only [List.length_append, List.length_singleton] at hN
  have ts : slots (ε.a + BitVec.ofNat 64 (8 * (ls.length + (st ++ [v]).length))) (ε.N - (ls.length + (st ++ [v]).length)) ⊢
      slots (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) + 8) (ε.N - (ls.length + (st.length + 1))) := by
    simp only [List.length_append, List.length_singleton, ← Nat.add_assoc]
    rw [BitVec.add_assoc, ofNat8_succ]
  ihave Hsl := ts $$ Hsl
  iapply Hcl $$ %ls %st %(by omega) Hv
  rw [show ε.N - (ls.length + st.length) = (ε.N - (ls.length + (st.length + 1))) + 1 by omega]
  iapply slots_succ.2
  isplitl [Hp]; · iexists v; iexact Hp
  iexact Hsl

end

/-! ## Type facts -/

/-- `(t, v)` is a type fact already known in `tyOk s ls st` (or trivial). -/
def Wit (s : JS) (ls st : List (BitVec 64)) (t : Nat) (v : BitVec 64) : Prop :=
  t = AT_UNKNOWN ∨ (∃ k, st[k]? = some v ∧ s.stype.getD k 0 = t) ∨
    (∃ j, ls[j]? = some v ∧ s.ltype.getD j 0 = t)

/-- The stack sources of `s` agree with `ls`/`st`. -/
def SrcOk (s : JS) (ls st : List (BitVec 64)) : Prop :=
  ∀ k < st.length, 0 ≤ s.ssrc.getD k (-1) → st[k]? = ls[(s.ssrc.getD k (-1)).toNat]?

section
variable [G : JuicyGS] [HG : HeapGS]

theorem tyV_unknown {v : BitVec 64} : ⊢ tyV (G := G) (HG := HG) AT_UNKNOWN v := by
  unfold tyV; simp [AT_UNKNOWN, AT_ARRAY, AT_BOOL]; iintro; ipureintro; trivial

theorem tyOk_src {s : JS} {ls st} : tyOk (G := G) (HG := HG) s ls st ⊢ ⌜SrcOk s ls st⌝ := by
  unfold tyOk; iintro ⟨%h, -, -⟩; ipureintro; exact h

/-- Transfer the type facts to a new compiler state and frame, adding the fact `tyV t w`. -/
theorem tyOk_mono {s s' : JS} {ls ls' st st' : List (BitVec 64)} (t : Nat) (w : BitVec 64)
    (hsrc : SrcOk s' ls' st')
    (hst : ∀ k v, st'[k]? = some v → Wit s ls st (s'.stype.getD k 0) v ∨ (s'.stype.getD k 0 = t ∧ v = w))
    (hls : ∀ j v, ls'[j]? = some v → Wit s ls st (s'.ltype.getD j 0) v ∨ (s'.ltype.getD j 0 = t ∧ v = w)) :
    tyOk (G := G) (HG := HG) s ls st ∗ tyV t w ⊢ tyOk s' ls' st' := by
  have key : ∀ t' v, Wit s ls st t' v ∨ (t' = t ∧ v = w) →
      tyOk (G := G) (HG := HG) s ls st ∗ tyV t w ⊢ tyV t' v := by
    intro t' v h
    unfold tyOk
    iintro ⟨⟨-, #Hst, #Hls⟩, #Hw⟩
    rcases h with (rfl | ⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨rfl, rfl⟩
    · iapply tyV_unknown
    · iapply Hst $$ %k %v %hk
    · iapply Hls $$ %j %v %hj
    · iexact Hw
  have k1 : tyOk (G := G) (HG := HG) s ls st ∗ tyV t w ⊢
      □ (∀ k v, ⌜st'[k]? = some v⌝ → tyV (s'.stype.getD k 0) v) := by
    iintro #H; imodintro; iintro %k %v %h; iapply (key _ _ (hst k v h)) $$ H
  have k2 : tyOk (G := G) (HG := HG) s ls st ∗ tyV t w ⊢
      □ (∀ j v, ⌜ls'[j]? = some v⌝ → tyV (s'.ltype.getD j 0) v) := by
    iintro #H; imodintro; iintro %j %v %h; iapply (key _ _ (hls j v h)) $$ H
  iintro #H
  ihave #H1 := k1 $$ H
  ihave #H2 := k2 $$ H
  unfold tyOk
  isplitl []; · ipureintro; exact hsrc
  iframe H1 H2

theorem tyOk_mono0 {s s' : JS} {ls ls' st st' : List (BitVec 64)}
    (hsrc : SrcOk s' ls' st')
    (hst : ∀ k v, st'[k]? = some v → Wit s ls st (s'.stype.getD k 0) v)
    (hls : ∀ j v, ls'[j]? = some v → Wit s ls st (s'.ltype.getD j 0) v) :
    tyOk (G := G) (HG := HG) s ls st ⊢ tyOk s' ls' st' := by
  iintro #H
  iapply (tyOk_mono AT_UNKNOWN 0 hsrc (fun k v h => .inl (hst k v h)) (fun j v h => .inl (hls j v h)))
  iframe H; iapply tyV_unknown

end

theorem getD_set_self {α} (l : List α) (k : Nat) (x d : α) :
    (l.set k x).getD k d = x ∨ (l.set k x).getD k d = d := by
  by_cases h : k < l.length <;> simp [List.getD_eq_getElem?_getD, h]

/-! ## Straight-line code -/

/-- `s'` only appends code to `s` (and changes the type facts). -/
theorem Ext.app {s s' : JS} (hs : StW s) (hb : s.buf <+: s'.buf) (hp : s'.pcMap = s.pcMap)
    (hd : s'.deoptExit = s.deoptExit) (he : s'.epilogue = s.epilogue) (hf : s'.fix = s.fix)
    (hfl : s'.failed = s.failed) (hg : s'.guards = s.guards) : Ext s s' := by
  have hl := hb.length_le
  refine ⟨⟨hb, List.nil_prefix, by simp [snapE, hp], hd, he, by rw [hf]; exact List.prefix_refl _,
    ⟨fun f h => Nat.lt_of_lt_of_le (hs.1.1 f (hf ▸ h)) hl, hf ▸ hs.1.2.1, by simp [snapE, hf]⟩,
    fun h => hfl.trans h⟩, by rw [hg]; exact List.prefix_refl _, by simp [snapE, hg],
    fun g h => Nat.lt_of_lt_of_le (hs.2 g (hg ▸ h)) hl⟩

theorem StW.app {s s' : JS} (hs : StW s) (hb : s.buf <+: s'.buf) (hf : s'.fix = s.fix)
    (hg : s'.guards = s.guards) : StW s' :=
  ⟨⟨fun f h => Nat.lt_of_lt_of_le (hs.1.1 f (hf ▸ h)) hb.length_le, hf ▸ hs.1.2.1, by simp⟩,
    fun g h => Nat.lt_of_lt_of_le (hs.2 g (hg ▸ h)) hb.length_le⟩

/-- Split the code facts at an intermediate state that only appended code. -/
theorem CF.mid {i : JIn} {q : Nat} {s s1 s2 : JS} (hs1 : StW s1) (h0 : s.buf.length ≤ s1.buf.length)
    (hb : s1.buf <+: s2.buf) (hp : s2.pcMap = s1.pcMap) (hd : s2.deoptExit = s1.deoptExit)
    (he : s2.epilogue = s1.epilogue) (hf : s2.fix = s1.fix) (hfl : s2.failed = s1.failed)
    (hg : s2.guards = s1.guards) (hc : CF i q s s2) : CF i q s s1 ∧ CF i q s1 s2 :=
  CF.split h0 (Ext.app hs1 hb hp hd he hf hfl hg) hc

theorem stackOff_exec (k : Int) (i : JIn) (s : JS) :
    exec (stackOff k) i s = (((i.fc.nlocals : Int) + k) * 8, s) := rfl

/-! ## Type facts of pushes -/

theorem wit_push {s s' : JS} {ls st : List (BitVec 64)} {v : BitVec 64} {t : Nat}
    (hT : s'.stype = s.stype.set st.length t) :
    ∀ k v', (st ++ [v])[k]? = some v' →
      Wit s ls st (s'.stype.getD k 0) v' ∨ (s'.stype.getD k 0 = t ∧ v' = v) := by
  intro k v' h
  rw [hT]
  rcases Nat.lt_trichotomy k st.length with hk | rfl | hk
  · rw [List.getElem?_append_left hk] at h
    left; right; left
    refine ⟨k, h, ?_⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_set, (Nat.ne_of_lt hk).symm]
  · simp at h; subst h
    rcases getD_set_self s.stype st.length t 0 with e | e <;> rw [e]
    · right; exact ⟨rfl, rfl⟩
    · left; left; rfl
  · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h

theorem src_push {s s' : JS} {ls st : List (BitVec 64)} {v : BitVec 64} {r : Int}
    (hS : s'.ssrc = s.ssrc.set st.length r) (hr : 0 ≤ r → ls[r.toNat]? = some v)
    (h : SrcOk s ls st) : SrcOk s' ls (st ++ [v]) := by
  intro k hk h0
  rw [hS] at h0 ⊢
  simp only [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_or_ge k st.length with hk' | hk'
  · have e : (s.ssrc.set st.length r).getD k (-1) = s.ssrc.getD k (-1) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_set, (Nat.ne_of_lt hk').symm]
    rw [e] at h0 ⊢
    rw [List.getElem?_append_left hk']; exact h k hk' h0
  · have hk2 : k = st.length := by omega
    subst hk2
    rcases getD_set_self s.ssrc st.length r (-1) with e | e <;> rw [e] at h0 ⊢
    · simp; exact (hr h0).symm
    · omega

theorem wit_keepL {s s' : JS} {ls st : List (BitVec 64)} (hL : s'.ltype = s.ltype) :
    ∀ j v, ls[j]? = some v → Wit s ls st (s'.ltype.getD j 0) v := by
  intro j v h; rw [hL]; right; right; exact ⟨j, h, rfl⟩

section
variable [G : JuicyGS] [HG : HeapGS]

theorem tyOk_getL {s : JS} {ls st : List (BitVec 64)} {j : Nat} {v : BitVec 64} (h : ls[j]? = some v) :
    tyOk (G := G) (HG := HG) s ls st ⊢ tyV (s.ltype.getD j 0) v := by
  unfold tyOk; iintro ⟨-, -, #H⟩; iapply H $$ %j %v %h

theorem tyOk_getS {s : JS} {ls st : List (BitVec 64)} {k : Nat} {v : BitVec 64} (h : st[k]? = some v) :
    tyOk (G := G) (HG := HG) s ls st ⊢ tyV (s.stype.getD k 0) v := by
  unfold tyOk; iintro ⟨-, #H, -⟩; iapply H $$ %k %v %h

end

/-! ## The continuation of an instruction's code -/

theorem RegsOk.scr {ε : JEnv} {x : Nat → BitVec 64} (h : RegsOk ε x) (b : Nat) (off : Int) :
    RegsOk ε (scr x b off) := by
  unfold JuicySteak.Jit.scr; split
  · exact h
  · exact h.upd (by decide) _

section
variable [G : JuicyGS] [HG : HeapGS]

/-- Falling through to the end `s` of the instruction's code with `n` stack entries. -/
def KF (ε : JEnv) (Φ : Byte → IP) (s : JS) (n : Nat) : IP := iprop(
  ∀ (x f : Nat → BitVec 64) (ls st : List (BitVec 64)),
    ⌜RegsOk ε x ∧ FKeep ε.f0 f ∧ ls.length = ε.i.fc.nlocals ∧ st.length = n⌝ -∗
    tyOk s ls st -∗ jRes ε Φ ls st -∗ ▷ VC -∗
    WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }})

theorem jCtx_frm {ε : JEnv} {Φ : Byte → IP} :
    jCtx ε Φ ⊢ ⌜ε.i.fc.nlocals + ε.i.fc.maxStack ≤ ε.N ∧ ε.a.toNat % 8 = 0 ∧
      ε.a.toNat + 8 * ε.N < 2 ^ 64 ∧ ε.i.globals = globalsAddr ∧ ε.i.fc.nlocals ≤ 65535 ∧
      ε.i.fc.maxStack ≤ 30001⌝ := by
  iintro #H
  ihave %hp := jCtx_pure $$ H
  unfold jCtx; icases H with ⟨%hc, -⟩; ipureintro
  obtain ⟨-, hfc, -, -, -, hg, hN, ha, hE, -⟩ := hc
  obtain ⟨-, hfc', hwf, -⟩ := hp
  exact ⟨hfc ▸ hN, ha, hE ▸ ε.E.isLt, hg, hfc' ▸ hwf.2.2.1, hfc' ▸ hwf.2.2.2.1⟩

theorem ofInt_off (n : Nat) : BitVec.ofInt 64 ((n : Int) * 8) = BitVec.ofNat 64 (8 * n) := by
  rw [show (n : Int) * 8 = ((8 * n : Nat) : Int) by push_cast; omega, BitVec.ofInt_natCast]

theorem exec_GET_LOCAL (pc d : Nat) (i : JIn) (s : JS) (o1 : -2^63 ≤ localOff (i.fc.u16 (pc+1)))
    (o2 : localOff (i.fc.u16 (pc+1)) < 2^63)
    (o3 : -2^63 ≤ ((i.fc.nlocals : Int) + d) * 8) (o4 : ((i.fc.nlocals : Int) + d) * 8 < 2^63) :
    exec (genInsn pc Op.GET_LOCAL d) i s = (0, { s with
      buf := s.buf ++ ldxCode T0 S1 (localOff (i.fc.u16 (pc+1))) ++ sdxCode T0 S1 (((i.fc.nlocals : Int) + d) * 8),
      stype := s.stype.set d (s.ltype.getD (i.fc.u16 (pc+1)) 0), ssrc := s.ssrc.set d (i.fc.u16 (pc+1)) }) := by
  simp +decide [genInsn, exec_bind, exec_map, stackOff_exec,
    exec_LDX (show T0 < 32 by decide) (show S1 < 32 by decide) _ o1 o2,
    exec_SDX (show T0 < 32 by decide) (show S1 < 32 by decide) _ o3 o4]

theorem wp_GET_LOCAL {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)}
    {pc q : Nat} {s : JS} (hr : RegsOk ε x) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hj : ε.i.fc.u16 (pc + 1) < ls.length) (hms : st.length < ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc Op.GET_LOCAL st.length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc Op.GET_LOCAL st.length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls st -∗ jRes ε Φ ls st -∗ ▷ VC -∗ WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  ihave #Hc := jCtx_code $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have hN : ls.length + st.length < ε.N := by omega
  generalize hjd : ε.i.fc.u16 (pc + 1) = j at hj hc ⊢
  have hN61 : ε.N < 2 ^ 61 := by omega
  have o1 : -2^63 ≤ localOff j := by simp only [localOff]; omega
  have o2 : localOff j < 2^63 := by simp only [localOff]; omega
  have o3 : -2^63 ≤ ((ε.i.fc.nlocals : Int) + st.length) * 8 := by omega
  have o4 : ((ε.i.fc.nlocals : Int) + st.length) * 8 < 2^63 := by omega
  rw [exec_GET_LOCAL pc st.length ε.i s (hjd ▸ o1) (hjd ▸ o2) o3 o4, hjd] at hc ⊢
  obtain ⟨c1, c2⟩ := CF.mid (s := s) (s1 := { s with buf := s.buf ++ ldxCode T0 S1 (localOff j) })
    (StW.app hs (List.prefix_append _ _) rfl rfl) (by simp) (by exact List.prefix_append _ _)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) hc
  obtain ⟨c2, -⟩ := CF.mid
    (s1 := { s with buf := s.buf ++ ldxCode T0 S1 (localOff j) ++ sdxCode T0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) })
    (StW.app hs (by rw [List.append_assoc]; exact List.prefix_append _ _) rfl rfl) (by simp)
    (by exact List.prefix_refl _)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) c2
  have hj' : j < (ls ++ st).length := by simp; omega
  ihave ⟨Hp, #Hok, Hcl⟩ := jRes_get j hj' $$ R
  have ha : x S1 + BitVec.ofInt 64 (localOff j) = ε.a + BitVec.ofNat 64 (8 * j) := by
    rw [hr.2.2.1, localOff, ofInt_off]
  iapply (wp_LDX (rd := T0) (base := S1) (s := s) (by decide) (by decide) (by decide) o1 o2 hr.1 hs
    (by rw [exec_LDX (by decide) (by decide) _ o1 o2]; exact c1) ha (by bv_omega) (by decide)) $$ Hc Hp
  iintro !> Hp
  ihave R := Hcl $$ Hp
  ihave %hsrc := tyOk_src $$ Ht
  have hvj : (ls ++ st)[j] = ls[j] := List.getElem_append_left hj
  have hlj : ls[j]? = some (ls ++ st)[j] := by rw [hvj]; exact List.getElem?_eq_getElem hj
  ihave #Hty := tyOk_getL (st := st) hlj $$ Ht
  rw [exec_LDX (by decide) (by decide) _ o1 o2]
  have hr1 : RegsOk ε (updX (scr x S1 (localOff j)) T0 (ls ++ st)[j]) := (hr.scr _ _).upd (by decide) _
  ihave ⟨⟨%w0, Hp⟩, Hcl⟩ := jRes_push hN $$ R
  have ha2 : updX (scr x S1 (localOff j)) T0 (ls ++ st)[j] S1 +
      BitVec.ofInt 64 (((ε.i.fc.nlocals : Int) + st.length) * 8) =
      ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := by
    rw [hr1.2.2.1, show ((ε.i.fc.nlocals : Int) + st.length) = ((ls.length + st.length : Nat) : Int) by
      push_cast; omega, ofInt_off]
  iapply (wp_SDX (rd := T0) (base := S1) (s := { s with buf := s.buf ++ ldxCode T0 S1 (localOff j) })
    (by decide) (by decide) (by decide) (by decide) o3 o4 hr1.1 (StW.app hs (List.prefix_append _ _) rfl rfl)
    (by rw [exec_SDX (by decide) (by decide) _ o3 o4]; exact c2) ha2 (by bv_omega) (by decide) (by decide))
    $$ Hc Hp
  iintro !> Hp
  rw [updX_same _ _ _ (by decide)]
  ihave R := Hcl $$ %((ls ++ st)[j]) Hp Hok
  rw [exec_SDX (by decide) (by decide) _ o3 o4]
  unfold KF
  iapply K $$ %(scr (updX (scr x S1 (localOff j)) T0 (ls ++ st)[j]) S1 (((ε.i.fc.nlocals : Int) + st.length) * 8))
    %f %ls %(st ++ [(ls ++ st)[j]]) %⟨hr1.scr _ _, hf, hls, by simp⟩ [] R HV
  iapply (tyOk_mono (s := s) (s.ltype.getD j 0) ((ls ++ st)[j])
    (src_push (s := s) (r := (j : Int)) (by rfl) (fun _ => by simpa using hlj) hsrc)
    (wit_push (s := s) (by rfl)) (fun j' v h => .inl (wit_keepL (by rfl) j' v h)))
  iframe Ht Hty

end

end JuicySteak.Jit
