import SafeJIT.X86.Jit.XStart

/-!
# The code of the flushes of the pending stack slots

As on RV64 (`SafeJIT.Jit.Intf.VCode`, `SafeJIT.Jit.Intf.Snap`): the bytes of `materialize`,
`flushN`/`flushBelow` and of the deopt stub's `stubN` (from the snapshot `spb`/`spk`/`spa`), the
snapshot taken by `snapN`, and the stub's materialization of a snapshot as a flush.
-/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

/-- The bytes of `materialize k kind a` (with `nl` locals). -/
def xjMatB (nl : Nat) (k : Int) (kind : Nat) (a : BitVec 64) : List (BitVec 8) :=
  if kind = P_REG then stB R_SLOTS ((nl + k) * 8) (preg k.toNat)
  else if kind = P_LOCAL ∧ a.toNat < NLREG then stB R_SLOTS ((nl + k) * 8) (locReg a.toNat)
  else (if kind = P_LOCAL then ldB T1 R_SLOTS (localOff a.toNat) else xjLiB T1 (constVal a).toInt) ++
    stB R_SLOTS ((nl + k) * 8) T1

theorem xjexec_materialize (k : Int) (kind : Nat) (a : BitVec 64) (i : JIn) (s : JS) :
    jexec (materialize k kind a) i s = ((), { s with buf := s.buf ++ xjMatB i.fc.nlocals k kind a }) := by
  unfold materialize xjMatB stackOff loadConst
  by_cases h1 : kind = P_REG
  · simp [h1, jexec_bind]
  by_cases h2 : kind = P_LOCAL ∧ a.toNat < NLREG
  · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]; simp [jexec_bind]
  rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
  by_cases h3 : kind = P_LOCAL
  · simp [h3, jexec_bind]
  · simp [h3, jexec_bind, xjexec_LI]

/-- The bytes of `flushN k c` with the pending kinds `pk` and arguments `pa`. -/
def xjFlushB (nl : Nat) (pk : List Nat) (pa : List (BitVec 64)) : Nat → Nat → List (BitVec 8)
  | _, 0 => []
  | k, c + 1 => xjMatB nl k (pk.getD k 0) (pa.getD k 0) ++ xjFlushB nl pk pa (k + 1) c

/-- The bytes of `stubN k c` with the snapshot `spb`/`spk`/`spa`. -/
def xjStubMB (nl spb : Nat) (spk : List Nat) (spa : List (BitVec 64)) : Nat → Nat → List (BitVec 8)
  | _, 0 => []
  | k, c + 1 => xjMatB nl k (spk.getD (k - spb) 0) (spa.getD (k - spb) 0) ++ xjStubMB nl spb spk spa (k + 1) c

theorem xjexec_flushN (i : JIn) (k c : Nat) (s : JS) :
    jexec (flushN k c) i s = ((), { s with buf := s.buf ++ xjFlushB i.fc.nlocals s.pkind s.parg k c }) := by
  induction c generalizing k s with
  | zero => simp [flushN, xjFlushB]
  | succ c ih =>
    simp only [flushN, xjFlushB, jexec_bind, jexec_get]
    rw [xjexec_materialize]; dsimp only
    rw [ih]; simp

theorem xjexec_stubN (i : JIn) (k c : Nat) (s : JS) :
    jexec (stubN k c) i s = ((), { s with buf := s.buf ++ xjStubMB i.fc.nlocals s.spb s.spk s.spa k c }) := by
  induction c generalizing k s with
  | zero => simp [stubN, xjStubMB]
  | succ c ih =>
    simp only [stubN, xjStubMB, jexec_bind, jexec_get]
    rw [xjexec_materialize]; dsimp only
    rw [ih]; simp

theorem xjexec_flushBelow (i : JIn) (n : Int) (s : JS) :
    jexec (flushBelow n) i s =
      ((), { s with buf := s.buf ++ xjFlushB i.fc.nlocals s.pkind s.parg s.pb (min (n - s.pb).toNat NPOOL),
                    pb := if (s.pb : Int) < n then n.toNat else s.pb }) := by
  simp only [flushBelow, jexec_bind, jexec_get]
  rw [xjexec_flushN]; dsimp only
  by_cases h : (s.pb : Int) < n
  · simp [h, xjexec_modifyS]
  · simp [h]

/-- The snapshot list after `snapN k c` (from the pending list `f`, pending base `pb`). -/
def xjSnapL {α} (f : List α) (d : α) (pb : Nat) : Nat → Nat → List α → List α
  | _, 0, l => l
  | k, c + 1, l => xjSnapL f d pb (k + 1) c (l.set (k - pb) (f.getD k d))

theorem xjexec_snapN (i : JIn) (k c : Nat) (s : JS) :
    jexec (snapN k c) i s = ((), { s with spk := xjSnapL s.pkind 0 s.pb k c s.spk,
                                          spa := xjSnapL s.parg 0 s.pb k c s.spa }) := by
  induction c generalizing k s with
  | zero => rfl
  | succ c ih =>
    simp only [snapN, jexec_bind, xjexec_modifyS]
    rw [ih]; rfl

theorem xjSnapL_length {α} (f : List α) (d : α) (pb k c : Nat) (l : List α) :
    (xjSnapL f d pb k c l).length = l.length := by
  induction c generalizing k l with
  | zero => rfl
  | succ c ih => simp [xjSnapL, ih]

theorem xjSnapL_getD {α} (f : List α) (d : α) (pb k c : Nat) (l : List α) (hk : pb ≤ k)
    (hl : k - pb + c ≤ l.length) (j : Nat) (hj1 : k ≤ j) (hj2 : j < k + c) :
    (xjSnapL f d pb k c l).getD (j - pb) d = f.getD j d := by
  induction c generalizing k l with
  | zero => omega
  | succ c ih =>
    simp only [xjSnapL]
    by_cases hjk : j = k
    · subst hjk
      have keep : ∀ (c : Nat) (k' : Nat) (l' : List α), j < k' →
          (xjSnapL f d pb k' c l').getD (j - pb) d = l'.getD (j - pb) d := by
        intro c; induction c with
        | zero => intro _ _ _; rfl
        | succ c ih2 =>
          intro k' l' hk'
          simp only [xjSnapL]; rw [ih2 _ _ (by omega)]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
          rw [if_neg (by omega)]
      rw [keep _ _ _ (by omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
      rw [if_pos trivial, if_pos (by omega)]; rfl
    · exact ih (k + 1) _ (by omega) (by simp; omega) (by omega) (by omega)

/-- The stub's materialization of a snapshot of the pending slots is their flush. -/
theorem xjStubMB_eq_flushB (nl spb : Nat) (spk pk : List Nat) (spa pa : List (BitVec 64)) (k c : Nat)
    (hk : spb ≤ k)
    (h1 : ∀ j, k ≤ j → j < k + c → spk.getD (j - spb) 0 = pk.getD j 0)
    (h2 : ∀ j, k ≤ j → j < k + c → spa.getD (j - spb) 0 = pa.getD j 0) :
    xjStubMB nl spb spk spa k c = xjFlushB nl pk pa k c := by
  induction c generalizing k with
  | zero => rfl
  | succ c ih =>
    simp only [xjStubMB, xjFlushB]
    rw [h1 k (by omega) (by omega), h2 k (by omega) (by omega),
      ih (k + 1) (by omega) (fun j a b => h1 j (by omega) (by omega))
        (fun j a b => h2 j (by omega) (by omega))]

/-- The clamped count of top slots the op can take pending. -/
def xjKeepC (k : Int) : Int :=
  if (if k < 0 then 0 else k) > ((NPOOL - 2 : Nat) : Int) then ((NPOOL - 2 : Nat) : Int)
  else if k < 0 then 0 else k

theorem xjKeepC_nonneg (k : Int) : 0 ≤ xjKeepC k := by
  unfold xjKeepC; simp only [NPOOL]; repeat' split
  all_goals omega

theorem xjKeepC_le (k : Int) : xjKeepC k ≤ 2 := by
  unfold xjKeepC; simp only [NPOOL]; repeat' split
  all_goals omega

theorem xjexec_map_get {α} (g : JS → α) (i : JIn) (s : JS) : jexec (g <$> get) i s = (g s, s) := rfl

theorem xjexec_virtKeep (pc op : Nat) (d : Int) (i : JIn) (s : JS) :
    (jexec (virtKeep pc op d) i s).2 = s := by
  simp only [virtKeep, jexec_bind, stypeAt]
  rw [jexec_read]
  repeat' split
  all_goals first | rfl | simp [jexec_bind, jexec_get, xjexec_map_get]

end SafeJIT.X86.Jit
