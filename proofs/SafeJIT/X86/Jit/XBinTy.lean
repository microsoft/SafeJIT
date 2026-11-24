import SafeJIT.X86.Jit.XBinIns

/-! # x86 JIT: type facts through an instruction's code

`XTk m`: `m` keeps the compiler's type information; `XTyW ls st s s1`: the type facts of `s1`
follow from those of `s` (the code only refines types to non-array ones, booleans only for boolean
values); `XTyM`: the code's type changes are justified. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The compiler's type information and pending state. -/
def xbTys (s : JS) : List Nat × List Int × List Nat × List Nat × List (BitVec 64) × Nat × Bool :=
  (s.stype, s.ssrc, s.ltype, s.pkind, s.parg, s.pb, s.virt)

/-- `m` keeps the type information and the pending state. -/
def XTk {α} (m : JM α) : Prop := ∀ i s, xbTys (jexec m i s).2 = xbTys s

theorem XTk.bind {α β} {m : JM α} {k : α → JM β} (h1 : XTk m) (h2 : ∀ a, XTk (k a)) : XTk (m >>= k) :=
  fun i s => by rw [jexec_bind, h2, h1]
theorem XTk.pure {α} (a : α) : XTk (Pure.pure a : JM α) := fun _ _ => rfl
theorem XTk.ite {α} {c : Prop} [Decidable c] {a b : JM α} (ha : XTk a) (hb : XTk b) :
    XTk (if c then a else b) := by split <;> assumption
theorem XTk.map {α β} {g : α → β} {m : JM α} (h : XTk m) : XTk (g <$> m) := fun i s => by
  rw [jexec_map]; exact h i s

theorem xtk_put8 (b : BitVec 8) : XTk (put8 b) := fun _ _ => rfl
theorem xtk_put32 (v : BitVec 32) : XTk (put32 v) := fun _ _ => by simp [xbTys]
theorem xtk_emit (pfx w opc reg : Nat) (mem : Bool) (rm : Nat) (disp : Int) :
    XTk (emit pfx w opc reg mem rm disp) := fun i s => by rw [jexec_emit]; rfl
theorem xtk_branchFwd (c : Option Nat) : XTk (branchFwd c) := fun i s => by
  cases c <;> simp [branchFwd, jexec_bind, xbTys, jexec_map, len]
theorem xtk_deoptIf (c : Option Nat) : XTk (deoptIf c) := fun i s => by
  simp only [deoptIf, jexec_bind, jexec_get]; split
  · simp [fail, xbTys]
  · simp only [jexec_bind, jexec_modify]; have := xtk_branchFwd c i s; simp_all [xbTys]
theorem xtk_jumpToPcIf (c : Option Nat) (t : Nat) : XTk (jumpToPcIf c t) := fun i s => by
  simp only [jumpToPcIf, jexec_bind, jexec_get, jexec_read]; split
  · have := xtk_branchFwd c i s; simp_all [patchTo, jexec_bind, xbTys]
  · simp only [jexec_bind, jexec_modify]; have := xtk_branchFwd c i s; simp_all [xbTys]
theorem xtk_patchHere (a : Nat) : XTk (patchHere a) := fun i s => by
  simp [patchHere, patchTo, jexec_bind, len, xbTys]
theorem xtk_stypeAt (k : Int) : XTk (stypeAt k) := fun i s => by simp [stypeAt, jexec_map]
theorem xtk_LI (d : Nat) (v : Int) : XTk (LI d v) := fun i s => by
  unfold LI; repeat' split
  all_goals simp [jexec_bind, put64, jexec_emit, xbTys]

theorem xtk_get : XTk (get : JM JS) := fun _ _ => rfl
theorem xtk_read : XTk (read : JM JIn) := fun _ _ => rfl
theorem xtk_emitAbs (w opc reg : Nat) (addr : BitVec 64) : XTk (emitAbs w opc reg addr) := by
  unfold emitAbs; dsimp only
  have h : XTk (put8 (BitVec.ofNat 8 opc) >>= fun _ => put8 (BitVec.ofNat 8 ((reg % 8) <<< 3 ||| RSP)) >>=
      fun _ => put8 0x25 >>= fun _ => put32 (addr.setWidth 32)) :=
    XTk.bind (xtk_put8 _) fun _ => XTk.bind (xtk_put8 _) fun _ => XTk.bind (xtk_put8 _) fun _ => xtk_put32 _
  split
  · exact XTk.bind (xtk_put8 _) fun _ => h
  · exact h
theorem xtk_spillN (l n : Nat) : XTk (spillN l n) := by
  induction n generalizing l with
  | zero => exact XTk.pure _
  | succ n ih => exact XTk.bind (xtk_emit _ _ _ _ _ _ _) fun _ => ih _
theorem xtk_fillN (l n : Nat) : XTk (fillN l n) := by
  induction n generalizing l with
  | zero => exact XTk.pure _
  | succ n ih => exact XTk.bind (xtk_emit _ _ _ _ _ _ _) fun _ => ih _
theorem xtk_nlreg : XTk nlreg := fun _ _ => rfl
theorem xtk_spillLocals : XTk spillLocals := XTk.bind xtk_nlreg fun _ => xtk_spillN _ _
theorem xtk_fillLocals : XTk fillLocals := XTk.bind xtk_nlreg fun _ => xtk_fillN _ _
theorem xtk_callHelper (h : Nat) : XTk (callHelper h) :=
  XTk.bind xtk_spillLocals fun _ => XTk.bind xtk_read fun _ => xtk_emitAbs _ _ _ _

theorem xtk_loadStack (r : Nat) (k : Int) : XTk (loadStack r k) := by
  unfold loadStack stackOff loadLocal loadConst
  exact XTk.bind xtk_get fun _ => XTk.ite (XTk.bind (XTk.bind xtk_read fun _ => XTk.pure _) fun _ => xtk_emit _ _ _ _ _ _ _)
    (XTk.ite (xtk_emit _ _ _ _ _ _ _) (XTk.ite (XTk.ite (xtk_emit _ _ _ _ _ _ _) (xtk_emit _ _ _ _ _ _ _)) (xtk_LI _ _)))

/-- Prove `XTk m` for a composite emitter. -/
macro "xtk" : tactic => `(tactic| repeat (with_reducible first
  | exact xtk_emit _ _ _ _ _ _ _ | exact xtk_put8 _ | exact xtk_put32 _ | exact xtk_deoptIf _
  | exact xtk_branchFwd _ | exact xtk_jumpToPcIf _ _ | exact xtk_patchHere _ | exact xtk_stypeAt _
  | exact xtk_loadStack _ _ | exact xtk_LI _ _ | exact XTk.pure _ | exact xtk_get | exact xtk_read
  | exact xtk_emitAbs _ _ _ _ | exact xtk_callHelper _ | exact xtk_spillLocals | exact xtk_fillLocals
  | apply XTk.bind | apply XTk.ite | apply XTk.map | intro _
  | (simp only [MOV, MOV32, ALU, ALUI, TEST, IMUL, IDIV, CQO, NEG, NOT, SHIFT_CL, SHIFTI, BTC, MOVSXD,
      SETCC, MOVZX8, MOVQ_XR, MOVQ_RX, ADDSD, MULSD, SUBSD, DIVSD, CVTSI2SD32, UCOMISD, tagOf, boxInt,
      boxBool, setBool, canonNan, jumpFwd, CALL_ABS, LOAD_ABS, STORE_ABS, put64])))

/-! ## Justified type changes -/

/-- The stack entries copied from locals are equal to them (the first fact of `xtyOk`). -/
def xbAl (ls st : List (BitVec 64)) (s : JS) : Prop :=
  ∀ k < st.length, 0 ≤ s.ssrc.getD k (-1) → st[k]? = ls[(s.ssrc.getD k (-1)).toNat]?

/-- A boolean value. -/
abbrev xbBool (v : BitVec 64) : Prop := v = V_TRUE ∨ v = V_FALSE

/-- The type facts of `s1` follow from those of `s`. -/
def XTyW (ls st : List (BitVec 64)) (s s1 : JS) : Prop :=
  (∀ k < st.length, 0 ≤ s1.ssrc.getD k (-1) → s1.ssrc.getD k (-1) = s.ssrc.getD k (-1)) ∧
  (∀ k v, st[k]? = some v → s1.stype.getD k 0 = s.stype.getD k 0 ∨
    (s1.stype.getD k 0 ≠ AT_ARRAY ∧ (s1.stype.getD k 0 = AT_BOOL → xbBool v))) ∧
  (∀ j v, ls[j]? = some v → s1.ltype.getD j 0 = s.ltype.getD j 0 ∨
    (s1.ltype.getD j 0 ≠ AT_ARRAY ∧ (s1.ltype.getD j 0 = AT_BOOL → xbBool v)))

theorem XTyW.refl (ls st : List (BitVec 64)) (s : JS) : XTyW ls st s s :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => .inl rfl, fun _ _ _ => .inl rfl⟩

theorem XTyW.of_tys {ls st : List (BitVec 64)} {s s1 : JS} (h : xbTys s1 = xbTys s) : XTyW ls st s s1 := by
  simp only [xbTys, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, -⟩ := h
  rw [XTyW, h1, h2, h3]; exact XTyW.refl ls st s

theorem XTyW.trans {ls st : List (BitVec 64)} {s s1 s2 : JS} (h1 : XTyW ls st s s1) (h2 : XTyW ls st s1 s2) :
    XTyW ls st s s2 := by
  refine ⟨fun k hk h => ?_, fun k v h => ?_, fun j v h => ?_⟩
  · rw [h2.1 k hk h]; rw [h2.1 k hk h] at h; exact h1.1 k hk h
  · rcases h2.2.1 k v h with e | e
    · rw [e]; exact h1.2.1 k v h
    · exact .inr e
  · rcases h2.2.2 j v h with e | e
    · rw [e]; exact h1.2.2 j v h
    · exact .inr e

theorem XTyW.al {ls st : List (BitVec 64)} {s s1 : JS} (h : XTyW ls st s s1) (ha : xbAl ls st s) :
    xbAl ls st s1 := fun k hk h0 => by
  have e := h.1 k hk h0; rw [e] at h0 ⊢; exact ha k hk h0

/-- The type changes of `m` are justified (for the locals `ls` and the stack `st`). -/
def XTyM {α} (ls st : List (BitVec 64)) (m : JM α) : Prop :=
  ∀ i s, xbAl ls st s → XTyW ls st s (jexec m i s).2

theorem XTyM.bind {α β} {ls st : List (BitVec 64)} {m : JM α} {k : α → JM β} (h1 : XTyM ls st m)
    (h2 : ∀ a, XTyM ls st (k a)) : XTyM ls st (m >>= k) := fun i s ha => by
  rw [jexec_bind]
  have w1 := h1 i s ha
  exact w1.trans (h2 _ i _ (w1.al ha))
theorem XTyM.ite {α} {ls st : List (BitVec 64)} {c : Prop} [Decidable c] {a b : JM α} (ha : XTyM ls st a)
    (hb : XTyM ls st b) : XTyM ls st (if c then a else b) := by split <;> assumption
theorem XTyM.of_tk {α} {ls st : List (BitVec 64)} {m : JM α} (h : XTk m) : XTyM ls st m :=
  fun i s _ => XTyW.of_tys (h i s)

theorem xb_getD_set {α} (l : List α) (k j : Nat) (a d : α) :
    (l.set k a).getD j d = if k = j ∧ k < l.length then a else l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h1 : k = j <;> by_cases h2 : k < l.length <;> simp_all
  split <;> simp_all

/-- Refining stack entry `k` (and its local) to the non-array type `t`, booleans only for
boolean values. -/
theorem xtym_refine {ls st : List (BitVec 64)} {k : Int} {t : Nat} (hk : k.toNat < st.length) (ht : t ≠ AT_ARRAY)
    (hb : t = AT_BOOL → ∀ v, st[k.toNat]? = some v → xbBool v) : XTyM ls st (refine k t) := by
  intro i s ha
  simp only [refine, jexec_bind, jexec_modify, jexec_get]
  have hst : ∀ j v, st[j]? = some v → (s.stype.set k.toNat t).getD j 0 = s.stype.getD j 0 ∨
      ((s.stype.set k.toNat t).getD j 0 ≠ AT_ARRAY ∧ ((s.stype.set k.toNat t).getD j 0 = AT_BOOL → xbBool v)) := by
    intro j v hv; rw [xb_getD_set]; split
    · rename_i h; obtain ⟨rfl, -⟩ := h; exact .inr ⟨ht, fun e => hb e v hv⟩
    · exact .inl rfl
  split
  · rename_i h0
    refine ⟨fun _ _ _ => rfl, hst, fun j v hv => ?_⟩
    simp only [jexec_modify]
    rw [xb_getD_set]; split
    · rename_i h; obtain ⟨rfl, -⟩ := h
      refine .inr ⟨ht, fun e => hb e v ?_⟩
      rw [ha k.toNat hk h0]; exact hv
    · exact .inl rfl
  · exact ⟨fun _ _ _ => rfl, hst, fun _ _ _ => .inl rfl⟩

theorem xtym_guardInt {ls st : List (BitVec 64)} (r : Nat) {k : Int} (hk : k.toNat < st.length) :
    XTyM ls st (guardInt r k) := by
  unfold guardInt
  refine XTyM.bind (XTyM.of_tk (xtk_stypeAt k)) fun t => ?_
  split
  · refine XTyM.bind (XTyM.of_tk (by xtk)) fun _ => ?_
    refine XTyM.bind (XTyM.of_tk (by xtk)) fun _ => ?_
    refine XTyM.bind (XTyM.of_tk (by xtk)) fun _ => ?_
    refine XTyM.bind (xtym_refine hk (by decide) (fun h => absurd h (by decide))) fun _ => ?_
    exact XTyM.of_tk (by xtk)
  · exact XTyM.of_tk (by xtk)

theorem xtym_guardBool {ls st : List (BitVec 64)} (r : Nat) {k : Int} (hk : k.toNat < st.length)
    (hb : ∀ v, st[k.toNat]? = some v → xbBool v) : XTyM ls st (guardBool r k) := by
  unfold guardBool
  refine XTyM.bind (XTyM.of_tk (xtk_stypeAt k)) fun t => ?_
  split
  · exact XTyM.of_tk (XTk.pure _)
  · refine XTyM.bind (XTyM.of_tk (by xtk)) fun _ => ?_
    refine XTyM.bind (XTyM.of_tk (by xtk)) fun _ => ?_
    refine XTyM.bind (XTyM.of_tk (by xtk)) fun _ => ?_
    refine XTyM.bind (XTyM.of_tk (by xtk)) fun _ => ?_
    exact xtym_refine hk (by decide) (fun _ => hb)

section
variable [G : EngineGS] [HG : HeapGS]

theorem xb_ty_al {s : JS} {ls st : List (BitVec 64)} : xtyOk s ls st ⊢ ⌜xbAl ls st s⌝ := by
  unfold xtyOk; iintro ⟨%h, -, -⟩; ipureintro; exact h

theorem xb_ty_bool {s : JS} {ls st : List (BitVec 64)} {k : Nat} {v : BitVec 64} (hv : st[k]? = some v) :
    xtyOk s ls st ⊢ ⌜s.stype.getD k 0 = AT_BOOL → xbBool v⌝ := by
  unfold xtyOk xtyV; iintro ⟨-, #Hs, -⟩
  ihave ⟨-, %h⟩ := Hs $$ %k %v %hv
  ipureintro; exact h

/-- Type facts carry over justified changes. -/
theorem xb_ty_W {s s1 : JS} {ls st : List (BitVec 64)} (h : XTyW ls st s s1) :
    xtyOk s ls st ⊢ xtyOk s1 ls st := by
  unfold xtyOk
  iintro ⟨%ha, #Hs, #Hl⟩
  isplitr
  · ipureintro; exact (h.al ha)
  isplitr
  · imodintro; iintro %k %v %hv
    rcases h.2.1 k v hv with e | ⟨e1, e2⟩
    · rw [e]; iapply Hs; ipureintro; exact hv
    · unfold xtyV; rw [if_neg e1]; isplitr
      · iempintro
      ipureintro; exact e2
  · imodintro; iintro %k %v %hv
    rcases h.2.2 k v hv with e | ⟨e1, e2⟩
    · rw [e]; iapply Hl; ipureintro; exact hv
    · unfold xtyV; rw [if_neg e1]; isplitr
      · iempintro
      ipureintro; exact e2

/-- Overwriting stack entry `k` (dropping the entries above it) with a value of the non-array
type `t`. -/
theorem xb_ty_store {s s' : JS} {ls st : List (BitVec 64)} {k t : Nat} {v : BitVec 64}
    (hk : k < st.length) (ht : t ≠ AT_ARRAY) (hb : t = AT_BOOL → xbBool v)
    (h1 : s'.stype = s.stype.set k t) (h2 : s'.ssrc = s.ssrc.set k (-1)) (h3 : s'.ltype = s.ltype) :
    xtyOk s ls st ⊢ xtyOk s' ls (st.take k ++ [v]) := by
  unfold xtyOk
  rw [h1, h2, h3]
  iintro ⟨%ha, #Hs, #Hl⟩
  isplitr
  · ipureintro
    intro j hj h0
    simp only [List.length_append, List.length_take, List.length_singleton] at hj
    rw [xb_getD_set] at h0 ⊢
    split at h0
    · simp at h0
    · rename_i hne
      have hjk : j < k := by
        rcases Nat.lt_or_ge j k with h | h
        · exact h
        · exfalso
          have e : j = k := by omega
          subst e
          by_cases hl : j < s.ssrc.length
          · exact hne ⟨rfl, hl⟩
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h0; simp at h0
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hjk, if_neg hne]
      exact ha j (by omega) h0
  isplitr
  · imodintro; iintro %j %w %hw
    rw [xb_getD_set]
    rcases Nat.lt_or_ge j k with hjk | hjk
    · rw [if_neg (by omega)]
      iapply Hs; ipureintro
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hjk] at hw; exact hw
    · have e : j = k := by
        rcases Nat.lt_or_ge j (k + 1) with h | h
        · omega
        · rw [List.getElem?_eq_none (by simp; omega)] at hw; cases hw
      subst e
      rw [List.getElem?_append_right (by simp; omega)] at hw
      simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk), Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq] at hw
      subst hw
      unfold xtyV
      split
      · isplitr
        · iempintro
        ipureintro; exact hb
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        simp only [Option.getD_none]
        rw [if_neg (by decide)]; isplitr
        · iempintro
        ipureintro; intro h; cases h
  · iexact Hl

/-- Dropping the stack entries from `k` on. -/
theorem xb_ty_pop {s : JS} {ls st : List (BitVec 64)} (k : Nat) :
    xtyOk s ls st ⊢ xtyOk s ls (st.take k) := by
  unfold xtyOk
  iintro ⟨%ha, #Hs, #Hl⟩
  isplitr
  · ipureintro
    intro j hj h0
    simp only [List.length_take] at hj
    rw [List.getElem?_take_of_lt (by omega)]
    exact ha j (by omega) h0
  isplitr
  · imodintro; iintro %j %w %hw
    iapply Hs; ipureintro
    rw [List.getElem?_take] at hw; split at hw
    · exact hw
    · simp at hw
  · iexact Hl

end

end SafeJIT.X86.Jit
