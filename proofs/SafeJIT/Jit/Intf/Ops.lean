import SafeJIT.Holds
import SafeJIT.Jit.Em

/-! The interface of `SafeJIT.Jit.Ops`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-!
# The resources of JIT code: frame access and type facts

Access to the VM frame (`vstk`, the free slots above it, the globals) through `jRes`, and how
the compiler's type facts (`tyOk`) follow the frame updates of the emitted code.
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem ofNat8_succ (n : Nat) : BitVec.ofNat 64 (8 * n) + 8 = BitVec.ofNat 64 (8 * (n + 1)) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
section
variable [G : EngineGS] [HG : HeapGS]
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
theorem jRes_len {ls st : List (BitVec 64)} :
    jRes ε Φ ls st ⊢ ⌜ls.length + st.length ≤ ε.N⌝ ∗ jRes ε Φ ls st := by
  unfold jRes; iintro ⟨%h, H⟩; isplitl []; · ipureintro; exact h
  isplitl []; · ipureintro; exact h
  iexact H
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
variable [G : EngineGS] [HG : HeapGS]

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

theorem StW.app {s s' : JS} (hs : StW s) (hb : s.buf <+: s'.buf) (hf : s'.fix = s.fix)
    (hg : s'.guards = s.guards) : StW s' :=
  ⟨⟨fun f h => Nat.lt_of_lt_of_le (hs.1.1 f (hf ▸ h)) hb.length_le, hf ▸ hs.1.2.1, by simp⟩,
    fun g h => Nat.lt_of_lt_of_le (hs.2 g (hg ▸ h)) hb.length_le⟩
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
variable [G : EngineGS] [HG : HeapGS]

theorem tyOk_getS {s : JS} {ls st : List (BitVec 64)} {k : Nat} {v : BitVec 64} (h : st[k]? = some v) :
    tyOk (G := G) (HG := HG) s ls st ⊢ tyV (s.stype.getD k 0) v := by
  unfold tyOk; iintro ⟨-, #H, -⟩; iapply H $$ %k %v %h
end

/-! ## The continuation of an instruction's code -/

theorem RegsOk.scr {ε : JEnv} {x : Nat → BitVec 64} (h : RegsOk ε x) (b : Nat) (off : Int) :
    RegsOk ε (scr x b off) := by
  unfold SafeJIT.Jit.scr; split
  · exact h
  · exact h.upd (by decide) _
section
variable [G : EngineGS] [HG : HeapGS]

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
omit G HG in
theorem exec_GET_LOCAL (pc d : Nat) (i : JIn) (s : JS) (o1 : -2^63 ≤ localOff (i.fc.u16 (pc+1)))
    (o2 : localOff (i.fc.u16 (pc+1)) < 2^63)
    (o3 : -2^63 ≤ ((i.fc.nlocals : Int) + d) * 8) (o4 : ((i.fc.nlocals : Int) + d) * 8 < 2^63) :
    exec (genInsn pc Op.GET_LOCAL d) i s = (0, { s with
      buf := s.buf ++ ldxCode T0 S1 (localOff (i.fc.u16 (pc+1))) ++ sdxCode T0 S1 (((i.fc.nlocals : Int) + d) * 8),
      stype := s.stype.set d (s.ltype.getD (i.fc.u16 (pc+1)) 0), ssrc := s.ssrc.set d (i.fc.u16 (pc+1)) }) := by
  simp +decide [genInsn, exec_bind, exec_map, stackOff_exec,
    exec_LDX (show T0 < 32 by decide) (show S1 < 32 by decide) _ o1 o2,
    exec_SDX (show T0 < 32 by decide) (show S1 < 32 by decide) _ o3 o4]
spec_theorem wp_GET_LOCAL {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)}
    {pc q : Nat} {s : JS} (hr : RegsOk ε x) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hj : ε.i.fc.u16 (pc + 1) < ls.length) (hms : st.length < ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc Op.GET_LOCAL st.length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc Op.GET_LOCAL st.length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls st -∗ jRes ε Φ ls st -∗ ▷ VC -∗ WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

end

/-! ## Generic frame and global accesses -/

/-- The code appended between `s` and `s'` (which only appended code). -/
theorem CF.app' {i : JIn} {q : Nat} {s s' : JS} {ws : List W} (hs : StW s)
    (hb : s'.buf = s.buf ++ ws) (hf : s'.fix = s.fix) (hg : s'.guards = s.guards) (hc : CF i q s s') :
    Seg (compile i).buf s.buf.length ws := by
  intro k hk
  have := (hc.2 (s.buf.length + k) (Nat.le_add_right _ _) (by rw [hb]; simp; omega)).plain
    (fun t h => by rw [hf] at h; have := hs.1.1 _ h; simp at this; omega)
    (fun h => by rw [hg] at h; have := hs.2 _ h; omega)
  rw [this, hb]
  simp [List.getD_eq_getElem?_getD, hk]
section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {n : Nat}

/-- Load entry `j` of the frame. -/
spec_theorem wp_ldF {rd j : Nat} {off : Int} (h1 : rd < 32)
    (hC : Seg (compile ε.i).buf n (ldxCode rd S1 off)) (hr : RegsOk ε x) (hoff : off = (j : Int) * 8)
    (hj : j < (ls ++ st).length) (hj' : j < 2 ^ 59) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls st -∗
      ▷ (jRes ε Φ ls st -∗ □ valOk (ls ++ st)[j] -∗
        WP (AExpr.run ⟨ipc ε.B (n + (ldxCode rd S1 off).length), updX (scr x S1 off) rd (ls ++ st)[j], f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B n, x, f⟩) {{ Φ }}

/-- Push onto the operand stack. -/
spec_theorem wp_pushF {rs : Nat} {off : Int} (h1 : rs < 32) (h31 : rs ≠ 31)
    (hC : Seg (compile ε.i).buf n (sdxCode rs S1 off)) (hr : RegsOk ε x)
    (hoff : off = ((ls.length + st.length : Nat) : Int) * 8) (hN : ls.length + st.length < ε.N)
    (hj' : ls.length + st.length < 2 ^ 59) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls st -∗ □ valOk (x rs) -∗
      ▷ (jRes ε Φ ls (st ++ [x rs]) -∗
        WP (AExpr.run ⟨ipc ε.B (n + (sdxCode rs S1 off).length), scr x S1 off, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B n, x, f⟩) {{ Φ }}

/-- Overwrite entry `j` of the frame. -/
spec_theorem wp_stF {rs j : Nat} {off : Int} (h1 : rs < 32) (h31 : rs ≠ 31)
    (hC : Seg (compile ε.i).buf n (sdxCode rs S1 off)) (hr : RegsOk ε x) (hoff : off = (j : Int) * 8)
    (hj : j < (ls ++ st).length) (hj' : j < 2 ^ 59) {ls' st' : List (BitVec 64)}
    (he : ls' ++ st' = (ls ++ st).set j (x rs) ∧ ls'.length = ls.length) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls st -∗ □ valOk (x rs) -∗
      ▷ (jRes ε Φ ls' st' -∗
        WP (AExpr.run ⟨ipc ε.B (n + (sdxCode rs S1 off).length), scr x S1 off, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B n, x, f⟩) {{ Φ }}

end

/-! ## The code of the simple instructions -/

theorem loadStack_exec (rd : Nat) (k : Int) (i : JIn) (s : JS) :
    exec (loadStack rd k) i s = exec (LDX rd S1 (((i.fc.nlocals : Int) + k) * 8)) i s := by
  simp [loadStack, exec_bind, stackOff_exec]
theorem u16_lt (m : FnCode) (j : Nat) : m.u16 j < 65536 := by
  have h1 : m.byte j < 256 := by unfold FnCode.byte; exact (m.code.getD j 0).isLt
  have h2 : m.byte (j + 1) < 256 := by unfold FnCode.byte; exact (m.code.getD (j + 1) 0).isLt
  unfold FnCode.u16; omega
section
variable (pc n : Nat) (i : JIn) (s : JS)

theorem exec_POP : exec (genInsn pc Op.POP n) i s = (0, s) := by
  simp +decide [genInsn, exec_bind, exec_map]
theorem exec_DUP (hn : i.fc.nlocals + n < 2 ^ 40) :
    exec (genInsn pc Op.DUP (n + 1 : Nat)) i s = (0, { s with
      buf := s.buf ++ ldxCode T0 S1 (((i.fc.nlocals : Int) + n) * 8) ++
        sdxCode T0 S1 (((i.fc.nlocals : Int) + (n + 1)) * 8),
      stype := s.stype.set (n + 1) (s.stype.getD n 0), ssrc := s.ssrc.set (n + 1) (s.ssrc.getD n (-1)) }) := by
  simp +decide [genInsn, exec_bind, exec_map, stackOff_exec, loadStack_exec,
    exec_LDX (show T0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + n) * 8)
      (by omega) (by omega),
    exec_SDX (show T0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + (n + 1)) * 8)
      (by omega) (by omega)]
theorem exec_DUP2 (hn : i.fc.nlocals + n < 2 ^ 40) :
    exec (genInsn pc Op.DUP2 (n + 2 : Nat)) i s = (0, { s with
      buf := s.buf ++ ldxCode T0 S1 (((i.fc.nlocals : Int) + n) * 8) ++
        sdxCode T0 S1 (((i.fc.nlocals : Int) + (n + 2)) * 8) ++
        ldxCode T0 S1 (((i.fc.nlocals : Int) + (n + 1)) * 8) ++
        sdxCode T0 S1 (((i.fc.nlocals : Int) + (n + 2 + 1)) * 8),
      stype := (s.stype.set (n + 2) (s.stype.getD n 0)).set (n + 3) (s.stype.getD (n + 1) 0),
      ssrc := (s.ssrc.set (n + 2) (s.ssrc.getD n (-1))).set (n + 3) (s.ssrc.getD (n + 1) (-1)) }) := by
  have e1 : ((n : Int) + 2).toNat = n + 2 := by omega
  have e2 : ((n : Int) + 2 + 1).toNat = n + 3 := by omega
  simp +decide [genInsn, exec_bind, exec_map, stackOff_exec, loadStack_exec,
    show (n : Int) + 2 - 1 = n + 1 by omega, e1, e2, List.getElem?_set_ne (show n + 2 ≠ n + 1 by omega),
    exec_LDX (show T0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + n) * 8)
      (by omega) (by omega),
    exec_SDX (show T0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + (n + 2)) * 8)
      (by omega) (by omega),
    exec_LDX (show T0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + (n + 1)) * 8)
      (by omega) (by omega),
    exec_SDX (show T0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + (n + 2 + 1)) * 8)
      (by omega) (by omega)]
theorem exec_SET_LOCAL (hn : i.fc.nlocals + n < 2 ^ 40) :
    exec (genInsn pc Op.SET_LOCAL (n + 1 : Nat)) i s = (0, { s with
      buf := s.buf ++ ldxCode T0 S1 (((i.fc.nlocals : Int) + n) * 8) ++
        sdxCode T0 S1 (localOff (i.fc.u16 (pc + 1))),
      ssrc := (List.range s.ssrc.length).map fun k =>
        if k < n ∧ s.ssrc.getD k (-1) = (i.fc.u16 (pc + 1) : Int) then -1 else s.ssrc.getD k (-1),
      ltype := s.ltype.set (i.fc.u16 (pc + 1)) (s.stype.getD n 0) }) := by
  have := u16_lt i.fc (pc + 1)
  simp +decide [genInsn, exec_bind, exec_map, stackOff_exec, loadStack_exec,
    exec_LDX (show T0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + n) * 8)
      (by omega) (by omega),
    exec_SDX (show T0 < 32 by decide) (show S1 < 32 by decide) (localOff (i.fc.u16 (pc + 1)))
      (by unfold localOff; omega) (by unfold localOff; omega)]
theorem exec_GET_GLOBAL (hn : i.fc.nlocals + n < 2 ^ 40) :
    exec (genInsn pc Op.GET_GLOBAL n) i s = (0, { s with
      buf := s.buf ++ ldxCode T0 S7 ((i.fc.u16 (pc + 1) : Int) * 8) ++
        sdxCode T0 S1 (((i.fc.nlocals : Int) + n) * 8),
      stype := s.stype.set n AT_UNKNOWN, ssrc := s.ssrc.set n (-1) }) := by
  have := u16_lt i.fc (pc + 1)
  simp +decide [genInsn, exec_bind, exec_map, stackOff_exec, storeStack,
    exec_LDX (show T0 < 32 by decide) (show S7 < 32 by decide) ((i.fc.u16 (pc + 1) : Int) * 8)
      (by omega) (by omega),
    exec_SDX (show T0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + n) * 8)
      (by omega) (by omega)]
theorem exec_SET_GLOBAL (hn : i.fc.nlocals + n < 2 ^ 40) :
    exec (genInsn pc Op.SET_GLOBAL (n + 1 : Nat)) i s = (0, { s with
      buf := s.buf ++ ldxCode T0 S1 (((i.fc.nlocals : Int) + n) * 8) ++
        sdxCode T0 S7 ((i.fc.u16 (pc + 1) : Int) * 8) }) := by
  have := u16_lt i.fc (pc + 1)
  simp +decide [genInsn, exec_bind, exec_map, stackOff_exec, loadStack_exec,
    exec_LDX (show T0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + n) * 8)
      (by omega) (by omega),
    exec_SDX (show T0 < 32 by decide) (show S7 < 32 by decide) ((i.fc.u16 (pc + 1) : Int) * 8)
      (by omega) (by omega)]
end

/-! ## Straight-line instructions -/

theorem src_pop {s : JS} {ls st : List (BitVec 64)} {v : BitVec 64} (h : SrcOk s ls (st ++ [v])) :
    SrcOk s ls st := by
  intro k hk h0
  have := h k (by simp; omega) h0
  rwa [List.getElem?_append_left hk] at this
theorem wit_pop {s : JS} {ls st : List (BitVec 64)} {v : BitVec 64} :
    ∀ k v', st[k]? = some v' → Wit s ls (st ++ [v]) (s.stype.getD k 0) v' := by
  intro k v' h
  right; left
  have hk : k < st.length := by
    rcases Nat.lt_or_ge k st.length with hk | hk
    · exact hk
    · rw [List.getElem?_eq_none hk] at h; cases h
  exact ⟨k, by rw [List.getElem?_append_left hk]; exact h, rfl⟩
section
variable [G : EngineGS] [HG : HeapGS]

theorem tyOk_pop {s : JS} {ls st : List (BitVec 64)} {v : BitVec 64} :
    tyOk (G := G) (HG := HG) s ls (st ++ [v]) ⊢ tyOk s ls st := by
  iintro #Ht
  ihave %hsrc := tyOk_src $$ Ht
  iapply (tyOk_mono0 (src_pop hsrc) wit_pop (wit_keepL rfl)) $$ Ht
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}

theorem wp_POP {v : BitVec 64} (hr : RegsOk ε x) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc Op.POP (st ++ [v]).length) ε.i s).2 st.length -∗
      tyOk s ls (st ++ [v]) -∗ jRes ε Φ ls (st ++ [v]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj K #Ht R HV
  rw [exec_POP]
  ihave R := jRes_pop $$ R
  ihave #Ht := tyOk_pop $$ Ht
  unfold KF
  iapply K $$ %x %f %ls %st %⟨hr, hf, hls, rfl⟩ Ht R HV
spec_theorem wp_DUP {n : Nat} (hr : RegsOk ε x) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hn : st.length = n + 1) (hms : st.length < ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc Op.DUP st.length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc Op.DUP st.length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls st -∗ jRes ε Φ ls st -∗ ▷ VC -∗ WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

theorem tyOk_congr {s s' : JS} {ls st : List (BitVec 64)} (hT : s'.stype = s.stype)
    (hS : s'.ssrc = s.ssrc) (hL : s'.ltype = s.ltype) :
    tyOk (G := G) (HG := HG) s ls st ⊢ tyOk s' ls st := by
  unfold tyOk; rw [hT, hS, hL]
spec_theorem wp_DUP2 {n : Nat} (hr : RegsOk ε x) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hn : st.length = n + 2) (hms : st.length + 1 < ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc Op.DUP2 st.length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc Op.DUP2 st.length) ε.i s).2 (st.length + 2) -∗
      tyOk s ls st -∗ jRes ε Φ ls st -∗ ▷ VC -∗ WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

spec_theorem wp_GET_GLOBAL (hr : RegsOk ε x) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hg : ε.i.fc.u16 (pc + 1) < 4096) (hms : st.length < ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc Op.GET_GLOBAL st.length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc Op.GET_GLOBAL st.length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls st -∗ jRes ε Φ ls st -∗ ▷ VC -∗ WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

spec_theorem wp_SET_GLOBAL {v : BitVec 64} (hr : RegsOk ε x) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hg : ε.i.fc.u16 (pc + 1) < 4096) (hms : st.length < ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc Op.SET_GLOBAL (st ++ [v]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc Op.SET_GLOBAL (st ++ [v]).length) ε.i s).2 st.length -∗
      tyOk s ls (st ++ [v]) -∗ jRes ε Φ ls (st ++ [v]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

end

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}

spec_theorem wp_SET_LOCAL {v : BitVec 64} (hr : RegsOk ε x) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hu : ε.i.fc.u16 (pc + 1) < ls.length) (hms : st.length < ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc Op.SET_LOCAL (st ++ [v]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc Op.SET_LOCAL (st ++ [v]).length) ε.i s).2 st.length -∗
      tyOk s ls (st ++ [v]) -∗ jRes ε Φ ls (st ++ [v]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

end

/-! ## Lifting the emitter rules to code segments -/

/-- A compiler state whose code is the first `n` words of `C`. -/
def jsAt (C : List W) (n : Nat) : JS :=
  ⟨C.take n, [], [], 0, 0, [], 0, [], [], [], false⟩
theorem jsAt_stw (C : List W) (n : Nat) : StW (jsAt C n) :=
  ⟨⟨fun _ h => by simp [jsAt] at h, by simp [jsAt], by simp [jsAt]⟩, fun _ h => by simp [jsAt] at h⟩
theorem jsAt_cf {i : JIn} {q n : Nat} {ws : List W} (hC : Seg (compile i).buf n ws)
    (hn : n ≤ (compile i).buf.length) :
    CF i q (jsAt (compile i).buf n) { jsAt (compile i).buf n with buf := (jsAt (compile i).buf n).buf ++ ws } := by
  refine ⟨rfl, fun k h1 h2 => ?_⟩
  simp only [jsAt, List.length_append, List.length_take, Nat.min_eq_left hn] at h1 h2
  have hk := hC (k - n) (by omega)
  rw [Nat.add_sub_cancel' h1] at hk
  have hkl : k < (compile i).buf.length := by
    rcases Nat.lt_or_ge k (compile i).buf.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h, List.getElem?_eq_getElem (by omega)] at hk; cases hk
  have e : ((compile i).buf.take n ++ ws).getD k 0 = (compile i).buf.getD k 0 := by
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp; omega), hk]
    simp [Nat.min_eq_left hn]
  refine ⟨hkl, fun t h => by simp [jsAt] at h, fun _ h => by simp [jsAt] at h, fun _ _ => ?_⟩
  simp only [jsAt]; rw [e]
section
variable [G : EngineGS]

/-- Apply an emitter rule to the code segment `ws` of the compiled code. -/
theorem wp_seg {i : JIn} {e : JM Unit} {ws : List W} {E : CoPset} {B : Addr} {n : Nat}
    {x x' f f' : Nat → BitVec 64} {Φ : Byte → IP}
    (hE : ∀ s, exec e i s = ((), { s with buf := s.buf ++ ws }))
    (R : ∀ (s : JS), StW s → CF i 0 s (exec e i s).2 →
      ⊢ codeAt B (compile i).buf -∗
        ▷ WP (AExpr.run ⟨ipc B (exec e i s).2.buf.length, x', f'⟩) @ Stuckness.NotStuck; E {{ Φ }} -∗
        WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }})
    (hC : Seg (compile i).buf n ws) (hn : n ≤ (compile i).buf.length) :
    ⊢ codeAt B (compile i).buf -∗
      ▷ WP (AExpr.run ⟨ipc B (n + ws.length), x', f'⟩) @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B n, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h := R (jsAt (compile i).buf n) (jsAt_stw _ _) (by rw [hE]; exact jsAt_cf hC hn)
  rw [hE] at h
  simpa [jsAt, Nat.min_eq_left hn] using h
end

/-! ## CONST -/

/-- The words of `boxInt T0`. -/
def boxW : List W :=
  [(Instr.slli (rg T0) (rg T0) (BitVec.ofInt 6 32)).encode, (Instr.srli (rg T0) (rg T0) (BitVec.ofInt 6 32)).encode,
    (Instr.or (rg T0) (rg T0) (rg S2)).encode]
section
variable (pc n : Nat) (i : JIn) (s : JS)

theorem exec_CONST_int {v : BitVec 64} (hv : i.consts.getD (i.fc.u16 (pc + 1)) 0 = v)
    (hn : i.fc.nlocals + n < 2 ^ 40) (h : v >>> 48 = 0xFFF9#64) :
    exec (genInsn pc Op.CONST n) i s = (0, { s with
      buf := s.buf ++ liCode T0 (v.setWidth 32).toInt ++ boxW ++ sdxCode T0 S1 (((i.fc.nlocals : Int) + n) * 8),
      stype := s.stype.set n AT_INT, ssrc := s.ssrc.set n (-1) }) := by
  have r := BitVec.toInt_lt (x := v.setWidth 32)
  have r' := BitVec.le_toInt (x := v.setWidth 32)
  simp only [genInsn, exec_bind, exec_read, hv]
  simp +decide only [h, if_true, if_false]
  rw [if_neg (by simp)]
  simp only [exec_bind, exec_LI (show T0 < 32 by decide) (v.setWidth 32).toInt (by omega) (by omega), boxInt,
    SLLI_eq (show T0 < 32 by decide) (show T0 < 32 by decide) (show (0 : Int) ≤ 32 ∧ (32 : Int) < 64 by decide),
    SRLI_eq (show T0 < 32 by decide) (show T0 < 32 by decide) (show (0 : Int) ≤ 32 ∧ (32 : Int) < 64 by decide),
    OR_eq (show T0 < 32 by decide) (show T0 < 32 by decide) (show S2 < 32 by decide), exec_put,
    storeStack, stackOff_exec, exec_modify, exec_pure,
    exec_SDX (show T0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + n) * 8)
      (by omega) (by omega)]
  simp [boxW]
theorem exec_CONST_other {v : BitVec 64} (hv : i.consts.getD (i.fc.u16 (pc + 1)) 0 = v)
    (hn : i.fc.nlocals + n < 2 ^ 40) (h : ¬ v >>> 48 = 0xFFF9#64) :
    exec (genInsn pc Op.CONST n) i s = (0, { s with
      buf := s.buf ++ liCode T0 v.toInt ++ sdxCode T0 S1 (((i.fc.nlocals : Int) + n) * 8),
      stype := s.stype.set n (if v >>> 48 < 0xFFF9#64 then AT_DOUBLE
        else if v = V_TRUE ∨ v = V_FALSE then AT_BOOL else AT_UNKNOWN),
      ssrc := s.ssrc.set n (-1) }) := by
  have r := BitVec.toInt_lt (x := v)
  have r' := BitVec.le_toInt (x := v)
  simp only [genInsn, exec_bind, exec_read, hv]
  simp +decide only [h, if_true, if_false]
  rw [if_neg (by simp)]
  simp only [exec_bind, exec_LI (show T0 < 32 by decide) v.toInt (by omega) (by omega),
    storeStack, stackOff_exec, exec_modify, exec_pure,
    exec_SDX (show T0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + n) * 8)
      (by omega) (by omega)]
  simp
end

/-! ### CONST -/

section
variable [G : EngineGS] [HG : HeapGS]

omit G HG in
theorem Seg.lt {C : List W} {n : Nat} {w : W} {ws : List W} (h : Seg C n (w :: ws)) : n < C.length := by
  have := (Seg.cons.1 h).1
  exact (List.getElem?_eq_some_iff.1 this).1
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}

theorem tyV_triv {t : Nat} {w : BitVec 64} (ht : t ≠ AT_ARRAY) (hb : t = AT_BOOL → w = V_TRUE ∨ w = V_FALSE) :
    ⊢ tyV (G := G) (HG := HG) t w := by
  unfold tyV; simp [if_neg ht]; iintro; ipureintro; exact ⟨trivial, hb⟩
/-- Push a fresh value of type `t`. -/
theorem tyOk_pushT {s s' : JS} {ls st : List (BitVec 64)} {w : BitVec 64} {t : Nat}
    (hT : s'.stype = s.stype.set st.length t)
    (hS : s'.ssrc = s.ssrc.set st.length (-1)) (hL : s'.ltype = s.ltype) :
    tyOk (G := G) (HG := HG) s ls st ∗ tyV t w ⊢ tyOk s' ls (st ++ [w]) := by
  iintro ⟨#Ht, #Hw⟩
  ihave %hsrc := tyOk_src $$ Ht
  iapply (tyOk_mono (s := s) t w
    (src_push hS (fun h0 => by omega) hsrc)
    (wit_push hT) (fun j' v h => .inl (wit_keepL hL j' v h)))
  isplit
  · iexact Ht
  · iexact Hw
spec_theorem wp_CONST (hr : RegsOk ε x) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hu : ε.i.fc.u16 (pc + 1) < ε.i.fc.nconsts) (hms : st.length < ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc Op.CONST st.length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc Op.CONST st.length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls st -∗ jRes ε Φ ls st -∗ ▷ VC -∗ WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

end

/-! ### Deoptimization without feedback, `JMP` -/

theorem exec_JMP {pc : Nat} {d : Int} {i : JIn} {s : JS} :
    exec (genInsn pc Op.JMP d) i s = (0, (exec (jumpToPc (i.fc.u16 (pc + 1))) i s).2) := by
  simp +decide [genInsn, exec_bind, exec_read, exec_map]
section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}

/-- The deopt stub `q` of the current instruction (it exists if the instruction has guards). -/
def KD (ε : JEnv) (Φ : Byte → IP) (q : Nat) (s : JS) (ls st : List (BitVec 64)) : IP := iprop(
  ⌜s.guards ≠ []⌝ -∗ ∀ (x f : Nat → BitVec 64), ⌜RegsOk ε x ∧ FKeep ε.f0 f⌝ -∗ jRes ε Φ ls st -∗
    WP (AExpr.run ⟨ipc ε.B q, x, f⟩) {{ Φ }})
/-- The code of the bytecode `t` (a jump target, so no type information is needed). -/
def KJ (ε : JEnv) (Φ : Byte → IP) (t : Nat) : IP := iprop(
  ∀ (x f : Nat → BitVec 64) (ls st : List (BitVec 64)),
    ⌜RegsOk ε x ∧ FKeep ε.f0 f ∧ ls.length = ε.i.fc.nlocals ∧ ε.i.fc.depthAt t = st.length ∧
      0 ≤ (loopEnd ε.i).pcMap.getD t (-1)⌝ -∗
    jRes ε Φ ls st -∗ ▷ VC -∗ WP (AExpr.run ⟨ipc ε.B (lab ε.i t), x, f⟩) {{ Φ }})
/-- An instruction without feedback deoptimizes. -/
spec_theorem wp_NOFB {op : Nat} {d : Int} (h : collectsFeedback op ∧ fbAt ε.i pc = 0) (hr : RegsOk ε x)
    (hf : FKeep ε.f0 f) (hs : StW s) (hc : CF ε.i q s (exec (genInsn pc op d) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KD ε Φ q (exec (genInsn pc op d) ε.i s).2 ls st -∗ jRes ε Φ ls st -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

/-- `JMP t`. -/
spec_theorem wp_JMP (hr : RegsOk ε x) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hd : ε.i.fc.depthAt (ε.i.fc.u16 (pc + 1)) = st.length)
    (hc : CF ε.i q s (exec (genInsn pc Op.JMP st.length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ ▷ KJ ε Φ (ε.i.fc.u16 (pc + 1)) -∗ jRes ε Φ ls st -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

end

/-! ### `RETURN` -/

/-- `sd a0, 24(s5); addi a0, zero, 0`. -/
def retW : List W :=
  [(Instr.sd (rg S5) (rg A0) ((BitVec.ofInt 12 24).extractLsb' 5 7) ((BitVec.ofInt 12 24).extractLsb' 0 5)).encode,
   (Instr.addi (rg A0) (rg ZERO) (BitVec.ofInt 12 0)).encode]
theorem exec_RETURN {pc n : Nat} (i : JIn) (s : JS) (hn : i.fc.nlocals + n < 2 ^ 40) :
    exec (genInsn pc Op.RETURN (n + 1 : Nat)) i s = (0, (exec (jumpBack s.epilogue) i
      { s with buf := s.buf ++ (ldxCode A0 S1 (((i.fc.nlocals : Int) + n) * 8) ++ retW) }).2) := by
  simp +decide [genInsn, exec_bind, exec_map, loadStack_exec,
    exec_LDX (show A0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + n) * 8)
      (by omega) (by omega),
    SD_eq (24 : Int) (show A0 < 32 by decide) (show S5 < 32 by decide),
    ADDI_eq (0 : Int) (show A0 < 32 by decide) (show ZERO < 32 by decide), exec_put, F_RET, retW]
section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}

/-- `RETURN`: store the result into the frame and leave through the epilogue. -/
spec_theorem wp_RETURN {v : BitVec 64} (hr : RegsOk ε x) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length < ε.i.fc.maxStack) (hs : StW s) (hep : s.epilogue = (proCode ε.i).length + 3)
    (hc : CF ε.i q s (exec (genInsn pc Op.RETURN (st ++ [v]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls (st ++ [v]) -∗ WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

end
end SafeJIT.Jit
