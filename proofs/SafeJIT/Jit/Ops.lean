import SafeJIT.Jit.Intf.Ops
import SafeJIT.Jit.Em

set_option linter.unusedSectionVars false

/-!
# The resources of JIT code: frame access and type facts

Access to the VM frame (`vstk`, the free slots above it, the globals) through `jRes`, and how
the compiler's type facts (`tyOk`) follow the frame updates of the emitted code.
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Jit.wp_epi.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable {ε : JEnv} {Φ : Byte → IP}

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

end

/-! ## Type facts -/

section
variable [G : EngineGS] [HG : HeapGS]

variable [Holds SafeJIT.Jit.wp_epi.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]

end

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

/-- Split the code facts at an intermediate state that only appended code. -/
theorem CF.mid {i : JIn} {q : Nat} {s s1 s2 : JS} (hs1 : StW s1) (h0 : s.buf.length ≤ s1.buf.length)
    (hb : s1.buf <+: s2.buf) (hp : s2.pcMap = s1.pcMap) (hd : s2.deoptExit = s1.deoptExit)
    (he : s2.epilogue = s1.epilogue) (hf : s2.fix = s1.fix) (hfl : s2.failed = s1.failed)
    (hg : s2.guards = s1.guards) (hc : CF i q s s2) : CF i q s s1 ∧ CF i q s1 s2 :=
  CF.split h0 (Ext.app hs1 hb hp hd he hf hfl hg) hc

/-! ## Type facts of pushes -/

section
variable [G : EngineGS] [HG : HeapGS]

variable [Holds SafeJIT.Jit.wp_epi.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
theorem tyOk_getL {s : JS} {ls st : List (BitVec 64)} {j : Nat} {v : BitVec 64} (h : ls[j]? = some v) :
    tyOk (G := G) (HG := HG) s ls st ⊢ tyV (s.ltype.getD j 0) v := by
  unfold tyOk; iintro ⟨-, -, #H⟩; iapply H $$ %j %v %h

end

/-! ## The continuation of an instruction's code -/

section
variable [G : EngineGS] [HG : HeapGS]

variable [Holds SafeJIT.Jit.wp_epi.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]

spec_holds wp_GET_LOCAL := by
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

/-! ## Generic frame and global accesses -/

section
variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Jit.wp_epi.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {n : Nat}

spec_holds wp_ldF := by
  iintro #Hj R K
  ihave %hp := jCtx_frm $$ Hj
  ihave #Hc := jCtx_code $$ Hj
  obtain ⟨-, ha8, haE, -⟩ := hp
  ihave ⟨%hN, R⟩ := jRes_len $$ R
  simp only [List.length_append] at hj
  ihave ⟨Hp, #Hok, Hcl⟩ := jRes_get j (by simpa using hj) $$ R
  subst hoff
  have ha : x S1 + BitVec.ofInt 64 ((j : Int) * 8) = ε.a + BitVec.ofNat 64 (8 * j) := by
    rw [hr.2.2.1, ofInt_off]
  iapply (wp_ldx h1 (show S1 < 32 by decide) (by decide) _ (by omega) (by omega) hC hr.1 ha
    (by bv_omega) (show rwPerm.r = true by decide)) $$ Hc Hp
  iintro !> Hp
  ihave R := Hcl $$ Hp
  iapply K $$ R Hok

spec_holds wp_pushF := by
  iintro #Hj R #Hv K
  ihave %hp := jCtx_frm $$ Hj
  ihave #Hc := jCtx_code $$ Hj
  obtain ⟨-, ha8, haE, -⟩ := hp
  ihave ⟨⟨%w0, Hp⟩, Hcl⟩ := jRes_push hN $$ R
  subst hoff
  have ha : x S1 + BitVec.ofInt 64 (((ls.length + st.length : Nat) : Int) * 8) =
      ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := by
    rw [hr.2.2.1, ofInt_off]
  iapply (wp_sdx h1 h31 (show S1 < 32 by decide) (by decide) _ (by omega) (by omega) hC hr.1 ha
    (by bv_omega) (show rwPerm.r = true by decide) (show rwPerm.w = true by decide)) $$ Hc Hp
  iintro !> Hp
  ihave R := Hcl $$ %(x rs) Hp Hv
  iapply K $$ R

spec_holds wp_stF := by
  iintro #Hj R #Hv K
  ihave %hp := jCtx_frm $$ Hj
  ihave #Hc := jCtx_code $$ Hj
  obtain ⟨-, ha8, haE, -⟩ := hp
  ihave ⟨%hN, R⟩ := jRes_len $$ R
  ihave ⟨Hp, Hcl⟩ := jRes_set j hj $$ R
  subst hoff
  simp only [List.length_append] at hj
  have ha : x S1 + BitVec.ofInt 64 ((j : Int) * 8) = ε.a + BitVec.ofNat 64 (8 * j) := by
    rw [hr.2.2.1, ofInt_off]
  iapply (wp_sdx h1 h31 (show S1 < 32 by decide) (by decide) _ (by omega) (by omega) hC hr.1 ha
    (by bv_omega) (show rwPerm.r = true by decide) (show rwPerm.w = true by decide)) $$ Hc Hp
  iintro !> Hp
  ihave R := Hcl $$ %(x rs) %ls' %st' %he Hp Hv
  iapply K $$ R

/-- Load global `g`. -/
theorem wp_ldG {rd g : Nat} {off : Int} (h1 : rd < 32)
    (hC : Seg (compile ε.i).buf n (ldxCode rd S7 off)) (hr : RegsOk ε x) (hoff : off = (g : Int) * 8)
    (hg : g < 4096) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls st -∗
      ▷ (∀ v, jRes ε Φ ls st -∗ □ valOk v -∗
        WP (AExpr.run ⟨ipc ε.B (n + (ldxCode rd S7 off).length), updX (scr x S7 off) rd v, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B n, x, f⟩) {{ Φ }} := by
  iintro #Hj R K
  ihave %hp := jCtx_frm $$ Hj
  ihave #Hc := jCtx_code $$ Hj
  obtain ⟨-, -, -, hgl, -⟩ := hp
  ihave ⟨HG, Hcl⟩ := jRes_globals $$ R
  ihave ⟨%v, Hp, #Hok, HGc⟩ := globals_get hg $$ HG
  subst hoff
  have ha : x S7 + BitVec.ofInt 64 ((g : Int) * 8) = gVals + BitVec.ofNat 64 (8 * g) := by
    rw [hr.2.2.2.2.2.2.2.2.1, hgl, ofInt_off]; rfl
  iapply (wp_ldx h1 (show S7 < 32 by decide) (by decide) _ (by omega) (by omega) hC hr.1 ha
    (by bv_omega) (show rwPerm.r = true by decide)) $$ Hc Hp
  iintro !> Hp
  ihave HG := HGc $$ Hp
  ihave R := Hcl $$ HG
  iapply K $$ %v R Hok

/-- Store to global `g`. -/
theorem wp_stG {rs g : Nat} {off : Int} (h1 : rs < 32) (h31 : rs ≠ 31)
    (hC : Seg (compile ε.i).buf n (sdxCode rs S7 off)) (hr : RegsOk ε x) (hoff : off = (g : Int) * 8)
    (hg : g < 4096) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls st -∗ □ valOk (x rs) -∗
      ▷ (jRes ε Φ ls st -∗
        WP (AExpr.run ⟨ipc ε.B (n + (sdxCode rs S7 off).length), scr x S7 off, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B n, x, f⟩) {{ Φ }} := by
  iintro #Hj R #Hv K
  ihave %hp := jCtx_frm $$ Hj
  ihave #Hc := jCtx_code $$ Hj
  obtain ⟨-, -, -, hgl, -⟩ := hp
  ihave ⟨HG, Hcl⟩ := jRes_globals $$ R
  ihave ⟨%v, Hp, HGc⟩ := globals_put hg $$ HG
  subst hoff
  have ha : x S7 + BitVec.ofInt 64 ((g : Int) * 8) = gVals + BitVec.ofNat 64 (8 * g) := by
    rw [hr.2.2.2.2.2.2.2.2.1, hgl, ofInt_off]; rfl
  iapply (wp_sdx h1 h31 (show S7 < 32 by decide) (by decide) _ (by omega) (by omega) hC hr.1 ha
    (by bv_omega) (show rwPerm.r = true by decide) (show rwPerm.w = true by decide)) $$ Hc Hp
  iintro !> Hp
  ihave HG := HGc $$ %(x rs) Hp Hv
  ihave R := Hcl $$ HG
  iapply K $$ R

end

/-! ## The code of the simple instructions -/

section
variable (pc n : Nat) (i : JIn) (s : JS)

end

/-! ## Straight-line instructions -/

section
variable [G : EngineGS] [HG : HeapGS]

variable [Holds SafeJIT.Jit.wp_epi.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]

variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}

spec_holds wp_DUP := by
  iintro #Hj K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have hN : ls.length + st.length < ε.N := by omega
  rw [hn, exec_DUP pc n ε.i s (by omega)] at hc ⊢
  have hC := CF.app' hs (ws := ldxCode T0 S1 (((ε.i.fc.nlocals : Int) + n) * 8) ++
    sdxCode T0 S1 (((ε.i.fc.nlocals : Int) + (n + 1)) * 8)) (by simp) (by rfl) (by rfl) hc
  obtain ⟨c1, c2⟩ := Seg.append.1 hC
  have hj : ε.i.fc.nlocals + n < (ls ++ st).length := by simp; omega
  iapply (wp_ldF (ls := ls) (st := st) (j := ε.i.fc.nlocals + n) (show T0 < 32 by decide) c1 hr
    (by push_cast; rfl) hj (by omega)) $$ Hj R
  iintro !> R #Hv
  have hval : (ls ++ st)[ε.i.fc.nlocals + n] = st[n] := by
    rw [List.getElem_append_right (by omega)]; simp [hls]
  have hsn : st[n]? = some (ls ++ st)[ε.i.fc.nlocals + n] := by rw [hval]; simp
  generalize (ls ++ st)[ε.i.fc.nlocals + n] = v at hsn ⊢
  have hr1 : RegsOk ε (updX (scr x S1 (((ε.i.fc.nlocals : Int) + n) * 8)) T0 v) :=
    (hr.scr _ _).upd (by decide) _
  have hx : updX (scr x S1 (((ε.i.fc.nlocals : Int) + n) * 8)) T0 v T0 = v := updX_same _ _ _ (by decide)
  have tv : (□ valOk v : IP) ⊢ □ valOk (updX (scr x S1 (((ε.i.fc.nlocals : Int) + n) * 8)) T0 v T0) := by
    rw [hx]
  ihave #Hv := tv $$ Hv
  iapply (wp_pushF (ls := ls) (st := st) (show T0 < 32 by decide) (by decide) c2 hr1
    (by rw [hls, hn]; push_cast; omega) hN (by omega)) $$ Hj R Hv
  iintro !> R
  rw [hx]
  ihave %hsrc := tyOk_src $$ Ht
  ihave #Hty := tyOk_getS (ls := ls) hsn $$ Ht
  unfold KF
  simp only [List.length_append, Nat.add_assoc]
  iapply K $$ %(scr (updX (scr x S1 (((ε.i.fc.nlocals : Int) + n) * 8)) T0 v) S1
      (((ε.i.fc.nlocals : Int) + (n + 1)) * 8)) %f %ls %(st ++ [v]) %⟨hr1.scr _ _, hf, hls, by simp [hn]⟩ [] R HV
  iapply (tyOk_mono (s := s) (s.stype.getD n 0) v
    (src_push (s := s) (r := s.ssrc.getD n (-1)) (by simp [hn])
      (fun h0 => by rw [← hsrc n (by omega) h0]; exact hsn) hsrc)
    (wit_push (s := s) (by simp [hn])) (fun j' v h => .inl (wit_keepL (by rfl) j' v h)))
  iframe Ht Hty

theorem valOk_updX {x : Nat → BitVec 64} {r : Nat} {v : BitVec 64} (h : r ≠ 0) :
    (□ valOk v : IP) ⊢ □ valOk (updX x r v r) := by
  rw [updX_same _ _ _ h]

theorem tyOk_dup {s s' : JS} {ls st : List (BitVec 64)} {k : Nat} {w : BitVec 64} (hk : st[k]? = some w)
    (hT : s'.stype = s.stype.set st.length (s.stype.getD k 0))
    (hS : s'.ssrc = s.ssrc.set st.length (s.ssrc.getD k (-1))) (hL : s'.ltype = s.ltype) :
    tyOk (G := G) (HG := HG) s ls st ⊢ tyOk s' ls (st ++ [w]) := by
  iintro #Ht
  ihave %hsrc := tyOk_src $$ Ht
  have hkl : k < st.length := by
    rcases Nat.lt_or_ge k st.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hk; cases hk
  ihave #Hty := tyOk_getS (ls := ls) hk $$ Ht
  iapply (tyOk_mono (s := s) (s.stype.getD k 0) w
    (src_push hS (fun h0 => by rw [← hsrc k hkl h0]; exact hk) hsrc)
    (wit_push hT) (fun j' v h => .inl (wit_keepL hL j' v h)))
  iframe Ht Hty

theorem tyOk_pushU {s s' : JS} {ls st : List (BitVec 64)} {w : BitVec 64}
    (hT : s'.stype = s.stype.set st.length AT_UNKNOWN)
    (hS : s'.ssrc = s.ssrc.set st.length (-1)) (hL : s'.ltype = s.ltype) :
    tyOk (G := G) (HG := HG) s ls st ⊢ tyOk s' ls (st ++ [w]) := by
  iintro #Ht
  ihave %hsrc := tyOk_src $$ Ht
  iapply (tyOk_mono (s := s) AT_UNKNOWN w
    (src_push hS (fun h0 => by omega) hsrc)
    (wit_push hT) (fun j' v h => .inl (wit_keepL hL j' v h)))
  isplit
  · iexact Ht
  · iapply tyV_unknown

spec_holds wp_DUP2 := by
  iintro #Hj K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  rw [hn, exec_DUP2 pc n ε.i s (by omega)] at hc ⊢
  have hC := CF.app' hs (ws := ldxCode T0 S1 (((ε.i.fc.nlocals : Int) + n) * 8) ++
    (sdxCode T0 S1 (((ε.i.fc.nlocals : Int) + (n + 2)) * 8) ++
    (ldxCode T0 S1 (((ε.i.fc.nlocals : Int) + (n + 1)) * 8) ++
    sdxCode T0 S1 (((ε.i.fc.nlocals : Int) + (n + 2 + 1)) * 8)))) (by simp) (by rfl) (by rfl) hc
  obtain ⟨c1, hC⟩ := Seg.append.1 hC
  obtain ⟨c2, hC⟩ := Seg.append.1 hC
  obtain ⟨c3, c4⟩ := Seg.append.1 hC
  -- first copy
  iapply (wp_ldF (ls := ls) (st := st) (j := ε.i.fc.nlocals + n) (show T0 < 32 by decide) c1 hr
    (by push_cast; rfl) (by simp; omega) (by omega)) $$ Hj R
  iintro !> R #Hv
  have hj1 : ε.i.fc.nlocals + n < (ls ++ st).length := by simp; omega
  have hsa : st[n]? = some (ls ++ st)[ε.i.fc.nlocals + n] := by
    rw [List.getElem_append_right (by omega)]; simp [hls]
  generalize (ls ++ st)[ε.i.fc.nlocals + n] = a at hsa ⊢
  have hr1 : RegsOk ε (updX (scr x S1 (((ε.i.fc.nlocals : Int) + n) * 8)) T0 a) :=
    (hr.scr _ _).upd (by decide) _
  ihave #Hv := valOk_updX (x := scr x S1 (((ε.i.fc.nlocals : Int) + n) * 8)) (show T0 ≠ 0 by decide) $$ Hv
  iapply (wp_pushF (ls := ls) (st := st) (show T0 < 32 by decide) (by decide) c2 hr1
    (by rw [hls, hn]; push_cast; omega) (by omega) (by omega)) $$ Hj R Hv
  iintro !> R
  rw [updX_same _ _ _ (show T0 ≠ 0 by decide)]
  -- second copy
  have hr2 := hr1.scr S1 (((ε.i.fc.nlocals : Int) + (n + 2)) * 8)
  iapply (wp_ldF (ls := ls) (st := st ++ [a]) (j := ε.i.fc.nlocals + (n + 1)) (show T0 < 32 by decide) c3 hr2
    (by push_cast; rfl) (by simp; omega) (by omega)) $$ Hj R
  iintro !> R #Hv
  have hj2 : ε.i.fc.nlocals + (n + 1) < (ls ++ (st ++ [a])).length := by simp; omega
  have hsb : (st ++ [a])[n + 1]? = some (ls ++ (st ++ [a]))[ε.i.fc.nlocals + (n + 1)] := by
    rw [List.getElem_append_right (by omega)]; simp [hls]
  have hsb' : st[n + 1]? = (st ++ [a])[n + 1]? := by rw [List.getElem?_append_left (by omega)]
  generalize (ls ++ (st ++ [a]))[ε.i.fc.nlocals + (n + 1)] = b at hsb ⊢
  have hr3 : RegsOk ε (updX (scr (scr (updX (scr x S1 (((ε.i.fc.nlocals : Int) + n) * 8)) T0 a) S1
      (((ε.i.fc.nlocals : Int) + (n + 2)) * 8)) S1 (((ε.i.fc.nlocals : Int) + (n + 1)) * 8)) T0 b) :=
    (hr2.scr _ _).upd (by decide) _
  ihave #Hv := valOk_updX (x := scr (scr (updX (scr x S1 (((ε.i.fc.nlocals : Int) + n) * 8)) T0 a) S1
      (((ε.i.fc.nlocals : Int) + (n + 2)) * 8)) S1 (((ε.i.fc.nlocals : Int) + (n + 1)) * 8))
    (show T0 ≠ 0 by decide) $$ Hv
  iapply (wp_pushF (ls := ls) (st := st ++ [a]) (show T0 < 32 by decide) (by decide) c4 hr3
    (by simp only [List.length_append, List.length_singleton]; rw [hls, hn]; push_cast; omega)
    (by simp; omega) (by simp; omega)) $$ Hj R Hv
  iintro !> R
  rw [updX_same _ _ _ (show T0 ≠ 0 by decide)]
  ihave #Ht1 := tyOk_dup (s := s) (s' := { s with stype := s.stype.set (n + 2) (s.stype.getD n 0), ssrc := s.ssrc.set (n + 2) (s.ssrc.getD n (-1)) }) (ls := ls) hsa (by simp [hn]) (by simp [hn]) rfl $$ Ht
  unfold KF
  simp only [List.length_append, Nat.add_assoc]
  iapply K $$ %_ %f %ls %(st ++ [a] ++ [b]) %⟨hr3.scr _ _, hf, hls, by simp [hn]⟩ [] R HV
  iapply (tyOk_dup (k := n + 1) (by rw [← hsb', hsb'.trans hsb])
    (by simp [hn, List.getD_eq_getElem?_getD, List.getElem?_set])
    (by simp [hn, List.getD_eq_getElem?_getD, List.getElem?_set]) (by rfl)) $$ Ht1

spec_holds wp_GET_GLOBAL := by
  iintro #Hj K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  rw [exec_GET_GLOBAL pc st.length ε.i s (by omega)] at hc ⊢
  have hC := CF.app' hs (ws := ldxCode T0 S7 ((ε.i.fc.u16 (pc + 1) : Int) * 8) ++
    sdxCode T0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) (by simp) (by rfl) (by rfl) hc
  obtain ⟨c1, c2⟩ := Seg.append.1 hC
  iapply (wp_ldG (ls := ls) (st := st) (show T0 < 32 by decide) c1 hr rfl hg) $$ Hj R
  iintro !> %v R #Hv
  have hr1 : RegsOk ε (updX (scr x S7 ((ε.i.fc.u16 (pc + 1) : Int) * 8)) T0 v) :=
    (hr.scr _ _).upd (by decide) _
  ihave #Hv := valOk_updX (x := scr x S7 ((ε.i.fc.u16 (pc + 1) : Int) * 8)) (show T0 ≠ 0 by decide) $$ Hv
  iapply (wp_pushF (ls := ls) (st := st) (show T0 < 32 by decide) (by decide) c2 hr1
    (by rw [hls]; push_cast; rfl) (by omega) (by omega)) $$ Hj R Hv
  iintro !> R
  rw [updX_same _ _ _ (show T0 ≠ 0 by decide)]
  unfold KF
  simp only [List.length_append]
  iapply K $$ %_ %f %ls %(st ++ [v]) %⟨hr1.scr _ _, hf, hls, by simp⟩ [] R HV
  iapply (tyOk_pushU (by rfl) (by rfl) (by rfl)) $$ Ht

spec_holds wp_SET_GLOBAL := by
  iintro #Hj K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  rw [List.length_append, List.length_singleton, exec_SET_GLOBAL pc st.length ε.i s (by omega)] at hc ⊢
  have hC := CF.app' hs (ws := ldxCode T0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) ++
    sdxCode T0 S7 ((ε.i.fc.u16 (pc + 1) : Int) * 8)) (by simp) (by rfl) (by rfl) hc
  obtain ⟨c1, c2⟩ := Seg.append.1 hC
  iapply (wp_ldF (ls := ls) (st := st ++ [v]) (j := ε.i.fc.nlocals + st.length) (show T0 < 32 by decide) c1 hr
    (by push_cast; rfl) (by simp; omega) (by omega)) $$ Hj R
  iintro !> R #Hv
  have hj1 : ε.i.fc.nlocals + st.length < (ls ++ (st ++ [v])).length := by simp; omega
  have hval : (ls ++ (st ++ [v]))[ε.i.fc.nlocals + st.length] = v := by
    rw [List.getElem_append_right (by omega)]; simp [hls]
  generalize (ls ++ (st ++ [v]))[ε.i.fc.nlocals + st.length] = w at hval ⊢
  subst hval
  have hr1 : RegsOk ε (updX (scr x S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) T0 w) :=
    (hr.scr _ _).upd (by decide) _
  ihave #Hv := valOk_updX (x := scr x S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) (show T0 ≠ 0 by decide) $$ Hv
  iapply (wp_stG (ls := ls) (st := st ++ [w]) (show T0 < 32 by decide) (by decide) c2 hr1 rfl hg) $$ Hj R Hv
  iintro !> R
  ihave R := jRes_pop $$ R
  unfold KF
  simp only [List.length_append]
  iapply K $$ %_ %f %ls %st %⟨hr1.scr _ _, hf, hls, rfl⟩ [] R HV
  iapply (tyOk_congr (s := s) (by rfl) (by rfl) (by rfl))
  iapply tyOk_pop $$ Ht

end

theorem src_setL {s s' : JS} {ls st : List (BitVec 64)} {v : BitVec 64} {u : Nat}
    (hS : s'.ssrc = (List.range s.ssrc.length).map fun k =>
        if k < st.length ∧ s.ssrc.getD k (-1) = (u : Int) then -1 else s.ssrc.getD k (-1))
    (h : SrcOk s ls (st ++ [v])) : SrcOk s' (ls.set u v) st := by
  intro k hk h0
  have hg : ∀ (L : Nat) (g : Nat → Int), ((List.range L).map g).getD k (-1) = if k < L then g k else -1 := by
    intro L g; by_cases h : k < L <;> simp [List.getD_eq_getElem?_getD, h]
  rw [hS, hg] at h0 ⊢
  by_cases hkl : k < s.ssrc.length
  · rw [if_pos hkl] at h0 ⊢
    by_cases hu : s.ssrc.getD k (-1) = (u : Int)
    · rw [if_pos ⟨hk, hu⟩] at h0; omega
    · rw [if_neg (fun h => hu h.2)] at h0 ⊢
      rw [List.getElem?_set_ne (by omega)]
      have := h k (by simp; omega) h0
      rwa [List.getElem?_append_left hk] at this
  · rw [if_neg hkl] at h0; omega

theorem wit_setL {s s' : JS} {ls st : List (BitVec 64)} {v : BitVec 64} {u : Nat}
    (hL : s'.ltype = s.ltype.set u (s.stype.getD st.length 0)) :
    ∀ j w, (ls.set u v)[j]? = some w → Wit s ls (st ++ [v]) (s'.ltype.getD j 0) w := by
  intro j w h
  rw [hL]
  by_cases hj : j = u
  · subst hj
    have hu : j < ls.length := by
      rcases Nat.lt_or_ge j ls.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h
    rw [List.getElem?_set_self hu] at h; cases h
    rcases getD_set_self s.ltype j (s.stype.getD st.length 0) 0 with e | e <;> rw [e]
    · right; left; exact ⟨st.length, by simp, rfl⟩
    · left; rfl
  · rw [List.getElem?_set_ne (Ne.symm hj)] at h
    right; right
    exact ⟨j, h, by simp [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm hj]⟩

section
variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Jit.wp_epi.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}

spec_holds wp_SET_LOCAL := by
  iintro #Hj K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  rw [List.length_append, List.length_singleton, exec_SET_LOCAL pc st.length ε.i s (by omega)] at hc ⊢
  generalize ε.i.fc.u16 (pc + 1) = u at hu hc ⊢
  have hC := CF.app' hs (ws := ldxCode T0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) ++
    sdxCode T0 S1 (localOff u)) (by simp) (by rfl) (by rfl) hc
  obtain ⟨c1, c2⟩ := Seg.append.1 hC
  iapply (wp_ldF (ls := ls) (st := st ++ [v]) (j := ε.i.fc.nlocals + st.length) (show T0 < 32 by decide) c1 hr
    (by push_cast; rfl) (by simp; omega) (by omega)) $$ Hj R
  iintro !> R #Hv
  have hj1 : ε.i.fc.nlocals + st.length < (ls ++ (st ++ [v])).length := by simp; omega
  have hval : (ls ++ (st ++ [v]))[ε.i.fc.nlocals + st.length] = v := by
    rw [List.getElem_append_right (by omega)]; simp [hls]
  generalize (ls ++ (st ++ [v]))[ε.i.fc.nlocals + st.length] = w at hval ⊢
  subst hval
  have hr1 : RegsOk ε (updX (scr x S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) T0 w) :=
    (hr.scr _ _).upd (by decide) _
  ihave #Hv := valOk_updX (x := scr x S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) (show T0 ≠ 0 by decide) $$ Hv
  iapply (wp_stF (ls := ls) (st := st ++ [w]) (j := u) (show T0 < 32 by decide) (by decide) c2 hr1
    (by simp only [localOff]) (by simp; omega) (by omega) (ls' := ls.set u w) (st' := st ++ [w])
    ⟨by rw [updX_same _ _ _ (show T0 ≠ 0 by decide), List.set_append_left _ _ hu], by simp⟩) $$ Hj R Hv
  iintro !> R
  ihave R := jRes_pop $$ R
  ihave %hsrc := tyOk_src $$ Ht
  unfold KF
  simp only [List.length_append]
  iapply K $$ %_ %f %(ls.set u w) %st %⟨hr1.scr _ _, hf, by simp [hls], rfl⟩ [] R HV
  iapply (tyOk_mono0 (s := s) (ls := ls) (st := st ++ [w]) (src_setL (by rfl) hsrc)
    (by exact fun k v h => wit_pop k v h) (wit_setL (by rfl))) $$ Ht

end

/-! ## Lifting the emitter rules to code segments -/

section
variable [G : EngineGS]

variable [Holds SafeJIT.Jit.wp_epi.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]

end

/-! ## CONST -/

section
variable (pc n : Nat) (i : JIn) (s : JS)

end

/-! ### CONST -/

section
variable [G : EngineGS] [HG : HeapGS]

variable [Holds SafeJIT.Jit.wp_epi.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]

omit HG in
theorem wp_boxW {i : JIn} {E : CoPset} {B : Addr} {n : Nat} {x f : Nat → BitVec 64} {Φ : Byte → IP}
    (hC : Seg (compile i).buf n boxW) :
    ⊢ codeAt B (compile i).buf -∗
      ▷ WP (AExpr.run ⟨ipc B (n + 3), updX x T0 (((x T0 <<< 32) >>> 32) ||| x S2), f⟩)
        @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B n, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h1 := Seg.cons.1 hC
  have h2 := Seg.cons.1 h1.2
  have c1 : Seg (compile i).buf n [(Instr.slli (rg T0) (rg T0) (BitVec.ofInt 6 32)).encode] :=
    Seg.cons.2 ⟨h1.1, fun _ h => by simp at h⟩
  have c2 : Seg (compile i).buf (n + 1) [(Instr.srli (rg T0) (rg T0) (BitVec.ofInt 6 32)).encode] :=
    Seg.cons.2 ⟨h2.1, fun _ h => by simp at h⟩
  have c3 : Seg (compile i).buf (n + 1 + 1) [(Instr.or (rg T0) (rg T0) (rg S2)).encode] := h2.2
  have t3 : T0 < 32 := by decide
  have tS : S2 < 32 := by decide
  have hsh : (0 : Int) ≤ 32 ∧ (32 : Int) < 64 := by decide
  iintro #Hc H
  iapply (wp_seg (x' := updX x T0 (x T0 <<< (BitVec.ofInt 6 32))) (f' := f)
    (fun s => by rw [SLLI_eq t3 t3 hsh, exec_put])
    (fun s hs hc => wp_SLLI t3 t3 hsh hs hc) c1 (Nat.le_of_lt (Seg.lt hC))) $$ Hc
  inext
  iapply (wp_seg (x' := updX (updX x T0 (x T0 <<< (BitVec.ofInt 6 32))) T0
      ((updX x T0 (x T0 <<< (BitVec.ofInt 6 32))) T0 >>> (BitVec.ofInt 6 32))) (f' := f)
    (fun s => by rw [SRLI_eq t3 t3 hsh, exec_put])
    (fun s hs hc => wp_SRLI t3 t3 hsh hs hc) c2 (Nat.le_of_lt (Seg.lt h1.2))) $$ Hc
  inext
  iapply (wp_seg (fun s => by rw [OR_eq t3 t3 tS, exec_put])
    (fun s hs hc => wp_OR t3 t3 tS hs hc) c3 (Nat.le_of_lt (Seg.lt h2.2))) $$ Hc
  have e : updX (updX (updX x T0 (x T0 <<< BitVec.ofInt 6 32)) T0
                (updX x T0 (x T0 <<< BitVec.ofInt 6 32) T0 >>> BitVec.ofInt 6 32)) T0
              ((updX (updX x T0 (x T0 <<< BitVec.ofInt 6 32)) T0
                  (updX x T0 (x T0 <<< BitVec.ofInt 6 32) T0 >>> BitVec.ofInt 6 32) T0) |||
                (updX (updX x T0 (x T0 <<< BitVec.ofInt 6 32)) T0
                  (updX x T0 (x T0 <<< BitVec.ofInt 6 32) T0 >>> BitVec.ofInt 6 32) S2)) =
      updX x T0 (((x T0 <<< 32) >>> 32) ||| x S2) := by
    funext r; simp [updX, T0, S2]; split <;> rfl
  simp only [e, List.length_singleton, show n + 1 + 1 + 1 = n + 3 by omega]
  iexact H

variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}

/-- The constant `u` of the compiled function is a valid value. -/
theorem jRes_const {u : Nat} {v : BitVec 64} (hu : u < ε.i.fc.nconsts) (hv : ε.i.consts.getD u 0 = v) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls st -∗ jRes ε Φ ls st ∗ □ valOk v := by
  iintro #Hj R
  ihave %hp := jCtx_pure $$ Hj
  unfold jCtx; icases Hj with ⟨%hc, -, #Ho, -⟩
  ihave %hfn := objAt_fn $$ Ho
  unfold jRes vmWorld
  icases R with ⟨%h, Hw, Hs, F0, F8, F16, F24, Hv, Hsl, ⟨HW, HG, HJ, HD⟩, HK⟩
  ihave ⟨HW, #Hcs⟩ := rtWorld_consts $$ Ho HW
  isplitl [Hw Hs F0 F8 F16 F24 Hv Hsl HW HG HJ HD HK]
  · isplitl []; · ipureintro; exact h
    iframe
  have hl : u < ε.fi.consts.length := by rw [hfn.2.2.1, ← hc.2.1]; exact hu
  have he : ε.fi.consts[u] = v := by
    rw [← hv, hc.2.2.1]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  rw [← he]
  iapply (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hl)) $$ Hcs

omit G HG in
theorem isNum_box (a : BitVec 64) : IsNum (((a <<< 32) >>> 32) ||| INT_BOX) := by
  right; unfold INT_BOX; bv_decide

omit G HG in
theorem constTy_arr (v : BitVec 64) : (if v >>> 48 < 0xFFF9#64 then AT_DOUBLE
    else if v = V_TRUE ∨ v = V_FALSE then AT_BOOL else AT_UNKNOWN) ≠ AT_ARRAY := by
  repeat' split
  all_goals decide

omit G HG in
theorem constTy_bool (v : BitVec 64) : (if v >>> 48 < 0xFFF9#64 then AT_DOUBLE
    else if v = V_TRUE ∨ v = V_FALSE then AT_BOOL else AT_UNKNOWN) = AT_BOOL → v = V_TRUE ∨ v = V_FALSE := by
  repeat' split
  all_goals simp_all [AT_BOOL, AT_DOUBLE, AT_UNKNOWN]

spec_holds wp_CONST := by
  iintro #Hj K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  ihave #Hc := jCtx_code $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  obtain ⟨v, hv⟩ : ∃ v, ε.i.consts.getD (ε.i.fc.u16 (pc + 1)) 0 = v := ⟨_, rfl⟩
  ihave ⟨R, #Hk⟩ := jRes_const hu hv $$ Hj R
  by_cases h : v >>> 48 = 0xFFF9#64
  · rw [exec_CONST_int pc st.length ε.i s hv (by omega) h] at hc ⊢
    have r := BitVec.toInt_lt (x := v.setWidth 32)
    have r' := BitVec.le_toInt (x := v.setWidth 32)
    have hC := CF.app' hs (ws := liCode T0 (v.setWidth 32).toInt ++ boxW ++
      sdxCode T0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) (by simp) (by rfl) (by rfl) hc
    obtain ⟨c12, c3⟩ := Seg.append.1 hC
    obtain ⟨c1, c2⟩ := Seg.append.1 c12
    iapply (wp_li (show T0 < 32 by decide) (by decide) _ (by omega) (by omega) c1 hr.1) $$ Hc
    inext
    iapply (wp_boxW c2) $$ Hc
    inext
    have hr1 := (hr.upd (j := T0) (by decide) (BitVec.ofInt 64 (v.setWidth 32).toInt)).upd (j := T0) (by decide)
      (((updX x T0 (BitVec.ofInt 64 (v.setWidth 32).toInt)) T0 <<< 32 >>> 32) |||
        (updX x T0 (BitVec.ofInt 64 (v.setWidth 32).toInt)) S2)
    rw [show s.buf.length + (liCode T0 (v.setWidth 32).toInt ++ boxW).length =
      s.buf.length + (liCode T0 (v.setWidth 32).toInt).length + 3 by simp [boxW]; omega] at c3
    iapply (wp_pushF (ls := ls) (st := st) (show T0 < 32 by decide) (by decide) c3 hr1
      (by rw [hls]; push_cast; rfl) (by omega) (by omega)) $$ Hj R
    · unfold valOk; ileft; ipureintro
      rw [updX_same _ _ _ (show T0 ≠ 0 by decide)]
      simp only [updX, show S2 = T0 ↔ False by decide, false_and, if_false, hr.2.2.2.1]
      exact isNum_box _
    iintro !> R
    unfold KF
    simp only [List.length_append, Nat.add_assoc, boxW, List.length_cons, List.length_nil, Nat.zero_add,
      show ∀ k, 1 + (1 + (1 + k)) = 3 + k from fun k => by omega]
    iapply K $$ %_ %f %ls %_ %⟨hr1.scr _ _, hf, hls, by simp⟩ [] R HV
    iapply (tyOk_pushT (by rfl) (by rfl) (by rfl))
    isplit
    · iexact Ht
    · iapply tyV_triv (by decide) (fun h => absurd h (by decide))
  · rw [exec_CONST_other pc st.length ε.i s hv (by omega) h] at hc ⊢
    have r := BitVec.toInt_lt (x := v)
    have r' := BitVec.le_toInt (x := v)
    have hC := CF.app' hs (ws := liCode T0 v.toInt ++
      sdxCode T0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) (by simp) (by rfl) (by rfl) hc
    obtain ⟨c1, c2⟩ := Seg.append.1 hC
    iapply (wp_li (show T0 < 32 by decide) (by decide) _ (by omega) (by omega) c1 hr.1) $$ Hc
    inext
    rw [BitVec.ofInt_toInt]
    have hr1 := hr.upd (j := T0) (by decide) v
    ihave #Hv := valOk_updX (x := x) (show T0 ≠ 0 by decide) $$ Hk
    iapply (wp_pushF (ls := ls) (st := st) (show T0 < 32 by decide) (by decide) c2 hr1
      (by rw [hls]; push_cast; rfl) (by omega) (by omega)) $$ Hj R Hv
    iintro !> R
    rw [updX_same _ _ _ (show T0 ≠ 0 by decide)]
    unfold KF
    simp only [List.length_append, Nat.add_assoc]
    iapply K $$ %_ %f %ls %_ %⟨hr1.scr _ _, hf, hls, by simp⟩ [] R HV
    iapply (tyOk_pushT (by rfl) (by rfl) (by rfl))
    isplit
    · iexact Ht
    · iapply tyV_triv (constTy_arr v) (constTy_bool v)

end

/-! ### Deoptimization without feedback, `JMP` -/

theorem exec_NOFB {pc op : Nat} {d : Int} {i : JIn} {s : JS} (h : collectsFeedback op ∧ fbAt i pc = 0) :
    exec (genInsn pc op d) i s = (0, (exec (deoptIf BEQ ZERO ZERO) i s).2) := by
  simp only [genInsn, exec_bind, exec_read]
  rw [if_pos h]
  simp [exec_map]

section
variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Jit.wp_epi.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}

spec_holds wp_NOFB := by
  rw [exec_NOFB h] at hc ⊢
  iintro #Hj D R
  ihave #Hc := jCtx_code $$ Hj
  have hg : (exec (deoptIf BEQ ZERO ZERO) ε.i s).2.guards ≠ [] := by
    by_cases h64 : s.guards.length = 64
    · exfalso; have := hc.1; simp [deoptIf, exec_bind, h64, fail] at this
    · rw [exec_deoptIf _ _ _ _ _ h64]; simp
  iapply (wp_deoptIf (x := x) (f := f) (show ZERO < 32 by decide) (show ZERO < 32 by decide)
    (by unfold BrF3; decide) hs hc) $$ Hc
  iintro !>
  simp only [brCond, BEQ, beq_self_eq_true, if_true]
  unfold KD; iapply D $$ %hg %x %f %⟨hr, hf⟩ R

spec_holds wp_JMP := by
  rw [exec_JMP] at hc
  have hpm : 0 ≤ (loopEnd ε.i).pcMap.getD (ε.i.fc.u16 (pc + 1)) (-1) := by
    have hc' := hc; rw [exec_jumpToPc] at hc'
    exact ((hc'.2 s.buf.length (Nat.le_refl _) (by simp)).2.1 _ (by simp)).1
  iintro #Hj K R #HV
  ihave #Hc := jCtx_code $$ Hj
  iapply (wp_jumpToPc hc) $$ Hc
  iintro !>
  unfold KJ; iapply K $$ %x %f %ls %st %⟨hr, hf, hls, hd, hpm⟩ R
  iintro !>; iexact HV

end

/-! ### `RETURN` -/

section
variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Jit.wp_epi.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}

theorem slots_close {a : Addr} {vs : List (BitVec 64)} {k N : Nat} (hk : vs.length = k) (h : k ≤ N) :
    vstk a vs ∗ slots (a + BitVec.ofNat 64 (8 * k)) (N - k) ⊢ slots a N := by
  have e := slots_split (a := a) (b := a + BitVec.ofNat 64 (8 * k)) k (N - k) rfl
  rw [Nat.add_sub_cancel' h] at e
  subst hk
  iintro ⟨Hv, Hs⟩
  iapply e.2
  isplitl [Hv]
  · iapply vstk_slots $$ Hv
  · iexact Hs

spec_holds wp_RETURN := by
  iintro #Hj R
  ihave %hp := jCtx_frm $$ Hj
  ihave #Hc := jCtx_code $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  ihave ⟨%hN, R⟩ := jRes_len $$ R
  simp only [List.length_append, List.length_singleton] at hN
  rw [List.length_append, List.length_singleton, exec_RETURN ε.i s (by omega)] at hc
  let s1 : JS := { s with buf := s.buf ++ (ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) ++ retW) }
  have hS1 : StW s1 := (Ext.app (s' := s1) hs (by simp [s1]) rfl rfl rfl rfl rfl rfl).sw
  obtain ⟨c0, c1⟩ := CF.split (s1 := s1) (by simp [s1]) (ext_exec (fun σ => jumpBack_spec _ σ) ε.i hS1) hc
  have hC := CF.app' hs (ws := ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) ++ retW) (by rfl) (by rfl) (by rfl) c0
  obtain ⟨cl, cr⟩ := Seg.append.1 hC
  have hsd := (Seg.cons.1 cr).1
  have hadd := (Seg.cons.1 (Seg.cons.1 cr).2).1
  iapply (wp_ldF (ls := ls) (st := st ++ [v]) (j := ε.i.fc.nlocals + st.length) (show A0 < 32 by decide) cl hr
    (by push_cast; rfl) (by simp; omega) (by omega)) $$ Hj R
  iintro !> R #Hv
  have hj1 : ε.i.fc.nlocals + st.length < (ls ++ (st ++ [v])).length := by simp; omega
  have hval : (ls ++ (st ++ [v]))[ε.i.fc.nlocals + st.length] = v := by
    rw [List.getElem_append_right (by omega)]; simp [hls]
  generalize (ls ++ (st ++ [v]))[ε.i.fc.nlocals + st.length] = w at hval ⊢
  subst hval
  have hr1 : RegsOk ε (updX (scr x S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) A0 w) :=
    (hr.scr _ _).upd (by decide) _
  unfold jCtx; icases Hj with ⟨%hj, -, -, -, -, -⟩
  obtain ⟨hok, -, -, -, -, -, -, -, -, hfr, hsp0, hk, -⟩ := hj
  unfold jRes; icases R with ⟨%hN', Hw, Hs, F0, F8, F16, F24, Hvs, Hsl, HW, HK⟩
  ihave ⟨⟨%w0, F24⟩, -⟩ := anyBytes_succ8 0 $$ F24
  iapply (wp_jit_sd (off := BitVec.ofInt 12 24) hsd (by decide) (by decide)
    (by rw [hr1.2.2.2.2.2.2.1]; rfl) (by bv_omega) rfl rfl) $$ Hc F24
  iintro !> F24
  iapply (wp_jit_addi hadd (by decide) (by decide)) $$ Hc
  iintro !>
  have hr2 := hr1.upd (j := A0) (by decide)
    ((updX (scr x S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) A0 w) ZERO + (BitVec.ofInt 12 0).signExtend 64)
  rw [show s.buf.length + (ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)).length + 1 + 1 =
    s1.buf.length by simp [s1, retW]; omega]
  iapply (wp_jumpBack hS1 c1) $$ Hc
  iintro !>
  rw [show s1.epilogue = (proCode ε.i).length + 3 from hep]
  have he := wp_epi (E := ⊤) (B := ε.B) hok (x0 := ε.x0) (f := f) (Φ := Φ) (by rw [hr2.2.1]; bv_omega)
    (by rw [hr2.2.1]; bv_omega) hr2.2.2.2.2.2.2.2.2.2
  rw [hr2.2.1] at he
  iapply he $$ Hc Hw
  iintro %x' %⟨hcl, ha0⟩ Hw
  ihave Hs := jStk_close hk $$ [Hs Hw]
  · isplitl [Hs]; · iexact Hs
    iexact Hw
  unfold jKontR jKont
  icases HK with ⟨-, HL, HK⟩
  iapply HK $$ %HG %x' %f %⟨hcl, hf⟩ [] HL Hs HW
  · iapply epT_refl
  ileft
  isplitr
  · ipureintro
    rw [show (10 : Nat) = A0 from rfl, ha0, updX_same _ _ _ (by decide)]
    simp [updX, ZERO, A0, hr.1]
  iframe F0 F8 F16
  isplitl [F24]
  · iexists w
    rw [updX_same _ _ _ (by decide)]
    iframe F24; iexact Hv
  iapply (slots_close (vs := ls ++ (st ++ [w])) (k := ls.length + (st ++ [w]).length) (by simp) (by simp; omega)) $$ [Hvs Hsl]
  isplitl [Hvs]; · iexact Hvs
  simp only [List.length_append, List.length_singleton]
  iexact Hsl

end
end SafeJIT.Jit
