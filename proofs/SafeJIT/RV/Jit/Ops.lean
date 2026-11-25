import SafeJIT.RV.Jit.Intf.Ops
import SafeJIT.RV.Jit.Em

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
  ihave ⟨Hp, #Hok, Hcl⟩ := jRes_get j (by simpa using hj) hjl $$ R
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
  ihave ⟨Hp, Hcl⟩ := jRes_set j hj hjl $$ R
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
    (hC : Seg (compile ε.i).buf n (ldxCode rd S7 off)) (hr : RegsOk ε x ls) (hoff : off = (g : Int) * 8)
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
    (hC : Seg (compile ε.i).buf n (sdxCode rs S7 off)) (hr : RegsOk ε x ls) (hoff : off = (g : Int) * 8)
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

section
variable [G : EngineGS] [HG : HeapGS]

variable [Holds SafeJIT.Jit.wp_epi.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]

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
  unfold jRes jResM vmWorld
  icases R with ⟨%lm, %hlm, ⟨%h, Hw, Hs, F0, F8, F16, F24, Hv, Hsl, ⟨HW, HG, HJ, HD⟩, HK⟩, #Hl⟩
  ihave ⟨HW, #Hcs⟩ := rtWorld_consts $$ Ho HW
  isplitl [Hw Hs F0 F8 F16 F24 Hv Hsl HW HG HJ HD HK]
  · iexists lm
    isplitr; · ipureintro; exact hlm
    isplitl [Hw Hs F0 F8 F16 F24 Hv Hsl HW HG HJ HD HK]
    · isplitl []; · ipureintro; exact h
      iframe
    iexact Hl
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

end

/-! ### The virtual operand stack -/

section
variable [G : EngineGS] [HG : HeapGS]

variable [Holds SafeJIT.Jit.wp_epi.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_boxWr.Stmt]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {pc q n : Nat} {s : JS}

spec_holds wp_mvW := by
  iintro #Hc H
  iapply (wp_seg (x' := updX x rd (x a + (BitVec.ofInt 12 0).signExtend 64)) (f' := f)
    (fun s => by rw [ADDI_eq 0 h1 h2, exec_put]) (fun s hs hc => wp_ADDI h1 h2 hs hc) hC
    (Nat.le_of_lt (Seg.lt hC))) $$ Hc
  rw [show x a + (BitVec.ofInt 12 0).signExtend 64 = x a by simp]
  iexact H

spec_holds wp_pushV := by
  iintro #Hj R #Hv K
  ihave #Hc := jCtx_code $$ Hj
  iapply (wp_mvW (preg_lt st.length) h1 hC) $$ Hc
  inext
  ihave R := jResP_push (ε := ε) (Φ := Φ) (pk := pk) (pa := pa) (pb := pb) (x := x) (ls := ls) (st := st)
    (x' := updX x (preg st.length) (x rs)) (K := P_REG) (a := 0) (v := x rs) rfl rfl
    (fun k h1 h2 => updX_ne _ _ _ _ (preg_ne h2 (by omega)))
    (by simp [pval, updX_same _ _ _ (preg_ne0 _)]) (by intro h; cases h)
    (by simp only [NPOOL] at hb ⊢; omega) hk ha $$ [R Hv]
  · iframe R; iexact Hv
  iapply K $$ R

/-- Load local `l` into `rd`. -/
theorem wp_lLoc {rd l : Nat} (h1 : rd < 32) (h0 : rd ≠ 0) (hC : Seg (compile ε.i).buf n (lLocW rd l))
    (hr : RegsOk ε x ls) (hls : ls.length = ε.i.fc.nlocals) (hl : l < ls.length) {st' : List (BitVec 64)} :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls st' -∗
      ▷ (∀ x' : Nat → BitVec 64, ⌜x' rd = ls[l] ∧ ∀ j, j ≠ rd → j ≠ T6 → x' j = x j⌝ -∗ jRes ε Φ ls st' -∗
        WP (AExpr.run ⟨ipc ε.B (n + (lLocW rd l).length), x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B n, x, f⟩) {{ Φ }} := by
  unfold lLocW at hC ⊢
  by_cases hn : (l : Int) < NLREG
  · simp only [if_pos hn, Int.toNat_natCast] at hC ⊢
    iintro #Hj R K
    ihave #Hc := jCtx_code $$ Hj
    iapply (wp_mvW h1 (locReg_lt _) hC) $$ Hc
    inext
    iapply K $$ %_ %⟨by
      rw [updX_same _ _ _ h0]; exact hr.2.2.2.2.2.2.2.2.2.2 _ _ (by omega) (List.getElem?_eq_getElem hl),
      fun j e1 e2 => updX_ne _ _ _ _ e1⟩ R
  · simp only [if_neg hn] at hC ⊢
    iintro #Hj R K
    ihave %hp := jCtx_frm $$ Hj
    obtain ⟨-, -, -, -, hnl, -⟩ := hp
    iapply (wp_ldF (st := st') (j := l) h1 hC hr (by simp [localOff]) (by simp; omega) (by omega)
      (by omega)) $$ Hj R
    have hst : (ls ++ st')[l]'(by simp; omega) = ls[l] := List.getElem_append_left hl
    simp only [hst]
    iintro !> R -
    iapply K $$ %_ %⟨updX_same _ _ _ h0, fun j e1 e2 => by rw [updX_ne _ _ _ _ e1, scr_ne e2]⟩ R

spec_holds wp_convLocal := by
  induction c generalizing pk k x n with
  | zero =>
    simp only [convW, convK, List.length_nil, Nat.add_zero]
    iintro #Hj R K
    iapply K $$ %x %(fun _ _ _ => rfl) R
  | succ c ih =>
    replace hkc := hkc.resolve_left (Nat.succ_ne_zero c)
    simp only [convW, convK] at hC ⊢
    by_cases hL : IsLoc l pk pa k
    · simp only [if_pos hL] at hC ⊢
      obtain ⟨c1, c2⟩ := Seg.append.1 hC
      iintro #Hj R K
      ihave %hp := jCtx_frm $$ Hj
      obtain ⟨-, -, -, -, hnl, -⟩ := hp
      ihave ⟨%hP, R⟩ := jResP_pend $$ R
      ihave ⟨R, Hv⟩ := jResP_open $$ R
      iapply (wp_lLoc (preg_lt k) (preg_ne0 k) c1 hr hls hl) $$ Hj R
      iintro !> %x1 %⟨e1, e2⟩ R
      have hT : ∀ r, r ∈ pool → r ≠ T6 := by decide
      have hP' : PendAt (pk.set k P_REG) pa pb x1 ls st := hP.conv hL (by omega)
        (fun j a b e => e2 _ (preg_ne' e (by have := hP.1; omega) (by have := hP.1; omega)) (hT _ (preg_mem j)))
        (by rw [e1]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl])
      have hr1 : RegsOk ε x1 ls := hr.agree (fun j hj => e2 j (fun h => hj (h ▸ preg_cs k))
        (fun h => hj (h ▸ (by decide : T6 ∈ callerSaved))))
      rw [List.length_append, ← Nat.add_assoc]
      ihave R := jResP_close hP' $$ [R Hv]
      · iframe R; iexact Hv
      iapply (ih c2 hr1 (by omega) (.inr (by omega))) $$ Hj R
      iintro %x' %hx' R
      iapply K $$ %x' %(fun j a b => (hx' j a b).trans (e2 j (fun h => a (h ▸ preg_mem k)) b)) R
    · simp only [if_neg hL, List.nil_append] at hC ⊢
      iintro #Hj R K
      iapply (ih hC hr (by omega) (.inr (by omega))) $$ Hj R K

spec_holds wp_fetch := by
  have hkn : ((k : Int)).toNat = k := Int.toNat_natCast k
  unfold lsW at hC ⊢
  simp only [hkn] at hC ⊢
  by_cases hb : (k : Int) < s.pb ∨ s.virt = false
  · simp only [if_pos hb] at hC ⊢
    have hkp : k < s.pb := by
      rcases hb with h | h
      · omega
      · rcases hv with h' | h'
        · exact h'
        · rw [h] at h'; cases h'
    iintro #Hj R K
    ihave %hp := jCtx_frm $$ Hj
    obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
    unfold jResP
    icases R with ⟨%hP, R, #Hv⟩
    have hj : ε.i.fc.nlocals + k < (ls ++ st.take s.pb).length := by simp; omega
    have hst : (ls ++ st.take s.pb)[ε.i.fc.nlocals + k] = st[k] := by
      rw [List.getElem_append_right (by omega)]; simp [hls]
    iapply (wp_ldF (st := st.take s.pb) (j := ε.i.fc.nlocals + k) h1 hC hr (by push_cast; rfl) hj
      (by omega) (by omega)) $$ Hj R
    simp only [hst]
    iintro !> R #Hok
    iapply K $$ %_ %⟨updX_same _ _ _ h0, fun j e1 e2 => by rw [updX_ne _ _ _ _ e1, scr_ne e2]⟩ [R] Hok
    isplitr; · ipureintro; exact hP
    iframe R; iexact Hv
  simp only [if_neg hb] at hC ⊢
  have hpb : s.pb ≤ k := by omega
  have hvt : s.virt = true := by cases h : s.virt <;> simp_all
  iintro #Hj R K
  ihave #Hc := jCtx_code $$ Hj
  ihave ⟨%hP, R⟩ := jResP_pend $$ R
  ihave ⟨R, #Hok⟩ := jResP_val hpb hk $$ R
  have hP1 := (hP.2 k hpb hk).1
  rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hP1
  by_cases hR : s.pkind.getD k 0 = P_REG
  · simp only [if_pos hR] at hC ⊢
    iapply (wp_mvW h1 (preg_lt k) hC) $$ Hc
    inext
    iapply K $$ %_ %⟨by rw [updX_same _ _ _ h0, hP1]; unfold pval; rw [if_pos hR], fun j e1 e2 => updX_ne _ _ _ _ e1⟩ R Hok
  simp only [if_neg hR] at hC ⊢
  by_cases hL : s.pkind.getD k 0 = P_LOCAL
  · simp only [if_pos hL] at hC ⊢
    obtain ⟨hal, ha16⟩ := (hP.2 k hpb hk).2 hL
    generalize ha : s.parg.getD k 0 = a at hal ha16 hC ⊢ hP1
    rw [setWidth32_toInt ha16] at hC ⊢
    have hv : st[k] = ls[a.toNat] := by
      rw [hP1]; unfold pval; rw [if_neg hR, if_pos hL]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hal]
    unfold lLocW at hC ⊢
    by_cases hn : ((a.toNat : Nat) : Int) < NLREG
    · simp only [if_pos hn, hkn, Int.toNat_natCast] at hC ⊢
      iapply (wp_mvW h1 (locReg_lt _) hC) $$ Hc
      inext
      iapply K $$ %_ %⟨by
        rw [updX_same _ _ _ h0, hv]
        exact hr.2.2.2.2.2.2.2.2.2.2 _ _ (by omega) (List.getElem?_eq_getElem hal),
        fun j e1 e2 => updX_ne _ _ _ _ e1⟩ R Hok
    · simp only [if_neg hn] at hC ⊢
      iclear Hok
      unfold jResP
      icases R with ⟨%hP', R, #Hv⟩
      have hj : a.toNat < (ls ++ st.take s.pb).length := by simp; omega
      have hst : (ls ++ st.take s.pb)[a.toNat] = st[k] := by
        rw [List.getElem_append_left hal, hv]
      iapply (wp_ldF (st := st.take s.pb) (j := a.toNat) h1 hC hr (by simp [localOff]) hj
        (by omega) (by omega)) $$ Hj R
      simp only [hst]
      iintro !> R #Hok
      iapply K $$ %_ %⟨updX_same _ _ _ h0, fun j e1 e2 => by rw [updX_ne _ _ _ _ e1, scr_ne e2]⟩ [R] Hok
      isplitr; · ipureintro; exact hP'
      iframe R; iexact Hv
  simp only [if_neg hL] at hC ⊢
  have hv : st[k] = cval (s.parg.getD k 0) := by rw [hP1]; unfold pval; rw [if_neg hR, if_neg hL]
  generalize s.parg.getD k 0 = a at hC hv ⊢
  unfold lConstW at hC ⊢
  by_cases hi : a >>> 48 = 0xFFF9#64
  · simp only [if_pos hi] at hC ⊢
    obtain ⟨c1, c2⟩ := Seg.append.1 hC
    have r := BitVec.toInt_lt (x := a.setWidth 32)
    have r' := BitVec.le_toInt (x := a.setWidth 32)
    iapply (wp_li h1 h0 _ (by omega) (by omega) c1 hr.1) $$ Hc
    inext
    iapply (wp_boxWr h1 h0 h2 c2) $$ Hc
    inext
    rw [List.length_append, show (boxWr rd).length = 3 from rfl, ← Nat.add_assoc]
    iapply K $$ %_ %⟨by
        rw [updX_same _ _ _ h0, updX_same _ _ _ h0, updX_ne _ _ _ _ (Ne.symm h2), hr.2.2.2.1, hv]
        exact cval_int hi,
      fun j e1 e2 => by rw [updX_ne _ _ _ _ e1, updX_ne _ _ _ _ e1]⟩ R Hok
  · simp only [if_neg hi] at hC ⊢
    have r := BitVec.toInt_lt (x := a)
    have r' := BitVec.le_toInt (x := a)
    iapply (wp_li h1 h0 _ (by omega) (by omega) hC hr.1) $$ Hc
    inext
    iapply K $$ %_ %⟨by rw [updX_same _ _ _ h0, hv]; exact cval_other hi,
      fun j e1 e2 => updX_ne _ _ _ _ e1⟩ R Hok

end

/-! ### Flushing the pending slots -/

/-- A state whose loads of the slot `k` read the pending slot `k`. -/
def pendS (pk : List Nat) (pa : List (BitVec 64)) (k : Nat) : JS :=
  ⟨[], [], [], 0, 0, [], 0, [], [], [], false, true, k, pk, pa, 0, [], [], []⟩
@[simp] theorem pendS_pk {pk : List Nat} {pa : List (BitVec 64)} {k : Nat} : (pendS pk pa k).pkind = pk := rfl
@[simp] theorem pendS_pa {pk : List Nat} {pa : List (BitVec 64)} {k : Nat} : (pendS pk pa k).parg = pa := rfl
@[simp] theorem pendS_pb {pk : List Nat} {pa : List (BitVec 64)} {k : Nat} : (pendS pk pa k).pb = k := rfl

section
variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Jit.wp_epi.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_boxWr.Stmt]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {n : Nat}
  {pk : List Nat} {pa : List (BitVec 64)}

/-- Store `rs`, which holds the pending slot `k`, into the frame. -/
theorem wp_matPush {k rs : Nat} (h1 : rs < 32) (h31 : rs ≠ 31) (hk : k < st.length) (hx : x rs = st[k])
    (hC : Seg (compile ε.i).buf n (sdxCode rs S1 (((ε.i.fc.nlocals : Int) + (k : Int)) * 8)))
    (hr : RegsOk ε x ls) (hls : ls.length = ε.i.fc.nlocals) (hm : st.length ≤ ε.i.fc.maxStack) :
    ⊢ jCtx ε Φ -∗ jResP ε Φ pk pa k x ls st -∗
      (∀ x' : Nat → BitVec 64, ⌜∀ j, j ≠ T1 → j ≠ T6 → x' j = x j⌝ -∗
          jResP ε Φ pk pa (k + 1) x' ls st -∗
          WP (AExpr.run ⟨ipc ε.B (n + (sdxCode rs S1 (((ε.i.fc.nlocals : Int) + (k : Int)) * 8)).length), x', f⟩)
            {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B n, x, f⟩) {{ Φ }} := by
  iintro #Hj R K
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  ihave ⟨%hP, R⟩ := jResP_pend $$ R
  ihave ⟨R, #Hok⟩ := jResP_val (Nat.le_refl k) hk $$ R
  ihave ⟨R, Hv⟩ := jResP_open $$ R
  have hlen : (st.take k).length = k := by simp; omega
  iapply (wp_pushF (st := st.take k) h1 h31 hC hr (by rw [hls, hlen]; push_cast; rfl) (by omega) (by omega))
    $$ Hj R
  · rw [hx]; iexact Hok
  iintro !> R
  have ht : st.take k ++ [x rs] = st.take (k + 1) := by
    rw [List.take_add_one, hx, List.getElem?_eq_getElem hk]; rfl
  rw [ht]
  have hP' : PendAt pk pa (k + 1) (scr x S1 (((ε.i.fc.nlocals : Int) + (k : Int)) * 8)) ls st :=
    (hP.agree (fun j _ _ => scr_ne (preg_nT6 j))).mono (Nat.le_succ k)
  ihave Hv := jValP_mono (Nat.le_succ k) $$ Hv
  ihave R := jResP_close hP' $$ [R Hv]
  · iframe R; iexact Hv
  iapply K $$ %_ %(fun j _ e2 => scr_ne e2) R

theorem wp_mat {k : Nat}
    (hC : Seg (compile ε.i).buf n (matW ε.i.fc.nlocals k (pk.getD k 0) (pa.getD k 0)))
    (hr : RegsOk ε x ls) (hls : ls.length = ε.i.fc.nlocals) (hk : k < st.length)
    (hm : st.length ≤ ε.i.fc.maxStack) :
    ⊢ jCtx ε Φ -∗ jResP ε Φ pk pa k x ls st -∗
      (∀ x' : Nat → BitVec 64, ⌜∀ j, j ≠ T1 → j ≠ T6 → x' j = x j⌝ -∗
          jResP ε Φ pk pa (k + 1) x' ls st -∗
          WP (AExpr.run ⟨ipc ε.B (n + (matW ε.i.fc.nlocals k (pk.getD k 0) (pa.getD k 0)).length), x', f⟩)
            {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B n, x, f⟩) {{ Φ }} := by
  iintro #Hj R K
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  ihave ⟨%hP, R⟩ := jResP_pend $$ R
  have hP1 := (hP.2 k (Nat.le_refl k) hk).1
  rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hP1
  have hkn : ((k : Int)).toNat = k := Int.toNat_natCast k
  unfold matW at hC ⊢
  simp only [hkn] at hC ⊢
  by_cases hR : pk.getD k 0 = P_REG
  · simp only [if_pos hR] at hC ⊢
    iapply (wp_matPush (preg_lt k) (preg_nT6 k) hk (by rw [hP1]; unfold pval; rw [if_pos hR]) hC hr hls hm)
      $$ Hj R K
  simp only [if_neg hR] at hC ⊢
  by_cases hL : pk.getD k 0 = P_LOCAL ∧ (pa.getD k 0).toInt < NLREG
  · simp only [if_pos hL] at hC ⊢
    obtain ⟨hal, ha16⟩ := (hP.2 k (Nat.le_refl k) hk).2 hL.1
    have hti : (pa.getD k 0).toInt = (pa.getD k 0).toNat :=
      BitVec.toInt_eq_toNat_of_lt (by omega)
    have hlt : (pa.getD k 0).toNat < NLREG := by have := hL.2; rw [hti] at this; omega
    iapply (wp_matPush (locReg_lt _) (fun h => locReg_nc hlt (h ▸ (by decide : (31 : Nat) ∈ callerSaved))) hk (by
        rw [hP1]; unfold pval; rw [if_neg hR, if_pos hL.1]
        rw [hr.2.2.2.2.2.2.2.2.2.2 _ _ hlt (List.getElem?_eq_getElem hal)]
        rw [List.getD_eq_getElem?_getD (l := ls), List.getElem?_eq_getElem hal]; rfl) hC hr hls hm)
      $$ Hj R K
  simp only [if_neg hL] at hC ⊢
  have hlw : (if pk.getD k 0 = P_LOCAL then lLocW T1 ((pa.getD k 0).setWidth 32).toInt
      else lConstW T1 (pa.getD k 0)) = lsW ε.i.fc.nlocals (pendS pk pa k) T1 k := by
    rw [lsW]; dsimp only [pendS]
    rw [if_neg (show ¬((k : Int) < (k : Int) ∨ true = false) by simp), hkn, if_neg hR]; rfl
  rw [hlw] at hC ⊢
  obtain ⟨c1, c2⟩ := Seg.append.1 hC
  have W := wp_fetch (ε := ε) (Φ := Φ) (f := f) (s := pendS pk pa k) (rd := T1) (k := k) (by decide) (by decide)
    (by decide) c1 hr hls hk (by omega) (.inr rfl)
  simp only [pendS_pk, pendS_pa, pendS_pb] at W
  iapply W $$ Hj R
  iintro !> %x1 %⟨e1, e2⟩ R #Hok
  have hT1 : ∀ j, preg j ≠ T1 := fun j h => absurd (h ▸ preg_mem j) (by decide)
  ihave R := jResP_agree (st := st) (x := x) (y := x1) (fun j _ _ => e2 _ (hT1 j) (preg_nT6 j)) $$ R
  have hr1 : RegsOk ε x1 ls := hr.fetch (by decide) e2
  rw [List.length_append, ← Nat.add_assoc]
  iapply (wp_matPush (show T1 < 32 by decide) (by decide) hk e1 c2 hr1 hls hm) $$ Hj R
  iintro %x' %hx' R
  iapply K $$ %x' %(fun j a b => (hx' j a b).trans (e2 j a b)) R

spec_holds wp_flushW := by
  induction c generalizing k x n with
  | zero =>
    simp only [flushW, List.length_nil, Nat.add_zero]
    iintro #Hj R K
    iapply K $$ %x %(fun _ _ _ => rfl) R
  | succ c ih =>
    simp only [flushW] at hC ⊢
    obtain ⟨c1, c2⟩ := Seg.append.1 hC
    iintro #Hj R K
    iapply (wp_mat c1 hr hls (by omega) hm) $$ Hj R
    iintro %x1 %e1 R
    have hr1 : RegsOk ε x1 ls := hr.agree (fun j hj => e1 j (fun h => hj (h ▸ (by decide)))
      (fun h => hj (h ▸ (by decide))))
    iapply (ih c2 hr1 (by omega)) $$ Hj R
    iintro %x' %hx' R
    rw [show k + 1 + c = k + (c + 1) by omega, Nat.add_assoc, ← List.length_append]
    iapply K $$ %x' %(fun j a b => (hx' j a b).trans (e1 j a b)) R

spec_holds wp_flushBelow := by
  iintro #Hj R K
  ihave ⟨%hP, R⟩ := jResP_pend $$ R
  by_cases hlt : (pb : Int) < m
  · have hc : min (m - pb).toNat NPOOL = (m - pb).toNat := by
      have := hP.1; simp only [NPOOL] at *; omega
    rw [hc] at hC ⊢
    rw [if_pos hlt]
    iapply (wp_flushW hC hr hls (by omega) hm) $$ Hj R
    iintro %x' %hx' R
    rw [show pb + (m - pb).toNat = m.toNat by omega]
    iapply K $$ %x' %hx' R
  · have hc : min (m - pb).toNat NPOOL = 0 := by omega
    rw [hc, if_neg hlt]
    simp only [flushW, List.length_nil, Nat.add_zero]
    iapply K $$ %x %(fun _ _ _ => rfl) R

end

/-! ### The virtual instructions -/

section
variable [G : EngineGS] [HG : HeapGS]

variable [Holds SafeJIT.Jit.wp_epi.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_boxWr.Stmt]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}

spec_holds wp_DUP := by
  iintro #Hj K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have hw := hV.pb
  rw [hn, exec_DUP pc n ε.i s (by omega)] at hc ⊢
  unfold KFP; dsimp only; simp only [List.length_append, List.length_singleton]
  have hC := CF.app' hs (ws := lsW ε.i.fc.nlocals s (preg (n + 1)) n) (by rfl) (by rfl) (by rfl) hc
  iapply (wp_fetch (s := s) (k := n) (preg_lt _) (preg_ne0 _) (preg_nS2 _) hC hr hls (by omega) (by omega)
    (.inr hV.virt)) $$ Hj R
  iintro !> %x1 %⟨e1, e2⟩ R #Hok
  have hr1 : RegsOk ε x1 ls := hr.fetch (preg_cs _) e2
  ihave R := jResP_push (ε := ε) (Φ := Φ) (st := st) (pk := s.pkind) (pa := s.parg) (pb := s.pb) (x := x) (ls := ls)
    (x' := x1) (K := P_REG) (a := 0) (v := st[n]) hn rfl
    (fun k h1 h2 => e2 _ (preg_ne h2 (by simp only [NPOOL]; omega)) (preg_nT6 k))
    (by unfold pval; rw [if_pos rfl, e1]) (by intro h; cases h) (by simp only [NPOOL]; omega)
    (by have := hV.pk; omega) (by have := hV.pa; omega) $$ [R Hok]
  · iframe R; iexact Hok
  have hsn : st[n]? = some st[n] := List.getElem?_eq_getElem _
  ihave %hsrc := tyOk_src $$ Ht
  ihave #Hty := tyOk_getS (ls := ls) hsn $$ Ht
  iapply K $$ %x1 %f %ls %(st ++ [st[n]]) %⟨hr1, hf, hls, by simp [hn], rfl, by rw [Bc.drop_one hn hsn]⟩ [] R HV
  iapply (tyOk_mono (s := s) (s.stype.getD n 0) st[n]
    (src_push (s := s) (r := s.ssrc.getD n (-1)) (by simp [hn])
      (fun h0 => by rw [← hsrc n (by omega) h0]; exact hsn) hsrc)
    (wit_push (s := s) (by simp [hn])) (fun j' v h => .inl (wit_keepL (by rfl) j' v h)))
  iframe Ht Hty

spec_holds wp_DUP2 := by
  iintro #Hj K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have hw := hV.pb
  rw [hn, exec_DUP2 pc n ε.i s (by omega)] at hc ⊢
  rw [show ((n : Int) + 1) = ((n + 1 : Nat) : Int) by push_cast; rfl] at hc ⊢
  unfold KFP; dsimp only; simp only [List.length_append, List.length_singleton]
  have hC := CF.app' hs (ws := lsW ε.i.fc.nlocals s (preg (n + 2)) n ++
    lsW ε.i.fc.nlocals s (preg (n + 3)) ((n + 1 : Nat) : Int)) (by simp) (by rfl) (by rfl) hc
  obtain ⟨c1, c2⟩ := Seg.append.1 hC
  iapply (wp_fetch (s := s) (k := n) (preg_lt _) (preg_ne0 _) (preg_nS2 _) c1 hr hls (by omega) (by omega)
    (.inr hV.virt)) $$ Hj R
  iintro !> %x1 %⟨e1, e2⟩ R #Ha
  have hr1 : RegsOk ε x1 ls := hr.fetch (preg_cs _) e2
  ihave R := jResP_agree (st := st) (x := x) (y := x1)
    (fun k h1 h2 => e2 _ (preg_ne (by omega) (by simp only [NPOOL]; omega)) (preg_nT6 k)) $$ R
  iapply (wp_fetch (s := s) (k := n + 1) (preg_lt _) (preg_ne0 _) (preg_nS2 _)
    c2 hr1 hls (by omega) (by omega) (.inr hV.virt)) $$ Hj R
  iintro !> %x2 %⟨e3, e4⟩ R #Hb
  have hr2 : RegsOk ε x2 ls := hr1.fetch (preg_cs _) e4
  ihave R := jResP_agree (st := st) (x := x1) (y := x2)
    (fun k h1 h2 => e4 _ (preg_ne (by omega) (by simp only [NPOOL]; omega)) (preg_nT6 k)) $$ R
  have e5 : x2 (preg (n + 2)) = st[n] := by
    rw [e4 _ (preg_ne (by omega) (by simp only [NPOOL]; omega)) (preg_nT6 _), e1]
  ihave R := jResP_push (ε := ε) (Φ := Φ) (st := st) (pk := s.pkind) (pa := s.parg) (pb := s.pb) (x := x2) (ls := ls)
    (x' := x2) (K := P_REG) (a := 0) (v := st[n]) hn rfl (fun _ _ _ => rfl)
    (by unfold pval; rw [if_pos rfl, e5]) (by intro h; cases h) (by simp only [NPOOL]; omega)
    (by have := hV.pk; omega) (by have := hV.pa; omega) $$ [R Ha]
  · iframe R; iexact Ha
  ihave R := jResP_push (ε := ε) (Φ := Φ) (st := st ++ [st[n]]) (pk := s.pkind.set (n + 2) P_REG) (pa := s.parg.set (n + 2) 0)
    (pb := min (n + 2) s.pb) (x := x2) (ls := ls)
    (x' := x2) (K := P_REG) (a := 0) (v := st[n + 1]) (d := n + 3)
    (pb' := min (n + 2) s.pb) (by simp [hn]) (by omega) (fun _ _ _ => rfl)
    (by unfold pval; rw [if_pos rfl, e3]) (by intro h; cases h) (by simp only [NPOOL]; omega)
    (by have := hV.pk; simp; omega) (by have := hV.pa; simp; omega) $$ [R Hb]
  · iframe R; iexact Hb
  have hsa : st[n]? = some st[n] := List.getElem?_eq_getElem _
  have hsb : (st ++ [st[n]])[n + 1]? = some st[n + 1] := by
    rw [List.getElem?_append_left (by omega)]; exact List.getElem?_eq_getElem _
  ihave #Ht1 := tyOk_dup (s := s) (s' := { s with stype := s.stype.set (n + 2) (s.stype.getD n 0), ssrc := s.ssrc.set (n + 2) (s.ssrc.getD n (-1)) }) (ls := ls) hsa (by simp [hn]) (by simp [hn]) rfl $$ Ht
  iapply K $$ %x2 %f %ls %(st ++ [st[n]] ++ [st[n + 1]]) %⟨hr2, hf, hls, by simp [hn], rfl,
    by rw [Bc.drop_two hn hsa (List.getElem?_eq_getElem (by omega))]; simp⟩ [] R HV
  iapply (tyOk_dup (k := n + 1) hsb
    (by simp [hn, List.getD_eq_getElem?_getD, List.getElem?_set])
    (by simp [hn, List.getD_eq_getElem?_getD, List.getElem?_set]) (by rfl)) $$ Ht1

spec_holds wp_GET_LOCAL := by
  rw [exec_GET_LOCAL]
  have hj16 := u16_lt ε.i.fc (pc + 1)
  generalize ε.i.fc.u16 (pc + 1) = j at hj hj16 ⊢
  iintro #Hj K #Ht R HV
  have hw := hV.pb
  ihave ⟨%hP, R⟩ := jResP_pend $$ R
  ihave ⟨R, Hv⟩ := jResP_open $$ R
  ihave ⟨R, #Hl⟩ := jRes_valL $$ R
  ihave R := jResP_close hP $$ [R Hv]
  · iframe R; iexact Hv
  have hlj : ls[j]? = some ls[j] := List.getElem?_eq_getElem hj
  ihave #Hok : □ valOk ls[j] $$ [Hl]
  · imodintro; iapply Hl $$ %j %_ %hlj
  have hjn : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  ihave R := jResP_push (ε := ε) (Φ := Φ) (st := st) (pk := s.pkind) (pa := s.parg) (pb := s.pb) (x := x) (ls := ls)
    (x' := x) (K := P_LOCAL) (a := BitVec.ofNat 64 j) (v := ls[j]) rfl rfl
    (fun _ _ _ => rfl)
    (by unfold pval; rw [if_neg (by decide), if_pos rfl, hjn]; simp [List.getD_eq_getElem?_getD, hlj])
    (fun _ => by rw [hjn]; exact ⟨hj, hj16⟩) (by simp only [NPOOL]; omega)
    (by have := hV.pk; omega) (by have := hV.pa; omega) $$ [R Hok]
  · iframe R; iexact Hok
  ihave %hsrc := tyOk_src $$ Ht
  ihave #Hty := tyOk_getL (st := st) hlj $$ Ht
  unfold KFP
  iapply K $$ %x %f %ls %(st ++ [ls[j]]) %⟨hr, hf, hls, by simp, rfl, by simp [List.getD_eq_getElem?_getD, hlj]⟩ [] R HV
  iapply (tyOk_mono (s := s) (s.ltype.getD j 0) ls[j]
    (src_push (s := s) (r := (j : Int)) (by rfl) (fun _ => by simpa using hlj) hsrc)
    (wit_push (s := s) (by rfl)) (fun j' v h => .inl (wit_keepL (by rfl) j' v h)))
  iframe Ht Hty

theorem constVal_cval (v : BitVec 64) : Bc.ConstVal v (cval v) := by
  unfold Bc.ConstVal cval; split
  · rename_i h; exact .inr ⟨h, by unfold INT_BOX; bv_decide⟩
  · exact .inl rfl

spec_holds wp_CONST := by
  rw [exec_CONST]
  obtain ⟨v, hv⟩ : ∃ v, ε.i.consts.getD (ε.i.fc.u16 (pc + 1)) 0 = v := ⟨_, rfl⟩
  rw [hv]
  iintro #Hj K #Ht R HV
  have hw := hV.pb
  ihave ⟨%hP, R⟩ := jResP_pend $$ R
  ihave ⟨R, Hv⟩ := jResP_open $$ R
  ihave ⟨R, #Hk⟩ := jRes_const hu hv $$ Hj R
  ihave R := jResP_close hP $$ [R Hv]
  · iframe R; iexact Hv
  ihave #Hok : □ valOk (cval v) $$ [Hk]
  · unfold cval; split
    · imodintro; unfold valOk; ileft; ipureintro; exact isNum_box _
    · iexact Hk
  ihave R := jResP_push (ε := ε) (Φ := Φ) (st := st) (pk := s.pkind) (pa := s.parg) (pb := s.pb) (x := x) (ls := ls)
    (x' := x) (K := P_CONST) (a := v) (v := cval v) rfl rfl (fun _ _ _ => rfl)
    (by unfold pval; rw [if_neg (by decide), if_neg (by decide)]) (by intro h; cases h)
    (by simp only [NPOOL]; omega) (by have := hV.pk; omega) (by have := hV.pa; omega) $$ [R Hok]
  · iframe R; iexact Hok
  unfold KFP
  iapply K $$ %x %f %ls %(st ++ [cval v]) %⟨hr, hf, hls, by simp, rfl, _, constVal_cval v, rfl⟩ [] R HV
  iapply (tyOk_pushT (by rfl) (by rfl) (by rfl))
  isplit
  · iexact Ht
  unfold constTy cval
  by_cases hi : v >>> 48 = 0xFFF9#64
  · rw [if_pos hi, if_pos hi]
    iapply (tyV_triv (hi := fun _ => boxInt_isInt _) (by decide) (fun h => absurd h (by decide)))
  · rw [if_neg hi, if_neg hi]
    iapply (tyV_triv (hi := ?_) (hd := fun _ => hi) (constTy_arr v) (constTy_bool v))
    intro h; repeat (first | exact absurd h (by decide) | split at h)

spec_holds wp_GET_GLOBAL := by
  iintro #Hj K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have hw := hV.pb
  rw [exec_GET_GLOBAL pc st.length ε.i s (by omega) hV.virt] at hc ⊢
  unfold KFP; dsimp only; simp only [List.length_append, List.length_singleton]
  have hC := CF.app' hs (ws := ldxCode T0 S7 ((ε.i.fc.u16 (pc + 1) : Int) * 8) ++ [wMV (preg st.length) T0])
    (by simp) (by rfl) (by rfl) hc
  obtain ⟨c1, c2⟩ := Seg.append.1 hC
  ihave ⟨%hP, R⟩ := jResP_pend $$ R
  ihave ⟨R, Hv⟩ := jResP_open $$ R
  iapply (wp_ldG (ls := ls) (st := st.take s.pb) (show T0 < 32 by decide) c1 hr rfl hg) $$ Hj R
  iintro !> %v R #Hw
  generalize hx1 : updX (scr x S7 ((ε.i.fc.u16 (pc + 1) : Int) * 8)) T0 v = x1
  have e1 : x1 T0 = v := by rw [← hx1, updX_same _ _ _ (by decide)]
  have e2 : ∀ j, j ≠ T0 → j ≠ T6 → x1 j = x j := fun j a b => by rw [← hx1, updX_ne _ _ _ _ a, scr_ne b]
  have hr1 : RegsOk ε x1 ls := hr.fetch (by decide) e2
  ihave R := jResP_close (hP.agree (fun k _ _ => e2 _ (preg_nT0 k) (preg_nT6 k))) $$ [R Hv]
  · iframe R; iexact Hv
  rw [← e1]
  iapply (wp_pushV (show T0 < 32 by decide) c2 (by simp only [NPOOL]; omega) (by have := hV.pk; omega)
    (by have := hV.pa; omega)) $$ Hj R Hw
  iintro !> R
  have hr2 : RegsOk ε (updX x1 (preg st.length) (x1 T0)) ls := hr1.upd (preg_cs _) _
  iapply K $$ %_ %f %ls %(st ++ [x1 T0]) %⟨hr2, hf, hls, by simp, rfl, _, rfl⟩ [] R HV
  iapply (tyOk_pushU (by rfl) (by rfl) (by rfl)) $$ Ht

spec_holds wp_SET_GLOBAL := by
  iintro #Hj K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  rw [List.length_append, List.length_singleton, exec_SET_GLOBAL pc st.length ε.i s (by omega)] at hc ⊢
  unfold KFP; dsimp only; simp only [List.length_append, List.length_singleton]
  have hC := CF.app' hs (ws := lsW ε.i.fc.nlocals s T0 st.length ++ sdxCode T0 S7 ((ε.i.fc.u16 (pc + 1) : Int) * 8))
    (by simp) (by rfl) (by rfl) hc
  obtain ⟨c1, c2⟩ := Seg.append.1 hC
  iapply (wp_fetch (s := s) (st := st ++ [v]) (k := st.length) (show T0 < 32 by decide) (by decide) (by decide)
    c1 hr hls (by simp) (by omega) (.inr hV.virt)) $$ Hj R
  iintro !> %x1 %⟨e1, e2⟩ R #Hv
  have hv1 : x1 T0 = v := by rw [e1]; simp
  have hr1 : RegsOk ε x1 ls := hr.fetch (by decide) e2
  ihave R := jResP_pop $$ R
  ihave R := jResP_agree (st := st) (x := x) (y := x1) (fun k _ _ => e2 _ (preg_nT0 k) (preg_nT6 k)) $$ R
  ihave ⟨%hP, R⟩ := jResP_pend $$ R
  ihave ⟨R, Hw⟩ := jResP_open $$ R
  ihave #Hv : □ valOk (x1 T0) $$ [Hv]
  · rw [hv1]; simp; iexact Hv
  iapply (wp_stG (ls := ls) (st := st.take s.pb) (show T0 < 32 by decide) (by decide) c2 hr1 rfl hg) $$ Hj R Hv
  iintro !> R
  ihave R := jResP_close (hP.agree (fun k _ _ => scr_ne (preg_nT6 k))) $$ [R Hw]
  · iframe R; iexact Hw
  iapply K $$ %_ %f %ls %st %⟨hr1.scr _ _, hf, hls, rfl, rfl, by simp⟩ [] R HV
  iapply (tyOk_congr (s := s) (by rfl) (by rfl) (by rfl))
  iapply tyOk_pop $$ Ht

theorem pool_cs : ∀ j ∈ pool, j ∈ callerSaved := by decide

spec_holds wp_SET_LOCAL := by
  iintro #Hj K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have hw := hV.pb
  rw [List.length_append, List.length_singleton, exec_SET_LOCAL pc st.length ε.i s (by omega)] at hc ⊢
  have hu16 := u16_lt ε.i.fc (pc + 1)
  generalize ε.i.fc.u16 (pc + 1) = u at hu hc hu16 ⊢
  ihave ⟨%hP, R⟩ := jResP_pend $$ R
  have hb8 : st.length + 1 ≤ s.pb + NPOOL := by have := hP.1; simpa using this
  have hgv : (st ++ [v])[st.length]'(by simp) = v := by simp
  have hnl : ∀ k, s.pb ≤ k → k < st.length →
      ¬ IsLoc u (convK u s.parg s.pkind s.pb (min (st.length - s.pb) NPOOL)) s.parg k :=
    fun k h1 h2 => convK_noLoc _ _ _ _ h1 (by simp only [NPOOL] at *; omega)
  have hr0 : ∀ {y : Nat → BitVec 64}, (∀ j, j ∉ pool → j ≠ T6 → y j = x j) → RegsOk ε y ls :=
    fun hy => hr.agree (fun j hj => hy j (fun h => hj (pool_cs j h)) (fun h => hj (h ▸ (by decide))))
  by_cases hl : u < NLREG
  · simp only [hl, if_true] at hc ⊢
    unfold KFP; dsimp only [convS]; simp only [List.length_append]
    have hC := CF.app' hs (ws := convW u s.parg s.pkind s.pb (min (st.length - s.pb) NPOOL) ++
      lsW ε.i.fc.nlocals (convS u st.length s) (locReg u) st.length) (by simp [convS]) (by rfl) (by rfl) hc
    obtain ⟨c1, c2⟩ := Seg.append.1 hC
    have hl0 : locReg u ≠ 0 ∧ locReg u ≠ S2 := by
      rcases locReg_cases hl with e | e | e | e | e <;> rw [e] <;> decide
    iapply (wp_convLocal (k := s.pb) c1 hr hls hu (Nat.le_refl _)
      (by simp only [NPOOL] at *; simp; omega)) $$ Hj R
    iintro %x1 %e1 R
    have hr1 : RegsOk ε x1 ls := hr0 e1
    ihave R : jResP ε Φ (convS u st.length s).pkind (convS u st.length s).parg (convS u st.length s).pb x1 ls
      (st ++ [v]) $$ [R]
    · dsimp only [convS]; iexact R
    iapply (wp_fetch (s := convS u st.length s) (st := st ++ [v]) (k := st.length) (locReg_lt u) hl0.1 hl0.2 c2 hr1 hls
      (by simp) (by omega) (.inr hV.virt)) $$ Hj R
    iintro !> %x2 %⟨e2, e3⟩ R #Hv
    ihave #Hv : □ valOk v $$ [Hv]
    · rw [hgv] at e2 ⊢; iexact Hv
    rw [hgv] at e2
    ihave R := jResP_pop $$ R
    ihave ⟨%hP1, R⟩ := jResP_pend $$ R
    ihave ⟨R, Hw⟩ := jResP_open $$ R
    ihave R := jRes_setR (u := u) hl v $$ [R Hv]
    · iframe R; iexact Hv
    have hr2 : RegsOk ε x2 (ls.set u v) := (hr1.setR hl v).agree fun j hj => by
      by_cases e : j = locReg u
      · subst e; rw [updX_same _ _ _ hl0.1, e2]
      · rw [updX_ne _ _ _ _ e, e3 j e (fun h => hj (h ▸ (by decide)))]
    have hP2 := (hP1.setL hnl v).agree (y := x2)
      (fun k _ _ => e3 _ (fun h => locReg_nc hl (h ▸ preg_cs k)) (preg_nT6 k))
    ihave R := jResP_close hP2 $$ [R Hw]
    · iframe R; iexact Hw
    ihave %hsrc := tyOk_src $$ Ht
    dsimp only [convS]
    iapply K $$ %x2 %f %(ls.set u v) %st %⟨hr2, hf, by simp [hls], rfl, rfl, by simp⟩ [] R HV
    iapply (tyOk_mono0 (s := s) (ls := ls) (st := st ++ [v]) (src_setL (by rfl) hsrc)
      (by exact fun k v h => wit_pop k v h) (wit_setL (by rfl))) $$ Ht
  · simp only [hl, if_false] at hc ⊢
    unfold KFP; dsimp only [convS]; simp only [List.length_append, ← Nat.add_assoc]
    have hC := CF.app' hs (ws := convW u s.parg s.pkind s.pb (min (st.length - s.pb) NPOOL) ++
      (lsW ε.i.fc.nlocals (convS u st.length s) T0 st.length ++ sdxCode T0 S1 (localOff u)))
      (by simp [convS]) (by rfl) (by rfl) hc
    obtain ⟨c1, c23⟩ := Seg.append.1 hC
    obtain ⟨c2, c3⟩ := Seg.append.1 c23
    iapply (wp_convLocal (k := s.pb) c1 hr hls hu (Nat.le_refl _)
      (by simp only [NPOOL] at *; simp; omega)) $$ Hj R
    iintro %x1 %e1 R
    have hr1 : RegsOk ε x1 ls := hr0 e1
    ihave R : jResP ε Φ (convS u st.length s).pkind (convS u st.length s).parg (convS u st.length s).pb x1 ls
      (st ++ [v]) $$ [R]
    · dsimp only [convS]; iexact R
    iapply (wp_fetch (s := convS u st.length s) (st := st ++ [v]) (k := st.length) (show T0 < 32 by decide)
      (by decide) (by decide) c2 hr1 hls (by simp) (by omega) (.inr hV.virt)) $$ Hj R
    iintro !> %x2 %⟨e2, e3⟩ R #Hv
    ihave #Hv : □ valOk (x2 T0) $$ [Hv]
    · rw [e2]; iexact Hv
    rw [hgv] at e2
    have hr2 : RegsOk ε x2 ls := hr1.fetch (by decide) e3
    ihave R := jResP_pop $$ R
    ihave ⟨%hP1, R⟩ := jResP_pend $$ R
    ihave ⟨R, Hw⟩ := jResP_open $$ R
    iapply (wp_stF (ls := ls) (st := st.take (convS u st.length s).pb) (j := u) (show T0 < 32 by decide) (by decide) c3 hr2
      (by simp only [localOff]) (by simp; omega) (by omega) (ls' := ls.set u (x2 T0)) (st' := st.take (convS u st.length s).pb)
      ⟨by rw [List.set_append_left _ _ hu], by simp⟩) $$ Hj R Hv
    iintro !> R
    rw [e2]
    have hP2 := (hP1.setL hnl v).agree (y := scr x2 S1 (localOff u))
      (fun k _ _ => by rw [scr_ne (preg_nT6 k)]; exact e3 _ (preg_nT0 k) (preg_nT6 k))
    ihave R := jResP_close hP2 $$ [R Hw]
    · iframe R; iexact Hw
    ihave %hsrc := tyOk_src $$ Ht
    dsimp only [convS]
    iapply K $$ %_ %f %(ls.set u v) %st %⟨(hr2.scr _ _).setM (by omega) v, hf, by simp [hls], rfl, rfl, by simp⟩ [] R HV
    iapply (tyOk_mono0 (s := s) (ls := ls) (st := st ++ [v]) (src_setL (by rfl) hsrc)
      (by exact fun k v h => wit_pop k v h) (wit_setL (by rfl))) $$ Ht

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
  iintro #Hj K #Hl R #HV
  ihave #Hc := jCtx_code $$ Hj
  iapply (wp_jumpToPc hs hc) $$ Hc
  iintro !>
  unfold KJ; iapply K $$ %s %x %f %ls %st %⟨rfl, hr, hf, hls, hd, jumpToPc_ok hc, rfl, by simp⟩ Hl R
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
  rw [List.length_append, List.length_singleton, exec_RETURN ε.i s (by omega) hvf] at hc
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
  have hr1 : RegsOk ε (updX (scr x S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) A0 w) ls :=
    (hr.scr _ _).upd (by decide) _
  unfold jCtx; icases Hj with ⟨%hj, -, -, -, -, -⟩
  obtain ⟨hok, -, -, -, -, -, -, -, -, hfr, hsp0, hk, -⟩ := hj
  unfold jRes jResM savedW
  icases R with ⟨%lm, %hlm, ⟨%hN', ⟨Hw, Hpad⟩, Hs, F0, F8, F16, F24, Hvs, Hsl, HW, HK⟩, -⟩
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
  rw [show s1.epilogue = epiOff ε.i from hep]
  have he := wp_epi (E := ⊤) (B := ε.B) hok (x0 := ε.x0) (f := f) (Φ := Φ) (by rw [hr2.2.1]; bv_omega)
    (by rw [hr2.2.1]; bv_omega) hr2.2.2.2.2.2.2.2.2.2.1
  rw [hr2.2.1] at he
  iapply he $$ Hc Hw
  iintro %x' %⟨hcl, ha0⟩ Hw
  ihave Hs := jStk_close hk $$ [Hs Hw Hpad]
  · unfold savedW; iframe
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
    iframe F24
    isplitl []
    · iexact Hv
    · ipureintro; exact hR
  have := hlm.1
  iapply (slots_close (vs := lm ++ (st ++ [w])) (k := lm.length + (st ++ [w]).length) (by simp) (by simp; omega)) $$ [Hvs Hsl]
  isplitl [Hvs]; · iexact Hvs
  simp only [List.length_append, List.length_singleton]
  iexact Hsl

end
end SafeJIT.Jit
