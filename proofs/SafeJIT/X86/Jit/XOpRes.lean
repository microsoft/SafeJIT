import SafeJIT.X86.Jit.XOpMem
import SafeJIT.X86.Jit.XBinGen
import SafeJIT.X86.Sep.InterpDisp
import SafeJIT.X86.Sep.InterpVM

/-! # x86 JIT, chunk 4: resources and type facts of the simple opcodes

Pushing onto the operand stack of `xjRes`, the locals, the globals and the constants, and the
type facts (`xtyOk`) after a push or a `SET_LOCAL`. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS] [HG : HeapGS]

/-- Take the free slot above the stack, to push onto it (`xjRes0`). -/
theorem xo_res0_push {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)}
    (hlt : ls.length + st.length < ε.N) :
    xjRes0 ε Φ ls st ⊢ ∃ w : BitVec 64, ptsN (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (.own 1) rwPerm 8 w ∗
      ∀ v, ptsN (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (.own 1) rwPerm 8 v -∗ □ valOk v -∗
        xjRes0 ε Φ ls (st ++ [v]) := by
  unfold xjRes0
  iintro ⟨%hN, H1, H2, H3, H4, H5, H6, H7, Hv, Hsl, H9, H10⟩
  rw [show ε.N - (ls.length + st.length) = (ε.N - (ls.length + st.length + 1)) + 1 by omega]
  ihave ⟨⟨%w, Hp⟩, Hsl⟩ := slots_succ.1 $$ Hsl
  iexists w
  iframe Hp
  iintro %v Hp #Hok
  ihave Hv := vstk_push (a := ε.a) (b := ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (vs := ls ++ st) (v := v) (by simp) $$ [Hv Hp]
  · isplitl [Hv]; · iexact Hv
    isplitl [Hp]; · iexact Hp
    iexact Hok
  rw [xb_addr8]
  simp only [List.length_append, List.length_singleton, List.append_assoc]
  rw [show ls.length + (st.length + 1) = ls.length + st.length + 1 by omega]
  iframe
  ipureintro; omega

/-- Take the free slot above the stack, to push onto it. -/
theorem xo_res_push {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)}
    (hlt : ls.length + st.length < ε.N) :
    xjRes ε Φ ls st ⊢ ∃ w : BitVec 64, ptsN (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (.own 1) rwPerm 8 w ∗
      ∀ v, ptsN (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (.own 1) rwPerm 8 v -∗ □ valOk v -∗
        xjRes ε Φ ls (st ++ [v]) := by
  unfold xjRes xjResM
  iintro ⟨%lm, %hlm, ⟨H0, Ha⟩, #Hok⟩
  ihave ⟨%w, Hp, Hk⟩ := xo_res0_push (by rw [hlm.1]; exact hlt) $$ H0
  rw [hlm.1]
  iexists w; iframe Hp
  iintro %v Hp #Hv
  ihave H0 := Hk $$ %v Hp Hv
  iexists lm
  isplitr; · ipureintro; exact hlm
  iframe
  iexact Hok

/-- The locals are valid. -/
theorem xo_res_lval {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} {j : Nat} (hj : j < ls.length) :
    xjRes ε Φ ls st ⊢ □ valOk ls[j] := by
  unfold xjRes
  iintro ⟨%lm, %hlm, -, #Hok⟩
  imodintro; iapply Hok; ipureintro; exact List.getElem?_eq_getElem hj

/-- Local `j` (in the frame, not a register local), to read or write it. -/
theorem xo_res_local {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} {j : Nat} (hj : j < ls.length)
    (hjr : NLREG ≤ j) :
    xjRes ε Φ ls st ⊢ ptsN (ε.a + BitVec.ofNat 64 (8 * j)) (.own 1) rwPerm 8 ls[j] ∗ □ valOk ls[j] ∗
      ∀ w, ptsN (ε.a + BitVec.ofNat 64 (8 * j)) (.own 1) rwPerm 8 w -∗ □ valOk w -∗
        xjRes ε Φ (ls.set j w) st := by
  iintro HR
  ihave #Hl := xo_res_lval hj $$ HR
  unfold xjRes xjResM xjRes0
  icases HR with ⟨%lm, %hlm, ⟨⟨%hN, H1, H2, H3, H4, H5, H6, H7, Hv, Hsl, H9, H10⟩, H11⟩, #Hok⟩
  have hjm : j < lm.length := by omega
  have hj' : j < (lm ++ st).length := by simp; omega
  ihave ⟨Hp, -, Hcl⟩ := vstk_get (lm ++ st) j ε.a hj' $$ Hv
  have e : (lm ++ st)[j] = ls[j] := by
    rw [List.getElem_append_left hjm]
    have := hlm.2 j hjr
    rw [List.getElem?_eq_getElem hjm, List.getElem?_eq_getElem hj] at this
    exact Option.some.inj this
  rw [e]
  iframe Hp; isplitr; · iexact Hl
  iintro %w Hp #Hw
  ihave Hv := Hcl $$ Hp Hw
  rw [List.set_append_left _ _ hjm]
  iexists lm.set j w
  isplitr
  · ipureintro
    refine ⟨by simp [hlm.1], fun k hk => ?_⟩
    by_cases hkj : k = j
    · subst hkj; simp [hjm, hj]
    · rw [List.getElem?_set_ne (Ne.symm hkj), List.getElem?_set_ne (Ne.symm hkj)]; exact hlm.2 k hk
  isplitr [Hok]
  · simp only [List.length_set]
    iframe
    ipureintro; simpa using hN
  · imodintro; iintro %k %v %hv
    by_cases hkj : k = j
    · subst hkj; rw [List.getElem?_set_self hj] at hv; cases hv; iexact Hw
    · rw [List.getElem?_set_ne (Ne.symm hkj)] at hv; iapply Hok; ipureintro; exact hv

/-- Overwrite the register local `j` (its frame slot is stale). -/
theorem xo_res_lsetR {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} {j : Nat} {w : BitVec 64}
    (hj : j < NLREG) :
    xjRes ε Φ ls st ⊢ □ valOk w -∗ xjRes ε Φ (ls.set j w) st := by
  unfold xjRes
  iintro ⟨%lm, %hlm, H, #Hok⟩ #Hw
  iexists lm
  isplitr
  · ipureintro
    refine ⟨by simp [hlm.1], fun k hk => ?_⟩
    rw [List.getElem?_set_ne (by omega)]; exact hlm.2 k hk
  iframe
  imodintro; iintro %k %v %hv
  by_cases hkj : k = j
  · subst hkj
    by_cases hl : k < ls.length
    · rw [List.getElem?_set_self hl] at hv; cases hv; iexact Hw
    · rw [List.getElem?_eq_none (by simp; omega)] at hv; cases hv
  · rw [List.getElem?_set_ne (Ne.symm hkj)] at hv; iapply Hok; ipureintro; exact hv

/-- The runtime world and the globals of `xjRes`. -/
theorem xo_res_world {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} :
    xjRes ε Φ ls st ⊢ rtWorld ∗ globalsInv ∗ (rtWorld -∗ globalsInv -∗ xjRes ε Φ ls st) := by
  unfold xjRes xjResM xjRes0 vmWorld
  iintro ⟨%lm, %hlm, ⟨⟨%hN, H1, H2, H3, H4, H5, H6, H7, Hv, Hsl, ⟨HW, HG, HJ, HD⟩, H10⟩, H11⟩, #Hok⟩
  iframe HW HG
  iintro HW HG
  iexists lm
  isplitr; · ipureintro; exact hlm
  isplitr [Hok]
  · iframe
    ipureintro; exact hN
  · iexact Hok

/-- Global `u`, to read it. -/
theorem xo_res_gget {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} {u : Nat} (hu : u < 4096) :
    xjRes ε Φ ls st ⊢ ∃ v, ptsN (gVals + BitVec.ofNat 64 (8 * u)) (.own 1) rwPerm 8 v ∗ □ valOk v ∗
      (ptsN (gVals + BitVec.ofNat 64 (8 * u)) (.own 1) rwPerm 8 v -∗ xjRes ε Φ ls st) := by
  iintro HR
  ihave ⟨HW, HG, Hcl⟩ := xo_res_world $$ HR
  ihave ⟨%v, Hp, #Hv, HGc⟩ := vb_globals_get hu $$ HG
  iexists v; iframe Hp; isplitr; · iexact Hv
  iintro Hp
  ihave HG := HGc $$ Hp
  iapply Hcl $$ HW HG

/-- Global `u`, to write it. -/
theorem xo_res_gset {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} {u : Nat} (hu : u < 4096) :
    xjRes ε Φ ls st ⊢ ∃ w0, ptsN (gVals + BitVec.ofNat 64 (8 * u)) (.own 1) rwPerm 8 w0 ∗
      ∀ w, □ valOk w -∗ ptsN (gVals + BitVec.ofNat 64 (8 * u)) (.own 1) rwPerm 8 w -∗ xjRes ε Φ ls st := by
  iintro HR
  ihave ⟨HW, HG, Hcl⟩ := xo_res_world $$ HR
  ihave ⟨%w0, Hp, HGc⟩ := globalsInv_set u hu $$ HG
  iexists w0; iframe Hp
  iintro %w #Hw Hp
  ihave HG := HGc $$ %w Hw Hp
  iapply Hcl $$ HW HG

theorem xo_fn_nconsts {p : Addr} {fi : FnInfo} :
    objAt p (.fn fi) ⊢ ⌜fi.consts.length = fi.fc.nconsts⌝ := by
  unfold objAt objRo objRest fnRo
  iintro ⟨-, -, -, -, ⟨%h, -⟩, -⟩
  ipureintro; exact h.2.2.1

/-- The constants of the compiled function are valid. -/
theorem xo_const_ok {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} {u : Nat}
    (hu : u < ε.i.fc.nconsts) :
    ⊢ xjCtx ε Φ -∗ xjRes ε Φ ls st -∗ □ valOk (ε.i.consts.getD u 0) ∗ xjRes ε Φ ls st := by
  iintro #Hx HR
  unfold xjCtx
  icases Hx with ⟨%hx, -, #Ho, -⟩
  have hin := hx.1
  ihave ⟨HW, HG, Hcl⟩ := xo_res_world $$ HR
  ihave ⟨HW, #Hcs⟩ := vb_rtWorld_consts $$ Ho HW
  ihave %hc := xo_fn_nconsts $$ Ho
  isplitr
  · rw [hin.2.1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hc, ← hin.1]; exact hu)]
    simp only [Option.getD_some]
    iapply (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem _)) $$ Hcs
  · iapply Hcl $$ HW HG

theorem xo_tyV0 {v : BitVec 64} : ⊢ xtyV (G := G) (HG := HG) 0 v := by
  unfold xtyV; rw [if_neg (by decide)]; isplitr
  · iempintro
  ipureintro; intro h; cases h

/-- Pushing `v` of type `t` from the local `src` (if `0 ≤ src`). -/
theorem xo_ty_push {s s' : JS} {ls st : List (BitVec 64)} {t : Nat} {src : Int} {v : BitVec 64}
    (h1 : s'.stype = s.stype.set st.length t) (h2 : s'.ssrc = s.ssrc.set st.length src)
    (h3 : s'.ltype = s.ltype) (hsrc : 0 ≤ src → ls[src.toNat]? = some v) :
    xtyOk s ls st ⊢ □ xtyV t v -∗ xtyOk s' ls (st ++ [v]) := by
  unfold xtyOk
  rw [h1, h2, h3]
  iintro ⟨%ha, #Hs, #Hl⟩ #Ht
  isplitr
  · ipureintro
    intro j hj h0
    simp only [List.length_append, List.length_singleton] at hj
    rw [xb_getD_set] at h0 ⊢
    split at h0
    · rename_i hc
      rw [if_pos hc, ← hc.1, List.getElem?_append_right (by omega)]
      simp only [Nat.sub_self, List.getElem?_cons_zero]
      exact (hsrc h0).symm
    · rename_i hne
      rw [if_neg hne]
      have hjk : j < st.length := by
        rcases Nat.lt_or_ge j st.length with h | h
        · exact h
        · exfalso
          have e : j = st.length := by omega
          subst e
          by_cases hl : st.length < s.ssrc.length
          · exact hne ⟨rfl, hl⟩
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h0; simp at h0
      rw [List.getElem?_append_left hjk]
      exact ha j hjk h0
  isplitr
  · imodintro; iintro %j %w %hw
    rw [xb_getD_set]
    rcases Nat.lt_or_ge j st.length with hjk | hjk
    · rw [if_neg (by omega)]
      iapply Hs; ipureintro
      rw [List.getElem?_append_left hjk] at hw; exact hw
    · have e : j = st.length := by
        rcases Nat.lt_or_ge j (st.length + 1) with h | h
        · omega
        · rw [List.getElem?_eq_none (by simp; omega)] at hw; cases hw
      subst e
      rw [List.getElem?_append_right (by omega)] at hw
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hw
      subst hw
      split
      · iexact Ht
      · rename_i hne
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        iapply xo_tyV0
  · iexact Hl

theorem xo_getD_mapRange {α} (n : Nat) (g : Nat → α) (k : Nat) (d : α) :
    ((List.range n).map g).getD k d = if k < n then g k else d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : k < n
  · rw [List.getElem?_range h, if_pos h]; rfl
  · rw [List.getElem?_eq_none (by simp; omega), if_neg h]; rfl

/-- `SET_LOCAL u` with the value `v` on top of `st`. -/
theorem xo_ty_setL {s s' : JS} {ls st : List (BitVec 64)} {u : Nat} {v : BitVec 64}
    (h1 : s'.stype = s.stype)
    (h2 : s'.ssrc = (List.range s.ssrc.length).map fun (k : Nat) =>
        if (k : Int) < (st.length : Int) ∧ s.ssrc.getD k (-1) = (u : Int) then -1 else s.ssrc.getD k (-1))
    (h3 : s'.ltype = s.ltype.set u (s.stype.getD st.length 0)) :
    xtyOk s ls (st ++ [v]) ⊢ xtyOk s' (ls.set u v) st := by
  unfold xtyOk
  rw [h1, h2, h3]
  iintro ⟨%ha, #Hs, #Hl⟩
  isplitr
  · ipureintro
    intro k hk h0
    rw [xo_getD_mapRange] at h0 ⊢
    split at h0
    · rename_i hkl
      rw [if_pos hkl]
      split at h0
      · simp at h0
      · rename_i hne
        rw [if_neg hne]
        have hne' : s.ssrc.getD k (-1) ≠ (u : Int) := fun h => hne ⟨by omega, h⟩
        rw [List.getElem?_set_ne (by omega)]
        have := ha k (by simp; omega) h0
        rwa [List.getElem?_append_left hk] at this
    · simp at h0
  isplitr
  · imodintro; iintro %j %w %hw
    iapply Hs; ipureintro
    have hj : j < st.length := by
      rcases Nat.lt_or_ge j st.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hw; cases hw
    rw [List.getElem?_append_left hj]; exact hw
  · imodintro; iintro %j %w %hw
    rw [xb_getD_set]
    by_cases hju : u = j
    · subst hju
      rw [List.getElem?_set_self'] at hw
      by_cases hul : u < ls.length
      · simp [hul] at hw
        subst hw
        split
        · iapply Hs; ipureintro
          rw [List.getElem?_append_right (by omega)]; simp
        · rename_i hne
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          iapply xo_tyV0
      · simp [hul] at hw
    · rw [if_neg (fun h => hju h.1)]
      rw [List.getElem?_set_ne hju] at hw
      iapply Hl; ipureintro; exact hw

end

end SafeJIT.X86.Jit
