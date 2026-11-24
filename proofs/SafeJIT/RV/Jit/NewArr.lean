import SafeJIT.RV.Jit.Intf.NewArr
import SafeJIT.RV.Sep.Intf.InterpArr
import SafeJIT.RV.Jit.Intf.IntOps

set_option linter.unusedSectionVars false

/-!
# JIT code for `NEW_ARRAY`
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def naS (k : Int) : JM Unit := callHelper H_NEW_ARRAY >>= fun _ => storeStack A0 k AT_UNKNOWN
def naB (n : Nat) (k : Int) : JM Unit := LI A1 n >>= fun _ => naS k
def naA (n : Nat) (k : Int) : JM Unit := ADD A0 S1 T0 >>= fun _ => naB n k
def naC (off : Int) (n : Nat) (k : Int) : JM Unit := LI T0 off >>= fun _ => naA n k

theorem exec_NA {pc : Nat} {d : Int} {i : JIn} {s : JS} :
    exec (genInsn pc Sep.Op.NEW_ARRAY d) i s =
      (0, (exec (naC (((i.fc.nlocals : Int) + (d - i.fc.u16 (pc + 1))) * 8) (i.fc.u16 (pc + 1))
        (d - i.fc.u16 (pc + 1))) i s).2) := by
  simp +decide [genInsn, exec_bind, exec_read, exec_map, naC, naA, naB, naS, stackOff_exec]

section
open Std.Do
theorem naS_spec (k : Int) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ naS k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold naS; mvcgen
theorem naB_spec (n : Nat) (k : Int) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ naB n k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ :=
  @jm_bind_spec _ _ (LI A1 n) (naS k) (fun σ => LI_spec A1 n σ) (naS_spec k) σ
theorem add_spec (a b c : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ ADD a b c ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold ADD; mvcgen
theorem naA_spec (n : Nat) (k : Int) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ naA n k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ :=
  @jm_bind_spec _ _ (ADD A0 S1 T0) (naB n k) (add_spec A0 S1 T0) (naB_spec n k) σ
end

theorem add_ext (a b c : Nat) (i : JIn) {s : JS} (h : StW s) : Ext s (exec (ADD a b c) i s).2 :=
  ext_exec (add_spec a b c) i h
theorem naC_ext (off : Int) (n : Nat) (k : Int) (i : JIn) {s : JS} (h : StW s) :
    Ext s (exec (naC off n k) i s).2 :=
  ext_exec (fun σ => @jm_bind_spec _ _ (LI T0 off) (naA n k) (fun σ => LI_spec T0 off σ) (naA_spec n k) σ) i h

theorem naC_cf {off : Int} {n : Nat} {k : Int} {i : JIn} {q : Nat} {s : JS} (hs : StW s)
    (hc : CF i q s (exec (naC off n k) i s).2) :
    CF i q s (exec (LI T0 off) i s).2 ∧ CF i q (exec (LI T0 off) i s).2 (exec (naA n k) i (exec (LI T0 off) i s).2).2 :=
  CF.bindK (fun σ => LI_spec T0 off σ) (naA_spec n k) hs hc
theorem naA_cf {n : Nat} {k : Int} {i : JIn} {q : Nat} {s : JS} (hs : StW s)
    (hc : CF i q s (exec (naA n k) i s).2) :
    CF i q s (exec (ADD A0 S1 T0) i s).2 ∧
      CF i q (exec (ADD A0 S1 T0) i s).2 (exec (naB n k) i (exec (ADD A0 S1 T0) i s).2).2 :=
  CF.bindK (add_spec A0 S1 T0) (naB_spec n k) hs hc
theorem naB_cf {n : Nat} {k : Int} {i : JIn} {q : Nat} {s : JS} (hs : StW s)
    (hc : CF i q s (exec (naB n k) i s).2) :
    CF i q s (exec (LI A1 n) i s).2 ∧ CF i q (exec (LI A1 n) i s).2 (exec (naS k) i (exec (LI A1 n) i s).2).2 :=
  CF.bindK (fun σ => LI_spec A1 n σ) (naS_spec k) hs hc
theorem naS_cf {k : Int} {i : JIn} {q : Nat} {s : JS} (hs : StW s)
    (hc : CF i q s (exec (naS k) i s).2) :
    CF i q s (exec (callHelper H_NEW_ARRAY) i s).2 ∧ CF i q (exec (callHelper H_NEW_ARRAY) i s).2
      (exec (storeStack A0 k AT_UNKNOWN) i (exec (callHelper H_NEW_ARRAY) i s).2).2 :=
  CF.bindK (fun σ => callHelper_spec H_NEW_ARRAY σ) (fun σ => storeStack_spec A0 k AT_UNKNOWN σ) hs hc

theorem ty_ADD (a b c : Nat) (i : JIn) (s : JS) :
    (exec (ADD a b c) i s).2.stype = s.stype ∧
    (exec (ADD a b c) i s).2.ssrc = s.ssrc ∧ (exec (ADD a b c) i s).2.ltype = s.ltype := by
  simp [ADD, exec_put]

section
variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Jit.wp_callHelper.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_pushF.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Sep.rt_new_array_spec.Stmt]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

spec_holds wp_rtCallG := by
  iintro #Hj R K
  ihave #Hc := jCtx_code $$ Hj
  ihave #HC := jCtx_rt $$ Hj
  ihave #HΦ := jCtx_Φ1 $$ Hj
  ihave %hsp := jCtx_sp $$ Hj
  obtain ⟨h16, hk, hnj, hgp⟩ := hsp
  have hlt : s.buf.length < (compile ε.i).buf.length :=
    (hc.2 s.buf.length (Nat.le_refl _) (by rw [callHelper_len]; omega)).1
  ihave %ht : ⌜TextPC (ipc ε.B s.buf.length)⌝ $$ [Hc]
  · unfold codeAt; icases Hc with ⟨%h, -⟩; ipureintro; exact h _ hlt
  iapply (wp_callHelper hh hr hls hs hc) $$ Hj R
  iintro !> R
  imod K $$ R with ⟨HQ, Hl, HW, HJ, K⟩
  generalize hy : updX (updX x T0 (helperFn h)) RA (ipc ε.B (exec (callHelper h) ε.i s).2.buf.length) = y
  have hr1 : RegsOk ε y ls := hy ▸ (hr.upd (by decide) _).ra _
  have hy2 : y 2 = ε.x0 SP - 112 := hr1.2.1
  have hy3 : y 3 = gpAddr := by
    rw [← hgp]; exact hr1.2.2.2.2.2.2.2.2.2.1 3 (by decide) (by decide) (by decide)
  have hyx : ∀ j, j ≠ T0 → j ≠ RA → y j = x j := fun j h1 h2 => by
    rw [← hy, updX_ne _ _ _ _ h2, updX_ne _ _ _ _ h1]
  have hjeW : jeW = 64 := rfl
  have hsl : 8 * W ≤ (y 2).toNat := by rw [hy2]; rw [hjeW] at hk hW; bv_omega
  iapply (hspec y hr1.1 hy3 (by rw [hy2]; rw [hjeW] at hk; bv_omega) hsl
    (hyx 10 (by decide) (by decide)) (hyx 11 (by decide) (by decide)) (hyx 12 (by decide) (by decide)))
    $$ HC HΦ HQ [Hl] HW
  · rw [hy2]; iexact Hl
  iintro %x' %hcl HQ2 Hl HW
  have e1 : y 1 = ipc ε.B (exec (callHelper h) ε.i s).2.buf.length := by
    rw [← hy]; exact updX_same _ _ _ (by decide)
  rw [e1, ipc_even ht]
  iapply K $$ %x' %(hr1.clob hcl) HQ2 [Hl] HW HJ
  rw [hy2]; iexact Hl

/-- Take the top entries `es` of the operand stack as bytes, and borrow native stack, world and join
state for a runtime call. -/
theorem jResM_rtD {W : Nat} (hW : W ≤ jeW - 14 + vcW ε.nj (ε.d + 1)) {es : List (BitVec 64)} :
    jResM ε Φ ls (st ++ es) ⊢ □ ([∗list] v ∈ es, valOk v) ∗
      bytesQ (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (.own 1) rwPerm (wordsBytes es) ∗
      slots (ε.x0 SP - 112 - BitVec.ofNat 64 (8 * W)) W ∗ rtWorld ∗ joinSt ε.nj ∗
      (bytesQ (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (.own 1) rwPerm (wordsBytes es) -∗
        slots (ε.x0 SP - 112 - BitVec.ofNat 64 (8 * W)) W -∗ rtWorld -∗ joinSt ε.nj -∗ jResM ε Φ ls st) := by
  iintro R
  ihave ⟨%hN, Hv, Hsl, Hl, HW, HJ, Hcl⟩ := jResM_frameRt hW $$ R
  rw [← List.append_assoc]
  ihave ⟨Hv, He⟩ := (vstk_split (ls ++ st) es (b := ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp)).1 $$ Hv
  ihave ⟨He, #Hes⟩ := vstk_valOk es _ $$ He
  ihave He := vstk_bytes es _ $$ He
  iframe Hes He Hl HW HJ
  iintro He Hl HW HJ
  simp only [List.length_append] at hN ⊢
  ihave He := bytes_slots es.length _ (wordsBytes es) (wordsBytes_length es) $$ He
  ihave Hsl := (slots_split (a := ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (b := ε.a + BitVec.ofNat 64 (8 * (ls.length + (st.length + es.length)))) es.length
    (ε.N - (ls.length + (st.length + es.length)))
    (by rw [show 8 * (ls.length + (st.length + es.length)) = 8 * (ls.length + st.length) + 8 * es.length
      by omega, BitVec.ofNat_add, BitVec.add_assoc])).2 $$ [He Hsl]
  · iframe
  rw [show es.length + (ε.N - (ls.length + (st.length + es.length))) = ε.N - (ls.length + st.length) by omega]
  iapply Hcl $$ %ls %st %(by omega) Hv Hsl Hl HW HJ

omit G HG in
theorem naW_le : 24 ≤ jeW - 14 + vcW ε.nj (ε.d + 1) := by
  unfold vcW vcR; omega

spec_holds wp_NA := by
  iintro #Hj K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  ihave #Hc := jCtx_code $$ Hj
  rw [exec_NA] at hc ⊢
  rw [hu, show (((st ++ es).length : Nat) : Int) - (es.length : Nat) = (st.length : Int) by simp] at hc ⊢
  dsimp only at hc ⊢
  generalize ho : ((ε.i.fc.nlocals : Int) + st.length) * 8 = off at hc ⊢
  have o1 : -2 ^ 63 ≤ off := by omega
  have o2 : off < 2 ^ 63 := by omega
  have hoff : BitVec.ofInt 64 off = BitVec.ofNat 64 (8 * (ls.length + st.length)) := by
    rw [← ho, hls, show ((ε.i.fc.nlocals : Int) + st.length) = ((ε.i.fc.nlocals + st.length : Nat) : Int) by
      push_cast; rfl, ofInt_off]
  obtain ⟨c0, c1⟩ := naC_cf hs hc
  unfold naC
  have s1 := (li_ext T0 off ε.i hs).sw
  obtain ⟨a1, a2, a3⟩ := ty_LI T0 off ε.i s (by decide) o1 o2
  simp only [exec_bind]
  generalize hS1 : (exec (LI T0 off) ε.i s).2 = SA at s1 c1 a1 a2 a3 ⊢
  obtain ⟨c1, c2⟩ := naA_cf s1 c1
  unfold naA
  have s2 := (add_ext A0 S1 T0 ε.i s1).sw
  obtain ⟨b1, b2, b3⟩ := ty_ADD A0 S1 T0 ε.i SA
  simp only [exec_bind]
  generalize hS2 : (exec (ADD A0 S1 T0) ε.i SA).2 = SB at s2 c2 b1 b2 b3 ⊢
  obtain ⟨c2, c3⟩ := naB_cf s2 c2
  unfold naB
  have s3 := (li_ext A1 (es.length : Int) ε.i s2).sw
  obtain ⟨d1, d2, d3⟩ := ty_LI A1 (es.length : Int) ε.i SB (by decide) (by omega) (by omega)
  simp only [exec_bind]
  generalize hS3 : (exec (LI A1 (es.length : Int)) ε.i SB).2 = SC at s3 c3 d1 d2 d3 ⊢
  obtain ⟨c3, c4⟩ := naS_cf s3 c3
  unfold naS
  have s4 := (ch_ext H_NEW_ARRAY ε.i s3).sw
  obtain ⟨e1, e2, e3⟩ := callHelper_types H_NEW_ARRAY ε.i SC
  simp only [exec_bind]
  generalize hS4 : (exec (callHelper H_NEW_ARRAY) ε.i SC).2 = SD at s4 c4 e1 e2 e3 ⊢
  have hvD : SD.virt = false := by
    rw [← hS4, callHelper_virt, ← hS3, (pk_LI _ _ ε.i _).2.2.2, ← hS2,
      ((show PK (ADD A0 S1 T0) from pk_put _) ε.i _).2.2.2, ← hS1, (pk_LI _ _ ε.i _).2.2.2, hvf]
  rw [exec_storeStackM (show A0 < 32 by decide) _ _ hvD (by omega) (by omega)] at c4 ⊢
  -- the address and length of the elements
  iapply (wp_LI (rd := T0) (v := off) (by decide) (by decide) o1 o2 hr.1 hs c0) $$ Hc
  rw [hS1]; iintro !>
  iapply (wp_ADD (rd := A0) (a := S1) (b := T0) (by decide) (by decide) (by decide) s1 c1) $$ Hc
  rw [hS2]; iintro !>
  have hr2 := (hr.upd (j := T0) (by decide) (BitVec.ofInt 64 off)).upd (j := A0) (by decide)
    (updX x T0 (BitVec.ofInt 64 off) S1 + updX x T0 (BitVec.ofInt 64 off) T0)
  iapply (wp_LI (rd := A1) (v := (es.length : Int)) (by decide) (by decide) (by omega) (by omega) hr2.1 s2 c2) $$ Hc
  rw [hS3]; iintro !>
  generalize hx3 : updX (updX (updX x T0 (BitVec.ofInt 64 off)) A0
    (updX x T0 (BitVec.ofInt 64 off) S1 + updX x T0 (BitVec.ofInt 64 off) T0)) A1
    (BitVec.ofInt 64 (es.length : Int)) = x3
  have hr3 : RegsOk ε x3 ls := hx3 ▸ hr2.upd (j := A1) (by decide) _
  have hx3A0 : x3 10 = ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := by
    rw [← hx3, ← hoff, ← hr.2.2.1]; simp [updX, A0, A1, T0, S1]
  have hx3A1 : x3 11 = BitVec.ofNat 64 es.length := by
    rw [← hx3]; simp [updX, A1]
  -- the call
  iapply (wp_rtCallG (W := 24) (Q := iprop(□ ([∗list] v ∈ es, valOk v) ∗
      bytesQ (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (.own 1) rwPerm (wordsBytes es)))
    (Q2 := fun x' => iprop(∃ p, ⌜x' 10 = objTag ||| p⌝ ∗ objAt p .arr ∗
      bytesQ (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (.own 1) rwPerm (wordsBytes es)))
    (show H_NEW_ARRAY < 11 by decide) naW_le
    (fun y h0 h3 h16 hsl h10 h11 h12 => by
      iintro #HC #HΦ ⟨#Hes, Hb⟩ Hl HW K
      rw [show helperFn H_NEW_ARRAY = &rt_new_array#64 by decide]
      iapply (rt_new_array_spec (pm := ε.pm) (f := f) (dq := .own 1) (ps := rwPerm) (vs := es) h0 h3 h16
        (by omega) rfl (by omega) (by rw [h11]; exact hx3A1)) $$ HC HΦ Hes [Hl] HW [Hb]
      · iexact Hl
      · rw [h10, hx3A0]; iexact Hb
      iintro %x' %p %hcl %hp Hob Hb Hl HW
      iapply K $$ %x' %hcl [Hob Hb] [Hl] HW
      · iexists p; rw [h10, hx3A0]; iframe; ipureintro; exact hp
      iexact Hl)
    hr3 hls s3 c3) $$ Hj R
  iintro !> R
  imodintro
  ihave ⟨#Hes, Hb, Hl, HW, HJ, Hcl⟩ := jResM_rtD naW_le $$ R
  isplitl [Hb]; · iframe; iexact Hes
  iframe Hl HW HJ
  rw [hS4]
  iintro %x' %hr' ⟨%p, %hp, #Hob, Hb⟩ Hl HW HJ
  ihave R := Hcl $$ Hb Hl HW HJ
  ihave R := jRes_ofM $$ R
  have hC := CF.app' s4 (ws := sdxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) (by simp) (by rfl) (by rfl) c4
  iapply (wp_pushF (ls := ls) (st := st) (rs := A0) (show A0 < 32 by decide) (by decide) hC hr'
    (by rw [hls]; push_cast; rfl) (by omega) (by omega)) $$ Hj R []
  · rw [show x' A0 = x' 10 from rfl, hp]; imodintro; iapply objAt_valOk $$ Hob
  iintro !> R
  unfold KF
  simp only [List.length_append]
  iapply K $$ %_ %f %ls %(st ++ [x' A0]) %⟨hr'.scr _ _, hf, hls, by simp, rfl, _, rfl⟩ [] R HV
  iapply (tyOk_pushT (s := SD) (t := AT_UNKNOWN) (by simp) (by simp) (by simp))
  isplit
  · iapply (tyOk_congr (e1.trans (d1.trans (b1.trans a1))) (e2.trans (d2.trans (b2.trans a2)))
      (e3.trans (d3.trans (b3.trans a3))))
    iapply (tyOk_drop es) $$ Ht
  · iapply (tyV_triv (by decide) (fun h => absurd h (by decide)))

end

end SafeJIT.Jit
